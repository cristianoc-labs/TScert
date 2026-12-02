// The census of a directory's units (docs/CENSUS.md, "Function coverage and
// release thresholds"): each verifiable module of the directory checked whole
// through the pipeline, one front per file, each unit (a function, a group of
// functions that reach each other, the initialization) checked by the
// single pass. Audited trusted extern wrappers of `tools/`
// (docs/SOURCE-REWRITES.md, "Trusted extern wrappers") are reported in their
// own bucket alongside verified and unverified code. A function the parser or
// the pass's front refuses, with its recursive group, and a refused statement
// of the initialization are omitted and the file checked again (`omitted`).
// Each run writes a census record (STAGE-STORE.md, "Census records"): per file
// its rounds, its units' results, its omitted units and the ordered references
// to its stage invocations, and the directory's statement inventory.
// `--shard i/n` splits the files into n dependency-clustered, load-balanced
// shards so n processes split a census and share the stage store; `--wave 1`
// and `--wave 2` separate leaf/mid-layer files from top-level aggregators so
// Wave 2 replays Wave 1's unit store entries. Within any run, files wait for
// in-shard local dependencies before starting.
//   node dev/census.mts [--source-root checkout] [--dir tools] [--files a.mts,…] [--functions f,…] [--wave 1|2] [--shard i/n]
//       [--out dir] [--record file]
//   node dev/census.mts plan [--source-root checkout] [--dir tools] [--shards n]
//   node dev/census.mts report <record.json[,shard.json…]> [--per-function]
//   node dev/census.mts report <before.json[,…]> <after.json[,…]>
//   node dev/census.mts coverage <record.json[,…]> [--per-function] [--sources checkout|commit]
//   node dev/census.mts refusals <record.json[,…]>
//   node dev/census.mts merge <out.json> <shard1.json[,shard2.json…]>
// `report` prints the verified, trusted extern and unverified counts,
// statement coverage, and each stage's cost, CPU time first; with two records
// (each one record or its shards' records), their movement: functions gained
// and lost, timeouts, changed outcomes, each stage's time and statement
// coverage. `coverage` computes statement coverage for a record from the
// sources of its commit (of the checkout for a census of a dirty tree, or by
// `--sources`). `refusals` prints, as JSON, the unverified units grouped by
// the blocker their first refusal names and the source text it refuses, each
// group weighted by its functions' sizes, the heaviest first. The step limit
// is TSCERT_STEP_LIMIT's (`make census` sets 300 s unless it is set), the
// store TSCERT_STAGE_STORE's.
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readdirSync, readFileSync, readlinkSync, renameSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, dirname, join, posix, relative, resolve } from "node:path";
import { close as closeParser, initOmission, openText } from "../tools/fragment-parse.mts";
import { scanFamilySelection } from "../tools/declaration-graph.mts";
import { releaseDeclarationSession } from "../tools/declaration-session.mts";
import { syntax as ts, childrenOf, isTypeAlias } from "../tools/syntax.mts";
import { checkApart, isInitUnitId, RunFailure, invocationLog, memberName, stepTimeoutMs, type CheckProgress,
  type FamilySelectionWire, type UnitResult } from "../pipeline/verify-source.mts";
import { readInvocationLog, startEviction, storeSetting, type AttemptRecord, type Cpu }
  from "../pipeline/stages.mts";
import { memoryLimitBytes, stageNames, type StageName } from "../pipeline/stage-execution.mts";
import { classify, coverageComparison, coverageReport, inventory, type Outcomes, type Unit,
  type UnitScope } from "./statement-coverage.mts";

const repository = resolve(import.meta.dirname, "..");
const sha256 = (text: string): string => createHash("sha256").update(text).digest("hex");

/** A stage name appearing in current or historical census records. */
type RecordedStageName = StageName | "interface-plan" | "module-interface" | "pass";
const recordedStageNames: readonly RecordedStageName[] = [...stageNames, "interface-plan", "module-interface", "pass"];

/** A stage invocation, as the census keeps it after its artifacts and the
 * store's entries are gone. */
type InvocationReference = {
  attempt: string;
  stage: RecordedStageName;
  key: string | null;
  execution: AttemptRecord["execution"];
  limitMs: number | null;
  elapsedMs: number;
  cpu: Cpu;
  /** For a replay, the stored attempt's limit and elapsed time, and the
   * replay's own lookup, validation and materialization. */
  replay: { storedAttempt: string; storedLimitMs: number | null; storedElapsedMs: number; lookupMs: number;
    validationMs: number; materializationMs: number } | null;
};

/** Every identifier a node's subtree spells. */
function identifiers(node: ts.Node, into: Set<string>): Set<string> {
  const visit = (n: ts.Node): void => {
    if (ts.isIdentifier(n)) into.add(n.text);
    n.forEachChild(visit);
  };
  visit(node);
  return into;
}

// ---------------------------------------------------------------------------
// A census file's model: its statements, recursive groups and imports

/** A top-level statement of a census file, for locating a refusal: a
 * function by its name, a statement of the initialization with the names its
 * code mentions and whether it is a constant bound to functions only, an
 * import with the names it binds, or another declaration. */
type Statement = { start: number; end: number } &
  ({ kind: "function"; name: string } | { kind: "init"; mentions: Set<string>; functions: boolean } |
    { kind: "import"; names: string[] } | { kind: "other" });
/** What an import binding names in the census directory: a file and an
 * export, `*` for a namespace, or null where it binds outside the directory. */
type ImportTarget = { file: string; imported: string } | null;
/** A census file read for its units: its statements, its functions' recursive
 * groups by the names their code mentions, its imports, and the modules of
 * the directory it loads. */
export type SourceModel = {
  file: string;
  text: string;
  statements: Statement[];
  functions: Map<string, { mentions: Set<string>; group: string[] }>;
  initMentions: Set<string>;
  hasInit: boolean;
  imports: Map<string, ImportTarget>;
  loads: string[];
  reexports: { name: string; target: ImportTarget }[];
  /** The names its declarations that run nothing bind: types, interfaces, `const` and ambient enums. */
  types: Set<string>;
  /** The values its initialization binds: constants, cells, classes and enums. */
  values: Set<string>;
  /** Top-level `const` bindings initialized to function expressions, which
   * lowering may promote out of module initialization into module functions. */
  constFunctions: Set<string>;
  /** The function its `export default function` declares, if any. */
  defaultFunction: string | null;
  lineStarts: number[];
};

/** Whether a top-level statement runs in the module's initialization: a
 * re-export is a module declaration, which runs nothing. */
function runsInInit(s: ts.Statement): boolean {
  const modifiers = childrenOf(s, "modifiers").map((m) => m.kind);
  const declared = modifiers.includes(ts.SyntaxKind.DeclareKeyword);
  return !(isTypeAlias(s) || ts.isInterfaceDeclaration(s) || ts.isFunctionDeclaration(s) || ts.isImportDeclaration(s) ||
    ts.isEmptyStatement(s) || ((ts.isClassDeclaration(s) || ts.isVariableStatement(s)) && declared) ||
    (ts.isEnumDeclaration(s) && (declared || modifiers.includes(ts.SyntaxKind.ConstKeyword))) ||
    (ts.isExportDeclaration(s) && s.moduleSpecifier !== undefined));
}

export function sourceModel(root: string, file: string): SourceModel {
  const text = readFileSync(join(root, file), "utf8");
  const tree = openText(join(root, file), text);
  const target = (specifier: ts.Expression | undefined, imported: string): ImportTarget => {
    if (!specifier || !ts.isStringLiteral(specifier) || !specifier.text.startsWith(".")) return null;
    const path = resolve(root, specifier.text);
    return dirname(path) === resolve(root) && existsSync(path) ? { file: basename(path), imported } : null;
  };
  const statements: Statement[] = [];
  const imports = new Map<string, ImportTarget>();
  const loads = new Set<string>();
  const reexports: SourceModel["reexports"] = [];
  const functions = new Map<string, { mentions: Set<string>; group: string[] }>();
  const initMentions = new Set<string>();
  const types = new Set<string>();
  const values = new Set<string>();
  const constFunctions = new Set<string>();
  let defaultFunction: string | null = null;
  let hasInit = false;
  for (const s of tree.statements) {
    const span = { start: s.getStart(tree), end: s.end };
    if (ts.isFunctionDeclaration(s) && s.name) {
      statements.push({ ...span, kind: "function", name: s.name.text });
      if (childrenOf(s, "modifiers").some((m) => m.kind === ts.SyntaxKind.DefaultKeyword)) defaultFunction = s.name.text;
      if (s.body) functions.set(s.name.text, { mentions: identifiers(s, new Set()), group: [] });
    } else if (ts.isImportDeclaration(s)) {
      const clause = s.importClause;
      const bindings = clause?.namedBindings;
      const pair = (local: string, imported: string): [string, string] => [local, imported];
      // A type-only import reads no value.
      const typeOnly = clause?.phaseModifier === ts.SyntaxKind.TypeKeyword;
      const names: [string, string][] = typeOnly ? [] : [...(clause?.name ? [pair(clause.name.text, "default")] : []),
        ...(!bindings ? [] : ts.isNamedImports(bindings)
          ? bindings.elements.filter((e) => !e.isTypeOnly).map((e) => pair(e.name.text, (e.propertyName ?? e.name).text))
          : [pair(bindings.name.text, "*")])];
      for (const [local, imported] of names) imports.set(local, target(s.moduleSpecifier, imported));
      // A type-only import is erased at run time and loads no module.
      const loaded = (!typeOnly && (!clause || names.length > 0)) ? target(s.moduleSpecifier, "*") : null;
      if (loaded) loads.add(loaded.file);
      statements.push({ ...span, kind: "import", names: names.map(([n]) => n) });
    } else if (ts.isExportDeclaration(s) && s.moduleSpecifier) {
      const clause = s.exportClause;
      const runtimeExport = !s.isTypeOnly && (!clause || !ts.isNamedExports(clause) || clause.elements.some((e) => !e.isTypeOnly));
      const loaded = runtimeExport ? target(s.moduleSpecifier, "*") : null;
      if (loaded) loads.add(loaded.file);
      if (!s.isTypeOnly) {
        if (!clause) reexports.push({ name: "*", target: loaded });
        else if (ts.isNamedExports(clause)) {
          for (const e of clause.elements)
            if (!e.isTypeOnly) reexports.push({ name: e.name.text, target: target(s.moduleSpecifier, (e.propertyName ?? e.name).text) });
        } else reexports.push({ name: clause.name.text, target: loaded });
      }
      // A module declaration, no step: its module loads before this one runs.
      statements.push({ ...span, kind: "other" });
    } else if ((isTypeAlias(s) || ts.isInterfaceDeclaration(s) || ts.isEnumDeclaration(s)) && !runsInInit(s)) {
      types.add(s.name.text);
      statements.push({ ...span, kind: "other" });
    } else if (runsInInit(s)) {
      hasInit = true;
      const mentions = identifiers(s, new Set());
      for (const m of mentions) initMentions.add(m);
      const isConstFn = functionConstant(s);
      if (ts.isVariableStatement(s)) {
        for (const d of s.declarationList.declarations) {
          for (const n of identifiers(d.name, new Set())) values.add(n);
          if (isConstFn && ts.isIdentifier(d.name)) constFunctions.add(d.name.text);
        }
      }
      if ((ts.isClassDeclaration(s) || ts.isEnumDeclaration(s)) && s.name) values.add(s.name.text);
      statements.push({ ...span, kind: "init", mentions, functions: isConstFn });
    } else statements.push({ ...span, kind: "other" });
  }
  // Recursive groups: functions that reach each other by the names their code mentions.
  const reach = new Map<string, Set<string>>();
  for (const name of functions.keys()) {
    const seen = new Set<string>();
    for (let work = [name], next = work.pop(); next !== undefined; next = work.pop())
      for (const m of functions.get(next)?.mentions ?? [])
        if (functions.has(m) && !seen.has(m)) {
          seen.add(m);
          work.push(m);
        }
    reach.set(name, seen);
  }
  for (const [name, f] of functions)
    f.group = [...functions.keys()].filter((g) => g === name || (reach.get(name)?.has(g) && reach.get(g)?.has(name)));
  const lineStarts = [0];
  for (let i = 0; i < text.length; i++) if (text[i] === "\n") lineStarts.push(i + 1);
  return { file, text, statements, functions, initMentions, hasInit, imports, loads: [...loads], reexports, types,
    values, constFunctions, defaultFunction, lineStarts };
}

/** Whether a statement is a constant whose every initializer is a function
 * expression, through parentheses: it runs nothing, and the parser reads an
 * omitted one at its functions' signatures. */
function functionConstant(s: ts.Statement): boolean {
  const functionValue = (e: ts.Expression | undefined): boolean =>
    !!e && (ts.isParenthesizedExpression(e) ? functionValue(e.expression) : ts.isArrowFunction(e) || ts.isFunctionExpression(e));
  return ts.isVariableStatement(s) && !!(s.declarationList.flags & ts.NodeFlags.Const) &&
    s.declarationList.declarations.every((d) => ts.isIdentifier(d.name) && functionValue(d.initializer));
}

/** The omission a unit's refusal located in a constant of the initialization
 * bound to functions makes: that statement, a function of its own. */
function functionOmission(m: SourceModel, detail: string): string | null {
  const span = /at \[(\d+),(\d+)\)/.exec(detail);
  if (!span) return null;
  const at = Number(span[1]);
  const s = m.statements.find((x) => x.start <= at && at < x.end);
  return s && s.kind === "init" && s.functions ? `${initOmission}@${s.start}` : null;
}

/** The omissions a refusal located in a census file makes: the function
 * whose code holds it, with its recursive group; the statement of the
 * initialization holding it; for an import, every function, with its
 * recursive group, and every statement of the initialization mentioning its
 * bindings. Empty where the refusal names no place, or one no unit owns. */
function omissionsFor(m: SourceModel, detail: string): string[] {
  const span = /at \[(\d+),(\d+)\)/.exec(detail);
  const line = /\(line (\d+), col (\d+)\)/.exec(detail);
  const at = span ? Number(span[1]) : line ? (m.lineStarts[Number(line[1]) - 1] ?? 0) + Number(line[2]) - 1 : null;
  if (at === null) return [];
  const s = m.statements.find((x) => x.start <= at && at < x.end);
  if (!s) return [];
  if (s.kind === "function") return m.functions.get(s.name)?.group ?? [];
  if (s.kind === "init") return [`${initOmission}@${s.start}`];
  if (s.kind === "import")
    return [...new Set([...m.functions].flatMap(([, f]) => s.names.some((n) => f.mentions.has(n)) ? f.group : [])),
      ...m.statements.flatMap((x) => x.kind === "init" && s.names.some((n) => x.mentions.has(n))
        ? [`${initOmission}@${x.start}`] : [])];
  return [];
}

/** A node of the census's dependency closure: a file and a function's name,
 * `initOmission`, or a module run's identity. */
type NodeKey = string;
const nodeKey = (file: string, name: string): NodeKey => `${file}#${name}`;

/** Where an import binding of a census file leads: a function of the
 * directory, the initialization of the module that binds it, or nothing
 * outside the directory or for a type; `unresolved` where a re-export cannot
 * be followed. */
function importNodes(models: (file: string) => SourceModel, t: ImportTarget, depth: number = 0): NodeKey[] | "unresolved" {
  if (t === null) return [];
  const m = models(t.file);
  const init = [nodeKey(m.file, initOmission)];
  if (depth > 8) return "unresolved";
  // A namespace: every function and the initialization, and every re-exported binding.
  if (t.imported === "*") {
    const out = [...[...m.functions.keys()].map((f) => nodeKey(m.file, f)), ...init];
    for (const r of m.reexports) {
      if (r.target === null) continue;
      const nodes = importNodes(models, r.name === "*" ? r.target : r.target, depth + 1);
      if (nodes === "unresolved") return "unresolved";
      out.push(...nodes);
    }
    return out;
  }
  if (t.imported === "default" && !m.reexports.some((r) => r.name === "default"))
    return m.defaultFunction !== null ? [nodeKey(m.file, m.defaultFunction)] : init;
  if (m.functions.has(t.imported)) return [nodeKey(m.file, t.imported)];
  if (m.types.has(t.imported)) return [];
  if (m.values.has(t.imported)) return init;
  const re = m.reexports.find((r) => r.name === t.imported) ?? null;
  if (re) return importNodes(models, re.target, depth + 1);
  // A binding a star re-export may bind, or one the census cannot place.
  return "unresolved";
}

/** The nodes the census adds to a unit's own dependencies: its file's
 * initialization, the same-file functions its code names, the units its code
 * reaches through imports, and, for the
 * initialization, the initialization of every census module it loads. */
function censusEdges(models: (file: string) => SourceModel, m: SourceModel, name: string): NodeKey[] | "unresolved" {
  const out = new Set<NodeKey>();
  if (name !== initOmission) out.add(nodeKey(m.file, initOmission));
  const mentions = name === initOmission ? m.initMentions
    : new Set((m.functions.get(name)?.group ?? []).flatMap((g) => [...(m.functions.get(g)?.mentions ?? [])]));
  // The same-file functions its code names, an omitted one included, which the check reads at its signature.
  for (const f of m.functions.keys()) if (mentions.has(f)) out.add(nodeKey(m.file, f));
  for (const [local, t] of m.imports)
    if (mentions.has(local)) {
      const nodes = importNodes(models, t);
      if (nodes === "unresolved") return "unresolved";
      for (const n of nodes) out.add(n);
    }
  if (name === initOmission) for (const l of m.loads) out.add(nodeKey(l, initOmission));
  out.delete(nodeKey(m.file, name));
  return [...out];
}

// ---------------------------------------------------------------------------
// The census record

/** A unit's own result, as a census record keeps it. */
type OwnResult = { status: string; phase: string; detail: string };
/** A census file as its checks give it: the rounds that omitted units, each
 * with the refusal that did; every omission of its last check with its
 * refusal; the front's refusal of every unit left, or the units' results;
 * the stage invocations of every round; and, per function and for the
 * initialization (`initOmission`), its recursive group and the nodes the
 * census adds to its unit's own dependencies. */
/** The declared-function counts of a file run (matching `functionRows` and
 * `summary`, with promoted top-level `const` functions folded into
 * initialization): verified, rejected (checked and refused) and omitted. */
function fileFunctionCounts(run: FileRun, omitted: ReadonlyMap<string, OwnResult>,
    selectedFunctions: readonly string[] | null = null): { verified: number; rejected: number; omitted: number } {
  const single = new Map([[run.file, run]]);
  let verified = 0, rejected = 0, omittedCount = 0;
  for (const { name } of run.model) {
    if (name === initOmission || (selectedFunctions && !selectedFunctions.includes(name))) continue;
    if (omitted.has(name)) { omittedCount++; continue; }
    const own = ownResult(single, run.file, name)?.own ?? null;
    if (own?.status === "verified") verified++;
    else rejected++;
  }
  return { verified, rejected, omitted: omittedCount };
}
/** A file's progress line: its declared functions, each verified, rejected
 * (its unit checked and refused) or omitted (refused before its unit's
 * check), and its initialization (promoted `const` functions included),
 * accepted or rejected, with the statements left out of it. */
function progress(run: FileRun, omitted: Map<string, OwnResult>, selectedFunctions: readonly string[] | null = null): string {
  if (run.front) return `refused: ${run.front.detail.slice(0, 100)}`;
  const { verified, rejected, omitted: omittedFunctions } = fileFunctionCounts(run, omitted, selectedFunctions);
  const statements = [...omitted.keys()].filter((k) => k.startsWith(`${initOmission}@`)).length;
  const initOwn = run.initCode || run.units.some((u) => !run.model.some((m) => u.members.some((mem) => memberName(mem) === m.name)))
    ? ownResult(new Map([[run.file, run]]), run.file, initOmission)?.own ?? null
    : null;
  return `${verified} of ${verified + rejected + omittedFunctions} functions verified` +
    (rejected ? `, ${rejected} rejected` : "") + (omittedFunctions ? `, ${omittedFunctions} omitted` : "") +
    (initOwn ? `; initialization ${initOwn.status === "verified" ? "accepted" : "rejected"}` : "") +
    (statements ? `, ${statements} statement${statements === 1 ? "" : "s"} left out` : "");
}
export type FileRun = {
  file: string;
  sourceSha256: string;
  rounds: { omitted: string[]; refusal: OwnResult }[];
  omitted: { name: string; refusal: OwnResult }[];
  front: OwnResult | null;
  units: UnitResult[];
  invocations: InvocationReference[];
  /** Whether the module's initialization runs any statement: one that runs
   * none is accepted with nothing to check. */
  initCode: boolean;
  model: { name: string; group: string[]; edges: NodeKey[] | "unresolved" }[];
};
type CensusRecord = {
  verifierCommit: string;
  source: { commit: string; dirty: boolean; directory: string; files: string[] | null; functions: string[] | null };
  policy: { store: string; stepLimitMs: number; memoryLimitBytes: number; shard: [number, number] | null };
  started: string;
  elapsedMs: number;
  files: FileRun[];
  /** The statements of the census's files, and each file's source hash. */
  inventory: { files: { file: string; sourceSha256: string }[]; units: Unit[] };
};

/** A unit's own result in a census: an omission's refusal, the front's, or
 * its check's; null where no run of the record covers it. */
function ownResult(runs: ReadonlyMap<string, FileRun>, file: string, name: string):
    { unit: string; own: OwnResult; depends: NodeKey[] } | null {
  const run = runs.get(file);
  if (!run) return null;
  const omitted = run.omitted.find((o) => o.name === name || (name === initOmission && o.name.startsWith(`${initOmission}@`)));
  if (omitted) return { unit: name, own: omitted.refusal, depends: [] };
  if (run.front) return { unit: name, own: run.front, depends: [] };
  const matchingUnits = run.units.filter((x) => x.unit === name || x.members.some((mem) => memberName(mem) === name));
  const u = name === initOmission
    ? (matchingUnits.find((x) => x.status !== "verified") ?? matchingUnits[0])
    : matchingUnits[0];
  const modelNames = name === initOmission ? new Set(run.model.map((x) => x.name)) : null;
  const promotedInitUnits = modelNames
    ? run.units.filter((x) => !x.members.some((mem) => isInitUnitId(mem) || modelNames.has(memberName(mem))))
    : [];
  const promotedDeps = promotedInitUnits.flatMap((p) => p.members.map((m) => nodeKey(file, memberName(m))));
  if (!u && name === initOmission && !run.initCode) {
    const failed = promotedInitUnits.find((p) => p.status !== "verified");
    return failed
      ? { unit: failed.unit, own: { status: failed.status, phase: failed.phase, detail: failed.detail }, depends: promotedDeps }
      : { unit: name, own: { status: "verified", phase: "-", detail: "" }, depends: promotedDeps };
  }
  if (!u) return null;
  const toNode = (d: string): NodeKey => {
    if (!d.startsWith("module:")) return nodeKey(file, memberName(d));
    if (run.units.some((x) => x.unit === d)) return nodeKey(file, d);
    const rest = d.slice("module:".length);
    const hash = rest.indexOf("#");
    if (hash === -1) return nodeKey(posix.normalize(rest), initOmission);
    const targetFile = posix.normalize(rest.slice(0, hash));
    const targetName = memberName(rest.slice(hash + 1));
    const targetRun = runs.get(targetFile);
    if (targetRun && targetName !== initOmission && !targetRun.model.some((x) => x.name === targetName) &&
        !targetRun.omitted.some((o) => o.name === targetName) &&
        !targetRun.units.some((x) => x.unit === targetName || x.members.some((m) => memberName(m) === targetName)))
      return nodeKey(targetFile, initOmission);
    return nodeKey(targetFile, targetName);
  };
  const selfNode = nodeKey(file, name);
  const rawDepends = name === initOmission
    ? [...new Set(matchingUnits.flatMap((x) => x.depends.map(toNode)))].filter((d) => d !== selfNode)
    : u.depends.map(toNode);
  const depends = [...rawDepends];
  if (promotedDeps.length > 0) depends.push(...promotedDeps);
  return { unit: u.unit, own: { status: u.status, phase: u.phase, detail: u.detail }, depends };
}

/** Audited trusted extern wrappers of `tools/` (docs/SOURCE-REWRITES.md,
 * "Trusted extern wrappers"): their implementations lie outside the verified
 * fragment by design, while callers verify against their audited external
 * contracts. Reported in their own `trusted extern` bucket, neither verified
 * nor unverified. */
const trustedExternWrappers: ReadonlySet<string> = new Set([
  "child-output.mts",
  "client-prototype.mts",
  "extern-runtime.mts",
  "module-hooks.mts",
]);
const isTrustedExtern = (directory: string, file: string): boolean =>
  directory === "tools" && trustedExternWrappers.has(file);
const trustedExternOutcome: OwnResult = { status: "trusted-extern", phase: "-", detail: "" };

/** Each census function of a census's files: whether it lives in a trusted
 * extern wrapper, and its own verification result. */
type FunctionRow = { file: string; fn: string; trustedExtern: boolean; own: OwnResult | null };
function functionRows(census: Census): FunctionRow[] {
  const rows: FunctionRow[] = [];
  for (const run of census.runs.values()) {
    const extern = isTrustedExtern(census.source.directory, run.file);
    for (const { name } of run.model) {
      if (name === initOmission || (census.source.functions && !census.source.functions.includes(name))) continue;
      const own = extern ? trustedExternOutcome : ownResult(census.runs, run.file, name)?.own ?? null;
      rows.push({ file: run.file, fn: name, trustedExtern: extern, own });
    }
  }
  return rows.sort((a, b) => a.file.localeCompare(b.file) || a.fn.localeCompare(b.fn));
}
const isVerified = (r: FunctionRow): boolean => !r.trustedExtern && r.own?.status === "verified";

/** The outcome classifying a function's statements, or the initialization's. */
function outcomes(census: Census, rows: readonly FunctionRow[]): Outcomes {
  const byFunction = new Map(rows.map((r) => [`${r.file}#${r.fn}`, r]));
  return (file, owner) => {
    if (isTrustedExtern(census.source.directory, file)) return trustedExternOutcome;
    if (owner !== initOmission) return byFunction.get(`${file}#${owner}`)?.own ?? null;
    return ownResult(census.runs, file, initOmission)?.own ?? null;
  };
}

// ---------------------------------------------------------------------------
// The census's directory

/** Write `text` at `path` unless it holds it already, by rename: a process
 * sharing the directory reads the old file or the new one, never a part. */
function writeStable(path: string, text: string): void {
  if (existsSync(path) && readFileSync(path, "utf8") === text) return;
  const temporary = `${path}.${process.pid}.tmp`;
  writeFileSync(temporary, text);
  renameSync(temporary, path);
}

/** Copy the source checkout's tools, selected directory and local imports.
 * Use the verifier's tools installation so its reviewed host contracts
 * apply to the same package paths in the census project. */
export function prepare(out: string, directory: string, sourceRoot: string = repository): void {
  const copy = (from: string, to: string, select: (name: string) => boolean): void => {
    mkdirSync(to, { recursive: true });
    const names = new Set(readdirSync(from).filter(select).sort());
    for (const name of readdirSync(to).filter(select))
      if (!names.has(name)) rmSync(join(to, name), { force: true });
    for (const name of names)
      writeStable(join(to, name), readFileSync(join(from, name), "utf8"));
  };
  copy(join(sourceRoot, "tools"), join(out, "tools"),
    (n) => n.endsWith(".mts") || n.endsWith(".d.ts") || n === "tsconfig.json");
  const installation = join(out, "tools", "node_modules");
  const verifierInstallation = join(repository, "tools", "node_modules");
  if (!existsSync(installation)) {
    try {
      symlinkSync(verifierInstallation, installation);
    } catch (error) {
      if (!(error instanceof Error && "code" in error && error.code === "EEXIST")) throw error;
    }
  }
  if (sourceRoot !== repository && readlinkSync(installation) !== verifierInstallation)
    throw new Error(`Choose a census output directory that uses the dependencies at ${verifierInstallation}`);
  if (directory !== "tools") copy(join(sourceRoot, directory), join(out, directory), (n) => n.endsWith(".mts"));
  const seen = new Set<string>();
  const work = [...new Set(["tools", directory])].flatMap((dir) =>
    readdirSync(join(sourceRoot, dir)).filter((n) => n.endsWith(".mts") || n.endsWith(".d.ts"))
      .map((n) => join(sourceRoot, dir, n)));
  for (let path = work.pop(); path !== undefined; path = work.pop()) {
    if (seen.has(path)) continue;
    seen.add(path);
    const text = readFileSync(path, "utf8");
    const target = join(out, relative(sourceRoot, path));
    mkdirSync(dirname(target), { recursive: true });
    writeStable(target, text);
    const from = dirname(path);
    const add = (specifier: ts.Node | undefined): void => {
      if (specifier && ts.isStringLiteral(specifier) && specifier.text.startsWith("."))
        work.push(resolve(from, specifier.text));
    };
    const visit = (node: ts.Node): void => {
      if (ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) add(node.moduleSpecifier);
      if (ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword) add(node.arguments[0]);
      if (ts.isImportTypeNode(node) && ts.isLiteralTypeNode(node.argument)) add(node.argument.literal);
      node.forEachChild(visit);
    };
    visit(openText(path, text));
  }
}

// ---------------------------------------------------------------------------
// Running

/** A census option's value. */
function option(args: string[], name: string): string | null {
  const at = args.indexOf(name);
  if (at < 0) return null;
  const value = args[at + 1];
  if (value === undefined) throw Error(`${name} needs a value`);
  args.splice(at, 2);
  return value;
}

function reference(r: AttemptRecord): InvocationReference {
  return {
    attempt: r.attempt, stage: r.stage, key: r.key, execution: r.execution, limitMs: r.limitMs, elapsedMs: r.elapsedMs,
    cpu: r.cpu,
    replay: r.replay && { storedAttempt: r.replay.stored.attempt, storedLimitMs: r.replay.stored.limitMs,
      storedElapsedMs: r.replay.stored.elapsedMs,
      lookupMs: r.replay.lookupMs, validationMs: r.replay.validationMs, materializationMs: r.replay.materializationMs },
  };
}

/** A file checked by units, round by round: a refusal located in a unit
 * omits it, and the file is checked again. */
export async function runFile(root: string, project: string, models: (file: string) => SourceModel, m: SourceModel,
    select: string[], omitted: Map<string, OwnResult>, onProgress?: CheckProgress,
    selection?: FamilySelectionWire): Promise<FileRun> {
  const rounds: FileRun["rounds"] = [];
  const invocations: InvocationReference[] = [];
  const model = [...m.functions.keys(), initOmission].map((name) =>
    ({ name, group: name === initOmission ? [name] : m.functions.get(name)?.group ?? [name],
      edges: censusEdges(models, m, name) }));
  const done = (front: OwnResult | null, units: UnitResult[]): FileRun =>
    ({ file: m.file, sourceSha256: sha256(m.text), rounds, front, units, invocations, model,
      initCode: m.hasInit && (front !== null || !select.includes(initOmission) || units.some((u) => u.members.some(isInitUnitId))),
      omitted: [...omitted].map(([name, refusal]) => ({ name, refusal })) });
  for (;;) {
    let outcome: OwnResult & { units: UnitResult[] | null };
    try {
      using o = await checkApart(join(root, m.file), project, false, undefined, true,
        { omitted: [...omitted.keys()], select, ...(selection ? { selection } : {}) }, onProgress);
      invocations.push(...readInvocationLog(join(o.artifacts, invocationLog)).map(reference));
      outcome = { status: o.status, phase: o.phase, detail: o.status === "verified" ? "" : o.detail.split("\n")[0] ?? "",
        units: o.units ?? null };
    } catch (error) {
      if (error instanceof RunFailure) invocations.push(...error.invocations.map(reference));
      outcome = { status: "error", phase: "-", detail: String(error).split("\n")[0] ?? "", units: null };
    }
    if (outcome.units !== null) {
      // A unit refused inside a constant bound to functions: that constant is
      // omitted as a function would be, and the file checked again.
      const located = new Map<string, OwnResult>();
      for (const u of outcome.units) {
        const n = u.status === "verified" ? null : functionOmission(m, u.detail);
        if (n !== null && !omitted.has(n) && !located.has(n))
          located.set(n, { status: u.status, phase: u.phase, detail: u.detail.split("\n")[0] ?? "" });
      }
      if (located.size === 0) return done(null, outcome.units);
      for (const [n, refusal] of located) {
        omitted.set(n, refusal);
        rounds.push({ omitted: [n], refusal });
      }
      continue;
    }
    const refusal = { status: outcome.status, phase: outcome.phase, detail: outcome.detail };
    // A file whose every unit is omitted has nothing left to check.
    if (outcome.detail.includes("no functions in file")) return done(null, []);
    const next = outcome.status === "error" ? [] : omissionsFor(m, outcome.detail).filter((n) => !omitted.has(n));
    // A file refused before any unit's verdict (its worker's preparation
    // over its limit, or refused): each selected unit recorded, the file's
    // refusal as the reason it has no verdict.
    if (next.length === 0) return done(refusal, model.filter((u) => select.includes(u.name) && !omitted.has(u.name) &&
        (u.name !== initOmission || m.hasInit)).map((u): UnitResult => ({
      unit: u.name, members: u.group,
      status: outcome.status === "unverified" || outcome.status === "exhausted" ? outcome.status : "error",
      phase: "check", detail: `no verdict: the file was refused before its units' checks: ${outcome.detail}`, depends: [] })));
    for (const n of next) omitted.set(n, refusal);
    rounds.push({ omitted: next, refusal });
  }
}

/** Measured incremental per-file CPU seconds on the pinned `tools/` corpus
 * (deduplicated across shared unit entries, PR #453 census baseline). Unknown
 * files fall back to a size-based estimate so the planner stays general. */
const predictedCpuHints: Readonly<Record<string, number>> = {
  "declaration-graph.mts": 1160,
  "library-modules.mts": 1124,
  "fragment-expressions.mts": 683,
  "fragment-parse.mts": 574,
  "fragment-classes.mts": 502,
  "written-applications.mts": 471,
  "fragment-statements.mts": 369,
  "type-term.mts": 301,
  "fragment-support.mts": 240,
  "computed-types.mts": 226,
  "library-globals.mts": 197,
  "array-prototype.mts": 190,
  "family-activation.mts": 96,
  "syntax.mts": 95,
  "unchecked.mts": 94,
  "bound-annotations.mts": 83,
  "type-probe.mts": 75,
  "declaration-session.mts": 68,
  "compiler-channel.mts": 64,
  "namespace-members.mts": 43,
  "shadow-contracts.mts": 41,
  "diagnostic.mts": 40,
  "named-record.mts": 35,
  "fragment-parts.mts": 35,
  "intrinsics.mts": 34,
  "host-families.mts": 33,
  "type-graph.mts": 27,
  "library-types.mts": 25,
  "claim-text.mts": 19,
  "compiler-api.mts": 19,
  "guard-closure.mts": 18,
  "regexp.mts": 16,
  "diagnostic-view.mts": 16,
  "fragment-guards.mts": 15,
  "files.mts": 12,
  "fact-text.mts": 12,
  "calculus.mts": 12,
};

function predictedWeight(m: SourceModel, directory: string): number {
  if (isTrustedExtern(directory, m.file)) return 1;
  const hinted = predictedCpuHints[m.file];
  if (hinted !== undefined) return hinted;
  return Math.max(2, m.functions.size * 3 + (m.hasInit ? 5 : 0));
}

/** Deterministic topological ordering (dependencies before dependents),
 * breaking any cycle in lexicographic order. */
function topoOrder(files: readonly string[], depsOf: ReadonlyMap<string, readonly string[]>): string[] {
  const present = new Set(files);
  const state = new Map<string, 1 | 2>();
  const out: string[] = [];
  const visit = (f: string): void => {
    if (state.has(f)) return;
    state.set(f, 1);
    for (const d of depsOf.get(f) ?? []) if (present.has(d)) visit(d);
    state.set(f, 2);
    out.push(f);
  };
  for (const f of [...files].sort()) visit(f);
  return out;
}

/** Partition a directory's files into Wave 1 (balanced, dependency-clustered
 * shards) and Wave 2 (top-level aggregators whose transitive import closure
 * covers at least a third of the directory, run after Wave 1 so they replay
 * Wave 1's unit store entries). */
function planShards(
  all: readonly string[],
  models: (file: string) => SourceModel,
  directory: string,
  shardCount: number,
  splitWaves: boolean,
): { wave1: string[][]; wave2: string[]; weights: Map<string, number> } {
  const allSet = new Set(all);
  const directDeps = new Map<string, string[]>();
  const weights = new Map<string, number>();
  for (const f of all) {
    const m = models(f);
    directDeps.set(f, m.loads.filter((d) => d !== f && allSet.has(d)).sort());
    weights.set(f, predictedWeight(m, directory));
  }
  const transDeps = new Map<string, Set<string>>();
  const reach = (f: string): Set<string> => {
    const cached = transDeps.get(f);
    if (cached !== undefined) return cached;
    const seen = new Set<string>();
    const stack = [...(directDeps.get(f) ?? [])];
    while (stack.length > 0) {
      const next = stack.pop();
      if (next === undefined || seen.has(next)) continue;
      seen.add(next);
      for (const d of directDeps.get(next) ?? []) if (!seen.has(d)) stack.push(d);
    }
    transDeps.set(f, seen);
    return seen;
  };
  for (const f of all) reach(f);

  const aggregatorThreshold = Math.max(20, Math.floor(all.length * 0.4));
  const wave2Set = new Set<string>(
    splitWaves ? all.filter((f) => (transDeps.get(f)?.size ?? 0) >= aggregatorThreshold) : [],
  );
  // Keep every aggregator's dependents in Wave 2 as well so Wave 1 never pulls
  // an aggregator in as an imported module.
  if (wave2Set.size > 0) {
    for (const f of all) {
      const deps = transDeps.get(f);
      if (deps !== undefined && [...wave2Set].some((a) => deps.has(a))) wave2Set.add(f);
    }
  }
  const wave2 = topoOrder([...wave2Set], directDeps);
  const pool = all.filter((f) => !wave2Set.has(f));
  const poolSet = new Set(pool);

  // Cluster consumers with heavy Wave-1 producers so expensive modules such as
  // `library-modules.mts` execute once instead of across multiple shards.
  const parent = new Map<string, string>(pool.map((f) => [f, f]));
  const find = (x: string): string => {
    let r = x;
    while (parent.get(r) !== r) r = parent.get(r) ?? r;
    let cur = x;
    while (cur !== r) {
      const next = parent.get(cur) ?? r;
      parent.set(cur, r);
      cur = next;
    }
    return r;
  };
  const unite = (a: string, b: string): void => {
    const ra = find(a), rb = find(b);
    if (ra !== rb) parent.set(rb, ra);
  };
  for (const f of pool) {
    const fw = weights.get(f) ?? 0;
    const poolDeps = [...(transDeps.get(f) ?? [])].filter((d) => poolSet.has(d));
    // Any consumer of a very heavy producer (>= 400s) co-locates with it.
    const heavy = poolDeps.filter((d) => (weights.get(d) ?? 0) >= 400)
      .sort((a, b) => (weights.get(b) ?? 0) - (weights.get(a) ?? 0) || a.localeCompare(b));
    if (heavy[0] !== undefined && fw < 400) {
      unite(heavy[0], f);
      continue;
    }
    // Small consumers (< 80s) co-locate with their heaviest medium-heavy direct
    // dependency (>= 150s) to maximize unit-store replay.
    if (fw < 80) {
      const med = (directDeps.get(f) ?? []).filter((d) => poolSet.has(d) && (weights.get(d) ?? 0) >= 150)
        .sort((a, b) => (weights.get(b) ?? 0) - (weights.get(a) ?? 0) || a.localeCompare(b));
      if (med[0] !== undefined) unite(med[0], f);
    }
  }

  const clusterMap = new Map<string, string[]>();
  for (const f of pool) {
    const root = find(f);
    const list = clusterMap.get(root) ?? [];
    list.push(f);
    clusterMap.set(root, list);
  }
  const clusters = [...clusterMap.values()].map((members) => {
    const ordered = topoOrder(members, directDeps);
    const weight = ordered.reduce((s, f) => s + (weights.get(f) ?? 0), 0);
    const deps = new Set<string>();
    for (const f of ordered) for (const d of transDeps.get(f) ?? []) if (poolSet.has(d)) deps.add(d);
    return { members: ordered, weight, deps };
  }).sort((a, b) => b.weight - a.weight || (a.members[0] ?? "").localeCompare(b.members[0] ?? ""));

  const n = Math.max(1, shardCount);
  const bins: { files: string[]; weight: number; present: Set<string> }[] =
    Array.from({ length: n }, () => ({ files: [], weight: 0, present: new Set<string>() }));
  for (const c of clusters) {
    // Pick the lightest bin; among bins within 10% of the minimum load, prefer
    // the one sharing the most dependencies with this cluster.
    let minW = Infinity;
    for (const b of bins) if (b.weight < minW) minW = b.weight;
    const slack = Math.max(30, minW * 0.1);
    let best = bins[0];
    if (best === undefined) continue;
    let bestOverlap = -1;
    let bestWeight = Infinity;
    for (const b of bins) {
      if (b.weight > minW + slack) continue;
      let overlap = 0;
      for (const d of c.deps) if (b.present.has(d)) overlap += weights.get(d) ?? 1;
      if (overlap > bestOverlap || (overlap === bestOverlap && b.weight < bestWeight)) {
        best = b;
        bestOverlap = overlap;
        bestWeight = b.weight;
      }
    }
    for (const f of c.members) {
      best.files.push(f);
      best.present.add(f);
    }
    best.weight += c.weight;
  }
  const wave1 = bins.map((b) => topoOrder(b.files, directDeps));
  return { wave1, wave2, weights };
}

async function census(args: string[]): Promise<void> {
  startEviction();
  const sourceRoot = resolve(option(args, "--source-root") ?? repository);
  const directory = option(args, "--dir") ?? "tools";
  const files = option(args, "--files")?.split(",") ?? null;
  const functions = option(args, "--functions")?.split(",") ?? null;
  const waveText = option(args, "--wave");
  const wave: 1 | 2 | null = waveText === null ? null : waveText === "1" ? 1 : waveText === "2" ? 2 : null;
  if (waveText !== null && wave === null) throw Error(`--wave takes 1 or 2: ${waveText}`);
  const shardText = option(args, "--shard");
  const shard = shardText === null ? null : /^(\d+)\/(\d+)$/.exec(shardText);
  if (shardText !== null && (!shard || Number(shard[1]) < 1 || Number(shard[1]) > Number(shard[2])))
    throw Error(`--shard takes i/n with 1 ≤ i ≤ n: ${shardText}`);
  const shardPart: [number, number] | null = shard ? [Number(shard[1]), Number(shard[2])] : null;
  const outKey = sourceRoot === repository ? repository : JSON.stringify([repository, sourceRoot]);
  const out = resolve(option(args, "--out") ?? join(tmpdir(), "tscert-census", sha256(outKey).slice(0, 12), directory));
  const verifierCommit = execFileSync("git", ["-C", repository, "rev-parse", "HEAD"], { encoding: "utf8" }).trim();
  const commit = sourceRoot === repository ? verifierCommit :
    execFileSync("git", ["-C", sourceRoot, "rev-parse", "HEAD"], { encoding: "utf8" }).trim();
  const dirty = execFileSync("git", ["-C", sourceRoot, "status", "--porcelain", "--", "tools", directory, "pipeline"],
    { encoding: "utf8" }).trim() !== "";
  const recordPath = resolve(option(args, "--record") ??
    join(out, "..", `census-${directory}-${verifierCommit.slice(0, 12)}-${new Date().toISOString().replace(/[:.]/g, "-")}${
      shardPart ? `-${shardPart[0]}-of-${shardPart[1]}` : ""}.json`));
  // `--shallow` is accepted as a no-op for backwards compatibility.
  const rest = args.filter((a) => a !== "--shallow");
  if (rest.length) throw Error(`unknown arguments: ${rest.join(" ")}`);
  const started = performance.now();
  prepare(out, directory, sourceRoot);
  const root = join(out, directory);
  const project = join(out, "tools");
  const cache = new Map<string, SourceModel>();
  const models = (file: string): SourceModel => {
    const known = cache.get(file);
    if (known) return known;
    const m = sourceModel(root, file);
    cache.set(file, m);
    return m;
  };
  const all = readdirSync(root).filter((f) => f.endsWith(".mts")).sort();
  // One directory-wide host-family tag selection across all files (and shards)
  // so every module and importer shares one residual and hits the pass slice
  // cache (HOST-FAMILIES.md, "The run's selection").
  let familySelection: FamilySelectionWire | undefined;
  try {
    const scanned = scanFamilySelection(all.map((f) => join(root, f)), join(project, "tsconfig.json"));
    if (scanned.size > 0) {
      const wire: Record<string, readonly (string | number)[]> = {};
      for (const [marker, tags] of scanned) wire[marker] = tags;
      familySelection = wire;
    }
  } finally {
    releaseDeclarationSession();
  }
  let chosen: string[];
  if (files !== null) {
    chosen = all.filter((f) => files.includes(f));
    if (shardPart !== null) {
      const plan = planShards(chosen, models, directory, shardPart[1], false);
      chosen = plan.wave1[shardPart[0] - 1] ?? [];
    }
  } else if (wave === 1) {
    const plan = planShards(all, models, directory, shardPart ? shardPart[1] : 1, true);
    chosen = shardPart ? (plan.wave1[shardPart[0] - 1] ?? []) : plan.wave1.flat();
  } else if (wave === 2) {
    const plan = planShards(all, models, directory, 1, true);
    chosen = shardPart
      ? plan.wave2.filter((_, i) => i % shardPart[1] === shardPart[0] - 1)
      : plan.wave2;
  } else if (shardPart !== null) {
    const plan = planShards(all, models, directory, shardPart[1], false);
    chosen = plan.wave1[shardPart[0] - 1] ?? [];
  } else {
    chosen = all;
  }
  const want = new Map<string, Set<string>>();
  const add = (file: string, name: string): boolean => {
    const set = want.get(file) ?? new Set<string>();
    want.set(file, set);
    if (set.has(name)) return false;
    set.add(name);
    return true;
  };
  const runs = new Map<string, FileRun>();
  const trustedExternFiles: string[] = [];
  for (const file of chosen) {
    const m = models(file);
    if (isTrustedExtern(directory, file)) {
      trustedExternFiles.push(file);
      runs.set(file, {
        file: m.file,
        sourceSha256: sha256(m.text),
        rounds: [],
        omitted: [],
        front: null,
        units: [],
        invocations: [],
        initCode: m.hasInit,
        model: [...m.functions.keys(), initOmission].map((name) =>
          ({ name, group: name === initOmission ? [name] : m.functions.get(name)?.group ?? [name],
            edges: censusEdges(models, m, name) })),
      });
      continue;
    }
    for (const fn of m.functions.keys()) if (!functions || functions.includes(fn)) add(file, fn);
    if (!functions && (m.hasInit || m.functions.size === 0)) add(file, initOmission);
  }
  const omissions = new Map<string, Map<string, OwnResult>>();
  // The statement inventory, read once; the record, written after checking.
  const units: Unit[] = [];
  const fileHashes: { file: string; sourceSha256: string }[] = [];
  for (const file of chosen) {
    const text = readFileSync(join(root, file), "utf8");
    units.push(...inventory(file, openText(join(root, file), text)));
    fileHashes.push({ file, sourceSha256: sha256(text) });
  }
  closeParser();
  const setting = storeSetting();
  const writeRecord = (): void => {
    const record: CensusRecord = {
      verifierCommit,
      source: { commit, dirty, directory, files, functions },
      policy: { store: setting.off ? "off" : setting.directory, stepLimitMs: stepTimeoutMs, memoryLimitBytes, shard: shardPart },
      started: new Date(Date.now() - (performance.now() - started)).toISOString(),
      elapsedMs: performance.now() - started,
      files: [...runs.values()],
      inventory: { files: fileHashes, units },
    };
    writeFileSync(recordPath, JSON.stringify(record, null, 1) + "\n");
  };
  if (trustedExternFiles.length > 0) {
    const externFns = trustedExternFiles.reduce((n, f) => n + models(f).functions.size, 0);
    const externStmts = units.filter((u) => isTrustedExtern(directory, u.file)).length;
    process.stderr.write(`trusted extern (not checked, SOURCE-REWRITES.md#host-boundaries): ` +
      `${trustedExternFiles.join(", ")} (${trustedExternFiles.length} files, ${externFns} functions, ${externStmts} statements)\n`);
  }
  // A file whose initialization runs nothing has nothing to check for it.
  // When initialization is selected, include top-level `const` functions that
  // lowering may have promoted out of `module.init` into `module.functions`.
  const checked = (file: string, names: Set<string>): string[] => {
    const m = models(file);
    const selected = [...names].filter((n) => n !== initOmission || m.hasInit);
    if (names.has(initOmission)) {
      for (const fn of m.constFunctions) selected.push(fn);
    }
    return [...new Set(selected)].sort();
  };
  const due = [...want].filter(([file, names]) => checked(file, names).length > 0);
  // A module whose initialization runs nothing, wanted for its initialization alone, is recorded unchecked.
  for (const [file, names] of want)
    if (!runs.has(file) && checked(file, names).length === 0) {
      const m = models(file);
      runs.set(file, { file, sourceSha256: sha256(m.text), rounds: [], omitted: [], front: null, units: [], invocations: [],
        initCode: false, model: [initOmission].map((name) => ({ name, group: [name], edges: censusEdges(models, m, name) })) });
    }
  if (due.length > 0) {
    process.stderr.write(`checking ${due.length} files, ${due.reduce((n, [, s]) => n + s.size, 0)} units wanted\n`);
    const active = new Map<string, { message: string; at: number }>();
    const heartbeat = setInterval(() => {
      for (const [file, { message, at }] of active) {
        const seconds = Math.floor((performance.now() - at) / 1000);
        if (seconds >= 60) process.stderr.write(`    ${file}: still running (${seconds}s) · ${message}\n`);
      }
    }, 60_000);
    let finished = 0, roundVerified = 0, roundRejected = 0;
    try {
      // Run files in intra-shard topological order: each file awaits any
      // in-shard dependency so shared imported SCCs populate the stage store
      // once and replay instead of racing. Independent files run concurrently.
      const dueFiles = new Set(due.map(([file]) => file));
      const directInDue = new Map<string, string[]>();
      for (const [file] of due) {
        directInDue.set(file, models(file).loads.filter((d) => d !== file && dueFiles.has(d)));
      }
      const rank = new Map<string, number>(topoOrder([...dueFiles], directInDue).map((f, i) => [f, i]));
      const dueByFile = new Map<string, Set<string>>(due);
      const inFlight = new Map<string, Promise<void>>();
      const scheduleFile = (file: string, names: Set<string>): Promise<void> => {
        const existing = inFlight.get(file);
        if (existing !== undefined) return existing;
        const p = (async (): Promise<void> => {
          const myRank = rank.get(file) ?? 0;
          const prereqs = (directInDue.get(file) ?? []).filter((d) => (rank.get(d) ?? 0) < myRank);
          if (prereqs.length > 0) {
            await Promise.all(prereqs.map((d) => {
              const depNames = dueByFile.get(d);
              return depNames !== undefined ? scheduleFile(d, depNames) : Promise.resolve();
            }));
          }
          const select = checked(file, names);
          const known = omissions.get(file) ?? new Map<string, OwnResult>();
          omissions.set(file, known);
          const counts = { verified: 0, refused: 0, timedOut: 0, failed: 0, lastDone: 0 };
          const onProgress: CheckProgress = (event) => {
            if (event.kind === "note") {
              active.set(file, { message: event.message, at: performance.now() });
              if (event.emit) process.stderr.write(`    ${file}: ${event.message}\n`);
              return;
            }
            if (event.kind === "stage") {
              active.set(file, { message: event.state === "started" ? event.stage : `${event.stage} done`, at: performance.now() });
              return;
            }
            const name = memberName(event.unit);
            if (event.state === "started") {
              active.set(file, { message: `checking ${name}`, at: performance.now() });
              return;
            }
            if (event.done <= counts.lastDone) {
              counts.verified = 0;
              counts.refused = 0;
              counts.timedOut = 0;
              counts.failed = 0;
            }
            counts.lastDone = event.done;
            if (event.verdict === "verified") counts.verified++;
            else if (event.verdict === "refused") counts.refused++;
            else if (event.verdict === "timed-out") counts.timedOut++;
            else if (event.verdict === "failed") counts.failed++;
            const label = event.verdict === "verified" ? "verified "
              : event.verdict === "refused" ? "REFUSED  "
              : event.verdict === "timed-out" ? "TIMED-OUT"
              : event.verdict === "failed" ? "FAILED   "
              : "done     ";
            const timing = event.execution === "replayed" ? "cached"
              : event.execution === "timeout-replayed" ? "cached timeout"
              : `${(event.elapsedMs / 1000).toFixed(2)}s`;
            const step = event.total === null ? `[${event.done}]` : `[${event.done}/${event.total}]`;
            const parts = [`${counts.verified} verified`, `${counts.refused} refused`];
            if (counts.timedOut > 0) parts.push(`${counts.timedOut} timed-out`);
            if (counts.failed > 0) parts.push(`${counts.failed} failed`);
            if (event.total !== null) parts.push(`${Math.max(0, event.total - event.done)} left`);
            active.set(file, { message: `${label.trim()} ${name}`, at: performance.now() });
            process.stderr.write(`    ${file} ${step} ${label} ${name} (${timing}) · ${parts.join(", ")}\n`);
          };
          const run = await runFile(root, project, models, models(file), select, known, onProgress, familySelection);
          active.delete(file);
          runs.set(file, run);
          const fnCounts = fileFunctionCounts(run, known, functions);
          roundVerified += fnCounts.verified;
          roundRejected += fnCounts.rejected + fnCounts.omitted;
          const filesLeft = due.length - ++finished;
          const overall = due.length > 1 ? ` · total: ${roundVerified} verified, ${roundRejected} rejected, ${filesLeft} files left` : "";
          process.stderr.write(`  [${finished}/${due.length}] ${file}: ${progress(run, known, functions)}${overall}\n`);
        })();
        inFlight.set(file, p);
        return p;
      };
      await Promise.all(due.map(([file, names]) => scheduleFile(file, names)));
    } finally {
      clearInterval(heartbeat);
    }
  }
  writeRecord();
  process.stdout.write(summary(readCensus(recordPath), false));
  process.stdout.write(`record: ${recordPath}\n`);
}

// ---------------------------------------------------------------------------
// Cost: CPU time first, elapsed time second, peak memory

/** What an invocation's result cost: the CPU time, elapsed time and peak
 * memory of the execution that produced it, this attempt's own or, for a
 * replay, the stored execution's; null where it is not measured. */
type Cost = { cpuMs: number | null; elapsedMs: number; peakBytes: number | null };
function cost(r: InvocationReference): Cost {
  const measured = "userMs" in r.cpu ? r.cpu : null;
  return { cpuMs: measured ? measured.userMs + measured.systemMs : null,
    elapsedMs: r.replay ? r.replay.storedElapsedMs : r.elapsedMs, peakBytes: measured?.peakBytes ?? null };
}
const ran = (r: InvocationReference): boolean => r.execution === "executed" || r.execution === "timed-out" ||
  r.execution === "failed";

/** A distribution's total, median, 90th percentile and maximum, and how many
 * values are missing. */
type Spread = { n: number; missing: number; total: number; median: number; p90: number; max: number };
function spread(values: readonly (number | null)[]): Spread {
  const known = values.filter((v): v is number => v !== null).sort((a, b) => a - b);
  const at = (q: number): number => known.length ? known[Math.min(known.length - 1, Math.ceil(q * known.length) - 1)] : 0;
  return { n: known.length, missing: values.length - known.length, total: known.reduce((a, b) => a + b, 0),
    median: at(0.5), p90: at(0.9), max: known.at(-1) ?? 0 };
}
/** Milliseconds as seconds, or n/a where none is known; a partial total
 * names how many are missing. */
function seconds(s: Spread, field: "total" | "median" | "p90" | "max"): string {
  if (s.n === 0) return "n/a";
  return (s[field] / 1000).toFixed(field === "total" ? 1 : 2) + (field === "total" && s.missing ? `+${s.missing}n/a` : "");
}
const megabytes = (s: Spread, field: "median" | "p90" | "max"): string =>
  s.n === 0 ? "n/a" : (s[field] / 1048576).toFixed(0);

/** Each stage's cost over a census's invocations, each stage result counted
 * once: CPU, then elapsed, then peak memory; and the files that cost the most
 * CPU. */
function costReport(runs: Iterable<FileRun>, top: number = 10): string {
  const files = [...runs];
  const seen = new Set<string>();
  const distinct = (r: InvocationReference): boolean => {
    const k = r.key === null ? r.attempt : `${r.stage}:${r.key}`;
    if (seen.has(k)) return false;
    seen.add(k);
    return true;
  };
  const byFile = files.map((f) => ({ f, invocations: f.invocations.filter(distinct) }));
  const byStage = new Map<RecordedStageName, InvocationReference[]>();
  for (const { invocations } of byFile) for (const r of invocations) byStage.set(r.stage, [...(byStage.get(r.stage) ?? []), r]);
  const lines = ["stage cost (each result's producing execution, each result once; seconds, peak MB):",
    `  ${"stage".padEnd(12)} ${"ran".padStart(5)} ${"replay".padStart(6)} │ ${"CPU".padStart(10)} ${"med".padStart(6)} ` +
    `${"p90".padStart(6)} ${"max".padStart(7)} │ ${"elapsed".padStart(10)} ${"med".padStart(6)} ${"p90".padStart(6)} ` +
    `${"max".padStart(7)} │ ${"peak med".padStart(8)} ${"p90".padStart(5)} ${"max".padStart(5)}`];
  for (const [stage, invocations] of [...byStage].sort((a, b) =>
    spread(b[1].map((r) => cost(r).cpuMs)).total - spread(a[1].map((r) => cost(r).cpuMs)).total)) {
    const costs = invocations.map(cost);
    const c = spread(costs.map((x) => x.cpuMs)), e = spread(costs.map((x) => x.elapsedMs));
    const m = spread(costs.map((x) => x.peakBytes));
    lines.push(`  ${stage.padEnd(12)} ${String(invocations.filter(ran).length).padStart(5)} ` +
      `${String(invocations.filter((r) => !ran(r)).length).padStart(6)} │ ${seconds(c, "total").padStart(10)} ` +
      `${seconds(c, "median").padStart(6)} ${seconds(c, "p90").padStart(6)} ${seconds(c, "max").padStart(7)} │ ` +
      `${seconds(e, "total").padStart(10)} ${seconds(e, "median").padStart(6)} ${seconds(e, "p90").padStart(6)} ` +
      `${seconds(e, "max").padStart(7)} │ ${megabytes(m, "median").padStart(8)} ${megabytes(m, "p90").padStart(5)} ` +
      `${megabytes(m, "max").padStart(5)}`);
  }
  const perFile = byFile.map(({ f, invocations }) => {
    const costs = invocations.map(cost);
    return { f, cpu: spread(costs.map((x) => x.cpuMs)), elapsed: spread(costs.map((x) => x.elapsedMs)),
      peak: spread(costs.map((x) => x.peakBytes)) };
  });
  lines.push(`files by CPU (top ${Math.min(top, perFile.length)}; seconds, peak MB):`);
  for (const { f, cpu, elapsed, peak } of perFile.sort((a, b) => b.cpu.total - a.cpu.total).slice(0, top))
    lines.push(`  ${seconds(cpu, "total").padStart(10)} CPU ${seconds(elapsed, "total").padStart(8)} elapsed ` +
      `${megabytes(peak, "max").padStart(5)} MB  ${f.file}: ${f.front ? `refused ${f.front.status}/${f.front.phase}`
        : `${f.units.filter((u) => u.status === "verified").length} of ${f.units.length} units accepted`}`);
  return lines.join("\n") + "\n";
}

// ---------------------------------------------------------------------------
// Records read back

/** A JSON value's own field. */
const field = (value: unknown, key: string): unknown =>
  typeof value === "object" && value !== null && Object.hasOwn(value, key)
    ? Object.getOwnPropertyDescriptor(value, key)?.value : undefined;
const strings = (value: unknown, what: string): string[] => {
  if (!Array.isArray(value) || !value.every((x): x is string => typeof x === "string")) throw Error(`${what} is no list of strings`);
  return value;
};
function readOwn(value: unknown): OwnResult {
  const status = field(value, "status"), phase = field(value, "phase"), detail = field(value, "detail");
  if (typeof status !== "string" || typeof phase !== "string" || typeof detail !== "string")
    throw Error(`not a unit's result: ${String(JSON.stringify(value)).slice(0, 200)}`);
  return { status, phase, detail };
}
const unitStatuses: readonly UnitResult["status"][] = ["verified", "unverified", "exhausted", "error"];
function readUnitResult(value: unknown): UnitResult {
  const unit = field(value, "unit"), phase = field(value, "phase"), detail = field(value, "detail");
  const status = unitStatuses.find((s) => s === field(value, "status"));
  if (typeof unit !== "string" || !status || (phase !== "search" && phase !== "check") || typeof detail !== "string")
    throw Error(`not a unit result: ${String(JSON.stringify(value)).slice(0, 200)}`);
  return { unit, members: strings(field(value, "members"), "a unit's members"), status, phase, detail,
    depends: strings(field(value, "depends"), "a unit's dependencies") };
}
function readReference(value: unknown): InvocationReference {
  if (typeof value !== "object" || value === null) throw Error("not an invocation reference");
  const v: { [key: string]: unknown } = { ...value };
  const { attempt, stage, key, execution, limitMs, elapsedMs, cpu, replay } = v;
  const executions: readonly AttemptRecord["execution"][] = ["executed", "replayed", "timeout-replayed", "timed-out",
    "failed", "interrupted"];
  const foundStage = recordedStageNames.find((s) => s === stage);
  const foundExecution = executions.find((e) => e === execution);
  const c: { [key: string]: unknown } = typeof cpu === "object" && cpu !== null ? { ...cpu } : {};
  const peak = c["peakBytes"];
  const readCpu: Cpu | null = typeof c["unavailable"] === "string" ? { unavailable: c["unavailable"] }
    : typeof c["userMs"] === "number" && typeof c["systemMs"] === "number" && typeof c["covers"] === "string" &&
        (peak === null || typeof peak === "number")
      ? { userMs: c["userMs"], systemMs: c["systemMs"], peakBytes: peak, covers: c["covers"] } : null;
  if (typeof attempt !== "string" || !foundStage || !(key === null || typeof key === "string") || !foundExecution ||
      !(limitMs === null || typeof limitMs === "number") || typeof elapsedMs !== "number" || !readCpu)
    throw Error(`not an invocation reference: ${String(JSON.stringify(value)).slice(0, 200)}`);
  let readReplay: InvocationReference["replay"] = null;
  if (replay !== null) {
    const r: { [key: string]: unknown } = typeof replay === "object" && replay !== null ? { ...replay } : {};
    const { storedAttempt, storedLimitMs, storedElapsedMs, lookupMs, validationMs, materializationMs } = r;
    if (!(storedLimitMs === null || typeof storedLimitMs === "number") ||
        typeof storedAttempt !== "string" || typeof storedElapsedMs !== "number" || typeof lookupMs !== "number" ||
        typeof validationMs !== "number" || typeof materializationMs !== "number")
      throw Error("not a replay reference");
    readReplay = { storedAttempt, storedLimitMs, storedElapsedMs, lookupMs, validationMs, materializationMs };
  }
  return { attempt, stage: foundStage, key, execution: foundExecution, limitMs, elapsedMs, cpu: readCpu,
    replay: readReplay };
}
function readFileRun(value: unknown): FileRun {
  const file = field(value, "file"), sourceSha256 = field(value, "sourceSha256"), front = field(value, "front");
  const list = (key: string): unknown[] => {
    const x = field(value, key);
    if (!Array.isArray(x)) throw Error(`a file run's ${key} is no list`);
    return x;
  };
  const initCode = field(value, "initCode");
  if (typeof file !== "string" || typeof sourceSha256 !== "string" || typeof initCode !== "boolean")
    throw Error(`not a file run: ${String(JSON.stringify(value)).slice(0, 200)}`);
  return {
    file, sourceSha256, initCode,
    rounds: list("rounds").map((r) => ({ omitted: strings(field(r, "omitted"), "a round's omissions"),
      refusal: readOwn(field(r, "refusal")) })),
    omitted: list("omitted").map((o) => {
      const name = field(o, "name");
      if (typeof name !== "string") throw Error("an omission without its name");
      return { name, refusal: readOwn(field(o, "refusal")) };
    }),
    front: front === null ? null : readOwn(front),
    units: list("units").map(readUnitResult),
    invocations: list("invocations").map(readReference),
    model: list("model").map((x) => {
      const name = field(x, "name"), edges = field(x, "edges");
      if (typeof name !== "string") throw Error("a unit's model without its name");
      return { name, group: strings(field(x, "group"), "a unit's group"),
        edges: edges === "unresolved" ? "unresolved" : strings(edges, "a unit's edges") };
    }),
  };
}
const scopes: readonly UnitScope[] = ["census", "module", "outside"];
function readUnit(value: unknown): Unit {
  const file = field(value, "file"), fn = field(value, "fn"), inner = field(value, "inner"), kind = field(value, "kind");
  const scope = scopes.find((s) => s === field(value, "scope"));
  const [start, end, line, column] = ["start", "end", "line", "column"].map((k) => field(value, k));
  if (typeof file !== "string" || typeof fn !== "string" || !(inner === null || typeof inner === "string") || !scope ||
      typeof kind !== "string" || typeof start !== "number" || typeof end !== "number" || typeof line !== "number" ||
      typeof column !== "number")
    throw Error(`not a statement unit: ${String(JSON.stringify(value)).slice(0, 200)}`);
  return { file, fn, inner, scope, kind, start, end, line, column };
}

/** One census as one or more records (the shards of one census) give it:
 * its source, its files' runs, its statement inventory, and its elapsed time. */
type Census = {
  source: CensusRecord["source"];
  runs: Map<string, FileRun>;
  inventory: { files: Map<string, string>; units: Unit[] };
  elapsedMs: number;
};
function readCensus(paths: string): Census {
  let source: Census["source"] | null = null;
  let verifierCommit: string | null = null;
  const runs = new Map<string, FileRun>();
  const inventory: Census["inventory"] = { files: new Map(), units: [] };
  let elapsedMs = 0;
  for (const path of paths.split(",")) {
    const parsed: unknown = JSON.parse(readFileSync(path, "utf8"));
    const s = field(parsed, "source"), inv = field(parsed, "inventory"), elapsed = field(parsed, "elapsedMs");
    const commit = field(s, "commit"), dirty = field(s, "dirty"), directory = field(s, "directory");
    const verifier = field(parsed, "verifierCommit") ?? commit;
    const files = field(s, "files"), functions = field(s, "functions");
    const runList = field(parsed, "files"), fileList = field(inv, "files"), unitList = field(inv, "units");
    if (typeof commit !== "string" || typeof verifier !== "string" || typeof dirty !== "boolean" || typeof directory !== "string" ||
        typeof elapsed !== "number" || !Array.isArray(runList) || !Array.isArray(fileList) || !Array.isArray(unitList))
      throw Error(`${path} is no census record`);
    if (source && (source.commit !== commit || source.directory !== directory))
      throw Error(`${path} is a census of ${directory} at ${commit}, the others of ${source.directory} at ${source.commit}`);
    if (verifierCommit !== null && verifierCommit !== verifier)
      throw Error(`${path} used verifier ${verifier}, the other records used ${verifierCommit}`);
    verifierCommit = verifier;
    source = { commit, dirty, directory, files: files === null ? null : strings(files, "the census's files"),
      functions: functions === null ? null : strings(functions, "the census's functions") };
    elapsedMs = Math.max(elapsedMs, elapsed);
    for (const r of runList.map(readFileRun)) runs.set(r.file, r);
    for (const f of fileList) {
      const file = field(f, "file"), hash = field(f, "sourceSha256");
      if (typeof file !== "string" || typeof hash !== "string") throw Error(`${path}: a file hash is malformed`);
      inventory.files.set(file, hash);
    }
    const seen = new Set(inventory.units.map((u) => `${u.file}:${u.start}:${u.end}`));
    for (const u of unitList.map(readUnit))
      if (!seen.has(`${u.file}:${u.start}:${u.end}`)) inventory.units.push(u);
  }
  if (!source) throw Error("no census record");
  return { source, runs, inventory, elapsedMs };
}

/** Merge shard records of one census into a single record with `policy.shard: null`. */
function mergeRecords(paths: string): CensusRecord {
  let verifierCommit: string | null = null;
  let source: CensusRecord["source"] | null = null;
  let policy: CensusRecord["policy"] | null = null;
  let started: string | null = null;
  let elapsedMs = 0;
  const runs = new Map<string, FileRun>();
  const fileHashes = new Map<string, string>();
  const units: Unit[] = [];
  const seenUnits = new Set<string>();
  for (const path of paths.split(",")) {
    const parsed: unknown = JSON.parse(readFileSync(path, "utf8"));
    const s = field(parsed, "source"), p = field(parsed, "policy"), inv = field(parsed, "inventory");
    const elapsed = field(parsed, "elapsedMs"), start = field(parsed, "started");
    const commit = field(s, "commit"), dirty = field(s, "dirty"), directory = field(s, "directory");
    const verifier = field(parsed, "verifierCommit") ?? commit;
    const files = field(s, "files"), functions = field(s, "functions");
    const store = field(p, "store"), stepLimitMs = field(p, "stepLimitMs"), memoryLimitBytes = field(p, "memoryLimitBytes");
    const runList = field(parsed, "files"), fileList = field(inv, "files"), unitList = field(inv, "units");
    if (typeof commit !== "string" || typeof verifier !== "string" || typeof dirty !== "boolean" ||
        typeof directory !== "string" || typeof store !== "string" || typeof stepLimitMs !== "number" ||
        typeof memoryLimitBytes !== "number" || typeof start !== "string" || typeof elapsed !== "number" ||
        !Array.isArray(runList) || !Array.isArray(fileList) || !Array.isArray(unitList))
      throw Error(`${path} is no census record`);
    const shardFiles = files === null ? null : strings(files, "the census's files");
    const shardFunctions = functions === null ? null : strings(functions, "the census's functions");
    if (verifierCommit !== null && verifierCommit !== verifier)
      throw Error(`${path} used verifier ${verifier}, the other records used ${verifierCommit}`);
    if (source && (source.commit !== commit || source.dirty !== dirty || source.directory !== directory))
      throw Error(`${path} is a census of ${directory} at ${commit}, the others of ${source.directory} at ${source.commit}`);
    if (policy && (policy.stepLimitMs !== stepLimitMs || policy.memoryLimitBytes !== memoryLimitBytes))
      throw Error(`${path} used different stage limits than the other records`);
    verifierCommit = verifier;
    source = {
      commit, dirty, directory,
      files: source && source.files !== null && shardFiles !== null
        ? [...new Set([...source.files, ...shardFiles])].sort()
        : source ? (source.files ?? shardFiles) : shardFiles,
      functions: source && source.functions !== null && shardFunctions !== null
        ? [...new Set([...source.functions, ...shardFunctions])].sort()
        : source ? (source.functions ?? shardFunctions) : shardFunctions,
    };
    if (policy === null) policy = { store, stepLimitMs, memoryLimitBytes, shard: null };
    if (started === null || start < started) started = start;
    elapsedMs = Math.max(elapsedMs, elapsed);
    for (const r of runList.map(readFileRun)) {
      if (runs.has(r.file)) throw Error(`${path} duplicates file ${r.file}`);
      runs.set(r.file, r);
    }
    for (const f of fileList) {
      const file = field(f, "file"), hash = field(f, "sourceSha256");
      if (typeof file !== "string" || typeof hash !== "string") throw Error(`${path}: a file hash is malformed`);
      fileHashes.set(file, hash);
    }
    for (const u of unitList.map(readUnit)) {
      const k = `${u.file}:${u.start}:${u.end}`;
      if (!seenUnits.has(k)) {
        seenUnits.add(k);
        units.push(u);
      }
    }
  }
  if (!verifierCommit || !source || !policy || started === null) throw Error("no census record");
  return {
    verifierCommit, source, policy, started, elapsedMs,
    files: [...runs.values()].sort((a, b) => a.file.localeCompare(b.file)),
    inventory: {
      files: [...fileHashes.entries()].sort((a, b) => a[0].localeCompare(b[0]))
        .map(([file, sourceSha256]) => ({ file, sourceSha256 })),
      units,
    },
  };
}

// ---------------------------------------------------------------------------
// Reports

/** A detail without its line, column and span: the blocker it names. */
const blocker = (detail: string): string =>
  detail.slice(0, 500).replace(/\(line \d+, col \d+\)/, "").replace(/ at \[\d+,\d+\).*/, "").slice(0, 140);

/** A census's verified, trusted extern and unverified counts, statement
 * coverage, and cost. */
function summary(c: Census, perFunction: boolean): string {
  const rows = functionRows(c);
  const out: string[] = [];
  const externRows = rows.filter((r) => r.trustedExtern);
  const verifiableRows = rows.filter((r) => !r.trustedExtern);
  const verifiedRows = verifiableRows.filter(isVerified);
  const unverifiedRows = verifiableRows.filter((r) => !isVerified(r));
  const pct = (v: number, n: number): string => (n === 0 ? "n/a" : `${((100 * v) / n).toFixed(1)}%`);
  if (externRows.length > 0) {
    const presentWrappers = [...trustedExternWrappers].filter((f) => c.runs.has(f)).sort();
    const wrapperStmts = c.inventory.units.filter((u) => isTrustedExtern(c.source.directory, u.file)).length;
    out.push(`functions: ${rows.length} (${verifiedRows.length} verified, ${externRows.length} trusted extern, ` +
      `${unverifiedRows.length} unverified); verifiable: ${verifiedRows.length} of ${verifiableRows.length} verified ` +
      `(${pct(verifiedRows.length, verifiableRows.length)})`);
    out.push(`trusted extern wrappers (SOURCE-REWRITES.md#host-boundaries): ` +
      `${presentWrappers.join(", ")} (${presentWrappers.length} files, ${externRows.length} functions, ${wrapperStmts} statements)`);
  } else {
    const counts: Record<string, number> = {};
    for (const r of rows) {
      const k = r.own ? (r.own.detail.startsWith("timeout:") ? "timeout" : `${r.own.status}/${r.own.phase}`) : "not run";
      counts[k] = (counts[k] ?? 0) + 1;
    }
    out.push(`functions: ${rows.length}; verified ${verifiedRows.length} (${pct(verifiedRows.length, rows.length)}); ` +
      `own results ${JSON.stringify(counts)}`);
  }
  const blockers = new Map<string, number>();
  for (const r of unverifiedRows) {
    if (!r.own) continue;
    const b = blocker(r.own.detail);
    blockers.set(b, (blockers.get(b) ?? 0) + 1);
  }
  for (const [b, n] of [...blockers].sort((a, b) => b[1] - a[1])) out.push(`${String(n).padStart(4)} ${b}`);
  if (perFunction)
    for (const r of rows)
      out.push(`  ${r.file}#${r.fn}: ${r.trustedExtern ? "trusted extern" : r.own ? `${r.own.status}/${r.own.phase}` : "not run"}` +
        `${!r.trustedExtern && r.own && !isVerified(r) ? ` ${blocker(r.own.detail)}` : ""}`);
  out.push(costReport(c.runs.values()).trimEnd());
  const classified = c.inventory.units.map((u) => ({ ...u, class: classify(u, outcomes(c, rows)) }));
  out.push(coverageReport(c.source.directory, classified, rows.map((r) => ({
    file: r.file,
    verified: isVerified(r),
    trustedExtern: r.trustedExtern,
  })), perFunction).trimEnd());
  out.push(`elapsed: ${(c.elapsedMs / 1000).toFixed(0)} s`);
  return out.join("\n") + "\n";
}

/** Compare two censuses: verified gains and losses, outcome changes,
 * statement coverage and each stage's cost. */
function comparison(before: Census, after: Census): string {
  const [a, b] = [functionRows(before), functionRows(after)];
  const [av, bv] = [a.filter((r) => !r.trustedExtern), b.filter((r) => !r.trustedExtern)];
  const out: string[] = [];
  const [x, y] = [new Set(av.filter(isVerified).map((r) => `${r.file}#${r.fn}`)),
    new Set(bv.filter(isVerified).map((r) => `${r.file}#${r.fn}`))];
  const share = (v: number, n: number): string => (n === 0 ? "n/a" : `${((100 * v) / n).toFixed(1)}%`);
  out.push(`verified: ${x.size} of ${av.length} (${share(x.size, av.length)}) → ` +
    `${y.size} of ${bv.length} (${share(y.size, bv.length)})`);
  out.push(`  gained (${[...y].filter((k) => !x.has(k)).length}): ${[...y].filter((k) => !x.has(k)).join(", ")}`);
  out.push(`  lost (${[...x].filter((k) => !y.has(k)).length}): ${[...x].filter((k) => !y.has(k)).join(", ")}`);
  const old = new Map(av.map((r) => [`${r.file}#${r.fn}`, r]));
  const changed = bv.filter((r) => {
    const o = old.get(`${r.file}#${r.fn}`);
    return o && (o.own?.status !== r.own?.status || o.own?.phase !== r.own?.phase ||
      blocker(o.own?.detail ?? "") !== blocker(r.own?.detail ?? ""));
  });
  out.push(`own results changed (${changed.length}):`);
  for (const r of changed) {
    const o = old.get(`${r.file}#${r.fn}`);
    out.push(`  ${r.file}#${r.fn}: ${o?.own?.status}/${o?.own?.phase} ${blocker(o?.own?.detail ?? "")} → ` +
      `${r.own?.status}/${r.own?.phase} ${blocker(r.own?.detail ?? "")}`);
  }
  out.push(coverageComparison(
    before.inventory.units.map((u) => ({ ...u, class: classify(u, outcomes(before, a)) })),
    after.inventory.units.map((u) => ({ ...u, class: classify(u, outcomes(after, b)) }))).trimEnd());
  out.push(cpuComparison(before, after));
  out.push("before:", costReport(before.runs.values()).trimEnd(), "after:", costReport(after.runs.values()).trimEnd());
  return out.join("\n") + "\n";
}

/** The CPU of the stage executions a census ran, each measured once: a
 * replay carries the stored execution's CPU, which an executed invocation of
 * the same run already counts. */
function executedCpu(c: Census): Map<string, { stage: RecordedStageName; file: string; cpuMs: number }> {
  const out = new Map<string, { stage: RecordedStageName; file: string; cpuMs: number }>();
  for (const run of c.runs.values())
    for (const r of run.invocations) {
      const cpuMs = r.execution === "executed" ? cost(r).cpuMs : null;
      if (cpuMs !== null) out.set(r.key === null ? r.attempt : `${r.stage}:${r.key}`, { stage: r.stage, file: run.file, cpuMs });
    }
  return out;
}

/** The second census's executed CPU against the first's, at the first's
 * machine speed. The machine factor is the CPU ratio of the executions both
 * ran on the same input (same stage and key: the same work), or, where fewer
 * than 100 are shared (a verifier change alters the keys), of each file's
 * `module` stage, whose work is mostly the TypeScript compiler's. */
function cpuComparison(before: Census, after: Census): string {
  const [a, b] = [executedCpu(before), executedCpu(after)];
  const total = (m: Map<string, { cpuMs: number }>): number => [...m.values()].reduce((s, x) => s + x.cpuMs, 0);
  let shared = 0, sa = 0, sb = 0;
  for (const [k, x] of a) {
    const y = b.get(k);
    if (y) { shared++; sa += x.cpuMs; sb += y.cpuMs; }
  }
  let basis = `${shared} executions on the same input`;
  if (shared < 100) {
    const byFile = (m: Map<string, { stage: RecordedStageName; file: string; cpuMs: number }>): Map<string, number> => {
      const f = new Map<string, number>();
      for (const x of m.values()) if (x.stage === "module") f.set(x.file, (f.get(x.file) ?? 0) + x.cpuMs);
      return f;
    };
    const [fa, fb] = [byFile(a), byFile(b)];
    sa = 0; sb = 0;
    for (const [file, ms] of fa) {
      const other = fb.get(file);
      if (other !== undefined) { sa += ms; sb += other; }
    }
    basis = "each file's module stage";
  }
  const [ta, tb] = [total(a) / 1000, total(b) / 1000];
  if (sa === 0 || ta === 0) return `cpu: executed ${ta.toFixed(0)} s → ${tb.toFixed(0)} s; no machine factor`;
  const factor = sb / sa;
  return `cpu: executed ${ta.toFixed(0)} s → ${tb.toFixed(0)} s; machine factor ${factor.toFixed(2)} (${basis}); ` +
    `at the first machine's speed ${(tb / factor).toFixed(0)} s, ratio ${(tb / factor / ta).toFixed(2)}`;
}

/** The inventory of a census's files read from `sources` (the checkout or
 * the census's commit), and how those sources compare with the record's
 * hashes. The commit's files are parsed from a copy under the temporary
 * directory: the compiler reads a module another one imports from the disk,
 * so a file is parsed where the disk holds its text. */
function inventoryFromSources(c: Census, sources: "checkout" | "commit"): { units: Unit[]; note: string } {
  const { directory, commit } = c.source;
  const base = sources === "commit"
    ? join(tmpdir(), "tscert-census", sha256(repository).slice(0, 12), `sources-${commit.slice(0, 12)}`, directory)
    : join(repository, directory);
  const read = (file: string): string => sources === "commit"
    ? execFileSync("git", ["-C", repository, "show", `${commit}:${directory}/${file}`], { encoding: "utf8" })
    : readFileSync(join(base, file), "utf8");
  const files = [...c.inventory.files.keys()].sort();
  const texts = files.map((file): [string, string] => [file, read(file)]);
  if (sources === "commit") {
    mkdirSync(base, { recursive: true });
    for (const [file, text] of texts) writeStable(join(base, file), text);
  }
  const units: Unit[] = [];
  const differing: string[] = [];
  for (const [file, text] of texts) {
    units.push(...inventory(file, openText(join(base, file), text)));
    if (c.inventory.files.get(file) !== sha256(text)) differing.push(file);
  }
  closeParser();
  const from = sources === "commit" ? `the census's commit ${commit.slice(0, 12)}` : "the current checkout";
  const note = `inventory from ${from}${sources === "commit" && c.source.dirty ? " (the census ran on a dirty tree)" : ""}; ` +
    (differing.length === 0 ? `all ${files.length} files match the record's source hashes`
      : `${differing.length} of ${files.length} files differ from the record's: ${differing.slice(0, 12).join(", ")}` +
        `${differing.length > 12 ? ", …" : ""}`);
  return { units, note };
}

/** The source text a unit's first refusal names, its span read from the
 * census's copy of the file, when that copy still holds the text the census
 * checked (its hash in the record); null otherwise. */
function refusedText(record: string, directory: string, run: FileRun, detail: string): string | null {
  const span = /at \[(\d+),(\d+)\)/.exec(detail);
  const path = join(dirname(record), directory, directory, run.file);
  if (!span || !existsSync(path)) return null;
  const text = readFileSync(path, "utf8");
  if (sha256(text) !== run.sourceSha256) return null;
  return text.slice(Number(span[1]), Number(span[2])).replace(/\s+/g, " ");
}

/** The unverified functions (excluding trusted extern wrappers), grouped by
 * the blocker their first refusal names and the source text it refuses: each
 * group's statements, its function count, its weight and each function's
 * detail, the heaviest first. A function of n statements weighs 10 / (10 + n):
 * one whose first refusal is cleared verifies sooner the fewer statements, and
 * refusals, it holds. */
function refusals(c: Census, record: string): {
  groups: { reason: string; text: string | null; weight: number; statements: number; functions: number; sites: string[] }[] } {
  const rows = functionRows(c);
  const statements = new Map<string, number>();
  for (const u of c.inventory.units)
    if (u.scope === "census") statements.set(`${u.file}#${u.fn}`, (statements.get(`${u.file}#${u.fn}`) ?? 0) + 1);
  const groups = new Map<string,
    { reason: string; text: string | null; weight: number; statements: number; functions: number; sites: string[] }>();
  for (const r of rows) {
    if (r.trustedExtern || !r.own || isVerified(r)) continue;
    const run = c.runs.get(r.file);
    const reason = blocker(r.own.detail), text = run ? refusedText(record, c.source.directory, run, r.own.detail) : null;
    const key = `${r.file}#${r.fn}`, n = statements.get(key) ?? 0;
    const group = groups.get(`${reason}\n${text}`) ?? { reason, text, weight: 0, statements: 0, functions: 0, sites: [] };
    group.weight += 10 / (10 + n);
    group.statements += n;
    group.functions++;
    const stripped = r.own.detail.slice(0, 1200).replace(/\nobligation-diagnostic:[\s\S]*$/, "");
    const summaryDetail = r.own.detail.length > 1200 ? `${stripped}…` : stripped;
    group.sites.push(`${key} (${n} statements): ${summaryDetail}`);
    groups.set(`${reason}\n${text}`, group);
  }
  return { groups: [...groups.values()].sort((a, b) => b.weight - a.weight || b.functions - a.functions) };
}

if (import.meta.filename === resolve(process.argv[1] ?? "")) {
  const args = process.argv.slice(2);
  try {
    if (args[0] === "plan") {
      const rest = args.slice(1);
      const sourceRoot = resolve(option(rest, "--source-root") ?? repository);
      const directory = option(rest, "--dir") ?? "tools";
      const shardsText = option(rest, "--shards") ?? "6";
      const shards = Number(shardsText);
      if (!Number.isSafeInteger(shards) || shards < 1) throw Error(`--shards takes a positive integer: ${shardsText}`);
      const root = join(sourceRoot, directory);
      const all = readdirSync(root).filter((f) => f.endsWith(".mts")).sort();
      const cache = new Map<string, SourceModel>();
      const models = (file: string): SourceModel => {
        const known = cache.get(file);
        if (known) return known;
        const m = sourceModel(root, file);
        cache.set(file, m);
        return m;
      };
      const plan = planShards(all, models, directory, shards, true);
      for (const [i, list] of plan.wave1.entries()) {
        const sum = list.reduce((s, f) => s + (plan.weights.get(f) ?? 0), 0);
        process.stdout.write(`wave 1 shard ${i + 1}/${shards} (${sum}s pred, ${list.length} files): ${list.join(", ")}\n`);
      }
      const w2Sum = plan.wave2.reduce((s, f) => s + (plan.weights.get(f) ?? 0), 0);
      process.stdout.write(`wave 2 (${w2Sum}s pred, ${plan.wave2.length} files): ${plan.wave2.join(", ")}\n`);
    } else if (args[0] === "refusals" && args[1] !== undefined && args.length === 2)
      process.stdout.write(JSON.stringify(refusals(readCensus(args[1]), args[1]), null, 1) + "\n");
    else if (args[0] === "merge" && args[1] !== undefined && args[2] !== undefined && args.length === 3)
      writeFileSync(args[1], JSON.stringify(mergeRecords(args[2]), null, 1) + "\n");
    else if (args[0] === "report" || args[0] === "coverage") {
      const perFunction = args.includes("--per-function");
      const rest = args.slice(1).filter((a) => a !== "--per-function");
      const sources = option(rest, "--sources");
      if (sources !== null && sources !== "checkout" && sources !== "commit")
        throw Error(`--sources takes checkout or commit: ${sources}`);
      const [first, second] = rest;
      if (args[0] === "coverage" && first !== undefined && rest.length === 1) {
        const c = readCensus(first);
        const found = inventoryFromSources(c, sources ?? (c.source.dirty ? "checkout" : "commit"));
        process.stdout.write(`${found.note}\n`);
        process.stdout.write(summary({ ...c, inventory: { ...c.inventory, units: found.units } }, perFunction));
      } else if (args[0] === "report" && sources === null && first !== undefined && rest.length === 1)
        process.stdout.write(summary(readCensus(first), perFunction));
      else if (args[0] === "report" && sources === null && first !== undefined && second !== undefined && rest.length === 2)
        process.stdout.write(comparison(readCensus(first), readCensus(second)));
      else
        throw Error("usage: node dev/census.mts report <before.json[,…]> <after.json[,…]>\n" +
          "       node dev/census.mts report <record.json[,…]> [--per-function]\n" +
          "       node dev/census.mts coverage <record.json[,…]> [--per-function] [--sources checkout|commit]");
    } else await census(args);
  } catch (error) {
    process.stderr.write(`${basename(import.meta.filename)}: ${error instanceof Error ? error.message : String(error)}\n`);
    process.exitCode = 2;
  }
}
