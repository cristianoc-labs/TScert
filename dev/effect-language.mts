#!/usr/bin/env node
// ============================================================================
// PROTOTYPE ONLY — SCHEDULED FOR DELETION UPON UNIFICATION
// Disposable experimental paper-rules prototype (`docs/drafts/paper-rules-mode.md`).
// Must NEVER be imported by `tools/`, `pipeline/`, or `lean/Verification/`
// (enforced by `tests/prototype-isolation.mts`). Replaced upon unification by
// mechanical annotation parsing plus proved CFG checks in `lean/Verification/`.
// ============================================================================

// The experimental prototype of docs/drafts/paper-rules-mode.md over one or
// more source files: the ordinary check (`pipeline/verify-source.mts`), then
// the paper's annotations (`dev/effect-annotations.mts`) and the pass with the
// rules' layer (`lean/EffectLanguagePrototype.lean`, its soundness the axiom
// `effectKeptFactsSurvive`) over the same parsed file. A caller whose written
// instance fails its bound (rule Inst, decided by the annotations script) is
// refused whatever the pass says of it, as is a function the annotations
// script refuses: one whose bound's regions its own steps may change (rule
// Bound's second premise), whose callback's type it does not read, or one
// referenced other than by a call some unit checks.
//   tscert --effects [--batch] file.ts [more-files.ts ...] [--project dir] [--json]
//   tscert-paper [--batch] file.ts [more-files.ts ...] [--project dir] [--json]
//   node dev/effect-language.mts --check dev/effect-language/expected.json
// The `--check` form runs every file the expectations list, with their
// directory as the project, and fails on any verdict that differs.
import { execFile, execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, realpathSync, renameSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { arch, cpus, homedir, platform } from "node:os";
import { dirname, join, resolve } from "node:path";
import { check, sourceKey, stepTimeoutMs } from "../pipeline/verify-source.mts";
import { canonical, type Canonical } from "../pipeline/stage-execution.mts";
import { tsconfigOf } from "../tools/declaration-graph.mts";
import { close as closeParser } from "../tools/fragment-parse.mts";
import { annotations } from "./effect-annotations.mts";

const installed = import.meta.filename.endsWith(".mjs");
function installedNativeDirectory(): string {
  const bundled = resolve(import.meta.dirname, "../native");
  if (existsSync(bundled)) return bundled;
  const name = `@cristianoc/tscert-${platform()}-${arch()}`;
  try {
    return dirname(createRequire(import.meta.url).resolve(`${name}/package.json`));
  } catch (error) {
    throw Error(`TScert paper mode requires ${name}. Supported platforms: Linux x64 and macOS arm64. Install with optional dependencies enabled.`, { cause: error });
  }
}

const prototype: string = installed
  ? join(installedNativeDirectory(), "effect-language-prototype")
  : resolve(import.meta.dirname, "../lean/.lake/build/bin/effect-language-prototype");
let prototypeDigestCache: string | null = null;
function prototypeDigest(): string {
  if (prototypeDigestCache === null) {
    prototypeDigestCache = createHash("sha256").update(readFileSync(prototype)).digest("hex");
  }
  return prototypeDigestCache;
}
const cacheBase = process.env.XDG_CACHE_HOME || join(homedir(), ".cache");
const paperInterfaceCacheDir = join(cacheBase, "tscert", "paper-interfaces");
const paperVerdictCacheDir = join(cacheBase, "tscert", "paper-verdicts");

function cacheDisabled(): boolean {
  return process.env.TSCERT_NO_CACHE === "1" || process.env.TSCERT_STAGE_STORE === "off";
}

function writeAtomic(targetPath: string, content: string): void {
  mkdirSync(dirname(targetPath), { recursive: true });
  const tmpPath = `${targetPath}.${process.pid}.${Math.random().toString(36).slice(2)}.tmp`;
  writeFileSync(tmpPath, content);
  renameSync(tmpPath, targetPath);
}

/** A unit's verdict line from the prototype. */
interface Verdict {
  unit: string; accepted?: boolean; acceptedUnderPaperRules?: boolean; assumed?: string; assumes?: string[]; refusal?: string;
}

function isVerdict(v: unknown): v is Verdict {
  return typeof v === "object" && v !== null && "unit" in v && typeof v.unit === "string";
}

/** A file's verdicts: the ordinary check's status, any pre-pass error, and each
unit's verdict under the prototype, `accepted` or `refused`, with its text. */
interface Run { ordinary: string; error?: string; units: Map<string, { kind: "accepted" | "refused"; text: string }> }

function isCanonical(v: unknown): v is Canonical {
  return v === null || typeof v === "string" || typeof v === "boolean" ||
    (typeof v === "number" && Number.isFinite(v)) ||
    (Array.isArray(v) ? v.every(isCanonical) : typeof v === "object" && Object.values(v).every(isCanonical));
}

function isCanonicalObject(v: Canonical | undefined): v is { readonly [key: string]: Canonical } {
  return v !== undefined && v !== null && typeof v === "object" && !Array.isArray(v);
}

function isCanonicalArray(v: Canonical | undefined): v is readonly Canonical[] {
  return Array.isArray(v);
}

function parseCanonical(text: string): Canonical | null {
  const value: unknown = JSON.parse(text);
  return isCanonical(value) ? value : null;
}

/** Whether a decoded module-interface response leaves any requested function
 * unestablished (`established === null`). */
function hasUnestablished(res: Canonical, requestedNames?: readonly Canonical[]): boolean {
  if (!isCanonicalObject(res) || !isCanonicalArray(res.modules)) return true;
  const wantedByLoc = new Map<string, Set<string>>();
  if (requestedNames !== undefined) {
    for (const rn of requestedNames) {
      if (!isCanonicalObject(rn) || typeof rn.location !== "string" || !isCanonicalArray(rn.names)) continue;
      wantedByLoc.set(rn.location, new Set(rn.names.filter((n): n is string => typeof n === "string")));
    }
  }
  for (const row of res.modules) {
    if (!isCanonicalObject(row) || !isCanonicalArray(row.entries)) continue;
    const mod = isCanonicalObject(row.module) && typeof row.module.location === "string" ? row.module.location : "";
    const wanted = wantedByLoc.get(mod);
    for (const e of row.entries) {
      if (!isCanonicalObject(e) || typeof e.name !== "string") continue;
      if (wanted !== undefined && !wanted.has(e.name)) continue;
      if (e.established === null) return true;
    }
  }
  return false;
}

function execFileAsync(
  command: string,
  args: readonly string[],
  options: { readonly cwd?: string; readonly maxBuffer?: number; readonly timeout?: number; readonly forwardStderr?: boolean },
): Promise<string> {
  return new Promise((resolvePromise, rejectPromise) => {
    const child = execFile(
      command,
      [...args],
      { cwd: options.cwd, encoding: "utf8", maxBuffer: options.maxBuffer ?? 64 * 1024 * 1024, timeout: options.timeout },
      (err, stdout, stderr) => {
        if (options.forwardStderr && stderr) process.stderr.write(stderr);
        if (err !== null) {
          rejectPromise(new Error(`${command} failed: ${err.message}${stderr ? `\n${stderr.slice(0, 400)}` : ""}`));
          return;
        }
        resolvePromise(stdout);
      },
    );
    child.stdin?.end();
  });
}

function parseVerifiedMap(text: string): Map<string, readonly string[]> {
  const out = new Map<string, readonly string[]>();
  const raw: unknown = JSON.parse(text);
  if (typeof raw !== "object" || raw === null || Array.isArray(raw)) return out;
  for (const [loc, value] of Object.entries(raw)) {
    if (!Array.isArray(value)) continue;
    const names = value.filter((x): x is string => typeof x === "string");
    out.set(loc, names);
  }
  return out;
}

function mergeVerifiedExports(
  target: Map<string, Set<string>>,
  verifiedByLoc: Map<string, readonly string[]>,
  baseDir: string,
): void {
  for (const [loc, names] of verifiedByLoc) {
    const abs = resolve(baseDir, loc);
    let set = target.get(abs);
    if (set === undefined) {
      set = new Set<string>();
      target.set(abs, set);
    }
    for (const n of names) set.add(n);
  }
}

/** In-process cache of per-unit prototype verdicts for imported modules that
 * supply `@callbackRequires` obligations (rule Callback-Pre), plus a cycle set
 * so mutual imports fail closed. */
const importedRunCache = new Map<string, Run>();
const verifyingImports = new Set<string>();

/** Whether export `exportName` of imported module `originFile` is accepted
 * under the paper-rules prototype with zero `effectAssume`s (verifying both
 * direct `callbackPreCheckOk` obligations and forwarding checks even when the
 * export has the ordinary effect and is skipped by `--module-interface`). */
async function importedCallbackPreVerified(
  originFile: string,
  exportName: string,
  project: string | undefined,
  verifiedExports: ReadonlyMap<string, ReadonlySet<string>>,
): Promise<boolean> {
  const abs = resolve(originFile);
  if (verifiedExports.get(abs)?.has(exportName) === true) return true;
  if (verifyingImports.has(abs)) return false;
  let depRun = importedRunCache.get(abs);
  if (depRun === undefined) {
    if (!existsSync(abs)) return false;
    verifyingImports.add(abs);
    try {
      depRun = await run(abs, project, true);
      importedRunCache.set(abs, depRun);
    } catch {
      return false;
    } finally {
      verifyingImports.delete(abs);
    }
  }
  const v = depRun.units.get(exportName);
  return v !== undefined && v.kind === "accepted" && !v.text.includes("; assumes ");
}

/** Establish imported module interfaces under the paper's rules when the
 * ordinary check could not establish them (e.g. a dependency that itself needs
 * the paper's rules, such as prepare.ts). Independent components in the module
 * DAG run concurrently up to `jobsLimit()`. Each component tries the ordinary
 * verifier first when no paper check is needed, falling back to
 * `effect-language-prototype --module-interface` otherwise, and records exports
 * verified under paper rules (0 `effectAssume`s) so callers need not re-run them
 * for `@callbackRequires`. */
async function resolvePaperInterfaces(
  artifacts: string,
  project: string | undefined,
): Promise<{ readonly interfaces: string; readonly verifiedExports: Map<string, Set<string>> } | null> {
  const work = join(artifacts, "paper-interfaces");
  mkdirSync(work, { recursive: true });
  const selectionPath = join(work, "selection.json");
  writeFileSync(selectionPath, canonical({ names: null, imports: [], functions: [], own: [] }));
  const trace = (msg: string): void => { if (process.env.PAPER_TRACE) process.stderr.write(`resolvePaperInterfaces: ${msg}\n`); };
  let planStdout: string;
  try {
    planStdout = await execFileAsync(
      prototype,
      ["--module-interface-plan", join(artifacts, "fragment.json"), selectionPath],
      { cwd: artifacts, maxBuffer: 64 * 1024 * 1024, timeout: stepTimeoutMs },
    );
  } catch (e) {
    trace(`plan failed: ${e instanceof Error ? e.message.slice(0, 200) : String(e)}`);
    return null;
  }
  const planJson = parseCanonical(planStdout);
  if (!isCanonicalObject(planJson) || !isCanonicalArray(planJson.components) || planJson.components.length === 0) { trace(`empty/bad plan`); return null; }

  interface ParsedComponent {
    readonly index: number;
    readonly modules: readonly Canonical[];
    readonly names: readonly Canonical[];
    readonly depLocs: readonly string[];
    readonly members: readonly string[];
    readonly docFiles: ReadonlyMap<string, string>;
  }

  const components: ParsedComponent[] = [];
  const ownerOf = new Map<string, number>();
  for (const [index, raw] of planJson.components.entries()) {
    if (!isCanonicalObject(raw) || !isCanonicalArray(raw.modules) || !isCanonicalArray(raw.names) || !isCanonicalArray(raw.dependencies)) return null;
    const members: string[] = [];
    const docFiles = new Map<string, string>();
    for (const m of raw.modules) {
      if (!isCanonicalObject(m) || typeof m.location !== "string") return null;
      members.push(m.location);
      ownerOf.set(m.location, index);
      if (isCanonicalObject(m.document) && typeof m.document.file === "string") {
        docFiles.set(m.location, m.document.file);
      }
    }
    const depLocs: string[] = [];
    for (const depLoc of raw.dependencies) {
      if (typeof depLoc !== "string") return null;
      depLocs.push(depLoc);
    }
    components.push({ index, modules: raw.modules, names: raw.names, depLocs, members, docFiles });
  }

  const depIndices: number[][] = components.map((comp) => {
    const seen = new Set<number>();
    for (const depLoc of comp.depLocs) {
      const owner = ownerOf.get(depLoc);
      if (owner === undefined) return [];
      if (owner !== comp.index) seen.add(owner);
    }
    return [...seen];
  });
  for (const comp of components) {
    for (const depLoc of comp.depLocs) {
      if (!ownerOf.has(depLoc)) return null;
    }
  }
  const dependents: number[][] = components.map(() => []);
  const remainingDeps: number[] = depIndices.map((ds) => ds.length);
  for (let i = 0; i < depIndices.length; i++) {
    for (const d of depIndices[i] ?? []) {
      dependents[d]?.push(i);
    }
  }

  const baseDir = project !== undefined ? dirname(tsconfigOf(project)) : process.cwd();
  const byModule = new Map<string, { key: string; interface: Canonical }>();
  const verifiedExports = new Map<string, Set<string>>();
  const componentProjections: (readonly Canonical[] | undefined)[] = new Array<readonly Canonical[] | undefined>(components.length).fill(undefined);

  async function processComponent(comp: ParsedComponent): Promise<boolean> {
    const dependencies: { key: string; interface: Canonical }[] = [];
    for (const depLoc of comp.depLocs) {
      const dep = byModule.get(depLoc);
      if (dep === undefined) return false;
      if (!dependencies.includes(dep)) dependencies.push(dep);
    }
    const reqPath = join(work, `component-${comp.index}.json`);
    const reqText = canonical({
      modules: comp.modules,
      names: comp.names,
      dependencies,
      force: [],
      fuel: 12,
      mode: 8,
    });
    writeFileSync(reqPath, reqText);
    let stdout: string | null = null;
    let depKey = "paper-rules-interface";
    const depSides = comp.members.map((loc) => {
      const depPath = resolve(baseDir, loc);
      return { loc, side: existsSync(depPath) ? annotations(depPath) : null };
    });
    const needsPaperCheck = depSides.some(({ side }) =>
      side !== null && (side.refusals.length > 0 || side.calls.some((c) => !c.ok) || side.assumes.length > 0 ||
        side.calls.some((c) => c.calleeOrigin !== undefined && c.scopedCallbacks?.some((sc) => sc.callbackPre !== undefined)) ||
        Object.values(side.functions).some((f) =>
          (f.denseWrites?.length ?? 0) > 0 || (f.callbackPreChecks?.length ?? 0) > 0 || (f.importedCallbackPreTargets?.length ?? 0) > 0)),
    );
    let ordStdout: string | null = null;
    if (!needsPaperCheck) {
      try {
        ordStdout = await execFileAsync(
          prototype,
          ["--module-interface", reqPath],
          { cwd: artifacts, maxBuffer: 64 * 1024 * 1024, timeout: stepTimeoutMs },
        );
      } catch {
        ordStdout = null;
      }
    }
    const ordParsed = ordStdout !== null ? parseCanonical(ordStdout) : null;
    if (ordStdout !== null && ordParsed !== null && !hasUnestablished(ordParsed, comp.names)) {
      stdout = ordStdout;
      depKey = "paper-ordinary-interface";
    } else {
      const memberFiles = new Set(comp.members.map((loc) => resolve(baseDir, loc)));
      const sideMap: Record<string, unknown> = {};
      for (const { loc, side } of depSides) {
        const depSide = side ?? annotations(resolve(baseDir, loc));
        if (depSide.refusals.length > 0 || depSide.calls.some((c) => !c.ok) || depSide.assumes.length > 0) {
          trace(`refused annotations for ${loc}`);
          return false;
        }
        // Fail closed if this dependency relies on an imported `@callbackRequires`
        // export outside this component that is not verified under paper rules.
        for (const c of depSide.calls) {
          if (c.calleeOrigin !== undefined && c.scopedCallbacks?.some((sc) => sc.callbackPre !== undefined)) {
            const originFile = resolve(c.calleeOrigin.file);
            if (!memberFiles.has(originFile) && !(await importedCallbackPreVerified(originFile, c.calleeOrigin.name, project, verifiedExports))) {
              trace(`unverified imported @callbackRequires callee ${c.calleeOrigin.name} from ${loc}`);
              return false;
            }
          }
        }
        for (const fn of Object.values(depSide.functions)) {
          for (const t of fn.importedCallbackPreTargets ?? []) {
            const targetFile = resolve(t.file);
            if (!memberFiles.has(targetFile) && !(await importedCallbackPreVerified(targetFile, t.name, project, verifiedExports))) {
              trace(`unverified forwarded @callbackRequires target ${t.name} from ${loc}`);
              return false;
            }
          }
        }
        sideMap[loc] = depSide;
        const docFile = comp.docFiles.get(loc);
        if (docFile !== undefined && docFile !== loc) sideMap[docFile] = depSide;
      }
      const sideMapPath = join(work, `side-map-${comp.index}.json`);
      const sideMapText = JSON.stringify(sideMap);
      writeFileSync(sideMapPath, sideMapText);
      const cacheKey = createHash("sha256")
        .update(prototypeDigest()).update("\0")
        .update(reqText).update("\0")
        .update(sideMapText).digest("hex");
      const cachePath = join(paperInterfaceCacheDir, `${cacheKey}.json`);
      const verifiedCachePath = join(paperInterfaceCacheDir, `${cacheKey}.verified.json`);
      if (!cacheDisabled() && existsSync(cachePath)) {
        trace(`cache hit for ${comp.members.join(",")}`);
        stdout = readFileSync(cachePath, "utf8");
        if (existsSync(verifiedCachePath)) {
          mergeVerifiedExports(verifiedExports, parseVerifiedMap(readFileSync(verifiedCachePath, "utf8")), baseDir);
        }
        depKey = `paper-${cacheKey.slice(0, 16)}`;
      } else {
        trace(`running paper --module-interface for ${comp.members.join(",")}`);
        const verifiedOutPath = join(work, `verified-${comp.index}.json`);
        try {
          stdout = await execFileAsync(
            prototype,
            ["--module-interface", sideMapPath, reqPath, "--verified-out", verifiedOutPath],
            { cwd: artifacts, maxBuffer: 64 * 1024 * 1024, timeout: 300_000, forwardStderr: process.env.PAPER_TRACE !== undefined },
          );
          const parsedOut = parseCanonical(stdout);
          if (parsedOut !== null && isCanonicalObject(parsedOut) && isCanonicalArray(parsedOut.modules)) {
            if (!cacheDisabled()) writeAtomic(cachePath, stdout);
            if (existsSync(verifiedOutPath)) {
              const verifiedText = readFileSync(verifiedOutPath, "utf8");
              mergeVerifiedExports(verifiedExports, parseVerifiedMap(verifiedText), baseDir);
              if (!cacheDisabled()) writeAtomic(verifiedCachePath, verifiedText);
            }
            depKey = `paper-${cacheKey.slice(0, 16)}`;
          }
        } catch (e) {
          trace(`prototype --module-interface failed on ${comp.members.join(",")}: ${e instanceof Error ? e.message.slice(0, 200) : String(e)}`);
          if (ordStdout !== null && !needsPaperCheck) {
            stdout = ordStdout;
            depKey = "paper-ordinary-interface";
          } else {
            return false;
          }
        }
      }
    }
    if (stdout === null) { trace(`null stdout on ${comp.members.join(",")}`); return false; }
    const res = parseCanonical(stdout);
    if (!isCanonicalObject(res) || !isCanonicalArray(res.modules)) { trace(`bad json on ${comp.members.join(",")}: ${stdout.slice(0, 200)}`); return false; }
    const establishedDep = { key: depKey, interface: res };
    for (const loc of comp.members) byModule.set(loc, establishedDep);
    componentProjections[comp.index] = res.modules;
    return true;
  }

  // Bounded DAG scheduler: launch every component whose dependencies are done.
  // If one component fails, skip its dependents but finish unaffected components
  // so their established interfaces are retained instead of falling back to `{}`.
  const ready: number[] = [];
  for (let i = 0; i < remainingDeps.length; i++) {
    if (remainingDeps[i] === 0) ready.push(i);
  }
  const concurrency = Math.min(jobsLimit(), Math.max(1, components.length));
  let active = 0;

  await new Promise<void>((resolveAll) => {
    const pump = (): void => {
      while (active < concurrency && ready.length > 0) {
        const idx = ready.shift();
        if (idx === undefined) break;
        const comp = components[idx];
        if (comp === undefined) break;
        active++;
        void processComponent(comp).then((ok) => {
          active--;
          if (ok) {
            for (const depIdx of dependents[idx] ?? []) {
              const rem = (remainingDeps[depIdx] ?? 1) - 1;
              remainingDeps[depIdx] = rem;
              if (rem === 0) ready.push(depIdx);
            }
          }
          pump();
        });
      }
      if (active === 0 && ready.length === 0) {
        resolveAll();
      }
    };
    pump();
  });

  const projections: Canonical[] = [];
  for (const mods of componentProjections) {
    if (mods !== undefined) projections.push(...mods);
  }
  if (projections.length === 0) return null;
  const outPath = join(work, "interfaces.json");
  writeFileSync(outPath, canonical({ modules: projections }));
  return { interfaces: join("paper-interfaces", "interfaces.json"), verifiedExports };
}

async function run(file: string, project: string | undefined, quiet: boolean = false): Promise<Run> {
  const result: Run = { ordinary: "", units: new Map() };
  const trace = process.env.PAPER_TRACE !== undefined;
  const tStart = Date.now();
  // The run's directory retained: the prototype reads its parsed file.
  const ordinary = check(file, project === undefined ? undefined : tsconfigOf(project), false, undefined, true,
    { omitted: [], select: null });
  const tOrdinary = Date.now();
  const detail = "detail" in ordinary && typeof ordinary.detail === "string" ? `: ${ordinary.detail.split("\n")[0]?.slice(0, 160) ?? ""}` : "";
  result.ordinary = ordinary.status;
  if (!quiet) process.stdout.write(`ordinary: ${ordinary.status}${detail}\n`);
  const artifacts = ordinary.artifacts;
  if (!existsSync(join(artifacts, "fragment.json"))) {
    result.error = "detail" in ordinary && typeof ordinary.detail === "string"
      ? ordinary.detail
      : `ordinary check ended with ${ordinary.status}`;
    return result;
  }
  const side = annotations(resolve(file));
  const tAnnot = Date.now();
  // The interfaces the ordinary check read: its imports' established module
  // interfaces where it established them, else paper-established interfaces
  // where dependencies need the paper's rules (computed first so exports
  // already verified under paper rules by `--module-interface` are reused by
  // `@callbackRequires` without running the dependency twice).
  const established = join("interfaces", "interfaces.json");
  const estPath = join(artifacts, established);
  const estComplete = existsSync(estPath) && (() => {
    const parsed = parseCanonical(readFileSync(estPath, "utf8"));
    return parsed !== null && !hasUnestablished(parsed);
  })();
  const resolvedPaper = estComplete ? null : await resolvePaperInterfaces(artifacts, project);
  const interfaces = resolvedPaper?.interfaces ?? established;
  const verifiedExports = resolvedPaper?.verifiedExports ?? new Map<string, Set<string>>();
  const tIfaces = Date.now();
  // Verify any imported `@callbackRequires` callee or forwarding target under
  // the paper-rules prototype before accepting its clauses (reusing exports
  // already verified above; falling back to `run` when an export has the
  // ordinary effect and was skipped by `--module-interface`).
  const importedCbPreFailures = new Map<string, string>();
  for (const c of side.calls) {
    if (c.calleeOrigin !== undefined && c.scopedCallbacks?.some((sc) => sc.callbackPre !== undefined)) {
      if (!(await importedCallbackPreVerified(c.calleeOrigin.file, c.calleeOrigin.name, project, verifiedExports))) {
        c.scopedCallbacks = c.scopedCallbacks.map((sc) => ({ span: sc.span, paramIndex: sc.paramIndex }));
        importedCbPreFailures.set(c.caller, `imported callee ${c.callee} did not pass paper-rules @callbackRequires verification`);
      }
    }
  }
  for (const [fname, fn] of Object.entries(side.functions)) {
    for (const t of fn.importedCallbackPreTargets ?? []) {
      if (!(await importedCallbackPreVerified(t.file, t.name, project, verifiedExports))) {
        importedCbPreFailures.set(fname, `forwarded imported callee ${t.name} did not pass paper-rules @callbackRequires verification`);
      }
    }
  }
  const tCbPre = Date.now();
  const sidePath = join(artifacts, "paper-side.json");
  const sideText = JSON.stringify(side);
  writeFileSync(sidePath, sideText);
  const key = sourceKey(artifacts);
  const fragText = readFileSync(join(artifacts, "fragment.json"), "utf8");
  const ifacesFull = join(artifacts, interfaces);
  if (!existsSync(ifacesFull)) {
    mkdirSync(dirname(ifacesFull), { recursive: true });
    writeFileSync(ifacesFull, '{"modules":[]}\n');
  }
  const ifacesText = readFileSync(ifacesFull, "utf8");
  const verdictCacheKey = createHash("sha256")
    .update(prototypeDigest()).update("\0")
    .update(fragText).update("\0")
    .update(ifacesText).update("\0")
    .update(sideText).update("\0")
    .update(key).digest("hex");
  const verdictCachePath = join(paperVerdictCacheDir, `${verdictCacheKey}.jsonl`);
  if (trace) process.stderr.write(`paper-rules: file=${file} artifacts=${artifacts} estComplete=${estComplete} interfaces=${interfaces}\n`);
  let out: string;
  if (!cacheDisabled() && !process.env.PAPER_PROFILE && existsSync(verdictCachePath)) {
    if (trace) process.stderr.write(`paper-rules: verdict cache hit for ${file}\n`);
    out = readFileSync(verdictCachePath, "utf8");
  } else {
    out = execFileSync(prototype, [sidePath, "fragment.json", interfaces,
      key, "12"], { cwd: artifacts, encoding: "utf8", maxBuffer: 64 * 1024 * 1024, stdio: ["ignore", "pipe", trace ? "inherit" : "ignore"], timeout: 300_000 });
    if (!cacheDisabled() && out.split("\n").some((l) => l.startsWith("{"))) {
      writeAtomic(verdictCachePath, out);
    }
  }
  const tProto = Date.now();
  if (trace) {
    process.stderr.write(
      `timing ${file}: ordinary=${tOrdinary - tStart}ms annot=${tAnnot - tOrdinary}ms ifaces=${tIfaces - tAnnot}ms cbPre=${tCbPre - tIfaces}ms proto=${tProto - tCbPre}ms total=${tProto - tStart}ms\n`,
    );
  }
  const failed = new Map([
    ...side.refusals.map((r): [string, string] => [r.unit, r.reason]),
    ...side.calls.filter((c) => !c.ok).map((c): [string, string] => [c.caller, c.reason ?? "instance"]),
    ...side.assumes.filter((a) => !a.ok).map((a): [string, string] => [a.caller, `assume at line ${a.line}: ${a.reason ?? "form"}`]),
    ...importedCbPreFailures,
  ]);
  for (const line of out.split("\n").filter((l) => l.startsWith("{"))) {
    const parsed: unknown = JSON.parse(line);
    if (!isVerdict(parsed)) continue;
    const name = parsed.unit.split("@")[0] ?? parsed.unit;
    const inst = failed.get(name);
    const verdict = inst !== undefined ? `refused: ${inst}`
      : parsed.acceptedUnderPaperRules ? `accepted under the paper's rules (assumes ${parsed.assumed ?? "?"}` +
          `${(parsed.assumes ?? []).map((a) => `; assumes ${a}`).join("")})`
      : parsed.accepted ? "accepted"
      : `refused: ${process.env.PAPER_TRACE ? (parsed.refusal ?? "") : (parsed.refusal ?? "").split("\n")[0]?.slice(0, 160)}`;
    result.units.set(name, { kind: verdict.startsWith("refused") ? "refused" : "accepted", text: verdict });
    if (!quiet) process.stdout.write(`prototype: ${name}: ${verdict}\n`);
  }
  return result;
}

/** The expectations: per file, the ordinary check's status and each unit's
 * verdict under the prototype. */
interface Expected { [file: string]: { ordinary: string; units: Record<string, "accepted" | "refused"> } }

function isExpected(v: unknown): v is Expected {
  return typeof v === "object" && v !== null && !Array.isArray(v);
}

function parseRunJson(text: string): Run {
  const raw: unknown = JSON.parse(text);
  if (typeof raw !== "object" || raw === null || !("ordinary" in raw) || typeof raw.ordinary !== "string" ||
      !("units" in raw) || typeof raw.units !== "object" || raw.units === null || Array.isArray(raw.units)) {
    throw new Error(`malformed worker Run JSON: ${text.slice(0, 200)}`);
  }
  const units = new Map<string, { kind: "accepted" | "refused"; text: string }>();
  for (const [name, entry] of Object.entries(raw.units)) {
    if (typeof entry !== "object" || entry === null || !("kind" in entry) || !("text" in entry) ||
        (entry.kind !== "accepted" && entry.kind !== "refused") || typeof entry.text !== "string") {
      throw new Error(`malformed worker unit entry for ${name}`);
    }
    units.set(name, { kind: entry.kind, text: entry.text });
  }
  const errorVal = "error" in raw && typeof raw.error === "string" ? raw.error : undefined;
  return errorVal === undefined ? { ordinary: raw.ordinary, units } : { ordinary: raw.ordinary, error: errorVal, units };
}

function runWorker(filePath: string, projectDir: string | undefined): Promise<Run> {
  return new Promise((resolvePromise, rejectPromise) => {
    const workerArgs = [import.meta.filename, "--worker", "--json", filePath,
      ...(projectDir === undefined ? [] : ["--project", projectDir])];
    execFile(
      process.execPath,
      workerArgs,
      { maxBuffer: 64 * 1024 * 1024 },
      (err, stdout, stderr) => {
        if (err !== null) {
          const detail = stderr.trim();
          rejectPromise(new Error(`worker failed for ${filePath}: ${detail.length > 0 ? detail : err.message}`));
          return;
        }
        try {
          resolvePromise(parseRunJson(stdout));
        } catch (parseErr) {
          rejectPromise(parseErr instanceof Error ? parseErr : new Error(String(parseErr)));
        }
      },
    );
  });
}

function jobsLimit(): number {
  const raw = process.env.TSCERT_JOBS;
  if (raw !== undefined) {
    const n = Number.parseInt(raw, 10);
    if (Number.isFinite(n) && n >= 1) return n;
  }
  return Math.min(4, Math.max(1, cpus().length));
}

/** Every listed file against its expectations: a table, and a failing exit on
 * any difference, a missing unit included. Runs files concurrently up to
 * `TSCERT_JOBS` (default `min(4, cpus)`), printing in deterministic order. */
async function checkAll(path: string): Promise<void> {
  const parsed: unknown = JSON.parse(readFileSync(path, "utf8"));
  if (!isExpected(parsed)) throw new Error(`${path}: an object of files`);
  const dir = dirname(resolve(path));
  const entries = Object.entries(parsed);
  const concurrency = Math.min(jobsLimit(), Math.max(1, entries.length));
  const results: (Run | undefined)[] = new Array<Run | undefined>(entries.length).fill(undefined);

  if (concurrency <= 1) {
    for (let i = 0; i < entries.length; i++) {
      const entry = entries[i];
      if (entry !== undefined) results[i] = await run(join(dir, entry[0]), dir, true);
    }
  } else {
    let nextIdx = 0;
    const worker = async (): Promise<void> => {
      while (true) {
        const idx = nextIdx++;
        if (idx >= entries.length) return;
        const entry = entries[idx];
        if (entry === undefined) return;
        results[idx] = await runWorker(join(dir, entry[0]), dir);
      }
    };
    const workers: Promise<void>[] = [];
    for (let w = 0; w < concurrency; w++) workers.push(worker());
    await Promise.all(workers);
  }

  let failures = 0;
  for (let i = 0; i < entries.length; i++) {
    const entry = entries[i];
    const got = results[i];
    if (entry === undefined || got === undefined) continue;
    const [file, want] = entry;
    const okOrdinary = got.ordinary === want.ordinary;
    if (!okOrdinary) failures++;
    process.stdout.write(`${okOrdinary ? "ok  " : "FAIL"} ${file} (ordinary): expected ${want.ordinary}, got ${got.ordinary}\n`);
    for (const [unit, kind] of Object.entries(want.units)) {
      const actual = got.units.get(unit);
      const ok = actual?.kind === kind;
      if (!ok) failures++;
      process.stdout.write(`${ok ? "ok  " : "FAIL"} ${file} ${unit}: expected ${kind}, got ${actual?.text ?? "no verdict"}\n`);
    }
    for (const unit of got.units.keys())
      if (!(unit in want.units)) { failures++; process.stdout.write(`FAIL ${file} ${unit}: no expectation\n`); }
  }
  process.stdout.write(`${failures === 0 ? "all expectations met" : `${failures} mismatches`}\n`);
  if (failures > 0) process.exitCode = 1;
}

function runAccepted(res: Run): boolean {
  if (res.error !== undefined || res.units.size === 0) return false;
  for (const v of res.units.values()) {
    if (v.kind !== "accepted") return false;
  }
  return true;
}

function formatRunJson(file: string, res: Run): Record<string, unknown> {
  const unitsObj: Record<string, { kind: "accepted" | "refused"; text: string }> = {};
  for (const [k, v] of res.units) unitsObj[k] = v;
  const accepted = runAccepted(res);
  const status = res.error !== undefined ? "error" : accepted ? "accepted" : "refused";
  return {
    source: file,
    status,
    ordinary: res.ordinary,
    assumed: "effectKeptFactsSurvive",
    ...(res.error === undefined ? {} : { detail: res.error }),
    units: unitsObj,
  };
}

/** Run the effect-polymorphic CLI (`tscert --effects` / `tscert-paper`) over `rawArgs`. */
export async function runPaperCli(rawArgs: readonly string[]): Promise<void> {
  const args = [...rawArgs];
  const usage = "tscert --effects [--batch] file.ts [more-files.ts ...] [--project tsconfig-or-directory] [--json]\n" +
    "       tscert-paper --check expected.json";
  if (args.length === 1 && (args[0] === "--help" || args[0] === "-h")) {
    process.stdout.write(
      `Usage: ${usage}\n\n` +
      "Runs TScert's paper-rules mode (bounded effect variables `AtMost<P>`, confined\n" +
      "`@state` via `Effects<P, T>` / `Join<E, P>`, and `@callbackRequires`).\n\n" +
      "Options:\n" +
      "  --project <dir>   TypeScript project directory or tsconfig.json\n" +
      "  --batch           Verify multiple files (prints one JSON line per file with --json)\n" +
      "  --json            Emit structured JSON verdicts\n" +
      "  --check <file>    Verify every file in an expectations JSON manifest\n\n" +
      "Exit codes: 0 = all units accepted under the paper's rules, 1 = refused/error, 2 = usage.\n" +
      "Trust boundary: paper-mode acceptance rests on the `effectKeptFactsSurvive` axiom\n" +
      "(separate from ordinary `tscert`'s proved `unitAccepted_sound` verdict).\n" +
      "Add `\"@cristianoc/tscert/paper\"` to `compilerOptions.types` for paper-mode declarations.\n",
    );
    return;
  }
  const workerIdx = args.indexOf("--worker");
  const workerMode = workerIdx >= 0;
  if (workerMode) args.splice(workerIdx, 1);
  const jsonIdx = args.indexOf("--json");
  const jsonMode = jsonIdx >= 0;
  if (jsonMode) args.splice(jsonIdx, 1);
  const batchIdx = args.indexOf("--batch");
  const batchMode = batchIdx >= 0;
  if (batchMode) args.splice(batchIdx, 1);
  const checkAt = args.indexOf("--check");
  const expectations = checkAt < 0 ? undefined : args.splice(checkAt, 2)[1];
  const at = args.indexOf("--project");
  const project = at < 0 ? undefined : args.splice(at, 2)[1];

  try {
    if (expectations !== undefined) {
      await checkAll(expectations);
      return;
    }
    if (args.length === 0 || (!batchMode && args.length !== 1) || (at >= 0 && project === undefined)) {
      process.stderr.write(`Usage: ${usage}\n`);
      process.exitCode = 2;
      return;
    }
    if (workerMode) {
      const file = args[0];
      if (file === undefined) {
        process.exitCode = 2;
        return;
      }
      readFileSync(file);
      const res = await run(file, project, true);
      const unitsObj: Record<string, { kind: "accepted" | "refused"; text: string }> = {};
      for (const [k, v] of res.units) unitsObj[k] = v;
      process.stdout.write(`${JSON.stringify({ ordinary: res.ordinary, ...(res.error === undefined ? {} : { error: res.error }), units: unitsObj })}\n`);
      return;
    }
    if (batchMode) {
      const concurrency = Math.min(jobsLimit(), Math.max(1, args.length));
      const results: (Run | undefined)[] = new Array<Run | undefined>(args.length).fill(undefined);
      let nextPrint = 0;
      let finishedCount = 0;
      let acceptedFiles = 0;
      let totalAccepted = 0;
      let totalRefused = 0;
      let allOk = true;
      const reportProgress = (f: string, res: Run): void => {
        finishedCount++;
        let acc = 0;
        let ref = 0;
        for (const v of res.units.values()) {
          if (v.kind === "accepted") acc++;
          else ref++;
        }
        const status = res.error !== undefined ? "error" : runAccepted(res) ? "accepted" : "refused";
        process.stderr.write(`[${finishedCount}/${args.length}] ${f}: ${status} (${acc}/${acc + ref})\n`);
      };
      const flush = (): void => {
        while (nextPrint < args.length) {
          const f = args[nextPrint];
          const res = results[nextPrint];
          if (res === undefined) break;
          nextPrint++;
          if (f === undefined) continue;
          const ok = runAccepted(res);
          if (ok) acceptedFiles++;
          else allOk = false;
          for (const v of res.units.values()) {
            if (v.kind === "accepted") totalAccepted++;
            else totalRefused++;
          }
          if (jsonMode) {
            process.stdout.write(`${JSON.stringify(formatRunJson(f, res))}\n`);
          } else {
            process.stdout.write(`=== ${f}\n`);
            process.stdout.write(`ordinary: ${res.ordinary}${res.error !== undefined ? `: ${res.error.split("\n")[0]?.slice(0, 160) ?? ""}` : ""}\n`);
            for (const [name, v] of res.units) {
              process.stdout.write(`prototype: ${name}: ${v.text}\n`);
            }
          }
        }
      };
      if (concurrency <= 1 || args.length === 1) {
        for (let i = 0; i < args.length; i++) {
          const f = args[i];
          if (f === undefined) continue;
          let res: Run;
          try {
            readFileSync(f);
            res = await run(f, project, true);
          } catch (err) {
            res = { ordinary: "error", error: err instanceof Error ? err.message : String(err), units: new Map() };
          }
          results[i] = res;
          reportProgress(f, res);
          flush();
        }
      } else {
        let nextIdx = 0;
        const worker = async (): Promise<void> => {
          while (true) {
            const idx = nextIdx++;
            if (idx >= args.length) return;
            const f = args[idx];
            if (f === undefined) return;
            let res: Run;
            try {
              readFileSync(f);
              res = await runWorker(f, project);
            } catch (err) {
              res = { ordinary: "error", error: err instanceof Error ? err.message : String(err), units: new Map() };
            }
            results[idx] = res;
            reportProgress(f, res);
            flush();
          }
        };
        const workers: Promise<void>[] = [];
        for (let w = 0; w < concurrency; w++) workers.push(worker());
        await Promise.all(workers);
      }
      flush();
      if (!jsonMode) {
        process.stdout.write(
          `paper-rules: ${acceptedFiles}/${args.length} files accepted (${totalAccepted}/${totalAccepted + totalRefused} units${totalRefused > 0 ? `, ${totalRefused} refused` : ""})\n`,
        );
      }
      if (!allOk) process.exitCode = 1;
      return;
    }
    const file = args[0];
    if (file === undefined) {
      process.stderr.write(`Usage: ${usage}\n`);
      process.exitCode = 2;
      return;
    }
    try {
      readFileSync(file);
    } catch (err) {
      const detail = err instanceof Error ? err.message : String(err);
      if (jsonMode) {
        process.stdout.write(`${JSON.stringify({ source: file, status: "error", ordinary: "error", assumed: "effectKeptFactsSurvive", detail, units: {} }, null, 2)}\n`);
      } else {
        process.stderr.write(`${detail}\n`);
      }
      process.exitCode = 1;
      return;
    }
    const res = await run(file, project, jsonMode);
    if (jsonMode) {
      process.stdout.write(`${JSON.stringify(formatRunJson(file, res), null, 2)}\n`);
    } else if (res.error !== undefined) {
      process.stderr.write(`${res.error}\n`);
    }
    if (!runAccepted(res)) process.exitCode = 1;
  } finally {
    closeParser();
  }
}

const isEntryPoint = (): boolean => {
  try {
    return process.argv[1] !== undefined && realpathSync(process.argv[1]) === realpathSync(import.meta.filename);
  } catch {
    return false;
  }
};

if (isEntryPoint()) {
  await runPaperCli(process.argv.slice(2));
}
