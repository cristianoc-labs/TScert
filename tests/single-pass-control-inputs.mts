// The single pass's controls' inputs, read by the suite of its controls
// (tests/single-pass-controls.mts): the forced proposals, and the store-boundary controls of the
// per-SCC unit stage (dev/module-interface-controls.mts runs them alone).
import { spawnSync } from "node:child_process";
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import assert from "node:assert/strict";
import { invokeProcess, Recorder, type AttemptRecord, type Invoked } from "../pipeline/stages.mts";
import { verifierBuild, verifierCall } from "../pipeline/stage-execution.mts";
import { scheduleUnits } from "../pipeline/unit-scheduler.mts";

/** A forced proposal (`--force-proposals <force>`): the pass's type computation
 * states something false at the case's unit. A positive one's unit is
 * accepted unforced, with every unit it depends on; every one's unit is
 * refused under its force, at the refusal `at` matches where it states one. */
export type ForcedProposal = { file: string; unit: string; force: string; positive?: boolean; at?: RegExp };
/** Forced proposals: unsafe programs remain refused; the positive declaration,
 * growth and copy cases are accepted unforced and refused at the false proposal. */
export const forcedProposals: readonly ForcedProposal[] = [
  { file: "stated-signatures-presence", unit: "signatures@605", force: "path-callees", positive: true },
  { file: "invalid-native-promise-invariant-result", unit: "widen@89", force: "instances", positive: true },
  { file: "early-let-literal", unit: "families@954", force: "early-contracts", positive: true },
  { file: "blocker-spread-tuple-field", unit: "returned@867", force: "objects", positive: true },
  { file: "blocker-prep-assign-error-value", unit: "absent@86", force: "copy-exclusions", positive: true },
  { file: "for-of-host-iterables", unit: "sum@631", force: "iteration-values", positive: true },
  { file: "optional-call-loop-cell", unit: "collect@300", force: "chains", positive: true },
  { file: "typed-array-float64", unit: "getKerning@474", force: "field-writes", positive: true },
  { file: "evolving-bindings", unit: "captured@736", force: "evolving", positive: true },
  { file: "array-first-use", unit: "tuple@268", force: "first-use", positive: true },
  { file: "object-growth", unit: "grow@191", force: "growth", positive: true },
  { file: "array-spread", unit: "spreadTuple@500", force: "copy-indexes", positive: true },
  { file: "invalid-method-effect-stated-throw-caught", unit: "wrong@596", force: "literals" },
  { file: "invalid-node-assert-catch-continue", unit: "rows@339", force: "literals" },
  { file: "invalid-cell-truthiness-narrowing", unit: "kept@176", force: "stale" },
  // (its early binding `cache` is also held at its written contract, `early-contracts`: forced with both)
  { file: "module-cache-before-initialization", unit: "rhs@341", force: "cells,early-contracts", positive: true },
  { file: "fresh-separation", unit: "handlerCell@1404", force: "cells", positive: true },
  { file: "module-cells-written-in-turn", unit: "aside@399", force: "cells", positive: true },
  { file: "early-bindings", unit: "count@471", force: "early", positive: true },
  { file: "invalid-exceptional-handler-fact", unit: "wrong@336", force: "throws" },
  { file: "invalid-object-spread-two-sources", unit: "count@156", force: "spreads" },
  { file: "invalid-keyed-read", unit: "pick@70", force: "keys" },
  { file: "invalid-declaration-pop-callback", unit: "dropped@359", force: "callees" },
  { file: "certified-value-import", unit: "tallies@829", force: "imports", positive: true },
  { file: "invalid-certified-write-value-import", unit: "zeros@319", force: "imports" },
  { file: "returned-closure-footprint", unit: "lazyRegExp@461", force: "results", positive: true },
  { file: "invalid-returned-closure-footprint", unit: "lastRead@421", force: "results" },
  { file: "invalid-compiler-api-guard-loop-partial", unit: "names@203", force: "guards" },
  { file: "invalid-read-narrows-write", unit: "wrong@187", force: "reads" },
  { file: "invalid-read-narrows-closure", unit: "wrong@153", force: "reads" },
  { file: "invalid-slot-path-call", unit: "keyText@477", force: "paths" },
  { file: "invalid-path-witness-alias", unit: "wrong@82", force: "paths" },
  { file: "invalid-closure-offer-narrower-mutation", unit: "wrong@275", force: "offers" },
  { file: "invalid-field-narrowing-for-of-callback", unit: "count@323", force: "loops" },
  { file: "invalid-field-narrowing-for-of-closure", unit: "count@343", force: "loops" },
  { file: "invalid-unassigned-let", unit: "readBeforeAssignment@113", force: "decided" },
  { file: "invalid-generic-closure-effect", unit: "stale@197", force: "schemes" },
  { file: "invalid-map-fresh-alias", unit: "drained@188", force: "callbacks" },
  { file: "invalid-map-fresh-reassigned", unit: "drained@156", force: "fresh" },
  { file: "invalid-closure-default-effect", unit: "stale@264", force: "defaults" },
  { file: "for-of-program-iterable", unit: "sum@2547", force: "binds", positive: true },
  { file: "bind-union-host", unit: "total@1704", force: "binds", positive: true },
  { file: "union-callee", unit: "renderEither@283", force: "arms", positive: true },
  { file: "invalid-compiler-api-guard-loop-finally", unit: "names@210", force: "finally" },
  { file: "invalid-closure-graph-captured-cell", unit: "counter@170", force: "never" },
  { file: "invalid-type-parameter-meet-narrowing", unit: "present@127", force: "meets" },
  { file: "invalid-negated-disjunction-saved", unit: "wrong@91", force: "implications" },
  { file: "invalid-closure-cell-capture-narrowed", unit: "wrong@181", force: "captures" },
  { file: "invalid-object-spread-width-replaced", unit: "wrong@385", force: "objects" },
  { file: "invalid-class-static-inherited-rest", unit: "rest@276", force: "spreads" },
  { file: "invalid-async-throw-only-arrow", unit: "wrong@347", force: "no-return" },
  { file: "invalid-async-throw-only-expression", unit: "wrong@361", force: "no-return" },
  { file: "invalid-async-throw-only-object-method", unit: "wrong@369", force: "no-return" },
  { file: "invalid-method-effect-throw-caught", unit: "wrong@487", force: "no-return" },
  { file: "map-stable-set", unit: "distinct@238", force: "steps", positive: true },
  { file: "loop-head-contents", unit: "continued@413", force: "head-entry", positive: true },
  { file: "returntype-guard", unit: "isName@125", force: "start-facts", positive: true },
  // An object default proposed at a type its literal `{}` does not meet.
  { file: "blocker-census-options-default", unit: "config@148", force: "objects", positive: true, at: /expression at node \d+: Verification\.Tm\.makeAt/ },
  // An unbounded element read typed without its missing arm, refused at the read.
  { file: "computed-alias", unit: "concrete@793", force: "elements", positive: true, at: /expression at node \d+: Verification\.Tm\.elemAt/ },
  // An optional field's read proposed without `undefined`: refused at the read.
  { file: "blocker-census-options-default", unit: "config@148", force: "optional-reads", positive: true,
    at: /expression at node \d+: Verification\.Tm\.readAt/ },
  // Each parameter proposed at `undefined`, narrower than its annotation: refused at the edge into the
  // unit's entry. An `unknown` parameter; a `void` one; a dictionary with a named view; a `keyof`
  // naming a unique symbol.
  { file: "type-guards", unit: "describe@1103", force: "annotations", positive: true, at: /edge from node \d+ to node 0/ },
  { file: "void-source-values", unit: "compareArguments@169", force: "annotations", positive: true,
    at: /edge from node \d+ to node 0/ },
  { file: "index-signature-uninherited-key", unit: "preserveMixed@877", force: "annotations", positive: true,
    at: /edge from node \d+ to node 0/ },
  { file: "keyof-unique-symbol", unit: "nameOf@901", force: "annotations", positive: true,
    at: /edge from node \d+ to node 0/ },
  // An array literal's spread of strings proposed at its number[] contract, refused at the literal
  // (no positive unit: the force skips a check that compatible operands pass).
  { file: "invalid-array-literal-spread", unit: "mixed@16", force: "array-spreads", at: /expression at node \d+: Verification\.Tm\.arrLit/ },
  { file: "invalid-dense-spread-element", unit: "wrong@16", force: "array-spreads", at: /expression at node \d+: Verification\.Tm\.arrLit/ },
  // Loop-head proposals the pass infers with nothing supplied, each forced false: refused at the head.
  { file: "adjacent-pair-reads", unit: "pairProducts@382", force: "head-counters", positive: true },
  { file: "precondition-lengths", unit: "dot@1056", force: "head-carried", positive: true },
  { file: "written-ensures", unit: "zeros@185", force: "head-inputs", positive: true },
  { file: "stated-argument-path", unit: "measure@1234", force: "head-separations", positive: true },
  { file: "element-write-keeps-lengths", unit: "f@364", force: "head-paired", positive: true },
  { file: "blocker-pretext-code-point-at-assertion", unit: "astral@478", force: "head-kinds", positive: true },
  { file: "assignment-call-postcondition", unit: "sumBreaks@578", force: "head-ensures", positive: true },
  { file: "logical-guard-reads", unit: "nonzeroPrefix@277", force: "head-entails", positive: true },
  { file: "quantified-element-reads", unit: "sumUpTo@875", force: "head-every", positive: true },
  { file: "blocker-pretext-constant-implication-statements", unit: "advances@698", force: "head-implications", positive: true },
  { file: "cursor-invariant-loop-write", unit: "nextMarked@694", force: "head-exits", positive: true },
  { file: "invalid-sealed-handle-resize", unit: "lastFlag@693", force: "head-restated", positive: true },
  { file: "invalid-guarded-invariant-short", unit: "narrowing@988", force: "head-guards", positive: true },
  { file: "typed-array-prefix-write", unit: "buildPostfixPrefix@1463", force: "head-elements", positive: true },
  { file: "bounds-quantified-invariant", unit: "read@286", force: "head-every", positive: true },
  { file: "stated-region-fresh", unit: "marks@424", force: "head-region-values", positive: true },
  { file: "stated-region-lazy", unit: "longer@595", force: "head-region-cells", positive: true },
  { file: "stated-region-steps", unit: "scan@828", force: "head-region-facts", positive: true },
  { file: "stated-slot-collect", unit: "collect@696", force: "head-region-fields", positive: true },
  { file: "quantified-freshness-builder", unit: "build@303", force: "head-apart", positive: true },
  { file: "cursor-invariant-after-writing-call", unit: "countMarked@1378", force: "head-called", positive: true },
  { file: "cursor-invariant-after-writing-call", unit: "countMarked@1378", force: "head-eliminated", positive: true },
  { file: "loop-head-read-links", unit: "sumVia@301", force: "head-links", positive: true },
  // One program point's proposal forced (`point@<start>-<end>`, its source span): the first of its
  // type's members, else `true` (`false` for `true`); the walk goes on with the computed type.
  // A parameter read in `&&`'s right operand, `v` of `Number.isSafeInteger(v)`: refused at the edge into
  // the call's statement, whose state the proposal must hold.
  { file: "logical-narrowing-past-reads", unit: "untested@879", force: "point@968-969", positive: true,
    at: /source incoming edge obligation at \[931,970\)/ },
  // `n` of `return n.x` where `n.kind === 1 || b.kind === 2` holds, proposed at the arm owning `x`
  // (one of three): the read of `x` is still refused, at the arms the pass holds for `n`.
  { file: "invalid-field-test-disjunction", unit: "either@238", force: "point@389-390",
    at: /source expression obligation at \[389,392\): refused at a read: read of a field 'x' the contract does not name/ },
  // The second test's read `k.name` past the first test's failure, and the negation
  // `!(k.name === "a" || k.name === "b")` as `&&`'s left operand.
  { file: "negated-disjunction-test", unit: "rest@426", force: "point@485-491", positive: true,
    at: /source expression obligation at \[485,491\): evidence search failed: no derivation of its node-typing claim/ },
  { file: "negated-disjunction-test", unit: "operand@1555", force: "point@1607-1642", positive: true,
    at: /source expression obligation at \[1607,1642\): evidence search failed: no derivation of its node-typing claim/ },
  // `new Decline()`, a constructed error: its member read is then refused at the type proposed.
  { file: "error-subclass", unit: "omitted@902", force: "point@931-944", positive: true,
    at: /a member of a primitive is read from \[\[Boolean\.prototype\]\]/ },
  // `k` at the test for "b" after `k.kind` failed "a", and `o` at the test for 2 after `o.op` failed 1.
  { file: "field-contents-exclusion", unit: "chained@869", force: "point@936-937", positive: true,
    at: /source expression obligation at \[936,937\): evidence search failed: no derivation of its node-typing claim/ },
  { file: "field-contents-exclusion", unit: "numbered@1144", force: "point@1204-1205", positive: true,
    at: /source expression obligation at \[1204,1205\): evidence search failed: no derivation of its node-typing claim/ },
  // A module cell's checked access in an update and a logical assignment: `reason` of `reason ??= why`,
  // `label` of `label ||= why`, the result of `++generation`.
  { file: "blocker-module-assignment", unit: "retire@1026", force: "point@1058-1064", positive: true,
    at: /source expression obligation at \[1058,1064\): evidence search failed: no derivation of its node-typing claim/ },
  { file: "blocker-module-assignment", unit: "name@1271", force: "point@1309-1314", positive: true,
    at: /source expression obligation at \[1309,1314\): evidence search failed: no derivation of its node-typing claim/ },
  { file: "blocker-module-assignment", unit: "next@751", force: "point@807-819", positive: true,
    at: /source expression obligation at \[807,819\): evidence search failed: no derivation of its expression-claim claim/ },
  // An enum's reverse key read, `Open[k]`.
  { file: "enum-reverse-keys", unit: "openName@708", force: "point@756-763", positive: true,
    at: /source expression obligation at \[756,763\): evidence search failed: no derivation of its node-typing claim/ },
  // The receiver `b` of `b.n`, a parameter that may be `undefined`.
  { file: "nullish-member-reads", unit: "size@534", force: "point@646-647", positive: true,
    at: /source expression obligation at \[646,647\): evidence search failed: no derivation of its node-typing claim/ },
  // `value.toString()`, read from `Function.prototype`.
  { file: "blocker-function-member-read", unit: "runs@561", force: "point@647-663", positive: true,
    at: /source expression obligation at \[647,663\): evidence search failed: no derivation of its node-typing claim/ }
];

function record(v: unknown): Record<string, unknown> {
  if (v === null || typeof v !== "object" || Array.isArray(v)) throw Error("expected object");
  return v as Record<string, unknown>; // asserted: checked non-null, non-array object
}
function list(v: unknown): unknown[] {
  if (!Array.isArray(v)) throw Error("expected array");
  return v;
}
function parsed(path: string): Record<string, unknown> {
  const v: unknown = JSON.parse(readFileSync(path, "utf8"));
  return record(v);
}

/** Run a sequence of JSON-line requests against `--unit-worker 8`. */
export function runUnitWorker(requests: readonly unknown[]): Record<string, unknown>[] {
  const input = requests.map((r) => JSON.stringify(r)).join("\n") + "\n";
  const p = spawnSync(verifierBuild, ["--unit-worker", "8"], {
    input,
    encoding: "utf8",
    maxBuffer: 1 << 28,
  });
  assert.equal(p.status, 0, `--unit-worker 8 failed: ${p.stderr}`);
  return p.stdout.trimEnd().split("\n").map((line) => record(JSON.parse(line)));
}

/** Check a caller unit against a callee's published `FunctionInterface` from
 * its imported module, with an optional mutation applied to the callee's
 * `RowTable`. Returns whether `check-unit` accepted and the rendered physical
 * refusal text (empty when accepted). */
export function checkCalleeWithRowTable(
  fragmentPath: string,
  calleeName: string,
  callerName: string,
  mutateRowTable?: (rowTable: Record<string, unknown>, calleeIface: Record<string, unknown>) => void,
): { accepted: boolean; refusal: string; rowTable: Record<string, unknown> } {
  const ast = parsed(fragmentPath);
  const modules = list(ast.modules).map(record);
  const mod = modules.find((m) =>
    list(m.functions).map(record).some((f) => f.name === calleeName));
  assert(mod !== undefined, `module defining ${calleeName}`);
  const modAst: Record<string, unknown> = {
    file: mod.location,
    sourceSha256: mod.sourceSha256,
    declarations: mod.declarations,
    init: mod.init,
    functions: mod.functions,
    modules: [],
    omittedMentions: [],
  };
  const budget = { rounds: 4096, select: true, rerun: true };
  const [projCallee] = runUnitWorker([{
    op: "project-unit",
    ast: modAst,
    location: mod.location,
    members: [{ declaration: { name: calleeName, overload: 0 } }],
    callees: [],
    bindings: [],
    unbound: [],
    fuel: 12,
    budget,
    force: [],
    counting: false,
    familySelection: "",
  }]);
  assert(projCallee.input !== undefined, `project callee ${calleeName}: ${JSON.stringify(projCallee)}`);
  const [chkCallee] = runUnitWorker([{ op: "check-unit", input: projCallee.input }]);
  const calleeVerdict = record(chkCallee.verdict);
  assert.equal(calleeVerdict.accepted, true, `callee ${calleeName} accepted: ${JSON.stringify(calleeVerdict)}`);
  const members = list(record(chkCallee.interface).members);
  const entry = members.find((pair) => Array.isArray(pair) && pair[0] === calleeName);
  assert(Array.isArray(entry), `published member ${calleeName}`);
  const iface = record(structuredClone(entry[1]));
  assert.equal(iface.certified, true, `${calleeName} certified`);
  const rowTable = record(iface.rowTable);
  if (mutateRowTable !== undefined) mutateRowTable(rowTable, iface);
  const mainAst: Record<string, unknown> = { ...ast, modules: [] };
  const calleeReq = {
    op: "project-unit",
    ast: mainAst,
    location: ast.file,
    members: [{ declaration: { name: callerName, overload: 0 } }],
    callees: [[calleeName, {
      kind: "certified",
      effect: iface.effect,
      ensures: iface.ensures,
      guard: iface.guard,
      rowTable,
      unit: `callee:${calleeName}#${calleeName}`,
    }]],
    bindings: [],
    unbound: [],
    fuel: 12,
    budget,
    force: [],
    counting: false,
    familySelection: "",
  };
  const [projCaller] = runUnitWorker([calleeReq]);
  assert(projCaller.input !== undefined, `project caller ${callerName}: ${JSON.stringify(projCaller)}`);
  const [chkCaller] = runUnitWorker([{ op: "check-unit", input: projCaller.input }]);
  const callerVerdict = record(chkCaller.verdict);
  if (callerVerdict.accepted === true) return { accepted: true, refusal: "", rowTable };
  const [rendered] = runUnitWorker([{ ...calleeReq, op: "render-refusal", verdict: callerVerdict }]);
  const detail = typeof rendered.refusal === "string"
    ? rendered.refusal
    : typeof rendered.elaboration === "string"
      ? rendered.elaboration
      : typeof callerVerdict.elaboration === "string"
        ? callerVerdict.elaboration
        : JSON.stringify(callerVerdict);
  return { accepted: false, refusal: detail, rowTable };
}

/** The store-boundary controls of the per-SCC `"unit"` stage over a fragment
 * with implementation imports: a forged stored unit entry is recomputed, an
 * edited module misses, forced proposals and selected roots key apart,
 * reordered modules reach the same keys, forced executions produce identical
 * verdicts, a timed-out or malformed `--check-unit 8` publishes nothing, and a
 * forged callee `RowTable` is refused by the importer's store-map check. */
export function interfaceControls(fragment: string, scratch: string, log: (line: string) => void,
    ran: (invoked: Invoked) => void = () => {}, onRecord: (record: AttemptRecord) => void = () => {}): void {
  mkdirSync(scratch, { recursive: true });
  const work = mkdtempSync(join(scratch, "interface-controls-"));
  const previous = process.env.TSCERT_STAGE_STORE;
  const store = join(work, "store");
  process.env.TSCERT_STAGE_STORE = store;
  try {
    const runScheduled = (
      path: string,
      opts: { force?: readonly string[]; select?: readonly string[] | null; storeForce?: boolean } = {},
    ): { lines: string; records: AttemptRecord[] } => {
      const jsonText = readFileSync(path, "utf8");
      const doc = record(JSON.parse(jsonText));
      const logPath = join(mkdtempSync(join(work, "rec-")), "invocations.jsonl");
      const recorder = new Recorder(logPath);
      const res = scheduleUnits({
        fragmentPath: path,
        fragmentJson: jsonText,
        fileKey: String(doc.file),
        select: opts.select ?? null,
        fuel: 12,
        rounds: 4096,
        force: opts.force ?? [],
        counting: false,
        familySelection: "",
        limitMs: 60_000,
        storeForce: opts.storeForce ?? false,
        recorder,
      });
      assert.equal(res.kind, "verdicts", `scheduleUnits failed: ${res.kind === "verdicts" ? "" : res.detail}`);
      for (const r of recorder.records) onRecord(r);
      const sorted = [...res.lines].sort((a, b) => (a.unit < b.unit ? -1 : a.unit > b.unit ? 1 : 0));
      return { lines: JSON.stringify(sorted), records: [...recorder.records] };
    };
    const unitKeys = (records: readonly AttemptRecord[]): string[] =>
      records.filter((r) => r.stage === "unit" && r.key !== null).map((r) => String(r.key)).sort();

    const first = runScheduled(fragment);
    const firstKeys = unitKeys(first.records);
    assert(firstKeys.length >= 2, "cold run executes module and importer units");
    assert(first.records.every((r) => r.execution === "executed"));
    const warm = runScheduled(fragment);
    assert(warm.records.every((r) => r.execution === "replayed"));
    assert.equal(warm.lines, first.lines);

    const sampleKey = firstKeys[0];
    assert(sampleKey !== undefined);
    const stored = join(store, "entries", "unit", sampleKey, "stdout");
    const originalBytes = readFileSync(stored);
    chmodSync(stored, 0o644);
    writeFileSync(stored, '{"verdict":"forged"}');
    const repaired = runScheduled(fragment);
    assert(repaired.records.some((r) => r.stage === "unit" && r.key === sampleKey && r.execution === "executed"));
    assert.equal(repaired.lines, first.lines);
    writeFileSync(stored, originalBytes);
    chmodSync(stored, 0o444);
    log("forged stored unit: rejected by payload integrity, recomputed");

    const ast = parsed(fragment);
    const modules = list(ast.modules).map(record);
    assert(modules.length > 0);
    const edited = join(work, "edited.json");
    const editedText = readFileSync(fragment, "utf8").replace('"name":"number"', '"name":"string"');
    assert.notEqual(editedText, readFileSync(fragment, "utf8"));
    writeFileSync(edited, editedText);
    const changed = runScheduled(edited);
    assert(changed.records.some((r) => r.stage === "unit" && r.execution === "executed"));
    assert.notDeepEqual(unitKeys(changed.records), firstKeys);
    log("module edited after publication: changed unit misses and recomputes");

    const forced = runScheduled(fragment, { force: ["imports"] });
    assert(forced.records.some((r) => r.stage === "unit" && r.execution === "executed"));
    assert.notDeepEqual(unitKeys(forced.records), firstKeys);
    log("forced proposals: separate unit keys");

    const reversed = parsed(fragment);
    reversed.modules = [...list(reversed.modules)].reverse();
    const reversedPath = join(work, "reversed.json");
    writeFileSync(reversedPath, JSON.stringify(reversed));
    const reordered = runScheduled(reversedPath);
    assert.deepEqual(unitKeys(reordered.records), firstKeys);
    assert(reordered.records.every((r) => r.execution === "replayed"));
    assert.equal(reordered.lines, first.lines);
    log("importer module ordering: identical canonical unit keys and results");

    const noRoots = runScheduled(fragment, { select: ["%absent-interface-control"] });
    assert.equal(noRoots.records.length, 0);
    const firstFnName = String(record(list(ast.functions)[0]).name);
    const selectedOne = runScheduled(fragment, { select: [firstFnName] });
    assert(selectedOne.records.length > 0 && selectedOne.records.length <= first.records.length);
    log("selected roots: function-scoped unit reachability");

    const once = runScheduled(fragment, { storeForce: true });
    const twice = runScheduled(fragment, { storeForce: true });
    assert.equal(once.lines, twice.lines);
    assert(twice.records.every((r) => r.execution === "executed"));
    log("forced unit execution: identical semantic payload");

    const malformed = join(work, "malformed-unit.json");
    writeFileSync(malformed, "{}");
    const failed = invokeProcess(verifierCall(verifierBuild, ["--check-unit", "8", malformed]),
      { limitMs: 60_000, force: false, recorder: null });
    ran(failed);
    assert.equal(failed.record.execution, "executed");
    assert.equal(failed.status, 1);
    const mod = modules[0];
    const calleeName = String(record(list(mod.functions)[0]).name);
    const callerName = String(record(list(ast.functions)[0]).name);
    const [projUnit] = runUnitWorker([{
      op: "project-unit",
      ast: { ...ast, modules: [] },
      location: ast.file,
      members: [{ declaration: { name: callerName, overload: 0 } }],
      callees: [],
      bindings: [],
      unbound: [],
      fuel: 12,
      budget: { rounds: 4096, select: true, rerun: true },
      force: ["timeout-control"],
      counting: false,
      familySelection: "",
    }]);
    const timeoutUnit = join(work, "timeout-unit.json");
    const timeoutEncoded = JSON.stringify(projUnit.input);
    if (typeof timeoutEncoded !== "string") throw Error("timeout unit input did not serialize");
    writeFileSync(timeoutUnit, timeoutEncoded);
    const timed = invokeProcess(verifierCall(verifierBuild, ["--check-unit", "8", timeoutUnit]),
      { limitMs: 1, force: false, recorder: null });
    assert.equal(timed.record.execution, "timed-out");
    assert(timed.record.key);
    assert(!existsSync(join(store, "entries", "unit", timed.record.key)));
    log("timeout and malformed unit request: no finished entry published on timeout");

    // A forged row: a callee whose RowTable interface points to another row is
    // refused by the importer's store-map check.
    const honest = checkCalleeWithRowTable(fragment, calleeName, callerName);
    assert.equal(honest.accepted, true, `honest ${callerName} calling ${calleeName}: ${honest.refusal}`);
    const forgedRes = checkCalleeWithRowTable(fragment, calleeName, callerName, (tbl) => {
      const types = list(tbl.types);
      const ifaces = list(tbl.interfaces);
      assert(ifaces.length > 0 && Array.isArray(ifaces[0]));
      const root = list(ifaces[0][1]).map(Number);
      const other = types.findIndex((row, i) => !root.includes(i) && JSON.stringify(row) !== JSON.stringify(types[root[0]]));
      assert(other >= 0);
      ifaces[0][1] = [other];
    });
    assert.equal(forgedRes.accepted, false);
    assert(forgedRes.refusal.includes("signature rows differ"), forgedRes.refusal);
    log("forged interface rows: the importer's store-map check refuses the units reading them");
  } finally {
    if (previous === undefined) delete process.env.TSCERT_STAGE_STORE;
    else process.env.TSCERT_STAGE_STORE = previous;
  }
}

/** The objects of a JSON value carrying `atEntry: true`: entry terms. */
function entryTerms(v: unknown): Record<string, unknown>[] {
  if (Array.isArray(v)) return v.flatMap(entryTerms);
  if (typeof v !== "object" || v === null) return [];
  const o = record(v);
  return [...(o.atEntry === true ? [o] : []), ...Object.values(o).flatMap(entryTerms)];
}

/** A forged interface row stating an import's two-state postcondition with
 * its entry term `old(lists.widths.length)` read at the receiver: the
 * import declares no `this`, so the row is no translation of its
 * declaration, and the importer's store-map check refuses the unit reading
 * it. */
export function entryRowControl(fragment: string, log: (line: string) => void): void {
  const ast = parsed(fragment);
  const modules = list(ast.modules).map(record);
  const calleeName = String(record(list(modules[0].functions)[0]).name);
  const callerName = String(record(list(ast.functions)[0]).name);
  const honest = checkCalleeWithRowTable(fragment, calleeName, callerName);
  assert.equal(honest.accepted, true, `honest two-state caller: ${honest.refusal}`);
  const forged = checkCalleeWithRowTable(fragment, calleeName, callerName, (tbl) => {
    const terms = entryTerms(tbl.types);
    assert(terms.length > 0, "an interface row stating an entry term");
    for (const t of terms) t.slot = 0;
  });
  assert.equal(forged.accepted, false);
  assert(forged.refusal.includes("signature rows differ"), forged.refusal);
  log("forged entry row: old(…) read at the receiver of an import declaring none is refused");
}
