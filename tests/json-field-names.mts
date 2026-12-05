// The parser and the Lean verifier exchange JSON documents: the Fragment
// tree with its declaration document, and the source flow; Lean's equation
// trees are compared with their spelling in REQUEST-PROTOCOL.md. Each
// document's fields are written twice: as TypeScript types and as Lean
// decoders. Nothing compiles one against the other, so
// this compares, by text, the field names each one uses, and fails when a
// consumer reads a name no TypeScript type declares, or TypeScript declares a
// name Lean never reads. It checks names only; the suites still decide whether
// a document is understood.
//   node tests/json-field-names.mts
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

const root = join(import.meta.dirname, "..");
const read = (file: string): string => readFileSync(join(root, file), "utf8");
/** A match's first group, the name each pattern below captures. */
const captured = (m: RegExpMatchArray): string[] => (m[1] === undefined ? [] : [m[1]]);

/** Property names a TypeScript file declares. */
const declared = (files: string[], before?: string, text?: string): Set<string> =>
  new Set([...files.map((file) => before ? read(file).split(before)[0] ?? "" : read(file)), ...(text === undefined ? [] : [text])]
    .flatMap((source) => [...source.replace(/\/\*[\s\S]*?\*\//g, "").replace(/\/\/.*/g, "")
      .matchAll(/(?<![\w.])([A-Za-z_]\w*)\??\s*:(?!:)/g)].flatMap(captured)));

/** The field lists of the serialized effect's codec (EffectCodec.lean): an
 * object's fields read (`fields v [..]`) and written (`obj [..]`). */
const codecLists = (s: string): RegExpMatchArray[] => [...s.matchAll(/\b(?:fields\s+\S+|obj)\s+\[([^\]]*)\]/g)];

/** Field names a Lean file reads or states: explicit field reads, exact field
 * lists and, where a file decodes structures with `FromJson`, their fields. */
const lean = (files: string[], structures: boolean = false, before?: string): Set<string> => new Set(files.flatMap((file) => {
  const s = (before ? read(file).split(before)[0] ?? "" : read(file)).replace(/\/-[\s\S]*?-\//g, "").replace(/--.*/g, "");
  const exact = [...s.matchAll(/fieldsExactly\s+\S+\s+\[([^\]]*)\]/g), ...codecLists(s)]
    .flatMap((m) => [...(m[1] ?? "").matchAll(/"(\w+)"/g)].flatMap(captured));
  // Plain and parenthesized arguments separately, since one read can nest in
  // another's argument.
  const reads = [...s.matchAll(/\b(?:jField|field|str|arr|bool|jArr|jStr|jNat|jBool)\s+[^\s()]+\s+"(\w+)"/g),
    ...s.matchAll(/\b(?:jField|field|str|arr|bool|jArr|jStr|jNat|jBool)\s+\([^()]*\)\s+"(\w+)"/g),
    ...s.matchAll(/getObjVal\?\s+"(\w+)"/g),
    ...s.matchAll(/\btagged\s+"(\w+)"/g),
    ...s.matchAll(/getObjValAs\?\s+\S+\s+"(\w+)"/g)].flatMap(captured);
  const fields = !structures ? [] : [...s.matchAll(/^structure\s+\w+[^\n]*?\s+where\n((?:[ \t]+.*\n|\n)+?)(?=\S)/gm)]
    .flatMap((m) => [...(m[1] ?? "").matchAll(/^[ \t]+(\w+)\s*:/gm)].flatMap(captured));
  return [...exact, ...reads, ...fields];
}));

const missing = (names: Set<string>, from: Set<string>, allowed: Record<string, string>): string[] =>
  [...names].filter((n) => !from.has(n) && !(n in allowed)).sort();

let checked: number = 0;
const expectSubset = (what: string, names: Set<string>, from: Set<string>, allowed: Record<string, string>): void => {
  assert.deepEqual(missing(names, from, allowed), [], `${what}: field names differ; update every side, or record why here`);
  // An exception that no longer applies is itself drift.
  for (const n of Object.keys(allowed)) assert(names.has(n) && !from.has(n), `${what}: stale exception '${n}'`);
  checked++;
};

// Equation lowering reads declarations and claim labels across these owners.
const equationReaders = [
  "lean/Verification/Source/EffectJson.lean",
  "lean/Verification/Source/EffectCodec.lean",
  "lean/Verification/Source/Equations/Trees.lean",
  "lean/Verification/Source/Equations/Declarations.lean",
  "lean/Verification/Source/Equations/ClaimWire.lean",
  "lean/Verification/Source/Equations/State.lean",
  "lean/Verification/Source/Equations/Interning.lean",
  "lean/Verification/Source/Equations/Core.lean",
  "lean/Verification/Source/Equations/Annotations.lean",
  "lean/Verification/Source/Equations/Instances.lean",
  "lean/Verification/Source/Equations/Finishing.lean",
  "lean/Verification/Source/Equations/Source.lean",
  "lean/Verification/Source/Equations/Lowering.lean",
];

// The Fragment AST and its declaration document.
{
  const ts = declared(["tools/fragment.mts", "tools/declaration-types.mts", "tools/claim.mts"]);
  const leanNames = new Set([...lean(["lean/Verification/Source/Fragment.lean",
    "lean/Verification/Source/FragmentTypes.lean",
    ...equationReaders]), ...lean(["lean/Verification/Source/ResolutionWire.lean"], false, "inductive Certificate")]);
  expectSubset("Lean reads of the Fragment", leanNames, ts, {
    binder: "a type label, read by equation lowering",
    decl: "a type label, read by equation lowering",
    meet: "a type label, read by equation lowering",
    types: "the type table of the source-claims document the verifier builds, read by equation lowering",
  });
  expectSubset("Fragment fields Lean ignores", ts, leanNames, {
    arguments: "a reference's argument spans are provenance",
  });
}

// The serialized effect (REQUEST-PROTOCOL.md, "The serialized effect"): the
// codec Lean reads and writes (EffectCodec.lean, its objects' field lists and
// its constructors' names), the TypeScript types its writers build
// (declaration-types.mts, from `Change` to `CallEffect`) and the grammar the
// TypeScript reader checks (type-graph.mts, `grammar`), name for name.
{
  const codec = read("lean/Verification/Source/EffectCodec.lean").replace(/\/-[\s\S]*?-\//g, "").replace(/--.*/g, "");
  const leanNames = new Set([...codecLists(codec).flatMap((m) => [...(m[1] ?? "").matchAll(/"(\w+)"/g)].flatMap(captured)),
    ...[...codec.matchAll(/\btagged\s+"(\w+)"/g)].flatMap(captured),
    ...[...codec.matchAll(/getObjVal\?\s+"(\w+)"/g)].flatMap(captured)]);
  const types = read("tools/declaration-types.mts");
  const typeNames = declared([], undefined, types.slice(types.indexOf("export type Change ="),
    types.indexOf("/** What a typed array's element write keeps")));
  const graph = read("tools/type-graph.mts");
  const grammarText = graph.slice(graph.indexOf("const strings: Shape"), graph.indexOf("\n};", graph.indexOf("const grammar:")))
    .replace("const grammar:", "").replace(/\[name: string\]: Shape\b/, "").replace(/\b\w+\??: Shape\b/g, "");
  const shapeWords = ["record", "optional", "union", "names", "list", "pair", "nullable", "ref"];
  const grammarNames = new Set([...declared([], undefined, grammarText)].filter((n) => !shapeWords.includes(n)));
  // An index fact, its terms and a linear fact are the effect's own types
  // (`IndexFact`, `LinearTerm`, `LinearFactOf`), declared beside it.
  const shared = declared([], undefined, types.slice(types.indexOf("export type IndexFact ="),
    types.indexOf("/** The kinds of value an elements predicate admits")));
  const typed = new Set([...typeNames, ...shared, "param", "guards", "asserts", "symbol"]);
  // The grammar's rules, named for their content, are keys of the grammar
  // object; those that are no field of the effect are these.
  const rule = "a rule of the grammar, named for its content";
  const rules = Object.fromEntries([...grammarNames].filter((n) => !leanNames.has(n) &&
    new RegExp(`^  ${n}:`, "m").test(grammarText)).map((n) => [n, rule]));
  expectSubset("The effect grammar's names Lean's codec lacks", grammarNames, leanNames, rules);
  expectSubset("Lean's effect codec names the grammar lacks", leanNames, grammarNames, {});
  expectSubset("Lean's effect codec names the types lack", leanNames, typed, {});
}

// The claim-independent source execution graphs.
{
  const ts = declared(["tools/source-flow.mts"], "function invalid");
  const keys = read("lean/Verification/Types/Claim.lean")
    .match(/instance : ToJson PropKey where[\s\S]*?(?=instance : FromJson PropKey)/)?.[0] ?? "";
  const writes = new Set([...(read("lean/Verification/Source/FlowJson.lean") +
    read("lean/Verification/Source/ExpressionPlan.lean") + keys)
    .matchAll(/\("(\w+)",/g)].flatMap(captured));
  expectSubset("Lean writes of source flow", writes, ts, {});
  expectSubset("Source flow fields Lean omits", ts, writes, {});
}

// The equation tree's spelling: Lean alone writes and reads it, and
// REQUEST-PROTOCOL.md states it for every other reader.
{
  const protocol = read("docs/REQUEST-PROTOCOL.md");
  const table = protocol.slice(protocol.indexOf("**Tree spelling.**"), protocol.indexOf("Decoding refuses an unknown"));
  const documented = new Set([...table.matchAll(/"(\w+)":/g)].flatMap(captured));
  assert.ok(documented.size > 0, "the protocol's tree spelling table is found");
  const codec = "lean/Verification/Types/EquationJson.lean";
  const writes = new Set([...read(codec).matchAll(/\("(\w+)",/g)].flatMap(captured));
  const reads = lean([codec]);
  expectSubset("Lean writes of equation trees", writes, documented, {});
  expectSubset("Lean reads of equation trees", reads, documented, {});
  expectSubset("Tree fields Lean does not write", documented, writes, {});
  expectSubset("Tree fields Lean does not read", documented, reads, {});
}

// The file worker's lines: mode 8's verdict lines, its preparation line and
// its request lines.
{
  const tsText = read("pipeline/stage-execution.mts");
  const section = tsText.slice(tsText.indexOf("// Worker stages"), tsText.indexOf("/** A parsed JSON value's own fields"));
  const ts = new Set([...section.replace(/\/\*[\s\S]*?\*\//g, "").matchAll(/(?<![\w.])([A-Za-z_]\w*)\??\s*:(?!:)/g)]
    .flatMap(captured));
  const wire = "lean/Verification/Source/WorkerWire.lean";
  const writes = new Set([...read(wire).matchAll(/\("(\w+)",/g)].flatMap(captured));
  const both = new Set([...writes, ...lean([wire])]);
  expectSubset("Lean's worker lines", both, ts, {});
  expectSubset("Worker line fields Lean omits", ts, both, {
    span: "a contract read's declaration is the declaration document's identity, copied whole (`WorkerWire.memberRead`)",
    symbol: "a contract read's key is written by `EffectCodec.keyJ`, the effect wire's key",
  });
}

// The type graph's storage positions: a field's or a writable index's
// `[key, role, labels]`, the role spelled as the name of a `StorageRole`
// constructor, and an optional field's members. Lean's derived JSON writes
// both; tools/type-graph.mts declares and reads them.
{
  const graph = read("tools/type-graph.mts");
  const tsRoles = new Set([...(graph.match(/type StorageRole = ([^;]*);/)?.[1] ?? "").matchAll(/"(\w+)"/g)].flatMap(captured));
  const leanRoles = new Set([...(read("lean/Verification/Semantics/Worlds/StorageRoles.lean")
    .match(/inductive StorageRole where\n\s*\|([^\n]*)/)?.[1] ?? "").matchAll(/(\w+)/g)].flatMap(captured));
  assert.ok(tsRoles.size > 0 && leanRoles.size > 0, "both sides' storage roles are found");
  expectSubset("Storage roles Lean writes", leanRoles, tsRoles, {});
  expectSubset("Storage roles TypeScript reads", tsRoles, leanRoles, {});
  const tsOptional = new Set([...(graph.match(/type OptionalField<L = number> = \{([^}]*)\}/)?.[1] ?? "")
    .matchAll(/(\w+)\??\s*:/g)].flatMap(captured));
  const leanOptional = new Set([...(read("lean/Verification/Types/Types.lean")
    .match(/structure OptionalField \(α : Type\) where\n((?:[ \t]+.*\n)+)/)?.[1] ?? "")
    .replace(/\/-[\s\S]*?-\//g, "").matchAll(/^[ \t]+(\w+)\s*:/gm)].flatMap(captured));
  assert.ok(tsOptional.size > 0 && leanOptional.size > 0, "both sides' optional fields are found");
  expectSubset("Optional field members Lean writes", leanOptional, tsOptional, {});
  expectSubset("Optional field members TypeScript reads", tsOptional, leanOptional, {});
  // The position's arity and order: Lean's instance writes `[key, role, contents]`.
  assert.match(read("lean/Verification/Source/RequestJson.lean"), /\.arr #\[toJson p\.1, toJson p\.2\.1, toJson p\.2\.2\]/);
  assert.match(graph, /type Stored<L = number> = \[name: PropertyKey, role: StorageRole, labels: Labels<L>\]\[\];/);
  assert.match(graph, /type CellEntry<L = number> = \[IndexClass, StorageRole, Labels<L>\];/);
}

process.stdout.write(`JSON field names: ${checked} comparisons agree across TypeScript and Lean\n`);
