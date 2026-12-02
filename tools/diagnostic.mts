import { decodeGraph, decodeLabels, type Labels } from "./type-graph.mts";
// calculus.mts decodes the native terms a record's judgements and source map name.
// control-flow.mts decodes the program-graph node a node or edge obligation names.
import { decodeTag, decodeTerm, hasExactly, isParsedObject, nat, type Json, type Tag, type Term } from "./calculus.mts";
import { decodeNode, type ProgramNode } from "./control-flow.mts";
import type { Span } from "./span.mts";
import { illFormedString } from "./wire-strings.mts";
import { passToolFailure } from "./thrown.mts";

// Optional explanatory metadata, never evidence. A record this reader cannot
// decode field by field is left in the human diagnostic; it must not change the
// verification outcome.

/** Where the verifier stopped. */
type Phase = "proof-search" | "certificate-check" | "request-validation";

/**
 * Where a node the failure names sits, in the source the request came from.
 * Absent when the request carried no source map.
 */
export interface SourceMapEntry {
  pos: Span;
  role: string;
  environmentStart: number | null;
  context: {name: string; span: Span | null}[];
}

/** The judgement a failure could not establish. */
interface Sequent {
  context: Labels[];
  term: Term;
  type: Labels;
}

/** A set of literals: these, or every literal but these. */
export type LitSet<T> = { these: T[]; allBut?: never } | { allBut: T[]; these?: never };
/** What a fact states of a runtime slot (for a cell, of the named field of
 * the object it holds; for a value, of the slot itself): a set of values, one
 * component per kind of value; an object is in it when it meets every one of
 * the `obj` clauses, each a list of tag answers it meets one of
 * (`ValueSets.Obj.mem`): any object where `obj` is empty, none where it is
 * null. */
export interface ValueSet {
  nul: boolean; undef: boolean; tru: boolean; fls: boolean; sym: boolean; arr: boolean;
  /** Numbers by their IEEE-754 bit patterns, as decimal digits. */
  num: LitSet<string>; str: LitSet<string>; big: LitSet<number>;
  obj: { tag: Tag; answer: boolean }[][] | null;
  ownKeys: PropertyKey[] | null;
}
function litSet<T>(v: Json | undefined, item: (x: Json) => T): LitSet<T> {
  const r = isParsedObject(v) && "these" in v ? record(v,["these"]).these : record(v,["allBut"]).allBut;
  const xs = record(r,["xs"]).xs;
  if (!Array.isArray(xs)) throw Error("invalid literal set");
  const items: T[] = [];
  for (const x of xs) items.push(item(x));
  return isParsedObject(v) && "these" in v ? { these: items } : { allBut: items };
}
function decodePropertyKey(f: Json | undefined): PropertyKey {
  return typeof f === "string" ? f : { symbol: nat(record(f,["symbol"]).symbol) };
}
function valueSet(v: Json | undefined): ValueSet {
  const f = record(v,["nul","undef","tru","fls","sym","arr","num","str","big","obj","ownKeys"]);
  const flag = (x: Json | undefined): boolean => {
    if (typeof x !== "boolean") throw Error("invalid value set flag");
    return x;
  };
  const number = (x: Json): number => {
    if (typeof x !== "number") throw Error("invalid value set number");
    return x;
  };
  const bits = (x: Json): string => {
    if (typeof x !== "string" || !/^(0|[1-9][0-9]*)$/.test(x)) throw Error("invalid value set number");
    return x;
  };
  const text = (x: Json): string => {
    if (typeof x !== "string") throw Error("invalid value set string");
    return x;
  };
  let obj: ValueSet["obj"] = null;
  if (f.obj !== null) {
    if (!Array.isArray(f.obj)) throw Error("invalid value set objects");
    obj = f.obj.map((clause) => {
      if (!Array.isArray(clause)) throw Error("invalid value set clause");
      return clause.map((literal) => {
        const l = record(literal,["tag","answer"]);
        if (typeof l.answer !== "boolean") throw Error("invalid tag answer");
        return { tag: decodeTag(l.tag), answer: l.answer };
      });
    });
  }
  let ownKeys: ValueSet["ownKeys"] = null;
  if (f.ownKeys !== null) {
    if (!Array.isArray(f.ownKeys)) throw Error("invalid value set ownKeys");
    ownKeys = f.ownKeys.map(decodePropertyKey);
  }
  return { nul: flag(f.nul), undef: flag(f.undef), tru: flag(f.tru), fls: flag(f.fls), sym: flag(f.sym), arr: flag(f.arr),
    num: litSet(f.num, bits), str: litSet(f.str, text), big: litSet(f.big, number), obj, ownKeys };
}
interface HeapFact {
  slot: number;
  contents: ValueSet;
  field: PropertyKey;
}
export interface HeapKnowledge {
  cells: HeapFact[]; values: HeapFact[];
  /** A read link (`alias` false) or a value equality (`alias` true). A read
   * link through an `optional` key also covers the object lacking the key,
   * where the read gave `undefined`. */
  links: {cell: number; value: number; alias: boolean; field: PropertyKey; optional: boolean}[];
  /** Which locations differ: facts addressed by level, level `l` naming slot
   * `depth - 1 - l`; a fact's subject `fields` (null: every own location)
   * differ from each partner's listed fields, each a property key: a
   * string, or a well-known symbol by its number. */
  separation: {depth: number; facts: {slot: number; fields: PropertyKey[] | null; partners: [number, PropertyKey[]][]}[]};
  /** Elements facts: every present element of the array slot `slot` holds is
   * of a kind `pred` lists, where the slot `cond`, if stated, holds a truthy
   * value, or a falsy one where `negated`. */
  elems: {slot: number; pred: ElemKind[]; cond?: number; negated: boolean}[];
  /** Index facts: the slot `k` holds an array index (`index`), the slot `n`
   * the length of the array slot `x`'s spine (`length`), or `k` an index at
   * most that length (`bound`), where the slot `cond`, if stated, holds a
   * truthy value, or a falsy one where `negated`. */
  indices: {fact: IndexFact; cond?: number; negated: boolean}[];
}
export type IndexBound = { base: LinearTerm | null; offset: Integer };
export type IndexFact =
  | { index: { slot: number }; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { length: { array: number; length: number }; index?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { bound: { array: number; index: number; strict: boolean }; index?: never; length?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { int: { slot: number }; index?: never; length?: never; bound?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { pastSafe: { slot: number }; index?: never; length?: never; bound?: never; int?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { linear: { fact: { le: { form: [LinearTerm, Integer][]; bound: Integer }; ne?: never } | { ne: { form: [LinearTerm, Integer][]; bound: Integer }; le?: never } }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { either: { left: IndexFact; right: IndexFact }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { guarded: { slot: number; path: string[]; tag: "null" | "undefined" | "true" | "false" | "notNull" | "notUndefined" | "notTrue" | "notFalse"; body: IndexFact }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { element: { value: number; array: number; index: IndexShift }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { fieldRead: { value: number; object: number; field: string }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { every: { slot: number; path: string[]; start: IndexBound; stop: IndexBound; body: BodyFormula[] }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { atIndex: { slot: number; path: string[]; index: IndexShift; guard: "null" | "undefined" | "true" | "false" | "notNull" | "notUndefined" | "notTrue" | "notFalse" | null; body: BodyFormula }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { apart: { slot: number; path: string[]; other: number; otherPath: string[] }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; same?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { same: { slot: number; other: number }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; spineApart?: never; elemSpineApart?: never; bufferApart?: never }
  | { spineApart: { slot: number; path: string[]; other: number; otherPath: string[] }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; elemSpineApart?: never; bufferApart?: never }
  | { elemSpineApart: { slot: number; path: string[]; other: number; otherPath: string[] }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; bufferApart?: never }
  | { bufferApart: { slot: number; path: string[]; other: number; otherPath: string[] }; index?: never; length?: never; bound?: never; int?: never; pastSafe?: never; linear?: never; either?: never; guarded?: never; element?: never; fieldRead?: never; every?: never; atIndex?: never; apart?: never; same?: never; spineApart?: never; elemSpineApart?: never };
/** An affine index shift (`HeapKnowledge.IndexShift`). */
export type IndexShift = { terms: [LinearTerm, Integer][]; offset: Integer };
/** An integer of a linear fact, its bound or a coefficient: a safe integer,
 * or past that range the decimal digits the writer states it by. */
export type Integer = number | string;
/** An integer of a linear fact, decoded. */
function integer(v: Json | undefined): Integer {
  if (typeof v === "number" && Number.isSafeInteger(v)) return v;
  if (typeof v === "string" && /^-?(0|[1-9][0-9]*)$/.test(v)) return v;
  throw Error("a linear fact's integer");
}
/** A variable of a quantified fact's body: the index, the element, or a term. */
export type BodyTarget =
  | { self: { path: string[] }; parallel?: never }
  | { parallel: { slot: number; path: string[]; shift: IndexShift; elemPath: string[] }; self?: never };
export type BodyFormula =
  | { form: [BodyVariable, Integer][]; bound: Integer; ne: boolean; either?: never; guarded?: never }
  | { either: { left: BodyFormula; right: BodyFormula }; form?: never; bound?: never; ne?: never; guarded?: never }
  | { guarded: { target: BodyTarget; tag: "null" | "undefined" | "true" | "false" | "notNull" | "notUndefined" | "notTrue" | "notFalse"; body: BodyFormula }; form?: never; bound?: never; ne?: never; either?: never };
export type BodyVariable =
  | "index"
  | "elem"
  | { offset: { delta: number }; project?: never; parallel?: never; kind?: never; slot?: never; path?: never }
  | (LinearTerm & { offset?: never; project?: never; parallel?: never })
  | { project: LinearTerm; offset?: never; parallel?: never; kind?: never; slot?: never; path?: never }
  | { parallel: { slot: number; path: string[]; shift: IndexShift; kind: LinearTerm["kind"]; elemPath: string[] }; offset?: never; project?: never; kind?: never; slot?: never; path?: never };
/** A linear fact's term: a root slot, the named data fields read from it
 * (`path`), and what it reads of the value they end at: the value, the length
 * of its array spine, or the length of its typed array. */
export type LinearTermKind = "value" | "length" | "view" | "strLength" | { bitMask: { mask: number } };
export type LinearTerm = { kind: LinearTermKind; slot: number; path: string[]; atEntry?: true };
/** A property key (`PropKey`): a string, or a well-known symbol by its
 * number. */
export type PropertyKey = string | { symbol: number };
/** The value kinds an elements fact's predicate names. */
const ELEM_KINDS = ["nul", "undef", "bool", "num", "str", "big", "sym", "obj"] as const;
type ElemKind = (typeof ELEM_KINDS)[number];

/** A node of the certificate graph, as the failure reports it. */
interface DiagnosticNode {
  label: number;
  sourceMap: SourceMapEntry | null;
  node: ProgramNode | null;
  claim: { context: Labels[]; type: Labels } | null;
  requiredKnowledge: HeapKnowledge | null;
}

/**
 * What an edge carries from its source to its destination, mirroring the
 * continuation the source node ends in (RequestJson.lean, `failureDiagnostic`).
 */
interface DiagnosticTransfer {
  available: Labels[];
  target: { label: number; mapping: number[] | null };
  /** Which way a two-armed Boolean test went; null for every other edge. */
  booleanObservation: boolean | null;
  /** The tag test an edge answers, where the continuation is one. */
  tagObservation: { test: Tag; answer: boolean; slot: number } | null;
}

export type DiagnosticOutcome =
  | { kind: "not-established" }
  | { kind: "exhausted"; resource: {
      kind: "subtype-frontier"; limit: number; rounds: number; visited: number;
    } };

function diagnosticOutcome(value: Json | undefined): DiagnosticOutcome {
  if (!isParsedObject(value)) throw Error("invalid diagnostic outcome");
  switch (value.kind) {
    case "not-established": record(value, ["kind"]); return { kind: "not-established" };
    case "exhausted": {
      const outcome = record(value, ["kind", "resource"]);
      const resource = record(outcome.resource, ["kind", "limit", "rounds", "visited"]);
      if (resource.kind !== "subtype-frontier") throw Error("unknown search resource");
      const limit = nat(resource.limit), rounds = nat(resource.rounds), visited = nat(resource.visited);
      if (rounds > limit) throw Error("resource counts exceed budget");
      return { kind: "exhausted", resource: { kind: "subtype-frontier", limit, rounds, visited } };
    }
    default: throw Error("unknown diagnostic outcome");
  }
}

/** A fact proposed at a statement entry that the check of the refused graph
 * left out: the entry, the node whose edge into it does not establish the fact
 * (the entry itself at the graph's entry), and the fact over the entry's
 * slots. */
export interface LeftOutCandidate {
  label: number;
  sourceMap: SourceMapEntry | null;
  edgeFrom: number;
  edgeSourceMap: SourceMapEntry | null;
  fact: HeapKnowledge["indices"][number];
}

/** What every record carries, whatever the failure was. */
interface Common {
  readonly phase: Phase;
  readonly outcome: DiagnosticOutcome;
  /** The proof budget the search was given. */
  readonly fuel: number;
  /** The store's labels the record mentions, projected onto a finite table:
   * the document's rows, which `decodeGraph` checks. */
  readonly types: Json;
  /**
   * A source-like spelling of each row of `types` that stands for an
   * application, `Promise<number | R>`, by row, in row order. Such a label is
   * shown by its name; a named row with no clauses is past the projection's
   * depth bound, an opaque reference. Absent when no row is named.
   */
  readonly names?: [number, string][];
  /**
   * The result type the request asked for. Absent from a closure expression
   * claim, which is produced without a request and so has none — not an
   * omission to paper over.
   */
  readonly requiredResult?: Labels;
  /** The facts proposed at statement entries that the check of the refused
   * graph left out. Absent from a record no graph check makes. */
  readonly candidatesLeftOut?: LeftOutCandidate[];
  /** Attached by the report writer, not by the verifier. */
  input?: {
    file: string;
    functionName: string;
    namePos: Span;
    sourceSha256: string;
    claimsSha256: string;
  };
}

/** A refused step's preconditions (Json.lean, `preconditionsJson`): the
step's form; per precondition (of a call or a construction, one per
distinct precondition the callee's signatures state; of an element write,
the bound its rule requires), its elements precondition on the receiver
slot and each atom of its index facts at the step's slots (null where it
names a position the step holds no slot for), each with whether it holds;
and the facts connected to the step's slots. */
export interface StepPreconditions {
  step: "call" | "construction" | "write";
  signatures: {
    requires: { slot: number; pred: ElemKind[]; entailed: boolean } | null;
    atoms: { fact: IndexFact | null; entailed: boolean }[];
  }[];
  known: HeapKnowledge;
}

/** A node of the certificate graph could not be typed. */
interface NodeTyping extends Common {
  readonly kind: "node-typing";
  readonly id: string;
  readonly source: DiagnosticNode;
  readonly sequent: Sequent;
  /** On a step refused for having no derivation whose preconditions do
   * not all hold. */
  readonly preconditions?: StepPreconditions;
  /** On a return refused for its postcondition. */
  readonly postcondition?: ReturnFacts;
}

/** What an edge into a statement entry or an asserted target is refused
 * for (`SinglePass.EdgeRequirement`): facts its target requires; a given
 * implication from a test slot to a target slot; a slot stated to hold an
 * input's entry value; a slot stated to hold the promised input. */
export type EdgeRequirement = { kind: "facts" } | { kind: "implication"; test: number; target: number } |
  { kind: "input-value"; slot: number; input: number } | { kind: "promised-input"; slot: number };

/** An edge refused for what its target requires (Json.lean,
 * `edgeFactsJson`), all at the target's slots: what it is refused for; the
 * required facts it establishes and those it does not; the facts it holds
 * over the requirement's slots. */
export interface EdgeFacts {
  requirement: EdgeRequirement;
  established: HeapKnowledge;
  lacking: HeapKnowledge;
  known: HeapKnowledge;
}

/** A return refused for its postcondition (Json.lean, `returnFactsJson`):
 * each fact at the return's pushed slots (the result at 0; null where it
 * names an input no slot holds the entry value of), with whether the
 * return's facts entail it; and those facts. */
export interface ReturnFacts {
  facts: { fact: IndexFact | null; entailed: boolean }[];
  known: HeapKnowledge;
}

/** An edge's destination was not justified by what its source carries. */
interface EdgeCoverage extends Common {
  readonly kind: "edge-coverage";
  readonly id: string;
  readonly edgeIndex: number;
  readonly source: DiagnosticNode;
  readonly destination: DiagnosticNode;
  readonly transfer: DiagnosticTransfer;
  /** On an edge refused for facts its target requires. */
  readonly edgeFacts?: EdgeFacts;
}

/**
 * A closure expression claim did not follow. This failure is raised where the
 * claim is rather than at a graph node, so it names its place directly instead
 * of hanging a source map under a node: see `sourceMap` above, and
 * ExpressionClaims.lean beside `failureDiagnostic` in RequestJson.lean.
 */
interface ExpressionClaimFailure extends Common {
  readonly kind: "expression-claim";
  readonly id: string;
  readonly sourceMap: SourceMapEntry;
  readonly sequent: Sequent;
}

/** `actual ≤ expected` between two ground types at a source span: a call of
 * a generic module value names its instance, and each type argument must lie
 * within its binder's bound. */
interface DirectJudgment {
  kind: "subtyping";
  subject: Span;
  actual: Labels;
  expected: Labels;
}

/** A check stopped on a judgment that is not an ordinary graph sequent: a
 * generic value's instance outside its bound. Its source place is mandatory. */
interface DirectObligationFailure extends Common {
  readonly kind: "direct-obligation";
  readonly id: string;
  readonly sourceMap: SourceMapEntry;
  readonly judgment: DirectJudgment;
}

/** Source conversion stopped before a semantic judgment existed. This is a
 * located refusal, never a sequent and never a failed proof. */
interface SourceRefusal extends Common {
  readonly kind: "source-refusal";
  readonly id: string;
  readonly sourceMap: SourceMapEntry;
  readonly reason: string;
}

/** Something was produced and then rejected by the independent check. */
interface ProductionFailure extends Common {
  readonly kind: "production-failure";
  readonly failure: string;
}

export type ObligationDiagnostic =
  | NodeTyping
  | EdgeCoverage
  | ExpressionClaimFailure
  | DirectObligationFailure
  | SourceRefusal
  | ProductionFailure;

const PHASES: readonly (Json | undefined)[] = [
  "proof-search",
  "certificate-check",
  "request-validation",
];
/** Each kind's own fields, keyed by `ObligationDiagnostic`'s kinds: a key
 * outside the union fails to compile, and tests/diagnostic.mts decodes a
 * record of every kind of the union. */
const KIND_FIELDS: readonly (readonly [ObligationDiagnostic["kind"], readonly string[]])[] = [
  ["node-typing", ["id", "source", "sequent"]],
  ["edge-coverage", ["id", "edgeIndex", "source", "destination", "transfer"]],
  ["expression-claim", ["id", "sourceMap", "sequent"]],
  ["direct-obligation", ["id", "sourceMap", "judgment"]],
  ["source-refusal", ["id", "sourceMap", "reason"]],
  ["production-failure", ["failure"]],
];
const PREFIX = "obligation-diagnostic: ";

/** A parsed object: the record is read from `JSON.parse`'s data. */
type Fields = { [key: string]: Json };
function record(v: Json | undefined, required: readonly string[], optional: readonly string[] = []): Fields {
  if (!isParsedObject(v) || !hasExactly(v, required, optional)) throw Error("invalid diagnostic fields");
  return v;
}
function span(v: Json | undefined): Span {
  if (!Array.isArray(v) || v.length !== 2) throw Error("invalid diagnostic span");
  const start = nat(v[0]), end = nat(v[1]);
  if (end < start) throw Error("reversed span");
  return [start, end];
}

function sourceMap(v: Json | undefined): SourceMapEntry | null {
  if (v === null) return null;
  const m = record(v,["pos","role","environmentStart","context"]);
  const pos = span(m.pos);
  const role = m.role;
  if (typeof role !== "string") throw Error("invalid role");
  const environmentStart = m.environmentStart === null ? null : nat(m.environmentStart);
  if (!Array.isArray(m.context)) throw Error("invalid source context");
  const context: SourceMapEntry["context"] = [];
  for (const entry of m.context) {
    const d = record(entry,["name","span"]);
    const name = d.name;
    if (typeof name !== "string") throw Error("invalid binding name");
    const at = d.span === null ? null : span(d.span);
    context.push({ name, span: at });
  }
  return { pos, role, environmentStart, context };
}

function directJudgment(v: Json | undefined, size: number): DirectJudgment {
  const j = record(v,["kind","subject","actual","expected"]);
  if (j.kind !== "subtyping") throw Error("unknown direct-obligation judgment");
  const subject = span(j.subject);
  return {kind:"subtyping",subject,
    actual:decodeLabels(j.actual,size),expected:decodeLabels(j.expected,size)};
}
function knowledge(v: Json | undefined): HeapKnowledge | null {
  if (v === null) return null;
  const k = record(v,["cells","values","links","separation","elems","indices"]);
  const key = decodePropertyKey;
  const factsOf = (facts: Json | undefined): HeapFact[] => {
    if (!Array.isArray(facts)) throw Error("invalid heap facts");
    const result: HeapFact[] = [];
    for (const fact of facts) {
      const f = record(fact,["slot","contents","field"]); const slot = nat(f.slot);
      result.push({ slot, field: key(f.field), contents: valueSet(f.contents) });
    }
    return result;
  };
  const cells = factsOf(k.cells), values = factsOf(k.values);
  if (!Array.isArray(k.links)) throw Error("invalid heap links");
  const links: HeapKnowledge["links"] = [];
  for (const link of k.links) {
    const l = record(link,["cell","value","alias","field","optional"]);
    const cell = nat(l.cell), value = nat(l.value);
    if (typeof l.optional !== "boolean") throw Error("invalid optional flag");
    if (typeof l.alias !== "boolean") throw Error("invalid alias");
    links.push({ cell, value, optional: l.optional, field: key(l.field), alias: l.alias });
  }
  const keys = (v: Json | undefined): PropertyKey[] => {
    if (!Array.isArray(v)) throw Error("invalid separation fields");
    const result: PropertyKey[] = [];
    for (const f of v) result.push(key(f));
    return result;
  };
  const s = record(k.separation,["depth","facts"]); const depth = nat(s.depth);
  if (!Array.isArray(s.facts)) throw Error("invalid separation facts");
  const facts: HeapKnowledge["separation"]["facts"] = [];
  for (const fact of s.facts) {
    const f = record(fact,["slot","fields","partners"]); const slot = nat(f.slot);
    const fields = f.fields === null ? null : keys(f.fields);
    if (!Array.isArray(f.partners)) throw Error("invalid separation partners");
    const partners: [number, PropertyKey[]][] = [];
    for (const p of f.partners) {
      if (!Array.isArray(p) || p.length !== 2) throw Error("invalid separation partner");
      partners.push([nat(p[0]), keys(p[1])]);
    }
    facts.push({ slot, fields, partners });
  }
  if (!Array.isArray(k.elems)) throw Error("invalid elements facts");
  const elems: HeapKnowledge["elems"] = [];
  for (const atom of k.elems) {
    const a = record(atom,["slot","pred","cond","negated"]);
    const negated = a.negated;
    if (typeof negated !== "boolean") throw Error("invalid elements fact");
    const pred = elemPred(a.pred);
    if (a.cond === null) {
      const item: HeapKnowledge["elems"][number] = { slot: nat(a.slot), pred, negated };
      elems.push(item);
    } else {
      const cond: number | undefined = nat(a.cond);
      const item: HeapKnowledge["elems"][number] = { slot: nat(a.slot), pred, negated, cond };
      elems.push(item);
    }
  }
  if (!Array.isArray(k.indices)) throw Error("invalid index facts");
  const indices: HeapKnowledge["indices"] = [];
  for (const atom of k.indices) indices.push(indexAtom(atom));
  return { cells, values, links, separation: { depth, facts }, elems, indices };
}

/** An index atom (`HeapKnowledge.IndexAtom`): its fact, and the guard it
 * holds under where it has one. */
function indexAtom(atom: Json | undefined): HeapKnowledge["indices"][number] {
  const a = record(atom,["fact","cond","negated"]);
  const negated = a.negated;
  if (typeof negated !== "boolean") throw Error("invalid index fact");
  const fact = indexFact(a.fact);
  if (a.cond === null) return { fact, negated };
  const cond: number | undefined = nat(a.cond);
  return { fact, negated, cond };
}

/** An elements predicate (`CallEffects.ElemPred`): the kinds it admits. */
function elemPred(v: Json | undefined): ElemKind[] {
  const p = record(v, ELEM_KINDS);
  const pred: ElemKind[] = [];
  for (const kind of ELEM_KINDS) {
    const holds = p[kind];
    if (typeof holds !== "boolean") throw Error("invalid elements predicate");
    if (holds) pred.push(kind);
  }
  return pred;
}

/** A refused step's preconditions (Json.lean, `preconditionsJson`). */
function stepPreconditions(v: Json | undefined): StepPreconditions {
  const c = record(v,["step","signatures","known"]);
  const step = c.step;
  if (step !== "call" && step !== "construction" && step !== "write") throw Error("invalid step form");
  if (!Array.isArray(c.signatures)) throw Error("invalid preconditions");
  const entailed = (x: Json | undefined): boolean => {
    if (typeof x !== "boolean") throw Error("invalid entailment flag");
    return x;
  };
  const signatures: StepPreconditions["signatures"] = [];
  for (const entry of c.signatures) {
    const s = record(entry,["requires","atoms"]);
    let requires: StepPreconditions["signatures"][number]["requires"] = null;
    if (s.requires !== null) {
      const r = record(s.requires,["slot","pred","entailed"]);
      requires = { slot: nat(r.slot), pred: elemPred(r.pred), entailed: entailed(r.entailed) };
    }
    if (!Array.isArray(s.atoms)) throw Error("invalid precondition atoms");
    const atoms: StepPreconditions["signatures"][number]["atoms"] = [];
    for (const atom of s.atoms) {
      const a = record(atom,["fact","entailed"]);
      atoms.push({ fact: a.fact === null ? null : indexFact(a.fact), entailed: entailed(a.entailed) });
    }
    signatures.push({ requires, atoms });
  }
  const known = knowledge(c.known);
  if (known === null) throw Error("invalid known facts");
  return { step, signatures, known };
}

/** A knowledge a record requires present. */
function present(v: Json | undefined): HeapKnowledge {
  const k = knowledge(v);
  if (k === null) throw Error("a knowledge is required");
  return k;
}

/** What a refused edge is refused for (Json.lean, `edgeFactsJson`). */
function edgeRequirement(v: Json | undefined): EdgeRequirement {
  if (!isParsedObject(v)) throw Error("invalid edge requirement");
  switch (v.kind) {
    case "facts": record(v,["kind"]); return { kind: "facts" };
    case "implication": { const r = record(v,["kind","test","target"]); return { kind: "implication", test: nat(r.test), target: nat(r.target) }; }
    case "input-value": { const r = record(v,["kind","slot","input"]); return { kind: "input-value", slot: nat(r.slot), input: nat(r.input) }; }
    case "promised-input": { const r = record(v,["kind","slot"]); return { kind: "promised-input", slot: nat(r.slot) }; }
    default: throw Error("unknown edge requirement");
  }
}

/** A refused edge's facts (Json.lean, `edgeFactsJson`). */
function edgeFacts(v: Json | undefined): EdgeFacts {
  const e = record(v,["requirement","established","lacking","known"]);
  return { requirement: edgeRequirement(e.requirement), established: present(e.established),
    lacking: present(e.lacking), known: present(e.known) };
}

/** A return's postcondition facts (Json.lean, `returnFactsJson`). */
function returnFacts(v: Json | undefined): ReturnFacts {
  const r = record(v,["facts","known"]);
  if (!Array.isArray(r.facts)) throw Error("invalid postcondition facts");
  const facts: ReturnFacts["facts"] = [];
  for (const entry of r.facts) {
    const a = record(entry,["fact","entailed"]);
    const entailed = a.entailed;
    if (typeof entailed !== "boolean") throw Error("invalid entailment flag");
    const fact: IndexFact | null = a.fact === null ? null : indexFact(a.fact);
    facts.push({ fact, entailed });
  }
  return { facts, known: present(r.known) };
}

/** The candidates the search left out (RequestJson.lean, `failureDiagnostic`). */
function leftOut(v: Json | undefined): LeftOutCandidate[] {
  if (!Array.isArray(v)) throw Error("invalid candidates left out");
  const out: LeftOutCandidate[] = [];
  for (const entry of v) {
    const d = record(entry,["label","sourceMap","edgeFrom","edgeSourceMap","fact"]);
    out.push({ label: nat(d.label), sourceMap: sourceMap(d.sourceMap), edgeFrom: nat(d.edgeFrom),
      edgeSourceMap: sourceMap(d.edgeSourceMap), fact: indexAtom(d.fact) });
  }
  return out;
}

/** An index fact of a knowledge (`HeapKnowledge.IndexFact`), decoded field
 * by field; a guarded fact's body in turn. */
function indexFact(f: Json | undefined): IndexFact {
  if (f === null || typeof f !== "object" || Array.isArray(f)) throw Error("invalid index fact");
  let fact: IndexFact;
  if ("either" in f) {
    const e = record(record(f,["either"]).either,["left","right"]);
    return { either: { left: indexFact(e.left), right: indexFact(e.right) } };
  }
  if ("guarded" in f) {
    const g = record(record(f,["guarded"]).guarded,["slot","path","tag","body"]);
    const path = g.path;
    if (!Array.isArray(path) || !path.every((x: Json) => typeof x === "string")) throw Error("a guard's path");
    if (g.tag !== "null" && g.tag !== "undefined" && g.tag !== "true" && g.tag !== "false" &&
        g.tag !== "notNull" && g.tag !== "notUndefined" && g.tag !== "notTrue" && g.tag !== "notFalse") throw Error("a guard's tag");
    return { guarded: { slot: nat(g.slot), path: path.filter((x: Json): x is string => typeof x === "string"), tag: g.tag,
      body: indexFact(g.body) } };
  }
  if ("apart" in f) {
    const r = record(record(f,["apart"]).apart,["slot","path","other","otherPath"]);
    const fields = (p: Json | undefined): string[] => {
      if (!Array.isArray(p) || !p.every((x: Json) => typeof x === "string")) throw Error("a region separation's path");
      return p.filter((x: Json): x is string => typeof x === "string");
    };
    return { apart: { slot: nat(r.slot), path: fields(r.path), other: nat(r.other), otherPath: fields(r.otherPath) } };
  }
  if ("same" in f) {
    const r = record(record(f,["same"]).same,["slot","other"]);
    return { same: { slot: nat(r.slot), other: nat(r.other) } };
  }
  if ("spineApart" in f) {
    const r = record(record(f,["spineApart"]).spineApart,["slot","path","other","otherPath"]);
    const fields = (p: Json | undefined): string[] => {
      if (!Array.isArray(p) || !p.every((x: Json) => typeof x === "string")) throw Error("a spine separation's path");
      return p.filter((x: Json): x is string => typeof x === "string");
    };
    return { spineApart: { slot: nat(r.slot), path: fields(r.path), other: nat(r.other), otherPath: fields(r.otherPath) } };
  }
  if ("elemSpineApart" in f) {
    const r = record(record(f,["elemSpineApart"]).elemSpineApart,["slot","path","other","otherPath"]);
    const fields = (p: Json | undefined): string[] => {
      if (!Array.isArray(p) || !p.every((x: Json) => typeof x === "string")) throw Error("an element-spine separation's path");
      return p.filter((x: Json): x is string => typeof x === "string");
    };
    return { elemSpineApart: { slot: nat(r.slot), path: fields(r.path), other: nat(r.other), otherPath: fields(r.otherPath) } };
  }
  if ("bufferApart" in f) {
    const r = record(record(f,["bufferApart"]).bufferApart,["slot","path","other","otherPath"]);
    const fields = (p: Json | undefined): string[] => {
      if (!Array.isArray(p) || !p.every((x: Json) => typeof x === "string")) throw Error("a buffer separation's path");
      return p.filter((x: Json): x is string => typeof x === "string");
    };
    return { bufferApart: { slot: nat(r.slot), path: fields(r.path), other: nat(r.other), otherPath: fields(r.otherPath) } };
  }
  const indexShift = (s: Json | undefined): IndexShift => {
    const r = record(s, ["terms", "offset"]);
    if (!Array.isArray(r.terms)) throw Error("an index shift's terms");
    const terms: [LinearTerm, Integer][] = r.terms.map((pair): [LinearTerm, Integer] => {
      if (!Array.isArray(pair) || pair.length !== 2) throw Error("an index shift's term");
      return [linearTerm(pair[0]), integer(pair[1])];
    });
    return { terms, offset: integer(r.offset) };
  };
  if ("element" in f) {
    const e = record(record(f,["element"]).element,["value","array","index"]);
    return { element: { value: nat(e.value), array: nat(e.array), index: indexShift(e.index) } };
  }
  if ("fieldRead" in f) {
    const r = record(record(f,["fieldRead"]).fieldRead,["value","object","field"]);
    if (typeof r.field !== "string") throw Error("a fieldRead's field");
    return { fieldRead: { value: nat(r.value), object: nat(r.object), field: r.field } };
  }
  if (Object.hasOwn(f, "every") || Object.hasOwn(f, "atIndex")) {
    const strs = (v: Json | undefined): string[] => {
      if (!Array.isArray(v) || !v.every((x: Json) => typeof x === "string")) throw Error("a quantified path");
      return v.filter((x: Json): x is string => typeof x === "string");
    };
    const bodyTarget = (t: Json | undefined): BodyTarget => {
      if (typeof t === "object" && t !== null && !Array.isArray(t) && "self" in t) {
        const s = record(record(t,["self"]).self,["path"]);
        return { self: { path: strs(s.path) } };
      }
      const p = record(record(t,["parallel"]).parallel,["slot","path","shift","elemPath"]);
      return { parallel: { slot: nat(p.slot), path: strs(p.path), shift: indexShift(p.shift), elemPath: strs(p.elemPath) } };
    };
    const bodyFormula = (b: Json | undefined): BodyFormula => {
      if (typeof b === "object" && b !== null && !Array.isArray(b) && "guarded" in b) {
        const g = record(record(b,["guarded"]).guarded,["target","tag","body"]);
        if (g.tag !== "null" && g.tag !== "undefined" && g.tag !== "true" && g.tag !== "false" &&
            g.tag !== "notNull" && g.tag !== "notUndefined" && g.tag !== "notTrue" && g.tag !== "notFalse")
          throw Error("an element guard's tag");
        return { guarded: { target: bodyTarget(g.target), tag: g.tag, body: bodyFormula(g.body) } };
      }
      if (typeof b === "object" && b !== null && !Array.isArray(b) && "bodyEither" in b) {
        const e = record(record(b,["bodyEither"]).bodyEither,["left","right"]);
        return { either: { left: bodyFormula(e.left), right: bodyFormula(e.right) } };
      }
      if (typeof b === "object" && b !== null && !Array.isArray(b) && "either" in b) {
        const e = record(record(b,["either"]).either,["left","right"]);
        return { either: { left: bodyFormula(e.left), right: bodyFormula(e.right) } };
      }
      const bodyVar = (x: Json | undefined): BodyVariable => {
        if (x === "index" || x === "elem") return x;
        if (typeof x === "object" && x !== null && !Array.isArray(x) && "offset" in x) return { offset: { delta: nat(record(record(x,["offset"]).offset,["delta"]).delta) } };
        if (typeof x === "object" && x !== null && !Array.isArray(x) && "project" in x) {
          const p = record(record(x,["project"]).project,["kind","path"]);
          return { project: linearTerm({ kind: p.kind ?? null, path: p.path ?? null, slot: 0 }) };
        }
        if (typeof x === "object" && x !== null && !Array.isArray(x) && "parallel" in x) {
          const p = record(record(x,["parallel"]).parallel,["slot","path","shift","kind","elemPath"]);
          const k = linearTerm({ kind: p.kind ?? null, path: p.elemPath ?? null, slot: 0 }).kind;
          return { parallel: { slot: nat(p.slot), path: strs(p.path), shift: indexShift(p.shift), kind: k, elemPath: strs(p.elemPath) } };
        }
        const lt = linearTerm(record(record(x,["free"]).free,["t"]).t);
        return lt.atEntry === true ? { kind: lt.kind, slot: lt.slot, path: lt.path, atEntry: true }
          : { kind: lt.kind, slot: lt.slot, path: lt.path };
      };
      const le = isParsedObject(b) && "le" in b;
      const F = record(b, le ? ["le"] : ["ne"]);
      const lbody = record(le ? F.le : F.ne, ["form","bound"]);
      if (!Array.isArray(lbody.form)) throw Error("a linear fact's form and bound");
      const bound = integer(lbody.bound);
      const form: [BodyVariable, Integer][] = [];
      for (const t of lbody.form) {
        if (!Array.isArray(t) || t.length !== 2) throw Error("a linear fact's term");
        form.push([bodyVar(t[0]), integer(t[1])]);
      }
      return { form, bound, ne: !le };
    };
    if (Object.hasOwn(f, "every")) {
      const e = record(record(f,["every"]).every,["slot","path","start","stop","body"]);
      const path = e.path;
      if (!Array.isArray(path) || !path.every((x: Json) => typeof x === "string")) throw Error("a quantified fact's path");
      if (!Array.isArray(e.body)) throw Error("a quantified fact's body");
      const indexBound = (v: Json | undefined): IndexBound => {
        const b = record(v, ["base", "offset"]);
        return { base: b.base === null ? null : linearTerm(b.base), offset: integer(b.offset) };
      };
      const body: BodyFormula[] = [];
      for (const item of e.body) body.push(bodyFormula(item));
      return { every: { slot: nat(e.slot), path: path.filter((x: Json): x is string => typeof x === "string"),
        start: indexBound(e.start), stop: indexBound(e.stop), body } };
    }
    const e = record(record(f,["atIndex"]).atIndex,["slot","path","index","guard","body"]);
    const path = e.path;
    if (!Array.isArray(path) || !path.every((x: Json) => typeof x === "string")) throw Error("an indexed-element fact's path");
    if (e.guard !== null && e.guard !== "null" && e.guard !== "undefined" && e.guard !== "true" && e.guard !== "false" &&
        e.guard !== "notNull" && e.guard !== "notUndefined" && e.guard !== "notTrue" && e.guard !== "notFalse")
      throw Error("an indexed-element fact's guard");
    return { atIndex: { slot: nat(e.slot), path: path.filter((x: Json): x is string => typeof x === "string"),
      index: indexShift(e.index), guard: e.guard, body: bodyFormula(e.body) } };
  }
  if ("index" in f) fact = { index: { slot: nat(record(record(f,["index"]).index,["slot"]).slot) } };
  else if (Object.hasOwn(f, "length")) {
    const l = record(record(f,["length"]).length,["array","length"]);
    fact = { length: { array: nat(l.array), length: nat(l.length) } };
  } else if ("bound" in f) {
    const b = record(record(f,["bound"]).bound,["array","index","strict"]);
    if (typeof b.strict !== "boolean") throw Error("a bound's strict is a Boolean");
    fact = { bound: { array: nat(b.array), index: nat(b.index), strict: b.strict } };
  } else if ("int" in f) {
    fact = { int: { slot: nat(record(record(f,["int"]).int,["slot"]).slot) } };
  } else if ("pastSafe" in f) {
    fact = { pastSafe: { slot: nat(record(record(f,["pastSafe"]).pastSafe,["slot"]).slot) } };
  } else {
    const stated = record(record(f,["linear"]).linear,["fact"]).fact;
    const le = isParsedObject(stated) && "le" in stated;
    const F = record(stated, le ? ["le"] : ["ne"]);
    const body = record(le ? F.le : F.ne, ["form","bound"]);
    if (!Array.isArray(body.form)) throw Error("a linear fact's form and bound");
    const bound = integer(body.bound);
    const form: [LinearTerm, Integer][] = body.form.map((t: Json): [LinearTerm, Integer] => {
      if (!Array.isArray(t) || t.length !== 2) throw Error("a linear fact's term");
      return [linearTerm(t[0]), integer(t[1])];
    });
    fact = { linear: { fact: le ? { le: { form, bound } } : { ne: { form, bound } } } };
  }
  return fact;
}

/** A linear term of a knowledge, decoded field by field; a term read at
 * the entry state (`old(t)`) carries `atEntry`. */
function linearTerm(t: Json | undefined): LinearTerm {
  const term = record(t, ["kind", "slot", "path"], ["atEntry"]);
  const rawKind = term.kind;
  let kind: LinearTermKind;
  if (rawKind === "value" || rawKind === "length" || rawKind === "view" || rawKind === "strLength") kind = rawKind;
  else if (isParsedObject(rawKind) && "bitMask" in rawKind) {
    const bm = record(record(rawKind, ["bitMask"]).bitMask, ["mask"]);
    kind = { bitMask: { mask: nat(bm.mask) } };
  } else throw Error("a linear term's kind");
  const path = term.path;
  if (!Array.isArray(path) || !path.every((f: Json) => typeof f === "string")) throw Error("a linear term's path");
  if (term.atEntry !== undefined && term.atEntry !== true) throw Error("a linear term's entry flag");
  return { kind, slot: nat(term.slot), path: path.filter((f: Json): f is string => typeof f === "string"),
    ...(term.atEntry === true ? { atEntry: true } : {}) };
}

/** A linear fact over variables `variable` decodes: its form, its bound, and
 * whether it is `≠`. */
function linearForm<V>(stated: Json | undefined, variable: (x: Json | undefined) => V):
    { form: [V, Integer][]; bound: Integer; ne: boolean } {
  const le = isParsedObject(stated) && "le" in stated;
  const F = record(stated, le ? ["le"] : ["ne"]);
  const body = record(le ? F.le : F.ne, ["form","bound"]);
  if (!Array.isArray(body.form)) throw Error("a linear fact's form and bound");
  const bound = integer(body.bound);
  const form: [V, Integer][] = [];
  for (const t of body.form) {
    if (!Array.isArray(t) || t.length !== 2) throw Error("a linear fact's term");
    form.push([variable(t[0]), integer(t[1])]);
  }
  return { form, bound, ne: !le };
}

/** A node record with its node decoded in place of its wire form, as the
 * term and tag below are. */
function diagnosticNode(v: Json | undefined, size: number): DiagnosticNode {
  const n = record(v,["label","sourceMap","node","claim","requiredKnowledge"]);
  const label = nat(n.label), map = sourceMap(n.sourceMap), requiredKnowledge = knowledge(n.requiredKnowledge);
  let claim: DiagnosticNode["claim"] = null;
  if (n.claim !== null) {
    const c = record(n.claim,["context","type"]);
    if (!Array.isArray(c.context)) throw Error("invalid context");
    const context: Labels[] = [];
    for (const t of c.context) context.push(decodeLabels(t,size));
    claim = { context, type: decodeLabels(c.type,size) };
  }
  return { label, sourceMap: map, requiredKnowledge, claim, node: n.node === null ? null : decodeNode(n.node) };
}

export function readDiagnostic(
  detail: string,
): ObligationDiagnostic | undefined {
  const lines = detail.split(/\r?\n/).filter((line) => line.startsWith(PREFIX));
  if (lines.length !== 1) return undefined;
  try {
    const parsed: Json = JSON.parse(lines[0].slice(PREFIX.length));
    if (!isParsedObject(parsed) || illFormedString(parsed)) return undefined;
    const d = parsed;
    const kind = d.kind;
    if (typeof kind !== "string") return undefined;
    // Looked up at the parsed kind in a Map, which holds no inherited member.
    const fields = new Map<string, readonly string[]>(KIND_FIELDS).get(kind);
    if (!fields) return undefined;
    record(d,["phase","outcome","fuel","types","kind",...fields],
      ["requiredResult","names","candidatesLeftOut",...(kind === "node-typing" ? ["preconditions", "postcondition"] : kind === "edge-coverage" ? ["edgeFacts"] : [])]);
    const outcome = diagnosticOutcome(d.outcome);
    // The graph decides how many labels there are, so it is decoded first and
    // everything after counts against what it returned.
    const wireTypes = d.types;
    const types = decodeGraph(wireTypes);
    const names: [number, string][] = [];
    if (d.names !== undefined) {
      if (!Array.isArray(d.names) || !d.names.length) return undefined;
      let previous = -1;
      for (const entry of d.names) {
        if (!Array.isArray(entry) || entry.length !== 2) return undefined;
        const [row, name] = entry;
        if (typeof name !== "string" || !name) return undefined;
        if (typeof row !== "number") return undefined;
        nat(row);
        if (row <= previous || row >= types.length) return undefined;
        previous = row;
        names.push([row, name]);
      }
    }
    // The decoded parts replace their wire forms in the result.
    const source = d.source === undefined ? undefined : diagnosticNode(d.source,types.length);
    const destinationNode = d.destination === undefined ? undefined : diagnosticNode(d.destination,types.length);
    const map = d.sourceMap === undefined ? undefined : sourceMap(d.sourceMap);
    let judgment: DirectJudgment | undefined;
    if (kind === "direct-obligation") {
      judgment = directJudgment(d.judgment,types.length);
      const at = judgment.subject;
      const map = d.sourceMap;
      if (!isParsedObject(map)) return undefined;
      const pos = map.pos, context = map.context;
      if (!Array.isArray(pos) || !Array.isArray(context) ||
          pos[0] !== at[0] || pos[1] !== at[1] || context.length !== 0)
        return undefined;
    }
    if (kind === "source-refusal" && typeof d.reason !== "string") return undefined;
    if (kind === "production-failure" && typeof d.failure !== "string") return undefined;
    const labels = (v: Json) => decodeLabels(v,types.length);
    const requiredResult = d.requiredResult === undefined ? undefined : labels(d.requiredResult);
    const candidatesLeftOut = d.candidatesLeftOut === undefined ? undefined : leftOut(d.candidatesLeftOut);
    let sequent: Sequent | undefined;
    if (kind === "node-typing" || kind === "expression-claim") {
      const q = d.sequent;
      if (!isParsedObject(q) || Object.keys(q).sort().join() !== "context,term,type" || !Array.isArray(q.context)) return undefined;
      const context: Labels[] = [];
      for (const t of q.context) context.push(labels(t));
      const type = q.type;
      if (type === undefined) return undefined;
      const decodedType = labels(type);
      sequent = { context, type: decodedType, term: decodeTerm(q.term) };
    }
    let decodedTransfer: DiagnosticTransfer | undefined;
    if (kind === "edge-coverage") {
      nat(d.edgeIndex);
      const transfer = record(d.transfer,["available","target","booleanObservation","tagObservation"]);
      const target = record(transfer.target,["label","mapping"]);
      let tagObservation: DiagnosticTransfer["tagObservation"] = null;
      if (transfer.tagObservation !== null) {
        const tag = record(transfer.tagObservation,["test","answer","slot"]);
        const slot = nat(tag.slot);
        if (typeof tag.answer !== "boolean") return undefined;
        tagObservation = { slot, answer: tag.answer, test: decodeTag(tag.test) };
      }
      const destination = record(d.destination,["label","sourceMap","node","claim","requiredKnowledge"]);
      const claim = destination.claim;
      const available = transfer.available;
      if (!isParsedObject(claim)) return undefined;
      const context = claim.context;
      if (!Array.isArray(available) || !Array.isArray(context)) return undefined;
      const decodedAvailable: Labels[] = [];
      for (const t of available) decodedAvailable.push(labels(t));
      context.forEach(labels);
      const targetLabel = target.label;
      if (typeof targetLabel !== "number" || !Number.isSafeInteger(targetLabel)) return undefined;
      const mapping = target.mapping;
      let decodedMapping: number[] | null = null;
      if (mapping !== null) {
        if (!Array.isArray(mapping)) return undefined;
        const indices: number[] = [];
        for (const i of mapping) {
          if (typeof i !== "number" || !Number.isSafeInteger(i) || i < 0 || i >= available.length) return undefined;
          indices.push(i);
        }
        decodedMapping = indices;
      }
      if (transfer.booleanObservation !== null && typeof transfer.booleanObservation !== "boolean") return undefined;
      decodedTransfer = { available: decodedAvailable,
        target: { label: targetLabel, mapping: decodedMapping },
        booleanObservation: transfer.booleanObservation, tagObservation };
    }
    const fuel = d.fuel;
    if (
      !PHASES.includes(d.phase) ||
      !Array.isArray(wireTypes) ||
      typeof fuel !== "number" ||
      !Number.isSafeInteger(fuel) ||
      fuel < 0
    )
      return undefined;
    if (kind !== "production-failure" && typeof d.id !== "string")
      return undefined;
    if (kind === "edge-coverage" && (!d.source || !d.destination || !d.transfer))
      return undefined;
    if ((kind === "node-typing" || kind === "expression-claim") && !d.sequent)
      return undefined;
    const phase: Phase = d.phase === "proof-search" ? "proof-search" :
      d.phase === "certificate-check" ? "certificate-check" : "request-validation";
    const namesOpt = d.names === undefined ? undefined : names;
    if (kind === "production-failure" && typeof d.failure === "string") {
      return { phase, outcome, fuel, types: wireTypes, kind: "production-failure", failure: d.failure,
        ...(namesOpt === undefined ? {} : { names: namesOpt }),
        ...(requiredResult === undefined ? {} : { requiredResult }),
        ...(candidatesLeftOut === undefined ? {} : { candidatesLeftOut }) };
    }
    const id = d.id;
    if (typeof id !== "string") return undefined;
    if (kind === "node-typing" && source && sequent) {
      const pre = d.preconditions === undefined ? undefined : stepPreconditions(d.preconditions);
      const post = d.postcondition === undefined ? undefined : returnFacts(d.postcondition);
      return { phase, outcome, fuel, types: wireTypes, kind: "node-typing", id, source, sequent,
        ...(namesOpt === undefined ? {} : { names: namesOpt }),
        ...(requiredResult === undefined ? {} : { requiredResult }),
        ...(candidatesLeftOut === undefined ? {} : { candidatesLeftOut }),
        ...(pre === undefined ? {} : { preconditions: pre }),
        ...(post === undefined ? {} : { postcondition: post }) };
    }
    if (kind === "expression-claim" && map && sequent) {
      return { phase, outcome, fuel, types: wireTypes, kind: "expression-claim", id, sourceMap: map, sequent,
        ...(namesOpt === undefined ? {} : { names: namesOpt }),
        ...(requiredResult === undefined ? {} : { requiredResult }),
        ...(candidatesLeftOut === undefined ? {} : { candidatesLeftOut }) };
    }
    if (kind === "direct-obligation" && map && judgment) {
      return { phase, outcome, fuel, types: wireTypes, kind: "direct-obligation", id, sourceMap: map, judgment,
        ...(namesOpt === undefined ? {} : { names: namesOpt }),
        ...(requiredResult === undefined ? {} : { requiredResult }),
        ...(candidatesLeftOut === undefined ? {} : { candidatesLeftOut }) };
    }
    if (kind === "source-refusal" && map && typeof d.reason === "string") {
      return { phase, outcome, fuel, types: wireTypes, kind: "source-refusal", id, sourceMap: map, reason: d.reason,
        ...(namesOpt === undefined ? {} : { names: namesOpt }),
        ...(requiredResult === undefined ? {} : { requiredResult }),
        ...(candidatesLeftOut === undefined ? {} : { candidatesLeftOut }) };
    }
    if (kind === "edge-coverage" && source && destinationNode && decodedTransfer) {
      const edgeIndex = nat(d.edgeIndex);
      const ef = d.edgeFacts === undefined ? undefined : edgeFacts(d.edgeFacts);
      return { phase, outcome, fuel, types: wireTypes, kind: "edge-coverage", id, edgeIndex, source,
        destination: destinationNode, transfer: decodedTransfer,
        ...(namesOpt === undefined ? {} : { names: namesOpt }),
        ...(requiredResult === undefined ? {} : { requiredResult }),
        ...(candidatesLeftOut === undefined ? {} : { candidatesLeftOut }),
        ...(ef === undefined ? {} : { edgeFacts: ef }) };
    }
    return undefined;
  } catch (error) {
    passToolFailure(error);
    return undefined;
  }
}
