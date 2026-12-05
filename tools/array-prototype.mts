/** The contracts of the built-in prototypes a program reads members through:
 * `ArrayProto`, the contract of `Array.prototype`, and `StringProto`,
 * `NumberProto`, `BigIntProto` and `BooleanProto`, those of the prototypes a
 * primitive's members are read from (`"a".toUpperCase()`, `n.toString(16)`).
 * Each is TypeScript's own declarations, as the project's standard library
 * states them (`ReadonlyArray<T>` and `Array<T>`; `String`, `Number`, `BigInt`,
 * `Boolean`), through a reviewed overlay. Nothing is vendored. The overlay
 * holds only what those declarations leave out and soundness needs
 * (DESIGN.md, "Trust surface"; SOURCE-CONTRACTS.md, "Prototype contracts"):
 *
 * - which members exist: any member not listed is refused, not trusted;
 * - each member's receiver: `readonly T[]` for one declared on
 *   `ReadonlyArray`, `T[]` for a mutator declared only on `Array`, the
 *   primitive itself for a primitive's member;
 * - parameters dropped (`thisArg?: any`, `locales`), which calls must then
 *   omit;
 * - which overload is kept, and any restriction or result correction needed
 *   when the native does not meet TypeScript's declared contract.
 *
 * A member that throws on some argument its declaration admits
 * (`toString(radix)` outside 2 to 36, a `RangeError`) is read as declared: a
 * throw is an outcome, never a wrong value (SOURCE-MODEL.md, "Throws").
 *
 * Each entry records the declaration text it was reviewed against. A member
 * is read only from a declaration with exactly that text, so a changed
 * library is refused here and reviewed again, never trusted silently. */
import { SymbolFlags, type Checker } from "typescript/unstable/sync";
import * as ts from "typescript/unstable/ast";
import type { Node } from "typescript/unstable/ast";
import { oneTerm, signatures, typeTerm, type TermScope } from "./type-term.mts";
import { termText } from "./named-record.mts";
import type { JsonObject } from "./calculus.mts";
import type { DeclarationIdentity, ElementKind, IndexFact, PropertyKey, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import { emptyFootprint, topFootprint, closedFootprints, emptyEffect, footprintEffect, frameEffect, ordinaryEffect,
  receiverExtendFrame } from "./type-graph.mts";
import type { CallEffect, ArrayPresence, ClosedFootprint } from "./type-graph.mts";
import { checkTrust, withinB, type BuiltinTrust } from "./builtin-trust.mts";

export type OverlayEntry = {
  /** The trust fields of the member (`builtin-trust.mts`), checked when the
   * overlay is loaded. */
  trust: BuiltinTrust;
  /** The member's key on the prototype, as declared: a name, or a computed
   * key such as `[Symbol.iterator]`. */
  name: string;
  /** Where it is declared: `ReadonlyArray` for a member that only reads the
   * array, `Array` for a mutator; the primitive's own interface, or `Object`
   * for a member TypeScript reads there that the primitive's prototype owns
   * (`Boolean.prototype.toString`). */
  from: string;
  /** The declaration, exactly as reviewed. */
  signature: string;
  /** Parameters dropped by name: calls must omit them. */
  drop?: string[];
  /** The member's own binders a statement leaves out, each of which types
   * only what it drops (`flatMap`'s `This`, the type of `thisArg`). */
  unbound?: string[];
  /** The member's own binders, as its reviewed replacement signatures state
   * them, in place of the declaration's (`flat`'s `U`, the element type of
   * the receiver's arrays, for its `A` and `D`). */
  binders?: string[];
  /** The declared `this` result is the receiver. */
  resultIsReceiver?: boolean;
  /** The result stated as this standard library interface at the declared
   * result's one argument, which the declared result implies: a weaker
   * contract than the declaration's (`ArrayIterator<T>` read as `Iterator<T>`
   * or, keeping its `[Symbol.iterator]`, as `IterableIterator<T>`), or as
   * the native collection iterator (`NativeIterator`, a `Set`'s or a
   * `Map`'s `SetIterator<T>` or `MapIterator<T>`). */
  resultAs?: "Iterator" | "IterableIterator" | "NativeIterator";
  /** A reviewed restriction on a quantified parameter. Required when native
   * coercion could otherwise call an arbitrary client method. */
  bounds?: Map<string, TypeTerm>;
  /** A reviewed result contract replacing TypeScript's result. In particular,
   * map may produce holes and cannot promise a dense array. */
  result?: TypeTerm;
  /** A reviewed replacement signature: restrict implicit client hooks (e.g.
   * split on strings only), or correct explicit callback arguments (find
   * visits missing positions with undefined). The receiver is the prototype's. */
  stated?: readonly StatedSignature[];
  /** The effect the member's signatures state, where reviewed: the member,
   * called at them, runs no client code beyond callbacks whose own
   * signatures state the same effect, and writes no location the call did not
   * allocate. A stated signature's own effect overrides it. */
  effect?: Effect;
};
type Effect = CallEffect;
/** A reviewed replacement signature of an overlay entry. */
type StatedSignature = { receiver?: TypeTerm; params: TypeTerm[]; rest?: TypeTerm; result: TypeTerm; effect?: Effect };
/** A stated signature with its own effect. */
type EffectSignature = { params: TypeTerm[]; result: TypeTerm; effect: Effect };

const at: [number, number] = [0, 0];
const atomOf = (name: "string" | "number" | "undefined" | "unknown" | "boolean" | "null" | "bigint" | "symbol"): TypeTerm => ({ k: "atom", name, span: at });
const optionalNumber: TypeTerm = { k: "union", parts: [atomOf("number"), atomOf("undefined")], span: at };
/** `locales`, as the host reads it without running client code: a tag, or a
 * readonly array of tags read by index; a malformed tag is a `RangeError`. */
const locales: TypeTerm = { k: "union", span: at, parts: [atomOf("string"),
  { k: "array", presence: "dense", readonly: true, element: atomOf("string"), span: at }, atomOf("undefined")] };

// Native conversion of a primitive runs no client code. This is a bound on
// the receiver's element type, not a claim that a readonly alias is immutable.
const primitiveElements: TypeTerm = { k: "union", span: at, parts:
  [atomOf("string"), atomOf("number"), atomOf("boolean"), atomOf("null"),
   atomOf("undefined"), atomOf("bigint"), atomOf("symbol")] };
/** A regular recursive native contract, not a depth-limited tree of arrays. */
const stringConvertibleIdentity: DeclarationIdentity =
  { module: "tscert/array-conversion", name: "StringConvertible", span: [0, 0] };
const stringConvertible: TypeTerm = { k: "reference", args: [], span: at,
  reference: { name: "StringConvertible", span: at, arguments: [], target: stringConvertibleIdentity } };
const element: TypeTerm = { k: "binder", name: "T", span: at };
const maybeElement: TypeTerm = { k: "union", parts: [element, atomOf("undefined")], span: at };
const arrayOf = (value: TypeTerm, readonly: boolean, presence: ArrayPresence = "readable"): TypeTerm =>
  ({ k: "array", presence, readonly, element: value, span: at });
/** The three presences of an array contract (`Types.ArrayPresence`). */
const presences: readonly ArrayPresence[] = ["dense", "readable", "sparse"];
const callback = (value: TypeTerm, result: TypeTerm,
    effect: CallEffect, presence: ArrayPresence = "readable"): TypeTerm =>
  ({ k: "function", effect, receiver: null, rest: null, span: at,
     params: [value, atomOf("number"), arrayOf(element, true, presence)], result });
/** `find` and `findIndex` visit every index below the length they read
 * first, present or not. At a callback that changes no array spine, the
 * receiver's spine, and so its length, stays as it was, and each visit reads
 * an element at the receiver's contract; at any other, a spine may shrink
 * (`grow` may drop indices past a hole), and a visit past the new length
 * passes `undefined`. */
const findCallback = (effect: CallEffect, footprint: ClosedFootprint): TypeTerm =>
  callback(footprint.spine === "keep" ? element : maybeElement, atomOf("unknown"), effect);
const mappedElement: TypeTerm = { k: "binder", name: "U", span: at };
/** `reduce`'s and `reduceRight`'s callback: the accumulator, a present
 * element, its index and the receiver, returning the next accumulator. */
const reducer = (effect: CallEffect): TypeTerm =>
  ({ k: "function", effect, receiver: null, rest: null, span: at,
     params: [mappedElement, element, atomOf("number"), arrayOf(element, true)], result: mappedElement });
/** The predicates `every` and `map` state an elements fact at, each with the
 * type of the values it admits (`CallEffects.ElemPred`). */
const elementPredicates: readonly { kind: ElementKind; type: TypeTerm }[] = [
  { kind: "string", type: atomOf("string") }, { kind: "number", type: atomOf("number") },
  { kind: "boolean", type: atomOf("boolean") },
];
const guarded: TypeTerm = { k: "binder", name: "S", span: at };
/** A destructive member's: changes only its receiver's element cells and its
 * receiver's spine (`receiverSpine`). */
const receiverSpineEffect: CallEffect = frameEffect(
  [{ region: { cells: { x: 0 } }, change: "any" }],
  { receiverSpine: true, preservesPublic: true },
);
/** `sort`'s at a comparator whose spine changes are at most `grow`: its
 * writeback grows the receiver's spine over the whole call (`sort_grow`) and
 * changes element contents. */
const sortGrowEffect: CallEffect = footprintEffect({ value: "any", spine: "grow" });
/** The closed footprints that keep an array's dense prefixes: those whose
 * change to array spines is at most `grow`, smallest first
 * (FOOTPRINTS.md, "The stable set for density"). */
const stableForDensity = closedFootprints.filter((f) => f.spine !== "any");
/** A callback member's signatures, one per closed footprint `ε`: called at a
 * callback within `ε`, the member is within `ε`, since besides the callback
 * it reads the receiver and allocates only its result. */
function atEachFootprint(signature: (effect: CallEffect, footprint: ClosedFootprint) =>
    Modifies<{}, { params: TypeTerm[]; result: TypeTerm }>, fresh: boolean = false): StatedSignature[] {
  const out: StatedSignature[] = [];
  for (const footprint of closedFootprints) {
    const effect = footprintEffect(footprint);
    const sig = signature(effect, footprint);
    out.push({ params: sig.params, result: sig.result, effect: footprintEffect(footprint, { fresh }) });
  }
  return out;
}

/** Map allocates at the captured length. A callback preserving spines
 * keeps that length equal to the receiver's final length; growth gives an
 * upper bound on the result instead. Ordinary construction fixes species. */
function mapEnsures(spine: ClosedFootprint["spine"]): IndexFact[] {
  if (spine === "any") return [];
  const out: IndexFact[] = [
    { linear: { fact: { le: { form: [[{ kind: "length", slot: 0, path: [] }, 1],
      [{ kind: "length", slot: 1, path: [] }, -1]], bound: 0 } } } },
  ];
  if (spine === "keep") {
    out.push({ linear: { fact: { le: { form: [
      [{ kind: "length", slot: 0, path: [] }, -1],
      [{ kind: "length", slot: 1, path: [] }, 1]], bound: 0 } } } });
  }
  return out;
}

export const overlay: readonly OverlayEntry[] = [
  // `forEach` reads the length once and the present elements, data
  // properties, and writes nothing beside its callback's calls, as `every`
  // below: within the callback's footprint.
  { name: "forEach", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.foreach", "top"),
    signature: "forEach(callbackfn: (value: T, index: number, array: readonly T[]) => void, thisArg?: any): void;",
    stated: [
      ...atEachFootprint((effect) => ({ params: [callback(element, atomOf("unknown"), effect)],
        result: atomOf("undefined") })),
      ...atEachFootprint((effect) => ({ params: [callback(element, atomOf("unknown"), effect, "sparse")],
        result: atomOf("undefined") })).map((signature) =>
          ({ ...signature, receiver: arrayOf(element, true, "sparse") })),
    ] },
  { name: "map", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.map", "top"),
    signature: "map<U>(callbackfn: (value: T, index: number, array: readonly T[]) => U, thisArg?: any): U[];",
    // `map` relies on every index below the length it captured staying
    // present until it tests it. A callback whose footprint changes array
    // spines at most by `grow` keeps that fact (FOOTPRINTS.md, "Natives":
    // `map_rely`), so at each such footprint a dense
    // receiver gives a dense result, and the call's own footprint is the
    // callback's: `map` reads the receiver and allocates its result, a fresh
    // array, whose spine its result is (each signature states it). Any
    // other callback gives a result that may hold holes. A sparse receiver
    // is tested for presence before each visit, skips holes and leaves them
    // in its fresh sparse result; its callback's third argument stays sparse.
    // These are ordinary per-signature call contracts.
    stated: [
      ...stableForDensity.map((footprint) => ({
        receiver: arrayOf(element, true, "dense"),
        params: [callback(element, mappedElement, footprintEffect(footprint))],
        result: arrayOf(mappedElement, false), effect: footprintEffect(footprint, { fresh: true, freshRegion: true, ensures: mapEnsures(footprint.spine) }) })),
      { params: [callback(element, mappedElement, ordinaryEffect)],
        result: arrayOf(mappedElement, false, "sparse"), effect: footprintEffect(topFootprint, { fresh: true, freshRegion: true }) },
      ...closedFootprints.map((footprint) => ({
        receiver: arrayOf(element, true, "sparse"),
        params: [callback(element, mappedElement, footprintEffect(footprint), "sparse")],
        result: arrayOf(mappedElement, false, "sparse"),
        effect: footprintEffect(footprint, { fresh: true, freshRegion: true, ensures: mapEnsures(footprint.spine) }) })),
      // At a receiver whose present elements all have the predicate's kind
      // when the call starts (`requires`), and a callback within the empty
      // footprint, every element `map` passes has it: the callback changes
      // no location, so the spine and each element keep their contents
      // between visits (`elems_rely`), and `map` passes only present
      // elements, skipping a hole and leaving it in its fresh result. So the
      // callback is called at the predicate's type; the result's presence
      // is the receiver's.
      ...elementPredicates.flatMap(({ kind, type }) => [
        { receiver: arrayOf(element, true, "dense"), params: [callback(type, mappedElement, emptyEffect)],
          result: arrayOf(mappedElement, false), effect: footprintEffect(emptyFootprint, { fresh: true, freshRegion: true, requires: [kind], ensures: mapEnsures("keep") }) },
        { params: [callback(type, mappedElement, emptyEffect)],
          result: arrayOf(mappedElement, false, "sparse"), effect: footprintEffect(emptyFootprint, { fresh: true, freshRegion: true, requires: [kind], ensures: mapEnsures("keep") }) },
        { receiver: arrayOf(element, true, "sparse"), params: [callback(type, mappedElement, emptyEffect, "sparse")],
          result: arrayOf(mappedElement, false, "sparse"), effect: footprintEffect(emptyFootprint, { fresh: true, freshRegion: true, requires: [kind], ensures: mapEnsures("keep") }) },
      ]),
    ] },
  // `flatMap` calls the callback at each position still present when
  // visited, below the length read before the first call, and appends the
  // present elements of each array it returns, in order, to a fresh array:
  // the result holds no hole whatever the callback does. A result that is
  // no array is appended as it is, and one that is an array is flattened,
  // so the declared `U | ReadonlyArray<U>` is unsound where `U` admits an
  // array (`U := number[]` with a callback returning `[x]` gives numbers at
  // `number[]`). Stated at a callback returning an array, whose holes are
  // skipped; `thisArg` is not stated, so a call must omit it. The sparse
  // receiver signature also passes a sparse array as the callback's third
  // argument: visiting a present entry does not establish other entries.
  { name: "flatMap", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.flatmap", "top"),
    signature: "flatMap<U, This = undefined>(\n" +
      "        callback: (this: This, value: T, index: number, array: T[]) => U | ReadonlyArray<U>,\n" +
      "        thisArg?: This,\n" +
      "    ): U[];",
    unbound: ["This"],
    stated: [
      ...atEachFootprint((effect) => ({ params: [callback(element, arrayOf(mappedElement, true, "sparse"), effect, "sparse")],
        result: arrayOf(mappedElement, false) }), true).map(signature =>
          ({ ...signature, receiver: arrayOf(element, true, "sparse") })),
    ] },
  // Only the overload with an initial value. The one without, `reduce(cb)`,
  // is a second signature of the member beside the generic `reduce<U>`,
  // and a prototype member is read as one scheme with one signature
  // (SOURCE-CONTRACTS.md, "Prototype contracts"). Its throw on an empty
  // array is no reason: a throw is an outcome (SOURCE-MODEL.md, "Throws").
  // With an initial value each reads the length once, tests and reads the
  // receiver's own numeric keys, data properties (`numericOwn`), in
  // ascending (`reduce`) or descending (`reduceRight`) order, passes each
  // present element with the accumulator, and returns the last answer: it
  // writes nothing and allocates nothing, so beside the callback's calls it
  // runs no client code, and it is within the callback's footprint.
  { name: "reduce", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.reduce", "top"),
    signature: "reduce<U>(callbackfn: (previousValue: U, currentValue: T, currentIndex: number, array: readonly T[]) => U, initialValue: U): U;",
    stated: atEachFootprint((effect) => ({ params: [reducer(effect), mappedElement], result: mappedElement })) },
  { name: "reduceRight", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.reduceright", "top"),
    signature: "reduceRight<U>(callbackfn: (previousValue: U, currentValue: T, currentIndex: number, array: readonly T[]) => U, initialValue: U): U;",
    stated: atEachFootprint((effect) => ({ params: [reducer(effect), mappedElement], result: mappedElement })) },
  // These callbacks run only for properties still present when visited.
  // find/findIndex below instead visit every index in the original range.
  // Beside each callback's call, the member reads the length once, tests and
  // reads the receiver's own numeric keys, data properties (`numericOwn`),
  // and `filter` defines the kept elements on a fresh array (ordinary
  // construction), whose spine its result is: it runs no other client code
  // and writes no existing location. So at a callback within a footprint the
  // member is: a signature per closed footprint; `thisArg` is not stated.
  // At a guard within the empty footprint promising a predicate's type,
  // `every` visits every element present when it is called, each keeping
  // its contents until it returns, and answers `true` only where the guard
  // answered `true` of each: a guard's answer is a Boolean, which `every`'s
  // test reads as itself. So a `true` result leaves every present element
  // of the receiver of the guard's type (`elements`, `native-guard-every`).
  { name: "every", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.every", "top"),
    signature: "every(predicate: (value: T, index: number, array: readonly T[]) => unknown, thisArg?: any): boolean;",
    stated: [
      ...atEachFootprint((effect) => ({ params: [callback(element, atomOf("unknown"), effect)],
        result: atomOf("boolean") })),
      ...elementPredicates.map(({ kind, type }) => ({
        params: [callback(element, type, footprintEffect(emptyFootprint, { promise: { guards: { param: 0 } } }))],
        result: atomOf("boolean"), effect: footprintEffect(emptyFootprint, { elements: [kind] }) })),
      ...atEachFootprint((effect) => ({ params: [callback(element, atomOf("unknown"), effect, "sparse")],
        result: atomOf("boolean") })).map((signature) =>
          ({ ...signature, receiver: arrayOf(element, true, "sparse") })),
      ...elementPredicates.map(({ kind, type }) => ({
        receiver: arrayOf(element, true, "sparse"),
        params: [callback(element, type, footprintEffect(emptyFootprint, { promise: { guards: { param: 0 } } }), "sparse")],
        result: atomOf("boolean"), effect: footprintEffect(emptyFootprint, { elements: [kind] }) })),
    ] },
  { name: "some", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.some", "top"),
    signature: "some(predicate: (value: T, index: number, array: readonly T[]) => unknown, thisArg?: any): boolean;",
    // `some` visits only present positions, including on a sparse receiver.
    // Its third callback argument is that same array and retains its holes.
    stated: atEachFootprint((effect) => ({ params: [callback(element, atomOf("unknown"), effect, "sparse")],
        result: atomOf("boolean") })).map(signature =>
          ({ ...signature, receiver: arrayOf(element, true, "sparse") })) },
  // `filter` is reviewed against its guard overload, whose declaration binds
  // `S`, and states both of TypeScript's: the predicate one at each
  // footprint, and the guard one at a callback promising `S` of the value it
  // is passed (`native-guard-filter`). The native appends the very value it
  // passed where the answer is `true`, which the promise leaves an `S`, and
  // type membership survives every write the callbacks after it make; so
  // the result holds `S`s, without the bound `S extends T`. Each closed
  // footprint bounds both the callback's promise signature and the call;
  // collection itself only reads and writes its fresh result. A sparse
  // receiver is tested for presence before each visit too; its callback's
  // third argument stays sparse.
  { name: "filter", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.filter", "top"),
    signature: "filter<S extends T>(predicate: (value: T, index: number, array: readonly T[]) => value is S, thisArg?: any): S[];",
    stated: [
      ...atEachFootprint((effect) => ({ params: [callback(element, atomOf("unknown"), effect)],
        result: arrayOf(element, false) }), true),
      ...atEachFootprint((_effect, footprint) => ({
        params: [callback(element, guarded, footprintEffect(footprint, { promise: { guards: { param: 0 } } }))],
        result: arrayOf(guarded, false) }), true),
      ...atEachFootprint((effect) => ({ params: [callback(element, atomOf("unknown"), effect, "sparse")],
        result: arrayOf(element, false) }), true).map((signature) =>
          ({ ...signature, receiver: arrayOf(element, true, "sparse") })),
      ...atEachFootprint((_effect, footprint) => ({
        params: [callback(element, guarded, footprintEffect(footprint, { promise: { guards: { param: 0 } } }), "sparse")],
        result: arrayOf(guarded, false) }), true).map((signature) =>
          ({ ...signature, receiver: arrayOf(element, true, "sparse") })),
    ] },
  // `flat()`, at its default depth 1, visits the receiver's present
  // elements below the length it read first and, for each array, appends
  // that array's present elements, as they are, to a fresh array (ordinary
  // construction): the result holds no hole, and an element is flattened
  // one level only, whatever its own type. Stated at a receiver of arrays,
  // where each element of the result is an element of one of them; `depth`
  // is not stated, so a call must omit it. The receiver's elements are read
  // as `IsArray` and the arrays' own data properties; it runs no client code
  // and writes no existing location.
  { name: "flat", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.flat", "top"),
    signature: "flat<A, D extends number = 1>(\n" +
      "        this: A,\n" +
      "        depth?: D,\n" +
      "    ): FlatArray<A, D>[];",
    binders: ["U"],
    stated: [{ receiver: arrayOf(arrayOf(mappedElement, true, "sparse"), true, "sparse"), params: [],
      result: arrayOf(mappedElement, false, "dense"), effect: footprintEffect(emptyFootprint, { fresh: true }) }] },
  // The members below, through `at`, read the receiver's elements, convert
  // only numbers (an index, a bound) and, for `join` and `toString`,
  // elements meeting the standard conversion contract, compare by strict
  // equality or SameValueZero, and allocate only their result: they run no
  // client code and write no existing location.
  //
  // `slice()` copies its receiver: it reads the length once, then for each
  // index below it tests presence and, where present, reads the element and
  // defines it at that index of a fresh array of that length (ordinary
  // construction: no own `constructor`, the standard species), which it
  // returns. It runs no client code (the indices are no arguments to
  // convert), so the receiver keeps its contents throughout: the result
  // has the receiver's length, a hole of the receiver is a hole of the
  // result and each present element is the receiver's own value, a shallow
  // copy. Stated per receiver presence, the result at the receiver's
  // presence and length (ECMA-262, `Array.prototype.slice`, audited).
  // With arguments it copies a range, its result readable.
  { name: "slice", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.slice", "top"), signature: "slice(start?: number, end?: number): T[];",
    effect: footprintEffect(emptyFootprint, { fresh: true, preservesPublic: true }),
    stated: [
      ...presences.map((presence): StatedSignature => ({ receiver: arrayOf(element, true, presence), params: [],
        result: arrayOf(element, false, presence), effect: footprintEffect(emptyFootprint, { fresh: true, freshRegion: true, shallowCopy: true, preservesPublic: true, ensures: [
          { linear: { fact: { le: { form: [[{ kind: "length", slot: 0, path: [] }, 1],
            [{ kind: "length", slot: 1, path: [] }, -1]], bound: 0 } } } },
          { linear: { fact: { le: { form: [[{ kind: "length", slot: 0, path: [] }, -1],
            [{ kind: "length", slot: 1, path: [] }, 1]], bound: 0 } } } },
        ] }) })),
      { params: [optionalNumber], result: arrayOf(element, false) },
      { params: [optionalNumber, optionalNumber], result: arrayOf(element, false) }] },
  { name: "join", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.join", "top"), signature: "join(separator?: string): string;",
    bounds: new Map([["T", stringConvertible]]), effect: emptyEffect,
    // Get at a missing numeric key yields undefined, converted to empty text.
    // Present elements meet the same conversion bound as a readable array.
    stated: [
      { receiver: arrayOf(element, true, "sparse"), params: [], result: atomOf("string") },
      { receiver: arrayOf(element, true, "sparse"),
        params: [{ k: "union", parts: [atomOf("string"), atomOf("undefined")], span: at }], result: atomOf("string") }] },
  { name: "toString", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.tostring", "top"), signature: "toString(): string;",
    bounds: new Map([["T", stringConvertible]]), effect: emptyEffect },
  { name: "indexOf", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.indexof", "top"),
    signature: "indexOf(searchElement: T, fromIndex?: number): number;",
    // Strict equality invokes no conversion; the numeric start invokes no
    // client code. The receiver keeps its captured length throughout.
    effect: footprintEffect(emptyFootprint, { ensures: [
      { int: { slot: 0 } },
      { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1]], bound: 1 } } } },
      { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1],
        [{ kind: "length", slot: 1, path: [] }, -1]], bound: -1 } } } },
    ] }) },
  { name: "lastIndexOf", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.lastindexof", "top"),
    signature: "lastIndexOf(searchElement: T, fromIndex?: number): number;", effect: emptyEffect },
  { name: "includes", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.includes", "top"),
    signature: "includes(searchElement: T, fromIndex?: number): boolean;", effect: emptyEffect },
  { name: "at", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.at", "top"), signature: "at(index: number): T | undefined;",
    effect: emptyEffect },
  // `find` is reviewed against its guard overload, whose declaration binds
  // `S`, and states both of TypeScript's: the predicate one at each
  // footprint, and the guard one at each footprint keeping array spines
  // (`native-guard-find`), plus both at each density-preserving footprint
  // (`stableForDensity`, `spine <= grow`) on a dense receiver, where every
  // index below the captured length stays present (`map_rely`). There every
  // visit passes an element at the receiver's contract, and where the answer
  // is `true` the native returns that very value, which the promise leaves an
  // `S`, running no client code after the callback's call; where none answers
  // `true`, `undefined`.
  { name: "find", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.find", "top"),
    signature: "find<S extends T>(predicate: (value: T, index: number, obj: readonly T[]) => value is S, thisArg?: any): S | undefined;",
    stated: [
      ...atEachFootprint((effect, footprint) => ({ params: [findCallback(effect, footprint)],
        result: maybeElement })),
      ...stableForDensity.filter((footprint) => footprint.spine !== "keep").map((footprint) => ({
        receiver: arrayOf(element, true, "dense"),
        params: [callback(element, atomOf("unknown"), footprintEffect(footprint))],
        result: maybeElement,
        effect: footprintEffect(footprint) })),
      ...closedFootprints.filter((footprint) => footprint.spine === "keep").map((footprint) => ({
        params: [callback(element, guarded, footprintEffect(footprint, { promise: { guards: { param: 0 } } }))],
        result: { k: "union", parts: [guarded, atomOf("undefined")], span: at } satisfies TypeTerm,
        effect: footprintEffect(footprint) })),
      ...stableForDensity.filter((footprint) => footprint.spine !== "keep").map((footprint) => ({
        receiver: arrayOf(element, true, "dense"),
        params: [callback(element, guarded, footprintEffect(footprint, { promise: { guards: { param: 0 } } }))],
        result: { k: "union", parts: [guarded, atomOf("undefined")], span: at } satisfies TypeTerm,
        effect: footprintEffect(footprint) })),
    ] },
  { name: "findIndex", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.findindex", "top"),
    signature: "findIndex(predicate: (value: T, index: number, obj: readonly T[]) => unknown, thisArg?: any): number;",
    stated: [
      ...atEachFootprint((effect, footprint) => ({ params: [findCallback(effect, footprint)],
        result: atomOf("number") })),
      ...stableForDensity.filter((footprint) => footprint.spine !== "keep").map((footprint) => ({
        receiver: arrayOf(element, true, "dense"),
        params: [callback(element, atomOf("unknown"), footprintEffect(footprint))],
        result: atomOf("number"),
        effect: footprintEffect(footprint) })),
    ] },
  // Mutators take a mutable array.
  { name: "sort", from: "Array", trust: withinB("ECMA-262 sec-array.prototype.sort", "top"),
    signature: "sort(compareFn?: (a: T, b: T) => number): this;",
    // These are independent call contracts, not a restriction on every T.
    // An explicit comparator avoids element coercion. Omitted/undefined
    // comparison instead requires the recursive standard-conversion view.
    // Beside its comparator's calls, `sort` reads the length and the present
    // elements, data properties, calls the comparator only on the values it
    // snapshot, converts its numeric answer, and writes back to its own
    // receiver: `Set` of each index below the snapshot's count, then `Delete`
    // of each later one, changing only the receiver's spine and element
    // contents. At a comparator whose spine changes are at most `grow`, the
    // receiver's spine changes by `grow` over the whole call (`sort_grow`),
    // so the call is within `{value: any, spine: grow}`: a signature per
    // such footprint of the comparator. At any other it states no footprint.
    stated: [
      ...stableForDensity.map((footprint) => ({
        params: [{ k: "function", effect: footprintEffect(footprint), receiver: null, params: [element, element],
          rest: null, result: atomOf("number"), span: at } satisfies TypeTerm],
        result: arrayOf(element, false), effect: sortGrowEffect })),
      { params: [{ k: "function", effect: ordinaryEffect, receiver: null, params: [element, element], rest: null,
          result: atomOf("number"), span: at }],
        result: { k: "array", presence: "readable", readonly: false, element, span: at } },
      { receiver: { k: "intersection", parts: [
          { k: "array", presence: "readable", readonly: false, element, span: at },
          { k: "array", presence: "readable", readonly: true, element: stringConvertible, span: at }], span: at },
        params: [atomOf("undefined")], result: { k: "array", presence: "readable", readonly: false, element, span: at } },
    ] },
  // Footprints (SOURCE-CONTRACTS.md, "Native footprints"): `push` changes
  // the receiver's spine by `extend` and nothing else (`receiverExtendFrame`,
  // the frame its growth and append postconditions imply); `unshift`
  // changes the receiver's spine by `grow` and only element contents beside
  // it; `pop`, `shift` and `reverse` change the receiver's
  // spine arbitrarily and only element contents beside it: within
  // `{value: any, spine: keep}` but for the receiver's spine
  // (`receiverSpine`); `sort` grows it over the whole call when its
  // comparator's spine changes do. The spine relations are proved of the
  // specification steps (FootprintNatives.lean); that each native changes
  // nothing but its spine and element contents is this entry's audit.
  { name: "push", from: "Array", trust: withinB("ECMA-262 sec-array.prototype.push", "top"), signature: "push(...items: T[]): number;",
    effect: frameEffect(receiverExtendFrame, { receiverGrows: true, preservesPublic: true }) },
  { name: "pop", from: "Array", trust: withinB("ECMA-262 sec-array.prototype.pop", "top"), signature: "pop(): T | undefined;", effect: receiverSpineEffect },
  { name: "shift", from: "Array", trust: withinB("ECMA-262 sec-array.prototype.shift", "top"), signature: "shift(): T | undefined;", effect: receiverSpineEffect },
  { name: "unshift", from: "Array", trust: withinB("ECMA-262 sec-array.prototype.unshift", "top"), signature: "unshift(...items: T[]): number;",
    effect: frameEffect([{ region: { field: { x: 0, key: "[]" } }, change: "grow" }, { region: { cells: { x: 0 } }, change: "any" }], { preservesPublic: true }) },
  { name: "reverse", from: "Array", trust: withinB("ECMA-262 sec-array.prototype.reverse", "top"), signature: "reverse(): T[];", effect: receiverSpineEffect },
  // `splice` converts primitive numeric offsets, copies the removed range
  // with its holes to fresh array storage, shifts the remaining indices and
  // writes the already evaluated inserted values. Only its receiver's spine
  // and existing element values may change. One variadic contract covers
  // both installed overloads: omission of deleteCount and explicit undefined
  // have different deletion counts but the same result and effect contracts.
  { name: "splice", from: "Array", trust: withinB("ECMA-262 sec-array.prototype.splice", "top"), signature: "splice(start: number, deleteCount: number, ...items: T[]): T[];",
    stated: [{ params: [atomOf("number"), optionalNumber], rest: element, result: arrayOf(element, false),
      effect: frameEffect([{ region: { cells: { x: 0 } }, change: "any" }], { receiverSpine: true, fresh: true }) }] },
  // Iteration: `ArrayIterator<T>` extends `IteratorObject<T,
  // BuiltinIteratorReturn, unknown>`, an `Iterator<T, BuiltinIteratorReturn,
  // unknown>`, which meets `Iterator<T>`, the result `Iterable<T>` asks for.
  { name: "[Symbol.iterator]", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype-%symbol.iterator%", "top"),
    signature: "[Symbol.iterator](): ArrayIterator<T>;", resultAs: "Iterator", effect: emptyEffect },
  // `values` is the same function as `[Symbol.iterator]`; `keys` and
  // `entries` are iterators of the same kind (CreateArrayIterator), each step
  // reading the receiver's current length (its own data property) and, for
  // `entries`, its element at the index as `[Symbol.iterator]`'s does,
  // yielding the index or a fresh pair (CreateArrayFromList). Each call
  // allocates a fresh iterator and runs no code. The result is read as an
  // `IterableIterator`: the iterator is its own (`%IteratorPrototype%`'s
  // `[Symbol.iterator]` returns it), and a loop steps it by the iterator
  // protocol, its chain holding no `return` (DESIGN.md, "Trust surface").
  { name: "values", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.values", "top"), signature: "values(): ArrayIterator<T>;", resultAs: "IterableIterator",
    effect: emptyEffect },
  { name: "keys", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.keys", "top"), signature: "keys(): ArrayIterator<number>;", resultAs: "IterableIterator",
    effect: emptyEffect },
  { name: "entries", from: "ReadonlyArray", trust: withinB("ECMA-262 sec-array.prototype.entries", "top"), signature: "entries(): ArrayIterator<[number, T]>;",
    resultAs: "IterableIterator", effect: emptyEffect },
  // Not listed: `concat` names `ConcatArray`.
];


/** The members of the primitive wrappers' prototypes. Each is an own property
 * of that prototype (so `String.prototype.toLocaleString`, which is
 * `Object.prototype`'s, is not listed). A member that throws on some
 * arguments (`repeat(-1)`) is read as declared; one whose declaration admits
 * a `RegExp` is stated at the strings (`split`, `replace`); members only a
 * `RegExp` or an `any` callback serves (`match`, `search`, `replace` with a
 * replacer) are not listed. `locales` is stated at a string or a readonly
 * array of strings, read by index; `options`, an `Intl` interface whose
 * values the host converts, running an object's own `toString`, is dropped,
 * so a call must omit it. A string owns `length` and its indices, which are
 * not the prototype's. */
const primitiveOverlay: Readonly<Record<string, readonly OverlayEntry[]>> &
  Readonly<Record<PrimitiveKind, readonly OverlayEntry[]>> = {
  string: [
    { name: "toString", from: "String", trust: withinB("ECMA-262 sec-string.prototype.tostring", "top"), signature: "toString(): string;" },
    { name: "valueOf", from: "String", trust: withinB("ECMA-262 sec-string.prototype.valueof", "top"), signature: "valueOf(): string;" },
    { name: "charAt", from: "String", trust: withinB("ECMA-262 sec-string.prototype.charat", "top"), signature: "charAt(pos: number): string;" },
    // Primitive receiver and numeric position have no coercion callbacks.
    // The bounded form returns a safe integer code unit; the general form
    // includes NaN for an out-of-range converted position.
    { name: "charCodeAt", from: "String", trust: withinB("ECMA-262 sec-string.prototype.charcodeat", "top"), signature: "charCodeAt(index: number): number;",
      stated: [
        { params: [atomOf("number")], result: atomOf("number"), effect: footprintEffect(emptyFootprint, {
          pre: [
            { int: { slot: 1 } },
            { linear: { fact: { le: { form: [[{ kind: "value", slot: 1, path: [] }, -1]], bound: 0 } } } },
            { linear: { fact: { le: { form: [[{ kind: "value", slot: 1, path: [] }, 1],
              [{ kind: "strLength", slot: 0, path: [] }, -1]], bound: -1 } } } },
          ],
          ensures: [
            { int: { slot: 0 } },
            { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1]], bound: 0 } } } },
            { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1]], bound: 0xffff } } } },
          ],
        }) },
        { params: [atomOf("number")], result: atomOf("number") }
      ] },
    { name: "concat", from: "String", trust: withinB("ECMA-262 sec-string.prototype.concat", "top"), signature: "concat(...strings: string[]): string;" },
    { name: "indexOf", from: "String", trust: withinB("ECMA-262 sec-string.prototype.indexof", "top"), signature: "indexOf(searchString: string, position?: number): number;",
      stated: [
        { params: [atomOf("string"), optionalNumber], result: atomOf("number"),
        effect: footprintEffect(emptyFootprint, {
          pre: [{ linear: { fact: { le: { form: [[{ kind: "strLength", slot: 1, path: [] }, -1]], bound: -1 } } } }],
          ensures: [
          { int: { slot: 0 } },
          { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1]], bound: 1 } } } },
          { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1], [{ kind: "strLength", slot: 1, path: [] }, -1]], bound: -1 } } } },
        ] }) },
        { params: [atomOf("string"), optionalNumber], result: atomOf("number"),
        effect: footprintEffect(emptyFootprint, { ensures: [
          { int: { slot: 0 } },
          { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1]], bound: 1 } } } },
          { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1], [{ kind: "strLength", slot: 1, path: [] }, -1]], bound: 0 } } } },
        ] }) }
      ] },
    { name: "lastIndexOf", from: "String", trust: withinB("ECMA-262 sec-string.prototype.lastindexof", "top"),
      signature: "lastIndexOf(searchString: string, position?: number): number;",
      stated: [
        { params: [atomOf("string"), optionalNumber], result: atomOf("number"),
        effect: footprintEffect(emptyFootprint, {
          pre: [{ linear: { fact: { le: { form: [[{ kind: "strLength", slot: 1, path: [] }, -1]], bound: -1 } } } }],
          ensures: [
          { int: { slot: 0 } },
          { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1]], bound: 1 } } } },
          { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1], [{ kind: "strLength", slot: 1, path: [] }, -1]], bound: -1 } } } },
        ] }) },
        { params: [atomOf("string"), optionalNumber], result: atomOf("number"),
        effect: footprintEffect(emptyFootprint, { ensures: [
          { int: { slot: 0 } },
          { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1]], bound: 1 } } } },
          { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1], [{ kind: "strLength", slot: 1, path: [] }, -1]], bound: 0 } } } },
        ] }) }
      ] },
    { name: "localeCompare", from: "String", trust: withinB("ECMA-262 sec-string.prototype.localecompare", "top"), signature: "localeCompare(that: string): number;" },
    { name: "slice", from: "String", trust: withinB("ECMA-262 sec-string.prototype.slice", "top"), signature: "slice(start?: number, end?: number): string;",
      stated: [
        { params: [atomOf("number"), atomOf("number")], result: atomOf("string"),
          effect: footprintEffect(emptyFootprint, {
            pre: [
              { int: { slot: 1 } },
              { int: { slot: 2 } },
              { linear: { fact: { le: { form: [[{ kind: "value", slot: 1, path: [] }, -1]], bound: 0 } } } },
              { linear: { fact: { le: { form: [[{ kind: "value", slot: 1, path: [] }, 1], [{ kind: "value", slot: 2, path: [] }, -1]], bound: 0 } } } },
              { linear: { fact: { le: { form: [[{ kind: "value", slot: 2, path: [] }, 1], [{ kind: "strLength", slot: 0, path: [] }, -1]], bound: 0 } } } }
            ],
            ensures: [
              { linear: { fact: { le: { form: [[{ kind: "strLength", slot: 0, path: [] }, 1], [{ kind: "value", slot: 3, path: [] }, -1], [{ kind: "value", slot: 2, path: [] }, 1]], bound: 0 } } } },
              { linear: { fact: { le: { form: [[{ kind: "strLength", slot: 0, path: [] }, -1], [{ kind: "value", slot: 3, path: [] }, 1], [{ kind: "value", slot: 2, path: [] }, -1]], bound: 0 } } } }
            ],
          }) },
        { params: [optionalNumber, optionalNumber], result: atomOf("string") }
      ] },
    { name: "substring", from: "String", trust: withinB("ECMA-262 sec-string.prototype.substring", "top"), signature: "substring(start: number, end?: number): string;" },
    { name: "toLowerCase", from: "String", trust: withinB("ECMA-262 sec-string.prototype.tolowercase", "top"), signature: "toLowerCase(): string;" },
    { name: "toUpperCase", from: "String", trust: withinB("ECMA-262 sec-string.prototype.touppercase", "top"), signature: "toUpperCase(): string;" },
    { name: "trim", from: "String", trust: withinB("ECMA-262 sec-string.prototype.trim", "top"), signature: "trim(): string;" },
    { name: "includes", from: "String", trust: withinB("ECMA-262 sec-string.prototype.includes", "top"), signature: "includes(searchString: string, position?: number): boolean;" },
    { name: "startsWith", from: "String", trust: withinB("ECMA-262 sec-string.prototype.startswith", "top"),
      signature: "startsWith(searchString: string, position?: number): boolean;" },
    { name: "endsWith", from: "String", trust: withinB("ECMA-262 sec-string.prototype.endswith", "top"), signature: "endsWith(searchString: string, endPosition?: number): boolean;" },
    // Any other form is a `RangeError`, an outcome: the overload taking any
    // string, or none, is read.
    { name: "normalize", from: "String", trust: withinB("ECMA-262 sec-string.prototype.normalize", "top"), signature: "normalize(form?: string): string;" },
    // A negative or infinite count is a `RangeError`.
    { name: "repeat", from: "String", trust: withinB("ECMA-262 sec-string.prototype.repeat", "top"), signature: "repeat(count: number): string;" },
    // With a string pattern, the host reads no `[Symbol.split]` or
    // `[Symbol.replace]` of the client's (a string primitive's lookup ends at
    // `String.prototype`, which has none), and `$` patterns in a string
    // replacement are string operations. A `RegExp`, and a replacer
    // callback, are not stated. `split` gives a fresh array of strings,
    // whose spine its result is; `replaceAll` of a non-global `RegExp` would
    // throw.
    { name: "split", from: "String", trust: withinB("ECMA-262 sec-string.prototype.split", "top"), signature: "split(separator: string | RegExp, limit?: number): string[];",
      effect: footprintEffect(emptyFootprint, { fresh: true }),
      stated: [{ params: [atomOf("string"), optionalNumber],
        result: { k: "array", presence: "dense", readonly: false, element: atomOf("string"), span: at } }] },
    { name: "replace", from: "String", trust: withinB("ECMA-262 sec-string.prototype.replace", "top"), signature: "replace(searchValue: string | RegExp, replaceValue: string): string;",
      stated: [{ params: [atomOf("string"), atomOf("string")], result: atomOf("string") }] },
    { name: "replaceAll", from: "String", trust: withinB("ECMA-262 sec-string.prototype.replaceall", "top"),
      signature: "replaceAll(searchValue: string | RegExp, replaceValue: string): string;",
      stated: [{ params: [atomOf("string"), atomOf("string")], result: atomOf("string") }] },
    // `codePointAt` of a string primitive at a number: RequireObjectCoercible
    // and ToString of the receiver, and ToIntegerOrInfinity of the position,
    // run no code; `undefined` where the integer is outside [0, length), the
    // code point starting there otherwise (CodePointAt), a code unit where it
    // is no leading surrogate followed by a trailing one. Two signatures: any
    // position, a number or `undefined`; and a safe integer `i`,
    // `0 ≤ i < strLength(s)`, a number, a safe integer in [0, 0x10FFFF]: such
    // an `i` is its own ToIntegerOrInfinity and inside the string (the
    // receiver at position 0, the position at 1; the result at 0 of the
    // postcondition).
    { name: "codePointAt", from: "String", trust: withinB("ECMA-262 sec-string.prototype.codepointat", "top"), signature: "codePointAt(pos: number): number | undefined;",
      stated: [
        { params: [atomOf("number")], result: optionalNumber },
        { params: [atomOf("number")], result: atomOf("number"), effect: footprintEffect(emptyFootprint, {
          pre: [
            { int: { slot: 1 } },
            { linear: { fact: { le: { form: [[{ kind: "value", slot: 1, path: [] }, -1]], bound: 0 } } } },
            { linear: { fact: { le: { form: [[{ kind: "value", slot: 1, path: [] }, 1],
              [{ kind: "strLength", slot: 0, path: [] }, -1]], bound: -1 } } } },
          ],
          ensures: [
            { int: { slot: 0 } },
            { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1]], bound: 0 } } } },
            { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1]], bound: 0x10ffff } } } },
            // A code point past 0xFFFF is a surrogate pair's, two code units
            // from `i`: `r ≤ 0xFFFF + 0x100000·(strLength(s) − i − 1)`, so
            // `0xFFFF < r` gives `i + 2 ≤ strLength(s)`.
            { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1],
              [{ kind: "value", slot: 2, path: [] }, 0x100000], [{ kind: "strLength", slot: 1, path: [] }, -0x100000]],
              bound: 0xffff - 0x100000 } } } },
          ] }) },
      ] },
    { name: "trimStart", from: "String", trust: withinB("ECMA-262 sec-string.prototype.trimstart", "top"), signature: "trimStart(): string;" },
    { name: "trimEnd", from: "String", trust: withinB("ECMA-262 sec-string.prototype.trimend", "top"), signature: "trimEnd(): string;" },
    // The pad is a string; a length past the host's string limit is a
    // `RangeError`.
    { name: "padStart", from: "String", trust: withinB("ECMA-262 sec-string.prototype.padstart", "top"), signature: "padStart(targetLength: number, padString?: string): string;" },
    { name: "padEnd", from: "String", trust: withinB("ECMA-262 sec-string.prototype.padend", "top"), signature: "padEnd(targetLength: number, padString?: string): string;" },
    { name: "at", from: "String", trust: withinB("ECMA-262 sec-string.prototype.at", "top"), signature: "at(index: number): string | undefined;" },
  ],
  number: [
    // Each throws a `RangeError` outside 2..36 radixes, 0..100 digits, 1..100
    // precision: an outcome, not a wrong value.
    { name: "toString", from: "Number", trust: withinB("ECMA-262 sec-number.prototype.tostring", "top"), signature: "toString(radix?: number): string;" },
    { name: "valueOf", from: "Number", trust: withinB("ECMA-262 sec-number.prototype.valueof", "top"), signature: "valueOf(): number;" },
    { name: "toFixed", from: "Number", trust: withinB("ECMA-262 sec-number.prototype.tofixed", "top"), signature: "toFixed(fractionDigits?: number): string;" },
    { name: "toExponential", from: "Number", trust: withinB("ECMA-262 sec-number.prototype.toexponential", "top"), signature: "toExponential(fractionDigits?: number): string;" },
    { name: "toPrecision", from: "Number", trust: withinB("ECMA-262 sec-number.prototype.toprecision", "top"), signature: "toPrecision(precision?: number): string;" },
    { name: "toLocaleString", from: "Number", trust: withinB("ECMA-262 sec-number.prototype.tolocalestring", "top"),
      signature: "toLocaleString(locales?: string | string[], options?: Intl.NumberFormatOptions): string;",
      stated: [{ params: [locales], result: atomOf("string") }] },
  ],
  bigint: [
    { name: "toString", from: "BigInt", trust: withinB("ECMA-262 sec-bigint.prototype.tostring", "top"), signature: "toString(radix?: number): string;" },
    { name: "valueOf", from: "BigInt", trust: withinB("ECMA-262 sec-bigint.prototype.valueof", "top"), signature: "valueOf(): bigint;" },
    { name: "toLocaleString", from: "BigInt", trust: withinB("ECMA-262 sec-bigint.prototype.tolocalestring", "top"),
      signature: "toLocaleString(locales?: Intl.LocalesArgument, options?: BigIntToLocaleStringOptions): string;",
      stated: [{ params: [locales], result: atomOf("string") }] },
  ],
  boolean: [
    { name: "valueOf", from: "Boolean", trust: withinB("ECMA-262 sec-boolean.prototype.valueof", "top"), signature: "valueOf(): boolean;" },
    // TypeScript reads it from `Object`; `Boolean.prototype` owns it.
    { name: "toString", from: "Object", trust: withinB("ECMA-262 sec-boolean.prototype.tostring", "top"), signature: "toString(): string;" },
  ],
};

/** Standard library interfaces read through the overlay rather than as
 * declared (SOURCE-CONTRACTS.md, "Prototype contracts"): a reference to
 * `Set<T>`, `Map<K, V>` or `Date` is the interface with only the members
 * listed, each a host-relative method on the object it is read from (its
 * prototype's, at run time), a property a readonly view. Every other member,
 * overload and base is left out, which gives a supertype of the declared
 * interface. A `this` result is the receiver (`resultIsReceiver`), the
 * interface at its own parameters, which the library's declared methods do
 * return. `thisArg` is dropped, as for arrays.
 *
 * The host's collections hold their elements in internal slots the model
 * does not see; a method's contract is what it returns. `Set<T>` and
 * `Map<K, V>` are invariant in their parameters, since `add` and `set` take
 * them and `has`, `get` and `forEach` give them. `keys`, `values` and
 * `entries` give a `SetIterator` or `MapIterator`, read as an `Iterator` of
 * its argument. Not listed: `[Symbol.toStringTag]`. Of `Date`, the getters,
 * `setTime`, `valueOf`, `toString` and `toISOString` (a `RangeError` for an
 * invalid date, an outcome); `[Symbol.toPrimitive]`, whose overloads take
 * hints, is not listed, nor the members taking locales.
 *
 * The readers state the empty footprint: `has` and `get` compare by
 * SameValueZero and run no code, `keys`, `values`, `entries` and
 * `[Symbol.iterator]` allocate a fresh iterator, and `Date`'s getters,
 * `valueOf`, `toString` and `toISOString` read its time value. The members
 * that change a `Set` or a `Map` (`add`, `set`, `delete`, `clear`) state
 * `{this.size: scalar}` (`changesSize`, whose closed bound is
 * `{value: scalar, spine: keep}`): they compare keys by SameValueZero, run no
 * code, and write only the receiver's internal slots, which no location of the
 * model holds, and the receiver's own `size`, a readonly view holding a
 * number, which they set to a number. `Date`'s `setTime` takes a number, runs
 * no code, and states `{value: scalar, spine: keep}` (`changesValues`). A
 * `WeakMap`'s `set` and `delete` state the empty footprint: it has no `size`.
 * `forEach`, which calls its callback, states none (SOURCE-CONTRACTS.md,
 * "Native footprints"). */
const changesValues = footprintEffect({ value: "scalar", spine: "keep" });
const changesSize = frameEffect([{ region: { field: { x: 0, key: "size" } }, change: "scalar" }], { preservesPublic: true });
const emptyPublicEffect = footprintEffect(emptyFootprint, { preservesPublic: true });
export const interfaceOverlay: Map<string, readonly OverlayEntry[]> = new Map<string, readonly OverlayEntry[]>([
  ["Set", [
    { name: "add", from: "Set", trust: withinB("ECMA-262 sec-set.prototype.add", "top"), signature: "add(value: T): this;", resultIsReceiver: true, effect: changesSize },
    { name: "clear", from: "Set", trust: withinB("ECMA-262 sec-set.prototype.clear", "top"), signature: "clear(): void;", effect: changesSize },
    { name: "delete", from: "Set", trust: withinB("ECMA-262 sec-set.prototype.delete", "top"), signature: "delete(value: T): boolean;", effect: changesSize },
    { name: "forEach", from: "Set", trust: withinB("ECMA-262 sec-set.prototype.foreach", "top"),
      signature: "forEach(callbackfn: (value: T, value2: T, set: Set<T>) => void, thisArg?: any): void;",
      drop: ["thisArg"] },
    { name: "has", from: "Set", trust: withinB("ECMA-262 sec-set.prototype.has", "top"), signature: "has(value: T): boolean;", effect: emptyEffect },
    { name: "size", from: "Set", trust: withinB("ECMA-262 sec-get-set.prototype.size", "top"), signature: "readonly size: number;" },
    // A host collection's tag, which its prototype holds: no object the
    // fragment builds has one (a literal or class writes no well-known
    // symbol key but `Symbol.iterator`), so none passes for a host `Set`,
    // whose iteration is the host's (`%Iterate:Set%`).
    { name: "[Symbol.toStringTag]", from: "Set", trust: withinB("ECMA-262 sec-set.prototype-%symbol.tostringtag%", "top"), signature: "readonly [Symbol.toStringTag]: string;" },
    // As for arrays: `SetIterator<T>` is an `Iterator<T>`.
    { name: "[Symbol.iterator]", from: "Set", trust: withinB("ECMA-262 sec-set.prototype-%symbol.iterator%", "top"), signature: "[Symbol.iterator](): SetIterator<T>;",
      resultAs: "NativeIterator", effect: emptyEffect },
    // A `SetIterator<T>` is read as an `Iterator<T>` too; a `for...of` over
    // one steps it as the host's (`intrinsics.mts`).
    { name: "keys", from: "Set", trust: withinB("ECMA-262 sec-set.prototype.keys", "top"), signature: "keys(): SetIterator<T>;", resultAs: "NativeIterator", effect: emptyEffect },
    { name: "values", from: "Set", trust: withinB("ECMA-262 sec-set.prototype.values", "top"), signature: "values(): SetIterator<T>;", resultAs: "NativeIterator", effect: emptyEffect },
    { name: "entries", from: "Set", trust: withinB("ECMA-262 sec-set.prototype.entries", "top"), signature: "entries(): SetIterator<[T, T]>;", resultAs: "NativeIterator", effect: emptyEffect },
  ]],
  // Results describe normal returns. Native set throws TypeError for keys
  // other than objects and non-registered symbols; get/has/delete return
  // undefined/false for those keys. The declared K limits admitted calls.
  // `set` and `delete` write only the table, the receiver's
  // `[[WeakMapData]]`, which no location of the model holds: a weak map
  // states no property but its tag, which neither changes. So both state
  // the empty footprint, as `%ByteSet%` does (SOURCE-CONTRACTS.md, "Weak
  // tables").
  ["WeakMap", [
    { name: "get", from: "WeakMap", trust: withinB("ECMA-262 sec-weakmap.prototype.get", "top"), signature: "get(key: K): V | undefined;", effect: emptyPublicEffect },
    { name: "has", from: "WeakMap", trust: withinB("ECMA-262 sec-weakmap.prototype.has", "top"), signature: "has(key: K): boolean;", effect: emptyPublicEffect },
    { name: "set", from: "WeakMap", trust: withinB("ECMA-262 sec-weakmap.prototype.set", "top"), signature: "set(key: K, value: V): this;", resultIsReceiver: true,
      effect: emptyPublicEffect },
    { name: "delete", from: "WeakMap", trust: withinB("ECMA-262 sec-weakmap.prototype.delete", "top"), signature: "delete(key: K): boolean;", effect: emptyPublicEffect },
    { name: "[Symbol.toStringTag]", from: "WeakMap", trust: withinB("ECMA-262 sec-weakmap.prototype-%symbol.tostringtag%", "top"), signature: "readonly [Symbol.toStringTag]: string;" },
  ]],
  ["Map", [
    { name: "clear", from: "Map", trust: withinB("ECMA-262 sec-map.prototype.clear", "top"), signature: "clear(): void;", effect: changesSize },
    { name: "delete", from: "Map", trust: withinB("ECMA-262 sec-map.prototype.delete", "top"), signature: "delete(key: K): boolean;", effect: changesSize },
    { name: "forEach", from: "Map", trust: withinB("ECMA-262 sec-map.prototype.foreach", "top"),
      signature: "forEach(callbackfn: (value: V, key: K, map: Map<K, V>) => void, thisArg?: any): void;",
      drop: ["thisArg"] },
    // TypeScript's own `V | undefined`: a key the map lacks reads nothing.
    { name: "get", from: "Map", trust: withinB("ECMA-262 sec-map.prototype.get", "top"), signature: "get(key: K): V | undefined;", effect: emptyEffect },
    { name: "has", from: "Map", trust: withinB("ECMA-262 sec-map.prototype.has", "top"), signature: "has(key: K): boolean;", effect: emptyEffect },
    { name: "set", from: "Map", trust: withinB("ECMA-262 sec-map.prototype.set", "top"), signature: "set(key: K, value: V): this;", resultIsReceiver: true,
      effect: changesSize },
    { name: "size", from: "Map", trust: withinB("ECMA-262 sec-get-map.prototype.size", "top"), signature: "readonly size: number;" },
    { name: "[Symbol.toStringTag]", from: "Map", trust: withinB("ECMA-262 sec-map.prototype-%symbol.tostringtag%", "top"), signature: "readonly [Symbol.toStringTag]: string;" },
    { name: "[Symbol.iterator]", from: "Map", trust: withinB("ECMA-262 sec-map.prototype-%symbol.iterator%", "top"), signature: "[Symbol.iterator](): MapIterator<[K, V]>;",
      resultAs: "NativeIterator", effect: emptyEffect },
    { name: "keys", from: "Map", trust: withinB("ECMA-262 sec-map.prototype.keys", "top"), signature: "keys(): MapIterator<K>;", resultAs: "NativeIterator", effect: emptyEffect },
    { name: "values", from: "Map", trust: withinB("ECMA-262 sec-map.prototype.values", "top"), signature: "values(): MapIterator<V>;", resultAs: "NativeIterator", effect: emptyEffect },
    { name: "entries", from: "Map", trust: withinB("ECMA-262 sec-map.prototype.entries", "top"), signature: "entries(): MapIterator<[K, V]>;", resultAs: "NativeIterator", effect: emptyEffect },
  ]],
  // The readers' views of a `Set` and a `Map`, read through the overlay as
  // `ReadonlyArray` is through `ArrayProto`, at the restriction of the
  // collection's own readers (`thisArg` dropped, `[Symbol.iterator]`'s
  // result read as an `Iterator`, and `keys`', `values`' and `entries'` as
  // an `IterableIterator`, its own `[Symbol.iterator]` kept, which the native
  // collection iterator meets), so that a `Set<T>` is a `ReadonlySet<T>` and
  // a `Map<K, V>` a `ReadonlyMap<K, V>`. A program's object may meet these
  // interfaces, which state no `[Symbol.toStringTag]`: each member keeps the
  // effect its declaration states, and an iteration runs the iterator
  // protocol (`iterationKind` in `declaration-graph.mts` picks it for a call
  // of `keys`, `values` or `entries`).
  ["ReadonlySet", [
    { name: "forEach", from: "ReadonlySet", trust: withinB("ECMA-262 sec-set.prototype.foreach", "top"),
      signature: "forEach(callbackfn: (value: T, value2: T, set: ReadonlySet<T>) => void, thisArg?: any): void;",
      drop: ["thisArg"] },
    { name: "has", from: "ReadonlySet", trust: withinB("ECMA-262 sec-set.prototype.has", "top"), signature: "has(value: T): boolean;" },
    { name: "size", from: "ReadonlySet", trust: withinB("ECMA-262 sec-get-set.prototype.size", "top"), signature: "readonly size: number;" },
    { name: "[Symbol.iterator]", from: "ReadonlySet", trust: withinB("ECMA-262 sec-set.prototype-%symbol.iterator%", "top"), signature: "[Symbol.iterator](): SetIterator<T>;",
      resultAs: "Iterator" },
    { name: "keys", from: "ReadonlySet", trust: withinB("ECMA-262 sec-set.prototype.keys", "top"), signature: "keys(): SetIterator<T>;", resultAs: "IterableIterator" },
    { name: "values", from: "ReadonlySet", trust: withinB("ECMA-262 sec-set.prototype.values", "top"), signature: "values(): SetIterator<T>;", resultAs: "IterableIterator" },
    { name: "entries", from: "ReadonlySet", trust: withinB("ECMA-262 sec-set.prototype.entries", "top"), signature: "entries(): SetIterator<[T, T]>;", resultAs: "IterableIterator" },
  ]],
  ["ReadonlyMap", [
    { name: "forEach", from: "ReadonlyMap", trust: withinB("ECMA-262 sec-map.prototype.foreach", "top"),
      signature: "forEach(callbackfn: (value: V, key: K, map: ReadonlyMap<K, V>) => void, thisArg?: any): void;",
      drop: ["thisArg"] },
    { name: "get", from: "ReadonlyMap", trust: withinB("ECMA-262 sec-map.prototype.get", "top"), signature: "get(key: K): V | undefined;" },
    { name: "has", from: "ReadonlyMap", trust: withinB("ECMA-262 sec-map.prototype.has", "top"), signature: "has(key: K): boolean;" },
    { name: "size", from: "ReadonlyMap", trust: withinB("ECMA-262 sec-get-map.prototype.size", "top"), signature: "readonly size: number;" },
    { name: "[Symbol.iterator]", from: "ReadonlyMap", trust: withinB("ECMA-262 sec-map.prototype-%symbol.iterator%", "top"), signature: "[Symbol.iterator](): MapIterator<[K, V]>;",
      resultAs: "Iterator" },
    { name: "keys", from: "ReadonlyMap", trust: withinB("ECMA-262 sec-map.prototype.keys", "top"), signature: "keys(): MapIterator<K>;", resultAs: "IterableIterator" },
    { name: "values", from: "ReadonlyMap", trust: withinB("ECMA-262 sec-map.prototype.values", "top"), signature: "values(): MapIterator<V>;", resultAs: "IterableIterator" },
    { name: "entries", from: "ReadonlyMap", trust: withinB("ECMA-262 sec-map.prototype.entries", "top"), signature: "entries(): MapIterator<[K, V]>;", resultAs: "IterableIterator" },
  ]],
  ["Date", [
    ...["valueOf", "getTime", "getFullYear", "getUTCFullYear", "getMonth", "getUTCMonth", "getDate",
      "getUTCDate", "getDay", "getUTCDay", "getHours", "getUTCHours", "getMinutes", "getUTCMinutes",
      "getSeconds", "getUTCSeconds", "getMilliseconds", "getUTCMilliseconds", "getTimezoneOffset"]
      .map((name): OverlayEntry => ({ name, from: "Date", trust: withinB(`ECMA-262 sec-date.prototype.${name.toLowerCase()}`, "top"), signature: `${name}(): number;`, effect: emptyEffect })),
    { name: "setTime", from: "Date", trust: withinB("ECMA-262 sec-date.prototype.settime", "top"), signature: "setTime(time: number): number;", effect: changesValues },
    ...["toString", "toISOString"]
      .map((name): OverlayEntry => ({ name, from: "Date", trust: withinB(`ECMA-262 sec-date.prototype.${name.toLowerCase()}`, "top"), signature: `${name}(): string;`, effect: emptyEffect })),
  ]],
]);

/** The native collection iterator `NativeCollectionIterator<T>`, what a
 * `Set`'s or a `Map`'s `keys`, `values`, `entries` and `[Symbol.iterator]`
 * return: the library's `IterableIterator<T>`, its `[Symbol.iterator]`
 * `%IteratorPrototype%`'s, which returns the iterator, marked by `[⟨CollectionIterator⟩]:
 * undefined`, a key no source declaration, literal or class states. So only
 * those members give a value of it, and the host iteration intrinsic
 * `%Iterate:Iterator%`, which steps it as the built-in iterator does,
 * requires it: an `Iterator<T>` of any other source, a `ReadonlySet`'s
 * included, runs the iterator protocol or is refused there. */
export const collectionIteratorMark: DeclarationIdentity =
  { module: "tscert/collections", name: "CollectionIterator", span: [0, 0] };
export const nativeCollectionIteratorIdentity: DeclarationIdentity =
  { module: "tscert/collections", name: "NativeCollectionIterator", span: [0, 0] };
export function nativeCollectionIteratorDefinition(mark: number,
    iterator: (element: TypeTerm) => TypeTerm): TypeDefinition {
  return { declaration: nativeCollectionIteratorIdentity, bases: [],
    parameters: [{ name: "T", span: [0, 0], defaulted: false }],
    expression: { k: "intersection", span: [0, 0], parts: [iterator({ k: "parameter", index: 0, span: [0, 0] }),
      { k: "object", stringIndex: null, calls: [], span: [0, 0], fields: [{ name: { symbol: mark },
        optional: false, readonly: true, type: { k: "atom", name: "undefined", span: [0, 0] }, span: [0, 0] }] }] } };
}
/** The native collection iterator over `element`. */
export const nativeCollectionIterator = (element: TypeTerm): TypeTerm => ({ k: "reference", args: [element],
  span: [0, 0], reference: { name: nativeCollectionIteratorIdentity.name, span: [0, 0], arguments: [[0, 0]],
    target: nativeCollectionIteratorIdentity } });

/** The reading view of a host collection, `NativeSetView<T>` and
 * `NativeMapView<K, V>`: the members of the `Set<T>` and `Map<K, V>`
 * overlays above that take no element, `[Symbol.toStringTag]`, `size`,
 * `[Symbol.iterator]`, `keys`, `values` and `entries`, each as the overlay
 * reads it. So a `Set<T>` is a `NativeSetView<T>` and a `Map<K, V>` a
 * `NativeMapView<K, V>`, by width; the view is covariant in its parameters,
 * since it states no member taking one, and a value of it is written
 * nothing through it. Only a host collection meets it, as only one meets
 * the overlay: its iterators are the marked native collection iterator,
 * which no source value is, and its tag a well-known symbol key no object
 * the fragment builds writes. It is the parameter of `%Iterate:Set%` and
 * `%Iterate:Map%` and what `%InstanceOf:Set%` and `%InstanceOf:Map%`
 * promise of an operand answering `true` (`intrinsics.mts`). */
export type CollectionKind = "Set" | "Map";
export const nativeCollectionViewIdentity = (kind: CollectionKind): DeclarationIdentity =>
  ({ module: "tscert/collections", name: `Native${kind}View`, span: [0, 0] });
/** The keys the view reads by, the well-known symbols `Symbol.iterator`
 * and `Symbol.toStringTag`, by their indices among the listed symbols. */
export type CollectionViewKeys = { iterator: number; toStringTag: number };
export function nativeCollectionViewDefinition(kind: CollectionKind, keys: CollectionViewKeys,
    iterator: (element: TypeTerm) => TypeTerm): TypeDefinition {
  const span: [number, number] = [0, 0];
  const parameter = (index: number): TypeTerm => ({ k: "parameter", index, span });
  const pair = (first: TypeTerm, second: TypeTerm): TypeTerm =>
    ({ k: "tuple", presence: "dense", readonly: false, required: [first, second], optional: [], rest: null, span });
  // The elements each iterator steps through: a `Set`'s values, its entries
  // `[v, v]`; a `Map`'s entries `[k, v]`, its keys and its values.
  const [element, keyed, valued, entry]: [TypeTerm, TypeTerm, TypeTerm, TypeTerm] = kind === "Set"
    ? [parameter(0), parameter(0), parameter(0), pair(parameter(0), parameter(0))]
    : [pair(parameter(0), parameter(1)), parameter(0), parameter(1), pair(parameter(0), parameter(1))];
  const method = (name: PropertyKey, result: TypeTerm) => ({ name, optional: false, readonly: false, span,
    type: { k: "function", effect: emptyEffect, receiver: { k: "self", span }, params: [], rest: null,
      result: iterator(result), span } satisfies TypeTerm });
  const property = (name: PropertyKey, type: "string" | "number") =>
    ({ name, optional: false, readonly: true, type: { k: "atom", name: type, span } satisfies TypeTerm, span });
  return { declaration: nativeCollectionViewIdentity(kind), bases: [],
    parameters: (kind === "Set" ? ["T"] : ["K", "V"]).map(name => ({ name, span, defaulted: false })),
    expression: { k: "object", stringIndex: null, calls: [], span, fields: [
      property({ symbol: keys.toStringTag }, "string"), property("size", "number"),
      method({ symbol: keys.iterator }, element), method("keys", keyed), method("values", valued),
      method("entries", entry)] } };
}
/** The view of a host collection at its arguments. */
export const nativeCollectionView = (kind: CollectionKind, args: TypeTerm[]): TypeTerm => {
  const identity = nativeCollectionViewIdentity(kind);
  return { k: "reference", args, span: [0, 0], reference: { name: identity.name, span: [0, 0],
    arguments: args.map((): [number, number] => [0, 0]), target: identity } };
};

/** What the overlay reads through the declaration graph: the symbol a
 * computed key names, and a reference to a standard library interface, which
 * then joins the graph. */
export type OverlayLibrary = {
  symbol: (written: ts.PropertyAccessExpression | ts.Identifier) => number;
  /** Identity from the standard library, never a synthetic identifier node. */
  wellKnownSymbol: (name: string) => number | null;
  reference: (node: ts.InterfaceDeclaration, args: TypeTerm[], span: [number, number]) => TypeTerm;
  /** Whether a file is one of the standard library's, by the compiler's own
   * library resolution. */
  libraryFile: (file: ts.SourceFile) => boolean;
  reviewed: ReviewedReader;
};

/** Read `body`, an interface's binders and members (`<T> { ... }`), as the
 * compiler parses an interface declaration of it: the overlay's reviewed
 * signatures, which the project's library may not declare. Only the syntax is
 * read, inside `read`. */
export type ReviewedReader = (body: string, read: (declaration: ts.InterfaceDeclaration) => void) => void;

/** The synthetic declaration the array types' prototype view names. */
const arrayProtoIdentity: DeclarationIdentity =
  { module: "tscert/array-prototype", name: "ArrayProto", span: [0, 0] };

/** A primitive whose members are read through its wrapper's prototype. */
export type PrimitiveKind = "string" | "number" | "bigint" | "boolean";
export const primitiveKinds: readonly PrimitiveKind[] = ["string", "number", "bigint", "boolean"];
const wrapperName: Record<PrimitiveKind, string> =
  { string: "String", number: "Number", bigint: "BigInt", boolean: "Boolean" };

/** The synthetic declaration of a primitive's prototype contract, and the
 * module value holding the built-in prototype at it, a name no source
 * identifier spells. */
const primitiveProtoIdentity = (kind: PrimitiveKind): DeclarationIdentity =>
  ({ module: `tscert/${kind}-prototype`, name: `${wrapperName[kind]}Proto`, span: [0, 0] });
export const primitivePrototypeName = (kind: PrimitiveKind): string =>
  `[[${wrapperName[kind]}.prototype]]`;

/** One prototype's contract: its declaration, its own binders (the array's
 * element `T`), and the receiver a member declared on an interface takes. */
type Prototype = {
  identity: DeclarationIdentity;
  binders: string[];
  receiver: (from: string) => TypeTerm;
  entries: readonly OverlayEntry[];
  /** The effect a member's signatures state where its entry states none:
   * the empty footprint where every listed member, at each signature the
   * overlay reads, runs no client code and writes no location the call did
   * not allocate. */
  effect: Effect;
};

/** `ArrayProto` as a declaration: a record of readonly members, each a scheme
 * over the array's element binder `T` and the member's own binders, whose one
 * signature takes the array as its receiver. `at` locates a refusal. */
export function arrayPrototype(checker: Checker, at: Node, library: OverlayLibrary,
    entries: readonly OverlayEntry[] = overlay): TypeDefinition[] {
  const element: TypeTerm = { k: "binder", name: "T", span: [0, 0] };
  const result = prototype(checker, at, library, { identity: arrayProtoIdentity, binders: ["T"], entries,
    effect: ordinaryEffect,
    receiver: from => ({ k: "array", presence: "readable", readonly: from === "ReadonlyArray", element, span: [0, 0] }) });
  if (!entries.some(e => ["join", "toString", "sort"].includes(e.name))) return [result];
  const hook = library.wellKnownSymbol("toPrimitive");
  if (result.expression?.k !== "object") throw Error("a prototype contract must be an object");
  // Standard Array.prototype has no conversion hook. The optional undefined
  // view states this, and the existing array own-key invariant prevents an
  // array from shadowing it, toString or join. External arrays obey it too.
  if (hook !== null) result.expression.fields.push({ name: { symbol: hook }, optional: true,
    readonly: true, type: atomOf("undefined"), span: [0, 0] });
  const conversion: TypeDefinition = { declaration: stringConvertibleIdentity, parameters: [], bases: [],
    expression: hook === null ? primitiveElements : { k: "union", span: [0, 0], parts:
      [primitiveElements, arrayOf(stringConvertible, true)] } };
  return [result, conversion];
}

/** A primitive's prototype contract, `StringProto` for `String.prototype`: a
 * record of readonly members, each of whose signatures takes the primitive
 * as its receiver. */
/** The non-empty string literals written in the separator of a `split`
 * call of `source` that passes no limit. Which literals are collected bounds
 * only which calls the non-empty form serves: the form holds at any union of
 * non-empty separators. */
export function splitSeparators(source: Node): string[] {
  const found = new Set<string>();
  const literals = (n: Node): void => {
    if ((ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)) && n.text !== "") found.add(n.text);
    n.forEachChild(literals);
  };
  const visit = (n: Node): void => {
    if (ts.isCallExpression(n) && n.arguments.length === 1 && ts.isPropertyAccessExpression(n.expression) &&
        n.expression.name.text === "split") {
      const [separator] = n.arguments;
      if (separator) literals(separator);
    }
    n.forEachChild(visit);
  };
  visit(source);
  return [...found].sort();
}

/** `split` at a union of non-empty string separators and no limit returns at
 * least one element (SOURCE-CONTRACTS.md, "a non-empty `split`"): ECMA-262's
 * `split` returns `[S]` where the separator does not occur, and `[]` only for
 * a limit whose `ToUint32` is 0 or an empty receiver at an empty separator. */
function nonEmptySplit(separators: readonly string[]): StatedSignature[] {
  if (!separators.length) return [];
  const parts: TypeTerm[] = [];
  for (const text of separators) parts.push({ k: "literal", name: "string", text, span: at });
  return [{
    params: [{ k: "union", span: at, parts }],
    result: { k: "tuple", presence: "dense", readonly: false, optional: [], span: at,
      required: [atomOf("string")], rest: atomOf("string") } }];
}

export function primitivePrototype(checker: Checker, at: Node, library: OverlayLibrary,
    kind: PrimitiveKind, separators: readonly string[] = [],
    entries: readonly OverlayEntry[] = primitiveOverlay[kind]): TypeDefinition {
  // A string's own keys are its `length` and its indices: never the prototype's.
  for (const e of entries) {
    if (kind === "string" && (e.name === "length" || /^\d/.test(e.name)))
      throw Error(`a string owns '${e.name}'; String.prototype's does not answer for it`);
  }
  const updated: OverlayEntry[] = [];
  for (const e of entries) {
    const existing = e.stated;
    if (kind === "string" && e.name === "split" && existing !== undefined) {
      const stated: StatedSignature[] = [...nonEmptySplit(separators), ...existing];
      const next: OverlayEntry = { ...e, stated };
      updated.push(next);
    } else {
      updated.push(e);
    }
  }
  return prototype(checker, at, library, { identity: primitiveProtoIdentity(kind), binders: [], entries: updated,
    effect: emptyEffect, receiver: () => ({ k: "atom", name: kind, span: [0, 0] }) });
}

/** `FunctionProto`, the contract of `Function.prototype` a function's
 * `toString` is read from: `toString` alone, at the receiver `Function`.
 * ECMA-262's `Function.prototype.toString` (20.2.3.5) returns a string for a
 * callable receiver (its source text, or a `NativeFunction` string), reads no
 * property and calls no code, and throws a `TypeError` on any other receiver,
 * an outcome: the empty footprint. A function's lookup of `toString` reaches
 * it where the function owns no `toString` and no object of its chain before
 * `Function.prototype` holds one: the program's functions own none
 * (SOURCE-CONTRACTS.md, "Function.prototype.toString"), and external code's
 * are assumed to (DESIGN.md, "Trust surface"). */
const functionOverlay: readonly OverlayEntry[] =
  [{ name: "toString", from: "Function", trust: withinB("ECMA-262 sec-function.prototype.tostring", "top"), signature: "toString(): string;" }];
const functionProtoIdentity: DeclarationIdentity =
  { module: "tscert/function-prototype", name: "FunctionProto", span: [0, 0] };
export const functionPrototypeName = "[[Function.prototype]]";

export function functionPrototype(checker: Checker, at: Node, library: OverlayLibrary,
    entries: readonly OverlayEntry[] = functionOverlay): TypeDefinition {
  return prototype(checker, at, library, { identity: functionProtoIdentity, binders: [], entries,
    effect: emptyEffect, receiver: () => ({ k: "callable", span: [0, 0] }) });
}

/** The interface declarations `name` resolves to. */
function interfacesOf(checker: Checker, name: Node): ts.InterfaceDeclaration[] {
  return (checker.getSymbolAtLocation(name)?.declarations ?? []).map(d => d.resolve())
    .filter((n): n is ts.InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
}

/** The refusal of a merge `mergeRefusal` reports into the interface `name`. */
export const mergeMessage = (name: string, refusal: string): string =>
  `${name} is not the standard library's alone: a declaration merges ${refusal} into it, ` +
  `which the standard library's ${name} does not declare at that contract`;

/** The overlay entries reviewing the members of the standard library
 * interface `name`, from every prototype's overlay. An `Array` is read at
 * `ArrayProto`, whose members `ReadonlyArray` declares too. */
function reviewedEntries(name: string): OverlayEntry[] {
  const from = name === "Array" ? ["Array", "ReadonlyArray"] : [name];
  return [overlay, ...Object.values(primitiveOverlay), ...interfaceOverlay.values()]
    .flatMap(entries => entries.filter(entry => from.includes(entry.from)));
}

/** A merge into an interface: what it merges that the reviewed contract
 * does not state (`refusal`, `null` where nothing), and the members it
 * states that the reviewed contract does (`admitted`).
 *
 * Every value of the interface is read at TScert's reviewed interpretation
 * of the host's prototype, the overlay. A merged declaration (a global
 * augmentation, or a base it adds) states a member of every value of the
 * type, and a merge installs nothing at run time; so each member it gives the
 * interface must be one the overlay reviews at the same contract, which the
 * reviewed translation, its corrections and effects included, then
 * represents; any other would be erased. Node's `at` polyfill
 * (`RelativeIndexable<T>`) states the reviewed `at`; a `toJSON` stating that
 * every array holds a hook is no member the overlay reviews. Contracts are
 * compared as the TypeTerm reader reads them, the merged declaration and the
 * overlay's reviewed signature alike: the interfaces' binders by position, a
 * base at the arguments each heritage path gives it, a member's own binders
 * by position with their bounds, its optionality, and each declaration of an
 * overloaded member on its own; a parameter's name is no part of it. A form
 * the reader does not read here (a named type, a computed key, a call,
 * construct or index signature, a base outside the merge) is refused. */
export function mergeRefusal(checker: Checker, libraryFile: (file: ts.SourceFile) => boolean,
    parts: readonly ts.InterfaceDeclaration[], reviewed: ReviewedReader):
    { refusal: string | null; admitted: ReadonlySet<string> } {
  const isLibrary = (node: Node): boolean => libraryFile(node.getSourceFile());
  const none = { refusal: null, admitted: new Set<string>() };
  if (parts.every(isLibrary)) return none;
  type Member = ts.MethodSignatureDeclaration | ts.PropertySignatureDeclaration;
  type Binders = Map<string, TypeTerm>;
  const positional = (part: ts.InterfaceDeclaration): Binders => new Map((part.typeParameters ?? [])
    .map((p, i): [string, TypeTerm] => [p.name.text, { k: "binder", name: `$${i}`, span: [0, 0] }]));
  class Unread extends Error {}
  const scopeOf = (node: Node, binders: Binders, own: readonly string[] = []): TermScope => ({
    source: node.getSourceFile(),
    annotation: false,
    fail: (_node, message) => { throw new Unread(message); },
    named: (reference, span) => {
      if (ts.isIdentifier(reference.typeName) && !reference.typeArguments?.length) {
        const index = own.indexOf(reference.typeName.text);
        if (index >= 0) return { k: "binder", name: `#${index}`, span };
        const bound = binders.get(reference.typeName.text);
        if (bound) return bound;
      }
      throw new Unread("a named type");
    },
  });
  type ContractShape = (
    { k: "method"; optional: boolean; bounds: (string | null)[]; forms: string[] } |
    { k: "property"; optional: boolean; readonly: boolean; type: string }
  ) & JsonObject;
  // Type terms are compared by their semantic fields; the outer contract
  // records contain only fresh plain data and the terms' text.
  const contract = (member: Member, binders: Binders): string | null => {
    try {
      const own = ts.isMethodSignatureDeclaration(member) ? member.typeParameters ?? [] : [];
      if (own.some(p => p.defaultType)) return null;
      const scope = scopeOf(member, binders, own.map(p => p.name.text));
      let shape: ContractShape;
      if (ts.isMethodSignatureDeclaration(member)) {
        const bounds: (string | null)[] = [];
        for (const p of own) bounds.push(p.constraint ? termText(typeTerm(scope, p.constraint)) : null);
        shape = { k: "method", optional: member.postfixToken?.kind === ts.SyntaxKind.QuestionToken,
          bounds, forms: signatures(scope, member.parameters, member.type, member, [0, 0]).map(termText) };
      } else {
        shape = { k: "property", optional: member.postfixToken?.kind === ts.SyntaxKind.QuestionToken,
          readonly: !!member.modifiers?.some(m => m.kind === ts.SyntaxKind.ReadonlyKeyword),
          type: termText(typeTerm(scope, member.type, member)) };
      }
      return JSON.stringify(shape);
    } catch (error) {
      if (error instanceof Unread) return null;
      throw error;
    }
  };
  const nameOf = (member: Member): string | null => ts.isIdentifier(member.name) ? member.name.text : null;
  const merged: { member: Member; binders: Binders }[] = [];
  // Each declaration once at each substitution: a base two heritage paths
  // reach at different arguments is read at both. TypeScript refuses a
  // circular base, and the bound keeps the walk finite regardless.
  const seen = new Map<ts.InterfaceDeclaration, Set<string>>();
  let visits = 0;
  const visit = (part: ts.InterfaceDeclaration, binders: Binders): string | null => {
    const at = JSON.stringify([...binders.entries()].map(([name, type]) => [name, termText(type)]));
    const known = seen.get(part) ?? new Set<string>();
    if (known.has(at)) return null;
    known.add(at);
    seen.set(part, known);
    if (++visits > 256) return "a chain of bases the reader does not bound";
    for (const member of part.members) {
      if (!ts.isMethodSignatureDeclaration(member) && !ts.isPropertySignatureDeclaration(member))
        return "a call, construct or index signature";
      if (nameOf(member) === null) return "a member at a computed key";
      merged.push({ member, binders });
    }
    for (const clause of part.heritageClauses ?? [])
      for (const base of clause.types) {
        const bases = interfacesOf(checker, base.expression);
        if (!ts.isIdentifier(base.expression) || !bases.length || bases.some(isLibrary))
          return "a base outside the merge";
        const args: TypeTerm[] = [];
        try {
          const scope = scopeOf(part, binders);
          for (const t of base.typeArguments ?? []) args.push(typeTerm(scope, t));
        } catch (error) {
          if (error instanceof Unread) return "a base at arguments the reader does not read";
          throw error;
        }
        for (const declaration of bases) {
          const substitution = new Map<string, TypeTerm>();
          for (const [index, parameter] of (declaration.typeParameters ?? []).entries()) {
            const argument = args[index];
            if (!argument) return "a base at arguments the reader does not read";
            substitution.set(parameter.name.text, argument);
          }
          if (substitution.size !== args.length) return "a base at arguments the reader does not read";
          const refused = visit(declaration, substitution);
          if (refused) return refused;
        }
      }
    return null;
  };
  for (const part of parts) {
    if (isLibrary(part)) continue;
    const refused = visit(part, positional(part));
    if (refused) return { refusal: refused, admitted: new Set() };
  }
  if (!merged.length) return none;
  // The overlay's reviewed signatures, read as one interface over the
  // library declaration's binders.
  const entries = reviewedEntries(parts[0]?.name.text ?? "");
  let library: ts.InterfaceDeclaration | undefined;
  for (const part of parts) if (isLibrary(part)) { library = part; break; }
  const binderList = (library?.typeParameters ?? []).map(p => p.name.text).join(", ");
  const contracts: string[] = [];
  if (entries.length && library) {
    reviewed(`${binderList ? `<${binderList}>` : ""} {\n${entries.map(e => e.signature).join("\n")}\n}`, declaration => {
      for (const m of declaration.members) {
        if (!ts.isMethodSignatureDeclaration(m) && !ts.isPropertySignatureDeclaration(m)) continue;
        const name = nameOf(m);
        const stated = contract(m, positional(declaration));
        if (name !== null && stated !== null) contracts.push(`${name} ${stated}`);
      }
    });
  }
  const admitted = new Set<string>();
  for (const { member, binders } of merged) {
    const name = nameOf(member);
    const stated = contract(member, binders);
    if (name === null || stated === null || !contracts.includes(`${name} ${stated}`))
      return { refusal: `'${name}'`, admitted: new Set() };
    admitted.add(name);
  }
  return { refusal: null, admitted };
}

function prototype(checker: Checker, at: Node, library: OverlayLibrary, proto: Prototype): TypeDefinition {
  const declared = (name: string) => {
    const symbol = checker.resolveName(name, SymbolFlags.Interface, at, false);
    const parts = (symbol?.declarations ?? []).map(d => d.resolve())
      .filter((n): n is ts.InterfaceDeclaration => !!n && ts.isInterfaceDeclaration(n));
    if (!parts.length) throw Error(`the standard library declares no ${name}`);
    return parts;
  };
  // The interfaces the contract reads, each with the standard library's
  // bases its declarations name, are validated once (`mergeRefusal`).
  const validated = new Set<ts.InterfaceDeclaration>();
  // The members a merge states at the reviewed contract, by interface.
  const admitted = new Map<string, ReadonlySet<string>>();
  const standard = (parts: readonly ts.InterfaceDeclaration[]): void => {
    const [first] = parts;
    if (!first || validated.has(first)) return;
    validated.add(first);
    const merge = mergeRefusal(checker, library.libraryFile, parts, library.reviewed);
    if (merge.refusal) throw Error(mergeMessage(first.name.text, merge.refusal));
    admitted.set(first.name.text, merge.admitted);
    // A merged part's bases are the merge's, which `mergeRefusal` reads.
    for (const part of parts.filter(p => library.libraryFile(p.getSourceFile())))
      for (const clause of part.heritageClauses ?? [])
        for (const base of clause.types) standard(interfacesOf(checker, base.expression));
  };
  const libraries = new Map<string, ts.InterfaceDeclaration[]>();
  const libraryOf = (name: string) => {
    const known = libraries.get(name);
    if (known) return known;
    const parts = declared(name);
    standard(parts);
    libraries.set(name, parts);
    return parts;
  };
  const interfaceOf = (name: "Iterator" | "IterableIterator") => {
    const parts = declared(name);
    standard(parts);
    const [first] = parts;
    if (!first) throw Error(`the standard library declares no ${name}`);
    return first;
  };

  // Each entry's trust fields are checked as the overlay is loaded, at the
  // effects its signatures state (`checkTrust`).
  for (const entry of proto.entries)
    checkTrust(`${entry.from}.prototype.${entry.name}`, entry.trust,
      entry.stated?.length ? entry.stated.map(s => s.effect ?? entry.effect) : [entry.effect]);
  const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
  for (const entry of proto.entries) {
    // The reviewed declaration is the library's: a merged one is validated
    // by its contract (`mergeRefusal`), never selected by its spelling.
    const named: { member: ts.MethodSignatureDeclaration; source: ts.SourceFile }[] = [];
    for (const part of libraryOf(entry.from)) {
      if (!library.libraryFile(part.getSourceFile())) continue;
      for (const m of part.members) {
        if (!ts.isMethodSignatureDeclaration(m)) continue;
        const mName = ts.isIdentifier(m.name) ? m.name.text : m.name.getText(part.getSourceFile());
        if (mName === entry.name) named.push({ member: m, source: part.getSourceFile() });
      }
    }
    if (!named.length) {
      // A member the project's standard library does not declare, as `at`
      // before ES2022, is part of the prototype where a merge states it at
      // the reviewed contract: read from the reviewed signature.
      if (!admitted.get(entry.from)?.has(entry.name)) continue;
      library.reviewed(` {\n${entry.signature}\n}`, declaration => {
        const [member] = declaration.members;
        if (!member || !ts.isMethodSignatureDeclaration(member) || !ts.isIdentifier(member.name))
          throw Error(`${entry.from}.${entry.name}: its reviewed signature is no method`);
        fields.push(...field(entry, member, member.getSourceFile()));
      });
      continue;
    }
    const found = named.filter(({ member, source }) =>
      member.getText(source).trim() === entry.signature);
    const [only, ...more] = found;
    if (!only || more.length)
      throw Error(`${entry.from}.${entry.name} is not declared as reviewed: ${entry.signature}`);
    fields.push(...field(entry, only.member, only.source));
  }
  return { declaration: proto.identity, parameters: [], bases: [],
    expression: { k: "object", fields, stringIndex: null, calls: [], span: [0, 0] } };

  /** The prototype's field of `entry`, read from its declaration `member`. */
  function field(entry: OverlayEntry, member: ts.MethodSignatureDeclaration, source: ts.SourceFile):
      Extract<TypeTerm, { k: "object" }>["fields"] {
    // The library's own result interface (`ArrayIterator<T>`), read as
    // `Iterator<T>`, is validated with its chain as the contract's.
    if (entry.resultAs && library.libraryFile(source) && member.type && ts.isTypeReferenceNode(member.type))
      standard(interfacesOf(checker, member.type.typeName));
    const span: [number, number] = [0, 0];
    const own = entry.binders ?? (member.typeParameters ?? []).map(p => p.name.text)
      .filter(name => !entry.unbound?.includes(name));
    // The member's own binders lead, as its declaration lists them, so an
    // explicit type argument list instantiates them in order; the
    // prototype's binders follow, fixed by the receiver.
    const binders = [...own, ...proto.binders];
    const scope: TermScope = {
      source,
      annotation: false,
      fail: (_node, message) => { throw Error(`${message} in ${entry.from}.${entry.name}`); },
      named: (node, pos) => {
        if (ts.isIdentifier(node.typeName) && binders.includes(node.typeName.text) &&
            !node.typeArguments?.length)
          return { k: "binder", name: node.typeName.text, span: pos };
        throw Error(`${entry.from}.${entry.name} names a type the overlay does not read`);
      },
    };
    const receiver = proto.receiver(entry.from);
    const nameOf = (p: ts.ParameterDeclaration) => ts.isIdentifier(p.name) ? p.name.text : "";
    const parameters = member.parameters.filter(p => !entry.drop?.includes(nameOf(p)));
    // The weaker result: the interface at the declared result's one argument
    // (`[number, T]` of `entries(): ArrayIterator<[number, T]>`).
    const resultArgument = (): TypeTerm => {
      const declared = member.type;
      const [argument, ...others] = declared && ts.isTypeReferenceNode(declared) ? declared.typeArguments ?? [] : [];
      if (!argument || others.length) throw Error(`${entry.from}.${entry.name} has no element type to state`);
      return typeTerm(scope, argument, member);
    };
    // A prototype's iterator is no collection's: its result is a library interface.
    if (entry.resultAs === "NativeIterator") throw Error(`${entry.from}.${entry.name}: a prototype states no collection iterator`);
    const stated = entry.result ?? (entry.resultAs
      ? library.reference(interfaceOf(entry.resultAs), [resultArgument()], span)
      : entry.resultIsReceiver ? receiver : undefined);
    const forms = entry.stated
      ? entry.stated.map(f => ({ k: "function", effect: f.effect ?? entry.effect ?? proto.effect, receiver: f.receiver ?? null,
          params: f.params, rest: f.rest ?? null, result: f.result,
          span } satisfies Extract<TypeTerm, { k: "function" }>))
      : signatures(scope, parameters, entry.resultAs ? undefined : member.type, member, span, false, stated)
          .map(f => ({ ...f, effect: entry.effect ?? proto.effect }));
    const [first] = forms;
    if (!first)
      throw Error(`${entry.from}.${entry.name} requires a nonempty supported signature family`);
    // Several forms of a member without binders are their intersection
    // (`split`'s non-empty form beside its general one).
    const type: TypeTerm = binders.length
      ? { k: "scheme", binders: binders.map(name => ({ name, bound: entry.bounds?.get(name) ?? null, resolution: null, default: null, span })),
          signatures: forms.map(f => ({ ...f, receiver: f.receiver ?? receiver })), span }
      : oneTerm(forms.map(f => ({ ...f, receiver: f.receiver ?? receiver })), span);
    const key = ts.isComputedPropertyName(member.name) &&
        (ts.isPropertyAccessExpression(member.name.expression) || ts.isIdentifier(member.name.expression))
      ? { symbol: library.symbol(member.name.expression) } : entry.name;
    return [{ name: key, optional: false, readonly: true, type, span }];
  }
}
