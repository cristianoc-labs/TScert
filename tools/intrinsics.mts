/** `async`, `await`, `for...of`, argument spreads, array pattern slices and
 * `for...in` as trusted steps (SOURCE-CONTRACTS.md, "Async functions and
 * await"; SOURCE-ELABORATION.md, "Loops and spreads over iterables",
 * "Patterns" and "Statement forms"). Each is a
 * call of an intrinsic, a value no source name can denote: the parser writes
 * the async ones, and Lean compiles a `for...of` to its calls. The declaration
 * reader lists the intrinsics among the client's values at these signatures,
 * some over the standard library's `Promise`. Nothing checks them: like an
 * imported value's declared type, each is an assumption a result is relative
 * to.
 *
 * - `await e` is `%Await%(e)`: awaiting an awaitable value yields its
 *   observation (`X.Observed`): a stably non-thenable value itself, a native
 *   promise's fulfillment value, a value of its type argument, whatever that
 *   is. Other jobs may run in between, as they may during any call.
 * - `return e` in an async function is `return %AsyncReturn%(e)`: the promise
 *   the call returned settles to the fresh resolution of `e`
 *   (`X.Result`): `e` itself where it stays non-thenable, and what `e`
 *   settles to, resolved again, where it is a native promise. The lifetime
 *   `then` contract and the ordinary array invariant establish stability
 *   alongside primitives.
 * - Completing an async function is `return %AsyncComplete%()`: its promise
 *   settles to `undefined`, which `Promise<void>` admits.
 * - `for (const x of xs)` steps the iteration intrinsic the iterable's type
 *   picks (`iterationIntrinsic`): `%Iterate%(xs)` over an array, the array's
 *   iterator, which yields `{ value }` for each element in turn, reading the
 *   array's current length at each step, and then `null`. The others step
 *   the host's iterator of a string, a `Set`, a `Map` or a host collection
 *   iterator likewise. None of these iterators has a `return`, so a loop left
 *   early calls nothing.
 * - An argument spread `...x` of one of those others is `...%Spread:K%(x)`,
 *   the fresh array of what its iterator yields (`spreadName`).
 * - An array pattern's rest that is a slice, after `k` elements, is
 *   `%RestFrom:k%(xs)` (`restFromIntrinsic`).
 * - `for (const k in o)` is `for (const k of %ForIn%(o))`: the keys the loop
 *   visits, each a string, of any value (none for null or undefined).
 * - `for (const k in P) { const x = P[k]!; … }`, where the body reads the
 *   entry at the key before anything can change it and `P` still denotes the
 *   enumerated object there (`forInEntryReads` in the parser), steps
 *   `%Iterate:ForIn%(P)` instead, and the read is the step's value: over a
 *   dictionary, which
 *   holds no prototype, the keys the loop visits are its own, and each step
 *   yields a fresh `[key, value]` array, the value the one the dictionary
 *   holds under the key at the step. A plain object's prototype,
 *   `Object.prototype`, holds no enumerable key.
 * - `k in o` whose key TypeScript types as other than string literals is
 *   `%HasProperty%(k, o)`: whether `o`, an object, has the property the key
 *   converts to, its own or an inherited one, as the host answers it. The
 *   conversion of a string, a number or a symbol runs no code, and neither
 *   does the lookup on the objects a program holds (no proxy, DESIGN.md
 *   "Trust surface"); the answer is a Boolean, which narrows nothing.
 * - `b[k]` of a view of bytes at a key TypeScript types as `number` is
 *   `%ByteAt%(b, k)`, `b[k] = v` is `%ByteSet%(b, k, v)`, `b.length` is
 *   `%ByteLength%(b)`, and `b.subarray(begin, end)` is
 *   `%ByteSubarray%(b, begin, end)` (`library-types.mts`): the host's element
 *   read, element write, `length` getter and bounded `subarray` view.
 * - `o.k` and `o.k = v` of a 2D context at a key its host getter or setter
 *   reads or writes are `%CanvasGet:k%(o)` and `%CanvasSet:k%(o, v)`
 *   (`library-types.mts`), and `typeof X` of a DOM global some hosts do not
 *   define is `%TypeOf:X%()` (`library-globals.mts`).
 * - `xs[k]` of an array or a tuple at a key TypeScript types as `number` (no
 *   literal) is `%ElementAt%(xs, k)`: the property the number names, an
 *   element where it is an index below the length, an own property of
 *   another numeric key, which `Array<T>`'s declared `[n: number]: T` says
 *   holds a `T`, else `undefined`, since the built-in `Array.prototype` and
 *   `Object.prototype` own no numeric key. The read runs no code (no
 *   accessor or proxy, DESIGN.md "Trust surface").
 * - `o.k` where TypeScript types `o` as `object` narrowed by `"k" in o`
 *   tests (`object & Record<"k", unknown>`, also expressible by annotation),
 *   or a read a test `"k" in o` makes syntactically eligible where an arm
 *   of `o`'s type at the test states no `k`, at a key in
 *   `auditedOpenReadKeys` or, on a receiver each arm of which states the key
 *   or is of the host package, `receiverOpenReadKeys`, is `%Read:k%(o)` (`openReadIntrinsic`):
 *   the value the lookup of `k` on `o` finds, at `unknown`. It preserves the
 *   modeled heap by the cross-family key audit and open-read restriction
 *   (SOURCE-CONTRACTS.md, "Open reads"): along every receiver's chain the
 *   key finds absence, a data property or an audited transparent host getter.
 *
 * The reviewed overlay of library globals (`library-globals.mts`) reads some
 * members as these: `Promise.resolve(v)` is `%PromiseResolve%(v)`, which
 * retains a native promise through its constructor identity path or freshly
 * resolves a stably non-thenable value: a promise of `v`'s observation, what
 * awaiting `v` yields. `Promise.resolve()` is
 * `%AsyncComplete%()`, and
 * `Promise.all(ps)` is `%PromiseAll%(ps)`: a promise of the array of what
 * the promises settle to, in order, settling once each has. The array is
 * fresh and owns no `then`, so it is not adopted. `Promise.reject(r)` is
 * `%PromiseReject%(r)`, a promise rejected with `r`, whose await throws, and
 * `new Promise(executor)` is `%NewPromise%(executor)`: the executor is
 * called at once with the promise's resolving functions, and resolving
 * settles the promise to a primitive. `Symbol.for(k)` is `%SymbolFor%(k)`,
 * the registry's symbol for the string `k`, and `Symbol.keyFor(s)` is
 * `%SymbolKeyFor%(s)`, the string the registry holds `s` under, or
 * `undefined`: neither reads its receiver, and a string or a symbol argument
 * converts without running code. */
import { join } from "node:path";
import type { CallEffect, GuardTag, IndexFact, LinearTerm, SourceTypeParameter, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import { resolutionSlots, resolvableSlots } from "./type-term.mts";
import { emptyFootprint, emptyEffect, footprintEffect, frameEffect, ordinaryEffect, viewBufferWriteFrame } from "./type-graph.mts";
import { buffer, viewKinds, views, canvasContext, canvasGetters, canvasSetters, domSetters, dateTimeFormat, privateArrayBuffer, privateDataView, segmentData, segmenter, segments } from "./library-types.mts";
import { moduleLocation } from "./url-strings.mts";
import { checkTrust, signatureEffects, throwBound, withinB, type BuiltinTrust } from "./builtin-trust.mts";

export const intrinsicModule = "tscert/intrinsics";
export const awaitName = "%Await%";
export const asyncReturnName = "%AsyncReturn%";
export const promiseResolveName = "%PromiseResolve%";
/** The file declaring `Resolvable`, the bound that makes a type parameter
 * resolution-qualified, recognized by this declaration's identity. Every
 * project a program writing it is checked in lists the file. */
export const resolvableDeclaration: string = join(moduleLocation(import.meta.dirname), "resolvable.d.ts");
/** The intrinsics typed through a resolution descriptor, which need the
 * stable family `%Stable%` and the native `Promise`. */
export const resolutionIntrinsics: readonly string[] = ["%Await%", "%AsyncReturn%", "%PromiseResolve%"];
export const asyncCompleteName = "%AsyncComplete%";
export const iterateName = "%Iterate%";
const iteratePrefix = "%Iterate:";
const spreadPrefix = "%Spread:";
export const iterateStringName = "%Iterate:string%";
export const iterateSetName = "%Iterate:Set%";
export const iterateMapName = "%Iterate:Map%";
export const iterateIteratorName = "%Iterate:Iterator%";
export const iterateRegExpStringName = "%Iterate:RegExpString%";
export const iterateSegmentsName = "%Iterate:Segments%";
export const forInName = "%ForIn%";
export const iterateForInName = "%Iterate:ForIn%";
export const hasPropertyName = "%HasProperty%";
export const elementAtName = "%ElementAt%";
export const byteAtName = "%ByteAt%";
export const byteLengthName = "%ByteLength%";
export const byteSetName = "%ByteSet%";
export const byteSubarrayName = "%ByteSubarray%";
export const byteFillName = "%ByteFill%";
export const byteCopyWithinName = "%ByteCopyWithin%";
export const byteCopyName = "%ByteCopy%";
export const typeOfDocumentName = "%TypeOf:document%";
export const typeOfNavigatorName = "%TypeOf:navigator%";
export const typeOfOffscreenCanvasName = "%TypeOf:OffscreenCanvas%";
export const promiseAllName = "%PromiseAll%";
export const promiseRejectName = "%PromiseReject%";
export const newPromiseName = "%NewPromise%";
export const newDateTimeFormatName = "%NewDateTimeFormat%";
export const newSegmenterName = "%NewSegmenter%";
export const newPrivateBufferName = "%NewPrivateBuffer%";
export const newPrivateDataViewName = "%NewPrivateDataView%";
export const symbolForName = "%SymbolFor%";
export const symbolKeyForName = "%SymbolKeyFor%";
/** `e instanceof C` of a class `C` a block declares: whether the prototype
 * object this evaluation of the declaration allocated is on `e`'s prototype
 * chain, a Boolean that states nothing of `e` (SOURCE-ELABORATION.md, "A
 * class declared in a block"). */
export const ordinaryHasInstanceName = "%OrdinaryHasInstance%";
/** `e instanceof Error`: whether `Error.prototype` is on `e`'s prototype
 * chain, a Boolean that states nothing of `e`. */
export const instanceOfErrorName = "%InstanceOf:Error%";
/** `e instanceof Map` and `e instanceof Set`: whether the realm's
 * `Map.prototype` or `Set.prototype` is on `e`'s prototype chain, a Boolean
 * that, `true`, promises `e` the host collection's reading view, by the host
 * assumption that a value passing the test is a host collection
 * (`instanceOfCollection`). */
export const instanceOfMapName = "%InstanceOf:Map%";
export const instanceOfSetName = "%InstanceOf:Set%";
/** `Reflect.ownKeys(o)` of a value that is no host object: its
 * [[OwnPropertyKeys]], which runs no code on an ordinary object and on
 * ECMAScript's exotic objects but a proxy (none is held), as a fresh dense
 * array of strings and symbols; a primitive is a TypeError (SOURCE-CONTRACTS.md, "`Object` and `Reflect`"). */
export const ownKeysName = "%OwnKeys%";
/** `Object.getPrototypeOf(o) === Object.prototype` of a value that is no host
 * object: whether its [[GetPrototypeOf]] (after ToObject: a TypeError of
 * `null` or `undefined`), which runs no code on such a value, answers the realm's
 * `Object.prototype`, a Boolean that hands the program no prototype and
 * states nothing of `o`; `!==` is its negation. */
export const prototypeIsObjectName = "%PrototypeIs:Object%";
/** `Object.getOwnPropertyDescriptor(o, k)?.value` bound to a `const` read
 * only through `typeof … === "string"`: the string `o` holds at its own
 * key `k` as a data property, `undefined` where `o` owns no data property
 * there or holds another value (SOURCE-CONTRACTS.md, "`Object` and
 * `Reflect`"). ToObject of `o` (a TypeError of `null` or `undefined`), the
 * key's conversion, which runs no code of a string, number or symbol, and
 * [[GetOwnProperty]], which calls no getter and runs no code (no object is
 * a proxy): no value of `o`'s fields reaches the program but a string. */
export const ownStringName = "%OwnString%";
/** A failing `assert(v, m)` of `node:assert/strict`, lowered as `if (!v)
 * throw %AssertionFailure%(m)`: the fresh `AssertionError`. */
export const assertionFailureName = "%AssertionFailure%";
/** A checked access of an early binding that finds it uninitialized
 * (SOURCE-ELABORATION.md, "Lexical bindings before initialization"): allocates a
 * `ReferenceError` by the realm's intrinsic constructor, whatever a source
 * binding of that name holds, and throws it. */
export const throwUninitializedName = "%ThrowUninitialized%";
/** `import.meta.url`, `.dirname` and `.filename` read, and
 * `import.meta.resolve(s)` called (SOURCE-CONTRACTS.md, "Module
 * metadata"): each a value at `unknown`, stating no effect. */
export const importMetaUrlName = "%ImportMeta:url%";
export const importMetaDirnameName = "%ImportMeta:dirname%";
export const importMetaFilenameName = "%ImportMeta:filename%";
export const importMetaResolveName = "%ImportMeta:resolve%";
/** `new URL(input, base).href` and `pathToFileURL(path).href`, the `href`
 * read directly on the URL the call makes (SOURCE-CONTRACTS.md, "Node's
 * `URL`"): the URL's serialization, a string. The URL reaches no other
 * code, so its `href` getter is `URL.prototype`'s and serializes the parsed
 * record. The construction's effect is the entry's: empty on normal return
 * for `new URL`, none stated for `pathToFileURL`. */
/** `new Array<T>(n).fill(v)`, the construct written directly as the
 * receiver of a `fill` of one argument (SOURCE-CONTRACTS.md, "`new Array`
 * filled at once"): `%ArrayFilled%(%ArrayLength%(n), v)`. `%ArrayLength%` is
 * ArrayCreate's check of the length, a RangeError where `n` is no array
 * length, and otherwise `n`; `%ArrayFilled%` allocates the array and defines
 * each of its indices as `v`, a fresh dense array no code reached before. */
export const arrayLengthName = "%ArrayLength%";
export const arrayFilledName = "%ArrayFilled%";
export const urlHrefName = "%URL:href%";
export const pathToFileHrefName = "%PathToFileURL:href%";

type Signature = Extract<TypeTerm, { k: "function" }>;
type AtomName = Extract<TypeTerm, { k: "atom" }>["name"];
const span: [number, number] = [0, 0];
const atom = (name: AtomName): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> => ({ k: "atom", name, span });
const binder: TypeTerm = { k: "binder", name: "T", span };
const either = (...parts: TypeTerm[]): TypeTerm => ({ k: "union", span, parts });
const literalOf = (text: string): TypeTerm => ({ k: "literal", name: "string", text, span });
const fn = (params: TypeTerm[], result: TypeTerm): Modifies<{ values: "any"; spines: "grow" }, Signature> =>
  ({ k: "function", effect: ordinaryEffect, receiver: null, params, rest: null, result, span });
/** The values no object is: a promise resolved with one settles to it. */
const primitives: AtomName[] = ["null", "undefined", "boolean", "number", "string", "bigint", "symbol"];
const primitive: TypeTerm = { k: "union", span, parts: primitives.map(atom) };
/** The types no thenable inhabits: primitives, arrays (whose prototype holds
 * no `then`, and to which no step adds one), and objects whose `then` reads
 * a primitive or nothing. Fresh resolution preserves its literal payload
 * type at these types; resolving a thenable adopts its result. */
export const nonThenable: TypeTerm = { k: "union", span, parts: [...primitives.map(atom),
  { k: "object", span, stringIndex: null, calls: [],
    fields: [{ name: "then", optional: true, readonly: true, type: primitive, span }] },
  { k: "array", presence: "readable", readonly: true, element: atom("unknown"), span }] };

/** `%Stable%`, the stable non-thenable family `N` resolution descriptors are
 * relative to: a stable input is its own observation and result
 * (SOURCE-CONTRACTS.md, "Implied bounds"). Listed as a type of the intrinsic
 * module wherever a descriptor is checked; Lean reads it by this identity. */
export const stableDefinition: TypeDefinition = {
  declaration: { module: "tscert/intrinsics", name: "%Stable%", span },
  parameters: [], bases: [], expression: nonThenable };

/** `() => { readonly value: E } | null`: an iterator step, `null` at the end. */
/** A step of an iterator, called with the iterator as its receiver. */
const stepOf = (element: TypeTerm): Signature => ({ ...fn([], { k: "union", span, parts: [
  { k: "object", span, stringIndex: null, calls: [],
    fields: [{ name: "value", optional: false, readonly: true, type: element, span }] },
  atom("null")] }), receiver: atom("unknown") });
const step: Signature = stepOf(binder);

/** An iteration intrinsic beyond arrays, which a `for...of` steps where
 * TypeScript types its iterable as a string, a `Set`, a `Map`, or a host
 * collection iterator (`SetIterator`, `MapIterator`, which a `Set`'s or a
 * `Map`'s overlay members return as the marked native collection iterator,
 * `nativeCollection`, the parameter of `%Iterate:Iterator%`): each yields `{ value }` for what the host's iterator yields,
 * in turn, and then `null`, and none has a `return`.
 *
 * - A string's iterator yields its code points, each a string of one or two
 *   code units (the model's strings hold no lone surrogate, and the result
 *   is claimed only at `string`).
 * - A `Set`'s yields its elements in insertion order, one added during the
 *   loop included; a `Map`'s a fresh `[key, value]` array per entry. Each
 *   takes the collection at its reading view (`NativeSetView<T>`,
 *   `NativeMapView<K, V>`, `array-prototype.mts`), which a `Set<T>` and a
 *   `Map<K, V>` meet, and which states the native collection iterator its
 *   `[Symbol.iterator]` returns.
 * - A collection iterator is its own iterator (`%IteratorPrototype%`'s
 *   `[Symbol.iterator]` returns it) and steps its collection.
 *
 * - A native regex's match iterator (`%Iterate:RegExpString%`), which
 *   `[Symbol.matchAll]` of a native regex returns, marked as such
 *   (`regexp.mts`): it steps a private clone of the regex with the standard
 *   `exec`, yielding each match. A structural iterator meets no marked type,
 *   so it is never stepped as this one.
 * - An `Intl.Segments`' iterator (`%Iterate:Segments%`), which its
 *   `[Symbol.iterator]`, `%IntlSegmentsPrototype%`'s, returns (ECMA-402,
 *   CreateSegmentIterator): it finds each next boundary of the string the
 *   `Segments` holds under the segmenter's granularity and yields a fresh
 *   `SegmentData` (`library-types.mts`); `%IntlSegmentIteratorPrototype%`
 *   and `%IteratorPrototype%` hold no `return`. The `Segments` type is a
 *   host object's, so no program object is stepped as one.
 *
 * A spread form, `%Spread:K%` for `%Iterate:K%` (`spreadName`), takes the
 * same parameter and gives the fresh array of what the step yields.
 *
 * Each runs no client code. Creating a step allocates it: the empty
 * footprint, with `freshObject` for the kinds whose `GetIterator` creates a
 * fresh iterator (`freshIteratorKinds`). A step of those kinds changes only
 * the iterator's own internal state (`receiverFields`); a step of any other
 * kind (and a spread, which steps to the end) writes only the iterator's own
 * position and, for a match iterator, its clone's `lastIndex`, each a number,
 * and allocates what it yields: `{value: any, spine: keep}`
 * (SOURCE-CONTRACTS.md, "Native footprints").
 * `view` gives a host collection's reading view at arguments,
 * `nativeMatches` the native match iterator of an element type.
 * Each is listed only for a file that iterates such a value. */
export function iterationIntrinsic(name: string, view: (kind: "Set" | "Map", args: TypeTerm[]) => TypeTerm,
    nativeMatches: (element: TypeTerm) => TypeTerm, nativeCollection: (element: TypeTerm) => TypeTerm):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const spread = name.startsWith(spreadPrefix);
  const kind = spread ? iteratePrefix + name.slice(spreadPrefix.length) : name;
  // One kind's quantifiers, parameter and element, its binders named with
  // `suffix`, so that the kinds of a union's iteration bind apart.
  const part = (kind: string, suffix: string): [SourceTypeParameter<TypeTerm>[], TypeTerm, TypeTerm] => {
    const quantified = (name: string): [SourceTypeParameter<TypeTerm>, TypeTerm] =>
      [{ name: name + suffix, bound: null, resolution: null }, { k: "binder", name: name + suffix, span }];
    const [tq, t] = quantified("T");
    const [kq, key] = quantified("K");
    const [vq, value] = quantified("V");
    return kind === iterateStringName ? [[], atom("string"), atom("string")]
      : kind === iterateName ? [[tq], { k: "array", presence: "readable", readonly: true, element: t, span }, t]
      : kind === iterateSetName ? [[tq], view("Set", [t]), t]
      : kind === iterateMapName ? [[kq, vq], view("Map", [key, value]),
        { k: "tuple", presence: "dense", readonly: false, required: [key, value], optional: [], rest: null, span }]
      : kind === iterateIteratorName ? [[tq], nativeCollection(t), t]
      : kind === iterateRegExpStringName ? [[tq], nativeMatches(t), t]
      : kind === iterateSegmentsName ? [[], segments, segmentData]
      : (() => { throw Error(`no iteration intrinsic ${name}`); })();
  };
  // A union's iteration (`unionIterationName`) takes any of its kinds'
  // iterables and steps it as that kind's intrinsic does.
  const kinds = spread ? [kind] : unionIterationKinds(kind) ?? [kind];
  // Each kind's part, its suffix its position among several.
  const parts: [SourceTypeParameter<TypeTerm>[], TypeTerm, TypeTerm][] = [];
  for (const k of kinds) parts.push(part(k, kinds.length > 1 ? String(parts.length) : ""));
  const typeParams = parts.flatMap(([q]) => q);
  const only = parts.length === 1 ? parts[0] : undefined;
  const param = only ? only[1] : either(...parts.map(([, p]) => p));
  const element = only ? only[2] : either(...parts.map(([, , e]) => e));
  // The step, or, for a spread, the fresh array of what the step yields until
  // it yields `null`, as `...` collects it.
  const changesValues = footprintEffect({ value: "any", spine: "keep" });
  const freshIterator = !spread && kinds.every(k => freshIteratorKinds.has(k));
  const fieldsStep = !spread && !freshIterator && kinds.every(k => freshIteratorKinds.has(k) || k === iterateIteratorName);
  const createEffect = freshIterator ? footprintEffect(emptyFootprint, { freshObject: true, preservesPublic: true }) : emptyEffect;
  const stepEffect = freshIterator
    ? footprintEffect(emptyFootprint, { receiverFields: true, preservesPublic: true })
    : fieldsStep
      ? footprintEffect({ value: "any", spine: "keep" }, { spec: { entries: [{ region: "fields", change: "any" }], else: "keep" } })
      : changesValues;
  const type: Signature = spread
    ? { ...fn([param], { k: "array", presence: "dense", readonly: false, element, span }), effect: changesValues }
    : { ...fn([param], { ...stepOf(element), effect: stepEffect }), effect: createEffect };
  // Creating a step allocates it and a spread writes only what it allocates
  // and the position of an iterator it creates: each kind within row (b),
  // `onThrow` as the stated effects bound a throw (`throwBound`).
  checkTrust(name, withinB(kinds.map(k => iterationSpecs.get(k) ?? "").every(Boolean)
    ? kinds.map(k => iterationSpecs.get(k)).join("; ") : "", throwBound(signatureEffects(type))), signatureEffects(type));
  return { name, typeParams, type };
}

/** Iteration kinds whose `GetIterator` allocates a fresh iterator object and
 * whose step updates only that iterator's own internal state
 * (SOURCE-CONTRACTS.md, "Native footprints"). Excludes `%Iterate:Iterator%`
 * (returns `this`, the existing iterator) and `%Iterate:RegExpString%`
 * (returns `this` and steps its private cloned regex's `lastIndex`). */
const freshIteratorKinds: ReadonlySet<string> = new Set([
  iterateName, iterateStringName, iterateSetName, iterateMapName, iterateSegmentsName,
]);

/** The section of the specification each iteration kind's step follows,
 * against which its trust fields are checked (`builtin-trust.mts`). */
const iterationSpecs: ReadonlyMap<string, string> = new Map([
  [iterateName, "ECMA-262 sec-createarrayiterator, sec-%arrayiteratorprototype%.next"],
  [iterateStringName, "ECMA-262 sec-string.prototype-%symbol.iterator%, sec-%stringiteratorprototype%.next"],
  [iterateSetName, "ECMA-262 sec-set.prototype.values, sec-%setiteratorprototype%.next"],
  [iterateMapName, "ECMA-262 sec-map.prototype.entries, sec-%mapiteratorprototype%.next"],
  [iterateIteratorName, "ECMA-262 sec-%iteratorprototype%-%symbol.iterator%, sec-%setiteratorprototype%.next, sec-%mapiteratorprototype%.next"],
  [iterateRegExpStringName, "ECMA-262 sec-%regexpstringiteratorprototype%.next, sec-regexpexec"],
  [iterateSegmentsName, "ECMA-402 sec-%intlsegmentsprototype%-%symbol.iterator%, sec-%intlsegmentiteratorprototype%.next"],
]);

/** The iteration of a `for...of` over a union of host kinds no one
 * intrinsic steps (an array beside a `Map`, a `Set` beside its iterator):
 * the kinds' intrinsics' names, joined by `|` in the order given. JavaScript
 * steps whichever iterator GetIterator gives, each one its kind's, so the
 * union intrinsic takes the union of the kinds' parameters, each kind's
 * binders apart, and steps what the value is as that kind's intrinsic does,
 * yielding the union of their elements; none has a `return`. Where every kind
 * is in `freshIteratorKinds`, creation states `freshObject` and the step
 * `receiverFields`; otherwise creation states the empty footprint and the
 * step `{value: any, spine: keep}`. */
export const unionIterationName = (kinds: readonly string[]): string => kinds.join("|");
/** The kinds of a union's iteration, or `undefined` for one kind's. */
export function unionIterationKinds(name: string): string[] | undefined {
  const kinds = name.split("|");
  return kinds.length > 1 && kinds.every(k => unionIterationParts.includes(k)) ? kinds : undefined;
}
/** The kinds a union's iteration may join: those whose intrinsic steps a
 * value of its parameter without client code. */
export const unionIterationParts: readonly string[] =
  [iterateName, iterateStringName, iterateSetName, iterateMapName, iterateIteratorName, iterateRegExpStringName,
    iterateSegmentsName];

/** The spread form of an iteration intrinsic: `...x` in an argument list, over
 * a value the step intrinsic `step` iterates, is `...%Spread:K%(x)`, a fresh
 * array of the elements the step yields, in order. */
export const spreadName = (step: string): string => spreadPrefix + step.slice(iteratePrefix.length);

/** The intrinsic an array pattern's rest after `k` elements steps where it is
 * a slice, a rest TypeScript types as no one tuple of required positions. */
const restFromName = (k: number): string => `%RestFrom:${k}%`;

/** `%RestFrom:k%<T>(xs: readonly [unknown?, …, unknown?, ...T[]]): T[]`, with
 * `k` optional positions: a fresh array of `xs`'s elements from `k` to its
 * current length. JavaScript steps the array's iterator on after the
 * pattern's `k` elements to the end, reading the length at each step; the
 * call, made after their reads and defaults, reads the current length as
 * that step does. The parameter states what the elements from `k` on are
 * whatever the first `k` hold, so a union of tuples of different lengths
 * meets it arm by arm: `[number] | [number, string]` at `T = string`.
 * The array invariant excludes own prototype members, including
 * `Symbol.iterator`, and numeric accessors; the standard array iterator
 * reads data elements and allocates its result without changing an old
 * location. The result is fresh, with an own position even for a hole in
 * the source (whose read yields undefined). */
export function restFromIntrinsic(k: number):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const type: Signature = { ...fn([{ k: "tuple", presence: "readable", readonly: true, required: [], optional: Array.from({ length: k }, () => atom("unknown")),
      rest: binder, span }], { k: "array", presence: "readable", readonly: false, element: binder, span }),
      effect: footprintEffect(emptyFootprint, { fresh: true }) };
  checkTrust(restFromName(k), withinB("ECMA-262 sec-runtime-semantics-iteratorbindinginitialization, sec-createarrayiterator",
    throwBound(signatureEffects(type))), signatureEffects(type));
  return { name: restFromName(k), typeParams: [{ name: "T", bound: null, resolution: null }], type };
}

/** The string keys `Object.prototype` holds (Lean's `objectProtoKeys`): an
 * open read at one of them stays the model's read, which refuses it. */
export const objectProtoKeys: ReadonlySet<string> = new Set(["constructor", "__defineGetter__", "__defineSetter__",
  "hasOwnProperty", "__lookupGetter__", "__lookupSetter__", "isPrototypeOf", "propertyIsEnumerable", "toString",
  "valueOf", "__proto__", "toLocaleString"]);
export const openReadPrefix = "%Read:";
/** The intrinsic of an open read at `key`. */
export const openReadName = (key: string): string => `${openReadPrefix}${key}%`;
/** `%Read:k%(o: {} | typed array): unknown` within the empty footprint: the
 * value the lookup of the string key `k` on an object without call code
 * finds, its own or an inherited property's, or `undefined`; a typed array of
 * any format is such an object. The open-read restriction
 * (SOURCE-CONTRACTS.md, "Open reads") and the cross-family key audit justify
 * its empty effect, including when an audited getter executes. */
export function openReadIntrinsic(key: string):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const typedArrays = (["uint8", "uint16", "int32", "float64"] as const).map((view): TypeTerm =>
    ({ k: "object", fields: [], stringIndex: null, calls: [], view, span }));
  const receiver: TypeTerm = { k: "union", parts: [{ k: "object", fields: [], stringIndex: null, calls: [], span }, ...typedArrays], span };
  const type: Signature = { ...fn([receiver], atom("unknown")), effect: emptyEffect };
  checkTrust(openReadName(key), withinB("ECMA-262 sec-ordinaryget", throwBound(signatureEffects(type))), signatureEffects(type));
  return { name: openReadName(key), typeParams: [], type };
}

export const freezePrefix = "%Freeze:";
/** The intrinsic of `Object.freeze` of a fresh literal of the named fields
 * `keys`, in order. */
export const freezeName = (keys: readonly string[]): string => `${freezePrefix}${JSON.stringify(keys)}%`;
/** `%Freeze:[k₁,…,kₙ]%`, `∀A₁…Aₙ. ({readonly k₁: A₁, …, readonly kₙ: Aₙ})
 * => {readonly k₁: A₁, …, readonly kₙ: Aₙ}`: `Object.freeze` of a fresh
 * object literal of those named fields (SOURCE-CONTRACTS.md, "Library
 * globals"). On an ordinary object the host makes every own property
 * non-writable and non-configurable and the object non-extensible, runs no
 * code, and returns the object. The literal is the call's argument, so the
 * result is the only reference to it, at a type of views alone: no write
 * the model performs reaches it. No effect is stated. */
export function freezeIntrinsic(name: string):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const written: unknown = JSON.parse(name.slice(freezePrefix.length, -1));
  if (!Array.isArray(written)) throw Error(`no freeze intrinsic ${name}`);
  const keys: string[] = [];
  for (const k of written) {
    if (typeof k !== "string") throw Error(`no freeze intrinsic ${name}`);
    keys.push(k);
  }
  const typeParams = keys.map((_, i): SourceTypeParameter<TypeTerm> => ({ name: `A${i}`, bound: null, resolution: null }));
  const record = (): TypeTerm => ({ k: "object", stringIndex: null, calls: [], span,
    fields: keys.map((key, i) => ({ name: key, optional: false, readonly: true, type: { k: "binder", name: `A${i}`, span }, span })) });
  return { name, typeParams, type: fn([record()], record()) };
}

/** A number's spelling as a literal: its `Number::toString`, which reads back
 * as the same double, and `-0` for negative zero, which that spells `0`. */
export function numberText(value: number): Modifies<{ values: "any"; spines: "grow" }, string> {
  return Object.is(value, -0) ? "-0" : String(value);
}

/** The literal type of an enum member's value. */
export function literalTerm(value: string | number, at: [number, number]): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  return typeof value === "string"
    ? { k: "literal", name: "string", text: value, span: at }
    : { k: "literal", name: "number", text: numberText(value), span: at };
}

/** An enum's members: each one's name, and its value where TypeScript
 * computes one (`getConstantValue`), `undefined` where it is known only at
 * run time. */
export type EnumMemberValue = { name: string; value: string | number | undefined };

/** Whether an enum's object holds the reverse mapping at its numeric values'
 * keys (SOURCE-CONTRACTS.md, "Enums"): `stated` where TypeScript's emit
 * builds it or its runtime object is checked to hold it, `none` for the
 * environment's object, of which the members alone are assumed. */
export type EnumReverse = "stated" | "none";

/** The object type of an enum one of whose members' values is known only at
 * run time, or of an enum another module or the environment declares: each
 * member a readonly field at its value's literal type, or at `number` where
 * its value is known only at run time (TypeScript requires such a member to
 * be a number); with `reverse` stated, O^ρ(E), also each
 * numeric value TypeScript computes a readonly field at `string` under its
 * `ToString`, which holds the name of a member with that value. The keys are
 * in JavaScript's order where they are known: array index keys ascending,
 * then the others as the emit creates them. A reverse key of a value known
 * only at run time is no field. */
export function enumMembersTerm(members: readonly EnumMemberValue[], at: [number, number], reverse: EnumReverse): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  const fields = new Map<string, Extract<TypeTerm, { k: "object" }>["fields"][number]>();
  const names = new Set(members.map(m => m.name));
  for (const m of members) {
    fields.set(m.name, { name: m.name, optional: false, readonly: true,
      type: m.value === undefined ? { k: "atom", name: "number", span: at } : literalTerm(m.value, at), span: at });
    if (reverse === "none" || typeof m.value !== "number") continue;
    const key = String(m.value);
    // No member is named by a canonical numeric string (TS2452; `NaN` and
    // `Infinity` are no finite value's key), so a reverse key replaces none.
    if (names.has(key)) throw Error(`an enum member named ${key} would be replaced by a reverse mapping`);
    if (!fields.has(key))
      fields.set(key, { name: key, optional: false, readonly: true, type: { k: "atom", name: "string", span: at }, span: at });
  }
  const index = (k: string) => /^(0|[1-9][0-9]*)$/.test(k) && Number(k) < 4294967295;
  const keyed = [...fields].map(([key, field]) => ({ key, field }));
  return { k: "object", span: at, stringIndex: null, calls: [], fields: [
    ...keyed.filter(f => index(f.key)).sort((a, b) => Number(a.key) - Number(b.key)).map(f => f.field),
    ...keyed.filter(f => !index(f.key)).map(f => f.field),
  ] };
}

/** The intrinsic building the object of the enum `name` one of whose
 * members' values is known only at run time. */
export const enumIntrinsicName = (name: string): string => `%Enum:${name}%`;

/** `%Enum:E%(o: O°): O^ρ`, with `O°` and `O^ρ` the enum's `enumMembersTerm`
 * without and with its reverse keys: given the fresh object of its members
 * at their values, it returns that object with the reverse mapping
 * TypeScript's emit adds, for each numeric member in turn the property its
 * value's `ToString` names, holding the member's name. Those keys are
 * canonical numeric strings, none a member's name (the parser refuses a
 * member named `NaN` or `Infinity`, and TypeScript any other numeric name),
 * so every member keeps its field, and each key of a value TypeScript
 * computes holds the name of the last member with that value, a string. */
export function enumIntrinsic(name: string, members: readonly EnumMemberValue[]):
    { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: Signature } {
  const type: Signature = fn([enumMembersTerm(members, span, "none")], enumMembersTerm(members, span, "stated"));
  // TypeScript's emit stores member names, strings, into the object it is
  // passed: within row (b).
  checkTrust(enumIntrinsicName(name), withinB("TypeScript enum emit; ECMA-262 sec-ordinaryset", throwBound(signatureEffects(type))), signatureEffects(type));
  return { name: enumIntrinsicName(name), typeParams: [], type };
}

/** `%InstanceOf:Map%` and `%InstanceOf:Set%`: OrdinaryHasInstance walks the
 * operand's prototype chain for the realm's `Map.prototype` or
 * `Set.prototype`, which runs no code, no object being a proxy, and writes
 * nothing; `Map` and `Set` own no `[Symbol.hasInstance]`, and
 * `Function.prototype`'s cannot be replaced. Two signatures: the Boolean,
 * and the promise about the operand, the guard `(v: unknown) => v is
 * NativeMapView<unknown, unknown>` (`NativeSetView<unknown>`). The promise
 * is the host assumption DESIGN.md's trust surface states (collections
 * passing `instanceof`): a value with `Map.prototype` (`Set.prototype`) on
 * its chain is a host collection, with the internal slots its methods read
 * and its standard, unshadowed `[Symbol.iterator]`, `keys`, `values`,
 * `entries`, `size` and `[Symbol.toStringTag]`, and external code keeps it
 * so. The view states no member taking an element, so the test establishes
 * no element contract to write by, and reads the contents at `unknown`. */
function instanceOfCollection(view: TypeTerm): TypeTerm {
  const plain: Signature = { ...fn([atom("unknown")], atom("boolean")), effect: emptyEffect };
  return { k: "intersection", span, parts: [plain,
    { ...plain, effect: footprintEffect(emptyFootprint, { promise: { guards: { param: 0 } } }), result: view }] };
}

/** **The intrinsics' trust fields** (`builtin-trust.mts`), by name, each
 * checked when the intrinsic is loaded (`intrinsics`). A promise's reaction
 * or job record is storage a run allocates and stores into storage that
 * existed before it (the promise's reactions, the realm's job queue):
 * `stores: "other"`. */
export const intrinsicTrust: ReadonlyMap<string, BuiltinTrust> = new Map<string, BuiltinTrust>([
  [awaitName, { onThrow: "footprint", stores: "other", callsArgs: "during", passesOwnAllocations: false,
    spec: "ECMA-262 sec-await, sec-performpromisethen" }],
  [asyncReturnName, { onThrow: "footprint", stores: "other", callsArgs: "during", passesOwnAllocations: false,
    spec: "ECMA-262 sec-promise-resolve-functions, sec-newpromiseresolvethenablejob" }],
  [promiseResolveName, withinB("ECMA-262 sec-promise-resolve", "footprint")],
  [asyncCompleteName, withinB("ECMA-262 sec-promise.resolve", "footprint")],
  [iterateName, withinB("ECMA-262 sec-createarrayiterator, sec-%arrayiteratorprototype%.next", "top")],
  [promiseAllName, { onThrow: "footprint", stores: "other", callsArgs: "during", passesOwnAllocations: false,
    spec: "ECMA-262 sec-promise.all, sec-performpromiseall, sec-performpromisethen" }],
  [promiseRejectName, withinB("ECMA-262 sec-promise.reject", "footprint")],
  [newDateTimeFormatName, withinB("ECMA-402 sec-intl-datetimeformat-constructor", "top")],
  [newSegmenterName, withinB("ECMA-402 sec-intl-segmenter-constructor", "top")],
  [newPrivateBufferName, withinB("ECMA-262 sec-arraybuffer-length", "top")],
  [newPrivateDataViewName, withinB("ECMA-262 sec-dataview-buffer-byteoffset-bytelength", "top")],
  [newPromiseName, { onThrow: "footprint", stores: "operands", callsArgs: "during", passesOwnAllocations: true,
    spec: "ECMA-262 sec-promise-executor, sec-createresolvingfunctions" }],
  [iterateForInName, withinB("ECMA-262 sec-enumerate-object-properties, sec-createlistiteratorrecord", "footprint")],
  [forInName, withinB("ECMA-262 sec-enumerate-object-properties", "footprint")],
  [hasPropertyName, withinB("ECMA-262 sec-hasproperty", "top")],
  [throwUninitializedName, withinB("ECMA-262 sec-getbindingvalue", "footprint")],
  [symbolForName, withinB("ECMA-262 sec-symbol.for", "footprint")],
  [importMetaUrlName, withinB("Node.js import.meta.url", "footprint")],
  [importMetaDirnameName, withinB("Node.js import.meta.dirname", "footprint")],
  [importMetaFilenameName, withinB("Node.js import.meta.filename", "footprint")],
  [importMetaResolveName, withinB("Node.js import.meta.resolve", "footprint")],
  [arrayLengthName, withinB("ECMA-262 sec-array, sec-arraycreate", "top")],
  [arrayFilledName, withinB("ECMA-262 sec-array, sec-array.prototype.fill", "top")],
  [urlHrefName, withinB("WHATWG URL href getter", "top")],
  [pathToFileHrefName, withinB("Node.js url.pathToFileURL", "footprint")],
  [assertionFailureName, withinB("Node.js assert.AssertionError", "footprint")],
  [instanceOfErrorName, withinB("ECMA-262 sec-instanceofoperator, sec-ordinaryhasinstance", "top")],
  [ordinaryHasInstanceName, withinB("ECMA-262 sec-ordinaryhasinstance", "top")],
  [instanceOfMapName, withinB("ECMA-262 sec-instanceofoperator, sec-ordinaryhasinstance", "top")],
  [instanceOfSetName, withinB("ECMA-262 sec-instanceofoperator, sec-ordinaryhasinstance", "top")],
  [ownKeysName, withinB("ECMA-262 sec-object.keys, sec-enumerableownproperties", "top")],
  [prototypeIsObjectName, withinB("ECMA-262 sec-object.getprototypeof", "top")],
  [ownStringName, withinB("ECMA-262 sec-object.getownpropertydescriptor", "top")],
  [symbolKeyForName, withinB("ECMA-262 sec-symbol.keyfor", "footprint")],
  [byteAtName, withinB("ECMA-262 sec-typedarray-exotic-objects-get-p-receiver, sec-typedarraygetelement", "top")],
  [byteLengthName, withinB("ECMA-262 sec-get-%typedarray%.prototype.length", "top")],
  [byteSetName, withinB("ECMA-262 sec-typedarray-exotic-objects-set-p-v-receiver, sec-typedarraysetelement", "top")],
  [byteSubarrayName, withinB("ECMA-262 sec-%typedarray%.prototype.subarray, sec-typedarrayspeciescreate", "top")],
  [byteFillName, withinB("ECMA-262 sec-%typedarray%.prototype.fill", "top")],
  [byteCopyWithinName, withinB("ECMA-262 sec-%typedarray%.prototype.copywithin", "top")],
  [byteCopyName, withinB("ECMA-262 sec-%typedarray%.prototype.set", "top")],
  [typeOfDocumentName, withinB("ECMA-262 sec-typeof-operator; WHATWG HTML document", "top")],
  [typeOfNavigatorName, withinB("ECMA-262 sec-typeof-operator; WHATWG HTML navigator", "top")],
  [typeOfOffscreenCanvasName, withinB("ECMA-262 sec-typeof-operator; WHATWG HTML OffscreenCanvas", "top")],
  [elementAtName, withinB("ECMA-262 sec-array-exotic-objects, sec-ordinaryget", "top")],
  ...canvasGetters.map((g): [string, BuiltinTrust] => [g.intrinsic, withinB(`WHATWG HTML CanvasRenderingContext2D ${g.member}`, "top")]),
  ...canvasSetters.map((g): [string, BuiltinTrust] => [g.intrinsic, withinB(`WHATWG HTML CanvasRenderingContext2D ${g.member}`, "top")]),
  ...domSetters.map((g): [string, BuiltinTrust] => [g.intrinsic, withinB(`CSSOM and WHATWG DOM ${g.member}`, "top")]),
]);


/** The intrinsics' binders and signatures, given the standard library's
 * `Promise` applied to an argument and a host collection's reading view at
 * arguments. */
export function intrinsics(promise: (argument: TypeTerm) => TypeTerm, needed: ReadonlySet<string>,
    view: (kind: "Set" | "Map", args: TypeTerm[]) => TypeTerm):
  { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: TypeTerm }[] {
  // `X : Resolvable`: a binder owning its observation and result;
  // `X : Awaitable`: a binder owning its observation.
  const resolvedSlots = resolvableSlots("X");
  const awaitableSlots = resolutionSlots("X", "awaitable");
  const resolvable: SourceTypeParameter<TypeTerm> = { name: "X", bound: null, resolution: resolutionSlots("X", "resolvable") };
  const awaitable: SourceTypeParameter<TypeTerm> = { name: "X", bound: null, resolution: awaitableSlots };
  const input: TypeTerm = { k: "binder", name: "X", span };
  const observed: TypeTerm = { k: "binder", name: awaitableSlots.observation, span };
  const result: TypeTerm = { k: "binder", name: resolvedSlots.result, span };
  const definitions: Record<string, () => { typeParams: SourceTypeParameter<TypeTerm>[]; type: TypeTerm }> = {
    // `await` yields the input's observation.
    [awaitName]: () => ({ typeParams: [awaitable], type: fn([input], observed) }),
    // Fresh resolution settles to the input's result.
    [asyncReturnName]: () => ({ typeParams: [resolvable], type: fn([input], promise(result)) }),
    // PromiseResolve returns a native input itself and wraps a stable one in
    // a fresh promise: a promise of the input's observation.
    [promiseResolveName]: () => ({ typeParams: [awaitable], type: fn([input], promise(observed)) }),
    [asyncCompleteName]: () => ({ typeParams: [], type: fn([], promise(atom("void"))) }),
    // The array's iterator, a fresh object: creating it changes nothing
    // that existed, and its state (its position and whether it is done) is
    // held at its own locations. Each step, called with the iterator as its
    // receiver, reads the array's current length and an element, and
    // changes no old location but the iterator's own: the empty footprint
    // with `receiverFields` (SOURCE-CONTRACTS.md, "Native footprints").
    [iterateName]: () => ({ typeParams: [{ name: "T", bound: null, resolution: null }],
      type: { ...fn([{ k: "array", presence: "readable", readonly: true, element: binder, span }],
        { ...step, effect: footprintEffect(emptyFootprint, { receiverFields: true, preservesPublic: true }) }), effect: footprintEffect(emptyFootprint, { freshObject: true, preservesPublic: true }) } }),
    [promiseAllName]: () => ({ typeParams: [{ name: "T", bound: null, resolution: null }],
      type: fn([{ k: "array", presence: "readable", readonly: true, element: promise(binder), span }],
        promise({ k: "array", presence: "dense", readonly: false, element: binder, span })) }),
    // A promise rejected with the reason: awaiting it throws, so it is a
    // promise of every type, never settling to a value.
    [promiseRejectName]: () => ({ typeParams: [{ name: "T", bound: null, resolution: null }],
      type: fn([atom("unknown")], promise(binder)) }),
    // `new Promise(executor)`: the executor runs at once, given functions
    // that settle the promise to their argument, or reject it; a throw out
    // of the executor rejects it. This constructor contract admits primitive
    // payloads; resolving with a thenable would adopt it instead.
    // `new Intl.Segmenter(locales, options)` (ECMA-402, "The Intl.Segmenter
    // Constructor"): CanonicalizeLocaleList of `undefined` or a string, its
    // own value, which validates the tag and throws a `RangeError` on an
    // ill-formed one; GetOptionsObject of `undefined` or an object; and
    // GetOption of `localeMatcher` and `granularity`, each a [[Get]] of a
    // field the stated record holds as a data property or not at all, where
    // `Object.prototype` holds neither, and ToString of a string, throwing a
    // `RangeError` on a value outside the option's list. NewTarget is the
    // constructor itself, whose `prototype` is a non-writable data property.
    // It runs no code and allocates the segmenter alone.
    // `new Intl.DateTimeFormat()` (ECMA-402, `CreateDateTimeFormat`): an empty
    // locale list and options read from an object it creates with a `null`
    // prototype, so it runs no code and allocates the formatter alone.
    [newDateTimeFormatName]: () => ({ typeParams: [], type: { ...fn([], dateTimeFormat), effect: emptyEffect } }),
    [newPrivateBufferName]: () => ({ typeParams: [],
      type: { ...fn([atom("number")], privateArrayBuffer), effect: emptyEffect } }),
    [newPrivateDataViewName]: () => ({ typeParams: [],
      type: { ...fn([privateArrayBuffer, either(atom("number"), atom("undefined")), either(atom("number"), atom("undefined"))],
        privateDataView), effect: emptyEffect } }),
    [newSegmenterName]: () => {
      const lit = (text: string): TypeTerm => ({ k: "literal", name: "string", text, span });
      const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [
        { name: "localeMatcher", optional: true, readonly: true, span,
          type: either(lit("best fit"), lit("lookup"), atom("undefined")) },
        { name: "granularity", optional: true, readonly: true, span,
          type: either(lit("grapheme"), lit("word"), lit("sentence"), atom("undefined")) },
      ];
      const options: TypeTerm = { k: "object", stringIndex: null, calls: [], span, fields };
      return { typeParams: [], type: { ...fn([either(atom("undefined"), atom("string")), either(options, atom("undefined"))],
        segmenter), effect: footprintEffect(emptyFootprint, { freshObject: true, preservesPublic: true }) } };
    },
    [newPromiseName]: () => ({ typeParams: [{ name: "T", bound: primitive, resolution: null }],
      type: fn([fn([fn([binder], atom("void")), fn([atom("unknown")], atom("void"))], atom("void"))],
        promise(binder)) }),
    // The entries a `for...in` over a dictionary visits, each read at its
    // step: a fresh `[key, value]` array per key, then `null`.
    [iterateForInName]: () => ({ typeParams: [{ name: "V", bound: null, resolution: null }],
      type: fn([{ k: "object", span, fields: [], calls: [],
        stringIndex: { readonly: true, value: { k: "binder", name: "V", span }, span } }],
        stepOf({ k: "tuple", presence: "dense", readonly: false,
          required: [atom("string"), { k: "binder", name: "V", span }], optional: [], rest: null, span })) }),
    [forInName]: () => ({ typeParams: [],
      type: fn([atom("unknown")], { k: "array", presence: "readable", readonly: true, element: atom("string"), span }) }),
    // The lookup runs no code, no object being a proxy, and writes nothing.
    [hasPropertyName]: () => ({ typeParams: [],
      type: { ...fn([either(atom("string"), atom("number"), atom("symbol")), atom("object")], atom("boolean")),
        effect: emptyEffect } }),
    // It returns nothing and allocates the error it throws: within the
    // empty footprint over storage that existed before it, on its throw.
    [throwUninitializedName]: () => ({ typeParams: [],
      type: { ...fn([], atom("never")), effect: footprintEffect(emptyFootprint, { onThrow: true }) } }),
    [symbolForName]: () => ({ typeParams: [], type: fn([atom("string")], atom("symbol")) }),
    // The first evaluation of `import.meta` in a module fills the object
    // from the module's wrapper, which other code reaches
    // (`require.cache[p]`): its `url` may hold any value, and a getter it
    // defines there runs. A member's value is `unknown`, and no effect is
    // stated; `resolve` runs the resolve hooks as well.
    [importMetaUrlName]: () => ({ typeParams: [], type: fn([], atom("unknown")) }),
    [importMetaDirnameName]: () => ({ typeParams: [], type: fn([], atom("unknown")) }),
    [importMetaFilenameName]: () => ({ typeParams: [], type: fn([], atom("unknown")) }),
    [importMetaResolveName]: () => ({ typeParams: [], type: fn([atom("string")], atom("unknown")) }),
    // ArrayCreate's check runs no code: a number either is an array length
    // (ToUint32(n) = n) or a RangeError is thrown. It writes nothing.
    [arrayLengthName]: () => ({ typeParams: [], type: { ...fn([atom("number")], atom("number")),
      effect: footprintEffect(emptyFootprint, { ensures: [
        { int: { slot: 0 } },
        { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1]], bound: 0 } } } },
        { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1]], bound: 0xffffffff } } } },
        { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1],
          [{ kind: "value", slot: 2, path: [] }, -1]], bound: 0 } } } },
        { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1],
          [{ kind: "value", slot: 2, path: [] }, 1]], bound: 0 } } } },
      ] }) } }),
    // An array filled before it escapes has the fill value at each index.
    // The effect language can state each of its value tags using a guarded
    // postcondition: when the actual has that tag, every cell has it.
    [arrayFilledName]: () => {
      const guards: ReadonlyArray<readonly [GuardTag, GuardTag]> = [
        ["null", "notNull"], ["undefined", "notUndefined"], ["true", "notTrue"], ["false", "notFalse"],
      ];
      const length: LinearTerm = { kind: "length", slot: 0, path: [] };
      const size: LinearTerm = { kind: "value", slot: 2, path: [] };
      const elements: IndexFact[] = guards.map(([tag, complement]) => ({
        guarded: { slot: 3, path: [], tag: complement, body: {
          every: { slot: 0, path: [], start: { base: null, offset: 0 }, stop: { base: length, offset: 0 }, body: [
            { guarded: { target: { self: { path: [] } }, tag, body: { le: { form: [], bound: -1 } } } },
          ] },
        } },
      }));
      return {
        typeParams: [{ name: "T", bound: null, resolution: null }],
        type: { ...fn([atom("number"), binder], { k: "array", presence: "dense", readonly: false, element: binder, span }),
          effect: footprintEffect(emptyFootprint, { fresh: true, freshRegion: true, preservesPublic: true, ensures: [
            { linear: { fact: { le: { form: [[length, 1], [size, -1]], bound: 0 } } } },
            { linear: { fact: { le: { form: [[length, -1], [size, 1]], bound: 0 } } } },
            ...elements,
          ] }) },
      };
    },
    [urlHrefName]: () => ({ typeParams: [],
      type: { ...fn([atom("string"), either(atom("string"), atom("undefined"))], atom("string")), effect: emptyEffect } }),
    [pathToFileHrefName]: () => ({ typeParams: [], type: fn([atom("string")], atom("string")) }),
    // OrdinaryHasInstance walks the operand's prototype chain, which runs no
    // code, no object being a proxy, and writes nothing.
    // Building the error reads no argument but the message, a string, yet
    // runs a program's `Error.prepareStackTrace` and sets and restores
    // `Error.stackTraceLimit`: it states no effect.
    [assertionFailureName]: () => ({ typeParams: [],
      type: fn([either(atom("string"), atom("undefined"))], atom("unknown")) }),
    [instanceOfErrorName]: () => ({ typeParams: [],
      type: { ...fn([atom("unknown")], atom("boolean")), effect: emptyEffect } }),
    // OrdinaryHasInstance compares each object of the operand's chain with
    // the prototype by identity, each step a [[GetPrototypeOf]]: it runs no
    // code and writes nothing on the condition of the trust surface's
    // no-proxy row (DESIGN.md), which a proxy's trap would break.
    [ordinaryHasInstanceName]: () => ({ typeParams: [],
      type: { ...fn([atom("unknown"), atom("unknown")], atom("boolean")), effect: emptyEffect } }),
    [instanceOfMapName]: () => ({ typeParams: [],
      type: instanceOfCollection(view("Map", [atom("unknown"), atom("unknown")])) }),
    [instanceOfSetName]: () => ({ typeParams: [], type: instanceOfCollection(view("Set", [atom("unknown")])) }),
    [ownKeysName]: () => ({ typeParams: [],
      type: { ...fn([atom("nonHost")], { k: "array", presence: "dense", readonly: false,
        element: either(atom("string"), atom("symbol")), span }), effect: emptyEffect } }),
    [prototypeIsObjectName]: () => ({ typeParams: [], type: { ...fn([atom("nonHost")], atom("boolean")), effect: emptyEffect } }),
    [ownStringName]: () => ({ typeParams: [], type: { ...fn([atom("unknown"),
      either(atom("string"), atom("number"), atom("symbol"))], either(atom("string"), atom("undefined"))), effect: emptyEffect } }),
    [symbolKeyForName]: () => ({ typeParams: [], type: fn([atom("symbol")], either(atom("string"), atom("undefined"))) }),
    // The read runs no code and writes nothing: an own numeric key of an
    // array holds a data property (`numericOwn`), and neither
    // `Array.prototype` nor `Object.prototype` owns one, so no getter runs.
    // A view of bytes's [[Get]] at a number, ToPropertyKey's canonical
    // numeric string (ECMA-262, "TypedArray Objects", TypedArrayGetElement;
    // the note *Tolerant frames*, View-Read): the element at a valid index,
    // an integer `0 ≤ k < view(b)` (`-0` the index 0), a number of the
    // view's format, and `undefined` at any other number, the prototype
    // chain never read. It runs no code, writes nothing and throws nothing.
    // Two signatures: any read, an element or `undefined`; and a read at a
    // safe integer `k`, `0 ≤ k < view(b)`, a valid index (every typed
    // array's length is below 2^53), the element there, a number (a
    // `Float64Array`'s any double, `NaN` included). The second states its
    // result the element the view's elements hold at the index
    // (`IndexFact.element`, at the return's positions: 0 the result, 2 the
    // view, 3 the index): a typed array's elements are the cells its view
    // spine lists, the view spine its descriptor names, one per index below
    // its fixed length, each holding the element (DESIGN.md, "Trust
    // surface"); that the element is a number of the format follows from
    // the view spine's canonical contract (`HeapOk.view_cell_stored`).
    [byteAtName]: () => {
      const value = (slot: number): LinearTerm => ({ kind: "value", slot, path: [] });
      const le = (form: [LinearTerm, number][], bound: number): IndexFact => ({ linear: { fact: { le: { form, bound } } } });
      const bounded = (view: TypeTerm, stored: IndexFact[]): TypeTerm => ({ ...fn([view, atom("number")], atom("number")),
        effect: footprintEffect(emptyFootprint, { pre: [{ int: { slot: 2 } }, le([[value(2), -1]], 0),
          le([[value(2), 1], [{ kind: "view", slot: 1, path: [] }, -1]], -1)],
        ensures: [...stored, { element: { value: 0, array: 2, index: { terms: [[value(3), 1]], offset: 0 } } }] }) });
      // By ECMA-262 TypedArrayGetElement, a read that returns a value other than
      // `undefined` read a valid integer index `0 <= k < view(b)` (a safe integer).
      const whenDefined = (body: IndexFact): IndexFact => ({ guarded: { slot: 0, path: [], tag: "undefined", body } });
      return { typeParams: [], type: { k: "intersection", span, parts: [
        { ...fn([views, atom("number")], either(atom("number"), atom("undefined"))),
          effect: footprintEffect(emptyFootprint, { ensures: [
            whenDefined({ int: { slot: 3 } }),
            whenDefined(le([[value(3), -1]], 0)),
            whenDefined(le([[value(3), 1], [{ kind: "view", slot: 2, path: [] }, -1]], -1)),
          ] }) },
        ...viewKinds.flatMap(({ type, range }): TypeTerm[] => range === null ? [] :
          [bounded(type, [{ int: { slot: 0 } }, le([[value(0), -1]], -range[0]), le([[value(0), 1]], range[1])])]),
        bounded(views, []),
      ] } };
    },
    // `%TypedArray%.prototype`'s `length` getter, the view's length, 0 where
    // its buffer is detached: it reads the view's slots, runs no code, writes
    // nothing and throws nothing. Every view's buffer being of fixed size and
    // never detached (DESIGN.md, "Trust surface"), the length is the view's
    // typed-array length (the note *Tolerant frames*, View-Length), which it
    // states of its result: a safe integer equal to `view(b)`, at the
    // return's positions (0 the result, 2 the view, the call's first actual).
    [byteLengthName]: () => ({ typeParams: [], type: { ...fn([views], atom("number")),
      effect: footprintEffect(emptyFootprint, { ensures: [
        { int: { slot: 0 } },
        { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, 1],
          [{ kind: "view", slot: 2, path: [] }, -1]], bound: 0 } } } },
        { linear: { fact: { le: { form: [[{ kind: "value", slot: 0, path: [] }, -1],
          [{ kind: "view", slot: 2, path: [] }, 1]], bound: 0 } } } },
      ] }) } }),
    // A view of bytes's [[Set]] at a number, ToPropertyKey's canonical
    // numeric string, of a number (ECMA-262, "TypedArray Objects",
    // TypedArraySetElement; the note *Tolerant frames*, View-Write): ToNumber
    // of the number, which runs no code, and at a valid index the element set
    // to the format's total conversion of it (`ViewFormat.conv`: a number
    // that is not finite is 0, any other its integer part modulo 2^8, 2^16
    // or 2^32 of `Uint8`, `Uint16` and `Int32`, the last read in
    // [−2^31, 2^31); the number itself of `Float64`, a NaN read back as a NaN),
    // every other index of the view reading what it read; at a number that
    // is no valid index no element changes. It throws nothing and answers
    // the number, the value the assignment is. Each typed array's elements
    // are its view spine's cells, and the views over one buffer share its
    // bytes: a write sets the element's entry of the view spine of every
    // typed array over the written bytes to a fresh location holding what
    // that view now reads there, which changes view spines alone and keeps
    // their lengths: the effect `{all-views: grow}` (`elementWrite`,
    // `Kinds.ViewWrite.frame_iff`), its frame (`viewWriteFrame`). Its
    // first signature states this of every element assignment, with the
    // element write at the view's own format and the value as the result
    // (`"assign"`, `CallEffects.ViewAssign`).
    // Then, for each element type, the exact write at a safe integer `k`,
    // `0 ≤ k < view(b)`, a valid integer index, of a safe integer within the
    // element type's range (0 to 255 of a `Uint8Array`, 0 to 65535 of a
    // `Uint16Array`, −2^31 to 2^31 − 1 of an `Int32Array`, any of a
    // `Float64Array`): the effect states the write's rule for every number
    // (`CallEffects.ExactWrite`), and the precondition the range the pass
    // reads it at, where the conversion keeps the value's integer, +0 of −0
    // for an integer type (`elementWrite` of the element type, at the call's
    // positions: 1 the view, 2 the index, 3 the value).
    [byteSetName]: () => {
      const value = (slot: number): LinearTerm => ({ kind: "value", slot, path: [] });
      const le = (form: [LinearTerm, number][], bound: number): IndexFact => ({ linear: { fact: { le: { form, bound } } } });
      const index: IndexFact[] = [{ int: { slot: 2 } }, le([[value(2), -1]], 0),
        le([[value(2), 1], [{ kind: "view", slot: 1, path: [] }, -1]], -1), { int: { slot: 3 } }];
      const byteWriteFrame = viewBufferWriteFrame(1);
      return { typeParams: [], type: { k: "intersection", span, parts: [
        { ...fn([views, atom("number"), atom("number")], atom("number")),
          effect: frameEffect(byteWriteFrame, { elementWrite: "assign", preservesPublic: true }) },
        ...viewKinds.map(({ type, range, write }): TypeTerm => ({ ...fn([type, atom("number"), atom("number")], atom("number")),
          effect: frameEffect(byteWriteFrame, { elementWrite: write, preservesPublic: true, pre: [...index,
            ...(range === null ? [] : [le([[value(3), -1]], -range[0]), le([[value(3), 1]], range[1])])] }) })),
      ] } };
    },
    // `%TypedArray%.prototype.subarray(begin, end)` (ECMA-262): allocates a
    // view of the same kind over the same underlying `ArrayBuffer` within the
    // empty footprint. Unconditionally accepts optional numbers (clamping as
    // ECMA-262 specifies). When both bounds are safe integers with
    // `0 <= begin <= end <= view(b)` (call positions: 1 the view, 2 `begin`,
    // 3 `end`), neither clamps and the returned view has length `end - begin`
    // (return positions: 0 the result, 2 the view, 3 `begin`, 4 `end`). No
    // buffer disjointness is stated: the result shares `b`'s buffer.
    [byteSubarrayName]: () => {
      const optionalNumber = either(atom("number"), atom("undefined"));
      const value = (slot: number): LinearTerm => ({ kind: "value", slot, path: [] });
      const le = (form: [LinearTerm, number][], bound: number): IndexFact => ({ linear: { fact: { le: { form, bound } } } });
      const boundedEffect = footprintEffect(emptyFootprint, {
        pre: [
          { int: { slot: 2 } },
          { int: { slot: 3 } },
          le([[value(2), -1]], 0),
          le([[value(2), 1], [value(3), -1]], 0),
          le([[value(3), 1], [{ kind: "view", slot: 1, path: [] }, -1]], 0),
        ],
        ensures: [
          le([[{ kind: "view", slot: 0, path: [] }, 1], [value(4), -1], [value(3), 1]], 0),
          le([[{ kind: "view", slot: 0, path: [] }, -1], [value(4), 1], [value(3), -1]], 0),
        ],
      });
      const allViews: TypeTerm[] = [buffer, ...viewKinds.map(v => v.type), views];
      return { typeParams: [], type: { k: "intersection", span, parts: [
        ...allViews.map((type): TypeTerm => ({ ...fn([type, optionalNumber, optionalNumber], type), effect: emptyEffect })),
        ...allViews.map((type): TypeTerm => ({ ...fn([type, atom("number"), atom("number")], type), effect: boundedEffect })),
      ] } };
    },
    // `%TypedArray%.prototype.fill`, `.copyWithin`, and `.set` (ECMA-262), called
    // with the typed array as receiver (`callWithReceiver`): each writes only
    // views over the receiver's backing buffer (`viewBuffer(0)`), and
    // `fill` and `copyWithin` return the receiver (`returnsReceiver: true`).
    [byteFillName]: () => {
      const optionalNumber = either(atom("number"), atom("undefined"));
      const eff = frameEffect(viewBufferWriteFrame(0), { elementWrite: "spines", returnsReceiver: true, preservesPublic: true });
      const allViews: TypeTerm[] = [buffer, ...viewKinds.map(v => v.type), views];
      return { typeParams: [], type: { k: "intersection", span, parts: allViews.map((type): TypeTerm =>
        ({ k: "function", effect: eff, receiver: type, params: [atom("number"), optionalNumber, optionalNumber], rest: null, result: type, span })) } };
    },
    [byteCopyWithinName]: () => {
      const optionalNumber = either(atom("number"), atom("undefined"));
      const eff = frameEffect(viewBufferWriteFrame(0), { elementWrite: "spines", returnsReceiver: true, preservesPublic: true });
      const allViews: TypeTerm[] = [buffer, ...viewKinds.map(v => v.type), views];
      return { typeParams: [], type: { k: "intersection", span, parts: allViews.map((type): TypeTerm =>
        ({ k: "function", effect: eff, receiver: type, params: [atom("number"), atom("number"), optionalNumber], rest: null, result: type, span })) } };
    },
    [byteCopyName]: () => {
      const optionalNumber = either(atom("number"), atom("undefined"));
      const eff = frameEffect(viewBufferWriteFrame(0), { elementWrite: "spines", preservesPublic: true });
      return { typeParams: [], type: { k: "function", effect: eff, receiver: views,
        params: [views, optionalNumber], rest: null, result: atom("undefined"), span } };
    },
    // `typeof X` of a DOM global some hosts define (`GlobalEntry.typeOf`):
    // the lookup of the binding runs no code, no global being a getter of
    // the program's under the untampered-standard-objects policy, and
    // answers `"undefined"` where the host defines none, else the value's
    // `typeof`, an object's or a constructor's.
    [typeOfDocumentName]: () => ({ typeParams: [],
      type: { ...fn([], either(literalOf("undefined"), literalOf("object"))), effect: emptyEffect } }),
    [typeOfNavigatorName]: () => ({ typeParams: [],
      type: { ...fn([], either(literalOf("undefined"), literalOf("object"))), effect: emptyEffect } }),
    [typeOfOffscreenCanvasName]: () => ({ typeParams: [],
      type: { ...fn([], either(literalOf("undefined"), literalOf("function"))), effect: emptyEffect } }),
    // Two signatures: any read, an element or `undefined`; and a read at an
    // index below the length of the array's spine, the element at that
    // index, which a readable spine holds at its element type, a hole only
    // where the element type admits `undefined` (`Types.SpinePresence`). The
    // second states its result the value the spine holds at the index, the
    // present element's or `undefined` at a hole (`IndexFact.element`, at the
    // return's positions: 0 the result, 2 the array, 3 the index): an
    // ordinary array's element read runs no code (DESIGN.md, "Trust surface").
    [elementAtName]: () => {
      const params: TypeTerm[] = [{ k: "array", presence: "readable", readonly: true, element: binder, span }, atom("number")];
      return { typeParams: [{ name: "T", bound: null, resolution: null }],
        type: { k: "intersection", span, parts: [
          { ...fn(params, either(binder, atom("undefined"))), effect: emptyEffect },
          { ...fn(params, binder), effect: footprintEffect(emptyFootprint, { preservesPublic: true, pre: [{ bound: { array: 1, index: 2, strict: true } }],
            ensures: [{ element: { value: 0, array: 2, index: { terms: [[{ kind: "value", slot: 3, path: [] }, 1]], offset: 0 } } }] }) },
        ] } };
    },
  };
  // Each needed name is looked up in a Map, which holds no inherited member.
  const byName = new Map(Object.entries(definitions));
  // A 2D context's getter (`canvasGetters`): it serializes the context's
  // state, runs no code and writes nothing.
  for (const g of canvasGetters)
    byName.set(g.intrinsic, () => ({ typeParams: [], type: { ...fn([canvasContext], g.type), effect: emptyEffect } }));
  // An element's setter (`domSetters`): it changes the element's style
  // attribute or children, host slots, and answers the value.
  for (const s of domSetters)
    byName.set(s.intrinsic, () => ({ typeParams: [], type: { ...fn([s.receiver, s.value], s.value), effect: emptyEffect } }));
  // A 2D context's setter (`canvasSetters`): Web IDL converts the value,
  // a string, to a DOMString, which runs no code, and the setter changes
  // the context's state alone, which the model holds no location of. It
  // answers the value, the value the assignment is.
  for (const s of canvasSetters)
    byName.set(s.intrinsic, () => ({ typeParams: [], type: { ...fn([canvasContext, s.value], s.value), effect: emptyEffect } }));
  const names = [...needed];
  const made: { name: string; typeParams: SourceTypeParameter<TypeTerm>[]; type: TypeTerm }[] = [];
  for (const name of names) {
    const make = byName.get(name) ?? (name.startsWith(freezePrefix) ? () => freezeIntrinsic(name) : undefined);
    if (!make) throw Error(`no intrinsic ${name}`);
    const { typeParams, type } = make();
    checkTrust(name, name.startsWith(freezePrefix) ? withinB("ECMA-262 sec-object.freeze", throwBound(signatureEffects(type))) : intrinsicTrust.get(name),
      signatureEffects(type));
    made.push({ name, typeParams, type });
  }
  return made;
}
