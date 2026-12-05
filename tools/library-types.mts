/** Node's and the standard library's types a client may name whose values
 * the reader states instead of reading their declarations: a reviewed overlay
 * of type names (SOURCE-CONTRACTS.md, "Stated library types"), as
 * `library-modules.mts` states Node's module functions. An entry names the
 * type's declaration parts, each by where it comes from and its heading
 * exactly as reviewed, so a changed or added part is refused and reviewed
 * again, and states the type the host's values of that name meet, at the
 * members the overlay states: a definition of its own, which every reference
 * to the name denotes and which the module and global entries returning such
 * values name. The pin is of the headings alone: the statement is audited
 * against the host's code, which the declarations' bodies do not describe.
 * The declarations are not read, so the types they name (`ArrayBufferLike`,
 * `ImplicitArrayBuffer`) are not collected. */
import type { DeclarationIdentity, ExactElementWrite, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import { emptyEffect, emptyFootprint, footprintEffect, frameEffect, ordinaryEffect, viewWriteFrame } from "./type-graph.mts";
import type { CallEffect, ViewFormat } from "./type-graph.mts";
import { checkStatedTrust, storesOther, withinB, type BuiltinTrust } from "./builtin-trust.mts";

export type TypeEntry = {
  /** The type's name, as a client writes it: `Buffer`. */
  name: string;
  /** Every declaration part TypeScript binds the name to as a type, merged
   * ones included: where it comes from, as `declarationOrigin` names it
   * (`library`, `@types/node`), and its heading, the text before its body,
   * white space collapsed, exactly as reviewed. A value the name also
   * declares (`var Buffer`) is the name's other meaning, read as a global. */
  parts: { origin: string; heading: string }[];
  /** The type the host's values of the name meet. */
  definition: TypeDefinition;
  /** A view of bytes: an element read at a number and a read of `length` of
   * a value TypeScript types at the name are `%ByteAt%` and `%ByteLength%`. */
  view?: "bytes";
  /** The type arguments TypeScript must give the name, where its
   * declaration takes any, when it types a value from its context, for a
   * statement that holds at these alone (a `Dirent`'s names are strings at
   * `Dirent<string>`); absent, it holds at every argument. */
  arguments?: TypeTerm[];
};

type AtomName = Extract<TypeTerm, { k: "atom" }>["name"];
type Field = Extract<TypeTerm, { k: "object" }>["fields"][number];
const at: [number, number] = [0, 0];
const atom = (name: AtomName): TypeTerm => ({ k: "atom", name, span: at });
const text = (value: string): TypeTerm => ({ k: "literal", name: "string", text: value, span: at });
const union = (...parts: TypeTerm[]): TypeTerm => ({ k: "union", parts, span: at });
const field = (name: string, type: TypeTerm, readonly: boolean = true): Field => ({ name, optional: false, readonly, type, span: at });
/** A method of the value's prototype: its receiver the value. */
const method = (params: TypeTerm[], result: TypeTerm, effect: CallEffect = ordinaryEffect, receiver: TypeTerm = { k: "self", span: at }): TypeTerm =>
  ({ k: "function", effect, receiver, params, rest: null, result, span: at });
const identity = (name: string): DeclarationIdentity => ({ module: "tscert/node", name, span: at });
const named = (id: DeclarationIdentity): TypeTerm =>
  ({ k: "reference", args: [], span: at, reference: { name: id.name, span: at, arguments: [], target: id } });
const definitionOf = (id: DeclarationIdentity, expression: TypeTerm): TypeDefinition =>
  ({ declaration: id, parameters: [], bases: [], expression });

/** A view of bytes: a `Uint8Array`, a `Uint16Array`, an `Int32Array`, a
 * `Float64Array`, or a `Buffer`, a typed array (ECMA-262, "TypedArray
 * Objects"; the note *Tolerant frames*, §2), whose elements are numbers of
 * its format (a `Float64Array`'s any double, `NaN` included),
 *
 *     type Uint8Array = view "uint8" {
 *       fill(value: number, start?: number, end?: number): Uint8Array;
 *       copyWithin(target: number, start: number, end?: number): Uint8Array;
 *       set(source: Uint8Array, offset?: number): undefined;
 *       subarray(begin: number, end?: number): Uint8Array };
 *
 * The declaration's `view` field is the explicit representation boundary
 * (parity-interfaces I3): the type is the typed arrays of that format, values
 * a view descriptor makes typed arrays, naming their view spine, format and
 * fixed length (Lean's `CallCode.view`, `Clause.view`), and no field or
 * signature shape makes one. Each standard name denotes a type of its own,
 * its format by `viewKinds`: `Uint8Array` and `Buffer` at "uint8",
 * `Uint16Array`, `Int32Array` and `Float64Array` at "uint16", "int32" and
 * "float64", each with the members below, its own type for `self`; `views`
 * is their union. Its elements and its `length` are read through `%ByteAt%`
 * and `%ByteLength%`, and an element written through `%ByteSet%`
 * (`intrinsics.mts`), which the parser writes for an element read or write at
 * a number and a read of `length` of a value TypeScript types as a view: the
 * host's [[Get]] and [[Set]] of an integer-indexed exotic object at a
 * canonical numeric key, which never read the prototype chain, and
 * `%TypedArray%.prototype`'s `length` getter. A typed array's elements are
 * its view spine's cells, which only those intrinsics' and the methods'
 * contracts read and write: a typed array refuses the operations copying its
 * own properties or exposing their values, `Object.keys` and `Object.hasOwn`
 * answer strings and Booleans no type tells, and no record type admits one.
 *
 * The methods are `%TypedArray%.prototype`'s (ECMA-262, "Properties of the
 * %TypedArray% Prototype Object"), each called at numbers and views alone:
 * ToNumber and ToIntegerOrInfinity of a number run no code, `set` of a view
 * copies by SetTypedArrayFromTypedArray, which runs none, and `subarray`'s
 * TypedArraySpeciesCreate reads the view's `constructor` and its
 * `Symbol.species`, the standard constructor and `%TypedArray%`'s getter
 * under the host assumption below, and constructs a fresh view over the
 * same memory. `fill` and `copyWithin` return the receiver. Each writes the
 * view's elements alone. `fill`, `copyWithin` and `subarray` clamp each
 * index to the view's bounds, a negative one counted from the end, and
 * throw no `RangeError`; `set` throws a `RangeError`, writing nothing,
 * where its offset is negative or the source does not fit from it. None
 * states a guarantee of a throw (no `onThrow`). `fill`, `copyWithin` and
 * `set` replace the written entries of the view spine of every typed array
 * over the written bytes by fresh cells holding what each now reads there,
 * within the frame `viewWriteFrame`: every location but a view spine keeps
 * its contents, and each view spine keeps its format and length, every cell
 * it newly lists fresh, the effect `{all-views: grow}` of a write through a
 * typed array on a normal return (`elementWrite`,
 * `Kinds.ViewWrite.frame_iff`): `fill` and `copyWithin` at numbers, `set`
 * from a typed array at a number;
 * `subarray` allocates its typed array, within the empty footprint. `map`,
 * `filter`, `slice` and the other members, a species constructor's or a
 * callback's, are not stated. */
const bytesIdentity = identity("Uint8Array");
export const bytes: TypeTerm = named(bytesIdentity);
const uint16Identity = identity("Uint16Array");
const int32Identity = identity("Int32Array");
const float64Identity = identity("Float64Array");
export const uint16: TypeTerm = named(uint16Identity);
export const int32: TypeTerm = named(int32Identity);
export const float64: TypeTerm = named(float64Identity);
/** Every view of bytes, of any element type. */
export const views: TypeTerm = { k: "union", parts: [bytes, uint16, int32, float64], span: at };
const optionalNumber = union(atom("number"), atom("undefined"));
/** What a write of a view's elements changes: the view spines of the typed
 * arrays over the written bytes, each entry it writes a fresh location
 * (`%ByteSet%`, `intrinsics.mts`). */
const elementsWritten: CallEffect = frameEffect(viewWriteFrame, { elementWrite: "spines" });
/** The members of `%TypedArray%.prototype` a view states, each returning
 * `self` where it returns the receiver or a view of its kind. */
const viewMethods = (self: TypeTerm): Field[] => [
  field("fill", method([atom("number"), optionalNumber, optionalNumber], self, elementsWritten)),
  field("copyWithin", method([atom("number"), atom("number"), optionalNumber], self, elementsWritten)),
  field("set", method([views, optionalNumber], atom("undefined"), elementsWritten)),
  field("subarray", method([atom("number"), optionalNumber], self, emptyEffect))];
/** A typed array's type: its format and its methods. Its length is its
 * descriptor's, fixed for the typed array's life, every typed array viewing
 * a fixed-size `ArrayBuffer` that is never detached (DESIGN.md, "Trust
 * surface"). */
const viewDefinition = (id: DeclarationIdentity, self: TypeTerm, format: ViewFormat): TypeDefinition =>
  definitionOf(id, { k: "object", fields: viewMethods(self), stringIndex: null, calls: [], view: format, span: at });
const bytesDefinition = viewDefinition(bytesIdentity, bytes, "uint8");
const uint16Definition = viewDefinition(uint16Identity, uint16, "uint16");
const int32Definition = viewDefinition(int32Identity, int32, "int32");
const float64Definition = viewDefinition(float64Identity, float64, "float64");
/** The definitions of the views of bytes, each naming the others (`set`). */
export const viewDefinitions: readonly TypeDefinition[] = [bytesDefinition, uint16Definition, int32Definition, float64Definition];
/** A view's element type, by its standard name: the safe integers within
 * its range (`%ByteSet%`'s exact signature), `null` for every safe integer,
 * and its exact element write (`CallEffects.ElementKind`). */
export const viewKinds: readonly { name: string; type: TypeTerm; range: [number, number] | null; write: ExactElementWrite }[] = [
  { name: "Uint8Array", type: bytes, range: [0, 255], write: "exactUint8" },
  { name: "Uint16Array", type: uint16, range: [0, 65535], write: "exactUint16" },
  { name: "Int32Array", type: int32, range: [-2147483648, 2147483647], write: "exactInt32" },
  { name: "Float64Array", type: float64, range: null, write: "exactFloat64" }];

/** The standard library's `ArrayBuffer` (ECMA-262 §25.1, "ArrayBuffer
 * Objects"): a fixed-size byte buffer whose `byteLength` getter returns its
 * length in bytes (a number, `0` if detached), running no client code and
 * writing nothing. `slice`, `resize`, and `transfer` are not stated. */
const arrayBufferIdentity = identity("ArrayBuffer");
export const arrayBuffer: TypeTerm = named(arrayBufferIdentity);
const arrayBufferDefinition: TypeDefinition = definitionOf(arrayBufferIdentity,
  { k: "object", stringIndex: null, calls: [], host: "js:array-buffer", span: at,
    fields: [field("byteLength", atom("number"))] });

/** A freshly allocated `ArrayBuffer` constructed directly as the buffer
 * argument of an unescaped `DataView` (`%NewPrivateBuffer%`): no other code
 * or typed array holds a reference to it. */
const privateArrayBufferIdentity = identity("PrivateArrayBuffer");
export const privateArrayBuffer: TypeTerm = named(privateArrayBufferIdentity);
const privateArrayBufferDefinition: TypeDefinition = definitionOf(privateArrayBufferIdentity,
  { k: "object", stringIndex: null, calls: [], host: "js:private-array-buffer", span: at,
    fields: [field("byteLength", atom("number"))] });

/** The standard `DataView.prototype` methods (ECMA-262 §25.3.4):
 * - each `get*` runs `GetViewValue` (`ToIndex` on `byteOffset`, `ToBoolean`
 *   on `littleEndian`, throwing `TypeError` on a non-DataView or detached
 *   buffer and `RangeError` out of bounds): no client code runs and nothing
 *   is written (`emptyEffect`);
 * - each `set*` runs `SetViewValue` (`ToIndex` on `byteOffset`, `ToNumber` or
 *   `ToBigInt` on `value`, `ToBoolean` on `littleEndian`, throwing `TypeError`
 *   or `RangeError` before writing): no client code runs, and on a general
 *   `DataView`, whose underlying `ArrayBuffer` may also back a typed array,
 *   the write may change typed-array view spines (`elementsWritten`, i.e.,
 *   `{ views: grow }`). On a `PrivateDataView` over a fresh, unescaped
 *   `ArrayBuffer`, no typed array can view its bytes, so `set*` writes only
 *   the private buffer (`emptyEffect`).
 * `.buffer` is not stated, so verified code cannot alias a `DataView`'s
 * underlying `ArrayBuffer`. */
const optionalBoolean = union(atom("boolean"), atom("undefined"));
type DataViewMethodSpec = {
  readonly name: string;
  readonly kind: "get" | "set";
  readonly value: "number" | "bigint";
  readonly endian: boolean;
  readonly spec: string;
};
const dataViewMethodSpecs: readonly DataViewMethodSpec[] = [
  { name: "getInt8", kind: "get", value: "number", endian: false, spec: "ECMA-262 sec-dataview.prototype.getint8" },
  { name: "getUint8", kind: "get", value: "number", endian: false, spec: "ECMA-262 sec-dataview.prototype.getuint8" },
  { name: "getInt16", kind: "get", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.getint16" },
  { name: "getUint16", kind: "get", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.getuint16" },
  { name: "getInt32", kind: "get", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.getint32" },
  { name: "getUint32", kind: "get", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.getuint32" },
  { name: "getFloat32", kind: "get", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.getfloat32" },
  { name: "getFloat64", kind: "get", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.getfloat64" },
  { name: "getBigInt64", kind: "get", value: "bigint", endian: true, spec: "ECMA-262 sec-dataview.prototype.getbigint64" },
  { name: "getBigUint64", kind: "get", value: "bigint", endian: true, spec: "ECMA-262 sec-dataview.prototype.getbiguint64" },
  { name: "setInt8", kind: "set", value: "number", endian: false, spec: "ECMA-262 sec-dataview.prototype.setint8" },
  { name: "setUint8", kind: "set", value: "number", endian: false, spec: "ECMA-262 sec-dataview.prototype.setuint8" },
  { name: "setInt16", kind: "set", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.setint16" },
  { name: "setUint16", kind: "set", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.setuint16" },
  { name: "setInt32", kind: "set", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.setint32" },
  { name: "setUint32", kind: "set", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.setuint32" },
  { name: "setFloat32", kind: "set", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.setfloat32" },
  { name: "setFloat64", kind: "set", value: "number", endian: true, spec: "ECMA-262 sec-dataview.prototype.setfloat64" },
  { name: "setBigInt64", kind: "set", value: "bigint", endian: true, spec: "ECMA-262 sec-dataview.prototype.setbigint64" },
  { name: "setBigUint64", kind: "set", value: "bigint", endian: true, spec: "ECMA-262 sec-dataview.prototype.setbiguint64" },
];
export const dataViewMethodNames: readonly string[] = dataViewMethodSpecs.map(m => m.name);
export const dataViewPropertyNames: readonly string[] = ["byteLength", "byteOffset"];
const dataViewFields = (writeEffect: CallEffect): Field[] => [
  field("byteLength", atom("number")),
  field("byteOffset", atom("number")),
  ...dataViewMethodSpecs.map(m =>
    m.kind === "get"
      ? field(m.name, method(m.endian ? [atom("number"), optionalBoolean] : [atom("number")], atom(m.value), emptyEffect))
      : field(m.name, method(m.endian ? [atom("number"), atom(m.value), optionalBoolean] : [atom("number"), atom(m.value)],
          atom("undefined"), writeEffect))),
];
const dataViewIdentity = identity("DataView");
export const dataView: TypeTerm = named(dataViewIdentity);
const dataViewDefinition: TypeDefinition = definitionOf(dataViewIdentity,
  { k: "object", stringIndex: null, calls: [], host: "js:data-view", span: at,
    fields: dataViewFields(elementsWritten) });

const privateDataViewIdentity = identity("PrivateDataView");
export const privateDataView: TypeTerm = named(privateDataViewIdentity);
const privateDataViewDefinition: TypeDefinition = definitionOf(privateDataViewIdentity,
  { k: "object", stringIndex: null, calls: [], host: "js:private-data-view", span: at,
    fields: dataViewFields(emptyEffect) });

/** A `Buffer`, a view of bytes with the methods of `Buffer.prototype` the
 * overlay states (Node 26.13.0's `lib/buffer.js`),
 *
 *     type Buffer = view "uint8" { toString(encoding: "utf8"): string;
 *       fill(value: number, offset?: number, end?: number): Buffer;
 *       copyWithin(target: number, start: number, end?: number): Buffer;
 *       set(source: Uint8Array, offset?: number): undefined;
 *       subarray(start: number, end?: number): Buffer };
 *
 * `toString("utf8")` reads the view's length from its internal slot and
 * decodes through the binding's `utf8Slice`, and `subarray(start, end)`
 * reads the length from the slot, `this.buffer` and `this.byteOffset`, clamps its integers and constructs a `FastBuffer` over
 * the same memory: a fresh `Buffer`. `fill` of a number validates its
 * offsets as integers within the view, throwing otherwise, reads
 * `this.length` and the byte length, and calls the realm's
 * `%TypedArray%.prototype.fill` captured at startup; it returns the
 * receiver. `copyWithin` and `set` are `%TypedArray%.prototype`'s, as for
 * any view. Under the host assumption that these members are the host's
 * own (SOURCE-CONTRACTS.md, "Stated library types"), none runs code of the
 * client's, and none writes a location the model holds but the element
 * spines `fill`, `copyWithin` and `set` write, as a view's. A `Buffer` is a
 * `Uint8Array`: a typed array of its format with its methods and more. */
const bufferIdentity = identity("Buffer");
export const buffer: TypeTerm = named(bufferIdentity);
export const bufferDefinition: TypeDefinition = definitionOf(bufferIdentity,
  { k: "object", stringIndex: null, calls: [], view: "uint8", span: at, fields: [
    field("toString", method([text("utf8")], atom("string"), emptyEffect)), ...viewMethods(buffer)] });

/** The tests a `Stats`, a `BigIntStats` and a `Dirent` dispatch through a
 * prototype other code may change: each `() => unknown`, its effect
 * unrestricted. */
const tests: Field[] = ["isFile", "isDirectory", "isBlockDevice", "isCharacterDevice", "isSymbolicLink", "isFIFO",
  "isSocket"].map(name => field(name, method([], atom("unknown"))));

/** What `statSync(path, { bigint: true })` returns (Node 26.13.0's
 * `lib/internal/fs/utils.js`): `StatsBase` and `BigIntStats` assign the
 * eighteen bigints, which become own writable data properties under the
 * host assumption that a `BigIntStats` keeps its audited prototype chain, as
 * a `Stats` does (SOURCE-CONTRACTS.md, "Library modules"),
 *
 *     type BigIntStats = { dev, mode, …, birthtimeNs: bigint; isFile(): unknown; … };
 */
const bigIntStatsIdentity = identity("BigIntStats");
export const bigIntStats: TypeTerm = named(bigIntStatsIdentity);
const bigIntStatsDefinition = definitionOf(bigIntStatsIdentity, { k: "object", stringIndex: null, calls: [], span: at,
  fields: [...["dev", "mode", "nlink", "uid", "gid", "rdev", "blksize", "ino", "size", "blocks", "atimeMs", "mtimeMs",
    "ctimeMs", "birthtimeMs", "atimeNs", "mtimeNs", "ctimeNs", "birthtimeNs"].map(name => field(name, atom("bigint"), false)),
  ...tests] });

/** An entry `readdirSync(path, { withFileTypes: true })` lists: a `Dirent`,
 * or a `DirentFromStats`, owning `name` and `parentPath`, writable strings
 * (SOURCE-CONTRACTS.md, "Library modules"),
 *
 *     type Dirent = { name: string; parentPath: string; isFile(): unknown; … };
 */
const direntIdentity = identity("Dirent");
export const dirent: TypeTerm = named(direntIdentity);
const direntDefinition = definitionOf(direntIdentity, { k: "object", stringIndex: null, calls: [], span: at,
  fields: [field("name", atom("string"), false), field("parentPath", atom("string"), false), ...tests] });

/** What `new TextDecoder(label, options)` constructs (Node 26.13.0's
 * `lib/internal/encoding.js`),
 *
 *     type TextDecoder = { decode(input: Uint8Array): string };
 *
 * `decode` is `TextDecoder.prototype`'s method, under the host assumption
 * that it is Node's own data property throughout execution and that no
 * decoder owns a `decode` (SOURCE-CONTRACTS.md, "Node's `Buffer` and
 * `TextDecoder`"). It reads the decoder's state
 * through symbol-keyed properties, on which other code may install a getter:
 * it states no effect. A view of bytes it
 * decodes to a string; a malformed one, at `fatal: true`, throws. */
const textDecoderIdentity = identity("TextDecoder");
export const textDecoder: TypeTerm = named(textDecoderIdentity);
export const textDecoderDefinition: TypeDefinition = definitionOf(textDecoderIdentity,
  { k: "object", stringIndex: null, calls: [], span: at, fields: [field("decode", method([bytes], atom("string")))] });

/** The marker of a WHATWG URL: a host object (HOST-FAMILIES.md, "Host
 * objects"), as a view of bytes is. */
export const urlMarker = "node:url";

/** An opaque host URL. Property reads can invoke own getters or serialize
 * externally aliased search parameters; this view admits no member access. */
const urlIdentity = identity("URL");
export const url: TypeTerm = named(urlIdentity);
const urlDefinition: TypeDefinition = definitionOf(urlIdentity,
  { k: "object", stringIndex: null, calls: [], host: urlMarker, span: at,
    fields: [] });

/** A segment `Intl.Segments`' iterator yields (ECMA-402,
 * CreateSegmentDataObject): a fresh ordinary object, `Object.prototype` its
 * prototype, owning `segment`, `index` and `input` as data properties, and
 * `isWordLike` where the segmenter's granularity is `"word"`,
 *
 *     type SegmentData = { segment: string; index: number; input: string; isWordLike?: boolean };
 */
const segmentDataIdentity = identity("SegmentData");
export const segmentData: TypeTerm = named(segmentDataIdentity);
const segmentDataDefinition = definitionOf(segmentDataIdentity, { k: "object", stringIndex: null, calls: [], span: at,
  fields: [field("segment", atom("string"), false), field("index", atom("number"), false), field("input", atom("string"), false),
    { name: "isWordLike", optional: true, readonly: false, type: atom("boolean"), span: at }] });

/** The marker of an `Intl.Segments`: a host object (HOST-FAMILIES.md, "Host
 * objects"), as a view of bytes is. */
export const segmentsMarker = "intl:segments";

/** What `Intl.Segmenter.prototype.segment` returns (ECMA-402,
 * CreateSegmentsObject): a fresh object of `%IntlSegmentsPrototype%`
 * holding the segmenter and the string in internal slots,
 *
 *     type Segments = host "intl:segments" {};
 *
 * A `for...of` over one steps `%Iterate:Segments%` (`intrinsics.mts`),
 * yielding `SegmentData`. It states no member: `containing` is not read. */
const segmentsIdentity = identity("Segments");
export const segments: TypeTerm = named(segmentsIdentity);
export const segmentsDefinition: TypeDefinition = definitionOf(segmentsIdentity,
  { k: "object", stringIndex: null, calls: [], host: segmentsMarker, span: at, fields: [] });

/** The marker of an `Intl.Segmenter`: a host object (HOST-FAMILIES.md,
 * "Host objects"), as a view of bytes is. */
export const segmenterMarker = "intl:segmenter";

/** What `new Intl.Segmenter(locales, options)` constructs (ECMA-402,
 * "Segmenter Objects"),
 *
 *     type Segmenter = host "intl:segmenter" { segment(input: string): Segments };
 *
 * `segment` is `%IntlSegmenterPrototype%`'s method: it checks the
 * receiver's `[[SegmenterLocale]]` slot, throwing a `TypeError` where it
 * has none, converts a string by ToString, its own value, and allocates a
 * `Segments` over the segmenter and the string, running no code and writing
 * no location it did not allocate. `resolvedOptions` is not stated. */
const freshPublicObjectEffect = footprintEffect(emptyFootprint, { freshObject: true, preservesPublic: true });
const freshPublicElementEffect = footprintEffect(emptyFootprint, { freshObject: true, preservesPublic: true, publicResult: true });
const emptyPublicEffect = footprintEffect(emptyFootprint, { preservesPublic: true });
const segmenterIdentity = identity("Segmenter");
export const segmenter: TypeTerm = named(segmenterIdentity);
export const segmenterDefinition: TypeDefinition = definitionOf(segmenterIdentity,
  { k: "object", stringIndex: null, calls: [], host: segmenterMarker, span: at,
    fields: [field("segment", method([atom("string")], segments, freshPublicObjectEffect, segmenter))] });

/** The DOM's host objects a client measures text with (SOURCE-CONTRACTS.md,
 * "The DOM's canvas, document and navigator"), each a platform object of
 * the HTML standard whose stated members are attributes, getters on its
 * interface's prototype, and operations, data properties there: the
 * members a client reads or calls, at the types the standard gives them,
 * and no other. Each is a host object (HOST-FAMILIES.md, "Host objects"):
 * no allocation of the program meets its type, and the steps that copy or
 * expose an object's own properties refuse it. */
const domIdentity = (name: string): DeclarationIdentity => ({ module: "tscert/dom", name, span: at });

/** The marker of a `TextMetrics`. */
export const textMetricsMarker = "dom:text-metrics";
/** What `measureText` returns (HTML, "Drawing text to the bitmap"): a fresh
 * `TextMetrics`, whose attributes are numbers the call computed,
 *
 *     type TextMetrics = host "dom:text-metrics" {
 *       readonly width: number;
 *       readonly actualBoundingBoxLeft: number;
 *       readonly actualBoundingBoxRight: number };
 *
 * each getter returning the value it holds, which nothing changes. */
const textMetricsIdentity = domIdentity("TextMetrics");
export const textMetrics: TypeTerm = named(textMetricsIdentity);
const textMetricsDefinition = definitionOf(textMetricsIdentity, { k: "object", stringIndex: null, calls: [],
  host: textMetricsMarker, span: at, fields: ["width", "actualBoundingBoxLeft", "actualBoundingBoxRight"]
    .map(name => field(name, atom("number"))) });

/** The marker of a 2D context, a `CanvasRenderingContext2D` or an
 * `OffscreenCanvasRenderingContext2D`. */
export const canvasContextMarker = "dom:canvas-2d";
/** A 2D context, of a canvas element or of an `OffscreenCanvas` (HTML,
 * "The 2D rendering context"): the two interfaces share
 * `CanvasTextDrawingStyles` and `CanvasText`, the member stated,
 *
 *     type CanvasRenderingContext2D = host "dom:canvas-2d" { measureText(text: string): TextMetrics };
 *
 * `measureText(text)` converts `text` by Web IDL's DOMString, which runs no
 * code on a string, shapes it under the context's current state and returns
 * a fresh `TextMetrics`: it writes no location the model holds, within the
 * empty footprint. The context's text drawing state is the host's, which
 * the model holds no location of: a read of an attribute the context
 * states a getter for (`canvasGetters`) and a write of one it states a
 * setter for (`canvasSetters`) are calls of their intrinsics, as an
 * element of a view of bytes is read and written. Any other member, read or
 * written, is refused. */
const canvasContextIdentity = domIdentity("CanvasRenderingContext2D");
export const canvasContext: TypeTerm = named(canvasContextIdentity);
const canvasContextDefinition = definitionOf(canvasContextIdentity, { k: "object", stringIndex: null, calls: [],
  host: canvasContextMarker, span: at, fields: [field("measureText", method([atom("string")], textMetrics, freshPublicObjectEffect, canvasContext))] });

/** A context's getters a client reads (HTML, `CanvasTextDrawingStyles`),
 * each `o.k` of a value TypeScript types as 2D contexts only, written by the
 * parser as a call of its intrinsic `%CanvasGet:k%(o)` (`intrinsics.mts`):
 * `font` serializes the context's current font, a string, and
 * `letterSpacing` its letter spacing, a string, or `undefined` in a host
 * that predates the attribute (Safari before 18), where no object of the
 * context's chain holds the key. Each runs no code and writes nothing. */
export const canvasGetters: readonly { member: string; type: TypeTerm; intrinsic: string }[] = [
  { member: "font", type: atom("string") },
  { member: "letterSpacing", type: union(atom("string"), atom("undefined")) },
].map(g => ({ ...g, intrinsic: `%CanvasGet:${g.member}%` }));

/** A context's setters a client writes (HTML, `CanvasTextDrawingStyles`),
 * each `o.k = v` of a value TypeScript types as 2D contexts only, an
 * intersection with one among them (as `"lang" in o` narrows it), written
 * by the parser as a call of its intrinsic `%CanvasSet:k%(o, v)`, at the
 * type of the values it takes (`intrinsics.mts`): Web IDL converts `v` to a
 * DOMString, which runs no code on a string, and the setter parses it and
 * sets the context's state, ignoring a value it does not parse (a font, a
 * letter spacing) or one no enumeration value names; in a host that
 * predates the attribute, the assignment creates an own data property of
 * the context at `v`, which no stated member reads. It changes the
 * context's state alone, which the model holds no location of, and runs no
 * other code. */
export const canvasSetters: readonly { member: string; value: TypeTerm; intrinsic: string }[] = [
  { member: "font", value: atom("string") },
  { member: "letterSpacing", value: atom("string") },
  { member: "lang", value: atom("string") },
  { member: "fontKerning", value: union(text("auto"), text("normal"), text("none")) },
  { member: "textRendering", value: union(text("auto"), text("optimizeSpeed"), text("optimizeLegibility"),
    text("geometricPrecision")) },
].map(s => ({ ...s, intrinsic: `%CanvasSet:${s.member}%` }));

/** A canvas a 2D context is made from, an `OffscreenCanvas` or a canvas
 * element (HTML, "The canvas element", "The OffscreenCanvas interface"),
 *
 *     type Canvas = host "dom:canvas" { getContext(id: "2d"): CanvasRenderingContext2D | null };
 *
 * `getContext("2d")` makes the canvas's 2D context the first time, returns
 * it at every later call, and returns `null` where the canvas has a context
 * of another kind: it runs no code and writes only the canvas's own slots,
 * which the model holds no location of, within the empty footprint. A
 * canvas element made in a document that is not an HTML document is an
 * `Element` in no namespace, which has no `getContext`: the call throws a
 * `TypeError`, an outcome. */
export const canvasMarker = "dom:canvas";
const canvasIdentity = domIdentity("OffscreenCanvas");
export const canvas: TypeTerm = named(canvasIdentity);
const canvasDefinition = definitionOf(canvasIdentity, { k: "object", stringIndex: null, calls: [],
  host: canvasMarker, span: at, fields: [
    field("getContext", method([text("2d")], union(canvasContext, atom("null")), emptyPublicEffect, canvas))] });

/** An element (DOM, "Interface Element"), at the member a client reads of
 * any element, its root among them,
 *
 *     type Element = host "dom:element" { readonly lang: string | undefined };
 *
 * `lang` is `HTMLElement`'s attribute, the getter reflecting the content
 * attribute, a string; an element of another namespace (an SVG document's
 * root) has none on its chain and reads `undefined`. `appendChild` and
 * `removeChild` change the tree and `getBoundingClientRect` lays it out,
 * running no code of the program's, which defines no custom element: the
 * empty footprint, under the trust surface's assumption that no custom
 * element or legacy mutation-event listener of the page reaches the
 * program (SOURCE-CONTRACTS.md, "The DOM's canvas, document and
 * navigator"). HTML elements additionally expose their inline style. */
export const elementMarker = "dom:element";
const elementIdentity = domIdentity("Element");
export const element: TypeTerm = named(elementIdentity);
const rectangleIdentity = domIdentity("DOMRect");
const rectangle: TypeTerm = named(rectangleIdentity);
const rectangleDefinition = definitionOf(rectangleIdentity, { k: "object", stringIndex: null, calls: [],
  host: "dom:rectangle", span: at, fields: [field("width", atom("number"))] });
const elementDefinition = definitionOf(elementIdentity, { k: "object", stringIndex: null, calls: [],
  host: elementMarker, span: at, fields: [field("lang", union(atom("string"), atom("undefined"))),
    field("appendChild", method([element], element, emptyEffect)),
    field("removeChild", method([element], element, emptyEffect)),
    field("getBoundingClientRect", method([], rectangle, freshPublicObjectEffect, element))] });

/** Browser inline declarations and rectangles. `setProperty` changes the
 * element's style attribute, a host slot, running no code of the program's:
 * the empty footprint on normal return, as for the tree operations. */
const inlineStyleIdentity = domIdentity("InlineStyle");
export const inlineStyle: TypeTerm = named(inlineStyleIdentity);
const inlineStyleDefinition = definitionOf(inlineStyleIdentity, { k: "object", stringIndex: null, calls: [],
  host: "dom:inline-style", span: at, fields: [
    field("setProperty", method([atom("string"), atom("string"), union(atom("string"), atom("undefined"))], atom("undefined"),
      emptyEffect))] });
const htmlElementIdentity = domIdentity("HTMLElement");
export const htmlElement: TypeTerm = named(htmlElementIdentity);
const htmlElementDefinition = definitionOf(htmlElementIdentity, { k: "intersection", span: at, parts: [element,
  { k: "object", stringIndex: null, calls: [], span: at, fields: [field("style", inlineStyle)] }] });

// createElement has no HTML namespace in a non-HTML document. Such an element
// has no inline style; the client checks this optional member before writing it.
const spanElementIdentity = domIdentity("CreatedSpan");
const spanElement: TypeTerm = named(spanElementIdentity);
const spanElementDefinition = definitionOf(spanElementIdentity, { k: "intersection", span: at, parts: [element,
  { k: "object", stringIndex: null, calls: [], span: at,
    fields: [field("style", union(inlineStyle, atom("undefined")))] }] });

/** Accessor assignments execute a host operation and return the assigned
 * value, changing the element's style attribute or children, host slots:
 * the empty footprint on normal return, as for the tree operations.
 * CSSStyleDeclaration annotations remain the readonly computed-style view;
 * the cssText operation additionally requires the inline-style host marker. */
export const domSetters: readonly { member: string; value: TypeTerm; receiver: TypeTerm; intrinsic: string }[] = [
  { member: "cssText", value: atom("string"), receiver: inlineStyle, intrinsic: "%DOMSet:cssText%" },
  { member: "textContent", value: union(atom("string"), atom("null")), receiver: element, intrinsic: "%DOMSet:textContent%" },
];

/** A formatter `new Intl.DateTimeFormat()` makes (SOURCE-CONTRACTS.md,
 * "Formatter locale"), at `resolvedOptions`, which creates a fresh object of
 * the formatter's slots by `CreateDataPropertyOrThrow`, running no code: the
 * empty footprint. */
const dateTimeFormatIdentity = { module: "tscert/intl", name: "DateTimeFormat", span: at };
export const dateTimeFormat: TypeTerm = named(dateTimeFormatIdentity);
const dateTimeFormatDefinition = definitionOf(dateTimeFormatIdentity, { k: "object", stringIndex: null, calls: [],
  host: "intl:date-time-format", span: at, fields: [field("resolvedOptions", method([], {
    k: "object", stringIndex: null, calls: [], span: at, fields: [field("locale", atom("string"))] }, emptyEffect))] });

/** What `getComputedStyle(element)` returns (CSSOM, "Extensions to the
 * Window interface"): the element's resolved style, a `CSSStyleDeclaration`
 * whose readonly flag is set, at the member a client reads,
 *
 *     type ComputedStyle = host "dom:computed-style" { readonly width: string };
 *
 * `width` is `CSSStyleProperties`'s getter, the resolved value of the
 * property serialized, a string: a length in `px` where the element has a
 * box, its computed value, `auto`, where it has none. */
export const computedStyleMarker = "dom:computed-style";
const computedStyleIdentity = domIdentity("CSSStyleDeclaration");
export const computedStyle: TypeTerm = named(computedStyleIdentity);
const computedStyleDefinition = definitionOf(computedStyleIdentity, { k: "object", stringIndex: null, calls: [],
  host: computedStyleMarker, span: at, fields: [field("width", atom("string"))] });

/** The global `document` (HTML, `Window`'s `[LegacyUnforgeable] readonly
 * attribute Document document`), at the members a client reads,
 *
 *     type Document = host "dom:document" {
 *       readonly documentElement: Element | null;
 *       readonly body: HTMLElement | null; readonly head: HTMLElement | null;
 *       createElement(localName: "canvas"): Canvas;
 *       createElement(localName: "span"): CreatedSpan };
 *
 * `documentElement` is the getter answering the document's root element,
 * `null` in a document with none. `createElement("canvas")` makes a fresh
 * canvas element and `createElement("span")` a fresh span: neither name is a
 * valid custom element name, so no constructor runs, and each writes nothing
 * the model holds, within the empty footprint. */
export const documentMarker = "dom:document";
const documentIdentity = domIdentity("Document");
export const documentType: TypeTerm = named(documentIdentity);
const documentDefinition = definitionOf(documentIdentity, { k: "object", stringIndex: null, calls: [],
  host: documentMarker, span: at, fields: [field("documentElement", union(element, atom("null"))),
    field("body", union(htmlElement, atom("null"))), field("head", union(htmlElement, atom("null"))),
    field("createElement", { k: "intersection", span: at, parts: [method([text("canvas")], canvas, freshPublicElementEffect, documentType),
      method([text("span")], spanElement, freshPublicElementEffect, documentType)] })] });

/** The global `navigator` (HTML, `Window`'s `readonly attribute Navigator
 * navigator`, and `WorkerGlobalScope`'s), at the members a client reads,
 *
 *     type Navigator = host "dom:navigator" { readonly userAgent: string; readonly platform: string };
 *
 * `userAgent` and `platform` are `NavigatorID`'s getters answering the user
 * agent string and the platform's name, strings. */
export const navigatorMarker = "dom:navigator";
const navigatorIdentity = domIdentity("Navigator");
export const navigatorType: TypeTerm = named(navigatorIdentity);
const navigatorDefinition = definitionOf(navigatorIdentity, { k: "object", stringIndex: null, calls: [],
  host: navigatorMarker, span: at, fields: [field("userAgent", atom("string")), field("platform", atom("string"))] });

export const definitions: { bytes: TypeDefinition; buffer: TypeDefinition; arrayBuffer: TypeDefinition;
  privateArrayBuffer: TypeDefinition; dataView: TypeDefinition; privateDataView: TypeDefinition; bigIntStats: TypeDefinition;
  dirent: TypeDefinition; textDecoder: TypeDefinition; url: TypeDefinition; segmenter: TypeDefinition;
  segments: TypeDefinition; textMetrics: TypeDefinition; canvasContext: TypeDefinition; canvas: TypeDefinition;
  element: TypeDefinition; document: TypeDefinition; navigator: TypeDefinition; computedStyle: TypeDefinition; inlineStyle: TypeDefinition; htmlElement: TypeDefinition; dateTimeFormat: TypeDefinition } = {
  bytes: bytesDefinition, buffer: bufferDefinition, arrayBuffer: arrayBufferDefinition,
  privateArrayBuffer: privateArrayBufferDefinition, dataView: dataViewDefinition, privateDataView: privateDataViewDefinition,
  bigIntStats: bigIntStatsDefinition, dirent: direntDefinition,
  textDecoder: textDecoderDefinition, url: urlDefinition, segmenter: segmenterDefinition, segments: segmentsDefinition,
  textMetrics: textMetricsDefinition, canvasContext: canvasContextDefinition, canvas: canvasDefinition,
  element: elementDefinition, document: documentDefinition, navigator: navigatorDefinition,
  computedStyle: computedStyleDefinition, inlineStyle: inlineStyleDefinition, htmlElement: htmlElementDefinition,
  dateTimeFormat: dateTimeFormatDefinition };

/** The overlay's definitions a definition names, which join the document
 * with it: a `Buffer`'s `set` takes any view, a segmenter's `segment`
 * returns a `Segments`, whose iteration yields `SegmentData`, a context's
 * `measureText` returns a `TextMetrics`, a canvas's `getContext` a context,
 * and the document's members an element and a canvas. */
export function namedDefinitions(definition: TypeDefinition): TypeDefinition[] {
  return definition === bufferDefinition ? [...viewDefinitions]
    : viewDefinitions.includes(definition) ? viewDefinitions.filter(d => d !== definition)
    : definition === segmenterDefinition ? [segmentsDefinition]
    : definition === segmentsDefinition ? [segmentDataDefinition]
    : definition === canvasContextDefinition ? [textMetricsDefinition]
    : definition === canvasDefinition ? [canvasContextDefinition]
    : definition === documentDefinition ? [elementDefinition, canvasDefinition, htmlElementDefinition, spanElementDefinition]
    : definition === spanElementDefinition ? [elementDefinition, inlineStyleDefinition]
    : definition === htmlElementDefinition ? [elementDefinition, inlineStyleDefinition]
    : definition === elementDefinition ? [rectangleDefinition] : [];
}

/** **The stated types' trust fields** (`builtin-trust.mts`), by
 * `Declaration.member`, each checked when the overlay is loaded
 * (`checkStatedTrust`): every method a definition states has one, at the
 * effects its signatures state, under the approved assumption that standard
 * objects are not tampered with (a `Stats`' tests, a decoder's state).
 * `getContext` stores the context it creates into the canvas's context
 * slot; `appendChild`, `removeChild` and `setProperty` queue a mutation
 * record, which they allocate, on each observer of the node: `stores:
 * "other"`. */
export const typeMemberTrust: ReadonlyMap<string, BuiltinTrust> = new Map<string, BuiltinTrust>([
  ...["Uint8Array", "Uint16Array", "Int32Array", "Float64Array", "Buffer"].flatMap((name): [string, BuiltinTrust][] => [
    [`${name}.fill`, withinB("ECMA-262 sec-%typedarray%.prototype.fill", "top")],
    [`${name}.copyWithin`, withinB("ECMA-262 sec-%typedarray%.prototype.copywithin", "top")],
    [`${name}.set`, withinB("ECMA-262 sec-%typedarray%.prototype.set, sec-settypedarrayfromtypedarray", "top")],
    [`${name}.subarray`, withinB("ECMA-262 sec-%typedarray%.prototype.subarray, sec-typedarrayspeciescreate", "top")]]),
  ["Buffer.toString", withinB("Node.js buf.toString", "top")],
  ...["BigIntStats", "Dirent"].flatMap(name => ["isFile", "isDirectory", "isBlockDevice", "isCharacterDevice",
    "isSymbolicLink", "isFIFO", "isSocket"].map((test): [string, BuiltinTrust] =>
    [`${name}.${test}`, withinB(`Node.js ${name === "Dirent" ? "dirent" : "stats"}.${test}`, "footprint")])),
  ["TextDecoder.decode", withinB("WHATWG Encoding dom-textdecoder-decode", "footprint")],
  ["Segmenter.segment", withinB("ECMA-402 sec-intl.segmenter.prototype.segment, sec-createsegmentsobject", "top")],
  ["CanvasRenderingContext2D.measureText", withinB("WHATWG HTML dom-context-2d-measuretext", "top")],
  ["OffscreenCanvas.getContext", storesOther("WHATWG HTML dom-offscreencanvas-getcontext, dom-canvas-getcontext", "top")],
  ["Element.appendChild", storesOther("WHATWG DOM dom-node-appendchild, concept-node-insert, queueing-a-mutation-record", "top")],
  ["Element.removeChild", storesOther("WHATWG DOM dom-node-removechild, concept-node-remove, queueing-a-mutation-record", "top")],
  ["Element.getBoundingClientRect", withinB("CSSOM View dom-element-getboundingclientrect", "top")],
  ["InlineStyle.setProperty", storesOther("CSSOM dom-cssstyledeclaration-setproperty, update-style-attribute-for; WHATWG DOM queueing-a-mutation-record", "top")],
  ["DateTimeFormat.resolvedOptions", withinB("ECMA-402 sec-intl.datetimeformat.prototype.resolvedoptions", "top")],
  ["Document.createElement", withinB("WHATWG DOM dom-document-createelement, concept-create-element", "top")],
  ...["DataView", "PrivateDataView"].flatMap((owner): [string, BuiltinTrust][] =>
    dataViewMethodSpecs.map(m => [`${owner}.${m.name}`, withinB(m.spec, "top")])),
]);

/** Every definition the overlay states: each entry's, the views', and those
 * they name (`namedDefinitions`). */
export const statedDefinitions: readonly TypeDefinition[] = (() => {
  const all = new Set<TypeDefinition>();
  const add = (d: TypeDefinition): void => {
    if (all.has(d)) return;
    all.add(d);
    for (const next of namedDefinitions(d)) add(next);
  };
  const roots: readonly TypeDefinition[] = [
    definitions.bytes, definitions.buffer, definitions.arrayBuffer, definitions.privateArrayBuffer,
    definitions.dataView, definitions.privateDataView, definitions.bigIntStats, definitions.dirent,
    definitions.textDecoder, definitions.url, definitions.segmenter, definitions.segments,
    definitions.textMetrics, definitions.canvasContext, definitions.canvas, definitions.element,
    definitions.document, definitions.navigator, definitions.computedStyle, definitions.inlineStyle,
    definitions.htmlElement, definitions.dateTimeFormat,
  ];
  for (const d of roots) add(d);
  for (const d of viewDefinitions) add(d);
  return [...all];
})();
const typesTrust: void = checkStatedTrust(statedDefinitions, typeMemberTrust);

const node = "@types/node";
const library = "library";
/** Whether a type term names a view of bytes: a reference to the
 * declaration of a definition an entry of the overlay states as one
 * (`TypeEntry.view`). */
export function namesView(t: TypeTerm): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  if (t.k !== "reference") return false;
  const target = t.reference.target;
  for (const e of typesOverlay) {
    if (e.view === "bytes" &&
      e.definition.declaration.module === target.module && e.definition.declaration.name === target.name)
      return true;
  }
  return false;
}

export const typesOverlay: readonly TypeEntry[] = [
  { name: "HTMLSpanElement", definition: htmlElementDefinition, parts: [{ origin: library, heading: "interface HTMLSpanElement extends HTMLElement {" }] },
  { name: "CSSStyleDeclaration", definition: computedStyleDefinition, parts: [
    { origin: library, heading: "interface CSSStyleDeclaration extends CSSStyleProperties {" },
    { origin: library, heading: "interface CSSStyleDeclaration {" }] },
  { name: "DateTimeFormat", definition: dateTimeFormatDefinition, parts: [{ origin: library, heading: "interface DateTimeFormat {" }] },
  // The standard library's `Uint8Array`, as the configured standard library
  // declares it in parts, and Node's part adding `at`.
  { name: "Uint8Array", definition: bytesDefinition, view: "bytes", parts: [
    { origin: library, heading: "interface Uint8Array<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {" },
    { origin: library, heading: "interface Uint8Array<TArrayBuffer extends ArrayBufferLike> {" },
    { origin: node, heading: "interface Uint8Array extends RelativeIndexable<number> {" }] },
  // The standard library's `Uint16Array`, `Int32Array` and `Float64Array`,
  // as it declares them in parts: views of bytes, each at its own type.
  { name: "Uint16Array", definition: uint16Definition, view: "bytes", parts: [
    { origin: library, heading: "interface Uint16Array<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {" },
    { origin: library, heading: "interface Uint16Array<TArrayBuffer extends ArrayBufferLike> {" }] },
  { name: "Int32Array", definition: int32Definition, view: "bytes", parts: [
    { origin: library, heading: "interface Int32Array<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {" },
    { origin: library, heading: "interface Int32Array<TArrayBuffer extends ArrayBufferLike> {" }] },
  { name: "Float64Array", definition: float64Definition, view: "bytes", parts: [
    { origin: library, heading: "interface Float64Array<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {" },
    { origin: library, heading: "interface Float64Array<TArrayBuffer extends ArrayBufferLike> {" }] },
  { name: "Buffer", definition: bufferDefinition, view: "bytes", parts: [
    { origin: node, heading: "interface Buffer<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> extends Uint8Array<TArrayBuffer> {" },
    { origin: node, heading: "interface Buffer {" }] },
  { name: "ArrayBuffer", definition: arrayBufferDefinition, parts: [
    { origin: library, heading: "interface ArrayBuffer {" }] },
  { name: "DataView", definition: dataViewDefinition, parts: [
    { origin: library, heading: "interface DataView<TArrayBuffer extends ArrayBufferLike = ArrayBufferLike> {" },
    { origin: library, heading: "interface DataView<TArrayBuffer extends ArrayBufferLike> {" }] },
  { name: "BigIntStats", definition: bigIntStatsDefinition, parts: [
    { origin: node, heading: "export interface BigIntStats extends StatsBase<bigint> {" }] },
  { name: "Dirent", definition: direntDefinition, arguments: [atom("string")], parts: [
    { origin: node, heading: "export class Dirent<Name extends string | Buffer = string> {" },
    { origin: node, heading: "export class Dirent {" }] },
  // Node's global `URL`, an interface extending the module's class, as both
  // pinned installations declare it.
  { name: "URL", definition: urlDefinition, parts: [{ origin: node, heading: "interface URL extends _URL {" }] },
  // The standard library's `Intl.Segmenter`, `Intl.Segments` and
  // `Intl.SegmentData`, each one interface of the namespace `Intl`, read by
  // their qualified names.
  { name: "Segmenter", definition: segmenterDefinition, parts: [{ origin: library, heading: "interface Segmenter {" }] },
  { name: "Segments", definition: segmentsDefinition, parts: [{ origin: library, heading: "interface Segments {" }] },
  { name: "SegmentData", definition: segmentDataDefinition, parts: [{ origin: library, heading: "interface SegmentData {" }] },
  // The DOM library's 2D contexts, one type, a `TextMetrics`, and the two
  // canvases a context is made from, one type.
  { name: "CanvasRenderingContext2D", definition: canvasContextDefinition, parts: [{ origin: library, heading:
    "interface CanvasRenderingContext2D extends CanvasCompositing, CanvasDrawImage, CanvasDrawPath, CanvasFillStrokeStyles, " +
    "CanvasFilters, CanvasImageData, CanvasImageSmoothing, CanvasPath, CanvasPathDrawingStyles, CanvasRect, CanvasSettings, " +
    "CanvasShadowStyles, CanvasState, CanvasText, CanvasTextDrawingStyles, CanvasTransform, CanvasUserInterface {" }] },
  { name: "OffscreenCanvasRenderingContext2D", definition: canvasContextDefinition, parts: [{ origin: library, heading:
    "interface OffscreenCanvasRenderingContext2D extends CanvasCompositing, CanvasDrawImage, CanvasDrawPath, " +
    "CanvasFillStrokeStyles, CanvasFilters, CanvasImageData, CanvasImageSmoothing, CanvasPath, CanvasPathDrawingStyles, " +
    "CanvasRect, CanvasShadowStyles, CanvasState, CanvasText, CanvasTextDrawingStyles, CanvasTransform {" }] },
  { name: "TextMetrics", definition: textMetricsDefinition, parts: [{ origin: library, heading: "interface TextMetrics {" }] },
  { name: "OffscreenCanvas", definition: canvasDefinition, parts: [
    { origin: library, heading: "interface OffscreenCanvas extends EventTarget {" }] },
  { name: "HTMLCanvasElement", definition: canvasDefinition, parts: [
    { origin: library, heading: "interface HTMLCanvasElement extends HTMLElement {" }] },
  { name: "Element", definition: elementDefinition, parts: [{ origin: library, heading:
    "interface Element extends Node, ARIAMixin, Animatable, ChildNode, NonDocumentTypeChildNode, ParentNode, Slottable {" }] },
  { name: "HTMLElement", definition: htmlElementDefinition, parts: [{ origin: library, heading:
    "interface HTMLElement extends Element, ElementCSSInlineStyle, ElementContentEditable, GlobalEventHandlers, HTMLOrSVGElement {" }] },
];

/** The entry stating `name`, where every part TypeScript binds it to as a
 * type is one of the entry's, exactly as reviewed; null where no entry names
 * it or none of the parts is one it reviews (another type of that name, a
 * program's). A name with a part the entry reviews and one whose origin or
 * heading it does not, a declaration merged into it among them, is
 * refused. */
export function typeEntry(name: string, parts: readonly { origin: string; heading: string }[]): TypeEntry | null {
  const entry = typesOverlay.find(e => e.name === name);
  const reviewed = (p: { origin: string; heading: string }): boolean =>
    !!entry?.parts.some(r => r.origin === p.origin && r.heading === p.heading);
  if (!entry || !parts.some(reviewed)) return null;
  const unreviewed = parts.find(p => !reviewed(p));
  if (unreviewed)
    throw Error(`${name} is stated by the overlay of library types, which does not review its declaration ${unreviewed.heading} (${unreviewed.origin})`);
  return entry;
}
