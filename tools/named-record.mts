/** A named type's outer record shape, which a mapped type whose value is
 * `X[P]` maps at a named X (SOURCE-CONTRACTS.md, "Library types", the rule
 * mapped-identity), and the settling of mapped types read before the
 * definitions they reach were complete. Both readers use it: the
 * declaration graph once its collection ends, and the gate for the file's
 * annotations, read after the declaration document is complete. */
import type { CallEffect, CallPromise, DeclarationDocument, ElementKinds, DeclarationIdentity, GuardTag, IndexFact, PropertyKey, SourceTypeParameter, TypeDefinition, TypeTerm, ValueRoot, WrittenApplication } from "./declaration-types.mts";
import type { Ast, ModuleAst } from "./fragment.mts";
import type { Span } from "./span.mts";
import { astHolds, documentHolds, moduleHolds } from "./fragment-parts.mts";
import { effectText } from "./type-graph.mts";
import { DEFERRED_MODULE, deferredOf, expandMapped, substitute, type AliasHook, type MappedTransform, type RecordHook } from "./type-term.mts";
import { elaborateRequires, indexFactPositions, parseCallbackRequiresTag, type ClauseParameter, type PathType } from "./bound-annotations.mts";
import { namesView } from "./library-types.mts";

type Reference = Extract<TypeTerm, { k: "reference" }>;
type ObjectTerm = Extract<TypeTerm, { k: "object" }>;
type Index = { readonly: boolean; value: TypeTerm; span: Span };
type Fail = (message: string) => never;

/** A definition's key: its full declaration identity. */
export const definitionKey = (id: DeclarationIdentity): Modifies<{}, string> =>
  JSON.stringify([id.module, id.span, id.name]);

/** The complete definitions a shape is read from: each by its identity,
 * and whether it is a record, an interface or a type alias read as its
 * declared body outside a host type, or an alias of a named type
 * (`records` of the declaration graph);
 * a class, a host type, a library interface read through its overlay or a
 * definition the reader states itself is none. */
// Classification preserves the definition being inspected; definition lookup
// can settle and cache definitions under its separate growth contract.
export type NamedRecords = {
  readonly definition: (id: DeclarationIdentity, fail: Fail) => Modifies<{ values: "any"; spines: "grow" }, TypeDefinition | undefined>;
  readonly record: (id: DeclarationIdentity) => Modifies<{}, boolean>;
  readonly transform?: (id: string) => MappedTransform | undefined;
};

/** The wider record lookup for settling deferred mapped types, whose
 * transforms may invoke unrestricted declaration readers. */
export type SettleRecords = {
  readonly definition: (id: DeclarationIdentity, fail: Fail) => TypeDefinition | undefined;
  readonly record: (id: DeclarationIdentity) => boolean;
  readonly transform?: (id: string) => MappedTransform | undefined;
};

const PREFIX = "a mapped type's value names its key, over a named type";

/** A term's data as text, its spans aside: equal texts are the same type.
 * A declaration identity's span is the declaration's and is written; any
 * other span, and a reference's argument spans, only locate the term. The
 * text is JSON, each kind's fields in the order `TypeTerm` declares them, an
 * absent optional field left out: a kind added to `TypeTerm` fails the
 * compilation of the `switch`, and a field added to a kind is written only
 * once `termText` names it. */
export function termText(t: TypeTerm): Modifies<{}, string> {
  const k = `{"k":${JSON.stringify(t.k)}`;
  switch (t.k) {
    case "atom": return `${k},"name":${JSON.stringify(t.name)}}`;
    case "literal": return `${k},"name":${JSON.stringify(t.name)},"text":${JSON.stringify(t.text)}}`;
    case "unique": return `${k},"symbol":${JSON.stringify(t.symbol)}}`;
    case "union":
    case "intersection": return `${k},"parts":${termsText(t.parts)}}`;
    case "array":
      return `${k},"presence":${JSON.stringify(t.presence)},"readonly":${JSON.stringify(t.readonly)},"element":${termText(t.element)}}`;
    case "tuple":
      return `${k},"presence":${JSON.stringify(t.presence)},"readonly":${JSON.stringify(t.readonly)},` +
        `"required":${termsText(t.required)},"optional":${termsText(t.optional)},"rest":${optionalTermText(t.rest)}}`;
    case "object":
      return `${k},"fields":[${t.fields.map(fieldText).join(",")}],` +
        `"stringIndex":${t.stringIndex === null ? "null" : indexText(t.stringIndex)}` +
        (t.numberIndex ? `,"numberIndex":${indexText(t.numberIndex)}` : "") +
        (t.symbolIndex ? `,"symbolIndex":${indexText(t.symbolIndex)}` : "") +
        `,"calls":${termsText(t.calls)}` +
        (t.prototype ? `,"prototype":${termText(t.prototype)}` : "") +
        (t.host !== undefined ? `,"host":${JSON.stringify(t.host)}` : "") +
        (t.view !== undefined ? `,"view":${JSON.stringify(t.view)}` : "") +
        (t.stable ? `,"stable":[${t.stable.map(s => JSON.stringify(s)).join(",")}]` : "") + "}";
    case "function":
      return `${k},"effect":${effectText(t.effect)},"receiver":${optionalTermText(t.receiver)},` +
        `"params":${termsText(t.params)},"rest":${optionalTermText(t.rest)},"result":${termText(t.result)}}`;
    case "constructor":
      return `${k},"effect":${effectText(t.effect)},"params":${termsText(t.params)},"rest":${optionalTermText(t.rest)},` +
        `"result":${termText(t.result)}` +
        (t.statics ? `,"statics":[${t.statics.map(staticText).join(",")}]` : "") + "}";
    case "pack": return `${k},"of":${termText(t.of)}}`;
    case "scheme": return `${k},"binders":[${t.binders.map(binderText).join(",")}],"signatures":${termsText(t.signatures)}}`;
    case "callable":
    case "self": return `${k}}`;
    case "parameter": return `${k},"index":${JSON.stringify(t.index)}}`;
    case "binder": return `${k},"name":${JSON.stringify(t.name)}}`;
    case "reference":
      return `${k},"reference":{"name":${JSON.stringify(t.reference.name)},"target":${identityText(t.reference.target)}},` +
        `"args":${termsText(t.args)}}`;
  }
}

/** A list of terms as text, each by `termText`. */
export function termsText(ts: readonly TypeTerm[]): Modifies<{}, string> {
  return `[${ts.map(termText).join(",")}]`;
}

/** A declaration identity as text, its span included. */
export function identityText(id: DeclarationIdentity): Modifies<{}, string> {
  return `{"module":${JSON.stringify(id.module)},"name":${JSON.stringify(id.name)},"span":[${JSON.stringify(id.span[0])},${JSON.stringify(id.span[1])}]}`;
}

function optionalTermText(t: TypeTerm | null): Modifies<{}, string> {
  return t === null ? "null" : termText(t);
}

function propertyKeyText(name: PropertyKey): Modifies<{}, string> {
  return typeof name === "string" ? JSON.stringify(name) : `{"symbol":${JSON.stringify(name.symbol)}}`;
}

/** An object type's field as text, its span aside. */
function fieldText(f: ObjectTerm["fields"][number]): Modifies<{}, string> {
  return `{"name":${propertyKeyText(f.name)},"optional":${JSON.stringify(f.optional)},"readonly":${JSON.stringify(f.readonly)},"type":${termText(f.type)}}`;
}

/** An index signature as text, its span aside. */
function indexText(i: Index): Modifies<{}, string> {
  return `{"readonly":${JSON.stringify(i.readonly)},"value":${termText(i.value)}}`;
}

function staticText(s: { name: PropertyKey; type: TypeTerm; readonly?: true }): Modifies<{}, string> {
  return `{"name":${propertyKeyText(s.name)},"type":${termText(s.type)}${s.readonly ? `,"readonly":true` : ""}}`;
}

function binderText(b: Extract<TypeTerm, { k: "scheme" }>["binders"][number]): Modifies<{}, string> {
  const resolution = b.resolution === null ? "null"
    : `{"observation":${JSON.stringify(b.resolution.observation)},"result":${b.resolution.result === null ? "null" : JSON.stringify(b.resolution.result)}}`;
  return `{"name":${JSON.stringify(b.name)},"bound":${optionalTermText(b.bound)},"resolution":${resolution},"default":${optionalTermText(b.default)}}`;
}

const keyText = (name: PropertyKey): Modifies<{ values: "any"; spines: "grow" }, string> =>
  typeof name === "string" ? name : `[symbol ${name.symbol}]`;

/** What `reference` denotes (`AliasHook`, type-term.mts): `"record"` for a
 * record written as one whose equation is a record (an interface, an alias
 * of a record literal), its definition's equation at the reference's
 * arguments for any other definition that has one, an alias of a named
 * type included, which the caller follows in turn; refused otherwise. */
export function aliasMeaning(reference: Reference, records: SettleRecords, fail: Fail): TypeTerm | "record" {
  const target = reference.reference.target;
  const name = `${target.module}#${target.name}`;
  const definition = records.definition(target, fail) ?? fail(`a type with no definition the reader holds: ${name}`);
  if (definition.parameters.length !== reference.args.length)
    return fail(`a type applied at ${reference.args.length} of its ${definition.parameters.length} parameters: ${name}`);
  const expression = definition.expression;
  if (!expression) return fail(`a type with no equation the reader holds: ${name}`);
  if (records.record(target) && expression.k === "object") return "record";
  return substitute(expression, reference.args);
}

/** The outer record shape `reference` names: the record its definition's
 * equation is at the reference's arguments, an alias followed to its
 * equation, with the members of every base, transitively. One unfolding
 * only: the fields keep the types they are declared at, references
 * included. A shape reaching itself, a definition that is no record, call
 * or construct signatures, a prototype or a host's members, and an inherited
 * member or index redeclared at another type are refused. */
export function recordShape(reference: Reference, records: SettleRecords, fail: Fail): ObjectTerm {
  const named = (ref: Reference, path: readonly string[]): ObjectTerm => {
    const target = ref.reference.target;
    const key = definitionKey(target);
    const name = `${target.module}#${target.name}`;
    if (path.includes(key)) return fail(`${PREFIX} whose shape reaches itself through its equation or its bases: ${name}`);
    if (!records.record(target))
      return fail(`${PREFIX} that is no record written as one (a class, a host type or a type the library reads at its meaning): ${name}`);
    const definition = records.definition(target, fail) ?? fail(`${PREFIX} with no definition: ${name}`);
    if (definition.parameters.length !== ref.args.length) return fail(`${PREFIX} applied at ${ref.args.length} of its ${definition.parameters.length} parameters: ${name}`);
    if (!definition.expression) return fail(`${PREFIX} with no equation the reader holds: ${name}`);
    const inner = [...path, key];
    let shape = outer(substitute(definition.expression, ref.args), inner, name);
    for (const base of definition.bases)
      shape = inherit(shape, outer(substitute(base, ref.args), inner, name), name);
    return shape;
  };
  const outer = (term: TypeTerm, path: readonly string[], name: string): ObjectTerm => {
    if (term.k === "reference") {
      if (deferredOf(term)) return fail(`${PREFIX} whose definition is not settled: ${name}`);
      return named(term, path);
    }
    if (term.k !== "object") return fail(`${PREFIX} that is no record (${term.k === "atom" ? term.name : `a ${term.k}`}): ${name}`);
    if (term.calls.length) return fail(`${PREFIX} with call signatures: ${name}`);
    if (term.prototype || term.host || term.view) return fail(`${PREFIX} with a prototype or a host's members: ${name}`);
    return term;
  };
  // An interface's own members first, then each base's: one declared by both
  // is admitted where it is the same member, modifiers included.
  const inherit = (own: ObjectTerm, base: ObjectTerm, name: string): ObjectTerm => {
    const fields = [...own.fields];
    for (const field of base.fields) {
      const declared = fields.find(f => keyText(f.name) === keyText(field.name));
      if (!declared) fields.push(field);
      else if (fieldText(declared) !== fieldText(field))
        fail(`${PREFIX} that redeclares its base's member ${keyText(field.name)} at another type or modifier: ${name}`);
    }
    const index = (mine: Index | null | undefined, theirs: Index | null | undefined, what: string): Index | null => {
      if (!theirs) return mine ?? null;
      if (!mine) return theirs;
      if (indexText(mine) !== indexText(theirs)) fail(`${PREFIX} that redeclares its base's ${what} index at another type or modifier: ${name}`);
      return mine;
    };
    const numberIndex = index(own.numberIndex, base.numberIndex, "number");
    const symbolIndex = index(own.symbolIndex, base.symbolIndex, "symbol");
    return { ...own, fields, stringIndex: index(own.stringIndex, base.stringIndex, "string"),
      ...(numberIndex ? { numberIndex } : {}), ...(symbolIndex ? { symbolIndex } : {}) };
  };
  return named(reference, []);
}

/** Every deferred mapped type of a declaration document's definitions,
 * values and applications replaced by its expansion at the complete
 * definitions (`settleTerm`): each definition settled once, before a
 * shape is read from it, so a definition whose settling needs its own shape
 * is refused. The refusal callback throws with the source location. */
export function settleDocument(document: { definitions: TypeDefinition[]; values: ValueRoot[]; applications: WrittenApplication[] },
    record: (id: DeclarationIdentity) => boolean,
    refused: (where: string, error: unknown) => never,
    transform?: (id: string) => MappedTransform | undefined): { definitions: TypeDefinition[]; values: ValueRoot[]; applications: WrittenApplication[] } {
  const byKey = new Map(document.definitions.map(d => [definitionKey(d.declaration), d] as const));
  const settled = new Map<string, TypeDefinition>();
  const settling = new Set<string>();
  const definition = (id: DeclarationIdentity, fail: Fail): TypeDefinition | undefined => {
    const key = definitionKey(id);
    if (settling.has(key)) return fail(`${PREFIX} whose shape is read while its own definition is settled: ${id.module}#${id.name}`);
    const found = byKey.get(key);
    return found && settle(found);
  };
  const records: SettleRecords = transform ? { record, transform, definition } : { record, definition };
  const term = (t: TypeTerm, where: string): TypeTerm => settleTerm(t, records, where, refused);
  const settle = (d: TypeDefinition): TypeDefinition => {
    const key = definitionKey(d.declaration);
    const done = settled.get(key);
    if (done) return done;
    settling.add(key);
    const where = `${d.declaration.module}#${d.declaration.name}`;
    const bases: TypeTerm[] = [];
    for (const b of d.bases) bases.push(term(b, where));
    const result = { ...d, bases, expression: d.expression && term(d.expression, where) };
    settling.delete(key);
    settled.set(key, result);
    return result;
  };
  const definitions: TypeDefinition[] = [];
  for (const d of document.definitions) definitions.push(settle(d));
  const parameter = (p: SourceTypeParameter<TypeTerm>, where: string): SourceTypeParameter<TypeTerm> =>
    ({ ...p, bound: p.bound && term(p.bound, where) });
  const values: ValueRoot[] = [];
  for (const v of document.values) {
    const where = `the type of ${v.binding.local}`;
    const typeParams: SourceTypeParameter<TypeTerm>[] = [];
    for (const p of v.typeParams) typeParams.push(parameter(p, where));
    values.push({ ...v, typeParams, type: term(v.type, where) });
  }
  const applications: WrittenApplication[] = [];
  for (const a of document.applications) {
    const scope: SourceTypeParameter<TypeTerm>[][] = [];
    for (const g of a.scope) {
      const group: SourceTypeParameter<TypeTerm>[] = [];
      for (const p of g) group.push(parameter(p, a.site));
      scope.push(group);
    }
    const args: TypeTerm[] = [];
    for (const t of a.args) args.push(term(t, a.site));
    const bounds: (TypeTerm | null)[] = [];
    for (const t of a.bounds) bounds.push(t && term(t, a.site));
    applications.push({ ...a, scope, args, bounds });
  }
  return { definitions, values, applications };
}

function mapParts(term: TypeTerm, go: (part: TypeTerm) => TypeTerm): TypeTerm {
  type FunctionTerm = Extract<TypeTerm, { k: "function" }>;
  const mapList = (list: readonly TypeTerm[]): TypeTerm[] => {
    const out: TypeTerm[] = [];
    for (const item of list) out.push(go(item));
    return out;
  };
  const fn = (f: FunctionTerm): FunctionTerm => ({ ...f, receiver: f.receiver && go(f.receiver),
    params: mapList(f.params), rest: f.rest && go(f.rest), result: go(f.result) });
  const ctor = (c: Extract<TypeTerm, { k: "constructor" }>): Extract<TypeTerm, { k: "constructor" }> => {
    const rawStatics = c.statics;
    let statics: Extract<TypeTerm, { k: "constructor" }>["statics"];
    if (rawStatics) {
      const out: NonNullable<Extract<TypeTerm, { k: "constructor" }>["statics"]> = [];
      for (const s of rawStatics) out.push({ ...s, type: go(s.type) });
      statics = out;
    }
    return { ...c, params: mapList(c.params), rest: c.rest && go(c.rest), result: go(c.result),
      ...(statics ? { statics } : {}) };
  };
  switch (term.k) {
    case "atom": case "literal": case "unique": case "self": case "binder": case "callable": case "parameter": return term;
    case "union": case "intersection": return { ...term, parts: mapList(term.parts) };
    case "array": return { ...term, element: go(term.element) };
    case "tuple": return { ...term, required: mapList(term.required), optional: mapList(term.optional),
      rest: term.rest && go(term.rest) };
    case "object": {
      const fields: ObjectTerm["fields"] = [];
      for (const f of term.fields) fields.push({ ...f, type: go(f.type) });
      const calls: FunctionTerm[] = [];
      for (const c of term.calls) calls.push(fn(c));
      return { ...term, fields,
        stringIndex: term.stringIndex && { ...term.stringIndex, value: go(term.stringIndex.value) },
        ...(term.numberIndex ? { numberIndex: { ...term.numberIndex, value: go(term.numberIndex.value) } } : {}),
        ...(term.symbolIndex ? { symbolIndex: { ...term.symbolIndex, value: go(term.symbolIndex.value) } } : {}),
        ...(term.prototype ? { prototype: go(term.prototype) } : {}),
        calls };
    }
    case "function": return fn(term);
    case "constructor": return ctor(term);
    case "pack": return { ...term, of: go(term.of) };
    case "scheme": {
      const binders: Extract<TypeTerm, { k: "scheme" }>["binders"] = [];
      for (const b of term.binders) binders.push({ ...b, bound: b.bound && go(b.bound), default: b.default && go(b.default) });
      const signatures: Extract<TypeTerm, { k: "scheme" }>["signatures"] = [];
      for (const f of term.signatures) signatures.push(f.k === "function" ? fn(f) : ctor(f));
      return { ...term, binders, signatures };
    }
    case "reference": return { ...term, args: mapList(term.args) };
  }
}

/** `term` with each deferred mapped type replaced by its expansion: its
 * named type's outer record shape (`recordShape`) at the mapping's
 * modifiers. */
export function settleTerm(term: TypeTerm, records: SettleRecords, where: string,
    refused: (where: string, error: unknown) => never): TypeTerm {
  const go = (t: TypeTerm, depth: number = 0): TypeTerm => {
    const deferred = deferredOf(t);
    if (!deferred) return mapParts(t, part => go(part, depth));
    if (depth > 32) return refused(where, Error("deferred mapped type settling exceeded depth limit of 32"));
    const object = go(deferred.identity.object, depth + 1);
    const key = go(deferred.key, depth + 1);
    const constant = deferred.identity.constant ? go(deferred.identity.constant, depth + 1) : undefined;
    const fail: Fail = message => { throw Error(`${message} in ${where}`); };
    const record: RecordHook = (reference, failed) => recordShape(reference, records, failed);
    const alias: AliasHook = (reference, failed) => aliasMeaning(reference, records, failed);
    try {
      const transform = deferred.transformId !== undefined
        ? (records.transform?.(deferred.transformId) ?? fail(`a deferred mapped transform ${deferred.transformId} has no registered evaluator`))
        : undefined;
      const expanded = expandMapped({ key, value: object, optional: false, readonly: false,
        identity: { ...deferred.identity, object, ...(constant ? { constant } : {}), ...(transform ? { transform } : {}) } },
        t.span, fail, record, alias);
      return go(expanded, depth + 1);
    } catch (error) {
      return refused(where, error);
    }
  };
  return go(term);
}

/* Whether a document holds a deferred mapped type (`deferredIdentity`):
 * none may reach a serialized document, where it would name no
 * declaration. A declaration of its module is one, wherever it is named. */
const deferredTerm = (t: TypeTerm): Modifies<{ values: "any"; spines: "grow" }, boolean> =>
  t.k === "reference" && t.reference.target.module === DEFERRED_MODULE;
const deferredDeclaration = (id: DeclarationIdentity): Modifies<{ values: "any"; spines: "grow" }, boolean> =>
  id.module === DEFERRED_MODULE;

/** Whether a declaration document holds a deferred mapped type. */
export function deferredInDocument(doc: DeclarationDocument): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  return documentHolds(doc, deferredTerm, deferredDeclaration);
}

/** Whether a lowered file, its documents and code, holds a deferred mapped
 * type. */
export function deferredInAst(ast: Ast): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  return astHolds(ast, deferredTerm, deferredDeclaration);
}

/** Whether an imported module's entry, its documents and code, holds a
 * deferred mapped type. */
export function deferredInModule(module: ModuleAst): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  return moduleHolds(module, deferredTerm, deferredDeclaration);
}

class UnresolvedClauseField extends Error {}

export function tryAliasMeaning(reference: Reference, records: NamedRecords): Modifies<{ values: "any"; spines: "grow" }, TypeTerm | "record" | null> {
  const target = reference.reference.target;
  const definition = records.definition(target, () => { throw new UnresolvedClauseField(); });
  if (!definition || definition.parameters.length !== reference.args.length || !definition.expression) return null;
  if (records.record(target) && definition.expression.k === "object") return "record";
  return substitute(definition.expression, reference.args);
}

function tryRecordShape(reference: Reference, records: NamedRecords): Modifies<{ values: "any"; spines: "grow" }, ObjectTerm | null> {
  const inherit = (own: ObjectTerm, base: ObjectTerm): Modifies<{ values: "any"; spines: "grow" }, ObjectTerm | null> => {
    const fields = [...own.fields];
    for (const field of base.fields) {
      const k = keyText(field.name);
      let declared: ObjectTerm["fields"][number] | undefined;
      for (const f of fields) { if (keyText(f.name) === k) { declared = f; break; } }
      if (!declared) fields.push(field);
      else if (fieldText(declared) !== fieldText(field)) return null;
    }
    const mergeIndex = (mine: Index | null | undefined, theirs: Index | null | undefined): Modifies<{}, Index | null | "conflict"> => {
      if (!theirs) return mine ?? null;
      if (!mine) return theirs;
      if (indexText(mine) !== indexText(theirs)) return "conflict";
      return mine;
    };
    const stringIndex = mergeIndex(own.stringIndex, base.stringIndex);
    const numberIndex = mergeIndex(own.numberIndex, base.numberIndex);
    const symbolIndex = mergeIndex(own.symbolIndex, base.symbolIndex);
    if (stringIndex === "conflict" || numberIndex === "conflict" || symbolIndex === "conflict") return null;
    if (numberIndex && symbolIndex) return { ...own, fields, stringIndex, numberIndex, symbolIndex };
    if (numberIndex) return { ...own, fields, stringIndex, numberIndex };
    if (symbolIndex) return { ...own, fields, stringIndex, symbolIndex };
    return { ...own, fields, stringIndex };
  };
  const outer = (term: TypeTerm, path: readonly string[]): Modifies<{ values: "any"; spines: "grow" }, ObjectTerm | null> => {
    if (term.k === "reference") {
      if (deferredOf(term)) return null;
      return named(term, path);
    }
    if (term.k !== "object") return null;
    if (term.calls.length || term.prototype || term.host || term.view) return null;
    return term;
  };
  const named = (ref: Reference, path: readonly string[]): Modifies<{ values: "any"; spines: "grow" }, ObjectTerm | null> => {
    const target = ref.reference.target;
    const key = definitionKey(target);
    if (path.includes(key) || !records.record(target)) return null;
    const definition = records.definition(target, () => { throw new UnresolvedClauseField(); });
    if (!definition || definition.parameters.length !== ref.args.length || !definition.expression) return null;
    const inner = [...path, key];
    const first = outer(substitute(definition.expression, ref.args), inner);
    if (first === null) return null;
    let shape: ObjectTerm = first;
    for (const base of definition.bases) {
      const baseShape = outer(substitute(base, ref.args), inner);
      if (baseShape === null) return null;
      const merged = inherit(shape, baseShape);
      if (merged === null) return null;
      shape = merged;
    }
    return shape;
  };
  return named(reference, []);
}

function unwrapClauseAlias(records: NamedRecords | null, t: TypeTerm, depth: number = 0): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  if (depth > 16 || t.k !== "reference" || namesView(t) || records === null) return t;
  const meaning = tryAliasMeaning(t, records);
  return meaning === null || meaning === "record" ? t : unwrapClauseAlias(records, meaning, depth + 1);
}

function clauseWithoutTags(t: TypeTerm, tags: readonly GuardTag[]): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  if (tags.length === 0 || t.k !== "union") return t;
  const parts: TypeTerm[] = [];
  for (const p of t.parts) {
    if (p.k === "atom" && (p.name === "null" || p.name === "undefined") && tags.includes(p.name)) continue;
    if (p.k === "literal" && (p.name === "true" || p.name === "false") && tags.includes(p.name)) continue;
    parts.push(p);
  }
  return parts.length === 1 ? parts[0] ?? t : { ...t, parts };
}

function clauseIntegral(records: NamedRecords | null, t: TypeTerm, depth: number = 0): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  if (depth > 16) return false;
  if (t.k === "atom") return t.name === "safeInt";
  if (t.k === "literal") return t.name === "number" && Number.isSafeInteger(Number(t.text));
  if (t.k === "union") {
    if (t.parts.length === 0) return false;
    for (const p of t.parts) if (!clauseIntegral(records, p, depth + 1)) return false;
    return true;
  }
  if (t.k === "reference" && records !== null) {
    const meaning = tryAliasMeaning(t, records);
    return meaning !== null && meaning !== "record" && clauseIntegral(records, meaning, depth + 1);
  }
  return false;
}

function clauseFieldType(records: NamedRecords | null, t: TypeTerm, f: string, depth: number = 0, optional: boolean = false): Modifies<{ values: "any"; spines: "grow" }, TypeTerm | null> {
  if (records === null || depth > 16) return null;
  if (f === "[]" && t.k === "array") return t.element;
  if (t.k === "object") {
    for (const x of t.fields) {
      if (x.name === f) return optional || !x.optional ? x.type : null;
    }
    return null;
  }
  if (t.k === "intersection") {
    const found: TypeTerm[] = [];
    for (const p of t.parts) {
      const r = clauseFieldType(records, p, f, depth + 1, optional);
      if (r !== null) found.push(r);
    }
    return found.length === 1 ? found[0] ?? null : null;
  }
  if (t.k === "reference") {
    const meaning = tryAliasMeaning(t, records);
    if (meaning === null) return null;
    const next = meaning === "record" ? tryRecordShape(t, records) : meaning;
    return next === null ? null : clauseFieldType(records, next, f, depth + 1, optional);
  }
  return null;
}

/** A clause parameter whose field paths resolve through `records`. */
export function clauseParameterWithRecords(records: NamedRecords | null, name: string, position: number, type: TypeTerm | undefined): Modifies<{ values: "any"; spines: "grow" }, ClauseParameter> {
  return {
    name,
    position,
    at: (path, excluded = () => [], optionalLast = false): Modifies<{ values: "any"; spines: "grow" }, PathType> => {
      let t: TypeTerm | null = type === undefined ? null : clauseWithoutTags(unwrapClauseAlias(records, type), excluded(0));
      for (let i = 0; i < path.length; i++) {
        if (t === null) break;
        const f = path[i];
        if (f === undefined) break;
        const out = excluded(i + 1);
        const field = clauseFieldType(records, t, f, 0, out.includes("undefined") || (optionalLast && i === path.length - 1));
        t = field === null ? null : clauseWithoutTags(unwrapClauseAlias(records, field), out);
      }
      if (t !== null) t = unwrapClauseAlias(records, t);
      return t === null ? null : t.k === "array" ? "array" : namesView(t) ? "view"
        : t.k === "atom" && t.name === "string" ? "string" : clauseIntegral(records, t) ? "int" : "other";
    },
  };
}

/** Elaborates `@requires` clauses over named parameters at call positions
 * (`0` for `this` when `receiver` holds, `1..` for ordinary parameters), using
 * `records` to resolve record field paths and type aliases. */
export function elaboratePreconditionWithRecords(records: NamedRecords | null, clauses: readonly string[],
    parameters: readonly { name: string; type: TypeTerm | undefined }[], receiver: boolean): Modifies<{ values: "any"; spines: "grow" }, IndexFact[] | string> {
  const named: ClauseParameter[] = [];
  for (let i = 0; i < parameters.length; i++) {
    const param = parameters[i];
    if (!param) continue;
    const pos = receiver ? i : i + 1;
    const base = clauseParameterWithRecords(records, param.name, pos, param.type);
    named.push({ name: base.name, position: base.position, at: base.at, entry: pos });
  }
  const elaborated = elaborateRequires(clauses, named);
  if (elaborated.refused !== undefined) return `a precondition (\`@requires\`): ${elaborated.refused}`;
  if (!receiver) {
    for (const f of elaborated.facts) {
      if (indexFactPositions(f).includes(0))
        return "a precondition (`@requires`) names the receiver, which the function does not declare";
    }
  }
  return elaborated.facts;
}

/** Extract fixed-arity callback parameter types from a `TypeTerm` via `records`
 * (stripping optional `undefined`/`null` arms and expanding type aliases). */
function callbackParamTypes(
  records: NamedRecords | null,
  t: TypeTerm,
  depth: number = 0,
): Modifies<{ values: "any"; spines: "grow" }, readonly TypeTerm[] | null> {
  if (depth > 16) return null;
  const unwrapped = unwrapClauseAlias(records, clauseWithoutTags(unwrapClauseAlias(records, t), ["undefined", "null"]));
  if (unwrapped.k === "function") return unwrapped.rest === null ? unwrapped.params : null;
  if (unwrapped.k === "object" && unwrapped.calls.length === 1) {
    const call = unwrapped.calls[0];
    return call !== undefined && call.rest === null ? call.params : null;
  }
  if (unwrapped.k === "reference" && records !== null) {
    const meaning = tryAliasMeaning(unwrapped, records);
    if (meaning !== null && meaning !== "record") return callbackParamTypes(records, meaning, depth + 1);
  }
  return null;
}

/** Elaborates `@callbackRequires` tags on a function declaration mechanically
 * using `clauseParameterWithRecords` and `elaborateRequires`, emitting facts at
 * positions `1..arity` (callback args) and `arity + 1 + m` (0-based outer param
 * `m`). Refuses receiver references, shadowed parameter names, unknown
 * callbacks, non-fixed-arity callback types, and reassigned outer parameters. */
export function elaborateCallbackRequiresWithRecords(
  records: NamedRecords | null,
  rawTags: readonly string[],
  parameters: readonly { name: string; type: TypeTerm | undefined; kept: boolean }[],
  receiver: boolean,
): Modifies<{ values: "any"; spines: "grow" }, { param: number; arity: number; facts: IndexFact[] }[] | string> {
  if (rawTags.length === 0) return [];
  if (receiver) return "`@callbackRequires` is not supported on functions with an explicit `this` parameter";
  const byCb = new Map<string, { cbParams: readonly string[]; clauses: string[] }>();
  const cbOrder: string[] = [];
  for (let i = 0; i < rawTags.length; i++) {
    const raw = rawTags[i];
    if (raw === undefined) continue;
    const parsed = parseCallbackRequiresTag(raw);
    if (typeof parsed === "string") return parsed;
    const prev = byCb.get(parsed.cbName);
    if (prev === undefined) {
      byCb.set(parsed.cbName, { cbParams: parsed.cbParams, clauses: [parsed.clause] });
      cbOrder.push(parsed.cbName);
    } else {
      if (prev.cbParams.length !== parsed.cbParams.length)
        return `@callbackRequires ${parsed.cbName}: multiple tags for the same callback must have the same arity`;
      for (let j = 0; j < prev.cbParams.length; j++) {
        if (prev.cbParams[j] !== parsed.cbParams[j])
          return `@callbackRequires ${parsed.cbName}: multiple tags for the same callback must use the same parameter names`;
      }
      prev.clauses.push(parsed.clause);
    }
  }
  const outerNames = new Set<string>();
  for (let i = 0; i < parameters.length; i++) {
    const p = parameters[i];
    if (p !== undefined && p.name.length > 0) outerNames.add(p.name);
  }
  const out: { param: number; arity: number; facts: IndexFact[] }[] = [];
  for (let k = 0; k < cbOrder.length; k++) {
    const cbName = cbOrder[k];
    if (cbName === undefined) continue;
    const entry = byCb.get(cbName);
    if (entry === undefined) continue;
    let cbIdx = -1;
    for (let i = 0; i < parameters.length; i++) {
      const p = parameters[i];
      if (p !== undefined && p.name === cbName) { cbIdx = i; break; }
    }
    if (cbIdx < 0) return `@callbackRequires names unknown parameter ${cbName}`;
    const cbParam = parameters[cbIdx];
    const cbArgTypes = cbParam !== undefined && cbParam.type !== undefined
      ? callbackParamTypes(records, cbParam.type)
      : null;
    if (cbArgTypes === null)
      return `@callbackRequires ${cbName}: callback parameter type is not a fixed-arity function type`;
    const arity = cbArgTypes.length;
    if (entry.cbParams.length !== arity)
      return `@callbackRequires ${cbName} expects ${arity} callback parameters, got ${entry.cbParams.length}`;
    for (let j = 0; j < entry.cbParams.length; j++) {
      const pname = entry.cbParams[j];
      if (pname !== undefined && outerNames.has(pname))
        return `@callbackRequires ${cbName}: callback parameter ${pname} shadows enclosing parameter`;
    }
    const named: ClauseParameter[] = [];
    for (let j = 0; j < arity; j++) {
      const pname = entry.cbParams[j];
      if (pname === undefined) continue;
      const base = clauseParameterWithRecords(records, pname, 1 + j, cbArgTypes[j]);
      named.push({ name: base.name, position: base.position, at: base.at, entry: 1 + j });
    }
    for (let m = 0; m < parameters.length; m++) {
      const p = parameters[m];
      if (p === undefined || p.name.length === 0) continue;
      const base = clauseParameterWithRecords(records, p.name, 1 + arity + m, p.type);
      named.push({ name: base.name, position: base.position, at: base.at, entry: 1 + arity + m });
    }
    const elaborated = elaborateRequires(entry.clauses, named);
    if (elaborated.refused !== undefined) return `@callbackRequires ${cbName}: ${elaborated.refused}`;
    for (let fIdx = 0; fIdx < elaborated.facts.length; fIdx++) {
      const fact = elaborated.facts[fIdx];
      if (fact === undefined) continue;
      const positions = indexFactPositions(fact);
      for (let pIdx = 0; pIdx < positions.length; pIdx++) {
        const pos = positions[pIdx];
        if (pos === undefined) continue;
        if (pos === 0)
          return `@callbackRequires ${cbName} names the receiver, which is not supported`;
        if (pos > arity) {
          const m = pos - arity - 1;
          const outer = parameters[m];
          if (outer !== undefined && !outer.kept)
            return `@callbackRequires ${cbName} references reassigned parameter ${outer.name}`;
        }
      }
    }
    out.push({ param: cbIdx, arity, facts: elaborated.facts });
  }
  return out;
}
