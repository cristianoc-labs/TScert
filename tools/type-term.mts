/** The one reading of TypeScript type syntax as a source type term. Function
 * annotations and declaration bodies share it: what differs between them is
 * where a name resolves, which the caller's scope decides, and which record
 * forms an annotation may state. */
import * as ts from "typescript/unstable/ast";
import type { Identifier, Node, SourceFile, TypeAliasDeclaration, TypeElement, TypeNode, TypeReferenceNode } from "typescript/unstable/ast";
import type { Span } from "./span.mts";
import { clauseParameterName, functionTypeRequiresTags, statesTag } from "./bound-annotations.mts";
import { childrenOf, isTypeAlias, unparenthesized } from "./syntax.mts";
import type { AccPath, ClosedFootprint, DeclarationIdentity, EffectRegion, EffectSpec, PropertyKey, ResolutionSlots, TypeDefinition, TypeTerm } from "./declaration-types.mts";
import type { EffectArgAst, LocalEffectRegion, LocalEffectSpec } from "./fragment.mts";
import { withPromise, classFrame, frameEffect, footprintEffect, ordinaryEffect, promiseEffect, sameEffect } from "./type-graph.mts";
import type { CallEffect, CallPromise, StatedFrame, SpineRegion } from "./type-graph.mts";

/** The projections a resolvable parameter owns: its observation and its
 * result. */
export function resolvableSlots(name: string): Modifies<{ values: "any"; spines: "grow" }, { observation: string; result: string }> {
  return { observation: `#observe:${name}`, result: `#resolve:${name}` };
}

/** The projections a qualified parameter owns: an awaitable one its
 * observation, a resolvable one also its result. */
export function resolutionSlots(name: string, qualification: "awaitable" | "resolvable"): Modifies<{ values: "any"; spines: "grow" }, ResolutionSlots> {
  return { observation: `#observe:${name}`, result: qualification === "resolvable" ? `#resolve:${name}` : null };
}

/** The names a qualified parameter's projections own. */
const ownedSlots = (slots: ResolutionSlots | null): Modifies<{ values: "any"; spines: "grow" }, string[]> =>
  slots ? [slots.observation, ...(slots.result === null ? [] : [slots.result])] : [];

// Numeric literals in the fragment are plain decimals; every other spelling
// (hex, binary, octal, separators) is outside it. A bigint literal is read as
// its integer, whatever its spelling (`bigintText`).
const DECIMAL = /^[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?$/;

/** A term's parts, the terms it is made of, in the order of its fields:
 * the one traversal of the type-term grammar its folds use. */
export function typeParts(term: TypeTerm): Modifies<{ values: "any"; spines: "grow" }, TypeTerm[]> {
  switch (term.k) {
    case "atom": case "literal": case "unique": case "callable": case "self": case "parameter": case "binder": return [];
    case "union": case "intersection": return term.parts;
    case "array": return [term.element];
    case "tuple": return [...term.required, ...term.optional, ...(term.rest ? [term.rest] : [])];
    case "object": return [...term.fields.map(field => field.type), ...term.calls,
      ...(term.stringIndex ? [term.stringIndex.value] : []), ...(term.numberIndex ? [term.numberIndex.value] : []),
      ...(term.symbolIndex ? [term.symbolIndex.value] : []), ...(term.prototype ? [term.prototype] : [])];
    case "function": return [...(term.receiver ? [term.receiver] : []), ...term.params,
      ...(term.rest ? [term.rest] : []), term.result];
    case "constructor": return [...term.params, ...(term.rest ? [term.rest] : []), term.result,
      ...(term.statics ?? []).map(field => field.type)];
    case "pack": return [term.of];
    case "reference": return term.args;
    case "scheme": return [...term.binders.flatMap(binder => [...(binder.bound ? [binder.bound] : []),
      ...(binder.default ? [binder.default] : [])]), ...term.signatures];
    default: { const exhaustive: never = term; return exhaustive; }
  }
}

/** Whether `term`, or a term it is made of, passes `test`. */
export function someType(term: TypeTerm, test: (term: TypeTerm) => Modifies<{ values: "any"; spines: "grow" }, boolean>): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  return test(term) || typeParts(term).some(part => someType(part, test));
}

/** Visit every source type constructor, with the generic method binders in scope.
 * Readers use the same walk for annotation admissibility and name checking. */
export function visitType(term: TypeTerm, visit: (term: TypeTerm, bound: Set<string>) => Modifies<{ values: "any"; spines: "grow" }, void>,
    bound: Set<string> = new Set()): Modifies<{ values: "any"; spines: "grow" }, void> {
  visit(term, bound);
  // A scheme's binders are in scope in its bounds, defaults and signatures.
  let inner = bound;
  if (term.k === "scheme") {
    const scoped = new Set([...bound, ...term.binders.flatMap(binder => [binder.name, ...ownedSlots(binder.resolution)])]);
    inner = scoped;
  }
  for (const part of typeParts(term)) visitType(part, visit, inner);
}

/** Admissibility of a source annotation, independent of its input representation. */
export function validateAnnotation(term: TypeTerm, fail: (span: Span, message: string) => never): Modifies<{ values: "any"; spines: "grow" }, void> {
  visitType(term, part => {
    if (part.k !== "intersection") return;
    const binder = (t: TypeTerm): boolean => t.k === "binder" || (t.k === "union" && t.parts.some(binder));
    for (const operand of part.parts) {
      if (operand.k === "atom" && (operand.name === "unknown" || operand.name === "never"))
        fail(operand.span, "an intersection operand must be a single type");
      if (operand.k === "union" && binder(operand))
        fail(part.span, "an intersection with a union holding a type parameter distributes into meets known " +
          "only at an instance: its meet has no representation");
    }
  });
}

/** A numeric literal's decimal lexeme: TypeScript's text of it, which
 * spells a hexadecimal, octal or binary literal and one with separators in
 * decimal, or, where that text is `Infinity` (a literal past the largest
 * double, `1e309`), the decimal source text, which rounds to the infinity.
 * None for a literal of neither form. */
export function numericLexeme(node: ts.NumericLiteral, source: SourceFile): Modifies<{ values: "any"; spines: "grow" }, string | null> {
  if (DECIMAL.test(node.text)) return node.text;
  const written = source.getFullText().slice(node.getStart(source), node.end).replace(/_/g, "");
  return node.text === "Infinity" && DECIMAL.test(written) ? written : null;
}

/** A bigint literal's value as its canonical decimal integer: `0x10n`, `1_0n`
 * and `16n` are all `16`. */
export function bigintText(literal: string, negative: boolean): Modifies<{ values: "any"; spines: "grow" }, string> {
  const value = BigInt(literal.slice(0, -1).replace(/_/g, ""));
  return String(negative ? -value : value);
}

/** `{}`, an object type with no member: it constrains no key, and is every
 * value but `null` and `undefined`, a primitive included, not an empty
 * record. */
export function emptyObject(span: Span): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  return { k: "union", span, parts: (["boolean", "number", "string", "bigint", "symbol", "object"] as const)
    .map(name => ({ k: "atom", name, span })) };
}

/** Whether `term` is the empty-object union `{}` (`emptyObject`). */
export function isEmptyObject(term: TypeTerm): Modifies<{}, boolean> {
  if (term.k !== "union" || term.parts.length !== 6) return false;
  let seen = 0;
  for (let i = 0; i < term.parts.length; i++) {
    const part = term.parts[i];
    if (!part || part.k !== "atom") return false;
    const bit = part.name === "boolean" ? 1 : part.name === "number" ? 2 : part.name === "string" ? 4
      : part.name === "bigint" ? 8 : part.name === "symbol" ? 16 : part.name === "object" ? 32 : 0;
    if (bit === 0) return false;
    seen |= bit;
  }
  return seen === 63;
}

/** The property key a numeric literal names: `ToString` of its value, as
 * JavaScript converts it. */
export function numericKey(literal: string): Modifies<{ values: "any"; spines: "grow" }, string> {
  return String(Number(literal.replace(/_/g, "")));
}

/** A generic method declaring `this: T`. A generic method's member is a
 * scheme its member bound to the host meets whatever receiver the bound
 * function is given (SOURCE-MODEL.md, "Method members are host-relative"), which
 * states no type the host must meet. */
export const GENERIC_METHOD_RECEIVER =
  "a generic method with a `this` parameter is outside the fragment: its member is a scheme the member bound to its host meets, which states no type the host must meet";

/** A method form's receiver: the declaration it is a member of, its host,
 * met with the type a `this` parameter states, which the host must meet. */
function hostReceiver(form: FunctionTerm, span: Span): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  const self: TypeTerm = { k: "self", span };
  return form.receiver ? { k: "intersection", parts: [self, form.receiver], span } : self;
}

/** Why a class member of a kind the fragment has no lowering for is
 * refused. */
export function classMemberRefusal(member: ts.ClassElement): string {
  if (ts.isGetAccessorDeclaration(member) || ts.isSetAccessorDeclaration(member))
    return "a class accessor is outside the fragment: reading or writing it runs its code, where a member read or write in the model is a plain one";
  if (ts.isIndexSignatureDeclaration(member))
    return "an index signature in a class is outside the fragment: a class's instances are the objects its construction allocates, with the keys it names";
  if (ts.isClassStaticBlockDeclaration(member))
    return "a static block is outside the fragment: it is code the class definition runs, which the class's lowering does not have";
  return "a class member outside the fragment";
}

const REST_CONTRACT =
  "a rest parameter needs a tuple of required positions or an array";

/** A module function's rest typed by its own type parameter `T` that also
 * types something else. The array a call collects is fresh: it holds the
 * actuals and has none of `T`'s other members, so it is no value of `T` (at
 * `T = string[] & { tag: string }` it has no `tag`). */
export const REST_PACK_VALUE: string =
  `${REST_CONTRACT}: a type parameter typing a rest parameter and anything else would make the array a call ` +
  "collects a value of it, which it is not: the array is fresh, with the actuals and none of the " +
  "parameter's other members (at `string[] & { tag: string }` it has no `tag`)";

/** A module function's rest typed by its own type parameter whose bound is
 * no array or tuple of required positions written as one. */
export const REST_PACK_BOUND: string =
  `${REST_CONTRACT}: one typed by a type parameter collects the array its bound states, which must be ` +
  "written as an array or a tuple of required positions";

/** A rest parameter's type, a declared alias read through its equation at
 * the reference's arguments, as TypeScript reads one: the array a call
 * collects is viewed at that equation. */
export function restTerm(scope: TermScope, type: TypeTerm): TypeTerm {
  for (let seen = 0; type.k === "reference" && seen < 16; seen++) {
    const equation = scope.equation?.(type);
    if (!equation) break;
    type = equation;
  }
  return type;
}

/** Why a rest parameter's type is no contract for the array a call
 * collects, by its form. */
export function restRefusal(type: TypeTerm): Modifies<{ values: "any"; spines: "grow" }, string> {
  switch (type.k) {
    case "parameter":
      return `${REST_CONTRACT}: one typed by a declaration's type parameter inside the declaration types its ` +
        "argument lists by a value type parameter's elements, which the heap holds, where an argument pack's " +
        "contract is heap-free";
    case "binder":
      return `${REST_CONTRACT}: one typed by a type parameter is an argument pack only in a function type or a ` +
        "module function, typed by its own parameter; a closure's scheme reads a bound as the meet of its binder " +
        "with it, and argument lists have no meet row";
    case "intersection":
      return `${REST_CONTRACT}: one typed by an intersection would view the fresh array a call collects at the ` +
        "meet of its operands, which has no representation";
    case "tuple":
      return `${REST_CONTRACT}: a tuple with optional or rest elements is several lengths, one signature each`;
    case "array": case "union": case "reference":
      return REST_CONTRACT;
    default:
      return `${REST_CONTRACT}: the array a call collects is no value of a type that is not an array`;
  }
}

export type TermScope = {
  source: SourceFile;
  fail: (node: Node | null, message: string) => never;
  /** A type reference: a binder in scope or a declaration. */
  named: (node: TypeReferenceNode, span: Span, read: (node: TypeNode) => TypeTerm) => TypeTerm;
  /** Whether a reference names the verifier's `Modifies` or `Effects`
   * (`resolvable.d.ts`), by the declaration TypeScript binds it to: a
   * signature's statement of its effect (`statedResult`). A scope without it
   * reads no statement. */
  stated?: (node: TypeReferenceNode) => boolean;
  /** Purely type-directed declared reach `Acc(T)` for a parameter's `"x.**"`
   * or `"x.f.**"` region key in `Effects<P, T>` / `Modifies<P, T>`. */
  reach?: (root: string, path: readonly string[], at: Node, member: Node) => AccPath[];
  /** Whether a reference names the verifier's `Fresh` (`resolvable.d.ts`). */
  fresh?: (node: TypeReferenceNode) => boolean;
  /** Whether a reference names the verifier's `SafeInt` (`resolvable.d.ts`),
   * by the declaration TypeScript binds it to: the safe integers. */
  safeInt?: (node: TypeReferenceNode) => boolean;
  /** Whether a reference names the verifier's `Dense` (`resolvable.d.ts`),
   * by the declaration TypeScript binds it to: a dense array type. */
  dense?: (node: TypeReferenceNode) => boolean;
  /** Whether a reference names the verifier's `AtMost` (`resolvable.d.ts`). */
  atMost?: (node: TypeReferenceNode) => boolean;
  /** Whether a reference names the verifier's `Join` (`resolvable.d.ts`). */
  join?: (node: TypeReferenceNode) => boolean;
  /** Whether a reference names the verifier's `Footprint` (`resolvable.d.ts`). */
  footprint?: (node: TypeReferenceNode) => boolean;
  /** Whether a name is an enclosing bounded effect variable `E extends AtMost<P>`. */
  isEffectParam?: (name: string) => boolean;
  /** The resolved standard-library Awaited alias. Its associated projection
   * is read only through the enclosing descriptor scope. */
  awaited?: AwaitedHook;
  associated?: (input: TypeTerm, span: Span, node: TypeReferenceNode) => TypeTerm;
  /** A resolved associated-result alias expanded in this lexical scope. */
  associatedAlias?: (node: TypeReferenceNode) => TypeAliasDeclaration | null;
  expandingAliases?: Set<TypeAliasDeclaration>;
  /** An annotation states records as the source fragment always has: named,
   * required fields and at most one readonly string index. A declaration body
   * states what its equation says, and Lean decides what lowers. */
  annotation: boolean;
  /** The program's `exactOptionalPropertyTypes` under `strictNullChecks`,
   * which decides whether an optional property `f?: T` admits `undefined`
   * (`f?: T | undefined` when `false`, exact `f?: T` when `true`) and what
   * `-?` makes of an optional field's type. */
  exactOptional?: boolean;
  /** An external declaration's type-level wildcard being read, a type
   * parameter's constraint: the reading of each `any` in it by its span
   * (`wildcardReadings`). */
  wildcard?: Map<string, "unknown" | "never">;
  /** A declaration's own equation, when it is a type literal: its methods'
   * receiver is the declaration, as an interface's are. */
  body?: TypeNode;
  /** A computed key `[x]` or `[o.x]`: the index of the `unique symbol`
   * constant or readonly property it denotes. A scope without it reads no
   * symbol key. */
  symbol?: (name: Identifier | ts.PropertyAccessExpression) => number;
  /** A computed key `[x]` or `[o.x]` naming an entity of a string or number
   * literal type, as an enum member or a constant is: the key its value
   * names; null for any other. */
  literalKey?: (name: Identifier | ts.PropertyAccessExpression) => string | null;
  /** A class member's private name `#x`: the index of the symbol the
   * declaration document lists for it, a key no code outside the class
   * spells. A scope without it reads no private name. */
  privateName?: (name: ts.PrivateIdentifier) => number;
  /** `E.A` and `typeof E` for one of the file's enums: the member's literal
   * type and the enum's object type (SOURCE-CONTRACTS.md, "Enums"); null for any other
   * such node. A scope without it reads neither. */
  enumerated?: EnumeratedHook;
  /** A type TypeScript computes from other types (`COMPUTED`): `typeof x`,
   * `keyof T`, `T[K]`, a template literal type. The scope evaluates it to the
   * equivalent type the fragment states, or refuses it with the reason; `read`
   * reads an operand in this scope. A scope without it reads none. */
  computed?: ComputedHook;
  /** A mapped type's keys, or a library mapped type's key argument
   * (`Record<K, V>`), as the union of literals and primitives TypeScript
   * computes for it, `"a" | "b"` for an alias of those, or null. A scope
   * without it reads the keys as written. */
  keys?: KeysHook;
  /** A mapped type over `keyof X` at a finite record `X`: each property of
   * the type TypeScript resolves it to, with the modifiers it copies from
   * `X` and its own overrides, or null where TypeScript resolves no such
   * record. A scope without it reads only a mapped type writing both. */
  modifiers?: ModifiersHook;
  /** A reference to a declared type alias of an array, a tuple or another
   * alias: its equation at the reference's arguments, or null. A scope
   * without it reads no rest parameter through an alias. */
  equation?: (reference: Extract<TypeTerm, { k: "reference" }>) => TypeTerm | null;
  /** A named type's outer record shape, where the definitions it reaches
   * are complete (`recordShape`, named-record.mts): the record a mapped type
   * whose value is `X[P]` maps at a named X; null where they are not yet
   * complete. A scope without it, or answering null, defers the mapped type
   * (`deferredIdentity`). */
  record?: RecordHook;
  /** What a reference denotes where the definitions it reaches are
   * complete: `-?` without `exactOptionalPropertyTypes` takes `undefined`
   * from an alias's meaning. A scope without it, or answering null, defers
   * such a mapped type (`deferredIdentity`). */
  alias?: AliasHook;
  /** Per-key value transform for a homomorphic mapped type `{ [K in keyof X]: V(X[K]) }`. */
  mappedTransform?: MappedTransformHook;
  /** Call-site-instantiated contract for a generic method whose signature or bounds
   * mention computed/mapped forms over its own type parameters. */
  computedMethod?: ComputedMethodHook;
  /** Elaborates `@requires` clauses written on a function type node (or its
   * enclosing type alias / parameter declaration) onto its signatures. */
  functionRequires?: (node: ts.FunctionTypeNode, clauses: readonly string[],
    forms: Extract<TypeTerm, { k: "function" }>[], paramNames: readonly string[],
    hasReceiver: boolean) => Extract<TypeTerm, { k: "function" }>[];
};

/** The hooks of a scope its readers pass on or implement apart from it:
 * functions of their arguments, which take no receiver. */
export type AwaitedHook = (node: TypeReferenceNode) => boolean;
export type EnumeratedHook = (node: TypeNode, span: Span) => TypeTerm | null;
export type ComputedHook = (node: TypeNode, span: Span, read: (node: TypeNode) => TypeTerm) => TypeTerm;
export type KeysHook = (node: TypeNode) => TypeTerm | null;
export type ModifiersHook = (node: ts.MappedTypeNode) => readonly MappedMember[] | null;
export type RecordHook = (reference: Extract<TypeTerm, { k: "reference" }>, fail: (message: string) => never) => TypeTerm | null;
/** What a reference denotes, where the definitions it reaches are complete
 * (`aliasMeaning`, named-record.mts): `"record"` for a record written as one,
 * which holds no `undefined`, an alias's equation at the reference's
 * arguments otherwise; null where the definitions are not yet complete. */
export type AliasHook = (reference: Extract<TypeTerm, { k: "reference" }>, fail: (message: string) => never) => TypeTerm | "record" | null;
export type MappedTransform = {
  id: string;
  apply: (fieldType: TypeTerm, keyTerm: TypeTerm, span: Span) => TypeTerm;
};
export type MappedTransformHook = (node: ts.MappedTypeNode, objectNode: TypeNode | null, keyName: string) => MappedTransform | null;
export type ComputedMethodHook = (member: ts.MethodSignatureDeclaration, span: Span) => TypeTerm | null;

/** The type forms TypeScript computes from other types, as the syntax kind a
 * refusal names. Their meaning is the type TypeScript computes, which the
 * declaration reader evaluates (SOURCE-CONTRACTS.md, "Computed types"). */
export function computedForm(node: TypeNode): Modifies<{ values: "any"; spines: "grow" }, string | null> {
  if (ts.isTypeQueryNode(node)) return "typeof";
  if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.KeyOfKeyword) return "keyof";
  if (ts.isIndexedAccessTypeNode(node)) return "an indexed access type";
  if (ts.isTemplateLiteralTypeNode(node)) return "a template literal type";
  if (ts.isConditionalTypeNode(node)) return "a conditional type";
  // `number & string` is `never`, `string & "a"` is `"a"`: TypeScript
  // reduces an intersection of primitives and literals.
  if (ts.isIntersectionTypeNode(node) && intersectionOperands(node).every(t =>
      ts.isLiteralTypeNode(t) || PRIMITIVE_KEYWORDS.includes(t.kind)))
    return "an intersection of primitives";
  return null;
}

/** A generic type alias whose equation is a type TypeScript computes
 * (`computedForm`), `type ElementOf<T> = T[number]`, `type Keys<T> = keyof T`,
 * or is an application of another such alias, or an application one of whose
 * arguments is such a type, `type Omit<T, K> = Pick<T, Exclude<keyof T, K>>`:
 * over its parameters it is known only at an application, so it has no
 * equation of its own, and each reference to it is a computed type, evaluated
 * at the reference's arguments (`computed-types.mts`). `aliasOf` is the alias
 * a reference names, if any. */
export function computedAlias(node: Node, aliasOf: (reference: TypeReferenceNode) => TypeAliasDeclaration | null,
    seen: Set<Node> = new Set(), isLibrary?: (node: Node) => boolean): node is TypeAliasDeclaration {
  if (!isTypeAlias(node) || !node.typeParameters?.length || seen.has(node)) return false;
  seen.add(node);
  const isLib = isLibrary?.(node) === true;
  const computed = (reference: TypeReferenceNode): boolean => {
    const target = aliasOf(reference);
    return !!target && computedAlias(target, aliasOf, new Set(seen), isLibrary);
  };
  const computedArg = (arg: TypeNode): boolean => {
    const a = unwrap(arg);
    return computedForm(a) !== null || ts.isMappedTypeNode(a) ||
      (ts.isIntersectionTypeNode(a) && intersectionOperands(a).some(computedArg)) ||
      (ts.isTypeReferenceNode(a) && (computed(a) || (a.typeArguments ?? []).some(computedArg)));
  };
  // A user/non-library generic mapped-type alias (or intersection containing
  // one, e.g. `AllInputDefs<T>`, `AllSharedCollections<T>`) is expanded at each
  // concrete application. Standard-library mapped aliases (`Partial`,
  // `Readonly`, `Required`, `Pick`, `Record`) remain handled by `libraryTerm`.
  const computedPart = (part: TypeNode): boolean => {
    const a = unwrap(part);
    if (computedForm(a) !== null) return true;
    if (ts.isMappedTypeNode(a) && !isLib) return true;
    if (ts.isIntersectionTypeNode(a)) return intersectionOperands(a).some(computedPart);
    if (ts.isTypeReferenceNode(a)) return computed(a) || (a.typeArguments ?? []).some(computedArg);
    return false;
  };
  return computedPart(node.type);
}

const PRIMITIVE_KEYWORDS: ts.SyntaxKind[] = [ts.SyntaxKind.NullKeyword, ts.SyntaxKind.UndefinedKeyword,
  ts.SyntaxKind.BooleanKeyword, ts.SyntaxKind.NumberKeyword, ts.SyntaxKind.StringKeyword,
  ts.SyntaxKind.BigIntKeyword, ts.SyntaxKind.SymbolKeyword, ts.SyntaxKind.VoidKeyword];

/** An intersection's operands, nested intersections and parentheses flattened. */
function intersectionOperands(node: ts.IntersectionTypeNode): Modifies<{ values: "any"; spines: "grow" }, TypeNode[]> {
  const operands: TypeNode[] = [];
  const flatten = (t: TypeNode): void => {
    t = unwrap(t);
    if (ts.isIntersectionTypeNode(t)) t.types.forEach(flatten);
    else operands.push(t);
  };
  flatten(node);
  return operands;
}

type FunctionTerm = Extract<TypeTerm, { k: "function" }>;

const spanOf = (scope: TermScope, node: Node): Modifies<{ values: "any"; spines: "grow" }, Span> => [node.getStart(scope.source), node.end];

const unwrap = (node: TypeNode): Modifies<{ values: "any"; spines: "grow" }, TypeNode> => {
  while (ts.isParenthesizedTypeNode(node)) node = node.type;
  return node;
};

/** `x?: T` is `T | undefined` where the parameter is read: `undefined` is the
 * value bound when a call omits that position. */
export function optionalTerm(type: TypeTerm, span: Span): Modifies<{}, TypeTerm> {
  if (type.k === "atom" && type.name === "undefined") return type;
  if (type.k === "union") {
    for (let i = 0; i < type.parts.length; i++) {
      const p = type.parts[i];
      if (p && p.k === "atom" && p.name === "undefined") return type;
    }
  }
  return { k: "union", parts: [type, { k: "atom", name: "undefined", span }], span };
}

/** A rest parameter's reading as a signature (`restPositions`): its
 * positions, or the element of any number of further arguments. */
export type RestPositions = { k: "positions"; positions: TypeTerm[] } | { k: "element"; element: TypeTerm };

/** The rest parameter's contract as positions of the signature: a tuple of
 * required positions is a fixed number of further arguments, an array, mutable
 * or readonly, any number of them. Anything else has no reading as a
 * signature. `k` decides the arm. */
export function restPositions(type: TypeTerm): Modifies<{ values: "any"; spines: "grow" }, RestPositions | null> {
  // The array a call collects is fresh: it is an array of its element, and
  // viewing it as `readonly` gives up only writes.
  if (type.k === "array") return { k: "element", element: type.element };
  if (type.k === "tuple" && !type.optional.length && type.rest === null)
    return { k: "positions", positions: type.required };
  return null;
}

/** The readings of each `any` in a type-level wildcard of an external
 * declaration, a type parameter's constraint, by its span: the top type at
 * its position, `unknown` at a positive one and `never` at a parameter's,
 * each parameter flipping the polarity, as the declarations a program is
 * checked against read it (`shadow-contracts.mts`). Such a type constrains
 * types; no value has it. */
export function wildcardReadings(node: Node, source: SourceFile): Map<string, "unknown" | "never"> {
  const readings = new Map<string, "unknown" | "never">();
  const visit = (n: Node, positive: boolean): void => {
    if (n.kind === ts.SyntaxKind.AnyKeyword) {
      readings.set(`${n.getStart(source)}:${n.end}`, positive ? "unknown" : "never");
      return;
    }
    if (ts.isParameterDeclaration(n)) {
      if (n.type) visit(n.type, !positive);
      return;
    }
    n.forEachChild(child => { visit(child, positive); });
  };
  visit(node, true);
  return readings;
}

export function typeTerm(scope: TermScope, node: TypeNode | undefined, at: Node | null = null): TypeTerm {
  const term = readTypeTerm(scope, node, at);
  const location = node ?? at;
  if (scope.annotation && location)
    validateAnnotation(term, (_span, message) => scope.fail(location, message));
  return term;
}

/** The type a parameter without an annotation states by its literal
 * default, as TypeScript's `isolatedDeclarations` declares it
 * (SOURCE-CONTRACTS.md, "Types stated by annotations"): `true` or `false` a
 * `boolean`, a numeric literal a `number` and a bigint literal a `bigint`,
 * each also under one `-`, a string literal or a template without
 * substitutions a `string`: the literal's type widened, so a caller may pass
 * any value of its kind; parentheses around the default or its operand are
 * transparent, as TypeScript gives them one meaning. `null` for any other
 * node. */
export function literalDefaultName(p: Node): Modifies<{ values: "any"; spines: "grow" }, "boolean" | "number" | "bigint" | "string" | null> {
  if (!ts.isParameterDeclaration(p) || p.type || !p.initializer) return null;
  const written = unparenthesized(p.initializer);
  const value = ts.isPrefixUnaryExpression(written) && written.operator === ts.SyntaxKind.MinusToken ?
    unparenthesized(written.operand) : written;
  if (ts.isNumericLiteral(value)) return "number";
  if (ts.isBigIntLiteral(value)) return "bigint";
  if (value !== written) return null;
  if (value.kind === ts.SyntaxKind.TrueKeyword || value.kind === ts.SyntaxKind.FalseKeyword) return "boolean";
  if (ts.isStringLiteral(value) || ts.isNoSubstitutionTemplateLiteral(value)) return "string";
  return null;
}

function readTypeTerm(scope: TermScope, node: TypeNode | undefined, at: Node | null): TypeTerm {
  if (!node) {
    const stated = at ? literalDefaultName(at) : null;
    if (at && stated) return { k: "atom", name: stated, span: spanOf(scope, at) };
    return scope.fail(at, "missing type annotation");
  }
  const span = spanOf(scope, node);
  const atom = (name: Extract<TypeTerm, { k: "atom" }>["name"]): TypeTerm => ({ k: "atom", name, span });
  switch (node.kind) {
    case ts.SyntaxKind.NullKeyword: return atom("null");
    case ts.SyntaxKind.UndefinedKeyword: return atom("undefined");
    case ts.SyntaxKind.BooleanKeyword: return atom("boolean");
    case ts.SyntaxKind.NumberKeyword: return atom("number");
    case ts.SyntaxKind.StringKeyword: return atom("string");
    case ts.SyntaxKind.BigIntKeyword: return atom("bigint");
    case ts.SyntaxKind.SymbolKeyword: return atom("symbol");
    case ts.SyntaxKind.UnknownKeyword: return atom("unknown");
    // A declaration's `any` constrains nothing, and `unknown` says exactly
    // that: what the library returns at it is assumed to be anything, and what
    // it accepts at it may be anything. TypeScript's `any` also converts to
    // every type; nothing here inherits that. An annotation of the checked
    // source states its own types, and `any` stays outside them.
    case ts.SyntaxKind.AnyKeyword:
      if (!scope.annotation) return atom(scope.wildcard?.get(spanOf(scope, node).join(":")) ?? "unknown");
      break;
    case ts.SyntaxKind.NeverKeyword: return atom("never");
    case ts.SyntaxKind.VoidKeyword: return atom("void");
    case ts.SyntaxKind.ObjectKeyword: return atom("object");
  }
  if (ts.isTypeLiteralNode(node) && !node.members.length) return emptyObject(span);
  if (ts.isParenthesizedTypeNode(node)) return typeTerm(scope, node.type);
  if (ts.isUnionTypeNode(node)) {
    const parts: TypeTerm[] = [];
    for (const t of node.types) parts.push(typeTerm(scope, t));
    return { k: "union", parts, span };
  }
  if (ts.isIntersectionTypeNode(node)) return intersection(scope, node, span);
  if (ts.isArrayTypeNode(node))
    return { k: "array", presence: "readable", readonly: false, element: typeTerm(scope, node.elementType), span };
  if (ts.isTupleTypeNode(node)) return tuple(scope, node, false, span);
  if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.ReadonlyKeyword) {
    // `readonly T[]` and `readonly [..]`: the same contract as a view.
    const inner = unwrap(node.type);
    if (ts.isArrayTypeNode(inner))
      return { k: "array", presence: "readable", readonly: true, element: typeTerm(scope, inner.elementType), span };
    if (ts.isTupleTypeNode(inner)) return tuple(scope, inner, true, span);
    return scope.fail(node, "readonly applies to an array or tuple type");
  }
  // `unique symbol`, which TypeScript admits only on a constant or a readonly
  // static, is the type of that one symbol: read here, as an annotation, it
  // is a symbol. Which symbol it is, a key types name, is the declaration's
  // identity (`symbols` of the declaration document); an imported constant's
  // value is that singleton (`valueOf` in `declaration-graph.mts`).
  if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.UniqueKeyword &&
      unwrap(node.type).kind === ts.SyntaxKind.SymbolKeyword)
    return atom("symbol");
  if (ts.isLiteralTypeNode(node)) {
    // `literal` is declared as a bare Node, so it too is read by predicate.
    const literal = node.literal;
    if (literal.kind === ts.SyntaxKind.NullKeyword) return atom("null");
    if (literal.kind === ts.SyntaxKind.TrueKeyword || literal.kind === ts.SyntaxKind.FalseKeyword)
      return { k: "literal", name: literal.kind === ts.SyntaxKind.TrueKeyword ? "true" : "false",
        text: literal.kind === ts.SyntaxKind.TrueKeyword ? "true" : "false", span };
    // The literal's value: a string without its quotes, a number as its
    // decimal spelling.
    // A template without holes, `\`a\rb\``, is its cooked string, as a
    // template expression's is.
    if (ts.isStringLiteral(literal) || ts.isNoSubstitutionTemplateLiteral(literal))
      return { k: "literal", name: "string", text: literal.text, span };
    // A numeric literal type, possibly negated (`-1`, `-5n`).
    const negated = ts.isPrefixUnaryExpression(literal) &&
      literal.operator === ts.SyntaxKind.MinusToken ? literal.operand : null;
    const numeric = negated ?? literal;
    if (ts.isNumericLiteral(numeric)) {
      const lexeme = numericLexeme(numeric, scope.source);
      if (lexeme === null) scope.fail(literal, "non-decimal numeric literal type");
      return { k: "literal", name: "number", text: (negated ? "-" : "") + lexeme, span };
    }
    if (ts.isBigIntLiteral(numeric))
      return { k: "literal", name: "bigint", text: bigintText(numeric.text, negated !== null), span };
    return scope.fail(literal, "literal type outside the fragment");
  }
  // A type literal of construct signatures only, `{ new (): T }`, is the
  // constructor type they state, as `new () => T` is; several are overloads,
  // each a construct signature of the one value.
  if (ts.isTypeLiteralNode(node) && node.members.length &&
      node.members.every(ts.isConstructSignatureDeclaration)) {
    const forms: TypeTerm[] = [];
    for (const m of node.members)
      if (ts.isConstructSignatureDeclaration(m)) forms.push(...constructorForms(scope, m, span));
    const [only] = forms;
    return forms.length === 1 && only ? only : { k: "intersection", parts: forms, span };
  }
  if (ts.isTypeLiteralNode(node))
    return members(scope, node.members, node, span, node === scope.body ? true : "nested");
  if (ts.isMappedTypeNode(node)) {
    const computed = scope.computed;
    if (!scope.mappedTransform && computed && isTransformingMappedNode(node))
      return computed(node, span, part => typeTerm(scope, part));
    return expandMapped(mapped(scope, node), span, message => scope.fail(node, message), scope.record, scope.alias);
  }
  if (ts.isFunctionTypeNode(node)) {
    // A rest admitting no argument list, `(...args: never) => R`: no call
    // is possible, and the type is every value with call code.
    const typeParameters = node.typeParameters;
    const reqClauses = scope.functionRequires ? functionTypeRequiresTags(node) : [];
    const last = node.parameters[node.parameters.length - 1];
    if (!typeParameters?.length && last?.dotDotDotToken && last.type) {
      const rest = typeTerm(scope, last.type, last);
      if (rest.k === "atom" && rest.name === "never") {
        if (reqClauses.length > 0)
          scope.fail(node, "a precondition (`@requires`) on a function type with a rest parameter");
        return atom("function");
      }
    }
    if (!typeParameters?.length) {
      let forms = signatures(scope, node.parameters, node.type, node, span);
      const functionRequires = scope.functionRequires;
      if (reqClauses.length > 0 && functionRequires) {
        if (node.parameters.some(p => !clauseParameterName(p)))
          scope.fail(node, "a precondition (`@requires`) on a function type whose parameters are not named, or one with a rest parameter");
        const head = node.parameters[0];
        const hasReceiver = !!head && ts.isIdentifier(head.name) && head.name.text === "this";
        const paramNames = node.parameters.map(p => ts.isIdentifier(p.name) ? p.name.text : "");
        forms = functionRequires(node, reqClauses, forms, paramNames, hasReceiver);
      }
      return oneTerm(forms, span);
    }
    if (reqClauses.length > 0)
      scope.fail(node, "a precondition (`@requires`) on a generic function type is outside the fragment");
    // A generic function type, `<A>(x: A) => R`, in a declaration or an
    // annotation, is a scheme whose signatures take any receiver, or the one
    // a `this` parameter states.
    if (!node.type) scope.fail(node, "generic function types are outside the fragment");
    const { binders, forms } = quantified(scope, typeParameters, node.parameters, node.type, node, span);
    return { k: "scheme", binders,
      signatures: forms.map(m => ({ ...m, receiver: m.receiver ?? { k: "atom", name: "unknown", span } })), span };
  }
  // `new (params) => R`: a construct signature per accepted argument list. It
  // has no receiver; its rest, if any, is a function's.
  if (ts.isConstructorTypeNode(node)) {
    // A rest admitting no argument list, `abstract new (...args: never) => R`:
    // no construction is possible, and the type is every class value.
    const last = node.parameters[node.parameters.length - 1];
    if (!node.typeParameters?.length && last?.dotDotDotToken && last.type) {
      const rest = typeTerm(scope, last.type, last);
      if (rest.k === "atom" && rest.name === "never") return atom("class");
    }
    const forms = constructorForms(scope, node, span);
    const [only] = forms;
    return forms.length === 1 && only ? only : { k: "intersection", parts: forms, span };
  }
  if ((ts.isTypeReferenceNode(node) && node.typeName.kind !== ts.SyntaxKind.Identifier) || ts.isTypeQueryNode(node)) {
    const enumerated = scope.enumerated?.(node, span);
    if (enumerated) return enumerated;
  }
  // A qualified name is the scope's to read (a namespace member), or to refuse.
  if (ts.isTypeReferenceNode(node)) {
    if (scope.stated?.(node))
      return scope.fail(node, WITHIN_PLACE);
    if (scope.fresh?.(node))
      return scope.fail(node, FRESH_PLACE);
    if (scope.atMost?.(node))
      return scope.fail(node, "`AtMost<P>` is only allowed as the constraint of an effect parameter on a function declaration");
    if (scope.join?.(node))
      return scope.fail(node, "`Join<E, P>` is only allowed as an effect argument at a call site");
    if (scope.footprint?.(node)) {
      if (node.typeArguments?.length) return scope.fail(node, "`Footprint` takes no type argument");
      return atom("unknown");
    }
    if (ts.isIdentifier(node.typeName) && !node.typeArguments?.length && scope.isEffectParam?.(node.typeName.text))
      return scope.fail(node, `effect parameter \`${node.typeName.text}\` cannot be used in a value type position`);
    if (scope.safeInt?.(node)) {
      if (node.typeArguments?.length) return scope.fail(node, "`SafeInt` takes no type argument");
      return atom("safeInt");
    }
    if (scope.dense?.(node)) {
      const [argument, ...others] = node.typeArguments ?? [];
      if (!argument || others.length) return scope.fail(node, "`Dense` takes one array type argument: `Dense<T[]>`");
      const inner = typeTerm(scope, argument);
      if (inner.k !== "array") return scope.fail(argument, "`Dense` requires an array type: `Dense<T[]>` or `Dense<readonly T[]>`");
      return { ...inner, presence: "dense", span };
    }
    if (scope.awaited?.(node)) {
      const [argument, ...others] = node.typeArguments ?? [];
      if (!argument || others.length) return scope.fail(node, "Awaited requires one type argument");
      const associated = scope.associated;
      if (!associated) return scope.fail(node, "Awaited requires a resolution-qualified scope");
      return associated(typeTerm(scope, argument), span, node);
    }
    const alias = scope.associatedAlias?.(node);
    if (alias) {
      if (scope.expandingAliases?.has(alias)) return scope.fail(node,
        "a recursive associated-result alias is outside the fragment");
      const parameters = alias.typeParameters ?? [];
      const arguments_ = node.typeArguments ?? [];
      if (arguments_.length !== parameters.length || parameters.some(p => p.constraint || p.defaultType))
        return scope.fail(node, "an associated-result alias requires all unbounded arguments explicitly");
      const inputs: TypeTerm[] = [];
      for (const argument of arguments_) inputs.push(typeTerm(scope, argument));
      const expandingAliases = new Set(scope.expandingAliases ?? []);
      expandingAliases.add(alias);
      const inner: TermScope = { ...scope, source: alias.getSourceFile(), expandingAliases,
        awaited: reference => {
          const name = reference.typeName;
          return !(ts.isIdentifier(name) && parameters.some(p => p.name.text === name.text)) &&
            (scope.awaited?.(reference) ?? false);
        },
        associatedAlias: reference => {
          const name = reference.typeName;
          return ts.isIdentifier(name) && parameters.some(p => p.name.text === name.text)
            ? null : scope.associatedAlias?.(reference) ?? null;
        },
        named(reference, position, read) {
          const name = reference.typeName;
          const index = ts.isIdentifier(name)
            ? parameters.findIndex(p => p.name.text === name.text) : -1;
          if (index < 0) return scope.named(reference, position, read);
          const input = inputs[index];
          if (!input || reference.typeArguments?.length) return scope.fail(reference,
            "an alias parameter takes no type arguments");
          return input;
        } };
      return typeTerm(inner, alias.type, alias);
    }
    return scope.named(node, span, part => typeTerm(scope, part));
  }
  const computed = scope.computed;
  if (computedForm(node) !== null && computed)
    return computed(node, span, part => typeTerm(scope, part));
  // `x is T` and `asserts x is T` are a signature's result only, which
  // `signatures` reads as a promise signature beside the plain one.
  if (ts.isTypePredicateNode(node))
    return scope.fail(node, "a type predicate (`x is T`) is a function's result, which states it as a promise about a parameter");
  return scope.fail(node, `type outside the fragment (${ts.SyntaxKind[node.kind]})`);
}

/** A construct signature's forms, one per accepted argument list: it has no
 * receiver, and its rest, if any, is a function's. */
function constructorForms(scope: TermScope, node: ts.ConstructorTypeNode | ts.ConstructSignatureDeclaration,
    span: Span): TypeTerm[] {
  if (ts.isConstructorTypeNode(node) && node.modifiers?.length)
    scope.fail(node, "an abstract constructor type is outside the fragment");
  if (!node.type) scope.fail(node, "a constructor type needs its result type");
  const construct = (f: FunctionTerm): Extract<TypeTerm, { k: "constructor" }> => {
    if (f.receiver) scope.fail(node, "a constructor type has no receiver");
    return { k: "constructor", effect: f.effect, params: f.params, rest: f.rest, result: f.result, span };
  };
  // A generic construct signature, `new <A>(x: A) => C<A>`, is a scheme of
  // construct signatures: a class value meeting each at every instance.
  const typeParameters = node.typeParameters;
  if (typeParameters?.length) {
    const { binders, forms } = quantified(scope, typeParameters, node.parameters, node.type, node, span);
    return [{ k: "scheme", binders, signatures: forms.map(construct), span }];
  }
  return signatures(scope, node.parameters, node.type, node, span).map(construct);
}

/** A mapped type `{ [P in K]: V }` whose value does not name its key `P`:
 * the key and value terms as read, and its modifiers. Over a key union
 * nothing is copied, so a `-` modifier states nothing; over `keyof X`, X's
 * are copied where none is written, and each member's are TypeScript's. */
export type Mapped = { key: TypeTerm; value: TypeTerm; optional: boolean; readonly: boolean;
  exact?: boolean;
  members?: readonly MappedMember[]; identity?: Identity; transform?: MappedTransform };
/** A mapped type whose value is `X[P]`, `P` its key and `X` a type that
 * names no `P`: over `keyof X`, X's own members and indexes (`Readonly`,
 * `Partial`, `Required`); over a key union `K`, the fields of X that K names
 * (`Pick`). Each modifier is added (`+`, or written alone), removed (`-`), or
 * kept from X where none is written. `exact` is whether the program reads
 * an optional property's type exactly (`exactOptionalPropertyTypes`), which
 * decides the value type `-?` gives an optional field; null where the scope
 * reading the mapped type does not state the program's option. */
export type Identity = { object: TypeTerm; homomorphic: boolean; readonlyMod: Modifier; optionalMod: Modifier;
  exact: boolean | null; constant?: TypeTerm; transform?: MappedTransform; stringOnly?: boolean };
export type Modifier = "keep" | "add" | "remove";
/** A property of a mapped type over `keyof X` and its modifiers. */
export type MappedMember = { name: string; optional: boolean; readonly: boolean };

/** Match `keyof X` or `keyof X & string` (or `string & keyof X`) as a
 * homomorphic mapped type constraint. */
function keyofConstraint(node: TypeNode | undefined): Modifies<{ values: "any"; spines: "grow" }, { target: TypeNode; stringOnly: boolean } | null> {
  if (!node) return null;
  const u = unwrap(node);
  if (ts.isTypeOperatorNode(u) && u.operator === ts.SyntaxKind.KeyOfKeyword)
    return { target: u.type, stringOnly: false };
  if (ts.isIntersectionTypeNode(u)) {
    const ops = intersectionOperands(u);
    let target: TypeNode | null = null;
    let hasString = false;
    for (const op of ops) {
      if (ts.isTypeOperatorNode(op) && op.operator === ts.SyntaxKind.KeyOfKeyword) {
        if (target) return null;
        target = op.type;
      } else if (op.kind === ts.SyntaxKind.StringKeyword) {
        hasString = true;
      } else {
        return null;
      }
    }
    if (target && hasString) return { target, stringOnly: true };
  }
  return null;
}

/** Whether a mapped type `{ [K in keyof X]: V }` or `{ [K in keyof X & string]: V }`
 * transforms each key's value (i.e. `V` names `K`, and is not the plain identity `X[K]`). */
export function isTransformingMappedNode(node: ts.MappedTypeNode): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  const kc = keyofConstraint(node.typeParameter.constraint);
  if (!kc) return false;
  const value = node.type;
  if (!value) return false;
  const name = node.typeParameter.name.text;
  const names = (t: Node): boolean =>
    (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && t.typeName.text === name) ||
    (t.forEachChild(names) ?? false);
  if (!names(value)) return false;
  if (!kc.stringOnly && ts.isIndexedAccessTypeNode(value) && ts.isTypeReferenceNode(value.indexType) &&
      ts.isIdentifier(value.indexType.typeName) && value.indexType.typeName.text === name && !value.indexType.typeArguments &&
      !names(value.objectType))
    return false;
  return true;
}

export function mapped(scope: TermScope, node: ts.MappedTypeNode): Mapped {
  if (node.nameType) scope.fail(node, "a mapped type with an 'as' clause is outside the fragment");
  if (node.members?.length) scope.fail(node, "a mapped type with members is outside the fragment");
  const parameter = node.typeParameter;
  const name = parameter.name.text;
  const names = (t: Node): boolean =>
    (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && t.typeName.text === name) ||
    (t.forEachChild(names) ?? false);
  const modifier = (token: Node | undefined): Modifier =>
    !token ? "keep" : token.kind === ts.SyntaxKind.MinusToken ? "remove" : "add";
  // `{ [P in keyof X]: X[P] }` or `{ [P in K]: X[P] }`: the value indexes a
  // type naming no `P` by the key itself.
  const value = node.type;
  const constraint0 = parameter.constraint;
  if (value && ts.isIndexedAccessTypeNode(value) && ts.isTypeReferenceNode(value.indexType) &&
      ts.isIdentifier(value.indexType.typeName) && value.indexType.typeName.text === name && !value.indexType.typeArguments &&
      !names(value.objectType) && constraint0) {
    // The same type written twice: the same nodes, leaves spelled alike.
    const same = (a: Node, b: Node): boolean => {
      if (a.kind !== b.kind) return false;
      const as: Node[] = [], bs: Node[] = [];
      a.forEachChild(c => void as.push(c));
      b.forEachChild(c => void bs.push(c));
      if (!as.length && !bs.length) return a.getText(a.getSourceFile()) === b.getText(b.getSourceFile());
      return as.length === bs.length && as.every((c, i) => { const d = bs[i]; return !!d && same(c, d); });
    };
    const keyofObject = (t: TypeNode | undefined): boolean => !!t && ts.isTypeOperatorNode(t) &&
      t.operator === ts.SyntaxKind.KeyOfKeyword && same(t.type, value.objectType);
    const homomorphic = keyofObject(constraint0);
    // Over a type parameter bounded by `keyof X` (`Pick`'s `K`) TypeScript
    // copies X's modifiers too; over any other key union it copies none,
    // and that form is refused below.
    const bound = (t: TypeNode): TypeNode | undefined => {
      if (!ts.isTypeReferenceNode(t) || !ts.isIdentifier(t.typeName) || t.typeArguments) return undefined;
      const k = t.typeName.text;
      for (let n: Node | undefined = node.parent; n; n = n.parent) {
        const own = (isTypeAlias(n) || ts.isInterfaceDeclaration(n) ? n.typeParameters : undefined)
          ?.find(q => q.name.text === k);
        if (own) return own.constraint;
      }
      return undefined;
    };
    if (homomorphic || keyofObject(bound(constraint0))) {
    const object = typeTerm(scope, value.objectType);
    // Over `keyof X` the keys are X's own, read from X when it is known;
    // the key term then names nothing.
    const key: TypeTerm = homomorphic ? { k: "atom", name: "never", span: [constraint0.pos, constraint0.end] }
      : scope.keys?.(constraint0) ?? typeTerm(scope, constraint0, parameter);
    return { key, value: object, optional: false, readonly: false,
      identity: { object, homomorphic, readonlyMod: modifier(node.readonlyToken), optionalMod: modifier(node.questionToken),
        exact: scope.exactOptional ?? null } };
    }
  }
  const constraint = parameter.constraint;
  const kc = keyofConstraint(constraint);
  // Homomorphic mapped type transforming each key's value `X[P]` (e.g.
  // `{ readonly [K in keyof Defs]: Defs[K] extends ... ? ... : ... }`, or
  // `{ [K in keyof T & string]: ... }`), or a non-homomorphic transforming
  // mapped type over a concrete literal key union (`{ [K in LazyKeys<T>]: ... }`).
  if (node.type && names(node.type)) {
    if (kc && constraint && scope.mappedTransform) {
      const transform = scope.mappedTransform(node, kc.target, name);
      if (transform) {
        const object = typeTerm(scope, kc.target);
        const key: TypeTerm = { k: "atom", name: "never", span: [constraint.pos, constraint.end] };
        return { key, value: object, optional: false, readonly: false,
          identity: { object, homomorphic: true, readonlyMod: modifier(node.readonlyToken),
            optionalMod: modifier(node.questionToken), exact: scope.exactOptional ?? null,
            ...(kc.stringOnly ? { stringOnly: true } : {}), transform } };
      }
    }
    if (!kc && constraint && scope.mappedTransform) {
      const transform = scope.mappedTransform(node, null, name);
      if (transform) {
        const plus = (token: Node | undefined, keyword: ts.SyntaxKind) =>
          !!token && (token.kind === keyword || token.kind === ts.SyntaxKind.PlusToken);
        const key = scope.keys?.(constraint) ?? typeTerm(scope, constraint, parameter);
        return { key, value: { k: "atom", name: "never", span: [node.type.pos, node.type.end] },
          optional: plus(node.questionToken, ts.SyntaxKind.QuestionToken),
          readonly: plus(node.readonlyToken, ts.SyntaxKind.ReadonlyKeyword),
          ...(scope.exactOptional === undefined ? {} : { exact: scope.exactOptional }),
          transform };
      }
    }
    scope.fail(node, "a mapped type's value names its key");
  }
  if (!node.type) scope.fail(node, "a mapped type needs a value type");
  // Homomorphic mapped type with a fixed value `{ [mod] [P in keyof X][mod]: V }`:
  // iterate X's record shape (directly or deferred at a named X) to preserve/override
  // X's modifiers and index signatures without requiring TS's property list.
  if (kc && constraint) {
    const object = typeTerm(scope, kc.target);
    const constant = typeTerm(scope, node.type);
    const key: TypeTerm = { k: "atom", name: "never", span: [constraint.pos, constraint.end] };
    return { key, value: object, optional: false, readonly: false,
      identity: { object, homomorphic: true, readonlyMod: modifier(node.readonlyToken),
        optionalMod: modifier(node.questionToken), exact: scope.exactOptional ?? null,
        ...(kc.stringOnly ? { stringOnly: true } : {}), constant } };
  }
  const plus = (token: Node | undefined, keyword: ts.SyntaxKind) =>
    !!token && (token.kind === keyword || token.kind === ts.SyntaxKind.PlusToken);
  const key = parameter.constraint && scope.keys?.(parameter.constraint);
  return { key: key ?? typeTerm(scope, parameter.constraint, parameter), value: typeTerm(scope, node.type),
    optional: plus(node.questionToken, ts.SyntaxKind.QuestionToken),
    readonly: plus(node.readonlyToken, ts.SyntaxKind.ReadonlyKeyword),
    ...(scope.exactOptional === undefined ? {} : { exact: scope.exactOptional }) };
}

/** A mapped type at a known key, as TypeScript expands it: over string and
 * number literals, one field per property they name; over `string`, a string
 * index, which `number` and every string literal add nothing to; over
 * `number`, a number index, which number literals add nothing to; over
 * `symbol`, a symbol index. Its value does not name the key, so every field
 * and index has the one value type. A type parameter is refused. */
export function expandMapped(m: Mapped, span: Span, fail: (message: string) => never,
    record?: RecordHook, alias?: AliasHook): TypeTerm {
  if (m.identity) return expandIdentity(m.identity, m.key, span, fail, record, alias);
  // Rule **mapped-literal-keys** (SOURCE-CONTRACTS.md, "Computed types"):
  // `{ [P in L]: V }` over a union `L` of string and number literals is one
  // field per literal, named by it, required and writable unless the mapped
  // type adds `?` or `readonly`, its value `V` with `P` the literal itself
  // (a number literal stays a number).
  const transform = m.transform;
  if (transform) {
    const keys: { name: string; key: TypeTerm }[] = [];
    const collect = (t: TypeTerm): void => {
      if (t.k === "union") t.parts.forEach(collect);
      else if (t.k === "literal" && (t.name === "string" || t.name === "number")) {
        const name = t.name === "number" ? numericKey(t.text) : t.text;
        if (!keys.some(k => k.name === name)) keys.push({ name, key: { ...t, span } });
      } else if (!(t.k === "atom" && t.name === "never")) {
        fail("rule mapped-literal-keys: a mapped type's value names its key, over keys that are not literals");
      }
    };
    collect(m.key);
    if (!keys.length) return emptyObject(span);
    const neverTerm: TypeTerm = { k: "atom", name: "never", span };
    const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
    for (const { name, key } of keys) {
      const value = transform.apply(neverTerm, key, span);
      fields.push({
        name,
        optional: m.optional,
        readonly: m.readonly,
        type: m.optional && m.exact === false ? optionalTerm(value, span) : value,
        span,
      });
    }
    return { k: "object", fields, stringIndex: null, calls: [], span };
  }
  const keys: TypeTerm[] = [];
  const flatten = (t: TypeTerm): void => {
    if (t.k === "union") t.parts.forEach(flatten);
    else if (!(t.k === "atom" && t.name === "never")) keys.push(t);
  };
  flatten(m.key);
  const atom = (name: string) => keys.some(k => k.k === "atom" && k.name === name);
  const index = { readonly: m.readonly, value: m.value, span };
  const indexes = {
    // `string` absorbs every string and number key, `number` every number
    // literal.
    stringIndex: atom("string") ? index : null,
    ...(atom("number") && !atom("string") ? { numberIndex: index } : {}),
    ...(atom("symbol") ? { symbolIndex: index } : {}),
  };
  if (atom("string") || atom("number") || atom("symbol")) {
    if (m.members) fail("a mapped type over `keyof` an indexed type copies its index modifiers, which the reader does not read");
    if (keys.some(k => !(k.k === "atom" && (k.name === "string" || k.name === "number" || k.name === "symbol")) &&
        !(k.k === "literal" && (k.name === "string" || k.name === "number"))))
      fail("a mapped type's keys must be strings, numbers, symbols or their literals");
    if (m.optional) fail("an optional mapped type over an index signature's keys is outside the fragment");
  }
  const names: string[] = [];
  for (const key of keys) {
    if (key.k === "atom" && (key.name === "string" || key.name === "number" || key.name === "symbol")) continue;
    // An index over every string or number key holds its literals.
    if (atom("string") || (atom("number") && key.k === "literal" && key.name === "number")) continue;
    // A number literal key is the property its value names.
    const name = key.k === "literal" && key.name === "string" ? key.text
      : key.k === "literal" && key.name === "number" ? numericKey(key.text) : null;
    if (name === null) return fail("a mapped type's keys must be string or string literals");
    if (!names.includes(name)) names.push(name);
  }
  // No key: an object type with no member, which is `{}`.
  if (!names.length && !atom("string") && !atom("number") && !atom("symbol")) return emptyObject(span);
  return { k: "object", fields: names.map(name => {
    const member = m.members ? m.members.find(x => x.name === name)
      ?? fail(`TypeScript resolves the mapped type over \`keyof\` with no member ${name}`) : m;
    const type = member.optional && m.exact === false ? optionalTerm(m.value, span) : m.value;
    return { name, optional: member.optional, readonly: member.readonly, type, span };
  }), ...indexes, calls: [], span };
}

/** The module of a deferred mapped type's marker (`deferredIdentity`): no
 * declaration has it, since every module identity is a path
 * (`DeclarationIdentity`). */
export const DEFERRED_MODULE = "#deferred-mapped-identity";

/** A mapped type whose value is `X[P]` at a named X, read where the
 * definitions X reaches are not yet complete: a reference to no
 * declaration, of module `DEFERRED_MODULE`, whose target's name spells the
 * mapping's form and modifiers and whose arguments are X and the key. A
 * term of the wire's type holds it so that substitution and every traversal
 * carry it; each is replaced by its expansion once the definitions are
 * complete (`settleTerm`, named-record.mts), and a document holding one is
 * refused (`deferredInDocument`, `deferredInAst`, `deferredInModule`). */
export function deferredIdentity(id: Identity, key: TypeTerm, span: Span): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  if (id.transform) {
    const tag = id.stringOnly ? "transform-str" : "transform";
    return { k: "reference", span, args: [id.object, key], reference: { name: "a mapped type over a named type", span,
      arguments: [], target: { module: DEFERRED_MODULE,
        name: `${tag}:${id.readonlyMod}:${id.optionalMod}:${String(id.exact)}:${id.transform.id}`, span } } };
  }
  if (id.constant) {
    const tag = id.stringOnly ? "const-str" : "const";
    return { k: "reference", span, args: [id.object, key, id.constant], reference: { name: "a mapped type over a named type", span,
      arguments: [], target: { module: DEFERRED_MODULE,
        name: `${tag}:${id.readonlyMod}:${id.optionalMod}:${String(id.exact)}`, span } } };
  }
  return { k: "reference", span, args: [id.object, key], reference: { name: "a mapped type over a named type", span,
    arguments: [], target: { module: DEFERRED_MODULE,
      name: `${id.homomorphic ? "keyof" : "pick"}:${id.readonlyMod}:${id.optionalMod}:${String(id.exact)}`, span } } };
}

const exactOf = (text: string | undefined): boolean | null | undefined =>
  text === "true" ? true : text === "false" ? false : text === "null" ? null : undefined;

const isModifier = (text: string | undefined): text is Modifier =>
  text === "keep" || text === "add" || text === "remove";

/** A deferred mapped type's identity and key (`deferredIdentity`), or null
 * for any other term. */
export function deferredOf(term: TypeTerm): Modifies<{ values: "any"; spines: "grow" }, { identity: Identity; key: TypeTerm; transformId?: string } | null> {
  if (term.k !== "reference" || term.reference.target.module !== DEFERRED_MODULE) return null;
  const [form, readonlyMod, optionalMod, exactText, ...rest] = term.reference.target.name.split(":");
  const [object, key, third, ...more] = term.args;
  const exact = exactOf(exactText);
  if (!isModifier(readonlyMod) || !isModifier(optionalMod) || exact === undefined || !object || !key || more.length)
    throw Error(`a malformed deferred mapped type: ${term.reference.target.name}`);
  if (form === "transform" || form === "transform-str") {
    const [transformId, ...extra] = rest;
    if (!transformId || extra.length || third)
      throw Error(`a malformed deferred mapped type: ${term.reference.target.name}`);
    return { identity: { object, homomorphic: true, readonlyMod, optionalMod, exact,
      ...(form === "transform-str" ? { stringOnly: true } : {}) }, key, transformId };
  }
  if (form === "const" || form === "const-str") {
    if (rest.length || !third)
      throw Error(`a malformed deferred mapped type: ${term.reference.target.name}`);
    return { identity: { object, homomorphic: true, readonlyMod, optionalMod, exact, constant: third,
      ...(form === "const-str" ? { stringOnly: true } : {}) }, key };
  }
  if ((form !== "keyof" && form !== "pick") || rest.length || third)
    throw Error(`a malformed deferred mapped type: ${term.reference.target.name}`);
  return { identity: { object, homomorphic: form === "keyof", readonlyMod, optionalMod, exact }, key };
}

/** A mapped type whose value is `X[P]` at a known X: X's members (all of
 * them over `keyof X`, the fields its key union names otherwise) with the
 * modifiers the mapping adds or removes. X is a record type written as one,
 * or a named type, read at its outer record shape where `record` gives it
 * (`recordShape`) and deferred where the definitions it reaches are not yet
 * complete; a union or a type parameter is refused. */
/** Rule **mapped-keyof-string** (SOURCE-CONTRACTS.md, "Computed types"):
 * `{ [K in keyof X & string]: V }` at a record `X`. TypeScript does not read
 * this mapped type as homomorphic, so no modifier of `X` carries over:
 * - where `X` has a string index, the result is that index alone, its value
 *   `V` at the key `string`, the named fields being absorbed in it;
 * - otherwise one field per string-named field `a` of `X`, required and
 *   writable unless the mapped type itself adds `?` or `readonly`, its value
 *   `V` at the key `"a"`, where `X[K]` holds `undefined` for an optional `a`;
 * - number and symbol keys and indexes contribute nothing.
 * A field whose name reads as a number is refused: the record holds `0` and
 * `"0"` alike, and TypeScript keeps the second and drops the first. */
function mappedKeyofString(id: Identity, x: Extract<TypeTerm, { k: "object" }>, span: Span,
    fail: (message: string) => never): TypeTerm {
  const value = (input: TypeTerm, key: TypeTerm): TypeTerm =>
    id.constant ?? (id.transform ? id.transform.apply(input, key, span) : input);
  const readonly = id.readonlyMod === "add", optional = id.optionalMod === "add";
  if (x.stringIndex) {
    if (optional) return fail("rule mapped-keyof-string: an optional mapped type over a string index is outside the fragment");
    return { k: "object", fields: [], calls: [], span,
      stringIndex: { readonly, value: value(x.stringIndex.value, { k: "atom", name: "string", span }), span: x.stringIndex.span } };
  }
  const fields: Extract<TypeTerm, { k: "object" }>["fields"][number][] = [];
  for (const f of x.fields) {
    const name = f.name;
    if (typeof name !== "string") continue;
    if (String(Number(name)) === name)
      return fail(`rule mapped-keyof-string: the key ${name} reads as a number, which \`keyof X & string\` keeps only when it is written as a string`);
    const input = f.optional ? optionalTerm(f.type, span) : f.type;
    const resultType = value(input, { k: "literal", name: "string", text: name, span });
    fields.push({ ...f, type: optional && id.exact === false ? optionalTerm(resultType, span) : resultType, readonly, optional, span });
  }
  if (!fields.length) return emptyObject(span);
  return { k: "object", fields, stringIndex: null, calls: [], span };
}

function expandIdentity(id: Identity, key: TypeTerm, span: Span, fail: (message: string) => never,
    record?: RecordHook, alias?: AliasHook): TypeTerm {
  let x = id.object;
  if (isEmptyObject(x)) return emptyObject(span);
  if (x.k === "reference") {
    const shape = record?.(x, fail) ?? null;
    if (!shape) return deferredIdentity(id, key, span);
    x = shape;
  }
  if (isEmptyObject(x)) return emptyObject(span);
  if (x.k !== "object") return fail("a mapped type's value names its key, over a type that is no record the reader holds");
  if (x.calls.length || x.prototype || x.host || x.view || x.stable)
    return fail("a mapped type's value names its key, over a type with call signatures, a prototype or a host's members");
  // A method's receiver is the declaration it is a member of: mapped as
  // identity, the member is a field of another type, of which no receiver is stated.
  if (!id.constant && !id.transform) {
    let receiver = false;
    for (const f of x.fields) visitType(f.type, part => { if (part.k === "self") receiver = true; });
    if (receiver) return fail("a mapped type's value names its key, over a type with a method whose receiver is that type");
  }
  const apply = (mod: Modifier, own: boolean): boolean => (mod === "keep" ? own : mod === "add");
  const readonly = (own: boolean): boolean => apply(id.readonlyMod, own);
  const optional = (own: boolean): boolean => apply(id.optionalMod, own);
  if (id.stringOnly) return mappedKeyofString(id, x, span, fail);
  if (id.homomorphic && (id.constant || id.transform)) {
    const keepFields = x.fields;
    const keepNumberIndex = x.numberIndex;
    const keepSymbolIndex = x.symbolIndex;
    if ((x.stringIndex || keepNumberIndex || keepSymbolIndex) && id.optionalMod === "add")
      return fail("an optional mapped type over an index signature's keys is outside the fragment");
    if (!keepFields.length && !x.stringIndex && !keepNumberIndex && !keepSymbolIndex) return emptyObject(span);
    const mapField = (f: Extract<TypeTerm, { k: "object" }>["fields"][number]): TypeTerm => {
      if (id.constant) return id.constant;
      const transform = id.transform;
      if (!transform) return f.type;
      const keyTerm: TypeTerm = typeof f.name === "string"
        ? { k: "literal", name: "string", text: f.name, span }
        : { k: "unique", symbol: f.name.symbol, span };
      const inputType = f.optional && id.optionalMod !== "remove" && id.exact !== true
        ? optionalTerm(f.type, span) : f.type;
      return transform.apply(inputType, keyTerm, span);
    };
    const mapIndex = (idx: { readonly: boolean; value: TypeTerm; span: Span }, keyAtom: "string" | "number" | "symbol") => {
      const value = id.constant ? id.constant
        : id.transform ? id.transform.apply(idx.value, { k: "atom", name: keyAtom, span }, span) : idx.value;
      return { readonly: readonly(idx.readonly), value, span };
    };
    const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
    for (const f of keepFields) {
      const opt = optional(f.optional);
      const mappedType = mapField(f);
      fields.push({ ...f, type: opt && id.exact === false ? optionalTerm(mappedType, span) : mappedType, readonly: readonly(f.readonly), optional: opt, span });
    }
    return { k: "object",
      fields,
      stringIndex: x.stringIndex && mapIndex(x.stringIndex, "string"),
      ...(keepNumberIndex ? { numberIndex: mapIndex(keepNumberIndex, "number") } : {}),
      ...(keepSymbolIndex ? { symbolIndex: mapIndex(keepSymbolIndex, "symbol") } : {}),
      calls: [],
      span };
  }
  // `-?` keeps an optional field's type where `exactOptionalPropertyTypes`
  // is on, and takes `undefined` from it where it is off (`withoutUndefined`).
  // A scope stating no option refuses every field whose type may hold
  // `undefined`.
  const value = (f: { optional: boolean; type: TypeTerm }): TypeTerm | null =>
    !f.optional || id.optionalMod !== "remove" || !mayHoldUndefined(f.type) || id.exact === true ? f.type
      : id.exact === false ? withoutUndefined(f.type, fail, alias)
      : fail("`-?` over an optional field whose type may hold undefined, whose meaning depends on exactOptionalPropertyTypes, is outside the fragment");
  const settled = (values: (TypeTerm | null)[]): boolean => values.every(v => v !== null);
  if (id.homomorphic) {
    if ((x.stringIndex || x.numberIndex || x.symbolIndex) && id.optionalMod === "add")
      return fail("an optional mapped type over an index signature's keys is outside the fragment");
    // No member: `{}`, every value but null and undefined, as TypeScript
    // reads a mapped type over an empty record.
    if (!x.fields.length && !x.stringIndex && !x.numberIndex && !x.symbolIndex) return emptyObject(span);
    const values: (TypeTerm | null)[] = [];
    for (const f of x.fields) values.push(value(f));
    if (!settled(values)) return deferredIdentity(id, key, span);
    return { ...x, fields: x.fields.map((f, i) => {
      const opt = optional(f.optional);
      const t = values[i] ?? f.type;
      return { ...f, type: opt && id.exact === false ? optionalTerm(t, span) : t, readonly: readonly(f.readonly), optional: opt };
    }),
      stringIndex: x.stringIndex && { ...x.stringIndex, readonly: readonly(x.stringIndex.readonly) },
      ...(x.numberIndex ? { numberIndex: { ...x.numberIndex, readonly: readonly(x.numberIndex.readonly) } } : {}),
      ...(x.symbolIndex ? { symbolIndex: { ...x.symbolIndex, readonly: readonly(x.symbolIndex.readonly) } } : {}), span };
  }
  // A key union: each literal names a string field of X.
  const names: string[] = [];
  const collect = (k: TypeTerm): void => {
    if (k.k === "union") k.parts.forEach(collect);
    else if (k.k === "literal" && k.name === "string") names.push(k.text);
    else if (k.k === "literal" && k.name === "number") names.push(numericKey(k.text));
    else if (!(k.k === "atom" && k.name === "never")) fail("a mapped type's value names its key, over keys that are not literals");
  };
  collect(key);
  // No key: `{}`, every value but null and undefined.
  if (!names.length) return emptyObject(span);
  const fields = names.map(n => x.fields.find(f => f.name === n) ?? fail(`a mapped type's value names its key, and the record has no field ${String(n)}`));
  const values: (TypeTerm | null)[] = [];
  for (const f of fields) values.push(value(f));
  if (!settled(values)) return deferredIdentity(id, key, span);
  return { k: "object", fields: fields.map((f, i) => {
    const opt = optional(f.optional);
    const t = values[i] ?? f.type;
    return { ...f, type: opt && id.exact === false ? optionalTerm(t, span) : t, readonly: readonly(f.readonly), optional: opt, span };
  }),
    stringIndex: null, calls: [], span };
}

const undefinedAtom = (t: TypeTerm): boolean => t.k === "atom" && (t.name === "undefined" || t.name === "void");
/** Whether a term may hold `undefined` as far as its own form tells: a
 * type parameter, a reference and an intersection may. */
const mayHoldUndefined = (t: TypeTerm): boolean =>
  t.k === "union" ? t.parts.some(mayHoldUndefined)
    : t.k === "atom" ? undefinedAtom(t) || t.name === "unknown"
    : t.k === "binder" || t.k === "parameter" || t.k === "reference" || t.k === "intersection" || t.k === "self" || t.k === "pack";
const unionParts = (t: TypeTerm): TypeTerm[] => (t.k === "union" ? t.parts.flatMap(unionParts) : [t]);

/** An optional field's type as `-?` reads it without
 * `exactOptionalPropertyTypes`: TypeScript's type with `undefined` taken
 * away. Each `undefined` and `void` of its union is dropped (`never` where
 * none is left); a reference to a record written as one is kept, and one to
 * an alias is its meaning (`alias`) with `undefined` taken away, kept as
 * written where that meaning holds none. Any other part that may hold
 * `undefined` (a type parameter, an intersection, `unknown`) is refused.
 * Null where a reference's meaning is not yet known: the mapped type is
 * deferred. */
function withoutUndefined(t: TypeTerm, fail: (message: string) => never, alias?: AliasHook): TypeTerm | null {
  const strip = (term: TypeTerm, depth: number): { term: TypeTerm; changed: boolean } | null => {
    if (depth > 16) return fail("`-?` over an optional field whose type reaches more than 16 aliases is outside the fragment");
    const kept: TypeTerm[] = [];
    let changed = false;
    for (const part of unionParts(term)) {
      if (undefinedAtom(part)) {
        changed = true;
        continue;
      }
      if (part.k === "reference" && part.reference.target.module !== DEFERRED_MODULE) {
        const meaning = alias?.(part, fail) ?? null;
        if (meaning === null) return null;
        if (meaning === "record") {
          kept.push(part);
          continue;
        }
        const inner = strip(meaning, depth + 1);
        if (!inner) return null;
        if (!inner.changed) kept.push(part);
        else {
          changed = true;
          kept.push(...unionParts(inner.term).filter(p => !(p.k === "atom" && p.name === "never")));
        }
        continue;
      }
      if (mayHoldUndefined(part))
        return fail("`-?` over an optional field whose type may hold undefined as a type parameter, an intersection or " +
          "`unknown`, which TypeScript takes undefined from without exactOptionalPropertyTypes, is outside the fragment");
      kept.push(part);
    }
    const [only] = kept;
    return { changed, term: !only ? { k: "atom", name: "never", span: term.span }
      : kept.length === 1 ? only : { k: "union", parts: kept, span: term.span } };
  };
  return strip(t, 0)?.term ?? null;
}

/** `term` with each of its declaration's parameters replaced by the term at
 * that position of `args`. */
export function substitute(term: TypeTerm, args: readonly TypeTerm[]): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  if (term.k === "parameter") {
    const arg = args[term.index];
    if (!arg) throw Error("declaration parameter index outside its application");
    return arg;
  }
  return mapTypeParts(term, part => substitute(part, args));
}

/** A term's parts each mapped by `go`. */
export function mapTypeParts(term: TypeTerm, go: (part: TypeTerm, ...further: unknown[]) => Modifies<{ values: "any"; spines: "grow" }, TypeTerm>): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  type FunctionTerm = Extract<TypeTerm, { k: "function" }>;
  const fn = (f: FunctionTerm): FunctionTerm => ({ ...f, receiver: f.receiver && go(f.receiver),
    params: f.params.map(go), rest: f.rest && go(f.rest), result: go(f.result) });
  const ctor = (c: Extract<TypeTerm, { k: "constructor" }>): Extract<TypeTerm, { k: "constructor" }> =>
    ({ ...c, params: c.params.map(go), rest: c.rest && go(c.rest), result: go(c.result),
      ...(c.statics ? { statics: c.statics.map(s => ({ ...s, type: go(s.type) })) } : {}) });
  switch (term.k) {
    case "atom": case "literal": case "unique": case "self": case "binder": case "callable": case "parameter": return term;
    case "union": case "intersection": return { ...term, parts: term.parts.map(go) };
    case "array": return { ...term, element: go(term.element) };
    case "tuple": return { ...term, required: term.required.map(go), optional: term.optional.map(go),
      rest: term.rest && go(term.rest) };
    case "object": return { ...term, fields: term.fields.map(f => ({ ...f, type: go(f.type) })),
      stringIndex: term.stringIndex && { ...term.stringIndex, value: go(term.stringIndex.value) },
      ...(term.numberIndex ? { numberIndex: { ...term.numberIndex, value: go(term.numberIndex.value) } } : {}),
      ...(term.symbolIndex ? { symbolIndex: { ...term.symbolIndex, value: go(term.symbolIndex.value) } } : {}),
      ...(term.prototype ? { prototype: go(term.prototype) } : {}),
      calls: term.calls.map(fn) };
    case "function": return fn(term);
    case "constructor": return ctor(term);
    case "pack": return { ...term, of: go(term.of) };
    case "scheme": return { ...term, binders: term.binders.map(b => ({ ...b, bound: b.bound && go(b.bound),
      default: b.default && go(b.default) })), signatures: term.signatures.map(f => f.k === "function" ? fn(f)
        : ctor(f)) };
    case "reference": return { ...term, args: term.args.map(go) };
  }
}

/** A tuple element's kind and type, read through its name when it has one. */
function tupleMember(element: TypeNode): Modifies<{ values: "any"; spines: "grow" }, { kind: "required" | "optional" | "rest"; type: TypeNode }> {
  if (ts.isNamedTupleMember(element))
    return { kind: element.dotDotDotToken ? "rest" : element.questionToken ? "optional" : "required",
      type: element.type };
  if (ts.isRestTypeNode(element)) return { kind: "rest", type: element.type };
  if (ts.isOptionalTypeNode(element)) return { kind: "optional", type: element.type };
  return { kind: "required", type: element };
}

function tuple(scope: TermScope, node: ts.TupleTypeNode, readonly: boolean, span: Span): TypeTerm {
  const required: TypeTerm[] = [], optional: TypeTerm[] = [];
  let rest: TypeTerm | null = null;
  for (const element of node.elements) {
    // A member's name is a label with no runtime meaning: `[start: number]`
    // is `[number]`, `[a?: T]` is `[T?]` and `[...rest: T[]]` is `[...T[]]`.
    const member = tupleMember(element);
    if (member.kind === "rest") {
      if (rest !== null || !ts.isArrayTypeNode(member.type))
        scope.fail(element, "a tuple rest must be one final array");
      rest = typeTerm(scope, member.type.elementType);
    } else if (member.kind === "optional") {
      if (rest !== null) scope.fail(element, "an optional position cannot follow the rest");
      optional.push(typeTerm(scope, member.type));
    } else {
      if (optional.length || rest !== null)
        scope.fail(element, "a required position cannot follow an optional one");
      required.push(typeTerm(scope, member.type));
    }
  }
  return { k: "tuple", presence: "dense", readonly, required, optional, rest, span };
}

/** Union is a list of parts; an intersection's operands are met in Lean,
 * which refuses a meet it cannot represent: record and function operands are
 * one location under several contracts or one function with several
 * signatures, any other ground operands the graph's meet of their rows, and a
 * type parameter with others the meet row of its parameter row within them
 * (`T & U`, `T & "fixed"`). An annotation's union operand holding a type
 * parameter, `(T | null) & A`, is refused: it would distribute into meets
 * each known only at an instance. */
const PRIMITIVE_ATOMS = new Set(["string", "number", "bigint", "boolean", "symbol", "null", "undefined", "void", "never", "unknown"]);

function isLiteralOrPrimitiveTerm(term: TypeTerm): Modifies<{}, boolean> {
  if (term.k === "literal" || term.k === "unique") return true;
  if (term.k === "atom") return PRIMITIVE_ATOMS.has(term.name);
  if (term.k === "union") return term.parts.every(isLiteralOrPrimitiveTerm);
  return false;
}

function meetAtomOrLiteral(a: TypeTerm, b: TypeTerm, span: Span): Modifies<{ values: "any"; spines: "grow" }, TypeTerm | null> {
  if (a.k === "atom" && a.name === "never") return null;
  if (b.k === "atom" && b.name === "never") return null;
  if (a.k === "atom" && a.name === "unknown") return b;
  if (b.k === "atom" && b.name === "unknown") return a;
  if (a.k === "atom" && b.k === "atom") return a.name === b.name ? { k: "atom", name: a.name, span } : null;
  if (a.k === "literal" && b.k === "literal")
    return a.name === b.name && a.text === b.text ? { k: "literal", name: a.name, text: a.text, span } : null;
  if (a.k === "unique" && b.k === "unique")
    return a.symbol === b.symbol ? { k: "unique", symbol: a.symbol, span } : null;
  const litInAtom = (lit: TypeTerm, atom: Extract<TypeTerm, { k: "atom" }>): TypeTerm | null => {
    if (lit.k === "literal") {
      if (lit.name === "string" && atom.name === "string") return { ...lit, span };
      if (lit.name === "number" && atom.name === "number") return { ...lit, span };
      if (lit.name === "bigint" && atom.name === "bigint") return { ...lit, span };
      if ((lit.name === "true" || lit.name === "false") && atom.name === "boolean") return { ...lit, span };
    }
    if (lit.k === "unique" && atom.name === "symbol") return { ...lit, span };
    return null;
  };
  if (b.k === "atom") return litInAtom(a, b);
  if (a.k === "atom") return litInAtom(b, a);
  return null;
}

/** Exact meet of primitive/literal/unique union terms (e.g. `("a" | number) & string = "a"`). */
export function reduceLiteralIntersection(parts: readonly TypeTerm[], span: Span): Modifies<{ values: "any"; spines: "grow" }, TypeTerm | null> {
  const [first, ...restParts] = parts;
  if (!first || !parts.every(isLiteralOrPrimitiveTerm)) return null;
  let current: TypeTerm[] = unionParts(first);
  for (const part of restParts) {
    const right = unionParts(part);
    const next: TypeTerm[] = [];
    for (const l of current) {
      for (const r of right) {
        const met = meetAtomOrLiteral(l, r, span);
        if (met && !next.some(existing => sameTerm(existing, met))) next.push(met);
      }
    }
    current = next;
  }
  const [only] = current;
  if (!only) return { k: "atom", name: "never", span };
  return current.length === 1 ? only : { k: "union", parts: current, span };
}

function intersection(scope: TermScope, node: ts.IntersectionTypeNode, span: Span): TypeTerm {
  const computed = scope.computed;
  if (computedForm(node) !== null && computed)
    return computed(node, span, part => typeTerm(scope, part));
  const operands = intersectionOperands(node);
  const parts: TypeTerm[] = [];
  for (const operand of operands) parts.push(typeTerm(scope, operand));
  const reduced = reduceLiteralIntersection(parts, span);
  if (reduced) return reduced;
  return { k: "intersection", parts, span };
}

/** A signature's parameters: a leading `this: T` is the receiver a call must
 * pass, and without one the signature accepts any receiver. */
export function signature(scope: TermScope, parameters: readonly ts.ParameterDeclaration[],
    result: TypeNode | undefined, at: Node, span: Span,
    // A declared function's defaulted parameter may be omitted: `undefined`
    // is what a short call binds there. Function types have no defaults.
    declared: boolean = false): FunctionTerm[] {
  const forms = signatures(scope, parameters, result, at, span, declared);
  // A guard's promise is a second form beside the plain one; any other second
  // form is a rest over several tuples.
  const plain = forms.filter((f) => f.effect.promise === null);
  if (plain.length !== 1) return scope.fail(at, "a rest parameter over several tuples is several signatures");
  return forms;
}

/** A generic signature's binders and forms: its own type parameters are
 * binders, named by spelling, which shadow the enclosing ones. */
function quantified(scope: TermScope, typeParameters: readonly ts.TypeParameterDeclaration[],
    parameters: readonly ts.ParameterDeclaration[], result: TypeNode, at: Node, span: Span):
    { binders: Extract<TypeTerm, { k: "scheme" }>["binders"]; forms: FunctionTerm[] } {
  const own = typeParameters.map(p => p.name.text);
  const binders: Extract<TypeTerm, { k: "scheme" }>["binders"] = typeParameters.map(p => ({
    name: p.name.text, bound: null, resolution: null, default: null,
    span: spanOf(scope, p) }));
  const inner: TermScope = {
    ...scope,
    awaited: node => !(ts.isIdentifier(node.typeName) && own.includes(node.typeName.text)) &&
      (scope.awaited?.(node) ?? false),
    associatedAlias: node => ts.isIdentifier(node.typeName) && own.includes(node.typeName.text)
      ? null : scope.associatedAlias?.(node) ?? null,
    associated(input, span, node) {
      const binder = input.k === "binder" ? binders.find(b => b.name === input.name) : undefined;
      if (!binder) return scope.associated?.(input, span, node) ??
        scope.fail(node, "Awaited requires the input of a resolution-qualified parameter");
      if (binders.length !== 1) return scope.fail(node,
        "a resolution-qualified scheme has exactly one source parameter");
      binder.resolution ??= resolutionSlots(binder.name, "resolvable");
      if (binder.resolution.result === null) return scope.fail(node, "Awaited requires a resolvable parameter");
      return { k: "binder", name: binder.resolution.result, span };
    },
    named(node, span, read) {
      if (ts.isIdentifier(node.typeName) && own.includes(node.typeName.text)) {
        if (node.typeArguments?.length) scope.fail(node, "a type parameter takes no type arguments");
        return { k: "binder", name: node.typeName.text, span };
      }
      return scope.named(node, span, read);
    },
  };
  for (let index = 0; index < typeParameters.length; index++) {
    const p = typeParameters[index];
    const binder = binders[index];
    if (!p || !binder) return scope.fail(p ?? at, "missing type parameter");
    binder.bound = p.constraint ? typeTerm(inner, p.constraint, p) : null;
    binder.default = p.defaultType ? typeTerm(inner, p.defaultType, p) : null;
  }
  return { binders, forms: signatures(inner, parameters, result, at, span) };
}

/** A signature whose rest parameter is a union of tuples, `...[v]: [] | [T]`,
 * accepts each tuple's positions: it is one signature per tuple, all
 * returning its result, which a value meets by meeting every one. Such a
 * rest parameter may destructure its tuple only where the signature has no
 * body, so the pattern binds nothing the fragment reads. Any other signature
 * is exactly one. */
export function signatures(scope: TermScope, parameters: readonly ts.ParameterDeclaration[],
    result: TypeNode | undefined, at: Node, span: Span, declared: boolean = false,
    // A result the caller states instead of reading `result`, such as the
    // receiver a library overlay puts for a `this` result.
    given?: TypeTerm): FunctionTerm[] {
  const head = parameters[0];
  const stated = !!head && ts.isIdentifier(head.name) && head.name.text === "this";
  if (stated && (!head.type || head.questionToken || head.dotDotDotToken || head.initializer))
    scope.fail(head, "a receiver needs a required type annotation");
  const receiver = stated ? typeTerm(scope, head.type, head) : null;
  const ordinary = stated ? parameters.slice(1) : [...parameters];
  const optional = (p: ts.ParameterDeclaration) => !!p.questionToken || (declared && !!p.initializer);
  const firstOptional = ordinary.findIndex(optional);
  const params: TypeTerm[] = [];
  let rest: TypeTerm | null = null;
  let alternatives: TypeTerm[][] | null = null;
  for (let index = 0; index < ordinary.length; index++) {
    const p = ordinary[index];
    if (!p) return scope.fail(at, "missing parameter");
    const pattern = !declared && !!p.dotDotDotToken && ts.isArrayBindingPattern(p.name);
    if (!(ts.isIdentifier(p.name) || pattern) || (ts.isIdentifier(p.name) && p.name.text === "this") ||
        (p.initializer && !declared))
      scope.fail(p, "expected an ordinary parameter");
    if (p.dotDotDotToken) {
      if (index !== ordinary.length - 1) scope.fail(p, "a rest parameter must be the last one");
      const type = restTerm(scope, typeTerm(scope, p.type, p));
      // A union of tuples is one signature per tuple.
      if (type.k === "union") {
        alternatives = [];
        for (const part of type.parts) {
          const contract = restPositions(restTerm(scope, part));
          if (!contract || contract.k !== "positions") return scope.fail(p, restRefusal(part));
          alternatives.push(contract.positions);
        }
        continue;
      }
      // A rest typed by a type parameter is a pack parameter: the actuals
      // past the fixed ones are, as one list, at it. A declaration's own
      // parameter typing it inside the declaration is a packed one: its
      // instances are arrays or tuples, and the lists their elements form.
      if (type.k === "binder" || type.k === "parameter") {
        rest = { k: "pack", of: type, span: spanOf(scope, p) };
        continue;
      }
      // A tuple rest is a fixed number of further positions, which is how
      // TypeScript itself reads it, so the signature carries them. An array
      // rest is any number of them: the signature says what each one is.
      const contract = restPositions(type);
      if (!contract) scope.fail(p, restRefusal(type));
      if (contract.k === "positions") params.push(...contract.positions);
      else rest = contract.element;
    } else {
      if (!optional(p) && firstOptional >= 0 && index > firstOptional)
        scope.fail(p, "a required parameter cannot follow an optional one");
      const type = typeTerm(scope, p.type, p);
      params.push(optional(p) ? optionalTerm(type, spanOf(scope, p)) : type);
    }
  }
  // A result `Modifies<P, T>` states the signature's effect, `F`, of its
  // result `T` (`statedResult`).
  const statement = given ? { stated: null, result } : statedResult(scope, result, at);
  // A guard's result, `x is T` (`asserts x is T`), is its plain result,
  // `boolean` (`void`), and a promise about the parameter it names: a second
  // signature at the same parameters, its result the promise's type.
  const written = statement.result;
  const predicate = !given && written && ts.isTypePredicateNode(written)
    ? promiseOf(scope, written, ordinary) : null;
  const resultTerm = given ?? (predicate ? predicate.plain : typeTerm(scope, written, at));
  const effect = statement.stated ? statedEffect(statement.stated) : ordinaryEffect;
  const forms = (alternatives ?? [[]]).map((positions): FunctionTerm =>
    ({ k: "function", effect, receiver, params: [...params, ...positions], rest, result: resultTerm, span }));
  // A guard's statement bounds both signatures: they run the same code.
  if (!predicate) return forms;
  const out: FunctionTerm[] = [...forms];
  for (const f of forms)
    out.push({ ...f, effect: withPromise(effect, predicate.effect.promise), result: predicate.type });
  return out;
}

/** Where `Modifies` may stand: the refusal of any other place. */
export const WITHIN_PLACE = "`Modifies` states a written signature's effect, at its result annotation only";

/** Where `Fresh` may stand: the refusal of any other place. */
export const FRESH_PLACE = "`Fresh` states a written signature's fresh result, at its result annotation only, or as `Modifies<P, Fresh<T>>`";

/** The call effect a statement gives its signature: its footprint, on-throw
 * flag and fresh result, no promise, no receiver-spine exception. A
 * statement with spine regions gives its frame's closed approximation,
 * letting every location change (`StatedEffect.footprint`): the
 * regions are read only from a unit's own statement. */
export function statedEffect(stated: StatedFrame): Modifies<{ values: "any"; spines: "grow" }, CallEffect> {
  const opts = { onThrow: stated.onThrow, fresh: stated.fresh, freshRegion: stated.freshRegion === true };
  if (stated.spec !== undefined) {
    const base = footprintEffect({ value: "any", spine: "any" }, opts);
    return { exits: base.exits, promise: base.promise, requires: base.requires, pre: base.pre, spec: stated.spec };
  }
  if (stated.regions.length)
    return footprintEffect({ value: "any", spine: "any" }, opts);
  if (stated.allFields !== undefined && stated.allFields !== "keep")
    return frameEffect([...classFrame(stated.footprint), { region: "allFields", change: stated.allFields }], opts);
  return footprintEffect(stated.footprint, opts);
}

/** Substitute positional declaration parameters (`{ k: "parameter", index }`)
 * inside a `TypeTerm` with concrete type arguments `args`. */
function instantiateParams(term: TypeTerm, args: readonly TypeTerm[]): TypeTerm {
  if (term.k === "parameter") return args[term.index] ?? term;
  return mapTypeParts(term, part => instantiateParams(part, args));
}

/** Purely type-directed traversal of a `TypeTerm` (resolving named definitions
 * through `lookup`) producing the finite, prefix-closed access tree `Acc(T)`
 * for declared reach (`x.**`). Refuses open/unknown/index-signature/recursive
 * types and symbol or internal keys. */
export function accOfTypeTerm(
    rootTerm: TypeTerm,
    lookup: (id: DeclarationIdentity) => TypeDefinition | undefined,
    initialPath: readonly string[] = []):
    { ok: true; entries: AccPath[] } | { ok: false; reason: string } {
  const map = new Map<string, { path: readonly string[]; keys: Set<string>; array: boolean }>();
  const keyOf = (p: readonly string[]): string => JSON.stringify(p);
  const touch = (p: readonly string[]): { path: readonly string[]; keys: Set<string>; array: boolean } => {
    for (let i = 0; i < p.length; i++) {
      const pre = p.slice(0, i);
      const pk = keyOf(pre);
      let entry = map.get(pk);
      if (!entry) {
        entry = { path: pre, keys: new Set<string>(), array: false };
        map.set(pk, entry);
      }
      const seg = p[i];
      if (seg === "[*]") entry.array = true;
      else if (seg !== undefined) entry.keys.add(seg);
    }
    const k = keyOf(p);
    let entry = map.get(k);
    if (!entry) {
      entry = { path: [...p], keys: new Set<string>(), array: false };
      map.set(k, entry);
    }
    return entry;
  };
  const stepField = (term: TypeTerm, field: string, seen: readonly string[]):
      { ok: true; parts: TypeTerm[] } | { ok: false; reason: string } => {
    switch (term.k) {
      case "atom":
        if (term.name === "null" || term.name === "undefined" || term.name === "never") return { ok: true, parts: [] };
        return { ok: false, reason: `declared reach path segment '${field}' cannot traverse '${term.name}'` };
      case "object": {
        const found = term.fields.find(f => typeof f.name === "string" && f.name === field);
        if (!found) return { ok: false, reason: `declared reach path segment '${field}' is not a named field of the parameter's type` };
        return { ok: true, parts: [found.type] };
      }
      case "union": case "intersection": {
        const parts: TypeTerm[] = [];
        const termParts = term.parts;
        for (const p of termParts) {
          const r = stepField(p, field, seen);
          if (!r.ok) return r;
          for (const x of r.parts) parts.push(x);
        }
        return { ok: true, parts };
      }
      case "reference": {
        const ref = term.reference;
        const args = term.args;
        const def = lookup(ref.target);
        if (!def) return { ok: false, reason: `declared reach cannot resolve type '${ref.name}'` };
        const id = `${def.declaration.module}:${def.declaration.span[0]}:${def.declaration.span[1]}`;
        if (seen.includes(id)) return { ok: false, reason: `declared reach cannot cross recursive type '${ref.name}'` };
        const next: readonly string[] = [...seen, id];
        const candidates: TypeTerm[] = [];
        const expr = def.expression;
        const bases = def.bases;
        if (expr !== null) candidates.push(instantiateParams(expr, args));
        for (const b of bases) candidates.push(instantiateParams(b, args));
        const parts: TypeTerm[] = [];
        for (const c of candidates) {
          const r = stepField(c, field, next);
          if (r.ok) for (const x of r.parts) parts.push(x);
        }
        if (parts.length === 0)
          return { ok: false, reason: `declared reach path segment '${field}' is not a named field of '${ref.name}'` };
        return { ok: true, parts };
      }
      default:
        return { ok: false, reason: `declared reach path segment '${field}' cannot traverse a '${term.k}' type` };
    }
  };
  const walk = (term: TypeTerm, path: readonly string[], seen: readonly string[]): string | null => {
    switch (term.k) {
      case "atom":
        if (term.name === "unknown" || term.name === "object" || term.name === "nonHost" || term.name === "nonHostObject")
          return `declared reach cannot cross open or opaque type '${term.name}'`;
        return null;
      case "literal": case "unique": case "function": case "constructor": case "scheme": case "callable":
        return null;
      case "array":
        touch(path).array = true;
        return walk(term.element, [...path, "[*]"], seen);
      case "tuple": {
        touch(path).array = true;
        const elems = [...term.required, ...term.optional, ...(term.rest ? [term.rest] : [])];
        for (const e of elems) {
          const err = walk(e, [...path, "[*]"], seen);
          if (err !== null) return err;
        }
        return null;
      }
      case "object": {
        if (term.view !== undefined) {
          touch(path).array = true;
          return null;
        }
        if (term.stringIndex !== null || term.numberIndex !== undefined || term.symbolIndex !== undefined)
          return "declared reach cannot cross an index signature";
        const entry = touch(path);
        const fields = term.fields;
        for (const f of fields) {
          if (typeof f.name !== "string") return "declared reach does not support symbol-keyed fields";
          if (f.name === "[*]" || f.name === "[]")
            return `declared reach cannot traverse reserved key '${f.name}'`;
          entry.keys.add(f.name);
          const err = walk(f.type, [...path, f.name], seen);
          if (err !== null) return err;
        }
        return null;
      }
      case "union": case "intersection": {
        const termParts = term.parts;
        for (const p of termParts) {
          const err = walk(p, path, seen);
          if (err !== null) return err;
        }
        return null;
      }
      case "reference": {
        const ref = term.reference;
        const args = term.args;
        const def = lookup(ref.target);
        if (!def) return `declared reach cannot resolve type '${ref.name}'`;
        const id = `${def.declaration.module}:${def.declaration.span[0]}:${def.declaration.span[1]}`;
        if (seen.includes(id)) return `declared reach cannot cross recursive type '${ref.name}'`;
        const expr = def.expression;
        const bases = def.bases;
        if (expr === null && bases.length === 0)
          return `declared reach cannot expand opaque type '${ref.name}'`;
        const next: readonly string[] = [...seen, id];
        const expanded: TypeTerm[] = [];
        for (const b of bases) expanded.push(instantiateParams(b, args));
        if (expr !== null) expanded.push(instantiateParams(expr, args));
        for (const t of expanded) {
          const err = walk(t, path, next);
          if (err !== null) return err;
        }
        return null;
      }
      case "pack": case "self": case "parameter": case "binder":
        return `declared reach cannot cross unresolved type '${term.k}'`;
      default: { const exhaustive: never = term; return exhaustive; }
    }
  };
  let targets: TypeTerm[] = [rootTerm];
  for (const seg of initialPath) {
    const nextTargets: TypeTerm[] = [];
    for (const t of targets) {
      const stepped = stepField(t, seg, []);
      if (!stepped.ok) return stepped;
      for (const x of stepped.parts) nextTargets.push(x);
    }
    if (nextTargets.length === 0)
      return { ok: false, reason: `declared reach path segment '${seg}' resolves to no object type` };
    targets = nextTargets;
  }
  if (initialPath.length > 0) touch(initialPath);
  for (const t of targets) {
    const err = walk(t, initialPath, []);
    if (err !== null) return { ok: false, reason: err };
  }
  const entries: AccPath[] = [];
  for (const v of map.values()) {
    entries.push({ path: v.path, keys: [...v.keys].sort(), array: v.array });
  }
  return { ok: true, entries };
}

/** A result annotation's statement of its signature's frame,
 * `Modifies<P, T>` with `Modifies` the verifier's (SOURCE-ELABORATION.md,
 * "Stated effects"), and the result `T` it is stated of; no statement, and
 * the annotation itself, where the result is no such reference. `P` is a
 * type literal written in place (`statementOf`), or a type parameter in
 * scope (`frameVariable`). Refused: a type literal letting both classes
 * change arbitrarily, which states nothing; a statement on an async
 * definition, whose throw is its promise's rejection; one on a constructor or
 * a construct signature, whose effect is its class's construction. */
export function statedResult(scope: TermScope, result: TypeNode | undefined, at: Node | null):
    { stated: StatedFrame | null; result: TypeNode | undefined } {
  const unwrapped = result && unwrap(result);
  // A guard states its frame at its promise's type, `x is Modifies<P, T>`,
  // which TypeScript reads as `x is T`: the predicate stays the result.
  const predicate = unwrapped && ts.isTypePredicateNode(unwrapped) ? unwrapped : null;
  const node = predicate ? predicate.type && unwrap(predicate.type) : unwrapped;
  if (!node || !ts.isTypeReferenceNode(node)) return { stated: null, result };
  const modifies = scope.stated?.(node) ?? false;
  const fresh = !modifies && (scope.fresh?.(node) ?? false);
  if (!modifies && !fresh) return { stated: null, result };
  const aliasName = ts.isIdentifier(node.typeName) ? node.typeName.text : "Modifies";
  placed(scope, node, at, modifies ? aliasName : "Fresh");
  const isDefinedFn = at !== null && ts.isFunctionDeclaration(at) && at.body !== undefined;
  if (fresh) {
    if (predicate) return scope.fail(node, "`Fresh` on a guard's promise states nothing: its result is a Boolean");
    const stated: StatedFrame = isDefinedFn
      ? { footprint: { value: "any", spine: "any" }, onThrow: false, fresh: true, freshRegion: true, regions: [] }
      : { footprint: { value: "any", spine: "any" }, onThrow: false, fresh: true, regions: [] };
    return { stated, result: freshResult(scope, node) };
  }
  const [footprint, type, ...others] = node.typeArguments ?? [];
  if (!footprint || !type || others.length)
    return scope.fail(node, `\`${aliasName}\` takes a frame and a result: \`${aliasName}<P, T>\``);
  const variable = frameVariable(scope, footprint);
  const frame = variable ? variableFrame : statementOf(scope, footprint, at, aliasName === "Effects");
  // `Modifies<P, Fresh<T>>` / `Effects<P, Fresh<T>>` is the one order of a frame and a fresh result.
  const inner = unwrap(type);
  const withFresh = ts.isTypeReferenceNode(inner) && (scope.fresh?.(inner) ?? false);
  if (withFresh && predicate)
    return scope.fail(inner, "`Fresh` on a guard's promise states nothing: its result is a Boolean");
  const stated: StatedFrame = { footprint: frame.footprint, onThrow: frame.onThrow, fresh: withFresh, regions: frame.regions };
  if (frame.allFields !== undefined) stated.allFields = frame.allFields;
  if (frame.spec !== undefined) stated.spec = frame.spec;
  if (withFresh && isDefinedFn) stated.freshRegion = true;
  if (withFresh && (stated.regions.length || (stated.allFields !== undefined && stated.allFields !== "keep")))
    return scope.fail(footprint, "a fresh result beside spine regions is outside the fragment: a frame with spine regions states no fresh result");
  const trivialSpec = stated.spec !== undefined && stated.spec.entries.length === 0 && stated.spec.else === "any";
  if (!variable && (stated.spec === undefined || trivialSpec) &&
      stated.footprint.value === "any" && stated.footprint.spine === "any" &&
      (stated.footprint.view ?? stated.footprint.spine) === "any" && !stated.fresh)
    return scope.fail(footprint, `\`${aliasName}\` letting every value and every spine change states nothing: a throw's heap is as unconstrained by it as a normal return's`);
  return { stated, result: predicate ? result : withFresh && ts.isTypeReferenceNode(inner) ? freshResult(scope, inner) : type };
}

/** The refusals of a statement's place: on a constructor or a construct
 * signature, and on an async definition. */
function placed(scope: TermScope, node: TypeReferenceNode, at: Node | null, what: string): void {
  if (at && (ts.isConstructorDeclaration(at) || ts.isConstructSignatureDeclaration(at) || ts.isConstructorTypeNode(at)))
    scope.fail(node, `\`${what}\` on a constructor is outside the fragment: its effect is its class's construction`);
  if (at && (ts.isFunctionDeclaration(at) || ts.isMethodDeclaration(at) || ts.isArrowFunction(at) ||
      ts.isFunctionExpression(at)) && at.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword))
    scope.fail(node, `\`${what}\` on an async definition is outside the fragment: its call returns a promise where its body throws, so no frame of its body's normal return is the call's`);
}

/** `T` of `Fresh<T>`, an array type: `E[]`, `readonly E[]`, `Array<E>` or
 * `ReadonlyArray<E>`. */
function freshResult(scope: TermScope, node: TypeReferenceNode): TypeNode {
  const [type, ...others] = node.typeArguments ?? [];
  if (!type || others.length) return scope.fail(node, "`Fresh` takes an array type: `Fresh<T>`");
  const raw = unwrap(type);
  if (ts.isTypeReferenceNode(raw) && (scope.stated?.(raw) || scope.fresh?.(raw)))
    return scope.fail(raw, "a frame and a fresh result are written `Modifies<P, Fresh<T>>`");
  const [denseArg, ...denseOthers] = ts.isTypeReferenceNode(raw) && scope.dense?.(raw) ? raw.typeArguments ?? [] : [];
  const written = denseArg && denseOthers.length === 0 ? unwrap(denseArg) : raw;
  const operand = ts.isTypeOperatorNode(written) && written.operator === ts.SyntaxKind.ReadonlyKeyword ? unwrap(written.type) : written;
  const array = ts.isArrayTypeNode(operand) || (ts.isTypeReferenceNode(operand) && ts.isIdentifier(operand.typeName) &&
    (operand.typeName.text === "Array" || operand.typeName.text === "ReadonlyArray") && operand.typeArguments?.length === 1);
  if (!array) return scope.fail(type, "`Fresh` states an array allocated by the call: its type is an array type");
  return type;
}

/** A guard's promised type as written, `T` of `x is T`, or of `x is
 * Modifies<P, T>`, whose statement `statedResult` reads. */
function promisedType(scope: TermScope, node: ts.TypePredicateNode): TypeNode | undefined {
  const written = node.type && unwrap(node.type);
  return written && ts.isTypeReferenceNode(written) && scope.stated?.(written) ? written.typeArguments?.[1] : node.type;
}

type Change = "keep" | "init" | "scalar" | "extend" | "grow" | "any";
const parseChange = (text: string | null): Modifies<{}, Change | null> =>
  text === "keep" || text === "init" || text === "scalar" || text === "extend" || text === "grow" || text === "any" ? text : null;

/** A class key's change on the locations holding a value: `extend` and
 * `grow` are `scalar` there, since a value is no spine (`Change.onValue`). */
const onValue = (c: Change): Modifies<{}, ClosedFootprint["value"]> => c === "extend" || c === "grow" ? "scalar" : c;
/** A class key's change on the locations holding a spine: `init` and
 * `scalar` keep a spine. */
const onSpine = (c: Change): Modifies<{}, ClosedFootprint["spine"]> => c === "init" || c === "scalar" ? "keep" : c;

/** Whether a location key is one of the written form's: `cell(b)`, `R.f`,
 * `R[*]`, `R[#]`, `R.*`, or `R.**`, `R` a name or `this` followed by `.f` steps. */
const LOCATION_KEY = /^(?:[A-Za-z_$][\w$]*)(?:\.(?:[A-Za-z_$][\w$]*))*(?:\.(?:[A-Za-z_$][\w$]*|\*|\*\*)|\[\*\]|\[#\])$/;
const locationKey = (key: string): Modifies<{}, boolean> =>
  /^cell\([A-Za-z_$][\w$]*\)$/.test(key) || LOCATION_KEY.test(key);

/** Whether a statement's frame `P` is a type parameter in scope: a reference
 * the scope reads as a binder or as a declaration's parameter. */
function frameVariable(scope: TermScope, written: TypeNode): boolean {
  const node = unwrap(written);
  if (!ts.isTypeReferenceNode(node) || !ts.isIdentifier(node.typeName) || node.typeArguments?.length) return false;
  if (scope.isEffectParam?.(node.typeName.text)) return true;
  const term = scope.named(node, spanOf(scope, node), part => typeTerm(scope, part));
  return term.k === "binder" || term.k === "parameter";
}

/** The frame a type parameter `E` in scope states, `Modifies<E, T>`: every
 * location may change, values and spines at `any`, with no region and no
 * guarantee on a throw. A caller assumes no more of a callee of that type,
 * and every body is within it (SOURCE-ELABORATION.md, "Stated effects"). */
const variableFrame: StatedFrame = { footprint: { value: "any", spine: "any" }, onThrow: false, fresh: false, regions: [] };

/** Split a dotted prefix `".a.b"` (or `""`) into its field segments. */
function splitMidPath(mid: string): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return mid === "" ? [] : mid.slice(1).split(".");
}

const TYPED_ARRAY_NAMES = new Set([
  "Int8Array", "Uint8Array", "Uint8ClampedArray",
  "Int16Array", "Uint16Array", "Int32Array", "Uint32Array",
  "Float32Array", "Float64Array",
]);

/** Classify a parameter's syntactic type annotation as typed-array view only,
 * ordinary array only, or unknown/mixed, so `"x[*]"` emits `viewBuffer` for
 * typed arrays and `spine` for ordinary arrays without adding a spurious region
 * of the other kind. */
function classifySpineTypeNode(node: TypeNode | undefined): "view" | "array" | "both" {
  if (!node) return "both";
  let cur: TypeNode = unwrap(node);
  if (ts.isTypeOperatorNode(cur) && cur.operator === ts.SyntaxKind.ReadonlyKeyword) cur = unwrap(cur.type);
  if (ts.isUnionTypeNode(cur)) {
    const types = cur.types;
    let sawView = false;
    let sawArray = false;
    for (let i = 0; i < types.length; i++) {
      const ti = types[i];
      if (!ti) continue;
      const m = unwrap(ti);
      if (m.kind === ts.SyntaxKind.NullKeyword || m.kind === ts.SyntaxKind.UndefinedKeyword) continue;
      if (ts.isLiteralTypeNode(m) && m.literal.kind === ts.SyntaxKind.NullKeyword) continue;
      const k = classifySpineTypeNode(m);
      if (k === "both") return "both";
      if (k === "view") sawView = true;
      else sawArray = true;
    }
    if (sawView && !sawArray) return "view";
    if (sawArray && !sawView) return "array";
    return "both";
  }
  if (ts.isArrayTypeNode(cur) || ts.isTupleTypeNode(cur)) return "array";
  if (ts.isTypeReferenceNode(cur) && ts.isIdentifier(cur.typeName)) {
    const name = cur.typeName.text;
    if (TYPED_ARRAY_NAMES.has(name)) return "view";
    if (name === "Array" || name === "ReadonlyArray") return "array";
    if (name === "Dense" && cur.typeArguments && cur.typeArguments.length === 1) {
      return classifySpineTypeNode(cur.typeArguments[0]);
    }
  }
  return "both";
}

function classifySpineRoot(at: Node | null, root: string, midPath: readonly string[]): "view" | "array" | "both" {
  if (midPath.length > 0 || !at || !ts.isFunctionDeclaration(at)) return "both";
  const params = at.parameters;
  for (let i = 0; i < params.length; i++) {
    const p = params[i];
    if (p && ts.isIdentifier(p.name) && p.name.text === root) return classifySpineTypeNode(p.type);
  }
  return "both";
}

/** A statement's frame `P`, written in place as a type literal: `values`,
 * `spines`, `views`, `else` at a change, `onThrow: true`, and quoted location
 * keys (`"x[*]"`, `"x[#]"`, `"x.f"`, `"x.*"`, `"x.**"`). An omitted class key
 * or omitted `else` is `keep`. When `else` is non-`keep` or a declared-reach
 * key `"x.**"` is present, the statement carries an `EffectSpec` with every
 * entry and `else`; otherwise it uses the closed footprint and base regions
 * directly. */
function statementOf(scope: TermScope, written: TypeNode, at: Node | null, isEffects: boolean = false): StatedFrame {
  const node = unwrap(written);
  const shape = "a frame is written in place as a type literal `{ values?: c; fields?: c; spines?: c; views?: c; else?: c; onThrow?: true; \"L\"?: c }`, each `c` one of \"keep\", \"init\", \"scalar\", \"extend\", \"grow\", \"any\"";
  if (!ts.isTypeLiteralNode(node)) return scope.fail(written, shape);
  let value: ClosedFootprint["value"] = "keep";
  let spine: ClosedFootprint["spine"] = "keep";
  let view: ClosedFootprint["spine"] | undefined;
  let allFields: ClosedFootprint["value"] | undefined;
  let explicitValues: Change | null = null;
  let explicitFields: Change | null = null;
  let explicitSpines: Change | null = null;
  let explicitViews: Change | null = null;
  let hasElse = false;
  let dflt: Change = "keep";
  let hasReach = false;
  let hasModState = false;
  let hasSpine = false;
  let hasDeepPath = false;
  let onThrow = false;
  const regions: SpineRegion[] = [];
  const specEntries: { readonly region: EffectRegion; readonly change: Change }[] = [];
  const seen: string[] = [];
  for (const member of node.members) {
    if (!ts.isPropertySignatureDeclaration(member) || member.modifiers?.length || !member.type ||
        !(ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) || seen.includes(member.name.text) ||
        member.postfixToken)
      return scope.fail(member, shape);
    const key = member.name.text;
    seen.push(key);
    const type = unwrap(member.type);
    const literal = ts.isLiteralTypeNode(type) ? type.literal : null;
    const text = literal && ts.isStringLiteral(literal) ? literal.text : null;
    const change = parseChange(text);
    if (ts.isIdentifier(member.name) && key === "values" && change !== null) {
      value = onValue(change);
      explicitValues = change;
    } else if ((ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) && key === "fields" && change !== null) {
      allFields = onValue(change);
      explicitFields = change;
    } else if (ts.isIdentifier(member.name) && key === "spines" && change !== null) {
      spine = onSpine(change);
      explicitSpines = change;
    } else if ((ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) && key === "views" && change !== null) {
      view = onSpine(change);
      explicitViews = change;
    } else if ((ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) && key === "else" && change !== null) {
      hasElse = true;
      dflt = change;
    } else if (ts.isIdentifier(member.name) && key === "onThrow" && literal?.kind === ts.SyntaxKind.TrueKeyword) {
      onThrow = true;
    } else if (ts.isStringLiteral(member.name) && key === "@state" && change !== null) {
      hasModState = true;
      specEntries.push({ region: "modState", change });
    } else if (ts.isStringLiteral(member.name) && key === "@state") {
      return scope.fail(member, `"@state" is stated at a change: a class map at "@state" is outside the fragment`);
    } else if (ts.isStringLiteral(member.name) && locationKey(key)) {
      const classMap = ts.isTypeLiteralNode(type) && type.members.every(m =>
        ts.isPropertySignatureDeclaration(m) && ts.isIdentifier(m.name) && !m.postfixToken && m.type &&
        (m.name.text === "values" || m.name.text === "spines") && ts.isLiteralTypeNode(unwrap(m.type)) &&
        parseChange(literalText(unwrap(m.type))) !== null);
      if (change === null && !classMap)
        return scope.fail(member, `a location key's change is one of "keep", "init", "scalar", "extend", "grow", "any", or a class map \`{ values?: c; spines?: c }\``);
      const reachMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\.\*\*$/.exec(key);
      const cellsMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\[#\]$/.exec(key);
      const spineMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\[\*\]$/.exec(key);
      const fieldMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\.([A-Za-z_$][\w$]*|\*)$/.exec(key);
      const reachRoot = reachMatch?.[1], reachMid = reachMatch?.[2];
      const cellsRoot = cellsMatch?.[1], cellsMid = cellsMatch?.[2];
      const spineRoot = spineMatch?.[1], spineMid = spineMatch?.[2];
      const fieldRoot = fieldMatch?.[1], fieldMid = fieldMatch?.[2], fieldLeaf = fieldMatch?.[3];
      if (reachRoot !== undefined && reachMid !== undefined && change !== null) {
        const pos = regionPosition(scope, member, reachRoot, at, isEffects);
        const midPath = splitMidPath(reachMid);
        if (!scope.reach || !at)
          return scope.fail(member, `declared reach "${key}" requires a declaration scope with type definitions`);
        const acc = scope.reach(reachRoot, midPath, at, member);
        hasReach = true;
        specEntries.push({ region: { reach: { x: pos, acc } }, change });
      } else if (reachMatch) {
        return scope.fail(member, `declared reach "${key}" is stated at a change: a class map at a reach region is outside the fragment`);
      } else if (cellsRoot !== undefined && cellsMid !== undefined && change !== null) {
        const pos = regionPosition(scope, member, cellsRoot, at, isEffects);
        const midPath = splitMidPath(cellsMid);
        if (midPath.length > 1) hasDeepPath = true;
        regions.push({ position: pos, path: midPath, key: null, cells: true, change });
        if (!isEffects || classifySpineRoot(at, cellsRoot, midPath) !== "view") {
          specEntries.push({ region: { pathCells: { x: pos, fields: midPath } }, change });
        }
      } else if (cellsMatch) {
        return scope.fail(member, `an element-cells region "${key}" is stated at a change: a class map at a cells region is outside the fragment`);
      } else if (spineRoot !== undefined && spineMid !== undefined && change !== null) {
        const pos = regionPosition(scope, member, spineRoot, at, isEffects);
        const midPath = splitMidPath(spineMid);
        hasSpine = true;
        if (midPath.length > 1) hasDeepPath = true;
        regions.push({ position: pos, path: midPath, key: "[]", change });
        if (isEffects) {
          const kind = classifySpineRoot(at, spineRoot, midPath);
          if (kind !== "view") specEntries.push({ region: { path: { x: pos, fields: midPath, key: "[]" } }, change });
          if (kind !== "array") specEntries.push({ region: { viewBuffer: { x: pos, fields: midPath } }, change });
        } else {
          specEntries.push({ region: { path: { x: pos, fields: midPath, key: "[]" } }, change });
        }
      } else if (spineMatch) {
        return scope.fail(member, `a spine region "${key}" is stated at a change: a class map at a spine region is outside the fragment`);
      } else if (fieldRoot !== undefined && fieldMid !== undefined && fieldLeaf !== undefined && change !== null) {
        const pos = regionPosition(scope, member, fieldRoot, at, isEffects);
        const midPath = splitMidPath(fieldMid);
        if (midPath.length > 1) hasDeepPath = true;
        regions.push({ position: pos, path: midPath, key: fieldLeaf === "*" ? null : fieldLeaf, change });
        specEntries.push(fieldLeaf === "*"
          ? { region: { pathFields: { x: pos, fields: midPath } }, change }
          : { region: { path: { x: pos, fields: midPath, key: fieldLeaf } }, change });
      } else if (fieldMatch) {
        return scope.fail(member, `a field region "${key}" is stated at a change: a class map at a field region is outside the fragment`);
      } else {
        return scope.fail(member, `the location key "${key}" names regions no source statement reaches yet: a frame states \`values\`, \`fields\`, \`spines\`, \`views\`, \`else\`, \`onThrow\`, a parameter's spine/cells region \`"x[*]"\` or \`"x[#]"\`, a parameter's field region \`"x.g"\` or \`"x.*"\`, and declared reach \`"x.**"\``);
      }
    } else if (ts.isIdentifier(member.name) && (key === "value" || key === "store"))
      return scope.fail(member, `\`${key}\` is no key of a frame: the class keys are \`values\`, \`fields\`, \`spines\` and \`views\`, and a module cell is written \`"cell(${key})"\``);
    else if (!ts.isIdentifier(member.name) || key === "values" || key === "fields" || key === "spines" || key === "views" || key === "else" || key === "onThrow") return scope.fail(member, shape);
    else return scope.fail(member, `\`${key}\` is no key of a frame: a location is a quoted key (\`"x.f"\`, \`"x[*]"\`, \`"x[#]"\`, \`"x.*"\`, \`"x.**"\`), and a module cell is written \`"cell(${key})"\``);
  }
  if (hasReach || hasModState || (isEffects && (hasSpine || hasDeepPath || explicitFields !== null)) || (hasElse && dflt !== "keep")) {
    const entries: { readonly region: EffectRegion; readonly change: Change }[] = [];
    if (explicitValues !== null)
      entries.push({ region: { cls: { value: true, array: false, view: false } }, change: onValue(explicitValues) });
    if (explicitFields !== null)
      entries.push({ region: "fields", change: onValue(explicitFields) });
    if (explicitSpines !== null)
      entries.push({ region: { cls: { value: false, array: true, view: explicitViews === null } }, change: onSpine(explicitSpines) });
    if (explicitViews !== null)
      entries.push({ region: { cls: { value: false, array: false, view: true } }, change: onSpine(explicitViews) });
    for (const e of specEntries) entries.push(e);
    const spec: EffectSpec = { entries, else: dflt };
    return { footprint: { value: "any", spine: "any" }, onThrow, fresh: false, regions: [], spec };
  }
  const footprint = view === undefined ? { value, spine } : { value, spine, view };
  return allFields === undefined ? { footprint, onThrow, fresh: false, regions } : { footprint, onThrow, fresh: false, regions, allFields };
}

/** Parse a closed `EffectSpec` for an `AtMost<P>` bound on a function declaration:
 * every entry and default `else` (omitted means `"keep"`), always represented as
 * an `EffectSpec` without `onThrow`. */
export function effectSpecOf(scope: TermScope, written: TypeNode, at: Node | null): EffectSpec {
  const node = unwrap(written);
  const shape = "an effect specification is a type literal `{ values?: c; fields?: c; spines?: c; views?: c; else?: c; \"L\"?: c }`, each `c` one of \"keep\", \"init\", \"scalar\", \"extend\", \"grow\", \"any\"";
  if (!ts.isTypeLiteralNode(node)) return scope.fail(written, shape);
  let explicitValues: Change | null = null;
  let explicitFields: Change | null = null;
  let explicitSpines: Change | null = null;
  let explicitViews: Change | null = null;
  let dflt: Change = "keep";
  const specEntries: { readonly region: EffectRegion; readonly change: Change }[] = [];
  const seen: string[] = [];
  for (const member of node.members) {
    if (!ts.isPropertySignatureDeclaration(member) || member.modifiers?.length || !member.type ||
        !(ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) || seen.includes(member.name.text) ||
        member.postfixToken)
      return scope.fail(member, shape);
    const key = member.name.text;
    seen.push(key);
    const type = unwrap(member.type);
    const literal = ts.isLiteralTypeNode(type) ? type.literal : null;
    const text = literal && ts.isStringLiteral(literal) ? literal.text : null;
    const change = parseChange(text);
    if (ts.isIdentifier(member.name) && key === "values" && change !== null) {
      explicitValues = change;
    } else if ((ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) && key === "fields" && change !== null) {
      explicitFields = change;
    } else if (ts.isIdentifier(member.name) && key === "spines" && change !== null) {
      explicitSpines = change;
    } else if ((ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) && key === "views" && change !== null) {
      explicitViews = change;
    } else if ((ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) && key === "else" && change !== null) {
      dflt = change;
    } else if (ts.isStringLiteral(member.name) && key === "@state" && change !== null) {
      specEntries.push({ region: "modState", change });
    } else if (ts.isStringLiteral(member.name) && locationKey(key) && change !== null) {
      const reachMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\.\*\*$/.exec(key);
      const cellsMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\[#\]$/.exec(key);
      const spineMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\[\*\]$/.exec(key);
      const fieldMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\.([A-Za-z_$][\w$]*|\*)$/.exec(key);
      const reachRoot = reachMatch?.[1], reachMid = reachMatch?.[2];
      const cellsRoot = cellsMatch?.[1], cellsMid = cellsMatch?.[2];
      const spineRoot = spineMatch?.[1], spineMid = spineMatch?.[2];
      const fieldRoot = fieldMatch?.[1], fieldMid = fieldMatch?.[2], fieldLeaf = fieldMatch?.[3];
      if (reachRoot !== undefined && reachMid !== undefined) {
        const pos = regionPosition(scope, member, reachRoot, at);
        const midPath = splitMidPath(reachMid);
        if (!scope.reach || !at)
          return scope.fail(member, `declared reach "${key}" requires a declaration scope with type definitions`);
        const acc = scope.reach(reachRoot, midPath, at, member);
        specEntries.push({ region: { reach: { x: pos, acc } }, change });
      } else if (cellsRoot !== undefined && cellsMid !== undefined) {
        const pos = regionPosition(scope, member, cellsRoot, at, true);
        const midPath = splitMidPath(cellsMid);
        specEntries.push({ region: { pathCells: { x: pos, fields: midPath } }, change });
      } else if (spineRoot !== undefined && spineMid !== undefined) {
        const pos = regionPosition(scope, member, spineRoot, at, true);
        const midPath = splitMidPath(spineMid);
        specEntries.push({ region: { path: { x: pos, fields: midPath, key: "[]" } }, change });
      } else if (fieldRoot !== undefined && fieldMid !== undefined && fieldLeaf !== undefined) {
        const pos = regionPosition(scope, member, fieldRoot, at, true);
        const midPath = splitMidPath(fieldMid);
        specEntries.push(fieldLeaf === "*"
          ? { region: { pathFields: { x: pos, fields: midPath } }, change }
          : { region: { path: { x: pos, fields: midPath, key: fieldLeaf } }, change });
      } else {
        return scope.fail(member, `the location key "${key}" is not supported in an effect bound`);
      }
    } else {
      return scope.fail(member, shape);
    }
  }
  const entries: { readonly region: EffectRegion; readonly change: Change }[] = [];
  if (explicitValues !== null)
    entries.push({ region: { cls: { value: true, array: false, view: false } }, change: onValue(explicitValues) });
  if (explicitFields !== null)
    entries.push({ region: "fields", change: onValue(explicitFields) });
  if (explicitSpines !== null)
    entries.push({ region: { cls: { value: false, array: true, view: explicitViews === null } }, change: onSpine(explicitSpines) });
  if (explicitViews !== null)
    entries.push({ region: { cls: { value: false, array: false, view: true } }, change: onSpine(explicitViews) });
  for (const e of specEntries) entries.push(e);
  return { entries, else: dflt };
}

/** Parse a call-site closed effect literal keyed by lexical root variable names
 * (resolved to CFG slots in Lean lowering). Purely syntactic: zero alias or
 * escape inference. */
export function localEffectSpecOf(
  scope: TermScope,
  written: TypeNode,
  localReach?: (root: string, path: readonly string[], member: Node) => AccPath[],
): LocalEffectSpec {
  const node = unwrap(written);
  const shape = "an effect argument is a type literal `{ values?: c; fields?: c; spines?: c; views?: c; else?: c; \"L\"?: c }`, an effect variable `E`, or `Join<E, P>`";
  if (!ts.isTypeLiteralNode(node)) return scope.fail(written, shape);
  let explicitValues: Change | null = null;
  let explicitFields: Change | null = null;
  let explicitSpines: Change | null = null;
  let explicitViews: Change | null = null;
  let dflt: Change = "keep";
  const specEntries: { readonly region: LocalEffectRegion; readonly change: Change }[] = [];
  const seen: string[] = [];
  for (const member of node.members) {
    if (!ts.isPropertySignatureDeclaration(member) || member.modifiers?.length || !member.type ||
        !(ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) || seen.includes(member.name.text) ||
        member.postfixToken)
      return scope.fail(member, shape);
    const key = member.name.text;
    seen.push(key);
    const type = unwrap(member.type);
    const literal = ts.isLiteralTypeNode(type) ? type.literal : null;
    const text = literal && ts.isStringLiteral(literal) ? literal.text : null;
    const change = parseChange(text);
    if (ts.isIdentifier(member.name) && key === "values" && change !== null) {
      explicitValues = change;
    } else if ((ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) && key === "fields" && change !== null) {
      explicitFields = change;
    } else if (ts.isIdentifier(member.name) && key === "spines" && change !== null) {
      explicitSpines = change;
    } else if ((ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) && key === "views" && change !== null) {
      explicitViews = change;
    } else if ((ts.isIdentifier(member.name) || ts.isStringLiteral(member.name)) && key === "else" && change !== null) {
      dflt = change;
    } else if (ts.isStringLiteral(member.name) && key === "@state" && change !== null) {
      specEntries.push({ region: "modState", change });
    } else if (ts.isStringLiteral(member.name) && locationKey(key) && change !== null) {
      const reachMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\.\*\*$/.exec(key);
      const cellsMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\[#\]$/.exec(key);
      const spineMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\[\*\]$/.exec(key);
      const fieldMatch = /^([A-Za-z_$][\w$]*)((?:\.[A-Za-z_$][\w$]*)*)\.([A-Za-z_$][\w$]*|\*)$/.exec(key);
      const reachRoot = reachMatch?.[1], reachMid = reachMatch?.[2];
      const cellsRoot = cellsMatch?.[1], cellsMid = cellsMatch?.[2];
      const spineRoot = spineMatch?.[1], spineMid = spineMatch?.[2];
      const fieldRoot = fieldMatch?.[1], fieldMid = fieldMatch?.[2], fieldLeaf = fieldMatch?.[3];
      if (reachRoot !== undefined && reachMid !== undefined) {
        if (!localReach)
          return scope.fail(member, `declared reach "${key}" at a call site requires an annotated root binding`);
        const acc = localReach(reachRoot, splitMidPath(reachMid), member);
        specEntries.push({ region: { reach: { root: reachRoot, acc } }, change });
      } else if (cellsRoot !== undefined && cellsMid !== undefined) {
        specEntries.push({ region: { pathCells: { root: cellsRoot, fields: splitMidPath(cellsMid) } }, change });
      } else if (spineRoot !== undefined && spineMid !== undefined) {
        specEntries.push({ region: { path: { root: spineRoot, fields: splitMidPath(spineMid), key: "[]" } }, change });
      } else if (fieldRoot !== undefined && fieldMid !== undefined && fieldLeaf !== undefined) {
        const midPath = splitMidPath(fieldMid);
        specEntries.push(fieldLeaf === "*"
          ? { region: { pathFields: { root: fieldRoot, fields: midPath } }, change }
          : { region: { path: { root: fieldRoot, fields: midPath, key: fieldLeaf } }, change });
      } else {
        return scope.fail(member, `the location key "${key}" is not supported in an effect argument`);
      }
    } else {
      return scope.fail(member, shape);
    }
  }
  const entries: { readonly region: LocalEffectRegion; readonly change: Change }[] = [];
  if (explicitValues !== null)
    entries.push({ region: { cls: { value: true, array: false, view: false } }, change: onValue(explicitValues) });
  if (explicitFields !== null)
    entries.push({ region: "fields", change: onValue(explicitFields) });
  if (explicitSpines !== null)
    entries.push({ region: { cls: { value: false, array: true, view: explicitViews === null } }, change: onSpine(explicitSpines) });
  if (explicitViews !== null)
    entries.push({ region: { cls: { value: false, array: false, view: true } }, change: onSpine(explicitViews) });
  for (const e of specEntries) entries.push(e);
  return { entries, else: dflt };
}

/** Parse one explicit effect argument at a call site: `E`, `Join<E, P>`, or `{ ... }`. */
export function parseEffectArg(
  scope: TermScope,
  written: TypeNode,
  localReach?: (root: string, path: readonly string[], member: Node) => AccPath[],
): EffectArgAst {
  const node = unwrap(written);
  if (ts.isTypeReferenceNode(node)) {
    if (scope.join?.(node)) {
      const args = node.typeArguments ?? [];
      const [first, second] = args;
      if (args.length !== 2 || !first || !second)
        return scope.fail(node, "`Join<E, P>` takes an effect variable and a closed effect literal");
      const varNode = unwrap(first);
      if (!ts.isTypeReferenceNode(varNode) || !ts.isIdentifier(varNode.typeName) ||
          varNode.typeArguments?.length || !scope.isEffectParam?.(varNode.typeName.text))
        return scope.fail(first, "`Join<E, P>`'s first argument must be an enclosing effect variable");
      return { join: { var: varNode.typeName.text, extra: localEffectSpecOf(scope, second, localReach) } };
    }
    if (ts.isIdentifier(node.typeName) && !node.typeArguments?.length && scope.isEffectParam?.(node.typeName.text))
      return { var: node.typeName.text };
    return scope.fail(node, "an effect argument must be a closed effect literal, an enclosing effect variable `E`, or `Join<E, P>`");
  }
  return { closed: localEffectSpecOf(scope, node, localReach) };
}

/** The call position of a spine region's root: a parameter of the function
 * declaration stating it, `0` a `this` parameter, the others in order from
 * `1`. Refused: a statement at no function declaration, whose unit is no
 * region's check; a name no parameter declares; a parameter with a default,
 * a rest parameter and a pattern, whose value in the body is not the
 * call's. */
function regionPosition(scope: TermScope, member: Node, root: string, at: Node | null, allowDefault: boolean = false): number {
  if (!at || !ts.isFunctionDeclaration(at))
    return scope.fail(member, "a spine region is stated on a function declaration, whose unit checks it");
  const params = at.parameters;
  const index = params.findIndex(p => ts.isIdentifier(p.name) && p.name.text === root);
  const param = params[index];
  if (!param) return scope.fail(member, `a spine region's root \`${root}\` is a parameter of the declaration`);
  if ((!allowDefault && param.initializer) || param.dotDotDotToken)
    return scope.fail(member, `a spine region's root \`${root}\` is a parameter without a default and no rest parameter: its value in the body is the call's`);
  const first = params[0];
  const receiver = first !== undefined && ts.isIdentifier(first.name) && first.name.text === "this";
  return receiver ? index : index + 1;
}

const literalText = (node: TypeNode): Modifies<{}, string | null> =>
  ts.isLiteralTypeNode(node) && ts.isStringLiteral(node.literal) ? node.literal.text : null;

/** A type predicate's plain result, its effect and its promise's type: `x
 * is T` a type guard's, about the parameter `x`, `asserts x is T` an assertion
 * function's. Refused: a predicate about the receiver (`this is T`), whose
 * value is no actual; `asserts x` without a type, which promises the argument
 * truthy, no type of the fragment. */
export function promiseOf(scope: TermScope, node: ts.TypePredicateNode, ordinary: readonly ts.ParameterDeclaration[]):
    { plain: TypeTerm; effect: CallEffect; type: TypeTerm } {
  const name = node.parameterName;
  if (!ts.isIdentifier(name))
    return scope.fail(node, "a guard on `this` (`this is T`) is outside the fragment: its promise is about the receiver, which is no actual of the call");
  const promised = promisedType(scope, node);
  if (!promised)
    return scope.fail(node, "`asserts x` without a type is outside the fragment: it promises the argument truthy, which is no type of the fragment");
  const param = ordinary.findIndex((p) => ts.isIdentifier(p.name) && p.name.text === name.text);
  const declared = ordinary[param];
  if (!declared || declared.dotDotDotToken)
    return scope.fail(node, "a type predicate names a parameter other than a rest one");
  const span = spanOf(scope, node);
  return {
    plain: { k: "atom", name: node.assertsModifier ? "void" : "boolean", span },
    effect: promiseEffect(node.assertsModifier !== undefined, param),
    type: typeTerm(scope, promised, node),
  };
}

/** Several signatures as one term: their intersection, which a value meets by
 * meeting each. */
export function oneTerm(terms: FunctionTerm[], span: Span): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  const [only] = terms;
  if (terms.length === 1 && only) return only;
  const parts: TypeTerm[] = terms.map((term): TypeTerm => term);
  return { k: "intersection", parts, span };
}

type SchemeTerm = Extract<TypeTerm, { k: "scheme" }>;

/** Overloads of one callee, some of them generic, as one term. Where none is
 * generic, their intersection (`oneTerm`). Otherwise one scheme over every
 * generic overload's binders, holding every overload's signatures: each
 * names only its own binders, so quantifying the others over it states the
 * same signature, and the scheme is the overloads' intersection. Two
 * generic overloads binding the same name are refused: a signature's binder
 * would be quantified at both. */
export function overloadTerm(terms: (FunctionTerm | SchemeTerm)[], span: Span, what: string):
    Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  const schemes = terms.filter((t): t is SchemeTerm => t.k === "scheme");
  if (!schemes.length) return oneTerm(terms.filter((t): t is FunctionTerm => t.k === "function"), span);
  const [only] = terms;
  if (terms.length === 1 && only) return only;
  const binders = schemes.flatMap(s => s.binders);
  const names = binders.map(b => b.name);
  if (new Set(names).size !== names.length)
    throw Error(`${what} selects generic overloads binding the same type parameter name`);
  return { k: "scheme", binders, signatures: terms.flatMap(t => t.k === "scheme" ? t.signatures : [t]), span };
}

/** A member's key: an identifier, a declaration's string literal, or a
 * computed `[x]` whose `x` the scope resolves to a `unique symbol` constant.
 * Anything else has no key here. */
function propertyKey(scope: TermScope, name: Node | undefined): PropertyKey | null {
  if (!name) return null;
  if (ts.isIdentifier(name) || (!scope.annotation && ts.isStringLiteral(name))) return name.text;
  // A numeric name is the property its value names, `ToString` of it:
  // `0x10`, `16` and `1_6` are the key "16".
  if (ts.isNumericLiteral(name)) return numericKey(name.text);
  if (ts.isComputedPropertyName(name) &&
      (ts.isIdentifier(name.expression) || ts.isPropertyAccessExpression(name.expression))) {
    const literal = scope.literalKey?.(name.expression);
    if (literal !== null && literal !== undefined) return literal;
    if (scope.symbol) return { symbol: scope.symbol(name.expression) };
  }
  if (ts.isPrivateIdentifier(name) && scope.privateName) return { symbol: scope.privateName(name) };
  return null;
}

/** A record, or an interface body when `methods` is set: its method
 * signatures read the containing declaration as their receiver. A type
 * literal nested in a declaration (`methods` is "nested") may state plain
 * methods, host-relative members as an interface's are; one optional or
 * generic has no declaration to be read in. */
export function members(scope: TermScope, list: readonly TypeElement[], at: Node, span: Span,
    methods: boolean | "nested"): TypeTerm {
  const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
  let stringIndex: Extract<TypeTerm, { k: "object" }>["stringIndex"] = null;
  const calls: FunctionTerm[] = [];
  const names = new Set<string>();
  // Number index signatures, each subsumed by a string index of the same
  // contract or the object's number index once every member is read.
  type Index = NonNullable<Extract<TypeTerm, { k: "object" }>["stringIndex"]>;
  const numberIndexes: { member: Node; index: Index }[] = [];
  let symbolIndex: Index | null = null;
  const constructs: TypeTerm[] = [];
  // The fields property signatures state, which a class value's type states
  // as its static fields.
  const properties = new Set<Extract<TypeTerm, { k: "object" }>["fields"][number]>();
  const stable: string[] = [];
  const readonlyOnly = (modifiers: readonly Node[] | undefined) =>
    !modifiers?.some(m => m.kind !== ts.SyntaxKind.ReadonlyKeyword);
  const isReadonly = (modifiers: readonly Node[] | undefined) =>
    modifiers?.some(m => m.kind === ts.SyntaxKind.ReadonlyKeyword) === true;
  const named = (member: TypeElement & { readonly name?: Node }, message: string): PropertyKey => {
    const key = propertyKey(scope, member.name) ?? scope.fail(member, message);
    const text = typeof key === "string" ? key : `[symbol ${key.symbol}]`;
    if (names.has(text)) scope.fail(member, "duplicate field name in a record");
    names.add(text);
    return key;
  };
  if (scope.annotation && !list.length) scope.fail(at, "a record with no field has no location");
  // An annotation's index signature is checked first, then its fields, and
  // only then is any other member refused.
  const ordered = scope.annotation
    ? [...list.filter(ts.isIndexSignatureDeclaration), ...list.filter(ts.isPropertySignatureDeclaration),
       ...list.filter(m => !ts.isIndexSignatureDeclaration(m) && !ts.isPropertySignatureDeclaration(m))]
    : list;
  for (const member of ordered) {
    const typeParameters = ts.isMethodSignatureDeclaration(member) ? member.typeParameters : undefined;
    const memberSpan = spanOf(scope, member);
    if (ts.isPropertySignatureDeclaration(member)) {
      // A `readonly` member is a read capability: its write contract is
      // `never`, and nothing else about the field changes. A member's `?` is
      // its postfix token: the field constrains its key only where the object
      // has it.
      const optional = member.postfixToken?.kind === ts.SyntaxKind.QuestionToken;
      const message = scope.annotation ? "expected a required mutable field" : "unsupported property signature";
      if (!readonlyOnly(member.modifiers) || !member.type)
        scope.fail(member, message);
      const name = named(member, message);
      const declared = typeTerm(scope, member.type, member);
      const field = { name, optional, readonly: isReadonly(member.modifiers),
        type: optional && scope.exactOptional === false ? optionalTerm(declared, memberSpan) : declared,
        span: memberSpan };
      fields.push(field);
      properties.add(field);
      // A `@stable` member holds one value for its object's life
      // (POSITIVE-TYPES.md, "Records"): a required readonly field of a
      // string name, which an object literal allocated at the type owns at
      // a location of that one value.
      if (stableTag(member)) {
        if (optional || !field.readonly || typeof name !== "string")
          scope.fail(member, "a `@stable` member is a required readonly field of a string name");
        stable.push(name);
      }
    } else if (ts.isIndexSignatureDeclaration(member)) {
      const parameter = member.parameters[0];
      // A mutable index is a writable one at its read contract; Lean keeps
      // it invariant, as a mutable field is.
      if (member.parameters.length !== 1 || !parameter?.type || !member.type || !readonlyOnly(member.modifiers))
        scope.fail(member, "unsupported index signature");
      const kinds = indexKinds(scope, parameter.type);
      const index = { readonly: isReadonly(member.modifiers), value: typeTerm(scope, member.type, member),
        span: memberSpan };
      if (kinds.includes("string")) {
        if (stringIndex && !sameIndex(stringIndex, index))
          scope.fail(member, "two string index signatures with different contracts");
        stringIndex = index;
      }
      if (kinds.includes("number")) numberIndexes.push({ member, index });
      if (kinds.includes("symbol")) {
        if (symbolIndex && !sameIndex(symbolIndex, index))
          scope.fail(member, "two symbol index signatures with different contracts");
        symbolIndex = index;
      }
    } else if (ts.isConstructSignatureDeclaration(member)) {
      // A construct signature, read as a type literal's are
      // (`constructorForms`): the object is a class value.
      constructs.push(...constructorForms(scope, member, memberSpan));
    } else if (scope.annotation && !ts.isMethodSignatureDeclaration(member)) {
      scope.fail(at, "unsupported member in a record type");
    } else if (ts.isMethodSignatureDeclaration(member) && methods === true && typeParameters?.length &&
        !member.postfixToken && !member.modifiers?.length) {
      // A generic method is a readonly member whose type is a scheme: its own
      // type parameters are binders, named by spelling, which shadow the
      // declaration's. One whose signature is outside the fragment refuses
      // the declaration: the member is both read and produced at its
      // contract, and no weaker type is safe for both.
      const name = named(member, "unsupported method signature");
      if (!member.type) scope.fail(member, "unsupported method signature");
      const instantiated = scope.computedMethod?.(member, memberSpan);
      if (instantiated) {
        fields.push({ name, optional: false, readonly: true, type: instantiated, span: memberSpan });
        continue;
      }
      const { binders, forms } = quantified(scope, typeParameters, member.parameters, member.type,
        member, memberSpan);
      if (forms.some(m => m.receiver)) scope.fail(member, GENERIC_METHOD_RECEIVER);
      fields.push({ name, optional: false, readonly: true,
        type: { k: "scheme", binders,
          signatures: forms.map(m => ({ ...m, receiver: { k: "self", span: memberSpan } })),
          span: memberSpan }, span: memberSpan });
    } else if (ts.isMethodSignatureDeclaration(member)) {
      if (!methods || !member.type || typeParameters?.length || member.modifiers?.length)
        scope.fail(member, "unsupported method signature");
      if (methods === "nested" && member.postfixToken)
        scope.fail(member, "an optional method of a nested type literal has no declaration as its receiver");
      const name = named(member, "unsupported method signature");
      const forms = signatures(scope, member.parameters, member.type, member, memberSpan);
      // An optional method, `return?(...)`, is an optional field, whose
      // function takes the declaration as receiver, never another.
      const optional = member.postfixToken?.kind === ts.SyntaxKind.QuestionToken;
      if (optional && forms.some(m => m.receiver))
        scope.fail(member, "an optional method with a `this` parameter is outside the fragment: an optional method is an optional field, whose function takes its declaration as receiver");
      const fnType = oneTerm(forms.map(m => ({ ...m, receiver: hostReceiver(m, memberSpan) })), memberSpan);
      fields.push({ name, optional, readonly: false,
        type: optional && scope.exactOptional === false ? optionalTerm(fnType, memberSpan) : fnType,
        span: memberSpan });
    } else if (ts.isCallSignatureDeclaration(member)) {
      if (member.typeParameters?.length || !member.type)
        scope.fail(member, "generic or incomplete call signature");
      calls.push(...signatures(scope, member.parameters, member.type, member, memberSpan));
    } else scope.fail(member, "unsupported object member");
  }
  // Every numeric key is a string key: a number index with the string
  // index's contract adds nothing. One with another contract constrains the
  // canonical numeric keys apart from the others: the object's number index.
  let numberIndex: Index | null = null;
  for (const { member, index } of numberIndexes) {
    if (stringIndex && sameIndex(stringIndex, index)) continue;
    if (numberIndex && !sameIndex(numberIndex, index))
      scope.fail(member, "two number index signatures with different contracts");
    numberIndex = index;
  }
  // An interface of construct signatures alone is a class value meeting
  // each, as such a type literal is. With properties beside one construct
  // signature, it is a class value holding them as its static fields, own
  // data properties under invariant contracts.
  if (constructs.length) {
    if (stable.length) scope.fail(at, "a class value's static fields state no `@stable` member");
    const [only] = constructs;
    if (!fields.length && !stringIndex && !numberIndex && !symbolIndex && !calls.length)
      return constructs.length === 1 && only ? only : { k: "intersection", parts: constructs, span };
    if (stringIndex || numberIndex || symbolIndex || calls.length || constructs.length !== 1 ||
        only?.k !== "constructor" || fields.some(f => !properties.has(f)))
      scope.fail(at, "an object type with construct signatures and members other than properties: a class " +
        "value's type states its construct signature and its static fields, data properties");
    const statics = fields.map(f => !f.optional
      ? { name: f.name, type: f.type, ...(f.readonly ? { readonly: true as const } : {}) }
      : scope.fail(at, "an object type with construct signatures and an optional property: a class value's " +
        "static fields are required data properties"));
    return { ...only, statics };
  }
  return { k: "object", fields, stringIndex, ...(numberIndex ? { numberIndex } : {}),
    ...(symbolIndex ? { symbolIndex } : {}), calls, ...(stable.length ? { stable } : {}), span };
}

/** Whether a member's leading JSDoc comment states `@stable`. */
function stableTag(member: Node): boolean {
  const file = member.getSourceFile();
  return statesTag(file.text.slice(member.pos, member.getStart(file)), "stable");
}

/** Whether two index signatures state the same contract. */
function sameIndex(a: { readonly: boolean; value: TypeTerm }, b: { readonly: boolean; value: TypeTerm }): Modifies<{}, boolean> {
  return a.readonly === b.readonly && sameTerm(a.value, b.value);
}

/** Whether two type terms state the same contract: equal field by field,
 * each `span` left out, an absent optional field equal only to an absent
 * one. */
function sameTerm(a: TypeTerm, b: TypeTerm): Modifies<{}, boolean> {
  switch (a.k) {
    case "atom": return b.k === "atom" && a.name === b.name;
    case "literal": return b.k === "literal" && a.name === b.name && a.text === b.text;
    case "unique": return b.k === "unique" && a.symbol === b.symbol;
    case "union": return b.k === "union" && sameTerms(a.parts, b.parts);
    case "intersection": return b.k === "intersection" && sameTerms(a.parts, b.parts);
    case "array":
      return b.k === "array" && a.presence === b.presence && a.readonly === b.readonly && sameTerm(a.element, b.element);
    case "tuple":
      return b.k === "tuple" && a.presence === b.presence && a.readonly === b.readonly &&
        sameTerms(a.required, b.required) && sameTerms(a.optional, b.optional) && sameOptionalTerm(a.rest, b.rest);
    case "object":
      return b.k === "object" && a.fields.length === b.fields.length && a.fields.every((f, i) => {
        const g = b.fields[i];
        return g !== undefined && sameKey(f.name, g.name) && f.optional === g.optional && f.readonly === g.readonly &&
          sameTerm(f.type, g.type);
      }) && sameOptionalIndex(a.stringIndex, b.stringIndex) &&
        sameOptionalIndex(a.numberIndex ?? null, b.numberIndex ?? null) &&
        sameOptionalIndex(a.symbolIndex ?? null, b.symbolIndex ?? null) && sameTerms(a.calls, b.calls) &&
        sameOptionalTerm(a.prototype ?? null, b.prototype ?? null) && a.host === b.host && a.view === b.view &&
        sameStrings(a.stable ?? null, b.stable ?? null);
    case "function":
      return b.k === "function" && sameEffect(a.effect, b.effect) && sameOptionalTerm(a.receiver, b.receiver) &&
        sameTerms(a.params, b.params) && sameOptionalTerm(a.rest, b.rest) && sameTerm(a.result, b.result);
    case "constructor":
      return b.k === "constructor" && sameEffect(a.effect, b.effect) && sameTerms(a.params, b.params) &&
        sameOptionalTerm(a.rest, b.rest) && sameTerm(a.result, b.result) && sameStatics(a.statics ?? null, b.statics ?? null);
    case "pack": return b.k === "pack" && sameTerm(a.of, b.of);
    case "scheme":
      return b.k === "scheme" && a.binders.length === b.binders.length && a.binders.every((x, i) => {
        const y = b.binders[i];
        return y !== undefined && x.name === y.name && sameOptionalTerm(x.bound, y.bound) &&
          sameSlots(x.resolution, y.resolution) && sameOptionalTerm(x.default, y.default);
      }) && sameTerms(a.signatures, b.signatures);
    case "callable": return b.k === "callable";
    case "self": return b.k === "self";
    case "parameter": return b.k === "parameter" && a.index === b.index;
    case "binder": return b.k === "binder" && a.name === b.name;
    case "reference":
      return b.k === "reference" && a.reference.name === b.reference.name &&
        a.reference.arguments.length === b.reference.arguments.length &&
        a.reference.arguments.every(([start, end], i) => {
          const other = b.reference.arguments[i];
          return other !== undefined && other[0] === start && other[1] === end;
        }) &&
        a.reference.target.module === b.reference.target.module && a.reference.target.name === b.reference.target.name &&
        sameTerms(a.args, b.args);
  }
}

/** Whether two lists of type terms are equal element by element. */
function sameTerms(a: readonly TypeTerm[], b: readonly TypeTerm[]): Modifies<{}, boolean> {
  return a.length === b.length && a.every((x, i) => {
    const y = b[i];
    return y !== undefined && sameTerm(x, y);
  });
}

/** Whether two type terms, each possibly absent, are equal. */
function sameOptionalTerm(a: TypeTerm | null, b: TypeTerm | null): Modifies<{}, boolean> {
  return a === null || b === null ? a === b : sameTerm(a, b);
}

/** Whether two index signatures, each possibly absent, state the same contract. */
function sameOptionalIndex(a: { readonly: boolean; value: TypeTerm } | null, b: { readonly: boolean; value: TypeTerm } | null): Modifies<{}, boolean> {
  return a === null || b === null ? a === b : sameIndex(a, b);
}

/** Whether two property keys are the same key. */
function sameKey(a: PropertyKey, b: PropertyKey): Modifies<{}, boolean> {
  return typeof a === "string" || typeof b === "string" ? a === b : a.symbol === b.symbol;
}

/** Whether two lists of strings, each possibly absent, are equal. */
function sameStrings(a: readonly string[] | null, b: readonly string[] | null): Modifies<{}, boolean> {
  return a === null || b === null ? a === b : a.length === b.length && a.every((x, i) => x === b[i]);
}

/** Whether two class values' static fields, each list possibly absent, are equal. */
function sameStatics(a: readonly { name: PropertyKey; type: TypeTerm; readonly?: true }[] | null,
  b: readonly { name: PropertyKey; type: TypeTerm; readonly?: true }[] | null): Modifies<{}, boolean> {
  if (a === null || b === null) return a === b;
  return a.length === b.length && a.every((x, i) => {
    const y = b[i];
    return y !== undefined && sameKey(x.name, y.name) && sameTerm(x.type, y.type) && (x.readonly === true) === (y.readonly === true);
  });
}

/** Whether two resolution slots, each possibly absent, are equal. */
function sameSlots(a: ResolutionSlots | null, b: ResolutionSlots | null): Modifies<{}, boolean> {
  return a === null || b === null ? a === b : a.observation === b.observation && a.result === b.result;
}


/** The key kinds an index signature's parameter type names: `string`,
 * `number`, `symbol`, or a union of them. */
function indexKinds(scope: TermScope, node: TypeNode): ("string" | "number" | "symbol")[] {
  const kinds: ("string" | "number" | "symbol")[] = [];
  const add = (t: TypeTerm): void => {
    if (t.k === "union") t.parts.forEach(add);
    else if (t.k === "atom" && (t.name === "string" || t.name === "number" || t.name === "symbol")) kinds.push(t.name);
    else scope.fail(node, "an index signature's key is string, number or symbol");
  };
  add(scope.keys?.(node) ?? typeTerm(scope, node));
  return kinds;
}

/** `public`, `private` and `protected` are TypeScript's alone: at run time
 * the member is an ordinary property, so a class states it as any other
 * member. (`#x` names a private slot, not a property: it has no plain name.) */
export const CLASS_ACCESS: ts.SyntaxKind[] = [ts.SyntaxKind.PublicKeyword, ts.SyntaxKind.PrivateKeyword,
  ts.SyntaxKind.ProtectedKeyword];

/** Whether a class declaration is ambient: inside a declaration file (`.d.ts`)
 * or carrying (or enclosed by) a `declare` modifier. */
export function isAmbientClass(node: ts.ClassDeclaration): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  if (node.getSourceFile().isDeclarationFile) return true;
  for (let at: Node | undefined = node; at; at = at.parent)
    if (childrenOf(at, "modifiers").some(m => m.kind === ts.SyntaxKind.DeclareKeyword)) return true;
  return false;
}

/** A class declaration's instance type: its fields at their annotations and
 * its methods as readonly fields whose receiver is the instance. An instance
 * reaches a method through the prototype; within the fragment nothing tells a
 * prototype member from an own one, and no write reaches either, so the
 * readonly field is exact. Construction is the class value's concern. */
export function classInstance(scope: TermScope, node: ts.ClassDeclaration, span: Span,
    admit: (member: ts.ClassElement) => boolean = () => true,
    variadicMethods: boolean = false): TypeTerm {
  const fields: Extract<TypeTerm, { k: "object" }>["fields"] = [];
  const names = new Set<string>();
  const ambient = isAmbientClass(node);
  // The field of an ambient class's bodyless method, by name: a later
  // overload of the name joins it, and the joined field takes the first's
  // place in the instance's fields. Member names are distinct (`named`), so
  // the name finds the one field it replaces.
  const overloads = new Map<string, Extract<TypeTerm, { k: "object" }>["fields"][number]>();
  const named = (member: ts.ClassElement & { readonly name?: Node }): PropertyKey => {
    const name = member.name;
    // A private name `#x` is a key of its own, a symbol no code outside the
    // class spells (SOURCE-CONTRACTS.md, "Classes").
    const key = name && (ts.isIdentifier(name) || ts.isComputedPropertyName(name) || ts.isPrivateIdentifier(name))
      ? propertyKey(scope, name) : null;
    if (key === null) return scope.fail(member, "a class member needs a plain name");
    const text = typeof key === "string" ? key : `[symbol ${key.symbol}]`;
    if (names.has(text)) scope.fail(member, "duplicate class member");
    names.add(text);
    return key;
  };
  const only = (member: ts.ClassElement, allowed: ts.SyntaxKind[]) => {
    const modifiers = childrenOf(member, "modifiers");
    if (modifiers.some(m => !allowed.includes(m.kind) && !CLASS_ACCESS.includes(m.kind)))
      scope.fail(member, "a class member modifier outside the fragment");
  };
  for (const member of node.members) {
    if (!admit(member)) continue;
    const memberSpan = spanOf(scope, member);
    // A static member is the class value's, not an instance's.
    if ((ts.isPropertyDeclaration(member) || ts.isMethodDeclaration(member)) &&
        member.modifiers?.some(m => m.kind === ts.SyntaxKind.StaticKeyword))
      continue;
    // A static block is code the definition runs, no member of an instance.
    if (ts.isClassStaticBlockDeclaration(member)) continue;
    if (ts.isPropertyDeclaration(member)) {
      only(member, [ts.SyntaxKind.ReadonlyKeyword]);
      // `x?: T` is the optional field `x?: T | undefined` TypeScript
      // declares, as an optional parameter property is: a class field is
      // defined on every instance its construction allocates, holding
      // `undefined` where no initializer or constructor assigns it, and the
      // exact reading of `f?: T` (absent or a `T`) is false of it. `x!: T`
      // is a required one, whatever TypeScript was promised: the class
      // value's construction decides whether every instance holds a `T`
      // there.
      const name = named(member);
      const optional = member.postfixToken?.kind === ts.SyntaxKind.QuestionToken;
      // A field an ambient class declares without a type is read at
      // `unknown` and never written: nothing here says what it holds, or
      // what the code outside expects of it.
      const untyped = !member.type && ambient;
      const declared = (): TypeTerm => typeTerm(scope, member.type, member);
      fields.push({ name, optional,
        readonly: untyped || member.modifiers?.some(m => m.kind === ts.SyntaxKind.ReadonlyKeyword) === true,
        type: untyped ? { k: "atom", name: "unknown", span: memberSpan }
          : optional ? optionalTerm(declared(), memberSpan) : declared(),
        span: memberSpan });
    } else if (ts.isMethodDeclaration(member)) {
      // An async method is one returning its promise: its annotation, which
      // its body, read with `await` and its returns as intrinsic steps, is
      // checked against.
      only(member, [ts.SyntaxKind.AsyncKeyword]);
      if (member.postfixToken || member.asteriskToken)
        scope.fail(member, "an optional or generator method is outside the fragment");
      // Overloads of an ambient class's method, several declarations of one
      // name without a body, are one member: the conjunction of their
      // signatures, as a declared function's overloads are (`oneTerm`). A
      // later overload joins the field the first one states.
      const overloadName = ambient && !member.body && !member.typeParameters?.length && ts.isIdentifier(member.name)
        ? member.name.text : undefined;
      const overload = overloadName === undefined ? undefined : overloads.get(overloadName);
      if (overload) {
        const forms = signature(scope, member.parameters, member.type, member, memberSpan, true);
        const added = forms.map((f) => ({ ...f, receiver: hostReceiver(f, memberSpan) }));
        const earlier = overload.type.k === "intersection"
          ? overload.type.parts.filter((p): p is FunctionTerm => p.k === "function")
          : overload.type.k === "function" ? [overload.type] : [];
        const joined = { ...overload, type: oneTerm([...earlier, ...added], overload.span) };
        overloads.set(overloadName ?? "", joined);
        continue;
      }
      const name = named(member);
      const typeParameters = member.typeParameters;
      if (typeParameters?.length) {
        // A generic method is a host-relative member with quantified
        // signatures, as an interface's is: its own type parameters are
        // binders, named by spelling, which shadow the class's; its scheme's
        // signatures take the instance as receiver.
        const own = typeParameters.map(p => p.name.text);
        const inner: TermScope = {
          ...scope,
          named(node, span, read) {
            if (ts.isIdentifier(node.typeName) && own.includes(node.typeName.text)) {
              if (node.typeArguments?.length) scope.fail(node, "a type parameter takes no type arguments");
              return { k: "binder", name: node.typeName.text, span };
            }
            return scope.named(node, span, read);
          },
        };
        const binders: SchemeTerm["binders"] = [];
        for (const p of typeParameters) {
          binders.push({
            name: p.name.text,
            resolution: null,
            bound: p.constraint ? typeTerm(inner, p.constraint, p) : null,
            default: p.defaultType ? typeTerm(inner, p.defaultType, p) : null,
            span: spanOf(scope, p),
          });
        }
        // A defaulted parameter may be omitted, as a declared function's.
        const forms = signature(inner, member.parameters, member.type, member, memberSpan, true);
        if (forms.some((f) => f.receiver)) scope.fail(member, GENERIC_METHOD_RECEIVER);
        fields.push({ name, optional: false, readonly: true,
          type: { k: "scheme", binders, signatures: forms.map((f) => ({ ...f, receiver: { k: "self", span: memberSpan } })),
            span: memberSpan }, span: memberSpan });
        continue;
      }
      const forms = signature(scope, member.parameters, member.type, member, memberSpan, true);
      const bound = forms.map((f) => ({ ...f, receiver: hostReceiver(f, memberSpan) }));
      // A concrete non-ambient class method in a program module without a
      // rest parameter, defaulted parameters, method type parameters or a guard
      // discards actuals past its declared parameters, so its contract offers
      // both its fixed signature and that signature extended by `...unknown[]`,
      // as a module function's slot (`moduleArrow`) and an unannotated constant
      // closure (`constant-closure`) do. Generic classes' async methods have no
      // scheme claim (`writtenSchemes`) and keep their fixed signature alone.
      const first = bound[0];
      const asyncGeneric = !!node.typeParameters?.length &&
        member.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword) === true;
      const unknownRest: TypeTerm = { k: "atom", name: "unknown", span: memberSpan };
      const extended: FunctionTerm[] = variadicMethods && !ambient && !!member.body && !asyncGeneric &&
          !member.parameters.some(p => !!p.dotDotDotToken || !!p.initializer) &&
          bound.length === 1 && first && first.rest === null
        ? [first, { ...first, rest: unknownRest }]
        : bound;
      const field = { name, optional: false, readonly: true,
        type: oneTerm(extended, memberSpan), span: memberSpan };
      fields.push(field);
      if (ambient && !member.body && typeof name === "string") overloads.set(name, field);
    } else if (ts.isConstructorDeclaration(member)) {
      // A parameter property is a field the constructor assigns from its
      // parameter. Its visibility is TypeScript's alone; `readonly` is the
      // field's. An optional one, `x?: T`, is the optional field
      // `x?: T | undefined` TypeScript declares: the constructor assigns it on
      // every call, with the `undefined` an omitted argument binds.
      for (const p of member.parameters) {
        if (!p.modifiers?.length) continue;
        if (!ts.isIdentifier(p.name) || p.dotDotDotToken)
          scope.fail(p, "a parameter property needs a plain parameter");
        const name = p.name.text;
        if (names.has(name)) scope.fail(p, "duplicate class member");
        names.add(name);
        const type = typeTerm(scope, p.type, p);
        fields.push({ name, optional: !!p.questionToken,
          readonly: p.modifiers.some(m => m.kind === ts.SyntaxKind.ReadonlyKeyword),
          type: p.questionToken ? optionalTerm(type, spanOf(scope, p)) : type, span: spanOf(scope, p) });
      }
    } else if (!ts.isSemicolonClassElement(member)) {
      scope.fail(member, classMemberRefusal(member));
    }
  }
  const joined = fields.map((f) => typeof f.name === "string" ? overloads.get(f.name) ?? f : f);
  return { k: "object", fields: joined, stringIndex: null, calls: [], span };
}
