#!/usr/bin/env node
/*
 * Trusted front end for the verification experiment (see DESIGN.md).
 *
 * Reads a .ts file and emits a tree of the fragment language (fragment.mts) as
 * JSON, with every node carrying its [start, end) offsets in UTF-16 code units.
 * This program is the SYNTACTIC GATE: a construct outside the fragment is an
 * error, so a program it rejects can never be certified. Anything it accepts,
 * it describes exactly.
 *
 * This program is TRUSTED. It defines what the source text means; the verifier
 * reads the source through its Fragment alone. The gate's methods for enums and classes,
 * expressions, user-defined guards, and patterns and statements are in
 * fragment-classes.mts, fragment-expressions.mts, fragment-guards.mts and
 * fragment-statements.mts; the helpers they share are in fragment-support.mts.
 * All six are this one trusted program. Its refusals are indexed in
 * docs/SOURCE-FRAGMENT.md, and the tree it writes is docs/FRAGMENT-FORMAT.md's.
 */
import { type API, SymbolFlags, type Checker, type Project, type Type, TypeFlags } from "typescript/unstable/sync";
import * as ts from "typescript/unstable/ast";
import type { ArrowFunction, ClassDeclaration, Expression, FunctionDeclaration, FunctionExpression, Identifier, ImportDeclaration, InterfaceDeclaration, Node, ParameterDeclaration, SourceFile, Statement, TypeAliasDeclaration, TypeParameterDeclaration, VariableStatement, TypeNode } from "typescript/unstable/ast";
import { createHash } from "node:crypto";
// files.mts makes every file-system failure a tool failure.
import { noteInput, readText, realPath } from "./files.mts";
import { dirname, relative, resolve, sep } from "node:path";
// declaration-session.mts names the project a module is lowered in, rooted at the module.
import { moduleProject, moduleProjectText } from "./declaration-session.mts";
import type { DeclarationIdentity, IndexFact, ResolutionSlots, TypeDefinition, TypeTerm, ValueRoot } from "./declaration-types.mts";
import type { StatedFrame } from "./type-graph.mts";
import { withConditions } from "./type-graph.mts";
import { deepPartMap, mapDocument, mapFunctionParts } from "./fragment-parts.mts";
import { accOfTypeTerm, computedAlias, computedForm, effectSpecOf, isTransformingMappedNode, literalDefaultName, optionalTerm, parseEffectArg, resolutionSlots, restPositions, restRefusal, restTerm, REST_PACK_BOUND, REST_PACK_VALUE, statedResult, substitute, typeTerm, visitType, mapTypeParts, type MappedMember, type TermScope } from "./type-term.mts";
import type { Ast, EffectArgAst, EffectParamAst, Expr, FunctionAst, ModuleAst, Stmt, TypeParamAst } from "./fragment.mts";
import type { Span } from "./span.mts";
import { requireWellFormedText, wellFormedTextRefusal } from "./wire-strings.mts";
import { clauseRoots, loopBindings, loopInvariantTags, type ImportedInvariants } from "./bound-annotations.mts";
// thrown.mts reads what the TypeScript API throws into the message the gate reports, without asserting its type.
import { messageOf, passToolFailure, toolFailureOf, toolFailureText, type ToolFailure } from "./thrown.mts";
// syntax.mts reads the name, modifiers and other children a member or declaration of unasked kind carries, checking each is a node.
import { childOf, isImport, isStatic, nameOf, isTypeAlias, namedAccess } from "./syntax.mts";
import { enclosingBinders } from "./computed-types.mts";
// named-record.mts reads a named type's record shape, which a mapped type over it maps.
import { aliasMeaning, definitionKey, deferredInAst, deferredInModule, elaboratePreconditionWithRecords, recordShape, settleTerm, type NamedRecords } from "./named-record.mts";
// declaration-graph.mts collects the declarations the source reaches: the declaration document the Fragment carries for Lean to lower.
import { collectDeclarationsFromServices, exactOptionalOf, expressionAt, libraryArguments, libraryTerm, declarationSpanOf, rootedAtModule, type Answered,
  type BindingAnswers, type BindingRequests, type BlockType, type DeclarationObservations, type DeclarationServices,
  type EnumAnswers, type EnumRequests, type LibraryType, type OperationAnswers, type OperationRequests,
  type RootRequests, type SeenDiagnostic, type TypeAnswers, type TypeRequests }
  from "./declaration-graph.mts";
// compiler-channel.mts opens and releases the compiler, every request's failure a tool failure.
import { openFrontEndCompiler, releaseCompiler } from "./compiler-channel.mts";
import { asyncCompleteName, asyncReturnName, awaitName, enumMembersTerm, forInName, iterateForInName, iterateName, literalTerm,
  throwUninitializedName, ordinaryHasInstanceName, objectProtoKeys, type EnumMemberValue, type EnumReverse } from "./intrinsics.mts";
import { isDispatchMethod } from "./regexp.mts";
import { canvasGetters, canvasSetters, domSetters } from "./library-types.mts";
import type { GuardUndefined, TagValue } from "./host-families.mts";
import { type ClassRecord, type EnumInfo, type EnumMember, isTagSymbol, callableAssign, forInEntryReads, inKey, readOf, shadowName, shadowingLocals, skipParentheses, typeParameterMentioned, writesName, writtenElement, callTarget } from "./fragment-support.mts";
import * as classes from "./fragment-classes.mts";
import * as expressions from "./fragment-expressions.mts";
import * as statements from "./fragment-statements.mts";
import * as guards from "./fragment-guards.mts";
import { memberUses, namespaceMembers, type MemberUse, type NamespaceMember } from "./namespace-members.mts";
import { withoutMeaning, type ParameterKind } from "./written-applications.mts";

/* --------------------------------------------------------- the compiler -- */
// The compiler runs out of process and is addressed through one API instance.
// Opening it costs more than reading any one file, so a process that parses
// several shares it, and a process that parses one still pays it once.

let compiler: API | null = null;

// The text this process is working with, per absolute path. The compiler runs
// in another process with its own view of the disk, and a tool that holds a
// source in memory — an annotated rendering, or a fixture it
// just wrote — needs the tree to be the tree of *that* text, not of whatever
// the disk happens to hold. An entry here is what the compiler reads; a path
// with no entry falls through to the real file.
const contents: Map<string, string> = new Map();
const opened: Set<string> = new Set();
/** How many compilers the parser opened in this process, for the controls:
 * each parse opens its own. */
let openings: number = 0;
export const parserOpenings = (): number => openings;

/**
 * The project that owns a file: whichever `tsconfig.json` above it claims it,
 * or an inferred one. Exported because a checker-side consumer of this parse
 * needs the same project (and the same compiler process) the gate used.
 */
function projectFor(absolute: string, rootedIn?: string): Project {
  let active = compiler;
  if (!active) {
    active = openFrontEndCompiler(dirname(absolute), contents);
    openings++;
    compiler = active;
  }
  // A module lowered on its own is read in the named project rooted at it
  // (`moduleProject`), opened by its configuration alone: opening the module
  // as a document would load the named project, every file of it.
  if (rootedIn !== undefined) {
    const named = resolve(rootedIn), config = moduleProject(named, absolute);
    contents.set(config, moduleProjectText(active, named, absolute));
    const project = active.updateSnapshot({ openProjects: [config] }).getProject(config);
    if (!project) throw new Error(`the compiler did not open ${absolute}`);
    opened.add(absolute);
    return project;
  }
  // A file the compiler already holds is re-read rather than reused: the text
  // for a path can change between two opens in one process, and reusing the
  // first tree would leave every span pointing into a file that is no longer
  // there.
  const changed = opened.has(absolute);
  // The compiler keeps an open file's old text even when `fileChanges` names
  // it. Release that open document first, then reopen it from our current
  // snapshot bytes; otherwise a changed source can receive a stale tree.
  if (changed)
    active.updateSnapshot({ closeFiles: [absolute], fileChanges: { changed: [absolute] } });
  const snapshot = changed
    ? active.updateSnapshot({ openFiles: [absolute], fileChanges: { changed: [absolute] } })
    : active.updateSnapshot({ openFiles: [absolute] });
  opened.add(absolute);
  const project = snapshot.getDefaultProjectForFile(absolute);
  if (!project) throw new Error(`the compiler did not open ${absolute}`);
  return project;
}

/**
 * The compiler's tree for `text`, read as the file at `absolute`. The path
 * decides which `tsconfig.json` governs the file and what a diagnostic names;
 * the text is what is actually parsed.
 */
export function openText(absolute: string, text: string): SourceFile {
  contents.set(absolute, text);
  const file = projectFor(absolute).program.getSourceFile(absolute);
  if (!file) throw new Error(`the compiler produced no tree for ${absolute}`);
  return file;
}

function openFile(absolute: string, text: string, rootedIn?: string): { file: SourceFile; checker: Checker; project: Project } {
  contents.set(absolute, text);
  const project = projectFor(absolute, rootedIn);
  const syntax = project.program.getSyntacticDiagnostics(absolute);
  if (syntax.length > 0)
    throw new Error(`gate: parse error: ${syntax[0].text}`);
  const file = project.program.getSourceFile(absolute);
  if (!file)
    throw new Error(`gate: the compiler produced no tree for ${absolute}`);
  return { file, checker: project.checker, project };
}

/** The compiler the parse opened. */
function compilerOf(): API {
  if (!compiler) throw Error("tool failure: no compiler is open");
  return compiler;
}

/** Release the compiler. A long-lived caller may parse again afterwards. */
export function close(): void {
  release(null);
}

/** The parser's state reset, then its compiler released as
 * `releaseCompiler` does after `thrown`: the next parse opens another,
 * whatever releasing this one does. */
function release(thrown: { error: unknown } | null): void {
  const held = compiler;
  compiler = null;
  opened.clear();
  contents.clear();
  if (held) releaseCompiler(held, thrown);
}

/* -------------------------------------------------------------- the gate -- */
// One parse owns one source file. `fail` and `span` are the only two things
// that need it, and they are the only two that should: a gate rejection names
// a place in the file it is reading.

// Numeric literals in the fragment are plain decimals; every other spelling
// (hex, binary, octal, separators, bigint) is outside it.

/** A type name's spelling: an identifier's text, or, for the right of a
 * qualified name `N.T`, `N.T`. */
function qualifiedSpelling(name: Identifier): string {
  const parent = name.parent;
  return parent && ts.isQualifiedName(parent) && parent.right === name && ts.isIdentifier(parent.left)
    ? `${parent.left.text}.${name.text}` : name.text;
}

export class Gate {
  // Written out rather than a parameter property: node strips types, it does
  // not compile them, so the syntax has to be erasable.
  readonly file: SourceFile;
  /* Type-parameter names are resolved lexically. Keeping frames, rather than
   * one file-wide set, makes nested quantified callables representable without
   * conflating an inner binder with an outer binder of the same spelling.
   * Leaving a frame replaces each stack by its remainder, a field write, and
   * no reader keeps either stack (SOURCE-REWRITES.md, "A stack popped
   * through a field"). */
  typeParamScopes: Map<string, string>[] = [];
  effectParamScopes: Map<string, number>[] = [];
  resolutionScopes: TypeParamAst[][] = [];
  readonly resolutionAliases: Map<string, TypeAliasDeclaration> = new Map();
  standardAwaited: boolean = false;
  /** The file names the verifier's `Resolvable` (`resolvable.d.ts`). */
  standardResolvable: boolean = false;
  /** The file names the verifier's `Awaitable` (`resolvable.d.ts`). */
  standardAwaitable: boolean = false;
  /** The file names the verifier's `Modifies` (`resolvable.d.ts`), a
   * signature's statement of its frame. */
  standardWithin: boolean = false;
  /** The file names the verifier's `Effects` (`resolvable.d.ts`), a
   * signature's closed effect statement. */
  standardEffects: boolean = false;
  /** The file names the verifier's `Fresh` (`resolvable.d.ts`). */
  standardFresh: boolean = false;
  /** The file names the verifier's `SafeInt` (`resolvable.d.ts`). */
  standardSafeInt: boolean = false;
  /** The file names the verifier's `Dense` (`resolvable.d.ts`). */
  standardDense: boolean = false;
  /** The file names the verifier's `Footprint`, `AtMost`, and `Join` (`resolvable.d.ts`). */
  standardFootprint: boolean = false;
  standardAtMost: boolean = false;
  standardJoin: boolean = false;
  /** The project's `exactOptionalPropertyTypes` under `strictNullChecks`. */
  exactOptional: boolean | undefined = undefined;
  qualificationHeader: boolean = false;
  /** Local spelling to the arity and identity of its declaration root. A
   * reference names the declaration TypeScript resolved the spelling to. */
  /** The equations of the declared aliases that name an array, a tuple or
   * another alias, over their parameters: what a rest parameter typed by one
   * collects into (`restType`, `restTerm`), by identity (`identityKey`):
   * a module root's and a type declared in a block's, whose parameters
   * start with those it closes over. */
  readonly aliasEquations: Map<string, { total: number; expression: TypeTerm }> = new Map();
  readonly declaredTypes: Map<string,
    { required: number; total: number; declaration: DeclarationIdentity }> = new Map();
  /** Global spellings TypeScript binds to a standard library type read at
   * its meaning, `Array<T>` as `T[]` (`LibraryType`). */
  readonly libraryTypes: Map<string, LibraryType> = new Map();
  /** The declaration document's definitions by identity (`definitionKey`),
   * once it is complete, and those that are records written as one: a
   * named type's record shape is read from them (`recordShape`). */
  recordDefinitions: Map<string, TypeDefinition> | null = null;
  readonly recordKeys: Set<string> = new Set();
  /* Whether the code being read is strict, by a module or a "use strict"
   * directive (ECMAScript's, not TypeScript's `strict` option). An ordinary
   * function records it: its receiver rule is the strict one. */
  strict: boolean = false;
  /** `e[k]` keys TypeScript binds to a `unique symbol` constant, by span:
   * the symbol, as the declaration document lists it. */
  symbolKeys: Map<string, number> = new Map();
  /** The symbols the declaration document lists, by index: which one a
   * computed class member's key names. */
  symbolIdentities: readonly { module: string; name: string }[] = [];
  /** Private names `#x`, by span: the symbol of the member each names, as
   * the declaration document lists it. */
  readonly privateKeys: Map<string, number> = new Map();
  /** The computed types of the file's annotations (`computedForm`), by span:
   * the term TypeScript's evaluation denotes, or the reason it has none
   * (`computed-types.mts`). */
  readonly computedTypes: Map<string, Answered<TypeTerm>> = new Map();
  /** The omitted arguments of the file's references to declarations, by
   * span: each the parameter's default at the arguments before it, or the
   * reason it has none. */
  readonly completions: Map<string, Answered<TypeTerm[]>> = new Map();
  /** The file's type applications and calls with explicit type arguments
   * that have positions whose parameter has no type meaning, by span: the
   * parameters' kinds (`parameterKinds`), by which each argument is read. */
  readonly meaninglessArguments: Map<string, readonly ParameterKind[]> = new Map();
  /** Positions of bounded effect arguments (`AtMost<P>`) on calls with explicit
   * type arguments, by call span. */
  readonly effectArgPositions: Map<string, readonly number[]> = new Map();
  /** Bounded callback parameter mappings for function declarations with
   * `AtMost<P>` effect parameters, by parameter span. */
  readonly effectCallbacks: Map<string, Answered<number | null>> = new Map();
  /** The file's type references TypeScript binds to a type declared in one
   * of its blocks, by span: that declaration, or the reason it is refused
   * (`blockTypes` of the declaration graph). */
  readonly blockTypes: Map<string, Answered<BlockType>> = new Map();
  /** The computed keys of the file's annotations' type literals, by span of
   * the key expression: the `unique symbol` each names, as the declaration
   * document lists it, or the reason it names none. */
  readonly symbolNames: Map<string, Answered<number | { literal: string; value: string | number }>> = new Map();
  /** Mapped types' keys and library mapped types' arguments in the file's
   * annotations, by span: the union of literals and primitives TypeScript
   * computes for each, or null. */
  readonly keyTypes: Map<string, Answered<TypeTerm | null>> = new Map();
  /** Mapped types over `keyof` in the file's annotations, by span: their
   * members as TypeScript resolves them, or null. */
  readonly mappedMembers: Map<string, readonly MappedMember[] | null> = new Map();
  /** `C.x` member names TypeScript binds to a static member of the file's
   * class `C`, by span: the class. */
  staticReads: Map<string, string> = new Map();
  /** `X.m` reads of a static member a base class of `X` declares
   * (`inheritedStatic`), by span. */
  readonly inheritedStatics: Set<string> = new Set();
  /** `instanceof` right operands TypeScript binds to a class the file
   * declares, at its top level or in a block, by span: the class. */
  readonly classTests: Map<string, string> = new Map();
  /** The names of the classes the file's blocks declare. */
  readonly localClasses: Set<string> = new Set();
  /** `instanceof` right operands whose type TypeScript gives states
   * `[Symbol.hasInstance]`, by span. */
  readonly hookTests: Set<string> = new Set();
  /** `instanceof` right operands TypeScript binds to an import of a class
   * declaration another module of the program checks, whose type states no
   * `[Symbol.hasInstance]` (`importedClassTest`), by span. */
  readonly importedClassTests: Set<string> = new Set();
  /** A `for...of` iterable's iteration intrinsic, where TypeScript's type of
   * it picks one other than `%Iterate%`, or, for a program's iterable,
   * `client`, `client-method` (its iterator's `return` a required method) or
   * `client-unclosable` (its iterator's type states no `return`), by the
   * iterable's span; likewise a spread's operand and an array pattern's
   * initializer. */
  readonly iterations: Map<string, string> = new Map();
  /** The keys of `k in o` tests the host answers (`%HasProperty%`). */
  readonly hostIns: Set<string> = new Set();
  /** The member names of `o.m.call(…)`, `.apply` and `.bind` TypeScript
   * resolves to a method. */
  readonly methodTargets: Set<string> = new Set();
  /** The element reads `%ElementAt%` answers. */
  readonly hostElements: Set<string> = new Set();
  /** The element reads `o[n.toString()]` of a number `n`, each the read
   * `o[n]` (SOURCE-ELABORATION.md, "Keyed access at a number's string"). */
  readonly numberKeys: Set<string> = new Set();
  /** The element reads and writes at a number and the `length` reads of a
   * view of bytes, by span: the intrinsic reading or writing each
   * (`library-types.mts`). */
  readonly byteReads: Map<string, string> = new Map();
  /** The member writes and reads of a 2D context at a key its host
   * accessor sets or gets, by their spans: the accessor's intrinsic
   * (`library-types.mts`, `canvasSetters` and `canvasGetters`). */
  readonly hostMembers: Map<string, string> = new Map();
  /** The open reads `%Read:k%` answers, by span: each its intrinsic. */
  readonly openReads: Map<string, string> = new Map();
  /** Each regular expression literal's intrinsic, `%RegExp:Σ%`, by span. */
  readonly regexps: Map<string, string> = new Map();
  /** Each string method call dispatching to its object argument's
   * well-known-symbol method, by the call's span: `%Dispatch:m%`. */
  readonly dispatches: Map<string, string> = new Map();
  /** The reads `for...in` bodies start with at their keys
   * (`forInEntryReads`), by span: the hidden name of the entry the loop's
   * step yields. */
  readonly entryReads: Map<string, string> = new Map();
  /** The well-known `Symbol.iterator`'s index among the declaration
   * document's symbols, where a program iterable is iterated. */
  wellKnownIterator: number | null = null;
  /** The standard library's well-known symbols the host reads off an
   * object a literal or a class's prototype makes (`Symbol.toStringTag`,
   * `Symbol.toPrimitive`, …), by index: keys no literal or class of the
   * fragment writes (`writtenSymbol`). */
  hostSymbols: Set<number> = new Set();
  /** The declaration document's entries for the standard library's
   * `Symbol.toStringTag`, by index. */
  tagSymbols: Set<number> = new Set();
  /** The statement being lowered, where it runs a program iterable's
   * protocol before its own code (`hoistTarget`): the spread collected, and
   * the claim sites the lowering takes from the statement. */
  hoist: { stmt: Statement; spread: ts.SpreadElement | null;
    site: { entry(): Modifies<{ values: "any"; spines: "grow" }, number>; span(): Modifies<{ values: "any"; spines: "grow" }, Span> } } | null = null;
  /** Claim site allocators for inline protocol collections outside a hoisted
   * statement (expression-bodied arrows, module top-level, etc.), keyed by
   * the enclosing node. */
  readonly inlineSites: Map<Node, { entry(): Modifies<{ values: "any"; spines: "grow" }, number>; span(): Modifies<{ values: "any"; spines: "grow" }, Span> }> = new Map();
  /** The statements a lowering runs before the statement being lowered. */
  hoisted: Stmt[] = [];
  /** The array pattern rest targets TypeScript types as a slice, by span. */
  readonly slices: Set<string> = new Set();
  /** Identifiers in a class's own body TypeScript binds to that class, by
   * span: the class. */
  readonly classReads: Map<string, string> = new Map();
  /** Identities of the declarations collected in the source type graph. */
  readonly typeIdentities: Set<string> = new Set();
  /** Closure parameters written without a type, by the span of their name:
   * the type TypeScript gives each from its context, or why none states it. */
  readonly contextualParams: Map<string, Answered<TypeTerm>> = new Map();
  /** Arrows and function expressions written without type parameters and
   * with a parameter written without a type, by the closure's span: the type parameters of the
   * signature TypeScript gives each, its context's, or why none states them. */
  readonly contextualBinders: Map<string, Answered<string[]>> = new Map();
  /** The type TypeScript gives each static field written without an
   * annotation, by its name's span, or why none. */
  readonly staticTypes: Map<string, Answered<TypeTerm>> = new Map();
  /** The callable form's annotations TypeScript infers for an
   * `Object.assign(arrow, literal)` written without type arguments, by the
   * call's span, or why none. */
  readonly assignTypes: Map<string, Answered<{ functionType: TypeTerm; bagType: TypeTerm }>> = new Map();
  /** Local bindings that shadow a binding of an enclosing scope, and every
   * reference TypeScript resolves to one, by the span of the identifier: the
   * name the fragment gives the binding instead (`shadowName`). */
  readonly renames: Map<string, string> = new Map();
  /** The fragment's name of a value binding or reference spelled by `id`:
   * its own text, unless it is or names a shadowing local (`renames`). */
  local(id: Identifier): Modifies<{}, string> {
    return this.renames.get(`${id.getStart(this.file)}:${id.end}`) ?? id.text;
  }
  /** The class whose instance members are being lowered: its own name reads
   * its class binding there (`selfName`). */
  selfClass: { name: string; generic: boolean } | null = null;
  /** The classes lowered so far, by name: what a class extending one reads
   * (`classStmt`). */
  readonly classRecords: Map<string, ClassRecord> = new Map();
  /** The declarators of early bindings (`markEarly`). */
  readonly earlyDecls: Set<Node> = new Set();
  /** The module constants lowered as module cells (`keyAddedConstant`). */
  readonly moduleCellConstants: Set<ts.VariableDeclarationList> = new Set();
  /** The class a method being lowered inherits from: what `super.m(...)`
   * calls. */
  superClass: ClassRecord | null = null;
  /** Calls the reviewed overlay of library globals reads as a test of the
   * calculus, `Array.isArray(e)`, and `e instanceof Array`, by span. */
  readonly globalTests: Set<string> = new Set();
  /** The import bindings of a listed guard of the compiler API's family
   * (HOST-FAMILIES.md, "Calls"), by local name: its kind, its exact tag
   * values and the domain its declared parameter states. */
  readonly hostGuards: Map<string, { domain: TypeTerm; field: string | null; tags: readonly (number | string)[];
    onUndefined: GuardUndefined }> = new Map();
  /** Statement calls of `node:assert/strict`'s `assert` and `ok` read as the
   * calculus's own test, by span. */
  readonly assertionCalls: Set<string> = new Set();
  /** Calls the reviewed overlay reads as a call of an intrinsic,
   * `Promise.resolve(v)`, by span: the intrinsic's name. */
  readonly globalIntrinsics: Map<string, string> = new Map();
  /** Calls the reviewed overlay reads as the global's construct, `Error(m)`,
   * by span. */
  readonly globalConstructs: Set<string> = new Set();
  /** Tagged templates whose tag the overlay reads as `String.raw`, by span:
   * each is the template of its raw strings (`rawTemplate`). */
  readonly globalRawTemplates: Set<string> = new Set();
  readonly globalReceiverApplies: Set<string> = new Set();
  /** The file's enums by name (SOURCE-CONTRACTS.md, "Enums"), each member's value as
   * TypeScript computes it, once the declaration graph has been read. */
  readonly enums: Map<string, EnumInfo> = new Map();
  /** The enums the file imports, by local name, with their members as the
   * declaration graph read them. */
  readonly importedEnums: Map<string, { members: readonly EnumMemberValue[]; reverse: EnumReverse }> = new Map();
  /** Reads of a `const enum` member TypeScript writes as the member's value,
   * by span: that value. */
  readonly constEnumReads: Map<string, string | number> = new Map();
  /** Reads in an enum member's initializer of a member of the same enum,
   * bare or `E.M`, `E["M"]`, by span, with the member's span. */
  readonly enumMemberReads: Map<string, string> = new Map();
  // Mode of the ordinary function that bound `this`, or no binding. A strict
  // arrow captures its creator's already-converted receiver; it cannot rebind it.
  receiverMode: "strict" | "sloppy" | null = null;
  /* Whether the function whose body is being read is async: its returns
     settle the promise its call returned (`intrinsics.mts`). */
  asyncBody: boolean = false;
  /* Whether that function is a type guard or an assertion function: a
     return of a Boolean by its form is then a condition (`booleanReturn`). */
  guardBody: boolean = false;
  /** Each occurrence of a namespace member (`namespace-members.mts`), a
   * member read or a qualified type name, by its span: the binding it reads. */
  namespaceUses: Map<string, { member: NamespaceMember; use: MemberUse }> = new Map();
  /** The names TypeScript binds to the standard library's declarations
   * alone, among those the gate lowers specially (`libraryNames`), by span. */
  readonly libraryNames: Set<string> = new Set();
  /** The names the file declares nowhere that TypeScript binds to the
   * standard library's `var`s and functions alone, by span. */
  readonly libraryValues: Set<string> = new Set();
  /** The identifiers spelled `undefined` that TypeScript binds to the global
   * `undefined`, by span: those alone read the value `undefined`. */
  readonly globalUndefined: Set<string> = new Set();
  /** The type invariants (`@invariant`) of the definitions the
   * declaration graph read, by `definitionKey`: each one's clauses and the
   * declaration its `@representation` names (`DeclarationObservations.invariant`). */
  readonly invariants: Map<string, { declaration: DeclarationIdentity; clauses: readonly string[];
    representation: (DeclarationIdentity & { refused?: never }) | null | { refused: string } }> = new Map();
  /** The global `Object`s of `Object.assign` calls, which no global value
   * stands for: each is the intrinsic or refused, by span. */
  readonly assignObjects: Set<string> = new Set();

  constructor(file: SourceFile) {
    this.file = file;
  }

  /** The binding a namespace member read or qualified type name reads, or
   * undefined for another node. */
  namespaceMember(node: Node): Modifies<{ values: "any"; spines: "grow" }, string | undefined> {
    return this.namespaceUses.get(this.span(node).join(":"))?.member.local;
  }

  /** Whether TypeScript binds a name to the standard library's
   * declarations alone: `Object` of `Object.assign`, or the member `call`,
   * `apply` or `bind` of a function. A local, an import or a namespace
   * member of that spelling is not. */
  libraryName(node: Node): Modifies<{ values: "any"; spines: "grow" }, boolean> {
    return this.libraryNames.has(this.span(node).join(":"));
  }

  /** The leading `"use strict"` directives of a directive prologue: whether
   * there is one, and how many statements the prologue's "use strict" members
   * occupy, which are dropped since they do nothing else. Another directive
   * stays an ordinary statement. */
  useStrict(statements: readonly Statement[]): Modifies<{ values: "any"; spines: "grow" }, {
    strict: boolean;
    skip: Set<Statement>;
  }> {
    const skip = new Set<Statement>();
    for (const statement of statements) {
      if (
        !ts.isExpressionStatement(statement) ||
        !ts.isStringLiteral(statement.expression)
      )
        break;
      // The directive is the exact source text, without escapes.
      const raw = statement.expression.getText(this.file);
      if (raw === '"use strict"' || raw === "'use strict'") skip.add(statement);
    }
    return { strict: skip.size > 0, skip };
  }

  hasTypeParam(name: string): Modifies<{ values: "any"; spines: "grow" }, boolean> {
    for (const scope of this.typeParamScopes) if (scope.has(name)) return true;
    return false;
  }

  hasEffectParam(name: string): Modifies<{ values: "any"; spines: "grow" }, boolean> {
    for (const scope of this.effectParamScopes) if (scope.has(name)) return true;
    return false;
  }

  atMostBound(bound: TypeNode | undefined): TypeNode | null {
    let cur = bound;
    while (cur && ts.isParenthesizedTypeNode(cur)) cur = cur.type;
    if (!cur || !ts.isTypeReferenceNode(cur) || !ts.isIdentifier(cur.typeName)) return null;
    if (cur.typeName.text !== "AtMost" || !this.standardAtMost ||
        this.hasTypeParam("AtMost") || this.blockTypeAt(cur) || this.declaredTypes.has("AtMost"))
      return null;
    const args = cur.typeArguments ?? [];
    const [arg] = args;
    if (args.length !== 1 || !arg)
      return this.fail(cur, "`AtMost<P>` takes one effect-specification type literal");
    return arg;
  }

  /** The name a type parameter in scope is emitted under: its spelling, or,
   * for a class's generic method, its member's binder name (`lambda`). */
  typeParamName(name: string): Modifies<{ values: "any"; spines: "grow" }, string> {
    for (const scope of this.typeParamScopes) {
      const emitted = scope.get(name);
      if (emitted !== undefined) return emitted;
    }
    return name;
  }

  /** The qualification a bound declares: the verifier's `Resolvable` or
   * `Awaitable`, by the declaration the file's name binds to, not shadowed by
   * a type parameter. */
  qualificationBound(bound: TypeNode | undefined): Modifies<{ values: "any"; spines: "grow" }, "resolvable" | "awaitable" | null> {
    if (!bound || !ts.isTypeReferenceNode(bound) || !ts.isIdentifier(bound.typeName) ||
        bound.typeArguments?.length) return null;
    const name = bound.typeName.text;
    if (this.hasTypeParam(name) || this.blockTypeAt(bound)) return null;
    return name === "Resolvable" && this.standardResolvable ? "resolvable"
      : name === "Awaitable" && this.standardAwaitable ? "awaitable" : null;
  }

  /** A function declaration's type parameters may be qualified
   * (`qualifiable`): `T extends Resolvable` declares it resolvable, owning
   * its observation and result, `T extends Awaitable` awaitable, owning its
   * observation; neither is a subtype bound. */
  enterTypeParams(
    parameters: readonly TypeParameterDeclaration[] | undefined,
    rename?: (parameter: TypeParameterDeclaration, index: number) => string,
    qualifiable: boolean = false,
  ): TypeParamAst[] {
    const local = new Map<string, string>();
    const effectLocal = new Map<string, number>();
    const result: TypeParamAst[] = [];
    this.typeParamScopes.unshift(local);
    this.effectParamScopes.unshift(effectLocal);
    this.resolutionScopes.unshift(result);
    try {
      if (parameters !== undefined) {
        for (let index = 0; index < parameters.length; index++) {
          const tp = parameters[index];
          if (!tp) continue;
          if (tp.defaultType)
            this.fail(tp, "type parameter defaults are outside the fragment");
          if (tp.name.kind !== ts.SyntaxKind.Identifier)
            this.fail(tp, "expected a type-parameter name");
          if (local.has(tp.name.text) || effectLocal.has(tp.name.text)) this.fail(tp, "duplicate type parameter");
          const name = rename ? rename(tp, index) : tp.name.text;
          const qualification = this.qualificationBound(tp.constraint);
          if (qualification) {
            if (!qualifiable) this.fail(tp, "Resolvable and Awaitable qualify a type parameter of a function declaration's signature");
            if (parameters.length !== 1) this.fail(tp, "a resolution-qualified signature has exactly one source parameter");
            result.push({ name, bound: null, resolution: resolutionSlots(name, qualification) });
            local.set(tp.name.text, name);
            continue;
          }
          // A bound is any type the fragment reads; which bounds a checker can
          // use is Lean's to say.
          const bound: TypeTerm | null = tp.constraint ? this.typeOf(tp.constraint) : null;
          result.push({ name, bound, resolution: null });
          local.set(tp.name.text, name);
        }
      }
      return result;
    } catch (error) {
      this.typeParamScopes = this.typeParamScopes.slice(1);
      this.effectParamScopes = this.effectParamScopes.slice(1);
      this.resolutionScopes = this.resolutionScopes.slice(1);
      throw error;
    }
  }

  /** Enter a function declaration's type parameters, keeping `E extends AtMost<P>`
   * effect parameters separate from value `typeParams` so `SchemeRow` stays
   * untouched. */
  enterFunctionTypeParams(
    parameters: readonly TypeParameterDeclaration[] | undefined,
    at: FunctionDeclaration,
  ): { typeParams: TypeParamAst[]; effectParams: EffectParamAst[] } {
    const local = new Map<string, string>();
    const effectLocal = new Map<string, number>();
    const result: TypeParamAst[] = [];
    const pendingEffects: { name: string; boundNode: TypeNode }[] = [];
    this.typeParamScopes.unshift(local);
    this.effectParamScopes.unshift(effectLocal);
    this.resolutionScopes.unshift(result);
    try {
      if (parameters !== undefined) {
        for (let index = 0; index < parameters.length; index++) {
          const tp = parameters[index];
          if (!tp) continue;
          if (tp.defaultType)
            this.fail(tp, "type parameter defaults are outside the fragment");
          if (tp.name.kind !== ts.SyntaxKind.Identifier)
            this.fail(tp, "expected a type-parameter name");
          if (local.has(tp.name.text) || effectLocal.has(tp.name.text)) this.fail(tp, "duplicate type parameter");
          const atMost = this.atMostBound(tp.constraint);
          if (atMost !== null) {
            effectLocal.set(tp.name.text, pendingEffects.length);
            pendingEffects.push({ name: tp.name.text, boundNode: atMost });
            continue;
          }
          const name = tp.name.text;
          const qualification = this.qualificationBound(tp.constraint);
          if (qualification) {
            if (parameters.length !== 1) this.fail(tp, "a resolution-qualified signature has exactly one source parameter");
            result.push({ name, bound: null, resolution: resolutionSlots(name, qualification) });
            local.set(tp.name.text, name);
            continue;
          }
          const bound: TypeTerm | null = tp.constraint ? this.typeOf(tp.constraint) : null;
          result.push({ name, bound, resolution: null });
          local.set(tp.name.text, name);
        }
      }
      const effectParams: EffectParamAst[] = [];
      for (const pe of pendingEffects) {
        effectParams.push({ name: pe.name, bound: effectSpecOf(this.termScope(), pe.boundNode, at) });
      }
      return { typeParams: result, effectParams };
    } catch (error) {
      this.typeParamScopes = this.typeParamScopes.slice(1);
      this.effectParamScopes = this.effectParamScopes.slice(1);
      this.resolutionScopes = this.resolutionScopes.slice(1);
      throw error;
    }
  }

  /** A closure written without type parameters, at a generic signature:
   * TypeScript gives it that signature's type parameters, which its
   * parameters' contextual types name (`contextualBinders`). They are the
   * closure's own, as if written, each unbounded, under the fresh names
   * the declaration graph gives them, which no written type spells. */
  enterContextualTypeParams(node: Node): TypeParamAst[] {
    const answered = this.contextualBinders.get(this.span(node).join(":"));
    if (!answered) return this.enterTypeParams(undefined);
    if (!answered.ok) return this.fail(node, answered.refused);
    const scope = this.enterTypeParams(undefined);
    const local = this.typeParamScopes[0];
    if (!local) throw new Error("internal: no type-parameter scope entered");
    for (const name of answered.value) {
      if (local.has(name)) this.fail(node, "duplicate type parameter");
      local.set(name, name);
      scope.push({ name, bound: null, resolution: null });
    }
    return scope;
  }

  leaveTypeParams(): Modifies<{ values: "any"; spines: "grow" }, void> {
    this.resolutionScopes = this.resolutionScopes.slice(1);
    this.effectParamScopes = this.effectParamScopes.slice(1);
    const left = this.typeParamScopes[0];
    this.typeParamScopes = this.typeParamScopes.slice(1);
    if (!left) throw new Error("internal: no type-parameter scope to leave");
  }

  headerTypes<T>(read: () => T): T {
    const outer = this.qualificationHeader;
    this.qualificationHeader = true;
    try { return read(); }
    finally { this.qualificationHeader = outer; }
  }

  enumMembers: typeof classes.enumMembers = classes.enumMembers;

  enumOpen: typeof classes.enumOpen = classes.enumOpen;

  enumObjectTerm: typeof classes.enumObjectTerm = classes.enumObjectTerm;

  enumTerm: typeof classes.enumTerm = classes.enumTerm;

  enumEntries: typeof classes.enumEntries = classes.enumEntries;

  enumStmt: typeof classes.enumStmt = classes.enumStmt;

  /** The enum member initializer being lowered, of an enum with a member
   * known only at run time (`enumStmt`): its enum, members and index. */
  enumInit: { name: string; members: EnumMember[]; index: number } | null = null;

  enumRead: typeof classes.enumRead = classes.enumRead;

  classStmt: typeof classes.classStmt = classes.classStmt;
  localClass: typeof classes.localClass = classes.localClass;

  classBody: typeof classes.classBody = classes.classBody;

  registerDeclaredType: typeof classes.registerDeclaredType = classes.registerDeclaredType;
  registerEquation: typeof classes.registerEquation = classes.registerEquation;

  /** A failure of the tool: reported as a tool failure, never as a gate
   * refusal, so no verdict on the source follows. The report carries what
   * was thrown as its cause, so it stays a tool failure where it is caught. */
  toolFailure(node: Node | null, failure: ToolFailure, cause: unknown): never {
    const start = node ? node.getStart(this.file) : 0;
    const at = this.file.getLineAndCharacterOfPosition(start);
    throw new Error(toolFailureText(failure, `(line ${at.line + 1}, col ${at.character + 1})`), { cause });
  }

  fail(node: Node | null, message: string): never {
    throw new Error(this.refusal(node, message));
  }

  /** The gate's refusal `message`, located at `node`. */
  refusal(node: Node | null, message: string): Modifies<{ values: "any"; spines: "grow" }, string> {
    const start = node ? node.getStart(this.file) : 0;
    const at = this.file.getLineAndCharacterOfPosition(start);
    return `gate: ${message} (line ${at.line + 1}, col ${at.character + 1})`;
  }

  span(node: Node): Modifies<{}, Span> {
    return [node.getStart(this.file), node.end];
  }

  memberKey: typeof classes.memberKey = classes.memberKey;

  staticPrivate: typeof classes.staticPrivate = classes.staticPrivate;

  selfConstruction: typeof classes.selfConstruction = classes.selfConstruction;

  readsClass: typeof classes.readsClass = classes.readsClass;

  staticInitOf: typeof classes.staticInitOf = classes.staticInitOf;

  ownClass: typeof classes.ownClass = classes.ownClass;

  /* ------------------------------------------------------ async, await -- */
  // `async` and `await` are trusted steps, written as calls of intrinsics
  // (`intrinsics.mts`): the call is at `pos`, the intrinsic read at `at`.

  intrinsic(name: string, pos: Span, at: Span, args: Expr[]): Modifies<{ values: "any"; spines: "grow" }, Expr> {
    return { k: "apply", pos, callee: { k: "id", pos: at, name }, args };
  }

  /** A spread argument's operand. Over a string, a `Set`, a `Map` or a host
   * collection iterator, which TypeScript's type of it decides, `...x` is
   * `...%Spread:K%(x)`: the fresh array of the elements its iterator yields
   * (`intrinsics.mts`), the call at the spread, the intrinsic read at `...`.
   * An array is spread as it is. A program's iterable is collected into a
   * fresh array before the statement (`collect`), where that runs its code in
   * its place (`hoistTarget`). */
  spreadOperand(arg: ts.SpreadElement): Expr {
    const intrinsic = this.iterations.get(this.span(arg.expression).join(":"));
    if (intrinsic?.startsWith("client")) {
      return this.collect(arg.expression, this.hoist?.spread !== arg);
    }
    const operand = this.expr(arg.expression);
    if (!intrinsic) return operand;
    const start = arg.getStart(this.file);
    return this.intrinsic(intrinsic, this.span(arg), [start, start + "...".length], [operand]);
  }

  /** The symbol a computed key names where it is a `unique symbol` constant
   * a literal or a class may write: `Symbol.iterator`, `Symbol.hasInstance`
   * (an ordinary key of these objects: `instanceof` alone reads it, off its
   * right operand), or one of the program's own. Another of
   * the standard library's well-known symbols is refused: each changes how
   * the host treats the object (`Object.prototype.toString`, conversions,
   * `for await`), which the model does not state, and `Symbol.toStringTag`
   * would let the object pass for a host `Set` or `Map`, whose iteration is
   * trusted to be the host's. */
  writtenSymbol(name: ts.ComputedPropertyName, at: Node): Modifies<{ values: "any"; spines: "grow" }, number | null> {
    const found = this.symbolNames.get(this.span(name.expression).join(":"));
    const symbol = found?.ok ? found.value : null;
    if (typeof symbol !== "number") return null;
    if (this.hostSymbols.has(symbol))
      this.fail(at, "a well-known symbol key other than `Symbol.iterator` and `Symbol.hasInstance` is outside the fragment: it changes how the host treats the object, which the model does not state, and `Symbol.toStringTag` would let it pass for a host collection whose iteration is trusted");
    return symbol;
  }

  /** `await e`: `%Await%(e)`, the intrinsic read at the keyword. Every span
   * an intrinsic call or read is given is a node or a token of the source. */
  awaitExpr(node: ts.AwaitExpression): Expr {
    const start = node.getStart(this.file);
    return this.intrinsic(awaitName, this.span(node), [start, start + "await".length],
      [this.expr(node.expression)]);
  }

  /** An async body completes with `return %AsyncComplete%()`: the call spans
   * the block, the intrinsic and the statement its closing brace. Nothing is
   * added to a body that returns on every path. */
  asyncCompletion(block: ts.Block, statements: Stmt[]): Modifies<{ values: "any"; spines: "grow" }, Stmt[]> {
    const returns = (xs: Stmt[]): boolean => {
      const last = xs.at(-1);
      return last?.k === "return" || last?.k === "throw" ||
        (last?.k === "if" && last.else_ !== null && returns(last.then) && returns(last.else_)) ||
        (last?.k === "try" && ((last.finalizer !== null && returns(last.finalizer)) ||
          (returns(last.body) && (last.handler === null || returns(last.handler.body)))));
    };
    if (returns(statements)) return statements;
    const brace: Span = [block.end - 1, block.end];
    return [...statements, { k: "return", pos: brace,
      e: this.intrinsic(asyncCompleteName, this.span(block), brace, []) }];
  }

  text(node: Node): Modifies<{ values: "any"; spines: "grow" }, string> {
    return this.file.text.slice(node.getStart(this.file), node.end);
  }

  /* ------------------------------------------------------------- types -- */

  /** The type declared in a block TypeScript binds a reference to, if any:
   * it shadows every other meaning of its spelling. */
  blockTypeAt(node: Node): Modifies<{ values: "any"; spines: "grow" }, Answered<BlockType> | undefined> {
    return this.blockTypes.get(this.span(node).join(":"));
  }
  /** Type syntax reads through the one source-term reader, at this record
   * of the gate's hooks. A name is a binder of an enclosing function or a
   * declaration root; every declaration root was resolved by TypeScript's
   * checker. */
  termScope(): TermScope {
    return {
      source: this.file,
      annotation: true,
      ...(this.exactOptional === undefined ? {} : { exactOptional: this.exactOptional }),
      awaited: (node: ts.TypeReferenceNode): boolean =>
        this.standardAwaited && ts.isIdentifier(node.typeName) &&
        node.typeName.text === "Awaited" && !this.hasTypeParam("Awaited") && !this.blockTypeAt(node),
      // `Modifies` or `Effects`, where the file names the verifier's and no type
      // parameter, block type or declaration of the file's shadows it.
      stated: (node: ts.TypeReferenceNode): boolean =>
        ts.isIdentifier(node.typeName) &&
        !this.hasTypeParam(node.typeName.text) && !this.blockTypeAt(node) && !this.declaredTypes.has(node.typeName.text) &&
        ((this.standardWithin && node.typeName.text === "Modifies") ||
          (this.standardEffects && node.typeName.text === "Effects")),
      reach: (root: string, path: readonly string[], at: Node, member: Node) => {
        if (!ts.isFunctionDeclaration(at))
          return this.fail(member, "declared reach is stated on a function declaration, whose unit checks it");
        const param = at.parameters.find(p => ts.isIdentifier(p.name) && p.name.text === root);
        if (!param || !param.type)
          return this.fail(member, `declared reach root \`${root}\` requires an annotated parameter of the declaration`);
        const paramTerm = this.settled(this.typeOf(param.type, param), param);
        const defs = this.recordDefinitions;
        const res = accOfTypeTerm(paramTerm, id => defs?.get(definitionKey(id)), path);
        if (!res.ok) return this.fail(member, res.reason);
        return res.entries;
      },
      // `Fresh`, likewise.
      fresh: (node: ts.TypeReferenceNode): boolean =>
        this.standardFresh && ts.isIdentifier(node.typeName) && node.typeName.text === "Fresh" &&
        !this.hasTypeParam("Fresh") && !this.blockTypeAt(node) && !this.declaredTypes.has("Fresh"),
      // `SafeInt`, likewise.
      safeInt: (node: ts.TypeReferenceNode): boolean =>
        this.standardSafeInt && ts.isIdentifier(node.typeName) && node.typeName.text === "SafeInt" &&
        !this.hasTypeParam("SafeInt") && !this.blockTypeAt(node) && !this.declaredTypes.has("SafeInt"),
      // `Dense`, likewise.
      dense: (node: ts.TypeReferenceNode): boolean =>
        this.standardDense && ts.isIdentifier(node.typeName) && node.typeName.text === "Dense" &&
        !this.hasTypeParam("Dense") && !this.blockTypeAt(node) && !this.declaredTypes.has("Dense"),
      // `AtMost`, `Join`, `Footprint`, likewise.
      atMost: (node: ts.TypeReferenceNode): boolean =>
        this.standardAtMost && ts.isIdentifier(node.typeName) && node.typeName.text === "AtMost" &&
        !this.hasTypeParam("AtMost") && !this.blockTypeAt(node) && !this.declaredTypes.has("AtMost"),
      join: (node: ts.TypeReferenceNode): boolean =>
        this.standardJoin && ts.isIdentifier(node.typeName) && node.typeName.text === "Join" &&
        !this.hasTypeParam("Join") && !this.blockTypeAt(node) && !this.declaredTypes.has("Join"),
      footprint: (node: ts.TypeReferenceNode): boolean =>
        this.standardFootprint && ts.isIdentifier(node.typeName) && node.typeName.text === "Footprint" &&
        !this.hasTypeParam("Footprint") && !this.blockTypeAt(node) && !this.declaredTypes.has("Footprint"),
      isEffectParam: (name: string): boolean => this.hasEffectParam(name),
      functionRequires: (fnNode: ts.FunctionTypeNode, clauses: readonly string[],
          forms: Extract<TypeTerm, { k: "function" }>[], paramNames: readonly string[],
          hasReceiver: boolean): Extract<TypeTerm, { k: "function" }>[] => {
        const [firstForm] = forms;
        if (!firstForm) return forms;
        const paramTypes: (TypeTerm | undefined)[] = hasReceiver
          ? [firstForm.receiver ?? undefined, ...firstForm.params] : [...firstForm.params];
        const namedParams: { name: string; type: TypeTerm | undefined }[] = [];
        for (let i = 0; i < paramNames.length; i++) {
          const pname = paramNames[i];
          if (pname !== undefined) namedParams.push({ name: pname, type: paramTypes[i] });
        }
        const pre = elaboratePreconditionWithRecords(this.namedRecords(), clauses, namedParams, hasReceiver);
        if (typeof pre === "string") this.fail(fnNode, pre);
        const out: Extract<TypeTerm, { k: "function" }>[] = [];
        for (const f of forms) out.push({ ...f, effect: withConditions(f.effect, pre, []) });
        return out;
      },
      associatedAlias: (node: ts.TypeReferenceNode): TypeAliasDeclaration | null =>
        ts.isIdentifier(node.typeName) && !this.hasTypeParam(node.typeName.text) && !this.blockTypeAt(node)
          ? this.resolutionAliases.get(node.typeName.text) ?? null : null,
      associated: (input: TypeTerm, span: Span, node: ts.TypeReferenceNode): TypeTerm => {
        let owner: TypeParamAst | undefined;
        let ownerScope: TypeParamAst[] | undefined;
        if (input.k === "binder") {
          for (const ps of this.resolutionScopes) {
            for (const p of ps) {
              if (p.name === input.name) {
                owner = p;
                ownerScope = ps;
                break;
              }
            }
            if (owner) break;
          }
        }
        if (!owner) return this.fail(node, "Awaited requires the input of a resolution-qualified parameter");
        let res = owner.resolution;
        if (!res) {
          if (!this.qualificationHeader) return this.fail(node,
            "Awaited cannot add a qualification to an ordinary function body");
          if (ownerScope?.length !== 1) return this.fail(node,
            "a resolution-qualified signature has exactly one source parameter");
          res = resolutionSlots(owner.name, "resolvable");
          owner.resolution = res;
        }
        if (res.result === null)
          return this.fail(node, "Awaited requires a resolvable parameter: an awaitable one owns no result");
        return { k: "binder", name: res.result, span };
      },
      fail: (node: Node | null, message: string): never => this.fail(node, message),
      enumerated: (node: TypeNode, span: Span): TypeTerm | null => {
        // `E.A`, a member's literal type, and `typeof E`, the enum's object.
        if (ts.isTypeQueryNode(node) && ts.isIdentifier(node.exprName) && this.enums.has(node.exprName.text) &&
            !node.typeArguments?.length)
          return this.enumObjectTerm(node.exprName.text, span);
        if (ts.isTypeReferenceNode(node) && ts.isQualifiedName(node.typeName) &&
            ts.isIdentifier(node.typeName.left) && this.enums.has(node.typeName.left.text)) {
          const member = node.typeName.right.text;
          const found = this.enumMembers(node.typeName.left.text).find((m) => m.name === member);
          if (found) return found.value === null ? { k: "atom", name: "number", span } : literalTerm(found.value, span);
        }
        // An imported enum's, at its members as the declaration graph read
        // them, with the reverse keys it decided (`emitted-enum`); the enum
        // named directly or as a namespace member.
        const enumName = (name: Node): string | undefined =>
          ts.isIdentifier(name) ? (this.hasTypeParam(name.text) ? undefined : name.text) : this.namespaceMember(name);
        if (ts.isTypeQueryNode(node) && !node.typeArguments?.length) {
          const named = enumName(node.exprName);
          const imported = named === undefined ? undefined : this.importedEnums.get(named);
          if (imported) return enumMembersTerm(imported.members, span, imported.reverse);
        }
        if (ts.isTypeReferenceNode(node) && ts.isQualifiedName(node.typeName)) {
          const named = enumName(node.typeName.left);
          const imported = named === undefined ? undefined : this.importedEnums.get(named)?.members;
          const member = node.typeName.right.text;
          const found = imported?.find((m) => m.name === member);
          if (imported && !found) return this.fail(node, `${named ?? ""} has no member ${member}`);
          if (found) return found.value === undefined ? { k: "atom", name: "number", span } : literalTerm(found.value, span);
        }
        return null;
      },
      symbol: (name: Identifier | ts.PropertyAccessExpression): number => {
        const result = this.symbolNames.get(this.span(name).join(":"));
        if (result === undefined) return this.fail(name, "a computed key names a symbol constant");
        if (!result.ok) return this.fail(name, result.refused);
        const value = result.value;
        if (typeof value === "number") return value;
        return this.fail(name, "a computed key naming a literal is no symbol");
      },
      literalKey: (name: Identifier | ts.PropertyAccessExpression): string | null => {
        const result = this.symbolNames.get(this.span(name).join(":"));
        return result?.ok && typeof result.value !== "number" ? result.value.literal : null;
      },
      keys: (node: TypeNode): TypeTerm | null => this.keyType(node),
      modifiers: (node: ts.MappedTypeNode): readonly MappedMember[] | null =>
        this.mappedMembers.get(this.span(node).join(":")) ?? null,
      // A named type's record shape, at the complete declaration document.
      record: (reference: Extract<TypeTerm, { k: "reference" }>, fail: (message: string) => never): TypeTerm | null => {
        const records = this.namedRecords();
        return records && recordShape(reference, records, fail);
      },
      // What a reference denotes, at the complete declaration document.
      alias: (reference: Extract<TypeTerm, { k: "reference" }>, fail: (message: string) => never): TypeTerm | "record" | null => {
        const records = this.namedRecords();
        return records && aliasMeaning(reference, records, fail);
      },
      // The alias the reference names, as TypeScript resolved it, at every
      // one of its parameters.
      equation: (reference: Extract<TypeTerm, { k: "reference" }>): TypeTerm | null => {
        const alias = this.aliasEquations.get(classes.identityKey(reference.reference.target));
        if (!alias || reference.args.length !== alias.total) return null;
        return substitute(alias.expression, reference.args);
      },
      computed: (node: TypeNode, span: Span, _read: (node: TypeNode) => TypeTerm): TypeTerm => {
        const result = this.computedTypes.get(`${span[0]}:${span[1]}`);
        if (!result) return this.fail(node, `type outside the fragment (${ts.SyntaxKind[node.kind]})`);
        if (!result.ok) return this.fail(node, result.refused);
        return this.settled(result.value, node);
      },
      named: (node: ts.TypeReferenceNode, span: Span, read: (node: TypeNode) => TypeTerm): TypeTerm => {
        // `Intl.T` of a type the overlay of library types states.
        const qualified = ts.isQualifiedName(node.typeName) && this.namespaceMember(node.typeName) === undefined
          ? this.libraryTypes.get(qualifiedSpelling(node.typeName.right)) : undefined;
        if (qualified !== undefined)
          return libraryTerm(qualified, libraryArguments(qualified, node.typeArguments ?? [], read,
            (part: TypeNode): TypeTerm | null => this.keyType(part)), span,
            (message: string): never => this.fail(node, message), this.termScope().record, this.termScope().alias);
        const name = ts.isIdentifier(node.typeName) ? node.typeName.text
          : this.namespaceMember(node.typeName);
        const answered = this.blockTypeAt(node);
        if (answered && !answered.ok) return this.fail(node, answered.refused);
        const block = answered?.value;
        // An application of an alias TypeScript computes from its parameters
        // is a computed type, evaluated where it is written: the graph
        // answers a reference only where TypeScript binds it to one.
        const computed = this.computedTypes.get(`${span[0]}:${span[1]}`);
        if (computed) {
          if (!computed.ok) return this.fail(node, computed.refused);
          return this.settled(computed.value, node);
        }
        if (name === undefined) return this.fail(node, "type reference outside the fragment");
        // A type declared in a block, at the binders it closes over, which
        // TypeScript resolves to themselves here (`blockTypes`).
        if (block) {
          if (block.computed) return this.fail(node, "computed block type evaluation missing");
          const closed: TypeTerm[] = [];
          for (const spelling of block.captured) {
            if (!this.hasTypeParam(spelling))
              this.fail(node, `the type ${name} declared in a block closes over ${spelling}, which is not in scope here`);
            closed.push({ k: "binder", name: this.typeParamName(spelling), span });
          }
          return this.declaredReference(node, name, span, block, closed, read);
        }
        if (this.enums.has(name) && !this.hasTypeParam(name)) {
          if (node.typeArguments?.length) this.fail(node, "an enum type takes no type arguments");
          return this.enumTerm(name, span);
        }
        // An imported enum's type in the file's annotations: the union of
        // its members' types (`ambient-enum`).
        const imported = this.importedEnums.get(name)?.members;
        if (imported && !this.hasTypeParam(name)) {
          if (node.typeArguments?.length) this.fail(node, "an enum type takes no type arguments");
          const parts: TypeTerm[] = [];
          for (const m of imported)
            parts.push(m.value === undefined ? { k: "atom", name: "number", span } : literalTerm(m.value, span));
          return parts.length ? { k: "union", parts, span } : { k: "atom", name: "never", span };
        }
        const library = this.libraryTypes.get(name);
        if (library !== undefined && !this.hasTypeParam(name))
          return libraryTerm(library, libraryArguments(library, node.typeArguments ?? [], read,
            (part: TypeNode): TypeTerm | null => this.keyType(part)), span,
            (message: string): never => this.fail(node, message), this.termScope().record, this.termScope().alias);
        const declared = this.declaredTypes.get(name);
        if (declared !== undefined && !this.hasTypeParam(name))
          return this.declaredReference(node, name, span, declared, [], read);
        if (node.typeArguments?.length) this.fail(node, "unknown type alias");
        if (!this.hasTypeParam(name)) this.fail(node, "unknown type parameter");
        return { k: "binder", name: this.typeParamName(name), span };
      },
    };
  }

  /** A reference to a declaration of the graph: its captured arguments
   * (`closed`, a type declared in a block's), the written ones, and the
   * omitted ones completed at them. */
  declaredReference(node: ts.TypeReferenceNode, name: string, span: Span,
      declared: { required: number; total: number; declaration: DeclarationIdentity }, closed: TypeTerm[],
      read: (part: TypeNode) => TypeTerm): TypeTerm {
    const args = node.typeArguments ?? [];
    if (args.length < declared.required || args.length > declared.total) {
      const count = declared.required === declared.total
        ? `${declared.total}`
        : `${declared.required} to ${declared.total}`;
      this.fail(node, `type '${name}' needs ${count} type argument(s)`);
    }
    const omitted: Answered<TypeTerm[]> | undefined = args.length < declared.total
      ? this.completions.get(`${span[0]}:${span[1]}`) : { ok: true, value: [] };
    if (!omitted) return this.fail(node, `type '${name}' has no completion of its omitted arguments`);
    if (!omitted.ok) return this.fail(node, omitted.refused);
    const settledOmitted: TypeTerm[] = [];
    for (const t of omitted.value) settledOmitted.push(this.settled(t, node));
    return { k: "reference", reference: { name, span,
      arguments: args.map(arg => this.span(arg)), target: declared.declaration },
      args: [...closed, ...withoutMeaning(args, this.meaninglessArguments.get(span.join(":")) ?? [],
        (part: TypeNode, _index: number): TypeTerm => read(part),
        (arg: TypeNode, message: string): never => this.fail(arg, message), false,
        (name: string): boolean => this.hasEffectParam(name)),
        ...settledOmitted], span };
  }

  /** A call's or a construction's explicit value type arguments, omitting any
   * bounded effect parameter positions (`effectArgPositions`). */
  typeArgumentsOf(node: ts.CallExpression | ts.NewExpression, at: Node | null = null): TypeTerm[] | undefined {
    const written = node.typeArguments;
    if (!written) return undefined;
    const key = this.span(node).join(":");
    const effectPos = this.effectArgPositions.get(key);
    const meaningless = this.meaninglessArguments.get(key) ?? [];
    if (!effectPos || effectPos.length === 0) {
      return withoutMeaning(written, meaningless,
        (argument: TypeNode, _index: number): TypeTerm =>
          this.typeOf(argument, at ?? argument),
        (argument: TypeNode, message: string): never => this.fail(argument, message), true,
        (name: string): boolean => this.hasEffectParam(name));
    }
    const valueWritten: TypeNode[] = [];
    const valueKinds: ParameterKind[] = [];
    for (let i = 0; i < written.length; i++) {
      if (effectPos.includes(i)) continue;
      const arg = written[i];
      if (!arg) continue;
      valueWritten.push(arg);
      valueKinds.push(meaningless[i] ?? "meaning");
    }
    if (valueWritten.length === 0) return undefined;
    return withoutMeaning(valueWritten, valueKinds,
      (argument: TypeNode, _index: number): TypeTerm =>
        this.typeOf(argument, at ?? argument),
      (argument: TypeNode, message: string): never => this.fail(argument, message), true,
      (name: string): boolean => this.hasEffectParam(name));
  }

  /** A call's explicit bounded effect arguments, parsed purely syntactically
   * into `closed`, `var`, or `join` without alias or escape inference. */
  effectArgsOf(node: ts.CallExpression): EffectArgAst[] | undefined {
    const written = node.typeArguments;
    if (!written) return undefined;
    const effectPos = this.effectArgPositions.get(this.span(node).join(":"));
    if (!effectPos || effectPos.length === 0) return undefined;
    const scope = this.termScope();
    const out: EffectArgAst[] = [];
    for (const pos of effectPos) {
      const arg = written[pos];
      if (!arg) continue;
      out.push(parseEffectArg(scope, arg));
    }
    return out.length ? out : undefined;
  }

  /** The complete declaration document's definitions, as a named type's
   * record shape is read from them (`NamedRecords`); null before it is
   * complete. */
  namedRecords(): Modifies<{ values: "any"; spines: "grow" }, NamedRecords | null> {
    const definitions = this.recordDefinitions;
    if (!definitions) return null;
    return {
      definition: (id: DeclarationIdentity, _fail: (message: string) => never):
          Modifies<{ values: "any"; spines: "grow" }, TypeDefinition | undefined> =>
        definitions.get(definitionKey(id)),
      record: (id: DeclarationIdentity): Modifies<{}, boolean> =>
        this.recordKeys.has(definitionKey(id)),
    };
  }

  /** A term the declaration graph read while it was collected, with each
   * mapped type it deferred at a named type expanded at the complete
   * document (`settleTerm`); a refusal located at `node`. */
  settled(term: TypeTerm, node: Node): TypeTerm {
    const records = this.namedRecords();
    if (!records) return term;
    return settleTerm(term, records, "the source", (_where, error) => {
      passToolFailure(error);
      return this.fail(node, messageOf(error));
    });
  }

  keyType(node: Node): TypeTerm | null {
    const answer = this.keyTypes.get(this.span(node).join(":"));
    if (!answer) return null;
    if (!answer.ok) return this.fail(node, answer.refused);
    return answer.value ? this.settled(answer.value, node) : null;
  }

  typeOf(node: TypeNode | undefined, at: Node | null = null): TypeTerm {
    return typeTerm(this.termScope(), node, at);
  }

  /** A definition's written result: its statement of the definition's
   * effect, `Modifies<P, T>`, and the result annotation it states it of
   * (`statedResult`); no statement where it writes none. */
  statedResult(node: TypeNode | undefined, at: Node): { stated: StatedFrame | null; result: TypeNode | undefined } {
    return statedResult(this.termScope(), node, at);
  }

  /** `x?: T` is `T | undefined` where the parameter is read: `undefined` is the
   * value bound when a call omits that position. The fragment carries the
   * union, so nothing downstream needs a second representation of optionality.
   * A call may omit a trailing position exactly when its contract admits
   * `undefined`; declared arity is not observable in this fragment. */
  optionalTypeOf(node: TypeNode | undefined, at: Node): TypeTerm {
    return optionalTerm(this.typeOf(node, at), this.span(at));
  }

  /** A closure parameter's contract: its annotation, or, without one, the
   * type TypeScript gives it from its context (an optional one's includes
   * `undefined` already). That type is a proposal like any claim: the body
   * is checked at it, and the closure's signature wherever the closure
   * goes, the call offering it included. Its declarations belong to the shared
   * declaration graph, and its type parameters are in scope. */
  closureParamType(p: ts.ParameterDeclaration): TypeTerm {
    if (p.type || p.dotDotDotToken) return p.questionToken ? this.optionalTypeOf(p.type, p) : this.typeOf(p.type, p);
    const answered = this.contextualParams.get(this.span(p.name).join(":"));
    if (!answered) return this.typeOf(undefined, p);
    if (!answered.ok) return this.fail(p, answered.refused);
    const found = this.settled(answered.value, p);
    let missing: string | null = null;
    visitType(found, (t: TypeTerm, bound: Set<string>): Modifies<{ values: "any"; spines: "grow" }, void> => {
      if (missing !== null) return;
      if (t.k === "reference") {
        const target = t.reference.target;
        if (!this.typeIdentities.has(definitionKey(target)))
          missing = `contextual type declaration missing: ${t.reference.name}`;
      }
      if (t.k === "binder" && !bound.has(t.name) && !this.hasTypeParam(t.name))
        missing = `TypeScript types this unannotated closure parameter from its context at the type parameter ${t.name}, not one in scope here`;
    });
    if (missing !== null) this.fail(p, missing);
    return found;
  }

  /** A rest parameter's contract: its tuple of required positions or its
   * array, the collected array viewed at it. A declared alias is read
   * through its equation, as TypeScript reads one: the parameter's type is
   * that equation. */
  restType(p: ParameterDeclaration): TypeTerm {
    const type = restTerm(this.termScope(), this.typeOf(p.type, p));
    if (!restPositions(type)) this.fail(p, restRefusal(type));
    return type;
  }

  /** A module function's rest parameter: as any rest's (`restType`), or
   * typed by one of the function's own type parameters, `...args: T`. That
   * parameter is then an argument pack: each call instantiates it at the
   * list of actuals it collects, within its bound, an array or a tuple of
   * required positions written as one. The body sees the fresh array at
   * that bound, the elements every instance's list has; the parameter types
   * nothing else, since the collected array is no value of it. */
  moduleRestType(p: ParameterDeclaration, node: FunctionDeclaration | ArrowFunction | FunctionExpression): TypeTerm {
    const name = p.type && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName) &&
      !p.type.typeArguments ? p.type.typeName.text : null;
    const own = node.typeParameters?.find(tp => tp.name.text === name);
    if (!p.type || !own) return this.restType(p);
    const written = this.typeOf(p.type, p);
    if (written.k !== "binder") return this.restType(p);
    if (typeParameterMentioned(node, own, p.type)) this.fail(p, REST_PACK_VALUE);
    const bound = own.constraint ? this.typeOf(own.constraint) : null;
    if (!bound || !restPositions(bound)) this.fail(p, REST_PACK_BOUND);
    return { k: "pack", of: written, span: this.span(p) };
  }

  /* ------------------------------------------------------- expressions -- */

  expr: typeof expressions.expr = expressions.expr;

  objectFields: typeof expressions.objectFields = expressions.objectFields;

  optionalChain: typeof expressions.optionalChain = expressions.optionalChain;

  chainLink: typeof expressions.chainLink = expressions.chainLink;
  optionalMethodCall: typeof expressions.optionalMethodCall = expressions.optionalMethodCall;
  wrappedMethodCall: typeof expressions.wrappedMethodCall = expressions.wrappedMethodCall;

  refuseReceiverForm: typeof expressions.refuseReceiverForm = expressions.refuseReceiverForm;

  knownLocal: typeof expressions.knownLocal = expressions.knownLocal;

  /** Each scope's bindings by name (`resolve`), built on the first call. */
  bindings: Map<Node, Map<string, Node>> | null = null;
  resolve: typeof expressions.resolve = expressions.resolve;

  confined: typeof expressions.confined = expressions.confined;

  localArrow: typeof expressions.localArrow = expressions.localArrow;

  memberOf: typeof expressions.memberOf = expressions.memberOf;

  moduleFunction: typeof expressions.moduleFunction = expressions.moduleFunction;

  memberMayBeWritten: typeof expressions.memberMayBeWritten = expressions.memberMayBeWritten;

  localValues: typeof expressions.localValues = expressions.localValues;

  letWrites: typeof expressions.letWrites = expressions.letWrites;

  update: typeof expressions.update = expressions.update;

  template: typeof expressions.template = expressions.template;
  rawTemplate: typeof expressions.rawTemplate = expressions.rawTemplate;

  hasInstanceClass: typeof expressions.hasInstanceClass = expressions.hasInstanceClass;

  hasInstanceAlong: typeof expressions.hasInstanceAlong = expressions.hasInstanceAlong;

  staticHasInstance: typeof expressions.staticHasInstance = expressions.staticHasInstance;

  binary: typeof expressions.binary = expressions.binary;

  /* ----------------------------------------------------------- closures -- */
  // A closure body is an expression in the calculus. A block-bodied one is
  // lowered here, once, so the verifier never has to guess how statements
  // inside a closure become one: the parser owns that translation because it
  // owns what the source means.

  lambda: typeof expressions.lambda = expressions.lambda;

  /* -------------------------------------------------------- statements -- */

  /* `const pattern = init;`. One declarator; object and array patterns,
     nested, with identifier keys, defaults, holes and an array rest: what the
     lowering states. */
  patternStmt: typeof statements.patternStmt = statements.patternStmt;
  patternInit: typeof statements.patternInit = statements.patternInit;

  protocolPattern: typeof statements.protocolPattern = statements.protocolPattern;

  collectStep: typeof statements.collectStep = statements.collectStep;

  closeStatements: typeof statements.closeStatements = statements.closeStatements;

  collect: typeof statements.collect = statements.collect;

  hoistTarget: typeof statements.hoistTarget = statements.hoistTarget;
  readScope: typeof statements.readScope = statements.readScope;

  unassigned: typeof statements.unassigned = statements.unassigned;

  /* Each default of a declaration's patterns, in binding order, reads none
     of the declaration's own names not yet initialized: JavaScript throws
     there (the temporal dead zone), where the lowering would read whatever
     outer binding has the name. */
  initializedBefore: typeof statements.initializedBefore = statements.initializedBefore;

  /* Whether evaluating `e` runs no code but its own and writes nothing but a
     local: a literal, a name, a field read (the heap has data properties
     only), a read at a literal key, `!`, `typeof`, `void`, a sign of a
     literal, `===`, `!==`, `&&`, `||`, `??`, a comma, a conditional, an
     assignment of a local, an array or object literal of such parts, a
     closure's creation. Anything else may call, convert an object or write a
     field. */
  inert: typeof statements.inert = statements.inert;

  /* The defaults a binding pattern runs, at any depth. */
  patternDefaults: typeof statements.patternDefaults = statements.patternDefaults;

  /* JavaScript steps an array pattern's source through the array's iterator,
     which stays finished once a step found the end; the lowering reads each
     position when its step runs (`positionRead`, a rest's collection), which
     is that step while nothing has grown the array since a step found the
     end. Code that may change an array, run after one step and before a later
     one, could do so: `[, box[(xs.push(1, 2), "slot")] = 9] = xs` with `xs`
     empty writes 9 where a read of position 1 finds 2. Over a fresh array
     literal no other reference reaches the array; over any other source such
     code is refused. Each element is its target's reference, evaluated before
     its step (`before`, a field target's receiver and key), and what runs
     after its step (`after`: its default, a nested pattern's defaults, and a
     write at a field target's index or `length`, which may be the array's).
     A write at another named field changes no array's elements or length. */
  steppedPattern: typeof statements.steppedPattern = statements.steppedPattern;

  /* An array assignment's elements, as `steppedPattern` reads them. */
  assignedSteps: typeof statements.assignedSteps = statements.assignedSteps;

  /* What a binding name or pattern binds. An object pattern reads identifier
     keys; its rest binds a fresh object holding the source's other own
     enumerable properties. An array pattern's hole is a position no element
     names; `fresh` says its source is an array literal (`steppedPattern`). */
  pattern: typeof statements.pattern = statements.pattern;

  /* A branch or loop body. TypeScript allows a single statement where a block
     could be written, and the two mean the same thing here: a lexical
     declaration cannot be an unbraced body, so no binding's scope depends on
     the braces. */
  block: typeof statements.block = statements.block;

  statements: typeof statements.statements = statements.statements;

  hoisting: typeof statements.hoisting = statements.hoisting;

  markEarly: typeof statements.markEarly = statements.markEarly;
  functionDeclarations: typeof statements.functionDeclarations = statements.functionDeclarations;

  letPattern: typeof statements.letPattern = statements.letPattern;
  letPatternOf: typeof statements.letPatternOf = statements.letPatternOf;
  parameterBinding: typeof statements.parameterBinding = statements.parameterBinding;
  declarator: typeof statements.declarator = statements.declarator;
  mutableList: typeof statements.mutableList = statements.mutableList;
  lexicalList: typeof statements.lexicalList = statements.lexicalList;
  declarationsOf: typeof statements.declarationsOf = statements.declarationsOf;

  token: typeof statements.token = statements.token;

  loopBody: typeof statements.loopBody = statements.loopBody;
  objectAssignment: typeof statements.objectAssignment = statements.objectAssignment;
  forStmt: typeof statements.forStmt = statements.forStmt;
  perIterationFor: typeof statements.perIterationFor = statements.perIterationFor;

  forInStmt: typeof statements.forInStmt = statements.forInStmt;

  protocolForOf: typeof statements.protocolForOf = statements.protocolForOf;
  forOfPattern: typeof statements.forOfPattern = statements.forOfPattern;

  sites: typeof statements.sites = statements.sites;

  protocolStart: typeof statements.protocolStart = statements.protocolStart;

  protocolStep: typeof statements.protocolStep = statements.protocolStep;

  switchStmt: typeof statements.switchStmt = statements.switchStmt;

  tryStmt: typeof statements.tryStmt = statements.tryStmt;

  stmt: typeof statements.stmt = statements.stmt;

  declarations: typeof statements.declarations = statements.declarations;

  neverAssigned: typeof statements.neverAssigned = statements.neverAssigned;

  controlStmt: typeof statements.controlStmt = statements.controlStmt;

  /* --------------------------------------------------------- functions -- */

  functionDecl: typeof statements.functionDecl = statements.functionDecl;
  functionConstDecl: typeof statements.functionConstDecl = statements.functionConstDecl;
  overloadedDecl: typeof statements.overloadedDecl = statements.overloadedDecl;

  guardOf: typeof guards.guardOf = guards.guardOf;
}

/** A program module a lowered file imports a function from: its file, and
 * its identity in the declaration documents (`DeclarationIdentity.module`). */
export type ImportedModule = { absolute: string; location: string };

/** An imported module to lower: its file, its identity in the importer's
 * documents, the project the run reads, and the run's tag selection of each
 * host family (HOST-FAMILIES.md, "Residuals"), where the checked file made
 * one. */
export type ModuleRequest = { absolute: string; location: string; tsconfigPath: string | undefined;
  selection: ReadonlyMap<string, readonly TagValue[]> | undefined };
/** An imported module lowered, as `M`, with the program modules it imports
 * functions from; or the gate's refusal of it. */
export type LoweredModule<M> = { module: M; imported: ImportedModule[]; refused?: never } | { refused: string };
/** The name of a module stage's read of the run's selection of the host
 * family `marker`. */
export const selectionRead = (marker: string): string => `selection/${marker}`;
/** The family a read `selectionRead` names, or null for another name. */
export const selectionMarker = (name: string): string | null =>
  name.startsWith("selection/") ? name.slice("selection/".length) : null;
/** A module's entry as text, with the refusal of its first string that is
 * not well-formed Unicode, if it has one. */
export type ModuleText = { text: string; illFormed: string | null };

/**
 * The fragment of `file`, with every program module it imports a function
 * from, directly or through another such module, lowered as a run of that
 * module alone lowers it, under the same project (`modules`). A module whose
 * top-level code the gate refuses has that code left out (`lowerModule`); a
 * module refused elsewhere is left out: its imports stay at their declared
 * types. After a tool failure the parser's compiler
 * is released: its channel's next reply may be unreadable, and the next
 * parse opens another.
 */
export function parseFile(file: string, carriesContext: boolean = false,
  tsconfigPath?: string, resolutionFile: string = file,
  seen?: (diagnostic: SeenDiagnostic) => void): Ast {
  return failingAsTool(file, () => {
    const { ast, modules } = parseModules(file, carriesContext, tsconfigPath, resolutionFile, seen, lowerModule);
    const whole = { ...ast, modules };
    // A source string the wire cannot carry as itself (SOURCE-FRAGMENT.md).
    const text = JSON.stringify(whole);
    if (typeof text !== "string") throw Error("tool failure: JSON.stringify produced no text");
    requireWellFormedText(text, "gate");
    return whole;
  });
}

/** The fragment of `file` as `parseFile` gives it, as its JSON text, each
 * imported module lowered by `lower` (the parse stage's: `module`, an
 * observed stage of its own) and spliced into the document as its text, in
 * the order the run reaches it: the bytes `JSON.stringify` writes of the
 * same value. The first string that is not well-formed Unicode is refused
 * in document order, as `parseFile` refuses it. */
export function parseFragment(file: string, tsconfigPath: string | undefined, resolutionFile: string,
  seen: (diagnostic: SeenDiagnostic) => void, lower: (request: ModuleRequest) => LoweredModule<ModuleText>,
  omitted: ReadonlySet<string> = new Set<string>(), selection?: ReadonlyMap<string, readonly TagValue[]>): string {
  return failingAsTool(file, () => {
    const { ast, modules } = parseModules(file, false, tsconfigPath, resolutionFile, seen, lower, omitted, selection);
    const text = JSON.stringify(ast);
    if (typeof text !== "string") throw Error("tool failure: JSON.stringify produced no text");
    requireWellFormedText(text, "gate");
    for (const m of modules) if (m.illFormed !== null) throw Error(m.illFormed);
    const empty = `,"modules":[]}`;
    if (!text.endsWith(empty)) throw Error("tool failure: the fragment does not end with its modules");
    return `${text.slice(0, -empty.length)},"modules":[${modules.map((m) => m.text).join(",")}]}`;
  });
}

/** `run`, a parse of `file`; after a tool failure the parser's compiler
 * released, and a failure no read located reported as one, in the file. */
function failingAsTool<T>(file: string, run: () => T): T {
  try {
    return run();
  } catch (error) {
    const failure = toolFailureOf(error);
    if (!failure) throw error;
    release({ error });
    if (messageOf(error).startsWith("tool failure:")) throw error;
    throw new Error(toolFailureText(failure, `(in ${file})`), { cause: error });
  }
}

/** What an imported module's lowering leaves out: its whole top-level code
 * (`init`), or individual refused top-level statements (`initSteps`, keyed by
 * statement start offset), and each function the gate refused. */
type ModuleLeftOut = {
  init: string | null;
  initSteps: ReadonlyMap<number, string>;
  functions: ReadonlyMap<string, string>;
};
const noneLeftOut: ModuleLeftOut = { init: null, initSteps: new Map(), functions: new Map() };

/** Whether `e` is strictly pure literal data (running no code and reading no
 * external or mutable bindings): primitives, unary numeric literals,
 * parentheses/`satisfies`/`as const`, arrays without spreads or holes, plain
 * object literals with static keys, or reads of earlier kept pure constants. */
function pureLiteralData(e: Expression, keptNames: ReadonlySet<string>): boolean {
  let x: Expression = e;
  while (ts.isParenthesizedExpression(x) || ts.isSatisfiesExpression(x)) x = x.expression;
  if (ts.isAsExpression(x)) {
    return ts.isTypeReferenceNode(x.type) && ts.isIdentifier(x.type.typeName) && x.type.typeName.text === "const" &&
      pureLiteralData(x.expression, keptNames);
  }
  if (ts.isStringLiteral(x) || ts.isNoSubstitutionTemplateLiteral(x) || ts.isNumericLiteral(x) ||
      ts.isBigIntLiteral(x) || x.kind === ts.SyntaxKind.TrueKeyword ||
      x.kind === ts.SyntaxKind.FalseKeyword || x.kind === ts.SyntaxKind.NullKeyword)
    return true;
  if (ts.isPrefixUnaryExpression(x) &&
      (x.operator === ts.SyntaxKind.MinusToken || x.operator === ts.SyntaxKind.PlusToken))
    return ts.isNumericLiteral(x.operand) || ts.isBigIntLiteral(x.operand);
  if (ts.isIdentifier(x)) return keptNames.has(x.text);
  if (ts.isArrayLiteralExpression(x))
    return x.elements.every((el) => !ts.isSpreadElement(el) && !ts.isOmittedExpression(el) && pureLiteralData(el, keptNames));
  if (ts.isObjectLiteralExpression(x)) {
    return x.properties.every((prop) => ts.isPropertyAssignment(prop) &&
      (ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name) || ts.isNumericLiteral(prop.name)) &&
      pureLiteralData(prop.initializer, keptNames));
  }
  return false;
}

/** Whether `node` references a lexical `this` outside any nested function or
 * method that binds its own `this`. */
function readsOuterThis(node: Node): boolean {
  if (ts.isTypeNode(node)) return false;
  if (node.kind === ts.SyntaxKind.ThisKeyword) return true;
  if (
    ts.isFunctionExpression(node) ||
    ts.isFunctionDeclaration(node) ||
    ts.isMethodDeclaration(node) ||
    ts.isGetAccessorDeclaration(node) ||
    ts.isSetAccessorDeclaration(node) ||
    ts.isConstructorDeclaration(node)
  )
    return false;
  return !!node.forEachChild((c) => readsOuterThis(c) || undefined);
}

/** A top-level `const` declarator initialized by an arrow function or function
 * expression with written parameter and result annotations (matching
 * `declaration-graph.mts`), eligible to be lowered and certified as a module
 * function in `lowerModule`: evaluating it runs no code, its binding is
 * immutable, and an arrow function does not read module-level `this`. */
type CertifiableConstFunction = {
  decl: ts.VariableDeclaration;
  name: Identifier;
  fn: ArrowFunction | FunctionExpression;
};

function certifiableConstFunctionStmt(s: Statement): CertifiableConstFunction[] | null {
  if (!ts.isVariableStatement(s)) return null;
  if (s.modifiers?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)) return null;
  if (!(s.declarationList.flags & ts.NodeFlags.Const)) return null;
  const out: CertifiableConstFunction[] = [];
  for (const d of s.declarationList.declarations) {
    if (!ts.isIdentifier(d.name) || d.type || !d.initializer) return null;
    const init = skipParentheses(d.initializer);
    if (!ts.isArrowFunction(init) && !ts.isFunctionExpression(init)) return null;
    if (init.asteriskToken || !init.type) return null;
    if (!init.parameters.every((p) => !!p.type || literalDefaultName(p) !== null)) return null;
    if (ts.isArrowFunction(init)) {
      if (init.parameters.some((p) => !!p.initializer && readsOuterThis(p.initializer)) || readsOuterThis(init.body))
        return null;
    } else if (init.name && init.name.text !== d.name.text) {
      return null;
    }
    out.push({ decl: d, name: d.name, fn: init });
  }
  return out.length > 0 ? out : null;
}

/** The top-level statement of `absolute` a gate refusal is located in: a
 * function declaration (or certifiable `const` function binding), by its name;
 * another statement of the module's top-level code; or another place (a
 * declaration, an import, no place). */
function refusedPlace(absolute: string, tsconfigPath: string | undefined, refusal: string):
    { kind: "function"; name: string } | { kind: "init"; start: number } | { kind: "other" } {
  const at = /\(line (\d+), col (\d+)\)$/.exec(refusal);
  if (!at) return { kind: "other" };
  const line = Number(at[1]) - 1, col = Number(at[2]) - 1;
  const { file } = openFile(absolute, readText(absolute), tsconfigPath);
  const before = (p: { readonly line: number; readonly character: number }): boolean =>
    p.line < line || (p.line === line && p.character <= col);
  let s: Statement | undefined;
  for (const st of file.statements) {
    if (before(file.getLineAndCharacterOfPosition(st.getStart(file))) &&
        !before(file.getLineAndCharacterOfPosition(st.end))) {
      s = st;
      break;
    }
  }
  if (!s || isImport(s) || isTypeAlias(s) || ts.isInterfaceDeclaration(s) || ts.isExportDeclaration(s) ||
      ts.isModuleDeclaration(s)) return { kind: "other" };
  if (ts.isFunctionDeclaration(s)) return s.name && s.body ? { kind: "function", name: s.name.text } : { kind: "other" };
  const constFns = certifiableConstFunctionStmt(s);
  if (constFns) {
    let hit: CertifiableConstFunction | undefined;
    for (const c of constFns) {
      if (before(file.getLineAndCharacterOfPosition(c.decl.getStart(file))) &&
          !before(file.getLineAndCharacterOfPosition(c.decl.end))) {
        hit = c;
        break;
      }
    }
    if (!hit && constFns.length === 1) hit = constFns[0];
    if (hit) return { kind: "function", name: hit.name.text };
  }
  return { kind: "init", start: s.getStart(file) };
}

/** The lowering of an imported module as a run of that module alone lowers
 * it, in a parser compiler of its own, opened at the module's directory and
 * released after it; the gate's refusal of it, or, on a tool failure, that
 * failure reported in the module. */
export function lowerModule(request: ModuleRequest): LoweredModule<ModuleAst> {
  release(null);
  let lowered: Lowered;
  try {
    const selection = request.selection;
    // Each read of the run's selection, by family, is a read of the stage's
    // named input (STAGE-STORE.md, "Shared work").
    // Its declarations are read in the project rooted at the module.
    const familyArg: { given?: (marker: string) => readonly TagValue[] | undefined;
      selected?: (selection: ReadonlyMap<string, readonly TagValue[]>) => void } =
      selection ? { given: (marker: string): readonly TagValue[] | undefined => {
        const tags = selection.get(marker);
        noteInput(selectionRead(marker), JSON.stringify(tags ?? null) ?? "null");
        return tags;
      } } : {};
    const lowering = (leftOut: ModuleLeftOut): Lowered => rootedAtModule(request.absolute, () =>
      lowerFile(request.absolute, false, request.tsconfigPath,
        request.absolute, undefined, request.location, familyArg, new Set<string>(), leftOut));
    // A refusal located in a function declaration leaves that function
    // out, and one located in the module's top-level code leaves that code
    // out; the module is lowered again, until it lowers or a refusal is
    // located elsewhere (a declaration, an import), which refuses it.
    let leftOut: ModuleLeftOut = noneLeftOut;
    let first: string | null = null;
    for (;;) {
      try {
        lowered = lowering(leftOut);
        break;
      } catch (error) {
        if (toolFailureOf(error)) throw error;
        release(null);
        const refusal = messageOf(error);
        first ??= refusal;
        const place = rootedAtModule(request.absolute, () => refusedPlace(request.absolute, request.tsconfigPath, refusal));
        release(null);
        if (place.kind === "function" && !leftOut.functions.has(place.name)) {
          const nextFunctions = new Map<string, string>();
          for (const [k, v] of leftOut.functions) nextFunctions.set(k, v);
          nextFunctions.set(place.name, refusal);
          leftOut = { functions: nextFunctions, initSteps: leftOut.initSteps, init: leftOut.init };
        } else if (place.kind === "init" && leftOut.init === null) {
          if (!leftOut.initSteps.has(place.start)) {
            const nextInitSteps = new Map<number, string>();
            for (const [k, v] of leftOut.initSteps) nextInitSteps.set(k, v);
            nextInitSteps.set(place.start, refusal);
            leftOut = { functions: leftOut.functions, initSteps: nextInitSteps, init: leftOut.init };
          } else {
            leftOut = { functions: leftOut.functions, initSteps: leftOut.initSteps, init: refusal };
          }
        } else return { refused: first };
      }
    }
  } catch (error) {
    // The gate's refusal leaves the module out; a tool failure is no
    // refusal, and is reported in that module.
    const failure = toolFailureOf(error);
    if (!failure) return { refused: messageOf(error) };
    release({ error });
    throw new Error(toolFailureText(failure, `(lowering the imported module ${request.location})`), { cause: error });
  } finally {
    release(null);
  }
  // A module's lowering is its entry (`location` is given).
  if (!lowered.module) throw Error("tool failure: an imported module lowered without its entry");
  return { module: lowered.module, imported: lowered.imported };
}

/** `lowerModule`'s lowering with the module's entry as text. */
export function lowerModuleText(request: ModuleRequest): LoweredModule<ModuleText> {
  const lowered = lowerModule(request);
  if (lowered.refused !== undefined) return lowered;
  const text = JSON.stringify(lowered.module);
  if (typeof text !== "string") throw Error("tool failure: JSON.stringify produced no text");
  return { module: { text, illFormed: wellFormedTextRefusal(text, "gate") }, imported: lowered.imported };
}

/** The fragment of `file` without its modules, and each program module it
 * imports a function from, directly or through another, as `lower` lowers
 * it, in the order the run reaches it; a module `lower` refuses left out. */
function parseModules<M>(file: string, carriesContext: boolean, tsconfigPath: string | undefined,
  resolutionFile: string, seen: ((diagnostic: SeenDiagnostic) => void) | undefined,
  lower: (request: ModuleRequest) => LoweredModule<M>, omitted: ReadonlySet<string> = new Set<string>(),
  givenSelection?: ReadonlyMap<string, readonly TagValue[]>):
  { ast: Ast; modules: M[] } {
  // One tag selection of each host family for the run (HOST-FAMILIES.md,
  // "Residuals"): the caller's shared selection when given, otherwise the
  // checked file's, with every imported module lowered under the same one.
  let selection: ReadonlyMap<string, readonly TagValue[]> | undefined = givenSelection;
  const family: { given?: (marker: string) => readonly TagValue[] | undefined;
    selected?: (selection: ReadonlyMap<string, readonly TagValue[]>) => void } =
    givenSelection ? { given: (marker: string): readonly TagValue[] | undefined => {
      const tags = givenSelection.get(marker);
      noteInput(selectionRead(marker), JSON.stringify(tags ?? null) ?? "null");
      return tags;
    } } : { selected: s => { selection = s; } };
  const main = lowerFile(file, carriesContext, tsconfigPath, resolutionFile, seen, null, family, omitted);
  // The file's parser compiler is released before any module is lowered: a
  // module's lowering uses none of its state, and a stage nested in this one
  // holds the ledger of every compiler it uses (STAGE-STORE.md, "Shared
  // work").
  release(null);
  const modules: M[] = [];
  const done = new Set<string>();
  const work = [...main.imported];
  for (let next = work.shift(); next; next = work.shift()) {
    if (done.has(next.location)) continue;
    done.add(next.location);
    const lowered = lower({ absolute: next.absolute, location: next.location, tsconfigPath, selection });
    if (lowered.refused !== undefined) continue;
    modules.push(lowered.module);
    work.push(...lowered.imported);
  }
  return { ast: main.ast, modules };
}

/** The name of the checked file's initialization among omissions; a refused
 * statement of it is omitted as `initOmission@<its start>`. */
export const initOmission = ":init";

/** A lowered file: its fragment, the module entry it is as an imported
 * module, and the program modules it imports functions from. */
type Lowered = { ast: Ast; module: ModuleAst | null; imported: ImportedModule[] };

/** The module with each declaration of `from` named by `to`, each written
 * application's `site` in `from` sited in `to`, and each binder name a
 * declaration of `from` gives (`T@from:offset`) given by `to`: in a binder's
 * declaration (a type parameter's `name` and its resolution slots) and in a
 * binder term's `name`, and nowhere else, so a literal type or a property key
 * spelling such a name keeps it. An imported module's own declarations, which
 * its lowering names by its path, named by its identity in the importer's
 * documents. */
type SelfRenamedParts = {
  declarations: Ast["declarations"];
  init: Stmt[];
  functions: FunctionAst[];
};

function renameSelfParts(partsIn: SelfRenamedParts, from: string, to: string): SelfRenamedParts {
  if (from === to) return partsIn;
  const name = (x: string): string => x.split(`@${from}:`).join(`@${to}:`);
  const identity = (id: DeclarationIdentity): DeclarationIdentity => id.module === from ? { ...id, module: to } : id;
  const slots = (r: ResolutionSlots | null): ResolutionSlots | null =>
    r && { ...r, observation: name(r.observation), result: r.result === null ? null : name(r.result) };
  const node = (t: TypeTerm): TypeTerm => {
    switch (t.k) {
      case "binder": return { ...t, name: name(t.name) };
      case "reference": return { ...t, reference: { ...t.reference, target: identity(t.reference.target) } };
      case "scheme": return { ...t, binders: t.binders.map(b => ({ ...b, name: name(b.name), resolution: slots(b.resolution) })) };
      default: return t;
    }
  };
  const term = (t: TypeTerm): TypeTerm => mapTypeParts(node(t), term);
  const param = (p: TypeParamAst): TypeParamAst =>
    ({ ...p, name: name(p.name), bound: p.bound && term(p.bound), resolution: slots(p.resolution) });
  const site = (at: string): string => at.startsWith(`${from}#`) ? `${to}${at.slice(from.length)}` : at;
  const parts = deepPartMap(term, param);
  return {
    declarations: mapDocument(partsIn.declarations, { type: term, param, identity, site }),
    init: partsIn.init.map(parts.stmt),
    functions: partsIn.functions.map(f => mapFunctionParts(f, parts)),
  };
}

function renamedModule(module: ModuleAst, from: string, to: string): ModuleAst {
  const renamed = renameSelfParts(module, from, to);
  return { ...module, declarations: renamed.declarations, init: renamed.init, functions: renamed.functions };
}

/** Whether the top-level `const` statement `s` declares one name, written
 * with an annotation and the empty object literal, that the module does not export,
 * and that some write at a key known only at run time, `c[k] = e` with a key
 * no literal spells, may add a key to: a module cell (`keyAddedConstant`'s
 * caller). Mentions are found by spelling: a shadowing local of the same
 * spelling only makes the constant a cell, which is faithful for any
 * constant. A constant code left out of the lowering mentions (`omitted`, an
 * omitted function or step) stays a constant. */
function keyAddedConstant(source: SourceFile, s: ts.VariableStatement, exported: Set<string>,
  omitted: Set<string>): boolean {
  const [d, ...others] = s.declarationList.declarations;
  if (!d || others.length || !ts.isIdentifier(d.name) || !d.type || !d.initializer ||
      !ts.isObjectLiteralExpression(d.initializer) || d.initializer.properties.length > 0 ||
      s.modifiers?.some(m => m.kind === ts.SyntaxKind.ExportKeyword) || exported.has(d.name.text) ||
      source.statements.some(st => ts.isExportAssignment(st)))
    return false;
  const name = d.name.text;
  if (omitted.has(name)) return false;
  const literal = (k: ts.Expression): boolean => ts.isStringLiteral(k) || ts.isNoSubstitutionTemplateLiteral(k) ||
    ts.isNumericLiteral(k);
  const writes = (n: Node): boolean => {
    if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isElementAccessExpression(n.left) && ts.isIdentifier(n.left.expression) &&
        n.left.expression.text === name && !literal(n.left.argumentExpression))
      return true;
    return n.forEachChild(c => writes(c) || undefined) ?? false;
  };
  return writes(source);
}

/** Whether a statement list can read a lexical binding before its initialization. */
function hasEarlyBindingReference(source: SourceFile, statements: readonly Statement[]): boolean {
  const declared = new Map<string, ts.VariableDeclaration>();
  for (const st of statements)
    if (ts.isVariableStatement(st) && st.declarationList.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const))
      for (const d of st.declarationList.declarations) if (ts.isIdentifier(d.name)) declared.set(d.name.text, d);
  // A function declaration mentioned in an earlier one's closure.
  const functions = statements.filter((s): s is FunctionDeclaration => ts.isFunctionDeclaration(s) && !!s.name);
  const order = new Map(functions.map((f, i) => [f.name?.text ?? "", i]));
  const forward = (n: Node, i: number): boolean => {
    if (ts.isTypeNode(n)) return false;
    if (ts.isIdentifier(n)) return (order.get(n.text) ?? -1) > i;
    return n.forEachChild((c) => forward(c, i) || undefined) ?? false;
  };
  if (functions.some((f, i) => forward(f, i))) return true;
  if (!declared.size) return false;
  const visit = (n: Node, created: number | null): boolean => {
    if (ts.isTypeNode(n)) return false;
    if (ts.isIdentifier(n)) {
      const parent = n.parent;
      if (parent && (((ts.isPropertyAccessExpression(parent) && parent.name === n) ||
          ((ts.isPropertyAssignment(parent) || ts.isMethodDeclaration(parent) ||
            ts.isPropertySignatureDeclaration(parent)) && parent.name === n)))) return false;
      const d = declared.get(n.text);
      const at = created ?? n.getStart(source);
      if (!d || n === d.name || at >= d.end) return false;
      let literal: Node | undefined = d.initializer;
      while (literal && ts.isParenthesizedExpression(literal)) literal = literal.expression;
      return !(!!(d.parent.flags & ts.NodeFlags.Const) && literal && (ts.isArrowFunction(literal) || ts.isFunctionExpression(literal)) &&
        n.getStart(source) >= literal.getStart(source) && n.end <= literal.end);
    }
    const inner = created ?? (ts.isFunctionDeclaration(n) ? -1
      : ts.isFunctionLikeDeclaration(n) || ts.isClassLikeDeclaration(n) ? n.getStart(source) : null);
    return n.forEachChild((c) => visit(c, inner) || undefined) ?? false;
  };
  return statements.some((st) => visit(st, null));
}

type FileOmissions = {
  location: string | null;
  omitted: ReadonlySet<string>;
  moduleLeftOut: ModuleLeftOut;
  omittedSteps: Set<number>;
  promotedConstFunctions: ReadonlyMap<Statement, CertifiableConstFunction[]>;
  moduleInitLeftOut: Map<Statement, string>;
  running: boolean;
  omittedMentions: Set<string>;
  omittedSpans: Span[];
};

type PartitionedFile = {
  aliasNodes: TypeAliasDeclaration[];
  interfaceNodes: InterfaceDeclaration[];
  classNodes: ClassDeclaration[];
  fnNodes: FunctionDeclaration[];
  fnConstNodes: CertifiableConstFunction[];
  importNodes: ImportDeclaration[];
  reexportNodes: Statement[];
  enumNodes: ts.EnumDeclaration[];
  initNodes: Statement[];
  ambientNames: Identifier[];
  exportedNames: Set<string>;
  exportedBindings: Set<string>;
};

type BindingValueScans = {
  localNodes: Array<TypeAliasDeclaration | InterfaceDeclaration | ClassDeclaration>;
  rooted: Set<string>;
  blockNames: Set<string>;
  blockNodes: ts.TypeReferenceNode[];
  globalNodes: Identifier[];
  shadowing: Map<string, Identifier>;
  privateNodes: Node[];
  bindingNodes: Identifier[];
  globalValueNodes: Identifier[];
  importMetaNodes: ts.MetaProperty[];
  firstArray: Node | undefined;
  firstAsync: Node | undefined;
  intrinsicNames: Set<string>;
};

type OperationScans = {
  inKeyNodes: Node[];
  libraryNameNodes: Node[];
  libraryValueNodes: Node[];
  receiverTargetNodes: Node[];
  elementReadNodes: Node[];
  elementWriteNodes: Node[];
  memberWriteNodes: Node[];
  memberReadNodes: Node[];
  lengthReadNodes: Node[];
  subarrayCallNodes: Node[];
  viewMethodCallNodes: Node[];
  openReadNodes: Node[];
  regexpNodes: Node[];
  dispatchNodes: Node[];
  keyNodes: Node[];
  receiverNodes: Node[];
  iterableNodes: Node[];
  spreadNodes: Node[];
  restTargets: { node: Node; index: number }[];
};

type ClassAndTypeScans = {
  staticNodes: Identifier[];
  classTestNodes: Identifier[];
  hookTestNodes: Identifier[];
  classReadNodes: Identifier[];
  staticTypeNodes: Node[];
  contextualNodes: Node[];
  contextualClosures: Node[];
  assignNodes: Node[];
  constEnumNodes: Node[];
  computedNodes: Node[];
  symbolNameNodes: Node[];
  keyTypeNodes: Node[];
  mappedNodes: Node[];
};

/** Whether a declaration is ambient, `declare …`. */
function isAmbientDeclaration(s: FunctionDeclaration | ClassDeclaration | VariableStatement): boolean {
  return !!s.modifiers?.some(m => m.kind === ts.SyntaxKind.DeclareKeyword);
}

/** A function expression: evaluating it runs nothing. */
function isFunctionValue(e: Expression | undefined): e is ArrowFunction | FunctionExpression {
  return !!e && (ts.isArrowFunction(e) || ts.isFunctionExpression(e));
}

/** Whether a function literal writes its parameters' and result's types. */
function isWrittenFunctionLiteral(f: ArrowFunction | FunctionExpression): boolean {
  return !!f.type && f.parameters.every(p => !!p.type);
}

/** A constant whose every initializer is a function writing its parameters' and result's types. */
function isFunctionConstantStatement(s: Statement): boolean {
  return ts.isVariableStatement(s) &&
    !!(s.declarationList.flags & ts.NodeFlags.Const) &&
    s.declarationList.declarations.every(d => {
      let x = d.initializer;
      while (x && ts.isParenthesizedExpression(x)) x = x.expression;
      return ts.isIdentifier(d.name) && isFunctionValue(x) && isWrittenFunctionLiteral(x);
    });
}

/** Whether a constant's initializer yields a value no later statement can change. */
function isUnchangeableInitializer(e: Expression | undefined): boolean {
  let x = e;
  while (x && ts.isParenthesizedExpression(x)) x = x.expression;
  return !!x && (ts.isArrowFunction(x) || ts.isFunctionExpression(x) || ts.isStringLiteral(x) ||
    ts.isNoSubstitutionTemplateLiteral(x) || ts.isNumericLiteral(x) || ts.isBigIntLiteral(x) ||
    x.kind === ts.SyntaxKind.TrueKeyword || x.kind === ts.SyntaxKind.FalseKeyword ||
    (ts.isPrefixUnaryExpression(x) && x.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(x.operand)));
}

/** Whether a top-level statement executes in module initialization before
 * considering promoted `const` function bindings. */
function isPlainInitStatement(s: Statement): boolean {
  return !(isTypeAlias(s) || ts.isInterfaceDeclaration(s) || ts.isFunctionDeclaration(s) || isImport(s) ||
    (ts.isExportDeclaration(s) && !!s.moduleSpecifier) ||
    ts.isEmptyStatement(s) || ((ts.isClassDeclaration(s) || ts.isVariableStatement(s)) && isAmbientDeclaration(s)) ||
    (ts.isEnumDeclaration(s) && !!s.modifiers?.some(m => m.kind === ts.SyntaxKind.DeclareKeyword ||
      m.kind === ts.SyntaxKind.ConstKeyword)));
}

/** Top-level `const` bindings initialized to function literals with written
 * signatures that no earlier initialization statement can directly or
 * transitively read before initialization: promoted to module functions
 * identically for direct files and imported modules. */
function computePromotedConstFunctions(source: SourceFile): Map<Statement, CertifiableConstFunction[]> {
  const fnMentions = new Map<string, Set<string>>();
  for (const s of source.statements) {
    if (ts.isFunctionDeclaration(s) && s.name && s.body) {
      fnMentions.set(s.name.text, mentionsOfNode(s.body));
    } else {
      const constFns = certifiableConstFunctionStmt(s);
      if (constFns !== null) {
        for (const c of constFns) fnMentions.set(c.name.text, mentionsOfNode(c.fn));
      }
    }
  }
  const promoted = new Map<Statement, CertifiableConstFunction[]>();
  const earlierInitReach = new Set<string>();
  const markReachable = (s: Statement): void => {
    const queue: string[] = [];
    for (const id of mentionsOfNode(s)) {
      if (!earlierInitReach.has(id)) {
        earlierInitReach.add(id);
        queue.push(id);
      }
    }
    let qi = 0;
    while (qi < queue.length) {
      const name = queue[qi];
      qi++;
      if (name === undefined) continue;
      const bodyIds = fnMentions.get(name);
      if (!bodyIds) continue;
      for (const next of bodyIds) {
        if (!earlierInitReach.has(next)) {
          earlierInitReach.add(next);
          queue.push(next);
        }
      }
    }
  };
  for (const s of source.statements) {
    const constFns = certifiableConstFunctionStmt(s);
    if (constFns !== null && constFns.every((c) => !earlierInitReach.has(c.name.text))) {
      promoted.set(s, constFns);
      continue;
    }
    if (isPlainInitStatement(s)) markReachable(s);
  }
  return promoted;
}

/** The initialization's statements: every top-level statement but the
 * declarations that run nothing, the imports, and the promoted `const`
 * functions. */
function isInitStatement(s: Statement, promotedConstFunctions: ReadonlyMap<Statement, CertifiableConstFunction[]>): boolean {
  return isPlainInitStatement(s) && !promotedConstFunctions.has(s);
}

function bindingsOfInitStmt(s: Statement): string[] {
  const out: string[] = [];
  const add = (name: ts.BindingName): void => {
    if (ts.isIdentifier(name)) out.push(name.text);
    else for (const el of name.elements) if (ts.isBindingElement(el) && el.name) add(el.name);
  };
  if (ts.isVariableStatement(s)) for (const d of s.declarationList.declarations) add(d.name);
  else if ((ts.isClassDeclaration(s) || ts.isEnumDeclaration(s)) && s.name) out.push(s.name.text);
  return out;
}

function mentionsOfNode(n: Node): Set<string> {
  const ids = new Set<string>();
  const walk = (x: Node): void => {
    if (ts.isTypeNode(x)) return;
    if (ts.isIdentifier(x)) ids.add(x.text);
    x.forEachChild(walk);
  };
  walk(n);
  return ids;
}

/** In an imported module where specific top-level statements were refused
 * (`moduleLeftOut.initSteps`), every init statement up to and including the
 * last refused one is omitted; pure literal `const` statements strictly after
 * all refused statements, never written and never mentioned by any omitted
 * statement or transitively omitted function, are kept so functions reading
 * only them remain certifiable. */
function computeModuleInitLeftOut(source: SourceFile, location: string | null,
    moduleLeftOut: ModuleLeftOut,
    promotedConstFunctions: ReadonlyMap<Statement, CertifiableConstFunction[]>): Map<Statement, string> {
  const moduleInitLeftOut = new Map<Statement, string>();
  const initRefused = moduleLeftOut.init;
  if (location === null || initRefused !== null || moduleLeftOut.initSteps.size === 0)
    return moduleInitLeftOut;
  let lastOmitted = -1;
  let defaultReason = "";
  for (const [start, reason] of moduleLeftOut.initSteps) {
    if (start > lastOmitted) lastOmitted = start;
    if (!defaultReason) defaultReason = reason;
  }
  const initStatements = source.statements.filter(s => isInitStatement(s, promotedConstFunctions));
  // Initial pass: keep only pure literal `const` statements strictly after `lastOmitted`.
  let keptStmts: Statement[] = [];
  const keptNames = new Set<string>();
  for (const s of initStatements) {
    const start = s.getStart(source);
    const explicitReason = moduleLeftOut.initSteps.get(start);
    if (explicitReason !== undefined || start <= lastOmitted) {
      moduleInitLeftOut.set(s, explicitReason ?? defaultReason);
      continue;
    }
    if (ts.isVariableStatement(s) && !!(s.declarationList.flags & ts.NodeFlags.Const) &&
        s.declarationList.declarations.every((d) => ts.isIdentifier(d.name) && !!d.initializer &&
          !writesName(source, d.name.text) && pureLiteralData(d.initializer, keptNames))) {
      keptStmts.push(s);
      for (const d of s.declarationList.declarations) if (ts.isIdentifier(d.name)) keptNames.add(d.name.text);
    } else {
      moduleInitLeftOut.set(s, defaultReason);
    }
  }
  // Fixpoint: drop any kept constant mentioned by an omitted init statement
  // or by any function that is omitted (directly or transitively through
  // reading an omitted binding), or that reads a newly dropped constant.
  for (let changed = true; changed;) {
    changed = false;
    const omittedNames = new Set<string>();
    for (const k of moduleLeftOut.functions.keys()) omittedNames.add(k);
    for (const s of moduleInitLeftOut.keys()) for (const n of bindingsOfInitStmt(s)) omittedNames.add(n);
    const omittedFnNodes = new Set<Node>();
    for (let fnChanged = true; fnChanged;) {
      fnChanged = false;
      for (const s of source.statements) {
        if (ts.isFunctionDeclaration(s) && s.name && s.body && !omittedFnNodes.has(s)) {
          if (omittedNames.has(s.name.text) || [...mentionsOfNode(s)].some((id) => omittedNames.has(id))) {
            omittedFnNodes.add(s);
            omittedNames.add(s.name.text);
            fnChanged = true;
          }
        } else {
          for (const c of promotedConstFunctions.get(s) ?? []) {
            if (!omittedFnNodes.has(c.decl) &&
                (omittedNames.has(c.name.text) || [...mentionsOfNode(c.fn)].some((id) => omittedNames.has(id)))) {
              omittedFnNodes.add(c.decl);
              omittedNames.add(c.name.text);
              fnChanged = true;
            }
          }
        }
      }
    }
    const tainted = new Set<string>();
    for (const s of moduleInitLeftOut.keys()) for (const id of mentionsOfNode(s)) tainted.add(id);
    for (const fn of omittedFnNodes) for (const id of mentionsOfNode(fn)) tainted.add(id);
    const nextKept: Statement[] = [];
    const nextKeptNames = new Set<string>();
    for (const s of keptStmts) {
      const names = bindingsOfInitStmt(s);
      const ok = !names.some((n) => tainted.has(n)) &&
        ts.isVariableStatement(s) &&
        s.declarationList.declarations.every((d) => !!d.initializer && pureLiteralData(d.initializer, nextKeptNames));
      if (ok) {
        nextKept.push(s);
        for (const n of names) nextKeptNames.add(n);
      } else {
        moduleInitLeftOut.set(s, defaultReason);
        changed = true;
      }
    }
    keptStmts = nextKept;
  }
  return moduleInitLeftOut;
}

function isOmittedFunction(s: Node, ctx: FileOmissions): s is FunctionDeclaration {
  if (!ts.isFunctionDeclaration(s) || !s.name) return false;
  const text = s.name.text;
  return ctx.omitted.has(text) || ctx.moduleLeftOut.functions.has(text);
}

function omittedConstFunctionsOf(s: Statement, ctx: FileOmissions): CertifiableConstFunction[] {
  return (ctx.promotedConstFunctions.get(s) ?? []).filter(
    (c) => ctx.omitted.has(c.name.text) || ctx.moduleLeftOut.functions.has(c.name.text));
}

function isStepLeftOut(source: SourceFile, s: Statement, ctx: FileOmissions): boolean {
  return (ctx.moduleLeftOut.init !== null && isInitStatement(s, ctx.promotedConstFunctions)) ||
    ctx.moduleInitLeftOut.has(s) ||
    ctx.omittedSteps.size > 0 && isInitStatement(s, ctx.promotedConstFunctions) &&
    (ctx.omittedSteps.has(s.getStart(source)) || (ctx.running && ts.isVariableStatement(s) &&
      !!(s.declarationList.flags & ts.NodeFlags.Const) &&
      !s.declarationList.declarations.every(d => isUnchangeableInitializer(d.initializer))));
}

function scanStatement(source: SourceFile, ctx: FileOmissions, s: Statement, find: (node: Node) => void): void {
  if (isOmittedFunction(s, ctx)) s.forEachChild((c) => { if (c !== s.body) find(c); });
  else if (omittedConstFunctionsOf(s, ctx).length > 0) {
    const omittedConsts = omittedConstFunctionsOf(s, ctx);
    const skippedBodies = new Set<Node>(omittedConsts.map((c) => c.fn.body));
    const walk = (n: Node): void => {
      if (skippedBodies.has(n)) return;
      find(n);
    };
    const visit = (n: Node): void => {
      if (skippedBodies.has(n)) return;
      const hits = omittedConsts.some((c) => c.decl === n || c.fn === n);
      if (hits || ts.isVariableStatement(n) || ts.isVariableDeclarationList(n)) n.forEachChild(visit);
      else walk(n);
    };
    visit(s);
  } else if (!isStepLeftOut(source, s, ctx)) find(s);
}

function scanFile(source: SourceFile, ctx: FileOmissions, find: (node: Node) => void): void {
  for (const s of source.statements) scanStatement(source, ctx, s, find);
}

function buildFileOmissions(source: SourceFile, gate: Gate, location: string | null,
    omitted: ReadonlySet<string>, moduleLeftOut: ModuleLeftOut): FileOmissions {
  const omittedSteps = new Set([...omitted].flatMap(n => n.startsWith(`${initOmission}@`)
    ? [Number(n.slice(initOmission.length + 1))] : []));
  const promotedConstFunctions = computePromotedConstFunctions(source);
  const omittedNames = new Set<string>([...omitted]);
  for (const [s, fns] of promotedConstFunctions) {
    if (omittedSteps.has(s.getStart(source)))
      for (const c of fns) omittedNames.add(c.name.text);
  }
  const moduleInitLeftOut = computeModuleInitLeftOut(source, location, moduleLeftOut, promotedConstFunctions);
  const running = source.statements.some(s => omittedSteps.has(s.getStart(source)) && !isFunctionConstantStatement(s));
  const ctx: FileOmissions = {
    location, omitted: omittedNames, moduleLeftOut, omittedSteps, promotedConstFunctions, moduleInitLeftOut, running,
    omittedMentions: new Set<string>(), omittedSpans: [],
  };
  const mentionedIn = (n: Node): void => {
    if (ts.isIdentifier(n)) ctx.omittedMentions.add(n.text);
    n.forEachChild(mentionedIn);
  };
  for (const s of source.statements) {
    if (isOmittedFunction(s, ctx)) {
      if (s.body) ctx.omittedSpans.push(gate.span(s.body));
      mentionedIn(s);
    } else if (omittedConstFunctionsOf(s, ctx).length > 0) {
      for (const c of omittedConstFunctionsOf(s, ctx)) {
        ctx.omittedSpans.push(gate.span(c.fn.body));
        mentionedIn(c.decl);
      }
    } else if (isStepLeftOut(source, s, ctx)) {
      ctx.omittedSpans.push(gate.span(s));
      mentionedIn(s);
    }
  }
  return ctx;
}

/** The import bindings no code but omitted code mentions. */
function unreadImportNames(source: SourceFile, ctx: FileOmissions,
    importNodes: readonly ImportDeclaration[]): string[] {
  if (ctx.omitted.size === 0) return [];
  const read = new Set<string>();
  const mention = (n: Node): void => {
    if (ts.isIdentifier(n)) read.add(n.text);
    n.forEachChild(mention);
  };
  for (const st of source.statements) if (!isImport(st)) scanStatement(source, ctx, st, mention);
  return importNodes.flatMap(node => {
    const clause = node.importClause;
    const bindings = clause?.namedBindings;
    const names = [...(clause?.name ? [clause.name.text] : []),
      ...(!bindings ? [] : ts.isNamedImports(bindings) ? bindings.elements.map(e => e.name.text) : [bindings.name.text])];
    return names.filter(n => !read.has(n));
  });
}

function topStatementOf(n: Node): Node {
  return n.parent && !ts.isSourceFile(n.parent) ? topStatementOf(n.parent) : n;
}

/** Partition top-level statements, record global `undefined` reads, reject
 * direct `eval` and bindings named `eval`/`arguments`, and find local classes. */
function partitionFileStatements(source: SourceFile, checker: Checker, gate: Gate,
    ctx: FileOmissions, carriesContext: boolean): PartitionedFile {
  const undefinedNodes: Identifier[] = [];
  const findUndefined = (node: Node): void => {
    if (ts.isTypeNode(node)) return;
    if (ts.isIdentifier(node) && node.text === "undefined") undefinedNodes.push(node);
    node.forEachChild(findUndefined);
  };
  findUndefined(source);
  checker.getSymbolAtLocation(undefinedNodes).forEach((symbol, i) => {
    const node = undefinedNodes[i];
    if (node && symbol && checker.isUndefinedSymbol(symbol)) gate.globalUndefined.add(gate.span(node).join(":"));
  });
  const aliasNodes: TypeAliasDeclaration[] = [];
  const interfaceNodes: InterfaceDeclaration[] = [];
  const classNodes: ClassDeclaration[] = [];
  const fnNodes: FunctionDeclaration[] = [];
  const fnConstNodes: CertifiableConstFunction[] = [];
  const importNodes: ImportDeclaration[] = [];
  const reexportNodes: Statement[] = [];
  const enumNodes: ts.EnumDeclaration[] = [];
  const initNodes: Statement[] = [];
  const exportedNames = new Set<string>(source.statements.flatMap(st =>
    ts.isExportDeclaration(st) && !st.moduleSpecifier && st.exportClause && ts.isNamedExports(st.exportClause)
      ? st.exportClause.elements.map(e => (e.propertyName ?? e.name).text) : []));
  const exportedBindings = new Set<string>(exportedNames);
  const addBoundNames = (name: ts.BindingName): void => {
    if (ts.isIdentifier(name)) exportedBindings.add(name.text);
    else for (const el of name.elements) if (ts.isBindingElement(el) && el.name) addBoundNames(el.name);
  };
  const addExportExprIds = (node: Node): void => {
    if (ts.isTypeNode(node)) return;
    if (ts.isIdentifier(node)) exportedBindings.add(node.text);
    else node.forEachChild(addExportExprIds);
  };
  for (const st of source.statements) {
    if (ts.isExportAssignment(st) && !st.isExportEquals) addExportExprIds(st.expression);
    else if (ts.isVariableStatement(st) && st.modifiers?.some(m => m.kind === ts.SyntaxKind.ExportKeyword))
      for (const d of st.declarationList.declarations) addBoundNames(d.name);
    else if ((ts.isFunctionDeclaration(st) || ts.isClassDeclaration(st) || ts.isEnumDeclaration(st)) &&
        st.modifiers?.some(m => m.kind === ts.SyntaxKind.ExportKeyword) && st.name)
      exportedBindings.add(st.name.text);
  }
  const ambientNames: Identifier[] = [];
  const prologue = gate.useStrict(source.statements);
  gate.strict = prologue.strict;
  const evalForms = (n: Node): void => {
    if (ts.isTypeNode(n)) return;
    if (ts.isCallExpression(n)) {
      let callee: Expression = n.expression;
      while (ts.isParenthesizedExpression(callee)) callee = callee.expression;
      if (ts.isIdentifier(callee) && callee.text === "eval")
        gate.fail(n, "a direct `eval` call runs a string as code in the caller's scope, which may read and write any of its bindings");
    }
    const name = nameOf(n);
    if ((ts.isParameterDeclaration(n) || ts.isVariableDeclaration(n) || ts.isBindingElement(n) ||
         ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isClassDeclaration(n) ||
         ts.isClassExpression(n)) && name && ts.isIdentifier(name) &&
        (name.text === "eval" || name.text === "arguments"))
      gate.fail(n, `a binding named \`${name.text}\`: sloppy code gives the name a meaning of its own (a direct eval, the arguments object)`);
    n.forEachChild(evalForms);
  };
  evalForms(source);
  for (const s of source.statements) {
    if (prologue.skip.has(s)) continue;
    if (isStepLeftOut(source, s, ctx)) {
      if (ts.isVariableStatement(s) && !!(s.declarationList.flags & ts.NodeFlags.Const))
        for (const d of s.declarationList.declarations)
          if ((d.type || (ctx.omittedSteps.has(s.getStart(source)) && isFunctionConstantStatement(s))) && ts.isIdentifier(d.name))
            ambientNames.push(d.name);
      continue;
    }
    if (isTypeAlias(s)) aliasNodes.push(s);
    else if (ts.isInterfaceDeclaration(s) && !carriesContext) interfaceNodes.push(s);
    else if (ts.isClassDeclaration(s) && !carriesContext) {
      classNodes.push(s);
      if (isAmbientDeclaration(s)) ambientNames.push(...(s.name ? [s.name] : []));
      else initNodes.push(s);
    }
    else if (ts.isFunctionDeclaration(s) && isAmbientDeclaration(s) && !carriesContext) {
      if (s.name && !ambientNames.some(n => n.text === s.name?.text)) ambientNames.push(s.name);
    }
    else if (isOmittedFunction(s, ctx)) {
      const fnName = s.name;
      if (fnName && !ambientNames.some(n => n.text === fnName.text)) ambientNames.push(fnName);
    }
    else if (ts.isFunctionDeclaration(s)) fnNodes.push(s);
    else if (isImport(s) && !carriesContext) importNodes.push(s);
    else if (ts.isExportDeclaration(s) && s.moduleSpecifier) reexportNodes.push(s);
    else if (ts.isEnumDeclaration(s) && !carriesContext) {
      const declared = !!s.modifiers?.some(m => m.kind === ts.SyntaxKind.DeclareKeyword);
      const inlined = s.modifiers?.some(m => m.kind === ts.SyntaxKind.ConstKeyword);
      enumNodes.push(s);
      gate.enums.set(s.name.text, { end: s.end, ambient: declared && !inlined, members: s.members.map(m => ({
        name: ts.isIdentifier(m.name) || ts.isStringLiteral(m.name) ? m.name.text
          : gate.fail(m, "an enum member needs a plain name"),
        node: m, span: gate.span(m), nameSpan: gate.span(m.name),
        init: m.initializer ? gate.span(m.initializer) : null, value: undefined })) });
      if (!inlined && !declared) initNodes.push(s);
    }
    else if (carriesContext) continue;
    else if (ts.isEmptyStatement(s)) continue;
    else if (ts.isExpressionStatement(s)) initNodes.push(s);
    else if (ts.isExportAssignment(s) && !s.isExportEquals) initNodes.push(s);
    else if (ts.isVariableStatement(s) && isAmbientDeclaration(s)) {
      if (!(s.declarationList.flags & ts.NodeFlags.Const))
        gate.fail(s, "a `declare let` or `declare var` is module storage outside the fragment");
      for (const d of s.declarationList.declarations) {
        const type = d.type;
        if (d.initializer || !type || !ts.isIdentifier(d.name))
          return gate.fail(d, "an ambient constant needs a name and an annotation, and no initializer");
        if (!(ts.isTypeOperatorNode(type) && type.operator === ts.SyntaxKind.UniqueKeyword &&
            type.type.kind === ts.SyntaxKind.SymbolKeyword))
          ambientNames.push(d.name);
      }
    }
    else if (ts.isVariableStatement(s)) {
      const constFns = ctx.promotedConstFunctions.get(s);
      if (constFns !== undefined) {
        for (const c of constFns) {
          if (ctx.omitted.has(c.name.text) || ctx.moduleLeftOut.functions.has(c.name.text)) {
            if (!ambientNames.some((n) => n.text === c.name.text)) ambientNames.push(c.name);
          } else fnConstNodes.push(c);
        }
        continue;
      }
      const list = s.declarationList;
      if (!(list.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let)))
        gate.fail(s, "a module-level `var` is outside the fragment");
      if (list.flags & ts.NodeFlags.Const && keyAddedConstant(source, s, exportedNames, ctx.omittedMentions)) {
        gate.moduleCellConstants.add(list);
        for (const d of list.declarations) gate.earlyDecls.add(d);
      }
      if (list.flags & ts.NodeFlags.Let) {
        if (s.modifiers?.some(m => m.kind === ts.SyntaxKind.ExportKeyword))
          gate.fail(s, "an exported `let` is a live binding importers read, outside the fragment");
        for (const d of list.declarations) {
          if (!ts.isIdentifier(d.name)) return gate.fail(d, "a module-level `let` pattern is outside the fragment");
          if (!d.type)
            gate.fail(d, "a module `let` is a binding the module's units read, a unit boundary: its type is written (an annotation)");
          if (exportedNames.has(d.name.text))
            gate.fail(d, "an exported `let` is a live binding importers read, outside the fragment");
          gate.earlyDecls.add(d);
        }
      }
      initNodes.push(s);
    }
    else
      gate.fail(s, `top-level statement outside the fragment (${ts.SyntaxKind[s.kind]})`);
  }
  const findLocalClasses = (node: Node): void => {
    if (ts.isClassDeclaration(node) && node.parent && !ts.isSourceFile(node.parent)) {
      classNodes.push(node);
      if (node.name) gate.localClasses.add(node.name.text);
    }
    node.forEachChild(findLocalClasses);
  };
  if (!carriesContext) scanFile(source, ctx, findLocalClasses);
  gate.strict = prologue.strict || importNodes.length > 0 || reexportNodes.length > 0 ||
    interfaceNodes.some(node => node.modifiers?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)) ||
    source.statements.some(st =>
      (ts.isExportAssignment(st) && !st.isExportEquals) ||
      ((ts.isFunctionDeclaration(st) || ts.isVariableStatement(st) || ts.isClassDeclaration(st) || ts.isEnumDeclaration(st)) &&
        st.modifiers?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)));
  return {
    aliasNodes, interfaceNodes, classNodes, fnNodes, fnConstNodes,
    importNodes, reexportNodes, enumNodes, initNodes, ambientNames, exportedNames, exportedBindings,
  };
}

function scanBindingsAndValues(source: SourceFile, gate: Gate, ctx: FileOmissions,
    partitioned: PartitionedFile, carriesContext: boolean): BindingValueScans {
  const { aliasNodes, interfaceNodes, classNodes, importNodes, enumNodes, initNodes } = partitioned;
  const statable = (node: TypeAliasDeclaration): boolean => {
    const params = node.typeParameters;
    return !node.modifiers?.length && params?.length === 1 &&
      !params[0].constraint && !params[0].defaultType;
  };
  const localNodes: Array<TypeAliasDeclaration | InterfaceDeclaration | ClassDeclaration> =
    [...(carriesContext ? aliasNodes.filter(statable) : aliasNodes), ...interfaceNodes, ...classNodes];
  const imported = new Set<string>(importNodes.flatMap(node => {
    const bindings = node.importClause?.namedBindings;
    const named = !bindings ? [] : ts.isNamedImports(bindings) ? bindings.elements.map(e => e.name.text) : [bindings.name.text];
    const name = node.importClause?.name;
    return name ? [name.text, ...named] : named;
  }));
  const rooted = new Set<string>([
    ...imported,
    ...[...aliasNodes, ...interfaceNodes, ...classNodes, ...enumNodes].flatMap(node => node.name ? [node.name.text] : []),
  ]);
  const blockNames = new Set<string>();
  const findBlockTypes = (node: Node): void => {
    if ((isTypeAlias(node) || ts.isInterfaceDeclaration(node)) && node.parent &&
        !ts.isSourceFile(node.parent))
      blockNames.add(node.name.text);
    node.forEachChild(findBlockTypes);
  };
  scanFile(source, ctx, findBlockTypes);
  const blockNodes: ts.TypeReferenceNode[] = [];
  const findBlockReferences = (node: Node): void => {
    if (isTypeAlias(node) || ts.isInterfaceDeclaration(node)) return;
    if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName) && blockNames.has(node.typeName.text))
      blockNodes.push(node);
    node.forEachChild(findBlockReferences);
  };
  if (blockNames.size) scanFile(source, ctx, findBlockReferences);
  const globalNodes: Identifier[] = [];
  const findGlobals = (node: Node): void => {
    const typeName = ts.isTypeReferenceNode(node) ? node.typeName : null;
    if (typeName && ts.isIdentifier(typeName) && !rooted.has(typeName.text) &&
        (blockNames.has(typeName.text) || !globalNodes.some(g => qualifiedSpelling(g) === typeName.text)))
      globalNodes.push(typeName);
    if (typeName && ts.isQualifiedName(typeName) && ts.isIdentifier(typeName.left) && typeName.left.text === "Intl" &&
        !rooted.has("Intl") && !globalNodes.some(g => qualifiedSpelling(g) === qualifiedSpelling(typeName.right)))
      globalNodes.push(typeName.right);
    node.forEachChild(findGlobals);
  };
  if (!carriesContext) scanFile(source, ctx, findGlobals);
  const bound = new Set<string>(rooted);
  const findBound = (node: Node): void => {
    const name = nameOf(node);
    if ((ts.isParameterDeclaration(node) || ts.isVariableDeclaration(node) || ts.isFunctionDeclaration(node) ||
         ts.isFunctionExpression(node) || ts.isClassDeclaration(node) || ts.isClassExpression(node) ||
         ts.isBindingElement(node) || ts.isEnumDeclaration(node)) && name && ts.isIdentifier(name))
      bound.add(name.text);
    node.forEachChild(findBound);
  };
  findBound(source);
  const shadowing = shadowingLocals(source);
  const shadowedTexts = new Set<string>();
  for (const d of shadowing.values()) shadowedTexts.add(d.text);
  const privateNodes: Node[] = [];
  const findPrivate = (node: Node): void => {
    if (ts.isPrivateIdentifier(node)) privateNodes.push(node);
    node.forEachChild(findPrivate);
  };
  if (!carriesContext) scanFile(source, ctx, findPrivate);
  const bindingNodes: Identifier[] = [];
  const findBindingReads = (node: Node): void => {
    if (ts.isTypeNode(node) || ts.isInterfaceDeclaration(node) || isTypeAlias(node)) return;
    if (ts.isIdentifier(node) && shadowedTexts.has(node.text) &&
        !shadowing.has(`${node.getStart(source)}:${node.end}`))
      bindingNodes.push(node);
    node.forEachChild(findBindingReads);
  };
  for (const [key, id] of shadowing) gate.renames.set(key, shadowName(id, source));
  if (shadowing.size && !carriesContext) scanFile(source, ctx, findBindingReads);
  const globalValueNodes: Identifier[] = [];
  const findGlobalValues = (node: Node): void => {
    if (ts.isTypeNode(node) || ts.isComputedPropertyName(node) || ts.isImportDeclaration(node) ||
        ts.isInterfaceDeclaration(node) || isTypeAlias(node) || ts.isHeritageClause(node))
      return;
    if (ts.isIdentifier(node) && !bound.has(node.text) && node.text !== "undefined") {
      const parent = node.parent;
      let intrinsic = false;
      if (node.text === "Object" && parent && ts.isPropertyAccessExpression(parent) &&
          parent.expression === node && parent.name.text === "assign") {
        const grand = parent.parent;
        if (grand && ts.isCallExpression(grand) && grand.expression === parent) {
          intrinsic = true;
          gate.assignObjects.add(gate.span(node).join(":"));
        }
      }
      if (childOf(parent, "name") !== node && childOf(parent, "propertyName") !== node &&
          childOf(parent, "label") !== node && !intrinsic)
        globalValueNodes.push(node);
    }
    node.forEachChild(findGlobalValues);
  };
  if (!carriesContext) scanFile(source, ctx, findGlobalValues);
  const importMetaNodes: ts.MetaProperty[] = [];
  const findImportMeta = (node: Node): void => {
    if (ts.isTypeNode(node)) return;
    if (ts.isMetaProperty(node) && node.keywordToken === ts.SyntaxKind.ImportKeyword) importMetaNodes.push(node);
    node.forEachChild(findImportMeta);
  };
  if (!carriesContext) scanFile(source, ctx, findImportMeta);
  let firstArray: Node | undefined;
  const findArray = (node: Node): void => {
    if (firstArray) return;
    const arrayReference = ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName) &&
      (node.typeName.text === "Array" || node.typeName.text === "ReadonlyArray");
    if (ts.isArrayTypeNode(node) || ts.isTupleTypeNode(node) || ts.isArrayLiteralExpression(node) || arrayReference ||
        ts.isForOfStatement(node) || (ts.isParameterDeclaration(node) && !!node.dotDotDotToken) ||
        node.kind === ts.SyntaxKind.RegularExpressionLiteral) {
      firstArray = node;
      return;
    }
    node.forEachChild(findArray);
  };
  scanFile(source, ctx, findArray);
  let firstAsync: Node | undefined;
  const intrinsicNames = new Set<string>();
  const findAsync = (node: Node): void => {
    const add = (...names: string[]) => {
      firstAsync ??= node;
      names.forEach(name => intrinsicNames.add(name));
    };
    if (ts.isAwaitExpression(node)) add(awaitName);
    if (ts.isBlock(node) && hasEarlyBindingReference(source, node.statements)) add(throwUninitializedName);
    if (ts.isVariableStatement(node) && node.parent && ts.isSourceFile(node.parent) &&
        (node.declarationList.flags & ts.NodeFlags.Let || gate.moduleCellConstants.has(node.declarationList)))
      add(throwUninitializedName);
    if (ts.isForOfStatement(node)) add(iterateName);
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword &&
        ts.isIdentifier(node.right) && gate.localClasses.has(node.right.text)) add(ordinaryHasInstanceName);
    if (ts.isForInStatement(node))
      add(...(forInEntryReads(node).length ? [iterateForInName] : [forInName, iterateName]));
    if (ts.isFunctionLikeDeclaration(node) &&
        node.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword))
      add(asyncReturnName, asyncCompleteName);
    node.forEachChild(findAsync);
  };
  if (!carriesContext) {
    scanFile(source, ctx, findAsync);
    if (hasEarlyBindingReference(source, initNodes)) {
      const firstInit = initNodes[0];
      if (firstInit !== undefined) firstAsync ??= firstInit;
      intrinsicNames.add(throwUninitializedName);
    }
  }
  return {
    localNodes, rooted, blockNames, blockNodes, globalNodes, shadowing,
    privateNodes, bindingNodes, globalValueNodes, importMetaNodes,
    firstArray, firstAsync, intrinsicNames,
  };
}

function scanOperations(source: SourceFile, ctx: FileOmissions, carriesContext: boolean): OperationScans {
  const inKeyNodes: Node[] = [];
  const libraryNameNodes: Node[] = [];
  const libraryValueNodes: Node[] = [];
  const receiverTargetNodes: Node[] = [];
  const elementReadNodes: Node[] = [];
  const elementWriteNodes: Node[] = [];
  const memberWriteNodes: Node[] = [];
  const memberReadNodes: Node[] = [];
  const lengthReadNodes: Node[] = [];
  const subarrayCallNodes: Node[] = [];
  const viewMethodCallNodes: Node[] = [];
  const openReadNodes: Node[] = [];
  const regexpNodes: Node[] = [];
  const dispatchNodes: Node[] = [];
  const keyNodes: Node[] = [];
  const receiverNodes: Node[] = [];
  const iterableNodes: Node[] = [];
  const spreadNodes: Node[] = [];
  const restTargets: { node: Node; index: number }[] = [];
  if (carriesContext) {
    return {
      inKeyNodes, libraryNameNodes, libraryValueNodes, receiverTargetNodes,
      elementReadNodes, elementWriteNodes, memberWriteNodes, memberReadNodes,
      lengthReadNodes, subarrayCallNodes, viewMethodCallNodes, openReadNodes, regexpNodes,
      dispatchNodes, keyNodes, receiverNodes, iterableNodes, spreadNodes, restTargets,
    };
  }
  const setterKeys = new Set([...canvasSetters, ...domSetters].map(s => s.member));
  const getterKeys = new Set(canvasGetters.map(g => g.member));
  const findFirstPass = (node: Node): void => {
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.InKeyword) {
      const key = inKey(node);
      if (!ts.isPrivateIdentifier(key)) inKeyNodes.push(key);
    }
    if (ts.isIdentifier(node) && node.parent && !ts.isTypeNode(node.parent) &&
        !(ts.isPropertyAccessExpression(node.parent) && node.parent.name === node) &&
        !((ts.isPropertyAssignment(node.parent) || ts.isVariableDeclaration(node.parent) ||
          ts.isParameterDeclaration(node.parent) || ts.isFunctionDeclaration(node.parent) ||
          ts.isMethodDeclaration(node.parent) || ts.isClassDeclaration(node.parent)) && node.parent.name === node))
      libraryValueNodes.push(node);
    if (ts.isExpressionWithTypeArguments(node) && node.parent && ts.isHeritageClause(node.parent) &&
        ts.isIdentifier(node.expression) && node.expression.text === "Error")
      libraryNameNodes.push(node.expression);
    if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.name)) {
      if (["call", "apply", "bind"].includes(node.name.text)) libraryNameNodes.push(node.name);
      if (node.name.text === "assign" && ts.isIdentifier(node.expression) && node.expression.text === "Object")
        libraryNameNodes.push(node.expression, node.name);
      if (node.name.text === "length" && !node.questionDotToken && !writtenElement(node))
        lengthReadNodes.push(node);
    }
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) &&
        ["call", "apply", "bind"].includes(node.expression.name.text)) {
      let target: Expression = node.expression.expression;
      while (ts.isParenthesizedExpression(target)) target = target.expression;
      if (ts.isPropertyAccessExpression(target) && ts.isIdentifier(target.name)) receiverTargetNodes.push(target.name);
    }
    if (ts.isElementAccessExpression(node) && !writtenElement(node) && !callTarget(node))
      elementReadNodes.push(node);
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isElementAccessExpression(node.left) && !node.left.questionDotToken)
      elementWriteNodes.push(node.left);
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      const target = namedAccess(node.left);
      if (target && setterKeys.has(target.key)) memberWriteNodes.push(node.left);
    }
    const read = namedAccess(node);
    if (read && getterKeys.has(read.key) &&
        (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) &&
        !writtenElement(node) && !callTarget(node))
      memberReadNodes.push(node);
    if (ts.isCallExpression(node) && !node.questionDotToken && !node.typeArguments?.length &&
        !node.arguments.some(arg => ts.isSpreadElement(arg)) &&
        ts.isPropertyAccessExpression(node.expression) && !node.expression.questionDotToken &&
        ts.isIdentifier(node.expression.name)) {
      const m = node.expression.name.text;
      const n = node.arguments.length;
      if (m === "subarray" && n === 2) subarrayCallNodes.push(node);
      else if ((m === "fill" && n >= 1 && n <= 3) ||
          (m === "copyWithin" && n >= 2 && n <= 3) ||
          (m === "set" && n >= 1 && n <= 2))
        viewMethodCallNodes.push(node);
    }
    if (node.kind === ts.SyntaxKind.RegularExpressionLiteral) regexpNodes.push(node);
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) &&
        isDispatchMethod(node.expression.name.text) && node.arguments.length > 0 && !node.questionDotToken &&
        !node.expression.questionDotToken)
      dispatchNodes.push(node);
    if (ts.isElementAccessExpression(node) && (ts.isIdentifier(node.argumentExpression) ||
        (ts.isPropertyAccessExpression(node.argumentExpression) && ts.isIdentifier(node.argumentExpression.expression) &&
          ts.isIdentifier(node.argumentExpression.name))))
      keyNodes.push(node.argumentExpression);
    if (ts.isComputedPropertyName(node) && node.parent && ts.isMethodDeclaration(node.parent) &&
        node.parent.modifiers?.some((m) => m.kind === ts.SyntaxKind.StaticKeyword) &&
        ts.isPropertyAccessExpression(node.expression) && ts.isIdentifier(node.expression.expression) &&
        ts.isIdentifier(node.expression.name))
      keyNodes.push(node.expression);
    if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node))
      receiverNodes.push(node.expression);
    if (ts.isForOfStatement(node)) iterableNodes.push(node.expression);
    if (ts.isCallExpression(node) || ts.isArrayLiteralExpression(node))
      for (const arg of ts.isCallExpression(node) ? node.arguments : node.elements)
        if (ts.isSpreadElement(arg)) spreadNodes.push(arg.expression);
    if (ts.isVariableDeclaration(node) && ts.isArrayBindingPattern(node.name) && node.initializer)
      iterableNodes.push(node.initializer);
    if (ts.isArrayBindingPattern(node))
      node.elements.forEach((el, index) => {
        if (ts.isBindingElement(el) && el.dotDotDotToken) restTargets.push({ node, index });
      });
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isArrayLiteralExpression(node.left))
      node.left.elements.forEach((el, index) => {
        if (ts.isSpreadElement(el)) restTargets.push({ node: node.right, index });
      });
    node.forEachChild(findFirstPass);
  };
  scanFile(source, ctx, findFirstPass);
  const inLiteralKeys = new Set(inKeyNodes.flatMap(key => ts.isStringLiteral(key) ? [key.text] : []));
  const findOpenReads = (node: Node): void => {
    if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.name) && inLiteralKeys.has(node.name.text) &&
        !objectProtoKeys.has(node.name.text) && !node.questionDotToken && !writtenElement(node) && !callTarget(node))
      openReadNodes.push(node);
    node.forEachChild(findOpenReads);
  };
  if (inLiteralKeys.size) scanFile(source, ctx, findOpenReads);
  return {
    inKeyNodes, libraryNameNodes, libraryValueNodes, receiverTargetNodes,
    elementReadNodes, elementWriteNodes, memberWriteNodes, memberReadNodes,
    lengthReadNodes, subarrayCallNodes, viewMethodCallNodes, openReadNodes, regexpNodes,
    dispatchNodes, keyNodes, receiverNodes, iterableNodes, spreadNodes, restTargets,
  };
}

function scanClassesAndTypes(source: SourceFile, gate: Gate, ctx: FileOmissions,
    partitioned: PartitionedFile, rooted: ReadonlySet<string>, blockNames: ReadonlySet<string>,
    carriesContext: boolean): ClassAndTypeScans {
  const { aliasNodes, classNodes, enumNodes } = partitioned;
  const withStatics = new Set(classNodes.filter(c => c.members.some(member => isStatic(member)))
    .flatMap(c => c.name ? [c.name.text] : []));
  const staticNodes: Identifier[] = [];
  const findStatics = (node: Node): void => {
    if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.expression) &&
        withStatics.has(node.expression.text) && ts.isIdentifier(node.name))
      staticNodes.push(node.name);
    node.forEachChild(findStatics);
  };
  if (!carriesContext && withStatics.size) scanFile(source, ctx, findStatics);
  const classNames = new Set(classNodes.flatMap(c => c.name ? [c.name.text] : []));
  const classTestNodes: Identifier[] = [];
  const findClassTests = (node: Node): void => {
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword &&
        ts.isIdentifier(node.right) && classNames.has(node.right.text))
      classTestNodes.push(node.right);
    node.forEachChild(findClassTests);
  };
  if (!carriesContext && classNames.size) scanFile(source, ctx, findClassTests);
  const hookTestNodes: Identifier[] = [];
  const findHookTests = (node: Node): void => {
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword &&
        ts.isIdentifier(node.right) && !classNames.has(node.right.text))
      hookTestNodes.push(node.right);
    node.forEachChild(findHookTests);
  };
  if (!carriesContext) scanFile(source, ctx, findHookTests);
  const classReadNodes: Identifier[] = [];
  for (const c of classNodes) {
    const own = c.name?.text;
    const findReads = (node: Node): void => {
      if (ts.isTypeNode(node)) return;
      if (ts.isIdentifier(node) && node.text === own) classReadNodes.push(node);
      node.forEachChild(findReads);
    };
    if (!carriesContext && own) c.members.forEach(findReads);
  }
  const staticTypeNodes: Node[] = [];
  const findLoopInvariants = (node: Node): void => {
    if (ts.isWhileStatement(node) || ts.isDoStatement(node) || ts.isForStatement(node)) {
      const names = [...new Set(loopInvariantTags(gate.file, node).flatMap(clauseRoots))];
      for (const id of loopBindings(node, names).values())
        if (!staticTypeNodes.includes(id)) staticTypeNodes.push(id);
    }
    node.forEachChild(findLoopInvariants);
  };
  scanFile(source, ctx, findLoopInvariants);
  for (const c of classNodes)
    for (const m of c.members)
      if (ts.isPropertyDeclaration(m) && !m.type && ts.isIdentifier(m.name) &&
          m.modifiers?.some((k) => k.kind === ts.SyntaxKind.StaticKeyword))
        staticTypeNodes.push(m.name);
  const contextualNodes: Node[] = [];
  const contextualClosures: Node[] = [];
  const findContextual = (node: Node): void => {
    if (ts.isParameterDeclaration(node) && !node.type && !node.dotDotDotToken && node.parent &&
        (ts.isArrowFunction(node.parent) || ts.isFunctionExpression(node.parent) ||
          (ts.isMethodDeclaration(node.parent) && ts.isObjectLiteralExpression(node.parent.parent))))
      contextualNodes.push(node.name);
    if ((ts.isArrowFunction(node) || ts.isFunctionExpression(node)) && !node.typeParameters?.length &&
        node.parameters.some(p => !p.type && !p.dotDotDotToken))
      contextualClosures.push(node);
    node.forEachChild(findContextual);
  };
  if (!carriesContext) scanFile(source, ctx, findContextual);
  const assignNodes: Node[] = [];
  const findAssign = (node: Node): void => {
    const assign = callableAssign(node);
    if (assign && !assign.call.typeArguments) assignNodes.push(node);
    node.forEachChild(findAssign);
  };
  if (!carriesContext) scanFile(source, ctx, findAssign);
  const inlined = new Set(enumNodes.filter(e => e.modifiers?.some(m => m.kind === ts.SyntaxKind.ConstKeyword))
    .map(e => e.name.text));
  const constEnumNodes: Node[] = [];
  const findConstEnumReads = (node: Node): void => {
    if ((ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) &&
        ts.isIdentifier(node.expression) && inlined.has(node.expression.text))
      constEnumNodes.push(node);
    node.forEachChild(findConstEnumReads);
  };
  if (inlined.size) scanFile(source, ctx, findConstEnumReads);
  const computedNodes: Node[] = [];
  const symbolNameNodes: Node[] = [];
  const keyTypeNodes: Node[] = [];
  const mappedNodes: Node[] = [];
  const localAlias = (reference: ts.TypeReferenceNode): TypeAliasDeclaration | null => {
    const typeName = reference.typeName;
    return ts.isIdentifier(typeName) ? aliasNodes.find(a => a.name.text === typeName.text) ?? null : null;
  };
  const computedAliases = new Set(aliasNodes.filter(a => computedAlias(a, localAlias)).map(a => a.name.text));
  const findComputed = (node: Node): void => {
    if (isTypeAlias(node) || ts.isInterfaceDeclaration(node)) return;
    if (ts.isTypeNode(node) && !ts.isExpressionWithTypeArguments(node) && (computedForm(node) !== null ||
        (ts.isMappedTypeNode(node) && isTransformingMappedNode(node)) ||
        (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName) && computedAliases.has(node.typeName.text) &&
          !enclosingBinders(node).includes(node.typeName.text)))) {
      computedNodes.push(node);
      return;
    }
    const isBlockRef = ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName) && blockNames.has(node.typeName.text);
    if ((ts.isTypeReferenceNode(node) && (ts.isQualifiedName(node.typeName)
        ? gate.namespaceMember(node.typeName) === undefined
        : !enclosingBinders(node).includes(node.typeName.text))) || isBlockRef)
      computedNodes.push(node);
    if (ts.isComputedPropertyName(node) && node.parent &&
        (ts.isPropertySignatureDeclaration(node.parent) || ts.isMethodSignatureDeclaration(node.parent) ||
          ts.isMethodDeclaration(node.parent) || ts.isPropertyAssignment(node.parent)))
      symbolNameNodes.push(node.expression);
    if (ts.isMappedTypeNode(node) && node.typeParameter.constraint) keyTypeNodes.push(node.typeParameter.constraint);
    if (ts.isMappedTypeNode(node) && node.typeParameter.constraint && ts.isTypeOperatorNode(node.typeParameter.constraint) &&
        node.typeParameter.constraint.operator === ts.SyntaxKind.KeyOfKeyword) mappedNodes.push(node);
    if (ts.isIndexSignatureDeclaration(node)) {
      const paramType = node.parameters[0]?.type;
      if (paramType) keyTypeNodes.push(paramType);
    }
    if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName) && !rooted.has(node.typeName.text))
      keyTypeNodes.push(...(node.typeArguments ?? []));
    node.forEachChild(findComputed);
  };
  if (!carriesContext) scanFile(source, ctx, findComputed);
  return {
    staticNodes, classTestNodes, hookTestNodes, classReadNodes, staticTypeNodes,
    contextualNodes, contextualClosures, assignNodes, constEnumNodes,
    computedNodes, symbolNameNodes, keyTypeNodes, mappedNodes,
  };
}

function recordBindingRead(source: SourceFile, gate: Gate, shadowing: ReadonlyMap<string, Identifier>,
    bindingNodes: readonly Identifier[], early: Identifier[],
    [start, end]: Span, [dStart, dEnd]: Span): void {
  const declared = shadowing.get(`${dStart}:${dEnd}`);
  const renamed = gate.renames.get(`${dStart}:${dEnd}`);
  if (!declared || renamed === undefined) return;
  const read = bindingNodes.find(n => n.getStart(source) === start && n.end === end);
  let declaration: Node | undefined = declared.parent;
  while (declaration && ts.isBindingElement(declaration)) declaration = declaration.parent?.parent;
  const initializer = declaration && ts.isVariableDeclaration(declaration) ? declaration.initializer : undefined;
  let literal: Node | undefined = initializer;
  while (literal && ts.isParenthesizedExpression(literal)) literal = literal.expression;
  const selfEntry = !!literal && (ts.isArrowFunction(literal) || ts.isFunctionExpression(literal));
  const inInitializer = !selfEntry && !!initializer && start >= initializer.getStart(source) && end <= initializer.end;
  const loop = declaration?.parent?.parent;
  const iterated = loop && (ts.isForOfStatement(loop) || ts.isForInStatement(loop)) ? loop.expression : undefined;
  const inHead = !!iterated && start >= iterated.getStart(source) && end <= iterated.end;
  const statement = declaration?.parent?.parent;
  const block = !!declaration && ts.isVariableDeclaration(declaration) && ts.isIdentifier(declaration.name) &&
    !!statement && ts.isVariableStatement(statement) && !!statement.parent && ts.isBlock(statement.parent);
  const hoisted = !!declaration && ts.isFunctionDeclaration(declaration);
  if (read && ((start < dStart && !block && !hoisted) || inInitializer || inHead)) early.push(read);
  gate.renames.set(`${start}:${end}`, renamed);
}

function firstDeclarationRoot(partitioned: PartitionedFile, bv: BindingValueScans,
    ops: OperationScans, ct: ClassAndTypeScans, builtinsAt: Node | undefined): Node | undefined {
  const lists: readonly (readonly Node[])[] = [
    partitioned.importNodes, partitioned.reexportNodes, bv.localNodes, bv.globalNodes,
    bv.globalValueNodes, bv.importMetaNodes,
  ];
  for (const list of lists) {
    const head = list[0];
    if (head !== undefined) return head;
  }
  if (builtinsAt !== undefined) return builtinsAt;
  if (bv.firstAsync !== undefined) return bv.firstAsync;
  const moreLists: readonly (readonly Node[])[] = [
    ops.keyNodes, partitioned.ambientNames, ct.staticNodes, ct.classTestNodes, ct.classReadNodes,
    ct.contextualNodes, ct.assignNodes, ct.hookTestNodes, ct.staticTypeNodes, ops.receiverNodes,
    partitioned.enumNodes, ct.computedNodes, ct.symbolNameNodes, ct.keyTypeNodes, ct.mappedNodes,
    bv.bindingNodes, ops.iterableNodes, ops.spreadNodes,
  ];
  for (const list of moreLists) {
    const head = list[0];
    if (head !== undefined) return head;
  }
  const restHead = ops.restTargets[0];
  if (restHead !== undefined) return restHead.node;
  const tailLists: readonly (readonly Node[])[] = [
    bv.privateNodes, ops.inKeyNodes, ops.receiverTargetNodes, ops.libraryNameNodes,
    ops.elementReadNodes, ops.elementWriteNodes, ops.memberWriteNodes, ops.memberReadNodes,
    ops.lengthReadNodes, ops.openReadNodes, ops.regexpNodes, ops.dispatchNodes, bv.blockNodes,
  ];
  for (const list of tailLists) {
    const head = list[0];
    if (head !== undefined) return head;
  }
  return undefined;
}

type WrittenPrecondition = {
  declaration: DeclarationIdentity;
  clauses: readonly string[];
  parameters: readonly string[] | null;
  invariants: ImportedInvariants;
};

function spansOf(gate: Gate, nodes: readonly Node[]): Span[] {
  const out: Span[] = [];
  for (const node of nodes) out.push(gate.span(node));
  return out;
}

function buildDeclarationRootRequests(source: SourceFile, gate: Gate,
    ctx: FileOmissions, partitioned: PartitionedFile, bv: BindingValueScans,
    members: ReadonlyMap<string, NamespaceMember>, first: Node, builtinsAt: Node | undefined): RootRequests {
  return {
    namespaceMembers: [...members.values()].map(m => ({ local: m.local, imported: m.imported,
      specifier: m.specifier, uses: m.uses.map(u => ({ span: gate.span(u.node), name: gate.span(u.name),
        value: u.value, callee: u.callee })) })),
    locals: spansOf(gate, bv.localNodes),
    globals: spansOf(gate, bv.globalNodes),
    globalValues: spansOf(gate, bv.globalValueNodes),
    importMeta: spansOf(gate, bv.importMetaNodes),
    ambient: spansOf(gate, partitioned.ambientNames),
    unread: unreadImportNames(source, ctx, partitioned.importNodes),
    omitted: ctx.omittedSpans,
    reexports: spansOf(gate, partitioned.reexportNodes),
    root: gate.span(first),
    ...(builtinsAt !== undefined ? { arrays: gate.span(builtinsAt) } : {}),
    ...(bv.firstAsync !== undefined ? { intrinsics: { span: gate.span(bv.firstAsync), names: [...bv.intrinsicNames] } } : {}),
  };
}

function buildDeclarationBindingRequests(gate: Gate, bv: BindingValueScans,
    ops: OperationScans, ct: ClassAndTypeScans): BindingRequests {
  return {
    symbolKeys: spansOf(gate, ops.keyNodes),
    staticReads: spansOf(gate, ct.staticNodes),
    classTests: spansOf(gate, [...ct.classTestNodes, ...ct.classReadNodes]),
    hookTests: spansOf(gate, ct.hookTestNodes),
    privateNames: spansOf(gate, bv.privateNodes),
    bindingReads: spansOf(gate, bv.bindingNodes),
  };
}

function buildDeclarationOperationRequests(gate: Gate, ops: OperationScans): OperationRequests {
  return {
    memberReceivers: spansOf(gate, ops.receiverNodes),
    iterables: spansOf(gate, ops.iterableNodes),
    spreads: spansOf(gate, ops.spreadNodes),
    inKeys: spansOf(gate, ops.inKeyNodes),
    receiverTargets: spansOf(gate, ops.receiverTargetNodes),
    libraryNames: spansOf(gate, ops.libraryNameNodes),
    libraryValues: spansOf(gate, ops.libraryValueNodes),
    elementReads: spansOf(gate, ops.elementReadNodes),
    elementWrites: spansOf(gate, ops.elementWriteNodes),
    memberWrites: spansOf(gate, ops.memberWriteNodes),
    memberReads: spansOf(gate, ops.memberReadNodes),
    lengthReads: spansOf(gate, ops.lengthReadNodes),
    subarrayCalls: spansOf(gate, ops.subarrayCallNodes),
    viewMethodCalls: spansOf(gate, ops.viewMethodCallNodes),
    openReads: spansOf(gate, ops.openReadNodes),
    regexps: spansOf(gate, ops.regexpNodes),
    dispatchCalls: spansOf(gate, ops.dispatchNodes),
    restTargets: ops.restTargets.map(({ node, index }) => ({ span: gate.span(node), index })),
  };
}

function buildDeclarationTypeRequests(gate: Gate, bv: BindingValueScans, ct: ClassAndTypeScans): TypeRequests {
  return {
    staticTypes: spansOf(gate, ct.staticTypeNodes),
    contextualParams: spansOf(gate, ct.contextualNodes),
    contextualClosures: spansOf(gate, ct.contextualClosures),
    assignCalls: spansOf(gate, ct.assignNodes),
    computed: spansOf(gate, ct.computedNodes),
    blockTypes: spansOf(gate, bv.blockNodes),
    symbolNames: spansOf(gate, ct.symbolNameNodes),
    keyTypes: spansOf(gate, ct.keyTypeNodes),
    mappedTypes: spansOf(gate, ct.mappedNodes),
  };
}

function buildDeclarationEnumRequests(gate: Gate, partitioned: PartitionedFile, ct: ClassAndTypeScans): EnumRequests {
  return {
    enums: spansOf(gate, partitioned.enumNodes),
    constEnumReads: spansOf(gate, ct.constEnumNodes),
  };
}

function buildDeclarationBindingAnswers(source: SourceFile, gate: Gate,
    bv: BindingValueScans, classTestKeys: ReadonlySet<string>, classReadKeys: ReadonlySet<string>,
    early: Identifier[]): BindingAnswers {
  return {
    symbolKey: ([start, end], symbol) => { gate.symbolKeys.set(`${start}:${end}`, symbol); },
    staticMember: ([start, end], cls) => { gate.staticReads.set(`${start}:${end}`, cls); },
    inheritedStatic: ([start, end]) => { gate.inheritedStatics.add(`${start}:${end}`); },
    classTest: ([start, end], cls) => {
      const key = `${start}:${end}`;
      if (classTestKeys.has(key)) gate.classTests.set(key, cls);
      if (classReadKeys.has(key)) gate.classReads.set(key, cls);
    },
    hookTest: ([start, end]) => { gate.hookTests.add(`${start}:${end}`); },
    importedClassTest: ([start, end]) => { gate.importedClassTests.add(`${start}:${end}`); },
    privateName: ([start, end], symbol) => { gate.privateKeys.set(`${start}:${end}`, symbol); },
    bindingRead: (readSpan, declSpan) =>
      recordBindingRead(source, gate, bv.shadowing, bv.bindingNodes, early, readSpan, declSpan),
  };
}

function buildDeclarationOperationAnswers(gate: Gate): OperationAnswers {
  return {
    iterable: ([start, end], intrinsic, symbol) => {
      gate.iterations.set(`${start}:${end}`, intrinsic);
      if (symbol !== null) gate.wellKnownIterator = symbol;
    },
    hostIn: ([start, end]) => { gate.hostIns.add(`${start}:${end}`); },
    methodTarget: ([start, end]) => { gate.methodTargets.add(`${start}:${end}`); },
    libraryName: ([start, end]) => { gate.libraryNames.add(`${start}:${end}`); },
    libraryValue: ([start, end]) => { gate.libraryValues.add(`${start}:${end}`); },
    globalTest: ([start, end]) => { gate.globalTests.add(`${start}:${end}`); },
    assertionCall: ([start, end]) => { gate.assertionCalls.add(`${start}:${end}`); },
    globalIntrinsic: ([start, end], name) => { gate.globalIntrinsics.set(`${start}:${end}`, name); },
    globalConstruct: ([start, end]) => { gate.globalConstructs.add(`${start}:${end}`); },
    globalRawTemplate: ([start, end]) => { gate.globalRawTemplates.add(`${start}:${end}`); },
    globalReceiverApply: ([start, end]) => { gate.globalReceiverApplies.add(`${start}:${end}`); },
    byteRead: ([start, end], intrinsic) => { gate.byteReads.set(`${start}:${end}`, intrinsic); },
    hostMember: ([start, end], intrinsic) => { gate.hostMembers.set(`${start}:${end}`, intrinsic); },
    hostElement: ([start, end]) => { gate.hostElements.add(`${start}:${end}`); },
    numberKey: ([start, end]) => { gate.numberKeys.add(`${start}:${end}`); },
    openRead: ([start, end], intrinsic) => { gate.openReads.set(`${start}:${end}`, intrinsic); },
    regexp: ([start, end], intrinsic) => { gate.regexps.set(`${start}:${end}`, intrinsic); },
    dispatch: ([start, end], intrinsic) => { gate.dispatches.set(`${start}:${end}`, intrinsic); },
    restSlice: ([start, end]) => { gate.slices.add(`${start}:${end}`); },
  };
}

function buildDeclarationTypeAnswers(source: SourceFile, gate: Gate,
    partitioned: PartitionedFile, bv: BindingValueScans): TypeAnswers {
  return {
    staticType: ([start, end], result) => { gate.staticTypes.set(`${start}:${end}`, result); },
    contextualParam: ([start, end], result) => { gate.contextualParams.set(`${start}:${end}`, result); },
    contextualBinders: ([start, end], result) => { gate.contextualBinders.set(`${start}:${end}`, result); },
    assignTypes: ([start, end], result) => { gate.assignTypes.set(`${start}:${end}`, result); },
    computedType: ([start, end], result) => { gate.computedTypes.set(`${start}:${end}`, result); },
    blockType: ([start, end], result) => { gate.blockTypes.set(`${start}:${end}`, result); },
    completion: ([start, end], result) => { gate.completions.set(`${start}:${end}`, result); },
    meaningless: ([start, end], positions) => { gate.meaninglessArguments.set(`${start}:${end}`, positions); },
    keyType: ([start, end], keys) => { gate.keyTypes.set(`${start}:${end}`, keys); },
    mappedType: ([start, end], members) => { gate.mappedMembers.set(`${start}:${end}`, members); },
    symbolName: ([start, end], result) => { gate.symbolNames.set(`${start}:${end}`, result); },
    library: ([start, end], library, local) => {
      const node = bv.globalNodes.find(n => n.getStart(source) === start && n.end === end);
      if (node) gate.libraryTypes.set(qualifiedSpelling(node), library);
      else if (library.k === "stated" && partitioned.importNodes.some(n => n.getStart(source) === start && n.end === end))
        gate.libraryTypes.set(local, library);
    },
    awaited: () => { gate.standardAwaited = true; },
    resolvable: () => { gate.standardResolvable = true; },
    awaitable: () => { gate.standardAwaitable = true; },
    within: () => { gate.standardWithin = true; },
    effects: () => { gate.standardEffects = true; },
    fresh: () => { gate.standardFresh = true; },
    safeInt: () => { gate.standardSafeInt = true; },
    dense: () => { gate.standardDense = true; },
    footprint: () => { gate.standardFootprint = true; },
    atMost: () => { gate.standardAtMost = true; },
    join: () => { gate.standardJoin = true; },
    effectArgPositions: ([start, end], positions) => { gate.effectArgPositions.set(`${start}:${end}`, positions); },
    effectCallback: ([start, end], result) => { gate.effectCallbacks.set(`${start}:${end}`, result); },
    associatedAlias: (name, identity) => {
      const alias = partitioned.aliasNodes.find(node => node.name.text === name &&
        node.getStart(source) === identity.span[0] && node.end === identity.span[1]);
      if (alias) gate.resolutionAliases.set(name, alias);
      else gate.fail(null, "an external associated-result alias requires retained symbol resolution");
    },
  };
}

function buildDeclarationEnumAnswers(gate: Gate): EnumAnswers {
  return {
    enumMember: ([start, end], value) => {
      for (const info of gate.enums.values())
        for (const m of info.members) if (m.span[0] === start && m.span[1] === end) m.value = value;
    },
    enumMemberRead: ([start, end], member) => { gate.enumMemberReads.set(`${start}:${end}`, member.join(":")); },
    importedEnum: (local, members, reverse) => { gate.importedEnums.set(local, { members, reverse }); },
    constEnumRead: ([start, end], value) => { gate.constEnumReads.set(`${start}:${end}`, value); },
  };
}

function buildDeclarationObservations(gate: Gate, written: WrittenPrecondition[],
    seen: ((diagnostic: SeenDiagnostic) => void) | undefined,
    familySelected: ((selection: ReadonlyMap<string, readonly TagValue[]>) => void) | undefined): DeclarationObservations {
  return {
    hostGuard: (local, entry, domain, field, tags) => {
      gate.hostGuards.set(local, { domain, field, tags, onUndefined: entry.onUndefined });
    },
    record: identity => { gate.recordKeys.add(definitionKey(identity)); },
    requires: (declaration, clauses, parameters, invariants) => {
      written.push({ declaration, clauses, parameters, invariants });
    },
    invariant: (declaration, clauses, representation) => {
      gate.invariants.set(definitionKey(declaration), { declaration, clauses, representation });
    },
    exactOptional: value => { gate.exactOptional = value; },
    ...(seen !== undefined ? { seen } : {}),
    ...(familySelected !== undefined ? { familySelected } : {}),
  };
}

function findDeclarationErrorNode(source: SourceFile, partitioned: PartitionedFile, bv: BindingValueScans,
    ops: OperationScans, ct: ClassAndTypeScans, memberNodes: readonly Node[],
    declared: Span, first: Node): Node {
  const candidates: readonly (readonly Node[])[] = [
    partitioned.importNodes, memberNodes, bv.localNodes, bv.globalNodes, bv.globalValueNodes,
    bv.importMetaNodes, bv.firstArray ? [bv.firstArray] : [], bv.firstAsync ? [bv.firstAsync] : [],
    ops.keyNodes, partitioned.ambientNames.map(topStatementOf), ct.staticNodes,
    ct.classTestNodes, ct.classReadNodes, ct.contextualNodes, ct.contextualClosures, ct.assignNodes,
    ops.receiverNodes, partitioned.enumNodes, ct.constEnumNodes, ct.computedNodes, ct.symbolNameNodes,
    ct.keyTypeNodes, bv.bindingNodes, bv.privateNodes, bv.blockNodes,
  ];
  for (const list of candidates) {
    for (const node of list) {
      if (node.getStart(source) === declared[0] && node.end === declared[1]) return node;
    }
  }
  return expressionAt(source, declared) ?? first;
}

function applyCollectedDeclarations(source: SourceFile, gate: Gate, partitioned: PartitionedFile,
    bv: BindingValueScans, first: Node, initialDeclarations: Ast["declarations"],
    early: readonly Identifier[], written: readonly WrittenPrecondition[]): Ast["declarations"] {
  let declarations = initialDeclarations;
  const firstEarly = early[0];
  if (firstEarly !== undefined)
    gate.fail(firstEarly, `a read of \`${firstEarly.text}\` before its declaration: JavaScript throws there (the temporal dead zone)`);
  gate.hostSymbols = new Set(declarations.symbols.flatMap((s, i) =>
    s.module.startsWith("typescript/lib/") && s.name !== "iterator" && s.name !== "hasInstance" ? [i] : []));
  gate.tagSymbols = new Set(declarations.symbols.flatMap((s, i) => isTagSymbol(s) ? [i] : []));
  for (const { declaration } of declarations.definitions)
    gate.typeIdentities.add(definitionKey(declaration));
  const defs = new Map<string, TypeDefinition>();
  for (const d of declarations.definitions) defs.set(definitionKey(d.declaration), d);
  gate.recordDefinitions = defs;
  if (written.length > 0)
    declarations = { ...declarations, values: declarations.values.map(v => {
      const w = written.find(w => definitionKey(w.declaration) === definitionKey(v.declaration));
      const at = partitioned.importNodes.find(n => n.getStart(source) === v.binding.span[0]) ?? first;
      return w === undefined ? v : { ...v, type: writtenImport(gate, v, w.clauses, w.parameters, w.invariants, at) };
    }) };
  for (const root of declarations.roots) {
    const identity = root.declaration;
    const definition = declarations.definitions.find(d =>
      d.declaration.module === identity.module && d.declaration.name === identity.name &&
      d.declaration.span[0] === identity.span[0] &&
      d.declaration.span[1] === identity.span[1]);
    if (!definition)
      return gate.fail(first, `type definition missing: ${identity.module}#${identity.name}`);
    const node = [...partitioned.importNodes, ...bv.localNodes, ...bv.globalNodes].find(n =>
      n.getStart(source) === root.binding.span[0]) ?? first;
    gate.registerDeclaredType(root.binding.local,
      definition.parameters.filter(p => !p.defaulted).length,
      definition.parameters.length, identity, node,
      definition.expression ?? gate.fail(first, `a root without an equation: ${identity.module}#${identity.name}`));
  }
  for (const definition of declarations.definitions)
    if (definition.expression)
      gate.registerEquation(definition.declaration, definition.parameters.length, definition.expression);
  return declarations;
}

function collectAndRegisterDeclarations(source: SourceFile, project: Project, gate: Gate,
    ctx: FileOmissions, partitioned: PartitionedFile, bv: BindingValueScans,
    ops: OperationScans, ct: ClassAndTypeScans,
    members: ReadonlyMap<string, NamespaceMember>, memberNodes: readonly Node[],
    resolutionFile: string, tsconfigPath: string | undefined,
    seen: ((diagnostic: SeenDiagnostic) => void) | undefined, location: string | null,
    family: { given?: (marker: string) => readonly TagValue[] | undefined;
      selected?: (selection: ReadonlyMap<string, readonly TagValue[]>) => void }): Ast["declarations"] {
  let declarations: Ast["declarations"] = { roots: [], definitions: [], values: [], symbols: [], applications: [] };
  const builtinsAt: Node | undefined = bv.firstArray ?? (location !== null || partitioned.importNodes.length ? source : undefined);
  const first = firstDeclarationRoot(partitioned, bv, ops, ct, builtinsAt);
  if (first !== undefined) {
    for (const node of partitioned.importNodes) {
      const clause = node.importClause;
      if (!clause || (!clause.name && !clause.namedBindings))
        gate.fail(node, "an import binding no name is outside the source fragment");
    }
    const classTestKeys = new Set(ct.classTestNodes.map(node => gate.span(node).join(":")));
    const classReadKeys = new Set(ct.classReadNodes.map(node => gate.span(node).join(":")));
    const early: Identifier[] = [];
    const written: WrittenPrecondition[] = [];
    const services: DeclarationServices = {
      input: { client: source, ...(tsconfigPath !== undefined ? { tsconfigPath } : {}) },
      policy: family.given !== undefined ? { familySelection: family.given } : {},
      rootsRequested: buildDeclarationRootRequests(source, gate, ctx, partitioned, bv, members, first, builtinsAt),
      bindingsRequested: buildDeclarationBindingRequests(gate, bv, ops, ct),
      operationsRequested: buildDeclarationOperationRequests(gate, ops),
      typesRequested: buildDeclarationTypeRequests(gate, bv, ct),
      enumsRequested: buildDeclarationEnumRequests(gate, partitioned, ct),
      bindingAnswers: buildDeclarationBindingAnswers(source, gate, bv, classTestKeys, classReadKeys, early),
      operationAnswers: buildDeclarationOperationAnswers(gate),
      typeAnswers: buildDeclarationTypeAnswers(source, gate, partitioned, bv),
      enumAnswers: buildDeclarationEnumAnswers(gate),
      observations: buildDeclarationObservations(gate, written, seen, family.selected),
    };
    try {
      declarations = collectDeclarationsFromServices(resolutionFile, services);
      gate.symbolIdentities = declarations.symbols;
    } catch (error) {
      const declared = declarationSpanOf(error);
      const at = declared
        ? findDeclarationErrorNode(source, partitioned, bv, ops, ct, memberNodes, declared, first)
        : first;
      const failure = toolFailureOf(error);
      if (failure) gate.toolFailure(at, failure, error);
      gate.fail(at, messageOf(error));
    }
    declarations = applyCollectedDeclarations(source, gate, partitioned, bv, first, declarations, early, written);
  }
  if (gate.exactOptional === undefined) {
    if (tsconfigPath !== undefined && location === null) {
      gate.exactOptional = exactOptionalOf(resolutionFile, tsconfigPath);
    } else {
      const options = project.compilerOptions;
      if ((options.strictNullChecks ?? options.strict) === true)
        gate.exactOptional = options.exactOptionalPropertyTypes === true;
    }
  }
  return declarations;
}

function lowerDeclarationsAndInit(source: SourceFile, checker: Checker, gate: Gate,
    ctx: FileOmissions, partitioned: PartitionedFile, members: ReadonlyMap<string, NamespaceMember>,
    initialDeclarations: Ast["declarations"], file: string, selfFile: string, text: string,
    carriesContext: boolean, tsconfigPath: string | undefined, location: string | null): Lowered {
  let declarations = initialDeclarations;
  const { fnNodes, fnConstNodes, enumNodes, initNodes, importNodes } = partitioned;
  const declared = carriesContext ? fnNodes.filter((s) => s.body) : fnNodes;
  if (location !== null)
    for (const s of declared)
      if (s.name && writesName(source, s.name.text))
        gate.fail(s.name, `a module whose code writes the binding of its function ${s.name.text}`);
  const absent: ModuleAst["absent"] = [];
  const leftOut = (s: FunctionDeclaration, reason: string): void => {
    absent.push({ name: s.name?.text ?? "", namePos: s.name ? gate.span(s.name) : gate.span(s), reason });
  };
  const leftOutConst = (c: CertifiableConstFunction, reason: string): void => {
    absent.push({ name: c.name.text, namePos: gate.span(c.name), reason });
  };
  for (const [name, reason] of ctx.moduleLeftOut.functions) {
    let foundFn: FunctionDeclaration | undefined;
    for (const st of source.statements) {
      if (isOmittedFunction(st, ctx) && st.name?.text === name) {
        foundFn = st;
        break;
      }
    }
    if (foundFn && foundFn.name)
      absent.push({ name, namePos: gate.span(foundFn.name), reason });
    else {
      let constFn: CertifiableConstFunction | undefined;
      for (const st of source.statements) {
        for (const c of omittedConstFunctionsOf(st, ctx)) {
          if (c.name.text === name) {
            constFn = c;
            break;
          }
        }
        if (constFn) break;
      }
      if (constFn) absent.push({ name, namePos: gate.span(constFn.name), reason });
    }
  }
  const initRefused = ctx.moduleLeftOut.init;
  if (initRefused !== null || ctx.moduleInitLeftOut.size > 0) {
    const bindsIn = (name: ts.BindingName, reason: string): void => {
      if (ts.isIdentifier(name)) absent.push({ name: name.text, namePos: gate.span(name), reason });
      else for (const e of name.elements) if (ts.isBindingElement(e) && e.name) bindsIn(e.name, reason);
    };
    for (const s of source.statements) {
      if (!isInitStatement(s, ctx.promotedConstFunctions)) continue;
      const stepReason = initRefused ?? ctx.moduleInitLeftOut.get(s);
      if (stepReason === undefined) continue;
      const reason = `the module's top-level code is left out: ${stepReason}`;
      if (ts.isVariableStatement(s)) for (const d of s.declarationList.declarations) bindsIn(d.name, reason);
      else if ((ts.isClassDeclaration(s) || ts.isEnumDeclaration(s)) && s.name)
        absent.push({ name: s.name.text, namePos: gate.span(s.name), reason });
      else if (ts.isExportAssignment(s)) absent.push({ name: "default", namePos: gate.span(s), reason });
    }
  }
  const overloadsOf = new Map<FunctionDeclaration, FunctionDeclaration[]>();
  const grouped: FunctionDeclaration[] = [];
  let pending: FunctionDeclaration[] = [];
  for (const s of declared) {
    const name = s.name?.text;
    if (pending.length && (pending[0]?.name?.text !== name || !name)) {
      grouped.push(...pending);
      pending = [];
    }
    if (!s.body && name !== undefined) pending.push(s);
    else {
      if (pending.length) overloadsOf.set(s, pending);
      pending = [];
      grouped.push(s);
    }
  }
  grouped.push(...pending);
  const lowerDecl = (s: FunctionDeclaration): FunctionAst[] => {
    const overloads = overloadsOf.get(s);
    return overloads ? gate.overloadedDecl(s, overloads) : [gate.functionDecl(s)];
  };
  type LoweredUnit = { scan: Node; leaveOut: (reason: string) => void; fns: FunctionAst[] };
  const initial: LoweredUnit[] = [];
  for (const s of grouped) {
    if (location === null) {
      initial.push({ scan: s, leaveOut: (r) => leftOut(s, r), fns: lowerDecl(s) });
    } else {
      try {
        initial.push({ scan: s, leaveOut: (r) => leftOut(s, r), fns: lowerDecl(s) });
      } catch (error) {
        passToolFailure(error);
        leftOut(s, messageOf(error));
      }
    }
  }
  for (const c of fnConstNodes) {
    if (location === null) {
      initial.push({ scan: c.fn, leaveOut: (r) => leftOutConst(c, r), fns: [gate.functionConstDecl(c.decl, c.name, c.fn)] });
    } else {
      try {
        initial.push({ scan: c.fn, leaveOut: (r) => leftOutConst(c, r), fns: [gate.functionConstDecl(c.decl, c.name, c.fn)] });
      } catch (error) {
        passToolFailure(error);
        leftOutConst(c, messageOf(error));
      }
    }
  }
  const absentNames = (): Set<string> => new Set(absent.flatMap((a) => a.name ? [a.name] : []));
  const local = (id: Identifier): string => gate.local(id);
  const firstNames = absentNames();
  let lowered = initial.filter(({ scan, leaveOut }) => {
    const read = readOf(scan, firstNames, local);
    if (read) leaveOut(gate.refusal(read, `a read of ${read.text}, a function of its module left out`));
    return !read;
  });
  for (let changed = lowered.length < initial.length; changed;) {
    const names = absentNames();
    const kept = lowered.filter(({ scan, leaveOut }) => {
      const read = readOf(scan, names, local);
      if (read) leaveOut(gate.refusal(read, `a read of ${read.text}, a function of its module left out`));
      return !read;
    });
    changed = kept.length < lowered.length;
    lowered = kept;
  }
  const parsed = lowered.flatMap(({ fns }) => fns);
  for (const e of enumNodes) gate.enumMembers(e.name.text);
  gate.markEarly(initNodes, new Map<FunctionDeclaration, number>());
  const init: Stmt[] = [];
  for (const s of initNodes) {
    if (ts.isClassDeclaration(s)) init.push(gate.classStmt(s));
    else if (ts.isEnumDeclaration(s)) init.push(...gate.enumStmt(s));
    else if (ts.isExportAssignment(s)) init.push({ k: "effect", pos: gate.span(s), e: gate.expr(s.expression) });
    else init.push(gate.stmt(s));
  }
  const leftNames = absentNames();
  for (const s of initNodes) {
    const read = readOf(s, leftNames, local);
    if (read) gate.fail(read, `the module's top-level code reads ${read.text}, a function of its module left out`);
  }
  if (location === null && parsed.length === 0 && init.length === 0) gate.fail(null, "no functions in file");
  if (gate.earlyDecls.size === 0)
    declarations = { ...declarations,
      values: declarations.values.filter(v => v.binding.local !== throwUninitializedName) };
  const sourceSha256 = createHash("sha256").update(text).digest("hex");
  const root = tsconfigPath ? (tsconfigPath.endsWith(".json") ? dirname(resolve(tsconfigPath)) : resolve(tsconfigPath))
    : null;
  const importedFrom = importedModules(importNodes, members, checker, declarations.values, root);
  const selfParts = renameSelfParts({ declarations, init, functions: parsed }, selfFile, file);
  const exportedBindings = [...partitioned.exportedBindings].sort();
  const ast: Ast = { file, sourceSha256, declarations: selfParts.declarations, functions: selfParts.functions,
    init: selfParts.init, omittedMentions: [...ctx.omittedMentions].sort(), exportedBindings, modules: [] };
  const module: ModuleAst | null = location === null ? null : renamedModule({ location, sourceSha256,
    declarations, init, functions: parsed, absent, exportedBindings }, selfFile, location);
  if (deferredInAst(ast) || (module !== null && deferredInModule(module)))
    gate.fail(null, "a mapped type's value names its key, over a named type read before its definitions were complete");
  return { ast, module, imported: importedFrom };
}

function lowerFile(file: string, carriesContext: boolean,
  tsconfigPath: string | undefined, resolutionFile: string,
  seen: ((diagnostic: SeenDiagnostic) => void) | undefined, location: string | null,
  family: { given?: (marker: string) => readonly TagValue[] | undefined;
    selected?: (selection: ReadonlyMap<string, readonly TagValue[]>) => void },
  omitted: ReadonlySet<string> = new Set<string>(), moduleLeftOut: ModuleLeftOut = noneLeftOut): Lowered {
  const absolute = resolve(file);
  const text = readText(absolute);
  // An imported module's lowering reads its project rooted at the module.
  const { file: source, checker, project } = openFile(absolute, text, location !== null ? tsconfigPath : undefined);
  const gate = new Gate(source);
  const ctx = buildFileOmissions(source, gate, location, omitted, moduleLeftOut);
  const members = namespaceMembers(source, checker, (node, message) => gate.fail(node, message),
    (find) => scanFile(source, ctx, find));
  gate.namespaceUses = memberUses(members, source);
  const memberNodes = [...gate.namespaceUses.values()].map(({ use }) => use.node);
  const partitioned = partitionFileStatements(source, checker, gate, ctx, carriesContext);
  const bv = scanBindingsAndValues(source, gate, ctx, partitioned, carriesContext);
  const ops = scanOperations(source, ctx, carriesContext);
  const ct = scanClassesAndTypes(source, gate, ctx, partitioned, bv.rooted, bv.blockNames, carriesContext);
  const declarations = collectAndRegisterDeclarations(source, project, gate, ctx, partitioned, bv, ops, ct,
    members, memberNodes, resolutionFile, tsconfigPath, seen, location, family);
  return lowerDeclarationsAndInit(source, checker, gate, ctx, partitioned, members, declarations,
    file, resolve(resolutionFile), text, carriesContext, tsconfigPath, location);
}

/** The program modules a file imports values from: each named or default
 * value import or namespace value read that TypeScript binds to a declaration
 * in a source file of the program, outside the standard library, the tool's own declarations,
 * declaration files and installed packages, with the module identity the
 * declaration document gives it. Every such binding resolves to its origin
 * (`resolveRead`, `Claims/Imports.lean`), whatever value it holds. */
function importedModules(importNodes: ImportDeclaration[], members: ReadonlyMap<string, NamespaceMember>, checker: Checker,
    values: Ast["declarations"]["values"], root: string | null): ImportedModule[] {
  // Each value import's local name: a named import's, and a default
  // import's, which binds the module's `default` export.
  const direct = importNodes.flatMap((node) => {
    const bindings = node.importClause?.namedBindings;
    const clause = node.importClause;
    const typeOnly = !!clause && clause.phaseModifier === ts.SyntaxKind.TypeKeyword;
    if (typeOnly || !clause) return [];
    const named = !bindings || !ts.isNamedImports(bindings) ? []
      : bindings.elements.filter((e) => !e.isTypeOnly).map((e) => e.name);
    return clause.name ? [clause.name, ...named] : named;
  });
  const bindings = [
    ...direct.map((at) => ({ local: at.text, at })),
    ...[...members.values()].flatMap((member) => {
      const use = member.uses.find((use) => use.value);
      return use ? [{ local: member.local, at: use.name }] : [];
    }),
  ];
  if (bindings.length === 0) return [];
  const symbols = checker.getSymbolAtLocation(bindings.map((binding) => binding.at));
  return bindings.flatMap((binding, i) => {
    const value = values.find((v) => v.binding.local === binding.local);
    if (!value) return [];
    const location = value.declaration.module;
    if (location.startsWith("typescript/lib/") || location.startsWith("tscert/")) return [];
    if (root !== null) {
      const absolute = resolve(root, location);
      return /\.[cm]?ts$/.test(absolute) && !/\.d\.[cm]?ts$/.test(absolute) && !absolute.split("/").includes("node_modules")
        ? [{ absolute, location }] : [];
    }
    const symbol = symbols[i];
    if (!symbol) return [];
    const target = symbol.flags & SymbolFlags.Alias ? checker.getAliasedSymbol(symbol) : symbol;
    const declaration = target.declarations[0]?.resolve();
    if (!declaration) return [];
    const source = declaration.getSourceFile();
    if (source.isDeclarationFile || source.fileName.split("/").includes("node_modules")) return [];
    return [{ absolute: source.fileName, location }];
  });
}


/** An imported function's signature with its precondition
 * (`precondition`) and the type invariants of its parameters' and
 * result's types (`typeInvariants`) stated by every form, its parameters'
 * types read from its plain form; refused at `at` where its declaration
 * admits no precondition or its signature is not one function's; the
 * signature as read where it states neither. */
function writtenImport(gate: Gate, value: ValueRoot, clauses: readonly string[],
    parameters: readonly string[] | null, invariants: ImportedInvariants,
    at: Node | undefined): Modifies<{ values: "any"; spines: "grow" }, TypeTerm> {
  const what = `${value.declaration.module}#${value.declaration.name}`;
  if (parameters === null && clauses.length > 0)
    return gate.fail(at ?? null, `an imported precondition (\`@requires\`) on an async function, one with a rest parameter or one whose parameters are not named: ${what}`);
  const valueType = value.type;
  const forms: Extract<TypeTerm, { k: "function" }>[] = [];
  if (valueType.k === "function") forms.push(valueType);
  else if (valueType.k === "intersection") {
    for (const p of valueType.parts) if (p.k === "function") forms.push(p);
  }
  let plain: Extract<TypeTerm, { k: "function" }> | undefined;
  for (const f of forms) if (f.effect.promise === null) { plain = f; break; }
  const one = plain !== undefined && !(valueType.k === "intersection" && forms.length !== valueType.parts.length);
  const receiver = invariants.receiver;
  const types: (TypeTerm | undefined)[] = [];
  if (plain !== undefined) {
    if (receiver) types.push(plain.receiver ?? undefined);
    for (const p of plain.params) types.push(p);
  }
  // The invariants of the record types its parameters and result name, read
  // as its own module's unit reads them (`typeInvariants`).
  let contract: { pre: IndexFact[]; ensures: IndexFact[] } | string = { pre: [], ensures: [] };
  if (one && plain !== undefined) {
    const invParams: { type: TypeTerm | undefined; kept: boolean }[] = [];
    for (let i = 0; i < invariants.params.length; i++) {
      const read = invariants.params[i] ?? false;
      invParams.push({ type: read ? types[i] : undefined, kept: read && (invariants.kept[i] ?? false) });
    }
    contract = statements.typeInvariants(gate, invParams, receiver, invariants.result ? plain.result : undefined);
  }
  if (typeof contract === "string") return gate.fail(at ?? null, `${contract}: ${what}`);
  if (clauses.length === 0 && invariants.ensures.length === 0 && contract.pre.length === 0 && contract.ensures.length === 0) return valueType;
  if (!one || plain === undefined)
    return gate.fail(at ?? null, `an imported precondition (\`@requires\`) on a function whose signature is not one function's: ${what}`);
  if (parameters !== null && types.length !== parameters.length)
    return gate.fail(at ?? null, `an imported precondition (\`@requires\`) whose signature's parameters are not its declaration's: ${what}`);
  let written: IndexFact[] | string = [];
  if (parameters !== null) {
    const reqParams: { name: string; type: TypeTerm | undefined }[] = [];
    for (let i = 0; i < parameters.length; i++) {
      const name = parameters[i];
      if (name !== undefined) reqParams.push({ name, type: types[i] });
    }
    written = statements.precondition(gate, clauses, reqParams, receiver);
  }
  if (typeof written === "string") return gate.fail(at ?? null, `${written}: ${what}`);
  const pre = [...written, ...contract.pre];
  const postNames = invariants.ensuresParameters;
  if (invariants.ensures.length > 0 && (postNames === null || postNames.length !== types.length))
    return gate.fail(at ?? null, `an imported postcondition (\`@ensures\`) requires synchronous named non-rest parameters: ${what}`);
  let post: IndexFact[] | string = [];
  if (postNames !== null && invariants.ensures.length > 0) {
    const postParams: { name: string; type: TypeTerm | undefined; kept: boolean }[] = [];
    for (let i = 0; i < postNames.length; i++) {
      const name = postNames[i];
      if (name !== undefined) postParams.push({ name, type: types[i], kept: invariants.kept[i] ?? false });
    }
    post = statements.postcondition(gate, invariants.ensures, clauses, postParams, receiver, plain.result);
  }
  if (typeof post === "string") return gate.fail(at ?? null, `${post}: ${what}`);
  const ensures = [...contract.ensures, ...post];
  if (valueType.k === "function") return { ...valueType, effect: withConditions(valueType.effect, pre, ensures) };
  const parts: TypeTerm[] = [];
  for (const f of forms) parts.push({ ...f, effect: withConditions(f.effect, pre, ensures) });
  return { k: "intersection", parts, span: valueType.span };
}
