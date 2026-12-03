/** The type applications written in source syntax, each with the scope it
 * is written in (SOURCE-CONTRACTS.md, "Written applications"). An
 * application `D<σ⃗>` obliges each argument, completed with the defaults, to
 * meet its parameter's bound under the scope's assumptions, whatever term a
 * reader states for the type it is written in: the obligations are read
 * from the syntax here, never from a denotation. */
import type { MergedParameter } from "./type-probe.mts";
import * as ts from "typescript/unstable/ast";
import type { Node, TypeNode } from "typescript/unstable/ast";
import type { Span } from "./span.mts";
import type { SourceTypeParameter, TypeTerm, WrittenApplication } from "./declaration-types.mts";
import { isAmbientClass, typeParts } from "./type-term.mts";
import { childOf, childrenOf, nameOf, isTypeAlias } from "./syntax.mts";
import { messageOf } from "./thrown.mts";

/** What a name or a selection denotes, as TypeScript's checker has it: one
 * symbol's declarations (an overload set's, an accessor pair's, a merged
 * entity's), and the symbols its type exposes as members: a class's
 * instance and static members, each its own symbol; a module's or a
 * namespace's exports, `export =` and a default export included. */
export type Entity = {
  declarations: readonly Node[];
  members: () => readonly Entity[];
  /** A value the language defines, `undefined` or `globalThis`, which no
   * declaration states. */
  intrinsic?: true;
  /** A type name the overlay of library types states (`library-types.mts`),
   * whose declarations are not read. */
  stated?: true;
};

/** What the sweep needs from the declaration graph. */
export type SweepContext = {
  /** The declarations TypeScript binds a written name to (empty when it
   * binds none). */
  declarationsOf: (name: ts.Identifier) => readonly Node[];
  /** The symbol a written name denotes, aliases (re-exports, renames,
   * type-only imports, `export =`) followed to their target; null where it
   * denotes none. */
  resolve: (name: ts.Identifier) => Entity | null;
  /** The type declaration a written name denotes, with its merged parts
   * (the first part identifies it), when it denotes an alias, an interface
   * or a class outside the standard library, or a library type with a
   * bounded parameter; null for any other name. */
  declaration: (name: ts.Identifier) => readonly Node[] | null;
  /** Whether `node` is in the standard library, whose declarations are not
   * swept. */
  library: (node: Node) => boolean;
  /** The term of `node` read where it is written, a type parameter read as
   * `binder` names it (undefined for one not in scope). */
  read: (node: TypeNode, binder: (declaration: ts.TypeParameterDeclaration) => string | undefined) => TypeTerm;
  /** The kinds of the parameters of the declaration a written name applies
   * (`parameterKinds`): no argument is read at one without type meaning,
   * whose bound the declaration's meaning reads no assumption of. */
  meaningless: (name: ts.Identifier) => readonly ParameterKind[];
  /** The reader of a declaration's bounds and defaults at the application
   * `use`: its type parameters read as the arguments' terms, a computed form
   * naming them as TypeScript computes it at `use` (`type-probe.mts`); a
   * bound of an external declaration read as its type-level wildcard
   * (`wildcardReadings`) where `bound` says so. */
  instantiate: (declaration: Node, args: readonly TypeTerm[], use: Node) => (node: TypeNode, bound?: boolean) => TypeTerm;
  /** A declaration's type parameters by position, its merged declarations
   * together: each one's bound and default from a declaration stating it. */
  parameters: (declaration: Node) => readonly MergedParameter[];
  /** The application's arguments, the written ones completed with the
   * defaults at them; the one completion every reader of an application
   * shares; a type declared in a block takes its captured arguments from
   * `captured`. */
  complete: (declaration: Node, written: readonly TypeTerm[], use: Node, what: string,
    captured: (parameter: ts.TypeParameterDeclaration) => TypeTerm) => TypeTerm[];
  /** The written reference's edge to the declaration it names. */
  reference: (name: ts.Identifier, args: readonly TypeNode[]) => WrittenApplication["reference"];
  /** The declarations a member selection depends on: the top-level
   * declarations holding the members of `object`'s type at `key`'s literal
   * keys, or at every key where `key` is null or not a union of literals. */
  members: (object: TypeNode, key: TypeNode | null) => readonly Entity[];
  /** The module a specifier names; null where none. */
  moduleOf: (specifier: ts.StringLiteral) => Entity | null;
  /** The module a file is, as identities name it. */
  module: (file: ts.SourceFile) => string;
  /** The client file, whose spans the verifier reports. */
  client: ts.SourceFile;
  /** Whether a class member is read: a host class's are its view's
   * (COMPILER-API.md, reading rule 4). */
  admits?: (member: Entity) => boolean;
  /** Whether a type parameter belongs to a declaration whose bounds or
   * generic signature are instantiated per concrete application/call site
   * (computed-bound type or computed generic function). */
  isComputedParam?: (parameter: ts.TypeParameterDeclaration) => boolean;
  /** Whether a type declaration has computed parameter bounds that are checked
   * at concrete instantiations rather than with open binders. */
  hasComputedBounds?: (declaration: Node) => boolean;
};

/** Payloads registered by `sweepError`, weakly keyed by the error identity. */
const sweepErrorSpans = new WeakMap<object, Span | null>();

/** A written application whose obligation cannot be stated: refused where
 * it is written, at `span` in the client file, or null elsewhere. */
export class SweepError extends Error {
  readonly span: Span | null;
  constructor(span: Span | null, message: string, cause?: unknown) {
    super(message, cause === undefined ? undefined : { cause });
    this.span = span;
  }
}

function sweepError(span: Span | null, message: string, cause?: unknown): SweepError {
  const error = new SweepError(span, message, cause);
  sweepErrorSpans.set(error, span);
  return error;
}

/** The span registered by `sweepError`, or undefined for any other value. */
export function sweepErrorSpanOf(thrown: unknown): Span | null | undefined {
  return thrown !== null && typeof thrown === "object" ? sweepErrorSpans.get(thrown) : undefined;
}

/** A binder in force: its fresh name and the term of its assumption, read
 * in its group's scope, or null for none. */
type Binder = { node: Node; name: string; bound: () => TypeTerm | null };
type Env = {
  names: Map<Node, string>;
  levels: Binder[][];
  inferBinders: Set<Node>;
  computedBinders: Set<Node>;
};

/** Every written application in `roots` and in the declarations they reach
 * by name (`typeof` included), each user declaration once with all its
 * merged parts; standard library declarations are not swept. An
 * application is listed when its target has a bounded parameter: any other
 * obliges each argument to meet `top`, which every type does. A function
 * body or an initializer is swept only in the client file. */
export function writtenApplications(context: SweepContext, roots: readonly Node[]): WrittenApplication[] {
  const found: WrittenApplication[] = [];
  const listed = new Set<Node>();
  const swept = new Set<Node>();
  const queue: Node[] = [];
  // Each declaration reached is swept itself (a member, a property, a
  // method, a variable's declarator, a type), its annotations and type
  // syntax, with the binders of its enclosing declarations in scope
  // (`enclosing`); a module or a namespace contributes nothing by itself,
  // only the members a further step selects. The client file's code is
  // swept as a root; its interfaces and aliases, and their members, where
  // something reaches them.
  const reach = (entities: readonly Entity[], use: Node): void => {
    for (const entity of entities) {
      const determined = determining(entity);
      // Its type is its written annotations: one inferred from its code is
      // not read.
      if (determined.inferred !== undefined) {
        const at = determined.inferred;
        if (!at)
          throw refusal(use, "a member the checker synthesises without a declaration and with no origin found: " +
            "no annotation states its type");
        const file = at.getSourceFile();
        throw refusal(use, `the type of ${at.getText(file).split("\n")[0]} in ${site(at)} is inferred from ` +
          "its code, which no annotation states: a contract read through an unannotated declaration is refused");
      }
      for (const part of determined.nodes)
        if (!swept.has(part)) {
          swept.add(part);
          queue.push(part);
        }
    }
  };
  // The written annotations that determine an entity's exposed type
  // (SOURCE-CONTRACTS.md, types stated by annotations): the union over its
  // declarations, each by its kind, with an overload set's and an accessor
  // pair's declarations taken together, and the members its type exposes;
  // the declaration whose type is inferred where there are none.
  type Determined = { nodes: Node[]; inferred?: never } | { inferred: Node | null };
  const all = (parts: readonly Determined[]): Determined => {
    const nodes: Node[] = [];
    for (const part of parts) {
      if (part.inferred !== undefined) return part;
      nodes.push(...part.nodes);
    }
    return { nodes };
  };
  const seen = new Set<Node>();
  const determining = (entity: Entity): Determined => {
    // An entity has declarations: one the checker synthesised without one
    // has no origin found, and its type no annotation states.
    if (entity.intrinsic || entity.stated) return { nodes: [] };
    if (!entity.declarations.length) return { inferred: null };
    const declarations = entity.declarations.filter(d => !context.library(d) &&
      (d.getSourceFile() !== context.client || withinTypeDeclaration(d)));
    const [first] = entity.declarations;
    if (first && seen.has(first)) return { nodes: [] };
    if (first) seen.add(first);
    const parts: Determined[] = [];
    // An overload set: its signatures; an implementation beside them adds
    // only a constructor's parameter properties.
    const hasBody = (d: Node): boolean =>
      (ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d) || ts.isConstructorDeclaration(d) ||
        ts.isFunctionExpression(d) || ts.isArrowFunction(d) ||
        ts.isGetAccessorDeclaration(d) || ts.isSetAccessorDeclaration(d)) && d.body !== undefined;
    const functions: Node[] = [];
    for (const d of declarations) if (isFunctionLike(d)) functions.push(d);
    let hasSignature = false;
    for (const d of functions) if (!hasBody(d)) { hasSignature = true; break; }
    for (const d of functions) {
      if (hasSignature && hasBody(d)) {
        if (ts.isConstructorDeclaration(d)) parts.push(parameterProperties(d));
        continue;
      }
      parts.push(signature(d));
    }
    // An accessor pair: the getter's result or the setter's parameter.
    const accessors: Node[] = [];
    for (const d of declarations)
      if (ts.isGetAccessorDeclaration(d) || ts.isSetAccessorDeclaration(d)) accessors.push(d);
    if (accessors.length) {
      const typed: Node[] = [];
      for (const a of accessors) {
        const t = ts.isGetAccessorDeclaration(a) ? a.type
          : ts.isSetAccessorDeclaration(a) ? a.parameters.at(0)?.type : undefined;
        if (t !== undefined) typed.push(t);
      }
      const [firstAccessor] = accessors;
      if (typed.length) parts.push({ nodes: typed });
      else parts.push({ inferred: firstAccessor ?? first ?? at(entity) });
    }
    for (const d of declarations)
      if (!isFunctionLike(d) && !ts.isGetAccessorDeclaration(d) && !ts.isSetAccessorDeclaration(d)) parts.push(single(d));
    // Computed member names name entities of their own.
    for (const d of declarations) {
      const name = nameOf(d);
      if (name && ts.isComputedPropertyName(name)) parts.push({ nodes: [name] });
    }
    // A class's, a namespace's or a module's members, each by its symbol;
    // a class member under a computed name, which the checker binds late,
    // by its declaration.
    if (entity.declarations.some(d => ts.isClassDeclaration(d) || ts.isClassExpression(d) || ts.isModuleDeclaration(d) ||
        ts.isSourceFile(d))) {
      for (const m of entity.members())
        if (context.admits?.(m) ?? true) parts.push(determining(m));
    }
    for (const d of declarations)
      if (ts.isClassDeclaration(d) || ts.isClassExpression(d))
        for (const member of d.members) {
          const name = nameOf(member);
          if (name && ts.isComputedPropertyName(name)) parts.push(determining({ declarations: [member], members: () => [] }));
        }
    return all(parts);
  };
  const at = (entity: Entity): Node => {
    const [d0] = entity.declarations;
    return d0 ?? context.client;
  };
  // One declaration's written annotations, by its kind.
  const single = (d: Node): Determined => {
    const none: Determined = { nodes: [] };
    // A type's declaration is type syntax throughout; a type parameter's
    // bound is its owner's.
    if (ts.isInterfaceDeclaration(d) || isTypeAlias(d) || ts.isTypeParameterDeclaration(d) ||
        ts.isIndexSignatureDeclaration(d))
      return { nodes: [d] };
    // An enum member's type is its value; a namespace or a module is its
    // members.
    if (ts.isEnumDeclaration(d) || ts.isEnumMember(d) || ts.isModuleDeclaration(d) || ts.isSourceFile(d)) return none;
    // A class: its type parameters and heritage, its members each by its
    // symbol.
    if (ts.isClassDeclaration(d) || ts.isClassExpression(d))
      return { nodes: [...(d.typeParameters ?? []), ...(d.heritageClauses ?? [])] };
    // A variable or a binding element: its own annotation, or its enclosing
    // pattern's; a `const` initialized by a literal naming nothing, each
    // default on the way literal too.
    if (ts.isVariableDeclaration(d) || ts.isBindingElement(d) || ts.isParameterDeclaration(d)) {
      let at: Node | undefined = d;
      let defaults = true;
      while (at && ts.isBindingElement(at)) {
        if (at.initializer && !literal(at.initializer)) defaults = false;
        at = at.parent?.parent;
      }
      if (at && (ts.isVariableDeclaration(at) || ts.isParameterDeclaration(at)) && at.type) return { nodes: [at.type] };
      if (defaults && at && ts.isVariableDeclaration(at) && at.initializer && constant(at)) {
        if (literal(at.initializer)) return none;
        // A `const` the table determines by its value: a function with its
        // annotations, an object literal of such, an assertion.
        if (at === d) return value(at.initializer, d);
      }
      return { inferred: d };
    }
    if (ts.isPropertyDeclaration(d) || ts.isPropertySignatureDeclaration(d)) {
      if (d.type) return { nodes: [d.type] };
      // An untyped non-static field of an ambient class (including `private`
      // fields emitted without a type annotation in `.d.ts` files) has no
      // initializer and is read as readonly `unknown` by `classInstance`,
      // never through TypeScript's inference.
      if (ts.isPropertyDeclaration(d) && !d.initializer &&
          !d.modifiers?.some(m => m.kind === ts.SyntaxKind.StaticKeyword) &&
          d.parent && ts.isClassDeclaration(d.parent) && isAmbientClass(d.parent))
        return none;
      return { inferred: d };
    }
    // A property assignment or a default export: the annotations of its
    // value.
    if (ts.isPropertyAssignment(d)) return value(d.initializer, d);
    if (ts.isExportAssignment(d)) return value(d.expression, d);
    return { inferred: d };
  };
  const signature = (d: Node): Determined => {
    const parameters = childrenOf(d, "parameters");
    const typed = ts.isConstructorDeclaration(d) || childOf(d, "type") !== undefined;
    if (!typed || !parameters.every(p => ts.isParameterDeclaration(p) && !!p.type)) return { inferred: d };
    return { nodes: [d] };
  };
  // A constructor implementation's parameter properties, members of its
  // instances whatever its overloads.
  const parameterProperties = (d: ts.ConstructorDeclaration): Determined => {
    const items: Determined[] = [];
    for (const p of d.parameters) {
      if (!childrenOf(p, "modifiers").length) continue;
      items.push(p.type ? { nodes: [p.type] } : { inferred: p });
    }
    return all(items);
  };
  // A property's value: a literal naming nothing; a function's signature;
  // an object literal's properties, each by its kind; an assertion's type.
  const value = (e: Node, d: Node): Determined => {
    if (literal(e)) return { nodes: [] };
    if (ts.isParenthesizedExpression(e)) return value(e.expression, d);
    if (ts.isFunctionExpression(e) || ts.isArrowFunction(e)) return signature(e);
    if (ts.isAsExpression(e) || ts.isTypeAssertion(e)) return { nodes: [e.type] };
    if (ts.isObjectLiteralExpression(e)) {
      const items: Determined[] = [];
      for (const p of e.properties) items.push(determining({ declarations: [p, ...pairOf(p)], members: () => [] }));
      return all(items);
    }
    return { inferred: d };
  };
  const fresh = (node: ts.TypeParameterDeclaration, suffix = ""): string => {
    const file = node.getSourceFile();
    return `${node.name.text}@${context.module(file)}:${node.getStart(file)}${suffix}`;
  };
  const resolve = (env: Env) => (declaration: ts.TypeParameterDeclaration): string | undefined =>
    env.names.get(declaration);
  // A binder group: all its names are in scope in all its bounds.
  const group = (env: Env, parameters: readonly ts.TypeParameterDeclaration[], isInfer = false): Env => {
    const names = new Map(env.names);
    const inferBinders = isInfer ? new Set<Node>([...env.inferBinders, ...parameters]) : env.inferBinders;
    const computedBinders = new Set<Node>(env.computedBinders);
    for (const p of parameters) {
      names.set(p, fresh(p));
      if (!isInfer && context.isComputedParam?.(p)) computedBinders.add(p);
    }
    const inner: Env = { names, levels: env.levels, inferBinders, computedBinders };
    const level: Binder[] = [];
    for (const p of parameters) {
      const name = names.get(p) ?? fresh(p);
      level.push({ node: p, name, bound: () => p.constraint ? context.read(p.constraint, resolve(inner)) : null });
    }
    return { names, levels: [...env.levels, level], inferBinders, computedBinders };
  };
  const usesBinderIn = (node: Node, set: Set<Node>, includeInferNodes: boolean): boolean => {
    if (includeInferNodes && ts.isInferTypeNode(node)) return true;
    if (ts.isIdentifier(node) && context.declarationsOf(node).some(d => set.has(d))) return true;
    return node.forEachChild(child => usesBinderIn(child, set, includeInferNodes) || undefined) ?? false;
  };
  const usesAnyBinder = (node: Node, env: Env): boolean => {
    if (ts.isInferTypeNode(node)) return true;
    if (ts.isIdentifier(node) && context.declarationsOf(node).some(d => env.names.has(d))) return true;
    return node.forEachChild(child => usesAnyBinder(child, env) || undefined) ?? false;
  };
  const site = (node: Node): string => {
    let at: Node | undefined = node;
    while (at && !(isTypeAlias(at) || ts.isInterfaceDeclaration(at) || ts.isClassDeclaration(at) ||
        ts.isFunctionDeclaration(at) || ts.isVariableDeclaration(at)))
      at = at.parent;
    const declaration = at;
    const written = declaration && (isTypeAlias(declaration) || ts.isInterfaceDeclaration(declaration) ||
      ts.isClassDeclaration(declaration) || ts.isFunctionDeclaration(declaration) || ts.isVariableDeclaration(declaration))
      ? declaration.name : undefined;
    const name = written && ts.isIdentifier(written) ? written.text : "the module";
    return `${context.module(node.getSourceFile())}#${name}`;
  };
  // The application `name<args>` written at `node`.
  const application = (node: Node, name: ts.Identifier, args: readonly TypeNode[], env: Env): void => {
    const target = context.declaration(name);
    if (!target) return;
    const entity = context.resolve(name);
    if (entity) reach([entity], node);
    if (listed.has(node)) return;
    listed.add(node);
    const first = target.find(t => childParameters(t).length);
    const parameters = first ? context.parameters(first) : [];
    if (!first || !parameters.some(p => p.constraint)) return;
    // Applications in `infer` patterns or referencing `infer` / computed-bound
    // binders, or targeting a computed-bound declaration with open binders,
    // are checked at each concrete instantiation rather than uninstantiated.
    if (args.some(arg => usesBinderIn(arg, env.inferBinders, true) || usesBinderIn(arg, env.computedBinders, false)))
      return;
    if (context.hasComputedBounds?.(first) && args.some(arg => usesAnyBinder(arg, env)))
      return;
    const read = resolve(env);
    const file = node.getSourceFile();
    const span: Span | null = file === context.client ? [node.getStart(file), node.end] : null;
    try {
      // Each argument, written or the default at the earlier ones; each
      // bound at all of them.
      const positions = context.meaningless(name);
      const written: TypeTerm[] = [];
      for (let idx = 0; idx < args.length; idx++) {
        const arg = args[idx];
        if (!arg) continue;
        const kind = positions[idx] ?? "meaning";
        const readArg = (): TypeTerm => ts.isInferTypeNode(arg)
          ? { k: "binder", name: env.names.get(arg.typeParameter) ?? fresh(arg.typeParameter), span: spanOf(arg) }
          : context.read(arg, read);
        if (kind === "meaning") { written.push(readArg()); continue; }
        const never: TypeTerm = { k: "atom", name: "never", span: spanOf(arg) };
        if (kind === "none") { written.push(never); continue; }
        const term = readArg();
        const variable = ts.isTypeReferenceNode(arg) && ts.isIdentifier(arg.typeName) && !arg.typeArguments?.length &&
          (term.k === "binder" || term.k === "parameter");
        if (!variable) throw Error(FRAME_ARGUMENT);
        written.push(never);
      }
      const terms = context.complete(first, written, node, name.text, parameter => {
        const bound = env.names.get(parameter);
        if (bound === undefined)
          throw Error(`it closes over the type parameter ${parameter.name.text}, which its scope does not bind`);
        return { k: "binder", name: bound, span: spanOf(node) };
      });
      const instance = context.instantiate(first, terms, node);
      const bounds: (TypeTerm | null)[] = [];
      const nonNullBounds: TypeTerm[] = [];
      const paramInfos: { name: string; span: Span }[] = [];
      for (const p of parameters) {
        const b = p.constraint ? instance(p.constraint, true) : null;
        bounds.push(b);
        if (b !== null) nonNullBounds.push(b);
        paramInfos.push({ name: p.name.text, span: spanOf(p.name.parent) });
      }
      const entry: WrittenApplication = {
        scope: pruned(env, [...terms, ...nonNullBounds]),
        reference: context.reference(name, args),
        parameters: paramInfos,
        args: terms, bounds, span, site: site(node),
      };
      found.push(entry);
    } catch (error) {
      if (error instanceof SweepError) throw error;
      throw sweepError(span, `the written application ${node.getText(file)} in ${site(node)}: ` +
        messageOf(error), error);
    }
  };
  const refusal = (node: Node, message: string): SweepError => {
    const file = node.getSourceFile();
    return sweepError(file === context.client ? spanOf(node) : null,
      `${node.getText(file)} in ${site(node)}: ${message}`);
  };
  const visit = (node: Node, env: Env, client: boolean, root = false): void => {
    // A client's interface or alias is swept where something names it.
    if (client && node.parent && (ts.isInterfaceDeclaration(node) || isTypeAlias(node)) &&
        node.getSourceFile() === context.client) {
      return;
    }
    // Another module's code is not its declared types: its function bodies,
    // its decorators and its bindings' initializers run there. A reached
    // declaration's type is its annotation (`annotated`).
    // A part `determining` gives is swept itself, wherever it stands.
    if (!client && !root && (ts.isDecorator(node) || isBody(node) || ts.isClassStaticBlockDeclaration(node) ||
        (isInitializer(node) && node.parent && !insideType(node.parent))))
      return;
    // Every expression in erased syntax is an entity name or a literal key
    // (`admitted`); any other is refused before a type holding it is
    // replaced, whatever node holds it.
    // A declaration's name is no expression, a private name `#x` included.
    const named = !!node.parent && nameOf(node.parent) === node &&
      !ts.isPropertyAccessExpression(node.parent);
    if (!root && ts.isExpression(node) && !named && erased(node, context.client) && !admitted(node))
      throw refusal(node, "an expression in a type or a declared module names a constant (an identifier, a " +
        "property of one read by name) or is a literal: another is erased, and nothing checks what it applies");
    // A name path in erased syntax, `E.p₁…pₙ` (a qualified name, a property
    // access, a `typeof`'s or an import type's), contributes the determining
    // annotations of every declared entity on it, each resolved by its
    // symbol: the root, which must have them, and each later step that has
    // a declaration. A step the checker synthesises has none and needs
    // none: its type is computed from annotations already swept. A module or
    // a namespace a further step selects from contributes nothing itself.
    // `as const` names no declaration.
    const constAssertion = !!node.parent && ts.isTypeReferenceNode(node.parent) && node.parent.typeName === node &&
      ts.isIdentifier(node) && node.text === "const" && !!node.parent.parent &&
      (ts.isAsExpression(node.parent.parent) || ts.isTypeAssertion(node.parent.parent));
    if (ts.isIdentifier(node) && !named && !constAssertion && erased(node, context.client) && !prefixStep(node)) {
      const steps = pathOf(node);
      const top = topOf(node);
      const memberOfImport = !!top.parent && ts.isImportTypeNode(top.parent) && top.parent.qualifier === top;
      for (const [index, step] of steps.entries()) {
        const entity = context.resolve(step);
        if (!entity) {
          if (index === 0 && !memberOfImport)
            throw refusal(node, "a name in a type or a declared module that TypeScript resolves to no symbol: " +
              "the declarations its meaning depends on are unknown");
          continue;
        }
        const container = entity.declarations.length > 0 &&
          entity.declarations.every(d => ts.isSourceFile(d) || ts.isModuleDeclaration(d));
        if (index < steps.length - 1 && container) continue;
        reach([entity], node);
      }
    }
    if (ts.isImportTypeNode(node) && !node.qualifier && !selected(node) &&
        ts.isLiteralTypeNode(node.argument) && ts.isStringLiteral(node.argument.literal)) {
      const module = context.moduleOf(node.argument.literal);
      if (!module) throw refusal(node, "an import type naming no module TypeScript resolves");
      reach([module], node);
    }
    // Every form naming a type with arguments: a type reference, simple or
    // qualified (`ns.B<σ>`, `globalThis.Record<K, V>`), an import type
    // (`import("m").B<σ>`), a heritage clause (`extends ns.Base<σ>`); and the
    // forms instantiating a value's generic signature (`typeof f<σ>`,
    // `f<σ>` as an expression), whose binder bounds are checked only at a
    // call and are refused here.
    const form = applicationForm(node);
    if (form?.instantiation) {
      if (form.args.length) {
        const file = node.getSourceFile();
        throw sweepError(file === context.client ? spanOf(node) : null,
          `the instantiation ${node.getText(file)} in ${site(node)}: a value's type arguments are checked ` +
          "against its binders' bounds only at a call");
      }
      const entity = form.name && context.resolve(form.name);
      if (entity) reach([entity], node);
    } else {
      const formName = form?.name;
      if (form && formName && !context.declarationsOf(formName).some(d => env.names.has(d))) {
        application(node, formName, form.args, env);
      }
    }
    // An indexed access selects members of its object, whose names the
    // path rule sweeps: each selected member with a declaration contributes
    // its determining annotations; a synthesised one needs none.
    if (ts.isIndexedAccessTypeNode(node))
      reach(context.members(node.objectType, node.indexType).filter(m => m.declarations.length), node);
    // Every child is visited, in the scope it is in.
    node.forEachChild(child => { visit(child, scopeOf(node, child, env), client); });
  };
  // The scope a child of `node` is in: a mapped type's key is in scope past
  // its constraint, `infer` binders in the extends type and the true branch,
  // a naked check type narrowed in the true branch, and a declaration's or
  // signature's parameters in all of it.
  const scopeOf = (node: Node, child: Node, env: Env): Env => {
    if (ts.isMappedTypeNode(node)) {
      if (child === node.typeParameter) return env;
      const key = node.typeParameter;
      const names = new Map(env.names);
      names.set(key, fresh(key));
      const level: Binder[] = [{ node: key, name: fresh(key),
        bound: () => key.constraint ? context.read(key.constraint, resolve(env)) : null }];
      return { names, levels: [...env.levels, level], inferBinders: env.inferBinders, computedBinders: env.computedBinders };
    }
    if (ts.isConditionalTypeNode(node)) {
      if (child !== node.extendsType && child !== node.trueType) return env;
      const infers = inferred(node.extendsType);
      const withInfers = infers.length ? group(env, infers, true) : env;
      return child === node.trueType ? refined(node, withInfers, env) : withInfers;
    }
    const parameters = childParameters(node);
    return parameters.length ? group(env, parameters) : env;
  };
  // The true branch's scope: a naked check type `T` in scope is rebound to
  // a fresh name bounded by `T & X`, X the extends type read in the
  // enclosing scope, as TypeScript narrows `T` there. An extends type with
  // `infer` adds nothing (a weaker scope).
  const refined = (node: ts.ConditionalTypeNode, env: Env, outer: Env): Env => {
    const check = node.checkType;
    if (!ts.isTypeReferenceNode(check) || !ts.isIdentifier(check.typeName) || check.typeArguments?.length ||
        inferred(node.extendsType).length)
      return env;
    // A merged declaration's parameter is one per part: the one in scope.
    const declaration = context.declarationsOf(check.typeName).find(d => outer.names.has(d));
    if (!declaration || !ts.isTypeParameterDeclaration(declaration)) return env;
    const outerName = outer.names.get(declaration);
    if (!outerName) return env;
    const file = node.getSourceFile();
    const name = fresh(declaration, `~${node.getStart(file)}`);
    const names = new Map(env.names);
    names.set(declaration, name);
    const span = spanOf(node);
    const level: Binder[] = [{ node: declaration, name, bound: () => ({ k: "intersection", span,
      parts: [{ k: "binder", name: outerName, span }, context.read(node.extendsType, resolve(outer))] }) }];
    return { names, levels: [...env.levels, level], inferBinders: env.inferBinders, computedBinders: env.computedBinders };
  };
  // The binders an entry keeps: those its arguments name, closed under the
  // binders their bounds name, each with its assumption. Dropping a
  // binder's assumption enlarges the assignments the obligation must hold
  // for, so pruning only strengthens the check.
  const pruned = (env: Env, args: readonly TypeTerm[]): SourceTypeParameter<TypeTerm>[][] => {
    const all: Binder[] = [];
    for (const level of env.levels) for (const b of level) all.push(b);
    const kept = new Set<string>();
    const bounds = new Map<string, TypeTerm | null>();
    const mention = (term: TypeTerm): void => {
      if (term.k === "binder" && !kept.has(term.name)) {
        let binder: Binder | undefined;
        for (const b of all) if (b.name === term.name) { binder = b; break; }
        if (binder) {
          kept.add(term.name);
          const bound = binder.bound();
          bounds.set(term.name, bound);
          if (bound) mention(bound);
        }
      }
      for (const part of typeParts(term)) mention(part);
    };
    for (const a of args) mention(a);
    const out: SourceTypeParameter<TypeTerm>[][] = [];
    for (const level of env.levels) {
      const keptLevel: SourceTypeParameter<TypeTerm>[] = [];
      for (const b of level) {
        if (kept.has(b.name))
          keptLevel.push({ name: b.name, bound: bounds.get(b.name) ?? null, resolution: null });
      }
      if (keptLevel.length) out.push(keptLevel);
    }
    return out;
  };
  const empty: Env = { names: new Map<Node, string>(), levels: [], inferBinders: new Set<Node>(), computedBinders: new Set<Node>() };
  for (const root of roots) visit(root, empty, root.getSourceFile() === context.client);
  // The binder groups of the declarations enclosing `node`, outermost
  // first.
  const enclosing = (node: Node): Env => {
    const outer: Node[] = [];
    for (let at = node.parent; at; at = at.parent) outer.unshift(at);
    let env = empty;
    for (const at of outer) {
      const parameters = childParameters(at);
      if (parameters.length) env = group(env, parameters);
    }
    return env;
  };
  for (let cursor = 0; cursor < queue.length; cursor++) {
    const node = queue[cursor];
    if (node) visit(node, enclosing(node), false, true);
  }
  return found;
}

/** A form naming a type or a value with type arguments: the name it
 * resolves through (the rightmost of a qualified name; none for a module's
 * namespace), its arguments, and whether it instantiates a value. */
function applicationForm(node: Node): { name: ts.Identifier | null; args: readonly TypeNode[]; instantiation: boolean } | null {
  const rightmost = (name: Node | undefined): ts.Identifier | null =>
    !name ? null : ts.isIdentifier(name) ? name : ts.isQualifiedName(name) ? rightmost(name.right)
      : ts.isPropertyAccessExpression(name) ? rightmost(name.name) : null;
  if (ts.isTypeReferenceNode(node))
    return { name: rightmost(node.typeName), args: node.typeArguments ?? [], instantiation: false };
  if (ts.isImportTypeNode(node))
    return { name: rightmost(node.qualifier), args: node.typeArguments ?? [], instantiation: node.isTypeOf };
  if (ts.isTypeQueryNode(node))
    return { name: rightmost(node.exprName), args: node.typeArguments ?? [], instantiation: true };
  if (ts.isExpressionWithTypeArguments(node))
    return { name: rightmost(node.expression), args: node.typeArguments ?? [],
      instantiation: !(node.parent && ts.isHeritageClause(node.parent)) };
  return null;
}

/** The expressions erased syntax admits: an entity name (an identifier, a
 * property of an entity read by name) and a literal (a string, a number or
 * a bigint, signed or not, `true`, `false`, `null`). Each node is judged by
 * itself; its children are visited and judged in turn. */
function admitted(node: Node): boolean {
  // A heritage clause's entry: its expression is judged in turn.
  if (ts.isExpressionWithTypeArguments(node) && node.parent && ts.isHeritageClause(node.parent)) return true;
  if (ts.isIdentifier(node) || ts.isStringLiteral(node) || ts.isNumericLiteral(node) || ts.isBigIntLiteral(node) ||
      ts.isNoSubstitutionTemplateLiteral(node) || node.kind === ts.SyntaxKind.TrueKeyword ||
      node.kind === ts.SyntaxKind.FalseKeyword || node.kind === ts.SyntaxKind.NullKeyword)
    return true;
  if (ts.isPropertyAccessExpression(node))
    return ts.isIdentifier(node.name) && (ts.isIdentifier(node.expression) || ts.isPropertyAccessExpression(node.expression));
  if (ts.isPrefixUnaryExpression(node))
    return (node.operator === ts.SyntaxKind.MinusToken || node.operator === ts.SyntaxKind.PlusToken) &&
      (ts.isNumericLiteral(node.operand) || ts.isBigIntLiteral(node.operand));
  return false;
}

/** Whether `node` is inside type syntax: a type (a heritage clause's
 * expression excepted, which is code in a class) or an interface. */
function insideType(node: Node): boolean {
  for (let at = node.parent; at; at = at.parent)
    if ((ts.isTypeNode(at) && !ts.isExpressionWithTypeArguments(at)) || ts.isInterfaceDeclaration(at)) return true;
  return false;
}

/** Whether `node` is erased: inside type syntax, or in a module other than
 * the client's, where no code the client runs evaluates it. */
function erased(node: Node, client: ts.SourceFile): boolean {
  return node.getSourceFile() !== client || insideType(node);
}

/** Whether `node` is a function's, method's, accessor's, constructor's or
 * arrow's body, block or expression: code. */
function isBody(node: Node): boolean {
  const owner = node.parent;
  return !!owner && (ts.isFunctionDeclaration(owner) || ts.isFunctionExpression(owner) || ts.isArrowFunction(owner) ||
    ts.isMethodDeclaration(owner) || ts.isGetAccessorDeclaration(owner) || ts.isSetAccessorDeclaration(owner) ||
    ts.isConstructorDeclaration(owner)) && owner.body === node;
}

/** Whether `node` is its parent's initializer child, including loop and
 * JSX initializers. These are the compiler's kinds with that child. */
function isInitializer(node: Node): boolean {
  const owner = node.parent;
  return !!owner && (ts.isVariableDeclaration(owner) || ts.isParameterDeclaration(owner) ||
    ts.isBindingElement(owner) || ts.isEnumMember(owner) || ts.isPropertySignatureDeclaration(owner) ||
    ts.isPropertyDeclaration(owner) || ts.isPropertyAssignment(owner) || ts.isJsxAttribute(owner) ||
    ts.isForStatement(owner) || ts.isForInStatement(owner) || ts.isForOfStatement(owner)) &&
    owner.initializer === node;
}

/** Whether a variable is declared `const`. */
function constant(node: ts.VariableDeclaration): boolean {
  const list = node.parent;
  return !!list && ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.Const) !== 0;
}

/** Whether an expression is a literal naming nothing: a string, number,
 * bigint, Boolean or null, signed or parenthesized, an object or array
 * literal of these, or one of these `as const`. */
export function literal(node: Node): boolean {
  if (ts.isStringLiteral(node) || ts.isNumericLiteral(node) || ts.isBigIntLiteral(node) ||
      ts.isNoSubstitutionTemplateLiteral(node) || node.kind === ts.SyntaxKind.TrueKeyword ||
      node.kind === ts.SyntaxKind.FalseKeyword || node.kind === ts.SyntaxKind.NullKeyword)
    return true;
  if (ts.isParenthesizedExpression(node)) return literal(node.expression);
  if (ts.isPrefixUnaryExpression(node))
    return (node.operator === ts.SyntaxKind.MinusToken || node.operator === ts.SyntaxKind.PlusToken) &&
      (ts.isNumericLiteral(node.operand) || ts.isBigIntLiteral(node.operand));
  if (ts.isArrayLiteralExpression(node)) return node.elements.every(literal);
  // `as const` keeps a literal's type syntactic: its literals, readonly.
  if (ts.isAsExpression(node) && ts.isTypeReferenceNode(node.type) && ts.isIdentifier(node.type.typeName) &&
      node.type.typeName.text === "const")
    return literal(node.expression);
  if (ts.isObjectLiteralExpression(node))
    return node.properties.every(p => ts.isPropertyAssignment(p) &&
      (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name) || ts.isNumericLiteral(p.name)) && literal(p.initializer));
  return false;
}

/** The top of the name path a name ends or is a step of. */
function topOf(name: Node): Node {
  let at = name;
  for (let up = at.parent; up && ((ts.isQualifiedName(up) && up.right === at) ||
      (ts.isPropertyAccessExpression(up) && up.name === at)); up = at.parent) at = up;
  return at;
}

/** Whether a name is a step a further step selects a member of: the left
 * of a qualified name or the object of a property access. */
function prefixStep(name: Node): boolean {
  const top = topOf(name);
  const up = top.parent;
  return !!up && ((ts.isQualifiedName(up) && up.left === top) || (ts.isPropertyAccessExpression(up) && up.expression === top));
}

/** The names of the path a name ends, from its root. */
function pathOf(name: Node): ts.Identifier[] {
  const flatten = (n: Node): ts.Identifier[] =>
    ts.isIdentifier(n) ? [n] : ts.isQualifiedName(n) ? [...flatten(n.left), ...flatten(n.right)]
      : ts.isPropertyAccessExpression(n) ? [...flatten(n.expression), ...flatten(n.name)] : [];
  return flatten(topOf(name));
}

/** Whether a type is the object an indexed access selects from. */
function selected(node: Node): boolean {
  let at = node;
  while (at.parent && ts.isParenthesizedTypeNode(at.parent)) at = at.parent;
  return !!at.parent && ts.isIndexedAccessTypeNode(at.parent) && at.parent.objectType === at;
}

/** The other accessors of an object literal's accessor's pair, if any (an
 * object literal has no symbols of its own here, and no static side). */
function pairOf(d: Node): Node[] {
  const owner = d.parent;
  if (!(ts.isGetAccessorDeclaration(d) || ts.isSetAccessorDeclaration(d)) || !owner ||
      !ts.isObjectLiteralExpression(owner))
    return [];
  const name = d.name.getText(d.getSourceFile());
  const properties: readonly Node[] = owner.properties;
  return properties.filter(m => m !== d && (ts.isGetAccessorDeclaration(m) || ts.isSetAccessorDeclaration(m)) &&
    m.name.getText(m.getSourceFile()) === name);
}

/** Whether `node` is a function, method, signature or constructor. */
function isFunctionLike(node: Node): boolean {
  return ts.isFunctionDeclaration(node) || ts.isMethodDeclaration(node) || ts.isMethodSignatureDeclaration(node) ||
    ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isCallSignatureDeclaration(node) ||
    ts.isConstructSignatureDeclaration(node) || ts.isConstructorDeclaration(node);
}

/** Whether `node` is or is in an interface or a type alias. */
function withinTypeDeclaration(node: Node): boolean {
  for (let at: Node | undefined = node; at; at = at.parent)
    if (ts.isInterfaceDeclaration(at) || isTypeAlias(at)) return true;
  return false;
}

/** What a declaration's type parameter is to the declaration's meaning:
 * `"meaning"` where the meaning may read its argument; `"frame"` where the
 * argument has no type meaning but stands at a frame, the `P` of the
 * verifier's `Modifies<P, T>`, which the frame rule reads (a type parameter
 * there states the frame changing every location, SOURCE-ELABORATION.md,
 * "Stated effects"); `"none"` where the meaning reads nothing of it. */
export type ParameterKind = "meaning" | "frame" | "none";

/** The kinds of a declaration's type parameters, by position. Each
 * occurrence of a parameter `X` in the declaration (an identifier spelled
 * `X`, outside its own declaration and outside a signature's body) is a frame
 * where it is, as a whole, the frame argument of `Modifies` (`frame`) or the
 * argument at a `"frame"` parameter of the declaration it applies; it reads
 * nothing where it is the argument at a `"none"` parameter; any other
 * occurrence has a meaning. `X` is `"meaning"` where one occurrence has one,
 * `"frame"` where one is a frame, `"none"` otherwise: `Modifies<P, T> = T`
 * is `"frame"` at `P`, `type Visitor<E> = (i: number) => Modifies<E, void>`
 * at `E`, and `type AtMost<P extends Footprint> = Footprint` is `"none"` at
 * `P`. `parts` are the declaration's merged parts, or one generic
 * signature; `targets` gives the parts of the declaration a written name
 * applies, null for none read. Identifiers by spelling over-approximate
 * where the meaning reads the parameter; a declaration reached again while
 * its own kinds are computed has a meaning at every parameter. A reader
 * reads an argument by its parameter's kind (`withoutMeaning`). */
export function parameterKinds(parts: readonly Node[],
    targets: (name: ts.Identifier) => Modifies<{ values: "any"; spines: "grow" }, readonly Node[] | null>,
    frame: (applied: ts.TypeReferenceNode, position: number) => Modifies<{ values: "any"; spines: "grow" }, boolean>):
    Modifies<{ values: "any"; spines: "grow" }, ParameterKind[]> {
  const [first] = parts;
  if (!first) return [];
  const known = kinds.get(first);
  if (known) return known;
  const count = Math.max(0, ...parts.map(part => childParameters(part).length));
  kinds.set(first, new Array<ParameterKind>(count).fill("meaning"));
  const occurrence = (id: ts.Identifier): ParameterKind => {
    const reference = id.parent;
    if (!reference || !ts.isTypeReferenceNode(reference) || reference.typeName !== id || reference.typeArguments?.length)
      return "meaning";
    const applied = reference.parent;
    if (!applied || !ts.isTypeReferenceNode(applied) || !ts.isIdentifier(applied.typeName)) return "meaning";
    const position = (applied.typeArguments ?? []).findIndex(argument => argument === reference);
    if (position < 0) return "meaning";
    if (frame(applied, position)) return "frame";
    const target = targets(applied.typeName);
    return target ? parameterKinds(target, targets, frame)[position] ?? "meaning" : "meaning";
  };
  const kindIn = (part: Node, name: string): ParameterKind => {
    let kind: ParameterKind = "none";
    const visit = (node: Node): void => {
      if (kind === "meaning" || (ts.isBlock(node) && node.parent === part)) return;
      if (ts.isIdentifier(node) && node.text === name &&
          !(node.parent && ts.isTypeParameterDeclaration(node.parent) && node.parent.name === node)) {
        const found = occurrence(node);
        if (found !== "none") kind = found;
        return;
      }
      node.forEachChild(visit);
    };
    part.forEachChild(visit);
    return kind;
  };
  const answer: ParameterKind[] = [];
  for (let index = 0; index < count; index++) {
    let best: ParameterKind = "none";
    for (const part of parts) {
      const parameter = childParameters(part)[index];
      const found = parameter ? kindIn(part, parameter.name.text) : "none";
      if (found === "meaning") { best = "meaning"; break; }
      if (found === "frame") best = "frame";
    }
    answer.push(best);
  }
  kinds.set(first, answer);
  return answer;
}
const kinds = new WeakMap<Node, ParameterKind[]>();

/** The terms of an application's written arguments by their parameters'
 * kinds (`parameterKinds`): each read by `read` at a parameter with a
 * meaning; `never`, which every bound admits, at one without; and at a
 * frame, `never` where the argument is a type parameter in scope, whose
 * frame reads as changing every location, a refusal (`fail`) otherwise,
 * since the frame a declaration reads at its parameter is not read at the
 * application. A call's instance (`instance`) is a type parameter's
 * argument: its frame reads as changing every location at every instance. */
export function withoutMeaning(args: readonly TypeNode[], positions: readonly ParameterKind[],
    read: (node: TypeNode, index: number) => TypeTerm,
    fail: (node: TypeNode, message: string) => never, instance: boolean = false,
    isEffectParam?: (name: string) => boolean): TypeTerm[] {
  const out: TypeTerm[] = [];
  for (let index = 0; index < args.length; index++) {
    const arg = args[index];
    if (!arg) continue;
    const kind = positions[index] ?? "meaning";
    if (kind === "meaning") { out.push(read(arg, index)); continue; }
    const never: TypeTerm = { k: "atom", name: "never", span: spanOf(arg) };
    if (kind === "none" || instance) { out.push(never); continue; }
    if (ts.isTypeReferenceNode(arg) && ts.isIdentifier(arg.typeName) && !arg.typeArguments?.length &&
        isEffectParam?.(arg.typeName.text)) {
      out.push(never);
      continue;
    }
    const term = read(arg, index);
    const variable = ts.isTypeReferenceNode(arg) && ts.isIdentifier(arg.typeName) && !arg.typeArguments?.length &&
      (term.k === "binder" || term.k === "parameter");
    out.push(variable ? never : fail(arg, FRAME_ARGUMENT));
  }
  return out;
}

/** The refusal of a frame argument other than a type parameter. */
export const FRAME_ARGUMENT: string = "the argument at a parameter its declaration reads as a frame (`Modifies<P, T>`) is a " +
  "type parameter in scope, whose frame changes every location: a frame written as a type literal is read at a " +
  "signature's result only";

/** A declaration's or signature's own type parameters. */
function childParameters(node: Node): ts.TypeParameterDeclaration[] {
  return childrenOf(node, "typeParameters").filter(ts.isTypeParameterDeclaration);
}

/** The type parameters `infer` declares in `node`. */
function inferred(node: Node): ts.TypeParameterDeclaration[] {
  if (ts.isInferTypeNode(node)) return [node.typeParameter];
  const found: ts.TypeParameterDeclaration[] = [];
  node.forEachChild(child => { found.push(...inferred(child)); });
  return found;
}

function spanOf(node: Node): Span {
  return [node.getStart(node.getSourceFile()), node.end];
}
