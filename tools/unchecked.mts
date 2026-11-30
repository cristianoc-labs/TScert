#!/usr/bin/env node
/**
 * Everywhere the node side tells the compiler not to check something, or
 * leaves a unit's boundary unstated, found with the compiler the project
 * builds with. `tsc` has no option for these, and `typescript-eslint` cannot
 * check them here because it does not support TypeScript 7.
 *
 *   node tools/unchecked.mts [--list] [--project DIR --expect] [--contracts]
 *
 * The node side is every file `tools/tsconfig.json` includes. With
 * `--project`, the files another project's `tsconfig.json` includes; with
 * `--expect`, every report must fall on a line ending in the comment
 * `// expected: KIND` and every such line must be reported, which is how
 * `tests/unchecked-project/` holds the counterexamples each report exists
 * for; with `--contracts`, the external inputs typed `any` the shadow program
 * reads at a reviewed contract.
 *
 * A written `any` is not a weaker type, it is the absence of one: the compiler
 * stops reading the expression, so a field that does not exist reads as
 * `undefined` rather than failing. That is not hypothetical here — two checks
 * on type-parameter defaults read `tp.default` through an `any` for as long as
 * they existed, and never once fired.
 *
 * A value the checker types `any` is the same absence, arriving from a
 * library (`JSON.parse`, a member a declaration file leaves untyped) or from
 * an array literal no annotation types (`let xs = []`). The program is
 * checked a second time, as the shadow program: TypeScript reads each
 * external declaration file (the standard library, Node's types, the
 * compiler API's) as `shadow-contracts.mts` rewrites it, each of its `any`
 * an opaque type no value of the program has, or a reviewed contract, and
 * checks the program's own sources over them. Each syntactic, semantic or
 * declaration error it reports in a source is an `[any flow]`: TypeScript's
 * assignability, inference, overload resolution and variance decide every
 * flow. A comment directive silencing the checker (`@ts-ignore`,
 * `@ts-expect-error`, `@ts-nocheck`) is `[suppressed]`, whatever it would
 * silence. A value of the program the shadow program types `any` (itself,
 * a member of a union or an intersection, or a type argument, at any depth)
 * is a `[typed any]`: a written `any`, an array literal no annotation types,
 * or one the checker gives without a declaration (a dynamic `import()`, a
 * call of `Function`) unless it is bound straight to a place typed
 * `unknown`; a structure holding such a value holds it through an
 * expression of the program, which is checked itself. A report is made
 * where the `any` arises; what it then flows into is not reported again.
 * A node whose type the compiler's API does not return, or returns as its
 * error type, is `[uninspected]`. A panic the compiler replies to a query is
 * a `[tool failure]` at its first node, an error whether or not asking again
 * in halves answered; any other failure of the API ends the command, as
 * does an external declaration that does not check as written (an
 * unresolved name) or a shadow program that does not load.
 *
 * What lies outside: a program free of `any` may still break a type by
 * mutation (`Object.assign(target, r)` overwrites `target`'s fields), by a
 * callback's effects, by a guard or an assertion that does not hold, or
 * through a native contract its declaration misstates; a reviewed contract
 * states what its review says and no more (`JSON.stringify` of a function
 * gives `undefined`, typed `string`). TypeScript's own unsound rules (method
 * parameter bivariance among them) stay as they are. Those are what TScert
 * verifies, not this check. A limit the check states: the relations that
 * `any` satisfied in an outside declaration are not re-established. A
 * declaration relying on `any` as at once a subtype and a supertype of every
 * type (an override, a constraint, an index signature, a conditional type, a
 * default) is invalid in the shadow program or computes another type there,
 * and TypeScript's decisions about the sources may then differ from the
 * written program's (WORK.md, "The any check over external declarations";
 * tests/unchecked-project/gaps.mts holds the documented cases, accepted).
 *
 * A function without annotations leaves its boundary to inference.
 * `[unannotated]`: every function declaration; a class's methods, accessors
 * and constructor and every function its fields hold; an object literal's
 * methods, accessors and function-valued properties, unless a written type
 * gives the literal its contextual type; and every function a module binding
 * or `export default` holds as its value or an element of it (through
 * parentheses, assertions, `await`, a comma's last operand, an assignment's
 * right side, conditionals, logical operators, array literals and their
 * spreads), unless a type gives it its contextual type. Each states the type of every parameter and, but for a
 * constructor or a setter, its result. A module binding the module's units
 * read and write states its type: a top-level `let`, and a `var` the module
 * declares outside any function, in a block or a loop too. What lies inside a unit is inferred
 * and checked there: a local `const` or `let`, and a function written as an
 * argument or held by a local.
 *
 * An `as` says the value is something the compiler cannot see that it is, and
 * a `!` says it is there when the compiler cannot see that either. Both are
 * assertions: nothing checks them, and a decoder that establishes the fact is
 * what they stand in for. `as const` and `as unknown` are not counted: they
 * assert nothing about a value, the first only asking for the literal type of
 * what is written there, the second widening to the type every value has.
 *
 * Each `as` and `!` written must carry its reason, a comment
 * `// asserted: REASON` at the end of its line or alone on the line above: a
 * decoder's last line, where the checks it just ran become the type it
 * returns, or an assertion whose check would cost more than it guards. An
 * `any`, written or computed, and a missing annotation have no reason that
 * excuses them: each is an error, as is an assertion without a reason, and
 * the command fails on one.
 */
import fs from "node:fs";
import { availableParallelism } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { runChild } from "./child-output.mts";
import { TypeFlags, isIntersectionType, isTypeParameter, isTypeReference, isUnionType, type Checker, type Program, type Type } from "typescript/unstable/sync";
import * as ts from "typescript/unstable/ast";
import type { Node, SourceFile } from "typescript/unstable/ast";
import { isHostFile } from "./family-activation.mts";
import { prelude, shadowText, type ReplacedInput } from "./shadow-contracts.mts";
import { toolFailureOf } from "./thrown.mts";
import { moduleLocation } from "./url-strings.mts";
import { openCompiler } from "./compiler-channel.mts";
import type { Json } from "./calculus.mts";
import { isTypeAlias } from "./syntax.mts";

/** What was found, which report it is, and the reason written with it. */
type Kind = "any" | "as" | "!" | "any flow" | "suppressed" | "typed any" | "unannotated" | "uninspected" | "tool failure";
interface Found {
  file: string;
  line: number;
  column: number;
  kind: Kind;
  text: string;
  reason: string | null;
}

/** A fresh worker result, whose lifetime then contract permits async return. */
type Result = { files: string[]; found: Found[]; readonly then?: undefined };

const KINDS: Kind[] = ["any", "any flow", "suppressed", "typed any", "unannotated", "uninspected", "tool failure", "as", "!"];

/** A comment directive that silences the checker: `@ts-ignore`,
 * `@ts-expect-error`, `@ts-nocheck`. */
const SUPPRESSION: RegExp = /^\/(\/+|\*+)[\s*]*@ts-(ignore|expect-error|nocheck)\b/;

/** Where each comment of a file starts: the scanner's leading and trailing
 * comment ranges of every node and of the file's end. */
function comments(source: SourceFile, text: string): number[] {
  const starts = new Set<number>();
  const collect = (ranges: readonly { pos: number }[] | undefined): void => {
    for (const range of ranges ?? []) starts.add(range.pos);
  };
  const visit = (node: Node): void => {
    collect(ts.getLeadingCommentRanges(text, node.pos));
    collect(ts.getTrailingCommentRanges(text, node.end));
    node.forEachChild(visit);
  };
  collect(ts.getLeadingCommentRanges(text, 0));
  source.forEachChild(visit);
  collect(ts.getLeadingCommentRanges(text, source.endOfFileToken.pos));
  return [...starts].sort((a, b) => a - b);
}

/** The reports a written reason can carry. */
const REASONED: Kind[] = ["as", "!"];

/** `x as const` or `x as unknown`: an `as` asserting nothing. */
function assertsNothing(node: Node): boolean {
  if (!ts.isAsExpression(node)) return false;
  const type = node.type;
  return type.kind === ts.SyntaxKind.UnknownKeyword ||
    (ts.isTypeReferenceNode(type) && ts.isIdentifier(type.typeName) && type.typeName.text === "const");
}

const WRITTEN: [number, Kind][] = [
  [ts.SyntaxKind.AnyKeyword, "any"],
  [ts.SyntaxKind.AsExpression, "as"],
  [ts.SyntaxKind.NonNullExpression, "!"],
];

const REASON: RegExp = /\/\/ asserted: (\S.*)$/;

/** The reason given for what is written on `line` (0-based) of `lines`: at
 * the end of that line, or as the whole of the line above. */
function reasonAt(lines: string[], line: number): string | null {
  const own = REASON.exec(lines[line] ?? "")?.[1];
  if (own) return own;
  const above = (lines[line - 1] ?? "").trim();
  const alone = above.startsWith("//") ? REASON.exec(above) : null;
  return alone?.[1] ?? null;
}

const LOGICAL: number[] = [
  ts.SyntaxKind.AmpersandAmpersandToken,
  ts.SyntaxKind.BarBarToken,
  ts.SyntaxKind.QuestionQuestionToken,
];

/* ------------------------------------------------------ the boundaries -- */

/** What a function-like declaration leaves unstated: each parameter without
 * a type, and its result where it has one to state. */
function unstated(node: ts.SignatureDeclaration, result: boolean): string[] {
  const missing = node.parameters
    .filter((parameter) => parameter.type === undefined)
    .map((parameter) => `parameter ${parameter.name.getText()}`);
  return result && node.type === undefined ? [...missing, "result"] : missing;
}

/** The function expressions written in `node` that may be its value or an
 * element of it: every subexpression whose value may become the whole's
 * (an operand of parentheses, an assertion, `await`, a comma's last, an
 * assignment's right side, a conditional's branches, a logical operator's
 * operands) and an array literal's elements and spreads. A function
 * written as an argument, a property or a body is the call's, the object
 * literal's or the function's, not the value's. */
function heldFunctions(node: Node | undefined): (ts.ArrowFunction | ts.FunctionExpression)[] {
  if (node === undefined) return [];
  if (ts.isArrowFunction(node) || ts.isFunctionExpression(node)) return [node];
  if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isSatisfiesExpression(node) ||
    ts.isNonNullExpression(node) || ts.isAssertionExpression(node) || ts.isAwaitExpression(node) ||
    ts.isSpreadElement(node)) return heldFunctions(node.expression);
  if (ts.isConditionalExpression(node)) return [...heldFunctions(node.whenTrue), ...heldFunctions(node.whenFalse)];
  if (ts.isBinaryExpression(node)) {
    const operator = node.operatorToken.kind;
    if (LOGICAL.includes(operator) || LOGICAL_ASSIGNMENT.includes(operator))
      return [...heldFunctions(node.left), ...heldFunctions(node.right)];
    if (operator === ts.SyntaxKind.CommaToken || operator === ts.SyntaxKind.EqualsToken) return heldFunctions(node.right);
    return [];
  }
  if (ts.isArrayLiteralExpression(node)) return node.elements.flatMap((element) => heldFunctions(element));
  return [];
}

const LOGICAL_ASSIGNMENT: number[] = [
  ts.SyntaxKind.AmpersandAmpersandEqualsToken,
  ts.SyntaxKind.BarBarEqualsToken,
  ts.SyntaxKind.QuestionQuestionEqualsToken,
];

/** Whether a written type gives `node` its contextual type: one exists and
 * is neither `any` nor a type parameter. */
function writtenContext(checker: Checker, node: Node): boolean {
  if (!ts.isExpression(node)) return false;
  const context = checker.getContextualType(node);
  return context !== undefined && !(context.flags & TypeFlags.Any) && !isTypeParameter(context);
}

/** The function-like nodes `node` puts at a unit's boundary, each with what
 * it leaves unstated. */
function boundary(checker: Checker, node: Node, moduleLevel: boolean, moduleScope: boolean): [Node, string[]][] {
  const parent = node.parent;
  const member = parent !== undefined &&
    (ts.isClassLikeDeclaration(parent) || (ts.isObjectLiteralExpression(parent) && !writtenContext(checker, parent)));
  if (ts.isFunctionDeclaration(node)) return [[node, unstated(node, true)]];
  if (ts.isConstructorDeclaration(node)) return [[node, unstated(node, false)]];
  if (member && (ts.isMethodDeclaration(node) || ts.isGetAccessorDeclaration(node))) return [[node, unstated(node, true)]];
  if (member && ts.isSetAccessorDeclaration(node)) return [[node, unstated(node, false)]];
  const held = (value: Node | undefined): [Node, string[]][] =>
    heldFunctions(value).filter((fn) => !writtenContext(checker, fn)).map((fn): [Node, string[]] => [fn, unstated(fn, true)]);
  if (member && (ts.isPropertyAssignment(node) || ts.isPropertyDeclaration(node))) return held(node.initializer);
  if (moduleScope && ts.isVariableDeclaration(node)) {
    // A module `let` or `var` is a binding the module's units read and
    // write: a unit boundary, whose type is written. A `var` is the
    // module's wherever a block or a loop of the module declares it, as its
    // scope is the enclosing function's or the module's; a `let` is the
    // module's at its top level alone.
    const list = node.parent;
    const flags = list !== undefined && ts.isVariableDeclarationList(list) ? list.flags : null;
    const isVar = flags !== null && !(flags & (ts.NodeFlags.Const | ts.NodeFlags.Let));
    const mutable = flags !== null && !(flags & ts.NodeFlags.Const) && (moduleLevel || isVar);
    return [...(mutable && node.type === undefined ? [[node, ["its type"]] satisfies [Node, string[]]] : []),
      ...(moduleLevel ? held(node.initializer) : [])];
  }
  if (ts.isExportAssignment(node)) return held(node.expression);
  return [];
}

/* ------------------------------------------------------------ the types -- */

/** A panic the compiler replied to a query about a node: reported there as a
 * `[tool failure]`, an error, whether or not asking again answered. */
type Panicked = (node: Node, text: string) => void;

/** Whether a value of `type` is `any`: the type itself, a member of a union
 * or an intersection, or a type argument, at any depth; `null` where the
 * compiler's API does not give a part of it. */
function isAny(checker: Checker, type: Type, node: Node, panicked: Panicked,
    seen: Set<number> = new Set<number>()): boolean | null {
  if (type.isErrorType()) return null;
  if (type.flags & TypeFlags.Any) return true;
  if (seen.has(type.id)) return false;
  seen.add(type.id);
  let parts: readonly Type[];
  try {
    parts = isUnionType(type) || isIntersectionType(type) ? type.getTypes() ?? []
      : isTypeReference(type) ? checker.getTypeArguments(type) : [];
  } catch (error) {
    // A panic the compiler replied leaves the channel readable, and the
    // part it did not give is uninspected; any other failure is thrown on.
    const failure = toolFailureOf(error);
    if (failure?.kind !== "panic") throw error;
    panicked(node, `${failure.query} panicked on a part of its type (${failure.reason}); the part is uninspected: `);
    return null;
  }
  let result: boolean | null = false;
  for (const part of parts) {
    const held = isAny(checker, part, node, panicked, seen);
    if (held) return true;
    if (held === null) result = null;
  }
  return result;
}

/* ------------------------------------------------------------ the walk -- */

/** A node whose value type is checked: an expression or a declaration's
 * name, outside types, imports and exports. Left out are the nodes whose
 * value is another's, checked there: the member name of a property access
 * and the name of an object literal's property (the access, the property's
 * value), a parenthesized expression, a conditional and a logical operator
 * (their operands); and an empty array literal, which holds no value. */
function valued(node: Node): boolean {
  const parent = node.parent;
  if (parent && (ts.isPropertyAccessExpression(parent) || ts.isPropertyAssignment(parent)) && parent.name === node)
    return false;
  // A binding element's property name, `{ name: local }`, names a member, and
  // `import(…)`'s keyword is no value.
  if (parent && ts.isBindingElement(parent) && parent.propertyName === node) return false;
  if (node.kind === ts.SyntaxKind.ImportKeyword) return false;
  if (ts.isParenthesizedExpression(node) || ts.isConditionalExpression(node)) return false;
  if (ts.isBinaryExpression(node) && LOGICAL.includes(node.operatorToken.kind)) return false;
  if (ts.isArrayLiteralExpression(node) && node.elements.length === 0) return false;
  return ts.isExpression(node);
}

/** A subtree holding no value: a type, an import or export, a type
 * declaration, a heritage clause. */
function typeOnly(node: Node): boolean {
  return ts.isTypeNode(node) || ts.isImportDeclaration(node) || ts.isExportDeclaration(node) ||
    ts.isInterfaceDeclaration(node) || isTypeAlias(node) || ts.isHeritageClause(node);
}

/** The type of each node, `null` where the compiler's API fails to return
 * it. */
function typesOf(checker: Checker, nodes: Node[], panicked: Panicked): readonly (Type | undefined | null)[] {
  try {
    return checker.getTypeAtLocation(nodes);
  } catch (error) {
    // A panic the compiler replied leaves the channel readable, so the
    // nodes are asked again in halves, down to the one it fails on; any
    // other failure may leave the channel unreadable, and is thrown on.
    const failure = toolFailureOf(error);
    if (failure?.kind !== "panic") throw error;
    const [first] = nodes;
    if (first) panicked(first, `${failure.query} panicked on ${nodes.length === 1 ? "this node" :
      `${nodes.length} nodes from this one, asked again in halves`} (${failure.reason}): `);
    if (nodes.length === 1) return [null];
    const half = Math.ceil(nodes.length / 2);
    return [...typesOf(checker, nodes.slice(0, half), panicked), ...typesOf(checker, nodes.slice(half), panicked)];
  }
}

/** Everything found in one file, in source order: what is written, the
 * boundaries, each error of the shadow program in the file (`any flow`), and
 * each value still typed `any` there (`typed any`). */
function findIn(file: string, source: SourceFile, program: Program, checker: Checker): Found[] {
  const text = fs.readFileSync(file, "utf8");
  const lines = text.split("\n");
  const found: Found[] = [];
  const atLine = (position: number, kind: Kind, note: string = ""): void => {
    const where = source.getLineAndCharacterOfPosition(position);
    found.push({
      file,
      line: where.line + 1,
      column: where.character + 1,
      kind,
      text: `${note}${lines[where.line]?.trim() ?? ""}`,
      reason: REASONED.includes(kind) ? reasonAt(lines, where.line) : null,
    });
  };
  const at = (node: Node, kind: Kind, note: string = ""): void => atLine(node.getStart(source), kind, note);
  const absolute = path.resolve(file);
  for (const diagnostic of [...program.getSyntacticDiagnostics(absolute), ...program.getSemanticDiagnostics(absolute),
    ...program.getDeclarationDiagnostics(absolute)])
    atLine(diagnostic.pos, "any flow", `${diagnostic.text.split("\n")[0] ?? ""}: `);
  // A directive silencing the checker's errors hides an any flow as well.
  for (const start of comments(source, text))
    if (SUPPRESSION.test(text.slice(start))) atLine(start, "suppressed");
  // Nodes in post-order, each with whether it holds a value to type.
  const order: Node[] = [];
  // `moduleScope`: no function or class static block encloses the node, so
  // a `var` it declares is the module's.
  const walk = (node: Node, moduleLevel: boolean, moduleScope: boolean, typed: boolean): void => {
    const written = WRITTEN.find(([syntax]) => syntax === node.kind)?.[1];
    if (written !== undefined && !assertsNothing(node)) at(node, written);
    for (const [fn, missing] of boundary(checker, node, moduleLevel, moduleScope))
      if (missing.length) at(fn, "unannotated", `${missing.join(", ")}: `);
    // A type, an import or a type declaration holds no value: nothing below
    // it is typed as one.
    const inType = typed || typeOnly(node);
    const inner = moduleLevel && (ts.isVariableStatement(node) || ts.isVariableDeclarationList(node));
    const scope = moduleScope && !ts.isFunctionLikeDeclaration(node) && !ts.isClassStaticBlockDeclaration(node);
    node.forEachChild((child) => walk(child, inner, scope, inType));
    if (!inType && valued(node)) order.push(node);
  };
  source.forEachChild((child) => walk(child, true, true, false));
  const panicked: Panicked = (node, text) => at(node, "tool failure", text);
  const types = typesOf(checker, order, panicked);
  // A node whose `any` comes from one reported inside it is not reported again.
  const reported = new Set<Node>();
  const within = (node: Node): boolean => {
    let hit = false;
    const look = (child: Node): void => {
      if (hit) return;
      if (reported.has(child)) hit = true;
      else child.forEachChild(look);
    };
    node.forEachChild(look);
    return hit;
  };
  order.forEach((node, index) => {
    const type = types[index];
    if (type === null) return at(node, "uninspected");
    if (!type) return at(node, "uninspected");
    const value = isAny(checker, type, node, panicked);
    if (value === null) return at(node, "uninspected");
    if (!value || within(node)) return;
    // A residual `any` the checker gives without a declaration (a dynamic
    // `import()`, a call of `Function`) bound straight to `unknown`.
    const place = ts.isExpression(node) ? checker.getContextualType(node) : undefined;
    if (place && place.flags & TypeFlags.Unknown) return;
    reported.add(node);
    at(node, "typed any");
  });
  return found.sort((a, b) => a.line - b.line || a.column - b.column);
}

/** The comment marking a line a fixture expects reported, and its kind. */
const EXPECTED = /\/\/ expected: ([\w !,]+)$/;

/** The files of the project of `config`, and what is found in those of
 * them whose position in the sorted list is `part` modulo `parts`. The
 * project is checked twice over: as written, to read the external
 * declarations, and as the shadow program, which reads each external
 * declaration file at its contracts (shadow-contracts.mts). */
function check(config: string, part: number, parts: number, inputs: ReplacedInput[] = []): Result {
  // The written program checks the external declarations too.
  const checkingLibraries = (name: string): string | undefined => name === config
    ? fs.readFileSync(name, "utf8").replace(/"skipLibCheck":\s*true/, '"skipLibCheck": false') : undefined;
  const written = openCompiler({ cwd: path.dirname(config), fs: { readFile: checkingLibraries, fileExists: () => undefined } });
  const base = written.updateSnapshot({ openProjects: [config] }).getProject(config);
  if (!base) throw new Error(`the compiler did not open ${config}`);
  const roots = new Set(base.rootFiles);
  const external: string[] = [];
  const shadow = openCompiler({ cwd: path.dirname(config), fs: {
    readFile: (name) => {
      if (roots.has(name) || !/\.d\.[cm]?ts$/.test(name)) return undefined;
      external.push(name);
      const declared = base.program.getSourceFile(name);
      if (!declared) throw new Error(`the shadow program reads ${name}, which the written one does not`);
      const { text: shadowed, inputs: replaced } = shadowText(declared, fs.readFileSync(name, "utf8"), isHostFile(name));
      inputs.push(...replaced);
      return name.endsWith(`${path.sep}lib.es5.d.ts`) ? shadowed + prelude() : shadowed;
    },
    fileExists: () => undefined,
  } });
  const project = shadow.updateSnapshot({ openProjects: [config] }).getProject(config);
  if (!project) throw new Error(`the compiler did not open the shadow program of ${config}`);
  const broken = [...project.program.getGlobalDiagnostics(), ...project.program.getProgramDiagnostics()];
  if (broken.length) throw new Error(`the shadow program of ${config} does not load: ${broken[0]?.text ?? ""}`);
  // An error in an external declaration as written (an unresolved type, an
  // invalid one) would carry an error type through the shadow program: the
  // first part of the check refuses on one.
  if (part === 0)
    for (const name of external) {
      const [first] = [...base.program.getSyntacticDiagnostics(name), ...base.program.getSemanticDiagnostics(name)];
      if (first) throw new Error(`the external declaration ${name} does not check: ${first.text}`);
    }
  const files: string[] = [];
  for (const file of roots) files.push(path.relative(".", file));
  files.sort();
  const found = files.filter((_, i) => i % parts === part).flatMap((file) => {
    const source = project.program.getSourceFile(path.resolve(file));
    if (!source) throw new Error(`the compiler produced no tree for ${file}`);
    return findIn(file, source, project.program, project.checker);
  });
  shadow.close();
  written.close();
  return { files, found };
}

/** A worker's output, `JSON.parse`'s result, read as its result, field by
 * field, or null where it is none: an object holding a list of file names
 * and a list of findings, each an object holding a file, a line, a column, a
 * kind, a text and a reason. Members beyond these are not read. */
function decodeResult(value: Json | undefined): Result | null {
  const files = objectMember(value, "files");
  const found = objectMember(value, "found");
  if (!Array.isArray(files) || !Array.isArray(found)) return null;
  const names: string[] = [];
  for (const f of files) {
    if (typeof f !== "string") return null;
    names.push(f);
  }
  const findings: Found[] = [];
  for (const f of found) {
    const file = objectMember(f, "file");
    const line = objectMember(f, "line");
    const column = objectMember(f, "column");
    const at = objectMember(f, "kind");
    const kind = KINDS.find((k) => k === at);
    const text = objectMember(f, "text");
    const reason = objectMember(f, "reason");
    if (typeof file !== "string" || typeof line !== "number" || typeof column !== "number" || kind === undefined ||
        typeof text !== "string" || (reason !== null && typeof reason !== "string")) return null;
    findings.push({ file, line, column, kind, text, reason });
  }
  return { files: names, found: findings };
}
/** A JSON object's member at `key`, which neither `Object.prototype` nor
 * `Array.prototype` holds; undefined where the value is no object or owns
 * no such member. */
function objectMember(value: Json | undefined, key: "files" | "found" | "file" | "line" | "column" | "kind" | "text" | "reason"):
    Json | undefined {
  if (typeof value !== "object" || value === null || Array.isArray(value)) return undefined;
  return value[key];
}

/** The argument a flag names, or the usage error where it names none. */
function present(argument: string | undefined): string {
  if (argument === undefined) throw new Error("usage: unchecked.mts [--list] [--project DIR --expect] [--contracts]");
  return argument;
}

const args = process.argv.slice(2);
const projectAt = args.indexOf("--project");
const projectDir = projectAt < 0 ? "tools" : present(args[projectAt + 1]);
const config = path.resolve(projectDir, "tsconfig.json");
if (args.includes("--contracts")) {
  // The external `any` inputs the shadow program reads at a reviewed
  // contract, once each, for the review.
  const inputs: ReplacedInput[] = [];
  check(config, 0, 1, inputs);
  for (const line of new Set(inputs.map((input) => `${input.contract}: ${input.member}  (${path.basename(input.file)})`)))
    console.log(line);
  process.exit(0);
}
const workerAt = args.indexOf("--worker");
if (workerAt >= 0) {
  // One part of the files, in a process and a compiler of its own.
  const [part, parts] = (args[workerAt + 1] ?? "").split("/").map(Number);
  if (part === undefined || parts === undefined) throw new Error("--worker PART/PARTS");
  process.stdout.write(JSON.stringify(check(config, part, parts)), () => process.exit(0));
  await new Promise<never>(() => undefined);
}
// The files are checked in parallel, each part by a compiler of its own.
const parts = Math.max(1, Math.min(8, availableParallelism() - 1));
// Each part runs in a process of its own through tools/child-output.mts,
// which checks what the child delivers.
const runPart = async (part: number): Promise<Result> => {
  const ran = await runChild(process.execPath,
    [fileURLToPath(moduleLocation(import.meta.url)), "--project", projectDir, "--worker", `${part}/${parts}`]);
  const parsed: Json | undefined = ran.code === 0 ? JSON.parse(ran.stdout) : undefined;
  const result = decodeResult(parsed);
  if (!result) throw new Error(`part ${part} of ${parts} of unchecked.mts failed (${ran.code ?? ran.signal ?? "no exit code"})`);
  return result;
};
const results = await Promise.all(Array.from({ length: parts }, (_, part) => runPart(part)));
const files = results[0]?.files ?? [];
const found = results.flatMap((result) => result.found)
  .sort((a, b) => a.file.localeCompare(b.file) || a.line - b.line || a.column - b.column);
// One line per site and report: a declaration and its initializer typed `any`
// on one line are one site.
const sites = found.filter((w, i) =>
  !found.slice(0, i).some((v) => v.file === w.file && v.line === w.line && v.kind === w.kind));
const show = (w: Found): string => `${w.file}:${w.line}:${w.column}  [${w.kind}]  ${w.text}`;
if (args.includes("--expect")) {
  // Every report on a line expecting its kind, and every expectation met.
  const expected = files.flatMap((file) =>
    fs.readFileSync(file, "utf8").split("\n").flatMap((line, i) => {
      const kinds = EXPECTED.exec(line)?.[1];
      return kinds === undefined ? [] : kinds.split(/, */).map((kind) => ({ file, line: i + 1, kind }));
    }));
  const unexpected = sites.filter((w) => !expected.some((e) => e.file === w.file && e.line === w.line && e.kind === w.kind));
  const missed = expected.filter((e) => !sites.some((w) => w.file === e.file && w.line === e.line && w.kind === e.kind));
  for (const w of unexpected) console.log(`unexpected: ${show(w)}`);
  for (const e of missed) console.log(`missed: ${e.file}:${e.line}  [${e.kind}]`);
  console.log(`${expected.length} expected reports, ${expected.length - missed.length} made, ${unexpected.length} unexpected`);
  process.exitCode = unexpected.length || missed.length ? 1 : 0;
} else {
  const failing = sites.filter((w) => w.reason === null);
  if (args.includes("--list"))
    for (const w of sites) console.log(`${show(w)}${w.reason === null ? "" : `\n    asserted: ${w.reason}`}`);
  else for (const w of failing) console.log(`${REASONED.includes(w.kind) ? "no reason" : "error"}: ${show(w)}`);
  const counts = KINDS.map((kind) => `${sites.filter((w) => w.kind === kind).length} \`${kind}\``);
  console.log(`\n${counts.join(", ")} in ${new Set(sites.map((w) => w.file)).size} of ${files.length} files;` +
    ` ${sites.length - failing.length} assertions with a reason, ${failing.length} errors`);
  process.exitCode = failing.length ? 1 : 0;
}
