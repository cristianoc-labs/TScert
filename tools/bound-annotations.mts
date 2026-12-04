// The preconditions of a function declaration (RFC #115, the draft
// docs/drafts/checked-bound-annotations.md; ARITHMETIC.md, 
// "Preconditions"): a `@requires C` tag of the declaration's leading JSDoc
// comment, read from the source text, its clause parsed here and elaborated
// to index facts at the call's positions (`HeapKnowledge.IndexFact`: 0 the
// receiver, i + 1 the i-th actual).
//
// The clause language read here combines linear atoms over the
// declaration's parameters, with linear disjunction and negation after guards:
//
//   K ::= G || K | C        G ::= p === null | p === undefined | p === true | p === false
//   C ::= C && C | C || C | !C | (C) | A | forall i in p: B | forall i < n of p: B
//   A ::= safeInteger(p) | E rel E | p !== p      rel ∈ { <, <=, >, >=, === }
//   E ::= n | p | p.length | n * p | n * p.length | E + E | E - E | -E | (E)
//   p ::= x | p.f
//   B ::= A' && B | A'      A' an atom over E, i, p[i], its paths and lengths
//
// with n an integer literal, x a parameter and f a field name: a path `p`
// reads the named data fields from the parameter in turn, each a required
// field of the record type the path before it has. A value term `p` is a
// path the clause states a safe integer, or whose type, past the clause's
// guards, is the verifier's `SafeInt` at every arm (`PathType` "int"): the
// comparison's facts state its integrality of themselves, and every call
// establishes them; `p.length` is the length of an
// array or the length of a typed array the path's type names. Each
// atom's meaning is the index facts it elaborates to: `safeInteger(x)` is
// `int(x)`, `safeInteger(p.f)` the fact `p.f ≤ 2^53 - 1`, which holds of a
// path exactly where it reads a safe integer; a comparison is the linear fact
// over the integers its terms denote (`HeapKnowledge.Term`, a root position,
// a path and a kind), with every sum, difference and product it computes
// stated a safe integer. Where those facts hold, each side of the comparison
// evaluates under JavaScript's arithmetic to that safe integer exactly, so the
// comparison's answer is the fact's. A guarded clause `G || K`
// (ARITHMETIC.md, "Guarded clauses") wraps each fact `K` elaborates to in
// a guarded fact: it holds where `G`'s path reads the tag's value, or the
// fact holds; each path after a guard is resolved where the guard's test
// fails, its type without the tag (an optional field read as present where
// it is not `undefined`). A clause executes no property read: it states what
// the reads denote in the heap a call starts in. A quantified atom
// `forall i in p: B`, the clause's last, states its body of every index `i`
// below `p.length`, of its element `p[i]` and of the clause's other terms
// (ARITHMETIC.md, "Quantified clauses"; `IndexFact.every`). `p !== q` of two
// paths whose types are arrays states that their arrays hold different
// spines (ARITHMETIC.md, "Spine separation"; `IndexFact.spineApart`); a path
// that may be a typed array, or is no array, is refused. Every other
// form of the draft's grammar (`old`, computed keys) is refused with the clause's location, as is a path whose field no type
// resolves. A postcondition uses the same language with `result` at position
// zero and parameters one position after their call positions. Its facts
// hold in the return heap. Unconditional precondition integrality clauses
// permit value terms; the return check proves every resulting fact.
//
// A type invariant (ARITHMETIC.md, "Type invariants") is an
// `@invariant C` tag of a type alias's or an interface's leading JSDoc, its
// clause in the same language over `this`'s field paths, each resolved
// through the declaration's own type or, for a sealed handle, the
// representation a `@representation R` tag beside it names. The declaration
// graph reads the tags of each declaration it collects; where a function
// declaration's parameter or result is of a type naming the record, the
// clause is elaborated with `this` at that parameter's call position, a
// conjunct of the precondition, or at the result's position `0`, a fact of
// its result (`typeInvariants`, fragment-statements.mts).
import * as ts from "typescript/unstable/ast";
import type { BodyFact, BodyVariable, ElemTarget, GuardTag, IndexBound, IndexFact, IndexShift, LinearFact, LinearTerm } from "./declaration-types.mts";
import { indexFactText, linearTermText } from "./type-graph.mts";

/** What a path's type names: an array, whose `length` is its spine's length;
 * a typed array, whose `length` is its typed-array length (`view`); a string,
 * whose `length` is its count of code units (`string`); a safe integer, each
 * arm of the type the verifier's `SafeInt` or a safe integer's literal
 * (`int`); a record or any other value (`other`); or no type a field
 * resolves (`null`). */
export type PathType = "array" | "view" | "string" | "int" | "other" | null;
/** The tags a clause's guards exclude of a path's prefix of `depth` fields,
 * where the clause holds past them. */
export type Excluded = (depth: number) => Modifies<{ values: "any"; spines: "grow" }, readonly GuardTag[]>;
/** A parameter a clause may name: its name, its call position, and the type
 * a path of fields read from it has (`at`, the parameter's own at `[]`), each
 * prefix's type without the tags `excluded` names, an optional field read
 * where `undefined` is excluded of it, or, at the path's end, where
 * `optionalLast`. */
/** A name a clause reads: its position, and, where the clause may read it in
 * the entry state (`old(…)`), the entry's position holding it. */
export type ClauseParameter = { name: string; position: number; entry?: number;
  at: (path: readonly string[], excluded?: Excluded, optionalLast?: boolean) => Modifies<{ values: "any"; spines: "grow" }, PathType> };

/** The text of each `@requires` tag of the last JSDoc comment (`/** … *\/`)
 * in a declaration's leading trivia, with each line's leading `*` removed. */
export function requiresTags(trivia: string): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return tagsOf(trivia, "requires");
}

/** The normal-return clauses of a function declaration. */
export function ensuresTags(trivia: string): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return tagsOf(trivia, "ensures");
}

/** The `@callbackRequires` clauses of a function declaration. */
export function callbackRequiresTags(trivia: string): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return tagsOf(trivia, "callbackRequires");
}

/** One parsed `@callbackRequires cb: (a1, ..., aK) => clause` header and body. */
export type ParsedCallbackRequiresTag = {
  readonly cbName: string;
  readonly cbParams: readonly string[];
  readonly clause: string;
};

/** Mechanically parse a `@callbackRequires` tag body `cb: (a1, ..., aK) => clause`. */
export function parseCallbackRequiresTag(
  text: string,
): Modifies<{ values: "any"; spines: "grow" }, ParsedCallbackRequiresTag | string> {
  const m = /^([A-Za-z_$][\w$]*)\s*:\s*\(([^)]*)\)\s*=>\s*([\s\S]+)$/.exec(text.trim());
  if (m === null) return `@callbackRequires must have the form "cb: (a1, ..., aK) => clause", got "${text}"`;
  const cbName = m[1] ?? "";
  const rawParams = (m[2] ?? "").trim();
  const clause = (m[3] ?? "").trim();
  if (clause.length === 0) return `@callbackRequires ${cbName} has an empty clause`;
  const cbParams: string[] = [];
  const seen = new Set<string>();
  if (rawParams.length > 0) {
    const parts = rawParams.split(",");
    for (let i = 0; i < parts.length; i++) {
      const part = parts[i];
      if (part === undefined) continue;
      const p = part.trim();
      if (!/^[A-Za-z_$][\w$]*$/.test(p)) return `@callbackRequires ${cbName} has invalid parameter name "${p}"`;
      if (seen.has(p)) return `@callbackRequires ${cbName} has duplicate parameter name "${p}"`;
      seen.add(p);
      cbParams.push(p);
    }
  }
  return { cbName, cbParams, clause };
}

/** The leading JSDoc of a function literal or its binding statement.
 * A statement's clauses apply to each function literal it binds. */
export function closureRequiresTags(node: ts.Node): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  const file = node.getSourceFile();
  const own = requiresTags(file.text.slice(node.pos, node.getStart(file)));
  let owner = node;
  while (ts.isParenthesizedExpression(owner.parent)) owner = owner.parent;
  if (ts.isVariableDeclaration(owner.parent) && owner.parent.initializer === owner) {
    owner = owner.parent;
    if (ts.isVariableDeclarationList(owner.parent) && ts.isVariableStatement(owner.parent.parent)) owner = owner.parent.parent;
  }
  return [...new Set([...own, ...requiresTags(file.text.slice(owner.pos, owner.getStart(file)))])];
}

/** The leading JSDoc `@requires` tags of a function type node, its enclosing
 * type alias declaration (when the function type is the alias's body), or its
 * enclosing parameter declaration (when the function type is the parameter's
 * type annotation). */
export function functionTypeRequiresTags(node: ts.FunctionTypeNode): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  const file = node.getSourceFile();
  const own = requiresTags(file.text.slice(node.pos, node.getStart(file)));
  let owner: ts.Node = node;
  while (ts.isParenthesizedTypeNode(owner.parent)) owner = owner.parent;
  const parent = owner.parent;
  const extra = (ts.isTypeAliasDeclaration(parent) && parent.type === owner) ||
      (ts.isParameterDeclaration(parent) && parent.type === owner)
    ? requiresTags(file.text.slice(parent.pos, parent.getStart(file)))
    : [];
  return [...new Set([...extra, ...own])];
}

/** The text of each `@invariant` tag in the last leading JSDoc comment. */
export function invariantTags(trivia: string): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return tagsOf(trivia, "invariant");
}

/** The text of each `@representation` tag of the last JSDoc comment in a
 * type declaration's leading trivia, alike. */
export function representationTags(trivia: string): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return tagsOf(trivia, "representation");
}

/** Whether a precondition may name a parameter: a name, not a rest. An
 * optional or defaulted one is named at its call position, where its input
 * slot holds the call's actual, `undefined` where the call passes none; the
 * default replaces it in the body, after the entry (ARITHMETIC.md,
 * "Preconditions"). */
export function clauseParameterName(p: ts.ParameterDeclaration): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  return !p.dotDotDotToken && ts.isIdentifier(p.name);
}

/** Whether a parameter is a plain required name: no rest, default or `?`,
 * and no pattern. Its input slot holds the call's actual at its position. */
export function plainParameter(p: ts.ParameterDeclaration): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  return !p.dotDotDotToken && !p.initializer && !p.questionToken && ts.isIdentifier(p.name);
}

/** Whether a function's body writes no binding of the parameter `p`'s
 * name: no assignment, compound or logical assignment, update,
 * destructuring assignment or `for` head anywhere in it targets that name,
 * a same-named binding of a nested scope's included. The parameter's input
 * slot then holds the call's actual at every return (ARITHMETIC.md,
 * "Type invariants"). */
export function parameterKept(p: ts.ParameterDeclaration, body: ts.Node | undefined): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  if (!ts.isIdentifier(p.name)) return false;
  if (body === undefined) return true;
  const name = p.name.text;
  const targets = (e: ts.Node): boolean => {
    while (ts.isParenthesizedExpression(e)) e = e.expression;
    if (ts.isIdentifier(e)) return e.text === name;
    if (ts.isArrayLiteralExpression(e)) return e.elements.some(targets);
    if (ts.isObjectLiteralExpression(e)) return e.properties.some((q) =>
      ts.isShorthandPropertyAssignment(q) ? ts.isIdentifier(q.name) && q.name.text === name
        : ts.isPropertyAssignment(q) ? targets(q.initializer)
        : ts.isSpreadAssignment(q) ? targets(q.expression) : false);
    if (ts.isSpreadElement(e)) return targets(e.expression);
    if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken) return targets(e.left);
    return false;
  };
  const writes = (n: ts.Node): boolean => {
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
        n.operatorToken.kind <= ts.SyntaxKind.LastAssignment && targets(n.left)) return true;
    if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) &&
        (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken) &&
        targets(n.operand)) return true;
    if ((ts.isForOfStatement(n) || ts.isForInStatement(n)) && !ts.isVariableDeclarationList(n.initializer) &&
        targets(n.initializer)) return true;
    return !!n.forEachChild((c) => writes(c) || undefined);
  };
  return !writes(body);
}

/** Which type invariants an importer reads of an imported function
 * declaration of the program's sources (`writtenImport`): by its
 * declaration's parameters in order, `this` included (`receiver`), those of
 * each plain required name's type, where it is not async, at its returns too
 * where its body writes no binding of its name (`kept`, `parameterKept`);
 * and its result type's, where it is not async. Written postconditions carry
 * their clauses and parameter names, or null for an unsupported signature. */
export type ImportedInvariants = { receiver: boolean; params: readonly boolean[]; kept: readonly boolean[];
  result: boolean; ensures: readonly string[]; ensuresParameters: readonly string[] | null };

/** The JSDoc tags a program's annotations are written in (ANNOTATIONS.md):
 * every reader of a tag names it from this list, through `tagsOf` and
 * `statesTag`. */
export const annotationTags = ["requires", "ensures", "invariant", "representation", "stable", "callbackRequires"] as const;
export type AnnotationTag = (typeof annotationTags)[number];

/** Whether the last JSDoc comment in a leading trivia states the tag `name`,
 * a tag carrying no clause. */
export function statesTag(trivia: string, name: AnnotationTag): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  const open = trivia.lastIndexOf("/**");
  const close = open < 0 ? -1 : trivia.indexOf("*/", open + 3);
  return close >= 0 && new RegExp(`(^|[\\s*])@${name}\\b`).test(trivia.slice(open + 3, close));
}

function tagsOf(trivia: string, name: AnnotationTag): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  const open = trivia.lastIndexOf("/**");
  if (open < 0) return [];
  const close = trivia.indexOf("*/", open + 3);
  if (close < 0) return [];
  const lines = trivia.slice(open + 3, close).split("\n").map(l => l.replace(/^\s*\*?\s?/, ""));
  const tags: string[] = [];
  let current: string[] | null = null;
  for (const line of lines) {
    const tag = /^@(\w+)\b(.*)$/.exec(line.trim());
    if (tag) {
      if (current) tags.push(current.join(" "));
      current = tag[1] === name ? [tag[2] ?? ""] : null;
    } else if (current) current.push(line);
  }
  if (current) tags.push(current.join(" "));
  return tags.map(t => t.trim());
}

type Token = { k: "num"; v: number } | { k: "name"; v: string } | { k: "op"; v: string };

function tokens(text: string): Modifies<{ values: "any"; spines: "grow" }, Token[] | string> {
  const out: Token[] = [];
  let i = 0;
  while (i < text.length) {
    const c = text[i] ?? "";
    if (/\s/.test(c)) { i++; continue; }
    const hex = /^0[xX][0-9a-fA-F]+/.exec(text.slice(i));
    if (hex) {
      const v = Number(hex[0]);
      if (!Number.isSafeInteger(v)) return `the literal ${hex[0]} is no safe integer`;
      out.push({ k: "num", v }); i += hex[0].length; continue;
    }
    const num = /^\d+/.exec(text.slice(i));
    if (num) {
      const v = Number(num[0]);
      if (!Number.isSafeInteger(v)) return `the literal ${num[0]} is no safe integer`;
      out.push({ k: "num", v }); i += num[0].length; continue;
    }
    const name = /^[A-Za-z_$][\w$]*/.exec(text.slice(i));
    if (name) { out.push({ k: "name", v: name[0] }); i += name[0].length; continue; }
    const op = /^(===|!==|<=|>=|&&|\|\||[!<>+\-*&().,:\[\]])/.exec(text.slice(i));
    if (op) { out.push({ k: "op", v: op[0] }); i += op[0].length; continue; }
    return `the clause has a character outside its language: ${c}`;
  }
  return out;
}

/** A linear expression: coefficients by term and a constant, a term a
 * parameter's name or `xs.length`, and the subexpressions JavaScript computes
 * on the way (`steps`), each a sum, difference or product. */
type Linear = { terms: Map<string, number>; constant: number; steps: Linear[] };
type BoundExpr = { base: string | null; offset: number };
type Atom = { k: "safeInteger"; of: string } | { k: "compare"; op: string; left: Linear; right: Linear } |
  { k: "forall"; binder: string; array: string; start: BoundExpr | null; stop: BoundExpr | null; elemGuards: Guard[]; body: Atom[][] } |
  { k: "distinct"; left: string; right: string } |
  { k: "elemTag"; elem: string; tag: GuardTag; negated: boolean };
/** A guard `p === tag ||`, and a clause: its guards in order, then its
 * conjunction. */
type Guard = { path: string; tag: GuardTag };
type Clause = { guards: Guard[]; atoms: Atom[] };

function parseClause(ts: Token[], indexExprs: Map<string, Linear> = new Map()):
    Modifies<{ values: "any"; spines: "grow" }, { clauses: Clause[]; error?: never } | { error: string; clauses?: never }> {
  let at: number = 0;
  let error: string | null = null;
  const getError = (): Modifies<{}, string | null> => error;
  const fail = (msg: string): Modifies<{ values: "any"; spines: "grow" }, null> => {
    if (error === null) error = msg;
    return null;
  };
  const peek = (): Modifies<{}, Token | undefined> => ts[at];
  const take = (): Modifies<{ values: "any"; spines: "grow" }, Token | undefined> => ts[at++];
  const isOp = (v: string): Modifies<{}, boolean> => { const t = peek(); return t !== undefined && t.k === "op" && t.v === v; };
  const expect = (v: string): Modifies<{ values: "any"; spines: "grow" }, boolean> => {
    if (!isOp(v)) { fail(`the clause expects ${v}`); return false; }
    at++;
    return true;
  };
  const done = (): Modifies<{}, boolean> => at === ts.length;
  const isGroupedDisjunction = (): Modifies<{}, boolean> => {
    if (!isOp("(")) return false;
    let depth = 0;
    for (let i = at; i < ts.length; i++) {
      const tok = ts[i];
      if (!tok) break;
      if (tok.k === "op" && tok.v === "(") { depth++; continue; }
      if (tok.k === "op" && tok.v === ")") { depth--; if (depth === 0) return false; continue; }
      if (tok.k === "op" && (tok.v === "&&" || tok.v === "||" || tok.v === "!" ||
          tok.v === "<" || tok.v === "<=" || tok.v === ">" || tok.v === ">=" ||
          tok.v === "===" || tok.v === "!==")) return true;
      if (tok.k === "name" && (tok.v === "forall" || tok.v === "safeInteger")) return true;
    }
    return false;
  };
  /** A path: a parameter and the field names read from it, `.`-separated. */
  const variable = (): Modifies<{ values: "any"; spines: "grow" }, string | null> => {
    const x = take();
    if (!x || x.k !== "name") return fail("a product is an integer literal times a parameter's path");
    const names = [x.v];
    while (isOp(".")) {
      at++;
      const f = take();
      if (!f || f.k !== "name") return fail("a path reads named fields");
      names.push(f.v);
    }
    return names.join(".");
  };
  /** A prefix clause's base term: a path, or `old(p)`, the path read in the
   * entry state. */
  const stop = (): Modifies<{ values: "any"; spines: "grow" }, string | null> => {
    const t = peek();
    if (t?.k === "name" && t.v === "old" && ts[at + 1]?.k === "op" && ts[at + 1]?.v === "(") {
      at += 2;
      const inner = variable();
      if (inner === null || !expect(")")) return null;
      return `old(${inner})`;
    }
    return variable();
  };
  /** An affine interval bound: an integer literal `c` or `-c`, or a path /
   * `old(p)` optionally shifted by `+ c` or `- c`. */
  const boundExpr = (): Modifies<{ values: "any"; spines: "grow" }, BoundExpr | null> => {
    const t = peek();
    if (!t) return fail("the clause ends inside a `forall` bound");
    if (isOp("-")) {
      at++;
      const n = take();
      if (!n || n.k !== "num") return fail("a `forall` bound after `-` expects an integer literal");
      return { base: null, offset: -n.v };
    }
    if (t.k === "num") {
      at++;
      return { base: null, offset: t.v };
    }
    const base = stop();
    if (base === null) return null;
    let offset = 0;
    if (isOp("+") || isOp("-")) {
      const sign = isOp("+") ? 1 : -1;
      at++;
      const n = take();
      if (!n || n.k !== "num") return fail("a `forall` bound offset expects an integer literal");
      offset = sign * n.v;
    }
    return { base, offset };
  };
  /** A path, or the element `p[expr]` a path's array holds at an index path or an affine `forall` index. */
  const element = (path: string): Modifies<{ values: "any"; spines: "grow" }, string | null> => {
    if (!isOp("[")) return path;
    at++;
    const idx = sum();
    if (idx === null || !expect("]")) return null;
    for (const k of idx.terms.keys()) {
      if (k.includes("[")) return fail("an array index expression cannot contain another index");
    }
    const entries: [string, number][] = [];
    for (const [k, c] of idx.terms) if (c !== 0) entries.push([k, c]);
    const only = entries.length === 1 ? entries[0] : undefined;
    let inside: string;
    if (only !== undefined && only[1] === 1 && idx.constant === 0) {
      inside = only[0];
    } else if (only !== undefined && only[1] === 1 && idx.constant > 0 && !only[0].includes(".")) {
      inside = `${only[0]}+${idx.constant}`;
    } else {
      const parts: string[] = [];
      for (const [k, c] of entries.sort(([a], [b]) => a < b ? -1 : a > b ? 1 : 0)) {
        parts.push(c === 1 ? k : c === -1 ? `-${k}` : `${c}*${k}`);
      }
      if (idx.constant !== 0 || parts.length === 0) parts.push(String(idx.constant));
      inside = parts.join("+");
    }
    indexExprs.set(inside, idx);
    let out = `${path}[${inside}]`;
    while (isOp(".")) {
      at++;
      const f = take();
      if (!f || f.k !== "name") return fail("an element path reads named fields");
      out += `.${f.v}`;
    }
    return out;
  };
  const product = (): Modifies<{ values: "any"; spines: "grow" }, Linear | null> => {
    if (isOp("-")) {
      at++;
      const p = product();
      return p === null ? null : scale(p, -1);
    }
    if (isOp("(")) {
      at++;
      const e = sum();
      if (e === null) return null;
      if (isOp("&")) {
        at++;
        const m = take();
        if (!m || m.k !== "num" || !Number.isInteger(m.v) || m.v < 0 || m.v >= 0x80000000)
          return fail("a bitmask is a nonnegative 31-bit integer literal");
        if (!expect(")")) return null;
        const entries = [...e.terms];
        const first = entries[0];
        if (e.constant !== 0 || entries.length !== 1 || first === undefined || first[1] !== 1)
          return fail("`&` applies to a single term");
        if (first[0].includes("&")) return fail("nested bitmasks are not supported");
        return { terms: new Map([[`${first[0]}&${m.v}`, 1]]), constant: 0, steps: [] };
      }
      if (!expect(")")) return null;
      return e;
    }
    const t = peek();
    if (!t) return fail("the clause ends inside a term");
    if (t.k === "num") {
      at++;
      if (isOp("*")) {
        at++;
        const v = variable();
        if (v === null) return null;
        const el = element(v);
        if (el === null) return null;
        return computed({ terms: new Map([[el, t.v]]), constant: 0, steps: [] });
      }
      return { terms: new Map(), constant: t.v, steps: [] };
    }
    // `old(p)`: the term `p` in the entry state (ARITHMETIC.md, "Two-state
    // postconditions"), a path or its length.
    if (t.k === "name" && t.v === "old" && ts[at + 1]?.k === "op" && ts[at + 1]?.v === "(") {
      at += 2;
      const inner = variable();
      if (inner === null || !expect(")")) return null;
      return { terms: new Map([[`old(${inner})`, 1]]), constant: 0, steps: [] };
    }
    if (t.k === "name") {
      const v = variable();
      if (v === null) return null;
      const el = element(v);
      if (el === null) return null;
      return { terms: new Map([[el, 1]]), constant: 0, steps: [] };
    }
    return fail(`the clause has ${t.v} where a term is expected`);
  };
  const sum = (): Modifies<{ values: "any"; spines: "grow" }, Linear | null> => {
    let e = product();
    if (e === null) return null;
    while (isOp("+") || isOp("-")) {
      const sign = isOp("+") ? 1 : -1;
      at++;
      const p = product();
      if (p === null) return null;
      e = computed(add(e, p, sign));
    }
    return e;
  };
  const guard = (): Modifies<{ values: "any"; spines: "grow" }, Guard | null> => {
    const x = peek();
    if (!x || x.k !== "name" || x.v === "safeInteger") return null;
    const path = variable();
    if (path === null) return null;
    const eq = isOp("===");
    const ne = !eq && isOp("!==");
    if (!eq && !ne) return null;
    at++;
    const v = take();
    if (!v || v.k !== "name") return null;
    const val = v.v;
    if (val !== "null" && val !== "undefined" && val !== "true" && val !== "false") return null;
    if (!isOp("||")) return null;
    at++;
    const tag: GuardTag = eq ? val
      : val === "null" ? "notNull" : val === "undefined" ? "notUndefined" : val === "true" ? "notTrue" : "notFalse";
    return { path, tag };
  };
  const elemGuard = (): Modifies<{ values: "any"; spines: "grow" }, Guard | null> => {
    const x = peek();
    if (!x || x.k !== "name" || x.v === "safeInteger") return null;
    const base = variable();
    if (base === null) return null;
    const path = element(base);
    if (path === null) return null;
    if (!path.includes("[")) return null;
    if (!isOp("===")) return null;
    at++;
    const v = take();
    if (!v || v.k !== "name") return null;
    const val = v.v;
    if (val !== "null" && val !== "undefined" && val !== "true" && val !== "false") return null;
    if (!isOp("||")) return null;
    at++;
    return { path, tag: val };
  };
  const atom = (): Modifies<{ values: "any"; spines: "grow" }, Atom | null> => {
    const t = peek();
    // `forall [lo <=] i [< hi of | in] p: C`: the rest of the clause is its body.
    if (t && t.k === "name" && t.v === "forall") {
      at++;
      let start: BoundExpr | null = null;
      let binder: string;
      const first = peek();
      const next = ts[at + 1];
      if (first && first.k === "name" && ((next?.k === "name" && next.v === "in") || (next?.k === "op" && next.v === "<"))) {
        at++;
        binder = first.v;
      } else {
        start = boundExpr();
        if (start === null || !expect("<=")) return null;
        const b = take();
        if (!b || b.k !== "name") return fail("`forall` names its index after `<=`");
        binder = b.v;
      }
      let stopBound: BoundExpr | null = null;
      if (isOp("<")) {
        at++;
        stopBound = boundExpr();
        if (stopBound === null) return null;
      }
      const word = take();
      if (!word || word.k !== "name" || word.v !== (stopBound === null ? "in" : "of"))
        return fail("`forall` expects `in P` or `< bound of P`");
      const array = variable();
      if (array === null || !expect(":")) return null;
      const elemGuards: Guard[] = [];
      for (;;) {
        const saved = at;
        const g = elemGuard();
        if (getError() !== null) return null;
        if (g === null) { at = saved; break; }
        elemGuards.push(g);
      }
      const body = disjunction();
      if (body === null) return null;
      for (const bs of body) for (const a of bs) if (a.k === "forall") return fail("a `forall` body states no `forall`");
      return { k: "forall", binder, array, start, stop: stopBound, elemGuards, body };
    }
    if (t && t.k === "name" && t.v === "safeInteger") {
      at++;
      if (!expect("(")) return null;
      const x = peek();
      if (!x || x.k !== "name") return fail("`safeInteger` takes a parameter's path");
      const v = variable();
      if (v === null) return null;
      const of = element(v);
      if (of === null || !expect(")")) return null;
      return { k: "safeInteger", of };
    }
    // `p !== q` of two array paths (ARITHMETIC.md, "Spine separation"), or
    // `p[q] === tag` / `p[q] !== tag` on an indexed array element.
    if (t && t.k === "name") {
      const saved = at;
      const v = variable();
      if (v === null) return null;
      const left = element(v);
      if (left === null) return null;
      if (isOp("!==")) {
        at++;
        const r = peek();
        if (left.includes("[")) {
          if (r && r.k === "name" && (r.v === "null" || r.v === "undefined" || r.v === "true" || r.v === "false")) {
            at++;
            return { k: "elemTag", elem: left, tag: r.v, negated: true };
          }
        } else if (r && r.k === "name") {
          const right = variable();
          if (right === null) return null;
          if (!isOp("+") && !isOp("-") && !isOp("[") && !isOp("&"))
            return { k: "distinct", left, right };
        }
      } else if (left.includes("[") && isOp("===")) {
        at++;
        const r = peek();
        if (r && r.k === "name" && (r.v === "null" || r.v === "undefined" || r.v === "true" || r.v === "false")) {
          at++;
          return { k: "elemTag", elem: left, tag: r.v, negated: false };
        }
      }
      at = saved;
    }
    const left = sum();
    if (left === null) return null;
    const op = take();
    if (!op || op.k !== "op" || !["<", "<=", ">", ">=", "===", "!=="].includes(op.v))
      return fail("an atom compares two terms with <, <=, >, >=, === or !==");
    const right = sum();
    if (right === null) return null;
    return { k: "compare", op: op.v, left, right };
  };
  const booleanPrimary = (): Modifies<{ values: "any"; spines: "grow" }, Atom[][] | null> => {
    if (isOp("!")) {
      at++;
      const body = booleanPrimary();
      if (body === null) return null;
      let out: Atom[][] = [[]];
      for (const conjunction of body) {
        const negated: Atom[] = [];
        for (const a of conjunction) {
          if (a.k === "elemTag") { negated.push({ ...a, negated: !a.negated }); continue; }
          if (a.k !== "compare") return fail("negation requires linear comparisons");
          if (a.op === "===") { negated.push({ ...a, op: "<" }, { ...a, op: ">" }); continue; }
          const op = a.op === "<" ? ">=" : a.op === "<=" ? ">" : a.op === ">" ? "<="
            : a.op === ">=" ? "<" : a.op === "!==" ? "===" : undefined;
          if (op === undefined) return fail("unsupported negated comparison");
          negated.push({ ...a, op });
        }
        if (out.length * negated.length > 64) return fail("the clause has more than 64 alternatives");
        const next: Atom[][] = [];
        for (const a of out) for (const b of negated) next.push([...a, b]);
        out = next;
      }
      return out;
    }
    if (isGroupedDisjunction()) {
      at++;
      const out = disjunction();
      if (out === null || !expect(")")) return null;
      return out;
    }
    const a = atom();
    return a === null ? null : [[a]];
  };
  const booleanConjunction = (): Modifies<{ values: "any"; spines: "grow" }, Atom[][] | null> => {
    let out = booleanPrimary();
    if (out === null) return null;
    while (isOp("&&")) {
      at++;
      const right = booleanPrimary();
      if (right === null) return null;
      if (out.length * right.length > 64) return fail("the clause has more than 64 alternatives");
      const next: Atom[][] = [];
      for (const a of out) for (const b of right) next.push([...a, ...b]);
      out = next;
    }
    return out;
  };
  const disjunction = (): Modifies<{ values: "any"; spines: "grow" }, Atom[][] | null> => {
    let out = booleanConjunction();
    if (out === null) return null;
    while (isOp("||")) {
      at++;
      const more = booleanConjunction();
      if (more === null) return null;
      out = [...out, ...more];
    }
    if (out.length > 64) return fail("the clause has more than 64 alternatives");
    return out;
  };
  const guards: Guard[] = [];
  for (;;) {
    const saved = at;
    const g = guard();
    const err = getError();
    if (err !== null) return { error: err };
    if (g === null) { at = saved; break; }
    guards.push(g);
  }
  const alternatives = disjunction();
  if (alternatives === null) return { error: getError() ?? "invalid clause" };
  if (!done()) return { error: "unexpected token after the clause" };
  const clauses: Clause[] = [];
  for (const atoms of alternatives) clauses.push({ guards, atoms });
  return { clauses };
}

function add(a: Linear, b: Linear, sign: number): Modifies<{ values: "any"; spines: "grow" }, Linear> {
  const terms = new Map(a.terms);
  for (const [x, c] of b.terms) terms.set(x, (terms.get(x) ?? 0) + sign * c);
  return { terms, constant: a.constant + sign * b.constant, steps: [...a.steps, ...b.steps] };
}
/** `-e`, which JavaScript computes exactly. */
function scale(a: Linear, k: number): Modifies<{ values: "any"; spines: "grow" }, Linear> {
  const terms = new Map<string, number>();
  for (const [x, c] of a.terms) terms.set(x, k * c);
  return { terms, constant: k * a.constant, steps: a.steps };
}
/** A subexpression JavaScript computes, recorded among its steps. */
function computed(e: Linear): Modifies<{ values: "any"; spines: "grow" }, Linear> {
  return { ...e, steps: [...e.steps, { terms: e.terms, constant: e.constant, steps: [] }] };
}

function bodyPositions(f: BodyFact): Modifies<{ values: "any"; spines: "grow" }, number[]> {
  if (f.guarded !== undefined) {
    const t = f.guarded.target;
    const out: number[] = [];
    if (t.parallel !== undefined) {
      out.push(t.parallel.slot);
      for (const [x] of t.parallel.shift.terms) out.push(x.slot);
    }
    for (const p of bodyPositions(f.guarded.body)) out.push(p);
    return out;
  }
  if (f.bodyEither !== undefined) return [...bodyPositions(f.bodyEither.left), ...bodyPositions(f.bodyEither.right)];
  if (f.either !== undefined) return [...bodyPositions(f.either.left), ...bodyPositions(f.either.right)];
  const form = f.le !== undefined ? f.le.form : f.ne.form;
  const out: number[] = [];
  for (const [x] of form) {
    if (typeof x === "string" || x.project !== undefined || x.offset !== undefined) continue;
    if (x.parallel !== undefined) {
      out.push(x.parallel.slot);
      for (const [t] of x.parallel.shift.terms) out.push(t.slot);
    } else {
      out.push(x.free.t.slot);
    }
  }
  return out;
}

function isBodyClauseOnly(f: BodyFact): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  return f.guarded !== undefined || f.bodyEither !== undefined;
}

function splitMask(key: string): Modifies<{ values: "any"; spines: "grow" }, { base: string; mask: number | null } | null> {
  const amp = key.indexOf("&");
  if (amp < 0) return { base: key, mask: null };
  const mask = Number(key.slice(amp + 1));
  if (!Number.isInteger(mask) || mask < 0 || mask >= 0x80000000) return null;
  return { base: key.slice(0, amp), mask };
}

/** The positions an index fact names. */
export function indexFactPositions(f: IndexFact): Modifies<{ values: "any"; spines: "grow" }, number[]> {
  if (f.either !== undefined) {
    const either = f.either;
    const out = indexFactPositions(either.left);
    for (const p of indexFactPositions(either.right)) out.push(p);
    return out;
  }
  if (f.guarded !== undefined) {
    const guarded = f.guarded;
    const out = [guarded.slot];
    for (const p of indexFactPositions(guarded.body)) out.push(p);
    return out;
  }
  if (f.index !== undefined) return [f.index.slot];
  if (f.int !== undefined) return [f.int.slot];
  if (f.pastSafe !== undefined) return [f.pastSafe.slot];
  if (f.bound !== undefined) return [f.bound.array, f.bound.index];
  if (f.element !== undefined) {
    const element = f.element;
    const out: number[] = [element.value, element.array];
    for (const [t] of element.index.terms) out.push(t.slot);
    return out;
  }
  if (f.fieldRead !== undefined) return [f.fieldRead.value, f.fieldRead.object];
  if (f.every !== undefined) {
    const every = f.every;
    const out: number[] = [every.slot];
    if (every.start.base !== null) out.push(every.start.base.slot);
    if (every.stop.base !== null) out.push(every.stop.base.slot);
    for (const b of every.body) for (const p of bodyPositions(b)) out.push(p);
    return out;
  }
  if (f.atIndex !== undefined) {
    const atIndex = f.atIndex;
    const out: number[] = [atIndex.slot];
    for (const [t] of atIndex.index.terms) out.push(t.slot);
    for (const p of bodyPositions(atIndex.body)) out.push(p);
    return out;
  }
  if (f.spineApart !== undefined) return [f.spineApart.slot, f.spineApart.other];
  if (f.elemSpineApart !== undefined) return [f.elemSpineApart.slot, f.elemSpineApart.other];
  if (f.bufferApart !== undefined) return [f.bufferApart.slot, f.bufferApart.other];
  if (f.apart !== undefined) return [f.apart.slot, f.apart.other];
  if (f.same !== undefined) return [f.same.slot, f.same.other];
  if (f.linear !== undefined) {
    const F = f.linear.fact;
    const form = F.le !== undefined ? F.le.form : F.ne.form;
    const out: number[] = [];
    for (const [t] of form) out.push(t.slot);
    return out;
  }
  return [f.length.array, f.length.length];
}

/** The names a clause's paths start at, each once, in order: every name not
read as a field, a `forall`'s index or the clause's own words. A loop
invariant's clause names the bindings in scope at the loop's head. */
export function clauseRoots(text: string): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return rootsOf(text, false);
}

/** The names a clause's paths start at in the current state: outside
 * `old(…)`. */
export function clauseCurrentRoots(text: string): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return rootsOf(text, true);
}

function rootsOf(text: string, current: boolean): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  const ts = tokens(text);
  if (typeof ts === "string") return [];
  const words = new Set(["forall", "in", "safeInteger", "null", "undefined", "true", "false"]);
  const binders = new Set<string>();
  const ofPositions = new Set<number>();
  for (let i = 0; i < ts.length; i++) {
    const t = ts[i];
    if (!t || t.k !== "name" || t.v !== "forall") continue;
    const colon = ts.findIndex((tok, j) => j > i && tok.k === "op" && tok.v === ":");
    const end = colon < 0 ? ts.length : colon;
    const first = ts[i + 1];
    const second = ts[i + 2];
    if (first?.k === "name" && ((second?.k === "name" && second.v === "in") || (second?.k === "op" && second.v === "<"))) {
      binders.add(first.v);
    } else {
      for (let j = i + 1; j + 1 < end; j++) {
        if (ts[j]?.k === "op" && ts[j]?.v === "<=") {
          const b = ts[j + 1];
          if (b?.k === "name") binders.add(b.v);
          break;
        }
      }
    }
    for (let j = i + 1; j + 1 < end; j++) {
      if (ts[j]?.k === "name" && ts[j]?.v === "of" && ts[j + 1]?.k === "name") ofPositions.add(j);
    }
  }
  const roots: string[] = [];
  /** The tokens inside `old(…)`, which read the entry state. */
  const inOld = new Set<number>();
  ts.forEach((t, i) => {
    if (t.k === "name" && t.v === "old" && ts[i + 1]?.k === "op" && ts[i + 1]?.v === "(") {
      inOld.add(i);
      for (let j = i + 2; j < ts.length && !(ts[j]?.k === "op" && ts[j]?.v === ")"); j++) inOld.add(j);
    }
  });
  ts.forEach((t, i) => {
    const before = ts[i - 1];
    if (t.k !== "name") return;
    if (t.v === "old" && inOld.has(i) && !inOld.has(i - 1)) return;
    if (current && inOld.has(i)) return;
    if (ofPositions.has(i)) return;
    if (before?.k === "op" && before.v === ".") return;
    if (words.has(t.v) || binders.has(t.v) || roots.includes(t.v)) return;
    roots.push(t.v);
  });
  return roots;
}

/** The text of each `@invariant` tag of the last JSDoc comment in a loop
 * statement's leading trivia (a loop invariant), alike. */
export function loopInvariantTags(file: ts.SourceFile, loop: ts.Node): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return tagsOf(file.text.slice(loop.pos, loop.getStart(file)), "invariant");
}

/** The declaration name of each of `names` in scope where `loop` starts: the
 * nearest enclosing declaration, a loop's own `for` initializer first, then
 * each enclosing block's statements before the loop, a `for` initializer
 * around it, and an enclosing function's parameters. A name declared in a
 * pattern is found by its identifier there. */
export function loopBindings(loop: ts.Node, names: readonly string[]): Modifies<{ values: "any"; spines: "grow" }, Map<string, ts.Identifier>> {
  const found = new Map<string, ts.Identifier>();
  const take = (scope: Map<string, ts.Identifier>): void => {
    for (const [n, id] of scope) if (!found.has(n)) found.set(n, id);
  };
  const bound = (name: ts.BindingName, into: Map<string, ts.Identifier>): void => {
    if (ts.isIdentifier(name)) { if (names.includes(name.text)) into.set(name.text, name); return; }
    for (const e of name.elements) if (ts.isBindingElement(e) && e.name !== undefined) bound(e.name, into);
  };
  const declared = (list: ts.VariableDeclarationList, into: Map<string, ts.Identifier>): void => {
    for (const d of list.declarations) bound(d.name, into);
  };
  if (ts.isForStatement(loop) && loop.initializer && ts.isVariableDeclarationList(loop.initializer)) {
    const own = new Map<string, ts.Identifier>();
    declared(loop.initializer, own);
    take(own);
  }
  let child: ts.Node = loop;
  for (let n: ts.Node | undefined = loop.parent; n !== undefined; child = n, n = n.parent) {
    const scope = new Map<string, ts.Identifier>();
    if (ts.isBlock(n) || ts.isSourceFile(n) || ts.isCaseClause(n) || ts.isDefaultClause(n)) {
      for (const st of n.statements) {
        if (st === child) break;
        if (ts.isVariableStatement(st)) declared(st.declarationList, scope);
      }
    } else if (ts.isForStatement(n) && n.initializer && ts.isVariableDeclarationList(n.initializer)) {
      declared(n.initializer, scope);
    } else if (ts.isFunctionDeclaration(n) || ts.isFunctionExpression(n) || ts.isArrowFunction(n) ||
        ts.isMethodDeclaration(n) || ts.isConstructorDeclaration(n)) {
      for (const p of n.parameters) bound(p.name, scope);
    }
    take(scope);
  }
  return found;
}

/** The facts a clause elaborates to, or its refusal. The optional entry
 * assumptions permit safe-integer value terms in postconditions; their facts
 * are not part of the result, whose facts the return obligation proves. */
export function elaborateRequires(clauses: readonly string[], params: readonly ClauseParameter[], assumptions: readonly string[] = []):
    Modifies<{ values: "any"; spines: "grow" }, { facts: IndexFact[]; refused?: never } | { refused: string; facts?: never }> {
  let refused: string | null = null;
  const getRefused = (): Modifies<{}, string | null> => refused;
  const fail = (msg: string): Modifies<{ values: "any"; spines: "grow" }, null> => {
    if (refused === null) refused = msg;
    return null;
  };
  const indexExprs = new Map<string, Linear>();
  const parsed: Clause[][] = [];
  for (const text of clauses) {
    const ts = tokens(text);
    if (typeof ts === "string") return { refused: ts };
    const parsedClause = parseClause(ts, indexExprs);
    if (parsedClause.error !== undefined) return { refused: parsedClause.error };
    parsed.push(parsedClause.clauses);
  }
  let hasUndefinedGuard = false;
  for (const cs of parsed)
    for (const c of cs)
      for (const g of c.guards)
        if (g.tag === "undefined" || g.tag === "notUndefined") hasUndefinedGuard = true;
  if (hasUndefinedGuard && params.some(q => q.name === "undefined"))
    return { refused: "the clause's `undefined` is shadowed by a parameter" };
  const param = (name: string): Modifies<{ values: "any"; spines: "grow" }, ClauseParameter | null> => {
    const p = params.find(q => q.name === name);
    if (!p) return fail(`the clause names ${name}, which is no parameter of the declaration`);
    return p;
  };
  const parseElemKey = (key: string): Modifies<{ values: "any"; spines: "grow" }, { elem: string; array: string; index: string; tail: string[] } | null> => {
    const open = key.indexOf("[");
    if (open < 0) return null;
    const close = key.indexOf("]", open + 1);
    if (close < 0) return fail(`invalid indexed element ${key}`);
    const array = key.slice(0, open);
    const index = key.slice(open + 1, close);
    const idxLin = indexExprs.get(index);
    if (idxLin !== undefined) {
      const entries = [...idxLin.terms].filter(([, c]) => c !== 0);
      const only = entries.length === 1 ? entries[0] : undefined;
      if (only === undefined || only[1] !== 1 || idxLin.constant !== 0)
        return fail(`element offset ${key} is only permitted inside \`forall\``);
    } else if (index.includes("+") || index.includes("-") || index.includes("*")) {
      return fail(`element offset ${key} is only permitted inside \`forall\``);
    }
    const rest = key.slice(close + 1);
    if (rest !== "" && !rest.startsWith(".")) return fail(`invalid indexed element path ${key}`);
    const tail: string[] = rest === "" ? [] : rest.slice(1).split(".");
    return { elem: key.slice(0, close + 1), array, index, tail };
  };
  const atomsMentionElem = (atoms: readonly Atom[], elem: string): boolean => atoms.some(a => {
    if (a.k === "safeInteger") return a.of === elem || a.of.startsWith(`${elem}.`);
    if (a.k === "elemTag") return a.elem === elem;
    if (a.k === "compare") {
      const has = (e: Linear): boolean => [...e.terms.keys()].some(k => k === elem || k.startsWith(`${elem}.`)) ||
        e.steps.some(has);
      return has(a.left) || has(a.right);
    }
    return false;
  });
  /** The tags the guards before the `i`-th exclude of the prefix of
   * `depth` fields of the parameter `x`'s path. */
  const excludedBy = (guards: readonly Guard[], i: number, x: string): Excluded => (depth) =>
    guards.slice(0, i).flatMap(g => {
      const [y = "", ...fields] = g.path.split(".");
      return y === x && fields.length === depth ? [g.tag] : [];
    });
  /** The parameter and fields a path names, each field resolved past
   * the guards before the `i`-th. */
  const pathAt = (guards: readonly Guard[], i: number, key: string, optionalLast = false): Modifies<{ values: "any"; spines: "grow" }, { p: ClauseParameter; path: string[] } | null> => {
    const [x = "", ...fields] = key.split(".");
    const p = param(x);
    if (p === null) return null;
    if (fields.length > 0 && p.at(fields, excludedBy(guards, i, x), optionalLast) === null)
      return fail(`the path ${key} reads a field no record type of ${x} declares as a required data field`);
    return { p, path: fields };
  };
  /** The outer guard wrapper for a clause's disjunction. */
  const outerWrapper = (guards: readonly Guard[]): Modifies<{ values: "any"; spines: "grow" }, ((f: IndexFact) => Modifies<{ values: "any"; spines: "grow" }, IndexFact>) | null> => {
    const resolved: { slot: number; path: string[]; tag: GuardTag }[] = [];
    for (let i = 0; i < guards.length; i++) {
      const g = guards[i];
      if (g === undefined) continue;
      const hit = pathAt(guards, i, g.path, g.tag === "undefined" || g.tag === "notUndefined");
      if (hit === null) return null;
      resolved.unshift({ slot: hit.p.position, path: hit.path, tag: g.tag });
    }
    return (f: IndexFact): Modifies<{ values: "any"; spines: "grow" }, IndexFact> => {
      let body: IndexFact = f;
      for (const g of resolved) body = { guarded: { slot: g.slot, path: g.path, tag: g.tag, body } };
      return body;
    };
  };
  /** The facts each atom of a clause states (unwrapped by outer guards, which
   * are applied once around the clause's disjunction). */
  const elaborate = (clause: Clause, unguarded: Set<string>, elemGuards: Map<string, GuardTag>): Modifies<{ values: "any"; spines: "grow" }, IndexFact[] | null> => {
    const { guards, atoms } = clause;
    const intFacts: IndexFact[] = [];
    const compared: IndexFact[] = [];
    const path = (key: string): Modifies<{ values: "any"; spines: "grow" }, { p: ClauseParameter; path: string[] } | null> => pathAt(guards, guards.length, key);
    /** Whether a path's type, past the clause's guards, is a safe integer. */
    const integral = (key: string): Modifies<{ values: "any"; spines: "grow" }, boolean | null> => {
      const hit = path(key);
      if (hit === null) return null;
      return hit.p.at(hit.path, excludedBy(guards, guards.length, key.split(".")[0] ?? "")) === "int";
    };
    const value = (key: string): Modifies<{ values: "any"; spines: "grow" }, LinearTerm | null> => {
      const hit = path(key);
      if (hit === null) return null;
      return { kind: "value", slot: hit.p.position, path: hit.path };
    };
    const ints = new Set<string>(unguarded);
    for (const a of atoms) {
      if (a.k === "safeInteger" && !a.of.includes("[")) {
        const v = value(a.of);
        if (v === null) return null;
        ints.add(linearTermText(v));
      }
    }
    const term = (rawKey: string): Modifies<{ values: "any"; spines: "grow" }, LinearTerm | null> => {
      const sm = splitMask(rawKey);
      if (sm === null) return fail("a bitmask is a nonnegative 31-bit integer literal");
      const { base: key, mask } = sm;
      if (mask !== null) {
        const inner = term(key);
        if (inner === null) return null;
        if (inner.kind !== "value") return fail("`&` applies to a numeric value term");
        return inner.atEntry === true
          ? { kind: { bitMask: { mask } }, slot: inner.slot, path: inner.path, atEntry: true }
          : { kind: { bitMask: { mask } }, slot: inner.slot, path: inner.path };
      }
      // `old(p)`: the term `p` read in the entry state, at the entry's
      // position holding `p`'s root.
      if (key.startsWith("old(") && key.endsWith(")")) {
        const inner = term(key.slice(4, -1));
        if (inner === null) return null;
        const root = param(key.slice(4, -1).split(".")[0] ?? "");
        if (root === null) return null;
        if (root.entry === undefined) return fail(`\`old(…)\` reads ${root.name} in the entry state, which the clause has none of`);
        return { kind: inner.kind, slot: root.entry, path: inner.path, atEntry: true };
      }
      const names = key.split(".");
      // `p.length` of an array, a typed array or a string path is its
      // length; of any other, the field `length` read from it.
      if (names.length > 1 && names[names.length - 1] === "length") {
        const prefix = names.slice(0, -1).join(".");
        const hit = path(prefix);
        if (hit === null) return null;
        const at = hit.p.at(hit.path, excludedBy(guards, guards.length, names[0] ?? ""));
        if (at === "array") return { kind: "length", slot: hit.p.position, path: hit.path };
        if (at === "view") return { kind: "view", slot: hit.p.position, path: hit.path };
        if (at === "string") return { kind: "strLength", slot: hit.p.position, path: hit.path };
      }
      const t = value(key);
      if (t === null) return null;
      if (!ints.has(linearTermText(t))) {
        const isInt = integral(key);
        if (isInt === null) return null;
        if (!isInt) return fail(`the comparison names ${key}, which neither its type nor the clause states a safe integer`);
      }
      return t;
    };
    const negElemTags = new Map<string, GuardTag[]>();
    for (const a of atoms) {
      if (a.k !== "elemTag") continue;
      if (!a.elem.endsWith("]"))
        return fail("an element guard tests the indexed element itself (`p[q] !== tag`)");
      if (!a.negated)
        return fail(`\`${a.elem} === ${a.tag}\` may only appear as a guard disjunction \`${a.elem} === ${a.tag} || ...\``);
      const list = negElemTags.get(a.elem) ?? [];
      if (!list.includes(a.tag)) list.push(a.tag);
      negElemTags.set(a.elem, list);
    }
    const guardedHere = [...elemGuards.keys()].filter(e => atomsMentionElem(atoms, e));
    if (guardedHere.length > 1)
      return fail("a conjunction may reference at most one guarded indexed element");
    const activeGuardElem = guardedHere[0] ?? null;
    type ElemSpec = { elem: string; slot: number; path: string[]; index: LinearTerm; guard: GuardTag | null;
      p: ClauseParameter; elemExcl: Excluded };
    const elemSpecCache = new Map<string, ElemSpec>();
    const resolveElem = (elem: string): Modifies<{ values: "any"; spines: "grow" }, ElemSpec | null> => {
      const cached = elemSpecCache.get(elem);
      if (cached !== undefined) return cached;
      const parsedElem = parseElemKey(elem);
      if (getRefused() !== null) return null;
      if (parsedElem === null || parsedElem.tail.length > 0) return fail(`invalid indexed element ${elem}`);
      const root = parsedElem.array.split(".")[0] ?? "";
      const hit = path(parsedElem.array);
      if (hit === null) return null;
      const { p, path: fields } = hit;
      const ranged = p.at(fields, excludedBy(guards, guards.length, root));
      if (ranged !== "array")
        return fail(`indexed element \`${elem}\` requires an array, which ${parsedElem.array} is not`);
      const index = term(parsedElem.index);
      if (index === null) return null;
      const guard = elemGuards.get(elem) ?? null;
      const extraTags: GuardTag[] = [...(negElemTags.get(elem) ?? []), ...(guard !== null ? [guard] : [])];
      const elemDepth = fields.length + 1;
      const baseExcl = excludedBy(guards, guards.length, root);
      const elemExcl: Excluded = (depth) => depth === elemDepth ? [...baseExcl(depth), ...extraTags] : baseExcl(depth);
      const spec: ElemSpec = { elem, slot: p.position, path: fields, index, guard, p, elemExcl };
      elemSpecCache.set(elem, spec);
      return spec;
    };
    const elemVar = (spec: ElemSpec, rawKey: string): Modifies<{ values: "any"; spines: "grow" }, BodyVariable | null> => {
      const sm = splitMask(rawKey);
      if (sm === null) return fail("a bitmask is a nonnegative 31-bit integer literal");
      const { base: key, mask } = sm;
      const parsedKey = parseElemKey(key);
      if (getRefused() !== null) return null;
      if (parsedKey !== null) {
        if (parsedKey.elem !== spec.elem)
          return fail("a comparison may index at most one array element");
        const fields = parsedKey.tail;
        const length = fields.at(-1) === "length";
        if (mask !== null && length) return fail("`&` applies to a numeric value term");
        const fieldPath = length ? fields.slice(0, -1) : fields;
        const kind = spec.p.at([...spec.path, "[]", ...fieldPath], spec.elemExcl);
        if (length) {
          if (kind !== "array" && kind !== "view" && kind !== "string")
            return fail(`the element path ${key} has no length contract`);
          return { project: { kind: kind === "array" ? "length" : kind === "view" ? "view" : "strLength", path: fieldPath } };
        }
        if (!atoms.some(b => b.k === "safeInteger" && b.of === key) && kind !== "int")
          return fail(`the comparison names ${key}, which neither its type nor the clause states a safe integer`);
        if (mask !== null) {
          if (fieldPath.length > 0 && kind === null) return fail(`the element path ${key} has no field contract`);
          return { project: { kind: { bitMask: { mask } }, path: fieldPath } };
        }
        if (fieldPath.length === 0) return "elem";
        if (kind === null) return fail(`the element path ${key} has no field contract`);
        return { project: { kind: "value", path: fieldPath } };
      }
      const ft = term(rawKey);
      return ft === null ? null : { free: { t: ft } };
    };
    const usedNegElems = new Set<string>();
    for (const a of atoms) {
      if (a.k !== "safeInteger") continue;
      const pk = parseElemKey(a.of);
      if (getRefused() !== null) return null;
      const targetElem = pk !== null ? pk.elem : activeGuardElem;
      if (targetElem !== null) {
        if (activeGuardElem !== null && pk !== null && pk.elem !== activeGuardElem)
          return fail("a guarded indexed-element clause may index only its guarded element");
        const spec = resolveElem(targetElem);
        if (spec === null) return null;
        const v = elemVar(spec, a.of);
        if (v === null) return null;
        if (v === "elem" || (typeof v !== "string" && "project" in v)) usedNegElems.add(targetElem);
        intFacts.push({ atIndex: { slot: spec.slot, path: spec.path, index: { terms: [[spec.index, 1]], offset: 0 }, guard: spec.guard,
          body: { le: { form: [[v, 1]], bound: MAX_SAFE } } } });
        continue;
      }
      const t = value(a.of);
      if (t === null) return null;
      intFacts.push(t.path.length === 0 ? { int: { slot: t.slot } }
        : { linear: { fact: { le: { form: [[t, 1]], bound: MAX_SAFE } } } });
    }
    /** The fact `Σ c·t ≤ bound` (or `≠ bound` when `ne`), each term once, sorted by position and kind. */
    const linearFact = (terms: Map<string, number>, bound: number, ne: boolean): Modifies<{ values: "any"; spines: "grow" }, void> => {
      if (getRefused() !== null) return;
      if (!Number.isSafeInteger(bound)) { fail("the clause's constants lie outside the safe integers"); return; }
      const nonzero: [string, number][] = [];
      for (const [x, c] of terms) if (c !== 0) nonzero.push([x, c]);
      const elemSet = new Set<string>();
      for (const [x] of nonzero) {
        const sm = splitMask(x);
        if (sm === null) { fail("a bitmask is a nonnegative 31-bit integer literal"); return; }
        const pk = parseElemKey(sm.base);
        if (getRefused() !== null) return;
        if (pk !== null) elemSet.add(pk.elem);
      }
      const elems = [...elemSet];
      if (elems.length > 1) { fail("a comparison may index at most one array element"); return; }
      const targetElem = elems[0] ?? activeGuardElem;
      if (targetElem !== null) {
        if (activeGuardElem !== null && elems[0] !== undefined && elems[0] !== activeGuardElem) {
          fail("a guarded indexed-element clause may index only its guarded element");
          return;
        }
        const spec = resolveElem(targetElem);
        if (spec === null) return;
        const form: [BodyVariable, number][] = [];
        for (const [x, c] of nonzero) {
          const ev = elemVar(spec, x);
          if (ev === null) return;
          form.push([ev, c]);
        }
        if (form.some(([v]) => v === "elem" || (typeof v !== "string" && v.project !== undefined))) usedNegElems.add(targetElem);
        compared.push({ atIndex: { slot: spec.slot, path: spec.path, index: { terms: [[spec.index, 1]], offset: 0 }, guard: spec.guard,
          body: ne ? { ne: { form, bound } } : { le: { form, bound } } } });
        return;
      }
      const form: [LinearTerm, number][] = [];
      for (const [x, c] of nonzero) {
        const t = term(x);
        if (t === null) return;
        form.push([t, c]);
      }
      form.sort((a, b) => order(a[0], b[0]));
      const fact: LinearFact = ne ? { ne: { form, bound } } : { le: { form, bound } };
      compared.push({ linear: { fact } });
    };
    compareAtoms(
      atoms,
      (terms, bound): Modifies<{ values: "any"; spines: "grow" }, void> => linearFact(terms, bound, false),
      (terms, bound): Modifies<{ values: "any"; spines: "grow" }, void> => linearFact(terms, bound, true),
    );
    if (getRefused() !== null) return null;
    for (const elem of negElemTags.keys()) {
      if (!usedNegElems.has(elem))
        return fail(`\`${elem} !== ...\` must accompany a comparison or \`safeInteger\` naming \`${elem}\``);
    }
    // `p !== q` (ARITHMETIC.md, "Spine separation"): the arrays the two
    // paths read hold different spines. Each side's type is an array: a
    // typed array's view may share its buffer with another view.
    for (const a of atoms) {
      if (a.k !== "distinct") continue;
      if (activeGuardElem !== null)
        return fail("a guarded indexed-element clause cannot state `!==`");
      const side = (key: string): Modifies<{ values: "any"; spines: "grow" }, { slot: number; path: string[] } | null> => {
        const hit = path(key);
        if (hit === null) return null;
        const at = hit.p.at(hit.path, excludedBy(guards, guards.length, key.split(".")[0] ?? ""));
        if (at === "view") return fail(`\`!==\` compares two arrays, and ${key} may be a typed array, whose buffer another view may share`);
        if (at !== "array") return fail(`\`!==\` compares two arrays, and ${key} is not an array`);
        return { slot: hit.p.position, path: hit.path };
      };
      const l = side(a.left);
      if (l === null) return null;
      const r = side(a.right);
      if (r === null) return null;
      compared.push({ spineApart: { slot: l.slot, path: l.path, other: r.slot, otherPath: r.path } });
    }
    // `forall i in p: C` (ARITHMETIC.md, "Quantified clauses"): for
    // every index of the array or typed array `p` reads, below its length
    // or its typed-array length, `C` holds of the index `i`, the element
    // `p[i]` and the clause's other terms; an element named in a
    // comparison is stated a safe integer by `safeInteger(p[i])`, as a
    // path is.
    for (const a of atoms) {
      if (a.k !== "forall") continue;
      if (activeGuardElem !== null)
        return fail("a guarded indexed-element clause cannot state `forall`");
      const root = a.array.split(".")[0] ?? "";
      const hit = path(a.array);
      if (hit === null) return null;
      const { p, path: fields } = hit;
      const ranged = p.at(fields, excludedBy(guards, guards.length, root));
      if (ranged !== "array" && ranged !== "view")
        return fail(`\`forall\` ranges over the indices of an array or a typed array, which ${a.array} is not`);
      if (params.some(q => q.name === a.binder)) return fail(`the index ${a.binder} is a parameter's name`);
      if (a.elemGuards.some(g => g.tag === "undefined") && params.some(q => q.name === "undefined"))
        return fail("the clause's `undefined` is shadowed by a parameter");
      const elem = `${a.array}[${a.binder}]`;
      const splitIndexed = (key: string): Modifies<{ values: "any"; spines: "grow" }, { arr: string; elemKey: string; elemPath: string[]; shift: IndexShift; isZero: boolean; constOffset: number | null } | null> => {
        const open = key.indexOf("[");
        if (open < 0) return null;
        const close = key.indexOf("]", open + 1);
        if (close < 0) return null;
        const arr = key.slice(0, open);
        const inside = key.slice(open + 1, close);
        const rest = key.slice(close + 1);
        if (rest !== "" && !rest.startsWith(".")) return null;
        const lin = indexExprs.get(inside);
        if (lin === undefined) return null;
        if ((lin.terms.get(a.binder) ?? 0) !== 1) return null;
        if (!Number.isSafeInteger(lin.constant))
          return fail("the index shift's constant lies outside the safe integers");
        const shiftTerms: [LinearTerm, number][] = [];
        for (const [k, c] of lin.terms) {
          if (k !== a.binder && c !== 0) {
            const t = term(k);
            if (t === null) return null;
            shiftTerms.push([t, c]);
          }
        }
        shiftTerms.sort((x, y) => order(x[0], y[0]));
        const shift: IndexShift = { terms: shiftTerms, offset: lin.constant };
        const isZero = shiftTerms.length === 0 && lin.constant === 0;
        const constOffset = shiftTerms.length === 0 && lin.constant > 0 ? lin.constant : null;
        return { arr, elemKey: key.slice(0, close + 1), elemPath: rest === "" ? [] : rest.slice(1).split("."),
          shift, isZero, constOffset };
      };
      const resolvedElemGuards: { target: ElemTarget; elemKey: string; arrFields: string[]; elemPath: string[]; tag: GuardTag }[] = [];
      const elemExcludedBy = (limit: number, elemKey: string, arrRoot: string, arrFields: string[], elemPath: string[]): Excluded => (depth) =>
        depth <= arrFields.length
          ? excludedBy(guards, guards.length, arrRoot)(depth)
          : resolvedElemGuards.slice(0, limit).flatMap(g =>
              g.elemKey === elemKey && g.arrFields.length + 1 + g.elemPath.length === depth &&
              g.elemPath.every((field, i) => elemPath[i] === field) ? [g.tag] : []);
      for (const g of a.elemGuards) {
        const parsedElem = splitIndexed(g.path);
        if (getRefused() !== null) return null;
        if (parsedElem === null)
          return fail(`the element guard ${g.path} must index an array at ${a.binder} (with unit coefficient)`);
        const { arr, elemKey, elemPath, shift, isZero } = parsedElem;
        const arrRoot = arr.split(".")[0] ?? "";
        const arrHit = path(arr);
        if (arrHit === null) return null;
        const { p: ap, path: arrFields } = arrHit;
        const arrKind = ap.at(arrFields, excludedBy(guards, guards.length, arrRoot));
        if (arrKind !== "array" && arrKind !== "view")
          return fail(`the element guard ${g.path} indexes ${arr}, which is not an array or a typed array`);
        if (ap.at([...arrFields, "[]", ...elemPath], elemExcludedBy(resolvedElemGuards.length, elemKey, arrRoot, arrFields, elemPath),
            g.tag === "undefined") === null)
          return fail(`the element path ${g.path} has no field contract`);
        const target: ElemTarget = arr === a.array && isZero
          ? { self: { path: elemPath } }
          : { parallel: { slot: ap.position, path: arrFields, shift, elemPath } };
        resolvedElemGuards.push({ target, elemKey, arrFields, elemPath, tag: g.tag });
      }
      const wrapElem = (f: BodyFact): Modifies<{ values: "any"; spines: "grow" }, BodyFact> => {
        let b: BodyFact = f;
        const rev: { target: ElemTarget; elemKey: string; arrFields: string[]; elemPath: string[]; tag: GuardTag }[] = [];
        for (const g of resolvedElemGuards) rev.unshift(g);
        for (const g of rev) b = { guarded: { target: g.target, tag: g.tag, body: b } };
        return b;
      };
      const branchBody = (atoms: Atom[]): Modifies<{ values: "any"; spines: "grow" }, BodyFact[] | null> => {
        if (atoms.some(b => b.k === "distinct")) return fail("a `forall` body states no `!==`");
        const body: BodyFact[] = [];
        const variable = (rawKey: string): Modifies<{ values: "any"; spines: "grow" }, BodyVariable | null> => {
          const sm = splitMask(rawKey);
          if (sm === null) return fail("a bitmask is a nonnegative 31-bit integer literal");
          const { base: key, mask } = sm;
          if (key === a.binder) {
            if (mask !== null) return fail("`&` does not apply to a `forall` index");
            return "index";
          }
          const parsedElem = splitIndexed(key);
          if (getRefused() !== null) return null;
          if (parsedElem !== null) {
            const { arr, elemKey, elemPath: fullPath, shift, isZero, constOffset } = parsedElem;
            if (arr === a.array && constOffset !== null && fullPath.length === 0) {
              if (mask !== null) return fail("`&` does not apply to an offset element");
              if (!atoms.some(b => b.k === "safeInteger" && b.of === key) && p.at([...fields, "[]"], excludedBy(guards, guards.length, root)) !== "int")
                return fail(`the comparison names ${key}, which neither its type nor the clause states a safe integer`);
              return { offset: { delta: constOffset } };
            }
            const arrRoot = arr.split(".")[0] ?? "";
            const arrHit = path(arr);
            if (arrHit === null) return null;
            const { p: ap, path: arrFields } = arrHit;
            const arrKind = ap.at(arrFields, excludedBy(guards, guards.length, arrRoot));
            if (arrKind !== "array" && arrKind !== "view")
              return fail(`${key} indexes ${arr}, which is not an array or a typed array`);
            const length = fullPath.at(-1) === "length";
            if (mask !== null && length) return fail("`&` applies to a numeric value term");
            const ep = length ? fullPath.slice(0, -1) : fullPath;
            const kind = ap.at([...arrFields, "[]", ...ep], elemExcludedBy(resolvedElemGuards.length, elemKey, arrRoot, arrFields, ep));
            if (length) {
              if (kind !== "array" && kind !== "view" && kind !== "string")
                return fail(`the element path ${key} has no length contract`);
              const k = kind === "array" ? "length" : kind === "view" ? "view" : "strLength";
              return arr === a.array && isZero ? { project: { kind: k, path: ep } }
                : { parallel: { slot: ap.position, path: arrFields, shift, kind: k, elemPath: ep } };
            }
            if (mask !== null) {
              if (!(arrKind === "view" && ep.length === 0) &&
                  !atoms.some(b => b.k === "safeInteger" && b.of === key) && kind !== "int")
                return fail(`the comparison names ${key}, which neither its type nor the clause states a safe integer`);
              if (ep.length > 0 && kind === null) return fail(`the element path ${key} has no field contract`);
              const bm = { bitMask: { mask } } as const;
              return arr === a.array && isZero ? { project: { kind: bm, path: ep } }
                : { parallel: { slot: ap.position, path: arrFields, shift, kind: bm, elemPath: ep } };
            }
            if (!atoms.some(b => b.k === "safeInteger" && b.of === key) && kind !== "int")
              return fail(`the comparison names ${key}, which neither its type nor the clause states a safe integer`);
            if (ep.length > 0 && kind === null) return fail(`the element path ${key} has no field contract`);
            if (arr === a.array && isZero) return ep.length === 0 ? "elem" : { project: { kind: "value", path: ep } };
            return { parallel: { slot: ap.position, path: arrFields, shift, kind: "value", elemPath: ep } };
          }
          if (key.includes("[")) return fail(`${key} is no element of an array at the index ${a.binder} (or a shifted index with unit coefficient)`);
          const ft = term(rawKey);
          return ft === null ? null : { free: { t: ft } };
        };
        for (const b of atoms) {
          if (b.k === "elemTag") {
            if (b.negated) return fail("a `forall` body states no negated element tag (`!==`)");
            if (b.tag === "undefined" && params.some(q => q.name === "undefined"))
              return fail("the clause's `undefined` is shadowed by a parameter");
            const parsedElem = splitIndexed(b.elem);
            if (getRefused() !== null) return null;
            if (parsedElem === null)
              return fail(`the element tag ${b.elem} must index an array at ${a.binder}`);
            const { arr, elemKey, elemPath, shift, isZero } = parsedElem;
            const arrRoot = arr.split(".")[0] ?? "";
            const arrHit = path(arr);
            if (arrHit === null) return null;
            const { p: ap, path: arrFields } = arrHit;
            const arrKind = ap.at(arrFields, excludedBy(guards, guards.length, arrRoot));
            if (arrKind !== "array" && arrKind !== "view")
              return fail(`the element tag ${b.elem} indexes ${arr}, which is not an array or a typed array`);
            if (ap.at([...arrFields, "[]", ...elemPath], elemExcludedBy(resolvedElemGuards.length, elemKey, arrRoot, arrFields, elemPath),
                b.tag === "undefined") === null)
              return fail(`the element path ${b.elem} has no field contract`);
            const target: ElemTarget = arr === a.array && isZero
              ? { self: { path: elemPath } }
              : { parallel: { slot: ap.position, path: arrFields, shift, elemPath } };
            body.push({ guarded: { target, tag: b.tag, body: { le: { form: [], bound: -1 } } } });
            continue;
          }
          if (b.k !== "safeInteger") continue;
          const si = splitIndexed(b.of);
          if (getRefused() !== null) return null;
          if (si === null)
            return fail(`a quantified safe integer must name ${elem} or an element at ${a.binder}`);
          const v = variable(b.of);
          if (v === null) return null;
          body.push({ le: { form: [[v, 1]], bound: MAX_SAFE } });
        }
        compareAtoms(atoms, (terms, bound): Modifies<{ values: "any"; spines: "grow" }, void> => {
          if (getRefused() !== null) return;
          if (!Number.isSafeInteger(bound)) { fail("the clause's constants lie outside the safe integers"); return; }
          const form: [BodyVariable, number][] = [];
          for (const [x, c] of terms) {
            if (c === 0) continue;
            const v = variable(x);
            if (v === null) return;
            form.push([v, c]);
          }
          body.push({ le: { form, bound } });
        }, (terms, bound): Modifies<{ values: "any"; spines: "grow" }, void> => {
          if (getRefused() !== null) return;
          if (!Number.isSafeInteger(bound)) { fail("the clause's constants lie outside the safe integers"); return; }
          const form: [BodyVariable, number][] = [];
          for (const [x, c] of terms) {
            if (c === 0) continue;
            const v = variable(x);
            if (v === null) return;
            form.push([v, c]);
          }
          body.push({ ne: { form, bound } });
        });
        if (getRefused() !== null) return null;
        return body;
      };
      let body: BodyFact[] | undefined;
      for (const atoms of a.body) {
        const branch = branchBody(atoms);
        if (branch === null) return null;
        if (body === undefined) body = branch;
        else {
          if (body.length * branch.length > 1024) return fail("a quantified clause expands to more than 1024 facts");
          const next: BodyFact[] = [];
          for (const left of body) {
            for (const right of branch) {
              next.push(isBodyClauseOnly(left) || isBodyClauseOnly(right)
                ? { bodyEither: { left, right } }
                : { either: { left, right } });
            }
          }
          body = next;
        }
      }
      const wrappedBody: BodyFact[] = [];
      for (const f of body ?? []) wrappedBody.push(wrapElem(f));
      const resolveBound = (b: BoundExpr): Modifies<{ values: "any"; spines: "grow" }, IndexBound | null> => {
        if (b.base === null) return { base: null, offset: b.offset };
        const base = term(b.base);
        return base === null ? null : { base, offset: b.offset };
      };
      const startBound = a.start === null ? { base: null, offset: 0 } : resolveBound(a.start);
      if (startBound === null) return null;
      const stopBound: IndexBound | null = a.stop === null
        ? { base: { kind: ranged === "array" ? "length" : "view", slot: p.position, path: fields }, offset: 0 }
        : resolveBound(a.stop);
      if (stopBound === null) return null;
      compared.push({ every: { slot: p.position, path: fields, start: startBound, stop: stopBound, body: wrappedBody } });
    }
    return [...intFacts, ...compared];
  };
  /** The values the unguarded clauses state safe integers. */
  const assumed: Clause[][] = [];
  for (const text of assumptions) {
    const ts = tokens(text);
    if (typeof ts === "string") return { refused: ts };
    const parsedClause = parseClause(ts);
    if (parsedClause.error !== undefined) return { refused: parsedClause.error };
    assumed.push(parsedClause.clauses);
  }
  const unguarded = new Set<string>();
  for (const list of [parsed, assumed]) {
    for (const cs of list) {
      if (cs.length !== 1) continue;
      for (const c of cs) {
        if (c.guards.length !== 0) continue;
        for (const a of c.atoms) {
          if (a.k !== "safeInteger" || a.of.includes("[")) continue;
          const [x = "", ...fields] = a.of.split(".");
          const px = param(x);
          if (px === null) return { refused: getRefused() ?? "invalid clause" };
          unguarded.add(linearTermText({ kind: "value", slot: px.position, path: fields }));
        }
      }
    }
  }
  const result: IndexFact[] = [];
  for (const alternatives of parsed) {
    const elemGuards = new Map<string, GuardTag>();
    const bodyAlts: Clause[] = [];
    for (const c of alternatives) {
      const only = c.atoms.length === 1 ? c.atoms[0] : undefined;
      if (only !== undefined && only.k === "elemTag" && !only.negated) {
        if (!only.elem.endsWith("]"))
          return { refused: "an element guard tests the indexed element itself (`p[q] === tag`)" };
        if (elemGuards.has(only.elem))
          return { refused: `indexed element \`${only.elem}\` may have at most one guard tag` };
        elemGuards.set(only.elem, only.tag);
      } else {
        bodyAlts.push(c);
      }
    }
    if (elemGuards.size > 0 && bodyAlts.length === 0)
      return { refused: "an element guard `p[q] === tag` requires an alternative over that element" };
    for (const elem of elemGuards.keys()) {
      if (!bodyAlts.some(c => atomsMentionElem(c.atoms, elem)))
        return { refused: `element guard on \`${elem}\` has no alternative referencing \`${elem}\`` };
    }
    const clauseWrap = outerWrapper(alternatives[0]?.guards ?? []);
    if (clauseWrap === null) return { refused: getRefused() ?? "invalid clause" };
    const branches: IndexFact[][] = [];
    for (const c of bodyAlts) {
      const b = elaborate(c, unguarded, elemGuards);
      if (b === null) return { refused: getRefused() ?? "invalid clause" };
      branches.push(b);
    }
    const common: IndexFact[] = [];
    for (const f of branches[0] ?? []) {
      const key = indexFactText(f);
      let inAll = true;
      for (const bs of branches) {
        let found = false;
        for (const g of bs) if (indexFactText(g) === key) { found = true; break; }
        if (!found) { inAll = false; break; }
      }
      if (inAll) common.push(f);
    }
    for (const f of common) result.push(clauseWrap(f));
    const commonKeys = new Set<string>();
    for (const g of common) commonKeys.add(indexFactText(g));
    let distributed: IndexFact[] | undefined;
    for (const bs of branches) {
      const branch: IndexFact[] = [];
      for (const f of bs) if (!commonKeys.has(indexFactText(f))) branch.push(f);
      if (distributed === undefined) distributed = branch;
      else {
        if (distributed.length * branch.length > 1024) return { refused: "the clause expands to more than 1024 facts" };
        const next: IndexFact[] = [];
        for (const left of distributed) for (const right of branch) next.push({ either: { left, right } });
        distributed = next;
      }
    }
    for (const f of distributed ?? []) result.push(clauseWrap(f));
  }
  const seen = new Set<string>();
  const facts: IndexFact[] = [];
  for (const f of result) {
    const key = indexFactText(f);
    if (!seen.has(key)) { seen.add(key); facts.push(f); }
  }
  return { facts };
}

/** The facts the comparison atoms state (`lessEq`, `notEq`): each computed
 * subexpression a safe integer, then the comparison over the integers. */
function compareAtoms(atoms: readonly Atom[],
    lessEq: (terms: Map<string, number>, bound: number) => Modifies<{ values: "any"; spines: "grow" }, void>,
    notEq: (terms: Map<string, number>, bound: number) => Modifies<{ values: "any"; spines: "grow" }, void>):
    Modifies<{ values: "any"; spines: "grow" }, void> {
    const compare = (l: Linear, r: Linear, strict: boolean): void => {
      const d = add(l, r, -1);
      lessEq(d.terms, -d.constant - (strict ? 1 : 0));
    };
    for (const a of atoms) {
      if (a.k !== "compare") continue;
      const { op, left, right } = a;
      // Each computed subexpression a safe integer, −(2^53 − 1) ≤ e ≤ 2^53 − 1,
      // stated of its terms `t` as −(2^53 − 1) − c ≤ t ≤ 2^53 − 1 − c, each
      // bound at most 2^53 − 1: stronger where c's sign would raise it. A
      // range of one term with coefficient ±1 at 2^53 − 1 is what the term's
      // own range states, and is left out.
      for (const e of [...left.steps, ...right.steps]) {
        const range = (terms: Map<string, number>, bound: number): void => {
          const nonzero = [...terms].filter(([, c]) => c !== 0);
          const own = nonzero.length === 1 && Math.abs(nonzero[0]?.[1] ?? 0) === 1 && bound >= MAX_SAFE;
          if (!own) lessEq(terms, Math.min(bound, MAX_SAFE));
        };
        range(e.terms, MAX_SAFE - e.constant);
        range(scale(e, -1).terms, MAX_SAFE + e.constant);
      }
      if (op === "<") compare(left, right, true);
      else if (op === "<=") compare(left, right, false);
      else if (op === ">") compare(right, left, true);
      else if (op === ">=") compare(right, left, false);
      else if (op === "!==") { const d = add(left, right, -1); notEq(d.terms, -d.constant); }
      else { compare(left, right, false); compare(right, left, false); }
    }
}

const MAX_SAFE: number = 9007199254740991;

/** Terms in the order of a normal form (`HeapKnowledge.Term.before`): by
 * position and kind, a position's value, then its length, then its element
 * count, then its string's length, then bitmasks by mask value; then by path,
 * lexicographically, the empty path first. */
function order(a: LinearTerm, b: LinearTerm): Modifies<{ values: "any"; spines: "grow" }, number> {
  const kindRank = (k: LinearTerm["kind"]): number =>
    typeof k !== "string" ? 4 + k.bitMask.mask
      : k === "value" ? 0 : k === "length" ? 1 : k === "view" ? 2 : 3;
  if (a.slot !== b.slot) return a.slot - b.slot;
  const kr = kindRank(a.kind) - kindRank(b.kind);
  if (kr !== 0) return kr;
  for (let i = 0; i < Math.min(a.path.length, b.path.length); i++) {
    const x = a.path[i] ?? "", y = b.path[i] ?? "";
    if (x !== y) return x < y ? -1 : 1;
  }
  return a.path.length - b.path.length;
}
