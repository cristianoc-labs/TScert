# TScert Agent Guide

How to run TScert on a TypeScript codebase, read its verdicts, and refactor
code so it verifies without weakening soundness.

## 1. Setup and CLI

### Project configuration

TScert requires a `tsconfig.json` with `"strict": true`. To write ordinary
effect or arithmetic type annotations (`Modifies`, `Fresh`, `SafeInt`, `Dense`,
`Resolvable`, `Awaitable`), include `@cristianoc/tscert/effects` in
`compilerOptions.types`. To also use paper-rules declarations (`Footprint`,
`AtMost`, `Effects`, `Join`), include `@cristianoc/tscert/paper` (which
references `@cristianoc/tscert/effects`):

```json
{
  "compilerOptions": {
    "strict": true,
    "target": "es2022",
    "module": "esnext",
    "moduleResolution": "bundler",
    "types": ["@cristianoc/tscert/effects"]
  }
}
```

### Running `tscert`

```sh
# Verify one file (exit 0 = verified, 1 = unverified/unsupported/error, 2 = usage)
npx tscert src/file.ts --project .

# Verify several files in one session (one JSON verdict line per file)
npx tscert --batch src/a.ts src/b.ts --project .

# Effect-polymorphic mode (AtMost, Effects, Join, @state, @callbackRequires)
npx tscert --effects src/file.ts --project .
npx tscert-paper --batch src/a.ts src/b.ts --project . --json

# Show TypeScript's own diagnostics alongside a refusal
npx tscert src/file.ts --project . --typescript-errors

# Inspect every external/library contract the verdict relies on
npx tscert src/file.ts --project . --contracts
npx tscert src/file.ts --project . --contracts=ts

# While iterating: trust specific functions at their declared signatures so you
# can isolate and check their callers independently (remove before finishing)
npx tscert src/file.ts --project . --omit slowFn,brokenFn
```

Environment variables:

- `TSCERT_STEP_LIMIT=<seconds>` — per-stage time limit (default `60`). Raise
  this (e.g. `300`) when checking large modules before refactoring them.
- `TSCERT_STAGE_STORE=<dir|off>` — content-addressed cache directory (default
  `$XDG_CACHE_HOME/tscert/stages` or `~/.cache/tscert/stages`), or `off` to
  force fresh execution.
- `TSCERT_RETRY_TIMEOUTS=1` — re-run stages whose cached result is a timeout.

### Reading verdicts

`tscert` writes a JSON object to stdout:

- `status`: `"verified"`, `"unverified"`, `"exhausted"`, `"unsupported"`, or
  `"error"`.
- `phase`: where the run ended:
  - `"source"` (`unsupported`) — syntax or a construct outside TScert's
    supported fragment (for example `any`, getters/setters, or computed class
    keys).
  - `"proposal"` (`unsupported`) — a declaration or lowering restriction before
    unit checks run.
  - `"search"` (`unverified` / `exhausted`) — a proof obligation failed inside
    a unit (`expression`, `return-contract`, `incoming edge`, `effect refusal`,
    or `direct-obligation`).
  - `"check"` (`error`) — a timeout, memory limit, or module-interface failure.
- `units`: per-unit verdicts (`unit`, `members`, `status`, `phase`, `detail`,
  `depends`). Module top-level code appears as `:init`.
- `artifacts`: path to the run directory holding `fragment.json`, `pass.log`,
  and `invocations.jsonl`.

### Workflow for verifying a codebase

1. **Run `tsc` first.** Fix ordinary TypeScript errors before calling `tscert`.
2. **Work bottom-up through the import graph.** Verify leaf modules first, then
   their importers. When a file imports another module, TScert checks the
   imported module's reachable functions (`--module-interface`) to certify their
   inferred effects and caches the result by content.
3. **Fix root refusals before cascades.** Ignore units whose `detail` begins
   with `a unit it depends on is refused:` — fixing the leaf unit clears every
   dependent cascade.
4. **Check whether a refusal is a real bug.** Before refactoring, ask whether
   the refused read or write can fail at run time (out-of-bounds array read,
   missing `undefined` branch, stale narrowing after mutation, unsound type
   predicate). Fix real bugs honestly; never paper over them with `any`,
   unchecked `as` / `!`, or loosened signatures that hide errors.

---

## 2. Refactoring patterns

Each pattern below preserves runtime behavior while giving TScert's single-pass
checker the local structure and types it can prove.

### 2.1 Factor large functions and break mutually recursive SCCs

A large function with many nested closures, or a multi-function strongly
connected component (SCC), multiplies proof size and can hit
`TSCERT_STEP_LIMIT`.

- **Extract module-level helpers with explicit state.** Replace nested closures
  sharing mutable locals with top-level `function` declarations taking a state
  record (`GraphState`, `ParseContext`, etc.).
- **Break mutually recursive SCCs via explicit hooks.** If `A` calls `B` and
  `B` calls `A` (forming one large SCC), pass the recursive entry point as a
  callback parameter or a hook field on the state record. Each helper becomes
  an independent single-function unit.

```ts
// Before: 4-function mutually recursive SCC checked as one unit
function readTerm(state: State, t: Type): Term {
  /* calls readRecord(state, t) and readCallable(state, t), which call readTerm */
}

// After: non-recursive helpers + tiny wrapper
function readRecord(
  state: State,
  readNested: (t: Type) => Term,
  t: Type,
): Term | null { /* calls readNested(member) */ }

function readTerm(state: State, t: Type): Term {
  return readTermBody(state, t, (nested) => readTerm(state, nested));
}
```

- **Split multi-phase collectors.** Separate independent passes (for example,
  collecting globals in `collectGlobalValues` and bindings in
  `collectBindingAnswers`) into sequential functions.

### 2.2 Keep module initialization (`:init`) small and pure

Top-level executable statements run inside `:init`. Any failure in `:init`
blocks transitive verification of every function in the module and its importers.

- **Use `function` declarations, not top-level `const` arrows.** Hoisted
  `function` declarations are verified as their own units; top-level
  `const f = (...) => ...` statements execute inside `:init`.
- **Separate CLI entry points from library modules.** Move `process.argv`
  parsing and top-level execution into a small entry-point file that imports
  the verified library module.
- **Avoid side effects inside class constructors.** Recording `this` in a
  module-level `Map`/`WeakMap` inside a `constructor` complicates `:init` and
  allocation typing; construct through a factory function instead:

```ts
// Before: mutates module map inside constructor
class ParseError extends Error {
  constructor(message: string, span: Span) {
    super(message);
    errorSpans.set(this, span);
  }
}

// After: pure class + factory
class ParseError extends Error {}
function parseError(message: string, span: Span): ParseError {
  const err = new ParseError(message);
  errorSpans.set(err, span);
  return err;
}
```

### 2.3 Bind narrowed object fields to `const` locals before calls

Any call that may write values clears narrowing on mutable object fields
(`obj.field`, `node.name`, `entry.result`, `parameter.default`). Bind the field
to an immutable `const` local before narrowing and before any intervening call:

```ts
// Before: parameter.default loses narrowing across readType(...)
if (parameter.default) {
  const bound = readType(parameter.constraint);
  return readType(parameter.default); // refused: parameter.default may be undefined
}

// After: immutable local keeps narrowing across calls
const def = parameter.default;
if (def) {
  const bound = readType(parameter.constraint);
  return readType(def);
}
```

Apply the same rule to AST/host fields read after `Set.add`, `Map.set`, or
helper calls (for example `const pName = p.name; if (ts.isIdentifier(pName)) ...`).

### 2.4 Replace array HOFs with `for` loops over unrestricted callbacks

In TScert's standard library contract, `Array.prototype.map`, `flatMap`,
`filter`, `some`, `every`, `find`, `forEach`, and `reduce` require their
callback to preserve array spines (`Modifies<{ values: "any"; spines: "grow" }>`).
If the callback calls a function with an unrestricted effect (I/O, compiler
queries, general hooks), replace the HOF with a `for` loop (or a small local
helper):

```ts
// Before: gate.expr has an unrestricted effect; .map refuses it
const args = node.arguments.map((a) => gate.expr(a));

// After: explicit loop (or local mapExprs helper)
const args: Expr[] = [];
for (const a of node.arguments) args.push(gate.expr(a));
```

### 2.5 Use `readonly` arrow properties on callback records

Method syntax (`foo(x: A): B;`) on an object or interface type lowers to a
mutable field (`readonly: false`) with a `self` receiver. Mutable fields are
invariant, so passing an arrow function (`receiver: unknown`) or a narrower
`Modifies`-annotated implementation fails subtyping.

- Write callback fields as arrow properties: `readonly foo: (x: A) => B;`.
- Mark fields `readonly` when a subtype with stronger effect annotations
  (`Modifies<...>`) must be passed where a wider unrestricted record type is
  expected:

```ts
// Covariant: NamedRecords is a subtype of SettleRecords
export type NamedRecords = {
  readonly definition: (id: Id) => Modifies<{ values: "any"; spines: "grow" }, Def | undefined>;
  readonly record: (id: Id) => Modifies<{}, boolean>;
};
export type SettleRecords = {
  readonly definition: (id: Id) => Def | undefined;
  readonly record: (id: Id) => boolean;
};
```

- Prefer monomorphic callbacks over rank-2 generic fields when a `void`
  callback works:

```ts
// Before: rank-2 generic field on a callback record
type Reader = <R>(body: string, read: (decl: Decl) => R) => R;

// After: monomorphic void callback; caller collects into a local
type Reader = (body: string, read: (decl: Decl) => void) => void;
```

### 2.6 Do not over-claim `Modifies`

`Modifies<P, T>` is a checked promise, not a hint. Claiming
`Modifies<{ values: "any"; spines: "grow" }, T>` on a shared interface or
function whose implementation calls an unrestricted operation (file I/O, host
RPC, external error hooks) causes an effect refusal.

- Keep `Modifies<{}, T>` and `Modifies<{ values: "any"; spines: "grow" }, T>`
  on pure/spine-growing helpers that genuinely meet them (especially helpers
  passed to `.map`/`.filter`/`.some`).
- Drop `Modifies` from functions and hook records that can invoke unrestricted
  operations, and call them from `for` loops instead of array HOFs.

### 2.7 Collections, arrays, object literals, and narrowing hygiene

- **Explicit type arguments on empty collections:** write `new Map<K, V>()`,
  `new Set<T>()`, and `const xs: T[] = []` (especially for default parameters
  like `omitted = new Set<string>()`).
- **Use `Map<string, V>` for dynamic string keys** instead of mutating plain
  objects (`dict[key] = value`).
- **Avoid conditional object spreads inside loops.** When pushing optional
  properties inside a `for` loop, branch explicitly:

```ts
// Before: conditional spread inside loop
params.push({ name, pos, type, ...(isRest ? { rest: true as const } : {}) });

// After: explicit branch
if (isRest) params.push({ name, pos, type, rest: true });
else params.push({ name, pos, type });
```

- **Extract complex loop bodies into a helper function.** If a `for` loop has
  multiple early-exit `if`/`continue` branches that fail an incoming-edge
  obligation at a join point, extracting the per-element body into a small
  helper function simplifies the control-flow graph.
- **Avoid in-place indexed writes when building arrays.** Push into a fresh
  array (`out.push(...)`) rather than assigning `arr[i] = ...` on a general
  `T[]`, and copy `readonly T[]` into a fresh `T[]` with a `for` loop when a
  mutable array is required.
- **Narrow `JSON.stringify`:** `JSON.stringify(x)` can return `undefined` for
  non-JSON values; narrow with `if (typeof text !== "string") throw ...`.
- **Keep type predicates sound:** a function returning `x is T` must only
  return `true` when `x` itself (not an unwrapped sub-expression) has type `T`.

### 2.8 Arithmetic and index bounds (`@requires`, `@ensures`, `@invariant`)

When array indexing depends on integer invariants that TypeScript's type system
does not express, state them in JSDoc clauses or `SafeInt` / `Dense<T>` types:

- **Precondition (`@requires`):**
  ```ts
  /** @requires safeInteger(i) && 0 <= i && i < xs.length */
  export function at(xs: readonly number[], i: number): number {
    return xs[i]!;
  }
  ```
- **Quantified relation over parallel arrays:**
  ```ts
  /** @requires safeInteger(k) && 0 <= k && k < ends.length
   *  @requires forall i in ends: safeInteger(ends[i]) && 0 <= ends[i] && ends[i] < widths.length */
  export function widthAt(widths: readonly number[], ends: readonly number[], k: number): number {
    return widths[ends[k]!]!;
  }
  ```
- **Postcondition (`@ensures`) and loop invariant (`@invariant`):** state
  returned lengths (`@ensures result.length === old(xs.length)`), structural
  type invariants on record types (`@invariant`), or spine separation
  (`@requires a !== b`) when mutating one array must preserve bounds on
  another.

### 2.9 Isolate unavoidable host boundaries

Operations that directly touch unmodeled host or runtime mechanisms (Node
module loader hooks, prototype patches, IPC/process internals, arbitrary
foreign `unknown` error reflection) cannot be proved inside the fragment.

- Move each such operation into the **smallest dedicated boundary module** that
  exposes narrow, honest TypeScript signatures.
- Keep the boundary module tiny and audited; verify every caller against its
  signatures rather than relaxing checks across the rest of the codebase.
