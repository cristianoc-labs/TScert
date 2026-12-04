<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/lockup-dark.png">
    <img src="assets/readme/lockup-light.png" width="410" alt="TScert: a sound core for TypeScript">
  </picture>
</p>

TScert verifies type safety for strict TypeScript functions against a formal
operational calculus in Lean 4. Lean synthesizes untrusted type, effect, and
loop-invariant proposals, then validates each code unit in a single forward
pass proved sound in Lean.

https://github.com/user-attachments/assets/c539cf25-8956-4bd5-88ca-795873acab34

## Why

TypeScript admits unsound patterns (`any`, type assertions, unchecked indexed
reads, covariant mutable arrays, bivariant methods) where `tsc`-accepted code
produces `undefined` at a `string` type or throws `TypeError` at runtime. For
every accepted unit, TScert's Lean soundness theorem guarantees that its
calculus translation never gets stuck and never returns a value outside its
declared type under conforming inputs.

## An example

<img src="assets/readme/checker.png" width="110" align="right" alt="The checker, a turnstile with a magnifying glass">

TypeScript accepts `stale` under `strict` (`noUncheckedIndexedAccess` off);
TScert refuses it because `xs.pop()` invalidates the length bound:

```ts
export function stale(xs: string[]): string {
  const n = xs.length;
  xs.pop();
  return xs[n - 1]; // undefined at run time
}
```

Abridged output:

```text
"status": "unverified"
reject: source expression obligation at [219,228): evidence search failed: no derivation of its return-contract claim
obligation: its operands' claims are undefined | string; its claim is string
```

Changing the return annotation to `string | undefined` verifies. Conversely,
`noUncheckedIndexedAccess` rejects `total`, whereas TScert proves `i < xs.length`
keeps every read in bounds:

```ts
export function total(xs: string[]): number {
  let n = 0;
  for (let i = 0; i < xs.length; i++) n += xs[i].length;
  return n;
}
```

TypeScript also accepts covariant mutable arrays under every compiler flag;
TScert refuses the aliasing assignment because writable arrays are invariant:

```ts
export function shout(xs: string[]): string[] {
  const ys: (string | number)[] = xs;
  ys.push(1);
  return xs.map((x) => x.toUpperCase()); // throws TypeError under Node
}
```

Pipeline cases:
[`invalid-array-last-after-pop.ts`](pipeline/examples/invalid-array-last-after-pop.ts),
[`array-last-element.ts`](pipeline/examples/array-last-element.ts),
[`array-index-loop.ts`](pipeline/examples/array-index-loop.ts), and
[`invalid-array-covariance.ts`](pipeline/examples/invalid-array-covariance.ts).

## How it works

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="diagrams/architecture-dark.png">
  <img src="diagrams/architecture-light.png" alt="Pipeline architecture: the front end parses strict TypeScript and collects declarations; Lean plans control flow, synthesizes untrusted type, effect, and loop-head proposals, lowers to the calculus graph, and validates each unit in a proved single forward pass.">
</picture>

1. A front end on TypeScript's compiler API parses strict TypeScript into a
   Fragment AST and collects referenced declarations.
2. Lean builds execution plans, synthesizes untrusted proposals (expression and
   binding types, footprints, generic instantiations, loop-head invariants),
   and lowers each unit to a calculus control-flow graph.
3. A single forward pass (`SinglePass.lean`) checks every node and edge against
   proved rules ([SINGLE-PASS.md](docs/SINGLE-PASS.md),
   [stages](docs/DESIGN.md#stages)).

## What acceptance means

The headline theorem
[`SourceClaimJson.PassUnit.mode8Accepted_sound`](lean/Verification/Source/Claims/PassUnitRun.lean)
proves that every function in an accepted unit is safe (`PassUnitSafe` →
`SafeGraph` / `Safe`): for inputs and a heap satisfying their declared types
and kinded-world invariants, the lowered calculus program never gets stuck and
any normal return satisfies its return contract. Divergence and exceptions in
the exception family are permitted.

Trusted boundaries outside the Lean proof:

- faithfulness of TypeScript parsing and AST-to-calculus lowering;
- agreement of audited library/host specifications and the operational calculus with
  JavaScript;
- conformance of callers and external imports to their declared contracts;
- the Lean 4 kernel, compiler, and stage-store replay integrity.

Exact statement and complete TCB:
[What "verified" means](docs/DESIGN.md#what-verified-means) and
[Trust surface](docs/DESIGN.md#trust-surface).

### For PL and verification readers

- **Core calculus & operational TCB:** [docs/SEMANTICS.md](docs/SEMANTICS.md)
  (full `Tm`/`CallCode`/`Step`/`Raises` grammar, kinded `WorldT`, `HeapOk`,
  `Safe`/`SafeGraph`, `Promise`/`PromiseWith`, and exact TCB module list).
- **Headline soundness theorem:**
  [`PassUnitRun.lean`](lean/Verification/Source/Claims/PassUnitRun.lean)
  (`mode8Accepted_sound`, `Mode8Accepted.{main,slice,freshModule}`,
  `replayedSliceVerdict_sound`) and
  [docs/SINGLE-PASS-THEOREM.md](docs/SINGLE-PASS-THEOREM.md).
- **Type system & single pass:** [docs/POSITIVE-TYPES.md](docs/POSITIVE-TYPES.md),
  [docs/RECURSIVE-EQUATIONS.md](docs/RECURSIVE-EQUATIONS.md),
  [docs/FOOTPRINTS.md](docs/FOOTPRINTS.md),
  [docs/ARITHMETIC.md](docs/ARITHMETIC.md), and
  [docs/SINGLE-PASS.md](docs/SINGLE-PASS.md).

## Supported subset

TScert checks strict TypeScript covering `const`/`let`, destructuring,
control flow (`if`, `switch`, loops including `for...of`/`for...in`, labels,
`throw`, `try`/`catch`/`finally`), primitives and literal types, arithmetic and
comparisons, objects with spreads and index signatures, arrays, tuples, typed
arrays, enums, classes, closures, optional/default/rest parameters, generic
functions/classes, `async`/`await` over native promises, and reviewed library
contracts. `any` is refused, and `e as T` / `e!` generate checked obligations.
Excluded constructs are listed in
[SOURCE-FRAGMENT.md](docs/SOURCE-FRAGMENT.md#fragment-boundary).

## Verified codebases

At [v1.1.0](https://github.com/cristianoc/TScert/releases/tag/v1.1.0), TScert
verifies two nontrivial TypeScript codebases:

- **TScert's own front end (`tools/`, ~47,000 lines of TypeScript, proved
  mode):** all 46,638 lines of verifiable code across 52 modules (1,155
  top-level functions; 25,656 of 25,656 verifiable statements) pass
  per-function verification against their declared module interfaces (*modular
  verification*, [CENSUS.md](docs/CENSUS.md); census of `ff653a638`,
  2026-12-03). The remaining 504 lines (4 files; 19 of 1,174 top-level
  functions) are minimal, hand-audited host-boundary wrappers
  ([trusted externs](docs/SOURCE-REWRITES.md#host-boundaries)). CI requires
  100% coverage of verifiable code on `main`. Current status lives in
  [WORK.md](WORK.md#status).
- **[Pretext](https://github.com/chenglou/pretext) (~9,700 lines of
  TypeScript, experimental paper-rules mode):** all 12 library modules (267
  code units) of this text-layout library are accepted with every array read
  (`a[i]`) left bare—proved in bounds statically, without runtime bounds
  checks ([chenglou/pretext#538](https://github.com/chenglou/pretext/pull/538),
  mirrored in [`dev/paper-rules/pretext/`](dev/paper-rules/pretext/)). Explicit
  API and domain runtime checks remain and are audited separately
  ([guard audit](dev/pretext-guard-audit.mts)). Verifying Pretext uncovered
  two upstream out-of-bounds bugs
  ([reproductions](dev/pretext-bug-repros.mts)). Paper-rules mode is an
  experimental checker for code with callbacks and module-private state: its
  new rules are proved sound in a standalone Lean model, not yet folded into
  TScert's main soundness proof, so its verdicts are reported separately
  ([details](#paper-rules-mode-bounded-effect-variables-and-pretext)).

## Install the CLI

`@cristianoc/tscert` ships native binaries for Linux x64 (with Bubblewrap /
unprivileged user namespaces) and Apple Silicon macOS (with the Node version
pinned in [`.nvmrc`](.nvmrc)):

```sh
npm install --save-dev @cristianoc/tscert
npx tscert src/example.ts --project . --contracts
npx tscert --batch src/first.ts src/second.ts --project .
```

Commit-pinned previews are also published per pull request via `pkg.pr.new` and
as GitHub Actions tarballs (`tscert-linux-x64`, `tscert-darwin-arm64`).

The ordinary CLI outputs JSON verdicts (one JSON line per file in `--batch`
mode) and exits 0 only when all inputs verify. Projects writing ordinary effect
annotations (`Modifies`, `Fresh`, `SafeInt`, `Dense`) add
`"@cristianoc/tscert/effects"` to `compilerOptions.types`.

### Paper-rules mode (bounded effect variables and Pretext)

For codebases using bounded effect variables (`AtMost<P>`), confined module
state (`Effects<P, T>`, `Join<E, P>`, `"@state"`), and `@callbackRequires`
(including Pretext's line walkers across all 12 source modules), `@cristianoc/tscert`
includes the paper-rules CLI (`tscert --paper` / `tscert-paper`) and type
declarations (`"@cristianoc/tscert/paper"`):

```sh
npx tscert --paper src/file.ts --project .
npx tscert-paper --batch src/a.ts src/b.ts --project . --json
```

Paper-mode verdicts stay separate from ordinary `tscert`'s proved
`mode8Accepted_sound` verdict and name the prototype's `paperKeptFactsSurvive`
axiom. Full CLI and `--contracts` / `--contracts=ts` output documentation lives
in [REQUEST-PROTOCOL.md](docs/REQUEST-PROTOCOL.md) and
[AGENT-GUIDE.md](docs/AGENT-GUIDE.md).

## Build and test from source

Prerequisites: Node ([`.nvmrc`](.nvmrc)) and Lean
([`lean/lean-toolchain`](lean/lean-toolchain)).

```sh
make setup                                             # Node dependencies
make build                                             # Lean verifier and stage runner
make check FILE=pipeline/examples/array-last-element.ts # verify one file (CONTRACTS=1 or CONTRACTS=ts)
make test                                              # make test-checks && make test-cases
make help                                              # all targets
```

## Read next

- **Architecture & TCB:** [DESIGN.md](docs/DESIGN.md)
  ([documentation map](docs/DESIGN.md#documentation-map)),
  [LANGUAGES.md](docs/LANGUAGES.md), [TRUST-REDUCTION.md](docs/TRUST-REDUCTION.md).
- **Theory:** [SEMANTICS.md](docs/SEMANTICS.md),
  [POSITIVE-TYPES.md](docs/POSITIVE-TYPES.md),
  [RECURSIVE-EQUATIONS.md](docs/RECURSIVE-EQUATIONS.md),
  [EXPRESSION-TYPING.md](docs/EXPRESSION-TYPING.md),
  [STATE-AND-REFINEMENT.md](docs/STATE-AND-REFINEMENT.md),
  [FOOTPRINTS.md](docs/FOOTPRINTS.md), [ARITHMETIC.md](docs/ARITHMETIC.md),
  [SINGLE-PASS.md](docs/SINGLE-PASS.md).
- **Source & contracts:** [SOURCE-MODEL.md](docs/SOURCE-MODEL.md),
  [SOURCE-ELABORATION.md](docs/SOURCE-ELABORATION.md),
  [SOURCE-CONTRACTS.md](docs/SOURCE-CONTRACTS.md),
  [SOURCE-FRAGMENT.md](docs/SOURCE-FRAGMENT.md),
  [ANNOTATIONS.md](docs/ANNOTATIONS.md), [AGENT-GUIDE.md](docs/AGENT-GUIDE.md).
- **Benchmarks & development:** [CENSUS.md](docs/CENSUS.md),
  [AGENTS.md](AGENTS.md), [WORK.md](WORK.md),
  [tests/README.md](tests/README.md), [REFERENCES.md](docs/REFERENCES.md).

## On the shoulders of

TScert builds on
[Appel and McAllester's indexed model](docs/REFERENCES.md#appel-and-mcallester-2001),
[Ahmed's semantics of types for mutable state](docs/REFERENCES.md#ahmed-2004),
[Wright and Felleisen's syntactic type soundness](docs/REFERENCES.md#wright-and-felleisen-1994),
[Reynolds's parametricity](docs/REFERENCES.md#reynolds-1983),
[Abadi and Cardelli's theory of objects](docs/REFERENCES.md#abadi-and-cardelli-1996),
[semantic subtyping](docs/REFERENCES.md#frisch-castagna-and-benzaken-2008),
[JSCert](docs/REFERENCES.md#bodin-et-al-2014-jscert), the
[ECMAScript specification](docs/REFERENCES.md#ecma-262), and
[Lean 4](docs/REFERENCES.md#lean-4). See [REFERENCES.md](docs/REFERENCES.md).

## License

Licensed under the [NON-AI MIT License](LICENSE): MIT terms excluding use in
training or improving machine-learning systems and training datasets, including
derivatives. Text and data mining rights are reserved under Article 4(3) of
Directive (EU) 2019/790 ([ai.txt](ai.txt)).
