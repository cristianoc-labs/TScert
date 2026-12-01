<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/readme/lockup-dark.png">
    <img src="assets/readme/lockup-light.png" width="410" alt="TScert: a sound core for TypeScript">
  </picture>
</p>

TScert checks that TypeScript functions are type-safe, and accepts a function
only with a proof. A checker whose soundness is proved in Lean validates that
proof. It never trusts the types that TypeScript or the proposing tools infer;
what it does trust is listed under [What acceptance means](#what-acceptance-means).

https://github.com/user-attachments/assets/c539cf25-8956-4bd5-88ca-795873acab34

## Why

TypeScript's type checker is deliberately unsound in places: `any`, type
assertions, unchecked index reads and covariant arrays let programs that pass
`tsc` still read `undefined` where a type says `string`. TScert gives a stronger
answer for the code it accepts: for every input that meets its annotations, the
function's translation into a formal model never applies an operation to a value
it does not fit, and never returns a value outside its result type. A theorem in
Lean states that guarantee, and the checker that decides acceptance is the code
the theorem is about.

## An example

<img src="assets/readme/checker.png" width="110" align="right" alt="The checker, a turnstile with a magnifying glass">

TypeScript accepts this function (under `strict`, which leaves
`noUncheckedIndexedAccess` off). TScert refuses it:

```ts
export function stale(xs: string[]): string {
  const n = xs.length;
  xs.pop();
  return xs[n - 1]; // past the end after the pop: undefined at run time
}
```

Abridged output (offsets refer to the example file):

```text
"status": "unverified"
reject: source expression obligation at [219,228): evidence search failed: no derivation of its return-contract claim
obligation: its operands' claims are undefined | string; its claim is string
```

With the result type stated honestly, `string | undefined`, TScert accepts it.

TypeScript's `noUncheckedIndexedAccess` refuses `stale` too, by typing every
index read `string | undefined`. It then refuses this loop as well, whose read
the condition `i < xs.length` keeps in bounds; TScert verifies it:

```ts
export function total(xs: string[]): number {
  let n = 0;
  for (let i = 0; i < xs.length; i++) n += xs[i].length; // flag: possibly 'undefined'
  return n;
}
```

TypeScript accepts the next function under every flag, since it relates arrays
covariantly. The `push` puts a number in `xs`, and under Node `toUpperCase`
throws a `TypeError`. TScert refuses the assignment, as a writable array is
invariant in its element type:

```ts
export function shout(xs: string[]): string[] {
  const ys: (string | number)[] = xs;
  ys.push(1);
  return xs.map((x) => x.toUpperCase());
}
```

Each is a pipeline case:
[`invalid-array-last-after-pop.ts`](pipeline/examples/invalid-array-last-after-pop.ts),
`afterPop` in [`array-last-element.ts`](pipeline/examples/array-last-element.ts),
[`array-index-loop.ts`](pipeline/examples/array-index-loop.ts) and
[`invalid-array-covariance.ts`](pipeline/examples/invalid-array-covariance.ts).

## How it works

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="diagrams/architecture-dark.png">
  <img src="diagrams/architecture-light.png" alt="Parse, plan and elaborate are trusted on review; propose and search are proposals that may be wrong; check is proved sound and receives the certificate and the same request elaboration produced.">
</picture>

A front end on TypeScript's compiler API reads the source and the
declarations it uses, and Lean plans its execution. Lean translates each
function into a small formal language (the *calculus*) whose execution and
safety are defined in Lean. A single forward pass over the translation
computes the type of every expression and variable and the facts at each
loop head (its *proposals*, none trusted) and checks, at every step, that the
program meets them; a theorem states that a unit the pass accepts is safe
([the single pass](docs/SINGLE-PASS.md)). [The stages](docs/DESIGN.md#stages) describe
each step.

## What acceptance means

Acceptance proves, of the function's translation into the calculus, that for
inputs and a heap meeting their declared types it does not get stuck and does
not return a value outside its result type. It may throw or run forever. The
theorem is
[`mode8Accepted_sound`](lean/Verification/Source/Claims/PassUnitRun.lean). Some things are
trusted rather than proved:

- that the translation from TypeScript to the calculus is faithful (reviewed and
  tested, not proved);
- that library and host functions behave as their reviewed contracts state;
- that callers and imports meet their declared types;
- Lean itself.

The [trust surface](docs/DESIGN.md#trust-surface) lists every assumption, and
[what "verified" means](docs/DESIGN.md#what-verified-means) states the guarantee
exactly.

## Questions

**TypeScript is unsound. How can a checker of it be sound?** TScert has its own
semantics of the code: a calculus with a semantic model, in which each operation
has its JavaScript meaning. A function TypeScript accepts only by an unsound
rule, such as covariant arrays, has no proof there, and TScert refuses it. The
open question is how much ordinary code it accepts.

**Does a stricter `tsconfig` give the same guarantee?** No configuration is
sound. [An example](#an-example) shows a flag that refuses a safe loop along
with the unsafe read, and a function that every flag accepts and that throws
under Node. Bivariant method parameters are another unsound rule no flag closes
([`invalid-set-covariant.ts`](pipeline/examples/invalid-set-covariant.ts)).

**What does a proof look like?** A run of a program proved sound once. The
front end lowers each function to a program graph, and the single pass
computes a type for each program point and checks each step against the
calculus's typing rules ([How it works](#how-it-works)). Nobody writes a proof by hand: a person or an
agent runs TScert as they run `tsc`.

**What does the proof assume about JavaScript?** No object is a proxy, standard
built-in prototypes keep their standard methods, values at a declared type are
plain data objects whose fields are data properties, and library and host
functions meet their reviewed contracts. The
[trust surface](docs/DESIGN.md#trust-surface) states each assumption and what
relies on it.

**What blocks the remaining functions, and is any of it out of reach in
principle?** Nothing found so far is out of reach. Each refusal is a
pattern the calculus has no rule for yet, a library function with no reviewed
model, or code whose invariant is left implicit. The first is closed by a rule
with its soundness proof, the second by a model audited against the real
implementation, the third by rewriting the code to state the invariant. What
remains open is cost: a rule's complexity weighed against how much code uses the
pattern, and some patterns are better rewritten than supported. The
[gap priorities](docs/deep-dives/gap-priorities) rank the refusals of TScert's
own front end by the code they hold back.

**Is it a replacement for TypeScript?** It checks ordinary TypeScript source,
read through the TypeScript compiler's own API, and the code it accepts compiles
and runs as before.

## Status

TScert is a research prototype, built to illustrate ideas and unfinished by
design. Its benchmark is its own
front end: at [v0.94](https://github.com/cristianoc/TScert/releases/tag/v0.94),
643 of the 686 functions of `tools/` verify, each checked in its own unit
with what it calls read at its stated signature (census of `ae20a6c6`,
2026-11-04). The [coverage metrics](docs/DESIGN.md#function-coverage-and-release-thresholds)
and the [status table](WORK.md#status) give the definitions and the dated
measurements.

In outline, the supported subset covers:

- `const`/`let`, patterns, `if`, `switch`, loops including `for...of` and
  `for...in`, labeled blocks, `throw` and `try`/`catch`/`finally`;
- primitives with literal types, arithmetic, comparisons, template literals,
  `typeof`, `in`, `instanceof` and strict equality;
- object literals with spreads, records, index signatures, arrays and tuples,
  optional chaining, enums, and classes with fields, methods and a base class;
- functions, closures, optional, default and rest parameters, generic functions
  certified for every admissible type argument, `async` and `await` of native
  promises;
- declared types: aliases, interfaces, unions, intersections and library types
  through reviewed contracts.

`any` is refused, and a type assertion (`e as T`, `e!`) decides nothing. Every
unsupported form is refused with a reason and a location. The
[fragment boundary](docs/SOURCE-FRAGMENT.md#fragment-boundary) lists what is
refused and why.

## On the shoulders of

TScert builds on decades of work on types and semantics, among them
[Appel and McAllester's indexed model](docs/REFERENCES.md#appel-and-mcallester-2001)
for foundational proof-carrying code,
[Ahmed's semantics of types for mutable state](docs/REFERENCES.md#ahmed-2004),
[Wright and Felleisen's syntactic type soundness](docs/REFERENCES.md#wright-and-felleisen-1994),
[Reynolds's parametricity](docs/REFERENCES.md#reynolds-1983),
[Abadi and Cardelli's theory of objects](docs/REFERENCES.md#abadi-and-cardelli-1996),
[semantic subtyping](docs/REFERENCES.md#frisch-castagna-and-benzaken-2008),
[JSCert](docs/REFERENCES.md#bodin-et-al-2014-jscert), the
[ECMAScript specification](docs/REFERENCES.md#ecma-262) and
[Lean 4](docs/REFERENCES.md#lean-4). [REFERENCES](docs/REFERENCES.md) lists
every work, with what TScert takes from it and where.

## Install the CLI

**Research preview.** A verified result applies to the checked units under
the contracts used for that run. Use `--contracts` to inspect those contracts.
The supported TypeScript fragment, CLI, and output format may change.

The pkg.pr.new check on a TScert pull request shows its commit-pinned install
URL. With the Node version pinned in [`.nvmrc`](.nvmrc), install a preview
from your project and check a source in a strict TypeScript project:

```sh
npm install --save-dev 'https://pkg.pr.new/cristianoc/TScert/@cristianoc/tscert@COMMIT'
npx tscert src/example.ts --project . --contracts
```

The preview installs the JavaScript CLI and selects its native verifier and
stage runner for Linux x64 or Apple Silicon macOS. Linux runs the compiler
inside Bubblewrap and requires
unprivileged user namespaces. The CLI prints the verdict as JSON and exits
with status zero when it verifies the source. Projects that use TScert effect
annotations can add `"@cristianoc/tscert/effects"` to
`compilerOptions.types` in their TypeScript configuration.

To check several files in one process, use a shared project and options:

```sh
npx tscert --batch src/first.ts src/second.ts --project .
```

Batch mode prints one JSON object per line in argument order. Each object
includes the input path as `source` alongside its verdict and, when a run
directory was created, its `artifacts` path. The command checks every file
and exits with status zero only when all files verify. Use `--batch` with
one file when a script needs the same format for any input count.
With `--contracts=ts`, stderr contains a separate declaration report for
each file.

GitHub Actions also provides standalone `tscert-linux-x64` and
`tscert-darwin-arm64` artifacts. Extract your platform's artifact and pass
the resulting `.tgz` to `npm install --save-dev`.

From a source checkout, `make package-cli CLI_VERSION=0.1.0-dev` builds the
local platform's tarball in `_build/npm/`. Run `make setup` first to install
dependencies. `make test-installed-cli` runs the CLI from a clean npm install.

## Try it

Prerequisites: Node at the version [`.nvmrc`](.nvmrc) pins and the pinned
[Lean toolchain](lean/lean-toolchain). Then:

```sh
make setup                                   # node dependencies
make build                                   # the Lean verifier and the stage runner
make check FILE=pipeline/examples/array-last-element.ts
```

`make check` prints the outcome and the directory holding the run's documents:
the source, the parser's output and the pass's log. With `CONTRACTS=1`
(`verify-source.mts --contracts`) the outcome also lists the external
contracts the verdict relies on, as each unit's verdict line records them
where the check reads them: each value of the declaration document a unit
reads, and each member whose type it computes (`StringProto.charAt`,
`JSON.stringify`), by the declaration whose row states it
([verdict lines](docs/REQUEST-PROTOCOL.md#the-file-worker)); each with the
overlay it is read through, the row of the
[trust surface](docs/DESIGN.md#trust-surface) stating its trust, or none for
a member read as its declaration states it, and its type as the run's
declaration document states it, the document the check read
(`JSON.stringify: (p0: JsonValue, p1: null | undefined, p2: number | string | undefined) => string`);
the same list, by trust row, one line per contract, goes to standard error.
A type is written as TypeScript writes one, its parameters named by
position and its binders with their bounds, with TScert's spellings for
what TypeScript has none of (`Dense<…>`, `Sparse<…>`, `Modifies<{…}, R>`
for a normal return's frame, `Fresh<R>`; [annotations](docs/ANNOTATIONS.md))
and a signature's preconditions in a comment after its result
(`/* requires safeInteger(p0) && 0 <= p0 && p0 + 1 <= strLength(this) */`);
a callable's other postconditions and its throw's frame are not written.
Signatures differing only in one frame are one line, `F` standing for each
frame it lists.

With `CONTRACTS=ts` (`--contracts=ts`) standard error holds the same
contracts as a TypeScript declaration file, the outcome's JSON unchanged:
TScert's spellings declared once at its top as type aliases, a comment
opening each trust row with where its overlay is stated, a value as
`declare function` (one signature per overload) or `declare const`, an
intrinsic's `%…%` name made an identifier with the name in a comment, and
the members read of one declaration as one `interface` of method
signatures. Signatures differing only in one frame are one signature
binding it, `F extends Frame`, the frames it is one of in a comment. The
file is TypeScript syntax. Its type check can fail: a reference names a
declaration the file does not declare, one the check read no member of,
and the document may state a type TypeScript refuses, such as a type
guard's type that is not its parameter's.

## Develop

```sh
make test        # both below
make test-checks # fast checks and the controls (forged documents and claims)
make test-cases  # every pipeline case: source files with their expected outcome
make help     # every target
```

## Read next

- [DESIGN](docs/DESIGN.md): principles, architecture, the trust surface, and the
  [documentation map](docs/DESIGN.md#documentation-map) of every document.
- [SEMANTICS](docs/SEMANTICS.md), [POSITIVE-TYPES](docs/POSITIVE-TYPES.md),
  [PROGRAM-TYPING](docs/PROGRAM-TYPING.md): the calculus, its types and its
  typing rules.
- [SINGLE-PASS](docs/SINGLE-PASS.md): the single pass: what it checks, how
  it walks a unit, the facts it proposes at loop heads, and its theorems.
- [ARITHMETIC](docs/ARITHMETIC.md): the integer facts over values, lengths
  and bounds, and the clauses that state them.
- [AGENT-GUIDE](docs/AGENT-GUIDE.md): using the `tscert` CLI and refactoring
  TypeScript code to verify without weakening soundness (shipped in the npm
  package).
- [ANNOTATIONS](docs/ANNOTATIONS.md): every annotation TScert reads, with an
  example each.
- [SOURCE-MODEL](docs/SOURCE-MODEL.md),
  [SOURCE-ELABORATION](docs/SOURCE-ELABORATION.md),
  [SOURCE-CONTRACTS](docs/SOURCE-CONTRACTS.md),
  [SOURCE-FRAGMENT](docs/SOURCE-FRAGMENT.md): how TypeScript values and
  operations map to the calculus, how each source form lowers, how types and
  library contracts are read, and what the fragment refuses.
- [AGENTS](AGENTS.md): the rules for changing the project: what a change
  must carry, which tests to keep, and how commits are recorded.
- [WORK](WORK.md): open work and its status.
- [Pipeline cases](tests/README.md): worked examples of every supported
  construct, positive and negative.
- [REFERENCES](docs/REFERENCES.md): the work TScert draws on.

## License

Licensed under the [NON-AI MIT License](LICENSE): the MIT terms, with the code
excluded from use in training or improving machine-learning systems and from
datasets for that training, also for its derivatives.

The copyright holder reserves the rights in this repository against text and
data mining, under Article 4(3) of Directive (EU) 2019/790, including for
training or improving machine-learning systems; [ai.txt](ai.txt) states the
same reservation in machine-readable form.
