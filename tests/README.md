# Verification regressions

`make test-checks` builds, then runs the fast checks and the controls
([`test-all.sh`](../test-all.sh), [`single-pass-controls.mts`](single-pass-controls.mts));
`make test-cases` builds, then runs the pipeline cases
([`pipeline/run-cases.mts`](../pipeline/run-cases.mts)).

The pipeline cases are listed in [`pipeline/cases.mts`](../pipeline/cases.mts),
each a source file under [`pipeline/examples/`](../pipeline/examples/) with its
expected outcome, run by `pipeline/run-cases.mts` (`make test-cases`, and
`make cases P=…` for those whose names contain `P`); the controls no case can
make are `single-pass-controls.mts`'s. The cases run in one worker process
per core, each keeping its TypeScript compiler between cases, with progress
on standard error. Two families in
`pipeline/examples/` hold one source per feature, every function checked:

- `stateful-source/`: storage contracts, refinements, loops, generics and the
  operations of the fragment, one phenomenon per file.
- [`callables/`](../pipeline/examples/callables/README.md): call signatures,
  callable objects, arity, receivers and argument lists.

Lean tests build alongside the implementation in `lean/Verification/Tests/`.

`make test-pretext PRETEXT=<checkout> [FILES=a.ts,…]` builds, then runs
[`pretext-tier.mts`](pretext-tier.mts), the tier for a bounds capability
for pretext: the bounds pattern cases (`bounds-pattern-*`, one gap per
pattern of pretext's bound rewrites, with its supported and unsafe
neighbours), the existing cases its `boundsList` names, each with the
mechanism it stands for, and the functions of the checkout's `src/` files,
each file checked unit by unit, against
[`pretext-tier-expected.json`](pretext-tier-expected.json), the record for
the checkout's commit: a function recorded verified and refused here fails
the tier, and `UPDATE=1` records the functions for the commit. The tier
reads the checkout's `src/` through a project of its own, which extends the
checkout's `tsconfig.json` with no type package, so a fresh clone of
pretext needs no install. CI's `pretext` job
([ci.yml](../.github/workflows/ci.yml)) runs the tier on each pull request
and each push to `main`, at the pretext commit it pins and with a stage
limit of 180 s.

A case naming a project reads its imports and declarations from it:

| Project | Holds, for which cases |
| --- | --- |
| `pipeline/imports-project/` | value imports |
| `pipeline/blocker-project/` | the front end's own regime (ES2022, bundler resolution) with its installed Node declarations, for the `blocker-*` cases and the others its `tsconfig.json` names |
| `pipeline/library-project/` | a typed library of reactive collections (`collections.ts`) with Node's pinned types, for the `collections-*` cases |
| `pipeline/compiler-api-project/` | the compiler API, the package `typescript` the front end pins, for the `*compiler-api*` cases |
| `pipeline/augmented-project/` | an augmentation of `ObjectConstructor` from a module of its own, for the `*augmented*` cases |
| `pipeline/host-augmented-project/` | an augmentation merging members into the compiler API's host types, for the `invalid-host-augmentation-*` cases |
| `pipeline/fake-lib-project/` | `pipeline/fake-lib/`, a file named like a standard library file, for the `*fake-lib*` cases |
| `pipeline/exact-optional-project/` | `exactOptionalPropertyTypes`, under which `-?` keeps an optional field's type, for the `*exact-optional*` cases |
| `pipeline/verifier-copy-project/` | a copy of the verifier's declarations in another layout, for the `*verifier-copy*` cases |
| `pipeline/node-types-heritage-project/` | Node's `statSync` declared through a `StatSyncFn` with a base other than `Function`, for `invalid-node-types-heritage-stat` |
| `pipeline/node-types-let-project/` | Node's `statSync` declared by `let`, for `invalid-node-types-let-stat` |
| `pipeline/lib-collision-project/` | a file at `typescript/lib/lib.augment.d.ts`, the path a standard library identity is printed with, for the `*lib-collision*` case |
| `pipeline/merged-*-project/` | one member merged into one standard library interface each (`Array`, `ReadonlyArray`, `Object`, `Function`, `Iterator`, `ArrayIterator`, `String`, `Iterable`, and `ReadonlyArray`'s `at` restated, renamed, narrowed and reached along two bases), for the cases whose file names contain the directory's `merged-*` part |
| `pipeline/parse-int-overload-project/` | an overload added to the standard library's `parseInt`, for the `*parse-int-overload*` case |
| `pipeline/host-global-project/` | globals declared in a declaration file of its own, for the `*host-global*` cases |
| `pipeline/fake-process-project/` | a `process` spelled as Node's, for the `*fake-process*` case |
| `pipeline/host-fixture-project/` | `pipeline/host-fixture/`, a package whose manifest names the host package and whose `Node` reaches no node list: as a case no host (`host-fixture-lookalike`); `tests/single-pass-controls.mts` activates it under the compiler API's description naming its installation and digest for the `*host-fixture*` controls of reading rule 1 |
| `pipeline/family-fixture-project/` | `pipeline/family-fixture/`, a stand-in host package `tests/single-pass-controls.mts` activates under the compiler API's description, for the controls of a method a family declares optional |
| `pipeline/string-family-fixture-project/` | `pipeline/string-family-fixture/`, a string-tagged stand-in family activated beside the compiler API's by a description of its own, for the controls of a second family |

The fixture projects' `node_modules` are links `pipeline/fixture-links.mts`
creates.

This directory holds the suites that check the repository around the
pipeline. `test-all.sh` runs each but `compiler-api-shapes.mts`, which
`make compiler-api-shapes` and CI run, `pretext-tier.mts`, which
`make test-pretext` runs, and `session-reuse.mts`, which
`single-pass-controls.mts` runs beside its controls, as it runs the full
`observed-stages.mts` (`test-all.sh` runs it with `--reads`);
`force-tool-failure.mts` is the forced failure `tool-failures.mts` imports:

| Tests | Coverage |
| --- | --- |
| [`docs.mts`](docs.mts) | Documents: links, anchors and math GitHub renders. |
| [`json-field-names.mts`](json-field-names.mts) | TypeScript and Lean use the same JSON field names. |
| [`node-runs.mts`](node-runs.mts) | The examples and native-contract counterexamples run under Node with the outcomes the cases state. |
| [`trusted-inputs.mts`](trusted-inputs.mts) | The front end's trusted inputs: the Node version, pinned declarations, resolved files, imports, the array overlay. |
| [`tool-failures.mts`](tool-failures.mts), with [`force-tool-failure.mts`](force-tool-failure.mts) | A failure of the compiler's API forced at each kind of site that catches what a query throws (a read refused into a value or a located error, a lookup made an absence, a computed type refused when generic, an imported module left out, `unchecked.mts`'s uninspected nodes) is reported as a tool failure, also when it strikes after a request was sent, a native read failure included; no request follows on a damaged channel, and the next parse opens a fresh compiler; a failure releasing the compiler is a tool failure naming the refusal in flight; an abandoned compiler's process ends; `unchecked.mts` reports every panic, retried or not; a step killed by a signal is a tool failure. |
| [`stage-store.mts`](stage-store.mts) | The [stage store](../docs/STAGE-STORE.md) with stand-in stages: dependency invalidation, concurrent publication, an interrupted writer, a timeout/success race, writable artifact isolation, timeouts at a longer limit and retried, and an edit of the replay policy replaying its entries. |
| [`shared-work.mts`](shared-work.mts) | The work shared within a process: an attempt's answers, a snapshot's query answers and every compiler's ledger. |
| [`session-reuse.mts`](session-reuse.mts) | Retained declaration sessions: a parse in a reused session is byte for byte the parse in fresh compilers, in forward, reverse and A–B–A orders, and the replacements, invalidations and failed restorations [retained declaration sessions](../docs/STAGE-STORE.md#retained-declaration-sessions) lists. |
| [`observed-stages.mts`](observed-stages.mts) | With `--reads` (a fast check), that the stages' code reads the file system only through `tools/files.mts`; in full, run by `single-pass-controls.mts`, that a parse replays after an unchanged run and executes after each change that alters what it read, that forged entries are refused, and that the confined compiler is killed on a read the API's queries do not serve. |
| [`compiler-api.mts`](compiler-api.mts) | The compiler-API contract against the installed package: the host package is the audited installation with the reviewed declarations (C0); the host enums' declared values are their runtime values (C1); node lists answer as dense readonly arrays, `jsDoc` allocates on each read, a stable member does not (C4); open reads find data properties or audited getters (C5); the stated guards (C6); the symbol tables and type predicates (C7). |
| [`compiler-api-guards.mts`](compiler-api-guards.mts) | Each family's guard table, the compiler API's and the string-tagged stand-in's, equals its generator's output, and every entry run under Node answers exactly its tag set (C2). |
| [`compiler-api-shapes.mts`](compiler-api-shapes.mts) | Every node of a corpus holds the properties its shape states required, or a correction covers them (C3), and its members read one value throughout (C4). |
| [`host-families.mts`](host-families.mts) | The family interpreter on declarations no audited package has: generic arms, residual members, refinements, and tampered tag enum objects. |
| [`regexp-shapes.mts`](regexp-shapes.mts) | The capture-shape reading of regex literals against the host: known shapes, counterexamples and a seeded fuzz. |
| [`caught-errors.mts`](caught-errors.mts) | The makers and handlers of caught errors on real failures: I/O failures, tool failures and absences. |
| [`diagnostic.mts`](diagnostic.mts) | The decoder of diagnostic records, a wire apart from proof acceptance. |
| [`claim-text.mts`](claim-text.mts) | The claim printer on malformed input, which no source can make. |
| [`single-pass-controls.mts`](single-pass-controls.mts), with [`single-pass-control-inputs.mts`](single-pass-control-inputs.mts) and [`single-pass-mutations.mts`](single-pass-mutations.mts) | The single pass's controls, run by a pool of control processes, every operation replayed from the stage store: each forced proposal of the list `single-pass-control-inputs.mts` (a positive unit accepted unforced, every unit refused under its force), forged parser documents refused, every Node counterexample refused, mutations of the pass's checks each caught, and the per-SCC unit stage's store and row-table boundary over a fresh store; [the controls](../docs/SINGLE-PASS-CONTROLS.md) list what each guards. |
| [`rule-inventory.mts`](rule-inventory.mts) / `rule-inventory.snap` | The rules REQUEST-PROTOCOL documents are the rules Lean declares. |
| [`prototype-isolation.mts`](prototype-isolation.mts) | Production TypeScript (`tools/`, `pipeline/`) and Lean (`lean/Verification/`, `lean/Main.lean`) never import the disposable paper-rules prototype (`dev/paper-annotations.mts`, `dev/paper-rules.mts`, `lean/PaperRulesPrototype.lean`), and each prototype file carries the deletion banner. |
| [`unchecked-project/`](unchecked-project/) | The counterexamples [`tools/unchecked.mts`](../tools/unchecked.mts) must report, each line marked `// expected: KIND`: flows of an external `any` (`library/` declares them) through results, properties read and written, index signatures, aliases, generic arguments, heritage, defaults beside constraints, conditional types, callback and rest parameters and an unreviewed input; the compiler's brands; `JSON.stringify(undefined)`; suppression directives, a syntax error; values still typed `any`; functions at a unit's boundary; and, unmarked, the `Object.assign` mutations outside the check. |
| `unchecked-project/gaps.mts` | Unmarked: the documented gaps, programs the check accepts by its stated limit (the relations `any` satisfied in an outside declaration are not re-established) though the written program or the written types refuse them. |
| [`unchecked-broken/`](unchecked-broken/) | A project the command must refuse: its external declaration names a type that does not exist. |
| `node-shapes-corpus/` | Sources the compiler-API shape check walks beside the repository's own: TypeScript, JSX, JavaScript with JSDoc, declarations and recovered syntax. |

## Which tests to keep

The pipeline cases (`pipeline/cases.mts`) are the primary signal: they
exercise the unproved parts together (parser, lowering, the pass's front,
wire); what Lean proves needs no test.

- **Prefer a pipeline case:** a new feature's test is a source file with its
  expected outcome, positive and negative, not a unit test of an
  intermediate step.
- **Feature gaps follow the census.** A safe feature-gap case with no census
  association is not kept, unless another test depends on it or it
  exercises an explicit, enforced fragment or contract restriction; negative
  cases whose programs are unsafe under the stated assumptions are kept.
  Removing a feature case changes the test inventory, not the supported
  fragment or measured coverage; reconcile its documentation and any work
  item whose sole obligation is that case.
- **Research tests are temporary:** a test written while working a feature
  out (a Lean `#guard` on a hand-built graph, a probe of one tool) is
  retired in the same or the next commit once a case covers the behaviour.
- **Keep a test only for what the pipeline cannot show:** a refusal no source
  can reach (a forged fragment, a forced proposal, a tampered declaration),
  a boundary of a trusted input (the `ArrayProto` overlay), or a
  speed-critical check.
- **Remove what adds no signal:** a test a proof already covers, or one that
  repeats another's inputs through the same path. A forged-fragment control
  is removed only once it is shown not to test lowering, which is unproved.

## The suite's shape

- **Suites start together:** a suite is a `run_test <seconds> "Name"
  command…` line of [test-all.sh](../test-all.sh), a failure counted, never
  fatal, its budget about three times its healthy duration on 12 cores, at
  least 30 s.
- **A case is a source with its expected outcome; anything else is a
  control.** A check of a source through the pipeline is a case of
  `pipeline/cases.mts`; a check of the verifier or the pipeline on an input
  no case makes (a forged fragment, a forced proposal, a mutation, an
  injected failure, a family override) is a control of
  `tests/single-pass-controls.mts`; a check running no stage is a suite of
  `test-all.sh`. Mutation controls stay in `make test-checks`: each shows a
  check of the pass is what refuses a unit.
- **Controls replay like stages:** each registers with `control(name, …)`,
  is independent of the others and states its own family overrides
  ([controls](../docs/STAGE-STORE.md#controls)); a control of the store itself
  names a fresh store and runs in `make test-infra`.

## Adding a case

A new feature comes with a positive witness and an independent negative
control. Promotion of a boundary case depends on the semantics and
checking, not merely on the parser accepting the syntax.

A negative control must be independent: it must fail the check being added and
pass every shortcut that would also accept the positives. A bad program that
any lowering refuses proves nothing about the new rule. For a universal check,
this means a program that satisfies every observed instance and fails only the
universal obligation — `pipeline/examples/invalid-scheme-capture.ts`
instantiates its binder at `boolean` at every call, so per-call specialization
accepts it and only scheme introduction refuses it. A control must reach that
obligation and fail there; a refusal before any obligation exists is a boundary
fixture, not a control, and is filed as one.

Each example function has a doc comment explaining the behavior or proof
obligation it illustrates. For unsupported examples, the comment distinguishes
the adapter's limitation from a soundness result; loop examples say when
termination is not established.
