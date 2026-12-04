# Glossary

Technical terms used across TScert's documents and commit records, linked to
their owning sections. Commit-record and review-process terms live in
[the review skill](../.claude/skills/review/SKILL.md#commit-record-vocabulary).
Areas follow the pipeline's order; entries are alphabetical within each.

## The pipeline

- **calculus**: the untyped call-by-value operational language defined in Lean into which TypeScript functions lower ([operational language](SEMANTICS.md#operational-language)).
- **calculus graph**: a function's lowered `ControlFlow.Program` graph of calculus terms over which typing and safety are defined ([stages](DESIGN.md#stages)).
- **candidate** (loop-head invariant): a linear fact proposed at a loop head by head inference, kept when every incoming edge establishes it ([stages](DESIGN.md#stages)).
- **certificate**: a finite derivation object validated by a checker, such as recursive subtype dependencies or a linear arithmetic proof ([incompleteness](DESIGN.md#incompleteness)).
- **checker** / **verifier**: the Lean binary (`verifier`) whose single forward pass validates each lowered unit against proved rules ([stages](DESIGN.md#stages), [the CLI](REQUEST-PROTOCOL.md#run-the-verifier)).
- **claim**: a proposed type or state description attached to a program point, discharged as an obligation during checking ([source claims](SOURCE-CLAIMS.md)).
- **code unit** / **unit**: a top-level function, a mutually recursive function SCC, or a module-initialization body checked together for one verdict ([modules and code units](DESIGN.md#modules-and-code-units)).
- **declaration graph** / **declaration document**: the source type equations and external value bindings collected by the front end ([stages](DESIGN.md#stages)).
- **declaration reader**: the front-end component collecting declarations reachable from a source file ([source contracts](SOURCE-CONTRACTS.md)).
- **elaboration**: Lean's translation of a unit's Fragment into a calculus program and obligations via execution planning, synthesis, and lowering ([elaboration, synthesis and lowering](SOURCE-ELABORATION.md#elaboration-synthesis-and-lowering)).
- **environment**: the mapping of lexical bindings to values at runtime (`Env`) or to types/facts at a program point ([stages](DESIGN.md#stages)).
- **equation lowering**: Lean's translation of source declarations and annotations into recursive type equations ([implementation map](DESIGN.md#implementation-map)).
- **evidence**: step derivations and fact justifications checked by the pass ([REQUEST-PROTOCOL.md](REQUEST-PROTOCOL.md)).
- **execution plans**: the type-independent statement graph and evaluation/binding schedules derived from a Fragment ([stages](DESIGN.md#stages)).
- **execution point** / **program point**: a node in a body's statement graph where entry types and facts attach ([types at program points](DESIGN.md#types-at-program-points)).
- **Fragment**: the parser's AST for the supported TypeScript subset ([stages](DESIGN.md#stages), [FRAGMENT-FORMAT.md](FRAGMENT-FORMAT.md)).
- **front end**: the TypeScript program (`tools/`) on TypeScript's compiler API that parses source and collects declarations ([stages](DESIGN.md#stages)).
- **gate** (parser gate): admission of a source form only where lowering preserves JavaScript semantics, with a located refusal otherwise ([adding a source form](SOURCE-ELABORATION.md#adding-a-source-form)).
- **lowering**: Lean's translation of a Fragment into a calculus program at synthesized types; **parser lowering** is source-to-Fragment desugaring ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#elaboration-synthesis-and-lowering)).
- **obligation**: a typing, subtyping, or state judgment required for unit acceptance ([types at program points](DESIGN.md#types-at-program-points)).
- **parser**: the front-end modules (`tools/fragment-parse.mts` and helpers) emitting the Fragment ([stages](DESIGN.md#stages)).
- **pipeline**: the end-to-end orchestration (`pipeline/verify-source.mts`) running parse, module interfaces, and the single pass ([the entry point](DESIGN.md#the-pipeline-entry-point)).
- **request**: an in-memory unit payload holding its lowered calculus program and obligations ([LANGUAGES.md](LANGUAGES.md)).
- **search**: untrusted proof/subtype derivation search; search failure establishes nothing about safety ([incompleteness](DESIGN.md#incompleteness)).
- **source map**: diagnostic metadata linking calculus nodes and slots to source locations ([types at program points](DESIGN.md#types-at-program-points)).
- **source span**: a byte-offset pair locating syntax in a source file ([types at program points](DESIGN.md#types-at-program-points)).
- **synthesis**: Lean's untrusted forward walk proposing expression types, binding types, generic instances, and footprints ([stages](DESIGN.md#stages)).
- **type label**: an identifier naming a row in a recursive type graph ([types at program points](DESIGN.md#types-at-program-points)).
- **type reader**: translation of source annotations, declarations, and library contracts into type-graph equations ([SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md)).
- **wire**: JSON documents exchanged across processes (Fragment, module interfaces, slices, execution plans, diagnostics) ([LANGUAGES.md](LANGUAGES.md)).

## Outcomes and acceptance

- **binding-annotation** (obligation): refusal kind for a binding whose initializer fails to meet its annotation ([OBLIGATION-DIAGNOSTICS.md](OBLIGATION-DIAGNOSTICS.md#node-and-expression-obligations)).
- **error** / **tool failure**: infrastructure failure (crash, timeout, file-system or compiler failure) certifying nothing ([OBLIGATION-DIAGNOSTICS.md](OBLIGATION-DIAGNOSTICS.md#tool-failures)).
- **exhausted**: verification budget reached before deciding an obligation ([the entry point](DESIGN.md#the-pipeline-entry-point)).
- **mode8Accepted_sound**: the headline soundness theorem (`PassUnitRun.lean`), connecting all three `Mode8Accepted` cases (`main`, `slice`, `freshModule`) to `PassUnitSafe` ([what "verified" means](DESIGN.md#what-verified-means)).
- **safety**: partial correctness with exceptions — no stuck states and every normal return satisfies the return contract ([computations and recursive types](SEMANTICS.md#computations-and-recursive-types)).
- **unsupported**: refusal at source parsing or front elaboration (`unsupported/source`, `unsupported/proposal`) ([the entry point](DESIGN.md#the-pipeline-entry-point)).
- **unverified**: refusal by the single pass for lack of a derivation (`unverified/search`) ([the entry point](DESIGN.md#the-pipeline-entry-point)).
- **verified**: every unit in the input accepted by the single pass ([the entry point](DESIGN.md#the-pipeline-entry-point)).

## Cases, controls, and tests

- **case** / **pipeline case**: a source file with expected outcome in `pipeline/cases.mts` ([tests/README.md](../tests/README.md)).
- **control**: a test exercising inputs unreachable from valid source (forged documents, forced proposals, or mutated checks) in `tests/single-pass-controls.mts` ([STAGE-STORE.md](STAGE-STORE.md#controls)).
- **forged claim** / **forged document**: a hand-tampered input verifying that the checker refuses invalid payloads ([STAGE-STORE.md](STAGE-STORE.md#controls)).
- **mutation verifier**: a test build disabling a selected check (`TSCERT_TEST_MUTATIONS`) to confirm the check is load-bearing ([STAGE-STORE.md](STAGE-STORE.md#controls)).
- **Node counterexample**: a negative case executed under Node (`tests/node-runs.mts`) exhibiting the excluded runtime error ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#adding-a-source-form)).
- **suite**: `make test-checks` (fast checks and controls), `make test-cases` (pipeline cases), and `make test` (both) ([tests/README.md](../tests/README.md#the-suites-shape)).

## Stage store, census, and measurement

- **attempt**: one execution of a stage invocation ([STAGE-STORE.md](STAGE-STORE.md#shared-work)).
- **census**: whole-directory verification benchmark (`tools/` by default) counting modularly and transitively verified functions ([CENSUS.md](CENSUS.md#function-coverage-and-release-thresholds)).
- **census record**: persistent per-file record of census rounds, unit verdicts, omitted units, and timings ([STAGE-STORE.md](STAGE-STORE.md#census-records)).
- **entry**: a published stage-store result keyed by content digest ([STAGE-STORE.md](STAGE-STORE.md#entries-and-timeouts)).
- **front-end function coverage**: modularly verified top-level functions divided by all top-level functions in `tools/`, the release metric ([CENSUS.md](CENSUS.md#function-coverage-and-release-thresholds)).
- **invocation**: one stage call through the content-addressed runner ([STAGE-STORE.md](STAGE-STORE.md)).
- **key** / **stage key**: digest of a stage's implementation and complete input description ([STAGE-STORE.md](STAGE-STORE.md#keys)).
- **ledger**: complete log of file-system observations served to a compiler session ([STAGE-STORE.md](STAGE-STORE.md#shared-work)).
- **modular verification** / **transitive verification**: a census function is modularly verified when its own unit is accepted against declared module interfaces, and transitively verified (whole-closure) when its unit and full dependency closure are accepted ([CENSUS.md](CENSUS.md#function-coverage-and-release-thresholds)).
- **module isolation**: the conjecture that lowering an imported module in its own parser compiler yields identical bytes to lowering it inside its importer ([trust surface](DESIGN.md#trust-surface)).
- **module stage**: an observed stage nested inside a parse that lowers one imported module ([STAGE-STORE.md](STAGE-STORE.md#shared-work)).
- **Node-origin observation**: a file-system answer originating from Node's module resolver or loader, always re-read afresh ([STAGE-STORE.md](STAGE-STORE.md#shared-work)).
- **observations**: recorded file-system operation/path/answer tuples for an observed stage ([STAGE-STORE.md](STAGE-STORE.md#observed-stages)).
- **observed stage**: a stage (parse or TypeScript diagnostics) keyed by its pre-key plus recorded file-system observations ([STAGE-STORE.md](STAGE-STORE.md#observed-stages)).
- **pre-key**: the part of an observed stage's key known before execution ([STAGE-STORE.md](STAGE-STORE.md#observed-stages)).
- **process cache**: in-memory worker cache scoped to one process lifetime ([STAGE-STORE.md](STAGE-STORE.md#shared-work)).
- **query omission**: the conjecture that repeated identical compiler queries on an unreleased snapshot return identical text without side effects ([STAGE-STORE.md](STAGE-STORE.md#shared-work)).
- **read set**: the observations a cached computation depends on ([STAGE-STORE.md](STAGE-STORE.md#shared-work)).
- **record** (observed stage): observations collected during a stage execution ([STAGE-STORE.md](STAGE-STORE.md#shared-work)).
- **replay**: serving a validated stage-store entry on key match instead of re-executing ([STAGE-STORE.md](STAGE-STORE.md#replay-and-trust)).
- **retained declaration session**: a compiler instance kept open across declaration collections for a named project ([STAGE-STORE.md](STAGE-STORE.md#retained-declaration-sessions)).
- **shard** (`SHARD=i/n`): one of $`n`$ parallel file partitions in a census run ([AGENTS.md](../AGENTS.md#measuring-coverage-on-main)).
- **shared work**: in-process memoization of attempts, resolutions, and queries ([STAGE-STORE.md](STAGE-STORE.md#shared-work)).
- **snapshot**: a compiler program state held across queries until released ([STAGE-STORE.md](STAGE-STORE.md#retained-declaration-sessions)).
- **stage**: one pipeline step (parse, module, interface plan, module interface, pass) or control operation ([the stage store](DESIGN.md#the-stage-store)).
- **stage store**: content-addressed cache backing stage replay ([STAGE-STORE.md](STAGE-STORE.md)).
- **statement coverage**: percentage of executable source statements verified across all code units (functions and module initialization) in a census ([CENSUS.md](CENSUS.md#statement-coverage)).
- **step limit** / **timeout**: per-stage wall-clock cap and its recorded timeout observation ([STAGE-STORE.md](STAGE-STORE.md#entries-and-timeouts)).

## Calculus and semantics

- **activation**: one dynamic invocation of a function body, with its local environment of slots ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#slot-or-cell)).
- **array invariant**: built-in invariant requiring objects owning `[]` to hold a spine of `unknown`, `Array.prototype`, numeric own-key soundness, and no excluded keys ([POSITIVE-TYPES.md](POSITIVE-TYPES.md), [SOURCE-MODEL.md](SOURCE-MODEL.md)).
- **binding cell** (`Role.cell`): a heap location holding a mutable local captured by closures, distinct from an **element cell** (`Role.elem`, an array/view element location) and a **discriminant cell** (union-shape selection) ([SEMANTICS.md](SEMANTICS.md#computations-and-recursive-types), [SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#slot-or-cell)).
- **built-ins**: objects and prototypes of the JavaScript global environment ([SOURCE-MODEL.md](SOURCE-MODEL.md#arrays)).
- **density** (`Dense` / readable / `Sparse`): array presence contract specifying whether all indices below length are present, readable at element type, or may contain holes ([FOOTPRINTS.md](FOOTPRINTS.md)).
- **graph code**: a function, method, constructor, or closure body represented as a calculus control-flow graph (`CallCode.graph`) ([graph code](SEMANTICS.md#graph-code)).
- **heap**: finite store (`List Val`) mapping allocated locations to values ([SEMANTICS.md](SEMANTICS.md#operational-language)).
- **hole**: an absent entry (`none`) at an index below an array spine's length ([SEMANTICS.md](SEMANTICS.md#operational-language)).
- **intrinsic** (`%Name%`): a trusted operation not spellable in user syntax by which lowering models host operations such as `await` or iteration ([SOURCE-MODEL.md](SOURCE-MODEL.md#async-and-iteration)).
- **location**: an address (`Nat`) in the heap with a fixed role and storage contract in the world ([SEMANTICS.md](SEMANTICS.md#computations-and-recursive-types)).
- **slot**: a local variable held in an activation's environment (de Bruijn index) rather than a heap binding cell ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#slot-or-cell)).
- **spine** (array spine / view spine): an array's `arr` list of optional element-cell locations under `[]`, or a typed array's fixed-length `viewSpine` referenced by `CallCode.view` ([SEMANTICS.md](SEMANTICS.md#operational-language)).
- **storage contract**: the invariant type bounding every value written to a location (`Ctr`) or mutable binding ([types at program points](DESIGN.md#types-at-program-points)).
- **tag test**: a primitive runtime predicate (`Tag`) on values (and prototype chains for `hasKey`); every narrowing guard lowers to tag tests ([operational language](SEMANTICS.md#operational-language)).
- **world** (`WorldT k`): stratified mapping from each allocated location to its immutable `Role` (kind and key/spine form) and level-indexed storage contract ([SEMANTICS.md](SEMANTICS.md#computations-and-recursive-types)).

## Types

- **argument pack** / **pack**: semantic predicate (`ArgFam`) over argument lists admitted by a rest parameter ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **arm** (union disjunct): one alternative of a union type ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **binder**: a universally quantified type parameter of a polymorphic scheme, represented by a parameter row ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **clause**: an atomic type constructor / constraint (`num`, `strLit`, record, callable, view, etc.) in a positive type formula ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **dictionary**: a record type carrying an index signature ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **discriminant cell**: the value projection at a discriminant key used by structure-directed union candidate selection ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **instance**: an instantiation of a type scheme at concrete type arguments checked against its bounds ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **label**: a named node in a recursive type graph; a type is a finite union of labels ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **meet**: semantic intersection of two positive types ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **open** (record): a record type constraining listed properties while permitting unlisted ones ([SOURCE-MODEL.md](SOURCE-MODEL.md#objects-and-prototypes)).
- **own-key bound**: an upper-bound key list or key-exclusion constraint on an object's own properties ([SOURCE-MODEL.md](SOURCE-MODEL.md#objects-and-prototypes)).
- **packed** (parameter or binder): a rest parameter or type parameter ranging over argument packs ([EXPRESSION-TYPING.md](EXPRESSION-TYPING.md)).
- **parameter row**: a type-graph row standing for an abstract type parameter, reinterpreted upon instantiation ([generic bodies](DESIGN.md#generic-bodies)).
- **positive type**: a type formula built from atomic clauses using union and intersection without negation ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **row** (type-graph node): an equation entry in a `NormalGraph` (clause row, parameter row, scheme row, or meet row) ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **scheme** / **type scheme**: a universally quantified callable contract ([generic bodies](DESIGN.md#generic-bodies)).
- **shape** (outer shape): coarse runtime value kind (null, primitive, array, plain object, function) split first during union comparison ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **subtype certificate**: a finite witness of type inclusion validated by the checker ([POSITIVE-TYPES.md](POSITIVE-TYPES.md)).
- **tag set**: a clause denoting a finite set of number or string literals ([HOST-FAMILIES.md](HOST-FAMILIES.md#tag-sets)).
- **unfolding**: one-step expansion of a generic type application into its equation body ([RECURSIVE-EQUATIONS.md](RECURSIVE-EQUATIONS.md)).
- **view** / **readonly view**: read-only permission to a field location without write permission ([SOURCE-MODEL.md](SOURCE-MODEL.md#heap-and-contracts)).

## Program typing and state

- **edge** (`true`/`false` edge): a control-flow transfer in a statement graph checked against its target's point claim ([STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md)).
- **frame condition**: heap-preservation obligation established by a step's footprint ([FOOTPRINTS.md](FOOTPRINTS.md)).
- **guard**: a conditional test refining a binding's type on outgoing edges ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#guards)).
- **linear fact** / **linear certificate**: an integer linear inequality $`c \cdot x \le d`$ or disequality over values, lengths, and paths, plus its checked derivation ([ARITHMETIC.md](ARITHMETIC.md)).
- **loop invariant**: the types and linear/heap facts established on every edge entering a loop head ([ARITHMETIC.md](ARITHMETIC.md)).
- **narrowing** / **refinement**: restricting a binding's type along an edge consistent with an observed test outcome ([STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md)).
- **path**: a root binding followed by stable member reads `x.f.g` ([HOST-FAMILIES.md](HOST-FAMILIES.md#stable-members)).
- **point claim**: the environment types and heap knowledge required at an execution point ([STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md)).
- **postcondition** (`@ensures`): index facts guaranteed on normal return ([ARITHMETIC.md](ARITHMETIC.md), [ANNOTATIONS.md](ANNOTATIONS.md)).
- **precondition** (`@requires`): index facts assumed at function entry and checked at call sites ([ARITHMETIC.md](ARITHMETIC.md), [ANNOTATIONS.md](ANNOTATIONS.md)).
- **sealed handle**: an opaque branded type whose `@representation` names its underlying record ([ARITHMETIC.md](ARITHMETIC.md), [ANNOTATIONS.md](ANNOTATIONS.md)).
- **type invariant** (`@invariant`): a clause attached to a type declaration, assumed on entry and proved on return ([ARITHMETIC.md](ARITHMETIC.md), [ANNOTATIONS.md](ANNOTATIONS.md)).
- **typed-array length**: the fixed length $`\mathrm{view}(x)`$ of a typed array ([SEMANTICS.md](SEMANTICS.md#operational-language), [ARITHMETIC.md](ARITHMETIC.md)).
- **user-defined guard**: a function returning `x is T` (`TypePromise.guards`) or `asserts x is T` (`TypePromise.asserts`) ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#user-defined-guards)).
- **witness edge** (read link): a link recording that a slot holds a property read from another slot, enabling path refinement ([STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md)).

## Effects and footprints

- **change** (`keep`, `grow`, `any`, etc.): allowed mutation level on a region (unchanged, monotone growth, or arbitrary write) ([FOOTPRINTS.md](FOOTPRINTS.md)).
- **closed footprint** / **footprint**: category-indexed (`values`, `arrays`, `views`; `spines` abbreviates both `arrays` and `views`) or regional frame bounding heap modifications across a call ([FOOTPRINTS.md](FOOTPRINTS.md)).
- **effect-qualified signature**: a callable signature carrying exit frames, postconditions, preconditions, or a type-guard promise ([effect-qualified call contracts](SEMANTICS.md#effect-qualified-call-contracts)).
- **empty footprint**: `{ values: keep, arrays: keep, views: keep }` (written `∅`), preserving all pre-existing heap locations ([FOOTPRINTS.md](FOOTPRINTS.md)).
- **heap-preserving callback**: a callback certified within a footprint required by a native such as `Array.prototype.map` ([FOOTPRINTS.md](FOOTPRINTS.md)).
- **inspection** (pure step): a read, test, computation, or allocation that modifies no existing heap location ([FOOTPRINTS.md](FOOTPRINTS.md)).
- **native footprint**: the audited footprint of a library native ([SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#native-footprints)).
- **onThrow**: annotation flag asserting that a footprint holds on exceptional exit as well as normal return ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#exceptional-footprints)).
- **stated effect** (`Modifies<P, T>`): result-type annotation declaring frame `P` for return type `T`, checked against the definition body ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#stated-effects)).

## Source reading and the fragment

- **certified import**: an imported function read at the effect-qualified signature established by its own module's check ([SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#certified-imports)).
- **computed type**: a TypeScript type-level computation (`keyof`, `T[K]`, conditional, mapped) evaluated via TypeScript's checker ([SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#computed-types)).
- **derived source form**: a source construct lowered into existing calculus forms ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#derived-source-forms)).
- **fragment** / **fragment boundary**: the admitted TypeScript subset and its refusal index ([SOURCE-FRAGMENT.md](SOURCE-FRAGMENT.md#fragment-boundary)).
- **implied bound**: a type-parameter bound or qualification implied by a signature (such as `Awaited<T>`) ([SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#implied-bounds)).
- **library specification** / **library spec**: audited library contract entries pinned to exact declaration text ([SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#the-library-specifications)).
- **model limit**: a construct refused because the calculus does not model it ([SOURCE-FRAGMENT.md](SOURCE-FRAGMENT.md#model-limits)).
- **module cell**: a module-level mutable `let` binding observable across calls ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#module-cells)).
- **prototype contract**: audited contract for a built-in prototype (`ArrayProto`, `StringProto`, etc.) ([SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#prototype-contracts)).
- **refused on principle**: refusal of a construct that can produce a wrong value or relies on an unsound TypeScript rule ([SOURCE-FRAGMENT.md](SOURCE-FRAGMENT.md#refused-on-principle)).
- **source rewrite**: a semantics-preserving edit to TScert's own code making an implicit invariant checkable ([SOURCE-REWRITES.md](SOURCE-REWRITES.md)).
- **written application**: an explicit generic type instantiation in source (`Box<number>`) ([SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#written-applications)).

## Host families and trust

- **activation** (host family): enabling a host family via its reviewed description for a pinned installation ([HOST-FAMILIES.md](HOST-FAMILIES.md#activation)).
- **assumed values** / **assumed of the host**: trust-surface categories for external inputs and global host invariants ([trust surface](DESIGN.md#trust-surface)).
- **audited** / **conjectured** / **proved** / **cited**: evidence-strength labels for claims ([FOOTPRINTS.md](FOOTPRINTS.md)).
- **C0–C7**: automated checks validating the compiler-API contract against the installed package ([COMPILER-API.md](COMPILER-API.md#binding-the-contract-to-the-implementation)).
- **caller contract**: structural plain-data-object assumption on values entering verified units from external code ([trust surface](DESIGN.md#trust-surface)).
- **compiler API**: TypeScript's `typescript/unstable/ast` and `unstable/sync` packages verified as a host family ([COMPILER-API.md](COMPILER-API.md)).
- **F1–F5**: generic host-family trust rows ([HOST-FAMILIES.md](HOST-FAMILIES.md#trust-rows)).
- **host boundary** / **trusted extern wrapper**: minimal unverified module confining an unmodeled runtime or package operation behind an audited signature ([SOURCE-REWRITES.md](SOURCE-REWRITES.md#host-boundaries)).
- **host family** / **host object** / **marker** (`[[host]]`): tagged library object family classified by its tag field and guarded by `hostKey` ([HOST-FAMILIES.md](HOST-FAMILIES.md)).
- **residual**: catch-all union arm representing tags not explicitly named by a unit ([HOST-FAMILIES.md](HOST-FAMILIES.md#residuals)).
- **stable member**: an immutable property of a host object whose narrowing survives calls ([HOST-FAMILIES.md](HOST-FAMILIES.md#stable-members)).
- **T1–T8**: compiler-API-specific trust rows ([COMPILER-API.md](COMPILER-API.md#trust)).
- **trust surface** / **trusted tool** / **trusted unit**: all assumptions outside the Lean proof, trusted pipeline components, and owner-exempt local units ([trust surface](DESIGN.md#trust-surface), [SOURCE-REWRITES.md](SOURCE-REWRITES.md#deciding-what-a-refusal-of-tscerts-code-calls-for)).
