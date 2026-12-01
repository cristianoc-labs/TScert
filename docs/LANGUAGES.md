# Representations and wire languages

This catalogue maps every intermediate representation and JSON wire language in
TScert to its schema owners in Lean and TypeScript, grouped by trust tier.
Pipeline stage order is specified in [DESIGN.md](DESIGN.md#stages); exact wire
fields live in [REQUEST-PROTOCOL.md](REQUEST-PROTOCOL.md) and
[FRAGMENT-FORMAT.md](FRAGMENT-FORMAT.md).

## Trust tiers and languages

### TCB semantic languages

These Lean representations define the formal calculus and program machine over
which `mode8Accepted_sound` is stated ([SEMANTICS.md](SEMANTICS.md#lean-files)).

| Language | Lean definition | TypeScript mirror | Producer |
| --- | --- | --- | --- |
| **Calculus** — terms, tags, call descriptors, small-step semantics | [Calculus.lean](../lean/Verification/Semantics/Calculus/Calculus.lean) | [calculus.mts](../tools/calculus.mts) | Lean lowering |
| **ControlFlow** — program graphs, continuations, handlers, graph machine | [ControlFlow.lean](../lean/Verification/Programs/ControlFlow.lean) | [control-flow.mts](../tools/control-flow.mts) | Lean lowering |

### Trusted source-boundary wire

These JSON documents cross from the trusted TypeScript front end into Lean.

| Language | Lean decoder / definition | TypeScript schema & readers | Producer |
| --- | --- | --- | --- |
| **Fragment** — supported TypeScript AST (with `declarations` emptied after equation lowering) | [Fragment.lean](../lean/Verification/Source/Fragment.lean) | [fragment.mts](../tools/fragment.mts), [fragment-parse.mts](../tools/fragment-parse.mts) | Front-end parser |
| **Declaration graph** — local and imported source type equations and bindings | [Equations/Lowering.lean](../lean/Verification/Source/Equations/Lowering.lean) | [declaration-types.mts](../tools/declaration-types.mts), [type-term.mts](../tools/type-term.mts), [declaration-graph.mts](../tools/declaration-graph.mts) | Parser with TypeScript checker |
| **Resolution metadata** — owned names of qualified type parameters (`resolution` on `typeParams`) | [ResolutionWire.lean](../lean/Verification/Source/ResolutionWire.lean) | [declaration-types.mts](../tools/declaration-types.mts) (`ResolutionSlots`) | Front-end parser |

### Internal and worker representations

These languages represent lowered plans, positive type graphs, worker slices,
and cross-module interfaces inside or between verifier invocations.

| Language | Lean definition / codec | Other readers | Producer |
| --- | --- | --- | --- |
| **Source execution plans** — type-independent statement graphs and expression/binding schedules | [FlowJson.lean](../lean/Verification/Source/FlowJson.lean), [FlowGraph.lean](../lean/Verification/Source/FlowGraph.lean), [ExpressionPlan.lean](../lean/Verification/Source/ExpressionPlan.lean), [BindingPlan.lean](../lean/Verification/Source/BindingPlan.lean), [ExecutionRoots.lean](../lean/Verification/Source/ExecutionRoots.lean) | [source-flow.mts](../tools/source-flow.mts), [lowering-dump.mts](../dev/lowering-dump.mts) (`make lowering`) | Lean lowering (`--lower-control-flow`) |
| **TypeGraph** — normalized positive types as labelled rows | [PositiveNormalization.lean](../lean/Verification/Types/PositiveNormalization.lean) (`Clause`), [PositiveGraphs.lean](../lean/Verification/Types/PositiveGraphs.lean) (`NormalGraph`) | [type-graph.mts](../tools/type-graph.mts) | Equation lowering |
| **Request** — a unit's lowered program and obligations in memory | [RequestJson.lean](../lean/Verification/Source/RequestJson.lean) | — | Lean elaboration |
| **Slice** — group-local worker payload hashed and replayed by the stage store | [GroupProjection.lean](../lean/Verification/Source/GroupProjection.lean), [RequestCli.lean](../lean/Verification/Source/RequestCli.lean) | [stages.mts](../pipeline/stages.mts) | `--file-worker 8` |
| **Module interface** — established functions, footprints, and interface rows exported by a checked module | [ModuleInterfaces.lean](../lean/Verification/Source/Claims/ModuleInterfaces.lean) | [module-interfaces.mts](../pipeline/module-interfaces.mts) ([STAGE-STORE.md](STAGE-STORE.md#single-pass-module-interfaces)) | `--module-interface`, `--verify-interface-stage 8` |

### Diagnostic-only languages

Diagnostic representations explain refusals and play no role in acceptance.

| Language | Lean definition / codec | TypeScript schema & printer | Producer |
| --- | --- | --- | --- |
| **Claim expressions** — structural type expressions for diagnostics and internal conversion | [Claim.lean](../lean/Verification/Types/Claim.lean) | [claim.mts](../tools/claim.mts), [claim-text.mts](../tools/claim-text.mts) | Type conversion & diagnostics |
| **Diagnostic** — structured refusal records and source locations | [RequestJson.lean](../lean/Verification/Source/RequestJson.lean) | [diagnostic.mts](../tools/diagnostic.mts), [diagnostic-view.mts](../tools/diagnostic-view.mts) | Verifier |

## Ownership conventions and exceptions

Matching Lean and TypeScript schema files use `PascalCase.lean` and
`kebab-case.mts`; consumers name their role (`fragment-parse`,
`diagnostic-view`). `tests/json-field-names.mts` checks field-name agreement
across both sides.

Documented exceptions to 1:1 file correspondence:

- **Source execution plans** combine three Lean modules (`FlowGraph`,
  `ExpressionPlan`, `BindingPlan`) into one wire document serialized by
  `FlowJson.lean` and validated by `source-flow.mts`.
- **TypeGraph** splits `Clause` (`PositiveNormalization.lean`, colocated with
  `meet_sound`) and `NormalGraph` (`PositiveGraphs.lean`), while TypeScript
  uses one decoder (`type-graph.mts`).
- **Call-signature effects** share one JSON representation read and re-encoded
  strictly by [EffectJson.lean](../lean/Verification/Source/EffectJson.lean),
  declared as `CallEffect` in `declaration-types.mts`, and decoded by
  `type-graph.mts`.
- **Request**, **Slice**, and **Module interface** are interpreted in Lean for
  acceptance; TypeScript inspects selected fields for orchestration and
  diagnostics.
- **Spans** (`tools/span.mts`) mirror the span helpers of
  [Types/Decode.lean](../lean/Verification/Types/Decode.lean).

## Adding a language

Identify the language's trust tier and schema owners, add it to the table
above, and state its producers and consumers. Give every variant an exhaustive
decoding path, register field-name checks in `tests/json-field-names.mts`, and
document exact wire fields in the owning protocol document.
