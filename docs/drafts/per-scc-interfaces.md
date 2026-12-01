# Per-SCC Interface Architecture for TScert

## 1. The existing mechanism this extends

This design extends and unifies three mechanisms documented in [General mechanisms](../DESIGN.md#general-mechanisms):
- **Inferred call effects** ([SOURCE-ELABORATION.md](../SOURCE-ELABORATION.md#inferred-call-effects-elaboration-and-certification)): `PassProposals.proposals` proposes unwritten footprints, `onThrow`, `returnAlias`, and `resultFootprint`, which `SinglePass` certifies.
- **Certified imports** ([SOURCE-CONTRACTS.md](../SOURCE-CONTRACTS.md#certified-imports)): imported functions are read at established entries (`QualifiedEffect`) backed by store-map-checked `RowTable`s (`InterfaceRows.lean`).
- **The stage store** ([STAGE-STORE.md](../STAGE-STORE.md)): content-addressed replay and cross-process claim locking (`pipeline/stages.mts`, `pipeline/stage-store.mts`).

### Current three-layer mechanism (pseudo-code)

Verification of a file `b.ts` runs through three distinct layers with separate wire formats, schedulers, and cache keys:

```text
// === Layer 2: Per-importer module-interface DAG (pipeline/module-interfaces.mts) ===
prepareInterfaces(fragment_b, { names, force, fuel, rounds }):
  // 2a. Discovery (--module-interface-plan -> SourceClaimJson.interfacePlan)
  needs      <- requestedInterfaceNeeds(sc, fragment_b, names)     // transitive (module, fn) pairs
  components <- interfaceComponents(needs)                         // module-level SCCs (lexicographic)

  // 2b. Wave-parallel module component checks (bounded by TSCERT_INTERFACE_JOBS)
  for readyWave in topologicalWaves(components):
    invokeProcesses(readyWave.map(c =>
      verifier --module-interface { modules: c.modules, names: c.names,
                                    dependencies: upstreamKeyAndInterfaceJson, ... }
      with env TSCERT_SLICE_DRIVER=1))
    // Inside Lean (RequestCli.interfaceFile):
    //   if TSCERT_SLICE_DRIVER=1 && !force.contains("imports"):
    //     for m in c.modules: establishStepSlice(sc, est, tables, m)   // -> delegates to Layer 3
    //   else:
    //     establishModules(c.modules, ...) -> establishFold -> establishStep:
    //       fragmentPlansCore(m, closure:=true, proposed:=true, interfaceSlots:=true)
    //       fm.refuseRows(foreign, est, tables)
    //       passGroupMode8Short on each group in establishChecked(m, fm)
    //       publishEstablishedEntries: laidOut + encodeRowTableWithMap + checkModuleTable
    //   emit encodeInterfaces(c.modules, est, tables)  // cached under stage "module-interface"
  write interfaces.json

// === Layer 1: Whole-file worker (pipeline/module-interfaces.mts -> pipeline/stages.mts) ===
verifyByUnits(fragment_b, key, names, options):
  interfaces <- prepareInterfaces(fragment_b, options)
  invokeWorker(verifier --file-worker 8 fragment_b interfaces.json key fuel names
               with env TSCERT_SLICE_DRIVER=1):
    // Keyed per piece by sha256({ worker: wholeFileManifest(fragment_b, interfaces.json), part })
    // Inside Lean (RequestCli.fileWorker):
    //   p <- prepareUnitsFile(fragment_b, interfaces.json):
    //     decodeInterfaces(sc, interfaces.json)
    //     fragmentClaims + lowerEquationFront + fileFrontFrom  // whole file lowered once
    //     SliceIndex.ofFront(p.fr)                             // builds slice projection index
    //   print preparedLine(selectedUnits, moduleUnits)
    //   for each requested unit i (in requestedOrder when TSCERT_SLICE_DRIVER=1):
    //     checkWithStore(p, i, lines)                          // -> delegates to Layer 3

// === Layer 3: Retrofitted "pass" slice channel (RequestCli.lean + stages.mts) ===
resolveSlice(p, i, belowAnswers, check):
  physical  <- p.sliceInput(i, demand, belowAnswers, returnedBelow)
  candidate <- bindingSlice(p, physical, i)        // replaces :init body with BindingEnvironment if eligible
  (s, sites)<- candidate.relative(declarationSites)// normalizes self-module to "group.ts"
  write "slice-input" = s.wire                     // line 0: relative slice; lines 1..k: consumed answers
  // IPC handshake over stdout + temp files ("slice-reply") with createSliceChannel / invokeWorker:
  //   key = sha256({ operation: "check-slice"|"propose-slice", implementation, sliceDigest, proposalDigests })
  //   probe-check-slice -> on miss: slice-skip -> propose-slice -> on miss: computeSlice(s, check=false)
  //   check-slice -> may resume stored propose-slice resolution -> computeSlice(s, check=true):
  //     sliceFront(s) -> planOnSlice(s) -> GroupContext.groupOperation -> passGroupMode8
  //   readSliceResult: remap relative verdict/refusal back to physical file coordinates
```

Three structural tensions arise from this split:
1. **Redundant orchestration and keying**: `prepareInterfaces` keys `--module-interface` by each importer's exact requested `names` subset and upstream component keys (`{ modules, names, dependencies }`), then `establishStepSlice` re-projects the module back into per-group slices over the `"pass"` slice side-channel (`createSliceChannel` duplicates ~100 lines of `invokeWorker`'s slice-lookup logic in `pipeline/stages.mts`).
2. **Whole-file preparation bottleneck and coarse barriers**: `prepareUnitsFile` and `prepareModuleSliceFile` lower the entire module AST and decode full module interfaces before slicing individual groups, and `prepareInterfaces` forces a module-component barrier before `--file-worker 8` can begin checking any function of `b.ts`.
3. **Asymmetry between same-file and cross-file callees, and between stated and inferred interfaces**: same-file callees pass `StandIn` proposals inside one `PreparedFile` without `RowTable`s; cross-file callees pass `encodeInterfaces` / `RowTable` bundles through `module-interface`; and even when a cross-file callee explicitly states `Modifies<{}, number>`, `ordinaryImport` strips the stated effect unless `a.ts`'s `--module-interface` finishes first, preventing parallel checking of caller and callee.

### Concrete example walked through the existing mechanism

Consider two files with three functions and one top-level constant:

```ts
// a.ts
export const SCALE = 2;
export function g(xs: number[]): number {          // Variant 1 (inferred): unannotated return
  return xs.length * SCALE;                        // Variant 2 (stated):   Modifies<{}, number>
}
export function h(ys: number[]): void {
  ys.push(1);
}

// b.ts
import { g } from "./a.ts";
export function f(xs: number[]): number {
  if (xs.length > 0) {
    const n = g(xs);
    return xs[0] + n;                              // requires g to preserve xs's spine
  }
  return 0;
}
```

**Checking `b.ts` in the current pipeline (both Variant 1 inferred and Variant 2 stated):**
1. **Parse (`parse` + nested `module`)**: parses `b.ts`, computes the run's host-family selection $`K`$ across `{b.ts, a.ts}`, lowers `a.ts` via the nested `module` stage (all of `SCALE`, `g`, `h`), and splices `a.ts` into `b.ts`'s `fragment.json`.
2. **Layer 2a (`--module-interface-plan`)**: `requestedInterfaceNeeds` traces `f` → `(a.ts, g)` (`h` is omitted from `names`, though `a.ts`'s full module JSON including `h` is still placed in `component-0.json`). Emits one component: `modules: [a.ts], names: [{ location: "a.ts", names: ["g"] }]`.
3. **Layer 2b (`--module-interface` on `component-0.json`)**:
   - `prepareModuleSliceFile` lowers the entire `a.ts` document (`SCALE`, `g`, `h`).
   - `establishStepSlice` runs `allReachable = [":init", "g"]` (because `g` reads `SCALE` in `:init`):
     - Phase 1 (proposals): calls `resolveSlice` with `probe-check-slice` / `propose-slice` on `:init` (empty proposal) and on `g` (projected with `bindingSlice` carrying `SCALE: number`, proposing `keep/keep/keep, onThrow: true`).
     - Phase 2 (checks): calls `resolveSlice` with `check-slice` on `:init` (checks `const SCALE = 2`), then on `g` (resumes proposal, checks `g` at `keep/keep/keep`, accepted).
     - Phase 3 (publication): calls `fragmentPlansCore` a second time on `a.ts` with `known := allAnswers` and `interfaceSlots := true`, checks `fm.laidOut`, encodes `RowTable` for `g`, checks `checkModuleTable` / `moduleRowsAgree`, and emits `encodeInterfaces` containing `a.ts`'s full module JSON + `g`'s entry + `RowTable`.
   - **Variant 2 (stated `Modifies<{}, number>`)**: `b.ts` still blocks on all of steps 2–3 before `--file-worker 8` starts, because `ordinaryImport` drops `Modifies<{}>` without an established entry from `interfaces.json`.
4. **Layer 1 (`--file-worker 8` on `b.ts` + `interfaces.json`)**:
   - `prepareUnitsFile` decodes `interfaces.json`, lowers `b.ts`, builds `SliceIndex`.
   - Calls `checkWithStore` → `resolveSlice` on `f` (`check-slice`): builds `s` with `g`'s established entry + `RowTable`, verifies `importerRowsMap` (`refuseRows`), runs `passGroupMode8` on `f` (preserving `0 < xs.length` across `g(xs)` so `xs[0]` is safe), prints `{"unit":"f@...","accepted":true,"depends":["module:a.ts#g@..."]}`.
5. **Body-only edit to `g` (`return SCALE * xs.length;`)**:
   - `a.ts`'s `module` stage misses; `b.ts`'s `parse` stage misses (because `a.ts` is spliced into `b.ts`'s `fragment.json`).
   - `--module-interface-plan` misses (`fragment.json` changed).
   - `--module-interface` misses (`a.ts`'s `ModuleAst` changed); inside `establishStepSlice`, `:init`'s slice replays, `g`'s slice misses and re-checks, and `interfaces.json` is re-emitted with the new `a.ts` module JSON embedded inside `modules[0].module`.
   - Layer 1's worker key misses (because both `fragment.json` and `interfaces.json` changed). `--file-worker 8` starts, lowers `b.ts`, projects `f`'s slice `s` — and only at Layer 3 does `f`'s `check-slice` hit the `"pass"` slice cache.
6. **Edit to unrelated `h` in `a.ts`**:
   - Every stage in steps 1–4 misses (parse, `module`, `interface-plan`, `module-interface`, `--file-worker 8` preparation) before Layer 3 hits on `:init`, `g`, and `f`.

---

## 2. The proposed per-SCC interface architecture

Replace all three layers (`--file-worker 8`, `--module-interface-plan` / `--module-interface`, and `TSCERT_SLICE_DRIVER` / `SliceIndex`) with **one uniform verification unit: a strongly connected component (SCC) of declarations**, scheduled over one flat cross-file DAG. Every callee — whether in the same file or another file — is consumed strictly through its **interface**.

### 2.1 Data model

#### Unit identity (`UnitId` and `UnitScc`)

Each top-level declaration in a parsed module `M` (at canonical path `M.location`) has a stable declaration identity:
- Function declaration / overload family / promoted `const` function: `(M.location, name)`.
- Module initialization (top-level non-promoted statements): `(M.location, ":init")` (or finer independent top-level binding groups when statements are side-effect-independent; see §2.3).

Let the **dependency graph** $`G = (V, E)`$ have vertices $`V`$ = all reachable declarations across the target file(s) and their transitively imported program modules, and directed edges $`u \to v`$ whenever $`u`$'s body references declaration $`v`$ (same-file or cross-file, resolved to terminal origin as in `resolveRead`), or references a top-level non-promoted binding owned by `(M, ":init")`.

The strongly connected components of $`G`$ are the **units** (`UnitScc`). In typical TypeScript code, an SCC has size 1 (a single function, its overload group, or a module's `:init`). Mutually recursive functions form one multi-member SCC unit.

Each directed edge between distinct SCCs $`U \to W`$ is classified into one of two scheduling kinds:
- **Interface-value edge (inferred / dataflow)**: $`U`$ depends on an *inferred* property of $`W`$ (an unstated effect/`onThrow`/`returnAlias`/`resultFootprint`, or an unannotated `:init` binding type/cell contract). $`W`$ runs before $`U`$.
- **Contract-only edge (stated / parallel)**: $`U`$ reads $`W`$ only at $`W`$'s *stated* interface (either $`W`$'s written `Modifies<…>` / `@ensures` / `Fresh` / type guard with no inferred return-callable footprint needed, or $`W`$'s ordinary declared TS signature `.top`, or a `BindingKind.written` annotated top-level `const`). $`U`$ and $`W`$ have no execution-order constraint and run in any order, including in parallel. Both edges remain recorded in $`U`$'s compositional dependency set `depends`.

#### Verified interface (`MemberInterface` / `UnitInterface`)

Checking a unit $`U`$ produces a canonical `UnitInterface` (self-contained, independent of `U`'s body, file byte offsets, or sibling declarations):

```text
MemberInterface =
  | FunctionInterface {
      name            : String,
      certified       : Bool,               // true iff U accepted & laidOut & rowTable checked
      effect          : QualifiedEffect,    // (StatedEffect { closed, onThrow, fresh, regions, retAlias }, resultFootprint)
      ensures         : List IndexFact,     // stated postconditions (empty if unstated)
      guard           : Option TypePromise, // stated type guard / assertion promise
      rowTable        : RowTable,           // compact self-contained GraphRow Nat table for this function's interface type
    }
  | BindingInterface {
      name            : String,
      kind            : BindingKind,        // written | claimed | cell
      ownedCell       : Bool,               // true if module owns this mutable cell (ModuleLayout.apart)
      bindingEnv      : BindingEnvironment, // structural heads + declaration origins + Tree (reuses GroupProjection.BindingEnvironment)
    }

UnitInterface = {
  members : Map<MemberName, MemberInterface>  // sorted by MemberName; empty / ordinary fallback if refused
}
```

Every `FunctionInterface` carries the exact same fields whether consumed by a caller in the same file or in another file. When a callee fails verification (or is outside the fragment / absent), its interface is `certified = false` with `effect = QualifiedEffect.top` (ordinary declared signature).

#### Unit input (`UnitInput`) and output (`UnitOutput`)

Checking one SCC $`U`$ is a pure function `checkUnit : UnitInput → UnitOutput`:

```text
UnitInput = {
  // 1. Own lowered AST slice (relative coordinates, self-module normalized to "self.ts")
  members         : List UnitRef,             // SCC members (functions or :init)
  bodies          : List FunctionAst,         // ONLY the SCC's own function bodies (or init statements)
  declarations    : DeclarationDocumentSlice, // transitive type declarations, values, symbols, and `missing` markers
                                              // reached by `bodies` alone (reuses DeclarationIndex.slice)
  initOrder       : Option String,            // present only if :init is in `members`
  ownedCells      : List String,              // module-owned cells referenced by `bodies`

  // 2. Direct callee interfaces (same-file and cross-file treated identically, keyed by local binding name)
  callees         : List (LocalName × CalleeAssumption)
    where CalleeAssumption =
      | Ordinary                                      // declared TS signature at .top; no RowTable needed
      | Stated    { effect, ensures, guard }          // stated annotation assumed optimistically; RowTable checked at link time
      | Certified { effect, ensures, guard, rowTable }// verified interface produced by callee SCC; RowTable checked in unit

  // 3. Direct top-level binding interfaces (for non-promoted consts / module cells read by `bodies`)
  bindings        : List (LocalName × BindingInterface)

  // 4. Checking configuration
  mode            : 8,
  fuel            : Nat,
  budget          : SearchBudget,             // subtype rounds
  force           : List String,              // control flags (--force-proposals)
  familySelection : FamilySelectionDigest,    // Option A: run-wide K; Option B: minimal K_U
}

UnitOutput = {
  verdict   : UnitVerdict,     // accepted { depends, contracts } | refused { storedFailure }
  interface : UnitInterface,   // verified interfaces for all SCC members (ordinary fallback if refused)
  assumed   : List (LocalName × RowTable), // for each Stated callee, the caller's RowTable for link-time StoreMaps check
}
```

Key properties of `UnitInput`:
- **Zero bodies of callees or siblings**: `UnitInput` contains only the SCC's own bodies, never any callee's body or any unrelated sibling function in the same file.
- **Zero module-wide ASTs or upstream cache keys**: `callees` holds only the canonical interface values (`QualifiedEffect` + per-function `RowTable`), never upstream file hashes or component keys.
- **No separate `propose-slice` vs `check-slice` protocol**: checking $`U`$ once runs `PassProposals.proposals` on $`U`$'s own members (using the incoming `callees` interfaces as fixed inputs), runs `passGroupMode8` on $`U`$'s members, checks `layoutOwn` and `moduleRowsAgree`, and emits both `verdict` and `interface` in one atomic operation.

### 2.2 Stated vs inferred interfaces, scheduling, and early cutoff

#### Scheduling algorithm (one flat cross-file DAG)

Given a set of target functions/files to verify:
1. **Parse & module lowering (front end)**:
   - Parse each file via the existing observed `parse` / `module` stages.
   - Extract the cross-file declaration graph $`G = (V, E)`$ from the parsed fragments (a fast linear scan over AST free names and `declarations.values`, replacing `--module-interface-plan`).
   - Compute Tarjan SCCs of $`G`$ over the transitive reach of the requested target roots.
2. **Classify inter-SCC edges**:
   - For each edge $`U \to W`$:
     - If $`W`$ is a function SCC whose referenced member `g` has an explicit stated interface (`f.stated.isSome` or `f.guard.isSome` or `!f.ensures.isEmpty`, and `f.ret` cannot carry an unannotated returned callable, or the caller opts into `ordinary`-only mode), mark the edge **`stated` (parallel)**: $`U`$ does not wait for $`W`$.
     - If $`W`$ is `:init` and every binding $`U`$ reads from $`W`$ has `BindingKind.written` (explicitly annotated `const`, non-cell), mark the edge **`stated` (parallel)**.
     - Otherwise, mark the edge **`inferred` (wait)**: $`U`$ waits for $`W`$'s `UnitOutput.interface`.
3. **Ready-queue execution across one global worker pool**:
   - Every SCC with zero unresolved `inferred` dependencies enters the global ready queue immediately.
   - Worker slots (bounded by one global `concurrency` limit, e.g. `availableParallelism()`) pull ready SCCs, check the stage store by content key, and on a miss send `UnitInput` to a persistent Lean `--unit-worker` process.
   - When $`W`$ completes:
     - Store publishes `UnitOutput` under `key(W)`.
     - Every waiting dependent $`U`$ receives `W`'s `UnitInterface` (`Certified` if `W` accepted and laid out, or `Ordinary` if `W` refused or established only `.top`), decrements its wait counter, and enters the ready queue as soon as all its `inferred` dependencies finish.
4. **Link & closure phase (after all SCCs in a target's reach finish)**:
   - For every **`stated` (parallel)** edge $`U \to W`$:
     - Verify `W` was accepted and `W`'s published `effect` / `ensures` / `guard` matches what $`U`$ assumed.
     - Run the lightweight `StoreMaps.matchStores` link check between `W.interface.rowTable` and `U.assumed[g]` (microseconds; skipped if canonical `RowTable` bytes are identical, as under Option A).
     - **Refusal fallback**: if $`W`$ failed verification (so its stated annotation was false), $`U`$'s optimistic check is invalid; re-queue $`U`$ once with `g : Ordinary` so a caller that did not depend on $`W`$'s stated effect still verifies.
   - Compute the closed verdict: a unit $`U`$ is **closed-verified** iff $`U`$ is accepted, every compositional dependency $`W`$ in `U.depends` is closed-verified, and every `stated` link check succeeded.

#### Early cutoff on edits

Because $`U`$'s stage-store key binds only `U.bodies`, `U.declarations`, and the *values* of `U.callees` / `U.bindings`:
- **Edit to `g`'s body, same inferred interface**: `g`'s SCC re-runs, produces the exact same canonical `FunctionInterface` (same `QualifiedEffect` and `RowTable`), so `f`'s `UnitInput` bytes and key are unchanged → `f` replays from the store in <1 ms.
- **Edit to `g`'s body, stated interface**: `f`'s key never depends on `g`'s body at all → `f` replays immediately (even before `g` finishes); only `g` re-runs and the link check confirms `RowTable` agreement.
- **Edit to unrelated sibling `h` in `a.ts`**: neither `g`'s nor `f`'s `UnitInput` mentions `h` (normalized coordinates remove byte-offset shifts) → both `g` and `f` replay without running Lean.

### 2.3 Module `:init` and top-level `const` bindings

Top-level code fits the exact same unit model with no special layer:
1. **Promoted `const` functions** (`computePromotedConstFunctions`, `tools/fragment-parse.mts`): already lowered by the parser into `functions` rather than `init`. They are ordinary single-function SCC units and introduce zero `:init` dependencies.
2. **Non-promoted top-level bindings (`const` values, `let` cells, classes)**:
   - Module `M`'s top-level statements form unit `(M, ":init")` (or finer statement-level SCCs when statements have disjoint read/write sets, with whole-module `:init` as the sound default whenever initialization order matters).
   - `(M, ":init")` checks top-level statements and publishes a `BindingInterface` for each bound name using `GroupProjection.BindingEnvironment` (`lean/Verification/Source/GroupProjection.lean`), plus `ownedCell` flags computed once from the module's AST.
   - Any function `f` in `M` that reads no non-promoted top-level binding has no edge to `(M, ":init")` and verifies in parallel with `:init`.
   - Any function `f` in `M` that reads a non-promoted binding `X` receives only `X`'s `BindingInterface` in `UnitInput.bindings` (installed via `BindingEnvironment.install`), never the `:init` statements themselves — so editing an unrelated top-level statement in `:init` that does not change `X`'s inferred type achieves early cutoff for `f`.
   - **Elimination of the two-round `returned-callable round`**: `plansOnFront` (`lean/Verification/Source/Claims/FragmentFront.lean`) runs `PassProposals.proposals` a second time whenever `:init` calls a same-file function `k` that returns a closure (`inheritedReturn`). In the per-SCC DAG, `:init` has an `inferred` edge to `k`: `k` runs first and publishes `resultFootprint` in `k`'s `FunctionInterface`, then `:init` runs once with `k`'s interface and publishes `c`'s `BindingInterface`, then callers of `c` run once. If `:init` and `k` are mutually recursive, they form one SCC and are solved jointly.

### 2.4 Soundness and `mode8Accepted_sound`

The headline acceptance theorem `SourceClaimJson.PassUnit.mode8Accepted_sound` (`lean/Verification/Source/Claims/PassUnitRun.lean`) is preserved and simplified — no premise is weakened, and trust is not increased:

1. **Single-constructor `Mode8Accepted`**:
   - `Mode8Accepted` currently has three constructors: `main`, `slice`, and `freshModule`.
   - In the per-SCC architecture, every check (whether a target function or an imported callee) executes the exact same `checkUnit` entry point:
     - Build the SCC's single-unit `FilePlans` $`f_0`$ over its frozen store `F : EquationStore.Frozen`, with incoming `Certified` callees checked by `FilePlans.refuseRows` (`importerRowsMap`) and incoming `Stated` callees installed at their declared stated effect.
     - Run `preparedMode8` + `passGroupMode8` on the SCC's members $`U`$.
     - Check `layoutOwn` for every member of $`U`$ and `checkModuleTable` / `moduleRowsAgree` on $`U`$'s published `RowTable`.
   - `Mode8Accepted` reduces to one constructor (`unit`), whose conclusion is `PassUnitSafe f i` for every member of the accepted SCC (proved identically via `passGroupMode8_safe` + `run_sound_single_pass` + `runKeepsSummaries`).
   - Replayed verdicts retain the exact proof structure of `replayedSliceVerdict_sound`: SHA-256 collision resistance over the canonical `UnitInput` wire implies the replayed output came from `checkUnit` on the exact same `UnitInput`.

2. **Uniform SCC-DAG composition (`sccDag_safe`)**:
   - `PassUnitCross.crossModule_safe` (`lean/Verification/Source/Claims/PassUnitCross.lean`) is parameterized over an abstract node type `{M : Type}` and a topological order `order : List M` satisfying `ReadsEarlier order est reads`, composing `EntryRealized` values across distinct `EquationStore.Frozen` stores via `linkModules`, `entry_met`, and `signatureAgrees_of_rows` (`lean/Verification/Source/Claims/PassUnitSignatures.lean`).
   - Instantiating `M := UnitScc` unifies `PassUnitFile.passFile_safe` (intra-file) and `PassUnitCross.crossModule_safe` (cross-file) into one theorem `sccDag_safe`:
     - Within a single SCC $`U`$, mutually recursive members share one frozen store `f.F` and are composed by `ModuleLayout` / `approx_meets` (`lean/Verification/Source/Claims/PassUnitFile.lean`).
     - Across distinct SCCs $`W \to U`$ (whether same-file or cross-file), `W`'s `EntryRealized` discharges `U`'s `OutsideContracts` slot via `entry_met` and `signatureAgrees_of_rows`:
       - For **`Certified` (inferred)** edges: `importerRowsMap` checked inside `U` establishes `SignatureAgrees` directly.
       - For **`Stated` (parallel)** edges: `W` checked independently establishes `EntryRealized W`, `U` checked independently establishes `PassUnitSafe U` assuming `W`'s stated contract, and the link-time `StoreMaps.matchStores` check between `W.interface.rowTable` and `U.assumed[g]` establishes `SignatureAgrees` — yielding the exact same `EstablishedSlots` premise for `sccDag_safe`.
     - Because `W` and `U` form a DAG (or a single SCC if mutually recursive), `ReadsEarlier` holds over any topological order of the compositional dependency DAG even when `Stated` edges were executed in reverse or parallel order.

3. **Host-family residual / Option B compatibility**:
   - Under **Option A** ([HOST-FAMILIES.md](../HOST-FAMILIES.md)): one run-wide (or census directory-wide) selection $`K`$ ensures `W.interface.rowTable` and `U`'s reading of `W`'s signature have identical residual arms, so `StoreMaps.matchStores` succeeds directly.
   - Under **Option B** ([WORK.md](../../WORK.md)): each module or SCC lowers under its own minimal tag selection $`K_U`$. Because every cross-SCC boundary passes through `RowTable` + `StoreMaps`, Option B plugs directly into the single `StoreMaps` check (extending `StoreMaps` with a proved residual-arm bridge under internalized F1′ in `WorldAdm`) without changing unit keys, scheduling, or `UnitInput`/`UnitOutput`.

### 2.5 Stage store keying and cross-process parallelism

1. **One verification stage (`"unit"`)**:
   - Replaces `"interface-plan"`, `"module-interface"`, worker-part `"pass"`, and the `"pass"` slice side-channel.
   - Key: `SHA-256(canonical({ stage: "unit", implementation, inputDigest }))`, where `implementation` covers the verifier executable, its dynamic libraries, the stage runner, keyed `pipeline/*.mts`, and the Node runtime ([STAGE-STORE.md](../STAGE-STORE.md#keys)), and `inputDigest = sha256(UnitInput.wire)`.
   - Both the unit's verdict and its `UnitInterface` are stored in one finished entry; timeout observations are stored per unit key at `(limitMs, resourcePolicy)`.
2. **Persistent `--unit-worker` pool without oversubscription**:
   - Instead of nesting `run-cases`/`census` workers × `TSCERT_INTERFACE_JOBS` × `--module-interface` × `--file-worker`, the pipeline runs one bounded worker pool of $`J`$ persistent Lean `--unit-worker` processes (default $`J = \mathrm{availableParallelism}()`$).
   - Each `--unit-worker` reads one `UnitInput` JSON line from stdin, runs `checkUnit`, and flushes one `UnitOutput` JSON line to stdout, staying alive across units to amortize Lean startup (~15–30 ms).
   - **Per-unit timeout and memory isolation**: the driver times each unit request individually (`limitMs`). If a unit times out or hits the 8 GiB memory limit, only that one `--unit-worker` is killed and respawned; the timed-out unit records a timeout observation while all other units continue unaffected.
   - **Cross-process deduplication**: before dispatching a miss to a `--unit-worker`, the scheduler acquires `Store.claim("unit", key)` (`pipeline/stage-store.mts`), so concurrent CLI runs or multi-file pools never check the same SCC twice.

### 2.6 Concrete example walked through the proposed mechanism

Using the exact same `a.ts` (`SCALE`, `g`, `h`) and `b.ts` (`f` calling `g`):

**Graph construction (after `parse` + `module`):**
- Reachable SCCs from `b.ts#f`:
  - $`U_{\mathrm{init}} = (\text{a.ts}, \text{:init})`$ (binds `SCALE = 2`),
  - $`U_g = (\text{a.ts}, g)`$ (reads `SCALE`),
  - $`U_f = (\text{b.ts}, f)`$ (calls `g`).
- `a.ts#h` is unreachable and never enters the graph, never lowers in Lean, and never appears in any input.

**Case A — Variant 1 (`g` unannotated / inferred):**
1. Edges: $`U_f \xrightarrow{\mathrm{inferred}} U_g \xrightarrow{\mathrm{inferred}} U_{\mathrm{init}}`$.
2. Step 1: Ready queue = $`[U_{\mathrm{init}}]`$. Worker checks `const SCALE = 2`, emits `verdict: accepted`, `interface: { SCALE: BindingInterface(claimed, number) }`. Cached under `key(U_init)`.
3. Step 2: $`U_g`$ becomes ready with `bindings: [SCALE: number]`. Worker lowers only `g` (no `h`, no `:init` body), proposes and checks `g` at `keep/keep/keep, onThrow: true`, checks `layoutOwn` + `moduleRowsAgree`, emits `verdict: accepted` + `FunctionInterface(g, certified: true, effect: keep/keep/keep + onThrow, rowTable_g)`. Cached under `key(U_g)`.
4. Step 3: $`U_f`$ becomes ready with `callees: [g: Certified(effect_g, rowTable_g)]`. Worker lowers only `f`, checks `importerRowsMap` on `rowTable_g`, runs `passGroupMode8` on `f` (`0 < xs.length` survives `g(xs)` so `xs[0]` is safe), emits `verdict: accepted, depends: [(a.ts, g)]`. Cached under `key(U_f)`.

**Case B — Variant 2 (`g` annotated `Modifies<{}, number>`):**
1. Edges: $`U_f \xrightarrow{\mathrm{stated}} U_g \xrightarrow{\mathrm{inferred}} U_{\mathrm{init}}`$. (If `SCALE` is also written `export const SCALE: number = 2`, then $`U_g \xrightarrow{\mathrm{stated}} U_{\mathrm{init}}`$ too.)
2. Step 1 (parallel): Ready queue = $`[U_{\mathrm{init}}, U_f]`$ (or $`[U_{\mathrm{init}}, U_g, U_f]`$ if `SCALE: number`).
   - Core 1 checks $`U_f`$ immediately with `callees: [g: Stated(Modifies<{}>)]` → accepted, emits `assumed[g] = rowTable_f_g`.
   - Core 2 checks $`U_{\mathrm{init}}`$ → $`U_g`$ (or both in parallel) → accepted, emits `FunctionInterface(g, certified: true, effect: Modifies<{}>, rowTable_g)`.
3. Step 2 (link): `StoreMaps.matchStores(rowTable_g, rowTable_f_g)` succeeds (microseconds). Both $`U_g`$ and $`U_f`$ are accepted → closed verdict `verified` for `f`.

**Case C — Edits (early cutoff):**
- **Edit `a.ts#h`**: `a.ts`'s `module` parse updates, but `U_init`, `U_g`, and `U_f` have byte-identical `UnitInput`s → 0 Lean executions; 3/3 store hits.
- **Edit `g`'s body to `return SCALE * xs.length;`**:
  - Under Variant 1 (inferred): `U_init` hits cache; `U_g` misses, re-runs, and produces the exact same `FunctionInterface(g)` → `U_f`'s `UnitInput` key is unchanged → `U_f` hits cache (early cutoff).
  - Under Variant 2 (stated): `U_init` and `U_f` hit cache immediately; only `U_g` re-runs and link-checks against `U_f`'s cached `assumed[g]`.

---

## 3. What this duplicates and what it deletes

This architecture replaces three overlapping layers with one uniform mechanism and deletes the slice and module-interface duplication:

| Component | Current location | Disposition | Role in per-SCC architecture |
| --- | --- | --- | --- |
| Front-end parsing & per-file `module` stages | `tools/fragment-parse.mts`, `pipeline/parse-stage.mts` | **Reused** (minor tweak) | Parses each file independently with observed-stage caching; promoted `const` functions stay as-is. Optionally emit module references instead of inlining transitive `modules[]` so editing `h` in `a.ts` does not invalidate `b.ts`'s parse entry. |
| Declaration graph & host-family selection | `tools/declaration-graph.mts`, [HOST-FAMILIES.md](../HOST-FAMILIES.md) | **Reused** | Option A shared $`K`$ works unchanged; Option B per-module $`K_M`$ slots directly into the `StoreMaps` check. |
| Self-relative AST slicing & `BindingEnvironment` | `lean/Verification/Source/GroupProjection.lean` | **Refactored & reused** | `DeclarationIndex.slice`, `Slice.relative` (`normalizeSelfModule`, `nameExecutableSites`, `localRenames`), `BindingEnvironment` (`bindingEnvironment` / `install`), and `StoredFailure` become the core unit wire format. |
| Equation lowering & `SinglePass` | `lean/Verification/Source/Claims/FragmentFront.lean`, `SinglePass`, `PassProposals.lean` | **Reused** (simplified) | Runs on one SCC's `UnitInput` instead of a whole file. `PassProposals.proposals` solves only the SCC's own members (removing recursive cross-SCC proposal loops and the two-round `inheritedReturn` pass). |
| `RowTable` & `StoreMaps` checks | `lean/Verification/Source/Claims/InterfaceRows.lean`, `PassUnitSignatures.lean` | **Reused** | Used uniformly for every cross-SCC `FunctionInterface` (same-file and cross-file) and link-time `Stated` checks. |
| `PassUnitRun` / `PassUnitCross` / `PassUnitFile` | `lean/Verification/Source/Claims/PassUnitRun.lean`, `PassUnitCross.lean`, `PassUnitFile.lean` | **Simplified** | `Mode8Accepted` shrinks from 3 constructors (`main`/`slice`/`freshModule`) to 1 (`unit`); `PassUnitCross.crossModule_safe` instantiated at `M := UnitScc` subsumes both intra-file and cross-file linking. |
| Per-importer interface planner & bundles | `lean/Verification/Source/Claims/ModuleInterfaces.lean`, `requestedInterfaceNeeds`, `interfaceComponents`, `establishModules`, `establishStep`, `pipeline/module-interfaces.mts` | **Deleted** | Replaced by flat cross-file SCC discovery + `UnitScheduler`. No `--module-interface-plan`, no `--module-interface`, no `interfaces.json` bundle per importer. |
| Retrofitted `"pass"` slice side-channel | `SliceIndex`, `establishStepSlice`, `checkWithStore`, `resolveSlice`, `TSCERT_SLICE_DRIVER`, `createSliceChannel`, `invokeWorker`'s slice branch | **Deleted** | Replaced by direct content-addressed `"unit"` stage entries and the persistent `--unit-worker` pool. |
| Whole-file worker protocol | `RequestCli.fileWorker`, `prepareUnitsFile`, `invokeWorker` (`pipeline/stages.mts`) | **Replaced** | Replaced by `RequestCli.unitWorker` (`--unit-worker 8`) and the flat `UnitScheduler` driving `invokeUnit` against the stage store. |

**What remains distinct**:
- **Parsing (`parse` / `module`) vs Verification (`unit`)**: TypeScript parsing and declaration resolution remain file-granular observed stages (TypeScript's typechecker operates per-program/file), while verification is SCC-granular and pure.
- **Intra-SCC vs Inter-SCC composition**: Mutually recursive functions inside one SCC share one frozen `EquationStore.Frozen` and are solved together by `PassProposals.proposeGroup` + `ModuleLayout`; distinct SCCs communicate via `UnitInterface` (`RowTable` / `BindingEnvironment`).

---

## 4. Open design questions and risks

1. **Lean per-unit lowering cost vs shared `DefinitionCache`**:
   - *Risk*: `prepareUnitsFile` lowers ambient declarations (`Array`, `Map`, compiler API host types) once per file; lowering them from scratch per SCC inside `--unit-worker` could add CPU overhead on files with many small functions.
   - *Mitigation*: A persistent `--unit-worker` can memoize `EquationLowering.DefinitionCache` keyed by the SHA-256 of each `TypeDefinition` row (pure, content-addressed, strictly identical to fresh lowering, bounded in memory). Measure CPU delta on `tools/` before retiring whole-file caching.
2. **Host-family residual coupling (Option A vs Option B)**:
   - *Risk*: Under Option A (`scanFamilySelection`), editing a host-family tag in `c.ts` changes the directory-wide selection $`K`$, re-keying family-reading SCCs in `a.ts` and `b.ts`.
   - *Mitigation*: Per-SCC interfaces make Option B ([WORK.md](../../WORK.md)) directly integrable: each SCC lowers under its own minimal tag selection $`K_U`$, and `StoreMaps.matchStores` bridges differing residuals via an internalized F1′ rule in `WorldAdm`.
3. **`moduleOwned` cells and `:init` ordering**:
   - *Risk*: `SourceElaboration.ownedModuleCells` scans every unit in a file to decide whether a top-level `let` cell escapes (so `ModuleLayout.apart` can assume module cells are separate). If an unrelated function `h` mutates or escapes a module cell `c`, `g` must not treat `c` as owned.
   - *Mitigation*: Compute `ownedCells` at the module level (fast syntactic scan over the module's lowered AST, as `Front.moduleOwned` does) and include only the boolean `ownedCell` bit for each binding in `BindingInterface` (not `h`'s body). Only a change that flips `ownedCell` for a binding `g` reads re-keys `g`.
4. **Cross-file mutual recursion**:
   - *Question*: Should cross-file mutually recursive functions (`a.ts#f1` ↔ `b.ts#f2`) form a single cross-file `UnitScc`, or break the cycle deterministically (lexicographic origin) with the back-edge degraded to `Ordinary` (matching `interfaceComponents` semantics)?
   - *Trade-off*: A single cross-file SCC is strictly more general (supports mutually recursive inferred footprints across files), requires `UnitInput` to carry per-member module origins, and unifies intra-file and cross-file recursion. An acyclic cut is slightly simpler in Stage 1 and preserves exact current behavior on cyclic modules while still allowing cross-file SCCs later.
5. **Front-end parse invalidation when `a.ts#h` is edited**:
   - *Risk*: `parse` splices all transitive `modules[]` into `b.ts`'s `fragment.json`, so editing `a.ts#h` misses `b.ts`'s `parse` stage even though `b.ts` only imports `g`.
   - *Mitigation*: Keep `module` stages independent and have `parse` emit module references (location + content hash) instead of inlining transitive module JSON blobs; the SCC scheduler fetches each module's parsed AST from its own `module` stage entry.
6. **Controls and `--force-proposals` / diagnostic source positions**:
   - *Risk*: Controls in `tests/single-pass-controls.mts` forge `interfaces.json`, pass `--force-proposals`, and inspect exact diagnostic byte offsets.
   - *Mitigation*: `UnitInput` retains `force`, and `Sites` (`lean/Verification/Source/GroupProjection.lean`) maps relative `StoredFailure` offsets back to exact physical file offsets (`StoredMessage.print`, `readCertifiedSliceResult`). Forged-interface controls migrate directly to forged `UnitInterface` / `RowTable` inputs tested against `checkUnit` and link-time `StoreMaps`.

---

## 5. Measured size and migration sketch

### Measured size of affected files

Measured directly from the current checkout (`wc -l`):

| File | Current lines | Action | Est. net change |
| --- | ---: | --- | --- |
| `pipeline/module-interfaces.mts` | 270 | Replace with `pipeline/unit-scheduler.mts` | ~+100 (replaces 270 with ~370) |
| `pipeline/stages.mts` | 1,648 | Delete `createSliceChannel` + `invokeWorker` slice branch (~360 lines); add `--unit-worker` pool adapter (~180 lines) | ~-180 |
| `pipeline/stage-execution.mts` | 1,151 | Replace `"interface-plan"` / `"module-interface"` / worker `"pass"` bindings with `"unit"` stage | ~-60 |
| `pipeline/verify-source.mts` | 1,627 | Wire `verifyByUnits` / CLI / `--serve` to `UnitScheduler` | ~-50 |
| `pipeline/parse-stage.mts` | 178 | Optional: reference module entries rather than inlining transitive module JSON | ~+20 |
| `lean/Main.lean` | 72 | Add `--unit-worker 8` and `--check-unit 8`; retire `--module-interface*` and `--file-worker` in final stage | ~-10 |
| `lean/Verification/Source/RequestCli.lean` | 1,830 | Replace `SliceIndex`, `fileWorker`, `establishStepSlice`, `checkWithStore`, `interfaceFile` (~900 lines) with `checkUnit` + `unitWorker` (~300 lines) | ~-600 |
| `lean/Verification/Source/GroupProjection.lean` | 928 | Promote `Slice` / `BindingEnvironment` / `DeclarationIndex.slice` to `UnitInput` / `UnitInterface` | ~-150 |
| `lean/Verification/Source/Claims/ModuleInterfaces.lean` | 100 | Delete (replaced by `UnitInterface` wire codec) | -100 |
| `lean/Verification/Source/Claims/FragmentFront.lean` | 1,543 | Remove `requestedInterfaceNeeds`, `interfaceComponents`, `establishStep`, `establishFold`, `establishModules`, `pruneLiveGroups`, `returned-callable round` (~450 lines) | ~-450 |
| `lean/Verification/Source/Claims/InterfaceRows.lean` | 228 | Reuse `RowTable` / `encodeRowTableWithMap` / `importerRowsMap`; add link-time `rowTablesAgree` helper | ~+30 |
| `lean/Verification/Source/Claims/PassProposals.lean` | 941 | Keep `proposeOne` / `proposeGroup`; drop multi-SCC whole-file `calleesFirst` recursion | ~-40 |
| `lean/Verification/Source/Claims/PassUnitRun.lean` | 254 | Collapse `Mode8Accepted` to single `unit` constructor; generalize `replayedSliceVerdict_sound` to `replayedUnit_sound` | ~-70 |
| `lean/Verification/Source/Claims/PassUnitCross.lean` | 222 | Instantiate `crossModule_safe` at `M := UnitScc` (`sccDag_safe`) | ~-30 |
| `lean/Verification/Source/Claims/PassUnitInterfaces.lean` | 454 | Replace `EstablishedStep` / `EstablishProvenance` with `UnitEstablished` | ~-100 |
| `lean/Verification/Source/Claims/PassUnitFile.lean` | 217 | Keep `ModuleLayout` / `passPlans_safe` for intra-SCC composition | ~0 |
| `lean/Verification/Source/Claims/PassUnitSignatures.lean` | 272 | Reused unchanged (`signatureAgrees_of_rows`) | 0 |
| `lean/Verification/Source/Claims/Json.lean` | 1,943 | Unchanged (`FilePlans`, `passGroup`) | 0 |
| **Total inspected** | **13,878** | **Net reduction across Lean + TS** | **~-1,690 lines** |

### Staged migration path

Each stage lands as an independent PR keeping `make test` green and `mode8Accepted_sound` intact:

1. **Stage 1 — Define `UnitInput` / `UnitInterface` and `--check-unit 8` / `--unit-worker 8` in Lean (additive)**:
   - Build `UnitInput`, `UnitInterface`, `UnitOutput`, `checkUnit`, and `unitWorker` on top of existing `GroupProjection.Slice`, `BindingEnvironment`, `RowTable`, and `GroupContext.groupOperation`.
   - Add the `unit` constructor to `Mode8Accepted` and prove `unitVerdict_sound` + `replayedUnit_sound` + `sccDag_safe` (instantiating `PassUnitCross.crossModule_safe` at `M := UnitScc`).
   - Verify with unit-level controls that `checkUnit` matches `--file-worker 8` and `--module-interface` on single-file, multi-file, mutually recursive, `:init`, and stated-effect fixtures.

2. **Stage 2 — Implement `pipeline/unit-scheduler.mts` and `"unit"` stage-store keying (behind a flag)**:
   - Implement cross-file SCC discovery (Tarjan SCC over parsed fragments), `inferred` vs `stated` edge classification, global ready queue, persistent `--unit-worker 8` pool, `Store.claim` deduplication, per-unit timeout isolation, and link-time `StoreMaps.matchStores` checking for parallel `stated` edges.
   - Run shadow comparison across `make test` and a `tools/` census sample verifying identical verdicts (and measuring wall-time speedup + early-cutoff hit rate).

3. **Stage 3 — Switch `verify-source.mts` and `run-cases.mts` to `UnitScheduler` as default**:
   - Route `verifyByUnits` through `UnitScheduler` and update `tests/single-pass-controls.mts` (forged interface controls test forged `UnitInterface` / `RowTable` directly against `checkUnit` and link-time `StoreMaps`).
   - Confirm `make test` and `make test-pretext` pass cleanly.

4. **Stage 4 — Retire the old three layers**:
   - Delete `--module-interface-plan`, `--module-interface`, `--file-worker`, `ModuleInterfaces.lean`, `establishModules` / `establishStep` / `establishStepSlice`, `SliceIndex`, `TSCERT_SLICE_DRIVER`, `createSliceChannel`, `invokeWorker`'s slice branch, and `pipeline/module-interfaces.mts`.
   - Collapse `Mode8Accepted` to its single `unit` constructor, remove the two-round `inheritedReturn` workaround in `plansOnFront`, and update [STAGE-STORE.md](../STAGE-STORE.md), [SOURCE-CONTRACTS.md](../SOURCE-CONTRACTS.md), and [REQUEST-PROTOCOL.md](../REQUEST-PROTOCOL.md).

5. **Stage 5 — Follow-ups enabled by the clean boundary**:
   - Decouple `parse` from inlining transitive `modules[]` so edits to unrelated siblings never miss `parse`.
   - Add content-addressed `DefinitionCache` memoization inside persistent `--unit-worker` processes if profiling shows ambient lowering overhead.
   - Land Option B ([WORK.md](../../WORK.md), per-module minimal $`K_M`$ with a proved `StoreMaps` residual bridge) at the single `RowTable` boundary.
