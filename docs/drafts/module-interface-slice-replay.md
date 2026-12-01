# Module-interface slice replay

## The existing mechanism this extends

This extends [function-granular replay](function-replay.md) and
[worker stages](../STAGE-STORE.md#worker-stages), owned by
[STAGE-STORE.md](../STAGE-STORE.md).

In the current pipeline, a file's own check (`verifyByUnits`,
`pipeline/module-interfaces.mts`) runs `--file-worker 8` with
`TSCERT_SLICE_DRIVER=1`, while its imported modules' checks
(`prepareInterfaces`, `pipeline/module-interfaces.mts`) run
`--module-interface` as a separate monolithic process stage (`invokeProcess`,
`pipeline/stages.mts`) with no slice projection and no slice-store lookup.

### Concrete program

Consider a library module `type-term.mts` with 71 functions (among them
`promiseOf`, which calls `scope.fail` and transitively reaches ~60 helpers)
and two importers: `fragment-guards.mts` importing `{ promiseOf }` and
`array-prototype.mts` importing `{ typeTerm, settleTerm }`.

### Existing mechanism (from the code)

```text
-- Own file (`verifyByUnits` -> `invokeWorker` -> `RequestCli.fileWorker`):
prepareUnitsFile(ast, interfaces, ...)
for each selected unit i in callee-first order (`checkWithStore`):
  for each unresolved dependency g of i (and i itself):
    slice := GroupProjection.Slice.relative(physicalSlice(g))
      // erases ast.file -> "group.ts", ast.sourceSha256 -> "00..00"
    key := sha256({ operation, implementation, slice, proposals })
    if slice store ("pass") holds check-slice / propose-slice at key:
      replay stored answers and relative verdict
    else:
      run `sliceResult` on group-local `slice` alone, under per-slice clock
      publish result into the "pass" slice store

-- Imported modules (`prepareInterfaces` -> `invokeProcess` -> `RequestCli.interfaceFile`):
plan := verifier --module-interface-plan fragment.json selection.json
for each ready SCC component c in DAG order:
  request := { modules: c.modules, names: c.names, dependencies, force, fuel, mode }
  run verifier --module-interface request.json (keyed by whole request, one clock):
    for each module m in c (`establishModulesFast` -> `establishStepFast`):
      fm := fragmentPlansCore(m.document, names := some m.names,
              closure := true, proposed := true, interfaceSlots := true, known := [])
        // runs whole-module PassProposals.proposals over every transitive callee
        // of m.names with no slice projection and no slice-store lookup
      prune rootLeaders whose publishedEffect == .top && !fr.statesMore
      for each surviving group best (smallest first):
        run passGroupMode8ShortOrdered(fm, best) // no slice store
      encodeRowTableWithMap + checkModuleTable/moduleRowsAgree + laidOut
    encodeInterfaces(modules, est, tables)
```

Running the concrete program through the existing mechanism (measured in Wave 8
census `4c7ac7a5` over `tools/`):

1. Checking `type-term.mts` directly runs `--file-worker 8` with
   `TSCERT_SLICE_DRIVER=1` (`332.9 s` CPU across 56 units), populating the
   `"pass"` slice store for every group.
2. Checking `fragment-guards.mts` (`pass`: `2.7 s` across 3 units) calls
   `--module-interface` on `type-term.mts` with `names: ["promiseOf"]`.
   `establishStepFast` ignores the `"pass"` slice store, runs whole-module
   `PassProposals.proposals` across every transitive callee of `promiseOf`
   (`190.7 s` CPU), and then discovers that `promiseOf`'s effect is `.top` and
   publishes nothing.
3. Checking `array-prototype.mts` calls `--module-interface` on `type-term.mts`
   with a different `names` subset (`["settleTerm", "typeTerm", ...]`). Because
   `names` is part of the `module-interface` request key, it misses the
   component cache completely and re-runs `type-term.mts` cold (`191.7 s` CPU).
4. Across all 53 files of `tools/`, `212` `module-interface` invocations
   produce `159` unique keys (`128` used once, `80.5%`), spending `5,957.1 s`
   CPU (`51%` of total census CPU, max `1,124.1 s` on `declaration-graph.mts`
   from `fragment-parse.mts`) versus `4,772.2 s` for `pass`.

### Empirical cross-mode slice comparison

Comparing direct `parseFragment` on `tools/type-term.mts` against the
`./type-term.mts` entry emitted by `lowerModule` inside `fragment-guards.mts`:

- All `71 / 71` function declarations, `declarations.roots`,
  `declarations.definitions`, `declarations.values`, `declarations.symbols`,
  and `declarations.applications` are byte-for-byte identical once the
  self-module path (`"/.../tools/type-term.mts"` vs `"./type-term.mts"`) is
  normalized.
- Two remaining differences exist between direct and imported lowering:
  1. `GroupProjection.Slice.relative` (`lean/Verification/Source/GroupProjection.lean:834`)
     normalizes `ast.file` to `"group.ts"` but leaves self-module strings inside
     declaration references (`{"module": ..., "name": ...}`) unnormalized.
  2. `moduleConstFunctionsOf` (`tools/fragment-parse.mts:1833-1834`) promotes
     top-level `const f = (...) => ...` bindings from `init` into `functions`
     only when `location !== null` (`13` bindings in `type-term.mts`). Across
     all importers (`location !== null`), `init` and `functions` already agree.

### Proposed change

Drive `--module-interface` through the same slice protocol (`TSCERT_SLICE_DRIVER=1`)
and the same `"pass"` slice store (`propose-slice` / `check-slice`) as
`--file-worker 8`, in two steps:

1. **Self-module normalization in `GroupProjection.Slice.relative`.**
   Rewrite declaration references whose `"module"` equals the file's own
   location (`ast.file` or `m.location`) to `"group.ts"` during relative slice
   projection (and restore them through `Sites` when rendering diagnostics).
   Every group's `Slice.wire` is then invariant across absolute paths, relative
   import specifiers (`./foo.mts` vs `../tools/foo.mts`), and direct vs.
   imported runs.

2. **Slice-driven `establishStepSlice` inside `RequestCli.interfaceFile`.**
   When `TSCERT_SLICE_DRIVER=1` is set on a `--module-interface` invocation,
   `RequestCli.interfaceFile` executes each module `m` of `establishFold` as:

   ```text
   for each module m in component (sorted by location):
     p := prepareModuleSliceFile(m.module.document, m.location, incoming, incomingTables)
     // Phase 1: proposals only (callee-first over groups reachable from m.names)
     for each group g in orderedGroups(p.fr, reachableFrom(m.names)):
       (_, answers) := resolveSlice(p, g, lowerAnswers(g), check := false)
         // probes "check-slice" first in the "pass" slice store; on miss,
         // looks up or executes "propose-slice" under a per-slice clock
       p.recordAnswers(g, answers)
     // Prune exports whose proposed effect is .top and !fr.statesMore
     rootLeaders := nonTrivialRoots(m.names, p)
     // Phase 2: checks only for surviving roots and their live dependencies
     pending := pruneLiveGroups(reachable(rootLeaders), ...)
     while pending has a ready group best (smallest first):
       (line, answers) := resolveSlice(p, best, lowerAnswers(best), check := true)
         // hits "check-slice" in the "pass" slice store or resumes from its
         // Phase 1 "propose-slice" entry under a per-slice clock
       update satisfied / prune pending on refusal
     // Phase 3: publish rows and interface entries (unchanged)
     (published, table) := publishEstablishedEntries(m, p, ok)
   emit "interface-result " ++ encodeInterfaces(modules, est, tables)
   ```

   On the Node side (`pipeline/stages.mts`, `pipeline/module-interfaces.mts`):
   - Extract the slice lookup/claim/reply/publish handler out of `invokeWorker`
     (`pipeline/stages.mts:875-960`) into a shared helper `SliceChannel` bound
     to the `"pass"` stage namespace and `bound.sliceImplementation`.
   - When `TSCERT_SLICE_DRIVER=1` is set on `module-interface`, run the process
     through `SliceChannel` with per-slice timeout accounting (resetting the
     clock on each `slice-lookup` / `slice-result`), capture the final
     `interface-result <json>` line as the component's `stdout`, and publish
     the component's final `module-interface` entry as before.

Running the concrete program through the proposed change:

1. Checking `type-term.mts` directly populates `check-slice` (and its embedded
   answers) in the `"pass"` slice store under self-module-normalized keys.
2. Checking `fragment-guards.mts` invokes `--module-interface` for
   `names: ["promiseOf"]`. Phase 1 probes `check-slice` / `propose-slice` in
   the `"pass"` slice store — every group hits in milliseconds, observes
   `promiseOf` has effect `.top`, skips Phase 2 completely, and emits the empty
   interface entry.
3. Checking `array-prototype.mts` invokes `--module-interface` for
   `names: ["settleTerm", "typeTerm", ...]`. Phase 1 and Phase 2 hit the
   already-stored `"pass"` slice entries for every group and run only Phase 3
   (`encodeRowTableWithMap` + `moduleRowsAgree` + `encodeInterfaces`).
4. Even on a cold cache where `fragment-guards.mts` runs first and
   `array-prototype.mts` second, every group proposed by `fragment-guards.mts`
   replays in `array-prototype.mts` and resumes cleanly in `type-term.mts`'s
   own `--file-worker 8`.
5. Checking `declaration-graph.mts` from `fragment-parse.mts` runs under
   per-slice clocks instead of one monolithic `1,124 s` process and replays
   every group already verified by `declaration-graph.mts`.

### Optional follow-up (separate commit)

Unify `moduleConstFunctionsOf` (`tools/fragment-parse.mts:1833-1834`) so
top-level `const f = (...) => ...` lowers identically when `location === null`
and `location !== null`. That closes the last difference between direct and
imported slices on modules containing top-level `const` arrows.

### Soundness

- Every slice replayed by `resolveSlice` carries the exact proved guarantee
  `RequestCli.replayedLine_premise` (`lean/Verification/Source/RequestCli.lean:1470`)
  and `Mode8Accepted.slice` (`lean/Verification/Source/Claims/PassUnitRun.lean`).
- Phase 3 runs the unchanged `laidOut`, `encodeRowTableWithMap`,
  `checkModuleTable`, and `moduleRowsAgree` checks over the module's own
  frozen store before publishing any entry.
- The component's final `module-interface` entry still binds its complete input
  request and output document in the stage store.
- No change to `mode8Accepted_sound` or its premise.

### What this duplicates

| Concern | Existing owner | How this design uses it |
| --- | --- | --- |
| Relative group projection & wire key | `GroupProjection.Slice.relative` (`lean/Verification/Source/GroupProjection.lean`) | Extended with self-module normalization; shared directly. |
| Slice lookup, claim, resumption & publication | `resolveSlice` (`lean/Verification/Source/RequestCli.lean:1536`) and `invokeWorker` slice handler (`pipeline/stages.mts:875-960`) | Factored into one shared `SliceChannel` helper on the `"pass"` namespace; zero duplicate cache or protocol logic. |
| Per-group proposal & check execution | `sliceResult` / `planSliceWithResult` (`lean/Verification/Source/RequestCli.lean:1369`) | Reused verbatim. |
| DAG pruning & row-table publication | `pruneLiveGroups` and `establishStepFast` tail (`lean/Verification/Source/Claims/FragmentFront.lean:1296-1416`) | Factored into `publishEstablishedEntries`; reused verbatim. |
| Component DAG planning & dependency chaining | `prepareInterfaces` (`pipeline/module-interfaces.mts`) | Unchanged except setting `TSCERT_SLICE_DRIVER=1` under the same guards as `verifyByUnits`. |

### Measured size estimate

Measured from the definitions and callers read in the repository:

- `lean/Verification/Source/GroupProjection.lean`: ~30 lines (self-module normalization in `Slice.relative` + restore in `Sites`, preserving `Slice.wire_injective`).
- `lean/Verification/Source/Claims/FragmentFront.lean`: ~25 lines (extract `publishEstablishedEntries` from `establishStepFast`).
- `lean/Verification/Source/RequestCli.lean`: ~130 lines (`prepareModuleSliceFile`, `establishStepSlice`, wire `TSCERT_SLICE_DRIVER=1` branch in `interfaceFile`).
- `pipeline/stages.mts`: ~60 lines (factor `SliceChannel` out of `invokeWorker` and connect `invokeProcess` when `TSCERT_SLICE_DRIVER=1`).
- `pipeline/module-interfaces.mts`: ~15 lines (pass `TSCERT_SLICE_DRIVER=1` on `--module-interface` under `verifyByUnits`'s guards).
- Tests (`tests/session-reuse.mts`, `tests/observed-stages.mts`): ~40 lines (assert cross-importer and direct↔interface slice replay hits).
