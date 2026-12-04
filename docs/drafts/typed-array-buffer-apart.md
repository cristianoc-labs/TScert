# Typed-array buffer separation (`bufferApart`)

A typed-array element write (`arr[i] = v`, `%ByteSet%`) carries the buffer-scoped frame `[(.viewBuffer 1 [], .grow)]`, so writing one typed array preserves quantified and indexed element facts (`forall k in other: ...`) on every typed array whose backing `ArrayBuffer` is separated by `bufferApart`.

In Pretext's `prepareRichInline` (`dev/effect-language/pretext/src/rich-inline.ts`), `segmentFlags`, `gapSegments`, `hangBuf`, and `segmentItems` are updated in one merged loop over segments while maintaining `forall k < i of segmentItems: ...`.

## The existing mechanism this extends

This extends [tolerant frames and region footprints](../FOOTPRINTS.md) and [spine separation](../ARITHMETIC.md#quantified-clauses), within the [Footprints](../FOOTPRINTS.md) and [Arithmetic](../ARITHMETIC.md) general mechanisms ([general mechanisms](../DESIGN.md#general-mechanisms)).

### Concrete example

```ts
/** @requires safeInteger(n) && 0 <= n && segmentFlags.length === n && items.length > 0 && items.length <= 2147483647
 *  @ensures result.length === n
 *  @ensures forall k in result: safeInteger(result[k]) && 0 <= result[k] && result[k] < items.length */
export function fillMerged(segmentFlags: Uint8Array, items: string[], n: number): Int32Array {
  const segmentItems = new Int32Array(n);
  const gapSegments = new Uint8Array(n);
  let i = 0;
  /** @invariant safeInteger(i) && safeInteger(n) && 0 <= i && i <= n && items.length > 0 && items.length <= 2147483647
   *  @invariant segmentFlags.length === n && segmentItems.length === n && gapSegments.length === n
   *  @invariant forall k < i of segmentItems: safeInteger(segmentItems[k]) && 0 <= segmentItems[k] && segmentItems[k] < items.length */
  while (i < n) {
    segmentFlags[i] = segmentFlags[i]! | 1;
    const next = i + 1;
    segmentItems[i] = 0;
    gapSegments[i] = 1;
    i = next;
  }
  return segmentItems;
}
```

### 1. Buffer identity on view spines

Every view spine carries an immutable backing-buffer identifier `buf : Nat` matching ECMA-262's immutable `[[ViewedArrayBuffer]]` internal slot ([REFERENCES.md](../REFERENCES.md#ecma-262)):

- `Tm.viewSpine (format : ViewFormat) (buf : Nat) (cells : List Nat)` ([Calculus.lean](../../lean/Verification/Semantics/Calculus/Calculus.lean)).
- `SpineForm.view (format : ViewFormat) (length : Nat) (buf : Nat)` and `viewSpineCtr k f N buf` ([Worlds.lean](../../lean/Verification/Semantics/Worlds/Worlds.lean), [ViewSpines.lean](../../lean/Verification/Semantics/Worlds/ViewSpines.lean)).
- `Ref.viewBuf (l : Nat)` in `refs` with `RefOk W (.viewBuf l) := l < (entries W).length`, giving `HeapOk.view_buf_lt`: every view spine in a well-formed heap satisfies `buf < h.length` ([Heaps.lean](../../lean/Verification/Semantics/Worlds/Heaps.lean)).
- `HeapKnowledge.viewBufferOf (h : Heap) (v : Val) : Option Nat` reads `buf` from the view spine referenced by `v`'s `CallCode.view` descriptor ([Footprints.lean](../../lean/Verification/Semantics/Footprints/Footprints.lean)).
- `ViewStep` (`Footprints.lean`) and `ViewWrite` (`ElementWrites.lean`) keep `buf` invariant across view writes.

### 2. Buffer-scoped region and write frame

`Footprints.Region` includes `Region.viewBuffer (x : Nat) (path : List String)`:

- `Region.mem` admits location `l` when `(readPath h (ρ x) p >>= viewBufferOf h) = some b` and `h[l]? = some (.viewSpine _ b' _)` with `b' == b` ([Footprints.lean](../../lean/Verification/Semantics/Footprints/Footprints.lean)).
- `Region.bound` maps `.viewBuffer ..` to `LocationSet.views`, proved by `Region.bound_sound` ([RegionBounds.lean](../../lean/Verification/Semantics/Footprints/RegionBounds.lean)).
- `Region.renameM` maps `.viewBuffer x p` to `.viewBuffer y p` when `σ x = some y`, and widens to `.cls .views` when `σ x = none` ([SurvivalSeparation.lean](../../lean/Verification/Semantics/Framing/SurvivalSeparation.lean)).
- `%ByteSet%(b, i, v)` states frame `viewBufferWriteFrame(1)` (`{ values: keep, arrays: keep, viewBuffer(1): grow }`) in [intrinsics.mts](../../tools/intrinsics.mts) and [type-graph.mts](../../tools/type-graph.mts). Typed-array prototype methods (`fill`, `copyWithin`, `set`) remain host-relative methods whose binding drops slot 0, so they keep `viewWriteFrame` (`{ views: grow }`).

### 3. Buffer separation fact (`IndexFact.bufferApart`) and freshness postcondition

- `PathBuffersApart h x p y q` states `∃ u w ba bb, readPath h x p = some u ∧ readPath h y q = some w ∧ viewBufferOf h u = some ba ∧ viewBufferOf h w = some bb ∧ ba ≠ bb` ([IndexFacts.lean](../../lean/Verification/Semantics/Footprints/IndexFacts.lean)).
- `IndexFact.bufferApart a p b q` holds when `PathBuffersApart h (ρ a) p (ρ b) q`.
- `bufferApartSupport` is `pathReads c a .keep [] p ++ pathReads c b .keep [] q ++ [(.viewBuffer a p, .grow), (.viewBuffer b q, .grow)]` ([Survival.lean](../../lean/Verification/Semantics/Framing/Survival.lean)). Because `Change.grow` preserves `buf`, `bufferApart` survives every typed-array write automatically.
- `OperationPostF.freshBuffer` and `ExitSchema.freshBufferResult` state that a call's returned view spine has `before.length ≤ buf` ([TwoStateFormulas.lean](../../lean/Verification/Semantics/Exits/TwoStateFormulas.lean), [ExitSchemas.lean](../../lean/Verification/Semantics/Exits/ExitSchemas.lean), [ContractExits.lean](../../lean/Verification/Semantics/Exits/ContractExits.lean)). Typed-array constructors (`new Uint8Array`, `new Uint16Array`, `new Int32Array`, `new Float64Array`, over a length or array of numbers) state `freshBuffer: true` in [library-globals.mts](../../tools/library-globals.mts); `subarray` states `emptyEffect` without `freshBuffer`.
- `freshCallBufferApart` emits `IndexFact.bufferApart 0 [] (y + 1) []` against every live view-typed slot `y` in scope, proved sound by `freshCallBufferApart_holds` using `HeapOk.view_buf_lt` ([PromiseCalls.lean](../../lean/Verification/Programs/PromiseCalls.lean)).
- `RegionInference.freshBufferApartAt` propagates fresh-buffer pairs from calls stating `freshBufferResult` to loop heads ([RegionInference.lean](../../lean/Verification/Source/Claims/RegionInference.lean)).
- `SepFact.buffers` and `SepIndex.buffers` discharge `respects` between `.spine s q` and `.viewBuffer v pv` symmetrically ([SeparationEvidence.lean](../../lean/Verification/Semantics/Framing/SeparationEvidence.lean), [SurvivalSeparation.lean](../../lean/Verification/Semantics/Framing/SurvivalSeparation.lean)).

### Step-by-step trace of `fillMerged`

1. `const segmentItems = new Int32Array(n)`: `freshBufferResult` emits `bufferApart(segmentItems, segmentFlags)`.
2. `const gapSegments = new Uint8Array(n)`: `freshBufferResult` emits `bufferApart(gapSegments, segmentItems)` and `bufferApart(gapSegments, segmentFlags)`.
3. Loop head: `freshBufferApartAt` proposes the three `bufferApart` pairs; entry establishes `forall k < 0 of segmentItems: ...` vacuously.
4. `segmentFlags[i] = segmentFlags[i]! | 1`: frame is `[(.viewBuffer segmentFlags [], .grow)]`. `SepFact.buffers` separates `.spine segmentItems []` from `.viewBuffer segmentFlags []`, so `effectKept` preserves `forall k < i of segmentItems: ...`.
5. `segmentItems[i] = 0`: `writtenPrefix` extends the prefix bound to `next = i + 1`, and `bufferApartSupport` keeps all three `bufferApart` facts.
6. `gapSegments[i] = 1`: frame is `[(.viewBuffer gapSegments [], .grow)]`. `SepFact.buffers` separates `.spine segmentItems []` from `.viewBuffer gapSegments []`, so `effectKept` preserves `forall k < next of segmentItems: ...`.
7. Loop exit and return: `i === n === segmentItems.length`, discharging the `@ensures` postcondition.

### Negative controls

- `invalid-typed-array-buffer-apart-subarray.ts`: `subarray` shares the receiver's backing buffer and emits no `bufferApart`; writing `b[0] = 200` invalidates `a[0] < items.length` (returns `undefined` at `string` under Node; refused).
- `invalid-typed-array-buffer-apart-params.ts`: two typed-array parameters carry no `bufferApart`; writing `b[0] = 200` invalidates `forall k in a: a[k] < items.length` (returns `undefined` at `string` under Node; refused).

## What this duplicates

| Concern | Modeled here | Rest of the verifier | Relation |
| --- | --- | --- | --- |
| View-spine representation | Adds `buf : Nat` to `Tm.viewSpine` and `SpineForm.view` | `Calculus.lean`, `Worlds.lean`, `ViewSpines.lean` | Extends the existing view-spine representation in place. |
| Typed-array element write frame | `%ByteSet%` states `[(.viewBuffer 1 [], .grow)]` | `ElementWrites.lean`, `tools/type-graph.mts`, `tools/intrinsics.mts` | Refines `viewWriteFrame`; `Footprint.close` widens back to `{ views: grow }`. |
| Freshness separation | `IndexFact.bufferApart` + `freshCallBufferApart` | `IndexFact.spineApart` + `freshCallSpineApart` (`IndexFacts.lean`, `PromiseCalls.lean`) | Sibling for typed-array buffers alongside plain-array spines (`bufferApart` compares buffer identities so `subarray` stays aliased). |
| Separation query | `SepFact.buffers` in `SepEvidence.query` / `SepIndex` | `SeparationEvidence.lean`, `SurvivalSeparation.lean` | Extends the one separation query used by `respects`. |
| Natives, module bindings, initialization, other steps | Reused unchanged | `EffectSignatures`, `UnitCheck`, `SinglePass` | Uses the existing call-effect and tolerant-frame machinery. |
