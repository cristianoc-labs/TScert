module

public import Verification.Programs.ArgumentRegionCertificates
public import Verification.Programs.LocalConfinement
public import Verification.Semantics.Reach.ModuleOwnership

@[expose] public section

/-! # Checked closed `EffectSpec` and `FreshRegionAt` verification

An untrusted per-node table (`Table`) assigns each graph label `l` five slot
lists (`SpecNode`) over its claim context `0 .. width - 1`:
- `links`: `(j, x, q)` stating `readPath initial (entry x) q = some (ρ j)`;
- `freshSpines`: slots `j` holding a fresh `.arr` spine whose cells are all at
  or above `initial.length`;
- `freshArr`: slots `j` holding a fresh plain array region
  (`FreshRegionAt initial.length h (ρ j)`);
- `orFresh`: `(j, x, q)` stating `OrFreshPath initial h (entry x) q (ρ j)`;
- `orFreshCell`: `(j, x, q)` stating `ρ j` is a fresh local cell object
  (`FreshObjectAt initial.length (ρ j)`) whose `"value"` slot holds a value
  satisfying `OrFreshPath initial h (entry x) q`.

`checkNode` checks each visited node's step effect against the goal
`EffectSpec` (and optional `FreshRegionAt` return obligation) using proved
step effects (`Purity.inspectTerm`, `ExpressionEffects.fieldWriteStep`,
`ExpressionEffects.denseWriteSlot`, `ExpressionEffects.elemWriteStep`,
`ExpressionEffects.selectedEffect`), `Footprints.rebase`, and cross-world role
disjointness (`disjointBaseCross`). `checkNode_sound_normal` and
`checkNode_sound_handler` prove `SpecAt` preservation on normal and
exceptional exits, discharging `EffectSpec.Holds` and `FreshRegionAt` on
returns. -/
namespace Verification.EffectSpecCheck

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode ArgumentRegionGraph ArgumentRegionFresh
open LocalConfinement ModuleOwnership

/-! ## Untrusted table and goal -/

/-- Per-node entry-relative provenance, fresh-array, and module-confined slot
facts over slots `0 .. width - 1`. -/
structure SpecNode where
  links : List (Nat × Nat × List String) := []
  freshSpines : List Nat := []
  freshArr : List Nat := []
  freshArrNull : List Nat := []
  freshObj : List Nat := []
  freshObjExact : List Nat := []
  freshObjArr : List Nat := []
  freshView : List (Nat × List String) := []
  freshViewCells : List (Nat × List String) := []
  orFresh : List (Nat × Nat × List String) := []
  orFreshCell : List (Nat × Nat × List String) := []
  modOwned : List Nat := []
  modOwnedArr : List Nat := []
  modOwnedView : List Nat := []
  modNested : List Nat := []
  modLazy : List Nat := []
  modClosure : List Nat := []
  modGetFn : List (Nat × Nat) := []
  inert : List Nat := []
  freshClosures : List (Nat × Nat × List (Option Nat)) := []
  purePrefix : Bool := false
  spinesExtendPrefix : Bool := false
  linkOrInert : List (Nat × Nat) := []
  throwOnly : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Every old view spine sharing `v`'s backing buffer (if any) is confined in `W`,
unless `v`'s backing buffer was allocated at or after `m₀`. -/
def ConfinedOrFreshBuffer {k : Nat} (m₀ : Nat) (W : WorldT k) (h : Heap) (v : Val) : Prop :=
  ∀ b, HeapKnowledge.viewBufferOf h v = some b →
    m₀ ≤ b ∨ ∀ l f cs, l < m₀ → h[l]? = some (.viewSpine f b cs) → isConfined W l = true

theorem ConfinedOrFreshBuffer.of_freshBuffer {k m₀ : Nat} {W : WorldT k} {h : Heap} {v : Val}
    (hf : Footprints.FreshBufferAt m₀ h v) : ConfinedOrFreshBuffer m₀ W h v := by
  intro b hb
  obtain ⟨⟨b', hb', hge⟩, -⟩ := hf
  rw [hb] at hb'; cases hb'
  exact .inl hge

theorem ConfinedOrFreshBuffer.of_noDescriptor {k m₀ : Nat} {W : WorldT k} {h : Heap} {v : Val}
    (hnd : HeapKnowledge.descriptorSpine v = none) : ConfinedOrFreshBuffer m₀ W h v := by
  intro b hb
  simp [HeapKnowledge.viewBufferOf, hnd] at hb

/-- A value `u` is either a typed-array view whose backing buffer was freshly
allocated (`b ≤ buf`), or an inert value with no own fields and no descriptor spine. -/
def FreshViewOrInert (b : Nat) (h : Heap) (u : Val) : Prop :=
  (∃ buf, HeapKnowledge.viewBufferOf h u = some buf ∧ b ≤ buf) ∨
  (fieldsOf u = [] ∧ HeapKnowledge.descriptorSpine u = none)

/-- A value `u` is either a freshly allocated object (`FreshObjectAt b u`),
or an inert value with no own fields and no descriptor spine. -/
def FreshObjOrInert (b : Nat) (u : Val) : Prop :=
  FreshObjectAt b u ∨ (fieldsOf u = [] ∧ HeapKnowledge.descriptorSpine u = none)

/-- A freshly allocated array (`FreshRegionAt b h v`) whose every element cell
holds a freshly allocated object or inert value (`FreshObjOrInert b`). -/
def FreshObjArrAt (b : Nat) (h : Heap) (v : Val) : Prop :=
  ∃ sp ls, spineOf v = some sp ∧ b ≤ sp ∧ h[sp]? = some (.arr ls) ∧
    ∀ c, some c ∈ ls → b ≤ c ∧ ∀ u, h[c]? = some u → FreshObjOrInert b u

/-- Entry-slot confinement seed for checking a closed `EffectSpec` with
module-private confined state (`@state`). Empty by default. -/
structure ConfinedEntry where
  modOwned : List Nat := []
  modOwnedArr : List Nat := []
  modNested : List Nat := []
  modLazy : List Nat := []
  modClosure : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- Semantic satisfaction of a `ConfinedEntry` at entry `(initial, W₀, entry)`.
Holds trivially when all five lists are empty. -/
def ConfinedEntry.Holds (ce : ConfinedEntry) {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) : Prop :=
  (∀ j ∈ ce.modOwned, ConfinedOrFresh initial.length W₀ (entry j)) ∧
  (∀ j ∈ ce.modOwnedArr, ConfinedOrFreshArr initial.length W₀ initial (entry j) ∧
    ConfinedOrFreshBuffer initial.length W₀ initial (entry j)) ∧
  (∀ j ∈ ce.modNested, ConfinedNested initial.length W₀ (entry j)) ∧
  (∀ j ∈ ce.modLazy, ConfinedOrFresh initial.length W₀ (entry j) ∧
    ∃ loc, (fieldsOf (entry j)).lookup cellKey = some loc ∧
      ∀ u, initial[loc]? = some u → ConfinedOrFreshArr initial.length W₀ initial u ∧
        ConfinedOrFreshBuffer initial.length W₀ initial u) ∧
  (∀ j ∈ ce.modClosure, ConfinedClosure initial.length W₀ (entry j))

theorem ConfinedEntry.holds_empty {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) :
    ({} : ConfinedEntry).Holds initial W₀ entry := by
  simp [ConfinedEntry.Holds]

/-- Semantic satisfaction of a `ConfinedEntry` at entry `(initial, W₀, entry)`
AND across every future world/heap extending `W₀` (supplied by `CapturesConfined`). -/
def ConfinedEntry.HoldsAlways (ce : ConfinedEntry) {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) : Prop :=
  ce.Holds initial W₀ entry ∧
  ∀ {k : Nat} (hk : k ≤ n₀) (W' : WorldT k) (h' : Heap),
    WExt (trunc k hk W₀) W' → HeapOk k W' h' → ce.Holds h' W' entry

theorem ConfinedEntry.holdsAlways_empty {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) :
    ({} : ConfinedEntry).HoldsAlways initial W₀ entry :=
  ⟨ConfinedEntry.holds_empty initial W₀ entry, fun _ _ _ _ _ => ConfinedEntry.holds_empty _ _ _⟩

theorem ConfinedEntry.holdsAlways_of_wext_trunc {ce : ConfinedEntry} {n₁ n₂ : Nat}
    (hle : n₂ ≤ n₁) {W₁ : WorldT n₁} {W₂ : WorldT n₂} {initial : Heap} {entry : Env}
    (hw : WExt (trunc n₂ hle W₁) W₂) (hok : HeapOk n₂ W₂ initial)
    (h : ce.HoldsAlways initial W₁ entry) :
    ce.HoldsAlways initial W₂ entry :=
  ⟨h.2 hle W₂ initial hw hok,
   fun hk W' h' hw' hok' =>
     h.2 (Nat.le_trans hk hle) W' h'
       (WExt_trans (by simpa [trunc_trunc] using WExt_trunc hk hw) hw') hok'⟩

/-- Compute the subset of capture indices `ci < nCaps` whose entry slot
`1 + arity + ci` (or an alias of it) is written via `.writeAt` or `.setElem`
in the closure CFG `(exprs, conts, start)`. Purely syntactic over the closure's
CFG (independent of `G` and `η`). -/
def mutatedCapIndices (arity : Nat) (exprs : List Tm)
    (conts : List (Continuation × Option Target)) (start nCaps : Nat) : List Nat :=
  let raw : List Nat := Id.run do
    let n := exprs.length
    let pArr := (GraphCode.program exprs conts).toArray
    let mut aliases : Array (List (Nat × Nat)) := Array.replicate n []
    let mut inQ : Array Bool := Array.replicate n false
    let mut q : Array Nat := #[]
    if start < n then
      let init := (List.range nCaps).map fun ci => (1 + arity + ci, ci)
      aliases := aliases.set! start init
      inQ := inQ.set! start true
      q := q.push start
    let mut head := 0
    let mut written : List Nat := []
    let maxSteps := n * 8 + 32
    for _ in List.range maxSteps do
      if head >= q.size then break
      let l := q[head]!
      head := head + 1
      inQ := inQ.set! l false
      let cur := aliases.getD l []
      match pArr[l]? with
      | some node =>
        match node.expression with
        | .writeAt _ (.var s) _ | .setElem (.var s) _ _ =>
          for (s', ci) in cur do
            if s' == s && !written.contains ci then written := ci :: written
        | _ => pure ()
        let extra : List (Nat × Nat) := match node.expression with
          | .var j => cur.filterMap fun (s', ci) => if s' == j then some (0, ci) else none
          | _ => []
        let post := extra ++ cur.map fun (s', ci) => (s' + 1, ci)
        for (t, pushed) in LocalConfinement.normalExits node do
          if t.label < n then
            let mapped : List (Nat × Nat) := match t.mapping with
              | none => post.filterMap fun (s', ci) =>
                  if pushed then some (s', ci)
                  else if s' > 0 then some (s' - 1, ci) else none
              | some m => m.zipIdx.flatMap fun (src, dst) =>
                  let key := if pushed then src else src + 1
                  post.filterMap fun (s', ci) => if s' == key then some (dst, ci) else none
            let old := aliases.getD t.label []
            let mut next := old
            for pair in mapped do
              if !next.contains pair then next := pair :: next
            if next.length != old.length then
              aliases := aliases.set! t.label next
              if !inQ.getD t.label false then
                inQ := inQ.set! t.label true
                q := q.push t.label
      | none => pure ()
    return written
  raw.filter (· < nCaps)

theorem mutatedCapIndices_lt {arity : Nat} {exprs : List Tm}
    {conts : List (Continuation × Option Target)} {start nCaps ci : Nat}
    (h : ci ∈ mutatedCapIndices arity exprs conts start nCaps) : ci < nCaps := by
  simp only [mutatedCapIndices, List.mem_filter, decide_eq_true_eq] at h
  exact h.2

/-- Closed effect spec permitting writes only to fields of the closure's
mutated captured boxes (slots `1 + arity + ci` for `ci ∈ mutCaps`), leaving
all other locations unchanged. -/
def captureFieldsSpecOf (arity : Nat) (mutCaps : List Nat) : CallEffects.EffectSpec :=
  { entries := mutCaps.map fun ci => (.base (.fields (1 + arity + ci)), .any)
    dflt := .keep }

def captureFieldsSpec {ι : Type} (ce : CodeEntry ι) : CallEffects.EffectSpec :=
  captureFieldsSpecOf ce.arity (mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length)

theorem captureFieldsSpecOf_wf (arity : Nat) (mutCaps : List Nat) : (captureFieldsSpecOf arity mutCaps).wf = true := by
  simp only [captureFieldsSpecOf, CallEffects.EffectSpec.wf, List.all_map]
  exact List.all_eq_true.mpr fun _ _ => rfl

theorem captureFieldsSpec_wf {ι : Type} (ce : CodeEntry ι) : (captureFieldsSpec ce).wf = true :=
  captureFieldsSpecOf_wf _ _

/-- Soundness of one verified local closure entry `ce` against `captureFieldsSpec`:
invoking `ce` on well-typed receiver, arguments, and captures leaves every
location outside its mutated captured boxes' fields unchanged. -/
def FreshCodeSound {ι : Type} (G : NormalGraph ι) (ce : CodeEntry ι) : Prop :=
  ce.spine = none ∧ ce.arity ≤ ce.row.arguments.length ∧ ce.row.effect.pre = [] ∧
  ∀ (η : MixedAssignment ι) (m : Nat) (V : WorldT m) (h : Heap)
    (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag),
    WorldAdm V → HeapOk m V h →
    isVal r_cb = true → CallArguments.Values args_cb →
    (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
    RefsOk V (CallArguments.graphEntry ce.arity ce.exprs ce.conts ce.start caps self false comp r_cb args_cb) →
    meaning (reassign G η) ce.row.receiver m V r_cb →
    ArgsShort (ce.row.arguments.map (meaning (reassign G η))) m V args_cb →
    caps.length = ce.captures.length →
    (∀ i (hi : i < caps.length), meaning (reassign G η) (ce.captures.getD i []) m V caps[i]) →
    SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
      (fun _ _ h' _ => (captureFieldsSpec ce).Holds (WorldPreds.ofWorld V)
        (envOf (r_cb :: CallArguments.parameters ce.arity args_cb ++ (caps ++ [self])) .nul) h h')
      (fun _ _ _ _ => True) m V h
      (CallArguments.graphEntry ce.arity ce.exprs ce.conts ce.start caps self false comp r_cb args_cb)

/-- Pointwise soundness of a list of verified fresh-capture local closure entries. -/
def FreshCodesSound {ι : Type} (G : NormalGraph ι) (fcs : List (CodeEntry ι)) : Prop :=
  ∀ ce ∈ fcs, FreshCodeSound G ce

/-- `FreshCodesSound` instantiated at a fixed graph `reassign G η`. -/
def FreshCodesSoundAt {ι : Type} (G : NormalGraph ι) (fcs : List (CodeEntry ι)) : Prop :=
  ∀ ce ∈ fcs,
    ce.spine = none ∧ ce.arity ≤ ce.row.arguments.length ∧ ce.row.effect.pre = [] ∧
    ∀ (m : Nat) (V : WorldT m) (h : Heap)
      (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag),
      WorldAdm V → HeapOk m V h →
      isVal r_cb = true → CallArguments.Values args_cb →
      (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
      RefsOk V (CallArguments.graphEntry ce.arity ce.exprs ce.conts ce.start caps self false comp r_cb args_cb) →
      meaning G ce.row.receiver m V r_cb →
      ArgsShort (ce.row.arguments.map (meaning G)) m V args_cb →
      caps.length = ce.captures.length →
      (∀ i (hi : i < caps.length), meaning G (ce.captures.getD i []) m V caps[i]) →
      SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
        (fun _ _ h' _ => (captureFieldsSpec ce).Holds (WorldPreds.ofWorld V)
          (envOf (r_cb :: CallArguments.parameters ce.arity args_cb ++ (caps ++ [self])) .nul) h h')
        (fun _ _ _ _ => True) m V h
        (CallArguments.graphEntry ce.arity ce.exprs ce.conts ce.start caps self false comp r_cb args_cb)

theorem freshCodesSound_at {ι : Type} {G : NormalGraph ι} {fcs : List (CodeEntry ι)}
    (h : FreshCodesSound G fcs) (η : MixedAssignment ι) :
    FreshCodesSoundAt (reassign G η) fcs := by
  intro ce hce
  obtain ⟨hsp, ha, hpre, hrun⟩ := h ce hce
  exact ⟨hsp, ha, hpre, fun m V h r_cb args_cb caps self comp => hrun η m V h r_cb args_cb caps self comp⟩

/-- Shift every entry slot index in `ce` up by `1` (inserting a receiver slot at `0`). -/
def ConfinedEntry.shift1 (ce : ConfinedEntry) : ConfinedEntry :=
  { modOwned := ce.modOwned.map (· + 1)
    modOwnedArr := ce.modOwnedArr.map (· + 1)
    modNested := ce.modNested.map (· + 1)
    modLazy := ce.modLazy.map (· + 1)
    modClosure := ce.modClosure.map (· + 1) }

/-- Whether every entry slot index in `ce` is strictly below `n`. -/
def ConfinedEntry.below (ce : ConfinedEntry) (n : Nat) : Bool :=
  ce.modOwned.all (· < n) && ce.modOwnedArr.all (· < n) &&
  ce.modNested.all (· < n) && ce.modLazy.all (· < n) &&
  ce.modClosure.all (· < n)

/-- All module-confined entry slots in `ce`, deduplicated. -/
def ConfinedEntry.allSlots (ce : ConfinedEntry) : List Nat :=
  (ce.modOwned ++ ce.modOwnedArr ++ ce.modNested ++ ce.modLazy ++ ce.modClosure).eraseDups

/-- `ConfinedEntry.Holds` depends on the world only through `isConfined`. -/
theorem ConfinedEntry.holds_of_isConfined_eq {ce : ConfinedEntry} {n₁ n₂ : Nat}
    {initial : Heap} {W₁ : WorldT n₁} {W₂ : WorldT n₂} {entry : Env}
    (hc : isConfined W₁ = isConfined W₂) (h : ce.Holds initial W₁ entry) :
    ce.Holds initial W₂ entry := by
  have hcf : ∀ {v}, ConfinedOrFresh initial.length W₁ v → ConfinedOrFresh initial.length W₂ v := by
    intro v hv key l hkl; simpa [hc] using hv key l hkl
  have hcfa : ∀ {v}, ConfinedOrFreshArr initial.length W₁ initial v ∧
      ConfinedOrFreshBuffer initial.length W₁ initial v →
      ConfinedOrFreshArr initial.length W₂ initial v ∧
      ConfinedOrFreshBuffer initial.length W₂ initial v := by
    intro v ⟨hv, hvb⟩
    refine ⟨⟨hcf hv.1, fun s hs => by simpa [hc] using hv.2.1 s hs,
      fun l hl => by simpa [hc] using hv.2.2 l hl⟩,
      fun b hb => (hvb b hb).imp id fun hconf l f cs hlt hget => by simpa [hc] using hconf l f cs hlt hget⟩
  refine ⟨fun j hj => hcf (h.1 j hj), fun j hj => hcfa (h.2.1 j hj), ?_, ?_, ?_⟩
  · intro j hj
    have hn := h.2.2.1 j hj
    refine ⟨hcf hn.1, fun m h1 h2 fn hm hst hv m' h1' h2' args u hm' hst' hvu =>
      hcf (hn.2 m h1 h2 fn hm hst hv m' h1' h2' args u hm' hst' hvu)⟩
  · intro j hj
    obtain ⟨h1, loc, hlk, h2⟩ := h.2.2.2.1 j hj
    exact ⟨hcf h1, loc, hlk, fun u hu => hcfa (h2 u hu)⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := h.2.2.2.2 j hj
    refine ⟨hcf h1, fun m h1' h2' recv args u hm hst hu => ?_⟩
    obtain ⟨hu_cf, hkeep⟩ := h2 m h1' h2' recv args u hm hst hu
    exact ⟨hcf hu_cf, fun l hlt hnc => hkeep l hlt (by simpa [hc] using hnc)⟩

/-- Transfer `ConfinedEntry.Holds` past a receiver slot at `0`. -/
theorem ConfinedEntry.holds_of_shift1 {ce : ConfinedEntry} {n₀ m : Nat}
    {initial : Heap} {W₀ : WorldT n₀} {ρ₁ ρ₂ : Env}
    (hbelow : ce.below m = true) (heq : ∀ j < m, ρ₂ j = ρ₁ (j + 1))
    (h : ce.shift1.Holds initial W₀ ρ₁) :
    ce.Holds initial W₀ ρ₂ := by
  simp only [ConfinedEntry.below, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbelow
  obtain ⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hb5⟩ := hbelow
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [heq j (hb1 j hj)]
    exact h.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb2 j hj)]
    exact h.2.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb3 j hj)]
    exact h.2.2.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb4 j hj)]
    exact h.2.2.2.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb5 j hj)]
    exact h.2.2.2.2 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)

theorem ConfinedEntry.holdsAlways_of_shift1 {ce : ConfinedEntry} {n₀ m : Nat}
    {initial : Heap} {W₀ : WorldT n₀} {ρ₁ ρ₂ : Env}
    (hbelow : ce.below m = true) (heq : ∀ j < m, ρ₂ j = ρ₁ (j + 1))
    (h : ce.shift1.HoldsAlways initial W₀ ρ₁) :
    ce.HoldsAlways initial W₀ ρ₂ :=
  ⟨ConfinedEntry.holds_of_shift1 hbelow heq h.1,
   fun hk W' h' hw hok => ConfinedEntry.holds_of_shift1 hbelow heq (h.2 hk W' h' hw hok)⟩

theorem ConfinedEntry.holdsAlways_modOwnedArr {ce : ConfinedEntry} {n₀ k : Nat}
    {W₀ : WorldT n₀} {W' : WorldT k} {initial h' : Heap} {entry : Env}
    (ha : ce.HoldsAlways initial W₀ entry) (hk : k ≤ n₀) (hw : WExt (trunc k hk W₀) W')
    (hok₀ : HeapOk n₀ W₀ initial) (hok' : HeapOk k W' h')
    (hlen : initial.length ≤ h'.length) {j : Nat} (hj : j ∈ ce.modOwnedArr) :
    ConfinedOrFreshArr initial.length W₀ h' (entry j) := by
  have h1 := ((ha.2 hk W' h' hw hok').2.1 j hj).1
  have hlenW₀ : (entries W₀).length = initial.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have htrans : ∀ l, h'.length ≤ l ∨ isConfined W' l = true → initial.length ≤ l ∨ isConfined W₀ l = true := by
    intro l hl
    rcases hl with hge | hc
    · exact .inl (Nat.le_trans hlen hge)
    · by_cases hlt : l < initial.length
      · right
        obtain ⟨r, hr⟩ := roleAt_some (W := W₀) (l := l) (by omega)
        have htr : roleAt (trunc k hk W₀) l = some r := by simp [roleAt_trunc, hr]
        have hr' := WExt_roleAt hw htr
        simp only [isConfined, hr, hr'] at hc ⊢
        exact hc
      · exact .inl (Nat.le_of_not_lt hlt)
  exact ⟨fun key l hkl => htrans l (h1.1 key l hkl),
         fun s hs => htrans s (h1.2.1 s hs),
         fun l hl => htrans l (h1.2.2 l hl)⟩

theorem inert_fields_view {v : Val} (hi : TolerantFrames.Reach.Inert TolerantFrames.Reach.allC v) :
    fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none := by
  constructor
  · cases v with
    | objAt fs cd oid =>
      cases fs with
      | nil => rfl
      | cons p ps =>
        have h := hi.1 (.key p.1)
        simp [TolerantFrames.Reach.next, fieldsOf, List.lookup] at h
    | _ => rfl
  · have h := hi.1 .view
    simpa [TolerantFrames.Reach.next] using h

/-- Untrusted per-label table for checking a closed `EffectSpec` (and optional
`FreshRegionAt` return). -/
structure Table where
  nodes : Array SpecNode
  deriving DecidableEq, Repr

def Table.at (t : Table) (l : Nat) : SpecNode :=
  t.nodes.getD l {}

/-- A closed effect-spec check goal for `SinglePass.run`. -/
structure Goal where
  spec : CallEffects.EffectSpec
  onThrow : Bool := false
  freshRegion : Bool := false
  freshObj : Bool := false
  confined : ConfinedEntry := {}
  table : Table
  deriving DecidableEq, Repr

/-! ## Local helpers -/

private theorem change_le_trans_local {a b c : Change} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  simp only [Change.le, decide_eq_true_eq] at h1 h2 ⊢; omega

private theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {fs : List (α × β)} {k : α} {v : β}, fs.lookup k = some v → (k, v) ∈ fs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true => rw [hk] at h; cases h; simp [eq_of_beq hk]
    | false => rw [hk] at h; exact .tail _ (mem_of_lookup_some h)

private theorem readPath_refsOk_local {n₀ : Nat} {W₀ : WorldT n₀} {h : Heap}
    (hh : HeapOk n₀ W₀ h) : ∀ {v : Tm} {q : List String} {u : Tm},
    RefsOk W₀ v → HeapKnowledge.readPath h v q = some u → RefsOk W₀ u
  | v, [], u, hv, hr => by
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; exact hr ▸ hv
  | v, f :: q, u, hv, hr => by
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath] at hr
      cases hlk : fs.lookup (.str f) with
      | none => rw [hlk] at hr; cases hr
      | some l =>
        rw [hlk] at hr; dsimp only at hr
        cases hl : h[l]? with
        | none => rw [hl] at hr; cases hr
        | some w =>
          rw [hl] at hr; dsimp only at hr
          have hsr : SlotRole (.str f) (roleAt W₀ l) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
          cases hr0 : roleAt W₀ l with
          | none => rw [hr0] at hsr; cases hsr
          | some r0 =>
            obtain ⟨w', hw', -, hwr⟩ := hh.2 l r0 hr0
            rw [hl] at hw'; cases hw'
            exact readPath_refsOk_local hh hwr hr
    | _ => simp [HeapKnowledge.readPath] at hr

private theorem steps_letE_split_local {k : Nat} {h h' : Heap} {a b v : Tm}
    (hv : isVal v = true) (hst : Steps k h (.letE a b) h' v) :
    ∃ k₁ k₂ h₁ u, isVal u = true ∧ Steps k₁ h a h₁ u ∧ Steps k₂ h₁ (subst 0 u b) h' v := by
  induction k generalizing h a with
  | zero => cases hst; simp [isVal] at hv
  | succ k ih =>
    cases hst with
    | next hs hrest =>
      cases hs with
      | letC hs1 =>
        obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := ih hrest
        exact ⟨k₁ + 1, k₂, h₁, u, hu, .next hs1 h1, h2⟩
      | letV hua => exact ⟨0, k, h, a, hua, .refl, hrest⟩

/-! ## Role preservation and cross-world disjointness -/

/-- World `W` preserves every location role established by entry world `W₀`. -/
def RolesPreserved {n₀ n : Nat} (W₀ : WorldT n₀) (W : WorldT n) : Prop :=
  ∀ l role, roleAt W₀ l = some role → roleAt W l = some role

theorem rolesPreserved_isConfined {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n} {h : Heap}
    (hok₀ : HeapOk n₀ W₀ h) (hroles : RolesPreserved W₀ W) :
    ∀ l < h.length, isConfined W l = isConfined W₀ l := by
  intro l hl
  have hlenW : (entries W₀).length = h.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨r, hr⟩ := roleAt_some (W := W₀) (l := l) (by omega)
  have hrW := hroles l r hr
  simp [isConfined, hr, hrW]

theorem rolesPreserved_isFieldLoc {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n} {h : Heap}
    (hok₀ : HeapOk n₀ W₀ h) (hroles : RolesPreserved W₀ W) :
    ∀ l < h.length, isFieldLoc W l = isFieldLoc W₀ l := by
  intro l hl
  have hlenW : (entries W₀).length = h.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨r, hr⟩ := roleAt_some (W := W₀) (l := l) (by omega)
  have hrW := hroles l r hr
  simp [isFieldLoc, hr, hrW]

/-- Across a role-preserving heap extension, an old location `l < initial.length`
holds a view spine of buffer `b` in `h` iff it held a view spine of the same
buffer `b` in `initial`. -/
private theorem viewSpine_buf_of_rolesPreserved {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W) {l : Nat} (hl : l < initial.length) :
    ∀ {f b cs}, h[l]? = some (.viewSpine f b cs) → ∃ cs₀, initial[l]? = some (.viewSpine f b cs₀) := by
  intro f b cs hget
  have hlenW₀ : (entries W₀).length = initial.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨rk, hrk⟩ := roleAt_some (W := W₀) (l := l) (by omega)
  have hrkW := hroles l rk hrk
  obtain ⟨u0, hu0, hcat0, -⟩ := hok₀.2 l rk hrk
  obtain ⟨u1, hu1, hcat1, -⟩ := hok.2 l rk hrkW
  rw [hget] at hu1; cases hu1
  cases hbk : rk.base with
  | spine sf =>
    cases sf with
    | array => simp only [Cat, hbk] at hcat1; obtain ⟨_, hEq⟩ := hcat1; cases hEq
    | view f' N' b' =>
      simp only [Cat, hbk] at hcat0 hcat1
      obtain ⟨cs1, hEq1, -⟩ := hcat1; cases hEq1
      obtain ⟨cs0, hEq0, -⟩ := hcat0; subst hEq0
      exact ⟨cs0, hu0⟩
  | field _ | cell _ | elem =>
    simp only [Cat, hbk, isSourceVal] at hcat1; cases hcat1
  | identity =>
    simp only [Cat, hbk] at hcat1; cases hcat1

private theorem viewSpine_buf_to_ext {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W) {l : Nat} (hl : l < initial.length) :
    ∀ {f b cs₀}, initial[l]? = some (.viewSpine f b cs₀) → ∃ cs, h[l]? = some (.viewSpine f b cs) := by
  intro f b cs₀ hget
  have hlenW₀ : (entries W₀).length = initial.length := by
    have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨rk, hrk⟩ := roleAt_some (W := W₀) (l := l) (by omega)
  have hrkW := hroles l rk hrk
  obtain ⟨u0, hu0, hcat0, -⟩ := hok₀.2 l rk hrk
  obtain ⟨u1, hu1, hcat1, -⟩ := hok.2 l rk hrkW
  rw [hget] at hu0; cases hu0
  cases hbk : rk.base with
  | spine sf =>
    cases sf with
    | array => simp only [Cat, hbk] at hcat0; obtain ⟨_, hEq⟩ := hcat0; cases hEq
    | view f' N' b' =>
      simp only [Cat, hbk] at hcat0 hcat1
      obtain ⟨cs0', hEq0, -⟩ := hcat0; cases hEq0
      obtain ⟨cs1, hEq1, -⟩ := hcat1; subst hEq1
      exact ⟨cs1, hu1⟩
  | field _ | cell _ | elem =>
    simp only [Cat, hbk, isSourceVal] at hcat0; cases hcat0
  | identity =>
    simp only [Cat, hbk] at hcat0; cases hcat0

/-- For any value well-referenced in `W₀`, `viewBufferOf` is invariant across
any role-preserving heap extension `(W₀, initial) → (W, h)`. -/
theorem viewBufferOf_of_rolesPreserved {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W) {v : Val} (hv : RefsOk W₀ v) :
    HeapKnowledge.viewBufferOf h v = HeapKnowledge.viewBufferOf initial v := by
  unfold HeapKnowledge.viewBufferOf
  cases hv0 : v with
  | objAt fs cd oid =>
    cases cd with
    | view sp f m =>
      simp only [HeapKnowledge.descriptorSpine]
      rw [hv0] at hv
      have hsr := hv (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
      obtain ⟨buf, ov, hrole⟩ := hsr.2
      have hroleW := hroles sp _ hrole
      obtain ⟨u0, hu0, hcat0, -⟩ := hok₀.2 sp _ hrole
      obtain ⟨u1, hu1, hcat1, -⟩ := hok.2 sp _ hroleW
      obtain ⟨cs0, rfl, -⟩ := hcat0
      obtain ⟨cs1, rfl, -⟩ := hcat1
      simp [hu0, hu1]
    | _ => simp [HeapKnowledge.descriptorSpine]
  | _ => simp [HeapKnowledge.descriptorSpine]

private theorem rolesPreserved_of_wext_trunc {n m : Nat} {W : WorldT n} {U : WorldT m}
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U) : RolesPreserved W U := by
  intro l r hr
  exact WExt_roleAt hx (by simpa using hr)

theorem ConfinedOrFreshBuffer.of_ext {n₀ n m : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {initial h h' : Heap} {v : Val}
    (hlen : initial.length ≤ h.length) (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hv : RefsOk W v)
    (hcb : ConfinedOrFreshBuffer initial.length W₀ h v) :
    ConfinedOrFreshBuffer initial.length W₀ h' v := by
  have hroles := rolesPreserved_of_wext_trunc hle hx
  intro b hb
  rw [viewBufferOf_of_rolesPreserved hok hok' hroles hv] at hb
  rcases hcb b hb with hge | hconf
  · exact .inl hge
  · refine .inr fun l f cs hlt hget => ?_
    obtain ⟨cs₀, hget₀⟩ := viewSpine_buf_of_rolesPreserved hok hok' hroles (Nat.lt_of_lt_of_le hlt hlen) hget
    exact hconf l f cs₀ hlt hget₀

theorem ConfinedOrFreshBuffer.viewBuffer_mem_confined {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {σ : Env} {p l : Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hcb : ConfinedOrFreshBuffer initial.length W₀ h (σ p))
    (hlt : l < initial.length)
    (hm : (Region.viewBuffer p []).mem σ h l = true) :
    isConfined W₀ l = true := by
  simp only [Region.mem, HeapKnowledge.readPath, Option.bind_some] at hm
  cases hvb : HeapKnowledge.viewBufferOf h (σ p) with
  | none => rw [hvb] at hm; cases hm
  | some b =>
    rw [hvb] at hm
    cases hg : h[l]? with
    | none => rw [hg] at hm; cases hm
    | some w =>
      rw [hg] at hm
      cases w with
      | viewSpine f b' cs =>
        simp only [beq_iff_eq] at hm; subst hm
        rcases hcb b' hvb with hge | hconf
        · obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt hg
          have hblt := HeapOk.view_buf_lt hok₀ hg₀
          omega
        · exact hconf l f cs hlt hg
      | _ => cases hm

theorem FreshViewOrInert.of_ext {n m b : Nat} {W : WorldT n} {U : WorldT m} {h h' : Heap} {u : Val}
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U) (hok : HeapOk n W h) (hok' : HeapOk m U h')
    (hu : RefsOk W u) (hf : FreshViewOrInert b h u) : FreshViewOrInert b h' u := by
  rcases hf with ⟨buf, hbuf, hge⟩ | hin
  · refine .inl ⟨buf, ?_, hge⟩
    rw [viewBufferOf_of_rolesPreserved hok hok' (rolesPreserved_of_wext_trunc hle hx) hu]
    exact hbuf
  · exact .inr hin

theorem FreshViewOrInert.no_old_viewBuffer {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {σ : Env} {p l : Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hfv : FreshViewOrInert initial.length h (σ p))
    (hlt : l < initial.length) :
    (Region.viewBuffer p []).mem σ h l = false := by
  rcases hfv with ⟨b, hbuf, hge⟩ | ⟨_, hds⟩
  · simp only [Region.mem, HeapKnowledge.readPath, Option.bind_some, hbuf]
    cases hg : h[l]? with
    | none => rfl
    | some w =>
      cases w with
      | viewSpine f b' cs =>
        cases hEq : (b' == b) with
        | false => simp [hEq]
        | true =>
          have hbeq : b' = b := beq_iff_eq.mp hEq
          subst hbeq
          obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt hg
          have hblt := HeapOk.view_buf_lt hok₀ hg₀
          omega
      | _ => rfl
  · simp [Region.mem, HeapKnowledge.readPath, HeapKnowledge.viewBufferOf, hds]

theorem FreshViewOrInert.no_arraySpineKey {n : Nat} {W : WorldT n}
    {b : Nat} {h : Heap} {u : Val}
    (hu : RefsOk W u) (hfv : FreshViewOrInert b h u) :
    (fieldsOf u).lookup arraySpineKey = none := by
  rcases hfv with ⟨_, hbuf, _⟩ | ⟨hfs, _⟩
  · cases hv : u with
    | objAt fs cd oid =>
      rw [hv] at hbuf hu
      cases cd with
      | view sp f m =>
        have hsr := hu (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
        exact Option.isNone_iff_eq_none.mp hsr.1
      | _ => simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
    | _ => rfl
  · simp [hfs]

theorem FreshViewOrInert.no_old_spine {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {u : Val} {l : Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hu : RefsOk W u) (hfv : FreshViewOrInert initial.length h u)
    (hlt : l < initial.length) :
    (HeapKnowledge.elementsOf u == some l) = false := by
  rcases hfv with ⟨b, hbuf, hge⟩ | ⟨hfs, hds⟩
  · cases hv : u with
    | objAt fs cd oid =>
      rw [hv] at hbuf hu
      cases cd with
      | view sp f m =>
        have hsr := hu (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
        have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hsr.1
        simp only [HeapKnowledge.elementsOf, hnone]
        cases hEq : (some sp == some l) with
        | false => rfl
        | true =>
          have hspl : sp = l := Option.some.inj (beq_iff_eq.mp hEq)
          subst hspl
          simp only [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
          cases hg : h[sp]? with
          | none => rw [hg] at hbuf; cases hbuf
          | some w =>
            rw [hg] at hbuf
            cases w with
            | viewSpine f' b' cs =>
              simp only [Option.some.injEq] at hbuf; subst hbuf
              obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt hg
              have hblt := HeapOk.view_buf_lt hok₀ hg₀
              omega
            | _ => cases hbuf
      | _ => simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
    | _ => rw [hv] at hbuf; simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
  · cases hv : u with
    | objAt fs cd oid =>
      rw [hv] at hfs hds
      simp only [fieldsOf] at hfs; subst hfs
      cases cd with
      | view _ _ _ => simp [HeapKnowledge.descriptorSpine] at hds
      | _ => simp [HeapKnowledge.elementsOf, List.lookup]
    | _ => simp [HeapKnowledge.elementsOf]

/-- Under a positive-level admissible view world, every element cell of a
freshly allocated view lies at or above its backing buffer `buf ≥ b`, so
`FreshViewOrInert b h u` implies `FreshCells b h u` on every heap without
needing spine-preservation across intervening calls. -/
theorem FreshViewOrInert.freshCells {n b : Nat} {W : WorldT n} {h : Heap} {u : Val}
    (hpos : 0 < n) (hW : WorldAdm W) (hok : HeapOk n W h) (hru : RefsOk W u)
    (hf : FreshViewOrInert b h u) : FreshCells b h u := by
  rcases hf with ⟨buf, hbuf, hge⟩ | ⟨hfs, hds⟩
  · cases hu : u with
    | objAt fs cd oid =>
      rw [hu] at hbuf hru
      cases cd with
      | view sp f m =>
        simp only [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
        cases hg : h[sp]? with
        | none => rw [hg] at hbuf; cases hbuf
        | some w =>
          rw [hg] at hbuf
          cases w with
          | viewSpine f' b' cs =>
            simp only [Option.some.injEq] at hbuf; subst hbuf
            have hsr := hru (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
            have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hsr.1
            obtain ⟨bv', ov, hrole⟩ := hsr.2
            obtain ⟨ctr, hlkW, hcan⟩ := hW.view sp f m bv' ov hrole
            obtain ⟨v0, hv0, hmeets⟩ := hok.1.2 sp ctr hlkW
            rw [hg] at hv0; cases hv0
            obtain ⟨cs', hveq, _, hcells⟩ :=
              (hcan 0 hpos (trunc 0 (Nat.zero_le n) W) (.viewSpine f' b' cs)).mp (hmeets 0 hpos)
            cases hveq
            intro c hmem
            simp only [spineCells, fieldsOf, hnone, HeapKnowledge.descriptorSpine, entriesAt, hg,
              Option.bind_some, spineEntries, Option.getD_some, List.nil_append, List.mem_map,
              Option.some.injEq] at hmem
            obtain ⟨c', hc', rfl⟩ := hmem
            exact Nat.le_trans hge (hcells c' hc').2
          | _ => cases hbuf
      | _ => simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
    | _ => rw [hu] at hbuf; simp [HeapKnowledge.viewBufferOf, HeapKnowledge.descriptorSpine] at hbuf
  · intro c hc; simp [spineCells, hfs, hds, entriesAt] at hc

/-- Whether a concrete step-heap region `r` is provably disjoint from an
entry-heap `EffectRegion` `R` using only role invariants (which `RolesPreserved`
transports from `W₀` to `W`). -/
def disjointBaseCross (r : Region) : EffectRegion → Bool
  | .base b => (r.bound.inter b.bound).isEmpty || r.keysApart b
  | .reach x acc => (EffectRegion.reach x acc).disjointBase r
  | .modState => false
  | .fields => (r.bound.inter KindSet.fieldsAndCells).isEmpty

theorem disjointBaseCross_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {wp : WorldPreds} {entry σ : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W) (hwp : wp.FieldOk W₀)
    {r : Region} {R : EffectRegion} (hwf : R.wf = true)
    (hd : disjointBaseCross r R = true) {l : Nat}
    (hlt₀ : l < initial.length) (hlt : l < h.length)
    (hr : r.mem σ h l = true) (hR : R.mem wp entry initial l = true) : False := by
  cases R with
  | base b =>
    simp only [disjointBaseCross, Bool.or_eq_true] at hd
    rcases hd with hbd | hkd
    · obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
      obtain ⟨role₀, hrole₀, hk2⟩ := Region.bound_sound hok₀ hρ₀ b hlt₀ (by simpa [EffectRegion.mem] using hR)
      have hrole' := hroles l role₀ hrole₀
      rw [hrole'] at hrole; cases hrole
      have := KindSet.inter_isEmpty hbd hk1
      rw [hk2] at this; cases this
    · unfold Region.keysApart at hkd
      split at hkd
      · rename_i a c ha hc
        obtain ⟨role, hrole, hk1⟩ := Region.key_sound hok hσ r ha hr
        obtain ⟨role₀, hrole₀, hk2⟩ := Region.key_sound hok₀ hρ₀ b hc (by simpa [EffectRegion.mem] using hR)
        have hrole' := hroles l role₀ hrole₀
        rw [hrole'] at hrole; cases hrole
        rw [hk1] at hk2; cases hk2
        simp at hkd
      · cases hkd
  | reach x acc =>
    obtain ⟨-, role₀, hrole₀, hk₀, hkey₀⟩ := reachMem_role hok₀ hρ₀ hwf hR
    have hroleW : roleAt W l = some role₀ := hroles l role₀ hrole₀
    simp only [disjointBaseCross, EffectRegion.disjointBase, regionDisjointReach, Bool.or_eq_true] at hd
    rcases hd with hbd | hkd
    · obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
      rw [hroleW] at hrole; cases hrole
      have := KindSet.inter_isEmpty hbd hk1
      rw [hk₀] at this; cases this
    · cases hk : r.key? with
      | none => rw [hk] at hkd; cases hkd
      | some a =>
        rw [hk] at hkd
        obtain ⟨role, hrole, hrk⟩ := Region.key_sound hok hσ r hk hr
        rw [hroleW] at hrole; cases hrole
        obtain ⟨f₁, hf₁, hfeq⟩ := hkey₀ a hrk
        subst hfeq
        simp only [Bool.not_eq_true'] at hkd
        have hc : (AccPath.allKeys acc).contains f₁ = true := List.contains_iff_mem.mpr hf₁
        rw [hc] at hkd; cases hkd
  | modState => simp [disjointBaseCross] at hd
  | fields =>
    obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
    obtain ⟨role₀, hrole₀, hk₀⟩ := isFieldLoc_role (hwp l hR)
    have hrole' := hroles l role₀ hrole₀
    rw [hrole'] at hrole; cases hrole
    have := KindSet.inter_isEmpty hd hk1
    rw [hk₀] at this; cases this

/-! ## Checking a step's footprint against `EffectSpec` -/

/-- Collapse empty-path regions (`path x [] k`, `pathFields x []`, `pathCells x []`)
to their direct equivalents so `EffectRegion.sub` matches rebased regions against
direct spec entries regardless of which form each side uses. -/
def normalizeRegion : Region → Region
  | .path x [] k => .field x k
  | .pathFields x [] => .fields x
  | .pathCells x [] => .cells x
  | r => r

def normalizeEffectRegion : EffectRegion → EffectRegion
  | .base r => .base (normalizeRegion r)
  | r => r

private theorem normalizeRegion_mem (ρ : Env) (h : Heap) (r : Region) (l : Nat) :
    (normalizeRegion r).mem ρ h l = r.mem ρ h l := by
  cases r with
  | path x p k => cases p <;> simp [normalizeRegion, Region.mem, HeapKnowledge.readPath]
  | pathFields x p => cases p <;> simp [normalizeRegion, Region.mem, HeapKnowledge.readPath]
  | pathCells x p => cases p <;> simp [normalizeRegion, Region.mem, HeapKnowledge.readPath]
  | _ => rfl

private theorem normalizeEffectRegion_mem (wp : WorldPreds) (ρ : Env) (h : Heap) (R : EffectRegion) (l : Nat) :
    (normalizeEffectRegion R).mem wp ρ h l = R.mem wp ρ h l := by
  cases R with
  | base r =>
    simp only [normalizeEffectRegion, EffectRegion.mem]
    exact normalizeRegion_mem ρ h r l
  | reach _ _ | modState | fields => rfl

/-- Syntactic `EffectRegion` inclusion extended with non-spine field regions
inside `.base .allFields` and `.fields` (sound under `HeapOk` + `RootsOk`). -/
def effectRegionSubHeap (r₁ r₂ : EffectRegion) : Bool :=
  EffectRegion.sub r₁ r₂ ||
  match r₁, r₂ with
  | .base r, .base .allFields => r.isNonSpineField
  | .base r, .fields => r.isNonSpineField
  | _, _ => false

private theorem nonSpineField_isFieldLoc {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {r : Region} (hnf : r.isNonSpineField = true) {l : Nat} (hlt₀ : l < initial.length)
    (hm : r.mem entry initial l = true) : isFieldLoc W₀ l = true := by
  obtain ⟨role, hrole, hbound⟩ := Region.bound_sound hok₀ hρ₀ r hlt₀ hm
  have hfc : KindSet.fieldsAndCells.contains role.kind = true := by
    cases r with
    | field _ k | path _ _ k =>
      have hk : k ≠ arraySpineKey := by simpa [Region.isNonSpineField] using hnf
      simpa [Region.bound, Footprints.slotBound, hk] using hbound
    | fields _ | pathFields _ _ =>
      simpa [Region.bound] using hbound
    | _ => simp [Region.isNonSpineField] at hnf
  unfold isFieldLoc
  rw [hrole]
  cases hb : role.base with
  | spine sf =>
    cases sf <;> simp [hb, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells] at hfc
  | _ =>
    simp [hb, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells] at hfc ⊢

private theorem nonSpineField_mem_allFields {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {r : Region} (hnf : r.isNonSpineField = true) {l : Nat} (hlt₀ : l < initial.length)
    (hm : r.mem entry initial l = true) : Region.allFields.mem entry initial l = true := by
  have hcls : ClassOk intrinsicClasses entry initial := intrinsicClasses_ok hok₀ hρ₀
  have hcats : r.cats = .values := by
    cases r with
    | field _ k | path _ _ k =>
      have hk : k ≠ arraySpineKey := by simpa [Region.isNonSpineField] using hnf
      simp [Region.cats, keyClass, hk]
    | fields _ | pathFields _ _ => rfl
    | _ => simp [Region.isNonSpineField] at hnf
  have hcv : (Region.cls .values).mem entry initial l = true := hcls r .values l (by simp [intrinsicClasses, hcats]) hm hlt₀
  have hns : isSpineCell initial l = false := by
    cases hsp : isSpineCell initial l with
    | false => rfl
    | true =>
      obtain ⟨role, hrole, hbound⟩ := Region.bound_sound hok₀ hρ₀ r hlt₀ hm
      obtain ⟨o, helem⟩ := Footprints.HeapOk.isSpineCell_role hok₀ hsp
      rw [helem] at hrole; cases hrole
      have hne : r.bound.contains (Role.owned o .elem).kind = false := by
        cases r with
        | field _ k | path _ _ k =>
          have hk : k ≠ arraySpineKey := by simpa [Region.isNonSpineField] using hnf
          simp [Region.bound, Footprints.slotBound, hk, Role.kind, Role.owned, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells]
        | fields _ | pathFields _ _ => rfl
        | _ => simp [Region.isNonSpineField] at hnf
      rw [hne] at hbound; cases hbound
  obtain ⟨v, hv⟩ : ∃ v, initial[l]? = some v := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
  simpa [Region.mem, hv, Selector.selects_values] using hcv

private theorem effectRegionSubHeap_sound {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap}
    {wp : WorldPreds} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwpEq : ∀ l < initial.length, wp.fieldLoc l = isFieldLoc W₀ l)
    {r₁ r₂ : EffectRegion} (hsub : effectRegionSubHeap r₁ r₂ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : r₁.mem wp entry initial l = true) :
    r₂.mem wp entry initial l = true := by
  simp only [effectRegionSubHeap, Bool.or_eq_true] at hsub
  rcases hsub with hs | hnf
  · exact EffectRegion.sub_sound (intrinsicClasses_ok hok₀ hρ₀) hs hlt₀ hm
  · cases r₁ with
    | base r =>
      cases r₂ with
      | base r' =>
        cases r' with
        | allFields =>
          exact nonSpineField_mem_allFields hok₀ hρ₀ hnf hlt₀ (by simpa [EffectRegion.mem] using hm)
        | _ => cases hnf
      | fields =>
        have hf := nonSpineField_isFieldLoc hok₀ hρ₀ hnf hlt₀ (by simpa [EffectRegion.mem] using hm)
        simp [EffectRegion.mem, hwpEq l hlt₀, hf]
      | _ => cases hnf
    | _ => cases hnf

/-- Sufficient inclusion check between `EffectSpec`s using `effectRegionSubHeap`. -/
def specCoversHeap (s₁ s₂ : CallEffects.EffectSpec) : Bool :=
  s₁ == s₂ ||
  ((s₁.entries.all fun (r₁, c₁) =>
      s₂.entries.any (fun (r₂, c₂) => effectRegionSubHeap r₁ r₂ && c₁.le c₂) ||
      (c₁.le s₂.dflt && s₂.entries.all fun (r₂, c₂) => c₁.le c₂ || r₁.disjoint r₂)) &&
   s₁.dflt.le s₂.dflt &&
   s₂.entries.all fun (r₂, c₂) =>
      s₁.dflt.le c₂ || s₁.entries.any fun (r₁, _) => effectRegionSubHeap r₂ r₁)

/-- Whether an entry-heap region `r` at change `δ` is permitted by `spec`. -/
def entryRegionFitsSpec (spec : CallEffects.EffectSpec) (r : Region) (δ : Change) : Bool :=
  δ == .keep ||
  spec.entries.any (fun e => δ.le e.2 && effectRegionSubHeap (.base (normalizeRegion r)) (normalizeEffectRegion e.1)) ||
  (δ.le spec.dflt && spec.entries.all fun e => δ.le e.2 || e.1.disjointBase r)

theorem entryRegionFitsSpec_sound {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {wp : WorldPreds} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W₀ l)
    {spec : CallEffects.EffectSpec} (hwf : spec.wf = true)
    {r : Region} {δ : Change} (hfit : entryRegionFitsSpec spec r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : r.mem entry initial l = true) :
    δ.le (spec.bnd wp entry initial l) = true := by
  have hwp : wp.FieldOk W₀ := fun m h => by rwa [← hwpEq m]
  simp only [entryRegionFitsSpec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.any_eq_true] at hfit
  rcases hfit with (rfl | ⟨e₀, he₀, hle₀, hsub₀⟩) | ⟨hdflt, hall⟩
  · cases spec.bnd wp entry initial l <;> rfl
  · have hmn : (EffectRegion.base (normalizeRegion r)).mem wp entry initial l = true := by
      simpa [EffectRegion.mem, normalizeRegion_mem] using hm
    have hme₀ : e₀.1.mem wp entry initial l = true := by
      rw [← normalizeEffectRegion_mem]
      exact effectRegionSubHeap_sound hok₀ hρ₀ (fun m _ => hwpEq m) hsub₀ hlt₀ hmn
    have hmem_c : e₀.2 ∈ spec.cov wp entry initial l :=
      List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, hme₀⟩, rfl⟩
    unfold EffectSpec.bnd
    cases hc : spec.cov wp entry initial l with
    | nil => rw [hc] at hmem_c; cases hmem_c
    | cons x xs =>
      rw [hc] at hmem_c
      exact change_le_trans_local hle₀ (maxChanges_ge_mem hmem_c)
  · have hcov : ∀ c ∈ spec.cov wp entry initial l, δ.le c = true := by
      intro c hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem wp entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := List.all_eq_true.mp hall (R, c) he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · have hwfE : R.wf = true := List.all_eq_true.mp hwf (R, c) he
        exact False.elim (EffectRegion.disjointBase_sound hok₀ hρ₀ hρ₀ hwp hwfE hdisj hlt₀ hm hme)
    unfold EffectSpec.bnd
    cases hc : spec.cov wp entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hx : δ.le x = true := hcov x (by rw [hc]; exact .head _)
      exact change_le_trans_local hx (maxChanges_ge_mem (cs := x :: xs) (.head _))

/-- Rebase a step-heap region into entry-heap regions, additionally rebasing
`.viewBuffer s p` along `ev.path s p` into `.viewBuffer x q` when linked. -/
def rebaseForSpec (ev : RebaseEvidence) : Region → List Region
  | .viewBuffer s p =>
    match ev.path s p with
    | some (x, q) => [.viewBuffer x q]
    | none => [.cls .views]
  | r => rebase ev r

/-- Whether a step-heap region `r` at change `δ` fits inside `spec`, either by
cross-world role disjointness against `spec.dflt` or by rebasing `r` via `ev`
into entry-heap regions covered by `spec`. -/
def stepRegionFitsSpec (spec : CallEffects.EffectSpec) (ev : RebaseEvidence)
    (r : Region) (δ : Change) : Bool :=
  δ == .keep ||
  (δ.le spec.dflt && spec.entries.all fun e => δ.le e.2 || disjointBaseCross r e.1) ||
  (rebaseForSpec ev r).all fun r' => entryRegionFitsSpec spec r' δ

def stepFrameFitsSpec (spec : CallEffects.EffectSpec) (ev : RebaseEvidence) (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => stepRegionFitsSpec spec ev r δ

/-- Pointwise bound entailment for `stepRegionFitsSpec`. -/
theorem stepRegionFitsSpec_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {wp : WorldPreds} {entry σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {r : Region} {δ : Change}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W) (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W₀ l)
    (hwf : spec.wf = true)
    (hprior : spec.Holds wp entry initial h)
    (hreb : RebaseOk ev σ entry initial h)
    (hrf : stepRegionFitsSpec spec ev r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) :
    δ.le (spec.bnd wp entry initial l) = true := by
  have hwp : wp.FieldOk W₀ := fun m h => by rwa [← hwpEq m]
  have hlt : l < h.length := Nat.lt_of_lt_of_le hlt₀ hprior.1
  obtain ⟨v, hv⟩ : ∃ v, initial[l]? = some v := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
  obtain ⟨u, hu⟩ : ∃ u, h[l]? = some u := ⟨h[l]'hlt, List.getElem?_eq_getElem hlt⟩
  simp only [stepRegionFitsSpec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrf
  rcases hrf with (rfl | ⟨hdflt, hall⟩) | hrebs
  · cases spec.bnd wp entry initial l <;> rfl
  · have hcov : ∀ c ∈ spec.cov wp entry initial l, δ.le c = true := by
      intro c hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem wp entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := List.all_eq_true.mp hall (R, c) he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · have hwfE : R.wf = true := List.all_eq_true.mp hwf (R, c) he
        exact False.elim (disjointBaseCross_sound hok₀ hρ₀ hok hσ hroles hwp hwfE hdisj hlt₀ hlt hrm hme)
    unfold EffectSpec.bnd
    cases hc : spec.cov wp entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hx : δ.le x = true := hcov x (by rw [hc]; exact .head _)
      exact change_le_trans_local hx (maxChanges_ge_mem (cs := x :: xs) (.head _))
  · by_cases hany : spec.bnd wp entry initial l = .any
    · rw [hany]; cases δ <;> rfl
    · have hcat_eq : contentsCategory u = contentsCategory v := by
        obtain ⟨u', hu', hbu⟩ := hprior.2 l v hv
        rw [hu] at hu'; cases hu'
        cases hb : spec.bnd wp entry initial l with
        | any => exact absurd hb hany
        | keep => rw [hb] at hbu; cases hbu; rfl
        | init =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨hnv, hnu⟩
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [nullish, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
        | scalar =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨_, hvna, huna⟩
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [isArr, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
        | extend =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨_, hvna, huna⟩ | ⟨xs, extra, rfl, rfl, -⟩
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [isArr, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
          · rfl
        | grow =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨xs, ys, rfl, rfl, -⟩ | ⟨_, hvna, huna⟩ | ⟨f, buf, xs, ys, rfl, rfl, -⟩
          · rfl
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [isArr, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
          · rfl
      have hcls_at : ∀ c : Selector, (Region.cls c).mem σ h l = true → (Region.cls c).mem entry initial l = true := by
        intro c hcm
        simp only [Region.mem, hu, hv, Selector.selects] at hcm ⊢
        rwa [← hcat_eq]
      have hcats_at : (Region.cls r.cats).mem entry initial l = true := by
        apply hcls_at
        have hc := hreb.categories r r.cats l rfl hrm hlt
        simpa [Region.mem] using hc
      -- Now show `∃ r' ∈ rebaseForSpec ev r, r'.mem entry initial l = true`!
      have hex : ∃ r' ∈ rebaseForSpec ev r, r'.mem entry initial l = true := by
          cases r with
          | viewBuffer s p =>
            cases he : ev.path s p with
            | none => exact ⟨.cls .views, by simp [rebaseForSpec, he], by simpa [Region.cats] using hcats_at⟩
            | some xq =>
              obtain ⟨x, q⟩ := xq
              refine ⟨.viewBuffer x q, by simp [rebaseForSpec, he], ?_⟩
              simp only [Region.mem] at hrm ⊢
              cases hrp : HeapKnowledge.readPath h (σ s) p with
              | none => rw [hrp] at hrm; cases hrm
              | some v0 =>
                rw [hrp, Option.bind_some] at hrm
                have hrp0 := hreb.path he hrp
                rw [hrp0, Option.bind_some]
                have hv0 : RefsOk W₀ v0 := readPath_refsOk_local hok₀ (hρ₀ x) hrp0
                rw [viewBufferOf_of_rolesPreserved hok₀ hok hroles hv0] at hrm
                cases hvb : HeapKnowledge.viewBufferOf initial v0 with
                | none => rw [hvb] at hrm; cases hrm
                | some b =>
                  simp only [hvb] at hrm ⊢
                  cases hg : h[l]? with
                  | none => rw [hg] at hrm; cases hrm
                  | some w =>
                    rw [hg] at hrm
                    cases w with
                    | viewSpine f b' cs =>
                      simp only [beq_iff_eq] at hrm; subst hrm
                      obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt₀ hg
                      simp [hg₀]
                    | _ => cases hrm
          | cls c => exact ⟨.cls c, by simp [rebaseForSpec, rebase], hcls_at c (by simpa [Region.mem] using hrm)⟩
          | all => exact ⟨.all, by simp [rebaseForSpec, rebase], by simpa [Region.mem] using hlt₀⟩
          | allFields =>
            cases hsp : ev.spinesExtendOnly with
            | false =>
              exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hsp], by simpa [Region.cats] using hcats_at⟩
            | true =>
              refine ⟨.allFields, by simp [rebaseForSpec, rebase, hsp], ?_⟩
              simp only [Region.mem, hu, hv, Bool.and_eq_true, Bool.not_eq_true'] at hrm ⊢
              have hia : isArr v = false := by
                cases hv' : v <;> cases hu' : u <;> simp_all [contentsCategory, isArr]
              refine ⟨hia, ?_⟩
              cases hisp : isSpineCell initial l with
              | false => rfl
              | true =>
                have := hreb.preserveSpineCells hsp l hlt₀ hisp
                rw [this] at hrm; cases hrm.2
          | field s k =>
            by_cases hfp : ev.freshPath s [] k = true
            · have := hreb.fresh_path hfp (by simpa using hrm); omega
            · simp only [Bool.not_eq_true] at hfp
              by_cases hw : (k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.field s k)) = true
              · simp only [Bool.and_eq_true, bne_iff_ne] at hw
                have hns := hreb.nonSpineField hw.1.2 (.field s k) l (by simp [Region.isNonSpineField, hw.1.1]) hrm hlt₀
                have hcv : (Region.cls .values).mem entry initial l = true := by
                  have hcats : (Region.field s k).cats = .values := by simp [Region.cats, keyClass, hw.1.1]
                  rwa [hcats] at hcats_at
                refine ⟨.allFields, by simp [rebaseForSpec, rebase, hfp, hw.1.1, hw.1.2, hw.2], ?_⟩
                simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                simpa [Region.mem, hv, Selector.selects_values] using hcv
              · simp only [Bool.not_eq_true] at hw
                cases he : ev.path s [] with
                | some xq =>
                  obtain ⟨x, q⟩ := xq
                  refine ⟨.path x q k, by simp [rebaseForSpec, rebase, hfp, hw, he], ?_⟩
                  simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                  simpa [Region.mem] using hrm
                | none =>
                  by_cases hka : k == arraySpineKey
                  · have hkeq : k = arraySpineKey := beq_iff_eq.mp hka
                    cases ho : ev.orFreshPath s with
                    | none =>
                      exact ⟨.cls (keyClass k), by simp [rebaseForSpec, rebase, hfp, hw, he, hka, ho], by simpa [Region.cats] using hcats_at⟩
                    | some xq =>
                      obtain ⟨x, q⟩ := xq
                      rcases hreb.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
                      · refine ⟨.path x q k, by simp [rebaseForSpec, rebase, hfp, hw, he, hka, ho], ?_⟩
                        simp only [Region.mem, hrp]; simpa [Region.mem] using hrm
                      · have := hfsp l (by simpa [Region.mem, hkeq] using hrm); omega
                  · have hkf : (k == arraySpineKey) = false := Bool.eq_false_iff.mpr hka
                    have hne : k ≠ arraySpineKey := fun h => hka (beq_iff_eq.mpr h)
                    cases ha : ev.allFieldsOk with
                    | true =>
                      have hns := hreb.nonSpineField ha (.field s k) l (by simp [Region.isNonSpineField, hne]) hrm hlt₀
                      have hcv : (Region.cls .values).mem entry initial l = true := by
                        have hcats : (Region.field s k).cats = .values := by simp [Region.cats, keyClass, hne]
                        rwa [hcats] at hcats_at
                      refine ⟨.allFields, by simp [rebaseForSpec, rebase, hfp, he, hkf, ha], ?_⟩
                      simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                      simpa [Region.mem, hv, Selector.selects_values] using hcv
                    | false =>
                      exact ⟨.cls (keyClass k), by simp [rebaseForSpec, rebase, hfp, he, hkf, ha], by simpa [Region.cats] using hcats_at⟩
          | fields s =>
            by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.fields s)) = true
            · simp only [Bool.and_eq_true] at hw
              have hns := hreb.nonSpineField hw.1 (.fields s) l rfl hrm hlt₀
              refine ⟨.allFields, by simp [rebaseForSpec, rebase, hw.1, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s [] with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.pathFields x q, by simp [rebaseForSpec, rebase, hw, he], ?_⟩
                simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                simpa [Region.mem] using hrm
              | none =>
                cases ha : ev.allFieldsOk with
                | true =>
                  have hns := hreb.nonSpineField ha (.fields s) l rfl hrm hlt₀
                  refine ⟨.allFields, by simp [rebaseForSpec, rebase, he, ha], ?_⟩
                  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                  simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, he, ha], by simpa [Region.cats] using hcats_at⟩
          | path s p k =>
            have hfp : ev.freshPath s p k = false := by
              cases hfs : ev.freshPath s p k
              · rfl
              · have := hreb.fresh_path hfs hrm; omega
            by_cases hw : (k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.path s p k)) = true
            · simp only [Bool.and_eq_true, bne_iff_ne] at hw
              have hns := hreb.nonSpineField hw.1.2 (.path s p k) l (by simp [Region.isNonSpineField, hw.1.1]) hrm hlt₀
              have hcv : (Region.cls .values).mem entry initial l = true := by
                have hcats : (Region.path s p k).cats = .values := by simp [Region.cats, keyClass, hw.1.1]
                rwa [hcats] at hcats_at
              refine ⟨.allFields, by simp [rebaseForSpec, rebase, hfp, hw.1.1, hw.1.2, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.mem, hv, Selector.selects_values] using hcv
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.path x q k, by simp [rebaseForSpec, rebase, hfp, hw, he], ?_⟩
                simp only [Region.mem] at hrm ⊢
                split at hrm
                · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
                · cases hrm
              | none =>
                by_cases hpka : (p.isEmpty && (k == arraySpineKey)) = true
                · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hpka
                  obtain ⟨rfl, rfl⟩ := hpka
                  cases ho : ev.orFreshPath s with
                  | none =>
                    exact ⟨.cls (keyClass arraySpineKey), by simp [rebaseForSpec, rebase, hfp, he, ho], by simpa [Region.cats] using hcats_at⟩
                  | some xq =>
                    obtain ⟨x, q⟩ := xq
                    rcases hreb.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
                    · refine ⟨.path x q arraySpineKey, by simp [rebaseForSpec, rebase, hfp, he, ho], ?_⟩
                      simp only [Region.mem, hrp]; simpa [Region.mem, HeapKnowledge.readPath] using hrm
                    · have := hfsp l (by simpa [Region.mem, HeapKnowledge.readPath] using hrm); omega
                · have hpf : (p.isEmpty && (k == arraySpineKey)) = false := Bool.eq_false_iff.mpr hpka
                  by_cases ha : (k != arraySpineKey && ev.allFieldsOk) = true
                  · simp only [Bool.and_eq_true, bne_iff_ne] at ha
                    have hns := hreb.nonSpineField ha.2 (.path s p k) l (by simp [Region.isNonSpineField, ha.1]) hrm hlt₀
                    have hcv : (Region.cls .values).mem entry initial l = true := by
                      have hcats : (Region.path s p k).cats = .values := by simp [Region.cats, keyClass, ha.1]
                      rwa [hcats] at hcats_at
                    refine ⟨.allFields, by simp [rebaseForSpec, rebase, hfp, he, hpf, ha.1, ha.2], ?_⟩
                    simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                    simpa [Region.mem, hv, Selector.selects_values] using hcv
                  · simp only [Bool.not_eq_true] at ha
                    exact ⟨.cls (keyClass k), by simp [rebaseForSpec, rebase, hfp, he, hpf, ha], by simpa [Region.cats] using hcats_at⟩
          | pathFields s p =>
            by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.pathFields s p)) = true
            · simp only [Bool.and_eq_true] at hw
              have hns := hreb.nonSpineField hw.1 (.pathFields s p) l rfl hrm hlt₀
              refine ⟨.allFields, by simp [rebaseForSpec, rebase, hw.1, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.pathFields x q, by simp [rebaseForSpec, rebase, hw, he], ?_⟩
                simp only [Region.mem] at hrm ⊢
                split at hrm
                · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
                · cases hrm
              | none =>
                cases ha : ev.allFieldsOk with
                | true =>
                  have hns := hreb.nonSpineField ha (.pathFields s p) l rfl hrm hlt₀
                  refine ⟨.allFields, by simp [rebaseForSpec, rebase, he, ha], ?_⟩
                  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                  simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, he, ha], by simpa [Region.cats] using hcats_at⟩
          | cells s =>
            by_cases hfc : ev.freshCells s [] = true
            · have := hreb.freshCells s [] hfc (σ s) rfl l (by simpa [Region.mem] using hrm); omega
            · simp only [Bool.not_eq_true] at hfc
              cases he : ev.path s [] with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                cases hcf : ev.cellsFrom s [] with
                | true =>
                  refine ⟨.pathCells x q, by simp [rebaseForSpec, rebase, hfc, he, hcf], ?_⟩
                  have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem] using hrm
                  have hcf' := hreb.cellsFrom s [] hcf (σ s) rfl l hmemc hlt₀
                  simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                  exact decide_eq_true hcf'
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, hcf], by simpa [Region.cats] using hcats_at⟩
              | none =>
                cases ho : ev.orFreshPath s with
                | none =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, ho], by simpa [Region.cats] using hcats_at⟩
                | some xq =>
                  obtain ⟨x, q⟩ := xq
                  have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem] using hrm
                  rcases hreb.orFreshPath s x q ho with ⟨hrp, hcf'⟩ | ⟨-, hfc'⟩
                  · refine ⟨.pathCells x q, by simp [rebaseForSpec, rebase, hfc, he, ho], ?_⟩
                    simp only [Region.mem, hrp]
                    exact decide_eq_true (hcf' l hmemc hlt₀)
                  · have := hfc' l hmemc; omega
          | pathCells s p =>
            by_cases hfc : ev.freshCells s p = true
            · simp only [Region.mem] at hrm
              split at hrm
              · rename_i v0 hv0
                have := hreb.freshCells s p hfc v0 hv0 l (by simpa using hrm); omega
              · cases hrm
            · simp only [Bool.not_eq_true] at hfc
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                cases hcf : ev.cellsFrom s p with
                | true =>
                  refine ⟨.pathCells x q, by simp [rebaseForSpec, rebase, hfc, he, hcf], ?_⟩
                  simp only [Region.mem] at hrm ⊢
                  split at hrm
                  · rename_i v0 hv0
                    rw [hreb.path he hv0]
                    exact decide_eq_true (hreb.cellsFrom s p hcf v0 hv0 l (by simpa using hrm) hlt₀)
                  · cases hrm
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, hcf], by simpa [Region.cats] using hcats_at⟩
              | none =>
                cases hp0 : p.isEmpty with
                | true =>
                  have hp_nil : p = [] := List.isEmpty_iff.mp hp0
                  subst hp_nil
                  cases ho : ev.orFreshPath s with
                  | none =>
                    exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, ho], by simpa [Region.cats] using hcats_at⟩
                  | some xq =>
                    obtain ⟨x, q⟩ := xq
                    have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem, HeapKnowledge.readPath] using hrm
                    rcases hreb.orFreshPath s x q ho with ⟨hrp, hcf'⟩ | ⟨-, hfc'⟩
                    · refine ⟨.pathCells x q, by simp [rebaseForSpec, rebase, hfc, he, ho], ?_⟩
                      simp only [Region.mem, hrp]
                      exact decide_eq_true (hcf' l hmemc hlt₀)
                    · have := hfc' l hmemc; omega
                | false =>
                  exact ⟨.cls .values, by simp [rebaseForSpec, rebase, hfc, he, hp0], by simpa [Region.cats] using hcats_at⟩
          | spine s p =>
            cases he : ev.path s p with
            | some xq =>
              obtain ⟨x, q⟩ := xq
              refine ⟨.spine x q, by simp [rebaseForSpec, rebase, he], ?_⟩
              simp only [Region.mem] at hrm ⊢
              split at hrm
              · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
              · cases hrm
            | none =>
              exact ⟨.cls .spines, by simp [rebaseForSpec, rebase, he], by simpa [Region.cats] using hcats_at⟩
          | elemSpines s p =>
            exact ⟨.cls .arrays, by simp [rebaseForSpec, rebase], by simpa [Region.cats] using hcats_at⟩
      obtain ⟨r', hr'm, hr'mem⟩ := hex
      exact entryRegionFitsSpec_sound hok₀ hρ₀ hwpEq hwf (List.all_eq_true.mp hrebs r' hr'm) hlt₀ hr'mem

/-- **Soundness of `stepFrameFitsSpec`**: if `spec.Holds wp entry initial h` and a
step satisfies `Post Φ σ h h'` with valid rebasing evidence `ev` and preserved
roles `RolesPreserved W₀ W`, then `spec.Holds wp entry initial h'`. -/
theorem stepFrameFitsSpec_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h h' : Heap} {wp : WorldPreds} {entry σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {Φ : Footprint}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W) (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W₀ l)
    (hwf : spec.wf = true)
    (hprior : spec.Holds wp entry initial h)
    (hstep : Post Φ σ h h')
    (hreb : RebaseOk ev σ entry initial h)
    (hfit : stepFrameFitsSpec spec ev Φ = true) :
    spec.Holds wp entry initial h' :=
  EffectSpec.compose_step hprior hstep fun ⟨r, δ⟩ hmem _ hlt₀ hrm =>
    stepRegionFitsSpec_le hok₀ hρ₀ hok hσ hroles hwpEq hwf hprior hreb (List.all_eq_true.mp hfit (r, δ) hmem) hlt₀ hrm

/-- Whether `spec` has a `.modState` entry permitting change `δ`. -/
def specAllowsModState (spec : CallEffects.EffectSpec) (δ : Change) : Bool :=
  spec.entries.any fun (R, c) => R == .modState && δ.le c

/-- Whether `spec` has a `.fields` entry permitting change `δ`. -/
def specAllowsFields (spec : CallEffects.EffectSpec) (δ : Change) : Bool :=
  spec.entries.any fun (R, c) => R == .fields && δ.le c

/-- Whether a step-heap region `r` at change `δ` writes only to object fields /
closure cells (`r.isNonSpineField`) and `spec` permits `δ` on `.fields`. -/
def stepRegionFitsFields (spec : CallEffects.EffectSpec) (r : Region) (δ : Change) : Bool :=
  specAllowsFields spec δ && r.isNonSpineField

/-- Whether a step-heap region `r` at change `δ` writes only to a module-confined
or fresh slot (`pre.modOwned` for own fields, `pre.modOwnedArr` for array spines
and element cells) and `spec` permits `δ` on `.modState`. -/
def stepRegionFitsMod (spec : CallEffects.EffectSpec) (slotOf : Nat → Option Nat)
    (pre : SpecNode) (r : Region) (δ : Change) : Bool :=
  specAllowsModState spec δ &&
  match r with
  | .field p _ | .fields p | .path p [] _ | .pathFields p [] =>
    (slotOf p).any pre.modOwned.contains
  | .spine p [] | .cells p | .pathCells p [] =>
    (slotOf p).any pre.modOwnedArr.contains
  | .viewBuffer p [] =>
    (slotOf p).any pre.modOwnedView.contains
  | _ => false

/-- Whether a step-heap region `r` writes only own fields of a freshly allocated
object (`pre.freshObj`) or a freshly allocated typed-array view buffer
(`pre.freshView`), whose locations all lie at or above `initial.length`. -/
def stepRegionFreshObj (slotOf : Nat → Option Nat) (pre : SpecNode) (r : Region) : Bool :=
  match r with
  | .field p _ | .fields p | .path p [] _ | .pathFields p [] =>
    (slotOf p).any pre.freshObj.contains
  | .viewBuffer p [] =>
    (slotOf p).any fun s => pre.freshView.contains (s, [])
  | _ => false

/-- Whether every entry of `Φ` fits `spec` either via `stepRegionFreshObj`
(fresh local object, vacuous below `initial.length`), `stepRegionFitsMod`
(module-confined / fresh target covered by `.modState`), `stepRegionFitsFields`
(non-spine field region covered by `.fields`), or `stepRegionFitsSpec`. -/
def stepFrameFitsSpecMod (spec : CallEffects.EffectSpec) (ev : RebaseEvidence)
    (slotOf : Nat → Option Nat) (pre : SpecNode) (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) =>
    stepRegionFreshObj slotOf pre r || stepRegionFitsMod spec slotOf pre r δ ||
    stepRegionFitsFields spec r δ || stepRegionFitsSpec spec ev r δ

private theorem option_any_eq_true {α : Type} {o : Option α} {p : α → Bool}
    (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem freshObjectAt_not_old_field {b : Nat} {v : Val} {k : PropKey} {l : Nat}
    (hfo : FreshObjOrInert b v) (hlt : l < b) (hrm : (fieldsOf v).lookup k == some l) : False := by
  rcases hfo with ⟨⟨fs, cd, oid, rfl⟩, hown⟩ | ⟨hf, _⟩
  · simp only [fieldsOf, beq_iff_eq] at hrm
    have hmem : l ∈ ownOf (.objAt fs cd oid) := List.mem_map.mpr ⟨(k, l), lookup_mem_pair hrm, rfl⟩
    have := hown l hmem; omega
  · rw [hf] at hrm; cases hrm

private theorem freshObjectAt_not_old_fields {b : Nat} {v : Val} {l : Nat}
    (hfo : FreshObjOrInert b v) (hlt : l < b) (hrm : l ∈ fieldLocs v) : False := by
  rcases hfo with ⟨⟨fs, cd, oid, rfl⟩, hown⟩ | ⟨hf, _⟩
  · simp only [fieldLocs, fieldsOf, List.mem_map, List.mem_filter] at hrm
    obtain ⟨⟨k, l'⟩, ⟨hmem_fs, -⟩, rfl⟩ := hrm
    have hmem : l' ∈ ownOf (.objAt fs cd oid) := List.mem_map.mpr ⟨(k, l'), hmem_fs, rfl⟩
    have := hown l' hmem; omega
  · simp [fieldLocs, hf] at hrm

theorem stepRegionFreshObj_impossible {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {ρ σ : Env}
    {slotOf : Nat → Option Nat} {pre : SpecNode} {r : Region}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hfv : ∀ j, (j, []) ∈ pre.freshView → FreshViewOrInert initial.length h (ρ j))
    (hfr : stepRegionFreshObj slotOf pre r = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) : False := by
  cases r with
  | field p k =>
    obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
    have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
    exact freshObjectAt_not_old_field h hlt₀ (by simpa [Region.mem] using hrm)
  | fields p =>
    obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
    have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
    exact freshObjectAt_not_old_fields h hlt₀ (by simpa [Region.mem] using hrm)
  | path p q k =>
    cases q with
    | nil =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
      have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
      exact freshObjectAt_not_old_field h hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
    | cons _ _ => cases hfr
  | pathFields p q =>
    cases q with
    | nil =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
      have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
      exact freshObjectAt_not_old_fields h hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
    | cons _ _ => cases hfr
  | viewBuffer p q =>
    cases q with
    | nil =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
      have h := hfv s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
      have hfalse := FreshViewOrInert.no_old_viewBuffer hok₀ hok hroles (σ := σ) (p := p) h hlt₀
      rw [hfalse] at hrm; cases hrm
    | cons _ _ => cases hfr
  | _ => cases hfr

theorem stepRegionFitsMod_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n} {initial h : Heap}
    {entry ρ σ : Env} {spec : CallEffects.EffectSpec} {slotOf : Nat → Option Nat}
    {pre : SpecNode} {r : Region} {δ : Change}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j))
    (hfit : stepRegionFitsMod spec slotOf pre r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) :
    δ.le (spec.bnd (WorldPreds.ofWorld W₀) entry initial l) = true := by
  simp only [stepRegionFitsMod, specAllowsModState, Bool.and_eq_true, List.any_eq_true,
    beq_iff_eq] at hfit
  obtain ⟨⟨⟨R, c⟩, hmemE, rfl, hle⟩, hreg⟩ := hfit
  have hconf : isConfined W₀ l = true := by
    cases r with
    | field p k =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
      have hcf := hmo s (List.contains_iff_mem.mp hms)
      rw [← hslot p s hs] at hcf
      exact hcf.field_mem_confined hlt₀ hrm
    | fields p =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
      have hcf := hmo s (List.contains_iff_mem.mp hms)
      rw [← hslot p s hs] at hcf
      exact hcf.fields_mem_confined hlt₀ hrm
    | path p q k =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hmo s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.field_mem_confined (h := h) hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
      | cons _ _ => cases hreg
    | pathFields p q =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hmo s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.fields_mem_confined (h := h) hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
      | cons _ _ => cases hreg
    | spine p q =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hma s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.spine_mem_confined hlt₀ hrm
      | cons _ _ => cases hreg
    | cells p =>
      obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
      have hcf := hma s (List.contains_iff_mem.mp hms)
      rw [← hslot p s hs] at hcf
      exact hcf.cells_mem_confined hlt₀ hrm
    | pathCells p q =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hma s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.cells_mem_confined hlt₀ (by simpa [Region.mem, HeapKnowledge.readPath] using hrm)
      | cons _ _ => cases hreg
    | viewBuffer p q =>
      cases q with
      | nil =>
        obtain ⟨s, hs, hms⟩ := option_any_eq_true hreg
        have hcf := hmv s (List.contains_iff_mem.mp hms)
        rw [← hslot p s hs] at hcf
        exact hcf.viewBuffer_mem_confined hok₀ hok hroles hlt₀ hrm
      | cons _ _ => cases hreg
    | _ => cases hreg
  exact effectSpec_bnd_ge_of_modState hmemE hle hconf

private theorem effectSpec_bnd_ge_of_fields {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {δ c : Change} {l : Nat}
    (hmem : (.fields, c) ∈ spec.entries) (hle : δ.le c = true) (hf : isFieldLoc W₀ l = true) :
    δ.le (spec.bnd (WorldPreds.ofWorld W₀) entry initial l) = true := by
  have hmc : c ∈ spec.cov (WorldPreds.ofWorld W₀) entry initial l :=
    List.mem_map.mpr ⟨(.fields, c), List.mem_filter.mpr ⟨hmem, by simp [EffectRegion.mem, WorldPreds.ofWorld, hf]⟩, rfl⟩
  unfold EffectSpec.bnd
  cases hcs : spec.cov (WorldPreds.ofWorld W₀) entry initial l with
  | nil => rw [hcs] at hmc; cases hmc
  | cons x xs => rw [hcs] at hmc; exact change_le_trans_local hle (maxChanges_ge_mem hmc)

private theorem stepRegionFitsFields_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {entry σ : Env} {spec : CallEffects.EffectSpec}
    {r : Region} {δ : Change}
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W) (hlen : initial.length ≤ h.length)
    (hfit : stepRegionFitsFields spec r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) :
    δ.le (spec.bnd (WorldPreds.ofWorld W₀) entry initial l) = true := by
  simp only [stepRegionFitsFields, specAllowsFields, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hfit
  obtain ⟨⟨⟨R, c⟩, hmemE, rfl, hle⟩, hnf⟩ := hfit
  have hlt : l < h.length := Nat.lt_of_lt_of_le hlt₀ hlen
  have hfW : isFieldLoc W l = true := nonSpineField_isFieldLoc hok hσ hnf hlt hrm
  have hf0 : isFieldLoc W₀ l = true := by rw [← rolesPreserved_isFieldLoc hok₀ hroles l hlt₀]; exact hfW
  exact effectSpec_bnd_ge_of_fields hmemE hle hf0

theorem stepFrameFitsSpecMod_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h h' : Heap} {entry ρ σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {slotOf : Nat → Option Nat} {pre : SpecNode} {Φ : Footprint}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    (hwf : spec.wf = true)
    (hprior : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hstep : Post Φ σ h h')
    (hreb : RebaseOk ev σ entry initial h)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hfv : ∀ j, (j, []) ∈ pre.freshView → FreshViewOrInert initial.length h (ρ j))
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j))
    (hfit : stepFrameFitsSpecMod spec ev slotOf pre Φ = true) :
    spec.Holds (WorldPreds.ofWorld W₀) entry initial h' :=
  EffectSpec.compose_step hprior hstep fun ⟨r, δ⟩ hmem _ hlt₀ hrm => by
    have h1 := List.all_eq_true.mp hfit (r, δ) hmem
    simp only [Bool.or_eq_true] at h1
    rcases h1 with ((hfr | hm) | hfl) | hs
    · exact False.elim (stepRegionFreshObj_impossible hok₀ hok hroles hslot hfo hfv hfr hlt₀ hrm)
    · exact stepRegionFitsMod_le hok₀ hok hroles hslot hmo hma hmv hm hlt₀ hrm
    · exact stepRegionFitsFields_le hok₀ hok hσ hroles hprior.1 hfl hlt₀ hrm
    · exact stepRegionFitsSpec_le hok₀ hρ₀ hok hσ hroles (fun _ => rfl) hwf hprior hreb hs hlt₀ hrm

/-! ## Spine-growth and preservation helpers -/

/-- Whether `spec` guarantees every array and view spine in the entry heap
changes at most by `grow`, establishing `CellsFrom initial h v` for entry
paths. -/
def specSpinesGrow (spec : CallEffects.EffectSpec) : Bool :=
  spec.dflt.le .grow &&
  spec.entries.all fun (R, δ) =>
    δ.le .grow || (!R.bound.arraySpine && !R.bound.viewSpine)

theorem cellsFrom_of_specSpinesGrow {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} (hsg : specSpinesGrow spec = true)
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwf : spec.wf = true) (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    {v : Tm} (hv : RefsOk W₀ v) :
    CellsFrom initial h v := by
  simp only [specSpinesGrow, Bool.and_eq_true, List.all_eq_true] at hsg
  obtain ⟨hdflt, hentries⟩ := hsg
  have hgrow_loc : ∀ s, s < initial.length →
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m b, roleAt W₀ s = some ⟨.spine (.view f m b), o⟩) →
      (spec.bnd (WorldPreds.ofWorld W₀) entry initial s).le .grow = true := by
    intro s hs hsp
    have hcov : ∀ e ∈ spec.entries, e.1.mem (WorldPreds.ofWorld W₀) entry initial s = true → e.2.le .grow = true := by
      intro e he hme
      have h1 := hentries e he
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hle | ⟨hna, hnv⟩
      · exact hle
      · cases hr : e.1 with
        | base r =>
          obtain ⟨role, hrole, hbd⟩ := Region.bound_sound hok₀ hρ₀ r hs (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, b, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hna
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hnv
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hnv] at hbd; cases hbd
        | reach x acc =>
          have hwfE : (EffectRegion.reach x acc).wf = true := by
            have := List.all_eq_true.mp hwf e he; rwa [hr] at this
          obtain ⟨-, role, hrole, hbd, -⟩ := reachMem_role hok₀ hρ₀ hwfE (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, b, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hna
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hnv
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hnv] at hbd; cases hbd
        | fields =>
          simp only [hr, EffectRegion.mem, WorldPreds.ofWorld, isFieldLoc] at hme
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, b, hv'⟩
          · rw [ha] at hme; cases hme
          · rw [hv'] at hme; cases hme
        | modState =>
          simp only [EffectRegion.bound, hr, KindSet.all] at hna
          cases hna
    unfold EffectSpec.bnd
    cases hf : spec.cov (WorldPreds.ofWorld W₀) entry initial s with
    | nil => exact hdflt
    | cons x xs =>
      apply maxChanges_le_of_all
      intro c hc
      have hmem : c ∈ spec.cov (WorldPreds.ofWorld W₀) entry initial s := by rw [hf]; exact hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem (WorldPreds.ofWorld W₀) entry initial s = true := by
        simpa [EffectSpec.cov] using hmem
      exact hcov (R, c) he hme
  intro c hc hlt
  have check_spine : ∀ {s : Nat},
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m b, roleAt W₀ s = some ⟨.spine (.view f m b), o⟩) →
      some c ∈ entriesAt h (some s) → some c ∈ entriesAt initial (some s) := by
    intro s hsp hch
    have hltS : s < initial.length := by
      have hlenW : (entries W₀).length = initial.length := by
        have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, b, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, initial[s]? = some w₀ := ⟨initial[s]'hltS, List.getElem?_eq_getElem hltS⟩
    obtain ⟨w', hw', hch0⟩ := hholds.2 s w₀ hw₀
    have hle := hgrow_loc s hltS hsp
    have hgrow := hch0.mono hle
    simp only [entriesAt, hw₀, hw', Option.bind_some] at hch ⊢
    rcases hgrow with rfl | ⟨xs, ys, rfl, rfl, -, hcells, -⟩ | ⟨-, hna, -⟩ | ⟨f, b, cs, cs', rfl, rfl, -, hview⟩
    · exact hch
    · simp only [spineEntries, Option.getD_some] at hch ⊢
      rcases hcells c hch with h1 | h2
      · exact h1
      · omega
    · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, b, hv'⟩
      · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok₀.2 s ⟨.spine .array, o⟩ ha
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
      · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok₀.2 s ⟨.spine (.view f m b), o⟩ hv'
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
    · simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hch ⊢
      obtain ⟨c', hc', rfl⟩ := hch
      rcases hview c' hc' with h1 | h2
      · exact ⟨c', h1, rfl⟩
      · omega
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W₀ s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W₀ s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array => exact check_spine (.inl ⟨owner, hrs⟩) (by simpa [fieldsOf, ho] using hc)
              | view f m b => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check_spine (.inr ⟨ov, f, m, bv, hov⟩) hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

/-- Whether a step footprint `Φ` changes array and view spines at most by
`extend` (preserving `FreshRegionAt`, `FreshCells`, and `CellsFrom`). -/
def stepSpinesExtend (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => δ.le .extend || (!r.cats.array && !r.cats.view)

/-- Whether a step footprint `Φ` (together with its normal-exit `posts`) keeps
every array and view spine's element locations among its entry locations and
freshly allocated locations (`Arr.Within` / `Change.grow` / `spineWithin`). -/
def stepSpinesWithin (Φ : Footprint) (posts : List Parity.FormulaSchema := []) : Bool :=
  Φ.all fun (r, δ) =>
    δ.le .grow || (!r.cats.array && !r.cats.view) ||
    match r with
    | .field x k => k == arraySpineKey && posts.contains (.operation (.spineWithin x))
    | _ => false

theorem stepSpinesWithin_of_extend {Φ : Footprint} {posts : List Parity.FormulaSchema}
    (h : stepSpinesExtend Φ = true) : stepSpinesWithin Φ posts = true := by
  refine List.all_eq_true.mpr fun e he => ?_
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.or_eq_true] at h1 ⊢
  rcases h1 with hle | hcat
  · exact .inl (.inl (by cases h2 : e.2 <;> simp [h2, Change.le, Change.rank] at hle ⊢))
  · exact .inl (.inr hcat)

/-- Whether a step footprint `Φ` leaves `cellKey` (`"value"`) fields
unchanged (preserving `orFreshCell` across calls and array writes). -/
def stepKeepsCellKey (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) =>
    δ == .keep ||
    (r.bound.inter (Footprints.slotBound cellKey)).isEmpty ||
    r.keysApart (.field 0 cellKey)

theorem freshRegionAt_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hp : Post Φ σ h h') (hf : FreshRegionAt b h v) :
    FreshRegionAt b h' v := by
  obtain ⟨s, ls, hs, hle, hls, hcells⟩ := hf
  obtain ⟨w', hw', hch⟩ := hp.2 s (.arr ls) hls
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact ⟨s, ls, hs, hle, hw', hcells⟩
  · have h1 := List.all_eq_true.mp hse (r, δ) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with hleE | ⟨hna, -⟩
    · have hex := hδ.mono hleE
      rcases hex with rfl | ⟨-, hna, -⟩ | ⟨xs, extra, hxeq, rfl, hextra, -⟩
      · exact ⟨s, ls, hs, hle, hw', hcells⟩
      · simp [isArr] at hna
      · cases hxeq
        refine ⟨s, ls ++ extra, hs, hle, hw', fun c hc => ?_⟩
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · exact hcells c hc
        · exact Nat.le_trans hbm (hextra c hc)
    · have hlt : s < h.length := (List.getElem?_eq_some_iff.mp hls).1
      have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
      simp only [Region.mem, hls, Selector.selects, contentsCategory, Selector.has] at hcat
      rw [hna] at hcat; cases hcat

theorem freshRegionAt_of_stepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {v : Tm}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hf : FreshRegionAt b h v) :
    FreshRegionAt b h' v := by
  obtain ⟨s, ls, hs, hle, hls, hcells⟩ := hf
  obtain ⟨w', hw', hch⟩ := hp.2 s (.arr ls) hls
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact ⟨s, ls, hs, hle, hw', hcells⟩
  · have h1 := List.all_eq_true.mp hsw_check (r, δ) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with (hleG | ⟨hna, -⟩) | hspec
    · have hgr := hδ.mono hleG
      rcases hgr with rfl | ⟨ls₁, ls', hxeq, rfl, -, hloc, -⟩ | ⟨-, hna', -⟩ | ⟨_, _, _, _, hxeq, -⟩
      · exact ⟨s, ls, hs, hle, hw', hcells⟩
      · cases hxeq
        refine ⟨s, ls', hs, hle, hw', fun c hc => ?_⟩
        rcases hloc c hc with h_in | h_ge
        · exact hcells c h_in
        · exact Nat.le_trans hbm h_ge
      · simp [isArr] at hna'
      · cases hxeq
    · have hlt : s < h.length := (List.getElem?_eq_some_iff.mp hls).1
      have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
      simp only [Region.mem, hls, Selector.selects, contentsCategory, Selector.has] at hcat
      rw [hna] at hcat; cases hcat
    · cases r with
      | field x k =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hspec
        obtain ⟨rfl, hpost_in⟩ := hspec
        have hsp : spineOf (σ x) = some s := by
          simp only [Region.mem, beq_iff_eq] at hrm
          cases hlk : (fieldsOf (σ x)).lookup arraySpineKey with
          | none => rw [hlk] at hrm; cases hrm
          | some s' =>
            rw [hlk] at hrm; simp only [Option.some.injEq] at hrm; subst hrm
            exact hlk
        obtain ⟨ls', hls', hloc⟩ := hsw x hpost_in s ls hsp hls
        refine ⟨s, ls', hs, hle, hls', fun c hc => ?_⟩
        rcases hloc c hc with h_in | h_ge
        · exact hcells c h_in
        · exact Nat.le_trans hbm h_ge
      | _ => simp at hspec

theorem freshCells_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hf : FreshCells b h v) :
    FreshCells b h' v := by
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      (∀ c, some c ∈ entriesAt h (some s) → b ≤ c) →
      ∀ c, some c ∈ entriesAt h' (some s) → b ≤ c := by
    intro s hsp hold c hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    simp only [entriesAt, hw', Option.bind_some] at hc
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hold c (by simp [entriesAt, hw, hc])
    · have h1 := List.all_eq_true.mp hse (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hleE | ⟨hna, hnv⟩
      · have hex := hδ.mono hleE
        rcases hex with rfl | ⟨-, hna, -⟩ | ⟨xs, extra, rfl, rfl, hextra, -⟩
        · exact hold c (by simp [entriesAt, hw, hc])
        · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), o⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
        · simp only [spineEntries, Option.getD_some, List.mem_append] at hc
          rcases hc with hc | hc
          · exact hold c (by simp [entriesAt, hw, spineEntries, hc])
          · exact Nat.le_trans hbm (hextra c hc)
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        simp only [Region.mem, hw, Selector.selects] at hcat
        rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), o⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
  intro c hc
  simp only [spineCells, List.mem_append] at hc
  rcases hc with hc | hc
  · cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      rw [ho] at hc
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array =>
                exact check (.inl ⟨owner, hrs⟩) (fun c' hc' => hf c' (by simp [spineCells, fieldsOf, ho, hc'])) c hc
              | view _ _ _ => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      rw [hd] at hc
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩)
            (fun c' hc' => hf c' (by simp [spineCells, HeapKnowledge.descriptorSpine, hc'])) c hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

theorem cellsFrom_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hcf : CellsFrom initial h v) :
    CellsFrom initial h' v := by
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      ∀ c, c < initial.length → some c ∈ entriesAt h' (some s) → some c ∈ entriesAt h (some s) := by
    intro s hsp c hlt0 hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    simp only [entriesAt, hw, hw', Option.bind_some] at hc ⊢
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hc
    · have h1 := List.all_eq_true.mp hse (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hleE | ⟨hna, hnv⟩
      · have hex := hδ.mono hleE
        rcases hex with rfl | ⟨-, hna, -⟩ | ⟨xs, extra, rfl, rfl, hextra, -⟩
        · exact hc
        · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), o⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
        · simp only [spineEntries, Option.getD_some, List.mem_append] at hc ⊢
          rcases hc with hc | hc
          · exact hc
          · have := hextra c hc; omega
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        simp only [Region.mem, hw, Selector.selects] at hcat
        rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), o⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
  intro c hc hlt0
  apply hcf c _ hlt0
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array => exact check (.inl ⟨owner, hrs⟩) c hlt0 (by simpa [fieldsOf, ho] using hc)
              | view _ _ _ => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩) c hlt0 hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

theorem orFreshPath_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {xVal v : Val} {q : List String}
    (hse : stepSpinesExtend Φ = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hof : OrFreshPath initial h xVal q v) :
    OrFreshPath initial h' xVal q v := by
  rcases hof with ⟨hrp, hcf⟩ | ⟨hsp, hfc⟩
  · exact .inl ⟨hrp, cellsFrom_of_stepSpinesExtend hse hbm hok hσ hv hp hcf⟩
  · exact .inr ⟨hsp, freshCells_of_stepSpinesExtend hse hbm hok hσ hv hp hfc⟩

theorem cellKey_kept_of_stepKeepsCellKey {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {c : Val} {loc : Nat} {v : Val}
    (hkc : stepKeepsCellKey Φ = true) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hc_ok : RefsOk W c) (hlk : (fieldsOf c).lookup cellKey = some loc) (hget : h[loc]? = some v)
    (hp : Post Φ σ h h') : h'[loc]? = some v := by
  have hrole : (∃ o, roleAt W loc = some ⟨.field cellKey, o⟩) ∨ (∃ o, roleAt W loc = some ⟨.cell cellKey, o⟩) := by
    cases c with
    | objAt fs cd oid =>
      simp only [fieldsOf] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := hc_ok _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hr : roleAt W loc with
      | none => rw [hr] at hsr; cases hsr
      | some r =>
        cases r with
        | mk base owner =>
          cases base with
          | field k => rw [hr] at hsr; exact .inl ⟨owner, by rw [hsr.1]⟩
          | cell k => rw [hr] at hsr; exact .inr ⟨owner, by rw [hsr.1]⟩
          | spine sp =>
            cases sp with
            | array => rw [hr] at hsr; simp [SlotRole, cellKey, arraySpineKey] at hsr
            | view _ _ => rw [hr] at hsr; simp [SlotRole] at hsr
          | elem | identity => rw [hr] at hsr; simp [SlotRole] at hsr
    | _ => simp [fieldsOf] at hlk
  have hlt : loc < h.length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨v', hv', hch⟩ := hp.2 loc v hget
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact hv'
  · have h1 := List.all_eq_true.mp hkc (r, δ) hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (rfl | hbd) | hka
    · cases hδ; exact hv'
    · obtain ⟨role, hrole', hkind⟩ := Region.bound_sound hok hσ r hlt hrm
      rcases hrole with ⟨o, hr'⟩ | ⟨o, hr'⟩
      · rw [hr'] at hrole'; cases hrole'
        have hkc' : (Footprints.slotBound cellKey).contains ({ base := .field cellKey, owner := o } : Role).kind = true := by
          simp [Footprints.slotBound, cellKey, arraySpineKey, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells]
        have := KindSet.inter_isEmpty hbd hkind
        rw [hkc'] at this; cases this
      · rw [hr'] at hrole'; cases hrole'
        have hkc' : (Footprints.slotBound cellKey).contains ({ base := .cell cellKey, owner := o } : Role).kind = true := by
          simp [Footprints.slotBound, cellKey, arraySpineKey, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells]
        have := KindSet.inter_isEmpty hbd hkind
        rw [hkc'] at this; cases this
    · unfold Region.keysApart at hka
      split at hka
      · rename_i a c' ha hc'
        have hc_eq : c' = cellKey := by
          simp only [Region.key?, cellKey, arraySpineKey] at hc'
          exact (Option.some.inj hc').symm
        subst hc_eq
        obtain ⟨role, hrole', hrk⟩ := Region.key_sound hok hσ r ha hrm
        rcases hrole with ⟨_, hr'⟩ | ⟨_, hr'⟩
        · rw [hr'] at hrole'; cases hrole'
          simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hka
        · rw [hr'] at hrole'; cases hrole'
          simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hka
      · cases hka

/-! ## Fresh array wrapper construction lemma -/

theorem steps_makeArrObj_freshRegion {k : Nat} {h h' : Heap} {ls : List (Option Nat)} {pval : Tm} {v : Val}
    {b : Nat} (hbm : b ≤ h.length) (hls : ∀ loc, some loc ∈ ls → b ≤ loc)
    (hpval : isVal pval = true) (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, pval]) h' v) :
    FreshRegionAt b h' v := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
      cases idx with
      | zero => simp at ha; subst ha; exact absurd hs' (value_no_step (by rfl : isVal (.arr ls) = true))
      | succ j =>
        cases j with
        | zero => simp at ha; subst ha; exact absurd hs' (value_no_step hpval)
        | succ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length [arraySpineKey, CallArguments.protoField]) .absent (h.length + 2)) = true := rfl
      cases hrest with
      | refl =>
        refine ⟨h.length, ls, ?_, hbm, ?_, hls⟩
        · simp [spineOf, fieldsOf, slots]
        · simp
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

theorem steps_letArrObj_freshRegion {k : Nat} {h h' : Heap} {args : List Tm} {pval : Tm} {v : Val}
    {b : Nat} (hbm : b ≤ h.length) (hpval : isVal pval = true) (hscp : Scoped 0 pval) (hv : isVal v = true)
    (hst : Steps k h (.letE (.arrLit args)
      (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, pval])) h' v) :
    FreshRegionAt b h' v := by
  obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split_local hv hst
  obtain ⟨ls, rfl, hls⟩ := Confinement.steps_arrLit_fresh h1 hu
  have hlen1 : h.length ≤ h₁.length := by
    have key : ∀ {j a c t₁ t₂}, Steps j a t₁ c t₂ → a.length ≤ c.length := by
      intro j a c t₁ t₂ hr
      induction hr with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key h1
  simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
    subst_above hscp (Nat.zero_le 0)] at h2
  exact steps_makeArrObj_freshRegion (Nat.le_trans hbm hlen1) (fun loc hl => Nat.le_trans hbm (hls loc hl).1) hpval hv h2

private theorem steps_length_le_local {j : Nat} {a c : Heap} {t₁ t₂ : Tm} (hr : Steps j a t₁ c t₂) :
    a.length ≤ c.length := by
  induction hr with
  | refl => exact Nat.le_refl _
  | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih

/-- Evaluating `.makeAt .absent [arraySpineKey, protoField] [.arr ls, pval]` with fresh
element cells yields `ConfinedOrFreshArr`. -/
theorem steps_makeArrObj_confinedOrFreshArr {k n₀ : Nat} {W₀ : WorldT n₀} {h h' : Heap}
    {ls : List (Option Nat)} {pval : Tm} {v : Val} {b : Nat}
    (hbm : b ≤ h.length) (hls : ∀ loc, some loc ∈ ls → b ≤ loc)
    (hpval : isVal pval = true) (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, pval]) h' v) :
    ConfinedOrFreshArr b W₀ h' v := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
      cases idx with
      | zero => simp at ha; subst ha; exact absurd hs' (value_no_step (by simp [isVal]))
      | succ idx' =>
        cases idx' with
        | zero => simp at ha; subst ha; exact absurd hs' (value_no_step hpval)
        | succ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length [arraySpineKey, CallArguments.protoField]) .absent (h.length + 2)) = true := rfl
      cases hrest with
      | refl =>
        refine ⟨?_, ?_, ?_⟩
        · intro key loc hkl
          simp only [fieldsOf, slots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hkl
          rcases hkl with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact .inl hbm
          · exact .inl (by omega)
        · intro s hs; simp [HeapKnowledge.descriptorSpine] at hs
        · intro loc hloc
          simp only [spineCells, fieldsOf, slots, List.lookup, beq_self_eq_true,
            HeapKnowledge.descriptorSpine, entriesAt, List.append_nil] at hloc
          have hget : (h ++ [.arr ls, pval] ++ [.nul])[h.length]? = some (.arr ls) := by simp
          rw [hget] at hloc
          simp only [Option.bind_some, spineEntries, Option.getD_some] at hloc
          exact .inl (hls loc hloc)
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Evaluating `.letE (.arrLit args) (.makeAt .absent [arraySpineKey, protoField] [.var 0, pval])`
yields `ConfinedOrFreshArr`. -/
theorem steps_letArrObj_confinedOrFreshArr {k n₀ : Nat} {W₀ : WorldT n₀} {h h' : Heap}
    {args : List Tm} {pval : Tm} {v : Val} {b : Nat}
    (hbm : b ≤ h.length) (hpval : isVal pval = true) (hscp : Scoped 0 pval) (hv : isVal v = true)
    (hst : Steps k h (.letE (.arrLit args)
      (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, pval])) h' v) :
    ConfinedOrFreshArr b W₀ h' v := by
  obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split_local hv hst
  obtain ⟨ls, rfl, hls⟩ := Confinement.steps_arrLit_fresh h1 hu
  have hlen1 := steps_length_le_local h1
  simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
    subst_above hscp (Nat.zero_le 0)] at h2
  exact steps_makeArrObj_confinedOrFreshArr (Nat.le_trans hbm hlen1) (fun loc hl => Nat.le_trans hbm (hls loc hl).1) hpval hv h2

/-- Invoking a bound method object `.objAt fs (.bound rawFn v []) oid` forwards to
`.invoke rawFn v args`, so it inherits `ConfinedGetPair`. -/
theorem steps_callBound_confinedGetPair {n₀ : Nat} {m₀ : Nat} {W₀ : WorldT n₀}
    {fs : List (PropKey × Nat)} {oid : Nat} {rawFn v : Val}
    (hv : isVal v = true) (hgp : ConfinedGetPair m₀ W₀ rawFn v) :
    ConfinedGetPair m₀ W₀ (.objAt fs (.bound rawFn v []) oid) v := by
  intro m
  induction m with
  | zero =>
    intro h1 h2 args u _ hst hu
    cases hst; simp [isVal] at hu
  | succ m ih =>
    intro h1 h2 args u hm hst hu
    cases hst with
    | next hs hrest =>
      have hlen1 : m₀ ≤ _ := Nat.le_trans hm (Footprints.step_length_le hs)
      cases hs with
      | callL hs1 => exact absurd hs1 (value_no_step (by simp [isVal]))
      | callRecv _ hs1 => exact absurd hs1 (value_no_step hv)
      | callArg _ _ _ _ => exact ih _ h2 _ u hlen1 hrest hu
      | callSpread _ _ _ _ _ => exact ih _ h2 _ u hlen1 hrest hu
      | callBound _ _ => exact hgp m h1 h2 args u hm hrest hu

/-- Evaluating `boundMemberTerm (.str "get") r` on a `ConfinedNested` object `v`
yields a bound method satisfying `ConfinedGetPair`. -/
theorem steps_letE_boundMember_confinedGetPair {k n₀ m₀ : Nat} {W₀ : WorldT n₀} {h h' : Heap}
    {v u : Val} (hm : m₀ ≤ h.length) (hv : isVal v = true) (hscp : Scoped 0 v)
    (hmn : ConfinedNested m₀ W₀ v) (hu : isVal u = true)
    (hst : Steps k h (.letE (.readAt (.str "get") v) (.makeAt (.bound (.var 0) v []) [] [])) h' u) :
    ConfinedGetPair m₀ W₀ u v := by
  obtain ⟨k₁, k₂, h₁, rawFn, hraw, h1, h2⟩ := steps_letE_split_local hu hst
  have hgp_raw := hmn.2 k₁ h h₁ rawFn hm h1 hraw
  simp only [subst, substArgs_eq_map, List.map_nil, subst_above hscp (Nat.zero_le 0)] at h2
  cases h2 with
  | refl => simp [isVal] at hu
  | next hs hrest =>
    cases hs with
    | makeArg ha _ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h₁.length []) (.bound rawFn v []) (h₁.length + 0)) = true := rfl
      cases hrest with
      | refl => exact steps_callBound_confinedGetPair hv hgp_raw
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Evaluating `.makeAt .absent [cellKey] [u]` where `u` is a value allocates a
fresh cell object holding `u` at `cellKey`. -/
theorem steps_makeCell_fresh {k : Nat} {h h' : Heap} {u v : Val} {b : Nat}
    (hbm : b ≤ h.length) (hu : isVal u = true) (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent [cellKey] [u]) h' v) :
    FreshObjectAt b v ∧ ∃ loc, (fieldsOf v).lookup cellKey = some loc ∧ h'[loc]? = some u := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
      cases idx with
      | zero => simp at ha; subst ha; exact absurd hs' (value_no_step hu)
      | succ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length [cellKey]) .absent (h.length + 1)) = true := rfl
      cases hrest with
      | refl =>
        refine ⟨⟨⟨slots h.length [cellKey], .absent, h.length + 1, rfl⟩, fun loc hloc => ?_⟩,
          h.length, ?_, ?_⟩
        · simp only [ownOf, fieldsOf, slots, List.map_cons, List.map_nil, List.mem_singleton] at hloc
          subst hloc; exact hbm
        · simp [fieldsOf, slots]
        · simp
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Evaluating `.readAt cellKey c` where `c` has `cellKey` at `loc` with `h[loc]? = some u`
returns `u` without changing the heap. -/
theorem steps_readCell {k : Nat} {h h' : Heap} {c u v : Val} {loc : Nat}
    (hhv : Confinement.HeapVals h) (hc : isVal c = true) (hlk : (fieldsOf c).lookup cellKey = some loc)
    (hget : h[loc]? = some u) (hv : isVal v = true)
    (hst : Steps k h (.readAt cellKey c) h' v) : h' = h ∧ v = u := by
  cases c with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    cases hst with
    | refl => simp [isVal] at hv
    | next hs hrest =>
      cases hs with
      | readC hs1 => exact absurd hs1 (value_no_step hc)
      | readField hfd hlu =>
        rw [hlk] at hfd; cases hfd
        rw [hget] at hlu; cases hlu
        cases hrest with
        | refl => exact ⟨rfl, rfl⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (hhv loc u hget))
      | readProto hnone _ _ => rw [hlk] at hnone; cases hnone
      | readMissing hnone _ => rw [hlk] at hnone; cases hnone
  | _ => simp [fieldsOf] at hlk

/-- Evaluating `.writeAt cellKey c u` where `c` is an object with `cellKey` at `loc`
modifies ONLY `loc` to `u` and returns `.nul`. -/
theorem steps_writeCell {k : Nat} {h h' : Heap} {c u v : Val} {loc : Nat}
    (hc : isVal c = true) (hu : isVal u = true)
    (hlk : (fieldsOf c).lookup cellKey = some loc)
    (hv : isVal v = true)
    (hst : Steps k h (.writeAt cellKey c u) h' v) :
    h' = h.set loc u ∧ v = .nul := by
  cases c with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    cases hst with
    | refl => simp [isVal] at hv
    | next hs hrest =>
      cases hs with
      | writeC1 hs1 => exact absurd hs1 (value_no_step hc)
      | writeC2 _ hs2 => exact absurd hs2 (value_no_step hu)
      | writeField _ hfd _ =>
        rw [hlk] at hfd; cases hfd
        cases hrest with
        | refl => exact ⟨rfl, rfl⟩
        | next hs3 _ => exact absurd hs3 (value_no_step rfl)
  | _ => simp [fieldsOf] at hlk

/-! ## Module-confined preservation helpers -/

private theorem slots_snd_ge : ∀ (base : Nat) (ns : List PropKey) (p : PropKey × Nat),
    p ∈ slots base ns → base ≤ p.2
  | _, [], _, h => by simp [slots] at h
  | base, _ :: ns, p, h => by
    simp only [slots, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (slots_snd_ge (base + 1) ns p h)

/-- Evaluating `.makeAt .absent ns args` to a value allocates every field
location at or above `h.length`, hence `ConfinedOrFresh m₀ W₀ v` whenever
`m₀ ≤ h.length`. -/
theorem steps_makeAt_freshObject :
    ∀ {k : Nat} {h h' : Heap} {ns : List PropKey} {args : List Tm} {v : Val} {m₀ : Nat},
      m₀ ≤ h.length → Steps k h (.makeAt .absent ns args) h' v → isVal v = true →
      FreshObjectAt m₀ v
  | 0, _, _, _, _, _, _, _, hst, hv => by cases hst; simp [isVal] at hv
  | _ + 1, h, h', ns, args, v, m₀, hle, .next hs hrest, hv => by
    have hlen := Footprints.step_length_le hs
    cases hs with
    | makeArg _ _ _ => exact steps_makeAt_freshObject (Nat.le_trans hle hlen) hrest hv
    | makeFields _ _ =>
      cases hrest with
      | refl =>
        refine ⟨⟨slots h.length ns, .absent, h.length + args.length, rfl⟩, fun l hl => ?_⟩
        obtain ⟨⟨key, l'⟩, hkl, rfl⟩ := List.mem_map.mp hl
        exact Nat.le_trans hle (slots_snd_ge h.length ns (key, l') hkl)
      | next hs2 _ => exact absurd hs2 (value_no_step rfl)

theorem steps_makeAt_noDescriptor :
    ∀ {k : Nat} {h h' : Heap} {ns : List PropKey} {args : List Tm} {v : Val},
      Steps k h (.makeAt .absent ns args) h' v → isVal v = true →
      HeapKnowledge.descriptorSpine v = none
  | 0, _, _, _, _, _, hst, hv => by cases hst; simp [isVal] at hv
  | _ + 1, _, _, _, _, _, .next hs hrest, hv => by
    cases hs with
    | makeArg _ _ _ => exact steps_makeAt_noDescriptor hrest hv
    | makeFields _ _ =>
      cases hrest with
      | refl => rfl
      | next hs2 _ => exact absurd hs2 (value_no_step rfl)

theorem steps_makeAt_confinedOrFresh {n₀ : Nat} {W₀ : WorldT n₀} :
    ∀ {k : Nat} {h h' : Heap} {ns : List PropKey} {args : List Tm} {v : Val} {m₀ : Nat},
      m₀ ≤ h.length → Steps k h (.makeAt .absent ns args) h' v → isVal v = true →
      ConfinedOrFresh m₀ W₀ v
  | 0, _, _, _, _, _, _, _, hst, hv => by cases hst; simp [isVal] at hv
  | _ + 1, h, h', ns, args, v, m₀, hle, .next hs hrest, hv => by
    have hlen := Footprints.step_length_le hs
    cases hs with
    | makeArg _ _ _ => exact steps_makeAt_confinedOrFresh (Nat.le_trans hle hlen) hrest hv
    | makeFields _ _ =>
      cases hrest with
      | refl =>
        intro key l hkl
        simp only [fieldsOf] at hkl
        exact .inl (Nat.le_trans hle (slots_snd_ge h.length ns (key, l) hkl))
      | next hs2 _ => exact absurd hs2 (value_no_step rfl)

/-- `stepSpinesWithin` preserves `ConfinedOrFreshArr` (existing element cells
stay confined or `≥ m₀`, and any newly listed cells are `≥ h.length ≥ m₀`). -/
theorem confinedOrFreshArr_of_stepSpinesWithin {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ : Env} {m₀ : Nat} {h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {v : Tm}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : m₀ ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hf : ConfinedOrFreshArr m₀ W₀ h v) :
    ConfinedOrFreshArr m₀ W₀ h' v := by
  refine ⟨hf.1, hf.2.1, fun l hl => ?_⟩
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      (∀ c, some c ∈ entriesAt h (some s) → m₀ ≤ c ∨ isConfined W₀ c = true) →
      ∀ c, some c ∈ entriesAt h' (some s) → m₀ ≤ c ∨ isConfined W₀ c = true := by
    intro s hsp hold c hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hold c (by simpa [entriesAt, hw, hw'] using hc)
    · have h1 := List.all_eq_true.mp hsw_check (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with (hleG | ⟨hna, hnv⟩) | hspec
      · have hgr := hδ.mono hleG
        rcases hgr with rfl | ⟨ls, ls', rfl, rfl, -, hloc, -⟩ | ⟨-, hna', -⟩ | ⟨f, bf, cs, cs', rfl, rfl, -, hloc⟩
        · exact hold c (by simpa [entriesAt, hw, hw'] using hc)
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · exact hold c (by simp [entriesAt, hw, spineEntries, h_in])
          · exact .inl (Nat.le_trans hbm h_ge)
        · rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some,
            List.mem_map, Option.some.injEq] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          rcases hloc c' hc' with h_in | h_ge
          · exact hold c' (by simp [entriesAt, hw, spineEntries, h_in])
          · exact .inl (Nat.le_trans hbm h_ge)
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
      · cases r with
        | field x k =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hspec
          obtain ⟨rfl, hmem_sw⟩ := hspec
          have hlk : (fieldsOf (σ x)).lookup arraySpineKey = some s := by
            simp only [Region.mem] at hrm
            cases hlk0 : (fieldsOf (σ x)).lookup arraySpineKey with
            | none => rw [hlk0] at hrm; simp at hrm
            | some s' =>
              rw [hlk0] at hrm; simp only [beq_iff_eq] at hrm; exact hrm
          have hsp_arr : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
            have hsr : SlotRole arraySpineKey (roleAt W s) := by
              cases hσx : σ x with
              | objAt fs cd oid =>
                rw [hσx] at hlk
                have hrx := hσ x; rw [hσx] at hrx
                exact hrx (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
              | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
            cases hrl : roleAt W s with
            | none => rw [hrl] at hsr; cases hsr
            | some role =>
              rw [hrl] at hsr
              cases role with
              | mk b o =>
                cases b with
                | spine f => cases f with | array => exact ⟨o, rfl⟩ | view _ _ _ => simp [SlotRole] at hsr
                | _ => simp [SlotRole] at hsr
          obtain ⟨_, ha⟩ := hsp_arr
          obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          have hsp_eq : spineOf (σ x) = some s := by
            cases hσx : σ x with
            | objAt fs cd oid => rw [hσx] at hlk; simpa [spineOf, fieldsOf] using hlk
            | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
          obtain ⟨ls', hw'', hloc⟩ := hsw x hmem_sw s ls hsp_eq hw
          simp only [entriesAt, hw'', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · exact hold c (by simp [entriesAt, hw, spineEntries, h_in])
          · exact .inl (Nat.le_trans hbm h_ge)
        | _ => cases hspec
  unfold spineCells at hl
  rcases List.mem_append.mp hl with hl | hl
  · cases hsp : (fieldsOf v).lookup arraySpineKey with
    | none => rw [hsp] at hl; simp [entriesAt] at hl
    | some s =>
      rw [hsp] at hl
      have hsr : SlotRole arraySpineKey (roleAt W s) := by
        cases hv0 : v with
        | objAt fs cd oid =>
          rw [hv0] at hsp hv
          simp only [fieldsOf] at hsp
          exact hv (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
        | _ => rw [hv0] at hsp; simp [fieldsOf] at hsp
      have hsp' : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
        cases hrl : roleAt W s with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          cases role with
          | mk b o =>
            cases b with
            | spine f =>
              cases f with
              | array => exact ⟨o, rfl⟩
              | view _ _ _ => simp [SlotRole] at hsr
            | _ => simp [SlotRole] at hsr
      exact check (.inl hsp') (fun c hc => hf.2.2 c (List.mem_append.mpr (.inl (by rw [hsp]; exact hc)))) l hl
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => rw [hd] at hl; simp [entriesAt] at hl
    | some s =>
      rw [hd] at hl
      cases hv0 : v with
      | objAt fs cd oid =>
        rw [hv0] at hd hv
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩) (fun c hc => hf.2.2 c (List.mem_append.mpr (.inr (by simp [hv0, HeapKnowledge.descriptorSpine, hc])))) l hl
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => rw [hv0] at hd; simp [HeapKnowledge.descriptorSpine] at hd

/-- `stepSpinesExtend` preserves `ConfinedOrFreshArr` (existing element cells
stay confined or `≥ m₀`, and any newly appended cells are `≥ h.length ≥ m₀`). -/
theorem confinedOrFreshArr_of_stepSpinesExtend {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ : Env} {m₀ : Nat} {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : m₀ ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hf : ConfinedOrFreshArr m₀ W₀ h v) :
    ConfinedOrFreshArr m₀ W₀ h' v :=
  confinedOrFreshArr_of_stepSpinesWithin (stepSpinesWithin_of_extend (posts := []) hse)
    hbm hok hσ hv hp (fun _ h => by cases h) hf

/-- `stepSpinesWithin` preserves `FreshCells` (every element cell stays `≥ b`). -/
theorem freshCells_of_stepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {v : Tm}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hf : FreshCells b h v) :
    FreshCells b h' v := by
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      (∀ c, some c ∈ entriesAt h (some s) → b ≤ c) →
      ∀ c, some c ∈ entriesAt h' (some s) → b ≤ c := by
    intro s hsp hold c hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hold c (by simpa [entriesAt, hw, hw'] using hc)
    · have h1 := List.all_eq_true.mp hsw_check (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with (hleG | ⟨hna, hnv⟩) | hspec
      · have hgr := hδ.mono hleG
        rcases hgr with rfl | ⟨ls, ls', rfl, rfl, -, hloc, -⟩ | ⟨-, hna', -⟩ | ⟨f, bf, cs, cs', rfl, rfl, -, hloc⟩
        · exact hold c (by simpa [entriesAt, hw, hw'] using hc)
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · exact hold c (by simp [entriesAt, hw, spineEntries, h_in])
          · exact Nat.le_trans hbm h_ge
        · rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some,
            List.mem_map, Option.some.injEq] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          rcases hloc c' hc' with h_in | h_ge
          · exact hold c' (by simp [entriesAt, hw, spineEntries, h_in])
          · exact Nat.le_trans hbm h_ge
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
      · cases r with
        | field x k =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hspec
          obtain ⟨rfl, hmem_sw⟩ := hspec
          have hlk : (fieldsOf (σ x)).lookup arraySpineKey = some s := by
            simp only [Region.mem] at hrm
            cases hlk0 : (fieldsOf (σ x)).lookup arraySpineKey with
            | none => rw [hlk0] at hrm; simp at hrm
            | some s' => rw [hlk0] at hrm; simp only [beq_iff_eq] at hrm; exact hrm
          have hsp_arr : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
            have hsr : SlotRole arraySpineKey (roleAt W s) := by
              cases hσx : σ x with
              | objAt fs cd oid =>
                rw [hσx] at hlk
                have hrx := hσ x; rw [hσx] at hrx
                exact hrx (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
              | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
            cases hrl : roleAt W s with
            | none => rw [hrl] at hsr; cases hsr
            | some role =>
              rw [hrl] at hsr
              cases role with
              | mk b o =>
                cases b with
                | spine f => cases f with | array => exact ⟨o, rfl⟩ | view _ _ _ => simp [SlotRole] at hsr
                | _ => simp [SlotRole] at hsr
          obtain ⟨_, ha⟩ := hsp_arr
          obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          have hsp_eq : spineOf (σ x) = some s := by
            cases hσx : σ x with
            | objAt fs cd oid => rw [hσx] at hlk; simpa [spineOf, fieldsOf] using hlk
            | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
          obtain ⟨ls', hw'', hloc⟩ := hsw x hmem_sw s ls hsp_eq hw
          simp only [entriesAt, hw'', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · exact hold c (by simp [entriesAt, hw, spineEntries, h_in])
          · exact Nat.le_trans hbm h_ge
        | _ => cases hspec
  intro l hl
  unfold spineCells at hl
  rcases List.mem_append.mp hl with hl | hl
  · cases hsp : (fieldsOf v).lookup arraySpineKey with
    | none => rw [hsp] at hl; simp [entriesAt] at hl
    | some s =>
      rw [hsp] at hl
      have hsr : SlotRole arraySpineKey (roleAt W s) := by
        cases hv0 : v with
        | objAt fs cd oid =>
          rw [hv0] at hsp hv; simp only [fieldsOf] at hsp
          exact hv (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
        | _ => rw [hv0] at hsp; simp [fieldsOf] at hsp
      have hsp' : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
        cases hrl : roleAt W s with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          cases role with
          | mk b o =>
            cases b with
            | spine f => cases f with | array => exact ⟨o, rfl⟩ | view _ _ _ => simp [SlotRole] at hsr
            | _ => simp [SlotRole] at hsr
      exact check (.inl hsp') (fun c hc => hf c (List.mem_append.mpr (.inl (by rw [hsp]; exact hc)))) l hl
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => rw [hd] at hl; simp [entriesAt] at hl
    | some s =>
      rw [hd] at hl
      cases hv0 : v with
      | objAt fs cd oid =>
        rw [hv0] at hd hv
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv (.view sp f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩) (fun c hc => hf c (List.mem_append.mpr (.inr (by simp [hv0, HeapKnowledge.descriptorSpine, hc])))) l hl
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => rw [hv0] at hd; simp [HeapKnowledge.descriptorSpine] at hd

/-- `stepSpinesWithin` preserves `CellsFrom` (any element cell `< initial.length`
present in `h'` was already present in `h`, hence in `initial`). -/
theorem cellsFrom_of_stepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {v : Tm}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hcf : CellsFrom initial h v) :
    CellsFrom initial h' v := by
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W s = some ⟨.spine (.view f m bf), o⟩) →
      ∀ c, c < initial.length → some c ∈ entriesAt h' (some s) → some c ∈ entriesAt h (some s) := by
    intro s hsp c hlt0 hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · simpa [entriesAt, hw, hw'] using hc
    · have h1 := List.all_eq_true.mp hsw_check (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with (hleG | ⟨hna, hnv⟩) | hspec
      · have hgr := hδ.mono hleG
        rcases hgr with rfl | ⟨ls, ls', rfl, rfl, -, hloc, -⟩ | ⟨-, hna', -⟩ | ⟨f, bf, cs, cs', rfl, rfl, -, hloc⟩
        · simpa [entriesAt, hw, hw'] using hc
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · simp [entriesAt, hw, spineEntries, h_in]
          · omega
        · rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some,
            List.mem_map, Option.some.injEq] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          rcases hloc c' hc' with h_in | h_ge
          · simp [entriesAt, hw, spineEntries, h_in]
          · omega
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m bf), _⟩ hv'
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
      · cases r with
        | field x k =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hspec
          obtain ⟨rfl, hmem_sw⟩ := hspec
          have hlk : (fieldsOf (σ x)).lookup arraySpineKey = some s := by
            simp only [Region.mem] at hrm
            cases hlk0 : (fieldsOf (σ x)).lookup arraySpineKey with
            | none => rw [hlk0] at hrm; simp at hrm
            | some s' => rw [hlk0] at hrm; simp only [beq_iff_eq] at hrm; exact hrm
          have hsp_arr : ∃ o, roleAt W s = some ⟨.spine .array, o⟩ := by
            have hsr : SlotRole arraySpineKey (roleAt W s) := by
              cases hσx : σ x with
              | objAt fs cd oid =>
                rw [hσx] at hlk
                have hrx := hσ x; rw [hσx] at hrx
                exact hrx (.slot arraySpineKey s) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
              | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
            cases hrl : roleAt W s with
            | none => rw [hrl] at hsr; cases hsr
            | some role =>
              rw [hrl] at hsr
              cases role with
              | mk b o =>
                cases b with
                | spine f => cases f with | array => exact ⟨o, rfl⟩ | view _ _ _ => simp [SlotRole] at hsr
                | _ => simp [SlotRole] at hsr
          obtain ⟨_, ha⟩ := hsp_arr
          obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          have hsp_eq : spineOf (σ x) = some s := by
            cases hσx : σ x with
            | objAt fs cd oid => rw [hσx] at hlk; simpa [spineOf, fieldsOf] using hlk
            | _ => rw [hσx] at hlk; simp [fieldsOf] at hlk
          obtain ⟨ls', hw'', hloc⟩ := hsw x hmem_sw s ls hsp_eq hw
          simp only [entriesAt, hw'', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · simp [entriesAt, hw, spineEntries, h_in]
          · omega
        | _ => cases hspec
  intro c hc hlt0
  apply hcf c _ hlt0
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array => exact check (.inl ⟨owner, hrs⟩) c hlt0 (by simpa [fieldsOf, ho] using hc)
              | view _ _ _ => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, bv, hov⟩) c hlt0 hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

theorem orFreshPath_of_stepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema}
    {xVal v : Val} {q : List String}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hof : OrFreshPath initial h xVal q v) :
    OrFreshPath initial h' xVal q v := by
  rcases hof with ⟨hrp, hcf⟩ | ⟨hsp, hfc⟩
  · exact .inl ⟨hrp, cellsFrom_of_stepSpinesWithin hsw_check hbm hok hσ hv hp hsw hcf⟩
  · exact .inr ⟨hsp, freshCells_of_stepSpinesWithin hsw_check hbm hok hσ hv hp hsw hfc⟩

/-- Whether a step footprint `Φ` leaves every own field, cell, and array-spine
location unchanged, preserving `readPath` along non-empty field paths. -/
def stepKeepsFields (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => δ == .keep || (!r.bound.field && !r.bound.cell && !r.bound.arraySpine)

theorem readPath_eq_of_stepKeepsFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint}
    (hkf : stepKeepsFields Φ = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hp : Post Φ σ h h') :
    ∀ {q : List String} {v : Val}, RefsOk W v →
      HeapKnowledge.readPath h' v q = HeapKnowledge.readPath h v q
  | [], _, _ => rfl
  | f :: rest, v, hv => by
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath]
      cases hlk : fs.lookup (.str f) with
      | none => rfl
      | some loc =>
        have hsr : SlotRole (.str f) (roleAt W loc) :=
          hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
        cases hrl : roleAt W loc with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          have hlt : loc < h.length := by
            have := roleAt_lt hrl
            have hlen : h.length = (entries W).length := by simpa using hok.1.1
            omega
          obtain ⟨u, hu, -, hru⟩ := hok.2 loc role hrl
          obtain ⟨u', hu', hch⟩ := hp.2 loc u hu
          have heq : u' = u := by
            rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
            · rfl
            · have h1 := List.all_eq_true.mp hkf (r, δ) hmem
              simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at h1
              rcases h1 with rfl | ⟨⟨hnf, hnc⟩, hna⟩
              · exact hδ
              · obtain ⟨r', hr', hbd⟩ := Region.bound_sound hok hσ r hlt hrm
                rw [hrl] at hr'; cases hr'
                cases role with
                | mk b o =>
                  cases b with
                  | field _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnf] at hbd; cases hbd
                  | cell _ => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hnc] at hbd; cases hbd
                  | spine sf =>
                    cases sf with
                    | array => simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd; rw [hna] at hbd; cases hbd
                    | view _ _ _ => simp [SlotRole] at hsr
                  | elem | identity => simp [SlotRole] at hsr
          subst heq
          simp only [hu, hu']
          exact readPath_eq_of_stepKeepsFields hkf hok hσ hp hru
    | _ => rfl

/-! ### Preservation lemmas for callee `EffectSpec` steps -/

/-- Whether a callee `EffectSpec` changes array and view spines at most by `extend`. -/
def specStepSpinesExtend (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && csp.dflt.le .extend &&
  csp.entries.all fun (R, δ) => δ.le .extend || (!R.bound.arraySpine && !R.bound.viewSpine)

/-- Whether a callee `EffectSpec` changes array and view spines at most by `grow`. -/
def specStepSpinesWithin (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && specSpinesGrow csp

/-- Whether a callee `EffectSpec` leaves every `cellKey` (`"value"`) location unchanged. -/
def specStepKeepsCellKey (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && csp.dflt == .keep &&
  csp.entries.all fun (R, δ) =>
    δ == .keep ||
    (R.bound.inter (Footprints.slotBound cellKey)).isEmpty ||
    match R with
    | .base r => r.keysApart (.field 0 cellKey)
    | _ => false

/-- Whether a callee `EffectSpec` leaves every own field, cell, and array-spine unchanged. -/
def specStepKeepsFields (csp : CallEffects.EffectSpec) : Bool :=
  csp.wf && csp.dflt == .keep &&
  csp.entries.all fun (R, δ) => δ == .keep || (!R.bound.field && !R.bound.cell && !R.bound.arraySpine)

/-- Whether a callee `EffectSpec` keeps every pre-existing location unchanged. -/
def specStepKeepsAll (csp : CallEffects.EffectSpec) : Bool :=
  csp.dflt == .keep && csp.entries.all fun (_, δ) => δ == .keep

private theorem specStep_bnd_of_bound {n : Nat} {W : WorldT n} {h : Heap} {σ : Env}
    {csp : CallEffects.EffectSpec} {δ0 : Change} {loc : Nat} {role : Role}
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hwf : csp.wf = true) (hdflt : csp.dflt.le δ0 = true)
    (hentries : ∀ e ∈ csp.entries, e.2.le δ0 = true ∨ e.1.bound.contains role.kind = false)
    (hlt : loc < h.length) (hrole : roleAt W loc = some role) :
    (csp.bnd (WorldPreds.ofWorld W) σ h loc).le δ0 = true := by
  have hcov : ∀ c ∈ csp.cov (WorldPreds.ofWorld W) σ h loc, c.le δ0 = true := by
    intro c hc
    obtain ⟨R, hmem, hme⟩ : ∃ R, (R, c) ∈ csp.entries ∧ R.mem (WorldPreds.ofWorld W) σ h loc = true := by
      simpa [EffectSpec.cov] using hc
    rcases hentries (R, c) hmem with hle | hnb
    · exact hle
    · cases hr : R with
      | base r =>
        obtain ⟨role', hrole', hbd⟩ := Region.bound_sound hok hσ r hlt (by simpa [EffectRegion.mem, hr] using hme)
        rw [hrole] at hrole'; cases hrole'
        simp only [hr, EffectRegion.bound] at hnb; rw [hnb] at hbd; cases hbd
      | reach x acc =>
        have hwfE : (EffectRegion.reach x acc).wf = true := by
          have := List.all_eq_true.mp hwf (R, c) hmem; rwa [hr] at this
        obtain ⟨-, role', hrole', hbd, -⟩ := reachMem_role hok hσ hwfE (by simpa [EffectRegion.mem, hr] using hme)
        rw [hrole] at hrole'; cases hrole'
        simp only [hr, EffectRegion.bound] at hnb; rw [hnb] at hbd; cases hbd
      | modState =>
        simp only [hr, EffectRegion.bound, KindSet.all, KindSet.contains] at hnb
        cases hk : role.kind <;> rw [hk] at hnb <;> cases hnb
      | fields =>
        obtain ⟨role', hrole', hbd⟩ := isFieldLoc_role (by simpa [hr, EffectRegion.mem, WorldPreds.ofWorld] using hme)
        rw [hrole] at hrole'; cases hrole'
        simp only [hr, EffectRegion.bound] at hnb; rw [hnb] at hbd; cases hbd
  unfold EffectSpec.bnd
  cases hc : csp.cov (WorldPreds.ofWorld W) σ h loc with
  | nil => exact hdflt
  | cons x xs =>
    exact maxChanges_le_of_all fun c hcm => hcov c (by rw [hc]; exact hcm)

private theorem post_of_specStepSpines {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec} {δ0 : Change}
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hwf : csp.wf = true) (hdflt : csp.dflt.le δ0 = true)
    (hentries : ∀ e ∈ csp.entries, e.2.le δ0 = true ∨ (e.1.bound.arraySpine = false ∧ e.1.bound.viewSpine = false))
    (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h') :
    Post [(.cls .values, .any), (.cls .spines, δ0)] σ h h' := by
  refine ⟨hsp.1, fun loc v hv => ?_⟩
  obtain ⟨w, hw, hch⟩ := hsp.2 loc v hv
  refine ⟨w, hw, ?_⟩
  have hlt : loc < h.length := (List.getElem?_eq_some_iff.mp hv).1
  cases hisa : isArr v with
  | false =>
    right
    refine ⟨(.cls .values, .any), .head _, ?_, trivial⟩
    simp only [Region.mem, hv, Selector.selects, Selector.values, Selector.has]
    cases hv' : v <;> simp_all [isArr, contentsCategory]
  | true =>
    have hlenW : h.length = (entries W).length := by simpa using hok.1.1
    have hr_ex : ∃ role, roleAt W loc = some role :=
      ⟨(roles W)[loc]'(by simp [roles]; omega), List.getElem?_eq_getElem (by simp [roles]; omega)⟩
    obtain ⟨role, hrole⟩ := hr_ex
    obtain ⟨v1, hv1, hshape, -⟩ := hok.2 loc role hrole
    rw [hv] at hv1; cases hv1
    have hsp_kind : role.kind = .arraySpine ∨ role.kind = .viewSpine := by
      cases hb : role.base with
      | spine sf =>
        cases sf with
        | array => exact .inl (by simp [Role.kind, hb, BaseRole.kind])
        | view _ _ _ => exact .inr (by simp [Role.kind, hb, BaseRole.kind])
      | field _ | cell _ | elem =>
        rw [Cat, hb] at hshape
        cases v <;> simp [isSourceVal, isArr] at hshape hisa
      | identity =>
        rw [Cat, hb] at hshape
        subst hshape; simp [isArr] at hisa
    have hle : (csp.bnd (WorldPreds.ofWorld W) σ h loc).le δ0 = true :=
      specStep_bnd_of_bound hok hσ hwf hdflt (fun e he => by
        rcases hentries e he with h1 | ⟨ha, hv'⟩
        · exact .inl h1
        · exact .inr (by rcases hsp_kind with hk | hk <;> simp [KindSet.contains, hk, ha, hv'])) hlt hrole
    right
    refine ⟨(.cls .spines, δ0), .tail _ (.head _), ?_, hch.mono hle⟩
    simp only [Region.mem, hv, Selector.selects, Selector.spines, Selector.has]
    cases hv' : v <;> simp_all [isArr, contentsCategory]

theorem post_of_specStepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hse : specStepSpinesExtend csp = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h') :
    Post [(.cls .values, .any), (.cls .spines, .extend)] σ h h' := by
  simp only [specStepSpinesExtend, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hse
  exact post_of_specStepSpines hok hσ hse.1.1 hse.1.2 hse.2 hsp

theorem post_of_specStepSpinesWithin {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hsw : specStepSpinesWithin csp = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h') :
    Post [(.cls .values, .any), (.cls .spines, .grow)] σ h h' := by
  simp only [specStepSpinesWithin, specSpinesGrow, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hsw
  exact post_of_specStepSpines hok hσ hsw.1 hsw.2.1 hsw.2.2 hsp

theorem isSpineCell_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint}
    (hse : stepSpinesExtend Φ = true) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hp : Post Φ σ h h') {l : Nat} (hsp : isSpineCell h l = true) :
    isSpineCell h' l = true := by
  simp only [isSpineCell, List.any_eq_true] at hsp ⊢
  obtain ⟨sv, hv_mem, hs_mem⟩ := hsp
  obtain ⟨s, hget⟩ := List.mem_iff_getElem?.mp hv_mem
  have hslt : s < h.length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨sv', hget', hch⟩ := hp.2 s sv hget
  refine ⟨sv', List.mem_of_getElem? hget', ?_⟩
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact hs_mem
  · have h1 := List.all_eq_true.mp hse (r, δ) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with hleE | ⟨hna, hnv⟩
    · have hex := hδ.mono hleE
      rcases hex with rfl | ⟨_, hna', _⟩ | ⟨xs, extra, rfl, rfl, -, -⟩
      · exact hs_mem
      · cases sv <;> simp [spineEntries, isArr] at hs_mem hna'
      · simp only [spineEntries, List.contains_iff_mem, List.mem_append] at hs_mem ⊢
        exact .inl hs_mem
    · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hslt
      simp only [Region.mem, hget, Selector.selects, Selector.has] at hcat
      cases sv with
      | arr _ => simp [contentsCategory, hna] at hcat
      | viewSpine _ _ _ => simp [contentsCategory, hnv] at hcat
      | _ => simp [spineEntries] at hs_mem

theorem cellKey_kept_of_specStepKeepsCellKey {n : Nat} {W : WorldT n} {σ : Env} {wp : WorldPreds}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hkc : specStepKeepsCellKey csp = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hsp : csp.Holds wp σ h h')
    {obj : Val} {loc : Nat} (hro : RefsOk W obj) (hlk : (fieldsOf obj).lookup cellKey = some loc) :
    h'[loc]? = h[loc]? := by
  have hrole : (∃ o, roleAt W loc = some ⟨.field cellKey, o⟩) ∨ (∃ o, roleAt W loc = some ⟨.cell cellKey, o⟩) := by
    cases obj with
    | objAt fs cd oid =>
      simp only [fieldsOf] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := hro _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hr : roleAt W loc with
      | none => rw [hr] at hsr; cases hsr
      | some r =>
        cases r with
        | mk base owner =>
          cases base with
          | field k => rw [hr] at hsr; exact .inl ⟨owner, by rw [hsr.1]⟩
          | cell k => rw [hr] at hsr; exact .inr ⟨owner, by rw [hsr.1]⟩
          | spine sp =>
            cases sp with
            | array => rw [hr] at hsr; simp [SlotRole, cellKey, arraySpineKey] at hsr
            | view _ _ _ => rw [hr] at hsr; simp [SlotRole] at hsr
          | elem | identity => rw [hr] at hsr; simp [SlotRole] at hsr
    | _ => simp [fieldsOf] at hlk
  have hlt : loc < h.length := by
    have hlen : h.length = (entries W).length := by simpa using hok.1.1
    rcases hrole with ⟨_, hr⟩ | ⟨_, hr⟩ <;> (have := roleAt_lt hr; omega)
  obtain ⟨v0, hv0⟩ : ∃ v0, h[loc]? = some v0 := ⟨h[loc]'hlt, List.getElem?_eq_getElem hlt⟩
  obtain ⟨w, hw, hch⟩ := hsp.2 loc v0 hv0
  simp only [specStepKeepsCellKey, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hkc
  obtain ⟨⟨hwf, hdflt⟩, hentries⟩ := hkc
  have hcov : ∀ c ∈ csp.cov wp σ h loc, c = .keep := by
    intro c hc
    obtain ⟨R, hmem, hme⟩ : ∃ R, (R, c) ∈ csp.entries ∧ R.mem wp σ h loc = true := by
      simpa [EffectSpec.cov] using hc
    have h1 := hentries (R, c) hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (rfl | hemp) | hap
    · rfl
    · have hbd_kind : ∀ (role : Role), roleAt W loc = some role → R.bound.contains role.kind = true → False := by
        intro role hrole' hbd
        have hkc' : (Footprints.slotBound cellKey).contains role.kind = true := by
          rcases hrole with ⟨o, hr'⟩ | ⟨o, hr'⟩ <;> (rw [hr'] at hrole'; cases hrole'; simp [Footprints.slotBound, cellKey, arraySpineKey, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells])
        have := KindSet.inter_isEmpty hemp hbd
        rw [hkc'] at this; cases this
      cases hr : R with
      | base r =>
        obtain ⟨role', hrole', hbd⟩ := Region.bound_sound hok hσ r hlt (by simpa [EffectRegion.mem, hr] using hme)
        exact False.elim (hbd_kind role' hrole' (by simpa [hr, EffectRegion.bound] using hbd))
      | reach x acc =>
        have hwfE : (EffectRegion.reach x acc).wf = true := by
          have := List.all_eq_true.mp hwf (R, c) hmem; rwa [hr] at this
        obtain ⟨-, role', hrole', hbd, -⟩ := reachMem_role hok hσ hwfE (by simpa [EffectRegion.mem, hr] using hme)
        exact False.elim (hbd_kind role' hrole' (by simpa [hr, EffectRegion.bound] using hbd))
      | modState =>
        rcases hrole with ⟨o, hr'⟩ | ⟨o, hr'⟩ <;>
          exact False.elim (hbd_kind _ hr' (by simp [hr, EffectRegion.bound, KindSet.all, KindSet.contains, Role.kind, BaseRole.kind]))
      | fields =>
        rcases hrole with ⟨o, hr'⟩ | ⟨o, hr'⟩ <;>
          exact False.elim (hbd_kind _ hr' (by simp [hr, EffectRegion.bound, KindSet.fieldsAndCells, KindSet.contains, Role.kind, BaseRole.kind]))
    · cases hr : R with
      | base r =>
        simp only [hr] at hap hme
        have hrm : r.mem σ h loc = true := by simpa [EffectRegion.mem] using hme
        unfold Region.keysApart at hap
        split at hap
        · rename_i a c' ha hc'
          have hc_eq : c' = cellKey := by
            simp only [Region.key?, cellKey, arraySpineKey] at hc'
            exact (Option.some.inj hc').symm
          subst hc_eq
          obtain ⟨role, hrole', hrk⟩ := Region.key_sound hok hσ r ha hrm
          rcases hrole with ⟨_, hr'⟩ | ⟨_, hr'⟩
          · rw [hr'] at hrole'; cases hrole'; simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hap
          · rw [hr'] at hrole'; cases hrole'; simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hap
        · cases hap
      | _ => simp only [hr] at hap; cases hap
  have hbnd : csp.bnd wp σ h loc = .keep := by
    unfold EffectSpec.bnd
    cases hc : csp.cov wp σ h loc with
    | nil => exact hdflt
    | cons x xs =>
      have hle : (maxChanges (x :: xs)).le .keep = true :=
        maxChanges_le_of_all fun c hcm => by rw [hcov c (by rw [hc]; exact hcm)]; rfl
      cases hm' : maxChanges (x :: xs) with
      | keep => exact hm'
      | _ => rw [hm'] at hle; cases hle
  rw [hbnd] at hch; subst hch
  rw [hw, hv0]

theorem readPath_eq_of_specStepKeepsFields {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hkf : specStepKeepsFields csp = true)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hsp : csp.Holds (WorldPreds.ofWorld W) σ h h') :
    ∀ {q : List String} {v : Val}, RefsOk W v →
      HeapKnowledge.readPath h' v q = HeapKnowledge.readPath h v q
  | [], _, _ => rfl
  | f :: rest, v, hv => by
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath]
      cases hlk : fs.lookup (.str f) with
      | none => rfl
      | some loc =>
        have hsr : SlotRole (.str f) (roleAt W loc) :=
          hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
        cases hrl : roleAt W loc with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          have hlt : loc < h.length := by
            have := roleAt_lt hrl
            have hlen : h.length = (entries W).length := by simpa using hok.1.1
            omega
          obtain ⟨u, hu, -, hru⟩ := hok.2 loc role hrl
          obtain ⟨u', hu', hch⟩ := hsp.2 loc u hu
          have hkf' := hkf
          simp only [specStepKeepsFields, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            Bool.or_eq_true, Bool.not_eq_true'] at hkf'
          have hle : (csp.bnd (WorldPreds.ofWorld W) σ h loc).le .keep = true :=
            specStep_bnd_of_bound hok hσ hkf'.1.1 (by rw [hkf'.1.2]; rfl) (fun e he => by
              rcases hkf'.2 e he with heq | ⟨⟨hnf, hnc⟩, hna⟩
              · exact .inl (by rw [heq]; rfl)
              · right
                cases role with
                | mk b o =>
                  cases b with
                  | field _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnf]
                  | cell _ => simp [Role.kind, BaseRole.kind, KindSet.contains, hnc]
                  | spine sf =>
                    cases sf with
                    | array => simp [Role.kind, BaseRole.kind, KindSet.contains, hna]
                    | view _ _ _ => simp [SlotRole] at hsr
                  | elem | identity => simp [SlotRole] at hsr) hlt hrl
          have heq : u' = u := hch.mono hle
          subst heq
          simp only [hu, hu']
          exact readPath_eq_of_specStepKeepsFields hkf hok hσ hsp hru
    | _ => rfl

theorem all_kept_of_specStepKeepsAll {σ : Env} {wp : WorldPreds}
    {h h' : Heap} {csp : CallEffects.EffectSpec}
    (hka : specStepKeepsAll csp = true) (hsp : csp.Holds wp σ h h')
    {loc : Nat} (hlt : loc < h.length) : h'[loc]? = h[loc]? := by
  simp only [specStepKeepsAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hka
  obtain ⟨v0, hv0⟩ : ∃ v0, h[loc]? = some v0 := ⟨h[loc]'hlt, List.getElem?_eq_getElem hlt⟩
  obtain ⟨w, hw, hch⟩ := hsp.2 loc v0 hv0
  have hbnd : (csp.bnd wp σ h loc).le .keep = true := by
    unfold EffectSpec.bnd
    cases hc : csp.cov wp σ h loc with
    | nil => rw [hka.1]; rfl
    | cons x xs =>
      refine maxChanges_le_of_all fun c hcm => ?_
      have hc_mem : c ∈ csp.cov wp σ h loc := by rw [hc]; exact hcm
      obtain ⟨R, hmem, -⟩ : ∃ R, (R, c) ∈ csp.entries ∧ R.mem wp σ h loc = true := by
        simpa [EffectSpec.cov] using hc_mem
      have heq : c = .keep := hka.2 (R, c) hmem
      rw [heq]; rfl
  have heq : w = v0 := hch.mono hbnd
  subst heq; rw [hw, hv0]

/-! ## Public entry slots, path preservation, and `sameViewBufH` invariance -/

/-- Whether entry slot `x` is known to be public (`DirectNoConfined W₀ (entry x)`)
under `pub` and entry width `inWidth`. -/
def isPublicSlot (pub : Option (List Nat)) (inWidth : Nat) (x : Nat) : Bool :=
  match pub with
  | none => false
  | some mh => decide (x < inWidth) && !mh.contains x

/-- Whether `spec` guarantees every location `l < initial.length` in concrete
region `r` keeps its exact contents (`h[l]? = initial[l]?`). -/
def specKeepsBaseRegion (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (r : Region) : Bool :=
  spec.dflt == .keep &&
  spec.entries.all fun (R, δ) =>
    δ == .keep ||
    match R with
    | .base b => (r.bound.inter b.bound).isEmpty || r.keysApart b
    | .reach _ _ => R.disjointBase r
    | .modState => match ModuleOwnership.rootOf r with
      | some x => isPublicSlot pub inWidth x
      | none => false
    | .fields => (r.bound.inter KindSet.fieldsAndCells).isEmpty

theorem specKeepsBaseRegion_sound {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {pub : Option (List Nat)} {inWidth : Nat} {r : Region}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hk : specKeepsBaseRegion spec pub inWidth r = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem entry initial l = true) :
    h[l]? = initial[l]? := by
  simp only [specKeepsBaseRegion, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨hdflt, hall⟩ := hk
  have hbnd : spec.bnd (WorldPreds.ofWorld W₀) entry initial l = .keep := by
    have hcov : ∀ c ∈ spec.cov (WorldPreds.ofWorld W₀) entry initial l, c = .keep := by
      intro c hc
      obtain ⟨R, hmem, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem (WorldPreds.ofWorld W₀) entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := hall (R, c) hmem
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with rfl | hdisj
      · rfl
      · exfalso
        cases R with
        | base b =>
          simp only [Bool.or_eq_true] at hdisj
          rcases hdisj with hbd | hka
          · obtain ⟨r1, hr1, hk1⟩ := Region.bound_sound hok₀ hρ₀ r hlt₀ hrm
            obtain ⟨r2, hr2, hk2⟩ := Region.bound_sound hok₀ hρ₀ b hlt₀ (by simpa [EffectRegion.mem] using hme)
            rw [hr1] at hr2; cases hr2
            have := KindSet.inter_isEmpty hbd hk1
            rw [hk2] at this; cases this
          · unfold Region.keysApart at hka
            split at hka
            · rename_i a k ha hk'
              obtain ⟨r1, hr1, hk1⟩ := Region.key_sound hok₀ hρ₀ r ha hrm
              obtain ⟨r2, hr2, hk2⟩ := Region.key_sound hok₀ hρ₀ b hk' (by simpa [EffectRegion.mem] using hme)
              rw [hr1] at hr2; cases hr2
              rw [hk1] at hk2; cases hk2
              simp at hka
            · cases hka
        | reach x acc =>
          have hwfE : (EffectRegion.reach x acc).wf = true := List.all_eq_true.mp hwf (.reach x acc, c) hmem
          exact EffectRegion.disjointBase_sound hok₀ hρ₀ hρ₀ (WorldPreds.fieldOk_ofWorld W₀) hwfE hdisj hlt₀ hrm hme
        | modState =>
          cases hrt : ModuleOwnership.rootOf r with
          | none => rw [hrt] at hdisj; cases hdisj
          | some x =>
            rw [hrt] at hdisj
            cases hpub_eq : pub with
            | none => simp [isPublicSlot, hpub_eq] at hdisj
            | some mh =>
              simp only [isPublicSlot, hpub_eq, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true'] at hdisj
              have hnm : x ∉ mh := fun hm => by
                have := List.contains_iff_mem.mpr hm
                rw [hdisj.2] at this; cases this
              rw [hpub_eq] at hpub
              have hnc := ModuleOwnership.confined_region_disjoint hpub.1 (hpub.2 x hdisj.1 hnm) r hrt hrm
              simp only [EffectRegion.mem, WorldPreds.ofWorld, hnc] at hme; cases hme
        | fields =>
          obtain ⟨r1, hr1, hk1⟩ := Region.bound_sound hok₀ hρ₀ r hlt₀ hrm
          obtain ⟨r2, hr2, hk2⟩ := isFieldLoc_role hme
          rw [hr1] at hr2; cases hr2
          have := KindSet.inter_isEmpty hdisj hk1
          rw [hk2] at this; cases this
    unfold EffectSpec.bnd
    cases hc : spec.cov (WorldPreds.ofWorld W₀) entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hmx := maxChanges_mem_of_ne_nil (cs := x :: xs) (by simp)
      exact hcov _ (by rw [hc]; exact hmx)
  obtain ⟨v0, hv0⟩ : ∃ v0, initial[l]? = some v0 := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
  obtain ⟨v', hv', hch⟩ := hholds.2 l v0 hv0
  rw [hbnd] at hch; subst hch
  rw [hv0, hv']

/-- Whether `spec` keeps every prefix field along `p` from `(x, pfx)` unchanged. -/
def specKeepsPathAux (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (x : Nat) (pfx : List String) : List String → Bool
  | [] => true
  | f :: rest =>
    specKeepsBaseRegion spec pub inWidth (.path x pfx (.str f)) &&
    specKeepsPathAux spec pub inWidth x (pfx ++ [f]) rest

def specKeepsPath (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (x : Nat) (p : List String) : Bool :=
  specKeepsPathAux spec pub inWidth x [] p

private theorem readPath_eq_of_specKeepsPathAux {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {pub : Option (List Nat)} {inWidth x : Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h) :
    ∀ (p pfx : List String) (v : Val),
      HeapKnowledge.readPath initial (entry x) pfx = some v →
      specKeepsPathAux spec pub inWidth x pfx p = true →
      HeapKnowledge.readPath h v p = HeapKnowledge.readPath initial v p
  | [], _, _, _, _ => rfl
  | f :: rest, pfx, v, hpre, hkp => by
    simp only [specKeepsPathAux, Bool.and_eq_true] at hkp
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath]
      cases hlk : fs.lookup (.str f) with
      | none => rfl
      | some loc =>
        have hrv : RefsOk W₀ (.objAt fs cd oid) := readPath_refsOk_local hok₀ (hρ₀ x) hpre
        have hsr : SlotRole (.str f) (roleAt W₀ loc) :=
          hrv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
        have hlt₀ : loc < initial.length := by
          cases hrl : roleAt W₀ loc with
          | none => rw [hrl] at hsr; cases hsr
          | some _ =>
            have := roleAt_lt hrl
            have hlen : initial.length = (entries W₀).length := by simpa using hok₀.1.1
            omega
        have hrm : (Region.path x pfx (.str f)).mem entry initial loc = true := by
          simp [Region.mem, hpre, fieldsOf, hlk]
        have heq := specKeepsBaseRegion_sound hok₀ hρ₀ hpub hwf hholds hkp.1 hlt₀ hrm
        simp only [heq]
        cases hget : initial[loc]? with
        | none => rfl
        | some u =>
          have hpre' : HeapKnowledge.readPath initial (entry x) (pfx ++ [f]) = some u := by
            simp [Footprints.readPath_append, hpre, HeapKnowledge.readPath, hlk, hget]
          exact readPath_eq_of_specKeepsPathAux hok₀ hρ₀ hpub hwf hholds rest (pfx ++ [f]) u hpre' hkp.2
    | _ => rfl

theorem readPath_eq_of_specKeepsPath {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {pub : Option (List Nat)} {inWidth x : Nat} {p : List String}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hkp : specKeepsPath spec pub inWidth x p = true) :
    HeapKnowledge.readPath h (entry x) p = HeapKnowledge.readPath initial (entry x) p :=
  readPath_eq_of_specKeepsPathAux hok₀ hρ₀ hpub hwf hholds p [] (entry x) rfl hkp

/-- Whether `spec` guarantees every spine reachable from entry slot `x` changes
at most by `grow`, allowing `.modState` when `x` is a public entry slot. -/
def specSpinesGrowFor (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat) (x : Nat) : Bool :=
  spec.dflt.le .grow &&
  spec.entries.all fun (R, δ) =>
    δ.le .grow ||
    match R with
    | .modState => isPublicSlot pub inWidth x
    | _ => !R.bound.arraySpine && !R.bound.viewSpine

theorem cellsFrom_of_specSpinesGrowFor {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} {pub : Option (List Nat)} {inWidth x : Nat} {p : List String} {v : Val}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hsg : specSpinesGrowFor spec pub inWidth x = true)
    (hrp : HeapKnowledge.readPath initial (entry x) p = some v) :
    CellsFrom initial h v := by
  have hv : RefsOk W₀ v := readPath_refsOk_local hok₀ (hρ₀ x) hrp
  simp only [specSpinesGrowFor, Bool.and_eq_true, List.all_eq_true] at hsg
  obtain ⟨hdflt, hentries⟩ := hsg
  have hgrow_loc : ∀ s, s < initial.length →
      (Region.path x p arraySpineKey).mem entry initial s = true ∨ (Region.spine x p).mem entry initial s = true →
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W₀ s = some ⟨.spine (.view f m bf), o⟩) →
      (spec.bnd (WorldPreds.ofWorld W₀) entry initial s).le .grow = true := by
    intro s hs hrmS hsp
    have hcov : ∀ e ∈ spec.entries, e.1.mem (WorldPreds.ofWorld W₀) entry initial s = true → e.2.le .grow = true := by
      intro e he hme
      have h1 := hentries e he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · exfalso
        cases hr : e.1 with
        | base r =>
          simp only [hr, Bool.and_eq_true, Bool.not_eq_true'] at hdisj
          obtain ⟨hna, hnv⟩ := hdisj
          obtain ⟨role, hrole, hbd⟩ := Region.bound_sound hok₀ hρ₀ r hs (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, Role.kind, BaseRole.kind, KindSet.contains] at hna hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, Role.kind, BaseRole.kind, KindSet.contains] at hnv hbd
            rw [hnv] at hbd; cases hbd
        | reach y acc =>
          simp only [hr, Bool.and_eq_true, Bool.not_eq_true'] at hdisj
          obtain ⟨hna, hnv⟩ := hdisj
          have hwfE : (EffectRegion.reach y acc).wf = true := by
            have := List.all_eq_true.mp hwf e he; rwa [hr] at this
          obtain ⟨-, role, hrole, hbd, -⟩ := reachMem_role hok₀ hρ₀ hwfE (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, Role.kind, BaseRole.kind, KindSet.contains] at hna hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, Role.kind, BaseRole.kind, KindSet.contains] at hnv hbd
            rw [hnv] at hbd; cases hbd
        | modState =>
          simp only [hr] at hdisj hme
          cases hpub_eq : pub with
          | none => simp [isPublicSlot, hpub_eq] at hdisj
          | some mh =>
            simp only [isPublicSlot, hpub_eq, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hdisj
            have hnm : x ∉ mh := fun hm => by
              have := List.contains_iff_mem.mpr hm
              rw [hdisj.2] at this; cases this
            rw [hpub_eq] at hpub
            have hnc : isConfined W₀ s = false := by
              rcases hrmS with hm1 | hm2
              · exact ModuleOwnership.confined_region_disjoint hpub.1 (hpub.2 x hdisj.1 hnm) _ rfl hm1
              · exact ModuleOwnership.confined_region_disjoint hpub.1 (hpub.2 x hdisj.1 hnm) _ rfl hm2
            simp only [EffectRegion.mem, WorldPreds.ofWorld, hnc] at hme; cases hme
        | fields =>
          simp only [hr, EffectRegion.mem, WorldPreds.ofWorld, isFieldLoc] at hme
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
          · rw [ha] at hme; cases hme
          · rw [hv'] at hme; cases hme
    unfold EffectSpec.bnd
    cases hf : spec.cov (WorldPreds.ofWorld W₀) entry initial s with
    | nil => exact hdflt
    | cons c0 cs =>
      apply maxChanges_le_of_all
      intro c hc
      have hmem : c ∈ spec.cov (WorldPreds.ofWorld W₀) entry initial s := by rw [hf]; exact hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem (WorldPreds.ofWorld W₀) entry initial s = true := by
        simpa [EffectSpec.cov] using hmem
      exact hcov (R, c) he hme
  intro c hc hlt
  have check_spine : ∀ {s : Nat},
      ((Region.path x p arraySpineKey).mem entry initial s = true ∨ (Region.spine x p).mem entry initial s = true) →
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m bf, roleAt W₀ s = some ⟨.spine (.view f m bf), o⟩) →
      some c ∈ entriesAt h (some s) → some c ∈ entriesAt initial (some s) := by
    intro s hrmS hsp hch
    have hltS : s < initial.length := by
      have hlenW : (entries W₀).length = initial.length := by
        have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, bf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, initial[s]? = some w₀ := ⟨initial[s]'hltS, List.getElem?_eq_getElem hltS⟩
    obtain ⟨w', hw', hch0⟩ := hholds.2 s w₀ hw₀
    have hle := hgrow_loc s hltS hrmS hsp
    have hgrow := hch0.mono hle
    simp only [entriesAt, hw₀, hw', Option.bind_some] at hch ⊢
    rcases hgrow with rfl | ⟨xs, ys, rfl, rfl, -, hcells, -⟩ | ⟨-, hna, -⟩ | ⟨f, bf, cs, cs', rfl, rfl, -, hview⟩
    · exact hch
    · simp only [spineEntries, Option.getD_some] at hch ⊢
      rcases hcells c hch with h1 | h2
      · exact h1
      · omega
    · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, bf, hv'⟩
      · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok₀.2 s ⟨.spine .array, o⟩ ha
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
      · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok₀.2 s ⟨.spine (.view f m bf), o⟩ hv'
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
    · simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hch ⊢
      obtain ⟨c', hc', rfl⟩ := hch
      rcases hview c' hc' with h1 | h2
      · exact ⟨c', h1, rfl⟩
      · omega
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W₀ s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        have hrmS : (Region.path x p arraySpineKey).mem entry initial s = true := by
          simp [Region.mem, hrp, fieldsOf, ho]
        cases hrs : roleAt W₀ s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array => exact check_spine (.inl hrmS) (.inl ⟨owner, hrs⟩) (by simpa [fieldsOf, ho] using hc)
              | view f m b => rw [hrs] at hsr; simp [SlotRole] at hsr
            | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hsr.1
          have hrmS : (Region.spine x p).mem entry initial sp = true := by
            simp [Region.mem, hrp, HeapKnowledge.elementsOf, hnone]
          obtain ⟨bv, ov, hov⟩ := hsr.2
          exact check_spine (.inr hrmS) (.inr ⟨ov, f, m, bv, hov⟩) hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

/-! ## Fresh-array-or-inert helpers -/

/-- A value `u` is either a freshly allocated plain array (`FreshRegionAt`)
or an inert primitive with no own fields and no descriptor spine. -/
def FreshArrOrInert (b : Nat) (h : Heap) (u : Val) : Prop :=
  FreshRegionAt b h u ∨ (fieldsOf u = [] ∧ HeapKnowledge.descriptorSpine u = none)

theorem FreshArrOrInert.of_stepSpinesExtend {n b : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {u : Val}
    (hse : stepSpinesExtend Φ = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hf : FreshArrOrInert b h u) : FreshArrOrInert b h' u :=
  hf.imp (fun hfr => freshRegionAt_of_stepSpinesExtend hse hbm hok hσ hp hfr) id

theorem FreshArrOrInert.of_stepSpinesWithin {n b : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {u : Val}
    (hsw_check : stepSpinesWithin Φ posts = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hf : FreshArrOrInert b h u) : FreshArrOrInert b h' u :=
  hf.imp (fun hfr => freshRegionAt_of_stepSpinesWithin hsw_check hbm hok hσ hp hsw hfr) id

theorem FreshArrOrInert.freshIfSpine {b : Nat} {h : Heap} {u : Val}
    (hf : FreshArrOrInert b h u) : FreshIfSpine b u := by
  rcases hf with hfr | ⟨hfs, _⟩
  · exact hfr.freshAt.ifSpine
  · intro sp hsp
    have hlk := Footprints.spineOf_lookup hsp
    rw [hfs] at hlk; cases hlk

theorem FreshArrOrInert.freshCells {n b : Nat} {W : WorldT n} {h : Heap} {u : Val}
    (hru : RefsOk W u) (hf : FreshArrOrInert b h u) : FreshCells b h u := by
  rcases hf with hfr | ⟨hfs, hds⟩
  · exact hfr.freshCells (hfr.noDescriptorSpine hru)
  · intro c hc; simp [spineCells, hfs, hds, entriesAt] at hc

/-! ## Semantic invariant and per-node checker -/

/-- The semantic invariant maintained at `(l, ρ, h)` relative to `(W₀, entry, initial)`:
the accumulated effect satisfies `spec.Holds (WorldPreds.ofWorld W₀) entry initial h`,
the heap only grows, and every fact in `tbl.at l` holds. -/
structure SpecAt (spec : CallEffects.EffectSpec) {n₀ : Nat} (W₀ : WorldT n₀) (tbl : Table)
    (entry : Env) (initial : Heap) (l : Nat) (ρ : Env) (h : Heap) : Prop where
  holds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h
  len : initial.length ≤ h.length
  links : ∀ p ∈ (tbl.at l).links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (ρ p.1)
  freshSpines : ∀ j ∈ (tbl.at l).freshSpines, ∃ ls, ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c
  freshArr : ∀ j ∈ (tbl.at l).freshArr, FreshRegionAt initial.length h (ρ j)
  freshArrNull : ∀ j ∈ (tbl.at l).freshArrNull, FreshArrOrInert initial.length h (ρ j)
  freshObj : ∀ j ∈ (tbl.at l).freshObj, FreshObjOrInert initial.length (ρ j)
  freshObjExact : ∀ j ∈ (tbl.at l).freshObjExact, FreshObjectAt initial.length (ρ j)
  freshObjArr : ∀ j ∈ (tbl.at l).freshObjArr, FreshObjArrAt initial.length h (ρ j)
  freshView : ∀ p ∈ (tbl.at l).freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u →
    FreshViewOrInert initial.length h u
  freshViewCells : ∀ p ∈ (tbl.at l).freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u →
    FreshCells initial.length h u
  orFresh : ∀ p ∈ (tbl.at l).orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)
  orFreshCell : ∀ p ∈ (tbl.at l).orFreshCell,
    FreshObjectAt initial.length (ρ p.1) ∧
    ∃ loc v, (fieldsOf (ρ p.1)).lookup cellKey = some loc ∧
      h[loc]? = some v ∧ OrFreshPath initial h (entry p.2.1) p.2.2 v
  modOwned : ∀ j ∈ (tbl.at l).modOwned, ConfinedOrFresh initial.length W₀ (ρ j)
  modOwnedArr : ∀ j ∈ (tbl.at l).modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j)
  modOwnedView : ∀ j ∈ (tbl.at l).modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j)
  modNested : ∀ j ∈ (tbl.at l).modNested, ConfinedNested initial.length W₀ (ρ j)
  modLazy : ∀ j ∈ (tbl.at l).modLazy,
    ConfinedOrFresh initial.length W₀ (ρ j) ∧
    ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
      ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
        ConfinedOrFreshBuffer initial.length W₀ h u
  modClosure : ∀ j ∈ (tbl.at l).modClosure, ConfinedClosure initial.length W₀ (ρ j)
  modGetFn : ∀ p ∈ (tbl.at l).modGetFn, ConfinedGetPair initial.length W₀ (ρ p.1) (ρ p.2)
  inert : ∀ j ∈ (tbl.at l).inert, fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none
  purePrefix : (tbl.at l).purePrefix = true → ∀ loc < initial.length, h[loc]? = initial[loc]?
  spinesExtendPrefix : (tbl.at l).spinesExtendPrefix = true → ∀ loc < initial.length, isSpineCell initial loc = true → isSpineCell h loc = true
  linkOrInert : ∀ p ∈ (tbl.at l).linkOrInert, ρ p.1 = entry p.2 ∨ (fieldsOf (ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (ρ p.1) = none)

/-- Check that `tbl.at start` holds on function entry given confinement seed `ce`:
every link is an identity link `(j, j, [])`, all fresh / orFresh / inert lists are empty,
and every confined slot list is contained in `ce`. -/
def checkStartEntry (tbl : Table) (start : Nat) (ce : ConfinedEntry := {}) : Bool :=
  let st := tbl.at start
  st.links.all (fun p => p.1 == p.2.1 && p.2.2.isEmpty) &&
  st.freshSpines.isEmpty &&
  st.freshArr.isEmpty &&
  st.freshArrNull.isEmpty &&
  st.freshObj.isEmpty &&
  st.freshObjExact.isEmpty &&
  st.freshObjArr.isEmpty &&
  st.freshView.isEmpty &&
  st.freshViewCells.isEmpty &&
  st.orFresh.isEmpty &&
  st.orFreshCell.isEmpty &&
  st.modOwned.all ce.modOwned.contains &&
  st.modOwnedArr.all ce.modOwnedArr.contains &&
  st.modOwnedView.all ce.modOwnedArr.contains &&
  st.modNested.all ce.modNested.contains &&
  st.modLazy.all ce.modLazy.contains &&
  st.modClosure.all ce.modClosure.contains &&
  st.modGetFn.isEmpty &&
  st.inert.isEmpty &&
  st.linkOrInert.isEmpty &&
  st.freshClosures.isEmpty &&
  !st.throwOnly

theorem specAt_start {spec : CallEffects.EffectSpec} {n₀ : Nat} {W₀ : WorldT n₀}
    {tbl : Table} {start : Nat} {ce : ConfinedEntry}
    {entry : Env} {initial : Heap}
    (hstart : checkStartEntry tbl start ce = true)
    (hce : ce.HoldsAlways initial W₀ entry) :
    SpecAt spec W₀ tbl entry initial start entry initial := by
  have hce0 := hce.1
  simp only [checkStartEntry, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.isEmpty_iff, List.contains_iff_mem] at hstart
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlinks, hfs⟩, hfa⟩, hfan⟩, hfo⟩, hfoe⟩, hfoa⟩, hfv⟩, hfvc⟩, hof⟩, hofc⟩, hmo⟩, hma⟩, hmv⟩, hmn⟩, hml⟩, hmc⟩, hmg⟩, hin⟩, hli⟩, _⟩, _⟩ := hstart
  refine ⟨EffectSpec.holds_refl spec (WorldPreds.ofWorld W₀) entry initial, Nat.le_refl _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun _ _ _ => rfl), (fun _ _ _ h => h), ?_⟩
  · intro ⟨j, x, q⟩ hm
    have h1 := hlinks (j, x, q) hm
    simp only at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl
  · intro j hm; rw [hfs] at hm; cases hm
  · intro j hm; rw [hfa] at hm; cases hm
  · intro j hm; rw [hfan] at hm; cases hm
  · intro j hm; rw [hfo] at hm; cases hm
  · intro j hm; rw [hfoe] at hm; cases hm
  · intro j hm; rw [hfoa] at hm; cases hm
  · intro p hm; rw [hfv] at hm; cases hm
  · intro p hm; rw [hfvc] at hm; cases hm
  · intro p hm; rw [hof] at hm; cases hm
  · intro p hm; rw [hofc] at hm; cases hm
  · intro j hm; exact hce0.1 j (hmo j hm)
  · intro j hm; exact (hce0.2.1 j (hma j hm)).1
  · intro j hm; exact (hce0.2.1 j (hmv j hm)).2
  · intro j hm; exact hce0.2.2.1 j (hmn j hm)
  · intro j hm; exact hce0.2.2.2.1 j (hml j hm)
  · intro j hm; exact hce0.2.2.2.2 j (hmc j hm)
  · intro p hm; rw [hmg] at hm; cases hm
  · intro j hm; rw [hin] at hm; cases hm
  · intro p hm; rw [hli] at hm; cases hm

/-- Semantic invariant for tracked fresh-capture local closures (`freshClosures`)
at label `l`: `(j, idx, optCapSlots)` guarantees `ρ j` is a closure matching
`fcs[idx]` with runtime captures `caps` where each `some u` equals `ρ u`, each
`none` holds its capture type at every world extending `W₀`, and every mutated
capture is a fresh object (`FreshObjectAt m₀`) or inert. -/
def FreshClosuresAt {ι : Type} (G : NormalGraph ι) (fcs : List (CodeEntry ι)) (tbl : Table)
    {n₀ : Nat} (W₀ : WorldT n₀) (m₀ : Nat) (l : Nat) (ρ : Env) : Prop :=
  ∀ p ∈ (tbl.at l).freshClosures, ∀ ce, fcs[p.2.1]? = some ce →
    ∃ fs oid comp caps,
      ρ p.1 = .objAt fs (.graph ce.arity ce.exprs ce.conts ce.start caps .call false comp) oid ∧
      caps.length = ce.captures.length ∧
      p.2.2.length = ce.captures.length ∧
      (∀ c' ∈ caps, isVal c' = true) ∧
      (∀ ci (hci : ci < caps.length),
        match p.2.2[ci]? with
        | some (some u) => caps[ci] = ρ u
        | some none => ∀ (m : Nat) (hm : m ≤ n₀) (V : WorldT m), WExt (trunc m hm W₀) V →
            meaning G (ce.captures.getD ci []) m V caps[ci]
        | none => False) ∧
      (∀ ci ∈ mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length,
        ∀ hci : ci < caps.length,
          FreshObjectAt m₀ caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none))

theorem freshClosuresAt_empty {ι : Type} (G : NormalGraph ι) (tbl : Table) {n₀ : Nat} (W₀ : WorldT n₀) (m₀ l : Nat) (ρ : Env) :
    FreshClosuresAt G ([] : List (CodeEntry ι)) tbl W₀ m₀ l ρ :=
  fun _ _ _ h => by cases h

theorem freshClosuresAt_start {ι : Type} {G : NormalGraph ι} {fcs : List (CodeEntry ι)}
    {tbl : Table} {n₀ : Nat} {W₀ : WorldT n₀} {start : Nat} {ce : ConfinedEntry} {m₀ : Nat} {ρ : Env}
    (hstart : checkStartEntry tbl start ce = true) :
    FreshClosuresAt G fcs tbl W₀ m₀ start ρ := by
  simp only [checkStartEntry, Bool.and_eq_true, List.isEmpty_iff] at hstart
  intro p hp
  rw [hstart.1.2] at hp; cases hp

/-- `SpecAt` augmented with `FreshClosuresAt` and `throwOnly` dead-to-return tracking. -/
def SpecAtFull {ι : Type} (G : NormalGraph ι) (fcs : List (CodeEntry ι))
    (spec : CallEffects.EffectSpec) (onThrow useThrowOnly : Bool) {n₀ : Nat} (W₀ : WorldT n₀)
    (tbl : Table) (entry : Env) (initial : Heap) (l : Nat) (ρ : Env) (h : Heap) : Prop :=
  (useThrowOnly = true ∧ onThrow = false ∧ (tbl.at l).throwOnly = true) ∨
  (SpecAt spec W₀ tbl entry initial l ρ h ∧ FreshClosuresAt G fcs tbl W₀ initial.length l ρ)

/-! ### Edge transfer -/

def SpecNode.shift (sn : SpecNode) : SpecNode :=
  { links := sn.links.map fun (j, x, q) => (j + 1, x, q)
    freshSpines := sn.freshSpines.map (· + 1)
    freshArr := sn.freshArr.map (· + 1)
    freshArrNull := sn.freshArrNull.map (· + 1)
    freshObj := sn.freshObj.map (· + 1)
    freshObjExact := sn.freshObjExact.map (· + 1)
    freshObjArr := sn.freshObjArr.map (· + 1)
    freshView := sn.freshView.map fun (j, q) => (j + 1, q)
    freshViewCells := sn.freshViewCells.map fun (j, q) => (j + 1, q)
    orFresh := sn.orFresh.map fun (j, x, q) => (j + 1, x, q)
    orFreshCell := sn.orFreshCell.map fun (j, x, q) => (j + 1, x, q)
    modOwned := sn.modOwned.map (· + 1)
    modOwnedArr := sn.modOwnedArr.map (· + 1)
    modOwnedView := sn.modOwnedView.map (· + 1)
    modNested := sn.modNested.map (· + 1)
    modLazy := sn.modLazy.map (· + 1)
    modClosure := sn.modClosure.map (· + 1)
    modGetFn := sn.modGetFn.map fun (f, r) => (f + 1, r + 1)
    inert := sn.inert.map (· + 1)
    freshClosures := sn.freshClosures.map fun (j, idx, cs) => (j + 1, idx, cs.map (Option.map (· + 1)))
    purePrefix := sn.purePrefix
    spinesExtendPrefix := sn.spinesExtendPrefix
    linkOrInert := sn.linkOrInert.map fun (j, x) => (j + 1, x) }

/-- Whether destination `dst` is entailed by post-step state `post` (indexed in
`push v ρ`, slot `0` = result `v`, slot `j + 1` = pre-step slot `j`) along an
edge with `pushed` and slot mapping `m`. -/
def edgeOk (spec : CallEffects.EffectSpec) (post : SpecNode) (pushed : Bool) (m : Mapping) (dst : SpecNode) : Bool :=
  let srcSlot := fun j =>
    let k := PointClaims.slot m j
    if pushed then k else k + 1
  dst.links.all (fun p => post.links.contains (srcSlot p.1, p.2)) &&
  dst.freshSpines.all (fun j => post.freshSpines.contains (srcSlot j)) &&
  dst.freshArr.all (fun j => post.freshArr.contains (srcSlot j)) &&
  dst.freshArrNull.all (fun j =>
    post.freshArrNull.contains (srcSlot j) ||
    post.freshArr.contains (srcSlot j) ||
    post.inert.contains (srcSlot j)) &&
  dst.freshObj.all (fun j => post.freshObj.contains (srcSlot j) || post.inert.contains (srcSlot j)) &&
  dst.freshObjExact.all (fun j => post.freshObjExact.contains (srcSlot j)) &&
  dst.freshObjArr.all (fun j => post.freshObjArr.contains (srcSlot j)) &&
  dst.freshView.all (fun p =>
    post.freshView.contains (srcSlot p.1, p.2) ||
    (p.2.isEmpty && post.inert.contains (srcSlot p.1))) &&
  dst.freshViewCells.all (fun p => post.freshViewCells.contains (srcSlot p.1, p.2)) &&
  dst.orFresh.all (fun p =>
    post.orFresh.contains (srcSlot p.1, p.2) ||
    post.freshArr.contains (srcSlot p.1) ||
    (specSpinesGrow spec && post.links.contains (srcSlot p.1, p.2))) &&
  dst.orFreshCell.all (fun p => post.orFreshCell.contains (srcSlot p.1, p.2)) &&
  dst.modOwned.all (fun j => post.modOwned.contains (srcSlot j)) &&
  dst.modOwnedArr.all (fun j => post.modOwnedArr.contains (srcSlot j)) &&
  dst.modOwnedView.all (fun j => post.modOwnedView.contains (srcSlot j)) &&
  dst.modNested.all (fun j => post.modNested.contains (srcSlot j)) &&
  dst.modLazy.all (fun j => post.modLazy.contains (srcSlot j)) &&
  dst.modClosure.all (fun j => post.modClosure.contains (srcSlot j)) &&
  dst.modGetFn.all (fun p => post.modGetFn.contains (srcSlot p.1, srcSlot p.2)) &&
  dst.inert.all (fun j => post.inert.contains (srcSlot j)) &&
  dst.freshClosures.all (fun p => post.freshClosures.contains (srcSlot p.1, p.2.1, p.2.2.map (Option.map srcSlot))) &&
  (!dst.purePrefix || post.purePrefix) &&
  (!dst.spinesExtendPrefix || post.spinesExtendPrefix) &&
  dst.linkOrInert.all (fun p =>
    post.linkOrInert.contains (srcSlot p.1, p.2) ||
    post.links.contains (srcSlot p.1, p.2, []) ||
    post.inert.contains (srcSlot p.1))

theorem safe_steps_val {Ξ T : Fam} :
    ∀ {k n : Nat} {W : WorldT n} {h h' : Heap} {t t' : Tm},
    k < n → WorldAdm W → HeapOk n W h → Steps k h t h' t' → Safe Ξ T n W h t → isVal t' = true →
    ∃ (m : Nat) (hm : m ≤ n) (U : WorldT m), WExt (trunc m hm W) U ∧ WorldAdm U ∧ HeapOk m U h' ∧ RefsOk U t' ∧ T m U t'
  | 0, 0, _, _, _, _, _, hlt, _, _, _, _, _ => by omega
  | 0, n + 1, W, _, _, _, _, _, hadm, hok, .refl, hs, hv => by
    obtain ⟨href, hstep⟩ := hs
    rcases hstep with (⟨_, hT⟩ | hth) | ⟨_, _, _, _, _, step', _, _⟩
    · exact ⟨n + 1, Nat.le_refl _, W, by rw [trunc_id]; exact WExt_refl _, hadm, hok, href, hT⟩
    · exact absurd hv (by simp [hth.not_val])
    · exact absurd step' (value_no_step hv)
  | k + 1, n + 1, W, _, _, _, _, hkn, _, _, .next step rest, hs, hv => by
    obtain ⟨_, hstep⟩ := hs
    rcases hstep with (⟨hv0, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, step', hok₁, hs'⟩
    · exact absurd step (value_no_step hv0)
    · exact absurd step hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det step step'
      obtain ⟨m, hm, U, hU, hadmU, hokU, htr, hT⟩ := safe_steps_val (Nat.lt_of_succ_lt_succ hkn) hadm₁ hok₁ rest hs' hv
      have hm' : m ≤ n + 1 := Nat.le_trans hm (Nat.le_succ n)
      have htr1 : WExt (trunc m hm' W) (trunc m hm W₁) := by
        simpa [trunc_trunc] using WExt_trunc hm hW₁
      exact ⟨m, hm', U, WExt_trans htr1 hU, hadmU, hokU, htr, hT⟩

private theorem safe_steps_world {Ξ T : Fam} :
    ∀ {k n : Nat} {W : WorldT n} {h h' : Heap} {t t' : Tm},
    k < n → WorldAdm W → HeapOk n W h → Steps k h t h' t' → Safe Ξ T n W h t →
    ∃ (m : Nat) (hm : m ≤ n) (U : WorldT m), WExt (trunc m hm W) U ∧ WorldAdm U ∧ HeapOk m U h' ∧ RefsOk U t'
  | 0, n, W, _, _, _, _, _, hadm, hok, .refl, hs => ⟨n, Nat.le_refl n, W, by rw [trunc_id]; exact WExt_refl _, hadm, hok, hs.refs⟩
  | k + 1, n + 1, W, _, _, _, _, hkn, _, _, .next step rest, hs => by
    obtain ⟨_, hstep⟩ := hs
    rcases hstep with (⟨hv, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, step', hok₁, hs'⟩
    · exact absurd step (value_no_step hv)
    · exact absurd step hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det step step'
      obtain ⟨m, hm, U, hU, hadmU, hokU, htr⟩ := safe_steps_world (Nat.lt_of_succ_lt_succ hkn) hadm₁ hok₁ rest hs'
      have hm' : m ≤ n + 1 := Nat.le_trans hm (Nat.le_succ n)
      have htr1 : WExt (trunc m hm' W) (trunc m hm W₁) := by
        simpa [trunc_trunc] using WExt_trunc hm hW₁
      exact ⟨m, hm', U, WExt_trans htr1 hU, hadmU, hokU, htr⟩

theorem specAt_edge {n₀ nU : Nat} {W₀ : WorldT n₀} {U : WorldT nU}
    {spec : CallEffects.EffectSpec} {tbl : Table} {post : SpecNode}
    {pushed : Bool} {m : Mapping} {t : Nat} {entry ρ : Env} {v : Val} {initial h : Heap}
    (he : edgeOk spec post pushed m (tbl.at t) = true)
    (hwf : spec.wf = true) (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hroots : RootsOk U (push v ρ))
    (hholds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h) (hlen : initial.length ≤ h.length)
    (hlinks : ∀ p ∈ post.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (push v ρ p.1))
    (hfs : ∀ j ∈ post.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c)
    (hfa : ∀ j ∈ post.freshArr, FreshRegionAt initial.length h (push v ρ j))
    (hfan : ∀ j ∈ post.freshArrNull, FreshArrOrInert initial.length h (push v ρ j))
    (hfo : ∀ j ∈ post.freshObj, FreshObjOrInert initial.length (push v ρ j))
    (hfoe : ∀ j ∈ post.freshObjExact, FreshObjectAt initial.length (push v ρ j))
    (hfoa : ∀ j ∈ post.freshObjArr, FreshObjArrAt initial.length h (push v ρ j))
    (hfv : ∀ p ∈ post.freshView, ∀ u, HeapKnowledge.readPath h (push v ρ p.1) p.2 = some u →
      FreshViewOrInert initial.length h u)
    (hfvc : ∀ p ∈ post.freshViewCells, ∀ u, HeapKnowledge.readPath h (push v ρ p.1) p.2 = some u →
      FreshCells initial.length h u)
    (hof : ∀ p ∈ post.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (push v ρ p.1))
    (hofc : ∀ p ∈ post.orFreshCell,
      FreshObjectAt initial.length (push v ρ p.1) ∧
      ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
        h[loc]? = some u ∧ OrFreshPath initial h (entry p.2.1) p.2.2 u)
    (hmo : ∀ j ∈ post.modOwned, ConfinedOrFresh initial.length W₀ (push v ρ j))
    (hma : ∀ j ∈ post.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (push v ρ j))
    (hmv : ∀ j ∈ post.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (push v ρ j))
    (hmn : ∀ j ∈ post.modNested, ConfinedNested initial.length W₀ (push v ρ j))
    (hml : ∀ j ∈ post.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
          ConfinedOrFreshBuffer initial.length W₀ h u)
    (hmc : ∀ j ∈ post.modClosure, ConfinedClosure initial.length W₀ (push v ρ j))
    (hmg : ∀ p ∈ post.modGetFn, ConfinedGetPair initial.length W₀ (push v ρ p.1) (push v ρ p.2))
    (hin : ∀ j ∈ post.inert, fieldsOf (push v ρ j) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ j) = none)
    (hpp : post.purePrefix = true → ∀ loc < initial.length, h[loc]? = initial[loc]?)
    (hsep : post.spinesExtendPrefix = true → ∀ loc < initial.length, isSpineCell initial loc = true → isSpineCell h loc = true)
    (hli : ∀ p ∈ post.linkOrInert, push v ρ p.1 = entry p.2 ∨ (fieldsOf (push v ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ p.1) = none)) :
    SpecAt spec W₀ tbl entry initial t (mapEnv m (if pushed then push v ρ else ρ)) h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hs⟩, ha⟩, han⟩, hfoE⟩, hfoeE⟩, hfoaE⟩, hfvE⟩, hfvcE⟩, ho⟩, hc⟩, hmoE⟩, hmaE⟩, hmvE⟩, hmnE⟩, hmlE⟩, hmcE⟩, hmgE⟩, hinE⟩, _⟩, hppE⟩, hsepE⟩, hliE⟩ := he
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨hholds, hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simpa [mapEnv, hpush] using hlinks _ (hl p hp)
  · intro j hj; simpa [mapEnv, hpush] using hfs _ (hs j hj)
  · intro j hj; simpa [mapEnv, hpush] using hfa _ (ha j hj)
  · intro j hj
    simp only [mapEnv, hpush]
    rcases han j hj with (h1 | h2) | h3
    · exact hfan _ h1
    · exact .inl (hfa _ h2)
    · exact .inr (hin _ h3)
  · intro j hj
    simp only [mapEnv, hpush]
    rcases hfoE j hj with h1 | h2
    · exact hfo _ h1
    · exact .inr (hin _ h2)
  · intro j hj; simpa [mapEnv, hpush] using hfoe _ (hfoeE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hfoa _ (hfoaE j hj)
  · intro p hp u hu
    rcases hfvE p hp with h1 | ⟨hpnil, h2⟩
    · exact hfv _ h1 u (by simpa [mapEnv, hpush] using hu)
    · have hp_eq : p.2 = [] := List.isEmpty_iff.mp hpnil
      simp only [hp_eq, HeapKnowledge.readPath, Option.some.injEq, mapEnv, hpush] at hu
      subst hu
      exact .inr (hin _ h2)
  · intro p hp u hu; simpa [mapEnv, hpush] using hfvc _ (hfvcE p hp) u (by simpa [mapEnv, hpush] using hu)
  · intro p hp
    simp only [mapEnv, hpush]
    rcases ho p hp with (h1 | h2) | ⟨hsg, h3⟩
    · exact hof _ h1
    · have hfr := hfa _ h2
      exact .inr ⟨hfr.freshAt.ifSpine, hfr.freshCells (hfr.noDescriptorSpine (hroots _))⟩
    · have hrp := hlinks _ h3
      exact .inl ⟨hrp, cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds
        (readPath_refsOk_local hok₀ (hρ₀ p.2.1) hrp)⟩
  · intro p hp; simpa [mapEnv, hpush] using hofc _ (hc p hp)
  · intro j hj; simpa [mapEnv, hpush] using hmo _ (hmoE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hma _ (hmaE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hmv _ (hmvE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hmn _ (hmnE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hml _ (hmlE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hmc _ (hmcE j hj)
  · intro p hp; simpa [mapEnv, hpush] using hmg _ (hmgE p hp)
  · intro j hj; simpa [mapEnv, hpush] using hin _ (hinE j hj)
  · intro hdst loc hlt
    rcases hppE with hnf | hp
    · simp [hdst] at hnf
    · exact hpp hp loc hlt
  · intro hdst loc hlt hisp
    rcases hsepE with hnf | hs'
    · simp [hdst] at hnf
    · exact hsep hs' loc hlt hisp
  · intro p hp
    simp only [mapEnv, hpush]
    rcases hliE p hp with (h1 | h2) | h3
    · exact hli _ h1
    · have hrp := hlinks _ h2
      simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
      exact .inl hrp.symm
    · exact .inr (hin _ h3)

/-! ### Step-position slot extraction and rebasing evidence -/

/-- Whether `t` is a literal primitive with no own fields and no descriptor spine. -/
def isInertLit : Tm → Bool
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
  | _ => false

/-- Slot holding call position `p` in an `.invoke` or `.construct` term (matching
`CallEffects.callEnv`: `0` = receiver, `i + 1` = `i`-th actual). -/
def callPosSlot : Tm → Nat → Option Nat
  | .invoke _ (.var r) _, 0 => some r
  | .invoke _ _ args, p + 1 => match args[p]? with
    | some (.var j) => some j
    | _ => none
  | .construct _ args, p + 1 => match args[p]? with
    | some (.var j) => some j
    | _ => none
  | _, _ => none

/-- Whether call position `p` is syntactically an inert literal (or an omitted
trailing argument, which `callEnv` binds to `undefined`). -/
def callPosInertLit : Tm → Nat → Bool
  | .invoke _ r _, 0 => isInertLit r
  | .invoke _ _ args, p + 1 => match args[p]? with
    | some a => isInertLit a
    | none => true
  | .construct _ args, p + 1 => match args[p]? with
    | some a => isInertLit a
    | none => true
  | _, _ => false

/-- Build `RebaseEvidence` from `pre : SpecNode` and a position-to-slot map `slotOf`. -/
def mkRebaseEv (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (pre : SpecNode) (slotOf : Nat → Option Nat) : RebaseEvidence :=
  let lnk := fun p => (slotOf p).bind fun s => (pre.links.find? (·.1 == s)).map (·.2)
  let isFresh := fun p => (slotOf p).any (fun s => pre.freshArr.contains s || pre.freshArrNull.contains s)
  { link := lnk
    agree := fun _ _ => false
    fresh := fun p q => q.isEmpty && isFresh p
    freshCells := fun p q => q.isEmpty && isFresh p
    cellsFrom := fun p q => q.isEmpty && match lnk p with
      | some (x, _) => specSpinesGrowFor spec pub inWidth x
      | none => false
    orFreshPath := fun p => (slotOf p).bind fun s => (pre.orFresh.find? (·.1 == s)).map (·.2)
    allFieldsOk := true
    spinesExtendOnly := pre.spinesExtendPrefix }

theorem mkRebaseEv_ok {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {entry ρ σ : Env} {spec : CallEffects.EffectSpec}
    {pub : Option (List Nat)} {inWidth : Nat}
    {tbl : Table} {l : Nat} {slotOf : Nat → Option Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hwf : spec.wf = true)
    (hsat : SpecAt spec W₀ tbl entry initial l ρ h)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s) :
    RebaseOk (mkRebaseEv spec pub inWidth (tbl.at l) slotOf) σ entry initial h := by
  have hlink : ∀ p x q, (mkRebaseEv spec pub inWidth (tbl.at l) slotOf).link p = some (x, q) →
      HeapKnowledge.readPath initial (entry x) q = some (σ p) := by
    intro p x q hl
    simp only [mkRebaseEv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
    obtain ⟨s, hs, ⟨s', x', q'⟩, hfind, hpair⟩ := hl
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hxe, hqe⟩ := hpair
    subst hxe; subst hqe
    have hseq : s' = s := by simpa using List.find?_some hfind
    subst hseq
    rw [hslot p s' hs]
    exact hsat.links (s', x', q') (List.mem_of_find?_eq_some hfind)
  refine ⟨hlink, (fun _ _ hf => by cases hf), ?_, ?_, ?_, ?_, intrinsicClasses_ok hok hσ,
    ?_, (fun hsep l hlt hisp => hsat.spinesExtendPrefix hsep l hlt hisp)⟩
  · intro p q hf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
      Bool.or_eq_true, List.contains_iff_mem] at hf
    obtain ⟨rfl, s, hs, hmem⟩ := hf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    rw [hslot p s hs]
    rcases hmem with hfa | hfan
    · exact (hsat.freshArr s hfa).freshAt.ifSpine
    · exact (hsat.freshArrNull s hfan).freshIfSpine
  · intro p q hf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
      Bool.or_eq_true, List.contains_iff_mem] at hf
    obtain ⟨rfl, s, hs, hmem⟩ := hf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    rcases hmem with hfa | hfan
    · have hfr := hsat.freshArr s hfa
      rw [← hslot p s hs] at hfr
      exact hfr.freshCells (hfr.noDescriptorSpine (hσ p))
    · have hfn := hsat.freshArrNull s hfan
      rw [← hslot p s hs] at hfn
      exact hfn.freshCells (hσ p)
  · intro p q hcf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff] at hcf
    obtain ⟨rfl, hcf'⟩ := hcf
    cases hl : (slotOf p).bind (fun s => ((tbl.at l).links.find? (·.1 == s)).map (·.2)) with
    | none => rw [hl] at hcf'; cases hcf'
    | some xq =>
      obtain ⟨x, q'⟩ := xq
      rw [hl] at hcf'
      simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
      subst hv
      have hrp := hlink p x q' hl
      exact cellsFrom_of_specSpinesGrowFor hok₀ hρ₀ hpub hwf hsat.holds hcf' hrp
  · intro p x q hof
    simp only [mkRebaseEv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hof
    obtain ⟨s, hs, ⟨s', x', q'⟩, hfind, hpair⟩ := hof
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hxe, hqe⟩ := hpair
    subst hxe; subst hqe
    have hseq : s' = s := by simpa using List.find?_some hfind
    subst hseq
    rw [hslot p s' hs]
    exact hsat.orFresh (s', x', q') (List.mem_of_find?_eq_some hfind)
  · intro _ r loc hnf hm hlt₀
    cases hsp : isSpineCell initial loc with
    | false => rfl
    | true =>
      have hlh : loc < h.length := Nat.lt_of_lt_of_le hlt₀ hsat.holds.1
      obtain ⟨role, hrole, hbound⟩ := Region.bound_sound hok hσ r hlh hm
      obtain ⟨o, helem⟩ := Footprints.HeapOk.isSpineCell_role hok₀ hsp
      have hrole' := hroles loc _ helem
      rw [hrole'] at hrole; cases hrole
      have hne : r.bound.contains (Role.owned o .elem).kind = false := by
        cases r with
        | field _ k | path _ _ k =>
          have hk : k ≠ arraySpineKey := by simpa [Region.isNonSpineField] using hnf
          simp [Region.bound, Footprints.slotBound, hk, Role.kind, Role.owned, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells]
        | fields _ | pathFields _ _ => rfl
        | _ => simp [Region.isNonSpineField] at hnf
      rw [hne] at hbound; cases hbound

/-- Build the entry-position substitution for renaming an `EffectSpec` indexed
by positions mapped through `slotOf` using `pre.links`. -/
def slotSub (pre : SpecNode) (slotOf : Nat → Option Nat) (p : Nat) : Option Nat :=
  (slotOf p).bind fun s =>
    (pre.links.find? fun e => e.1 == s && e.2.2.isEmpty).map fun e => e.2.1

/-- Like `slotSub`, falling back to `pre.linkOrInert` (sound when `csp.dflt == .keep`). -/
def slotSubOrInert (pre : SpecNode) (slotOf : Nat → Option Nat) (p : Nat) : Option Nat :=
  (slotOf p).bind fun s =>
    ((pre.links.find? fun e => e.1 == s && e.2.2.isEmpty).map fun e => e.2.1).orElse fun _ =>
      (pre.linkOrInert.find? fun e => e.1 == s).map fun e => e.2

/-- Build the entry-position substitution for renaming a callee `EffectSpec` at
a call term `t` using `pre.links`. -/
def calleeSub (pre : SpecNode) (t : Tm) (p : Nat) : Option Nat :=
  slotSub pre (callPosSlot t) p

def calleeSubOrInert (pre : SpecNode) (t : Tm) (p : Nat) : Option Nat :=
  slotSubOrInert pre (callPosSlot t) p

/-! ### Per-node checker -/

section Check
variable {ι : Type} [DecidableEq ι]

/-- Check if `t` is a fresh cell write `.writeAt cellKey (.var c) (.var u)`
where `c` is in `pre.orFreshCell` and `u` satisfies `OrFreshPath` for every
`(c', x', q') ∈ pre.orFreshCell` (ensuring soundness even without cell
aliasing proofs). -/
def isFreshCellWrite (width : Nat) (spec : CallEffects.EffectSpec) (pre : SpecNode) : Tm → Bool
  | .writeAt k (.var c) (.var u) =>
      k == cellKey && c < width && u < width &&
      pre.orFreshCell.any (·.1 == c) &&
      pre.orFreshCell.all fun (_, x', q') =>
        pre.freshArr.contains u ||
        pre.orFresh.contains (u, x', q') ||
        (specSpinesGrow spec && pre.links.contains (u, x', q'))
  | _ => false

/-- Whether `spec` keeps every region in `rsp.entries` unchanged at `initial`
(so `rsp.entries` select the exact same locations at step heap `h` as at
`initial`, allowing `rsp.Holds entry h h'` to compose with `spec.Holds entry initial h`).
For now we require every entry of `rsp` to be `.keep` and syntactically present
as a `.keep` entry in `spec` whose `reach` tree is kept by `spec` (no other entry
in `spec` can widen any location of it). -/
def specKeepsEntry (spec : CallEffects.EffectSpec) (r : EffectRegion) : Bool :=
  let heapStable : Bool := match r with
    | .reach _ _ | .base (.field _ _) | .base (.fields _) | .base .all => true
    | _ => false
  heapStable &&
  spec.entries.any (fun e => e.1 == r && e.2 == .keep) &&
  spec.entries.all (fun e => e.2 == .keep || e.1.disjoint r)

/-- Whether a renamed callee entry `r` has invariant (or shrinking, for `.keep`-default
specs) membership between `initial` and `h` for all `l < initial.length`, allowing
`rsp.Holds` to compose with `spec.Holds`. -/
def specStableEntry (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (rspDflt : Change) (spinesExt : Bool := false) : EffectRegion → Bool
  | .modState | .fields => true
  | .base (.field _ _) | .base (.fields _) | .base .all | .base (.cls _) => true
  | .base .allFields => rspDflt == .keep && spinesExt
  | .base (.spine x p) | .base (.viewBuffer x p) | .base (.path x p _) | .base (.pathFields x p) =>
    specKeepsPath spec pub inWidth x p
  | .base (.cells x) =>
    rspDflt == .keep && specSpinesGrowFor spec pub inWidth x
  | .base (.pathCells x p) =>
    rspDflt == .keep && specKeepsPath spec pub inWidth x p && specSpinesGrowFor spec pub inWidth x
  | r => specKeepsEntry spec r

/-- Rewrite an `EffectSpec` entry rooted at an inert, fresh-array, fresh-view,
or module-confined caller slot (mapped through `slotOf`) before renaming to entry slots. -/
def rewriteSpecEntry (dflt : Change) (pre : SpecNode) (slotOf : Nat → Option Nat)
    (isInertPos : Nat → Bool := fun _ => false) :
    EffectRegion × Change → Option (EffectRegion × Change)
  | (.base r, δ) =>
    if (ModuleOwnership.rootOf r).any (fun p => isInertPos p || (slotOf p).any pre.inert.contains) then none
    else match r with
    | .spine p q =>
      if (slotOf p).any (fun s => pre.freshView.contains (s, q) ||
          (q.isEmpty && (pre.freshArr.contains s || pre.freshArrNull.contains s))) then none
      else if q.isEmpty && dflt.le δ &&
          (slotOf p).any (fun s => pre.modOwnedArr.contains s) then
        some (.modState, δ)
      else some (.base (.spine p q), δ)
    | .viewBuffer p q =>
      if isInertPos p || (slotOf p).any (fun s => pre.inert.contains s || pre.freshView.contains (s, q)) then none
      else if q.isEmpty && dflt.le δ && (slotOf p).any pre.modOwnedView.contains then some (.modState, δ)
      else some (.base (.viewBuffer p q), δ)
    | .cells p =>
      if (slotOf p).any (fun s => pre.freshArr.contains s || pre.freshArrNull.contains s ||
          pre.freshView.contains (s, []) || pre.freshViewCells.contains (s, [])) then none
      else if dflt.le δ && (slotOf p).any pre.modOwnedArr.contains then some (.modState, δ)
      else some (.base (.cells p), δ)
    | .pathCells p q =>
      if (slotOf p).any (fun s => (q.isEmpty && (pre.freshArr.contains s || pre.freshArrNull.contains s)) ||
          pre.freshView.contains (s, q) || pre.freshViewCells.contains (s, q)) then none
      else if q.isEmpty && dflt.le δ && (slotOf p).any pre.modOwnedArr.contains then some (.modState, δ)
      else some (.base (.pathCells p q), δ)
    | .field p k =>
      if (slotOf p).any pre.freshObj.contains ||
          (k == arraySpineKey && (slotOf p).any (fun s => pre.freshArr.contains s || pre.freshArrNull.contains s || pre.freshView.contains (s, []))) then none
      else if dflt.le δ && (slotOf p).any pre.modOwned.contains then some (.modState, δ)
      else some (.base r, δ)
    | .path p q k =>
      if k == arraySpineKey && (slotOf p).any (fun s => pre.freshView.contains (s, q)) then none
      else if q.isEmpty && ((slotOf p).any pre.freshObj.contains ||
          (k == arraySpineKey && (slotOf p).any (fun s => pre.freshArr.contains s || pre.freshArrNull.contains s))) then none
      else if q.isEmpty && dflt.le δ && (slotOf p).any pre.modOwned.contains then some (.modState, δ)
      else some (.base r, δ)
    | .fields p | .pathFields p [] =>
      if (slotOf p).any pre.freshObj.contains then none
      else if dflt.le δ && (slotOf p).any pre.modOwned.contains then some (.modState, δ)
      else some (.base r, δ)
    | _ => some (.base r, δ)
  | (.reach p acc, δ) =>
    if isInertPos p || (slotOf p).any pre.inert.contains then none
    else some (.reach p acc, δ)
  | e => some e

def rewriteSpecWith (pre : SpecNode) (slotOf : Nat → Option Nat) (csp : CallEffects.EffectSpec)
    (isInertPos : Nat → Bool := fun _ => false) : CallEffects.EffectSpec :=
  ⟨csp.entries.filterMap (rewriteSpecEntry csp.dflt pre slotOf isInertPos), csp.dflt⟩

def rewriteCalleeEntry (dflt : Change) (pre : SpecNode) (t : Tm) :
    EffectRegion × Change → Option (EffectRegion × Change) :=
  rewriteSpecEntry dflt pre (callPosSlot t) (callPosInertLit t)

def rewriteCalleeSpec (pre : SpecNode) (t : Tm) (csp : CallEffects.EffectSpec) : CallEffects.EffectSpec :=
  rewriteSpecWith pre (callPosSlot t) csp (callPosInertLit t)

/-- Whether `spec` allows modifying all typed-array view spines (`.cls .views`) at change `δ`. -/
def specAllowsViews (spec : CallEffects.EffectSpec) (δ : Change) : Bool :=
  spec.entries.any fun e => e.1 == .base (.cls .views) && δ.le e.2

/-- Widen a non-spine field entry `(base r, δ)` to `(.fields, δ)` (when the
enclosing spec permits `.fields` at `δ`) or `(.base .allFields, δ)` (when the
enclosing spec permits `.allFields` at `δ` and prior steps keep spines within
`extend`), and a typed-array view-buffer entry `(.base (.viewBuffer _ _), δ)`
to `(.base (.cls .views), δ)` when the enclosing spec permits `.cls .views` at `δ`. -/
def widenNonSpineEntry (dflt : Change) (allowAllFields allowFields allowViews : Change → Bool) :
    EffectRegion × Change → EffectRegion × Change
  | (.base (.viewBuffer x p), δ) =>
    if dflt.le δ && allowViews δ then (.base (.cls .views), δ)
    else (.base (.viewBuffer x p), δ)
  | (.base r, δ) =>
    if dflt.le δ && r.isNonSpineField then
      if allowFields δ then (.fields, δ)
      else if allowAllFields δ then (.base .allFields, δ)
      else (.base r, δ)
    else (.base r, δ)
  | e => e

def widenNonSpineSpec (allowAllFields allowFields allowViews : Change → Bool) (csp : CallEffects.EffectSpec) :
    CallEffects.EffectSpec :=
  ⟨csp.entries.map (widenNonSpineEntry csp.dflt allowAllFields allowFields allowViews), csp.dflt⟩

/-- Check if an externally verified caller-slot `EffectSpec` `csp` (e.g. a
polymorphic call instantiation's `resultSpec`) fits `spec` (when `!needExc`). -/
def extraFitsSpec (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (needExc : Bool) (pre : SpecNode) (csp : CallEffects.EffectSpec) : Bool :=
  let allowAllF : Change → Bool := fun δ =>
    pre.spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2
  let rw := widenNonSpineSpec allowAllF (specAllowsFields spec) (specAllowsViews spec) (rewriteSpecWith pre some csp)
  let sub := if csp.dflt == .keep then slotSubOrInert pre some else slotSub pre some
  let rsp := rw.renameM sub
  !needExc && csp.wf && spec.wf && rsp.wf && specCoversHeap rsp spec &&
  rsp.entries.all fun (r, _) => specStableEntry spec pub inWidth rsp.dflt pre.spinesExtendPrefix r

/-- Check if a call term `t` with checked derivation `d` and selected effect
`eff` satisfies `spec` (via `eff.spec` or `stepFrameFitsSpecMod`),
and on throw when `onThrow`. -/
def callFitsSpec (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (onThrow : Bool) (pre : SpecNode) (t : Tm) (eff : CallEffects.Effect) : Bool :=
  let ev := mkRebaseEv spec pub inWidth pre (callPosSlot t)
  let specMatch := match eff.spec with
    | some csp =>
      let allowAllF : Change → Bool := fun δ =>
        pre.spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2
      let rw := widenNonSpineSpec allowAllF (specAllowsFields spec) (specAllowsViews spec) (rewriteCalleeSpec pre t csp)
      let sub := if csp.dflt == .keep then calleeSubOrInert pre t else calleeSub pre t
      let rsp := rw.renameM sub
      csp.wf && spec.wf && rsp.wf && specCoversHeap rsp spec &&
      rsp.entries.all fun (r, _) => specStableEntry spec pub inWidth rsp.dflt pre.spinesExtendPrefix r
    | none => false
  let normalOk := specMatch || stepFrameFitsSpecMod spec ev (callPosSlot t) pre eff.schema.normal.frame
  let throwOk := !onThrow || stepFrameFitsSpecMod spec ev (callPosSlot t) pre eff.schema.exceptional.frame
  normalOk && throwOk

/-- Whether `t` is a pure/allocating `throw e` (preserves old locations on throw
and never returns normally). -/
def isPureThrow (width : Nat) : Tm → Bool
  | .throw a => Purity.inspectTerm a && ProgramCertificates.checkScope width a
  | _ => false

/-- Whether `t` is an already-evaluated argument expression (slot `< width` or primitive literal). -/
def isPureValArg (width : Nat) : Tm → Bool
  | .var j => decide (j < width)
  | t => isInertLit t

/-- Whether `t` is a direct call to a `ConfinedClosure` slot with pure-value
operands, when `!onThrow` and `spec` permits `@state: any`. -/
def isModClosureCall (width : Nat) (spec : CallEffects.EffectSpec) (onThrow : Bool) (pre : SpecNode) : Tm → Bool
  | .invoke (.var fi) recv args =>
    !onThrow && fi < width && pre.modClosure.contains fi &&
    isPureValArg width recv && args.all (isPureValArg width) &&
    specAllowsModState spec .any
  | _ => false

/-- Whether `ks` has no duplicate keys. -/
def noDupKeys : List PropKey → Bool
  | [] => true
  | k :: rest => !rest.contains k && noDupKeys rest

/-- Extract fresh-view / fresh-view-cell paths for an object allocation
`.makeAt .absent ks es` whose keys are duplicate-free and values are slots `< width`. -/
def extractFreshObjPaths (width : Nat) (prePairs : List (Nat × List String))
    (ks : List PropKey) (es : List Tm) : List (Nat × List String) :=
  if ks.length == es.length && noDupKeys ks &&
     es.all (fun e => match e with | .var u => decide (u < width) | _ => false) then
    (ks.zip es).flatMap fun (k, e) =>
      match k, e with
      | .str f, .var u =>
        (prePairs.filter (·.1 == u)).map fun (_, q) => (0, f :: q)
      | _, _ => []
  else []

/-- Whether a pure-value argument term `a` has known type `A` in `(G, ctx)`. -/
def argMatchesTy {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι)) : Tm → Ty ι → Bool
  | .var u, A => match ctx[u]? with | some B => B == A | none => false
  | .undef, A => PromiseCalls.admitsUndef G A
  | _, _ => false

/-- Find a matching verified `(idx, optCapSlots)` for `.makeAt (.graph ...) ns inits`
whose mutated captures (`mutatedCapIndices`) are all in `pre.freshObj` or `pre.inert`.
Captures that are entry-linked at their capture type or inert are recorded as
`none` so they survive frame compaction when dropped from outer statements. -/
def matchFreshCode {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (inTys ctx : List (Ty ι))
    (pre : SpecNode) (fcs : List (CodeEntry ι)) : Tm → Option (Nat × List (Option Nat))
  | .makeAt (.graph ar E K st caps .call false _) _ _ =>
    let width := ctx.length
    match caps.mapM (fun ct => match ct with
      | .var u => if u < width then some u else none
      | _ => none) with
    | none => none
    | some capSlots =>
      fcs.zipIdx.findSome? fun (ce, idx) =>
        if ce.spine.isNone && ce.arity == ar && ce.exprs == E && ce.conts == K &&
           ce.start == st && capSlots.length == ce.captures.length &&
           (mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length).all
             (fun ci => match capSlots[ci]? with
               | some u => pre.freshObj.contains u || pre.inert.contains u
               | none => false)
        then
          let optSlots := (capSlots.zip ce.captures).map fun (u, capTy) =>
            if (pre.links.any fun (j', x, q) => j' == u && q.isEmpty && inTys[x]? == some capTy) ||
               (LocalConfinement.inertTy G capTy && ctx[u]? == some capTy)
            then none else some u
          some (idx, optSlots)
        else none
  | _ => none

/-- Check whether `t` is a direct call `.invoke (.var fi) recv args` to a tracked
fresh-capture closure `(fi, idx, optCapSlots) ∈ pre.freshClosures` with `!onThrow`,
matching live capture types in `ctx`, and matching pure-value receiver and arguments. -/
def matchFreshClosureCall {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι))
    (onThrow : Bool) (pre : SpecNode) (fcs : List (CodeEntry ι)) : Tm → Option (Nat × List (Option Nat))
  | .invoke (.var fi) recv args =>
    if onThrow || !(fi < ctx.length) then none
    else
      pre.freshClosures.findSome? fun (j, idx, capSlots) =>
        if j == fi then
          match fcs[idx]? with
          | some ce =>
            if ce.spine.isNone && ce.arity ≤ ce.row.arguments.length &&
               ce.row.effect.pre.isEmpty &&
               capSlots.length == ce.captures.length &&
               (capSlots.zip ce.captures).all (fun (ou, capTy) => match ou with | some u => ctx[u]? == some capTy | none => true) &&
               args.length == ce.row.arguments.length &&
               isPureValArg ctx.length recv && args.all (isPureValArg ctx.length) &&
               argMatchesTy G ctx recv ce.row.receiver &&
               (args.zip ce.row.arguments).all (fun (a, A) => argMatchesTy G ctx a A)
            then some (idx, capSlots) else none
          | none => none
        else none
  | _ => none

/-- Whether `e` is a value argument (variable in `freshObj ∪ inert` or inert literal)
whose runtime value satisfies `FreshObjOrInert`. -/
def isFreshObjArg (width : Nat) (freshObj inert : List Nat) : Tm → Bool
  | .var j => j < width && (freshObj.contains j || inert.contains j)
  | t => isInertLit t

/-- Whether `t` is a fresh array-literal allocation whose elements all satisfy `isFreshObjArg`. -/
def isFreshObjArrLitTerm (width : Nat) (freshObj inert : List Nat) : Tm → Bool
  | .letE (.arrLit args) (.makeAt .absent [k1, k2] [.var 0, .var pi]) =>
      k1 == arraySpineKey && k2 == CallArguments.protoField && 0 < pi && pi - 1 < width &&
      args.all (isFreshObjArg width freshObj inert)
  | _ => false

/-- Whether `t` reads an element from a tracked `freshObjArr` slot (`arr[idx]`). -/
def isFreshObjElemRead (width : Nat) (freshObjArr : List Nat) : Tm → Bool
  | .elemAt (.readAt k (.var j)) _ => k == arraySpineKey && j < width && freshObjArr.contains j
  | _ => false

/-- Whether an invocation `t` with effect `eff` is a pure array-append (`push`)
whose pushed arguments are all `freshObj ∪ inert` (preserving `FreshObjArrAt`). -/
def isFreshObjAppendCall (width : Nat) (pre : SpecNode) (t : Tm) (eff : CallEffects.Effect) : Bool :=
  PromiseCalls.statesExtension eff && PromiseCalls.statesAppend eff &&
  match t with
  | .invoke _ _ args => args.all (isFreshObjArg width pre.freshObj pre.inert)
  | _ => false

/-- Whether a call `t` with effect `eff` states an element-read postcondition
`result = arr[idx]` from a tracked `freshObjArr` slot (e.g. `%ElementAt%`, `.at`). -/
def isFreshObjElemReadCall (width : Nat) (freshObjArr : List Nat) (t : Tm) (eff : CallEffects.Effect) : Bool :=
  eff.schema.normal.facts.any fun F =>
    match F with
    | .element 0 pos _ =>
      if pos == 0 then false
      else match callPosSlot t (pos - 1) with
        | some a => a < width && freshObjArr.contains a
        | none => false
    | _ => false

/-- Copy all post-step facts on slot `r + 1` to result slot `0` (for calls
satisfying `ExitSchema.returnsReceiver`). -/
def copyReceiverToResult (r : Nat) (post : SpecNode) : SpecNode :=
  let src := r + 1
  { links := ((post.links.filter (·.1 == src)).map fun (_, x, q) => (0, x, q)) ++ post.links
    freshSpines := (if post.freshSpines.contains src then [0] else []) ++ post.freshSpines
    freshArr := (if post.freshArr.contains src then [0] else []) ++ post.freshArr
    freshArrNull := (if post.freshArrNull.contains src then [0] else []) ++ post.freshArrNull
    freshObj := (if post.freshObj.contains src then [0] else []) ++ post.freshObj
    freshObjExact := (if post.freshObjExact.contains src then [0] else []) ++ post.freshObjExact
    freshObjArr := (if post.freshObjArr.contains src then [0] else []) ++ post.freshObjArr
    freshView := ((post.freshView.filter (·.1 == src)).map fun (_, q) => (0, q)) ++ post.freshView
    freshViewCells := ((post.freshViewCells.filter (·.1 == src)).map fun (_, q) => (0, q)) ++ post.freshViewCells
    orFresh := ((post.orFresh.filter (·.1 == src)).map fun (_, x, q) => (0, x, q)) ++ post.orFresh
    orFreshCell := ((post.orFreshCell.filter (·.1 == src)).map fun (_, x, q) => (0, x, q)) ++ post.orFreshCell
    modOwned := (if post.modOwned.contains src then [0] else []) ++ post.modOwned
    modOwnedArr := (if post.modOwnedArr.contains src then [0] else []) ++ post.modOwnedArr
    modOwnedView := (if post.modOwnedView.contains src then [0] else []) ++ post.modOwnedView
    modNested := (if post.modNested.contains src then [0] else []) ++ post.modNested
    modLazy := (if post.modLazy.contains src then [0] else []) ++ post.modLazy
    modClosure := (if post.modClosure.contains src then [0] else []) ++ post.modClosure
    modGetFn := ((post.modGetFn.filter (·.1 == src)).map fun (_, recSlot) => (0, recSlot)) ++ post.modGetFn
    inert := (if post.inert.contains src then [0] else []) ++ post.inert
    freshClosures := ((post.freshClosures.filter (·.1 == src)).map fun (_, idx, cs) => (0, idx, cs)) ++ post.freshClosures
    purePrefix := post.purePrefix
    spinesExtendPrefix := post.spinesExtendPrefix
    linkOrInert := ((post.linkOrInert.filter (·.1 == src)).map fun (_, x) => (0, x)) ++ post.linkOrInert }

/-- Compute the post-step `SpecNode` (indexed in `push v ρ`, slot `0` = result `v`)
and whether the step's effect fits `spec` (and `onThrow`). Returns `none` if
the step does not fit `spec`. -/
def stepCheck (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : SpecNode)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := [])
    (inTys : List (Ty ι) := [])
    (ownedArr : List Nat := []) : Option SpecNode :=
  let width := c.context.length
  let sh := pre.shift
  let t := node.expression
  let resInert : List Nat := if LocalConfinement.inertTy G c.type then [0] else []
  -- 1. Pure / allocating expression (`Purity.inspectTerm`): leaves all old locations unchanged.
  if Purity.inspectTerm t && ProgramCertificates.checkScope width t then
    let outLinks : List (Nat × Nat × List String) := match t with
      | .var j => (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .readAt (.str f) (.var j) =>
        match c.context[j]? with
        | some A =>
          if G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f) then
            (pre.links.filter fun (j', x, q) =>
              j' == j && (pre.purePrefix || specKeepsBaseRegion spec pub inWidth (.path x q (.str f)))).map
              fun (_, x, q) => (0, x, q ++ [f])
          else []
        | none => []
      | _ => []
    let outFreshSpines : List Nat := match t with
      | .var j => if pre.freshSpines.contains j then [0] else []
      | .arrLit _ => [0]
      | _ => []
    let outFreshArr : List Nat := match t with
      | .var j => if pre.freshArr.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outFreshArrNull : List Nat := match t with
      | .var j => if pre.freshArrNull.contains j then [0] else []
      | _ => []
    let outFreshObj : List Nat := match t with
      | .var j => if pre.freshObj.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | _ =>
        if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t ||
           isFreshObjElemRead width pre.freshObjArr t then [0] else []
    let outFreshObjExact : List Nat := match t with
      | .var j => if pre.freshObjExact.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outFreshObjArr : List Nat := match t with
      | .var j => if pre.freshObjArr.contains j then [0] else []
      | _ => if isFreshObjArrLitTerm width pre.freshObj pre.inert t then [0] else []
    let outFreshView : List (Nat × List String) := match t with
      | .var j => (pre.freshView.filter (·.1 == j)).map fun (_, q) => (0, q)
      | .makeAt .absent ks es => extractFreshObjPaths width pre.freshView ks es
      | .readAt (.str f) (.var j) =>
        match c.context[j]? with
        | some A =>
          if G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f) then
            pre.freshView.filterMap fun (j', q) =>
              if j' == j then match q with | f' :: rest => if f' == f then some (0, rest) else none | [] => none
              else none
          else []
        | none => []
      | _ => []
    let outFreshViewCells : List (Nat × List String) := match t with
      | .var j => (pre.freshViewCells.filter (·.1 == j)).map fun (_, q) => (0, q)
      | .makeAt .absent ks es => extractFreshObjPaths width pre.freshViewCells ks es
      | .readAt (.str f) (.var j) =>
        match c.context[j]? with
        | some A =>
          if G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f) then
            pre.freshViewCells.filterMap fun (j', q) =>
              if j' == j then match q with | f' :: rest => if f' == f then some (0, rest) else none | [] => none
              else none
          else []
        | none => []
      | _ => []
    let outOrFresh : List (Nat × Nat × List String) := match t with
      | .var j =>
        ((pre.orFresh.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)) ++
        (if specSpinesGrow spec then (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q) else [])
      | .readAt k (.var j) =>
        if k == cellKey && j < width then
          (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
        else []
      | _ => []
    let outOrFreshCell : List (Nat × Nat × List String) := match t with
      | .var j => (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .makeAt .absent [k] [.var u] =>
        if k == cellKey && u < width then
          ((pre.orFresh.filter (·.1 == u)).map fun (_, x, q) => (0, x, q)) ++
          (if specSpinesGrow spec then (pre.links.filter (·.1 == u)).map fun (_, x, q) => (0, x, q) else [])
        else []
      | _ => []
    let outModOwned : List Nat := match t with
      | .var j => if pre.modOwned.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModOwnedArr : List Nat := match t with
      | .var j => if pre.modOwnedArr.contains j then [0] else []
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModOwnedView : List Nat := match t with
      | .var j => if pre.modOwnedView.contains j then [0] else []
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModNested : List Nat := match t with
      | .var j => if pre.modNested.contains j then [0] else []
      | _ => []
    let outModLazy : List Nat := match t with
      | .var j => if pre.modLazy.contains j then [0] else []
      | _ => []
    let outModClosure : List Nat := match t with
      | .var j => if pre.modClosure.contains j then [0] else []
      | _ => []
    let outModGetFn : List (Nat × Nat) := match t with
      | .var j => (pre.modGetFn.filter (·.1 == j)).map fun (_, r) => (0, r + 1)
      | .readAt k (.var r) => if k == .str "get" && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | .letE (.readAt k (.var r)) (.makeAt (.bound (.var 0) (.var r') []) [] []) =>
        if k == .str "get" && r' == r + 1 && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | _ => []
    let outInert : List Nat := match t with
      | .var j => if pre.inert.contains j then [0] else resInert
      | _ => if isInertLit t then [0] else resInert
    let outFreshClosures : List (Nat × Nat × List (Option Nat)) := match t with
      | .var j => (pre.freshClosures.filter (·.1 == j)).map fun (_, idx, cs) => (0, idx, cs.map (Option.map (· + 1)))
      | _ => match matchFreshCode G inTys c.context pre freshCodes t with
        | some (idx, cs) => [(0, idx, cs.map (Option.map (· + 1)))]
        | none => []
    let outLinkOrInert : List (Nat × Nat) := match t with
      | .var j => (pre.linkOrInert.filter (·.1 == j)).map fun (_, x) => (0, x)
      | _ => []
    some {
      links := outLinks ++ sh.links
      freshSpines := outFreshSpines ++ sh.freshSpines
      freshArr := outFreshArr ++ sh.freshArr
      freshArrNull := outFreshArrNull ++ sh.freshArrNull
      freshObj := outFreshObj ++ sh.freshObj
      freshObjExact := outFreshObjExact ++ sh.freshObjExact
      freshObjArr := outFreshObjArr ++ sh.freshObjArr
      freshView := outFreshView ++ sh.freshView
      freshViewCells := outFreshViewCells ++ sh.freshViewCells
      orFresh := outOrFresh ++ sh.orFresh
      orFreshCell := outOrFreshCell ++ sh.orFreshCell
      modOwned := outModOwned ++ sh.modOwned
      modOwnedArr := outModOwnedArr ++ sh.modOwnedArr
      modOwnedView := outModOwnedView ++ sh.modOwnedView
      modNested := outModNested ++ sh.modNested
      modLazy := outModLazy ++ sh.modLazy
      modClosure := outModClosure ++ sh.modClosure
      modGetFn := outModGetFn ++ sh.modGetFn
      inert := outInert ++ sh.inert
      freshClosures := outFreshClosures ++ sh.freshClosures
      purePrefix := pre.purePrefix
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := outLinkOrInert ++ sh.linkOrInert
    }
  -- 1b. Pure throw (`throw e` where `e` is pure/allocating): never returns normally,
  -- preserves all old locations on throw.
  else if isPureThrow width t then
    some sh
  -- 2. Write to a fresh local cell `c.value = u` where `c ∈ orFreshCell`.
  else if isFreshCellWrite width spec pre t then
    some {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      freshArrNull := sh.freshArrNull
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshObjArr := sh.freshObjArr
      freshView := sh.freshView.filter (·.2.isEmpty)
      freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
      orFresh := sh.orFresh
      orFreshCell := sh.orFreshCell
      modOwned := sh.modOwned
      modOwnedArr := sh.modOwnedArr
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      inert := sh.inert
      freshClosures := sh.freshClosures
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := sh.linkOrInert
    }
  -- 3. Dense in-bounds array element write (`ExpressionEffects.denseWriteSlot`).
  else if let some i := ExpressionEffects.denseWriteSlot G c.context stepK t then
    let frame := ExpressionEffects.elemWriteFrame i .keep
    let ev := mkRebaseEv spec pub inWidth pre some
    if stepFrameFitsSpecMod spec ev some pre frame then
      some { sh with freshObjArr := [], purePrefix := false }
    else none
  -- 4. Direct field write (`ExpressionEffects.fieldWriteStep`).
  else if let some (i, f) := ExpressionEffects.fieldWriteStep G c.context t then
    let frame := ExpressionEffects.fieldWriteFrame i f
    let ev := mkRebaseEv spec pub inWidth pre some
    if stepFrameFitsSpecMod spec ev some pre frame then
      let extOk := stepSpinesExtend frame
      let keepsC := extOk && stepKeepsCellKey frame
      let keepsF := stepKeepsFields frame
      let keepsLazy := keepsC || (extOk && match t with
        | .writeAt k (.var _) (.var u) => k == cellKey && u < width && pre.modOwnedArr.contains u && pre.modOwnedView.contains u
        | _ => false)
      some {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if extOk then sh.freshArr else []
        freshArrNull := if extOk then sh.freshArrNull else []
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshObjArr := if extOk then sh.freshObjArr else []
        freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
        freshViewCells := if extOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
        orFresh := if extOk then sh.orFresh else []
        orFreshCell := if keepsC then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if extOk then sh.modOwnedArr else []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := if keepsLazy then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := sh.inert
        freshClosures := sh.freshClosures
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert
      }
    else none
  -- 5. General element write (`ExpressionEffects.elemWriteStep`).
  else if let some (i, δ) := ExpressionEffects.elemWriteStep G c.context t then
    let frame := ExpressionEffects.elemWriteFrame i δ
    let ev := mkRebaseEv spec pub inWidth pre some
    if stepFrameFitsSpecMod spec ev some pre frame then
      let extOk := stepSpinesExtend frame
      let withinOk := stepSpinesWithin frame
      let keepsF := stepKeepsFields frame
      some {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if withinOk then sh.freshArr else []
        freshArrNull := if withinOk then sh.freshArrNull else []
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshObjArr := []
        freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
        freshViewCells := if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
        orFresh := if withinOk then sh.orFresh else []
        orFreshCell := if extOk then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if withinOk then sh.modOwnedArr else []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := if withinOk then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := sh.inert
        freshClosures := sh.freshClosures
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert
      }
    else none
  -- 5b. Direct call to a `ConfinedClosure` factory (e.g. `lazyRegExp`).
  else if isModClosureCall width spec onThrow pre t then
    some {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := []
      freshArrNull := []
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshObjArr := []
      freshView := sh.freshView.filter (·.2.isEmpty)
      freshViewCells := []
      orFresh := []
      orFreshCell := []
      modOwned := 0 :: sh.modOwned
      modOwnedArr := []
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      inert := resInert ++ sh.inert
      freshClosures := sh.freshClosures
      linkOrInert := sh.linkOrInert
    }
  -- 5c. Direct call to a verified fresh-capture local closure (e.g. `varint()`).
  else if (matchFreshClosureCall G c.context onThrow pre freshCodes t).isSome then
    some {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      freshArrNull := sh.freshArrNull
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshObjArr := sh.freshObjArr
      freshView := sh.freshView.filter (·.2.isEmpty)
      freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
      orFresh := sh.orFresh
      orFreshCell := (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
      modOwned := sh.modOwned
      modOwnedArr := sh.modOwnedArr
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      inert := resInert ++ sh.inert
      freshClosures := sh.freshClosures
      purePrefix := pre.purePrefix
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := sh.linkOrInert
    }
  -- 6. Call with checked derivation `deriv`.
  else match deriv with
  | some d =>
    if LocalConfinement.derivChecked G images codes sums c node stepK d &&
       ExpressionEffects.selectedOperands d then
      match ExpressionEffects.selectedEffect d with
      | some eff =>
        if callFitsSpec spec pub inWidth onThrow pre t eff then
          let extOk := stepSpinesExtend eff.schema.normal.frame || eff.spec.any specStepSpinesExtend
          let withinOk := stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin
          let keepsCK := stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey
          let keepsLazy := withinOk && keepsCK
          let keepsF := stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields
          let keepsAll := eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll
          let keepsObjArr := keepsAll || isFreshObjAppendCall width pre t eff
          let isFreshView := eff.schema.normal.freshBufferResult
          let outFA := if eff.schema.normal.freshRegionResult then [0] else []
          let outFOExact := if eff.schema.normal.freshObjectResult then [0] else []
          let outFO := if eff.schema.normal.freshObjectResult || (keepsAll && isFreshObjElemReadCall width pre.freshObjArr t eff) then [0] else []
          let outFV := if isFreshView then [(0, [])] else []
          let outFVC := if isFreshView then [(0, [])] else []
          let isNestedGet := match t with
            | .invoke (.var fi) (.var ri) _ => pre.modGetFn.contains (fi, ri)
            | _ => false
          let outMO := if eff.schema.normal.freshObjectResult || isNestedGet then [0] else []
          let outMA := if isFreshView && eff.schema.normal.freshObjectResult then [0] else []
          let outMV := if isFreshView then [0] else []
          let keptOFC := if withinOk then
              if keepsCK then sh.orFreshCell
              else (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
            else []
          let keptMA := if withinOk then sh.modOwnedArr
            else (pre.links.filter fun p => p.2.2.isEmpty && ce.modOwnedArr.contains p.2.1).map (·.1 + 1)
          let basePost : SpecNode := {
            links := sh.links
            freshSpines := sh.freshSpines
            freshArr := outFA ++ (if withinOk then sh.freshArr else (pre.freshArr.filter ownedArr.contains).map (· + 1))
            freshArrNull := if withinOk then sh.freshArrNull else (pre.freshArrNull.filter ownedArr.contains).map (· + 1)
            freshObj := outFO ++ sh.freshObj
            freshObjExact := outFOExact ++ sh.freshObjExact
            freshObjArr := if keepsObjArr then sh.freshObjArr else []
            freshView := outFV ++ (if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty))
            freshViewCells := outFVC ++ (if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty))
              else (pre.freshViewCells.filter fun p => p.2.isEmpty && ownedArr.contains p.1).map fun (j, _) => (j + 1, []))
            orFresh := if withinOk then sh.orFresh else []
            orFreshCell := keptOFC
            modOwned := outMO ++ sh.modOwned
            modOwnedArr := outMA ++ keptMA
            modOwnedView := outMV ++ sh.modOwnedView
            modNested := sh.modNested
            modLazy := if keepsLazy then sh.modLazy else []
            modClosure := sh.modClosure
            modGetFn := sh.modGetFn
            inert := resInert ++ sh.inert
            freshClosures := sh.freshClosures
            purePrefix := pre.purePrefix && keepsAll
            spinesExtendPrefix := pre.spinesExtendPrefix && extOk
            linkOrInert := sh.linkOrInert
          }
          let post := if eff.schema.normal.returnsReceiver then
              match callPosSlot t 0 with
              | some r => copyReceiverToResult r basePost
              | none => basePost
            else basePost
          some post
        else none
      | none => none
    else none
  | none => none

/-- Check whether `node` at label `l` passes the effect-spec check (and
`freshRegion` return check when `node.continuation = .ret`). When `skipNodes l`
is `true` (e.g. a bounded-callback call node inside a polymorphic HOF), the step
effect check is delegated to the caller and only heap-independent provenance
is propagated across normal and handler exits. -/
def checkNode (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (skipNodes : Nat → Bool := fun _ => false)
    (extraSpec : Option CallEffects.EffectSpec := none)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := []) (useThrowOnly : Bool := false)
    (inTys : List (Ty ι) := []) (ownedArr : List Nat := [])
    (freshObj : Bool := false) : Bool :=
  let pre := tbl.at l
  if useThrowOnly && !onThrow && pre.throwOnly then
    (match node.expression with
      | .throw _ => true
      | _ =>
        (match node.continuation with | .ret => false | _ => true) &&
        (LocalConfinement.normalExits node).all (fun (t, _) => (tbl.at t.label).throwOnly)) &&
    (match node.handler with | none => true | some t => (tbl.at t.label).throwOnly)
  else
  let handDead := useThrowOnly && !onThrow && match node.handler with
    | some t => (tbl.at t.label).throwOnly
    | none => false
  let postOpt : Option SpecNode :=
    if skipNodes l then
      let sh := pre.shift
      some { links := sh.links, freshSpines := sh.freshSpines, freshObj := sh.freshObj,
             freshObjExact := sh.freshObjExact,
             freshView := sh.freshView.filter (·.2.isEmpty),
             modOwned := sh.modOwned, modOwnedView := sh.modOwnedView,
             modNested := sh.modNested, modClosure := sh.modClosure,
             modGetFn := sh.modGetFn, inert := sh.inert, freshClosures := sh.freshClosures,
             linkOrInert := sh.linkOrInert }
    else
      let needExc := onThrow || (node.handler.isSome && !handDead)
      match extraSpec with
      | some csp =>
        if extraFitsSpec spec pub inWidth needExc pre csp then
          let sh := pre.shift
          some { links := sh.links, freshSpines := sh.freshSpines, freshObj := sh.freshObj,
                 freshObjExact := sh.freshObjExact,
                 freshView := sh.freshView.filter (·.2.isEmpty),
                 modOwned := sh.modOwned, modOwnedView := sh.modOwnedView,
                 modNested := sh.modNested, modClosure := sh.modClosure,
                 modGetFn := sh.modGetFn, inert := sh.inert, freshClosures := sh.freshClosures,
                 linkOrInert := sh.linkOrInert }
        else none
      | none =>
        stepCheck G images codes sums spec needExc c node stepK deriv pre pub inWidth ce owned freshCodes inTys ownedArr
  match postOpt with
  | none => false
  | some post =>
    let retOk := match node.continuation with
      | .ret => (!freshRegion || post.freshArr.contains 0) && (!freshObj || post.freshObjExact.contains 0)
      | _ => true
    let normOk := (LocalConfinement.normalExits node).all fun (t, pushed) =>
      edgeOk spec post pushed t.mapping (tbl.at t.label)
    let handOk := match node.handler with
      | none => true
      | some t =>
        if handDead then true
        else
        let dst := tbl.at t.label
        dst.freshSpines.isEmpty && dst.freshArr.isEmpty && dst.freshArrNull.isEmpty && dst.freshObjArr.isEmpty && dst.freshViewCells.isEmpty &&
        dst.orFresh.isEmpty && dst.orFreshCell.isEmpty &&
        dst.modOwnedArr.isEmpty && dst.modLazy.isEmpty &&
        dst.links.all (fun p =>
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | j + 1 => pre.links.contains (j, p.2)) &&
        dst.freshObj.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.freshObj.contains k || pre.inert.contains k) &&
        dst.freshObjExact.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.freshObjExact.contains k) &&
        dst.freshView.all (fun p =>
          p.2.isEmpty &&
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | j + 1 => pre.freshView.contains (j, []) || pre.inert.contains j) &&
        dst.modOwned.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modOwned.contains k) &&
        dst.modOwnedView.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modOwnedView.contains k) &&
        dst.modNested.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modNested.contains k) &&
        dst.modClosure.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modClosure.contains k) &&
        dst.modGetFn.all (fun p =>
          match PointClaims.slot t.mapping p.1, PointClaims.slot t.mapping p.2 with
          | k₁ + 1, k₂ + 1 => pre.modGetFn.contains (k₁, k₂)
          | _, _ => false) &&
        dst.inert.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.inert.contains k) &&
        dst.freshClosures.all (fun p =>
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | k + 1 =>
            match p.2.2.mapM (fun ou => match ou with
              | none => some none
              | some u => match PointClaims.slot t.mapping u with | 0 => none | u' + 1 => some (some u')) with
            | some cs' => pre.freshClosures.contains (k, p.2.1, cs')
            | none => false) &&
        !dst.purePrefix &&
        !dst.spinesExtendPrefix &&
        dst.linkOrInert.all (fun p =>
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | j + 1 => pre.linkOrInert.contains (j, p.2) || pre.links.contains (j, p.2, []) || pre.inert.contains j)
    retOk && normOk && handOk

theorem stepCheck_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec)
    (onThrow : Bool) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : SpecNode) (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := []) (inTys : List (Ty ι) := []) (ownedArr : List Nat := []) :
    stepCheck (reassign G η) (images.reassign η) codes sums spec onThrow c node stepK deriv pre pub inWidth ce owned freshCodes inTys ownedArr =
      stepCheck G images codes sums spec onThrow c node stepK deriv pre pub inWidth ce owned freshCodes inTys ownedArr := by
  have hd : ∀ d, LocalConfinement.derivChecked (reassign G η) (images.reassign η) codes sums c node stepK d =
      LocalConfinement.derivChecked G images codes sums c node stepK d :=
    fun d => LocalConfinement.derivChecked_reassign G η images codes sums c node stepK d
  have h1 : ExpressionEffects.denseWriteSlot (reassign G η) c.context stepK node.expression =
      ExpressionEffects.denseWriteSlot G c.context stepK node.expression := rfl
  have h2 : ExpressionEffects.fieldWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.fieldWriteStep G c.context node.expression := rfl
  have h3 : ExpressionEffects.elemWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.elemWriteStep G c.context node.expression := rfl
  have h4 : matchFreshClosureCall (reassign G η) c.context onThrow pre freshCodes node.expression =
      matchFreshClosureCall G c.context onThrow pre freshCodes node.expression := rfl
  have h5 : matchFreshCode (reassign G η) inTys c.context pre freshCodes node.expression =
      matchFreshCode G inTys c.context pre freshCodes node.expression := rfl
  unfold stepCheck
  simp only [h1, h2, h3, h4, h5, hd, LocalConfinement.inertTy_reassign]
  rfl

theorem checkNode_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec)
    (onThrow : Bool) (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (skipNodes : Nat → Bool := fun _ => false)
    (extraSpec : Option CallEffects.EffectSpec := none)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := []) (useThrowOnly : Bool := false)
    (inTys : List (Ty ι) := []) (ownedArr : List Nat := []) (freshObj : Bool := false) :
    checkNode (reassign G η) (images.reassign η) codes sums spec onThrow freshRegion tbl l node c stepK deriv skipNodes extraSpec pub inWidth ce owned freshCodes useThrowOnly inTys ownedArr freshObj =
      checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv skipNodes extraSpec pub inWidth ce owned freshCodes useThrowOnly inTys ownedArr freshObj := by
  simp only [checkNode, stepCheck_reassign]

/-! ## Soundness of `checkNode` -/

private theorem steps_len_le : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → h.length ≤ h'.length
  | 0, _, _, _, _, .refl => Nat.le_refl _
  | _ + 1, _, _, _, _, .next hs hrest => Nat.le_trans (Footprints.step_length_le hs) (steps_len_le hrest)

private theorem steps_val_eq : ∀ {k : Nat} {h h' : Heap} {u v : Tm},
    isVal u = true → Steps k h u h' v → h' = h ∧ v = u
  | 0, _, _, _, _, _, .refl => ⟨rfl, rfl⟩
  | _ + 1, _, _, _, _, hu, .next hs _ => absurd hs (value_no_step hu)

private theorem inspect_steps_prefix : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → Purity.inspectTerm t = true → Confinement.HeapVals h → h.IsPrefix h'
  | 0, _, _, _, _, .refl, _, _ => List.prefix_refl _
  | _ + 1, _, _, _, _, .next hs hrest, hp, hh =>
    let ⟨hpref, hp'⟩ := Purity.inspect_step hs hp hh
    hpref.trans (inspect_steps_prefix hrest hp' (Confinement.step_heapVals hs hh))

private theorem post_nil_of_prefix {ρ : Env} {h h' : Heap} (hp : h.IsPrefix h') :
    Post [] ρ h h' := by
  obtain ⟨xs, rfl⟩ := hp
  refine ⟨by simp, fun l v hv => ?_⟩
  have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
  exact ⟨v, by rw [List.getElem?_append_left hlt]; exact hv, .inl rfl⟩

private theorem throw_no_val : ∀ {k : Nat} {h h' : Heap} {a v : Tm},
    Steps k h (.throw a) h' v → isVal v = true → False
  | 0, _, _, _, _, .refl, hv => by simp [isVal] at hv
  | _ + 1, _, _, _, _, .next hs hrest, hv => by
    cases hs with
    | throwC _ => exact throw_no_val hrest hv

private theorem throw_inspect_prefix : ∀ {k : Nat} {h h' : Heap} {a t' : Tm},
    Steps k h (.throw a) h' t' → Purity.inspectTerm a = true → Confinement.HeapVals h → h.IsPrefix h'
  | 0, _, _, _, _, .refl, _, _ => List.prefix_refl _
  | _ + 1, _, _, _, _, .next hs hrest, hp, hh => by
    cases hs with
    | throwC hs1 =>
      obtain ⟨hpref, hp'⟩ := Purity.inspect_step hs1 hp hh
      exact hpref.trans (throw_inspect_prefix hrest hp' (Confinement.step_heapVals hs1 hh))

private theorem val_not_raises {v e : Tm} (hv : isVal v = true) (hr : Raises v e) : False := by
  cases v <;> cases hr <;> simp [isVal] at hv

private theorem writeCell_no_raises {k : Nat} {h h' : Heap} {c u t' e : Tm} {loc : Nat}
    (hc : isVal c = true) (hu : isVal u = true) (hlk : (fieldsOf c).lookup cellKey = some loc)
    (hst : Steps k h (.writeAt cellKey c u) h' t') (hraise : Raises t' e) : False := by
  cases c with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    cases hst with
    | refl =>
      cases hraise with
      | writeC1 hr => exact val_not_raises hc hr
      | writeC2 _ hr => exact val_not_raises hu hr
    | next hs hrest =>
      cases hs with
      | writeC1 hs1 => exact absurd hs1 (value_no_step hc)
      | writeC2 _ hs2 => exact absurd hs2 (value_no_step hu)
      | writeField _ hfd _ =>
        cases hrest with
        | refl => cases hraise
        | next hs3 _ => exact absurd hs3 (value_no_step rfl)
  | _ => simp [fieldsOf] at hlk

/-- Every location in `R` at `initial` has `spec.bnd wp entry initial l = .keep`
when `specKeepsEntry spec R = true`. -/
private theorem specKeepsEntry_bnd {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {wp : WorldPreds} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry) (hwp : wp.FieldOk W₀)
    {spec : CallEffects.EffectSpec} (hwf : spec.wf = true)
    {R : EffectRegion} (hwfR : R.wf = true) (hk : specKeepsEntry spec R = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : R.mem wp entry initial l = true) :
    spec.bnd wp entry initial l = .keep := by
  simp only [specKeepsEntry, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨-, e₀, he₀, rfl, hk₀⟩, hall⟩ := hk
  have hmem_c : Change.keep ∈ spec.cov wp entry initial l :=
    List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, hm⟩, hk₀⟩
  have hall_k : ∀ c ∈ spec.cov wp entry initial l, c = .keep := by
    intro c hc
    obtain ⟨R', he', hm'⟩ : ∃ R', (R', c) ∈ spec.entries ∧ R'.mem wp entry initial l = true := by
      simpa [EffectSpec.cov] using hc
    rcases hall (R', c) he' with rfl | hdisj
    · rfl
    · have hwf' : R'.wf = true := List.all_eq_true.mp hwf (R', c) he'
      exact False.elim (EffectRegion.disjoint_sound hok₀ hρ₀ hρ₀ hwp hwf' hwfR hdisj hlt₀ hm' hm)
  unfold EffectSpec.bnd
  cases hc : spec.cov wp entry initial l with
  | nil => rw [hc] at hmem_c; cases hmem_c
  | cons x xs =>
    have hle : (maxChanges (x :: xs)).le .keep = true :=
      maxChanges_le_of_all fun c hcm => by
        rw [hall_k c (by rw [hc]; exact hcm)]; rfl
    cases hm' : maxChanges (x :: xs) with
    | keep => exact hm'
    | _ => rw [hm'] at hle; cases hle

/-- Pointwise bound entailment for `specCoversHeap`. -/
private theorem covers_bnd_le {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {wp : WorldPreds} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W₀ l)
    {s₁ s₂ : CallEffects.EffectSpec} (hwf₁ : s₁.wf = true) (hwf₂ : s₂.wf = true)
    (hcov : specCoversHeap s₁ s₂ = true) {l : Nat} (hlt₀ : l < initial.length) :
    (s₁.bnd wp entry initial l).le (s₂.bnd wp entry initial l) = true := by
  have hwp : wp.FieldOk W₀ := fun m h => by rwa [← hwpEq m]
  simp only [specCoversHeap, Bool.or_eq_true, beq_iff_eq] at hcov
  rcases hcov with rfl | hcov
  · cases s₁.bnd wp entry initial l <;> rfl
  simp only [Bool.and_eq_true] at hcov
  obtain ⟨⟨h1, hdflt⟩, h2⟩ := hcov
  have bnd2_ge_of_all : ∀ (c : Change), c.le s₂.dflt = true →
      (∀ e₂ ∈ s₂.entries, e₂.1.mem wp entry initial l = true → c.le e₂.2 = true) →
      c.le (s₂.bnd wp entry initial l) = true := by
    intro c hcd hall
    unfold EffectSpec.bnd
    cases hc2 : s₂.cov wp entry initial l with
    | nil => exact hcd
    | cons d ds =>
      have hdMem : d ∈ s₂.cov wp entry initial l := by rw [hc2]; exact .head _
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hdMem
      obtain ⟨he₂s, hm₂⟩ := List.mem_filter.mp he₂
      exact change_le_trans_local (hall e₂ he₂s hm₂) (maxChanges_ge_mem (.head _))
  unfold EffectSpec.bnd
  cases hc1 : s₁.cov wp entry initial l with
  | nil =>
    refine bnd2_ge_of_all s₁.dflt hdflt fun e₂ he₂ hm₂ => ?_
    have h2e := List.all_eq_true.mp h2 e₂ he₂
    simp only [Bool.or_eq_true, List.any_eq_true] at h2e
    rcases h2e with hdle | ⟨e₁, he₁, hsub⟩
    · exact hdle
    · have hm₁ := effectRegionSubHeap_sound hok₀ hρ₀ (fun m _ => hwpEq m) hsub hlt₀ hm₂
      have hmem₁ : e₁.2 ∈ s₁.cov wp entry initial l :=
        List.mem_map.mpr ⟨e₁, List.mem_filter.mpr ⟨he₁, hm₁⟩, rfl⟩
      rw [hc1] at hmem₁; cases hmem₁
  | cons c cs =>
    refine maxChanges_le_of_all fun d hd => ?_
    have hdMem : d ∈ s₁.cov wp entry initial l := by rw [hc1]; exact hd
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hdMem
    obtain ⟨he₁s, hm₁⟩ := List.mem_filter.mp he₁
    have h1e := List.all_eq_true.mp h1 e₁ he₁s
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h1e
    rcases h1e with ⟨e₂, he₂, hsub, hle⟩ | ⟨hdle, hall⟩
    · have hm₂ := effectRegionSubHeap_sound hok₀ hρ₀ (fun m _ => hwpEq m) hsub hlt₀ hm₁
      have hmem₂ : e₂.2 ∈ s₂.cov wp entry initial l :=
        List.mem_map.mpr ⟨e₂, List.mem_filter.mpr ⟨he₂, hm₂⟩, rfl⟩
      cases hc2 : s₂.cov wp entry initial l with
      | nil => rw [hc2] at hmem₂; cases hmem₂
      | cons x xs =>
        rw [hc2] at hmem₂
        exact change_le_trans_local hle (maxChanges_ge_mem hmem₂)
    · refine bnd2_ge_of_all e₁.2 hdle fun e₂ he₂ hm₂ => ?_
      rcases hall e₂ he₂ with hle | hdisj
      · exact hle
      · have hwf₁' : e₁.1.wf = true := List.all_eq_true.mp hwf₁ e₁ he₁s
        have hwf₂' : e₂.1.wf = true := List.all_eq_true.mp hwf₂ e₂ he₂
        exact False.elim (EffectRegion.disjoint_sound hok₀ hρ₀ hρ₀ hwp hwf₁' hwf₂' hdisj hlt₀ hm₁ hm₂)

/-- Composing `spec.Holds (WorldPreds.ofWorld W₀) entry initial h` with a callee's renamed
`rsp.Holds wp₂ entry h h'` when `specCoversHeap rsp spec = true`, every entry of `rsp`
satisfies `specStableEntry`, and `modLoc₂` agrees with `isConfined W₀` on `initial`. -/
private theorem spec_compose_spec {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n} {initial h h' : Heap}
    {wp₂ : WorldPreds} {entry : Env} {pub : Option (List Nat)} {inWidth : Nat}
    {spinesExt : Bool}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hroles : RolesPreserved W₀ W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth entry W₀ initial)
    (hmod : ∀ l < initial.length, wp₂.modLoc l = isConfined W₀ l ∧ wp₂.fieldLoc l = isFieldLoc W₀ l)
    (hsep : spinesExt = true → ∀ loc < initial.length, isSpineCell initial loc = true → isSpineCell h loc = true)
    {spec rsp : CallEffects.EffectSpec} (hwf : spec.wf = true) (hwfR : rsp.wf = true)
    (hcov : specCoversHeap rsp spec = true)
    (hstable : rsp.entries.all (fun (r, _) => specStableEntry spec pub inWidth rsp.dflt spinesExt r) = true)
    (hprior : spec.Holds (WorldPreds.ofWorld W₀) entry initial h)
    (hstepLen : h.length ≤ h'.length)
    (hstep : ∀ l < initial.length, ∀ u, h[l]? = some u →
      ∃ w, h'[l]? = some w ∧ (rsp.bnd wp₂ entry h l).Holds h.length u w) :
    spec.Holds (WorldPreds.ofWorld W₀) entry initial h' := by
  have hmem_rel : ∀ e ∈ rsp.entries, ∀ l < initial.length,
      (e.1.mem wp₂ entry h l = e.1.mem (WorldPreds.ofWorld W₀) entry initial l) ∨
      (rsp.dflt = .keep ∧ (e.1.mem wp₂ entry h l = true → e.1.mem (WorldPreds.ofWorld W₀) entry initial l = true)) := by
    intro ⟨R, δ⟩ hmem l hlt₀
    have hs := List.all_eq_true.mp hstable (R, δ) hmem
    have hwfE : R.wf = true := List.all_eq_true.mp hwfR (R, δ) hmem
    have hltH : l < h.length := Nat.lt_of_lt_of_le hlt₀ hprior.1
    cases R with
    | modState =>
      exact .inl (by simp [EffectRegion.mem, WorldPreds.ofWorld, (hmod l hlt₀).1])
    | fields =>
      exact .inl (by simp [EffectRegion.mem, WorldPreds.ofWorld, (hmod l hlt₀).2])
    | reach x acc =>
      simp only [specStableEntry] at hs
      exact .inl (EffectSpec.reach_stable hok₀ hρ₀ hwfE
        (fun l' hlt' hm' => specKeepsEntry_bnd hok₀ hρ₀ (WorldPreds.fieldOk_ofWorld W₀) hwf hwfE hs hlt' hm') hprior l)
    | base r =>
      cases r with
      | field _ _ | fields _ => exact .inl rfl
      | all => exact .inl (by simp [EffectRegion.mem, Region.mem, hlt₀, hltH])
      | cls c =>
        left
        obtain ⟨v0, hv0⟩ : ∃ v0, initial[l]? = some v0 := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
        obtain ⟨v1, hv1⟩ : ∃ v1, h[l]? = some v1 := ⟨h[l]'hltH, List.getElem?_eq_getElem hltH⟩
        have hlenW : initial.length = (entries W₀).length := by simpa using hok₀.1.1
        have hr0_ex : ∃ r0, roleAt W₀ l = some r0 :=
          ⟨(roles W₀)[l]'(by simp [roles]; omega), List.getElem?_eq_getElem (by simp [roles]; omega)⟩
        obtain ⟨r0, hr0⟩ := hr0_ex
        have hr1 : roleAt W l = some r0 := hroles l r0 hr0
        obtain ⟨u0, hu0, hsh0, -⟩ := hok₀.2 l r0 hr0
        rw [hv0] at hu0; cases hu0
        obtain ⟨u1, hu1, hsh1, -⟩ := hok.2 l r0 hr1
        rw [hv1] at hu1; cases hu1
        have hcat_eq : contentsCategory v1 = contentsCategory v0 := by
          cases hb : r0.base with
          | spine sf =>
            cases sf with
            | array =>
              rw [Cat, hb] at hsh0 hsh1
              obtain ⟨_, rfl⟩ := hsh0; obtain ⟨_, rfl⟩ := hsh1; rfl
            | view _ _ _ =>
              rw [Cat, hb] at hsh0 hsh1
              obtain ⟨_, rfl, -⟩ := hsh0; obtain ⟨_, rfl, -⟩ := hsh1; rfl
          | field _ | cell _ | elem =>
            rw [Cat, hb] at hsh0 hsh1
            cases v0 <;> cases v1 <;> simp [isSourceVal, contentsCategory] at hsh0 hsh1 ⊢
          | identity =>
            rw [Cat, hb] at hsh0 hsh1
            subst hsh0; subst hsh1; rfl
        simp [EffectRegion.mem, Region.mem, Selector.selects, hv0, hv1, hcat_eq]
      | allFields =>
        simp only [specStableEntry, Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨hd, hse⟩ := hs
        right
        refine ⟨hd, fun hm => ?_⟩
        obtain ⟨v0, hv0⟩ : ∃ v0, initial[l]? = some v0 := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
        obtain ⟨v1, hv1⟩ : ∃ v1, h[l]? = some v1 := ⟨h[l]'hltH, List.getElem?_eq_getElem hltH⟩
        simp only [EffectRegion.mem, Region.mem, hv0, hv1,
          Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢
        obtain ⟨hna1, hnsp1⟩ := hm
        have hlenW : initial.length = (entries W₀).length := by simpa using hok₀.1.1
        have hr0_ex : ∃ r0, roleAt W₀ l = some r0 :=
          ⟨(roles W₀)[l]'(by simp [roles]; omega), List.getElem?_eq_getElem (by simp [roles]; omega)⟩
        obtain ⟨r0, hr0⟩ := hr0_ex
        have hr1 : roleAt W l = some r0 := hroles l r0 hr0
        obtain ⟨u0, hu0, hsh0, -⟩ := hok₀.2 l r0 hr0
        rw [hv0] at hu0; cases hu0
        obtain ⟨u1, hu1, hsh1, -⟩ := hok.2 l r0 hr1
        rw [hv1] at hu1; cases hu1
        refine ⟨?_, ?_⟩
        · cases hb : r0.base with
          | spine sf =>
            rw [Cat, hb] at hsh1
            cases sf with
            | array => obtain ⟨ls, rfl⟩ := hsh1; simp [isArr] at hna1
            | view _ _ _ => obtain ⟨cs, rfl, -⟩ := hsh1; simp [isArr] at hna1
          | field _ | cell _ | elem =>
            rw [Cat, hb] at hsh0; cases v0 <;> simp [isSourceVal, isArr] at hsh0 ⊢
          | identity =>
            rw [Cat, hb] at hsh0; subst hsh0; rfl
        · cases hs0 : isSpineCell initial l with
          | false => rfl
          | true =>
            have := hsep hse l hlt₀ hs0
            rw [this] at hnsp1; cases hnsp1
      | spine x p =>
        simp only [specStableEntry] at hs
        have hrp := readPath_eq_of_specKeepsPath hok₀ hρ₀ hpub hwf hprior hs
        exact .inl (by simp [EffectRegion.mem, Region.mem, hrp])
      | viewBuffer x p =>
        simp only [specStableEntry] at hs
        have hrp := readPath_eq_of_specKeepsPath hok₀ hρ₀ hpub hwf hprior hs
        left
        simp only [EffectRegion.mem, Region.mem, hrp]
        cases hrv : HeapKnowledge.readPath initial (entry x) p with
        | none => rfl
        | some v =>
          simp only [Option.bind_some]
          have hrv_ok : RefsOk W₀ v := readPath_refsOk_local hok₀ (hρ₀ x) hrv
          rw [viewBufferOf_of_rolesPreserved hok₀ hok hroles hrv_ok]
          cases hvb : HeapKnowledge.viewBufferOf initial v with
          | none => rfl
          | some b =>
            simp only []
            cases hgl : h[l]? with
            | none =>
              exfalso
              have := (List.getElem?_eq_none_iff.mp hgl); omega
            | some w1 =>
              cases hgl0 : initial[l]? with
              | none =>
                exfalso
                have := (List.getElem?_eq_none_iff.mp hgl0); omega
              | some w0 =>
                cases w1 with
                | viewSpine f1 b1 cs1 =>
                  obtain ⟨cs0, h0⟩ := viewSpine_buf_of_rolesPreserved hok₀ hok hroles hlt₀ hgl
                  rw [hgl0] at h0; cases h0; rfl
                | _ =>
                  cases w0 with
                  | viewSpine f0 b0 cs0 =>
                    obtain ⟨cs1, h1⟩ := viewSpine_buf_to_ext hok₀ hok hroles hlt₀ hgl0
                    rw [hgl] at h1; cases h1
                  | _ => rfl
      | path x p k =>
        simp only [specStableEntry] at hs
        have hrp := readPath_eq_of_specKeepsPath hok₀ hρ₀ hpub hwf hprior hs
        exact .inl (by simp [EffectRegion.mem, Region.mem, hrp])
      | pathFields x p =>
        simp only [specStableEntry] at hs
        have hrp := readPath_eq_of_specKeepsPath hok₀ hρ₀ hpub hwf hprior hs
        exact .inl (by simp [EffectRegion.mem, Region.mem, hrp])
      | cells x =>
        simp only [specStableEntry, Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨hd, hsg⟩ := hs
        right
        refine ⟨hd, fun hm => ?_⟩
        have hcf := cellsFrom_of_specSpinesGrowFor hok₀ hρ₀ hpub hwf hprior hsg (p := []) rfl
        simp only [EffectRegion.mem, Region.mem, List.contains_iff_mem] at hm ⊢
        exact hcf l hm hlt₀
      | pathCells x p =>
        simp only [specStableEntry, Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨⟨hd, hkp⟩, hsg⟩ := hs
        have hrp := readPath_eq_of_specKeepsPath hok₀ hρ₀ hpub hwf hprior hkp
        right
        refine ⟨hd, fun hm => ?_⟩
        simp only [EffectRegion.mem, Region.mem, hrp] at hm ⊢
        cases hrv : HeapKnowledge.readPath initial (entry x) p with
        | none => rw [hrv] at hm; cases hm
        | some v =>
          simp only [hrv] at hm ⊢
          have hcf := cellsFrom_of_specSpinesGrowFor hok₀ hρ₀ hpub hwf hprior hsg hrv
          simp only [List.contains_iff_mem] at hm ⊢
          exact hcf l hm hlt₀
      | _ =>
        simp only [specStableEntry, specKeepsEntry, Bool.and_eq_true] at hs
        cases hs.1.1
  have hbnd_le : ∀ l < initial.length,
      (rsp.bnd wp₂ entry h l).le (rsp.bnd (WorldPreds.ofWorld W₀) entry initial l) = true := by
    intro l hlt₀
    have hcov_sub : ∀ c ∈ rsp.cov wp₂ entry h l, c ∈ rsp.cov (WorldPreds.ofWorld W₀) entry initial l := by
      intro c hc
      obtain ⟨e, he, hme, rfl⟩ : ∃ e ∈ rsp.entries, e.1.mem wp₂ entry h l = true ∧ e.2 = c := by
        simpa [EffectSpec.cov] using hc
      have hme0 : e.1.mem (WorldPreds.ofWorld W₀) entry initial l = true := by
        rcases hmem_rel e he l hlt₀ with heq | ⟨_, himp⟩
        · rwa [← heq]
        · exact himp hme
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hme0⟩, rfl⟩
    unfold EffectSpec.bnd
    cases hc1 : rsp.cov wp₂ entry h l with
    | nil =>
      by_cases hdk : rsp.dflt = .keep
      · rw [hdk]; cases (match rsp.cov (WorldPreds.ofWorld W₀) entry initial l with | [] => Change.keep | c :: cs => maxChanges (c :: cs)) <;> rfl
      · have hcov_eq : rsp.cov (WorldPreds.ofWorld W₀) entry initial l = [] := by
          have : rsp.cov wp₂ entry h l = rsp.cov (WorldPreds.ofWorld W₀) entry initial l := by
            unfold EffectSpec.cov; congr 1
            refine List.filter_congr fun e he => ?_
            rcases hmem_rel e he l hlt₀ with heq | ⟨hk, _⟩
            · exact heq
            · exact absurd hk hdk
          rw [← this, hc1]
        rw [hcov_eq]
        cases rsp.dflt <;> rfl
    | cons c1 cs1 =>
      have hc1_mem : c1 ∈ rsp.cov (WorldPreds.ofWorld W₀) entry initial l := hcov_sub c1 (by rw [hc1]; exact .head _)
      cases hc2 : rsp.cov (WorldPreds.ofWorld W₀) entry initial l with
      | nil => rw [hc2] at hc1_mem; cases hc1_mem
      | cons c2 cs2 =>
        refine maxChanges_le_of_all fun d hd => ?_
        have hd2 : d ∈ c2 :: cs2 := by rw [← hc2]; exact hcov_sub d (by rw [hc1]; exact hd)
        exact maxChanges_ge_mem hd2
  refine ⟨Nat.le_trans hprior.1 hstepLen, fun l v hv => ?_⟩
  have hlt₀ : l < initial.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨u, hu, h1⟩ := hprior.2 l v hv
  obtain ⟨w, hw, h2⟩ := hstep l hlt₀ u hu
  have hle := change_le_trans_local (hbnd_le l hlt₀) (covers_bnd_le hok₀ hρ₀ (fun _ => rfl) hwfR hwf hcov (wp := WorldPreds.ofWorld W₀) hlt₀)
  exact ⟨w, hw, h1.trans hprior.1 (h2.mono hle)⟩

private theorem callPosSlot_sound {t : Tm} {ρ : Env} {p s : Nat}
    (hs : callPosSlot t p = some s) :
    CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ t))
      (ExpressionEffects.actualsOf (instantiate 0 ρ t)) p = ρ s := by
  cases t with
  | invoke f recv args =>
    cases p with
    | zero =>
      cases recv with
      | var r =>
        simp only [callPosSlot, Option.some.injEq] at hs; subst hs
        simp [CallEffects.callEnv, ExpressionEffects.receiverOf, instantiate]
      | _ => simp [callPosSlot] at hs
    | succ p =>
      simp only [callPosSlot] at hs
      cases ha : args[p]? with
      | none => rw [ha] at hs; cases hs
      | some a =>
        rw [ha] at hs
        cases a with
        | var j =>
          simp only [Option.some.injEq] at hs; subst hs
          simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha]
        | _ => cases hs
  | construct f args =>
    cases p with
    | zero => simp [callPosSlot] at hs
    | succ p =>
      simp only [callPosSlot] at hs
      cases ha : args[p]? with
      | none => rw [ha] at hs; cases hs
      | some a =>
        rw [ha] at hs
        cases a with
        | var j =>
          simp only [Option.some.injEq] at hs; subst hs
          simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha]
        | _ => cases hs
  | _ => cases p <;> simp [callPosSlot] at hs

private theorem isInertLit_inert {t : Tm} {ρ : Env} (hi : isInertLit t = true) :
    fieldsOf (instantiate 0 ρ t) = [] ∧ HeapKnowledge.descriptorSpine (instantiate 0 ρ t) = none := by
  cases t <;> simp [isInertLit] at hi <;> simp [instantiate, fieldsOf, HeapKnowledge.descriptorSpine]

private theorem callPosInertLit_sound {t : Tm} {ρ : Env} {p : Nat}
    (hs : callPosInertLit t p = true) :
    let v := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ t))
      (ExpressionEffects.actualsOf (instantiate 0 ρ t)) p
    fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none := by
  cases t with
  | invoke f recv args =>
    cases p with
    | zero =>
      simpa [CallEffects.callEnv, ExpressionEffects.receiverOf, instantiate] using isInertLit_inert (ρ := ρ) hs
    | succ p =>
      simp only [callPosInertLit] at hs
      cases ha : args[p]? with
      | none =>
        simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha, fieldsOf, HeapKnowledge.descriptorSpine]
      | some a =>
        rw [ha] at hs
        simpa [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha] using isInertLit_inert (ρ := ρ) hs
  | construct f args =>
    cases p with
    | zero => simp [callPosInertLit] at hs
    | succ p =>
      simp only [callPosInertLit] at hs
      cases ha : args[p]? with
      | none =>
        simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha, fieldsOf, HeapKnowledge.descriptorSpine]
      | some a =>
        rw [ha] at hs
        simpa [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha] using isInertLit_inert (ρ := ρ) hs
  | _ => cases p <;> simp [callPosInertLit] at hs

private theorem callEnv_refsOk {n : Nat} {W : WorldT n} {t : Tm}
    (hr : RefsOk W t) :
    RootsOk W (CallEffects.callEnv (ExpressionEffects.receiverOf t) (ExpressionEffects.actualsOf t)) := by
  intro p
  cases p with
  | zero =>
    simp only [CallEffects.callEnv, ↓reduceIte]
    cases t with
    | invoke f recv args =>
      simp only [ExpressionEffects.receiverOf]
      intro ref hmem
      exact hr ref (by simp [refs, hmem])
    | _ => simp [ExpressionEffects.receiverOf, RefsOk, refs]
  | succ p =>
    simp only [CallEffects.callEnv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases t with
    | invoke f recv args =>
      simp only [ExpressionEffects.actualsOf]
      cases ha : args[p]? with
      | none => simp [List.getD_eq_getElem?_getD, ha, RefsOk, refs]
      | some a =>
        simp only [List.getD_eq_getElem?_getD, ha, Option.getD_some]
        intro ref hmem
        exact hr ref (by
          simp only [refs, List.mem_append]
          exact .inr (by
            have hsub : ∀ xs, a ∈ xs → ref ∈ refs a → ref ∈ refsArgs xs := by
              intro xs hx hrf
              induction xs with
              | nil => cases hx
              | cons y ys ih =>
                simp only [List.mem_cons] at hx
                simp only [refsArgs, List.mem_append]
                rcases hx with rfl | hx
                · exact .inl hrf
                · exact .inr (ih hx)
            exact hsub args (List.mem_of_getElem? ha) hmem))
    | construct f args =>
      simp only [ExpressionEffects.actualsOf]
      cases ha : args[p]? with
      | none => simp [List.getD_eq_getElem?_getD, ha, RefsOk, refs]
      | some a =>
        simp only [List.getD_eq_getElem?_getD, ha, Option.getD_some]
        intro ref hmem
        exact hr ref (by
          simp only [refs, List.mem_append]
          exact .inr (by
            have hsub : ∀ xs, a ∈ xs → ref ∈ refs a → ref ∈ refsArgs xs := by
              intro xs hx hrf
              induction xs with
              | nil => cases hx
              | cons y ys ih =>
                simp only [List.mem_cons] at hx
                simp only [refsArgs, List.mem_append]
                rcases hx with rfl | hx
                · exact .inl hrf
                · exact .inr (ih hx)
            exact hsub args (List.mem_of_getElem? ha) hmem))
    | _ => simp [ExpressionEffects.actualsOf, RefsOk, refs]

private theorem call_deriv_safePost {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι}
    {node : Node} {stepK : HeapKnowledge.Knowledge} {d : ProgramCertificates.Evidence ι}
    {eff : CallEffects.Effect} {ε : HeapKnowledge.EntryState} {ρ : Env} {s : TolerantFrames.IndexedHeap}
    (hdc : LocalConfinement.derivChecked G images codes sums c node stepK d = true)
    (hops : ExpressionEffects.selectedOperands d = true)
    (heff : ExpressionEffects.selectedEffect d = some eff)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (href : RefsOk s.W (instantiate 0 ρ node.expression)) :
    SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h) s.n s.W s.h
      (instantiate 0 ρ node.expression) := by
  simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
  obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
  have hs : SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
        (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
      (instantiate 0 ρ (ProgramCertificates.claim d).term) := by
    rcases Bool.or_eq_true_iff.mp htree with htree | hreq
    · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
        (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
    · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
      rw [heff] at heff'; cases heff'
      exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
  rwa [hterm] at hs

private theorem call_deriv_safePostExc {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι}
    {node : Node} {stepK : HeapKnowledge.Knowledge} {d : ProgramCertificates.Evidence ι}
    {eff : CallEffects.Effect} {ε : HeapKnowledge.EntryState} {ρ : Env} {s : TolerantFrames.IndexedHeap}
    (hdc : LocalConfinement.derivChecked G images codes sums c node stepK d = true)
    (hops : ExpressionEffects.selectedOperands d = true)
    (heff : ExpressionEffects.selectedEffect d = some eff)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (href : RefsOk s.W (instantiate 0 ρ node.expression)) :
    SafePostExc (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h)
      (eff.callExc (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h) s.n s.W s.h
      (instantiate 0 ρ node.expression) := by
  simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
  obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
  have hs : SafePostExc (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (WorldPreds.ofWorld s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
        (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim d).term)) s.h)
      (eff.callExc (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
        (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
      (instantiate 0 ρ (ProgramCertificates.claim d).term) := by
    rcases Bool.or_eq_true_iff.mp htree with htree | hreq
    · exact ExpressionEffects.selected_sound_exc d htree hops heff hcodes hsums
        (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
    · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_exc hcodes hsums d hreq
      rw [heff] at heff'; cases heff'
      exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
  rwa [hterm] at hs

private theorem shift_links_ok {pre : SpecNode} {entry ρ : Env} {v : Val} {initial : Heap}
    (hl : ∀ p ∈ pre.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (ρ p.1)) :
    ∀ p ∈ pre.shift.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (push v ρ p.1) := by
  intro p hp
  obtain ⟨⟨j, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp
  exact hl (j, x, q) hm

private theorem shift_linkOrInert_ok {pre : SpecNode} {entry ρ : Env} {v : Val}
    (hl : ∀ p ∈ pre.linkOrInert, ρ p.1 = entry p.2 ∨ (fieldsOf (ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (ρ p.1) = none)) :
    ∀ p ∈ pre.shift.linkOrInert, push v ρ p.1 = entry p.2 ∨ (fieldsOf (push v ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ p.1) = none) := by
  intro p hp
  obtain ⟨⟨j, x⟩, hm, rfl⟩ := List.mem_map.mp hp
  exact hl (j, x) hm

private theorem shift_freshSpines_ok {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hf : ∀ j ∈ pre.freshSpines, ∃ ls, ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c) :
    ∀ j ∈ pre.shift.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hf j₀ hm

private theorem shift_freshArr_of_post {n : Nat} {W : WorldT n} {σ ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j)) :
    ∀ j ∈ pre.shift.freshArr, FreshRegionAt initial.length h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact freshRegionAt_of_stepSpinesExtend hse hlen hok hσ hp (hfa j₀ hm)

private theorem shift_freshArr_of_post_within {n : Nat} {W : WorldT n} {σ ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j)) :
    ∀ j ∈ pre.shift.freshArr, FreshRegionAt initial.length h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact freshRegionAt_of_stepSpinesWithin hsw_check hlen hok hσ hp hsw (hfa j₀ hm)

private theorem shift_freshArrNull_of_post {n : Nat} {W : WorldT n} {σ ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hfan : ∀ j ∈ pre.freshArrNull, FreshArrOrInert initial.length h (ρ j)) :
    ∀ j ∈ pre.shift.freshArrNull, FreshArrOrInert initial.length h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact (hfan j₀ hm).of_stepSpinesExtend hse hlen hok hσ hp

private theorem shift_freshArrNull_of_post_within {n : Nat} {W : WorldT n} {σ ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hfan : ∀ j ∈ pre.freshArrNull, FreshArrOrInert initial.length h (ρ j)) :
    ∀ j ∈ pre.shift.freshArrNull, FreshArrOrInert initial.length h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact (hfan j₀ hm).of_stepSpinesWithin hsw_check hlen hok hσ hp hsw

private theorem shift_freshObjExact_ok {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hfoe : ∀ j ∈ pre.freshObjExact, FreshObjectAt initial.length (ρ j)) :
    ∀ j ∈ pre.shift.freshObjExact, FreshObjectAt initial.length (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hfoe j₀ hm

private theorem isFreshObjArg_holds {width b : Nat} {pre : SpecNode} {ρ : Env}
    (hval : ∀ i, i < width → isVal (ρ i) = true)
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert b (ρ j))
    (hin : ∀ j ∈ pre.inert, fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    {e : Tm} (ha : isFreshObjArg width pre.freshObj pre.inert e = true) :
    isVal (instantiate 0 ρ e) = true ∧ FreshObjOrInert b (instantiate 0 ρ e) := by
  cases e with
  | var j =>
    simp only [isFreshObjArg, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at ha
    simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    refine ⟨hval j ha.1, ?_⟩
    rcases ha.2 with hf | hi
    · exact hfo j hf
    · exact .inr (hin j hi)
  | nul => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | undef => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | tru => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | fls => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | num _ => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | str _ => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | bigint _ => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | sym _ => exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩
  | _ => simp [isFreshObjArg, isInertLit] at ha

private theorem freshObjArrAt_of_keep_all {n b : Nat} {W : WorldT n} {h h' : Heap} {v : Val}
    (hok : HeapOk n W h) (hrv : RefsOk W v)
    (hkeep : ∀ l < h.length, h'[l]? = h[l]?) (hf : FreshObjArrAt b h v) :
    FreshObjArrAt b h' v := by
  obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hf
  have hlt_sp : sp < h.length := (List.getElem?_eq_some_iff.mp hls).1
  have hls' : h'[sp]? = some (.arr ls) := (hkeep sp hlt_sp).trans hls
  refine ⟨sp, ls, hsp, hge, hls', fun c hc => ⟨(hcs c hc).1, fun u hu => ?_⟩⟩
  have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
    cases v with
    | objAt fs cd oid =>
      simp only [spineOf, fieldsOf] at hsp
      exact hrv (.slot arraySpineKey sp) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
    | _ => simp [spineOf, fieldsOf] at hsp
  cases hrsp : roleAt W sp with
  | none => rw [hrsp] at hsr_sp; cases hsr_sp
  | some rsp =>
    obtain ⟨w, hw, -, hrw⟩ := hok.2 sp rsp hrsp
    rw [hls] at hw; cases hw
    have hlt_c : c < h.length := by
      obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
      have := roleAt_lt hrc_r
      have hlenW : h.length = (entries W).length := by simpa using hok.1.1
      omega
    rw [hkeep c hlt_c] at hu
    exact (hcs c hc).2 u hu

private theorem freshObjArrAt_of_fields_only {n b : Nat} {W : WorldT n} {σ : Env} {Φ : Footprint}
    {h h' : Heap} {v : Val}
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hrv : RefsOk W v)
    (hfields : ∀ e ∈ Φ, e.2 = .keep ∨
      (match e.1 with | .field _ k => k ≠ arraySpineKey | _ => false))
    (hp : Post Φ σ h h') (hf : FreshObjArrAt b h v) :
    FreshObjArrAt b h' v := by
  have hkeep_role : ∀ l u, h[l]? = some u →
      (∃ r, roleAt W l = some r ∧ (r.kind = .arraySpine ∨ r.kind = .elem)) → h'[l]? = some u := by
    intro l u hlu ⟨r, hr, hkind⟩
    obtain ⟨u', hu', hch⟩ := hp.2 l u hlu
    rcases hch with rfl | ⟨⟨R, δ⟩, hm, hrm, hcw⟩
    · exact hu'
    · rcases hfields (R, δ) hm with hkeep | hfld
      · rw [hkeep] at hcw; simp only [Change.Holds] at hcw; rw [hu', hcw]
      · cases R with
        | field x k =>
          simp only at hfld
          have hlk : (fieldsOf (σ x)).lookup k = some l := by
            simpa [Region.mem, beq_iff_eq] using hrm
          have hsr : SlotRole k (roleAt W l) := by
            cases hrx : σ x with
            | objAt fs cd oid =>
              rw [hrx] at hlk; simp only [fieldsOf] at hlk
              exact (hσ x) (.slot k l) (by rw [hrx]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
            | _ => rw [hrx] at hlk; simp [fieldsOf] at hlk
          rw [hr] at hsr
          have hkn : k ≠ arraySpineKey := hfld
          cases r with
          | mk base o =>
            cases base with
            | field _ | cell _ =>
              rcases hkind with h1 | h2
              · simp [Role.kind, BaseRole.kind] at h1
              · simp [Role.kind, BaseRole.kind] at h2
            | spine sf =>
              cases sf with
              | array => exact absurd (by simpa [SlotRole] using hsr) hkn
              | view _ _ _ => simp [SlotRole] at hsr
            | elem | identity => simp [SlotRole] at hsr
        | _ => simp at hfld
  obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hf
  have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
    cases v with
    | objAt fs cd oid =>
      simp only [spineOf, fieldsOf] at hsp
      exact hrv (.slot arraySpineKey sp) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
    | _ => simp [spineOf, fieldsOf] at hsp
  cases hrsp : roleAt W sp with
  | none => rw [hrsp] at hsr_sp; cases hsr_sp
  | some rsp =>
    rw [hrsp] at hsr_sp
    have hk_sp : rsp.kind = .arraySpine := by
      cases rsp with
      | mk base o =>
        cases base with
        | field _ | cell _ | elem | identity => simp [SlotRole] at hsr_sp
        | spine sf => cases sf with | array => rfl | view _ _ _ => simp [SlotRole] at hsr_sp
    have hls' : h'[sp]? = some (.arr ls) := hkeep_role sp (.arr ls) hls ⟨rsp, hrsp, .inl hk_sp⟩
    obtain ⟨w, hw, -, hrw⟩ := hok.2 sp rsp hrsp
    rw [hls] at hw; cases hw
    refine ⟨sp, ls, hsp, hge, hls', fun c hc => ⟨(hcs c hc).1, fun u hu => ?_⟩⟩
    obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
    obtain ⟨u0, hu0, -, -⟩ := hok.2 c ⟨.elem, o⟩ hrc_r
    have hu0' := hkeep_role c u0 hu0 ⟨⟨.elem, o⟩, hrc_r, .inr rfl⟩
    rw [hu0'] at hu; cases hu
    exact (hcs c hc).2 u hu0

private theorem freshObjArrAt_of_keep_nonfield {n b : Nat} {W : WorldT n} {h h' : Heap} {v : Val}
    (hok : HeapOk n W h) (hrv : RefsOk W v)
    (hkeep : ∀ l u, h[l]? = some u →
      (∃ r, roleAt W l = some r ∧ (r.kind = .arraySpine ∨ r.kind = .elem)) → h'[l]? = some u)
    (hf : FreshObjArrAt b h v) : FreshObjArrAt b h' v := by
  obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hf
  have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
    cases v with
    | objAt fs cd oid =>
      simp only [spineOf, fieldsOf] at hsp
      exact hrv (.slot arraySpineKey sp) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
    | _ => simp [spineOf, fieldsOf] at hsp
  cases hrsp : roleAt W sp with
  | none => rw [hrsp] at hsr_sp; cases hsr_sp
  | some rsp =>
    rw [hrsp] at hsr_sp
    have hk_sp : rsp.kind = .arraySpine := by
      cases rsp with
      | mk base o =>
        cases base with
        | field _ | cell _ | elem | identity => simp [SlotRole] at hsr_sp
        | spine sf => cases sf with | array => rfl | view _ _ _ => simp [SlotRole] at hsr_sp
    have hls' : h'[sp]? = some (.arr ls) := hkeep sp (.arr ls) hls ⟨rsp, hrsp, .inl hk_sp⟩
    obtain ⟨w, hw, -, hrw⟩ := hok.2 sp rsp hrsp
    rw [hls] at hw; cases hw
    refine ⟨sp, ls, hsp, hge, hls', fun c hc => ⟨(hcs c hc).1, fun u hu => ?_⟩⟩
    obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
    obtain ⟨u0, hu0, -, -⟩ := hok.2 c ⟨.elem, o⟩ hrc_r
    have hu0' := hkeep c u0 hu0 ⟨⟨.elem, o⟩, hrc_r, .inr rfl⟩
    rw [hu0'] at hu; cases hu
    exact (hcs c hc).2 u hu0

private theorem freshObjArrAt_of_append {n b : Nat} {W : WorldT n} {r : Val} {args : List Val}
    {h h' : Heap} {v : Val}
    (hlen : b ≤ h.length) (hok : HeapOk n W h) (hrr : RefsOk W r) (hrv : RefsOk W v)
    (hvals : ∀ a ∈ args, isVal a = true)
    (hargs : ∀ a ∈ args, FreshObjOrInert b a)
    (hg : CallEffects.ReceiverGrows r h h')
    (ha : CallEffects.ReceiverAppends r args h h')
    (hf : FreshObjArrAt b h v) :
    FreshObjArrAt b h' v := by
  obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hf
  have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
    cases v with
    | objAt fs cd oid =>
      simp only [spineOf, fieldsOf] at hsp
      exact hrv (.slot arraySpineKey sp) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
    | _ => simp [spineOf, fieldsOf] at hsp
  cases hrsp : roleAt W sp with
  | none => rw [hrsp] at hsr_sp; cases hsr_sp
  | some rsp =>
    obtain ⟨w, hw, -, hrw⟩ := hok.2 sp rsp hrsp
    rw [hls] at hw; cases hw
    have hkeep_old : ∀ c, some c ∈ ls → b ≤ c ∧ ∀ u, h'[c]? = some u → FreshObjOrInert b u := by
      intro c hc
      refine ⟨(hcs c hc).1, fun u hu => ?_⟩
      obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
      obtain ⟨u0, hu0, -, -⟩ := hok.2 c ⟨.elem, o⟩ hrc_r
      rcases hg c u0 hu0 with hk | ⟨hsr_r, _, _, _, -, -, -⟩
      · rw [hk] at hu; cases hu; exact (hcs c hc).2 u hu0
      · have hsr_c : SlotRole arraySpineKey (roleAt W c) := by
          cases r with
          | objAt fs cd oid =>
            simp only [spineOf, fieldsOf] at hsr_r
            exact hrr (.slot arraySpineKey c) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsr_r))
          | _ => simp [spineOf, fieldsOf] at hsr_r
        rw [hrc_r] at hsr_c
        simp [SlotRole] at hsr_c
    rcases hg sp (.arr ls) hls with hk | ⟨hsr_r, ls1, ls', heq1, hls', hpre, -⟩
    · exact ⟨sp, ls, hsp, hge, hk, hkeep_old⟩
    · cases heq1
      obtain ⟨ls'', hls'', hlen_app, hnew⟩ := ha hvals sp ls hsr_r hls
      rw [hls'] at hls''; cases hls''
      obtain ⟨t, rfl⟩ := hpre
      refine ⟨sp, ls ++ t, hsp, hge, hls', fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc_old | hc_new
      · exact hkeep_old c hc_old
      · obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hc_new
        have hj_lt : j < args.length := by simp at hlen_app; omega
        obtain ⟨c1, hc1_get, hc1_val, hc1_ge⟩ := hnew j args[j] (List.getElem?_eq_getElem hj_lt)
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hj, hjt, Option.some.injEq, Option.some.injEq] at hc1_get
        subst hc1_get
        exact ⟨Nat.le_trans hlen hc1_ge, fun u hu => by
          rw [hc1_val] at hu; cases hu; exact hargs args[j] (List.getElem_mem hj_lt)⟩

private theorem steps_arrLit_freshObj : ∀ {k b : Nat} {h h' : Heap} {args : List Tm} {v : Val},
    b ≤ h.length → (∀ a ∈ args, isVal a = true ∧ FreshObjOrInert b a) →
    Steps k h (.arrLit args) h' v → isVal v = true →
    ∃ ls, v = .arr ls ∧ ∀ c, some c ∈ ls → b ≤ c ∧ ∀ u, h'[c]? = some u → FreshObjOrInert b u
  | 0, _, _, _, _, _, _, _, hst, hv => by cases hst; simp [isVal] at hv
  | k + 1, b, h, h', args, v, hlen, hargs, hst, hv => by
    cases hst with
    | next hs hrest =>
      cases hs with
      | arrArg ha _ hs' =>
        exact absurd hs' (value_no_step (hargs _ (List.mem_of_getElem? ha)).1)
      | arrSpread hEq _ _ =>
        have hv_sp := (hargs _ (hEq ▸ List.mem_append_right _ (.head _))).1
        simp [isVal] at hv_sp
      | arrAllocThrow _ _ =>
        exact absurd hv (fun hv' => throw_no_val hrest hv')
      | arrAlloc _ _ =>
        cases hrest with
        | refl =>
          refine ⟨elemSlots h.length args.length, rfl, fun c hc => ?_⟩
          simp only [elemSlots, List.mem_map, Option.some.injEq, List.mem_range] at hc
          obtain ⟨j, hj, rfl⟩ := hc
          refine ⟨by omega, fun u hu => ?_⟩
          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            List.getElem?_eq_getElem hj, Option.some.injEq] at hu
          subst hu
          exact (hargs args[j] (List.getElem_mem hj)).2
        | next hs2 _ => exact absurd hs2 (value_no_step rfl)

private theorem steps_freshObjArrLit {k w : Nat} {ρ : Env} {initial h h' : Heap} {v : Val}
    {pre : SpecNode} {t : Tm}
    (hlen : initial.length ≤ h.length)
    (hval_lt : ∀ i, i < w → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hin : ∀ j ∈ pre.inert, fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    (hfa : isFreshObjArrLitTerm w pre.freshObj pre.inert t = true)
    (hst : Steps k h (instantiate 0 ρ t) h' v) (hv : isVal v = true) :
    FreshObjArrAt initial.length h' v := by
  cases t with
  | letE a b =>
    cases a with
    | arrLit args =>
      cases b with
      | makeAt c ks es =>
        cases c with
        | absent =>
          cases ks with
          | nil => simp [isFreshObjArrLitTerm] at hfa
          | cons k1 ks1 =>
            cases ks1 with
            | nil => simp [isFreshObjArrLitTerm] at hfa
            | cons k2 ks2 =>
              cases ks2 with
              | cons _ _ => simp [isFreshObjArrLitTerm] at hfa
              | nil =>
                cases es with
                | nil => simp [isFreshObjArrLitTerm] at hfa
                | cons e1 es1 =>
                  cases es1 with
                  | nil => simp [isFreshObjArrLitTerm] at hfa
                  | cons e2 es2 =>
                    cases es2 with
                    | cons _ _ => simp [isFreshObjArrLitTerm] at hfa
                    | nil =>
                      cases e1 with
                      | var z =>
                        cases z with
                        | succ _ => simp [isFreshObjArrLitTerm] at hfa
                        | zero =>
                          cases e2 with
                          | var pi =>
                            simp only [isFreshObjArrLitTerm, Bool.and_eq_true, beq_iff_eq,
                              decide_eq_true_eq, List.all_eq_true] at hfa
                            obtain ⟨⟨⟨⟨rfl, rfl⟩, hpi_pos⟩, hpi_lt⟩, hall⟩ := hfa
                            have hargs_ok : ∀ a ∈ instantiateArgs 0 ρ args,
                                isVal a = true ∧ FreshObjOrInert initial.length a := by
                              intro a ha
                              rw [instantiateArgs_eq_map] at ha
                              obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
                              exact isFreshObjArg_holds hval_lt hfo hin (hall e he)
                            have hpi_not_lt : ¬ pi < 1 := by omega
                            have hst' : Steps k h (.letE (.arrLit (instantiateArgs 0 ρ args))
                                (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, ρ (pi - 1)])) h' v := by
                              simpa [instantiate, hpi_not_lt] using hst
                            obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split_local hv hst'
                            obtain ⟨ls, rfl, hls⟩ := steps_arrLit_freshObj hlen hargs_ok h1 hu
                            have hlen1 : h.length ≤ h₁.length := steps_length_le_local h1
                            simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
                              subst_above (hscoped (pi - 1)) (Nat.zero_le 0)] at h2
                            cases h2 with
                            | refl => simp [isVal] at hv
                            | next hs2 hrest2 =>
                              cases hs2 with
                              | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
                                cases idx with
                                | zero => simp at ha; subst ha; exact absurd hs' (value_no_step rfl)
                                | succ idx' =>
                                  cases idx' with
                                  | zero => simp at ha; subst ha; exact absurd hs' (value_no_step (hval_lt (pi - 1) hpi_lt))
                                  | succ _ => simp at ha
                              | makeFields _ _ =>
                                cases hrest2 with
                                | refl =>
                                  refine ⟨h₁.length, ls, ?_, by omega, ?_, fun c hc => ?_⟩
                                  · simp [spineOf, fieldsOf, slots]
                                  · simp
                                  · obtain ⟨hc_ge, hc_val⟩ := hls c hc
                                    refine ⟨hc_ge, fun u hu => ?_⟩
                                    have hlt1 : c < h₁.length := by
                                      obtain ⟨ls0, heq0, hls0⟩ := Confinement.steps_arrLit_fresh h1 rfl
                                      cases heq0; exact (hls0 c hc).2
                                    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hlt1] at hu
                                    exact hc_val u hu
                                | next hs3 _ => exact absurd hs3 (value_no_step rfl)
                          | _ => simp [isFreshObjArrLitTerm] at hfa
                      | _ => simp [isFreshObjArrLitTerm] at hfa
        | _ => simp [isFreshObjArrLitTerm] at hfa
      | _ => simp [isFreshObjArrLitTerm] at hfa
    | _ => simp [isFreshObjArrLitTerm] at hfa
  | _ => simp [isFreshObjArrLitTerm] at hfa

private theorem steps_elemAt_freshObjArr {n k w b : Nat} {W : WorldT n} {ρ : Env} {h h' : Heap} {v : Val}
    {freshObjArr : List Nat} {t : Tm}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ)
    (hhvals : Confinement.HeapVals h)
    (hval_lt : ∀ i, i < w → isVal (ρ i) = true)
    (hfoa : ∀ j ∈ freshObjArr, FreshObjArrAt b h (ρ j))
    (helem : isFreshObjElemRead w freshObjArr t = true)
    (hpure : Purity.inspectTerm t = true)
    (hscope : ProgramCertificates.checkScope w t = true)
    (hst : Steps k h (instantiate 0 ρ t) h' v) (hv : isVal v = true) :
    FreshObjOrInert b v := by
  cases t with
  | elemAt a idx =>
    cases a with
    | readAt fk obj =>
      cases obj with
      | var j =>
        simp only [isFreshObjElemRead, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
          List.contains_iff_mem] at helem
        obtain ⟨⟨rfl, hjlt⟩, hjmem⟩ := helem
        obtain ⟨sp, ls, hsp, -, hls, hcs⟩ := hfoa j hjmem
        have hsr_sp : SlotRole arraySpineKey (roleAt W sp) := by
          cases hrj : ρ j with
          | objAt fs cd oid =>
            rw [hrj] at hsp; simp only [spineOf, fieldsOf] at hsp
            exact (hρ j) (.slot arraySpineKey sp) (by rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hsp))
          | _ => rw [hrj] at hsp; simp [spineOf, fieldsOf] at hsp
        have hls_lt : ∀ c, some c ∈ ls → c < h.length := by
          intro c hc
          cases hrsp : roleAt W sp with
          | none => rw [hrsp] at hsr_sp; cases hsr_sp
          | some rsp =>
            obtain ⟨w0, hw0, -, hrw⟩ := hok.2 sp rsp hrsp
            rw [hls] at hw0; cases hw0
            obtain ⟨o, hrc_r⟩ := hrw (.elem c) (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hc, rfl⟩)
            have := roleAt_lt hrc_r
            have hlenW : h.length = (entries W).length := by simpa using hok.1.1
            omega
        have hpidx0 : Purity.inspectTerm (instantiate 0 ρ idx) = true := by
          simp only [Purity.inspectTerm, Bool.and_eq_true] at hpure
          simp only [ProgramCertificates.checkScope, Bool.and_eq_true] at hscope
          exact LocalConfinement.inspect_instantiate_vals (d := 0) hpure.2 (by simpa using hscope.2) hval_lt
        have go : ∀ {k1 h1 idx1}, h.length ≤ h1.length → (∀ l < h.length, h1[l]? = h[l]?) →
            Confinement.HeapVals h1 →
            Steps k1 h1 (.elemAt (.arr ls) idx1) h' v →
            Purity.inspectTerm idx1 = true → FreshObjOrInert b v := by
          intro k1
          induction k1 with
          | zero => intro h1 idx1 _ _ _ hs _; cases hs; simp [isVal] at hv
          | succ k1 ih =>
            intro h1 idx1 hlen1 hkeep hh1 hs hpidx
            cases hs with
            | next hs1 hrest =>
              cases hs1 with
              | elemC1 hs_a => exact absurd hs_a (value_no_step rfl)
              | elemC2 _ hs_i =>
                obtain ⟨⟨rest, hpref_eq⟩, hp'⟩ := Purity.inspect_step hs_i hpidx hh1
                have hlen2 := Footprints.step_length_le hs_i
                have hh2 := Confinement.step_heapVals hs_i hh1
                exact ih (Nat.le_trans hlen1 hlen2)
                  (fun l hl => by
                    rw [← hpref_eq, List.getElem?_append_left (Nat.lt_of_lt_of_le hl hlen1)]
                    exact hkeep l hl) hh2 hrest hp'
              | @elemRead _ _ l _ v0 hloc hget =>
                cases hrest with
                | refl =>
                  have hmem_l : some l ∈ ls := by
                    simp only [elemLoc, Option.bind_eq_some_iff, id_eq] at hloc
                    obtain ⟨idx0, -, _, hgetl, rfl⟩ := hloc
                    exact List.mem_of_getElem? hgetl
                  rw [hkeep l (hls_lt l hmem_l)] at hget
                  exact (hcs l hmem_l).2 v hget
                | next hs2 _ => exact absurd hs2 (value_no_step (hh1 l _ hget))
              | elemAbsent _ =>
                cases hrest with
                | refl => exact .inr ⟨rfl, rfl⟩
                | next hs2 _ => exact absurd hs2 (value_no_step rfl)
        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hst
        cases hrj : ρ j with
        | objAt fs cd oid =>
          rw [hrj] at hsp hst
          simp only [spineOf, fieldsOf] at hsp
          cases hst with
          | refl => simp [isVal] at hv
          | next hs0 hrest0 =>
            cases hs0 with
            | elemC1 hs_r =>
              cases hs_r with
              | readC hs_o => exact absurd hs_o (value_no_step rfl)
              | readField hlk hget =>
                rw [hsp] at hlk; cases hlk
                rw [hls] at hget; cases hget
                exact go (Nat.le_refl _) (fun _ _ => rfl) hhvals hrest0 hpidx0
              | readProto hnone _ _ => rw [hsp] at hnone; cases hnone
              | readMissing hnone _ => rw [hsp] at hnone; cases hnone
            | elemC2 hva _ => simp [isVal] at hva
        | _ => rw [hrj] at hsp; simp [spineOf, fieldsOf] at hsp
      | _ => simp [isFreshObjElemRead] at helem
    | _ => simp [isFreshObjElemRead] at helem
  | _ => simp [isFreshObjElemRead] at helem

private theorem shift_orFresh_of_post {n : Nat} {W : WorldT n} {σ entry ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hof : ∀ p ∈ pre.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)) :
    ∀ p ∈ pre.shift.orFresh, OrFreshPath initial h' (entry p.2.1) p.2.2 (push v ρ p.1) := by
  intro p hp'
  obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  exact orFreshPath_of_stepSpinesExtend hse hlen hok hσ (hρ j₀) hp (hof (j₀, x, q) hm)

private theorem shift_orFresh_of_post_within {n : Nat} {W : WorldT n} {σ entry ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hof : ∀ p ∈ pre.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)) :
    ∀ p ∈ pre.shift.orFresh, OrFreshPath initial h' (entry p.2.1) p.2.2 (push v ρ p.1) := by
  intro p hp'
  obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  exact orFreshPath_of_stepSpinesWithin hsw_check hlen hok hσ (hρ j₀) hp hsw (hof (j₀, x, q) hm)

private theorem shift_orFreshCell_of_post {n : Nat} {W : WorldT n} {σ entry ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hkc : stepKeepsCellKey Φ = true)
    (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hofc : ∀ p ∈ pre.orFreshCell,
      FreshObjectAt initial.length (ρ p.1) ∧
      ∃ loc u, (fieldsOf (ρ p.1)).lookup cellKey = some loc ∧
        h[loc]? = some u ∧ OrFreshPath initial h (entry p.2.1) p.2.2 u) :
    ∀ p ∈ pre.shift.orFreshCell,
      FreshObjectAt initial.length (push v ρ p.1) ∧
      ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
        h'[loc]? = some u ∧ OrFreshPath initial h' (entry p.2.1) p.2.2 u := by
  intro p hp'
  obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨hfo, loc, u, hlk, hget, hofu⟩ := hofc (j₀, x, q) hm
  have hu_refs : RefsOk W u := by
    cases hrj : ρ j₀ with
    | objAt fs cd oid =>
      rw [hrj] at hlk; simp only [fieldsOf] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := (hρ j₀) (.slot cellKey loc) (by
        rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hrl : roleAt W loc with
      | none => rw [hrl] at hsr; cases hsr
      | some role =>
        obtain ⟨w, hw, -, hwr⟩ := hok.2 loc role hrl
        rw [hget] at hw; cases hw; exact hwr
    | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk
  have hget' : h'[loc]? = some u :=
    cellKey_kept_of_stepKeepsCellKey hkc hok hσ (hρ j₀) hlk hget hp
  exact ⟨hfo, loc, u, hlk, hget', orFreshPath_of_stepSpinesExtend hse hlen hok hσ hu_refs hp hofu⟩

private theorem shift_freshObj_ok {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j)) :
    ∀ j ∈ pre.shift.freshObj, FreshObjOrInert initial.length (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hfo j₀ hm

private theorem shift_modOwned_ok {n₀ : Nat} {W₀ : WorldT n₀} {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j)) :
    ∀ j ∈ pre.shift.modOwned, ConfinedOrFresh initial.length W₀ (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hmo j₀ hm

private theorem shift_modNested_ok {n₀ : Nat} {W₀ : WorldT n₀} {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hmn : ∀ j ∈ pre.modNested, ConfinedNested initial.length W₀ (ρ j)) :
    ∀ j ∈ pre.shift.modNested, ConfinedNested initial.length W₀ (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hmn j₀ hm

private theorem shift_modGetFn_ok {n₀ : Nat} {W₀ : WorldT n₀} {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hmg : ∀ p ∈ pre.modGetFn, ConfinedGetPair initial.length W₀ (ρ p.1) (ρ p.2)) :
    ∀ p ∈ pre.shift.modGetFn, ConfinedGetPair initial.length W₀ (push v ρ p.1) (push v ρ p.2) := by
  intro p hp
  obtain ⟨⟨f, r⟩, hm, rfl⟩ := List.mem_map.mp hp
  exact hmg (f, r) hm

private theorem shift_modOwnedView_of_ext {n₀ n m : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {ρ : Env} {v : Val} {initial h h' : Heap} {pre : SpecNode}
    (hlen : initial.length ≤ h.length) (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hρ : RootsOk W ρ)
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j)) :
    ∀ j ∈ pre.shift.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' (hρ j₀) (hmv j₀ hm)

private theorem shift_modClosure_ok {n₀ : Nat} {W₀ : WorldT n₀} {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hmc : ∀ j ∈ pre.modClosure, ConfinedClosure initial.length W₀ (ρ j)) :
    ∀ j ∈ pre.shift.modClosure, ConfinedClosure initial.length W₀ (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hmc j₀ hm

private theorem shift_inert_ok {pre : SpecNode} {ρ : Env} {v : Val}
    (hin : ∀ j ∈ pre.inert, fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none) :
    ∀ j ∈ pre.shift.inert, fieldsOf (push v ρ j) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ j) = none := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hin j₀ hm

private theorem shift_freshView_nil_of_ext {n m : Nat} {W : WorldT n} {U : WorldT m}
    {ρ : Env} {v : Val} {initial h h' : Heap} {pre : SpecNode}
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hρ : RootsOk W ρ)
    (hfv : ∀ p ∈ pre.freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshViewOrInert initial.length h u) :
    ∀ p ∈ pre.shift.freshView.filter (·.2.isEmpty), ∀ u,
      HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u → FreshViewOrInert initial.length h' u := by
  intro p hp u hu
  obtain ⟨hp_sh, hnil⟩ := List.mem_filter.mp hp
  obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp_sh
  simp only [List.isEmpty_iff] at hnil; subst hnil
  simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
  exact (hfv (j₀, []) hm (ρ j₀) rfl).of_ext hle hx hok hok' (hρ j₀)

private theorem shift_freshView_of_keepsFields {n m : Nat} {W : WorldT n} {U : WorldT m}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hkf : stepKeepsFields Φ = true)
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hσ : RootsOk W σ) (hρ : RootsOk W ρ)
    (hp : Post Φ σ h h')
    (hfv : ∀ p ∈ pre.freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshViewOrInert initial.length h u) :
    ∀ p ∈ pre.shift.freshView, ∀ u,
      HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u → FreshViewOrInert initial.length h' u := by
  intro p hp' u hu
  obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  simp only [push] at hu
  rw [readPath_eq_of_stepKeepsFields hkf hok hσ hp (hρ j₀)] at hu
  exact (hfv (j₀, q) hm u hu).of_ext hle hx hok hok' (readPath_refsOk_local hok (hρ j₀) hu)

private theorem shift_freshViewCells_nil_of_within {n : Nat} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hfvc : ∀ p ∈ pre.freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshCells initial.length h u) :
    ∀ p ∈ pre.shift.freshViewCells.filter (·.2.isEmpty), ∀ u,
      HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u → FreshCells initial.length h' u := by
  intro p hp' u hu
  obtain ⟨hp_sh, hnil⟩ := List.mem_filter.mp hp'
  obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp_sh
  simp only [List.isEmpty_iff] at hnil; subst hnil
  simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
  exact freshCells_of_stepSpinesWithin hsw_check hlen hok hσ (hρ j₀) hp hsw (hfvc (j₀, []) hm (ρ j₀) rfl)

private theorem shift_freshViewCells_of_within_keepsFields {n : Nat} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hkf : stepKeepsFields Φ = true)
    (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hfvc : ∀ p ∈ pre.freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshCells initial.length h u) :
    ∀ p ∈ pre.shift.freshViewCells, ∀ u,
      HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u → FreshCells initial.length h' u := by
  intro p hp' u hu
  obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  simp only [push] at hu
  rw [readPath_eq_of_stepKeepsFields hkf hok hσ hp (hρ j₀)] at hu
  have hru : RefsOk W u := readPath_refsOk_local hok (hρ j₀) hu
  exact freshCells_of_stepSpinesWithin hsw_check hlen hok hσ hru hp hsw (hfvc (j₀, q) hm u hu)

private theorem shift_modOwnedArr_of_post_within {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j)) :
    ∀ j ∈ pre.shift.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact confinedOrFreshArr_of_stepSpinesWithin hsw_check hlen hok hσ (hρ j₀) hp hsw (hma j₀ hm)

private theorem shift_modOwnedArr_of_post {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j)) :
    ∀ j ∈ pre.shift.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hσ (hρ j₀) hp (hma j₀ hm)

private theorem shift_modLazy_of_post_within {n₀ n m : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hkc : stepKeepsCellKey Φ = true)
    (hlen : initial.length ≤ h.length)
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hml : ∀ j ∈ pre.modLazy,
      ConfinedOrFresh initial.length W₀ (ρ j) ∧
      ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
          ConfinedOrFreshBuffer initial.length W₀ h u) :
    ∀ j ∈ pre.shift.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u ∧
          ConfinedOrFreshBuffer initial.length W₀ h' u := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  obtain ⟨hcf, loc, hlk, hcell⟩ := hml j₀ hm
  refine ⟨hcf, loc, by simpa [push] using hlk, fun u hget' => ?_⟩
  cases hrj : ρ j₀ with
  | objAt fs cd oid =>
    rw [hrj] at hlk
    have hsr : SlotRole cellKey (roleAt W loc) := (hρ j₀) (.slot cellKey loc) (by
      rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      obtain ⟨w, hw, -, hwr⟩ := hok.2 loc role hrl
      have hw' : h'[loc]? = some w :=
        cellKey_kept_of_stepKeepsCellKey hkc hok hσ (hρ j₀) (by rw [hrj]; exact hlk) hw hp
      rw [hget'] at hw'; cases hw'
      exact ⟨confinedOrFreshArr_of_stepSpinesWithin hsw_check hlen hok hσ hwr hp hsw (hcell u hw).1,
        ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' hwr (hcell u hw).2⟩
  | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk

private theorem shift_modLazy_of_post {n₀ n m : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hkc : stepKeepsCellKey Φ = true)
    (hlen : initial.length ≤ h.length)
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hml : ∀ j ∈ pre.modLazy,
      ConfinedOrFresh initial.length W₀ (ρ j) ∧
      ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
          ConfinedOrFreshBuffer initial.length W₀ h u) :
    ∀ j ∈ pre.shift.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u ∧
          ConfinedOrFreshBuffer initial.length W₀ h' u := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  obtain ⟨hcf, loc, hlk, hcell⟩ := hml j₀ hm
  refine ⟨hcf, loc, by simpa [push] using hlk, fun u hget' => ?_⟩
  cases hrj : ρ j₀ with
  | objAt fs cd oid =>
    rw [hrj] at hlk
    have hsr : SlotRole cellKey (roleAt W loc) := (hρ j₀) (.slot cellKey loc) (by
      rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
    cases hrl : roleAt W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      obtain ⟨w, hw, -, hwr⟩ := hok.2 loc role hrl
      have hw' : h'[loc]? = some w :=
        cellKey_kept_of_stepKeepsCellKey hkc hok hσ (hρ j₀) (by rw [hrj]; exact hlk) hw hp
      rw [hget'] at hw'; cases hw'
      exact ⟨confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hσ hwr hp (hcell u hw).1,
        ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' hwr (hcell u hw).2⟩
  | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk

private theorem shift_modLazy_of_writeArr {n₀ n m k : Nat} {W₀ : WorldT n₀} {W : WorldT n} {U : WorldT m}
    {ρ : Env} {obj val v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hle : m ≤ n) (hx : WExt (trunc m hle W) U)
    (hok : HeapOk n W h) (hok' : HeapOk m U h') (hρ : RootsOk W ρ) (hval_obj : isVal obj = true) (hval_u : isVal val = true)
    (href_u : RefsOk W val) (hv : isVal v = true)
    (hp : Post Φ ρ h h')
    (hst : Steps k h (.writeAt cellKey obj val) h' v)
    (hu_arr : ConfinedOrFreshArr initial.length W₀ h val)
    (hu_buf : ConfinedOrFreshBuffer initial.length W₀ h val)
    (hml : ∀ j ∈ pre.modLazy,
      ConfinedOrFresh initial.length W₀ (ρ j) ∧
      ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u ∧
          ConfinedOrFreshBuffer initial.length W₀ h u) :
    ∀ j ∈ pre.shift.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u ∧
          ConfinedOrFreshBuffer initial.length W₀ h' u := by
  have hheap : ∃ loc', loc' < h.length ∧ h' = h.set loc' val := by
    cases hst with
    | refl => simp [isVal] at hv
    | next hs hrest =>
      cases hs with
      | writeC1 hs1 => exact absurd hs1 (value_no_step hval_obj)
      | writeC2 _ hs1 => exact absurd hs1 (value_no_step hval_u)
      | writeField _ _ hlt =>
        cases hrest with
        | refl => exact ⟨_, hlt, rfl⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (by simp [isVal]))
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  obtain ⟨hcf, loc, hlk, hcell⟩ := hml j₀ hm
  refine ⟨hcf, loc, by simpa [push] using hlk, fun u hget' => ?_⟩
  obtain ⟨loc', hlt', hset⟩ := hheap
  subst hset
  by_cases heq : loc = loc'
  · subst heq
    rw [List.getElem?_set_self hlt'] at hget'
    cases hget'
    exact ⟨confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hρ href_u hp hu_arr,
      ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' href_u hu_buf⟩
  · rw [List.getElem?_set_ne (Ne.symm heq)] at hget'
    cases hrj : ρ j₀ with
    | objAt fs cd oid =>
      rw [hrj] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := (hρ j₀) (.slot cellKey loc) (by
        rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hrl : roleAt W loc with
      | none => rw [hrl] at hsr; cases hsr
      | some role =>
        obtain ⟨w, hw, -, hwr⟩ := hok.2 loc role hrl
        rw [hget'] at hw; cases hw
        exact ⟨confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hρ hwr hp (hcell u hget').1,
          ConfinedOrFreshBuffer.of_ext hlen hle hx hok hok' hwr (hcell u hget').2⟩
    | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk

private theorem steps_freshArrObj_confinedOrFreshArr {n₀ k : Nat} {W₀ : WorldT n₀} {w : Nat}
    {ρ : Env} {initial h h' : Heap} {v : Val} {freshSpines : List Nat} {t : Tm}
    (hval_lt : ∀ i, i < w → isVal (ρ i) = true) (hscoped : ∀ i, Scoped 0 (ρ i))
    (hlen : initial.length ≤ h.length)
    (hfs : ∀ j ∈ freshSpines, ∃ ls, ρ j = .arr ls ∧ ∀ loc, some loc ∈ ls → initial.length ≤ loc)
    (hfa : LocalConfinement.isFreshArrObjTerm w freshSpines t = true)
    (hv : isVal v = true) (hst : Steps k h (instantiate 0 ρ t) h' v) :
    ConfinedOrFreshArr initial.length W₀ h' v := by
  cases t with
  | makeAt pr ks es =>
    cases pr with
    | absent =>
      cases ks with
      | cons k1 ks1 =>
        cases ks1 with
        | cons k2 ks2 =>
          cases ks2 with
          | nil =>
            cases es with
            | cons e1 es1 =>
              cases es1 with
              | cons e2 es2 =>
                cases es2 with
                | nil =>
                  cases e1 with
                  | var si =>
                    cases e2 with
                    | var pi =>
                      simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq,
                        decide_eq_true_eq, List.contains_iff_mem] at hfa
                      obtain ⟨⟨⟨rfl, rfl⟩, hsmem⟩, hpi⟩ := hfa
                      obtain ⟨ls, hls_eq, hls_ge⟩ := hfs si hsmem
                      have hst' : Steps k h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, ρ pi]) h' v := by
                        simpa [instantiate, hls_eq] using hst
                      exact steps_makeArrObj_confinedOrFreshArr hlen hls_ge (hval_lt pi hpi) hv hst'
                    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
            | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
          | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
        | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
      | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
  | letE a b =>
    cases a with
    | arrLit args =>
      cases b with
      | makeAt pr ks es =>
        cases pr with
        | absent =>
          cases ks with
          | cons k1 ks1 =>
            cases ks1 with
            | cons k2 ks2 =>
              cases ks2 with
              | nil =>
                cases es with
                | cons e1 es1 =>
                  cases es1 with
                  | cons e2 es2 =>
                    cases es2 with
                    | nil =>
                      cases e1 with
                      | var z =>
                        cases z with
                        | zero =>
                          cases e2 with
                          | var pi =>
                            cases pi with
                            | zero => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | succ pi =>
                              simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true,
                                beq_iff_eq, decide_eq_true_eq] at hfa
                              obtain ⟨⟨⟨rfl, rfl⟩, -⟩, hpi⟩ := hfa
                              have hpi' : pi < w := by simpa using hpi
                              have hsc_pi : Scoped 0 (ρ pi) := hscoped pi
                              have hst' : Steps k h
                                  (.letE (.arrLit (instantiateArgs 0 ρ args))
                                    (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, ρ pi])) h' v := by
                                simpa [instantiate, Nat.add_comm] using hst
                              exact steps_letArrObj_confinedOrFreshArr hlen (hval_lt pi hpi') hsc_pi hv hst'
                          | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | succ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
            | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
          | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
        | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa

private theorem steps_letArrObj_freshObject {k : Nat} {h h' : Heap}
    {args : List Tm} {pval : Tm} {v : Val} {m₀ : Nat}
    (hle : m₀ ≤ h.length) (hscp : Scoped 0 pval) (hv : isVal v = true)
    (hst : Steps k h (.letE (.arrLit args) (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, pval])) h' v) :
    FreshObjectAt m₀ v ∧ HeapKnowledge.descriptorSpine v = none := by
  obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split_local hv hst
  have hlen1 := steps_length_le_local h1
  simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
    subst_above hscp (Nat.zero_le 0)] at h2
  exact ⟨steps_makeAt_freshObject (Nat.le_trans hle hlen1) h2 hv, steps_makeAt_noDescriptor h2 hv⟩

private theorem steps_freshArrObj_freshObject {w k : Nat} {ρ : Env} {initial h h' : Heap}
    {v : Val} {freshSpines : List Nat} {t : Tm}
    (hscoped : ∀ i, Scoped 0 (ρ i)) (hlen : initial.length ≤ h.length)
    (hfa : LocalConfinement.isFreshArrObjTerm w freshSpines t = true)
    (hv : isVal v = true) (hst : Steps k h (instantiate 0 ρ t) h' v) :
    FreshObjectAt initial.length v ∧ HeapKnowledge.descriptorSpine v = none := by
  cases t with
  | makeAt pr ks es =>
    cases pr with
    | absent =>
      simp only [instantiate] at hst
      exact ⟨steps_makeAt_freshObject hlen hst hv, steps_makeAt_noDescriptor hst hv⟩
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
  | letE a b =>
    cases a with
    | arrLit args =>
      cases b with
      | makeAt pr ks es =>
        cases pr with
        | absent =>
          cases ks with
          | cons k1 ks1 =>
            cases ks1 with
            | cons k2 ks2 =>
              cases ks2 with
              | nil =>
                cases es with
                | cons e1 es1 =>
                  cases es1 with
                  | cons e2 es2 =>
                    cases es2 with
                    | nil =>
                      cases e1 with
                      | var z =>
                        cases z with
                        | zero =>
                          cases e2 with
                          | var pi =>
                            cases pi with
                            | zero => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | succ pi =>
                              simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true,
                                beq_iff_eq, decide_eq_true_eq] at hfa
                              obtain ⟨⟨⟨rfl, rfl⟩, -⟩, hpi⟩ := hfa
                              have hpi' : pi < w := by simpa using hpi
                              have hsc_pi : Scoped 0 (ρ pi) := hscoped pi
                              have hst' : Steps k h
                                  (.letE (.arrLit (instantiateArgs 0 ρ args))
                                    (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, ρ pi])) h' v := by
                                simpa [instantiate, Nat.add_comm] using hst
                              exact steps_letArrObj_freshObject hlen hsc_pi hv hst'
                          | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | succ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
            | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
          | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
        | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa

private theorem rewriteSpecEntry_props {dflt : Change} {pre : SpecNode} {slotOf : Nat → Option Nat}
    {isInertPos : Nat → Bool}
    {e e' : CallEffects.EffectRegion × Change}
    (h : rewriteSpecEntry dflt pre slotOf isInertPos e = some e') :
    e'.2 = e.2 ∧ (e' ≠ e → dflt.le e'.2 = true) := by
  obtain ⟨R, δ⟩ := e
  cases R with
  | base r =>
    simp only [rewriteSpecEntry] at h
    split at h
    · cases h
    · cases r with
      | spine p q =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h
            exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | viewBuffer p q =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h
            exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | pathCells p q =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h
            exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | cells p =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | field p _ =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | path p q _ =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · rename_i hc; cases h
              exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2⟩
            · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | fields p =>
        dsimp only at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | pathFields p q =>
        cases q with
        | nil =>
          dsimp only at h
          split at h
          · cases h
          · split at h
            · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
            · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
        | cons _ _ => dsimp only at h; cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | _ => dsimp only at h; cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
  | reach p acc =>
    simp only [rewriteSpecEntry] at h
    split at h
    · cases h
    · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
  | modState | fields => simp only [rewriteSpecEntry, Option.some.injEq] at h; subst h; exact ⟨rfl, fun hne => (hne rfl).elim⟩

private theorem spineOf_elements_of_refsOk {n : Nat} {W : WorldT n} {v : Tm} {sp : Nat}
    (hv : RefsOk W v) (hsp : Footprints.spineOf v = some sp) :
    HeapKnowledge.descriptorSpine v = none ∧ HeapKnowledge.elementsOf v = some sp := by
  cases v with
  | objAt fs cd oid =>
    simp only [Footprints.spineOf, fieldsOf] at hsp
    cases cd with
    | view sp' f m =>
      have hsr := hv (.view sp' f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
      simp [hsp, RefOk] at hsr
    | _ => simp [HeapKnowledge.descriptorSpine, HeapKnowledge.elementsOf, hsp]
  | _ => simp [Footprints.spineOf, fieldsOf] at hsp

/-- An inert value (no own fields, no descriptor spine) has no locations in any
concrete `Region` rooted at it. -/
private theorem inert_no_regionMem {σ : Env} {h : Heap} {p l : Nat} {r : Region}
    (hin : fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none)
    (hrt : ModuleOwnership.rootOf r = some p) :
    r.mem σ h l = false := by
  have hfl : fieldLocs (σ p) = [] := by simp [fieldLocs, hin.1]
  have hel : HeapKnowledge.elementsOf (σ p) = none := by
    cases hv : σ p with
    | objAt fs cd oid =>
      rw [hv] at hin
      simp only [fieldsOf] at hin
      have hfs : fs = [] := hin.1
      subst hfs
      cases cd with
      | view _ _ _ => simp [HeapKnowledge.descriptorSpine] at hin
      | absent | bound _ _ _ | graph _ _ _ _ _ _ _ _ => simp [HeapKnowledge.elementsOf]
    | _ => simp [HeapKnowledge.elementsOf]
  have hsc : spineCells h (σ p) = [] := by
    simp [spineCells, hin.1, hin.2, entriesAt]
  have hrp_cons : ∀ f q, HeapKnowledge.readPath h (σ p) (f :: q) = none := by
    intro f q
    cases hv : σ p with
    | objAt fs cd oid =>
      rw [hv] at hin; simp only [fieldsOf] at hin; rw [hin.1]
      simp [HeapKnowledge.readPath]
    | _ => simp [HeapKnowledge.readPath]
  cases r with
  | all | allFields | cls _ | viewBuffer _ _ => simp [ModuleOwnership.rootOf] at hrt
  | field x k =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    simp [Region.mem, hin.1]
  | fields x =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    simp [Region.mem, hfl]
  | cells x =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    simp [Region.mem, hsc]
  | path x q k =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hin.1]
    | cons f rest => simp [Region.mem, hrp_cons]
  | pathFields x q =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hfl]
    | cons f rest => simp [Region.mem, hrp_cons]
  | pathCells x q =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hsc]
    | cons f rest => simp [Region.mem, hrp_cons]
  | spine x q =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hel]
    | cons f rest => simp [Region.mem, hrp_cons]
  | elemSpines x q =>
    simp only [ModuleOwnership.rootOf, Option.some.injEq] at hrt; subst hrt
    cases q with
    | nil => simp [Region.mem, HeapKnowledge.readPath, hsc]
    | cons f rest => simp [Region.mem, hrp_cons]

private theorem inert_no_viewBufferMem {σ : Env} {h : Heap} {p l : Nat} {q : List String}
    (hin : fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none) :
    (Region.viewBuffer p q).mem σ h l = false := by
  cases q with
  | nil => simp [Region.mem, HeapKnowledge.readPath, HeapKnowledge.viewBufferOf, hin.2]
  | cons f rest =>
    have hrp : HeapKnowledge.readPath h (σ p) (f :: rest) = none := by
      cases hv : σ p with
      | objAt fs cd oid =>
        rw [hv] at hin; simp only [fieldsOf] at hin; rw [hin.1]; simp [HeapKnowledge.readPath]
      | _ => simp [HeapKnowledge.readPath]
    simp [Region.mem, hrp]

/-- An inert value has no locations in any `.reach p acc` region. -/
private theorem inert_no_reachMem {σ : Env} {h : Heap} {p l : Nat} {acc : List CallEffects.AccPath}
    (hin : fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none) :
    CallEffects.reachMem acc σ h p l = false := by
  have hsc : spineCells h (σ p) = [] := by simp [spineCells, hin.1, hin.2, entriesAt]
  have hstep : ∀ step, CallEffects.stepVal h step (σ p) = [] := by
    intro step; unfold CallEffects.stepVal
    split
    · simp [hsc]
    · simp [hin.1]
  have hfold_nil : ∀ ps : List String,
      ps.foldl (fun (vs : List Val) step => vs.flatMap (CallEffects.stepVal h step)) [] = [] := by
    intro ps; induction ps with | nil => rfl | cons s rest ih => simpa using ih
  unfold CallEffects.reachMem
  refine List.any_eq_false.mpr fun e _ => ?_
  cases hp : e.path with
  | nil =>
    simp only [CallEffects.reachVals, List.foldl_nil, List.any_cons, List.any_nil, Bool.or_false]
    simp [CallEffects.accEntryLocs, hin.1, hin.2, hsc]
  | cons s rest =>
    simp only [CallEffects.reachVals, List.foldl_cons, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hstep s, hfold_nil rest, List.any_nil, Bool.false_eq_true, not_false_eq_true]

private theorem renameBaseRegionM_mem_orInert {sub : Nat → Option Nat} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x ∨ (fieldsOf (ρ₁ x) = [] ∧ HeapKnowledge.descriptorSpine (ρ₁ x) = none))
    {r r' : Region} (hr : CallEffects.renameBaseRegionM sub r = some r') {h : Heap} {l : Nat}
    (hmem : r.mem ρ₁ h l = true) : r'.mem ρ₂ h l = true := by
  cases r with
  | cls c | all | allFields => cases hr; exact hmem
  | viewBuffer x p =>
    simp only [CallEffects.renameBaseRegionM] at hr
    cases hx : sub x with
    | none => simp [hx] at hr
    | some y =>
      simp only [hx, Option.map_some, Option.some.injEq] at hr
      subst hr
      rcases hsub x y hx with heq | hin
      · simpa [Region.mem, heq] using hmem
      · rw [inert_no_viewBufferMem hin] at hmem; cases hmem
  | field x k | fields x | cells x | path x p k | pathFields x p | pathCells x p | spine x p | elemSpines x p =>
    simp only [CallEffects.renameBaseRegionM] at hr
    cases hx : sub x with
    | none => simp [hx] at hr
    | some y =>
      simp only [hx, Option.map_some, Option.some.injEq] at hr
      subst hr
      rcases hsub x y hx with heq | hin
      · simpa [Region.mem, heq] using hmem
      · rw [inert_no_regionMem hin rfl] at hmem; cases hmem

private theorem effectRegion_renameM_mem_orInert {sub : Nat → Option Nat} {wp : WorldPreds} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x ∨ (fieldsOf (ρ₁ x) = [] ∧ HeapKnowledge.descriptorSpine (ρ₁ x) = none))
    {R R' : CallEffects.EffectRegion} (hR : R.renameM sub = some R') {h : Heap} {l : Nat}
    (hmem : R.mem wp ρ₁ h l = true) : R'.mem wp ρ₂ h l = true := by
  cases R with
  | base r =>
    simp only [CallEffects.EffectRegion.renameM] at hR
    cases hr : CallEffects.renameBaseRegionM sub r with
    | none => simp [hr] at hR
    | some r' =>
      simp only [hr, Option.map_some, Option.some.injEq] at hR
      subst hR
      exact renameBaseRegionM_mem_orInert hsub hr hmem
  | reach x acc =>
    simp only [CallEffects.EffectRegion.renameM] at hR
    cases hx : sub x with
    | none => simp [hx] at hR
    | some y =>
      simp only [hx, Option.map_some, Option.some.injEq] at hR
      subst hR
      rcases hsub x y hx with heq | hin
      · simpa [CallEffects.EffectRegion.mem, CallEffects.reachMem, heq] using hmem
      · have hfalse := inert_no_reachMem (acc := acc) (h := h) (l := l) hin
        simp [CallEffects.EffectRegion.mem, hfalse] at hmem
  | modState | fields =>
    cases hR; exact hmem

private theorem foldr_droppedMax_ge_local {sub : Nat → Option Nat} :
    ∀ (es : List (CallEffects.EffectRegion × Change)) {e : CallEffects.EffectRegion × Change},
      e ∈ es → e.1.renameM sub = none →
      e.2.le (es.foldr (fun p acc => match p.1.renameM sub with | some _ => acc | none => p.2.max acc) .keep) = true
  | [], _, hm, _ => by cases hm
  | p :: es, e, hm, hnone => by
    simp only [List.mem_cons] at hm
    simp only [List.foldr_cons]
    rcases hm with rfl | hm
    · rw [hnone]; exact Change.le_max_left e.2 _
    · have ih := foldr_droppedMax_ge_local es hm hnone
      cases p.1.renameM sub with
      | some _ => exact ih
      | none => exact change_le_trans_local ih (Change.le_max_right p.2 _)

private theorem bnd_renameM_orInert_le {sub : Nat → Option Nat} {wp : WorldPreds} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x ∨ (fieldsOf (ρ₁ x) = [] ∧ HeapKnowledge.descriptorSpine (ρ₁ x) = none))
    {spec : CallEffects.EffectSpec} (hdflt : spec.dflt = .keep) (h : Heap) (l : Nat) :
    (spec.bnd wp ρ₁ h l).le ((spec.renameM sub).bnd wp ρ₂ h l) = true := by
  let droppedMax := spec.entries.foldr (fun e acc =>
    match e.1.renameM sub with | some _ => acc | none => e.2.max acc) .keep
  have hcov2 : (spec.renameM sub).cov wp ρ₂ h l =
      ((spec.entries.filterMap fun (e : CallEffects.EffectRegion × Change) =>
        (e.1.renameM sub).map fun r' => (r', e.2.max droppedMax)).filter
        (fun e => e.1.mem wp ρ₂ h l)).map Prod.snd := rfl
  unfold CallEffects.EffectSpec.bnd
  cases h2 : (spec.renameM sub).cov wp ρ₂ h l with
  | nil =>
    have hnoKept : ∀ e ∈ spec.entries, e.1.mem wp ρ₁ h l = true → e.1.renameM sub = none := by
      intro e he hm
      cases hr : e.1.renameM sub with
      | none => rfl
      | some r' =>
        have hmem2 : e.2.max droppedMax ∈ (spec.renameM sub).cov wp ρ₂ h l := by
          rw [hcov2]
          refine List.mem_map.mpr ⟨(r', e.2.max droppedMax), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · exact List.mem_filterMap.mpr ⟨e, he, by simp [hr]⟩
          · exact effectRegion_renameM_mem_orInert hsub hr hm
        rw [h2] at hmem2; cases hmem2
    cases h1 : spec.cov wp ρ₁ h l with
    | nil => exact Change.le_max_left spec.dflt droppedMax
    | cons c cs =>
      refine CallEffects.maxChanges_le_of_all fun d hd => ?_
      rw [← h1] at hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      obtain ⟨heS, hm⟩ := List.mem_filter.mp he
      exact change_le_trans_local (foldr_droppedMax_ge_local spec.entries heS (hnoKept e heS hm))
        (Change.le_max_right spec.dflt droppedMax)
  | cons c₂ cs₂ =>
    cases h1 : spec.cov wp ρ₁ h l with
    | nil => simp [hdflt, Change.le, Change.rank]
    | cons c₁ cs₁ =>
      have hc₂Mem : c₂ ∈ (spec.renameM sub).cov wp ρ₂ h l := by rw [h2]; exact List.mem_cons_self ..
      rw [hcov2] at hc₂Mem
      obtain ⟨⟨r₂, c₂'⟩, hflt, rfl⟩ := List.mem_map.mp hc₂Mem
      obtain ⟨hfm, _⟩ := List.mem_filter.mp hflt
      obtain ⟨e₂, _, hmap₂⟩ := List.mem_filterMap.mp hfm
      cases hr₂ : e₂.1.renameM sub with
      | none => simp [hr₂] at hmap₂
      | some r₂' =>
        simp only [hr₂, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap₂
        obtain ⟨rfl, rfl⟩ := hmap₂
        refine CallEffects.maxChanges_le_of_all fun d hd => ?_
        rw [← h1] at hd
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        obtain ⟨heS, hm⟩ := List.mem_filter.mp he
        cases hr : e.1.renameM sub with
        | some r' =>
          have hmem2 : e.2.max droppedMax ∈ e₂.2.max droppedMax :: cs₂ := by
            rw [← h2, hcov2]
            refine List.mem_map.mpr ⟨(r', e.2.max droppedMax), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
            · exact List.mem_filterMap.mpr ⟨e, heS, by simp [hr]⟩
            · exact effectRegion_renameM_mem_orInert hsub hr hm
          exact change_le_trans_local (Change.le_max_left e.2 droppedMax) (CallEffects.maxChanges_ge_mem hmem2)
        | none =>
          have hdm := foldr_droppedMax_ge_local spec.entries heS hr
          have hle2 : droppedMax.le (e₂.2.max droppedMax) = true := Change.le_max_right _ _
          exact change_le_trans_local hdm (change_le_trans_local hle2 (CallEffects.maxChanges_ge_mem (List.mem_cons_self ..)))

/-- Pointwise bound entailment for `rewriteSpecWith` on all `l < initial.length`. -/
private theorem rewriteSpecWith_bnd_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {ρ σ : Env} {pre : SpecNode} {slotOf : Nat → Option Nat}
    {isInertPos : Nat → Bool} {csp : CallEffects.EffectSpec}
    (hpos : 0 < n) (hW : WorldAdm W)
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W)
    (hmod : ∀ l < initial.length, isConfined W l = isConfined W₀ l)
    (hσ : RootsOk W σ)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hinPos : ∀ p, isInertPos p = true → fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none)
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j))
    (hfan : ∀ j ∈ pre.freshArrNull, FreshArrOrInert initial.length h (ρ j))
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hfv : ∀ p ∈ pre.freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshViewOrInert initial.length h u)
    (hfvc : ∀ p ∈ pre.freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshCells initial.length h u)
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j))
    (hin : ∀ j ∈ pre.inert, fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    {l : Nat} (hlt₀ : l < initial.length) :
    (csp.bnd (WorldPreds.ofWorld W) σ h l).le ((rewriteSpecWith pre slotOf csp isInertPos).bnd (WorldPreds.ofWorld W) σ h l) = true := by
  have hmem_pres : ∀ e ∈ csp.entries, e.1.mem (WorldPreds.ofWorld W) σ h l = true →
      ∃ e' ∈ (rewriteSpecWith pre slotOf csp isInertPos).entries, e'.1.mem (WorldPreds.ofWorld W) σ h l = true ∧ e'.2 = e.2 := by
    intro ⟨R, δ⟩ he hm
    cases hre : rewriteSpecEntry csp.dflt pre slotOf isInertPos (R, δ) with
    | some e' =>
      refine ⟨e', List.mem_filterMap.mpr ⟨(R, δ), he, hre⟩, ?_, (rewriteSpecEntry_props hre).1⟩
      cases R with
      | base r =>
        simp only [rewriteSpecEntry] at hre
        split at hre
        · cases hre
        · cases r with
          | spine p q =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
                  List.contains_iff_mem] at hcond
                obtain ⟨⟨rfl, -⟩, s, hs, hma_s⟩ := hcond
                have hcf := hma s hma_s; rw [← hslot p s hs] at hcf
                have hc0 := hcf.spine_mem_confined hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | viewBuffer p q =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
                  List.contains_iff_mem] at hcond
                obtain ⟨⟨rfl, -⟩, s, hs, hmv_s⟩ := hcond
                have hcb := hmv s hmv_s; rw [← hslot p s hs] at hcb
                have hc0 := hcb.viewBuffer_mem_confined hok₀ hok hroles hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | cells p =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨-, s, hs, hms⟩ := hcond
                have hcf := hma s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.cells_mem_confined hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | pathCells p q =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨⟨rfl, -⟩, s, hs, hms⟩ := hcond
                have hcf := hma s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.cells_mem_confined hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | field p k =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨-, s, hs, hms⟩ := hcond
                have hcf := hmo s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.field_mem_confined (h := h) hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | path p q k =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · cases hre
              · split at hre
                · rename_i hcond; cases hre
                  simp only [Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true, List.contains_iff_mem] at hcond
                  obtain ⟨⟨rfl, -⟩, s, hs, hms⟩ := hcond
                  have hcf := hmo s hms; rw [← hslot p s hs] at hcf
                  have hc0 := hcf.field_mem_confined (h := h) hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                  simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
                · cases hre; exact hm
          | fields p =>
            dsimp only at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨-, s, hs, hms⟩ := hcond
                have hcf := hmo s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.fields_mem_confined (h := h) hlt₀ hm
                simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | pathFields p q =>
            cases q with
            | nil =>
              dsimp only at hre
              split at hre
              · cases hre
              · split at hre
                · rename_i hcond; cases hre
                  simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                  obtain ⟨-, s, hs, hms⟩ := hcond
                  have hcf := hmo s hms; rw [← hslot p s hs] at hcf
                  have hc0 := hcf.fields_mem_confined (h := h) hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                  simp [EffectRegion.mem, WorldPreds.ofWorld, hmod l hlt₀, hc0]
                · cases hre; exact hm
            | cons _ _ => dsimp only at hre; cases hre; exact hm
          | _ => dsimp only at hre; cases hre; exact hm
      | reach p acc =>
        simp only [rewriteSpecEntry] at hre
        split at hre
        · cases hre
        · cases hre; exact hm
      | modState | fields => simp only [rewriteSpecEntry, Option.some.injEq] at hre; subst hre; exact hm
    | none =>
      exfalso
      cases R with
      | base r =>
        simp only [rewriteSpecEntry] at hre
        split at hre
        · rename_i hin_cond
          obtain ⟨p, hp, hin_s⟩ := option_any_eq_true hin_cond
          have hin_p : fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none := by
            rcases Bool.or_eq_true_iff.mp hin_s with hip | his
            · exact hinPos p hip
            · obtain ⟨s, hs, hms⟩ := option_any_eq_true his
              have h := hin s (List.contains_iff_mem.mp hms)
              rwa [← hslot p s hs] at h
          have hfalse := inert_no_regionMem (h := h) (l := l) hin_p hp
          simp only [EffectRegion.mem, hfalse] at hm; cases hm
        · cases r with
          | spine p q =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
              simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at hms
              simp only [EffectRegion.mem, Region.mem] at hm
              cases hrp : HeapKnowledge.readPath h (σ p) q with
              | none => simp [hrp] at hm
              | some u =>
                rw [hrp] at hm; dsimp only at hm
                rcases hms with hfv_s | ⟨rfl, hfa_or_n⟩
                · have hfv_u := hfv (s, q) hfv_s u (by rwa [← hslot p s hs])
                  have hru : RefsOk W u := readPath_refsOk_local hok (hσ p) hrp
                  have hfalse := hfv_u.no_old_spine hok₀ hok hroles hru hlt₀
                  rw [hfalse] at hm; cases hm
                · simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp; subst hrp
                  have hfr_or : FreshArrOrInert initial.length h (ρ s) := by
                    rcases hfa_or_n with hfa_s | hfan_s
                    · exact .inl (hfa s hfa_s)
                    · exact hfan s hfan_s
                  rcases hfr_or with ⟨sp0, ls, hsp, hge, -, -⟩ | ⟨hfs_u, hds_u⟩
                  · rw [← hslot p s hs] at hsp
                    have ⟨_, hsp_el⟩ := spineOf_elements_of_refsOk (hσ p) hsp
                    rw [hsp_el] at hm
                    have hspl : sp0 = l := Option.some.inj (beq_iff_eq.mp hm)
                    omega
                  · rw [← hslot p s hs] at hfs_u hds_u
                    cases hu : σ p with
                    | objAt fs cd oid =>
                      rw [hu] at hfs_u hds_u hm
                      simp only [fieldsOf] at hfs_u
                      cases cd with
                      | view _ _ _ => simp [HeapKnowledge.descriptorSpine] at hds_u
                      | _ => simp [HeapKnowledge.elementsOf, hfs_u] at hm
                    | _ => rw [hu] at hm; simp [HeapKnowledge.elementsOf] at hm
            · split at hre <;> cases hre
          | viewBuffer p q =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              rcases Bool.or_eq_true_iff.mp hfr with hip | hopt
              · have hfalse := inert_no_viewBufferMem (h := h) (l := l) (q := q) (hinPos p hip)
                simp only [EffectRegion.mem, hfalse] at hm; cases hm
              · obtain ⟨s, hs, hms⟩ := option_any_eq_true hopt
                rcases Bool.or_eq_true_iff.mp hms with hins | hfvs
                · have hin_p := hin s (List.contains_iff_mem.mp hins); rw [← hslot p s hs] at hin_p
                  have hfalse := inert_no_viewBufferMem (h := h) (l := l) (q := q) hin_p
                  simp only [EffectRegion.mem, hfalse] at hm; cases hm
                · simp only [EffectRegion.mem, Region.mem] at hm
                  cases hrp : HeapKnowledge.readPath h (σ p) q with
                  | none => simp [hrp] at hm
                  | some u =>
                    rw [hrp, Option.bind_some] at hm
                    have hfv_u := hfv (s, q) (List.contains_iff_mem.mp hfvs) u (by rwa [← hslot p s hs])
                    have hfalse := FreshViewOrInert.no_old_viewBuffer hok₀ hok hroles (σ := fun _ => u) (p := 0) hfv_u hlt₀
                    simp only [Region.mem, HeapKnowledge.readPath, Option.bind_some] at hfalse
                    rw [hfalse] at hm; cases hm
            · split at hre <;> cases hre
          | cells p =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
              simp only [Bool.or_eq_true, List.contains_iff_mem] at hms
              have hmemc : some l ∈ spineCells h (σ p) := by simpa [EffectRegion.mem, Region.mem] using hm
              rcases hms with ((hfa_s | hfan_s) | hfv_s) | hfvc_s
              · have hfr := hfa s hfa_s; rw [← hslot p s hs] at hfr
                have := hfr.freshCells (hfr.noDescriptorSpine (hσ p)) l hmemc; omega
              · have hfn := hfan s hfan_s; rw [← hslot p s hs] at hfn
                have := hfn.freshCells (hσ p) l hmemc; omega
              · have hfv_u := hfv (s, []) hfv_s (σ p) (by simp [HeapKnowledge.readPath, hslot p s hs])
                have := hfv_u.freshCells hpos hW hok (hσ p) l hmemc; omega
              · have hfc := hfvc (s, []) hfvc_s (σ p) (by simp [HeapKnowledge.readPath, hslot p s hs])
                have := hfc l hmemc; omega
            · split at hre <;> cases hre
          | pathCells p q =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
              simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at hms
              simp only [EffectRegion.mem, Region.mem] at hm
              cases hrp : HeapKnowledge.readPath h (σ p) q with
              | none => rw [hrp] at hm; cases hm
              | some u =>
                rw [hrp] at hm
                have hmemc : some l ∈ spineCells h u := by simpa using hm
                rcases hms with (⟨rfl, hfa_or_n⟩ | hfv_s) | hfvc_s
                · simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp; subst hrp
                  rcases hfa_or_n with hfa_s | hfan_s
                  · have hfr := hfa s hfa_s; rw [← hslot p s hs] at hfr
                    have := hfr.freshCells (hfr.noDescriptorSpine (hσ p)) l hmemc; omega
                  · have hfn := hfan s hfan_s; rw [← hslot p s hs] at hfn
                    have := hfn.freshCells (hσ p) l hmemc; omega
                · have hfv_u := hfv (s, q) hfv_s u (by rwa [← hslot p s hs])
                  have hru : RefsOk W u := readPath_refsOk_local hok (hσ p) hrp
                  have := hfv_u.freshCells hpos hW hok hru l hmemc; omega
                · have hfc := hfvc (s, q) hfvc_s u (by rwa [← hslot p s hs])
                  have := hfc l hmemc; omega
            · split at hre <;> cases hre
          | field p k =>
            dsimp only at hre
            split at hre
            · rename_i hfr
              rcases Bool.or_eq_true_iff.mp hfr with hfo_s | hfa_s
              · obtain ⟨s, hs, hms⟩ := option_any_eq_true hfo_s
                have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
                exact freshObjectAt_not_old_field h hlt₀ (by simpa [EffectRegion.mem, Region.mem] using hm)
              · simp only [Bool.and_eq_true, beq_iff_eq] at hfa_s
                obtain ⟨rfl, hfr'⟩ := hfa_s
                obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr'
                rcases Bool.or_eq_true_iff.mp hms with hfa_or_n | hfv_s
                · have hif : FreshIfSpine initial.length (σ p) := by
                    rw [hslot p s hs]
                    rcases Bool.or_eq_true_iff.mp hfa_or_n with h1 | h2
                    · exact (hfa s (List.contains_iff_mem.mp h1)).freshAt.ifSpine
                    · exact (hfan s (List.contains_iff_mem.mp h2)).freshIfSpine
                  simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hm
                  have hsp : spineOf (σ p) = some l := by
                    cases hu : σ p with
                    | objAt fs cd oid => rw [hu] at hm; simpa [spineOf, fieldsOf] using hm
                    | _ => rw [hu] at hm; simp [fieldsOf] at hm
                  have := hif l hsp; omega
                · have hfv_u := hfv (s, []) (List.contains_iff_mem.mp hfv_s) (σ p) (by simp [HeapKnowledge.readPath, hslot p s hs])
                  have hnone := hfv_u.no_arraySpineKey (hσ p)
                  simp [EffectRegion.mem, Region.mem, hnone] at hm
            · split at hre <;> cases hre
          | path p q k =>
            dsimp only at hre
            split at hre
            · rename_i hfv_cond
              simp only [Bool.and_eq_true, beq_iff_eq] at hfv_cond
              obtain ⟨rfl, hfv_opt⟩ := hfv_cond
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfv_opt
              simp only [EffectRegion.mem, Region.mem] at hm
              cases hrp : HeapKnowledge.readPath h (σ p) q with
              | none => simp [hrp] at hm
              | some u =>
                rw [hrp] at hm
                have hfv_u := hfv (s, q) (List.contains_iff_mem.mp hms) u (by rwa [← hslot p s hs])
                have hru : RefsOk W u := readPath_refsOk_local hok (hσ p) hrp
                have hnone := hfv_u.no_arraySpineKey hru
                simp [hnone] at hm
            · split at hre
              · rename_i hfr
                simp only [Bool.and_eq_true, List.isEmpty_iff] at hfr
                obtain ⟨rfl, hfr'⟩ := hfr
                rcases Bool.or_eq_true_iff.mp hfr' with hfo_s | hfa_s
                · obtain ⟨s, hs, hms⟩ := option_any_eq_true hfo_s
                  have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
                  exact freshObjectAt_not_old_field h hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                · simp only [Bool.and_eq_true, beq_iff_eq] at hfa_s
                  obtain ⟨rfl, hfr''⟩ := hfa_s
                  obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr''
                  have hif : FreshIfSpine initial.length (σ p) := by
                    rw [hslot p s hs]
                    rcases Bool.or_eq_true_iff.mp hms with h1 | h2
                    · exact (hfa s (List.contains_iff_mem.mp h1)).freshAt.ifSpine
                    · exact (hfan s (List.contains_iff_mem.mp h2)).freshIfSpine
                  simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
                  have hsp : spineOf (σ p) = some l := by
                    cases hu : σ p with
                    | objAt fs cd oid => rw [hu] at hm; simpa [spineOf, fieldsOf] using hm
                    | _ => rw [hu] at hm; simp [fieldsOf] at hm
                  have := hif l hsp; omega
              · split at hre <;> cases hre
          | fields p =>
            dsimp only at hre
            split at hre
            · rename_i hfo_s
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfo_s
              have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
              exact freshObjectAt_not_old_fields h hlt₀ (by simpa [EffectRegion.mem, Region.mem] using hm)
            · split at hre <;> cases hre
          | pathFields p q =>
            cases q with
            | nil =>
              dsimp only at hre
              split at hre
              · rename_i hfo_s
                obtain ⟨s, hs, hms⟩ := option_any_eq_true hfo_s
                have h := hfo s (List.contains_iff_mem.mp hms); rw [← hslot p s hs] at h
                exact freshObjectAt_not_old_fields h hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
              · split at hre <;> cases hre
            | cons _ _ => dsimp only at hre; cases hre
          | _ => dsimp only at hre; cases hre
      | reach p acc =>
        simp only [rewriteSpecEntry] at hre
        split at hre
        · rename_i hin_cond
          have hin_p : fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none := by
            rcases Bool.or_eq_true_iff.mp hin_cond with hip | his
            · exact hinPos p hip
            · obtain ⟨s, hs, hms⟩ := option_any_eq_true his
              have h := hin s (List.contains_iff_mem.mp hms)
              rwa [← hslot p s hs] at h
          have hfalse := inert_no_reachMem (acc := acc) (h := h) (l := l) hin_p
          simp only [EffectRegion.mem, hfalse] at hm; cases hm
        · cases hre
      | modState | fields => simp [rewriteSpecEntry] at hre
  unfold EffectSpec.bnd
  cases hc1 : csp.cov (WorldPreds.ofWorld W) σ h l with
  | nil =>
    cases hc2 : (rewriteSpecWith pre slotOf csp isInertPos).cov (WorldPreds.ofWorld W) σ h l with
    | nil => simp only [rewriteSpecWith]; cases csp.dflt <;> rfl
    | cons c2 cs2 =>
      have hc2_mem : c2 ∈ (rewriteSpecWith pre slotOf csp isInertPos).cov (WorldPreds.ofWorld W) σ h l := by rw [hc2]; exact .head _
      obtain ⟨e', he', hce'⟩ := List.mem_map.mp hc2_mem
      obtain ⟨he'm, hm'⟩ := List.mem_filter.mp he'
      obtain ⟨⟨R, δ⟩, heS, hre⟩ := List.mem_filterMap.mp he'm
      have hge_dflt : csp.dflt.le e'.2 = true := by
        cases hEq : (e' == (R, δ)) with
        | true =>
          have := eq_of_beq hEq; subst this
          have hmem1 : δ ∈ csp.cov (WorldPreds.ofWorld W) σ h l :=
            List.mem_map.mpr ⟨(R, δ), List.mem_filter.mpr ⟨heS, hm'⟩, rfl⟩
          rw [hc1] at hmem1; cases hmem1
        | false =>
          exact (rewriteSpecEntry_props hre).2 (fun heq => by simp [heq] at hEq)
      rw [hce'] at hge_dflt
      exact change_le_trans_local hge_dflt (maxChanges_ge_mem (cs := c2 :: cs2) (.head _))
  | cons c1 cs1 =>
    refine maxChanges_le_of_all fun d hd => ?_
    have hd_mem : d ∈ csp.cov (WorldPreds.ofWorld W) σ h l := by rw [hc1]; exact hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd_mem
    obtain ⟨heS, hme⟩ := List.mem_filter.mp he
    obtain ⟨e', he'm, hme', hdeq⟩ := hmem_pres e heS hme
    have hmem2 : e.2 ∈ (rewriteSpecWith pre slotOf csp isInertPos).cov (WorldPreds.ofWorld W) σ h l :=
      List.mem_map.mpr ⟨e', List.mem_filter.mpr ⟨he'm, hme'⟩, hdeq⟩
    cases hc2 : (rewriteSpecWith pre slotOf csp isInertPos).cov (WorldPreds.ofWorld W) σ h l with
    | nil => rw [hc2] at hmem2; cases hmem2
    | cons x xs => rw [hc2] at hmem2; exact maxChanges_ge_mem hmem2

private theorem widenNonSpineSpec_bnd_le {n : Nat} {W : WorldT n} {h : Heap}
    {wp : WorldPreds} {σ : Env} {allowAllFields allowFields allowViews : Change → Bool} {csp : CallEffects.EffectSpec}
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hwpEq : ∀ l, wp.fieldLoc l = isFieldLoc W l) {l : Nat} (hlt : l < h.length) :
    (csp.bnd wp σ h l).le ((widenNonSpineSpec allowAllFields allowFields allowViews csp).bnd wp σ h l) = true := by
  have hmem : ∀ e ∈ csp.entries, e.1.mem wp σ h l = true →
      ∃ e' ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).entries, e'.1.mem wp σ h l = true ∧ e'.2 = e.2 := by
    intro ⟨R, δ⟩ he hm
    refine ⟨widenNonSpineEntry csp.dflt allowAllFields allowFields allowViews (R, δ), List.mem_map.mpr ⟨(R, δ), he, rfl⟩, ?_, ?_⟩
    · cases R with
      | base r =>
        have hrm : r.mem σ h l = true := by simpa [EffectRegion.mem] using hm
        cases r with
        | viewBuffer x p =>
          simp only [widenNonSpineEntry]
          split
          · simp only [Footprints.Region.mem] at hrm
            simp only [EffectRegion.mem, Footprints.Region.mem]
            split at hrm
            · split at hrm
              · rename_i hget; rw [hget]; rfl
              · cases hrm
            · cases hrm
          · exact hm
        | _ =>
          simp only [widenNonSpineEntry]
          split
          · rename_i hcond
            have hnf := (Bool.and_eq_true_iff.mp hcond).2
            split
            · simp [EffectRegion.mem, hwpEq l, nonSpineField_isFieldLoc hok hσ hnf hlt hrm]
            · split
              · simpa [EffectRegion.mem] using nonSpineField_mem_allFields hok hσ hnf hlt hrm
              · exact hm
          · exact hm
      | reach _ _ | modState | fields => exact hm
    · cases R with
      | base r =>
        cases r with
        | viewBuffer _ _ => simp only [widenNonSpineEntry]; split <;> rfl
        | _ => simp only [widenNonSpineEntry]; split <;> (try split) <;> (try split) <;> rfl
      | reach _ _ | modState | fields => rfl
  have hdflt_le : ∀ e' ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).entries,
      e' ∉ csp.entries → csp.dflt.le e'.2 = true := by
    intro e' he' hnot
    obtain ⟨⟨R, δ⟩, he, rfl⟩ := List.mem_map.mp he'
    cases R with
    | base r =>
      cases r with
      | viewBuffer x p =>
        simp only [widenNonSpineEntry] at hnot ⊢
        by_cases hcond : (csp.dflt.le δ && allowViews δ) = true
        · simp only [hcond, ↓reduceIte]; exact (Bool.and_eq_true_iff.mp hcond).1
        · simp only [hcond] at hnot; exact False.elim (hnot he)
      | _ =>
        simp only [widenNonSpineEntry] at hnot ⊢
        split at hnot
        · rename_i hcond
          simp only [hcond, ↓reduceIte]
          split at hnot
          · rename_i h1; simp only [h1, ↓reduceIte]; exact (Bool.and_eq_true_iff.mp hcond).1
          · rename_i h1; simp only [h1]
            split at hnot
            · rename_i h2; simp only [h2, ↓reduceIte]; exact (Bool.and_eq_true_iff.mp hcond).1
            · exact False.elim (hnot he)
        · exact False.elim (hnot he)
    | reach _ _ | modState | fields => exact False.elim (hnot he)
  unfold EffectSpec.bnd
  cases hc1 : csp.cov wp σ h l with
  | nil =>
    cases hc2 : (widenNonSpineSpec allowAllFields allowFields allowViews csp).cov wp σ h l with
    | nil => simp only [widenNonSpineSpec]; cases csp.dflt <;> rfl
    | cons c2 cs2 =>
      have hc2_mem : c2 ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).cov wp σ h l := by rw [hc2]; exact .head _
      obtain ⟨e', he', hm', rfl⟩ : ∃ e' ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).entries, e'.1.mem wp σ h l = true ∧ e'.2 = c2 := by
        simpa [EffectSpec.cov] using hc2_mem
      have hle_c2 : csp.dflt.le e'.2 = true := by
        by_cases hin : e' ∈ csp.entries
        · have : e'.2 ∈ csp.cov wp σ h l := List.mem_map.mpr ⟨e', List.mem_filter.mpr ⟨hin, hm'⟩, rfl⟩
          rw [hc1] at this; cases this
        · exact hdflt_le e' he' hin
      exact change_le_trans_local hle_c2 (maxChanges_ge_mem (cs := e'.2 :: cs2) (.head _))
  | cons c1 cs1 =>
    refine maxChanges_le_of_all fun c hc => ?_
    have hc_mem : c ∈ csp.cov wp σ h l := by rw [hc1]; exact hc
    obtain ⟨e, he, hm, rfl⟩ : ∃ e ∈ csp.entries, e.1.mem wp σ h l = true ∧ e.2 = c := by
      simpa [EffectSpec.cov] using hc_mem
    obtain ⟨e', he', hm', heq⟩ := hmem e he hm
    have hmem2 : e.2 ∈ (widenNonSpineSpec allowAllFields allowFields allowViews csp).cov wp σ h l :=
      List.mem_map.mpr ⟨e', List.mem_filter.mpr ⟨he', hm'⟩, heq⟩
    cases hc2 : (widenNonSpineSpec allowAllFields allowFields allowViews csp).cov wp σ h l with
    | nil => rw [hc2] at hmem2; cases hmem2
    | cons c2 cs2 => rw [hc2] at hmem2; exact maxChanges_ge_mem hmem2

private theorem rewriteCalleeSpec_bnd_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {ρ σ : Env} {pre : SpecNode} {t : Tm} {csp : CallEffects.EffectSpec}
    (hpos : 0 < n) (hW : WorldAdm W)
    (hok₀ : HeapOk n₀ W₀ initial) (hok : HeapOk n W h)
    (hroles : RolesPreserved W₀ W)
    (hmod : ∀ l < initial.length, isConfined W l = isConfined W₀ l)
    (hσ : RootsOk W σ)
    (hslot : ∀ p s, callPosSlot t p = some s → σ p = ρ s)
    (hinPos : ∀ p, callPosInertLit t p = true → fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none)
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j))
    (hfan : ∀ j ∈ pre.freshArrNull, FreshArrOrInert initial.length h (ρ j))
    (hfo : ∀ j ∈ pre.freshObj, FreshObjOrInert initial.length (ρ j))
    (hfv : ∀ p ∈ pre.freshView, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshViewOrInert initial.length h u)
    (hfvc : ∀ p ∈ pre.freshViewCells, ∀ u, HeapKnowledge.readPath h (ρ p.1) p.2 = some u → FreshCells initial.length h u)
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hmv : ∀ j ∈ pre.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h (ρ j))
    (hin : ∀ j ∈ pre.inert, fieldsOf (ρ j) = [] ∧ HeapKnowledge.descriptorSpine (ρ j) = none)
    {l : Nat} (hlt₀ : l < initial.length) :
    (csp.bnd (WorldPreds.ofWorld W) σ h l).le ((rewriteCalleeSpec pre t csp).bnd (WorldPreds.ofWorld W) σ h l) = true :=
  rewriteSpecWith_bnd_le hpos hW hok₀ hok hroles hmod hσ hslot hinPos hfa hfan hfo hfv hfvc hmo hma hmv hin hlt₀

/-- Lookup in `slots base ks` for a duplicate-free key list `ks` returns `base + idx`. -/
private theorem slots_lookup_of_nodup : ∀ (ks : List PropKey) (base idx : Nat) (k : PropKey),
    noDupKeys ks = true → ks[idx]? = some k →
    (slots base ks).lookup k = some (base + idx)
  | [], _, _, _, _, hget => by simp at hget
  | k0 :: rest, base, idx, k, hnd, hget => by
    simp only [noDupKeys, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp [slots]
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      have hne : (k == k0) = false := by
        cases h : (k == k0) with
        | false => rfl
        | true =>
          have := beq_iff_eq.mp h; subst this
          have hmem : rest.contains k = true := List.contains_iff_mem.mpr (List.mem_of_getElem? hget)
          rw [hnd.1] at hmem; cases hmem
      simp only [slots, List.lookup, hne]
      have ih := slots_lookup_of_nodup rest (base + 1) idx' k hnd.2 hget
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

/-- Evaluating `.makeAt .absent ks (es.map ...)` where every `e ∈ es` is `.var u`
produces an object whose `f`-field reads `ρ u` in `h'`. -/
private theorem steps_makeObj_field_read {k : Nat} {h h' : Heap} {ρ : Env} {ks : List PropKey}
    {es : List Tm} {v : Val} {width : Nat}
    (hlen_eq : ks.length = es.length)
    (hnd : noDupKeys ks = true)
    (hvars : ∀ e ∈ es, ∃ u, e = .var u ∧ u < width)
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true)
    (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent ks (instantiateArgs 0 ρ es)) h' v) :
    ∀ {f : String} {u : Nat}, (.str f, .var u) ∈ ks.zip es →
      HeapKnowledge.readPath h' v [f] = some (ρ u) := by
  have hvals : ∀ a ∈ instantiateArgs 0 ρ es, isVal a = true := by
    intro a ha
    have : a ∈ es.map (instantiate 0 ρ) := by simpa [instantiateArgs_eq_map] using ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp this
    obtain ⟨u, rfl, hult⟩ := hvars e he
    exact hval_lt u hult
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | makeArg ha _ hs1 =>
      intro _ _ _
      exact False.elim (value_no_step (hvals _ (List.mem_of_getElem? ha)) hs1)
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length ks) .absent (h.length + (instantiateArgs 0 ρ es).length)) = true := rfl
      cases hrest with
      | refl =>
        intro f u hmem
        obtain ⟨idx, hidx, hpair⟩ := List.mem_iff_getElem.mp hmem
        have hidx_ks : idx < ks.length := by rw [List.length_zip] at hidx; omega
        have hidx_es : idx < es.length := by omega
        have hks_get : ks[idx]? = some (.str f) := by
          rw [List.getElem?_eq_getElem hidx_ks]
          have := congrArg Prod.fst hpair; simpa [List.getElem_zip] using this
        have hes_get : es[idx]? = some (.var u) := by
          rw [List.getElem?_eq_getElem hidx_es]
          have := congrArg Prod.snd hpair; simpa [List.getElem_zip] using this
        have hlk := slots_lookup_of_nodup ks h.length idx (.str f) hnd hks_get
        have hget : ((h ++ instantiateArgs 0 ρ es) ++ [.nul])[h.length + idx]? = some (ρ u) := by
          have hlen_inst : (instantiateArgs 0 ρ es).length = es.length := by
            simp [instantiateArgs_eq_map]
          have hlt1 : h.length + idx < (h ++ instantiateArgs 0 ρ es).length := by
            rw [List.length_append, hlen_inst]; omega
          rw [List.getElem?_append_left hlt1, List.getElem?_append_right (Nat.le_add_right _ _)]
          simp only [Nat.add_sub_cancel_left, instantiateArgs_eq_map, List.getElem?_map, hes_get,
            Option.map_some, instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
        simp only [HeapKnowledge.readPath, hlk, hget]
      | next hs2 _ => intro _ _ _; exact False.elim (value_no_step hv0 hs2)

/-- Reading own field `.str f` on a typed slot `j` satisfying `fieldOperand (expand G A) (.str f)`
evaluates via `readField` and returns `HeapKnowledge.readPath h (ρ j) [f] = some v`. -/
private theorem steps_readField_of_fieldOperand {G : NormalGraph ι} {Γ : List (Ty ι)}
    {n k : Nat} {W : WorldT n} {h h' : Heap} {ρ : Env} {j : Nat} {A : Ty ι} {f : String} {v : Val}
    (he : EnvOk G Γ ρ n W) (hhv : Confinement.HeapVals h)
    (hA : Γ[j]? = some A) (hplain : G.plainTy A = true)
    (hop : HeapExpressionRules.fieldOperand (expand G A) (.str f) = true)
    (hv : isVal v = true) (hst : Steps k h (.readAt (.str f) (ρ j)) h' v) :
    h' = h ∧ ∃ fs cd oid loc, ρ j = .objAt fs cd oid ∧ fs.lookup (.str f) = some loc ∧ h[loc]? = some v := by
  have hj_sem := he.2 j A hA
  obtain ⟨cl, hcl, hsem, -⟩ := (PositiveRules.expand_sem G A hplain n W (ρ j)).mp hj_sem
  simp only [HeapExpressionRules.fieldOperand, Bool.and_eq_true, List.all_eq_true] at hop
  have hcf := hop.2 cl hcl
  obtain ⟨_, fs, cd, oid, loc, _, hobj, hlk, -, -, -⟩ := HeapExpressionRules.clauseField_typed hcl hcf hsem
  rw [hobj] at hst
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | readC hs1 => exact absurd hs1 (value_no_step rfl)
    | readField hfd hlu =>
      rw [hlk] at hfd; cases hfd
      cases hrest with
      | refl => exact ⟨rfl, fs, cd, oid, loc, hobj, hlk, hlu⟩
      | next hs2 _ => exact absurd hs2 (value_no_step (hhv loc _ hlu))
    | readProto hnone _ _ => rw [hlk] at hnone; cases hnone
    | readMissing hnone _ => rw [hlk] at hnone; cases hnone

private theorem isPureValArg_isVal {width : Nat} {ρ : Env}
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true) :
    ∀ {a : Tm}, isPureValArg width a = true → isVal (instantiate 0 ρ a) = true
  | .var j, h => by simp only [isPureValArg, decide_eq_true_eq] at h; exact hval_lt j h
  | .nul, _ | .undef, _ | .tru, _ | .fls, _ | .num _, _ | .str _, _ | .bigint _, _ | .sym _, _ => rfl
  | .objAt .., h | .arr _, h | .viewSpine .., h | .readAt .., h | .writeAt .., h
  | .makeAt .., h | .invoke .., h | .construct .., h | .letE .., h | .arith .., h
  | .arrLit _, h | .elemAt .., h | .setElem .., h | .lenOf _, h | .spread _, h
  | .throw _, h | .merge .., h | .makeKey .., h | .goto .., h | .frame .., h => by
    simp [isPureValArg, isInertLit] at h

/-- Post-step satisfaction of all `SpecNode` invariants on `push v ρ` in `h'`. -/
private structure PostHolds (spec : CallEffects.EffectSpec) {n₀ : Nat} (W₀ : WorldT n₀)
    (entry ρ : Env) (v : Val) (initial h' : Heap) (post : SpecNode) : Prop where
  holds : spec.Holds (WorldPreds.ofWorld W₀) entry initial h'
  links : ∀ p ∈ post.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (push v ρ p.1)
  freshSpines : ∀ j ∈ post.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c', some c' ∈ ls → initial.length ≤ c'
  freshArr : ∀ j ∈ post.freshArr, FreshRegionAt initial.length h' (push v ρ j)
  freshArrNull : ∀ j ∈ post.freshArrNull, FreshArrOrInert initial.length h' (push v ρ j)
  freshObj : ∀ j ∈ post.freshObj, FreshObjOrInert initial.length (push v ρ j)
  freshObjExact : ∀ j ∈ post.freshObjExact, FreshObjectAt initial.length (push v ρ j)
  freshObjArr : ∀ j ∈ post.freshObjArr, FreshObjArrAt initial.length h' (push v ρ j)
  freshView : ∀ p ∈ post.freshView, ∀ u, HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u →
    FreshViewOrInert initial.length h' u
  freshViewCells : ∀ p ∈ post.freshViewCells, ∀ u, HeapKnowledge.readPath h' (push v ρ p.1) p.2 = some u →
    FreshCells initial.length h' u
  orFresh : ∀ p ∈ post.orFresh, OrFreshPath initial h' (entry p.2.1) p.2.2 (push v ρ p.1)
  orFreshCell : ∀ p ∈ post.orFreshCell,
    FreshObjectAt initial.length (push v ρ p.1) ∧
    ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
      h'[loc]? = some u ∧ OrFreshPath initial h' (entry p.2.1) p.2.2 u
  modOwned : ∀ j ∈ post.modOwned, ConfinedOrFresh initial.length W₀ (push v ρ j)
  modOwnedArr : ∀ j ∈ post.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h' (push v ρ j)
  modOwnedView : ∀ j ∈ post.modOwnedView, ConfinedOrFreshBuffer initial.length W₀ h' (push v ρ j)
  modNested : ∀ j ∈ post.modNested, ConfinedNested initial.length W₀ (push v ρ j)
  modLazy : ∀ j ∈ post.modLazy,
    ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
    ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
      ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u ∧
        ConfinedOrFreshBuffer initial.length W₀ h' u
  modClosure : ∀ j ∈ post.modClosure, ConfinedClosure initial.length W₀ (push v ρ j)
  modGetFn : ∀ p ∈ post.modGetFn, ConfinedGetPair initial.length W₀ (push v ρ p.1) (push v ρ p.2)
  inert : ∀ j ∈ post.inert, fieldsOf (push v ρ j) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ j) = none
  purePrefix : post.purePrefix = true → ∀ loc < initial.length, h'[loc]? = initial[loc]?
  spinesExtendPrefix : post.spinesExtendPrefix = true → ∀ loc < initial.length, isSpineCell initial loc = true → isSpineCell h' loc = true
  linkOrInert : ∀ p ∈ post.linkOrInert, push v ρ p.1 = entry p.2 ∨ (fieldsOf (push v ρ p.1) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ p.1) = none)

private theorem postHolds_copyReceiver {spec : CallEffects.EffectSpec} {n₀ : Nat} {W₀ : WorldT n₀}
    {entry ρ : Env} {v : Val} {initial h' : Heap} {post : SpecNode} {r : Nat}
    (hvr : v = ρ r) (hp : PostHolds spec W₀ entry ρ v initial h' post) :
    PostHolds spec W₀ entry ρ v initial h' (copyReceiverToResult r post) := by
  have h0r : push v ρ 0 = push v ρ (r + 1) := hvr
  refine ⟨hp.holds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp.purePrefix, hp.spinesExtendPrefix, ?_⟩
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, x, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.links (r + 1, x, q) hm
    · exact hp.links p h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshSpines (r + 1) hm
    · exact hp.freshSpines j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshArr (r + 1) hm
    · exact hp.freshArr j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshArrNull (r + 1) hm
    · exact hp.freshArrNull j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshObj (r + 1) hm
    · exact hp.freshObj j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshObjExact (r + 1) hm
    · exact hp.freshObjExact j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.freshObjArr (r + 1) hm
    · exact hp.freshObjArr j h
  · intro p h u hu; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      exact hp.freshView (r + 1, q) hm u (by simpa [h0r] using hu)
    · exact hp.freshView p h u hu
  · intro p h u hu; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      exact hp.freshViewCells (r + 1, q) hm u (by simpa [h0r] using hu)
    · exact hp.freshViewCells p h u hu
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, x, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.orFresh (r + 1, x, q) hm
    · exact hp.orFresh p h
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, x, q⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.orFreshCell (r + 1, x, q) hm
    · exact hp.orFreshCell p h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modOwned (r + 1) hm
    · exact hp.modOwned j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modOwnedArr (r + 1) hm
    · exact hp.modOwnedArr j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modOwnedView (r + 1) hm
    · exact hp.modOwnedView j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modNested (r + 1) hm
    · exact hp.modNested j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modLazy (r + 1) hm
    · exact hp.modLazy j h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.modClosure (r + 1) hm
    · exact hp.modClosure j h
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, rs⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.modGetFn (r + 1, rs) hm
    · exact hp.modGetFn p h
  · intro j h; rcases List.mem_append.mp h with h | h
    · simp only [List.mem_ite_nil_right, List.mem_singleton, List.contains_iff_mem] at h
      obtain ⟨hm, rfl⟩ := h; simpa [h0r] using hp.inert (r + 1) hm
    · exact hp.inert j h
  · intro p h; rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨j, x⟩, hf, rfl⟩ := List.mem_map.mp h
      obtain ⟨hm, hjeq⟩ := List.mem_filter.mp hf; simp only [beq_iff_eq] at hjeq; subst hjeq
      simpa [h0r] using hp.linkOrInert (r + 1, x) hm
    · exact hp.linkOrInert p h

private theorem stepCheck_call_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {needExc : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {d : ProgramCertificates.Evidence ι} {eff : CallEffects.Effect}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned ownedArr : List Nat}
    {n₀ : Nat} {W₀ : WorldT n₀}
    {ε : HeapKnowledge.EntryState} {ρ ρm : Env} {s : TolerantFrames.IndexedHeap}
    {mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    {h' : Heap} {v : Val} {k : Nat}
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (hce : ce.HoldsAlways ε.heap W₀ ε.env)
    (hsW : ce.modOwnedArr ≠ [] → ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (howned : ∀ x ∈ owned, ∀ loc u, (fieldsOf (ρ x)).lookup cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hownedArr : ∀ x ∈ ownedArr, ∀ loc u, HeapKnowledge.elementsOf (ρ x) = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hinst_eq : instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (_hadmU : WorldAdm U) (hokU : HeapOk mU U h')
    (hT_inert : LocalConfinement.inertTy G c.type = true → fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none)
    (hdc : LocalConfinement.derivChecked G images codes sums c node stepK d = true)
    (hops : ExpressionEffects.selectedOperands d = true)
    (heff : ExpressionEffects.selectedEffect d = some eff)
    (hcf : callFitsSpec spec pub inWidth needExc (tbl.at l) node.expression eff = true) :
    let pre := tbl.at l
    let sh := pre.shift
    let resInert : List Nat := if LocalConfinement.inertTy G c.type then [0] else []
    let extOk := stepSpinesExtend eff.schema.normal.frame || eff.spec.any specStepSpinesExtend
    let withinOk := stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin
    let keepsCK := stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey
    let keepsLazy := withinOk && keepsCK
    let keepsF := stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields
    let keepsAll := eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll
    let keepsObjArr := keepsAll || isFreshObjAppendCall c.context.length pre node.expression eff
    let isFreshView := eff.schema.normal.freshBufferResult
    let isNestedGet := match node.expression with | .invoke (.var fi) (.var ri) _ => pre.modGetFn.contains (fi, ri) | _ => false
    let keptOFC := if withinOk then
        if keepsCK then sh.orFreshCell
        else (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
      else []
    let keptMA := if withinOk then sh.modOwnedArr
      else (pre.links.filter fun p => p.2.2.isEmpty && ce.modOwnedArr.contains p.2.1).map (·.1 + 1)
    let basePost : SpecNode := {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := (if eff.schema.normal.freshRegionResult then [0] else []) ++ (if withinOk then sh.freshArr else (pre.freshArr.filter ownedArr.contains).map (· + 1))
      freshArrNull := if withinOk then sh.freshArrNull else (pre.freshArrNull.filter ownedArr.contains).map (· + 1)
      freshObj := (if eff.schema.normal.freshObjectResult ||
        (keepsAll && isFreshObjElemReadCall c.context.length pre.freshObjArr node.expression eff)
        then [0] else []) ++ sh.freshObj
      freshObjExact := (if eff.schema.normal.freshObjectResult then [0] else []) ++ sh.freshObjExact
      freshObjArr := if keepsObjArr then sh.freshObjArr else []
      freshView := (if isFreshView then [(0, [])] else []) ++ (if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty))
      freshViewCells := (if isFreshView then [(0, [])] else []) ++
        (if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty))
         else (pre.freshViewCells.filter fun p => p.2.isEmpty && ownedArr.contains p.1).map fun (j, _) => (j + 1, []))
      orFresh := if withinOk then sh.orFresh else []
      orFreshCell := keptOFC
      modOwned := (if eff.schema.normal.freshObjectResult || isNestedGet then [0] else []) ++ sh.modOwned
      modOwnedArr := (if isFreshView && eff.schema.normal.freshObjectResult then [0] else []) ++ keptMA
      modOwnedView := (if isFreshView then [0] else []) ++ sh.modOwnedView
      modNested := sh.modNested
      modLazy := if keepsLazy then sh.modLazy else []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      inert := resInert ++ sh.inert
      freshClosures := sh.freshClosures
      purePrefix := pre.purePrefix && keepsAll
      spinesExtendPrefix := pre.spinesExtendPrefix && extOk
      linkOrInert := sh.linkOrInert }
    PostHolds spec W₀ ε.env ρ v ε.heap h'
      (if eff.schema.normal.returnsReceiver then
        match callPosSlot node.expression 0 with
        | some r => copyReceiverToResult r basePost
        | none => basePost
      else basePost) := by
  dsimp only
  have hsp_call := call_deriv_safePost hdc hops heff hcodes hsums he hkS (hinst_eq.symm ▸ href)
  rw [hinst_eq] at hsp_call
  have hcp := GraphCode.returnsPost_of_safePost hsp_call k h' v hkn hsteps hval
  let σ := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
    (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression))
  have hσ_ok : RootsOk s.W σ := callEnv_refsOk href
  have hpost : Post eff.schema.normal.frame σ s.h h' :=
    CallEffects.Effect.callPost_within hcp
  simp only [callFitsSpec, Bool.and_eq_true, Bool.or_eq_true] at hcf
  have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
    rcases hcf.1 with hsm | hsf
    · cases hcsp : eff.spec with
      | none => rw [hcsp] at hsm; cases hsm
      | some csp =>
        rw [hcsp] at hsm
        simp only [Bool.and_eq_true] at hsm
        obtain ⟨⟨⟨⟨_, _⟩, hwfR⟩, hcov⟩, hkeeps⟩ := hsm
        have hsub : ∀ p x, calleeSub (tbl.at l) node.expression p = some x → ε.env x = σ p := by
          intro p x hsub
          simp only [calleeSub, slotSub, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsub
          obtain ⟨sl, hsl, ⟨sl', x', q'⟩, hfind, hxeq⟩ := hsub
          subst hxeq
          have hpred := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpred
          obtain ⟨rfl, rfl⟩ := hpred
          have hrp := hsat.links (sl', x', []) (List.mem_of_find?_eq_some hfind)
          simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
          rw [hrp]; exact (callPosSlot_sound hsl).symm
        have hcall_sp := CallEffects.Effect.callPost_spec hcsp hcp
        have hmod := rolesPreserved_isConfined hok₀ hroles
        have hfld := rolesPreserved_isFieldLoc hok₀ hroles
        refine spec_compose_spec (wp₂ := WorldPreds.ofWorld s.W) hok₀ hρ₀ s.ok hroles hpub (fun m hm => ⟨hmod m hm, hfld m hm⟩) hsat.spinesExtendPrefix hwf hwfR hcov hkeeps hsat.holds hcall_sp.1 fun m hmlt u hu => ?_
        obtain ⟨w, hw, hch⟩ := hcall_sp.2 m u hu
        have hle1 := rewriteCalleeSpec_bnd_le (csp := csp) s.pos s.adm hok₀ s.ok hroles hmod hσ_ok
          (fun p sl hsl => callPosSlot_sound hsl)
          (fun p hp => callPosInertLit_sound hp)
          hsat.freshArr hsat.freshArrNull hsat.freshObj hsat.freshView hsat.freshViewCells
          hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hsat.inert hmlt
        have hle1w := widenNonSpineSpec_bnd_le (wp := WorldPreds.ofWorld s.W)
          (allowAllFields := fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
          (allowFields := specAllowsFields spec)
          (allowViews := specAllowsViews spec)
          (csp := rewriteCalleeSpec (tbl.at l) node.expression csp) s.ok hσ_ok (fun _ => rfl) (Nat.lt_of_lt_of_le hmlt hsat.holds.1)
        have hle2 : ((widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
            (specAllowsFields spec) (specAllowsViews spec)
            (rewriteCalleeSpec (tbl.at l) node.expression csp)).bnd (WorldPreds.ofWorld s.W) σ s.h m).le
            (((widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
            (specAllowsFields spec) (specAllowsViews spec)
            (rewriteCalleeSpec (tbl.at l) node.expression csp)).renameM
              (if csp.dflt == .keep then calleeSubOrInert (tbl.at l) node.expression else calleeSub (tbl.at l) node.expression)).bnd (WorldPreds.ofWorld s.W) ε.env s.h m) = true := by
          by_cases hd : csp.dflt == .keep
          · simp only [hd, ↓reduceIte]
            have hsub_oi : ∀ p x, calleeSubOrInert (tbl.at l) node.expression p = some x →
                ε.env x = σ p ∨ (fieldsOf (σ p) = [] ∧ HeapKnowledge.descriptorSpine (σ p) = none) := by
              intro p x hs
              simp only [calleeSubOrInert, slotSubOrInert, Option.bind_eq_some_iff] at hs
              obtain ⟨sl, hsl, hor⟩ := hs
              have hsp : σ p = ρ sl := callPosSlot_sound hsl
              cases hf1 : (tbl.at l).links.find? (fun e => e.1 == sl && e.2.2.isEmpty) with
              | some e =>
                simp only [hf1, Option.map_some, Option.orElse_some, Option.some.injEq] at hor
                subst hor
                have hpred := List.find?_some hf1
                simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpred
                obtain ⟨rfl, hnil⟩ := hpred
                have hrp := hsat.links e (List.mem_of_find?_eq_some hf1)
                rw [hnil] at hrp; simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
                exact .inl (by rw [hrp, hsp])
              | none =>
                simp only [hf1, Option.map_none, Option.orElse_none, Option.map_eq_some_iff] at hor
                obtain ⟨⟨sl', x'⟩, hf2, rfl⟩ := hor
                have hpred := List.find?_some hf2
                simp only [beq_iff_eq] at hpred; subst hpred
                rcases hsat.linkOrInert (sl', x') (List.mem_of_find?_eq_some hf2) with heq | hin
                · exact .inl (by rw [hsp, heq])
                · exact .inr (by rwa [hsp])
            exact bnd_renameM_orInert_le
              (spec := widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
                (specAllowsFields spec) (specAllowsViews spec)
                (rewriteCalleeSpec (tbl.at l) node.expression csp))
              hsub_oi (beq_iff_eq.mp hd) s.h m
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            exact EffectSpec.bnd_renameM_le (wp := WorldPreds.ofWorld s.W) hsub _ s.h m
        exact ⟨w, hw, hch.mono (change_le_trans_local (change_le_trans_local hle1 hle1w) hle2)⟩
    · have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hσ_ok hroles hpub hwf hsat
        (fun p sl hsl => callPosSlot_sound hsl)
      exact stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hσ_ok hroles hwf hsat.holds hpost hreb
        (fun p sl hsl => callPosSlot_sound hsl) hsat.freshObj
        (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
        hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hsf
  have hreadPath_of_kf : (stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields) = true →
      ∀ {q : List String} {u0 : Val}, RefsOk s.W u0 →
        HeapKnowledge.readPath h' u0 q = HeapKnowledge.readPath s.h u0 q := by
    intro hkf q u0 hru
    rcases Bool.or_eq_true_iff.mp hkf with h1 | h2
    · exact readPath_eq_of_stepKeepsFields h1 s.ok hσ_ok hpost hru
    · obtain ⟨csp, hcsp, hkf2⟩ := option_any_eq_true h2
      exact readPath_eq_of_specStepKeepsFields hkf2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp) hru
  have hcellKey_of_kc : (stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey) = true →
      ∀ {u0 : Val} {loc : Nat}, RefsOk s.W u0 → (fieldsOf u0).lookup cellKey = some loc → h'[loc]? = s.h[loc]? := by
    intro hkc u0 loc hru hlk
    rcases Bool.or_eq_true_iff.mp hkc with h1 | h2
    · cases hget : s.h[loc]? with
      | none =>
        have hsr : SlotRole cellKey (roleAt s.W loc) := by
          cases hu : u0 with
          | objAt fs cd oid =>
            rw [hu] at hru hlk; simp only [fieldsOf] at hlk
            exact hru (.slot cellKey loc) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
          | _ => rw [hu] at hlk; simp [fieldsOf] at hlk
        cases hrl : roleAt s.W loc with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          have := roleAt_lt hrl
          have hlen : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
          have hlt : loc < s.h.length := by omega
          rw [List.getElem?_eq_getElem hlt] at hget; cases hget
      | some v0 =>
        exact cellKey_kept_of_stepKeepsCellKey h1 s.ok hσ_ok hru hlk hget hpost
    · obtain ⟨csp, hcsp, hkc2⟩ := option_any_eq_true h2
      exact cellKey_kept_of_specStepKeepsCellKey hkc2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp) hru hlk
  have hrefs_of_cell : ∀ {u0 : Val} {loc : Nat} {u : Val}, RefsOk s.W u0 →
      (fieldsOf u0).lookup cellKey = some loc → s.h[loc]? = some u → RefsOk s.W u := by
    intro u0 loc u hru0 hlk hget
    have hsr : SlotRole cellKey (roleAt s.W loc) := by
      cases hu : u0 with
      | objAt fs cd oid =>
        rw [hu] at hru0 hlk; simp only [fieldsOf] at hlk
        exact hru0 (.slot cellKey loc) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      | _ => rw [hu] at hlk; simp [fieldsOf] at hlk
    cases hrl : roleAt s.W loc with
    | none => rw [hrl] at hsr; cases hsr
    | some role =>
      obtain ⟨w, hw, -, hrw⟩ := s.ok.2 loc role hrl
      rw [hget] at hw; cases hw; exact hrw
  have hbase : PostHolds spec W₀ ε.env ρ v ε.heap h' {
      links := (tbl.at l).shift.links
      freshSpines := (tbl.at l).shift.freshSpines
      freshArr := (if eff.schema.normal.freshRegionResult then [0] else []) ++
        (if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then (tbl.at l).shift.freshArr else ((tbl.at l).freshArr.filter ownedArr.contains).map (· + 1))
      freshArrNull := if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then (tbl.at l).shift.freshArrNull else ((tbl.at l).freshArrNull.filter ownedArr.contains).map (· + 1)
      freshObj := (if eff.schema.normal.freshObjectResult ||
        ((eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll) &&
          isFreshObjElemReadCall c.context.length (tbl.at l).freshObjArr node.expression eff)
        then [0] else []) ++ (tbl.at l).shift.freshObj
      freshObjExact := (if eff.schema.normal.freshObjectResult then [0] else []) ++ (tbl.at l).shift.freshObjExact
      freshObjArr := if (eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll) ||
          isFreshObjAppendCall c.context.length (tbl.at l) node.expression eff then (tbl.at l).shift.freshObjArr else []
      freshView := (if eff.schema.normal.freshBufferResult then [(0, [])] else []) ++
        (if stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields then (tbl.at l).shift.freshView else (tbl.at l).shift.freshView.filter (·.2.isEmpty))
      freshViewCells := (if eff.schema.normal.freshBufferResult then [(0, [])] else []) ++
        (if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then
          (if stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields then (tbl.at l).shift.freshViewCells else (tbl.at l).shift.freshViewCells.filter (·.2.isEmpty))
         else ((tbl.at l).freshViewCells.filter fun p => p.2.isEmpty && ownedArr.contains p.1).map fun (j, _) => (j + 1, []))
      orFresh := if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then (tbl.at l).shift.orFresh else []
      orFreshCell := if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then
          if stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey then (tbl.at l).shift.orFreshCell
          else ((tbl.at l).orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
        else []
      modOwned := (if eff.schema.normal.freshObjectResult ||
          (match node.expression with | .invoke (.var fi) (.var ri) _ => (tbl.at l).modGetFn.contains (fi, ri) | _ => false)
        then [0] else []) ++ (tbl.at l).shift.modOwned
      modOwnedArr := (if eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult then [0] else []) ++
        (if stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin then (tbl.at l).shift.modOwnedArr
         else ((tbl.at l).links.filter fun p => p.2.2.isEmpty && ce.modOwnedArr.contains p.2.1).map (·.1 + 1))
      modOwnedView := (if eff.schema.normal.freshBufferResult then [0] else []) ++ (tbl.at l).shift.modOwnedView
      modNested := (tbl.at l).shift.modNested
      modLazy := if (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) &&
          (stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey) then (tbl.at l).shift.modLazy else []
      modClosure := (tbl.at l).shift.modClosure
      modGetFn := (tbl.at l).shift.modGetFn
      inert := (if LocalConfinement.inertTy G c.type then [0] else []) ++ (tbl.at l).shift.inert
      freshClosures := (tbl.at l).shift.freshClosures
      purePrefix := (tbl.at l).purePrefix && (eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll)
      spinesExtendPrefix := (tbl.at l).spinesExtendPrefix && (stepSpinesExtend eff.schema.normal.frame || eff.spec.any specStepSpinesExtend)
      linkOrInert := (tbl.at l).shift.linkOrInert } := by
    refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, shift_modNested_ok hsat.modNested, ?_, shift_modClosure_ok hsat.modClosure,
      shift_modGetFn_ok hsat.modGetFn, ?_, ?_, ?_, shift_linkOrInert_ok hsat.linkOrInert⟩
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfr_res : eff.schema.normal.freshRegionResult = true
        · simp only [hfr_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
          obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := CallEffects.Effect.callPost_freshRegion hfr_res hcp
          exact ⟨sp, ls, hsp, Nat.le_trans hsat.len hge, hls, fun c' hc' => Nat.le_trans hsat.len (hcs c' hc')⟩
        · simp only [hfr_res] at hj; cases hj
      · by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
        · simp only [hsw_ok, ↓reduceIte] at hj
          rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
          · exact shift_freshArr_of_post_within h1 hsat.len s.ok hσ_ok hpost
              (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.freshArr j hj
          · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
            have hpost2 := post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp)
            exact shift_freshArr_of_post_within (posts := []) rfl hsat.len s.ok hσ_ok hpost2
              (fun _ h => by cases h) hsat.freshArr j hj
        · simp only [hsw_ok, Bool.false_eq_true, ↓reduceIte] at hj
          obtain ⟨j₀, hfm, rfl⟩ := List.mem_map.mp hj
          obtain ⟨hm, hown⟩ := List.mem_filter.mp hfm
          obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := hsat.freshArr j₀ hm
          have hel : HeapKnowledge.elementsOf (ρ j₀) = some sp := by
            cases hrx : ρ j₀ with
            | objAt fs cd oid =>
              rw [hrx] at hsp; simp only [spineOf, fieldsOf] at hsp
              simp [HeapKnowledge.elementsOf, hsp]
            | _ => rw [hrx] at hsp; simp [spineOf, fieldsOf] at hsp
          have hls' : h'[sp]? = some (.arr ls) :=
            hownedArr j₀ (List.contains_iff_mem.mp hown) sp (.arr ls) hel hls
          exact ⟨sp, ls, hsp, hge, hls', hcs⟩
    · intro j hj
      by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
      · simp only [hsw_ok, ↓reduceIte] at hj
        rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
        · exact shift_freshArrNull_of_post_within h1 hsat.len s.ok hσ_ok hpost
            (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.freshArrNull j hj
        · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
          have hpost2 := post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp)
          exact shift_freshArrNull_of_post_within (posts := []) rfl hsat.len s.ok hσ_ok hpost2
            (fun _ h => by cases h) hsat.freshArrNull j hj
      · simp only [hsw_ok, Bool.false_eq_true, ↓reduceIte] at hj
        obtain ⟨j₀, hfm, rfl⟩ := List.mem_map.mp hj
        obtain ⟨hm, hown⟩ := List.mem_filter.mp hfm
        rcases hsat.freshArrNull j₀ hm with ⟨sp, ls, hsp, hge, hls, hcs⟩ | hin
        · have hel : HeapKnowledge.elementsOf (ρ j₀) = some sp := by
            cases hrx : ρ j₀ with
            | objAt fs cd oid =>
              rw [hrx] at hsp; simp only [spineOf, fieldsOf] at hsp
              simp [HeapKnowledge.elementsOf, hsp]
            | _ => rw [hrx] at hsp; simp [spineOf, fieldsOf] at hsp
          have hls' : h'[sp]? = some (.arr ls) :=
            hownedArr j₀ (List.contains_iff_mem.mp hown) sp (.arr ls) hel hls
          exact .inl ⟨sp, ls, hsp, hge, hls', hcs⟩
        · exact .inr hin
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfo_res : (eff.schema.normal.freshObjectResult ||
            ((eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll) &&
              isFreshObjElemReadCall c.context.length (tbl.at l).freshObjArr node.expression eff)) = true
        · simp only [hfo_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
          rcases Bool.or_eq_true_iff.mp hfo_res with hfo_r | hel_r
          · obtain ⟨hobj, hown⟩ := CallEffects.Effect.callPost_freshObject hfo_r hcp
            exact .inl ⟨hobj, fun l hl => Nat.le_trans hsat.len (hown l hl)⟩
          · obtain ⟨hka, hel⟩ := Bool.and_eq_true_iff.mp hel_r
            obtain ⟨F, hFm, hFcond⟩ := List.any_eq_true.mp hel
            cases F with
            | element rpos apos kIdx =>
              cases rpos with
              | zero =>
                cases apos with
                | zero => simp at hFcond
                | succ p =>
                  simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel] at hFcond
                  cases hcps : callPosSlot node.expression p with
                  | none => rw [hcps] at hFcond; cases hFcond
                  | some a =>
                    rw [hcps] at hFcond
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hFcond
                    obtain ⟨_, ha_mem⟩ := hFcond
                    have hfa' : FreshObjArrAt ε.heap.length h' (ρ a) := by
                      refine freshObjArrAt_of_keep_all s.ok (hρ a) ?_ (hsat.freshObjArr a ha_mem)
                      intro loc hlt_s
                      rcases Bool.or_eq_true_iff.mp hka with h1 | h2
                      · simp only [List.all_eq_true, beq_iff_eq] at h1
                        have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
                        obtain ⟨w, hw, hch⟩ := hpost.2 loc _ hu
                        have hweq : w = s.h[loc]'hlt_s := by
                          rcases hch with rfl | ⟨e, he, -, hδ⟩
                          · rfl
                          · have heq := h1 e he; rw [heq] at hδ; exact hδ
                        rw [hw, hweq, ← hu]
                      · obtain ⟨csp, hcsp, hka2⟩ := option_any_eq_true h2
                        exact all_kept_of_specStepKeepsAll hka2 (CallEffects.Effect.callPost_spec hcsp hcp) hlt_s
                    have hens := CallEffects.Effect.callPost_ensures hFm hcp
                    simp only [HeapKnowledge.IndexFact.HoldsAt] at hens
                    obtain ⟨sto, ls, idx, hsto, hls, _, hlt_i, hpres, hhole⟩ := hens
                    have hpos_eq : CallEffects.ensuresEnv v
                        (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
                        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) (p + 1) = ρ a := by
                      simpa [CallEffects.ensuresEnv] using callPosSlot_sound (ρ := ρ) hcps
                    rw [hpos_eq] at hsto
                    obtain ⟨sp, ls', hsp', _, hls', hcs'⟩ := hfa'
                    have hel_eq : HeapKnowledge.elementsOf (ρ a) = some sp := by
                      cases hρa : ρ a with
                      | objAt fs c _ =>
                        rw [hρa] at hsp'
                        simp only [Footprints.spineOf, fieldsOf] at hsp'
                        simp [HeapKnowledge.elementsOf, hsp']
                      | _ => rw [hρa] at hsp'; simp [Footprints.spineOf, fieldsOf] at hsp'
                    rw [hel_eq] at hsto; cases hsto
                    rw [hls'] at hls
                    simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls
                    subst hls
                    cases ho : ls'[idx]? with
                    | none => exact absurd ho (by simp; omega)
                    | some opt =>
                      cases opt with
                      | none =>
                        have hv_u : v = .undef := by simpa [CallEffects.ensuresEnv] using hhole ho
                        simp only [push, hv_u]
                        exact .inr ⟨rfl, rfl⟩
                      | some c =>
                        have hc_mem : some c ∈ ls' := List.mem_of_getElem? ho
                        have hv_eq : h'[c]? = some v := by simpa [CallEffects.ensuresEnv] using hpres c ho
                        simp only [push]
                        exact (hcs' c hc_mem).2 v hv_eq
              | succ _ => simp at hFcond
            | _ => simp at hFcond
        · simp only [hfo_res] at hj; cases hj
      · exact shift_freshObj_ok hsat.freshObj j hj
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfo_res : eff.schema.normal.freshObjectResult = true
        · simp only [hfo_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
          obtain ⟨hobj, hown⟩ := CallEffects.Effect.callPost_freshObject hfo_res hcp
          exact ⟨hobj, fun l hl => Nat.le_trans hsat.len (hown l hl)⟩
        · simp only [hfo_res] at hj; cases hj
      · exact shift_freshObjExact_ok hsat.freshObjExact j hj
    · intro j hj
      by_cases hkoa : ((eff.schema.normal.frame.all (·.2 == .keep) || eff.spec.any specStepKeepsAll) ||
          isFreshObjAppendCall c.context.length (tbl.at l) node.expression eff) = true
      · simp only [hkoa, ↓reduceIte] at hj
        obtain ⟨j₀, hm_fa, rfl⟩ := List.mem_map.mp hj
        rcases Bool.or_eq_true_iff.mp hkoa with hka | happ
        · refine freshObjArrAt_of_keep_all s.ok (hρ j₀) ?_ (hsat.freshObjArr j₀ hm_fa)
          intro loc hlt_s
          rcases Bool.or_eq_true_iff.mp hka with h1 | h2
          · simp only [List.all_eq_true, beq_iff_eq] at h1
            have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
            obtain ⟨w, hw, hch⟩ := hpost.2 loc _ hu
            have hweq : w = s.h[loc]'hlt_s := by
              rcases hch with rfl | ⟨e, he, -, hδ⟩
              · rfl
              · have heq := h1 e he; rw [heq] at hδ; exact hδ
            rw [hw, hweq, ← hu]
          · obtain ⟨csp, hcsp, hka2⟩ := option_any_eq_true h2
            exact all_kept_of_specStepKeepsAll hka2 (CallEffects.Effect.callPost_spec hcsp hcp) hlt_s
        · unfold isFreshObjAppendCall at happ
          simp only [Bool.and_eq_true] at happ
          obtain ⟨⟨hext, hsapp⟩, hargs_ok⟩ := happ
          cases hexp : node.expression with
          | invoke fn recv args =>
            rw [hexp] at hargs_ok hinst_eq hcp
            have hgrow := PromiseCalls.statesExtension_grows hext hcp
            have happ_p := PromiseCalls.statesAppend_appends hsapp hcp
            have hargs_eq : instantiateArgs 0 ρm args = instantiateArgs 0 ρ args := by
              simp only [instantiate, Tm.invoke.injEq] at hinst_eq
              exact hinst_eq.2.2
            have hval_m : ∀ i, i < c.context.length → isVal (ρm i) = true := fun i hi =>
              (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1
            have hargs_info : ∀ a ∈ ExpressionEffects.actualsOf (instantiate 0 ρ (.invoke fn recv args)),
                isVal a = true ∧ FreshObjOrInert ε.heap.length a := by
              intro a ha
              simp only [instantiate, ExpressionEffects.actualsOf, instantiateArgs_eq_map, List.mem_map] at ha
              obtain ⟨e, he_mem, rfl⟩ := ha
              have he_ok := List.all_eq_true.mp hargs_ok e he_mem
              have he_eq : instantiate 0 ρm e = instantiate 0 ρ e := by
                have hmaps : args.map (instantiate 0 ρm) = args.map (instantiate 0 ρ) := by
                  simpa [instantiateArgs_eq_map] using hargs_eq
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he_mem
                have := congrArg (fun xs => xs[idx]?) hmaps
                simp only [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq] at this
                exact this
              have hval_e : isVal (instantiate 0 ρ e) = true := by
                rw [← he_eq]
                cases e with
                | var j =>
                  simp only [isFreshObjArg, Bool.and_eq_true, decide_eq_true_eq] at he_ok
                  simpa [instantiate] using hval_m j he_ok.1
                | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ => rfl
                | _ => simp [isFreshObjArg, isInertLit] at he_ok
              have hfo_e : FreshObjOrInert ε.heap.length (instantiate 0 ρ e) := by
                cases e with
                | var j =>
                  simp only [isFreshObjArg, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.contains_iff_mem] at he_ok
                  simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
                  rcases he_ok.2 with hf | hi
                  · exact hsat.freshObj j hf
                  · exact .inr (hsat.inert j hi)
                | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ => exact .inr ⟨rfl, rfl⟩
                | _ => simp [isFreshObjArg, isInertLit] at he_ok
              exact ⟨hval_e, hfo_e⟩
            exact freshObjArrAt_of_append hsat.len s.ok (by simpa [σ, CallEffects.callEnv, hexp] using hσ_ok 0) (hρ j₀)
              (fun a ha => (hargs_info a ha).1) (fun a ha => (hargs_info a ha).2) hgrow happ_p (hsat.freshObjArr j₀ hm_fa)
          | _ => rw [hexp] at hargs_ok; simp at hargs_ok
      · simp only [hkoa] at hj; cases hj
    · intro p hp u hu
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · by_cases hfv_res : eff.schema.normal.freshBufferResult = true
        · simp only [hfv_res, ↓reduceIte, List.mem_singleton] at hp; subst hp
          simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
          exact .inl ((CallEffects.Effect.callPost_freshBuffer hfv_res hcp).lower hsat.len).1
        · simp only [hfv_res] at hp; cases hp
      · by_cases hkf : (stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields) = true
        · simp only [hkf, ↓reduceIte] at hp
          obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp
          simp only [push] at hu
          rw [hreadPath_of_kf hkf (hρ j₀)] at hu
          exact (hsat.freshView (j₀, q) hm u hu).of_ext hmU hWext s.ok hokU (readPath_refsOk_local s.ok (hρ j₀) hu)
        · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
          exact shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView p hp u hu
    · intro p hp u hu
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · by_cases hfv_res : eff.schema.normal.freshBufferResult = true
        · simp only [hfv_res, ↓reduceIte, List.mem_singleton] at hp; subst hp
          simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
          intro c' hc'
          exact Nat.le_trans hsat.len ((CallEffects.Effect.callPost_freshBuffer hfv_res hcp).2 c' hc')
        · simp only [hfv_res] at hp; cases hp
      · by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
        · simp only [hsw_ok, ↓reduceIte] at hp
          have hcells : ∀ w, RefsOk s.W w → FreshCells ε.heap.length s.h w → FreshCells ε.heap.length h' w := fun w hrw hfc => by
            rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
            · exact freshCells_of_stepSpinesWithin h1 hsat.len s.ok hσ_ok hrw hpost
                (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hfc
            · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
              exact freshCells_of_stepSpinesWithin (posts := []) rfl hsat.len s.ok hσ_ok hrw
                (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
                (fun _ h => by cases h) hfc
          by_cases hkf : (stepKeepsFields eff.schema.normal.frame || eff.spec.any specStepKeepsFields) = true
          · simp only [hkf, ↓reduceIte] at hp
            obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp
            simp only [push] at hu
            rw [hreadPath_of_kf hkf (hρ j₀)] at hu
            exact hcells u (readPath_refsOk_local s.ok (hρ j₀) hu) (hsat.freshViewCells (j₀, q) hm u hu)
          · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
            obtain ⟨hp_sh, hnil⟩ := List.mem_filter.mp hp
            obtain ⟨⟨j₀, q⟩, hm, rfl⟩ := List.mem_map.mp hp_sh
            simp only [List.isEmpty_iff] at hnil; subst hnil
            simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
            exact hcells (ρ j₀) (hρ j₀) (hsat.freshViewCells (j₀, []) hm (ρ j₀) rfl)
        · simp only [hsw_ok, Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨⟨j₀, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hm, hcond⟩ := List.mem_filter.mp hfm
          simp only [Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at hcond
          obtain ⟨rfl, hown⟩ := hcond
          simp only [HeapKnowledge.readPath, Option.some.injEq, push] at hu; subst hu
          intro c' hc'
          apply hsat.freshViewCells (j₀, []) hm (ρ j₀) rfl c'
          have hsc_eq : spineCells h' (ρ j₀) = spineCells s.h (ρ j₀) := by
            cases hrx : ρ j₀ with
            | objAt fs cd oid =>
              have hru : RefsOk s.W (.objAt fs cd oid) := hrx ▸ hρ j₀
              simp only [spineCells, fieldsOf]
              cases hlk : fs.lookup arraySpineKey with
              | some sp =>
                have hel : HeapKnowledge.elementsOf (ρ j₀) = some sp := by
                  simp [hrx, HeapKnowledge.elementsOf, hlk]
                have hds_none : HeapKnowledge.descriptorSpine (.objAt fs cd oid) = none := by
                  cases cd with
                  | view sv f m =>
                    have hsr := hru _ (by simp [refs] : Ref.view sv f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sv f m) oid))
                    simp [hlk] at hsr
                    exact absurd hsr.1 (by decide)
                  | _ => rfl
                rw [hds_none]
                have hsp_get : h'[sp]? = s.h[sp]? := by
                  have hsr := hru _ (TolerantFrames.Reach.slot_mem_refs (lookup_mem_pair hlk))
                  simp only [RefOk, SlotRole] at hsr
                  cases hr : roleAt s.W sp with
                  | none => rw [hr] at hsr; cases hsr
                  | some role =>
                    obtain ⟨w, hw, _, _⟩ := s.ok.2 sp role hr
                    rw [hownedArr j₀ hown sp w hel hw, hw]
                simp [entriesAt, hsp_get]
              | none =>
                cases hds : HeapKnowledge.descriptorSpine (.objAt fs cd oid) with
                | none => simp [entriesAt]
                | some sp =>
                  have hel : HeapKnowledge.elementsOf (ρ j₀) = some sp := by
                    cases cd with
                    | view sv f m =>
                      simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hds; subst hds
                      simp [hrx, HeapKnowledge.elementsOf, hlk]
                    | _ => simp [HeapKnowledge.descriptorSpine] at hds
                  have hsp_get : h'[sp]? = s.h[sp]? := by
                    cases cd with
                    | view sv f m =>
                      simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hds; subst hds
                      have hsr := hru _ (by simp [refs] : Ref.view sv f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sv f m) oid))
                      obtain ⟨b, o, hrc⟩ := hsr.2
                      obtain ⟨w, hw, _, _⟩ := s.ok.2 sv _ hrc
                      rw [hownedArr j₀ hown sv w hel hw, hw]
                    | _ => simp [HeapKnowledge.descriptorSpine] at hds
                  simp [entriesAt, hsp_get]
            | _ => simp [spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt]
          rwa [hsc_eq] at hc'
    · intro p hp
      by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
      · simp only [hsw_ok, ↓reduceIte] at hp
        rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
        · exact shift_orFresh_of_post_within h1 hsat.len s.ok hσ_ok hρ hpost
            (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.orFresh p hp
        · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
          exact shift_orFresh_of_post_within (posts := []) rfl hsat.len s.ok hσ_ok hρ
            (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
            (fun _ h => by cases h) hsat.orFresh p hp
      · simp only [hsw_ok] at hp; cases hp
    · intro p hp
      by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
      · simp only [hsw_ok, ↓reduceIte] at hp
        have horf : ∀ {u0 : Val} {x : Nat} {q : List String}, RefsOk s.W u0 →
            OrFreshPath ε.heap s.h (ε.env x) q u0 → OrFreshPath ε.heap h' (ε.env x) q u0 := by
          intro u0 x q hru hof
          rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
          · exact orFreshPath_of_stepSpinesWithin h1 hsat.len s.ok hσ_ok hru hpost
              (fun x' hx => CallEffects.Effect.callPost_spineWithin hx hcp) hof
          · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
            exact orFreshPath_of_stepSpinesWithin (posts := []) rfl hsat.len s.ok hσ_ok hru
              (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
              (fun _ h => by cases h) hof
        by_cases hkc : (stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey) = true
        · simp only [hkc, ↓reduceIte] at hp
          obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hfo, loc, u, hlk, hget, hof⟩ := hsat.orFreshCell (j₀, x, q) hm
          have hget' : h'[loc]? = some u := by rw [hcellKey_of_kc hkc (hρ j₀) hlk, hget]
          exact ⟨hfo, loc, u, hlk, hget', horf (hrefs_of_cell (hρ j₀) hlk hget) hof⟩
        · simp only [hkc, Bool.false_eq_true, ↓reduceIte] at hp
          obtain ⟨⟨j₀, x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hm, hown⟩ := List.mem_filter.mp hfm
          obtain ⟨hfo, loc, u, hlk, hget, hof⟩ := hsat.orFreshCell (j₀, x, q) hm
          have hget' : h'[loc]? = some u :=
            howned j₀ (List.contains_iff_mem.mp hown) loc u hlk hget
          exact ⟨hfo, loc, u, hlk, hget', horf (hrefs_of_cell (hρ j₀) hlk hget) hof⟩
      · simp only [hsw_ok] at hp; cases hp
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hj
        obtain ⟨hmo_res, rfl⟩ := hj
        rcases Bool.or_eq_true_iff.mp hmo_res with hfo_res | hng
        · exact (Verification.ModuleOwnership.FreshObjectAt.confinedOrFresh (CallEffects.Effect.callPost_freshObject hfo_res hcp)).weaken_m₀ hsat.len
        · cases hex : node.expression with
          | invoke fn recv args =>
            rw [hex] at hng hsteps
            cases fn with
            | var fi =>
              cases recv with
              | var ri =>
                simp only [List.contains_iff_mem] at hng
                have hgp := hsat.modGetFn (fi, ri) hng
                simp only [instantiate] at hsteps
                exact hgp k s.h h' (instantiateArgs 0 ρ args) v hsat.len hsteps hval
              | _ => simp at hng
            | _ => simp at hng
          | _ => rw [hex] at hng; simp at hng
      · exact shift_modOwned_ok hsat.modOwned j hj
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfv_fo : (eff.schema.normal.freshBufferResult && eff.schema.normal.freshObjectResult) = true
        · simp only [hfv_fo, ↓reduceIte, List.mem_singleton] at hj; subst hj
          simp only [Bool.and_eq_true] at hfv_fo
          obtain ⟨hfv_res, hfo_res⟩ := hfv_fo
          obtain ⟨⟨bv, hbuf, hbv_ge⟩, hfvc0⟩ := CallEffects.Effect.callPost_freshBuffer hfv_res hcp
          have hfo_cf : ConfinedOrFresh ε.heap.length W₀ v :=
            (Verification.ModuleOwnership.FreshObjectAt.confinedOrFresh (CallEffects.Effect.callPost_freshObject hfo_res hcp)).weaken_m₀ hsat.len
          refine ⟨hfo_cf, ?_, fun c' hc' => .inl (Nat.le_trans hsat.len (hfvc0 c' hc'))⟩
          intro sp' hds'
          simp only [push] at hds'
          by_cases hlt' : sp' < ε.heap.length
          · exfalso
            simp only [HeapKnowledge.viewBufferOf, hds'] at hbuf
            cases hgs : h'[sp']? with
            | none => rw [hgs] at hbuf; cases hbuf
            | some w =>
              rw [hgs] at hbuf
              cases w with
              | viewSpine f' b' cs' =>
                simp only [Option.some.injEq] at hbuf; subst hbuf
                have hrolesU : RolesPreserved W₀ U := fun l r hr =>
                  rolesPreserved_of_wext_trunc hmU hWext l r (hroles l r hr)
                obtain ⟨cs₀, hg₀⟩ := viewSpine_buf_of_rolesPreserved hok₀ hokU hrolesU hlt' hgs
                have hblt := HeapOk.view_buf_lt hok₀ hg₀
                have hlen_s := hsat.len
                omega
              | _ => cases hbuf
          · exact .inl (Nat.le_of_not_lt hlt')
        · simp only [hfv_fo] at hj; cases hj
      · by_cases hsw_ok : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) = true
        · simp only [hsw_ok, ↓reduceIte] at hj
          rcases Bool.or_eq_true_iff.mp hsw_ok with h1 | h2
          · exact shift_modOwnedArr_of_post_within h1 hsat.len s.ok hσ_ok hρ hpost
              (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.modOwnedArr j hj
          · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
            exact shift_modOwnedArr_of_post_within (posts := []) rfl hsat.len s.ok hσ_ok hρ
              (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
              (fun _ h => by cases h) hsat.modOwnedArr j hj
        · simp only [hsw_ok, Bool.false_eq_true, ↓reduceIte] at hj
          obtain ⟨⟨j₀, x, q⟩, hfm, rfl⟩ := List.mem_map.mp hj
          obtain ⟨hlink, hcond⟩ := List.mem_filter.mp hfm
          simp only [Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at hcond
          obtain ⟨rfl, hxma⟩ := hcond
          have hjeq := hsat.links (j₀, x, []) hlink
          simp only [HeapKnowledge.readPath, Option.some.injEq] at hjeq
          obtain ⟨hs, hws⟩ := hsW (fun hemp => by rw [hemp] at hxma; cases hxma)
          have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len (steps_len_le hsteps)
          have hwu : WExt (trunc mU (Nat.le_trans hmU hs) W₀) U :=
            WExt_trans (by simpa [trunc_trunc] using WExt_trunc hmU hws) hWext
          simpa [push, hjeq] using ConfinedEntry.holdsAlways_modOwnedArr hce (Nat.le_trans hmU hs) hwu hok₀ hokU hlen' hxma
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · by_cases hfv_res : eff.schema.normal.freshBufferResult = true
        · simp only [hfv_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
          exact ConfinedOrFreshBuffer.of_freshBuffer ((CallEffects.Effect.callPost_freshBuffer hfv_res hcp).lower hsat.len)
        · simp only [hfv_res] at hj; cases hj
      · exact shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView j hj
    · intro j hj
      by_cases hkl : ((stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures || eff.spec.any specStepSpinesWithin) &&
          (stepKeepsCellKey eff.schema.normal.frame || eff.spec.any specStepKeepsCellKey)) = true
      · simp only [hkl, ↓reduceIte] at hj
        simp only [Bool.and_eq_true] at hkl
        obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
        obtain ⟨hcf, loc, hlk, hcell⟩ := hsat.modLazy j₀ hm
        refine ⟨hcf, loc, hlk, fun u hu' => ?_⟩
        have hu : s.h[loc]? = some u := by rw [← hcellKey_of_kc hkl.2 (hρ j₀) hlk]; exact hu'
        have hru : RefsOk s.W u := hrefs_of_cell (hρ j₀) hlk hu
        have hma0 := hcell u hu
        refine ⟨?_, ConfinedOrFreshBuffer.of_ext hsat.len hmU hWext s.ok hokU hru hma0.2⟩
        rcases Bool.or_eq_true_iff.mp hkl.1 with h1 | h2
        · exact confinedOrFreshArr_of_stepSpinesWithin h1 hsat.len s.ok hσ_ok hru hpost
            (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hma0.1
        · obtain ⟨csp, hcsp, hsw2⟩ := option_any_eq_true h2
          exact confinedOrFreshArr_of_stepSpinesWithin (posts := []) rfl hsat.len s.ok hσ_ok hru
            (post_of_specStepSpinesWithin hsw2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp))
            (fun _ h => by cases h) hma0.1
      · simp only [hkl] at hj; cases hj
    · intro j hj
      simp only [List.mem_append] at hj
      rcases hj with hj | hj
      · simp only [List.mem_ite_nil_right, List.mem_singleton] at hj
        obtain ⟨hin, rfl⟩ := hj
        exact hT_inert hin
      · exact shift_inert_ok hsat.inert j hj
    · intro hpp loc hlt
      simp only [Bool.and_eq_true] at hpp
      have hlt_s : loc < s.h.length := Nat.lt_of_lt_of_le hlt hsat.len
      rcases Bool.or_eq_true_iff.mp hpp.2 with h1 | h2
      · simp only [List.all_eq_true, beq_iff_eq] at h1
        have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
        obtain ⟨w, hw, hch⟩ := hpost.2 loc _ hu
        have hweq : w = s.h[loc]'hlt_s := by
          rcases hch with rfl | ⟨e, he, -, hδ⟩
          · rfl
          · have heq := h1 e he; rw [heq] at hδ; exact hδ
        rw [hw, hweq, ← hu, hsat.purePrefix hpp.1 loc hlt]
      · obtain ⟨csp, hcsp, hka⟩ := option_any_eq_true h2
        rw [all_kept_of_specStepKeepsAll hka (CallEffects.Effect.callPost_spec hcsp hcp) hlt_s,
          hsat.purePrefix hpp.1 loc hlt]
    · intro hsep loc hlt hisp
      simp only [Bool.and_eq_true] at hsep
      have hisp_s := hsat.spinesExtendPrefix hsep.1 loc hlt hisp
      rcases Bool.or_eq_true_iff.mp hsep.2 with h1 | h2
      · exact isSpineCell_of_stepSpinesExtend h1 s.ok hσ_ok hpost hisp_s
      · obtain ⟨csp, hcsp, hse2⟩ := option_any_eq_true h2
        exact isSpineCell_of_stepSpinesExtend rfl s.ok hσ_ok
          (post_of_specStepSpinesExtend hse2 s.ok hσ_ok (CallEffects.Effect.callPost_spec hcsp hcp)) hisp_s
  by_cases hrr : eff.schema.normal.returnsReceiver = true
  · simp only [hrr, ↓reduceIte]
    cases hrc : callPosSlot node.expression 0 with
    | none => exact hbase
    | some r =>
      have hvr : v = ρ r := by
        have h1 := CallEffects.Effect.callPost_returnsReceiver hrr hcp
        have h2 := callPosSlot_sound (ρ := ρ) hrc
        simp only [CallEffects.callEnv, ↓reduceIte] at h2
        exact h1.trans h2
      exact postHolds_copyReceiver hvr hbase
  · simp only [hrr, Bool.false_eq_true, ↓reduceIte]; exact hbase

/-- `argMatchesTy` implies semantic typing `meaning G A m W (instantiate 0 ρ a)`. -/
private theorem argMatchesTy_sound {G : NormalGraph ι} {ctx : List (Ty ι)} {ρ : Env}
    {n : Nat} {W : WorldT n} (he : EnvOk G ctx ρ n W) {a : Tm} {A : Ty ι}
    (hm : argMatchesTy G ctx a A = true) :
    meaning G A n W (instantiate 0 ρ a) := by
  cases a with
  | var u =>
    simp only [argMatchesTy] at hm
    cases hcu : ctx[u]? with
    | none => rw [hcu] at hm; cases hm
    | some B =>
      rw [hcu] at hm
      have hBA : B = A := beq_iff_eq.mp hm
      subst hBA
      simpa [instantiate] using he.2 u B hcu
  | undef =>
    simp only [argMatchesTy] at hm
    simpa [instantiate] using PromiseCalls.admitsUndef_sound hm n W
  | _ => simp [argMatchesTy] at hm

private theorem argsT_of_zip {G : NormalGraph ι} {ctx : List (Ty ι)} {ρ : Env}
    {n : Nat} {W : WorldT n} (he : EnvOk G ctx ρ n W) :
    ∀ {args : List Tm} {As : List (Ty ι)},
    args.length = As.length →
    (args.zip As).all (fun (a, A) => argMatchesTy G ctx a A) = true →
    ArgsT (As.map (meaning G)) n W (instantiateArgs 0 ρ args)
  | [], [], _, _ => by simp [instantiateArgs, ArgsT]
  | a :: rest, A :: As', hlen, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [instantiateArgs, List.map_cons, ArgsT]
    exact ⟨argMatchesTy_sound he hall.1, argsT_of_zip he (Nat.succ.inj hlen) hall.2⟩

private theorem argsShort_of_zip {G : NormalGraph ι} {ctx : List (Ty ι)} {ρ : Env}
    {n : Nat} {W : WorldT n} (he : EnvOk G ctx ρ n W)
    {args : List Tm} {As : List (Ty ι)}
    (hlen : args.length = As.length)
    (hall : (args.zip As).all (fun (a, A) => argMatchesTy G ctx a A) = true) :
    ArgsShort (As.map (meaning G)) n W (instantiateArgs 0 ρ args) := by
  have hilen : (instantiateArgs 0 ρ args).length = args.length := by
    rw [instantiateArgs_eq_map, List.length_map]
  refine ⟨by rw [hilen, List.length_map, hlen]; exact Nat.le_refl _, ?_, ?_⟩
  · rw [hilen, hlen, List.take_of_length_le (by simp)]
    exact argsT_of_zip he hlen hall
  · intro A hA
    rw [hilen, hlen, List.drop_of_length_le (by simp)] at hA
    cases hA

private theorem instantiateArgs_values {width : Nat} {ρ : Env}
    (hval_lt : ∀ i, i < width → isVal (ρ i) = true) :
    ∀ {args : List Tm}, args.all (isPureValArg width) = true →
    CallArguments.Values (instantiateArgs 0 ρ args)
  | [], _ => fun _ h => by cases h
  | a :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact isPureValArg_isVal hval_lt hall.1
    · exact instantiateArgs_values hval_lt hall.2 x hx

/-- `captureFieldsSpecOf` over mutated captures that are all `FreshObjectAt m₀`
or inert preserves every location `< m₀` AND satisfies `Post [(.allFields, .any)] ρ h h'`. -/
private theorem captureFieldsSpec_keeps {m₀ n : Nat} {W : WorldT n} {h h' : Heap}
    {arity : Nat} {mutCaps : List Nat} {r : Val} {args caps : List Val} {self : Val} {ρ : Env}
    (hok : HeapOk n W h) (hm₀ : m₀ ≤ h.length)
    (hmut_lt : ∀ ci ∈ mutCaps, ci < caps.length)
    (hcaps_refs : ∀ c ∈ caps, RefsOk W c)
    (hcaps_fresh : ∀ ci ∈ mutCaps, ∀ hci : ci < caps.length,
      FreshObjectAt m₀ caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none))
    (hholds : (captureFieldsSpecOf arity mutCaps).Holds (WorldPreds.ofWorld W)
      (envOf (r :: CallArguments.parameters arity args ++ (caps ++ [self])) .nul) h h') :
    (∀ l, l < m₀ → h'[l]? = h[l]?) ∧ Post [(.allFields, .any)] ρ h h' ∧
    (∀ l u, h[l]? = some u → (∃ r, roleAt W l = some r ∧ (r.kind = .arraySpine ∨ r.kind = .elem)) → h'[l]? = some u) := by
  let env_c := envOf (r :: CallArguments.parameters arity args ++ (caps ++ [self])) .nul
  have hplen : ∀ k (xs : List Tm), (CallArguments.parameters k xs).length = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro xs; cases xs <;> simp [CallArguments.parameters, ih]
  have hcap_get : ∀ ci (hci : ci < caps.length), env_c (1 + arity + ci) = caps[ci] := by
    intro ci hci
    simp only [env_c, envOf, List.getD_eq_getElem?_getD, List.cons_append]
    have hpre : (r :: CallArguments.parameters arity args).length = 1 + arity := by
      simp [hplen]; omega
    rw [show 1 + arity + ci = (r :: CallArguments.parameters arity args).length + ci by omega]
    rw [show r :: (CallArguments.parameters arity args ++ (caps ++ [self])) =
      (r :: CallArguments.parameters arity args) ++ (caps ++ [self]) from rfl]
    rw [List.getElem?_append_right (by omega)]
    have hsub : (r :: CallArguments.parameters arity args).length + ci -
        (r :: CallArguments.parameters arity args).length = ci := by omega
    rw [hsub, List.getElem?_append_left hci, List.getElem?_eq_getElem hci]; rfl
  have hmem_cap : ∀ l, l < h.length →
      (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l ≠ .keep →
      ∃ ci, ci ∈ mutCaps ∧ ∃ hci : ci < caps.length, l ∈ fieldLocs caps[ci] := by
    intro l hlt hne
    unfold CallEffects.EffectSpec.bnd CallEffects.EffectSpec.cov at hne
    cases hcs : ((captureFieldsSpecOf arity mutCaps).entries.filter
        (fun e => e.1.mem (WorldPreds.ofWorld W) env_c h l)).map Prod.snd with
    | nil =>
      rw [hcs] at hne
      exact absurd rfl hne
    | cons c0 cs0 =>
      have hmem0 : c0 ∈ ((captureFieldsSpecOf arity mutCaps).entries.filter
          (fun e => e.1.mem (WorldPreds.ofWorld W) env_c h l)).map Prod.snd := by rw [hcs]; exact .head _
      obtain ⟨⟨R, c1⟩, hfm, _⟩ := List.mem_map.mp hmem0
      obtain ⟨he, hrm⟩ := List.mem_filter.mp hfm
      simp only [captureFieldsSpecOf, List.mem_map] at he
      obtain ⟨ci, hci_m, hpair⟩ := he
      cases hpair
      have hci : ci < caps.length := hmut_lt ci hci_m
      simp only [CallEffects.EffectRegion.mem,
        Region.mem, List.contains_iff_mem, hcap_get ci hci] at hrm
      exact ⟨ci, hci_m, hci, hrm⟩
  have hloc_info : ∀ l, l < h.length →
      (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l ≠ .keep →
      m₀ ≤ l ∧ (Region.allFields.mem ρ h l = true) ∧ (∀ r, roleAt W l = some r → r.kind ≠ .arraySpine ∧ r.kind ≠ .elem) := by
    intro l hlt hne
    obtain ⟨ci, hci_m, hci, hfl⟩ := hmem_cap l hlt hne
    have hcmem : caps[ci] ∈ caps := List.getElem_mem hci
    have hge : m₀ ≤ l := by
      rcases hcaps_fresh ci hci_m hci with hfo | ⟨hno, _⟩
      · cases hcv : caps[ci] with
        | objAt fs cd oid =>
          rw [hcv] at hfl hfo
          simp only [fieldLocs, fieldsOf, List.mem_map, List.mem_filter] at hfl
          obtain ⟨⟨k, l'⟩, ⟨hkm, _⟩, rfl⟩ := hfl
          exact hfo.2 l' (List.mem_map.mpr ⟨(k, l'), hkm, rfl⟩)
        | _ => rw [hcv] at hfl; simp [fieldLocs, fieldsOf] at hfl
      · simp [fieldLocs, hno] at hfl
    have hallf_kind : (Region.allFields.mem ρ h l = true) ∧ (∀ r, roleAt W l = some r → r.kind ≠ .arraySpine ∧ r.kind ≠ .elem) := by
      cases hcv : caps[ci] with
      | objAt fs cd oid =>
        rw [hcv] at hfl
        simp only [fieldLocs, fieldsOf, List.mem_map, List.mem_filter, bne_iff_ne] at hfl
        obtain ⟨⟨k, l'⟩, ⟨hkm, hne_k⟩, rfl⟩ := hfl
        have hsr : SlotRole k (roleAt W l') :=
          (hcaps_refs caps[ci] hcmem) (.slot k l') (by rw [hcv]; exact TolerantFrames.Reach.slot_mem_refs hkm)
        cases hrl : roleAt W l' with
        | none => rw [hrl] at hsr; cases hsr
        | some role =>
          rw [hrl] at hsr
          have hcat_val : role.category = .value ∧ role.kind ≠ .arraySpine ∧ role.kind ≠ .elem := by
            cases role with
            | mk base o =>
              cases base with
              | field _ | cell _ => exact ⟨rfl, by simp [Role.kind, BaseRole.kind], by simp [Role.kind, BaseRole.kind]⟩
              | spine sf =>
                cases sf with
                | array => exact absurd hsr hne_k
                | view _ _ _ => simp [SlotRole] at hsr
              | elem | identity => simp [SlotRole] at hsr
          obtain ⟨v, hv, hcat, -⟩ := hok.2 l' role hrl
          have hna : isArr v = false := by
            have hcc := Cat.category hcat
            rw [hcat_val.1] at hcc
            cases hv0 : v <;> (rw [hv0] at hcc; simp [isArr, contentsCategory] at hcc ⊢)
          have hns : isSpineCell h l' = false := by
            cases hsc : isSpineCell h l' with
            | false => rfl
            | true =>
              obtain ⟨o, hre⟩ := Footprints.HeapOk.isSpineCell_role hok hsc
              rw [hrl] at hre; cases hre
              exact absurd rfl hcat_val.2.2
          refine ⟨by simp [Region.mem, hv, hna, hns], fun r' hr' => ?_⟩
          cases hr'; exact hcat_val.2
      | _ => rw [hcv] at hfl; simp [fieldLocs, fieldsOf] at hfl
    exact ⟨hge, hallf_kind.1, hallf_kind.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l hlt0
    have hlt : l < h.length := Nat.lt_of_lt_of_le hlt0 hm₀
    have hu : h[l]? = some (h[l]'hlt) := List.getElem?_eq_getElem hlt
    obtain ⟨w, hw, hch⟩ := hholds.2 l _ hu
    by_cases hk : (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l = .keep
    · rw [hk] at hch; rw [hw, hch, ← hu]
    · have ⟨hge, _, _⟩ := hloc_info l hlt hk
      omega
  · refine ⟨hholds.1, fun l v hv => ?_⟩
    have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨w, hw, hch⟩ := hholds.2 l v hv
    by_cases hk : (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l = .keep
    · rw [hk] at hch; exact ⟨w, hw, .inl hch⟩
    · have ⟨_, hallf, _⟩ := hloc_info l hlt hk
      exact ⟨w, hw, .inr ⟨(.allFields, .any), .head _, hallf, trivial⟩⟩
  · intro l u hlu ⟨r', hr', hkind⟩
    have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hlu).1
    obtain ⟨w, hw, hch⟩ := hholds.2 l u hlu
    by_cases hk : (captureFieldsSpecOf arity mutCaps).bnd (WorldPreds.ofWorld W) env_c h l = .keep
    · rw [hk] at hch; rw [hw, hch]
    · have ⟨_, _, hnk⟩ := hloc_info l hlt hk
      have ⟨hns, hne⟩ := hnk r' hr'
      rcases hkind with h1 | h2
      · exact absurd h1 hns
      · exact absurd h2 hne

omit [DecidableEq ι] in
private theorem inertClause_meaning_any {G : NormalGraph ι} {c : PositiveNormalization.Clause (List ι)}
    {n₁ n₂ : Nat} {W₁ : WorldT n₁} {W₂ : WorldT n₂} {v : Val}
    (hc : LocalConfinement.inertClause c = true) (hv : clauseSem G c n₁ W₁ v) :
    clauseSem G c n₂ W₂ v := by
  cases c <;> simp only [LocalConfinement.inertClause, reduceCtorEq] at hc
  all_goals
    refine ⟨hv.1, ?_⟩
    cases hb : G.builtins <;> simp [builtinInvariant, PositiveNormalization.Clause.carriesInvariant, hb]

private theorem inertTy_meaning_any {G : NormalGraph ι} {A : Ty ι}
    {n₁ n₂ : Nat} {W₁ : WorldT n₁} {W₂ : WorldT n₂} {v : Val}
    (hi : LocalConfinement.inertTy G A = true) (hv : meaning G A n₁ W₁ v) :
    meaning G A n₂ W₂ v := by
  simp only [LocalConfinement.inertTy, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨hplain, hall⟩ := hi
  obtain ⟨c, hcm, hsem⟩ := (expand_sem G A hplain n₁ W₁ v).mp hv
  exact (expand_sem G A hplain n₂ W₂ v).mpr ⟨c, hcm, inertClause_meaning_any (hall c hcm) hsem⟩

private theorem stepCheck_freshClosure_sound {G : NormalGraph ι}
    {spec : CallEffects.EffectSpec} {needExc : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι}
    {owned : List Nat} {freshCodes : List (CodeEntry ι)} {idx : Nat} {capSlots : List (Option Nat)}
    {n₀ : Nat} {W₀ : WorldT n₀}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {s : TolerantFrames.IndexedHeap}
    {mU : Nat} {hmU : mU ≤ s.n} {U : WorldT mU}
    {h' : Heap} {v : Val} {k : Nat}
    (hfc_sound : FreshCodesSoundAt G freshCodes)
    (hfc_at : FreshClosuresAt G freshCodes tbl W₀ ε.heap.length l ρ)
    (hsW : freshCodes ≠ [] → ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (howned : ∀ x ∈ owned, ∀ loc u, (fieldsOf (ρ x)).lookup cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hWext : WExt (trunc mU hmU s.W) U) (hokU : HeapOk mU U h')
    (hT_inert : LocalConfinement.inertTy G c.type = true → fieldsOf v = [] ∧ HeapKnowledge.descriptorSpine v = none)
    (hm : matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression = some (idx, capSlots)) :
    let pre := tbl.at l
    let sh := pre.shift
    let resInert : List Nat := if LocalConfinement.inertTy G c.type then [0] else []
    PostHolds spec W₀ ε.env ρ v ε.heap h' {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      freshArrNull := sh.freshArrNull
      freshObj := sh.freshObj
      freshObjExact := sh.freshObjExact
      freshObjArr := sh.freshObjArr
      freshView := sh.freshView.filter (·.2.isEmpty)
      freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
      orFresh := sh.orFresh
      orFreshCell := (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
      modOwned := sh.modOwned
      modOwnedArr := sh.modOwnedArr
      modOwnedView := sh.modOwnedView
      modNested := sh.modNested
      modLazy := []
      modClosure := sh.modClosure
      modGetFn := sh.modGetFn
      inert := resInert ++ sh.inert
      freshClosures := sh.freshClosures
      purePrefix := pre.purePrefix
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := sh.linkOrInert
    } := by
  dsimp only
  cases hex : node.expression with
  | invoke fn recv args =>
    cases fn with
    | var fi =>
      rw [hex] at hm hsteps hsafe
      simp only [matchFreshClosureCall] at hm
      split at hm
      · cases hm
      rename_i hne_fi
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hne_fi
      obtain ⟨rfl, hfi_lt⟩ := hne_fi
      obtain ⟨⟨j, idx', cs'⟩, hfc_mem, hfind⟩ := List.exists_of_findSome?_eq_some hm
      split at hfind
      · rename_i hjeq
        have hj : j = fi := beq_iff_eq.mp hjeq; subst j
        cases hce_get : freshCodes[idx']? with
        | none => rw [hce_get] at hfind; cases hfind
        | some ce =>
          rw [hce_get] at hfind
          dsimp only at hfind
          split at hfind
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hfind
            obtain ⟨hidx_eq, hcs_eq⟩ := hfind
            subst idx'; subst cs'
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none,
              List.isEmpty_iff, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsp, harity⟩, hpre⟩, hcs_len⟩, hcs_ty⟩, hargs_eq⟩, hrecv_pv⟩, hargs_pv⟩, hrecv_ty⟩, hargs_ty⟩ := hcond
            have hfc_ne : freshCodes ≠ [] := fun h => by rw [h] at hce_get; cases hce_get
            obtain ⟨hs_le, hW0_ext⟩ := hsW hfc_ne
            obtain ⟨fs_fi, oid, comp, caps, hfi_eq, hcaps_len, hopt_len, hcaps_val_all, hcaps_bind, hcaps_mut_fresh⟩ :=
              hfc_at (fi, idx, capSlots) hfc_mem ce hce_get
            have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi =>
              (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1
            have hrecv_val : isVal (instantiate 0 ρ recv) = true := isPureValArg_isVal hval_lt hrecv_pv
            have hargs_vals : CallArguments.Values (instantiateArgs 0 ρ args) :=
              instantiateArgs_values hval_lt hargs_pv
            have hself_val : isVal (ρ fi) = true := hval_lt fi hfi_lt
            have hself_sc : Scoped 0 (ρ fi) :=
              (meaning_value (he.2 fi (c.context[fi]'hfi_lt) (List.getElem?_eq_getElem hfi_lt))).2
            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps hsafe
            dsimp only at hfi_eq hcaps_len hopt_len hcaps_val_all hcaps_bind hcaps_mut_fresh
            cases hsteps with
            | refl => simp [isVal] at hval
            | next hst1 hrest_steps =>
              rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
              cases sn with
              | zero => omega
              | succ n₁ =>
                obtain ⟨_, hstep_safe⟩ := hsafe
                rcases hstep_safe with (⟨hv0, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, hst1', hok₁, hs₁⟩
                · simp [isVal] at hv0
                · exact absurd hst1 hth.no_step
                · obtain ⟨rfl, rfl⟩ := Step_det hst1 hst1'
                  rw [hfi_eq] at hst1
                  cases hst1 with
                  | callL hs' => exact absurd hs' (value_no_step (by rw [← hfi_eq]; exact hself_val))
                  | callRecv _ hs' => exact absurd hs' (value_no_step hrecv_val)
                  | callArg _ _ hmem_a _ hs' =>
                    exact absurd hs' (value_no_step (hargs_vals _ (List.mem_of_getElem? hmem_a)))
                  | callSpread _ _ hsp_eq _ =>
                    have hno_sp : ∀ {ls : List (Option Nat)} {pre post : List Tm},
                        instantiateArgs 0 ρ args = pre ++ (Tm.arr ls).spread :: post → False := fun h => by
                      have hv_sp := hargs_vals _ (h ▸ List.mem_append_right _ (.head _))
                      simp [isVal] at hv_sp
                    exact (hno_sp hsp_eq).elim
                  | callGraph =>
                  have hsound_ce := hfc_sound ce (List.mem_of_getElem? hce_get)
                  have he₁ : EnvOk G c.context ρ n₁ W₁ :=
                    he.transfer n₁ (Nat.le_succ n₁) W₁ hW₁
                  have hW0_1 : ∃ hle1 : n₁ ≤ n₀, WExt (trunc n₁ hle1 W₀) W₁ := by
                    have hle1 : n₁ ≤ n₀ := Nat.le_trans (Nat.le_succ n₁) hs_le
                    refine ⟨hle1, WExt_trans ?_ hW₁⟩
                    simpa [trunc_trunc] using WExt_trunc (Nat.le_succ n₁) hW0_ext
                  have hcaps_ty₁ : ∀ i (hi : i < caps.length), meaning G (ce.captures.getD i []) n₁ W₁ caps[i] := by
                    intro i hi
                    have hi_cs : i < capSlots.length := by omega
                    have hi_ce : i < ce.captures.length := by omega
                    have hbind_i := hcaps_bind i hi
                    cases hou : capSlots[i]? with
                    | none => rw [hou] at hbind_i; exact False.elim hbind_i
                    | some ou =>
                      rw [hou] at hbind_i
                      cases ou with
                      | none =>
                        obtain ⟨hle1, hW1⟩ := hW0_1
                        exact hbind_i n₁ hle1 W₁ hW1
                      | some u =>
                        have hmem_zip : (some u, ce.captures[i]) ∈ capSlots.zip ce.captures := by
                          have hlt_z : i < (capSlots.zip ce.captures).length := by simp only [List.length_zip]; omega
                          have h1 : (capSlots.zip ce.captures)[i]? = some (some u, ce.captures[i]) := by
                            rw [List.getElem?_eq_getElem hlt_z, List.getElem_zip]
                            have hcu : capSlots[i] = some u := by
                              have := List.getElem?_eq_getElem hi_cs
                              rw [hou] at this; exact Option.some.inj this.symm
                            rw [hcu]
                          exact List.mem_of_getElem? h1
                        have hpair_eq := List.all_eq_true.mp hcs_ty (some u, ce.captures[i]) hmem_zip
                        simp only [beq_iff_eq] at hpair_eq
                        have hme := he₁.2 u ce.captures[i] hpair_eq
                        have hgetD : ce.captures.getD i [] = ce.captures[i] := by
                          simp [List.getD, List.getElem?_eq_getElem hi_ce]
                        rw [hgetD, hbind_i]
                        exact hme
                  have hsp_run := hsound_ce.2.2.2 n₁ W₁ sh (instantiate 0 ρ recv) (instantiateArgs 0 ρ args) caps (ρ fi) comp
                    hadm₁ hok₁ hrecv_val hargs_vals hcaps_val_all hself_val hself_sc
                    (by rw [hfi_eq]; exact hs₁.refs) (argMatchesTy_sound he₁ hrecv_ty) (argsShort_of_zip he₁ hargs_eq hargs_ty)
                    hcaps_len hcaps_ty₁
                  rw [hfi_eq] at hsp_run
                  have hcap_holds := GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExcV.post hsp_run)
                    _ h' v (Nat.lt_of_succ_lt_succ hkn) hrest_steps hval
                  have hcaps_refs : ∀ c' ∈ caps, RefsOk W₁ c' := by
                    intro c' hc'
                    have href_fi : RefsOk W₁ (ρ fi) := RefsOk_mono hW₁ (RefsOk_trunc (Nat.le_succ n₁) (hρ fi))
                    rw [hfi_eq] at href_fi
                    intro r hr
                    exact href_fi r (by
                      simp only [refs, List.mem_append]
                      refine .inr (.inr ?_)
                      have haux : ∀ (xs : List Tm), c' ∈ xs → r ∈ refs c' → r ∈ refsArgs xs := by
                        intro xs; induction xs with
                        | nil => intro hm; cases hm
                        | cons x xs' ih =>
                          intro hm hr'
                          rcases List.mem_cons.mp hm with rfl | hm'
                          · exact List.mem_append_left _ hr'
                          · exact List.mem_append_right _ (ih hm' hr')
                      exact haux caps hc' hr)
                  have hmut_lt : ∀ ci ∈ mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length,
                      ci < caps.length := fun ci hci => hcaps_len ▸ mutatedCapIndices_lt hci
                  obtain ⟨hold_eq, hpost_af, hkeep_nf⟩ := captureFieldsSpec_keeps (ρ := ρ) hok₁ hsat.len hmut_lt hcaps_refs
                    hcaps_mut_fresh hcap_holds
                  have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len hpost_af.1
                  have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
                    refine ⟨hlen', fun m v0 hv0 => ?_⟩
                    have hmlt : m < ε.heap.length := (List.getElem?_eq_some_iff.mp hv0).1
                    obtain ⟨u0, hu0, hch⟩ := hsat.holds.2 m v0 hv0
                    exact ⟨u0, by rw [hold_eq m hmlt, hu0], hch⟩
                  have hse_af : stepSpinesExtend [(.allFields, .any)] = true := rfl
                  have hsw_af : stepSpinesWithin [(.allFields, .any)] [] = true := rfl
                  have hρ₁ : RootsOk W₁ ρ := fun j => RefsOk_mono hW₁ (RefsOk_trunc (Nat.le_succ n₁) (hρ j))
                  refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
                    shift_freshArr_of_post hse_af hsat.len hok₁ hρ₁ hpost_af hsat.freshArr,
                    shift_freshArrNull_of_post hse_af hsat.len hok₁ hρ₁ hpost_af hsat.freshArrNull,
                    shift_freshObj_ok hsat.freshObj,
                    shift_freshObjExact_ok hsat.freshObjExact,
                    (fun j hj => by
                      obtain ⟨j₀, hm_fa, rfl⟩ := List.mem_map.mp hj
                      exact freshObjArrAt_of_keep_nonfield hok₁ (hρ₁ j₀) hkeep_nf (hsat.freshObjArr j₀ hm_fa)),
                    shift_freshView_nil_of_ext hmU hWext sok hokU hρ hsat.freshView,
                    shift_freshViewCells_nil_of_within hsw_af hsat.len hok₁ hρ₁ hρ₁ hpost_af (fun _ h => by cases h) hsat.freshViewCells,
                    shift_orFresh_of_post hse_af hsat.len hok₁ hρ₁ hρ₁ hpost_af hsat.orFresh,
                    ?_, shift_modOwned_ok hsat.modOwned,
                    ?_, shift_modOwnedView_of_ext hsat.len hmU hWext sok hokU hρ hsat.modOwnedView,
                    shift_modNested_ok hsat.modNested, (fun _ h => by cases h),
                    shift_modClosure_ok hsat.modClosure, shift_modGetFn_ok hsat.modGetFn,
                    ?_, ?_, ?_, shift_linkOrInert_ok hsat.linkOrInert⟩
                  · intro p hp
                    obtain ⟨⟨j₀, x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                    obtain ⟨hm_ofc, hown⟩ := List.mem_filter.mp hfm
                    obtain ⟨hfo, loc, u, hlk, hget, hof⟩ := hsat.orFreshCell (j₀, x, q) hm_ofc
                    have hget' : h'[loc]? = some u :=
                      howned j₀ (List.contains_iff_mem.mp hown) loc u hlk hget
                    have hru : RefsOk W₁ u := by
                      cases hrj : ρ j₀ with
                      | objAt fs cd oid =>
                        rw [hrj] at hlk
                        have hsr : SlotRole cellKey (roleAt W₁ loc) := (hρ₁ j₀) (.slot cellKey loc)
                          (by rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                        cases hrl : roleAt W₁ loc with
                        | none => rw [hrl] at hsr; cases hsr
                        | some role =>
                          obtain ⟨w, hw, -, hrw⟩ := hok₁.2 loc role hrl
                          rw [hget] at hw; cases hw; exact hrw
                      | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk
                    exact ⟨hfo, loc, u, hlk, hget', orFreshPath_of_stepSpinesExtend hse_af hsat.len hok₁ hρ₁ hru hpost_af hof⟩
                  · intro j hj
                    obtain ⟨j₀, hm_ma, rfl⟩ := List.mem_map.mp hj
                    have hma0 := hsat.modOwnedArr j₀ hm_ma
                    exact confinedOrFreshArr_of_stepSpinesExtend hse_af hsat.len hok₁ hρ₁ (hρ₁ j₀) hpost_af hma0
                  · intro j hj
                    simp only [List.mem_append] at hj
                    rcases hj with hj | hj
                    · simp only [List.mem_ite_nil_right, List.mem_singleton] at hj
                      obtain ⟨hin, rfl⟩ := hj
                      exact hT_inert hin
                    · exact shift_inert_ok hsat.inert j hj
                  · intro hpp loc hlt
                    rw [hold_eq loc hlt, hsat.purePrefix hpp loc hlt]
                  · intro hsep loc hlt hisp
                    exact isSpineCell_of_stepSpinesExtend hse_af hok₁ hρ₁ hpost_af (hsat.spinesExtendPrefix hsep loc hlt hisp)
          · cases hfind
      · cases hfind
    | _ => rw [hex] at hm; simp [matchFreshClosureCall] at hm
  | _ => rw [hex] at hm; simp [matchFreshClosureCall] at hm

private theorem steps_makeGraph_eq {k : Nat} {h h' : Heap} {ar st : Nat}
    {E : List Tm} {K : List (Continuation × Option Target)} {caps : List Tm}
    {kind : Invoke} {rest : Bool} {comp : ComponentTag}
    {ns : List PropKey} {inits : List Tm} {v : Val}
    (hv : isVal v = true)
    (hsteps : Steps k h (.makeAt (.graph ar E K st caps kind rest comp) ns inits) h' v) :
    ∃ fs oid, v = .objAt fs (.graph ar E K st caps kind rest comp) oid := by
  induction k generalizing h inits with
  | zero => cases hsteps; simp [isVal] at hv
  | succ k' ih =>
    cases hsteps with
    | next hs hrest =>
      cases hs with
      | makeArg _ _ _ => exact ih hrest
      | makeFields _ _ =>
        have heq := (steps_val_eq rfl hrest).2
        exact ⟨_, _, heq⟩

private theorem mapM_capSlots_eq {width : Nat} {ρ : Env} :
    ∀ {caps : List Tm} {cs : List Nat},
    caps.mapM (fun ct => match ct with
      | .var u => if u < width then some u else none
      | _ => none) = some cs →
    instantiateArgs 0 ρ caps = cs.map ρ ∧
    ∀ u ∈ cs, u < width
  | [], cs, h => by simp at h; subst h; exact ⟨rfl, fun _ h => by cases h⟩
  | ct :: rest, cs, h => by
    simp only [List.mapM_cons] at h
    cases ct with
    | var j =>
      by_cases hc : j < width
      · simp only [hc, ↓reduceIte, Bind.bind, Option.bind_some] at h
        cases hrest : rest.mapM (fun ct => match ct with
          | .var u => if u < width then some u else none
          | _ => none) with
        | none => rw [hrest] at h; cases h
        | some cs' =>
          rw [hrest] at h
          simp only [Option.bind_some, Pure.pure, Option.some.injEq] at h
          subst h
          obtain ⟨heq, hall⟩ := mapM_capSlots_eq (ρ := ρ) hrest
          refine ⟨by rw [instantiateArgs_eq_map, List.map_cons, ← instantiateArgs_eq_map, heq]; rfl, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hc
          · exact hall x hx
      · simp only [hc, ↓reduceIte, Bind.bind, Option.bind_none] at h
        cases h
    | _ =>
      simp only [Bind.bind, Option.bind_none] at h
      cases h

omit [DecidableEq ι] in
private theorem freshClosures_shift_ok {G : NormalGraph ι} {fcs : List (CodeEntry ι)} {tbl : Table}
    {n₀ : Nat} {W₀ : WorldT n₀} {m₀ l : Nat} {ρ : Env} {v : Val}
    (hfc : FreshClosuresAt G fcs tbl W₀ m₀ l ρ) :
    ∀ p ∈ (tbl.at l).shift.freshClosures, ∀ ce, fcs[p.2.1]? = some ce →
      ∃ fs oid comp caps,
        push v ρ p.1 = .objAt fs (.graph ce.arity ce.exprs ce.conts ce.start caps .call false comp) oid ∧
        caps.length = ce.captures.length ∧
        p.2.2.length = ce.captures.length ∧
        (∀ c' ∈ caps, isVal c' = true) ∧
        (∀ ci (hci : ci < caps.length),
          match p.2.2[ci]? with
          | some (some u) => caps[ci] = push v ρ u
          | some none => ∀ (m : Nat) (hm : m ≤ n₀) (V : WorldT m), WExt (trunc m hm W₀) V →
              meaning G (ce.captures.getD ci []) m V caps[ci]
          | none => False) ∧
        (∀ ci ∈ mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length,
          ∀ hci : ci < caps.length,
            FreshObjectAt m₀ caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none)) := by
  intro p hp ce hce
  obtain ⟨⟨j₀, idx, cs⟩, hm, rfl⟩ := List.mem_map.mp hp
  obtain ⟨fs, oid, comp, caps, heq, hclen, hopt_len, hvals, hbind, hfr⟩ := hfc (j₀, idx, cs) hm ce hce
  refine ⟨fs, oid, comp, caps, by simpa [push] using heq, hclen, by simpa using hopt_len, hvals, ?_, hfr⟩
  intro ci hci
  have hb := hbind ci hci
  simp only [List.getElem?_map]
  cases hci_cs : cs[ci]? with
  | none => rw [hci_cs] at hb; exact False.elim hb
  | some ou =>
    rw [hci_cs] at hb
    cases ou with
    | none => simpa using hb
    | some u => simpa [push] using hb

omit [DecidableEq ι] in
private theorem freshClosures_edge_ok {G : NormalGraph ι} {fcs : List (CodeEntry ι)} {spec : CallEffects.EffectSpec}
    {tbl : Table} {n₀ : Nat} {W₀ : WorldT n₀} {post : SpecNode} {pushed : Bool} {m : Mapping} {t m₀ : Nat} {ρ : Env} {v : Val}
    (he : edgeOk spec post pushed m (tbl.at t) = true)
    (hpost : ∀ p ∈ post.freshClosures, ∀ ce, fcs[p.2.1]? = some ce →
      ∃ fs oid comp caps,
        push v ρ p.1 = .objAt fs (.graph ce.arity ce.exprs ce.conts ce.start caps .call false comp) oid ∧
        caps.length = ce.captures.length ∧
        p.2.2.length = ce.captures.length ∧
        (∀ c' ∈ caps, isVal c' = true) ∧
        (∀ ci (hci : ci < caps.length),
          match p.2.2[ci]? with
          | some (some u) => caps[ci] = push v ρ u
          | some none => ∀ (m : Nat) (hm : m ≤ n₀) (V : WorldT m), WExt (trunc m hm W₀) V →
              meaning G (ce.captures.getD ci []) m V caps[ci]
          | none => False) ∧
        (∀ ci ∈ mutatedCapIndices ce.arity ce.exprs ce.conts ce.start ce.captures.length,
          ∀ hci : ci < caps.length,
            FreshObjectAt m₀ caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none))) :
    FreshClosuresAt G fcs tbl W₀ m₀ t (mapEnv m (if pushed then push v ρ else ρ)) := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hfcE := he.1.1.1.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  intro p hp ce hce
  have hm := hfcE p hp
  obtain ⟨fs, oid, comp, caps, heq, hclen, hopt_len, hvals, hbind, hfr⟩ := hpost _ hm ce hce
  refine ⟨fs, oid, comp, caps, by simpa [mapEnv, hpush] using heq, hclen, by simpa using hopt_len, hvals, ?_, hfr⟩
  intro ci hci
  have hb := hbind ci hci
  simp only [List.getElem?_map] at hb
  cases hci_cs : p.2.2[ci]? with
  | none => rw [hci_cs] at hb; exact False.elim hb
  | some ou =>
    rw [hci_cs] at hb
    cases ou with
    | none => simpa using hb
    | some u => simpa [mapEnv, hpush] using hb

private theorem stepCheck_freshClosures_ok {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {needExc : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat} {freshCodes : List (CodeEntry ι)} {inTys : List (Ty ι)} {ownedArr : List Nat}
    {post : SpecNode}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hsc : stepCheck G images codes sums spec needExc c node stepK deriv (tbl.at l) pub inWidth ce owned freshCodes inTys ownedArr = some post)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he₀ : freshCodes ≠ [] → EnvOk G inTys ε.env n₀ W₀)
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hfc_at : FreshClosuresAt G freshCodes tbl W₀ ε.heap.length l ρ)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    ∀ p ∈ post.freshClosures, ∀ ce', freshCodes[p.2.1]? = some ce' →
      ∃ fs oid comp caps,
        push v ρ p.1 = .objAt fs (.graph ce'.arity ce'.exprs ce'.conts ce'.start caps .call false comp) oid ∧
        caps.length = ce'.captures.length ∧
        p.2.2.length = ce'.captures.length ∧
        (∀ c' ∈ caps, isVal c' = true) ∧
        (∀ ci (hci : ci < caps.length),
          match p.2.2[ci]? with
          | some (some u) => caps[ci] = push v ρ u
          | some none => ∀ (m : Nat) (hm : m ≤ n₀) (V : WorldT m), WExt (trunc m hm W₀) V →
              meaning G (ce'.captures.getD ci []) m V caps[ci]
          | none => False) ∧
        (∀ ci ∈ mutatedCapIndices ce'.arity ce'.exprs ce'.conts ce'.start ce'.captures.length,
          ∀ hci : ci < caps.length,
            FreshObjectAt ε.heap.length caps[ci] ∨ (fieldsOf caps[ci] = [] ∧ HeapKnowledge.descriptorSpine caps[ci] = none)) := by
  have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi =>
    (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1
  have hfc_sh := freshClosures_shift_ok (v := v) hfc_at
  unfold stepCheck at hsc
  dsimp only at hsc
  by_cases h1 : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = true
  · rw [ite_eq_left h1] at hsc; cases hsc
    simp only [Bool.and_eq_true] at h1
    intro p hp ce' hce'
    rcases List.mem_append.mp hp with hp | hp
    · cases hex : node.expression with
      | var j =>
        rw [hex] at hp hsteps h1
        obtain ⟨⟨j', idx, cs⟩, hfm, rfl⟩ := List.mem_map.mp hp
        obtain ⟨hm_fc, hjeq⟩ := List.mem_filter.mp hfm
        have hj : j' = j := beq_iff_eq.mp hjeq; subst j'
        have hjlt : j < c.context.length := by simpa [ProgramCertificates.checkScope] using h1.2
        simp only [instantiate] at hsteps
        have hveq : v = ρ j := (steps_val_eq (hval_lt j hjlt) hsteps).2
        obtain ⟨fs, oid, comp, caps, heq', hclen', hopt_len', hvals', hbind', hfr'⟩ := hfc_at (j, idx, cs) hm_fc ce' hce'
        refine ⟨fs, oid, comp, caps, by simpa [push, hveq] using heq', hclen', by simpa using hopt_len', hvals', ?_, hfr'⟩
        intro ci hci
        have hb := hbind' ci hci
        simp only [List.getElem?_map]
        cases hci_cs : cs[ci]? with
        | none => rw [hci_cs] at hb; exact False.elim hb
        | some ou =>
          rw [hci_cs] at hb
          cases ou with
          | none => simpa using hb
          | some u => simpa [push] using hb
      | makeAt cd ks es =>
        rw [hex] at hp hsteps
        cases cd with
        | graph ar E K st caps kind rest comp =>
          cases kind with
          | call =>
            cases rest with
            | false =>
              cases hmc : matchFreshCode G inTys c.context (tbl.at l) freshCodes (.makeAt (.graph ar E K st caps .call false comp) ks es) with
              | none => rw [hmc] at hp; cases hp
              | some pair =>
                obtain ⟨idx, cs0⟩ := pair
                rw [hmc] at hp; simp only [List.mem_singleton] at hp; subst hp
                dsimp only [matchFreshCode] at hmc
                split at hmc
                · cases hmc
                · rename_i cs' hmapM
                  obtain ⟨⟨ce0, idx'⟩, hmem_zip, hfind⟩ := List.exists_of_findSome?_eq_some hmc
                  dsimp only at hfind
                  split at hfind
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hfind
                    obtain ⟨hidx_eq, hcs_eq⟩ := hfind
                    subst idx'; subst cs0
                    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq, List.all_eq_true] at hcond
                    obtain ⟨⟨⟨⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcs_len⟩, hmut_ok⟩ := hcond
                    have hce_get : freshCodes[idx]? = some ce0 := by
                      have haux : ∀ (xs : List (CodeEntry ι)) (k : Nat),
                          (ce0, idx) ∈ xs.zipIdx k → k ≤ idx ∧ xs[idx - k]? = some ce0 := by
                        intro xs; induction xs with
                        | nil => intro k hm; cases hm
                        | cons x xs' ih =>
                          intro k hm
                          rcases List.mem_cons.mp hm with heq | hm'
                          · injection heq with hx hk; subst hx; subst hk
                            simp
                          · obtain ⟨hle, hget⟩ := ih (k + 1) hm'
                            refine ⟨by omega, ?_⟩
                            cases hd : idx - k with
                            | zero => omega
                            | succ d =>
                              have hd' : idx - (k + 1) = d := by omega
                              simpa [hd'] using hget
                      simpa using (haux freshCodes 0 hmem_zip).2
                    rw [hce_get] at hce'; cases hce'
                    have hfc_ne : freshCodes ≠ [] := fun h => by rw [h] at hce_get; cases hce_get
                    have he0 := he₀ hfc_ne
                    obtain ⟨hinst_eq, hcs_all⟩ := mapM_capSlots_eq (ρ := ρ) hmapM
                    simp only [instantiate] at hsteps
                    rw [hinst_eq] at hsteps
                    obtain ⟨fs, oid, hv_eq⟩ := steps_makeGraph_eq hval hsteps
                    refine ⟨fs, oid, comp, cs'.map ρ, ?_, by simpa using hcs_len,
                      by simp [List.length_zip, hcs_len], ?_, ?_, ?_⟩
                    · exact hv_eq
                    · intro c' hc'
                      obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hc'
                      exact hval_lt u₀ (hcs_all u₀ hu₀)
                    · intro ci hci
                      have hci_cs : ci < cs'.length := by simpa using hci
                      have hci_ce : ci < ce'.captures.length := by omega
                      have hgetD : ce'.captures.getD ci [] = ce'.captures[ci] := by
                        simp [List.getD, List.getElem?_eq_getElem hci_ce]
                      have hzip : (cs'.zip ce'.captures)[ci]? = some (cs'[ci], ce'.captures[ci]) := by
                        rw [List.getElem?_eq_getElem (by simp only [List.length_zip]; omega), List.getElem_zip]
                      simp only [List.getElem?_map, hzip, Option.map_some]
                      by_cases hdrop :
                          (((tbl.at l).links.any fun x => x.1 == cs'[ci] && x.2.2.isEmpty && inTys[x.2.1]? == some ce'.captures[ci]) ||
                           (LocalConfinement.inertTy G ce'.captures[ci] && c.context[cs'[ci]]? == some ce'.captures[ci])) = true
                      · simp only [hdrop, ↓reduceIte, Option.map_none]
                        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
                          List.isEmpty_iff] at hdrop
                        intro m hm V hV
                        rw [hgetD]
                        rcases hdrop with ⟨⟨j', x, q⟩, hlm, ⟨rfl, rfl⟩, hin_eq⟩ | ⟨hinert, hctx_eq⟩
                        · have hlink := hsat.links (cs'[ci], x, []) hlm
                          simp only [HeapKnowledge.readPath, Option.some.injEq] at hlink
                          have hme0 : meaning G ce'.captures[ci] n₀ W₀ (ε.env x) := he0.2 x ce'.captures[ci] hin_eq
                          have htr := (meaning_adm G ce'.captures[ci]).mono m _ V hV _
                            ((meaning_adm G ce'.captures[ci]).down_le n₀ m hm W₀ _ hme0)
                          simpa [hlink] using htr
                        · have hme_s : meaning G ce'.captures[ci] s.n s.W (ρ cs'[ci]) := he.2 cs'[ci] ce'.captures[ci] hctx_eq
                          simpa using inertTy_meaning_any hinert hme_s
                      · simp only [ite_eq_right hdrop, Option.map_some, List.getElem_map, push]
                    · intro ci hci hci_lt
                      have hci_cs : ci < cs'.length := by simpa using hci_lt
                      have hu₀ : cs'[ci]? = some cs'[ci] := List.getElem?_eq_getElem hci_cs
                      have hm_ci := hmut_ok ci hci
                      rw [hu₀] at hm_ci
                      simp only [Bool.or_eq_true, List.contains_iff_mem] at hm_ci
                      rcases hm_ci with hfo | hin
                      · simpa [FreshObjOrInert] using hsat.freshObj cs'[ci] hfo
                      · exact .inr (by simpa using hsat.inert cs'[ci] hin)
                  · cases hfind
            | true => simp [matchFreshCode] at hp
          | _ => simp [matchFreshCode] at hp
        | _ => simp [matchFreshCode] at hp
      | _ => rw [hex] at hp; simp [matchFreshCode] at hp
    · exact hfc_sh p hp ce' hce'
  · rw [ite_eq_right h1] at hsc
    by_cases h1b : isPureThrow c.context.length node.expression = true
    · rw [ite_eq_left h1b] at hsc; cases hsc; exact hfc_sh
    · rw [ite_eq_right h1b] at hsc
      by_cases h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true
      · rw [ite_eq_left h2] at hsc; cases hsc; exact hfc_sh
      · rw [ite_eq_right h2] at hsc
        cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
        | some _ => rw [h3] at hsc; dsimp only at hsc; split at hsc <;> (try cases hsc); exact hfc_sh
        | none =>
          rw [h3] at hsc; dsimp only at hsc
          cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
          | some _ => rw [h4] at hsc; dsimp only at hsc; split at hsc <;> (try cases hsc); exact hfc_sh
          | none =>
            rw [h4] at hsc; dsimp only at hsc
            cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
            | some _ => rw [h5] at hsc; dsimp only at hsc; split at hsc <;> (try cases hsc); exact hfc_sh
            | none =>
              rw [h5] at hsc; dsimp only at hsc
              by_cases h5b : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = true
              · rw [ite_eq_left h5b] at hsc; cases hsc; exact hfc_sh
              · rw [ite_eq_right h5b] at hsc
                cases h5c : matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression with
                | some _ =>
                  simp only [h5c, Option.isSome_some, ↓reduceIte] at hsc
                  cases hsc; exact hfc_sh
                | none =>
                  simp only [h5c, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsc
                  cases hd : deriv with
                  | none => rw [hd] at hsc; cases hsc
                  | some d =>
                    rw [hd] at hsc; dsimp only at hsc
                    split at hsc
                    · rename_i hdc_ops
                      cases heff : ExpressionEffects.selectedEffect d with
                      | none => rw [heff] at hsc; cases hsc
                      | some eff =>
                        rw [heff] at hsc; dsimp only at hsc
                        split at hsc
                        · cases hsc
                          by_cases hrr : eff.schema.normal.returnsReceiver = true
                          · simp only [hrr, ↓reduceIte]
                            cases hrc : callPosSlot node.expression 0 with
                            | none => exact hfc_sh
                            | some r =>
                              simp only [Bool.and_eq_true] at hdc_ops
                              have hsp_call := call_deriv_safePost hdc_ops.1 hdc_ops.2 heff hcodes hsums he hkS href
                              have hcp := GraphCode.returnsPost_of_safePost hsp_call k h' v hkn hsteps hval
                              have hvr : v = ρ r := by
                                have h1' := CallEffects.Effect.callPost_returnsReceiver hrr hcp
                                have h2' := callPosSlot_sound (ρ := ρ) hrc
                                simp only [CallEffects.callEnv, ↓reduceIte] at h2'
                                exact h1'.trans h2'
                              intro p hp ce' hce'
                              rcases List.mem_append.mp hp with hp | hp
                              · obtain ⟨⟨j', idx, cs⟩, hfm, rfl⟩ := List.mem_map.mp hp
                                obtain ⟨hm_sh, hjeq⟩ := List.mem_filter.mp hfm
                                have hj : j' = r + 1 := beq_iff_eq.mp hjeq; subst j'
                                simpa [push, hvr] using hfc_sh (r + 1, idx, cs) hm_sh ce' hce'
                              · exact hfc_sh p hp ce' hce'
                          · simp only [hrr, Bool.false_eq_true, ↓reduceIte]; exact hfc_sh
                        · cases hsc
                    · cases hsc

private theorem steps_throw_not_val :
    ∀ {k : Nat} {h h' : Heap} {a v : Tm},
    Steps k h (.throw a) h' v → isVal v = true → False
  | 0, _, _, _, _, .refl, hv => by simp [isVal] at hv
  | _ + 1, _, _, _, _, .next hs hrest, hv => by
    cases hs with
    | throwC _ => exact steps_throw_not_val hrest hv

/-- **Single-node soundness on normal return / normal exit (full, generalized for masked typing)**:
supports `ConfinedEntry.HoldsAlways`, local `owned` cells, verified `freshCodes` closures,
`throwOnly` dead-to-return tracking (`SpecAtFull`), and masked typing `ρm` / `T`. -/
theorem checkNode_sound_normal_full_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)} {ownedArr : List Nat}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth ce owned freshCodes useThrowOnly inTys ownedArr freshObj = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hfc_sound : FreshCodesSoundAt G freshCodes)
    (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (hce : ce.HoldsAlways ε.heap W₀ ε.env)
    (hsW : (ce.modOwnedArr ≠ [] ∨ freshCodes ≠ []) → ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (he₀ : freshCodes ≠ [] → EnvOk G inTys ε.env n₀ W₀)
    (howned : ∀ x ∈ owned, ∀ loc u, (fieldsOf (ρ x)).lookup cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hownedArr : ∀ x ∈ ownedArr, ∀ loc u, HeapKnowledge.elementsOf (ρ x) = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hnonPure : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression ∧
      (∀ i, ExpressionEffects.denseWriteSlot G c.context stepK node.expression = some i → ρm i = ρ i) ∧
      (∀ i f, ExpressionEffects.fieldWriteStep G c.context node.expression = some (i, f) → ρm i = ρ i) ∧
      (∀ i δ, ExpressionEffects.elemWriteStep G c.context node.expression = some (i, δ) → ρm i = ρ i))
    (hreadField : ∀ f j, node.expression = .readAt (.str f) (.var j) → ρm j = ρ j)
    (hρm_full : freshCodes ≠ [] → ρm = ρ)
    (hsatFull : SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hT_inert : ∀ {mU} {U : WorldT mU} {w}, T mU U w → LocalConfinement.inertTy G c.type = true →
      fieldsOf w = [] ∧ HeapKnowledge.descriptorSpine w = none)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    ((useThrowOnly = true ∧ onThrow = false ∧ (tbl.at l).throwOnly = true) ∨
      spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    (node.continuation = .ret → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
      (freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
      (freshObj = true → FreshObjectAt ε.heap.length v)) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap t.label
        (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  unfold checkNode at hchk
  by_cases hdead : (useThrowOnly && !onThrow && (tbl.at l).throwOnly) = true
  · rw [ite_eq_left hdead] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead hchk
    cases hex : node.expression with
    | throw a =>
      rw [hex] at hsteps
      simp only [instantiate] at hsteps
      exact False.elim (steps_throw_not_val hsteps hval)
    | _ =>
      rw [hex] at hchk
      simp only [Bool.and_eq_true, List.all_eq_true] at hchk
      refine ⟨.inl ⟨hdead.1.1, hdead.1.2, hdead.2⟩,
        fun hret => by exfalso; rw [hret] at hchk; simp at hchk,
        fun t pushed hmem => .inl ⟨hdead.1.1, hdead.1.2, hchk.1.2 (t, pushed) hmem⟩⟩
  rw [ite_eq_right hdead] at hchk
  rcases hsatFull with ⟨huse, hot_f, hto_t⟩ | ⟨hsat, hfc_at⟩
  · exfalso; simp [huse, hot_f, hto_t] at hdead
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  let handDead := useThrowOnly && !onThrow && match node.handler with
    | some t => (tbl.at t.label).throwOnly
    | none => false
  let needExc := onThrow || (node.handler.isSome && !handDead)
  cases hsc : stepCheck G images codes sums spec needExc c node stepK deriv (tbl.at l) pub inWidth ce owned freshCodes inTys ownedArr with
  | none => rw [hsc] at hchk; cases hchk
  | some post =>
    rw [hsc] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hretOk, hnormOk⟩, _⟩ := hchk
    have hlen_step : s.h.length ≤ h'.length := steps_len_le hsteps
    have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len hlen_step
    obtain ⟨mU, hmU, U, hWext, hadmU, hokU, hvref, hT⟩ := safe_steps_val hkn s.adm s.ok hsteps hsafe hval
    have hpost_core : PostHolds spec W₀ ε.env ρ v ε.heap h' post := by
      unfold stepCheck at hsc
      dsimp only at hsc
      -- Branch 1: Pure / allocating
      by_cases h1 : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = true
      · rw [ite_eq_left h1] at hsc; cases hsc
        simp only [Bool.and_eq_true] at h1
        have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
          LocalConfinement.inspect_instantiate_vals (d := 0) h1.1 (by simpa using h1.2) hval_lt
        have hpref : s.h.IsPrefix h' := inspect_steps_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
        have hpost_nil : Post [] ρ s.h h' := post_nil_of_prefix hpref
        have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' :=
          EffectSpec.compose_step hsat.holds hpost_nil (fun _ hm => by cases hm)
        have hse_nil : stepSpinesExtend [] = true := rfl
        have hsw_nil : stepSpinesWithin [] [] = true := rfl
        have hkc_nil : stepKeepsCellKey [] = true := rfl
        have hkf_nil : stepKeepsFields [] = true := rfl
        have hsh_l := shift_links_ok (v := v) hsat.links
        have hsh_fs := shift_freshSpines_ok (v := v) hsat.freshSpines
        have hsh_fa := shift_freshArr_of_post (v := v) hse_nil hsat.len s.ok hρ hpost_nil hsat.freshArr
        have hsh_fan := shift_freshArrNull_of_post (v := v) hse_nil hsat.len s.ok hρ hpost_nil hsat.freshArrNull
        have hsh_fo := shift_freshObj_ok (v := v) hsat.freshObj
        have hsh_foe := shift_freshObjExact_ok (v := v) hsat.freshObjExact
        have hkeep_pure : ∀ loc < s.h.length, h'[loc]? = s.h[loc]? := by
          intro loc hlt_s
          have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
          obtain ⟨w, hw, hch⟩ := hpost_nil.2 loc _ hu
          rcases hch with rfl | ⟨_, hm, -⟩
          · rw [hw, ← hu]
          · cases hm
        have hsh_foa : ∀ j ∈ (tbl.at l).shift.freshObjArr, FreshObjArrAt ε.heap.length h' (push v ρ j) := by
          intro j hj
          obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
          exact freshObjArrAt_of_keep_all s.ok (hρ j₀) hkeep_pure (hsat.freshObjArr j₀ hm)
        have hsh_fv := shift_freshView_of_keepsFields (v := v) hkf_nil hmU hWext s.ok hokU hρ hρ hpost_nil hsat.freshView
        have hsh_fvc := shift_freshViewCells_of_within_keepsFields (v := v) hsw_nil hkf_nil hsat.len s.ok hρ hρ hpost_nil (fun _ h => by cases h) hsat.freshViewCells
        have hsh_of := shift_orFresh_of_post (v := v) hse_nil hsat.len s.ok hρ hρ hpost_nil hsat.orFresh
        have hsh_ofc := shift_orFreshCell_of_post (v := v) hse_nil hkc_nil hsat.len s.ok hρ hρ hpost_nil hsat.orFreshCell
        have hsh_mo := shift_modOwned_ok (v := v) hsat.modOwned
        have hsh_ma := shift_modOwnedArr_of_post (v := v) hse_nil hsat.len s.ok hρ hρ hpost_nil hsat.modOwnedArr
        have hsh_mv := shift_modOwnedView_of_ext (v := v) hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView
        have hsh_mn := shift_modNested_ok (v := v) hsat.modNested
        have hsh_ml := shift_modLazy_of_post (v := v) hse_nil hkc_nil hsat.len hmU hWext s.ok hokU hρ hρ hpost_nil hsat.modLazy
        have hsh_mc := shift_modClosure_ok (v := v) hsat.modClosure
        have hsh_mg := shift_modGetFn_ok (v := v) hsat.modGetFn
        have hsh_in := shift_inert_ok (v := v) hsat.inert
        have hsh_li := shift_linkOrInert_ok (v := v) hsat.linkOrInert
        have hvar_eq : ∀ j, node.expression = .var j → v = ρ j := by
          intro j heq
          have hjlt : j < c.context.length := by
            have := h1.2; rw [heq] at this; simpa [ProgramCertificates.checkScope] using this
          rw [heq] at hsteps; simp only [instantiate] at hsteps
          exact (steps_val_eq (hval_lt j hjlt) hsteps).2
        refine ⟨hholds', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var j =>
              rw [hex] at hp
              obtain ⟨⟨j', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              simpa [push, hvar_eq j' hex] using hsat.links (j', x, q) hmem
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases k0 with
              | str f =>
                cases a0 with
                | var j =>
                  cases hA : c.context[j]? with
                  | none => simp [hA] at hp
                  | some A =>
                    simp only [hA] at hp
                    cases hfo : (G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)) with
                    | false => simp [hfo] at hp
                    | true =>
                      simp only [hfo, ↓reduceIte] at hp
                      simp only [Bool.and_eq_true] at hfo
                      obtain ⟨⟨j', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                      obtain ⟨hmem, hcond⟩ := List.mem_filter.mp hfm
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      obtain ⟨rfl, hkb⟩ := hcond
                      simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                      have hrm_eq := hreadField f j' hex
                      rw [← hrm_eq] at hsteps
                      obtain ⟨hh_eq, fs, cd, oid, loc, hobj, hlk, hget⟩ :=
                        steps_readField_of_fieldOperand he (Confinement.heapVals_of_indexed s) hA hfo.1 hfo.2 hval hsteps
                      rw [hrm_eq] at hobj
                      have hrp0 := hsat.links (j', x, q) hmem
                      have hrv0 : RefsOk W₀ (ρ j') := readPath_refsOk_local hok₀ (hρ₀ x) hrp0
                      have hsr : SlotRole (.str f) (roleAt W₀ loc) := by
                        rw [hobj] at hrv0
                        exact hrv0 (.slot (.str f) loc) (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                      have hlt₀ : loc < ε.heap.length := by
                        cases hrl : roleAt W₀ loc with
                        | none => rw [hrl] at hsr; cases hsr
                        | some _ =>
                          have := roleAt_lt hrl
                          have hlenW : ε.heap.length = (entries W₀).length := by simpa using hok₀.1.1
                          omega
                      have hrm : (Region.path x q (.str f)).mem ε.env ε.heap loc = true := by
                        simp [Region.mem, hrp0, hobj, fieldsOf, hlk]
                      have heq0 : s.h[loc]? = ε.heap[loc]? := by
                        rcases Bool.or_eq_true_iff.mp hkb with hpp | hkb'
                        · exact hsat.purePrefix hpp loc hlt₀
                        · exact specKeepsBaseRegion_sound hok₀ hρ₀ hpub hwf hsat.holds hkb' hlt₀ hrm
                      have hget0 : ε.heap[loc]? = some v := by rw [← heq0, hget]
                      simp [Footprints.readPath_append, hrp0, hobj, HeapKnowledge.readPath, hlk, hget0, push]
                | _ => cases hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_l p hp
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshSpines.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.freshSpines i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | arrLit args =>
              rw [hex] at hj hsteps
              simp only [List.mem_singleton] at hj; subst hj
              simp only [instantiate] at hsteps
              obtain ⟨ls, rfl, hls⟩ := Confinement.steps_arrLit_fresh hsteps hval
              exact ⟨ls, rfl, fun c' hc' => Nat.le_trans hsat.len (hls c' hc').1⟩
            | _ => rw [hex] at hj; cases hj
          · exact hsh_fs j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshArr.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hfr := freshRegionAt_of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil
                  (hsat.freshArr i (List.contains_iff_mem.mp hc))
                simpa [push, hvar_eq i hex] using hfr
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines (.makeAt pr ks es) = true
              · simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                cases pr with
                | absent =>
                  cases ks with
                  | cons k1 ks1 =>
                    cases ks1 with
                    | cons k2 ks2 =>
                      cases ks2 with
                      | nil =>
                        cases es with
                        | cons e1 es1 =>
                          cases es1 with
                          | cons e2 es2 =>
                            cases es2 with
                            | nil =>
                              cases e1 with
                              | var si =>
                                cases e2 with
                                | var pi =>
                                  simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq,
                                    decide_eq_true_eq, List.contains_iff_mem] at hfa
                                  obtain ⟨⟨⟨rfl, rfl⟩, hsmem⟩, hpi⟩ := hfa
                                  obtain ⟨ls, hls_eq, hls_ge⟩ := hsat.freshSpines si hsmem
                                  have hst' : Steps k s.h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, ρ pi]) h' v := by
                                    simpa [instantiate, hls_eq] using hsteps
                                  exact steps_makeArrObj_freshRegion hsat.len hls_ge (hval_lt pi hpi) hval hst'
                                | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                              | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                          | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              · simp only [hfa] at hj; cases hj
            | letE a b =>
              rw [hex] at hj hsteps
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines (.letE a b) = true
              · simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                cases a with
                | arrLit args =>
                  cases b with
                  | makeAt pr ks es =>
                    cases pr with
                    | absent =>
                      cases ks with
                      | cons k1 ks1 =>
                        cases ks1 with
                        | cons k2 ks2 =>
                          cases ks2 with
                          | nil =>
                            cases es with
                            | cons e1 es1 =>
                              cases es1 with
                              | cons e2 es2 =>
                                cases es2 with
                                | nil =>
                                  cases e1 with
                                  | var z =>
                                    cases z with
                                    | zero =>
                                      cases e2 with
                                      | var pi =>
                                        cases pi with
                                        | zero => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                        | succ pi =>
                                          simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true,
                                            beq_iff_eq, decide_eq_true_eq] at hfa
                                          obtain ⟨⟨⟨rfl, rfl⟩, -⟩, hpi⟩ := hfa
                                          have hpi' : pi < c.context.length := by simpa using hpi
                                          have hsc_pi : Scoped 0 (ρ pi) := hscoped pi
                                          have hst' : Steps k s.h
                                              (.letE (.arrLit (instantiateArgs 0 ρ args))
                                                (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, ρ pi])) h' v := by
                                            simpa [instantiate, Nat.add_comm] using hsteps
                                          exact steps_letArrObj_freshRegion hsat.len (hval_lt pi hpi') hsc_pi hval hst'
                                      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                    | succ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                              | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                          | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              · simp only [hfa] at hj; cases hj
            | _ => rw [hex] at hj; simp [LocalConfinement.isFreshArrObjTerm] at hj
          · exact hsh_fa j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshArrNull.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hfn := (hsat.freshArrNull i (List.contains_iff_mem.mp hc)).of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil
                simpa [push, hvar_eq i hex] using hfn
              · simp only [hc] at hj; cases hj
            | _ => rw [hex] at hj; cases hj
          · exact hsh_fan j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshObj.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.freshObj i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              cases pr with
              | absent =>
                simp only [List.mem_singleton] at hj; subst hj
                simp only [instantiate] at hsteps
                exact .inl (steps_makeAt_freshObject hsat.len hsteps hval)
              | _ => simp [LocalConfinement.isFreshArrObjTerm, isFreshObjElemRead] at hj
            | _ =>
              by_cases hfa : (LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression ||
                  isFreshObjElemRead c.context.length (tbl.at l).freshObjArr node.expression) = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                rcases Bool.or_eq_true_iff.mp hfa with hfa1 | hfe
                · exact .inl (steps_freshArrObj_freshObject hscoped hsat.len hfa1 hval hsteps).1
                · exact steps_elemAt_freshObjArr s.ok hρ (Confinement.heapVals_of_indexed s) hval_lt hsat.freshObjArr hfe (hex ▸ h1.1) (hex ▸ h1.2) hsteps hval
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_fo j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshObjExact.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.freshObjExact i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              cases pr with
              | absent =>
                simp only [List.mem_singleton] at hj; subst hj
                simp only [instantiate] at hsteps
                exact steps_makeAt_freshObject hsat.len hsteps hval
              | _ => simp [LocalConfinement.isFreshArrObjTerm] at hj
            | _ =>
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                exact (steps_freshArrObj_freshObject hscoped hsat.len hfa hval hsteps).1
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_foe j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshObjArr.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using
                  freshObjArrAt_of_keep_all s.ok (hρ i) hkeep_pure (hsat.freshObjArr i (List.contains_iff_mem.mp hc))
              · simp only [hc] at hj; cases hj
            | _ =>
              by_cases hfa : isFreshObjArrLitTerm c.context.length (tbl.at l).freshObj (tbl.at l).inert node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                exact steps_freshObjArrLit hsat.len hval_lt hscoped hsat.freshObj hsat.inert hfa hsteps hval
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_foa j hj
        · intro p hp u hu
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              obtain ⟨⟨j', q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              rw [push, hvar_eq j' hex] at hu
              exact hsh_fv (j' + 1, q) (List.mem_map.mpr ⟨(j', q), hmem, rfl⟩) u hu
            | makeAt pr ks es =>
              rw [hex] at hp hsteps
              cases pr with
              | absent =>
                dsimp only at hp
                unfold extractFreshObjPaths at hp
                split at hp
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
                  obtain ⟨⟨hlen_eq, hnd⟩, hvars_b⟩ := hcond
                  have hvars : ∀ e ∈ es, ∃ u', e = .var u' ∧ u' < c.context.length := by
                    intro e he_m
                    have hvb := hvars_b e he_m
                    cases e with
                    | var u' => exact ⟨u', rfl, of_decide_eq_true hvb⟩
                    | _ => cases hvb
                  obtain ⟨⟨k0, e0⟩, hzip, hp2⟩ := List.mem_flatMap.mp hp
                  cases k0 with
                  | str f =>
                    cases e0 with
                    | var u0 =>
                      obtain ⟨⟨u', q⟩, hfm, rfl⟩ := List.mem_map.mp hp2
                      obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                      simp only [beq_iff_eq] at hueq; subst hueq
                      simp only [instantiate] at hsteps
                      have hfr1 := steps_makeObj_field_read hlen_eq hnd hvars hval_lt hval hsteps hzip
                      have hu_eq : HeapKnowledge.readPath h' (ρ u') q = some u := by
                        simp only [push] at hu
                        have : HeapKnowledge.readPath h' v (f :: q) =
                            (HeapKnowledge.readPath h' v [f]).bind (fun w => HeapKnowledge.readPath h' w q) := by
                          simpa using (Footprints.readPath_append h' v [f] q)
                        rw [this, hfr1, Option.bind_some] at hu; exact hu
                      exact hsh_fv (u' + 1, q) (List.mem_map.mpr ⟨(u', q), hmem, rfl⟩) u hu_eq
                    | _ => simp at hp2
                  | _ => simp at hp2
                · cases hp
              | _ => cases hp
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases k0 with
              | str f =>
                cases a0 with
                | var j =>
                  cases hA : c.context[j]? with
                  | none => simp [hA] at hp
                  | some A =>
                    simp only [hA] at hp
                    cases hfo : (G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)) with
                    | false => simp [hfo] at hp
                    | true =>
                      simp only [hfo, ↓reduceIte] at hp
                      simp only [Bool.and_eq_true] at hfo
                      obtain ⟨⟨j', q0⟩, hmem, hfm⟩ := List.mem_filterMap.mp hp
                      cases hj' : (j' == j) with
                      | false => simp [hj'] at hfm
                      | true =>
                        have : j' = j := beq_iff_eq.mp hj'; subst this
                        simp only [hj', ↓reduceIte] at hfm
                        cases q0 with
                        | nil => simp at hfm
                        | cons f' rest =>
                          simp only [] at hfm
                          cases hf' : (f' == f) with
                          | false => simp [hf'] at hfm
                          | true =>
                            have : f' = f := beq_iff_eq.mp hf'; subst this
                            simp only [hf', ↓reduceIte, Option.some.injEq] at hfm; subst hfm
                            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                            have hrm_eq := hreadField f' j' hex
                            rw [← hrm_eq] at hsteps
                            obtain ⟨hh_eq, fs, cd, oid, loc, hobj, hlk, hget⟩ :=
                              steps_readField_of_fieldOperand he (Confinement.heapVals_of_indexed s) hA hfo.1 hfo.2 hval hsteps
                            rw [hrm_eq] at hobj
                            subst hh_eq
                            have hrp_j : HeapKnowledge.readPath s.h (ρ j') (f' :: rest) = some u := by
                              simpa [HeapKnowledge.readPath, hobj, hlk, hget, push] using hu
                            exact hsat.freshView (j', f' :: rest) hmem u hrp_j
                | _ => cases hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_fv p hp u hu
        · intro p hp u hu
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              obtain ⟨⟨j', q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              rw [push, hvar_eq j' hex] at hu
              exact hsh_fvc (j' + 1, q) (List.mem_map.mpr ⟨(j', q), hmem, rfl⟩) u hu
            | makeAt pr ks es =>
              rw [hex] at hp hsteps
              cases pr with
              | absent =>
                dsimp only at hp
                unfold extractFreshObjPaths at hp
                split at hp
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcond
                  obtain ⟨⟨hlen_eq, hnd⟩, hvars_b⟩ := hcond
                  have hvars : ∀ e ∈ es, ∃ u', e = .var u' ∧ u' < c.context.length := by
                    intro e he_m
                    have hvb := hvars_b e he_m
                    cases e with
                    | var u' => exact ⟨u', rfl, of_decide_eq_true hvb⟩
                    | _ => cases hvb
                  obtain ⟨⟨k0, e0⟩, hzip, hp2⟩ := List.mem_flatMap.mp hp
                  cases k0 with
                  | str f =>
                    cases e0 with
                    | var u0 =>
                      obtain ⟨⟨u', q⟩, hfm, rfl⟩ := List.mem_map.mp hp2
                      obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                      simp only [beq_iff_eq] at hueq; subst hueq
                      simp only [instantiate] at hsteps
                      have hfr1 := steps_makeObj_field_read hlen_eq hnd hvars hval_lt hval hsteps hzip
                      have hu_eq : HeapKnowledge.readPath h' (ρ u') q = some u := by
                        simp only [push] at hu
                        have : HeapKnowledge.readPath h' v (f :: q) =
                            (HeapKnowledge.readPath h' v [f]).bind (fun w => HeapKnowledge.readPath h' w q) := by
                          simpa using (Footprints.readPath_append h' v [f] q)
                        rw [this, hfr1, Option.bind_some] at hu; exact hu
                      exact hsh_fvc (u' + 1, q) (List.mem_map.mpr ⟨(u', q), hmem, rfl⟩) u hu_eq
                    | _ => simp at hp2
                  | _ => simp at hp2
                · cases hp
              | _ => cases hp
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases k0 with
              | str f =>
                cases a0 with
                | var j =>
                  cases hA : c.context[j]? with
                  | none => simp [hA] at hp
                  | some A =>
                    simp only [hA] at hp
                    cases hfo : (G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)) with
                    | false => simp [hfo] at hp
                    | true =>
                      simp only [hfo, ↓reduceIte] at hp
                      simp only [Bool.and_eq_true] at hfo
                      obtain ⟨⟨j', q0⟩, hmem, hfm⟩ := List.mem_filterMap.mp hp
                      cases hj' : (j' == j) with
                      | false => simp [hj'] at hfm
                      | true =>
                        have : j' = j := beq_iff_eq.mp hj'; subst this
                        simp only [hj', ↓reduceIte] at hfm
                        cases q0 with
                        | nil => simp at hfm
                        | cons f' rest =>
                          simp only [] at hfm
                          cases hf' : (f' == f) with
                          | false => simp [hf'] at hfm
                          | true =>
                            have : f' = f := beq_iff_eq.mp hf'; subst this
                            simp only [hf', ↓reduceIte, Option.some.injEq] at hfm; subst hfm
                            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                            have hrm_eq := hreadField f' j' hex
                            rw [← hrm_eq] at hsteps
                            obtain ⟨hh_eq, fs, cd, oid, loc, hobj, hlk, hget⟩ :=
                              steps_readField_of_fieldOperand he (Confinement.heapVals_of_indexed s) hA hfo.1 hfo.2 hval hsteps
                            rw [hrm_eq] at hobj
                            subst hh_eq
                            have hrp_j : HeapKnowledge.readPath s.h (ρ j') (f' :: rest) = some u := by
                              simpa [HeapKnowledge.readPath, hobj, hlk, hget, push] using hu
                            exact hsat.freshViewCells (j', f' :: rest) hmem u hrp_j
                | _ => cases hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_fvc p hp u hu
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              simp only [List.mem_append] at hp
              rcases hp with hp | hp
              · obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
                simp only [beq_iff_eq] at hieq; subst hieq
                have hof' := orFreshPath_of_stepSpinesExtend hse_nil hsat.len s.ok hρ (hρ i') hpost_nil
                  (hsat.orFresh (i', x, q) hmem)
                simpa [push, hvar_eq i' hex] using hof'
              · by_cases hsg : specSpinesGrow spec = true
                · simp only [hsg, ↓reduceIte] at hp
                  obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                  obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
                  simp only [beq_iff_eq] at hieq; subst hieq
                  have hrp := hsat.links (i', x, q) hmem
                  have hcf' := cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds'
                    (readPath_refsOk_local hok₀ (hρ₀ x) hrp)
                  rw [push, hvar_eq i' hex]
                  exact .inl ⟨hrp, hcf'⟩
                · simp only [Bool.not_eq_true] at hsg; simp [hsg] at hp
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases a0 with
              | var i =>
                by_cases hc : (k0 == cellKey && decide (i < c.context.length)) = true
                · simp only [hc, ↓reduceIte] at hp
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                  obtain ⟨rfl, hilt⟩ := hc
                  obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                  obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
                  simp only [beq_iff_eq] at hieq; subst hieq
                  obtain ⟨-, loc, u, hlk, hget, hofu⟩ := hsat.orFreshCell (i', x, q) hmem
                  simp only [instantiate] at hsteps
                  obtain ⟨hh_eq, rfl⟩ := steps_readCell (Confinement.heapVals_of_indexed s) (hval_lt i' hilt)
                    hlk hget hval hsteps
                  rw [hh_eq]; exact hofu
                · simp only [Bool.not_eq_true] at hc; simp [hc] at hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_of p hp
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hieq; subst hieq
              have hsh1 := hsh_ofc (i' + 1, x, q) (List.mem_map.mpr ⟨(i', x, q), hmem, rfl⟩)
              simpa [push, hvar_eq i' hex] using hsh1
            | makeAt pr ks es =>
              rw [hex] at hp hsteps
              cases pr with
              | absent =>
                cases ks with
                | cons k0 ks0 =>
                  cases ks0 with
                  | nil =>
                    cases es with
                    | cons e0 es0 =>
                      cases es0 with
                      | nil =>
                        cases e0 with
                        | var u =>
                          by_cases hc : (k0 == cellKey && decide (u < c.context.length)) = true
                          · simp only [hc, ↓reduceIte] at hp
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                            obtain ⟨rfl, hult⟩ := hc
                            simp only [instantiate] at hsteps
                            obtain ⟨hfo, loc, hlk, hget⟩ := steps_makeCell_fresh hsat.len (hval_lt u hult) hval hsteps
                            simp only [List.mem_append] at hp
                            rcases hp with hp | hp
                            · obtain ⟨⟨u', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                              obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                              simp only [beq_iff_eq] at hueq; subst hueq
                              have hofu' := orFreshPath_of_stepSpinesExtend hse_nil hsat.len s.ok hρ (hρ u') hpost_nil
                                (hsat.orFresh (u', x, q) hmem)
                              exact ⟨hfo, loc, ρ u', hlk, hget, hofu'⟩
                            · by_cases hsg : specSpinesGrow spec = true
                              · simp only [hsg, ↓reduceIte] at hp
                                obtain ⟨⟨u', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                                obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                                simp only [beq_iff_eq] at hueq; subst hueq
                                have hrp := hsat.links (u', x, q) hmem
                                have hcf' := cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds'
                                  (readPath_refsOk_local hok₀ (hρ₀ x) hrp)
                                exact ⟨hfo, loc, ρ u', hlk, hget, .inl ⟨hrp, hcf'⟩⟩
                              · simp only [Bool.not_eq_true] at hsg; simp [hsg] at hp
                          · simp only [Bool.not_eq_true] at hc; simp [hc] at hp
                        | _ => simp at hp
                      | cons _ _ => simp at hp
                    | nil => simp at hp
                  | cons _ _ => simp at hp
                | nil => simp at hp
              | _ => simp at hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_ofc p hp
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modOwned.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.modOwned i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              cases pr with
              | absent =>
                simp only [List.mem_singleton] at hj; subst hj
                simp only [instantiate] at hsteps
                exact steps_makeAt_confinedOrFresh hsat.len hsteps hval
              | _ => simp [LocalConfinement.isFreshArrObjTerm] at hj
            | readAt k0 a0 =>
              rw [hex] at hj hsteps
              cases a0 with
              | var i =>
                by_cases hc : (k0 == cellKey && decide (i < c.context.length) && (tbl.at l).modLazy.contains i) = true
                · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                  obtain ⟨⟨rfl, hilt⟩, hmlm⟩ := hc
                  obtain ⟨-, loc, hlk, hcell⟩ := hsat.modLazy i hmlm
                  have hsr : SlotRole cellKey (roleAt s.W loc) := by
                    cases hri : ρ i with
                    | objAt fs cd oid =>
                      rw [hri] at hlk
                      exact (hρ i) (.slot cellKey loc) (by
                        rw [hri]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                    | _ => rw [hri] at hlk; simp [fieldsOf] at hlk
                  cases hrl : roleAt s.W loc with
                  | none => rw [hrl] at hsr; cases hsr
                  | some role =>
                    obtain ⟨u, hget, -, -⟩ := s.ok.2 loc role hrl
                    simp only [instantiate] at hsteps
                    obtain ⟨hh_eq, rfl⟩ := steps_readCell (Confinement.heapVals_of_indexed s)
                      (hval_lt i hilt) hlk hget hval hsteps
                    exact (hcell v hget).1.1
                · simp only [hc] at hj; cases hj
              | _ => cases hj
            | _ =>
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                exact (steps_freshArrObj_confinedOrFreshArr hval_lt hscoped hsat.len hsat.freshSpines hfa hval hsteps).1
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_mo j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modOwnedArr.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hma' := confinedOrFreshArr_of_stepSpinesExtend hse_nil hsat.len s.ok hρ (hρ i) hpost_nil
                  (hsat.modOwnedArr i (List.contains_iff_mem.mp hc))
                simpa [push, hvar_eq i hex] using hma'
              · simp only [hc] at hj; cases hj
            | readAt k0 a0 =>
              rw [hex] at hj hsteps
              cases a0 with
              | var i =>
                by_cases hc : (k0 == cellKey && decide (i < c.context.length) && (tbl.at l).modLazy.contains i) = true
                · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                  obtain ⟨⟨rfl, hilt⟩, hmlm⟩ := hc
                  obtain ⟨-, loc, hlk, hcell⟩ := hsat.modLazy i hmlm
                  have hsr : SlotRole cellKey (roleAt s.W loc) := by
                    cases hri : ρ i with
                    | objAt fs cd oid =>
                      rw [hri] at hlk
                      exact (hρ i) (.slot cellKey loc) (by
                        rw [hri]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                    | _ => rw [hri] at hlk; simp [fieldsOf] at hlk
                  cases hrl : roleAt s.W loc with
                  | none => rw [hrl] at hsr; cases hsr
                  | some role =>
                    obtain ⟨u, hget, -, -⟩ := s.ok.2 loc role hrl
                    simp only [instantiate] at hsteps
                    obtain ⟨hh_eq, rfl⟩ := steps_readCell (Confinement.heapVals_of_indexed s)
                      (hval_lt i hilt) hlk hget hval hsteps
                    rw [hh_eq]; exact (hcell v hget).1
                · simp only [hc] at hj; cases hj
              | _ => cases hj
            | _ =>
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                exact steps_freshArrObj_confinedOrFreshArr hval_lt hscoped hsat.len hsat.freshSpines hfa hval hsteps
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_ma j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modOwnedView.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hmv' := ConfinedOrFreshBuffer.of_ext hsat.len hmU hWext s.ok hokU (hρ i)
                  (hsat.modOwnedView i (List.contains_iff_mem.mp hc))
                simpa [push, hvar_eq i hex] using hmv'
              · simp only [hc] at hj; cases hj
            | readAt k0 a0 =>
              rw [hex] at hj hsteps
              cases a0 with
              | var i =>
                by_cases hc : (k0 == cellKey && decide (i < c.context.length) && (tbl.at l).modLazy.contains i) = true
                · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                  obtain ⟨⟨rfl, hilt⟩, hmlm⟩ := hc
                  obtain ⟨-, loc, hlk, hcell⟩ := hsat.modLazy i hmlm
                  have hsr : SlotRole cellKey (roleAt s.W loc) := by
                    cases hri : ρ i with
                    | objAt fs cd oid =>
                      rw [hri] at hlk
                      exact (hρ i) (.slot cellKey loc) (by
                        rw [hri]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
                    | _ => rw [hri] at hlk; simp [fieldsOf] at hlk
                  cases hrl : roleAt s.W loc with
                  | none => rw [hrl] at hsr; cases hsr
                  | some role =>
                    obtain ⟨u, hget, -, -⟩ := s.ok.2 loc role hrl
                    simp only [instantiate] at hsteps
                    obtain ⟨hh_eq, rfl⟩ := steps_readCell (Confinement.heapVals_of_indexed s)
                      (hval_lt i hilt) hlk hget hval hsteps
                    rw [hh_eq]; exact (hcell v hget).2
                · simp only [hc] at hj; cases hj
              | _ => cases hj
            | _ =>
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines node.expression = true
              · rw [hex] at hj hsteps hfa
                simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hnd := (steps_freshArrObj_freshObject hscoped hsat.len hfa hval hsteps).2
                simp only [push]
                intro b hbuf; simp [HeapKnowledge.viewBufferOf, hnd] at hbuf
              · rw [hex] at hj hfa
                simp only [hfa] at hj; cases hj
          · exact hsh_mv j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modNested.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.modNested i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | _ => rw [hex] at hj; cases hj
          · exact hsh_mn j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modLazy.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hml1 := hsh_ml (i + 1) (List.mem_map.mpr ⟨i, List.contains_iff_mem.mp hc, rfl⟩)
                simpa [push, hvar_eq i hex] using hml1
              · simp only [hc] at hj; cases hj
            | _ => rw [hex] at hj; cases hj
          · exact hsh_ml j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).modClosure.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.modClosure i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | _ => rw [hex] at hj; cases hj
          · exact hsh_mc j hj
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              obtain ⟨⟨i', r⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hieq; subst hieq
              simpa [push, hvar_eq i' hex] using hsat.modGetFn (i', r) hmem
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases a0 with
              | var r =>
                by_cases hc : (k0 == .str "get" && decide (r < c.context.length) && (tbl.at l).modNested.contains r) = true
                · simp only [hc, ↓reduceIte, List.mem_singleton] at hp; subst hp
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                  obtain ⟨⟨rfl, -⟩, hmnm⟩ := hc
                  obtain ⟨-, hget_fn⟩ := hsat.modNested r hmnm
                  simp only [instantiate] at hsteps
                  exact hget_fn k s.h h' v hsat.len hsteps hval
                · simp only [hc] at hp; cases hp
              | _ => cases hp
            | letE a b =>
              rw [hex] at hp hsteps
              cases a with
              | readAt k0 a0 =>
                cases a0 with
                | var r =>
                  cases b with
                  | makeAt cd ks es =>
                    cases cd with
                    | bound fn0 rv0 pre0 =>
                      cases fn0 with
                      | var z =>
                        cases z with
                        | zero =>
                          cases rv0 with
                          | var r' =>
                            cases pre0 with
                            | nil =>
                              cases ks with
                              | nil =>
                                cases es with
                                | nil =>
                                  by_cases hc : (k0 == .str "get" && r' == r + 1 && decide (r < c.context.length) && (tbl.at l).modNested.contains r) = true
                                  · simp only [hc, ↓reduceIte, List.mem_singleton] at hp; subst hp
                                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
                                    obtain ⟨⟨⟨rfl, rfl⟩, hrlt⟩, hmnm⟩ := hc
                                    have hsc_r : Scoped 0 (ρ r) := hscoped r
                                    have hst' : Steps k s.h (.letE (.readAt (.str "get") (ρ r)) (.makeAt (.bound (.var 0) (ρ r) []) [] [])) h' v := by
                                      simpa [instantiate, Nat.add_comm] using hsteps
                                    exact steps_letE_boundMember_confinedGetPair hsat.len (hval_lt r hrlt) hsc_r (hsat.modNested r hmnm) hval hst'
                                  · simp only [hc] at hp; cases hp
                                | cons _ _ => simp at hp
                              | cons _ _ => simp at hp
                            | cons _ _ => simp at hp
                          | _ => simp at hp
                        | succ _ => simp at hp
                      | _ => simp at hp
                    | _ => simp at hp
                  | _ => simp at hp
                | _ => simp at hp
              | _ => simp at hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_mg p hp
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · have hres_in : ∀ (b : Bool), (if b then [0] else []) = (if LocalConfinement.inertTy G c.type then [0] else []) →
                j ∈ (if b then [0] else []) → fieldsOf (push v ρ j) = [] ∧ HeapKnowledge.descriptorSpine (push v ρ j) = none := by
              intro b heqb hjm
              rw [heqb] at hjm
              simp only [List.mem_ite_nil_right, List.mem_singleton] at hjm
              obtain ⟨hin, rfl⟩ := hjm
              exact hT_inert hT hin
            cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).inert.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.inert i (List.contains_iff_mem.mp hc)
              · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hj
                exact hres_in _ rfl hj
            | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
              rw [hex] at hj hsteps
              simp only [isInertLit, ↓reduceIte, List.mem_singleton] at hj; subst hj
              simp only [instantiate] at hsteps
              have hveq : v = node.expression := by
                rw [hex]; exact (steps_val_eq rfl hsteps).2
              rw [hveq, hex]; exact ⟨rfl, rfl⟩
            | _ =>
              rw [hex] at hj
              simp only [isInertLit, Bool.false_eq_true, ↓reduceIte] at hj
              exact hres_in _ rfl hj
          · exact hsh_in j hj
        · intro hpp loc hlt
          have hlt_s : loc < s.h.length := Nat.lt_of_lt_of_le hlt hsat.len
          have hu : s.h[loc]? = some (s.h[loc]'hlt_s) := List.getElem?_eq_getElem hlt_s
          obtain ⟨w, hw, hch⟩ := hpost_nil.2 loc _ hu
          rcases hch with rfl | ⟨_, hm, -⟩
          · rw [hw, ← hu, hsat.purePrefix hpp loc hlt]
          · cases hm
        · intro hsep loc hlt hisp
          exact isSpineCell_of_stepSpinesExtend hse_nil s.ok hρ hpost_nil (hsat.spinesExtendPrefix hsep loc hlt hisp)
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var j =>
              rw [hex] at hp
              obtain ⟨⟨j', x⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              simpa [push, hvar_eq j' hex] using hsat.linkOrInert (j', x) hmem
            | _ => rw [hex] at hp; cases hp
          · exact hsh_li p hp
      have h1f : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hsc
      -- Branch 1b: Pure throw (unreachable on normal return)
      by_cases h1b : isPureThrow c.context.length node.expression = true
      · cases hex : node.expression with
        | throw a =>
          rw [hex] at hsteps; simp only [instantiate] at hsteps
          exact absurd hval (fun hv => throw_no_val hsteps hv)
        | _ => rw [hex] at h1b; simp [isPureThrow] at h1b
      have h1bf : isPureThrow c.context.length node.expression = false := Bool.eq_false_iff.mpr h1b
      simp only [h1bf, Bool.false_eq_true, ↓reduceIte] at hsc
      -- Branch 2: Fresh local cell write `c.value = u`
      by_cases h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true
      · simp only [h2, ↓reduceIte] at hsc; cases hsc
        cases hex : node.expression with
        | writeAt k0 e1 e2 =>
          cases e1 with
          | var ci =>
            cases e2 with
            | var ui =>
              rw [hex] at h2
              simp only [isFreshCellWrite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                List.any_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h2
              obtain ⟨⟨⟨⟨rfl, hclt⟩, hult⟩, ⟨⟨ci', x0, q0⟩, hcmem, hcieq⟩⟩, hall_u⟩ := h2
              subst hcieq
              obtain ⟨hfo_c, loc, w0, hlk_c, hget_c, -⟩ := hsat.orFreshCell (ci', x0, q0) hcmem
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              obtain ⟨hh', rfl⟩ := steps_writeCell (hval_lt ci' hclt) (hval_lt ui hult) hlk_c hval hsteps
              have hloc_ge : ε.heap.length ≤ loc := hfo_c.2 loc (by
                cases hrc : ρ ci' with
                | objAt fs cd oid =>
                  rw [hrc] at hlk_c
                  simp only [fieldsOf] at hlk_c
                  simp only [ownOf, List.mem_map]
                  exact ⟨(cellKey, loc), mem_of_lookup_some hlk_c, rfl⟩
                | _ => rw [hrc] at hlk_c; simp [fieldsOf] at hlk_c)
              have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
                refine ⟨by rw [hh']; simpa using hsat.len, fun m mv hmv => ?_⟩
                have hmlt : m < ε.heap.length := (List.getElem?_eq_some_iff.mp hmv).1
                have hne : loc ≠ m := by omega
                obtain ⟨u0, hu0, hch⟩ := hsat.holds.2 m mv hmv
                exact ⟨u0, by rw [hh', List.getElem?_set_ne hne]; exact hu0, hch⟩
              have hpost_cell : Post [(.field ci' cellKey, .any)] ρ s.h h' := by
                refine ⟨by rw [hh']; simp, fun m mv hmv => ?_⟩
                by_cases hmeq : loc = m
                · subst hmeq
                  have hltm : loc < s.h.length := (List.getElem?_eq_some_iff.mp hmv).1
                  refine ⟨ρ ui, by rw [hh', List.getElem?_set_self hltm], .inr ⟨(.field ci' cellKey, .any),
                    .head _, by simpa [Region.mem] using hlk_c, trivial⟩⟩
                · exact ⟨mv, by rw [hh', List.getElem?_set_ne hmeq]; exact hmv, .inl rfl⟩
              have hse_cell : stepSpinesExtend [(.field ci' cellKey, .any)] = true := rfl
              have hsw_cell : stepSpinesWithin [(.field ci' cellKey, .any)] [] = true := rfl
              refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
                shift_freshArr_of_post hse_cell hsat.len s.ok hρ hpost_cell hsat.freshArr,
                shift_freshArrNull_of_post hse_cell hsat.len s.ok hρ hpost_cell hsat.freshArrNull,
                shift_freshObj_ok hsat.freshObj,
                shift_freshObjExact_ok hsat.freshObjExact,
                (fun j hj => by
                  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
                  exact freshObjArrAt_of_fields_only s.ok hρ (hρ j₀)
                    (fun e he => by simp only [List.mem_singleton] at he; subst he; exact .inr (by simp [cellKey, arraySpineKey]))
                    hpost_cell (hsat.freshObjArr j₀ hm)),
                shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView,
                shift_freshViewCells_nil_of_within hsw_cell hsat.len s.ok hρ hρ hpost_cell (fun _ h => by cases h) hsat.freshViewCells,
                shift_orFresh_of_post hse_cell hsat.len s.ok hρ hρ hpost_cell hsat.orFresh, ?_,
                shift_modOwned_ok hsat.modOwned,
                shift_modOwnedArr_of_post hse_cell hsat.len s.ok hρ hρ hpost_cell hsat.modOwnedArr,
                shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
                shift_modNested_ok hsat.modNested,
                (fun _ h => by cases h),
                shift_modClosure_ok hsat.modClosure,
                shift_modGetFn_ok hsat.modGetFn,
                shift_inert_ok hsat.inert, (fun h => by cases h),
                (fun hsep loc' hlt' hisp => isSpineCell_of_stepSpinesExtend hse_cell s.ok hρ hpost_cell (hsat.spinesExtendPrefix hsep loc' hlt' hisp)),
                shift_linkOrInert_ok hsat.linkOrInert⟩
              intro p hp
              obtain ⟨⟨j₀, x', q'⟩, hmem', rfl⟩ := List.mem_map.mp hp
              obtain ⟨hfo', loc', w', hlk', hget', hof'⟩ := hsat.orFreshCell (j₀, x', q') hmem'
              by_cases hleq : loc = loc'
              · subst hleq
                have hltl : loc < s.h.length := (List.getElem?_eq_some_iff.mp hget').1
                refine ⟨hfo', loc, ρ ui, hlk', by rw [hh', List.getElem?_set_self hltl], ?_⟩
                rcases hall_u (j₀, x', q') hmem' with (hfu | hofu) | ⟨hsg, hlu⟩
                · have hfr := freshRegionAt_of_stepSpinesExtend hse_cell hsat.len s.ok hρ hpost_cell
                    (hsat.freshArr ui hfu)
                  have hfr' := hsat.freshArr ui hfu
                  exact .inr ⟨hfr.freshAt.ifSpine, hfr.freshCells (hfr'.noDescriptorSpine (hρ ui))⟩
                · exact orFreshPath_of_stepSpinesExtend hse_cell hsat.len s.ok hρ (hρ ui) hpost_cell
                    (hsat.orFresh (ui, x', q') hofu)
                · have hrp := hsat.links (ui, x', q') hlu
                  exact .inl ⟨hrp, cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds'
                    (readPath_refsOk_local hok₀ (hρ₀ x') hrp)⟩
              · have hw'_refs : RefsOk s.W w' := by
                  cases hrj : ρ j₀ with
                  | objAt fs cd oid =>
                    rw [hrj] at hlk'; simp only [fieldsOf] at hlk'
                    have hsr : SlotRole cellKey (roleAt s.W loc') := (hρ j₀) (.slot cellKey loc') (by
                      rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk'))
                    cases hrl : roleAt s.W loc' with
                    | none => rw [hrl] at hsr; cases hsr
                    | some role =>
                      obtain ⟨w1, hw1, -, hwr⟩ := s.ok.2 loc' role hrl
                      rw [hget'] at hw1; cases hw1; exact hwr
                  | _ => rw [hrj] at hlk'; simp [fieldsOf] at hlk'
                refine ⟨hfo', loc', w', hlk', by rw [hh', List.getElem?_set_ne hleq]; exact hget',
                  orFreshPath_of_stepSpinesExtend hse_cell hsat.len s.ok hρ hw'_refs hpost_cell hof'⟩
            | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
          | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
        | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
      have h2f : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hsc
      -- Branch 3: Dense in-bounds array element write
      cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
      | some i =>
        rw [h3] at hsc; dsimp only at hsc
        split at hsc
        · rename_i hfit
          cases hsc
          obtain ⟨hinst_eq, hdw_eq, _, _⟩ := hnonPure h1f
          have hrm_i := hdw_eq i h3
          have hspe := ExpressionEffects.denseWriteSlot_sound h3 he s.ok hkS (hinst_eq.symm ▸ hsafe)
          have hpost_m : Post (ExpressionEffects.elemWriteFrame i .keep) ρm s.h h' :=
            GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hinst_eq.symm ▸ hsteps) hval
          have hpost : Post (ExpressionEffects.elemWriteFrame i .keep) ρ s.h h' := by
            refine ⟨hpost_m.1, fun loc u hu => ?_⟩
            obtain ⟨w, hw, hch⟩ := hpost_m.2 loc u hu
            refine ⟨w, hw, hch.imp id fun ⟨⟨R, δ⟩, hm, hrm, hcw⟩ => ⟨(R, δ), hm, ?_, hcw⟩⟩
            simp only [ExpressionEffects.elemWriteFrame, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa [Region.mem, hrm_i] using hrm
            · simpa [Region.mem, hrm_i] using hrm
          have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hroles hpub hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
          have hholds' := stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb
            (fun _ _ h => Option.some.inj h ▸ rfl) hsat.freshObj
            (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
            hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hfit
          have hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
          have hsw : stepSpinesWithin (ExpressionEffects.elemWriteFrame i .keep) [] = true := rfl
          have hkc : stepKeepsCellKey (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
          have hkf : stepKeepsFields (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
          exact ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
            shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr,
            shift_freshArrNull_of_post hse hsat.len s.ok hρ hpost hsat.freshArrNull,
            shift_freshObj_ok hsat.freshObj,
            shift_freshObjExact_ok hsat.freshObjExact,
            (fun _ h => by cases h),
            shift_freshView_of_keepsFields hkf hmU hWext s.ok hokU hρ hρ hpost hsat.freshView,
            shift_freshViewCells_of_within_keepsFields hsw hkf hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells,
            shift_orFresh_of_post hse hsat.len s.ok hρ hρ hpost hsat.orFresh,
            shift_orFreshCell_of_post hse hkc hsat.len s.ok hρ hρ hpost hsat.orFreshCell,
            shift_modOwned_ok hsat.modOwned,
            shift_modOwnedArr_of_post hse hsat.len s.ok hρ hρ hpost hsat.modOwnedArr,
            shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
            shift_modNested_ok hsat.modNested,
            shift_modLazy_of_post hse hkc hsat.len hmU hWext s.ok hokU hρ hρ hpost hsat.modLazy,
            shift_modClosure_ok hsat.modClosure,
            shift_modGetFn_ok hsat.modGetFn,
            shift_inert_ok hsat.inert, (fun h => by cases h),
            (fun hsep loc hlt hisp => isSpineCell_of_stepSpinesExtend hse s.ok hρ hpost (hsat.spinesExtendPrefix hsep loc hlt hisp)),
            shift_linkOrInert_ok hsat.linkOrInert⟩
        · cases hsc
      | none =>
        rw [h3] at hsc; dsimp only at hsc
        -- Branch 4: Direct field write
        cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
        | some ifp =>
          obtain ⟨i, f⟩ := ifp
          rw [h4] at hsc; dsimp only at hsc
          split at hsc
          · rename_i hfit
            cases hsc
            obtain ⟨hinst_eq, _, hfw_eq, _⟩ := hnonPure h1f
            have hrm_i := hfw_eq i f h4
            have hspe := ExpressionEffects.fieldWriteStep_sound h4 he s.ok (hinst_eq.symm ▸ hsafe)
            have hpost_m : Post (ExpressionEffects.fieldWriteFrame i f) ρm s.h h' :=
              (GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hinst_eq.symm ▸ hsteps) hval).1
            have hpost : Post (ExpressionEffects.fieldWriteFrame i f) ρ s.h h' := by
              refine ⟨hpost_m.1, fun loc u hu => ?_⟩
              obtain ⟨w, hw, hch⟩ := hpost_m.2 loc u hu
              refine ⟨w, hw, hch.imp id fun ⟨⟨R, δ⟩, hm, hrm, hcw⟩ => ⟨(R, δ), hm, ?_, hcw⟩⟩
              simp only [ExpressionEffects.fieldWriteFrame, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
              obtain ⟨rfl, rfl⟩ := hm
              simpa [Region.mem, hrm_i] using hrm
            have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hroles hpub hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
            have hholds' := stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb
              (fun _ _ h => Option.some.inj h ▸ rfl) hsat.freshObj
              (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
              hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hfit
            refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, shift_freshObj_ok hsat.freshObj, shift_freshObjExact_ok hsat.freshObjExact, ?_, ?_, ?_, ?_, ?_,
              shift_modOwned_ok hsat.modOwned, ?_, shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
              shift_modNested_ok hsat.modNested, ?_, shift_modClosure_ok hsat.modClosure,
              shift_modGetFn_ok hsat.modGetFn, shift_inert_ok hsat.inert, (fun h => by cases h),
              (fun hsep loc hlt hisp => by
                simp only [Bool.and_eq_true] at hsep
                exact isSpineCell_of_stepSpinesExtend hsep.2 s.ok hρ hpost (hsat.spinesExtendPrefix hsep.1 loc hlt hisp)),
              shift_linkOrInert_ok hsat.linkOrInert⟩
            · intro j hj
              by_cases hse : stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hse, ↓reduceIte] at hj
                exact shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr j hj
              · simp only [hse] at hj; cases hj
            · intro j hj
              by_cases hse : stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hse, ↓reduceIte] at hj
                exact shift_freshArrNull_of_post hse hsat.len s.ok hρ hpost hsat.freshArrNull j hj
              · simp only [hse] at hj; cases hj
            · intro j hj
              by_cases hse : stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hse, ↓reduceIte] at hj
                obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
                refine freshObjArrAt_of_fields_only s.ok hρ (hρ j₀) (fun e he => ?_) hpost (hsat.freshObjArr j₀ hm)
                simp only [ExpressionEffects.fieldWriteFrame, List.mem_singleton] at he; subst he
                refine .inr (fun hfeq => ?_)
                subst hfeq
                simp [stepSpinesExtend, ExpressionEffects.fieldWriteFrame, Region.cats, arraySpineKey, keyClass, Change.le, Change.rank] at hse
              · simp only [hse] at hj; cases hj
            · intro p hp u hu
              by_cases hkf : stepKeepsFields (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hkf, ↓reduceIte] at hp
                exact shift_freshView_of_keepsFields hkf hmU hWext s.ok hokU hρ hρ hpost hsat.freshView p hp u hu
              · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
                exact shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView p hp u hu
            · intro p hp u hu
              by_cases hse : stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hse, ↓reduceIte] at hp
                have hsw := stepSpinesWithin_of_extend (posts := []) hse
                by_cases hkf : stepKeepsFields (ExpressionEffects.fieldWriteFrame i f) = true
                · simp only [hkf, ↓reduceIte] at hp
                  exact shift_freshViewCells_of_within_keepsFields hsw hkf hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells p hp u hu
                · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
                  exact shift_freshViewCells_nil_of_within hsw hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells p hp u hu
              · simp only [hse] at hp; cases hp
            · intro p hp
              by_cases hse : stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hse, ↓reduceIte] at hp
                exact shift_orFresh_of_post hse hsat.len s.ok hρ hρ hpost hsat.orFresh p hp
              · simp only [hse] at hp; cases hp
            · intro p hp
              by_cases hkc : (stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) &&
                  stepKeepsCellKey (ExpressionEffects.fieldWriteFrame i f)) = true
              · simp only [hkc, ↓reduceIte] at hp
                simp only [Bool.and_eq_true] at hkc
                exact shift_orFreshCell_of_post hkc.1 hkc.2 hsat.len s.ok hρ hρ hpost hsat.orFreshCell p hp
              · simp only [hkc] at hp; cases hp
            · intro j hj
              by_cases hse : stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hse, ↓reduceIte] at hj
                exact shift_modOwnedArr_of_post hse hsat.len s.ok hρ hρ hpost hsat.modOwnedArr j hj
              · simp only [hse] at hj; cases hj
            · intro j hj
              simp only [List.mem_ite_nil_right] at hj
              obtain ⟨hkl, hj⟩ := hj
              rcases Bool.or_eq_true_iff.mp hkl with hkc | hwa
              · simp only [Bool.and_eq_true] at hkc
                exact shift_modLazy_of_post hkc.1 hkc.2 hsat.len hmU hWext s.ok hokU hρ hρ hpost hsat.modLazy j hj
              · simp only [Bool.and_eq_true] at hwa
                obtain ⟨hse, hmatch⟩ := hwa
                cases hex : node.expression with
                | writeAt kw obj0 val0 =>
                  rw [hex] at hmatch hsteps h4
                  cases obj0 with
                  | var oi =>
                    cases val0 with
                    | var u =>
                      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hmatch
                      obtain ⟨⟨⟨rfl, hult⟩, humem⟩, hmvmem⟩ := hmatch
                      have hoilt : oi < c.context.length := by
                        simp only [ExpressionEffects.fieldWriteStep, HeapExpressionRules.writeSlots] at h4
                        cases hoig : c.context[oi]? with
                        | none => simp [hoig] at h4
                        | some _ => exact (List.getElem?_eq_some_iff.mp hoig).1
                      simp only [instantiate] at hsteps
                      exact shift_modLazy_of_writeArr hse hsat.len hmU hWext s.ok hokU hρ (hval_lt oi hoilt) (hval_lt u hult)
                        (hρ u) hval hpost hsteps (hsat.modOwnedArr u humem) (hsat.modOwnedView u hmvmem) hsat.modLazy j hj
                    | _ => simp at hmatch
                  | _ => simp at hmatch
                | _ => rw [hex] at hmatch; simp at hmatch
          · cases hsc
        | none =>
          rw [h4] at hsc; dsimp only at hsc
          -- Branch 5: General element write
          cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
          | some idp =>
            obtain ⟨i, δ⟩ := idp
            rw [h5] at hsc; dsimp only at hsc
            split at hsc
            · rename_i hfit
              cases hsc
              obtain ⟨hinst_eq, _, _, hew_eq⟩ := hnonPure h1f
              have hrm_i := hew_eq i δ h5
              have hspe := ExpressionEffects.elemWriteStep_sound h5 he s.ok (hinst_eq.symm ▸ hsafe)
              have hpost_m : Post (ExpressionEffects.elemWriteFrame i δ) ρm s.h h' :=
                (GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hinst_eq.symm ▸ hsteps) hval).1
              have hpost : Post (ExpressionEffects.elemWriteFrame i δ) ρ s.h h' := by
                refine ⟨hpost_m.1, fun loc u hu => ?_⟩
                obtain ⟨w, hw, hch⟩ := hpost_m.2 loc u hu
                refine ⟨w, hw, hch.imp id fun ⟨⟨R, δ'⟩, hm, hrm, hcw⟩ => ⟨(R, δ'), hm, ?_, hcw⟩⟩
                simp only [ExpressionEffects.elemWriteFrame, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [Region.mem, hrm_i] using hrm
                · simpa [Region.mem, hrm_i] using hrm
              have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hroles hpub hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
              have hholds' := stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb
                (fun _ _ h => Option.some.inj h ▸ rfl) hsat.freshObj
                (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
                hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hfit
              have hkc : stepKeepsCellKey (ExpressionEffects.elemWriteFrame i δ) = true := by
                cases δ <;> rfl
              refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, shift_freshObj_ok hsat.freshObj, shift_freshObjExact_ok hsat.freshObjExact, (fun _ h => by cases h), ?_, ?_, ?_, ?_,
                shift_modOwned_ok hsat.modOwned, ?_, shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
                shift_modNested_ok hsat.modNested, ?_, shift_modClosure_ok hsat.modClosure,
                shift_modGetFn_ok hsat.modGetFn, shift_inert_ok hsat.inert, (fun h => by cases h),
                (fun hsep loc hlt hisp => by
                  simp only [Bool.and_eq_true] at hsep
                  exact isSpineCell_of_stepSpinesExtend hsep.2 s.ok hρ hpost (hsat.spinesExtendPrefix hsep.1 loc hlt hisp)),
                shift_linkOrInert_ok hsat.linkOrInert⟩
              · intro j hj
                by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hsw_ok, ↓reduceIte] at hj
                  exact shift_freshArr_of_post_within hsw_ok hsat.len s.ok hρ hpost (fun _ h => by cases h) hsat.freshArr j hj
                · simp only [hsw_ok] at hj; cases hj
              · intro j hj
                by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hsw_ok, ↓reduceIte] at hj
                  exact shift_freshArrNull_of_post_within hsw_ok hsat.len s.ok hρ hpost (fun _ h => by cases h) hsat.freshArrNull j hj
                · simp only [hsw_ok] at hj; cases hj
              · intro p hp u hu
                by_cases hkf : stepKeepsFields (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hkf, ↓reduceIte] at hp
                  exact shift_freshView_of_keepsFields hkf hmU hWext s.ok hokU hρ hρ hpost hsat.freshView p hp u hu
                · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
                  exact shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView p hp u hu
              · intro p hp u hu
                by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hsw_ok, ↓reduceIte] at hp
                  by_cases hkf : stepKeepsFields (ExpressionEffects.elemWriteFrame i δ) = true
                  · simp only [hkf, ↓reduceIte] at hp
                    exact shift_freshViewCells_of_within_keepsFields hsw_ok hkf hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells p hp u hu
                  · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hp
                    exact shift_freshViewCells_nil_of_within hsw_ok hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.freshViewCells p hp u hu
                · simp only [hsw_ok] at hp; cases hp
              · intro p hp
                by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hsw_ok, ↓reduceIte] at hp
                  exact shift_orFresh_of_post_within hsw_ok hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.orFresh p hp
                · simp only [hsw_ok] at hp; cases hp
              · intro p hp
                by_cases hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hse, ↓reduceIte] at hp
                  exact shift_orFreshCell_of_post hse hkc hsat.len s.ok hρ hρ hpost hsat.orFreshCell p hp
                · simp only [hse] at hp; cases hp
              · intro j hj
                by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hsw_ok, ↓reduceIte] at hj
                  exact shift_modOwnedArr_of_post_within hsw_ok hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.modOwnedArr j hj
                · simp only [hsw_ok] at hj; cases hj
              · intro j hj
                by_cases hsw_ok : stepSpinesWithin (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hsw_ok, ↓reduceIte] at hj
                  exact shift_modLazy_of_post_within hsw_ok hkc hsat.len hmU hWext s.ok hokU hρ hρ hpost (fun _ h => by cases h) hsat.modLazy j hj
                · simp only [hsw_ok] at hj; cases hj
            · cases hsc
          | none =>
            rw [h5] at hsc; dsimp only at hsc
            -- Branch 5b: Direct call to a `ConfinedClosure` factory
            by_cases h5b : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = true
            · simp only [h5b, ↓reduceIte] at hsc; cases hsc
              cases hex : node.expression with
              | invoke fn recv args =>
                cases fn with
                | var fi =>
                  rw [hex] at h5b hsteps
                  simp only [isModClosureCall, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                    List.contains_iff_mem] at h5b
                  obtain ⟨⟨⟨⟨⟨_, _⟩, hmc_fi⟩, _⟩, _⟩, hmod_any⟩ := h5b
                  obtain ⟨-, hclos_call⟩ := hsat.modClosure fi hmc_fi
                  simp only [instantiate] at hsteps
                  obtain ⟨hv_cf, hkeep_pub⟩ := hclos_call k s.h h' (instantiate 0 ρ recv) (instantiateArgs 0 ρ args) v hsat.len hsteps hval
                  have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
                    refine ⟨hlen', fun m v0 hv0 => ?_⟩
                    have hmlt : m < ε.heap.length := (List.getElem?_eq_some_iff.mp hv0).1
                    obtain ⟨u0, hu0, hch1⟩ := hsat.holds.2 m v0 hv0
                    by_cases hconf : isConfined W₀ m = true
                    · simp only [specAllowsModState, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hmod_any
                      obtain ⟨⟨R, c0⟩, hmemE, rfl, hle⟩ := hmod_any
                      have hbnd := effectSpec_bnd_ge_of_modState (wp := WorldPreds.ofWorld W₀) (entry := ε.env) (initial := ε.heap) hmemE hle hconf
                      have hm_lt' : m < h'.length := Nat.lt_of_lt_of_le hmlt hlen'
                      have hne_none : h'[m]? = some (h'[m]'hm_lt') := List.getElem?_eq_getElem hm_lt'
                      have hch_any : Change.Holds .any ε.heap.length v0 (h'[m]'hm_lt') := trivial
                      exact ⟨h'[m]'hm_lt', hne_none, hch_any.mono hbnd⟩
                    · have hnc : isConfined W₀ m = false := Bool.eq_false_iff.mpr hconf
                      have heq := hkeep_pub m hmlt hnc
                      exact ⟨u0, by rw [heq, hu0], hch1⟩
                  refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
                    (fun _ h => by cases h),
                    (fun _ h => by cases h),
                    shift_freshObj_ok hsat.freshObj,
                    shift_freshObjExact_ok hsat.freshObjExact,
                    (fun _ h => by cases h),
                    shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView,
                    (fun _ h => by cases h),
                    (fun _ h => by cases h),
                    (fun _ h => by cases h),
                    ?_, (fun _ h => by cases h),
                    shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView,
                    shift_modNested_ok hsat.modNested,
                    (fun _ h => by cases h),
                    shift_modClosure_ok hsat.modClosure,
                    shift_modGetFn_ok hsat.modGetFn,
                    ?_, (fun h => by cases h), (fun h => by cases h),
                    shift_linkOrInert_ok hsat.linkOrInert⟩
                  · intro j hj
                    rcases List.mem_cons.mp hj with rfl | hj
                    · exact hv_cf
                    · exact shift_modOwned_ok hsat.modOwned j hj
                  · intro j hj
                    simp only [List.mem_append] at hj
                    rcases hj with hj | hj
                    · simp only [List.mem_ite_nil_right, List.mem_singleton] at hj
                      obtain ⟨hin, rfl⟩ := hj
                      exact hT_inert hT hin
                    · exact shift_inert_ok hsat.inert j hj
                | _ => rw [hex] at h5b; simp [isModClosureCall] at h5b
              | _ => rw [hex] at h5b; simp [isModClosureCall] at h5b
            have h5bf : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = false :=
              Bool.eq_false_iff.mpr h5b
            simp only [h5bf, Bool.false_eq_true, ↓reduceIte] at hsc
            -- Branch 5c: Direct call to a verified fresh-capture local closure
            cases h5c : matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression with
            | some pair =>
              obtain ⟨idx, capSlots⟩ := pair
              rw [h5c] at hsc; simp only [Option.isSome_some, ↓reduceIte] at hsc; cases hsc
              have hfc_ne : freshCodes ≠ [] := by
                intro hemp; subst hemp
                cases hx : node.expression with
                | invoke fn _ _ =>
                  rw [hx] at h5c
                  cases fn with
                  | var _ =>
                    simp only [matchFreshClosureCall] at h5c
                    split at h5c
                    · cases h5c
                    · obtain ⟨⟨_, _, _⟩, _, hfind⟩ := List.exists_of_findSome?_eq_some h5c
                      split at hfind <;> simp at hfind
                  | _ => simp [matchFreshClosureCall] at h5c
                | _ => rw [hx] at h5c; simp [matchFreshClosureCall] at h5c
              have hρm_eq := hρm_full hfc_ne
              exact stepCheck_freshClosure_sound hfc_sound hfc_at (fun h => hsW (.inr h)) howned (hρm_eq ▸ he) hρ hsat hsafe hval hsteps hkn hWext hokU (fun hin => hT_inert hT hin) h5c
            | none =>
              rw [h5c] at hsc; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hsc
              -- Branch 6: Call with checked derivation `deriv`
              cases hd : deriv with
              | none => rw [hd] at hsc; cases hsc
              | some d =>
                rw [hd] at hsc; dsimp only at hsc
                cases hdc_ops : (LocalConfinement.derivChecked G images codes sums c node stepK d &&
                    ExpressionEffects.selectedOperands d) with
                | false => rw [ite_eq_right (by simp [hdc_ops])] at hsc; cases hsc
                | true =>
                  rw [ite_eq_left hdc_ops] at hsc
                  simp only [Bool.and_eq_true] at hdc_ops
                  cases heff : ExpressionEffects.selectedEffect d with
                  | none => rw [heff] at hsc; cases hsc
                  | some eff =>
                    rw [heff] at hsc; dsimp only at hsc
                    cases hcf : callFitsSpec spec pub inWidth needExc (tbl.at l) node.expression eff with
                    | false => rw [ite_eq_right (by simp [hcf])] at hsc; cases hsc
                    | true =>
                      rw [ite_eq_left hcf] at hsc
                      cases hsc
                      exact stepCheck_call_sound hwf hcodes hsums hok₀ hρ₀ hroles hpub hce (fun h => hsW (.inl h)) howned hownedArr he hρ hkS (hnonPure h1f).1 hsat
                        href hval hsteps hkn hWext hadmU hokU (fun hin => hT_inert hT hin) hdc_ops.1 hdc_ops.2 heff hcf
    refine ⟨.inr hpost_core.holds, fun hret => ⟨hpost_core.holds, fun hfr => ?_, fun hfo => ?_⟩, fun t pushed hmem => ?_⟩
    · rw [hret] at hretOk
      simp only [Bool.and_eq_true, hfr, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hretOk
      simpa [push] using hpost_core.freshArr 0 hretOk.1
    · rw [hret] at hretOk
      simp only [Bool.and_eq_true, hfo, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hretOk
      simpa [push] using hpost_core.freshObjExact 0 hretOk.2
    · have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
      have hroots : RootsOk U (push v ρ) := fun j => match j with
        | 0 => hvref
        | j + 1 => RefsOk_mono hWext (RefsOk_trunc hmU (hρ j))
      refine .inr ⟨specAt_edge hedge hwf hok₀ hρ₀ hroots hpost_core.holds hlen'
        hpost_core.links hpost_core.freshSpines hpost_core.freshArr hpost_core.freshArrNull hpost_core.freshObj
        hpost_core.freshObjExact hpost_core.freshObjArr
        hpost_core.freshView hpost_core.freshViewCells
        hpost_core.orFresh hpost_core.orFreshCell
        hpost_core.modOwned hpost_core.modOwnedArr hpost_core.modOwnedView
        hpost_core.modNested hpost_core.modLazy hpost_core.modClosure
        hpost_core.modGetFn hpost_core.inert hpost_core.purePrefix hpost_core.spinesExtendPrefix
        hpost_core.linkOrInert, ?_⟩
      by_cases hfc_e : freshCodes = []
      · subst hfc_e; exact freshClosuresAt_empty G _ W₀ _ _ _
      · have hρm_eq := hρm_full hfc_e
        exact freshClosures_edge_ok hedge
          (stepCheck_freshClosures_ok hsc hcodes hsums he₀ (hρm_eq ▸ he) (hρm_eq ▸ hkS) hsat hfc_at href hval hsteps hkn)

/-- **Single-node soundness on normal return / normal exit (full)**: supports
`ConfinedEntry.HoldsAlways`, local `owned` cells, verified `freshCodes` closures,
and `throwOnly` dead-to-return tracking (`SpecAtFull`). -/
theorem checkNode_sound_normal_full {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)} {ownedArr : List Nat}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth ce owned freshCodes useThrowOnly inTys ownedArr freshObj = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hfc_sound : FreshCodesSoundAt G freshCodes)
    (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (hce : ce.HoldsAlways ε.heap W₀ ε.env)
    (hsW : (ce.modOwnedArr ≠ [] ∨ freshCodes ≠ []) → ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W)
    (he₀ : freshCodes ≠ [] → EnvOk G inTys ε.env n₀ W₀)
    (howned : ∀ x ∈ owned, ∀ loc u, (fieldsOf (ρ x)).lookup cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hownedArr : ∀ x ∈ ownedArr, ∀ loc u, HeapKnowledge.elementsOf (ρ x) = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsatFull : SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    ((useThrowOnly = true ∧ onThrow = false ∧ (tbl.at l).throwOnly = true) ∨
      spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    (node.continuation = .ret → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
      (freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
      (freshObj = true → FreshObjectAt ε.heap.length v)) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap t.label
        (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' :=
  checkNode_sound_normal_full_gen hchk hwf hcodes hfc_sound hsums hok₀ hρ₀ hroles hpub hce hsW he₀ howned hownedArr
    he hρ hkS
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    he.1 (fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ _ => rfl) (fun _ => rfl) hsatFull
    (fun hT hin => inert_fields_view (LocalConfinement.inertTy_sound hin hT))
    hsafe href hval hsteps hkn

/-- **Single-node soundness on normal return / normal exit (generalized for masked typing)**. -/
theorem checkNode_sound_normal_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (freshObj := freshObj) = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hnonPure : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression ∧
      (∀ i, ExpressionEffects.denseWriteSlot G c.context stepK node.expression = some i → ρm i = ρ i) ∧
      (∀ i f, ExpressionEffects.fieldWriteStep G c.context node.expression = some (i, f) → ρm i = ρ i) ∧
      (∀ i δ, ExpressionEffects.elemWriteStep G c.context node.expression = some (i, δ) → ρm i = ρ i))
    (hreadField : ∀ f j, node.expression = .readAt (.str f) (.var j) → ρm j = ρ j)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hT_inert : ∀ {mU} {U : WorldT mU} {w}, T mU U w → LocalConfinement.inertTy G c.type = true →
      fieldsOf w = [] ∧ HeapKnowledge.descriptorSpine w = none)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → (freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
      (freshObj = true → FreshObjectAt ε.heap.length v)) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  obtain ⟨hh, hret, hexits⟩ := checkNode_sound_normal_full_gen (ce := {}) (owned := []) (freshCodes := []) (useThrowOnly := false) (inTys := []) (ownedArr := []) (freshObj := freshObj)
    hchk hwf hcodes (fun _ h => by cases h) hsums hok₀ hρ₀ hroles trivial
    (ConfinedEntry.holdsAlways_empty _ _ _) (fun h => by rcases h with h | h <;> exact absurd rfl h) (fun h => absurd rfl h) (fun _ h => by cases h) (fun _ h => by cases h)
    he hρ hkS hval_lt hscoped hnonPure hreadField (fun h => absurd rfl h)
    (.inr ⟨hsat, freshClosuresAt_empty G _ W₀ _ _ _⟩) hT_inert hsafe href hval hsteps hkn
  refine ⟨hh.resolve_left (fun h => by cases h.1), fun hr => (hret hr).2, fun t pushed hm => ?_⟩
  exact ((hexits t pushed hm).resolve_left (fun h => by cases h.1)).1

/-- **Single-node soundness on normal return / normal exit** (standard wrapper
for callers with default `ce = {}`, `owned = []`, `freshCodes = []`, `useThrowOnly = false`). -/
theorem checkNode_sound_normal {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  obtain ⟨hh, hret, hexits⟩ := checkNode_sound_normal_full (ce := {}) (owned := []) (freshCodes := []) (useThrowOnly := false) (inTys := []) (ownedArr := []) (freshObj := false)
    hchk hwf hcodes (fun _ h => by cases h) hsums hok₀ hρ₀ hroles hpub
    (ConfinedEntry.holdsAlways_empty _ _ _) (fun h => by rcases h with h | h <;> exact absurd rfl h) (fun h => absurd rfl h) (fun _ h => by cases h) (fun _ h => by cases h)
    he hρ hkS (.inr ⟨hsat, freshClosuresAt_empty G _ W₀ _ _ _⟩) hsafe href hval hsteps hkn
  refine ⟨hh.resolve_left (fun h => by cases h.1), fun hr hf => (hret hr).2.1 hf, fun t pushed hm => ?_⟩
  exact ((hexits t pushed hm).resolve_left (fun h => by cases h.1)).1

private theorem mapM_handler_slots_eq {m : Mapping} {e : Tm} {ρ : Env} :
    ∀ {cs cs' : List (Option Nat)},
    cs.mapM (fun ou => match ou with
      | none => some none
      | some u => match PointClaims.slot m u with | 0 => none | u' + 1 => some (some u')) = some cs' →
    cs.length = cs'.length ∧
    ∀ (ci : Nat),
      match cs[ci]?, cs'[ci]? with
      | some (some u), some (some u') => mapEnv m (push e ρ) u = ρ u'
      | some none, some none => True
      | none, none => True
      | _, _ => False
  | [], cs', h => by simp at h; subst h; exact ⟨rfl, fun ci => by simp⟩
  | ou :: rest, cs', h => by
    simp only [List.mapM_cons] at h
    cases ou with
    | none =>
      simp only [Bind.bind, Option.bind_some] at h
      cases hrest : rest.mapM (fun ou => match ou with
        | none => some none
        | some u => match PointClaims.slot m u with | 0 => none | u' + 1 => some (some u')) with
      | none => rw [hrest] at h; cases h
      | some rest' =>
        rw [hrest] at h
        simp only [Option.bind_some, Pure.pure, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hci⟩ := mapM_handler_slots_eq (e := e) (ρ := ρ) hrest
        refine ⟨by simp [hlen], fun ci => ?_⟩
        cases ci with
        | zero => trivial
        | succ ci' => simpa using hci ci'
    | some u =>
      cases hs : PointClaims.slot m u with
      | zero => simp [hs] at h
      | succ k =>
        simp only [hs, Bind.bind, Option.bind_some] at h
        cases hrest : rest.mapM (fun ou => match ou with
          | none => some none
          | some u => match PointClaims.slot m u with | 0 => none | u' + 1 => some (some u')) with
        | none => rw [hrest] at h; cases h
        | some rest' =>
          rw [hrest] at h
          simp only [Option.bind_some, Pure.pure, Option.some.injEq] at h
          subst h
          obtain ⟨hlen, hci⟩ := mapM_handler_slots_eq (e := e) (ρ := ρ) hrest
          refine ⟨by simp [hlen], fun ci => ?_⟩
          cases ci with
          | zero => simp [mapEnv, hs, push]
          | succ ci' => simpa using hci ci'

/-- **Single-node soundness on exceptional exit (full, generalized for masked typing)**:
supports `throwOnly` dead-to-return handlers, `FreshClosuresAt` propagation, and masked typing `ρm` / `T`. -/
theorem checkNode_sound_handler_full_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)} {ownedArr : List Nat}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth ce owned freshCodes useThrowOnly inTys ownedArr freshObj = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hnonPure : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      isPureThrow c.context.length node.expression = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hsatFull : SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    ((onThrow = true ∨ (node.handler.isSome = true ∧ !(useThrowOnly && !onThrow && match node.handler with | some t => (tbl.at t.label).throwOnly | none => false))) →
      spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  unfold checkNode at hchk
  by_cases hdead : (useThrowOnly && !onThrow && (tbl.at l).throwOnly) = true
  · rw [ite_eq_left hdead] at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdead hchk
    obtain ⟨⟨huse, hot_f⟩, _⟩ := hdead
    refine ⟨fun h => ?_, fun t ht => ?_⟩
    · rcases h with hot_t | ⟨hsome, hnd⟩
      · rw [hot_f] at hot_t; cases hot_t
      · cases hh : node.handler with
        | none => rw [hh] at hsome; cases hsome
        | some t =>
          rw [hh] at hchk hnd
          simp [huse, hot_f, hchk.2] at hnd
    · rw [ht] at hchk
      exact .inl ⟨huse, hot_f, hchk.2⟩
  rw [ite_eq_right hdead] at hchk
  rcases hsatFull with ⟨huse, hot_f, hto_t⟩ | ⟨hsat, hfc_at⟩
  · exfalso; simp [huse, hot_f, hto_t] at hdead
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  let handDead := useThrowOnly && !onThrow && match node.handler with
    | some t => (tbl.at t.label).throwOnly
    | none => false
  let needExc := onThrow || (node.handler.isSome && !handDead)
  cases hsc : stepCheck G images codes sums spec needExc c node stepK deriv (tbl.at l) pub inWidth ce owned freshCodes inTys ownedArr with
  | none => rw [hsc] at hchk; cases hchk
  | some post =>
    rw [hsc] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨_, _⟩, hhandOk⟩ := hchk
    have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len (steps_len_le hsteps)
    obtain ⟨mU, hmU, U, hWext, _, hokU, _⟩ := safe_steps_world hkn s.adm s.ok hsteps hsafe
    have hholds_exc : needExc = true → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
      intro hneed
      unfold stepCheck at hsc
      dsimp only at hsc
      by_cases h1 : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = true
      · simp only [Bool.and_eq_true] at h1
        have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
          LocalConfinement.inspect_instantiate_vals (d := 0) h1.1 (by simpa using h1.2) hval_lt
        have hpref := inspect_steps_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
        exact EffectSpec.compose_step hsat.holds (post_nil_of_prefix (ρ := ρ) hpref) (fun _ hm => by cases hm)
      have h1f : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hsc
      by_cases h1b : isPureThrow c.context.length node.expression = true
      · cases hex : node.expression with
        | throw a =>
          rw [hex] at h1b hsteps
          simp only [isPureThrow, Bool.and_eq_true] at h1b
          simp only [instantiate] at hsteps
          have hinst : Purity.inspectTerm (instantiate 0 ρ a) = true :=
            LocalConfinement.inspect_instantiate_vals (d := 0) h1b.1 (by simpa using h1b.2) hval_lt
          have hpref := throw_inspect_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
          exact EffectSpec.compose_step hsat.holds (post_nil_of_prefix (ρ := ρ) hpref) (fun _ hm => by cases hm)
        | _ => rw [hex] at h1b; simp [isPureThrow] at h1b
      have h1bf : isPureThrow c.context.length node.expression = false := Bool.eq_false_iff.mpr h1b
      simp only [h1bf, Bool.false_eq_true, ↓reduceIte] at hsc
      by_cases h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true
      · cases hex : node.expression with
        | writeAt k0 e1 e2 =>
          cases e1 with
          | var ci =>
            cases e2 with
            | var ui =>
              rw [hex] at h2 hsteps
              simp only [isFreshCellWrite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                List.any_eq_true] at h2
              obtain ⟨⟨⟨⟨rfl, hclt⟩, hult⟩, ⟨⟨ci', x0, q0⟩, hcmem, hcieq⟩⟩, _⟩ := h2
              subst hcieq
              obtain ⟨-, loc, _, hlk, -, -⟩ := hsat.orFreshCell (ci', x0, q0) hcmem
              simp only [instantiate] at hsteps
              exact False.elim (writeCell_no_raises (hval_lt ci' hclt) (hval_lt ui hult) hlk hsteps hraise)
            | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
          | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
        | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
      have h2f : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hsc
      have hinst_eq := hnonPure h1f h1bf
      cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
      | some i =>
        have hspe := ExpressionEffects.denseWriteSlot_sound h3 he s.ok hkS (hinst_eq.symm ▸ hsafe)
        have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_eq.symm ▸ hsteps) hraise
        rw [heq]; exact hsat.holds
      | none =>
        rw [h3] at hsc; dsimp only at hsc
        cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
        | some ifp =>
          have hspe := ExpressionEffects.fieldWriteStep_sound h4 he s.ok (hinst_eq.symm ▸ hsafe)
          have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_eq.symm ▸ hsteps) hraise
          rw [heq]; exact hsat.holds
        | none =>
          rw [h4] at hsc; dsimp only at hsc
          cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
          | some idp =>
            have hspe := ExpressionEffects.elemWriteStep_sound h5 he s.ok (hinst_eq.symm ▸ hsafe)
            have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_eq.symm ▸ hsteps) hraise
            rw [heq]; exact hsat.holds
          | none =>
            rw [h5] at hsc; dsimp only at hsc
            have h5bf : isModClosureCall c.context.length spec needExc (tbl.at l) node.expression = false := by
              rw [hneed]
              cases node.expression with
              | invoke fn _ _ => cases fn with | var _ => simp [isModClosureCall] | _ => rfl
              | _ => rfl
            simp only [h5bf, Bool.false_eq_true, ↓reduceIte] at hsc
            have h5cf : (matchFreshClosureCall G c.context needExc (tbl.at l) freshCodes node.expression).isSome = false := by
              rw [hneed]
              cases node.expression with
              | invoke fn _ _ => cases fn with | var _ => simp [matchFreshClosureCall] | _ => rfl
              | _ => rfl
            simp only [h5cf, Bool.false_eq_true, ↓reduceIte] at hsc
            cases hd : deriv with
            | none => rw [hd] at hsc; cases hsc
            | some d =>
              rw [hd] at hsc; dsimp only at hsc
              split at hsc
              · rename_i hdc_ops
                simp only [Bool.and_eq_true] at hdc_ops
                cases heff : ExpressionEffects.selectedEffect d with
                | none => rw [heff] at hsc; cases hsc
                | some eff =>
                  rw [heff] at hsc; dsimp only at hsc
                  split at hsc
                  · rename_i hcf
                    have hspe := call_deriv_safePostExc hdc_ops.1 hdc_ops.2 heff hcodes hsums he hkS (hinst_eq.symm ▸ href)
                    rw [hinst_eq] at hspe
                    have hce := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn hsteps hraise
                    let σ := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
                      (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression))
                    have hσ_ok : RootsOk s.W σ := callEnv_refsOk href
                    have hpost : Post eff.schema.exceptional.frame σ s.h h' :=
                      CallEffects.Effect.callExc_exitFrame hce
                    simp only [callFitsSpec, Bool.and_eq_true, Bool.or_eq_true, hneed, Bool.not_true,
                      Bool.false_or] at hcf
                    have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hσ_ok hroles hpub hwf hsat
                      (fun p sl hsl => callPosSlot_sound hsl)
                    exact stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hσ_ok hroles hwf hsat.holds hpost hreb
                      (fun p sl hsl => callPosSlot_sound hsl) hsat.freshObj
                      (fun j hj => hsat.freshView (j, []) hj (ρ j) rfl)
                      hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hcf.2
                  · cases hsc
              · cases hsc
    refine ⟨fun h => hholds_exc (by
      rcases h with hot | ⟨hs, hnd⟩
      · simp [needExc, hot]
      · simp [needExc, handDead, hs, hnd]), fun t ht => ?_⟩
    by_cases hhd : handDead = true
    · simp only [handDead, ht, Bool.and_eq_true, Bool.not_eq_true'] at hhd
      exact .inl ⟨hhd.1.1, hhd.1.2, hhd.2⟩
    have hhdf : handDead = false := Bool.eq_false_iff.mpr hhd
    have hh' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := hholds_exc (by simp [needExc, ht, hhdf])
    have hhdf' : ¬((useThrowOnly = true ∧ (!onThrow) = true) ∧ (tbl.at t.label).throwOnly = true) := by
      simpa [handDead, ht, Bool.and_eq_true] using hhd
    rw [ht] at hhandOk
    dsimp only at hhandOk
    rw [ite_eq_right hhdf'] at hhandOk
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hhandOk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfs, hfa⟩, hfan⟩, hfoa⟩, hfvc⟩, hof⟩, hofc⟩, hma⟩, hml⟩, hlinks⟩, hfo⟩, hfoe⟩, hfv⟩, hmo⟩, hmv⟩, hmn⟩, hmc⟩, hmg⟩, hin⟩, hfc⟩, hpp⟩, hsep⟩, hli⟩ := hhandOk
    refine .inr ⟨⟨hh', hlen', ?_, (fun j hj => by rw [hfs] at hj; cases hj),
      (fun j hj => by rw [hfa] at hj; cases hj),
      (fun j hj => by rw [hfan] at hj; cases hj), ?_, ?_,
      (fun j hj => by rw [hfoa] at hj; cases hj), ?_,
      (fun p hp => by rw [hfvc] at hp; cases hp),
      (fun p hp => by rw [hof] at hp; cases hp),
      (fun p hp => by rw [hofc] at hp; cases hp),
      ?_, (fun j hj => by rw [hma] at hj; cases hj), ?_, ?_,
      (fun j hj => by rw [hml] at hj; cases hj), ?_, ?_, ?_,
      (fun h => by simp [h] at hpp), (fun h => by simp [h] at hsep), ?_⟩, ?_⟩
    · intro p hp
      have h1 := hlinks p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1; cases h1
      | succ j =>
        rw [hs] at h1
        have hmem := List.contains_iff_mem.mp h1
        simpa [mapEnv, hs, push] using hsat.links (j, p.2) hmem
    · intro j hj
      have h1 := hfo j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        rcases Bool.or_eq_true_iff.mp h1 with hfom | hinm
        · simpa [mapEnv, hs, push] using hsat.freshObj j₀ (List.contains_iff_mem.mp hfom)
        · exact .inr (by simpa [mapEnv, hs, push] using hsat.inert j₀ (List.contains_iff_mem.mp hinm))
    · intro j hj
      have h1 := hfoe j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.freshObjExact j₀ (List.contains_iff_mem.mp h1)
    · intro p hp u hu
      obtain ⟨hpnil, h1'⟩ := hfv p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1'; cases h1'
      | succ j =>
        rw [hs] at h1'
        simp only [hpnil, HeapKnowledge.readPath, Option.some.injEq, mapEnv, hs, push] at hu
        subst hu
        rcases Bool.or_eq_true_iff.mp h1' with hfvm | hinm
        · exact (hsat.freshView (j, []) (List.contains_iff_mem.mp hfvm) (ρ j) rfl).of_ext hmU hWext s.ok hokU (hρ j)
        · exact .inr (hsat.inert j (List.contains_iff_mem.mp hinm))
    · intro j hj
      have h1 := hmo j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.modOwned j₀ (List.contains_iff_mem.mp h1)
    · intro j hj
      have h1 := hmv j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using (hsat.modOwnedView j₀ (List.contains_iff_mem.mp h1)).of_ext hsat.len hmU hWext s.ok hokU (hρ j₀)
    · intro j hj
      have h1 := hmn j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.modNested j₀ (List.contains_iff_mem.mp h1)
    · intro j hj
      have h1 := hmc j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.modClosure j₀ (List.contains_iff_mem.mp h1)
    · intro p hp
      have h1 := hmg p hp
      cases hs1 : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs1] at h1; cases h1
      | succ k₁ =>
        cases hs2 : PointClaims.slot t.mapping p.2 with
        | zero => rw [hs1, hs2] at h1; cases h1
        | succ k₂ =>
          rw [hs1, hs2] at h1
          simpa [mapEnv, hs1, hs2, push] using hsat.modGetFn (k₁, k₂) (List.contains_iff_mem.mp h1)
    · intro j hj
      have h1 := hin j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.inert j₀ (List.contains_iff_mem.mp h1)
    · intro p hp
      have h1 := hli p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simp only [Bool.or_eq_true, List.contains_iff_mem] at h1
        simp only [mapEnv, hs, push]
        rcases h1 with (h1a | h1b) | h1c
        · exact hsat.linkOrInert (j₀, p.2) h1a
        · have hrp := hsat.links (j₀, p.2, []) h1b
          simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
          exact .inl hrp.symm
        · exact .inr (hsat.inert j₀ h1c)
    · intro p hp ce' hce'
      have h1 := hfc p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        cases hm_cs : p.2.2.mapM (fun ou => match ou with
          | none => some none
          | some u => match PointClaims.slot t.mapping u with | 0 => none | u' + 1 => some (some u')) with
        | none => rw [hm_cs] at h1; cases h1
        | some cs' =>
          rw [hm_cs] at h1
          obtain ⟨fs, oid, comp, caps, heq, hclen, hopt_len, hvals, hbind, hfr⟩ :=
            hfc_at (j₀, p.2.1, cs') (List.contains_iff_mem.mp h1) ce' hce'
          obtain ⟨hlen_cs, hci_eq⟩ := mapM_handler_slots_eq (e := e) (ρ := ρ) hm_cs
          refine ⟨fs, oid, comp, caps, by simpa [mapEnv, hs, push] using heq, hclen, hlen_cs.trans hopt_len, hvals, ?_, hfr⟩
          intro ci hci
          have hb := hbind ci hci
          have hpair := hci_eq ci
          cases hp1 : p.2.2[ci]? with
          | none =>
            rw [hp1] at hpair
            cases hp2 : cs'[ci]? with
            | none => rw [hp2] at hb; exact False.elim hb
            | some _ => rw [hp2] at hpair; exact False.elim hpair
          | some ou =>
            rw [hp1] at hpair
            cases hp2 : cs'[ci]? with
            | none => rw [hp2] at hb; exact False.elim hb
            | some ou' =>
              rw [hp2] at hb hpair
              cases ou <;> cases ou'
              · exact hb
              · exact False.elim hpair
              · exact False.elim hpair
              · simp only at hb hpair ⊢; rw [hpair]; exact hb

/-- **Single-node soundness on exceptional exit (full)**: supports `throwOnly`
dead-to-return handlers and `FreshClosuresAt` propagation. -/
theorem checkNode_sound_handler_full {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : ConfinedEntry} {owned : List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)} {ownedArr : List Nat}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth ce owned freshCodes useThrowOnly inTys ownedArr freshObj = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsatFull : SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    ((onThrow = true ∨ (node.handler.isSome = true ∧ !(useThrowOnly && !onThrow && match node.handler with | some t => (tbl.at t.label).throwOnly | none => false))) →
      spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAtFull G freshCodes spec onThrow useThrowOnly W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' :=
  checkNode_sound_handler_full_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles hpub he hρ hkS
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    (fun _ _ => rfl) hsatFull hsafe href hraise hsteps hkn

/-- **Single-node soundness on exceptional exit (generalized for masked typing)**. -/
theorem checkNode_sound_handler_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (freshObj := freshObj) = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hnonPure : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      isPureThrow c.context.length node.expression = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    ((onThrow = true ∨ node.handler.isSome = true) → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  obtain ⟨hh, hhand⟩ := checkNode_sound_handler_full_gen (ce := {}) (owned := []) (freshCodes := []) (useThrowOnly := false) (inTys := []) (ownedArr := []) (freshObj := freshObj)
    hchk hwf hcodes hsums hok₀ hρ₀ hroles trivial he hρ hkS hval_lt hnonPure
    (.inr ⟨hsat, freshClosuresAt_empty G _ W₀ _ _ _⟩) hsafe href hraise hsteps hkn
  refine ⟨fun h => hh (h.imp id fun hs => ⟨hs, rfl⟩), fun t ht => ?_⟩
  exact ((hhand t ht).resolve_left (fun h => by cases h.1)).1

/-- **Single-node soundness on exceptional exit** (standard wrapper for callers
with default `ce = {}`, `owned = []`, `freshCodes = []`, `useThrowOnly = false`). -/
theorem checkNode_sound_handler {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {pub : Option (List Nat)} {inWidth : Nat}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) none pub inWidth = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (hpub : ModuleOwnership.PublicEntryHolds pub inWidth ε.env W₀ ε.heap)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    ((onThrow = true ∨ node.handler.isSome = true) → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  obtain ⟨hh, hhand⟩ := checkNode_sound_handler_full (ce := {}) (owned := []) (freshCodes := []) (useThrowOnly := false) (inTys := []) (ownedArr := []) (freshObj := false)
    hchk hwf hcodes hsums hok₀ hρ₀ hroles hpub he hρ hkS (.inr ⟨hsat, freshClosuresAt_empty G _ W₀ _ _ _⟩)
    hsafe href hraise hsteps hkn
  refine ⟨fun h => hh (h.imp id fun hs => ⟨hs, rfl⟩), fun t ht => ?_⟩
  exact ((hhand t ht).resolve_left (fun h => by cases h.1)).1

/-- Soundness of `checkNode` on normal return / normal exit with an optional
externally verified caller-slot `extraSpec` (generalized for masked typing). -/
theorem checkNode_sound_normal_extra_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec (freshObj := freshObj) = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hnonPure : extraSpec = none →
      (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression ∧
      (∀ i, ExpressionEffects.denseWriteSlot G c.context stepK node.expression = some i → ρm i = ρ i) ∧
      (∀ i f, ExpressionEffects.fieldWriteStep G c.context node.expression = some (i, f) → ρm i = ρ i) ∧
      (∀ i δ, ExpressionEffects.elemWriteStep G c.context node.expression = some (i, δ) → ρm i = ρ i))
    (hreadField : extraSpec = none → ∀ f j, node.expression = .readAt (.str f) (.var j) → ρm j = ρ j)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hT_inert : ∀ {mU} {U : WorldT mU} {w}, T mU U w → LocalConfinement.inertTy G c.type = true →
      fieldsOf w = [] ∧ HeapKnowledge.descriptorSpine w = none)
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hextra : ∀ csp, extraSpec = some csp → csp.Holds (WorldPreds.ofWorld s.W) ρ s.h h') :
    spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → (freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
      (freshObj = true → FreshObjectAt ε.heap.length v)) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  cases hes : extraSpec with
  | none =>
    rw [hes] at hchk
    exact checkNode_sound_normal_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS
      hval_lt hscoped (hnonPure hes) (hreadField hes) hsat hT_inert hsafe href hval hsteps hkn
  | some csp =>
    rw [hes] at hchk
    have hc_holds := hextra csp hes
    unfold checkNode at hchk
    simp only [Bool.false_eq_true, Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte] at hchk
    cases hfits : extraFitsSpec spec none 0 (onThrow || node.handler.isSome) (tbl.at l) csp with
    | false => simp [hfits] at hchk
    | true =>
      simp only [hfits, ↓reduceIte, Bool.and_eq_true] at hchk
      obtain ⟨⟨hretOk, hnormOk⟩, _⟩ := hchk
      simp only [extraFitsSpec, Bool.and_eq_true, Bool.not_eq_true'] at hfits
      obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hwfR⟩, hcov⟩, hkeeps⟩ := hfits
      have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len hc_holds.1
      have hsub : ∀ p x, slotSub (tbl.at l) some p = some x → ε.env x = ρ p := by
        intro p x hs
        simp only [slotSub, Option.bind_some, Option.map_eq_some_iff] at hs
        obtain ⟨⟨s', x', q'⟩, hfind, rfl⟩ := hs
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpred
        obtain ⟨rfl, rfl⟩ := hpred
        have hrp := hsat.links (s', x', []) (List.mem_of_find?_eq_some hfind)
        simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
        exact hrp
      have hmod := rolesPreserved_isConfined hok₀ hroles
      have hfld := rolesPreserved_isFieldLoc hok₀ hroles
      have hholds' : spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' := by
        refine spec_compose_spec (wp₂ := WorldPreds.ofWorld s.W) (pub := none) (inWidth := 0) hok₀ hρ₀ s.ok hroles trivial (fun m hm => ⟨hmod m hm, hfld m hm⟩) hsat.spinesExtendPrefix hwf hwfR hcov hkeeps hsat.holds hc_holds.1 fun m hmlt u hu => ?_
        obtain ⟨w, hw, hch⟩ := hc_holds.2 m u hu
        have hle1 := rewriteSpecWith_bnd_le (slotOf := some) (isInertPos := fun _ => false) (csp := csp) s.pos s.adm hok₀ s.ok hroles hmod hρ
          (fun _ _ hs => by cases hs; rfl) (fun _ hf => by cases hf) hsat.freshArr hsat.freshArrNull hsat.freshObj hsat.freshView hsat.freshViewCells
          hsat.modOwned hsat.modOwnedArr hsat.modOwnedView hsat.inert hmlt
        have hle1w := widenNonSpineSpec_bnd_le (wp := WorldPreds.ofWorld s.W)
          (allowAllFields := fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
          (allowFields := specAllowsFields spec)
          (allowViews := specAllowsViews spec)
          (csp := rewriteSpecWith (tbl.at l) some csp) s.ok hρ (fun _ => rfl) (Nat.lt_of_lt_of_le hmlt hsat.holds.1)
        have hle2 : ((widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
            (specAllowsFields spec) (specAllowsViews spec)
            (rewriteSpecWith (tbl.at l) some csp)).bnd (WorldPreds.ofWorld s.W) ρ s.h m).le
            (((widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
            (specAllowsFields spec) (specAllowsViews spec)
            (rewriteSpecWith (tbl.at l) some csp)).renameM
              (if csp.dflt == .keep then slotSubOrInert (tbl.at l) some else slotSub (tbl.at l) some)).bnd (WorldPreds.ofWorld s.W) ε.env s.h m) = true := by
          by_cases hd : csp.dflt == .keep
          · simp only [hd, ↓reduceIte]
            have hsub_oi : ∀ p x, slotSubOrInert (tbl.at l) some p = some x →
                ε.env x = ρ p ∨ (fieldsOf (ρ p) = [] ∧ HeapKnowledge.descriptorSpine (ρ p) = none) := by
              intro p x hs
              simp only [slotSubOrInert, Option.bind_some] at hs
              cases hf1 : (tbl.at l).links.find? (fun e => e.1 == p && e.2.2.isEmpty) with
              | some e =>
                simp only [hf1, Option.map_some, Option.orElse_some, Option.some.injEq] at hs
                subst hs
                have hpred := List.find?_some hf1
                simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpred
                obtain ⟨rfl, hnil⟩ := hpred
                have hrp := hsat.links e (List.mem_of_find?_eq_some hf1)
                rw [hnil] at hrp; simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
                exact .inl hrp
              | none =>
                simp only [hf1, Option.map_none, Option.orElse_none, Option.map_eq_some_iff] at hs
                obtain ⟨⟨sl', x'⟩, hf2, rfl⟩ := hs
                have hpred := List.find?_some hf2
                simp only [beq_iff_eq] at hpred; subst hpred
                rcases hsat.linkOrInert (sl', x') (List.mem_of_find?_eq_some hf2) with heq | hin
                · exact .inl heq.symm
                · exact .inr hin
            exact bnd_renameM_orInert_le
              (spec := widenNonSpineSpec (fun δ => (tbl.at l).spinesExtendPrefix && spec.entries.any fun e => e.1 == .base .allFields && δ.le e.2)
                (specAllowsFields spec) (specAllowsViews spec)
                (rewriteSpecWith (tbl.at l) some csp))
              hsub_oi (beq_iff_eq.mp hd) s.h m
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            exact EffectSpec.bnd_renameM_le (wp := WorldPreds.ofWorld s.W) hsub _ s.h m
        exact ⟨w, hw, hch.mono (change_le_trans_local (change_le_trans_local hle1 hle1w) hle2)⟩
      refine ⟨hholds', fun hret => ⟨fun hfr => ?_, fun hfo => ?_⟩, fun t pushed hmem => ?_⟩
      · rw [hret] at hretOk; simp [hfr] at hretOk
      · rw [hret] at hretOk; simp [hfo, SpecNode.shift] at hretOk
      · have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
        obtain ⟨mU, hmU, U, hWext, _, hokU, hvU⟩ := safe_steps_world hkn s.adm s.ok hsteps hsafe
        have hroots' : RootsOk U (push v ρ) := fun i => by
          cases i with
          | zero => exact hvU
          | succ j => exact RefsOk_mono hWext (RefsOk_trunc hmU (hρ j))
        exact specAt_edge hedge hwf hok₀ hρ₀ hroots' hholds' hlen'
          (shift_links_ok hsat.links)
          (shift_freshSpines_ok hsat.freshSpines)
          (fun _ hj => by cases hj)
          (fun _ hj => by cases hj)
          (shift_freshObj_ok hsat.freshObj)
          (shift_freshObjExact_ok hsat.freshObjExact)
          (fun _ hj => by cases hj)
          (shift_freshView_nil_of_ext hmU hWext s.ok hokU hρ hsat.freshView)
          (fun _ hp => by cases hp)
          (fun _ hp => by cases hp)
          (fun _ hp => by cases hp)
          (shift_modOwned_ok hsat.modOwned)
          (fun _ hj => by cases hj)
          (shift_modOwnedView_of_ext hsat.len hmU hWext s.ok hokU hρ hsat.modOwnedView)
          (shift_modNested_ok hsat.modNested)
          (fun _ hj => by cases hj)
          (shift_modClosure_ok hsat.modClosure)
          (shift_modGetFn_ok hsat.modGetFn)
          (shift_inert_ok hsat.inert)
          (fun h => by cases h)
          (fun h => by cases h)
          (shift_linkOrInert_ok hsat.linkOrInert)

/-- Soundness of `checkNode` on normal return / normal exit with an optional
externally verified caller-slot `extraSpec` (e.g. a polymorphic call site's
`resultSpec`). -/
theorem checkNode_sound_normal_extra {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hextra : ∀ csp, extraSpec = some csp → csp.Holds (WorldPreds.ofWorld s.W) ρ s.h h') :
    spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  obtain ⟨h1, h2, h3⟩ := checkNode_sound_normal_extra_gen (freshObj := false) hchk hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    he.1 (fun _ _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ _ _ => rfl) hsat
    (fun hT hin => inert_fields_view (LocalConfinement.inertTy_sound hin hT))
    hsafe href hval hsteps hkn hextra
  exact ⟨h1, fun hr hf => (h2 hr).1 hf, h3⟩

/-- Soundness of `checkNode` on throw / handler exit with an optional
`extraSpec` (generalized for masked typing). -/
theorem checkNode_sound_handler_extra_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion freshObj : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec (freshObj := freshObj) = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρm s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρm s.h)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hnonPure : extraSpec = none →
      (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false →
      isPureThrow c.context.length node.expression = false →
      instantiate 0 ρm node.expression = instantiate 0 ρ node.expression)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    (onThrow = true ∨ node.handler.isSome = true → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  cases hes : extraSpec with
  | none =>
    rw [hes] at hchk
    exact checkNode_sound_handler_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS
      hval_lt (hnonPure hes) hsat hsafe href hraise hsteps hkn
  | some csp =>
    rw [hes] at hchk
    unfold checkNode at hchk
    simp only [Bool.false_eq_true, Bool.false_and, Bool.not_false, Bool.and_true, ↓reduceIte] at hchk
    cases hfits : extraFitsSpec spec none 0 (onThrow || node.handler.isSome) (tbl.at l) csp with
    | false => simp [hfits] at hchk
    | true =>
      simp only [extraFitsSpec, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hfits
      obtain ⟨hon, hhn⟩ := hfits.1.1.1.1.1
      refine ⟨fun h => ?_, fun t ht => by simp [ht] at hhn⟩
      rcases h with h1 | h2
      · rw [h1] at hon; cases hon
      · rw [h2] at hhn; cases hhn

/-- Soundness of `checkNode` on throw / handler exit with an optional
`extraSpec`: when `extraSpec = some csp`, `extraFitsSpec` requires `!needExc`,
so neither `onThrow` nor a handler can be present. -/
theorem checkNode_sound_handler_extra {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    (onThrow = true ∨ node.handler.isSome = true → spec.Holds (WorldPreds.ofWorld W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' :=
  checkNode_sound_handler_extra_gen (freshObj := false) hchk hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    (fun _ _ _ => rfl) hsat hsafe href hraise hsteps hkn

end Check

/-! ## Untrusted `Table` proposer -/

section Propose
variable {ι : Type} [DecidableEq ι]

def listInterP {α : Type} [BEq α] (a b : List α) : List α :=
  if a.isEmpty || b.isEmpty then [] else a.filter b.contains

def mergeSpecNode (spec : CallEffects.EffectSpec) (a b : SpecNode) : SpecNode :=
  let orFresh :=
    if a.orFresh.isEmpty && b.orFresh.isEmpty &&
        (!specSpinesGrow spec || (a.links.isEmpty && b.links.isEmpty)) then []
    else
      let orFreshA := (a.orFresh ++ (if specSpinesGrow spec then a.links else [])).eraseDups
      let orFreshB := (b.orFresh ++ (if specSpinesGrow spec then b.links else [])).eraseDups
      ((orFreshA.filter fun (j, x, q) => orFreshB.contains (j, x, q) || b.freshArr.contains j) ++
       (orFreshB.filter fun (j, _, _) => a.freshArr.contains j)).eraseDups
  let freshArrInter := listInterP a.freshArr b.freshArr
  let freshArrNull :=
    if a.freshArrNull.isEmpty && b.freshArrNull.isEmpty &&
        (a.freshArr.isEmpty || b.inert.isEmpty) && (b.freshArr.isEmpty || a.inert.isEmpty) then []
    else
      let faA := (a.freshArrNull ++ a.freshArr).eraseDups
      let faB := (b.freshArrNull ++ b.freshArr).eraseDups
      ((faA.filter fun j => (faB.contains j || b.inert.contains j) && !freshArrInter.contains j) ++
       (faB.filter fun j => a.inert.contains j && !freshArrInter.contains j)).eraseDups
  let freshObj :=
    let base := listInterP a.freshObj b.freshObj
    if (a.freshObj.isEmpty || b.inert.isEmpty) && (b.freshObj.isEmpty || a.inert.isEmpty) then base
    else
      let aIn := a.freshObj.filter fun j => b.inert.contains j
      let bIn := b.freshObj.filter fun j => a.inert.contains j
      (base ++ aIn ++ bIn).eraseDups
  let freshView :=
    let base := listInterP a.freshView b.freshView
    if (a.freshView.isEmpty || b.inert.isEmpty) && (b.freshView.isEmpty || a.inert.isEmpty) then base
    else
      let aNil := a.freshView.filter fun p => p.2.isEmpty && b.inert.contains p.1
      let bNil := b.freshView.filter fun p => p.2.isEmpty && a.inert.contains p.1
      (base ++ aNil ++ bNil).eraseDups
  let linksInter := listInterP a.links b.links
  let linkOrInert :=
    let base := listInterP a.linkOrInert b.linkOrInert
    let aFromB := if a.links.isEmpty || b.inert.isEmpty then [] else
      a.links.filterMap fun (j, x, q) => if q.isEmpty && b.inert.contains j then some (j, x) else none
    let bFromA := if b.links.isEmpty || a.inert.isEmpty then [] else
      b.links.filterMap fun (j, x, q) => if q.isEmpty && a.inert.contains j then some (j, x) else none
    let aLoi := if a.linkOrInert.isEmpty || b.inert.isEmpty then [] else
      a.linkOrInert.filter fun p => b.inert.contains p.1
    let bLoi := if b.linkOrInert.isEmpty || a.inert.isEmpty then [] else
      b.linkOrInert.filter fun p => a.inert.contains p.1
    let aLoiLink := if a.linkOrInert.isEmpty || b.links.isEmpty then [] else
      a.linkOrInert.filter fun p => b.links.contains (p.1, p.2, [])
    let bLoiLink := if b.linkOrInert.isEmpty || a.links.isEmpty then [] else
      b.linkOrInert.filter fun p => a.links.contains (p.1, p.2, [])
    let raw := base ++ aFromB ++ bFromA ++ aLoi ++ bLoi ++ aLoiLink ++ bLoiLink
    if raw.isEmpty then [] else raw.eraseDups
  { links := linksInter
    freshSpines := listInterP a.freshSpines b.freshSpines
    freshArr := freshArrInter
    freshArrNull := freshArrNull
    freshObj := freshObj
    freshObjExact := listInterP a.freshObjExact b.freshObjExact
    freshObjArr := listInterP a.freshObjArr b.freshObjArr
    freshView := freshView
    freshViewCells := listInterP a.freshViewCells b.freshViewCells
    orFresh := orFresh
    orFreshCell := listInterP a.orFreshCell b.orFreshCell
    modOwned := listInterP a.modOwned b.modOwned
    modOwnedArr := listInterP a.modOwnedArr b.modOwnedArr
    modOwnedView := listInterP a.modOwnedView b.modOwnedView
    modNested := listInterP a.modNested b.modNested
    modLazy := listInterP a.modLazy b.modLazy
    modClosure := listInterP a.modClosure b.modClosure
    modGetFn := listInterP a.modGetFn b.modGetFn
    inert := listInterP a.inert b.inert
    freshClosures := listInterP a.freshClosures b.freshClosures
    purePrefix := a.purePrefix && b.purePrefix
    spinesExtendPrefix := a.spinesExtendPrefix && b.spinesExtendPrefix
    linkOrInert := linkOrInert }

def mergeHandlerSpecNode (a b : SpecNode) : SpecNode :=
  { links := listInterP a.links b.links
    freshObj := listInterP a.freshObj b.freshObj
    freshObjExact := listInterP a.freshObjExact b.freshObjExact
    freshView := listInterP a.freshView b.freshView
    modOwned := listInterP a.modOwned b.modOwned
    modOwnedView := listInterP a.modOwnedView b.modOwnedView
    modNested := listInterP a.modNested b.modNested
    modClosure := listInterP a.modClosure b.modClosure
    modGetFn := listInterP a.modGetFn b.modGetFn
    inert := listInterP a.inert b.inert
    freshClosures := listInterP a.freshClosures b.freshClosures
    purePrefix := a.purePrefix && b.purePrefix
    spinesExtendPrefix := a.spinesExtendPrefix && b.spinesExtendPrefix
    linkOrInert := listInterP a.linkOrInert b.linkOrInert }

def filterNatSrc (xs : List Nat) (srcIdx : Array Nat) : List Nat :=
  if xs.isEmpty then []
  else Id.run do
    let sz := LocalConfinement.maxNatList xs + 1
    let mut mask := Array.replicate sz false
    for x in xs do
      if x < sz then mask := mask.set! x true
    let dstWidth := srcIdx.size
    let mut out : List Nat := []
    for k in [:dstWidth] do
      let j := dstWidth - 1 - k
      if mask.getD srcIdx[j]! false then
        out := j :: out
    return out

def mapKeyedSrc {α β : Type} (xs : List α) (keyOf : α → Nat) (mk : Nat → α → β) (srcIdx : Array Nat) : List β :=
  if xs.isEmpty then []
  else Id.run do
    let sz := xs.foldl (fun m a => let k := keyOf a; if k > m then k else m) 0 + 1
    let mut buckets : Array (List α) := Array.replicate sz []
    for a in xs do
      let k := keyOf a
      if k < sz then buckets := buckets.set! k (a :: buckets[k]!)
    let dstWidth := srcIdx.size
    let mut out : List β := []
    for k in [:dstWidth] do
      let j := dstWidth - 1 - k
      for a in buckets.getD srcIdx[j]! [] do
        out := mk j a :: out
    return out

def mapOutSpecFast (post : SpecNode) (srcIdx : Array Nat) : SpecNode :=
  let dstWidth := srcIdx.size
  { links := mapKeyedSrc post.links (·.1) (fun j (_, x, q) => (j, x, q)) srcIdx
    freshSpines := filterNatSrc post.freshSpines srcIdx
    freshArr := filterNatSrc post.freshArr srcIdx
    freshArrNull := filterNatSrc post.freshArrNull srcIdx
    freshObj := filterNatSrc post.freshObj srcIdx
    freshObjExact := filterNatSrc post.freshObjExact srcIdx
    freshObjArr := filterNatSrc post.freshObjArr srcIdx
    freshView := mapKeyedSrc post.freshView (·.1) (fun j (_, q) => (j, q)) srcIdx
    freshViewCells := mapKeyedSrc post.freshViewCells (·.1) (fun j (_, q) => (j, q)) srcIdx
    orFresh := mapKeyedSrc post.orFresh (·.1) (fun j (_, x, q) => (j, x, q)) srcIdx
    orFreshCell := mapKeyedSrc post.orFreshCell (·.1) (fun j (_, x, q) => (j, x, q)) srcIdx
    modOwned := filterNatSrc post.modOwned srcIdx
    modOwnedArr := filterNatSrc post.modOwnedArr srcIdx
    modOwnedView := filterNatSrc post.modOwnedView srcIdx
    modNested := filterNatSrc post.modNested srcIdx
    modLazy := filterNatSrc post.modLazy srcIdx
    modClosure := filterNatSrc post.modClosure srcIdx
    modGetFn := if post.modGetFn.isEmpty then [] else
      let slots := List.range dstWidth
      slots.flatMap fun j =>
        let sj := srcIdx[j]!
        slots.filterMap fun r => if post.modGetFn.contains (sj, srcIdx[r]!) then some (j, r) else none
    inert := filterNatSrc post.inert srcIdx
    freshClosures := if post.freshClosures.isEmpty then [] else
      let slots := List.range dstWidth
      slots.flatMap fun j =>
        let sj := srcIdx[j]!
        (post.freshClosures.filter (·.1 == sj)).filterMap fun (_, idx, cs) =>
          match cs.mapM (fun oc => match oc with
            | none => some none
            | some c => (slots.find? fun u => srcIdx[u]! == c).map some) with
          | some cs' => some (j, idx, cs')
          | none => none
    purePrefix := post.purePrefix
    spinesExtendPrefix := post.spinesExtendPrefix
    linkOrInert := mapKeyedSrc post.linkOrInert (·.1) (fun j (_, x) => (j, x)) srcIdx }

def mapOutSpec (post : SpecNode) (pushed : Bool) (m : Mapping) (dstWidth : Nat) : SpecNode :=
  mapOutSpecFast post (LocalConfinement.edgeSrcIndices pushed m dstWidth)

def filterNatHand (xs : List Nat) (rawSlots : Array Nat) : List Nat :=
  if xs.isEmpty then []
  else Id.run do
    let sz := LocalConfinement.maxNatList xs + 1
    let mut mask := Array.replicate sz false
    for x in xs do
      if x < sz then mask := mask.set! x true
    let dstWidth := rawSlots.size
    let mut out : List Nat := []
    for k in [:dstWidth] do
      let j := dstWidth - 1 - k
      match rawSlots[j]! with
      | 0 => pure ()
      | s + 1 => if mask.getD s false then out := j :: out
    return out

def mapKeyedHand {α β : Type} (xs : List α) (keyOf : α → Nat) (mk : Nat → α → β) (rawSlots : Array Nat) : List β :=
  if xs.isEmpty then []
  else Id.run do
    let sz := xs.foldl (fun m a => let k := keyOf a; if k > m then k else m) 0 + 1
    let mut buckets : Array (List α) := Array.replicate sz []
    for a in xs do
      let k := keyOf a
      if k < sz then buckets := buckets.set! k (a :: buckets[k]!)
    let dstWidth := rawSlots.size
    let mut out : List β := []
    for k in [:dstWidth] do
      let j := dstWidth - 1 - k
      match rawSlots[j]! with
      | 0 => pure ()
      | s + 1 =>
        for a in buckets.getD s [] do
          out := mk j a :: out
    return out

def mapHandlerSpecFast (pre : SpecNode) (rawSlots : Array Nat) : SpecNode :=
  let dstWidth := rawSlots.size
  { links := mapKeyedHand pre.links (·.1) (fun j (_, x, q) => (j, x, q)) rawSlots
    freshObj := filterNatHand pre.freshObj rawSlots
    freshObjExact := filterNatHand pre.freshObjExact rawSlots
    freshView := if pre.freshView.isEmpty then [] else
      let emptyKs := pre.freshView.filterMap fun (k, q) => if q.isEmpty then some k else none
      (filterNatHand emptyKs rawSlots).map fun j => (j, [])
    modOwned := filterNatHand pre.modOwned rawSlots
    modOwnedView := filterNatHand pre.modOwnedView rawSlots
    modNested := filterNatHand pre.modNested rawSlots
    modClosure := filterNatHand pre.modClosure rawSlots
    modGetFn := if pre.modGetFn.isEmpty then [] else
      let slots := List.range dstWidth
      slots.flatMap fun j =>
        match rawSlots[j]! with
        | 0 => []
        | k₁ + 1 =>
          slots.filterMap fun r =>
            match rawSlots[r]! with
            | 0 => none
            | k₂ + 1 => if pre.modGetFn.contains (k₁, k₂) then some (j, r) else none
    inert := filterNatHand pre.inert rawSlots
    freshClosures := if pre.freshClosures.isEmpty then [] else
      let slots := List.range dstWidth
      slots.flatMap fun j =>
        match rawSlots[j]! with
        | 0 => []
        | k + 1 =>
          (pre.freshClosures.filter (·.1 == k)).filterMap fun (_, idx, cs) =>
            match cs.mapM (fun oc => match oc with
              | none => some none
              | some c => (slots.find? fun u =>
                  match rawSlots[u]! with | 0 => false | u' + 1 => u' == c).map some) with
            | some cs' => some (j, idx, cs')
            | none => none
    linkOrInert := mapKeyedHand pre.linkOrInert (·.1) (fun j (_, x) => (j, x)) rawSlots }

def mapHandlerSpec (pre : SpecNode) (m : Mapping) (dstWidth : Nat) : SpecNode :=
  mapHandlerSpecFast pre (LocalConfinement.edgeSrcIndices true m dstWidth)

def clauseHeadTag : PositiveNormalization.Clause (Ty ι) → Nat
  | .top | .source => 0
  | .str | .strLit _ => 1
  | .num | .numLit _ => 2
  | .bool | .boolLit _ => 3
  | .nul => 4
  | .undef => 5
  | .bigint => 6
  | .symbol => 7
  | .arrs _ _ | .ctors .. => 8
  | .callable .. => 9
  | .refs f _ _ _ _ _ _ | .dict f _ _ _ _ _ _ _ _ =>
    if f.any (·.1 == arraySpineKey) then 10 else 11
  | _ => 0

def termHeadTags (G : NormalGraph ι) (c : PointClaim ι) : Tm → List Nat
  | .str _ => [1]
  | .num _ => [2]
  | .tru | .fls => [3]
  | .nul => [4]
  | .undef => [5]
  | .bigint _ => [6]
  | .sym _ => [7]
  | .var j => match c.context[j]? with
    | some A => (expand G A).map clauseHeadTag
    | none => [0]
  | _ => [0]

def headTagsCompat (a p : List Nat) : Bool :=
  a.isEmpty || p.isEmpty || a.any (· == 0) || p.any (· == 0) ||
  a.any fun t =>
    p.contains t ||
    (t == 9 && (p.contains 8 || p.contains 11)) ||
    (p.contains 9 && (t == 8 || t == 11))

/-- Collect candidate call effects from the callee type of `t` in `c.context`,
filtering fixed overloads by argument count and clause head compatibility.
Untrusted: `checkNode` checks the actual selected effect. -/
def callCandidateEffects (G : NormalGraph ι) (c : PointClaim ι) (t : Tm) : List CallEffects.Effect :=
  let args : List Tm := match t with
    | .invoke _ _ xs => xs
    | .construct _ xs => xs
    | _ => []
  let argTags : List (List Nat) := args.map (termHeadTags G c)
  let argsCompat (params : List (Ty ι)) : Bool :=
    params.length == argTags.length &&
    (argTags.zip params).all fun (atags, pty) =>
      headTagsCompat atags ((expand G pty).map clauseHeadTag)
  let filterFixed {α : Type} (getArgs : α → List (Ty ι)) (getEff : α → CallEffects.Effect)
      (xs : List α) : List CallEffects.Effect :=
    let compat := xs.filter fun x => argsCompat (getArgs x)
    let chosen := if !compat.isEmpty then compat
      else
        let arity := xs.filter fun x => (getArgs x).length == args.length
        if !arity.isEmpty then arity else xs
    chosen.map getEff
  let filterRest {α : Type} (getFixed : α → List (Ty ι)) (getEff : α → CallEffects.Effect)
      (xs : List α) : List CallEffects.Effect :=
    let compat := xs.filter fun x =>
      let fp := getFixed x
      fp.length ≤ argTags.length &&
      (argTags.zip fp).all fun (atags, pty) => headTagsCompat atags ((expand G pty).map clauseHeadTag)
    let chosen := if !compat.isEmpty then compat else xs
    chosen.map getEff
  let effectsOfTy (F : Ty ι) : List CallEffects.Effect :=
    (expand G F).flatMap fun cl => match cl with
      | .arrs a v =>
        let fa := filterFixed (·.arguments) (·.effect) a
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) v
      | .ctors a v .. =>
        let fa := filterFixed (·.arguments) (·.effect) a
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) v
      | .callable _ _ a v _ =>
        let fa := filterFixed (·.arguments) (·.effect) a
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) v
      | _ => []
  let fromClause (k : PropKey) (cl : PositiveNormalization.Clause (Ty ι)) : List CallEffects.Effect :=
    let fromMethods (ms : List (MethodMembers.Sig (Ty ι))) : List CallEffects.Effect :=
      (ms.filter (·.key == k)).flatMap fun m =>
        let fa := filterFixed (·.arguments) (·.effect) m.calls
        if !fa.isEmpty then fa else filterRest (·.arguments.1) (·.effect) m.rests
    let fromViews (vs : List (PropKey × Ty ι)) : List CallEffects.Effect :=
      (vs.filter (·.1 == k)).flatMap fun (_, vty) => effectsOfTy vty
    let fromStored (fs : List (PropKey × StorageRole × Ty ι)) : List CallEffects.Effect :=
      (fs.filter (·.1 == k)).flatMap fun (_, _, vty) => effectsOfTy vty
    match cl with
    | .refs f r v _ ms _ _ => fromMethods ms ++ fromViews v ++ fromStored f ++ r.flatMap fromStored
    | .dict f r v _ _ ms _ _ _ => fromMethods ms ++ fromViews v ++ fromStored f ++ r.flatMap fromStored
    | .callable f r _ _ ms => fromMethods ms ++ fromStored f ++ r.flatMap fromStored
    | _ => []
  let effectsOfField (objTy : Ty ι) (k : PropKey) : List CallEffects.Effect :=
    (expand G objTy).flatMap fun cl =>
      let own := fromClause k cl
      let proto := match cl with
        | .refs _ _ v _ _ _ _ | .dict _ _ v _ _ _ _ _ _ =>
          (v.filter (·.1 == CallArguments.protoField)).flatMap fun (_, pty) =>
            (expand G pty).flatMap (fromClause k)
        | _ => []
      own ++ proto
  let effs : List CallEffects.Effect := match t with
    | .invoke (.var fi) _ _ => match c.context[fi]? with | some F => effectsOfTy F | none => []
    | .construct (.var fi) _ => match c.context[fi]? with | some F => effectsOfTy F | none => []
    | .invoke (.readAt k (.var obj)) _ _ => match c.context[obj]? with | some O => effectsOfField O k | none => []
    | _ => []
  effs.eraseDups

/-- Precomputed per-node classification for `proposeTable` so `expand G` runs at
most once per node rather than once per fixed-point iteration. -/
inductive NodeHint
  | skip
  | pure (fieldReadOk resInert : Bool)
  | pureThrow
  | fieldWrite (extOk keepsC keepsF : Bool)
  | elemWrite (extOk withinOk keepsF : Bool)
  | call (resInert : Bool) (effs : List CallEffects.Effect)

def classifyNode (G : NormalGraph ι) (skip : Bool) (c : PointClaim ι) (node : Node) : NodeHint :=
  if skip then .skip
  else
    let width := c.context.length
    let t := node.expression
    let resInert := LocalConfinement.inertTy G c.type
    if Purity.inspectTerm t && ProgramCertificates.checkScope width t then
      let fieldReadOk := match t with
        | .readAt (.str f) (.var j) =>
          match c.context[j]? with
          | some A => G.plainTy A && HeapExpressionRules.fieldOperand (expand G A) (.str f)
          | none => false
        | _ => false
      .pure fieldReadOk resInert
    else if isPureThrow width t then
      .pureThrow
    else if let some (i, f) := ExpressionEffects.fieldWriteStep G c.context t then
      let frame := ExpressionEffects.fieldWriteFrame i f
      let extOk := stepSpinesExtend frame
      let keepsC := extOk && stepKeepsCellKey frame
      let keepsF := stepKeepsFields frame
      .fieldWrite extOk keepsC keepsF
    else if let some (i, δ) := ExpressionEffects.elemWriteStep G c.context t then
      let frame := ExpressionEffects.elemWriteFrame i δ
      let extOk := stepSpinesExtend frame
      let withinOk := stepSpinesWithin frame
      let keepsF := stepKeepsFields frame
      .elemWrite extOk withinOk keepsF
    else
      .call resInert (callCandidateEffects G c t)

def proposeStepHint (G : NormalGraph ι) (spec : CallEffects.EffectSpec) (pub : Option (List Nat)) (inWidth : Nat)
    (ce : ConfinedEntry) (owned : List Nat) (freshCodes : List (CodeEntry ι)) (inTys : List (Ty ι))
    (c : PointClaim ι) (node : Node) (hint : NodeHint) (pre : SpecNode) (ownedArr : List Nat := []) : SpecNode :=
  let width := c.context.length
  let sh := pre.shift
  let t := node.expression
  match hint with
  | .skip =>
    { links := sh.links, freshSpines := sh.freshSpines, freshObj := sh.freshObj,
      freshObjExact := sh.freshObjExact,
      freshView := sh.freshView.filter (·.2.isEmpty),
      modOwned := sh.modOwned, modOwnedView := sh.modOwnedView,
      modNested := sh.modNested, modClosure := sh.modClosure,
      modGetFn := sh.modGetFn, inert := sh.inert, freshClosures := sh.freshClosures,
      linkOrInert := sh.linkOrInert }
  | .pure fieldReadOk resInert =>
    let resIn := if resInert then [0] else []
    let outLinks := match t with
      | .var j => (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .readAt (.str f) (.var j) =>
        if fieldReadOk then
          (pre.links.filter fun (j', x, q) =>
            j' == j && (pre.purePrefix || specKeepsBaseRegion spec pub inWidth (.path x q (.str f)))).map
            fun (_, x, q) => (0, x, q ++ [f])
        else []
      | _ => []
    let outFreshSpines := match t with
      | .var j => if pre.freshSpines.contains j then [0] else []
      | .arrLit _ => [0]
      | _ => []
    let outFreshArr := match t with
      | .var j => if pre.freshArr.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outFreshArrNull := match t with
      | .var j => if pre.freshArrNull.contains j then [0] else []
      | _ => []
    let outFreshObj := match t with
      | .var j => if pre.freshObj.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | _ =>
        if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t ||
           isFreshObjElemRead width pre.freshObjArr t then [0] else []
    let outFreshObjExact := match t with
      | .var j => if pre.freshObjExact.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outFreshObjArr := match t with
      | .var j => if pre.freshObjArr.contains j then [0] else []
      | _ => if isFreshObjArrLitTerm width pre.freshObj pre.inert t then [0] else []
    let outFreshView := match t with
      | .var j => (pre.freshView.filter (·.1 == j)).map fun (_, q) => (0, q)
      | .makeAt .absent ks es => extractFreshObjPaths width pre.freshView ks es
      | .readAt (.str f) (.var j) =>
        if fieldReadOk then
          pre.freshView.filterMap fun (j', q) =>
            if j' == j then match q with | f' :: rest => if f' == f then some (0, rest) else none | [] => none
            else none
        else []
      | _ => []
    let outFreshViewCells := match t with
      | .var j => (pre.freshViewCells.filter (·.1 == j)).map fun (_, q) => (0, q)
      | .makeAt .absent ks es => extractFreshObjPaths width pre.freshViewCells ks es
      | .readAt (.str f) (.var j) =>
        if fieldReadOk then
          pre.freshViewCells.filterMap fun (j', q) =>
            if j' == j then match q with | f' :: rest => if f' == f then some (0, rest) else none | [] => none
            else none
        else []
      | _ => []
    let outOrFresh := match t with
      | .var j =>
        ((pre.orFresh.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)) ++
        (if specSpinesGrow spec then (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q) else [])
      | .readAt k (.var j) =>
        if k == cellKey && j < width then
          (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
        else []
      | _ => []
    let outOrFreshCell := match t with
      | .var j => (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .makeAt .absent [k] [.var u] =>
        if k == cellKey && u < width then
          ((pre.orFresh.filter (·.1 == u)).map fun (_, x, q) => (0, x, q)) ++
          (if specSpinesGrow spec then (pre.links.filter (·.1 == u)).map fun (_, x, q) => (0, x, q) else [])
        else []
      | _ => []
    let outModOwned := match t with
      | .var j => if pre.modOwned.contains j then [0] else []
      | .makeAt .absent _ _ => [0]
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModOwnedArr := match t with
      | .var j => if pre.modOwnedArr.contains j then [0] else []
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModOwnedView := match t with
      | .var j => if pre.modOwnedView.contains j then [0] else []
      | .readAt k (.var j) => if k == cellKey && j < width && pre.modLazy.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outModNested := match t with
      | .var j => if pre.modNested.contains j then [0] else []
      | _ => []
    let outModLazy := match t with
      | .var j => if pre.modLazy.contains j then [0] else []
      | _ => []
    let outModClosure := match t with
      | .var j => if pre.modClosure.contains j then [0] else []
      | _ => []
    let outModGetFn := match t with
      | .var j => (pre.modGetFn.filter (·.1 == j)).map fun (_, r) => (0, r + 1)
      | .readAt k (.var r) => if k == .str "get" && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | .letE (.readAt k (.var r)) (.makeAt (.bound (.var 0) (.var r') []) [] []) =>
        if k == .str "get" && r' == r + 1 && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | _ => []
    let outInert := match t with
      | .var j => if pre.inert.contains j then [0] else resIn
      | _ => if isInertLit t then [0] else resIn
    let outFreshClosures := match t with
      | .var j => (pre.freshClosures.filter (·.1 == j)).map fun (_, idx, cs) => (0, idx, cs.map (Option.map (· + 1)))
      | _ => match matchFreshCode G inTys c.context pre freshCodes t with
        | some (idx, cs) => [(0, idx, cs.map (Option.map (· + 1)))]
        | none => []
    let outLinkOrInert := match t with
      | .var j => (pre.linkOrInert.filter (·.1 == j)).map fun (_, x) => (0, x)
      | _ => []
    { links := if outLinks.isEmpty then sh.links else (outLinks ++ sh.links).eraseDups
      freshSpines := outFreshSpines ++ sh.freshSpines
      freshArr := outFreshArr ++ sh.freshArr
      freshArrNull := outFreshArrNull ++ sh.freshArrNull
      freshObj := outFreshObj ++ sh.freshObj
      freshObjExact := outFreshObjExact ++ sh.freshObjExact
      freshObjArr := outFreshObjArr ++ sh.freshObjArr
      freshView := if outFreshView.isEmpty then sh.freshView else (outFreshView ++ sh.freshView).eraseDups
      freshViewCells := if outFreshViewCells.isEmpty then sh.freshViewCells else (outFreshViewCells ++ sh.freshViewCells).eraseDups
      orFresh := if outOrFresh.isEmpty then sh.orFresh else (outOrFresh ++ sh.orFresh).eraseDups
      orFreshCell := if outOrFreshCell.isEmpty then sh.orFreshCell else (outOrFreshCell ++ sh.orFreshCell).eraseDups
      modOwned := outModOwned ++ sh.modOwned
      modOwnedArr := outModOwnedArr ++ sh.modOwnedArr
      modOwnedView := outModOwnedView ++ sh.modOwnedView
      modNested := outModNested ++ sh.modNested
      modLazy := outModLazy ++ sh.modLazy
      modClosure := outModClosure ++ sh.modClosure
      modGetFn := if outModGetFn.isEmpty then sh.modGetFn else (outModGetFn ++ sh.modGetFn).eraseDups
      inert := outInert ++ sh.inert
      freshClosures := if outFreshClosures.isEmpty then sh.freshClosures else (outFreshClosures ++ sh.freshClosures).eraseDups
      purePrefix := pre.purePrefix
      spinesExtendPrefix := pre.spinesExtendPrefix
      linkOrInert := if outLinkOrInert.isEmpty then sh.linkOrInert else (outLinkOrInert ++ sh.linkOrInert).eraseDups }
  | .pureThrow => sh
  | .fieldWrite extOk keepsC keepsF =>
    if isFreshCellWrite width spec pre t then
      { sh with
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
        modLazy := []
        purePrefix := false }
    else
      let keepsLazy := keepsC || (extOk && match t with
        | .writeAt kw (.var _) (.var u) => kw == cellKey && u < width && pre.modOwnedArr.contains u && pre.modOwnedView.contains u
        | _ => false)
      { links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if extOk then sh.freshArr else []
        freshArrNull := if extOk then sh.freshArrNull else []
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshObjArr := if extOk then sh.freshObjArr else []
        freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
        freshViewCells := if extOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
        orFresh := if extOk then sh.orFresh else []
        orFreshCell := if keepsC then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if extOk then sh.modOwnedArr else []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := if keepsLazy then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := sh.inert
        freshClosures := sh.freshClosures
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert }
  | .elemWrite extOk withinOk keepsF =>
    if isFreshCellWrite width spec pre t then
      { sh with
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
        modLazy := []
        purePrefix := false }
    else
      { links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if withinOk then sh.freshArr else []
        freshArrNull := if withinOk then sh.freshArrNull else []
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshObjArr := []
        freshView := if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty)
        freshViewCells := if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty)) else []
        orFresh := if withinOk then sh.orFresh else []
        orFreshCell := if extOk then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if withinOk then sh.modOwnedArr else []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := if withinOk then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := sh.inert
        freshClosures := sh.freshClosures
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert }
  | .call resInert effs =>
    let resIn := if resInert then [0] else []
    if isFreshCellWrite width spec pre t then
      { sh with
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
        modLazy := []
        purePrefix := false }
    else if isModClosureCall width spec false pre t then
      { links := sh.links
        freshSpines := sh.freshSpines
        freshArr := []
        freshArrNull := []
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshObjArr := []
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := []
        orFresh := []
        orFreshCell := []
        modOwned := 0 :: sh.modOwned
        modOwnedArr := []
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := resIn ++ sh.inert
        freshClosures := sh.freshClosures
        linkOrInert := sh.linkOrInert }
    else if (matchFreshClosureCall G c.context false pre freshCodes t).isSome then
      { links := sh.links
        freshSpines := sh.freshSpines
        freshArr := sh.freshArr
        freshArrNull := sh.freshArrNull
        freshObj := sh.freshObj
        freshObjExact := sh.freshObjExact
        freshObjArr := sh.freshObjArr
        freshView := sh.freshView.filter (·.2.isEmpty)
        freshViewCells := sh.freshViewCells.filter (·.2.isEmpty)
        orFresh := sh.orFresh
        orFreshCell := (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
        modOwned := sh.modOwned
        modOwnedArr := sh.modOwnedArr
        modOwnedView := sh.modOwnedView
        modNested := sh.modNested
        modLazy := []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := resIn ++ sh.inert
        freshClosures := sh.freshClosures
        purePrefix := pre.purePrefix
        spinesExtendPrefix := pre.spinesExtendPrefix
        linkOrInert := sh.linkOrInert }
    else
      let feasible := effs.filter fun e => callFitsSpec spec pub inWidth false pre t e
      let effs' := if feasible.isEmpty then effs else feasible
      let nonempty := !effs'.isEmpty
      let extOk := nonempty && effs'.all fun e => stepSpinesExtend e.schema.normal.frame || e.spec.any specStepSpinesExtend
      let withinOk := nonempty && effs'.all fun e => stepSpinesWithin e.schema.normal.frame e.schema.normal.ensures || e.spec.any specStepSpinesWithin
      let keepsCK := nonempty && effs'.all fun e => stepKeepsCellKey e.schema.normal.frame || e.spec.any specStepKeepsCellKey
      let keepsLazy := withinOk && keepsCK
      let keepsF := nonempty && effs'.all fun e => stepKeepsFields e.schema.normal.frame || e.spec.any specStepKeepsFields
      let keepsAll := nonempty && effs'.all fun e => e.schema.normal.frame.all (·.2 == .keep) || e.spec.any specStepKeepsAll
      let keepsObjArr := keepsAll || (nonempty && effs'.all fun e => isFreshObjAppendCall width pre t e)
      let freshRes := nonempty && effs'.all fun e => e.schema.normal.freshRegionResult
      let freshObj := nonempty && effs'.all fun e => e.schema.normal.freshObjectResult
      let freshObjElem := keepsAll && effs'.any fun e => isFreshObjElemReadCall width pre.freshObjArr t e
      let freshView := nonempty && effs'.all fun e => e.schema.normal.freshBufferResult
      let returnsRecv := nonempty && effs'.all fun e => e.schema.normal.returnsReceiver
      let isNestedGet := match t with
        | .invoke (.var fi) (.var ri) _ => pre.modGetFn.contains (fi, ri)
        | _ => false
      let keptOFC := if withinOk then
          if keepsCK then sh.orFreshCell
          else (pre.orFreshCell.filter fun p => owned.contains p.1).map fun (j, x, q) => (j + 1, x, q)
        else []
      let keptMA := if withinOk then sh.modOwnedArr
        else (pre.links.filter fun p => p.2.2.isEmpty && ce.modOwnedArr.contains p.2.1).map (·.1 + 1)
      let basePost : SpecNode := {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := (if freshRes then [0] else []) ++ (if withinOk then sh.freshArr else (pre.freshArr.filter ownedArr.contains).map (· + 1))
        freshArrNull := if withinOk then sh.freshArrNull else (pre.freshArrNull.filter ownedArr.contains).map (· + 1)
        freshObj := (if freshObj || freshObjElem then [0] else []) ++ sh.freshObj
        freshObjExact := (if freshObj then [0] else []) ++ sh.freshObjExact
        freshObjArr := if keepsObjArr then sh.freshObjArr else []
        freshView := (if freshView then [(0, [])] else []) ++
          (if keepsF then sh.freshView else sh.freshView.filter (·.2.isEmpty))
        freshViewCells := (if freshView then [(0, [])] else []) ++
          (if withinOk then (if keepsF then sh.freshViewCells else sh.freshViewCells.filter (·.2.isEmpty))
           else (pre.freshViewCells.filter fun p => p.2.isEmpty && ownedArr.contains p.1).map fun (j, _) => (j + 1, []))
        orFresh := if withinOk then sh.orFresh else []
        orFreshCell := keptOFC
        modOwned := (if freshObj || isNestedGet then [0] else []) ++ sh.modOwned
        modOwnedArr := (if freshView && freshObj then [0] else []) ++ keptMA
        modOwnedView := (if freshView then [0] else []) ++ sh.modOwnedView
        modNested := sh.modNested
        modLazy := if keepsLazy then sh.modLazy else []
        modClosure := sh.modClosure
        modGetFn := sh.modGetFn
        inert := resIn ++ sh.inert
        freshClosures := sh.freshClosures
        purePrefix := pre.purePrefix && keepsAll
        spinesExtendPrefix := pre.spinesExtendPrefix && extOk
        linkOrInert := sh.linkOrInert }
      if returnsRecv then
        match callPosSlot t 0 with
        | some r => copyReceiverToResult r basePost
        | none => basePost
      else basePost

/-- Compute for each node `l < pArr.size` whether any path from `l` can reach a
`.ret` node. Nodes that cannot reach `.ret` (except `start`) may be marked
`throwOnly` when `onThrow = false`. -/
def computeThrowOnly (pArr : Array Node) (start : Nat) : Array Bool := Id.run do
  let n := pArr.size
  let mut preds : Array (List Nat) := Array.replicate n []
  let mut canRet : Array Bool := Array.replicate n false
  let mut q : Array Nat := #[]
  for l in List.range n do
    match pArr[l]? with
    | some node =>
      let isThrow := match node.expression with | .throw _ => true | _ => false
      if !isThrow then
        if node.continuation matches .ret then
          canRet := canRet.set! l true
          q := q.push l
        for (t, _) in LocalConfinement.normalExits node do
          if t.label < n then
            preds := preds.set! t.label (l :: preds.getD t.label [])
      match node.handler with
      | some t =>
        if t.label < n then
          preds := preds.set! t.label (l :: preds.getD t.label [])
      | none => pure ()
    | none => pure ()
  let mut head : Nat := 0
  while head < q.size do
    let u := q[head]!
    head := head + 1
    for p in preds.getD u [] do
      if !canRet.getD p false then
        canRet := canRet.set! p true
        q := q.push p
  let mut res : Array Bool := Array.replicate n false
  for l in List.range n do
    if l != start && !canRet.getD l false then
      res := res.set! l true
  return res

/-- Propose an untrusted `Table` for checking `spec` on `(P, claims, start)` via
worklist greatest-fixed-point propagation from `start`, seeded with `ce`. -/
def proposeTable (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (spec : CallEffects.EffectSpec) (ce : ConfinedEntry := {})
    (skipNodes : Nat → Bool := fun _ => false)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (confOwned : Nat → List Nat := fun _ => [])
    (freshCodes : List (CodeEntry ι) := [])
    (allowThrowOnly : Bool := false)
    (inTys : List (Ty ι) := [])
    (confOwnedArr : Nat → List Nat := fun _ => []) : Table := Id.run do
  let pArr := P.toArray
  let cArr := claims.toArray
  let n := pArr.size
  let toArr : Array Bool := if allowThrowOnly then computeThrowOnly pArr start else Array.replicate n false
  let mut reached : Array Bool := Array.replicate n false
  let mut nodes : Array SpecNode := Array.replicate n {}
  let mut hints : Array (Option NodeHint) := Array.replicate n none
  let mut inQueue : Array Bool := Array.replicate n false
  let mut queue : Array Nat := #[]
  let mut qHead : Nat := 0
  if start < n then
    let startWidth := match cArr[start]? with | some c => c.context.length | none => 0
    let initLinks := (List.range startWidth).map fun i => (i, i, [])
    reached := reached.set! start true
    nodes := nodes.set! start {
      links := initLinks
      modOwned := ce.modOwned
      modOwnedArr := ce.modOwnedArr
      modOwnedView := ce.modOwnedArr
      modNested := ce.modNested
      modLazy := ce.modLazy
      modClosure := ce.modClosure
      purePrefix := true
      spinesExtendPrefix := true
    }
    inQueue := inQueue.set! start true
    queue := queue.push start
  let widths : Array Nat := cArr.map (·.context.length)
  let edgeSrcs : Array (Array (Nat × Array Nat)) := pArr.map fun node =>
    ((LocalConfinement.normalExits node).filterMap fun (t, pushed) =>
      if t.label < n && !toArr.getD t.label false then
        some (t.label, LocalConfinement.edgeSrcIndices pushed t.mapping (widths.getD t.label 0))
      else none).toArray
  let maxSteps := n * 16 + 64
  for _ in List.range maxSteps do
    if qHead >= queue.size then break
    let l := queue[qHead]!
    qHead := qHead + 1
    inQueue := inQueue.set! l false
    if toArr.getD l false then continue
    match pArr[l]?, cArr[l]? with
    | some node, some cl =>
      let hint := match hints.getD l none with
        | some h => h
        | none =>
          let h := classifyNode G (skipNodes l) cl node
          h
      if (hints.getD l none).isNone then
        hints := hints.set! l (some hint)
      let pre := nodes.getD l {}
      let post := proposeStepHint G spec pub inWidth ce (confOwned l) freshCodes inTys cl node hint pre (confOwnedArr l)
      for (dst, srcIdx) in edgeSrcs.getD l #[] do
        let cand := mapOutSpecFast post srcIdx
        if !reached.getD dst false then
          reached := reached.set! dst true
          nodes := nodes.set! dst cand
          if !inQueue.getD dst false then
            inQueue := inQueue.set! dst true
            queue := queue.push dst
        else
          let old := nodes.getD dst {}
          let merged := mergeSpecNode spec old cand
          if merged != old then
            nodes := nodes.set! dst merged
            if !inQueue.getD dst false then
              inQueue := inQueue.set! dst true
              queue := queue.push dst
      match node.handler with
      | none => pure ()
      | some t =>
        if t.label < n && !toArr.getD t.label false then
          let dstWidth := match cArr[t.label]? with | some dc => dc.context.length | none => 0
          let cand := mapHandlerSpec pre t.mapping dstWidth
          if !reached.getD t.label false then
            reached := reached.set! t.label true
            nodes := nodes.set! t.label cand
            if !inQueue.getD t.label false then
              inQueue := inQueue.set! t.label true
              queue := queue.push t.label
          else
            let old := nodes.getD t.label {}
            let merged := mergeHandlerSpecNode old cand
            if merged != old then
              nodes := nodes.set! t.label merged
              if !inQueue.getD t.label false then
                inQueue := inQueue.set! t.label true
                queue := queue.push t.label
    | _, _ => pure ()
  if allowThrowOnly then
    for l in List.range n do
      if toArr.getD l false then
        nodes := nodes.set! l { throwOnly := true }
  return { nodes }

/-- Untrusted diagnostic explaining why `checkNode` refused label `l`. -/
def diagnoseNode (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (skipNodes : Nat → Bool := fun _ => false)
    (extraSpec : Option CallEffects.EffectSpec := none)
    (pub : Option (List Nat) := none) (inWidth : Nat := 0)
    (ce : ConfinedEntry := {}) (owned : List Nat := [])
    (freshCodes : List (CodeEntry ι) := []) (useThrowOnly : Bool := false)
    (inTys : List (Ty ι) := []) (ownedArr : List Nat := [])
    (freshObj : Bool := false) : String :=
  let pre := tbl.at l
  if useThrowOnly && !onThrow && pre.throwOnly then s!"effect spec at node {l}: throwOnly"
  else
  let handDead := useThrowOnly && !onThrow && match node.handler with
    | some t => (tbl.at t.label).throwOnly
    | none => false
  let needExc := onThrow || (node.handler.isSome && !handDead)
  if skipNodes l then s!"effect spec at node {l}: skip-edge"
  else match extraSpec with
  | some csp =>
    if !extraFitsSpec spec pub inWidth needExc pre csp then s!"effect spec at node {l}: extraSpec"
    else s!"effect spec at node {l}: extra-edge"
  | none =>
    match stepCheck G images codes sums spec needExc c node stepK deriv pre pub inWidth ce owned freshCodes inTys ownedArr with
    | some post =>
      let retOk := match node.continuation with
        | .ret => (!freshRegion || post.freshArr.contains 0) && (!freshObj || post.freshObjExact.contains 0)
        | _ => true
      if !retOk then s!"effect spec at node {l}: freshReturn"
      else s!"effect spec at node {l}: edge"
    | none =>
      let t := node.expression
      if (ExpressionEffects.denseWriteSlot G c.context stepK t).isSome then s!"effect spec at node {l}: denseWrite"
      else if (ExpressionEffects.fieldWriteStep G c.context t).isSome then s!"effect spec at node {l}: fieldWrite"
      else if (ExpressionEffects.elemWriteStep G c.context t).isSome then s!"effect spec at node {l}: elemWrite"
      else match deriv with
      | none => s!"effect spec at node {l}: no-deriv"
      | some d =>
        if !LocalConfinement.derivChecked G images codes sums c node stepK d then s!"effect spec at node {l}: derivChecked"
        else if !ExpressionEffects.selectedOperands d then s!"effect spec at node {l}: selectedOperands"
        else match ExpressionEffects.selectedEffect d with
        | none => s!"effect spec at node {l}: no-selectedEffect"
        | some eff => s!"effect spec at node {l}: callFitsSpec(spec={eff.spec.isSome},frame={eff.schema.normal.frame.length},sExt={pre.spinesExtendPrefix})"

end Propose

end Verification.EffectSpecCheck



