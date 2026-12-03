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
  orFresh : List (Nat × Nat × List String) := []
  orFreshCell : List (Nat × Nat × List String) := []
  modOwned : List Nat := []
  modOwnedArr : List Nat := []
  modNested : List Nat := []
  modLazy : List Nat := []
  modGetFn : List (Nat × Nat) := []
  deriving DecidableEq, Repr, Inhabited

/-- Entry-slot confinement seed for checking a closed `EffectSpec` with
module-private confined state (`@state`). Empty by default. -/
structure ConfinedEntry where
  modOwned : List Nat := []
  modOwnedArr : List Nat := []
  modNested : List Nat := []
  modLazy : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- Semantic satisfaction of a `ConfinedEntry` at entry `(initial, W₀, entry)`.
Holds trivially when all four lists are empty. -/
def ConfinedEntry.Holds (ce : ConfinedEntry) {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) : Prop :=
  (∀ j ∈ ce.modOwned, ConfinedOrFresh initial.length W₀ (entry j)) ∧
  (∀ j ∈ ce.modOwnedArr, ConfinedOrFreshArr initial.length W₀ initial (entry j)) ∧
  (∀ j ∈ ce.modNested, ConfinedNested initial.length W₀ (entry j)) ∧
  (∀ j ∈ ce.modLazy, ConfinedOrFresh initial.length W₀ (entry j) ∧
    ∃ loc, (fieldsOf (entry j)).lookup cellKey = some loc ∧
      ∀ u, initial[loc]? = some u → ConfinedOrFreshArr initial.length W₀ initial u)

theorem ConfinedEntry.holds_empty {n₀ : Nat} (initial : Heap) (W₀ : WorldT n₀) (entry : Env) :
    ({} : ConfinedEntry).Holds initial W₀ entry := by
  simp [ConfinedEntry.Holds]

/-- Shift every entry slot index in `ce` up by `1` (inserting a receiver slot at `0`). -/
def ConfinedEntry.shift1 (ce : ConfinedEntry) : ConfinedEntry :=
  { modOwned := ce.modOwned.map (· + 1)
    modOwnedArr := ce.modOwnedArr.map (· + 1)
    modNested := ce.modNested.map (· + 1)
    modLazy := ce.modLazy.map (· + 1) }

/-- Whether every entry slot index in `ce` is strictly below `n`. -/
def ConfinedEntry.below (ce : ConfinedEntry) (n : Nat) : Bool :=
  ce.modOwned.all (· < n) && ce.modOwnedArr.all (· < n) &&
  ce.modNested.all (· < n) && ce.modLazy.all (· < n)

/-- All module-confined entry slots in `ce`, deduplicated. -/
def ConfinedEntry.allSlots (ce : ConfinedEntry) : List Nat :=
  (ce.modOwned ++ ce.modOwnedArr ++ ce.modNested ++ ce.modLazy).eraseDups

/-- `ConfinedEntry.Holds` depends on the world only through `isConfined`. -/
theorem ConfinedEntry.holds_of_isConfined_eq {ce : ConfinedEntry} {n₁ n₂ : Nat}
    {initial : Heap} {W₁ : WorldT n₁} {W₂ : WorldT n₂} {entry : Env}
    (hc : isConfined W₁ = isConfined W₂) (h : ce.Holds initial W₁ entry) :
    ce.Holds initial W₂ entry := by
  have hcf : ∀ {v}, ConfinedOrFresh initial.length W₁ v → ConfinedOrFresh initial.length W₂ v := by
    intro v hv key l hkl; simpa [hc] using hv key l hkl
  have hcfa : ∀ {v}, ConfinedOrFreshArr initial.length W₁ initial v → ConfinedOrFreshArr initial.length W₂ initial v := by
    intro v hv
    refine ⟨hcf hv.1, fun s hs => by simpa [hc] using hv.2.1 s hs, fun l hl => by simpa [hc] using hv.2.2 l hl⟩
  refine ⟨fun j hj => hcf (h.1 j hj), fun j hj => hcfa (h.2.1 j hj), ?_, ?_⟩
  · intro j hj
    have hn := h.2.2.1 j hj
    refine ⟨hcf hn.1, fun m h1 h2 fn hm hst hv m' h1' h2' args u hm' hst' hvu =>
      hcf (hn.2 m h1 h2 fn hm hst hv m' h1' h2' args u hm' hst' hvu)⟩
  · intro j hj
    obtain ⟨h1, loc, hlk, h2⟩ := h.2.2.2 j hj
    exact ⟨hcf h1, loc, hlk, fun u hu => hcfa (h2 u hu)⟩

/-- Transfer `ConfinedEntry.Holds` past a receiver slot at `0`. -/
theorem ConfinedEntry.holds_of_shift1 {ce : ConfinedEntry} {n₀ m : Nat}
    {initial : Heap} {W₀ : WorldT n₀} {ρ₁ ρ₂ : Env}
    (hbelow : ce.below m = true) (heq : ∀ j < m, ρ₂ j = ρ₁ (j + 1))
    (h : ce.shift1.Holds initial W₀ ρ₁) :
    ce.Holds initial W₀ ρ₂ := by
  simp only [ConfinedEntry.below, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbelow
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hbelow
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [heq j (hb1 j hj)]
    exact h.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb2 j hj)]
    exact h.2.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb3 j hj)]
    exact h.2.2.1 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  · rw [heq j (hb4 j hj)]
    exact h.2.2.2 (j + 1) (List.mem_map.mpr ⟨j, hj, rfl⟩)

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

/-- Whether a concrete step-heap region `r` is provably disjoint from an
entry-heap `EffectRegion` `R` using only role invariants (which `RolesPreserved`
transports from `W₀` to `W`). -/
def disjointBaseCross (r : Region) : EffectRegion → Bool
  | .base b => (r.bound.inter b.bound).isEmpty || r.keysApart b
  | .reach x acc => (EffectRegion.reach x acc).disjointBase r
  | .modState => false

theorem disjointBaseCross_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {modLoc : Nat → Bool} {entry σ : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    {r : Region} {R : EffectRegion} (hwf : R.wf = true)
    (hd : disjointBaseCross r R = true) {l : Nat}
    (hlt₀ : l < initial.length) (hlt : l < h.length)
    (hr : r.mem σ h l = true) (hR : R.mem modLoc entry initial l = true) : False := by
  cases R with
  | base b =>
    simp only [disjointBaseCross, Bool.or_eq_true] at hd
    rcases hd with hbd | hkd
    · obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
      obtain ⟨role₀, hrole₀, hk2⟩ := Region.bound_sound hok₀ hρ₀ b hlt₀ hR
      have hrole' := hroles l role₀ hrole₀
      rw [hrole'] at hrole; cases hrole
      have := KindSet.inter_isEmpty hbd hk1
      rw [hk2] at this; cases this
    · unfold Region.keysApart at hkd
      split at hkd
      · rename_i a c ha hc
        obtain ⟨role, hrole, hk1⟩ := Region.key_sound hok hσ r ha hr
        obtain ⟨role₀, hrole₀, hk2⟩ := Region.key_sound hok₀ hρ₀ b hc hR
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

private theorem normalizeEffectRegion_mem (modLoc : Nat → Bool) (ρ : Env) (h : Heap) (R : EffectRegion) (l : Nat) :
    (normalizeEffectRegion R).mem modLoc ρ h l = R.mem modLoc ρ h l := by
  cases R with
  | base r => exact normalizeRegion_mem ρ h r l
  | reach _ _ | modState => rfl

/-- Whether an entry-heap region `r` at change `δ` is permitted by `spec`. -/
def entryRegionFitsSpec (spec : CallEffects.EffectSpec) (r : Region) (δ : Change) : Bool :=
  δ == .keep ||
  spec.entries.any (fun e => δ.le e.2 && EffectRegion.sub (.base (normalizeRegion r)) (normalizeEffectRegion e.1)) ||
  (δ.le spec.dflt && spec.entries.all fun e => δ.le e.2 || e.1.disjointBase r)

theorem entryRegionFitsSpec_sound {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {modLoc : Nat → Bool} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {spec : CallEffects.EffectSpec} (hwf : spec.wf = true)
    {r : Region} {δ : Change} (hfit : entryRegionFitsSpec spec r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : r.mem entry initial l = true) :
    δ.le (spec.bnd modLoc entry initial l) = true := by
  simp only [entryRegionFitsSpec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.any_eq_true] at hfit
  rcases hfit with (rfl | ⟨e₀, he₀, hle₀, hsub₀⟩) | ⟨hdflt, hall⟩
  · cases spec.bnd modLoc entry initial l <;> rfl
  · have hmn : (EffectRegion.base (normalizeRegion r)).mem modLoc entry initial l = true := by
      simpa [EffectRegion.mem, normalizeRegion_mem] using hm
    have hme₀ : e₀.1.mem modLoc entry initial l = true := by
      rw [← normalizeEffectRegion_mem]
      exact EffectRegion.sub_sound (intrinsicClasses_ok hok₀ hρ₀) hsub₀ hlt₀ hmn
    have hmem_c : e₀.2 ∈ spec.cov modLoc entry initial l :=
      List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, hme₀⟩, rfl⟩
    unfold EffectSpec.bnd
    cases hc : spec.cov modLoc entry initial l with
    | nil => rw [hc] at hmem_c; cases hmem_c
    | cons x xs =>
      rw [hc] at hmem_c
      exact change_le_trans_local hle₀ (maxChanges_ge_mem hmem_c)
  · have hcov : ∀ c ∈ spec.cov modLoc entry initial l, δ.le c = true := by
      intro c hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem modLoc entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := List.all_eq_true.mp hall (R, c) he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · have hwfE : R.wf = true := List.all_eq_true.mp hwf (R, c) he
        exact False.elim (EffectRegion.disjointBase_sound hok₀ hρ₀ hρ₀ hwfE hdisj hlt₀ hm hme)
    unfold EffectSpec.bnd
    cases hc : spec.cov modLoc entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hx : δ.le x = true := hcov x (by rw [hc]; exact .head _)
      exact change_le_trans_local hx (maxChanges_ge_mem (cs := x :: xs) (.head _))

/-- Whether a step-heap region `r` at change `δ` fits inside `spec`, either by
cross-world role disjointness against `spec.dflt` or by rebasing `r` via `ev`
into entry-heap regions covered by `spec`. -/
def stepRegionFitsSpec (spec : CallEffects.EffectSpec) (ev : RebaseEvidence)
    (r : Region) (δ : Change) : Bool :=
  δ == .keep ||
  (δ.le spec.dflt && spec.entries.all fun e => δ.le e.2 || disjointBaseCross r e.1) ||
  (rebase ev r).all fun r' => entryRegionFitsSpec spec r' δ

def stepFrameFitsSpec (spec : CallEffects.EffectSpec) (ev : RebaseEvidence) (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => stepRegionFitsSpec spec ev r δ

/-- Pointwise bound entailment for `stepRegionFitsSpec`. -/
theorem stepRegionFitsSpec_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {modLoc : Nat → Bool} {entry σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {r : Region} {δ : Change}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    (hwf : spec.wf = true)
    (hprior : spec.Holds modLoc entry initial h)
    (hreb : RebaseOk ev σ entry initial h)
    (hrf : stepRegionFitsSpec spec ev r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) :
    δ.le (spec.bnd modLoc entry initial l) = true := by
  have hlt : l < h.length := Nat.lt_of_lt_of_le hlt₀ hprior.1
  obtain ⟨v, hv⟩ : ∃ v, initial[l]? = some v := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
  obtain ⟨u, hu⟩ : ∃ u, h[l]? = some u := ⟨h[l]'hlt, List.getElem?_eq_getElem hlt⟩
  simp only [stepRegionFitsSpec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrf
  rcases hrf with (rfl | ⟨hdflt, hall⟩) | hrebs
  · cases spec.bnd modLoc entry initial l <;> rfl
  · have hcov : ∀ c ∈ spec.cov modLoc entry initial l, δ.le c = true := by
      intro c hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem modLoc entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := List.all_eq_true.mp hall (R, c) he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · have hwfE : R.wf = true := List.all_eq_true.mp hwf (R, c) he
        exact False.elim (disjointBaseCross_sound hok₀ hρ₀ hok hσ hroles hwfE hdisj hlt₀ hlt hrm hme)
    unfold EffectSpec.bnd
    cases hc : spec.cov modLoc entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hx : δ.le x = true := hcov x (by rw [hc]; exact .head _)
      exact change_le_trans_local hx (maxChanges_ge_mem (cs := x :: xs) (.head _))
  · by_cases hany : spec.bnd modLoc entry initial l = .any
    · rw [hany]; cases δ <;> rfl
    · have hcat_eq : contentsCategory u = contentsCategory v := by
        obtain ⟨u', hu', hbu⟩ := hprior.2 l v hv
        rw [hu] at hu'; cases hu'
        cases hb : spec.bnd modLoc entry initial l with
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
      -- Now show `∃ r' ∈ rebase ev r, r'.mem entry initial l = true`!
      have hex : ∃ r' ∈ rebase ev r, r'.mem entry initial l = true := by
          cases r with
          | cls c => exact ⟨.cls c, by simp [rebase], hcls_at c (by simpa [Region.mem] using hrm)⟩
          | viewBuffer _ _ => exact ⟨.cls .views, by simp [rebase], by simpa [Region.cats] using hcats_at⟩
          | all => exact ⟨.all, by simp [rebase], by simpa [Region.mem] using hlt₀⟩
          | allFields =>
            cases hsp : ev.spinesExtendOnly with
            | false =>
              exact ⟨.cls .values, by simp [rebase, hsp], by simpa [Region.cats] using hcats_at⟩
            | true =>
              refine ⟨.allFields, by simp [rebase, hsp], ?_⟩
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
                refine ⟨.allFields, by simp [rebase, hfp, hw.1.1, hw.1.2, hw.2], ?_⟩
                simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                simpa [Region.mem, hv, Selector.selects_values] using hcv
              · simp only [Bool.not_eq_true] at hw
                cases he : ev.path s [] with
                | some xq =>
                  obtain ⟨x, q⟩ := xq
                  refine ⟨.path x q k, by simp [rebase, hfp, hw, he], ?_⟩
                  simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                  simpa [Region.mem] using hrm
                | none =>
                  by_cases hka : k == arraySpineKey
                  · have hkeq : k = arraySpineKey := beq_iff_eq.mp hka
                    cases ho : ev.orFreshPath s with
                    | none =>
                      exact ⟨.cls (keyClass k), by simp [rebase, hfp, hw, he, hka, ho], by simpa [Region.cats] using hcats_at⟩
                    | some xq =>
                      obtain ⟨x, q⟩ := xq
                      rcases hreb.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
                      · refine ⟨.path x q k, by simp [rebase, hfp, hw, he, hka, ho], ?_⟩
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
                      refine ⟨.allFields, by simp [rebase, hfp, he, hkf, ha], ?_⟩
                      simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                      simpa [Region.mem, hv, Selector.selects_values] using hcv
                    | false =>
                      exact ⟨.cls (keyClass k), by simp [rebase, hfp, he, hkf, ha], by simpa [Region.cats] using hcats_at⟩
          | fields s =>
            by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.fields s)) = true
            · simp only [Bool.and_eq_true] at hw
              have hns := hreb.nonSpineField hw.1 (.fields s) l rfl hrm hlt₀
              refine ⟨.allFields, by simp [rebase, hw.1, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s [] with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.pathFields x q, by simp [rebase, hw, he], ?_⟩
                simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                simpa [Region.mem] using hrm
              | none =>
                cases ha : ev.allFieldsOk with
                | true =>
                  have hns := hreb.nonSpineField ha (.fields s) l rfl hrm hlt₀
                  refine ⟨.allFields, by simp [rebase, he, ha], ?_⟩
                  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                  simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
                | false =>
                  exact ⟨.cls .values, by simp [rebase, he, ha], by simpa [Region.cats] using hcats_at⟩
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
              refine ⟨.allFields, by simp [rebase, hfp, hw.1.1, hw.1.2, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.mem, hv, Selector.selects_values] using hcv
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.path x q k, by simp [rebase, hfp, hw, he], ?_⟩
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
                    exact ⟨.cls (keyClass arraySpineKey), by simp [rebase, hfp, he, ho], by simpa [Region.cats] using hcats_at⟩
                  | some xq =>
                    obtain ⟨x, q⟩ := xq
                    rcases hreb.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
                    · refine ⟨.path x q arraySpineKey, by simp [rebase, hfp, he, ho], ?_⟩
                      simp only [Region.mem, hrp]; simpa [Region.mem, HeapKnowledge.readPath] using hrm
                    · have := hfsp l (by simpa [Region.mem, HeapKnowledge.readPath] using hrm); omega
                · have hpf : (p.isEmpty && (k == arraySpineKey)) = false := Bool.eq_false_iff.mpr hpka
                  by_cases ha : (k != arraySpineKey && ev.allFieldsOk) = true
                  · simp only [Bool.and_eq_true, bne_iff_ne] at ha
                    have hns := hreb.nonSpineField ha.2 (.path s p k) l (by simp [Region.isNonSpineField, ha.1]) hrm hlt₀
                    have hcv : (Region.cls .values).mem entry initial l = true := by
                      have hcats : (Region.path s p k).cats = .values := by simp [Region.cats, keyClass, ha.1]
                      rwa [hcats] at hcats_at
                    refine ⟨.allFields, by simp [rebase, hfp, he, hpf, ha.1, ha.2], ?_⟩
                    simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                    simpa [Region.mem, hv, Selector.selects_values] using hcv
                  · simp only [Bool.not_eq_true] at ha
                    exact ⟨.cls (keyClass k), by simp [rebase, hfp, he, hpf, ha], by simpa [Region.cats] using hcats_at⟩
          | pathFields s p =>
            by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.pathFields s p)) = true
            · simp only [Bool.and_eq_true] at hw
              have hns := hreb.nonSpineField hw.1 (.pathFields s p) l rfl hrm hlt₀
              refine ⟨.allFields, by simp [rebase, hw.1, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.pathFields x q, by simp [rebase, hw, he], ?_⟩
                simp only [Region.mem] at hrm ⊢
                split at hrm
                · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
                · cases hrm
              | none =>
                cases ha : ev.allFieldsOk with
                | true =>
                  have hns := hreb.nonSpineField ha (.pathFields s p) l rfl hrm hlt₀
                  refine ⟨.allFields, by simp [rebase, he, ha], ?_⟩
                  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                  simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
                | false =>
                  exact ⟨.cls .values, by simp [rebase, he, ha], by simpa [Region.cats] using hcats_at⟩
          | cells s =>
            by_cases hfc : ev.freshCells s [] = true
            · have := hreb.freshCells s [] hfc (σ s) rfl l (by simpa [Region.mem] using hrm); omega
            · simp only [Bool.not_eq_true] at hfc
              cases he : ev.path s [] with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                cases hcf : ev.cellsFrom s [] with
                | true =>
                  refine ⟨.pathCells x q, by simp [rebase, hfc, he, hcf], ?_⟩
                  have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem] using hrm
                  have hcf' := hreb.cellsFrom s [] hcf (σ s) rfl l hmemc hlt₀
                  simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                  exact decide_eq_true hcf'
                | false =>
                  exact ⟨.cls .values, by simp [rebase, hfc, he, hcf], by simpa [Region.cats] using hcats_at⟩
              | none =>
                cases ho : ev.orFreshPath s with
                | none =>
                  exact ⟨.cls .values, by simp [rebase, hfc, he, ho], by simpa [Region.cats] using hcats_at⟩
                | some xq =>
                  obtain ⟨x, q⟩ := xq
                  have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem] using hrm
                  rcases hreb.orFreshPath s x q ho with ⟨hrp, hcf'⟩ | ⟨-, hfc'⟩
                  · refine ⟨.pathCells x q, by simp [rebase, hfc, he, ho], ?_⟩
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
                  refine ⟨.pathCells x q, by simp [rebase, hfc, he, hcf], ?_⟩
                  simp only [Region.mem] at hrm ⊢
                  split at hrm
                  · rename_i v0 hv0
                    rw [hreb.path he hv0]
                    exact decide_eq_true (hreb.cellsFrom s p hcf v0 hv0 l (by simpa using hrm) hlt₀)
                  · cases hrm
                | false =>
                  exact ⟨.cls .values, by simp [rebase, hfc, he, hcf], by simpa [Region.cats] using hcats_at⟩
              | none =>
                cases hp0 : p.isEmpty with
                | true =>
                  have hp_nil : p = [] := List.isEmpty_iff.mp hp0
                  subst hp_nil
                  cases ho : ev.orFreshPath s with
                  | none =>
                    exact ⟨.cls .values, by simp [rebase, hfc, he, ho], by simpa [Region.cats] using hcats_at⟩
                  | some xq =>
                    obtain ⟨x, q⟩ := xq
                    have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem, HeapKnowledge.readPath] using hrm
                    rcases hreb.orFreshPath s x q ho with ⟨hrp, hcf'⟩ | ⟨-, hfc'⟩
                    · refine ⟨.pathCells x q, by simp [rebase, hfc, he, ho], ?_⟩
                      simp only [Region.mem, hrp]
                      exact decide_eq_true (hcf' l hmemc hlt₀)
                    · have := hfc' l hmemc; omega
                | false =>
                  exact ⟨.cls .values, by simp [rebase, hfc, he, hp0], by simpa [Region.cats] using hcats_at⟩
          | spine s p =>
            cases he : ev.path s p with
            | some xq =>
              obtain ⟨x, q⟩ := xq
              refine ⟨.spine x q, by simp [rebase, he], ?_⟩
              simp only [Region.mem] at hrm ⊢
              split at hrm
              · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
              · cases hrm
            | none =>
              exact ⟨.cls .spines, by simp [rebase, he], by simpa [Region.cats] using hcats_at⟩
          | elemSpines s p =>
            exact ⟨.cls .arrays, by simp [rebase], by simpa [Region.cats] using hcats_at⟩
      obtain ⟨r', hr'm, hr'mem⟩ := hex
      exact entryRegionFitsSpec_sound hok₀ hρ₀ hwf (List.all_eq_true.mp hrebs r' hr'm) hlt₀ hr'mem

/-- **Soundness of `stepFrameFitsSpec`**: if `spec.Holds modLoc entry initial h` and a
step satisfies `Post Φ σ h h'` with valid rebasing evidence `ev` and preserved
roles `RolesPreserved W₀ W`, then `spec.Holds modLoc entry initial h'`. -/
theorem stepFrameFitsSpec_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h h' : Heap} {modLoc : Nat → Bool} {entry σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {Φ : Footprint}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    (hwf : spec.wf = true)
    (hprior : spec.Holds modLoc entry initial h)
    (hstep : Post Φ σ h h')
    (hreb : RebaseOk ev σ entry initial h)
    (hfit : stepFrameFitsSpec spec ev Φ = true) :
    spec.Holds modLoc entry initial h' :=
  EffectSpec.compose_step hprior hstep fun ⟨r, δ⟩ hmem _ hlt₀ hrm =>
    stepRegionFitsSpec_le hok₀ hρ₀ hok hσ hroles hwf hprior hreb (List.all_eq_true.mp hfit (r, δ) hmem) hlt₀ hrm

/-- Whether `spec` has a `.modState` entry permitting change `δ`. -/
def specAllowsModState (spec : CallEffects.EffectSpec) (δ : Change) : Bool :=
  spec.entries.any fun (R, c) => R == .modState && δ.le c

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
  | _ => false

/-- Whether every entry of `Φ` fits `spec` either via `stepRegionFitsMod`
(module-confined / fresh target covered by `.modState`) or via
`stepRegionFitsSpec`. -/
def stepFrameFitsSpecMod (spec : CallEffects.EffectSpec) (ev : RebaseEvidence)
    (slotOf : Nat → Option Nat) (pre : SpecNode) (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => stepRegionFitsMod spec slotOf pre r δ || stepRegionFitsSpec spec ev r δ

private theorem option_any_eq_true {α : Type} {o : Option α} {p : α → Bool}
    (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem stepRegionFitsMod_le {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap}
    {entry ρ σ : Env} {spec : CallEffects.EffectSpec} {slotOf : Nat → Option Nat}
    {pre : SpecNode} {r : Region} {δ : Change}
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hfit : stepRegionFitsMod spec slotOf pre r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hrm : r.mem σ h l = true) :
    δ.le (spec.bnd (isConfined W₀) entry initial l) = true := by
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
    | _ => cases hreg
  exact effectSpec_bnd_ge_of_modState hmemE hle hconf

theorem stepFrameFitsSpecMod_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h h' : Heap} {entry ρ σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {slotOf : Nat → Option Nat} {pre : SpecNode} {Φ : Footprint}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    (hwf : spec.wf = true)
    (hprior : spec.Holds (isConfined W₀) entry initial h)
    (hstep : Post Φ σ h h')
    (hreb : RebaseOk ev σ entry initial h)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    (hfit : stepFrameFitsSpecMod spec ev slotOf pre Φ = true) :
    spec.Holds (isConfined W₀) entry initial h' :=
  EffectSpec.compose_step hprior hstep fun ⟨r, δ⟩ hmem _ hlt₀ hrm => by
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hfit (r, δ) hmem) with hm | hs
    · exact stepRegionFitsMod_le hslot hmo hma hm hlt₀ hrm
    · exact stepRegionFitsSpec_le hok₀ hρ₀ hok hσ hroles hwf hprior hreb hs hlt₀ hrm

/-! ## Spine-growth and preservation helpers -/

/-- Whether `spec` guarantees every array and view spine in the entry heap
changes at most by `grow`, establishing `CellsFrom initial h v` for entry
paths. -/
def specSpinesGrow (spec : CallEffects.EffectSpec) : Bool :=
  spec.dflt.le .grow &&
  spec.entries.all fun (R, δ) =>
    δ.le .grow || (!R.bound.arraySpine && !R.bound.viewSpine)

theorem cellsFrom_of_specSpinesGrow {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {modLoc : Nat → Bool} {entry : Env}
    {spec : CallEffects.EffectSpec} (hsg : specSpinesGrow spec = true)
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwf : spec.wf = true) (hholds : spec.Holds modLoc entry initial h)
    {v : Tm} (hv : RefsOk W₀ v) :
    CellsFrom initial h v := by
  simp only [specSpinesGrow, Bool.and_eq_true, List.all_eq_true] at hsg
  obtain ⟨hdflt, hentries⟩ := hsg
  have hgrow_loc : ∀ s, s < initial.length →
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m buf, roleAt W₀ s = some ⟨.spine (.view f m buf), o⟩) →
      (spec.bnd modLoc entry initial s).le .grow = true := by
    intro s hs hsp
    have hcov : ∀ e ∈ spec.entries, e.1.mem modLoc entry initial s = true → e.2.le .grow = true := by
      intro e he hme
      have h1 := hentries e he
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hle | ⟨hna, hnv⟩
      · exact hle
      · cases hr : e.1 with
        | base r =>
          obtain ⟨role, hrole, hbd⟩ := Region.bound_sound hok₀ hρ₀ r hs (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, buf, hv'⟩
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
          rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, buf, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hna
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hnv
            simp only [Role.kind, BaseRole.kind, KindSet.contains] at hbd
            rw [hnv] at hbd; cases hbd
        | modState =>
          simp only [EffectRegion.bound, hr, KindSet.all] at hna
          cases hna
    unfold EffectSpec.bnd
    cases hf : spec.cov modLoc entry initial s with
    | nil => exact hdflt
    | cons x xs =>
      apply maxChanges_le_of_all
      intro c hc
      have hmem : c ∈ spec.cov modLoc entry initial s := by rw [hf]; exact hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem modLoc entry initial s = true := by
        simpa [EffectSpec.cov] using hmem
      exact hcov (R, c) he hme
  intro c hc hlt
  have check_spine : ∀ {s : Nat},
      ((∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩) ∨ ∃ o f m buf, roleAt W₀ s = some ⟨.spine (.view f m buf), o⟩) →
      some c ∈ entriesAt h (some s) → some c ∈ entriesAt initial (some s) := by
    intro s hsp hch
    have hltS : s < initial.length := by
      have hlenW : (entries W₀).length = initial.length := by
        have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, buf, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, initial[s]? = some w₀ := ⟨initial[s]'hltS, List.getElem?_eq_getElem hltS⟩
    obtain ⟨w', hw', hch0⟩ := hholds.2 s w₀ hw₀
    have hle := hgrow_loc s hltS hsp
    have hgrow := hch0.mono hle
    simp only [entriesAt, hw₀, hw', Option.bind_some] at hch ⊢
    rcases hgrow with rfl | ⟨xs, ys, rfl, rfl, -, hcells, -⟩ | ⟨-, hna, -⟩ | ⟨f, buf, cs, cs', rfl, rfl, -, hview⟩
    · exact hch
    · simp only [spineEntries, Option.getD_some] at hch ⊢
      rcases hcells c hch with h1 | h2
      · exact h1
      · omega
    · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, buf, hv'⟩
      · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok₀.2 s ⟨.spine .array, o⟩ ha
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
      · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok₀.2 s ⟨.spine (.view f m buf), o⟩ hv'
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
          obtain ⟨buf, ov, hov⟩ := hsr.2
          exact check_spine (.inr ⟨ov, f, m, buf, hov⟩) hc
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

theorem freshCells_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hf : FreshCells b h v) :
    FreshCells b h' v := by
  have check : ∀ {s : Nat},
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m buf, roleAt W s = some ⟨.spine (.view f m buf), o⟩) →
      (∀ c, some c ∈ entriesAt h (some s) → b ≤ c) →
      ∀ c, some c ∈ entriesAt h' (some s) → b ≤ c := by
    intro s hsp hold c hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, buf, hv'⟩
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
        · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, buf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m buf), o⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
        · simp only [spineEntries, Option.getD_some, List.mem_append] at hc
          rcases hc with hc | hc
          · exact hold c (by simp [entriesAt, hw, spineEntries, hc])
          · exact Nat.le_trans hbm (hextra c hc)
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        simp only [Region.mem, hw, Selector.selects] at hcat
        rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, buf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m buf), o⟩ hv'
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
          obtain ⟨buf, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, buf, hov⟩)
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
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m buf, roleAt W s = some ⟨.spine (.view f m buf), o⟩) →
      ∀ c, c < initial.length → some c ∈ entriesAt h' (some s) → some c ∈ entriesAt h (some s) := by
    intro s hsp c hlt0 hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, buf, hv'⟩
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
        · rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, buf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m buf), o⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
        · simp only [spineEntries, Option.getD_some, List.mem_append] at hc ⊢
          rcases hc with hc | hc
          · exact hc
          · have := hextra c hc; omega
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        simp only [Region.mem, hw, Selector.selects] at hcat
        rcases hsp with ⟨o, ha⟩ | ⟨o, f, m, buf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, o⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m buf), o⟩ hv'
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
          obtain ⟨buf, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, buf, hov⟩) c hlt0 hc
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
            | view _ _ _ => rw [hr] at hsr; simp [SlotRole] at hsr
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
      ((∃ o, roleAt W s = some ⟨.spine .array, o⟩) ∨ ∃ o f m buf, roleAt W s = some ⟨.spine (.view f m buf), o⟩) →
      (∀ c, some c ∈ entriesAt h (some s) → m₀ ≤ c ∨ isConfined W₀ c = true) →
      ∀ c, some c ∈ entriesAt h' (some s) → m₀ ≤ c ∨ isConfined W₀ c = true := by
    intro s hsp hold c hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, buf, hv'⟩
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
        rcases hgr with rfl | ⟨ls, ls', rfl, rfl, -, hloc, -⟩ | ⟨-, hna', -⟩ | ⟨f, buf, cs, cs', rfl, rfl, -, hloc⟩
        · exact hold c (by simpa [entriesAt, hw, hw'] using hc)
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some] at hc
          rcases hloc c hc with h_in | h_ge
          · exact hold c (by simp [entriesAt, hw, spineEntries, h_in])
          · exact .inl (Nat.le_trans hbm h_ge)
        · rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, buf, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m buf), _⟩ hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna'
        · simp only [entriesAt, hw', Option.bind_some, spineEntries, Option.getD_some,
            List.mem_map, Option.some.injEq] at hc
          obtain ⟨c', hc', rfl⟩ := hc
          rcases hloc c' hc' with h_in | h_ge
          · exact hold c' (by simp [entriesAt, hw, spineEntries, h_in])
          · exact .inl (Nat.le_trans hbm h_ge)
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        rcases hsp with ⟨_, ha⟩ | ⟨_, f, m, buf, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s ⟨.spine .array, _⟩ ha
          rw [hw] at hw1; cases hw1
          simp only [Region.mem, hw, Selector.selects, contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s ⟨.spine (.view f m buf), _⟩ hv'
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
          obtain ⟨buf, ov, hov⟩ := hsr.2
          exact check (.inr ⟨ov, f, m, buf, hov⟩) (fun c hc => hf.2.2 c (List.mem_append.mpr (.inr (by simp [hv0, HeapKnowledge.descriptorSpine, hc])))) l hl
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => rw [hv0] at hd; simp [HeapKnowledge.descriptorSpine] at hd

/-- `stepSpinesExtend` preserves `ConfinedOrFreshArr` (existing element cells
stay confined or `≥ m₀`, and any newly appended cells are `≥ h.length ≥ m₀`). -/
theorem confinedOrFreshArr_of_stepSpinesExtend {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ : Env} {m₀ : Nat} {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : m₀ ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hf : ConfinedOrFreshArr m₀ W₀ h v) :
    ConfinedOrFreshArr m₀ W₀ h' v :=
  confinedOrFreshArr_of_stepSpinesWithin (stepSpinesWithin_of_extend (posts := []) hse)
    hbm hok hσ hv hp (fun _ h => by cases h) hf

/-! ## Semantic invariant and per-node checker -/

/-- The semantic invariant maintained at `(l, ρ, h)` relative to `(W₀, entry, initial)`:
the accumulated effect satisfies `spec.Holds (isConfined W₀) entry initial h`,
the heap only grows, and every fact in `tbl.at l` holds. -/
structure SpecAt (spec : CallEffects.EffectSpec) {n₀ : Nat} (W₀ : WorldT n₀) (tbl : Table)
    (entry : Env) (initial : Heap) (l : Nat) (ρ : Env) (h : Heap) : Prop where
  holds : spec.Holds (isConfined W₀) entry initial h
  len : initial.length ≤ h.length
  links : ∀ p ∈ (tbl.at l).links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (ρ p.1)
  freshSpines : ∀ j ∈ (tbl.at l).freshSpines, ∃ ls, ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c
  freshArr : ∀ j ∈ (tbl.at l).freshArr, FreshRegionAt initial.length h (ρ j)
  orFresh : ∀ p ∈ (tbl.at l).orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)
  orFreshCell : ∀ p ∈ (tbl.at l).orFreshCell,
    FreshObjectAt initial.length (ρ p.1) ∧
    ∃ loc v, (fieldsOf (ρ p.1)).lookup cellKey = some loc ∧
      h[loc]? = some v ∧ OrFreshPath initial h (entry p.2.1) p.2.2 v
  modOwned : ∀ j ∈ (tbl.at l).modOwned, ConfinedOrFresh initial.length W₀ (ρ j)
  modOwnedArr : ∀ j ∈ (tbl.at l).modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j)
  modNested : ∀ j ∈ (tbl.at l).modNested, ConfinedNested initial.length W₀ (ρ j)
  modLazy : ∀ j ∈ (tbl.at l).modLazy,
    ConfinedOrFresh initial.length W₀ (ρ j) ∧
    ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
      ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u
  modGetFn : ∀ p ∈ (tbl.at l).modGetFn, ConfinedGetPair initial.length W₀ (ρ p.1) (ρ p.2)

/-- Check that `tbl.at start` holds on function entry given confinement seed `ce`:
every link is an identity link `(j, j, [])`, all fresh / orFresh lists are empty,
and every confined slot list is contained in `ce`. -/
def checkStartEntry (tbl : Table) (start : Nat) (ce : ConfinedEntry := {}) : Bool :=
  let st := tbl.at start
  st.links.all (fun p => p.1 == p.2.1 && p.2.2.isEmpty) &&
  st.freshSpines.isEmpty &&
  st.freshArr.isEmpty &&
  st.orFresh.isEmpty &&
  st.orFreshCell.isEmpty &&
  st.modOwned.all ce.modOwned.contains &&
  st.modOwnedArr.all ce.modOwnedArr.contains &&
  st.modNested.all ce.modNested.contains &&
  st.modLazy.all ce.modLazy.contains &&
  st.modGetFn.isEmpty

theorem specAt_start {spec : CallEffects.EffectSpec} {n₀ : Nat} {W₀ : WorldT n₀}
    {tbl : Table} {start : Nat} {ce : ConfinedEntry}
    {entry : Env} {initial : Heap}
    (hstart : checkStartEntry tbl start ce = true)
    (hce : ce.Holds initial W₀ entry) :
    SpecAt spec W₀ tbl entry initial start entry initial := by
  simp only [checkStartEntry, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.isEmpty_iff, List.contains_iff_mem] at hstart
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlinks, hfs⟩, hfa⟩, hof⟩, hofc⟩, hmo⟩, hma⟩, hmn⟩, hml⟩, hmg⟩ := hstart
  refine ⟨EffectSpec.holds_refl spec (isConfined W₀) entry initial, Nat.le_refl _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨j, x, q⟩ hm
    have h1 := hlinks (j, x, q) hm
    simp only at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl
  · intro j hm; rw [hfs] at hm; cases hm
  · intro j hm; rw [hfa] at hm; cases hm
  · intro p hm; rw [hof] at hm; cases hm
  · intro p hm; rw [hofc] at hm; cases hm
  · intro j hm; exact hce.1 j (hmo j hm)
  · intro j hm; exact hce.2.1 j (hma j hm)
  · intro j hm; exact hce.2.2.1 j (hmn j hm)
  · intro j hm; exact hce.2.2.2 j (hml j hm)
  · intro p hm; rw [hmg] at hm; cases hm

/-! ### Edge transfer -/

def SpecNode.shift (sn : SpecNode) : SpecNode :=
  { links := sn.links.map fun (j, x, q) => (j + 1, x, q)
    freshSpines := sn.freshSpines.map (· + 1)
    freshArr := sn.freshArr.map (· + 1)
    orFresh := sn.orFresh.map fun (j, x, q) => (j + 1, x, q)
    orFreshCell := sn.orFreshCell.map fun (j, x, q) => (j + 1, x, q)
    modOwned := sn.modOwned.map (· + 1)
    modOwnedArr := sn.modOwnedArr.map (· + 1)
    modNested := sn.modNested.map (· + 1)
    modLazy := sn.modLazy.map (· + 1)
    modGetFn := sn.modGetFn.map fun (f, r) => (f + 1, r + 1) }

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
  dst.orFresh.all (fun p =>
    post.orFresh.contains (srcSlot p.1, p.2) ||
    post.freshArr.contains (srcSlot p.1) ||
    (specSpinesGrow spec && post.links.contains (srcSlot p.1, p.2))) &&
  dst.orFreshCell.all (fun p => post.orFreshCell.contains (srcSlot p.1, p.2)) &&
  dst.modOwned.all (fun j => post.modOwned.contains (srcSlot j)) &&
  dst.modOwnedArr.all (fun j => post.modOwnedArr.contains (srcSlot j)) &&
  dst.modNested.all (fun j => post.modNested.contains (srcSlot j)) &&
  dst.modLazy.all (fun j => post.modLazy.contains (srcSlot j)) &&
  dst.modGetFn.all (fun p => post.modGetFn.contains (srcSlot p.1, srcSlot p.2))

private theorem safe_steps_world {Ξ T : Fam} :
    ∀ {k n : Nat} {W : WorldT n} {h h' : Heap} {t t' : Tm},
    k < n → Steps k h t h' t' → Safe Ξ T n W h t →
    ∃ (m : Nat) (hm : m ≤ n) (U : WorldT m), WExt (trunc m hm W) U ∧ RefsOk U t'
  | 0, n, W, _, _, _, _, _, .refl, hs => ⟨n, Nat.le_refl n, W, by rw [trunc_id]; exact WExt_refl _, hs.refs⟩
  | k + 1, n + 1, W, _, _, _, _, hkn, .next step rest, hs => by
    obtain ⟨_, hstep⟩ := hs
    rcases hstep with (⟨hv, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, _, step', _, hs'⟩
    · exact absurd step (value_no_step hv)
    · exact absurd step hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det step step'
      obtain ⟨m, hm, U, hU, htr⟩ := safe_steps_world (Nat.lt_of_succ_lt_succ hkn) rest hs'
      have hm' : m ≤ n + 1 := Nat.le_trans hm (Nat.le_succ n)
      have htr1 : WExt (trunc m hm' W) (trunc m hm W₁) := by
        simpa [trunc_trunc] using WExt_trunc hm hW₁
      exact ⟨m, hm', U, WExt_trans htr1 hU, htr⟩

theorem specAt_edge {n₀ nU : Nat} {W₀ : WorldT n₀} {U : WorldT nU}
    {spec : CallEffects.EffectSpec} {tbl : Table} {post : SpecNode}
    {pushed : Bool} {m : Mapping} {t : Nat} {entry ρ : Env} {v : Val} {initial h : Heap}
    (he : edgeOk spec post pushed m (tbl.at t) = true)
    (hwf : spec.wf = true) (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hroots : RootsOk U (push v ρ))
    (hholds : spec.Holds (isConfined W₀) entry initial h) (hlen : initial.length ≤ h.length)
    (hlinks : ∀ p ∈ post.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (push v ρ p.1))
    (hfs : ∀ j ∈ post.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c)
    (hfa : ∀ j ∈ post.freshArr, FreshRegionAt initial.length h (push v ρ j))
    (hof : ∀ p ∈ post.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (push v ρ p.1))
    (hofc : ∀ p ∈ post.orFreshCell,
      FreshObjectAt initial.length (push v ρ p.1) ∧
      ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
        h[loc]? = some u ∧ OrFreshPath initial h (entry p.2.1) p.2.2 u)
    (hmo : ∀ j ∈ post.modOwned, ConfinedOrFresh initial.length W₀ (push v ρ j))
    (hma : ∀ j ∈ post.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (push v ρ j))
    (hmn : ∀ j ∈ post.modNested, ConfinedNested initial.length W₀ (push v ρ j))
    (hml : ∀ j ∈ post.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u)
    (hmg : ∀ p ∈ post.modGetFn, ConfinedGetPair initial.length W₀ (push v ρ p.1) (push v ρ p.2)) :
    SpecAt spec W₀ tbl entry initial t (mapEnv m (if pushed then push v ρ else ρ)) h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hs⟩, ha⟩, ho⟩, hc⟩, hmoE⟩, hmaE⟩, hmnE⟩, hmlE⟩, hmgE⟩ := he
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨hholds, hlen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simpa [mapEnv, hpush] using hlinks _ (hl p hp)
  · intro j hj; simpa [mapEnv, hpush] using hfs _ (hs j hj)
  · intro j hj; simpa [mapEnv, hpush] using hfa _ (ha j hj)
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
  · intro j hj; simpa [mapEnv, hpush] using hmn _ (hmnE j hj)
  · intro j hj; simpa [mapEnv, hpush] using hml _ (hmlE j hj)
  · intro p hp; simpa [mapEnv, hpush] using hmg _ (hmgE p hp)

/-! ### Step-position slot extraction and rebasing evidence -/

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

/-- Build `RebaseEvidence` from `pre : SpecNode` and a position-to-slot map `slotOf`. -/
def mkRebaseEv (spec : CallEffects.EffectSpec) (pre : SpecNode) (slotOf : Nat → Option Nat) : RebaseEvidence :=
  let lnk := fun p => (slotOf p).bind fun s => (pre.links.find? (·.1 == s)).map (·.2)
  let isFresh := fun p => (slotOf p).any pre.freshArr.contains
  { link := lnk
    agree := fun _ _ => false
    fresh := fun p q => q.isEmpty && isFresh p
    freshCells := fun p q => q.isEmpty && isFresh p
    cellsFrom := fun p q => q.isEmpty && (lnk p).isSome && specSpinesGrow spec
    orFreshPath := fun p => (slotOf p).bind fun s => (pre.orFresh.find? (·.1 == s)).map (·.2)
    allFieldsOk := false
    spinesExtendOnly := false }

theorem mkRebaseEv_ok {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {entry ρ σ : Env} {spec : CallEffects.EffectSpec}
    {tbl : Table} {l : Nat} {slotOf : Nat → Option Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hwf : spec.wf = true)
    (hsat : SpecAt spec W₀ tbl entry initial l ρ h)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s) :
    RebaseOk (mkRebaseEv spec (tbl.at l) slotOf) σ entry initial h := by
  have hlink : ∀ p x q, (mkRebaseEv spec (tbl.at l) slotOf).link p = some (x, q) →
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
    (fun hf => by cases hf), (fun hf => by cases hf)⟩
  · intro p q hf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
      List.contains_iff_mem] at hf
    obtain ⟨rfl, s, hs, hmem⟩ := hf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    rw [hslot p s hs]
    exact (hsat.freshArr s hmem).freshAt.ifSpine
  · intro p q hf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
      List.contains_iff_mem] at hf
    obtain ⟨rfl, s, hs, hmem⟩ := hf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    have hfr := hsat.freshArr s hmem
    rw [← hslot p s hs] at hfr
    exact hfr.freshCells (hfr.noDescriptorSpine (hσ p))
  · intro p q hcf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.isSome_iff_exists] at hcf
    obtain ⟨⟨rfl, ⟨⟨x, q'⟩, hl⟩⟩, hsg⟩ := hcf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    have hrp := hlink p x q' hl
    exact cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hsat.holds
      (readPath_refsOk_local hok₀ (hρ₀ x) hrp)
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

/-- Build the entry-position substitution for renaming an `EffectSpec` indexed
by positions mapped through `slotOf` using `pre.links`. -/
def slotSub (pre : SpecNode) (slotOf : Nat → Option Nat) (p : Nat) : Option Nat :=
  (slotOf p).bind fun s =>
    (pre.links.find? fun e => e.1 == s && e.2.2.isEmpty).map fun e => e.2.1

/-- Build the entry-position substitution for renaming a callee `EffectSpec` at
a call term `t` using `pre.links`. -/
def calleeSub (pre : SpecNode) (t : Tm) (p : Nat) : Option Nat :=
  slotSub pre (callPosSlot t) p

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

/-- Whether a renamed callee entry `r` has invariant membership between `initial`
and `h` for all `l < initial.length`, allowing `rsp.Holds` to compose with
`spec.Holds`: `.modState` and direct entry-slot regions (`field`, `fields`, `all`)
never depend on heap contents, while `.reach` is invariant when kept by `spec`. -/
def specStableEntry (spec : CallEffects.EffectSpec) : EffectRegion → Bool
  | .modState => true
  | .base (.field _ _) | .base (.fields _) | .base .all => true
  | r => specKeepsEntry spec r

/-- Rewrite an `EffectSpec` entry rooted at a fresh-array or module-confined
caller slot (mapped through `slotOf`) before renaming to entry slots:
- An entry over a `pre.freshArr` slot covers only locations `≥ initial.length`
  and is dropped (so `renameM` does not widen `dflt`).
- When `dflt.le δ = true`, an entry over a `pre.modOwned` slot (for own fields)
  or `pre.modOwnedArr` slot (for spines/cells) covers only locations
  `≥ initial.length` or in `.modState`, so it is rewritten to `(.modState, δ)`. -/
def rewriteSpecEntry (dflt : Change) (pre : SpecNode) (slotOf : Nat → Option Nat) :
    EffectRegion × Change → Option (EffectRegion × Change)
  | (.base r, δ) =>
    match r with
    | .spine p [] | .cells p | .pathCells p [] =>
      if (slotOf p).any pre.freshArr.contains then none
      else if dflt.le δ && (slotOf p).any pre.modOwnedArr.contains then some (.modState, δ)
      else some (.base r, δ)
    | .field p k | .path p [] k =>
      if k == arraySpineKey && (slotOf p).any pre.freshArr.contains then none
      else if dflt.le δ && (slotOf p).any pre.modOwned.contains then some (.modState, δ)
      else some (.base r, δ)
    | .fields p | .pathFields p [] =>
      if dflt.le δ && (slotOf p).any pre.modOwned.contains then some (.modState, δ)
      else some (.base r, δ)
    | _ => some (.base r, δ)
  | e => some e

def rewriteSpecWith (pre : SpecNode) (slotOf : Nat → Option Nat) (csp : CallEffects.EffectSpec) : CallEffects.EffectSpec :=
  ⟨csp.entries.filterMap (rewriteSpecEntry csp.dflt pre slotOf), csp.dflt⟩

def rewriteCalleeEntry (dflt : Change) (pre : SpecNode) (t : Tm) :
    EffectRegion × Change → Option (EffectRegion × Change) :=
  rewriteSpecEntry dflt pre (callPosSlot t)

def rewriteCalleeSpec (pre : SpecNode) (t : Tm) (csp : CallEffects.EffectSpec) : CallEffects.EffectSpec :=
  rewriteSpecWith pre (callPosSlot t) csp

/-- Check if an externally verified caller-slot `EffectSpec` `csp` (e.g. a
polymorphic call instantiation's `resultSpec`) fits `spec` (when `!needExc`). -/
def extraFitsSpec (spec : CallEffects.EffectSpec) (needExc : Bool) (pre : SpecNode)
    (csp : CallEffects.EffectSpec) : Bool :=
  let rw := rewriteSpecWith pre some csp
  let rsp := rw.renameM (slotSub pre some)
  !needExc && csp.wf && spec.wf && rsp.wf && rsp.covers spec &&
  rsp.entries.all fun (r, _) => specStableEntry spec r

/-- Check if a call term `t` with checked derivation `d` and selected effect
`eff` satisfies `spec` (either via `eff.spec` rewriting + renaming + `covers`,
or via `stepFrameFitsSpecMod` on `eff.schema.normal.frame`), and on throw when
`onThrow`. -/
def callFitsSpec (spec : CallEffects.EffectSpec) (onThrow : Bool) (pre : SpecNode)
    (t : Tm) (eff : CallEffects.Effect) : Bool :=
  let ev := mkRebaseEv spec pre (callPosSlot t)
  let specMatch := match eff.spec with
    | some csp =>
      let rw := rewriteCalleeSpec pre t csp
      let rsp := rw.renameM (calleeSub pre t)
      csp.wf && spec.wf && rsp.wf && rsp.covers spec &&
      rsp.entries.all fun (r, _) => specStableEntry spec r
    | none => false
  let normalOk := specMatch || stepFrameFitsSpecMod spec ev (callPosSlot t) pre eff.schema.normal.frame
  let throwOk := !onThrow || stepFrameFitsSpecMod spec ev (callPosSlot t) pre eff.schema.exceptional.frame
  normalOk && throwOk

/-- Whether `t` is a pure/allocating `throw e` (preserves old locations on throw
and never returns normally). -/
def isPureThrow (width : Nat) : Tm → Bool
  | .throw a => Purity.inspectTerm a && ProgramCertificates.checkScope width a
  | _ => false

/-- Compute the post-step `SpecNode` (indexed in `push v ρ`, slot `0` = result `v`)
and whether the step's effect fits `spec` (and `onThrow`). Returns `none` if
the step does not fit `spec`. -/
def stepCheck (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : SpecNode) : Option SpecNode :=
  let width := c.context.length
  let sh := pre.shift
  let t := node.expression
  -- 1. Pure / allocating expression (`Purity.inspectTerm`): leaves all old locations unchanged.
  if Purity.inspectTerm t && ProgramCertificates.checkScope width t then
    let outLinks : List (Nat × Nat × List String) := match t with
      | .var j => (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | _ => []
    let outFreshSpines : List Nat := match t with
      | .var j => if pre.freshSpines.contains j then [0] else []
      | .arrLit _ => [0]
      | _ => []
    let outFreshArr : List Nat := match t with
      | .var j => if pre.freshArr.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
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
    let outModNested : List Nat := match t with
      | .var j => if pre.modNested.contains j then [0] else []
      | _ => []
    let outModLazy : List Nat := match t with
      | .var j => if pre.modLazy.contains j then [0] else []
      | _ => []
    let outModGetFn : List (Nat × Nat) := match t with
      | .var j => (pre.modGetFn.filter (·.1 == j)).map fun (_, r) => (0, r + 1)
      | .readAt k (.var r) => if k == .str "get" && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | .letE (.readAt k (.var r)) (.makeAt (.bound (.var 0) (.var r') []) [] []) =>
        if k == .str "get" && r' == r + 1 && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | _ => []
    some {
      links := outLinks ++ sh.links
      freshSpines := outFreshSpines ++ sh.freshSpines
      freshArr := outFreshArr ++ sh.freshArr
      orFresh := outOrFresh ++ sh.orFresh
      orFreshCell := outOrFreshCell ++ sh.orFreshCell
      modOwned := outModOwned ++ sh.modOwned
      modOwnedArr := outModOwnedArr ++ sh.modOwnedArr
      modNested := outModNested ++ sh.modNested
      modLazy := outModLazy ++ sh.modLazy
      modGetFn := outModGetFn ++ sh.modGetFn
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
      orFresh := sh.orFresh
      orFreshCell := sh.orFreshCell
      modOwned := sh.modOwned
      modOwnedArr := sh.modOwnedArr
      modNested := sh.modNested
      modLazy := []
      modGetFn := sh.modGetFn
    }
  -- 3. Dense in-bounds array element write (`ExpressionEffects.denseWriteSlot`).
  else if let some i := ExpressionEffects.denseWriteSlot G c.context stepK t then
    let frame := ExpressionEffects.elemWriteFrame i .keep
    let ev := mkRebaseEv spec pre some
    if stepFrameFitsSpecMod spec ev some pre frame then
      some sh
    else none
  -- 4. Direct field write (`ExpressionEffects.fieldWriteStep`).
  else if let some (i, f) := ExpressionEffects.fieldWriteStep G c.context t then
    let frame := ExpressionEffects.fieldWriteFrame i f
    let ev := mkRebaseEv spec pre some
    if stepFrameFitsSpecMod spec ev some pre frame then
      let extOk := stepSpinesExtend frame
      let keepsC := extOk && stepKeepsCellKey frame
      let keepsLazy := keepsC || (extOk && match t with
        | .writeAt k (.var _) (.var u) => k == cellKey && u < width && pre.modOwnedArr.contains u
        | _ => false)
      some {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if extOk then sh.freshArr else []
        orFresh := if extOk then sh.orFresh else []
        orFreshCell := if keepsC then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if extOk then sh.modOwnedArr else []
        modNested := sh.modNested
        modLazy := if keepsLazy then sh.modLazy else []
        modGetFn := sh.modGetFn
      }
    else none
  -- 5. General element write (`ExpressionEffects.elemWriteStep`).
  else if let some (i, δ) := ExpressionEffects.elemWriteStep G c.context t then
    let frame := ExpressionEffects.elemWriteFrame i δ
    let ev := mkRebaseEv spec pre some
    if stepFrameFitsSpecMod spec ev some pre frame then
      let extOk := stepSpinesExtend frame
      let withinOk := stepSpinesWithin frame
      some {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if extOk then sh.freshArr else []
        orFresh := if extOk then sh.orFresh else []
        orFreshCell := if extOk then sh.orFreshCell else []
        modOwned := sh.modOwned
        modOwnedArr := if withinOk then sh.modOwnedArr else []
        modNested := sh.modNested
        modLazy := if withinOk then sh.modLazy else []
        modGetFn := sh.modGetFn
      }
    else none
  -- 6. Call with checked derivation `deriv`.
  else match deriv with
  | some d =>
    if LocalConfinement.derivChecked G images codes sums c node stepK d &&
       ExpressionEffects.selectedOperands d then
      match ExpressionEffects.selectedEffect d with
      | some eff =>
        if callFitsSpec spec onThrow pre t eff then
          let extOk := stepSpinesExtend eff.schema.normal.frame
          let withinOk := stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures
          let keepsC := extOk && stepKeepsCellKey eff.schema.normal.frame
          let keepsLazy := withinOk && stepKeepsCellKey eff.schema.normal.frame
          let outFA := if eff.schema.normal.freshRegionResult then [0] else []
          let isNestedGet := match t with
            | .invoke (.var fi) (.var ri) _ => pre.modGetFn.contains (fi, ri)
            | _ => false
          let outMO := if eff.schema.normal.freshObjectResult || isNestedGet then [0] else []
          some {
            links := sh.links
            freshSpines := sh.freshSpines
            freshArr := outFA ++ (if extOk then sh.freshArr else [])
            orFresh := if extOk then sh.orFresh else []
            orFreshCell := if keepsC then sh.orFreshCell else []
            modOwned := outMO ++ sh.modOwned
            modOwnedArr := if withinOk then sh.modOwnedArr else []
            modNested := sh.modNested
            modLazy := if keepsLazy then sh.modLazy else []
            modGetFn := sh.modGetFn
          }
        else none
      | none => none
    else none
  | none => none

/-- Check whether `node` at label `l` passes the effect-spec check (and
`freshRegion` return check when `node.continuation = .ret`). When `skipNodes l`
is `true` (e.g. a bounded-callback call node inside a polymorphic HOF), the step
effect check is delegated to the caller and only heap-independent provenance
(`links`, `freshSpines`, `modOwned`, `modNested`, `modGetFn`) is propagated
across normal and handler exits. -/
def checkNode (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (skipNodes : Nat → Bool := fun _ => false)
    (extraSpec : Option CallEffects.EffectSpec := none) : Bool :=
  let pre := tbl.at l
  let postOpt : Option SpecNode :=
    if skipNodes l then
      let sh := pre.shift
      some { links := sh.links, freshSpines := sh.freshSpines,
             modOwned := sh.modOwned, modNested := sh.modNested, modGetFn := sh.modGetFn }
    else
      let needExc := onThrow || node.handler.isSome
      match extraSpec with
      | some csp =>
        if extraFitsSpec spec needExc pre csp then
          let sh := pre.shift
          some { links := sh.links, freshSpines := sh.freshSpines,
                 modOwned := sh.modOwned, modNested := sh.modNested, modGetFn := sh.modGetFn }
        else none
      | none =>
        stepCheck G images codes sums spec needExc c node stepK deriv pre
  match postOpt with
  | none => false
  | some post =>
    let retOk := match node.continuation with
      | .ret => !freshRegion || post.freshArr.contains 0
      | _ => true
    let normOk := (LocalConfinement.normalExits node).all fun (t, pushed) =>
      edgeOk spec post pushed t.mapping (tbl.at t.label)
    let handOk := match node.handler with
      | none => true
      | some t =>
        let dst := tbl.at t.label
        dst.freshSpines.isEmpty && dst.freshArr.isEmpty && dst.orFresh.isEmpty && dst.orFreshCell.isEmpty &&
        dst.modOwnedArr.isEmpty && dst.modLazy.isEmpty &&
        dst.links.all (fun p =>
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | j + 1 => pre.links.contains (j, p.2)) &&
        dst.modOwned.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modOwned.contains k) &&
        dst.modNested.all (fun j =>
          match PointClaims.slot t.mapping j with
          | 0 => false
          | k + 1 => pre.modNested.contains k) &&
        dst.modGetFn.all (fun p =>
          match PointClaims.slot t.mapping p.1, PointClaims.slot t.mapping p.2 with
          | k₁ + 1, k₂ + 1 => pre.modGetFn.contains (k₁, k₂)
          | _, _ => false)
    retOk && normOk && handOk

theorem stepCheck_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec)
    (onThrow : Bool) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : SpecNode) :
    stepCheck (reassign G η) (images.reassign η) codes sums spec onThrow c node stepK deriv pre =
      stepCheck G images codes sums spec onThrow c node stepK deriv pre := by
  have hd : ∀ d, LocalConfinement.derivChecked (reassign G η) (images.reassign η) codes sums c node stepK d =
      LocalConfinement.derivChecked G images codes sums c node stepK d :=
    fun d => LocalConfinement.derivChecked_reassign G η images codes sums c node stepK d
  have h1 : ExpressionEffects.denseWriteSlot (reassign G η) c.context stepK node.expression =
      ExpressionEffects.denseWriteSlot G c.context stepK node.expression := rfl
  have h2 : ExpressionEffects.fieldWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.fieldWriteStep G c.context node.expression := rfl
  have h3 : ExpressionEffects.elemWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.elemWriteStep G c.context node.expression := rfl
  unfold stepCheck
  simp only [h1, h2, h3, hd]

theorem checkNode_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec)
    (onThrow : Bool) (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (skipNodes : Nat → Bool := fun _ => false)
    (extraSpec : Option CallEffects.EffectSpec := none) :
    checkNode (reassign G η) (images.reassign η) codes sums spec onThrow freshRegion tbl l node c stepK deriv skipNodes extraSpec =
      checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv skipNodes extraSpec := by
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

/-- Every location in `R` at `initial` has `spec.bnd modLoc entry initial l = .keep`
when `specKeepsEntry spec R = true`. -/
private theorem specKeepsEntry_bnd {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {modLoc : Nat → Bool} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {spec : CallEffects.EffectSpec} (hwf : spec.wf = true)
    {R : EffectRegion} (hwfR : R.wf = true) (hk : specKeepsEntry spec R = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : R.mem modLoc entry initial l = true) :
    spec.bnd modLoc entry initial l = .keep := by
  simp only [specKeepsEntry, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨-, e₀, he₀, rfl, hk₀⟩, hall⟩ := hk
  have hmem_c : Change.keep ∈ spec.cov modLoc entry initial l :=
    List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, hm⟩, hk₀⟩
  have hall_k : ∀ c ∈ spec.cov modLoc entry initial l, c = .keep := by
    intro c hc
    obtain ⟨R', he', hm'⟩ : ∃ R', (R', c) ∈ spec.entries ∧ R'.mem modLoc entry initial l = true := by
      simpa [EffectSpec.cov] using hc
    rcases hall (R', c) he' with rfl | hdisj
    · rfl
    · have hwf' : R'.wf = true := List.all_eq_true.mp hwf (R', c) he'
      exact False.elim (EffectRegion.disjoint_sound hok₀ hρ₀ hρ₀ hwf' hwfR hdisj hlt₀ hm' hm)
  unfold EffectSpec.bnd
  cases hc : spec.cov modLoc entry initial l with
  | nil => rw [hc] at hmem_c; cases hmem_c
  | cons x xs =>
    have hle : (maxChanges (x :: xs)).le .keep = true :=
      maxChanges_le_of_all fun c hcm => by
        rw [hall_k c (by rw [hc]; exact hcm)]; rfl
    cases hm' : maxChanges (x :: xs) with
    | keep => exact hm'
    | _ => rw [hm'] at hle; cases hle

/-- Pointwise bound entailment for `EffectSpec.covers`. -/
private theorem covers_bnd_le {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {modLoc : Nat → Bool} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {s₁ s₂ : CallEffects.EffectSpec} (hwf₁ : s₁.wf = true) (hwf₂ : s₂.wf = true)
    (hcov : s₁.covers s₂ = true) {l : Nat} (hlt₀ : l < initial.length) :
    (s₁.bnd modLoc entry initial l).le (s₂.bnd modLoc entry initial l) = true := by
  simp only [EffectSpec.covers, Bool.or_eq_true, beq_iff_eq] at hcov
  rcases hcov with rfl | hcov
  · cases s₁.bnd modLoc entry initial l <;> rfl
  simp only [Bool.and_eq_true] at hcov
  obtain ⟨⟨h1, hdflt⟩, h2⟩ := hcov
  have hcls : ClassOk intrinsicClasses entry initial := intrinsicClasses_ok hok₀ hρ₀
  have bnd2_ge_of_all : ∀ (c : Change), c.le s₂.dflt = true →
      (∀ e₂ ∈ s₂.entries, e₂.1.mem modLoc entry initial l = true → c.le e₂.2 = true) →
      c.le (s₂.bnd modLoc entry initial l) = true := by
    intro c hcd hall
    unfold EffectSpec.bnd
    cases hc2 : s₂.cov modLoc entry initial l with
    | nil => exact hcd
    | cons d ds =>
      have hdMem : d ∈ s₂.cov modLoc entry initial l := by rw [hc2]; exact .head _
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hdMem
      obtain ⟨he₂s, hm₂⟩ := List.mem_filter.mp he₂
      exact change_le_trans_local (hall e₂ he₂s hm₂) (maxChanges_ge_mem (.head _))
  unfold EffectSpec.bnd
  cases hc1 : s₁.cov modLoc entry initial l with
  | nil =>
    refine bnd2_ge_of_all s₁.dflt hdflt fun e₂ he₂ hm₂ => ?_
    have h2e := List.all_eq_true.mp h2 e₂ he₂
    simp only [Bool.or_eq_true, List.any_eq_true] at h2e
    rcases h2e with hdle | ⟨e₁, he₁, hsub⟩
    · exact hdle
    · have hm₁ := EffectRegion.sub_sound hcls hsub hlt₀ hm₂
      have hmem₁ : e₁.2 ∈ s₁.cov modLoc entry initial l :=
        List.mem_map.mpr ⟨e₁, List.mem_filter.mpr ⟨he₁, hm₁⟩, rfl⟩
      rw [hc1] at hmem₁; cases hmem₁
  | cons c cs =>
    refine maxChanges_le_of_all fun d hd => ?_
    have hdMem : d ∈ s₁.cov modLoc entry initial l := by rw [hc1]; exact hd
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hdMem
    obtain ⟨he₁s, hm₁⟩ := List.mem_filter.mp he₁
    have h1e := List.all_eq_true.mp h1 e₁ he₁s
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h1e
    rcases h1e with ⟨e₂, he₂, hsub, hle⟩ | ⟨hdle, hall⟩
    · have hm₂ := EffectRegion.sub_sound hcls hsub hlt₀ hm₁
      have hmem₂ : e₂.2 ∈ s₂.cov modLoc entry initial l :=
        List.mem_map.mpr ⟨e₂, List.mem_filter.mpr ⟨he₂, hm₂⟩, rfl⟩
      cases hc2 : s₂.cov modLoc entry initial l with
      | nil => rw [hc2] at hmem₂; cases hmem₂
      | cons x xs =>
        rw [hc2] at hmem₂
        exact change_le_trans_local hle (maxChanges_ge_mem hmem₂)
    · refine bnd2_ge_of_all e₁.2 hdle fun e₂ he₂ hm₂ => ?_
      rcases hall e₂ he₂ with hle | hdisj
      · exact hle
      · have hwf₁' : e₁.1.wf = true := List.all_eq_true.mp hwf₁ e₁ he₁s
        have hwf₂' : e₂.1.wf = true := List.all_eq_true.mp hwf₂ e₂ he₂
        exact False.elim (EffectRegion.disjoint_sound hok₀ hρ₀ hρ₀ hwf₁' hwf₂' hdisj hlt₀ hm₁ hm₂)

/-- Composing `spec.Holds modLoc₁ entry initial h` with a callee's renamed `rsp.Holds modLoc₂ entry h h'`
when `rsp.covers spec = true`, every entry of `rsp` has stable membership (`specStableEntry`),
and `modLoc₂` agrees with `modLoc₁` on `initial`. -/
private theorem spec_compose_spec {n₀ : Nat} {W₀ : WorldT n₀} {initial h h' : Heap}
    {modLoc₁ modLoc₂ : Nat → Bool} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hmod : ∀ l < initial.length, modLoc₂ l = modLoc₁ l)
    {spec rsp : CallEffects.EffectSpec} (hwf : spec.wf = true) (hwfR : rsp.wf = true)
    (hcov : rsp.covers spec = true)
    (hstable : rsp.entries.all (fun (r, _) => specStableEntry spec r) = true)
    (hprior : spec.Holds modLoc₁ entry initial h)
    (hstepLen : h.length ≤ h'.length)
    (hstep : ∀ l < initial.length, ∀ u, h[l]? = some u →
      ∃ w, h'[l]? = some w ∧ (rsp.bnd modLoc₂ entry h l).Holds h.length u w) :
    spec.Holds modLoc₁ entry initial h' := by
  have hmem_eq : ∀ e ∈ rsp.entries, ∀ l < initial.length, e.1.mem modLoc₂ entry h l = e.1.mem modLoc₁ entry initial l := by
    intro ⟨R, δ⟩ hmem l hlt₀
    have hs := List.all_eq_true.mp hstable (R, δ) hmem
    have hwfE : R.wf = true := List.all_eq_true.mp hwfR (R, δ) hmem
    have hltH : l < h.length := Nat.lt_of_lt_of_le hlt₀ hprior.1
    cases R with
    | modState =>
      simp [EffectRegion.mem, hmod l hlt₀]
    | reach x acc =>
      simp only [specStableEntry] at hs
      exact EffectSpec.reach_stable hok₀ hρ₀ hwfE
        (fun l' hlt' hm' => specKeepsEntry_bnd hok₀ hρ₀ hwf hwfE hs hlt' hm') hprior l
    | base r =>
      cases r with
      | field _ _ | fields _ => rfl
      | all => simp [EffectRegion.mem, Region.mem, hlt₀, hltH]
      | _ =>
        simp only [specStableEntry, specKeepsEntry, Bool.and_eq_true] at hs
        cases hs.1.1
  have hbnd_eq : ∀ l < initial.length, rsp.bnd modLoc₂ entry h l = rsp.bnd modLoc₁ entry initial l := by
    intro l hlt₀
    have hcov_eq : rsp.cov modLoc₂ entry h l = rsp.cov modLoc₁ entry initial l := by
      unfold EffectSpec.cov
      congr 1
      exact List.filter_congr fun e he => hmem_eq e he l hlt₀
    simp only [EffectSpec.bnd, hcov_eq]
  refine ⟨Nat.le_trans hprior.1 hstepLen, fun l v hv => ?_⟩
  have hlt₀ : l < initial.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨u, hu, h1⟩ := hprior.2 l v hv
  obtain ⟨w, hw, h2⟩ := hstep l hlt₀ u hu
  rw [hbnd_eq l hlt₀] at h2
  have hle := covers_bnd_le hok₀ hρ₀ hwfR hwf hcov (modLoc := modLoc₁) hlt₀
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
      (eff.callPost (isConfined s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h) s.n s.W s.h
      (instantiate 0 ρ node.expression) := by
  simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
  obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
  have hs : SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (isConfined s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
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
      (eff.callPost (isConfined s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h)
      (eff.callExc (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h) s.n s.W s.h
      (instantiate 0 ρ node.expression) := by
  simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
  obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
  have hs : SafePostExc (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (isConfined s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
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

private theorem shift_orFresh_of_post {n : Nat} {W : WorldT n} {σ entry ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hof : ∀ p ∈ pre.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)) :
    ∀ p ∈ pre.shift.orFresh, OrFreshPath initial h' (entry p.2.1) p.2.2 (push v ρ p.1) := by
  intro p hp'
  obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  exact orFreshPath_of_stepSpinesExtend hse hlen hok hσ (hρ j₀) hp (hof (j₀, x, q) hm)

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

private theorem shift_modLazy_of_post_within {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {posts : List Parity.FormulaSchema} {pre : SpecNode}
    (hsw_check : stepSpinesWithin Φ posts = true) (hkc : stepKeepsCellKey Φ = true)
    (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hsw : ∀ x, (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ posts →
      ∀ st ls, spineOf (σ x) = some st → h[st]? = some (.arr ls) →
        ∃ ls', h'[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ h.length ≤ l)
    (hml : ∀ j ∈ pre.modLazy,
      ConfinedOrFresh initial.length W₀ (ρ j) ∧
      ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u) :
    ∀ j ∈ pre.shift.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u := by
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
      exact confinedOrFreshArr_of_stepSpinesWithin hsw_check hlen hok hσ hwr hp hsw (hcell u hw)
  | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk

private theorem shift_modLazy_of_post {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {σ ρ : Env} {v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hkc : stepKeepsCellKey Φ = true)
    (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hml : ∀ j ∈ pre.modLazy,
      ConfinedOrFresh initial.length W₀ (ρ j) ∧
      ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u) :
    ∀ j ∈ pre.shift.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u := by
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
      exact confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hσ hwr hp (hcell u hw)
  | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk

private theorem shift_modLazy_of_writeArr {n₀ n k : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {ρ : Env} {obj val v : Val} {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hρ : RootsOk W ρ) (hval_obj : isVal obj = true) (hval_u : isVal val = true)
    (href_u : RefsOk W val) (hv : isVal v = true)
    (hp : Post Φ ρ h h')
    (hst : Steps k h (.writeAt cellKey obj val) h' v)
    (hu_arr : ConfinedOrFreshArr initial.length W₀ h val)
    (hml : ∀ j ∈ pre.modLazy,
      ConfinedOrFresh initial.length W₀ (ρ j) ∧
      ∃ loc, (fieldsOf (ρ j)).lookup cellKey = some loc ∧
        ∀ u, h[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h u) :
    ∀ j ∈ pre.shift.modLazy,
      ConfinedOrFresh initial.length W₀ (push v ρ j) ∧
      ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
        ∀ u, h'[loc]? = some u → ConfinedOrFreshArr initial.length W₀ h' u := by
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
  obtain ⟨loc', hlt', rfl⟩ := hheap
  by_cases heq : loc = loc'
  · subst heq
    rw [List.getElem?_set_self hlt'] at hget'
    cases hget'
    exact confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hρ href_u hp hu_arr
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
        exact confinedOrFreshArr_of_stepSpinesExtend hse hlen hok hρ hwr hp (hcell u hget')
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

private theorem rewriteSpecEntry_props {dflt : Change} {pre : SpecNode} {slotOf : Nat → Option Nat}
    {e e' : CallEffects.EffectRegion × Change}
    (h : rewriteSpecEntry dflt pre slotOf e = some e') :
    e'.2 = e.2 ∧ (e' ≠ e → dflt.le e'.2 = true) := by
  obtain ⟨R, δ⟩ := e
  cases R with
  | base r =>
    cases r with
    | spine p q | pathCells p q | path p q _ =>
      cases q with
      | nil =>
        simp only [rewriteSpecEntry] at h
        split at h
        · cases h
        · split at h
          · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
          · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | cons _ _ => simp only [rewriteSpecEntry, Option.some.injEq] at h; subst h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
    | cells p | field p _ =>
      simp only [rewriteSpecEntry] at h
      split at h
      · cases h
      · split at h
        · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
        · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
    | fields p =>
      simp only [rewriteSpecEntry] at h
      split at h
      · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
      · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
    | pathFields p q =>
      cases q with
      | nil =>
        simp only [rewriteSpecEntry] at h
        split at h
        · rename_i hc; cases h; exact ⟨rfl, fun _ => (Bool.and_eq_true_iff.mp hc).1⟩
        · cases h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
      | cons _ _ => simp only [rewriteSpecEntry, Option.some.injEq] at h; subst h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
    | _ => simp only [rewriteSpecEntry, Option.some.injEq] at h; subst h; exact ⟨rfl, fun hne => (hne rfl).elim⟩
  | _ => simp only [rewriteSpecEntry, Option.some.injEq] at h; subst h; exact ⟨rfl, fun hne => (hne rfl).elim⟩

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

/-- Pointwise bound entailment for `rewriteSpecWith` on all `l < initial.length`. -/
private theorem rewriteSpecWith_bnd_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {ρ σ : Env} {pre : SpecNode} {slotOf : Nat → Option Nat} {csp : CallEffects.EffectSpec}
    (hmod : ∀ l < initial.length, isConfined W l = isConfined W₀ l)
    (hσ : RootsOk W σ)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s)
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j))
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    {l : Nat} (hlt₀ : l < initial.length) :
    (csp.bnd (isConfined W) σ h l).le ((rewriteSpecWith pre slotOf csp).bnd (isConfined W) σ h l) = true := by
  have hmem_pres : ∀ e ∈ csp.entries, e.1.mem (isConfined W) σ h l = true →
      ∃ e' ∈ (rewriteSpecWith pre slotOf csp).entries, e'.1.mem (isConfined W) σ h l = true ∧ e'.2 = e.2 := by
    intro ⟨R, δ⟩ he hm
    cases hre : rewriteSpecEntry csp.dflt pre slotOf (R, δ) with
    | some e' =>
      refine ⟨e', List.mem_filterMap.mpr ⟨(R, δ), he, hre⟩, ?_, (rewriteSpecEntry_props hre).1⟩
      cases R with
      | base r =>
        cases r with
        | spine p q =>
          cases q with
          | nil =>
            simp only [rewriteSpecEntry] at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨-, s, hs, hms⟩ := hcond
                have hcf := hma s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.spine_mem_confined hlt₀ hm
                simp [EffectRegion.mem, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | cons _ _ => simp only [rewriteSpecEntry, Option.some.injEq] at hre; subst hre; exact hm
        | cells p =>
          simp only [rewriteSpecEntry] at hre
          split at hre
          · cases hre
          · split at hre
            · rename_i hcond; cases hre
              simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
              obtain ⟨-, s, hs, hms⟩ := hcond
              have hcf := hma s hms; rw [← hslot p s hs] at hcf
              have hc0 := hcf.cells_mem_confined hlt₀ hm
              simp [EffectRegion.mem, hmod l hlt₀, hc0]
            · cases hre; exact hm
        | pathCells p q =>
          cases q with
          | nil =>
            simp only [rewriteSpecEntry] at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨-, s, hs, hms⟩ := hcond
                have hcf := hma s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.cells_mem_confined hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                simp [EffectRegion.mem, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | cons _ _ => simp only [rewriteSpecEntry, Option.some.injEq] at hre; subst hre; exact hm
        | field p k =>
          simp only [rewriteSpecEntry] at hre
          split at hre
          · cases hre
          · split at hre
            · rename_i hcond; cases hre
              simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
              obtain ⟨-, s, hs, hms⟩ := hcond
              have hcf := hmo s hms; rw [← hslot p s hs] at hcf
              have hc0 := hcf.field_mem_confined (h := h) hlt₀ hm
              simp [EffectRegion.mem, hmod l hlt₀, hc0]
            · cases hre; exact hm
        | path p q k =>
          cases q with
          | nil =>
            simp only [rewriteSpecEntry] at hre
            split at hre
            · cases hre
            · split at hre
              · rename_i hcond; cases hre
                simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
                obtain ⟨-, s, hs, hms⟩ := hcond
                have hcf := hmo s hms; rw [← hslot p s hs] at hcf
                have hc0 := hcf.field_mem_confined (h := h) hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
                simp [EffectRegion.mem, hmod l hlt₀, hc0]
              · cases hre; exact hm
          | cons _ _ => simp only [rewriteSpecEntry, Option.some.injEq] at hre; subst hre; exact hm
        | fields p =>
          simp only [rewriteSpecEntry] at hre
          split at hre
          · rename_i hcond; cases hre
            simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
            obtain ⟨-, s, hs, hms⟩ := hcond
            have hcf := hmo s hms; rw [← hslot p s hs] at hcf
            have hc0 := hcf.fields_mem_confined (h := h) hlt₀ hm
            simp [EffectRegion.mem, hmod l hlt₀, hc0]
          · cases hre; exact hm
        | pathFields p q =>
          cases q with
          | nil =>
            simp only [rewriteSpecEntry] at hre
            split at hre
            · rename_i hcond; cases hre
              simp only [Bool.and_eq_true, Option.any_eq_true, List.contains_iff_mem] at hcond
              obtain ⟨-, s, hs, hms⟩ := hcond
              have hcf := hmo s hms; rw [← hslot p s hs] at hcf
              have hc0 := hcf.fields_mem_confined (h := h) hlt₀ (by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm)
              simp [EffectRegion.mem, hmod l hlt₀, hc0]
            · cases hre; exact hm
          | cons _ _ => simp only [rewriteSpecEntry, Option.some.injEq] at hre; subst hre; exact hm
        | _ => simp only [rewriteSpecEntry, Option.some.injEq] at hre; subst hre; exact hm
      | _ => simp only [rewriteSpecEntry, Option.some.injEq] at hre; subst hre; exact hm
    | none =>
      exfalso
      cases R with
      | base r =>
        cases r with
        | spine p q =>
          cases q with
          | nil =>
            simp only [rewriteSpecEntry] at hre
            split at hre
            · rename_i hfr
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
              obtain ⟨sp, ls, hsp, hge, -, -⟩ := hfa s (List.contains_iff_mem.mp hms)
              rw [← hslot p s hs] at hsp
              have ⟨_, hsp_el⟩ := spineOf_elements_of_refsOk (hσ p) hsp
              simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, hsp_el, beq_iff_eq, Option.some.injEq] at hm
              omega
            · split at hre <;> cases hre
          | cons _ _ => simp [rewriteSpecEntry] at hre
        | cells p =>
          simp only [rewriteSpecEntry] at hre
          split at hre
          · rename_i hfr
            obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
            obtain ⟨sp, ls, hsp, -, hls, hcs⟩ := hfa s (List.contains_iff_mem.mp hms)
            rw [← hslot p s hs] at hsp
            have hmemc : some l ∈ spineCells h (σ p) := by simpa [EffectRegion.mem, Region.mem] using hm
            have hmem' : some l ∈ entriesAt h (some sp) := by
              unfold spineCells at hmemc
              have ⟨hnod, _⟩ := spineOf_elements_of_refsOk (hσ p) hsp
              have hlk := Footprints.spineOf_lookup hsp
              rw [hlk, hnod] at hmemc; simpa [entriesAt] using hmemc
            simp only [entriesAt, hls, Option.bind_some, spineEntries, Option.getD_some] at hmem'
            have := hcs l hmem'; omega
          · split at hre <;> cases hre
        | pathCells p q =>
          cases q with
          | nil =>
            simp only [rewriteSpecEntry] at hre
            split at hre
            · rename_i hfr
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
              obtain ⟨sp, ls, hsp, -, hls, hcs⟩ := hfa s (List.contains_iff_mem.mp hms)
              rw [← hslot p s hs] at hsp
              have hmemc : some l ∈ spineCells h (σ p) := by simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm
              have hmem' : some l ∈ entriesAt h (some sp) := by
                unfold spineCells at hmemc
                have ⟨hnod, _⟩ := spineOf_elements_of_refsOk (hσ p) hsp
                have hlk := Footprints.spineOf_lookup hsp
                rw [hlk, hnod] at hmemc; simpa [entriesAt] using hmemc
              simp only [entriesAt, hls, Option.bind_some, spineEntries, Option.getD_some] at hmem'
              have := hcs l hmem'; omega
            · split at hre <;> cases hre
          | cons _ _ => simp [rewriteSpecEntry] at hre
        | field p k =>
          simp only [rewriteSpecEntry] at hre
          split at hre
          · rename_i hfr
            simp only [Bool.and_eq_true, beq_iff_eq] at hfr
            obtain ⟨rfl, hfr⟩ := hfr
            obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
            obtain ⟨sp, ls, hsp, hge, -, -⟩ := hfa s (List.contains_iff_mem.mp hms)
            rw [← hslot p s hs] at hsp
            have hlk := Footprints.spineOf_lookup hsp
            simp only [EffectRegion.mem, Region.mem, hlk, beq_iff_eq, Option.some.injEq] at hm
            omega
          · split at hre <;> cases hre
        | path p q k =>
          cases q with
          | nil =>
            simp only [rewriteSpecEntry] at hre
            split at hre
            · rename_i hfr
              simp only [Bool.and_eq_true, beq_iff_eq] at hfr
              obtain ⟨rfl, hfr⟩ := hfr
              obtain ⟨s, hs, hms⟩ := option_any_eq_true hfr
              obtain ⟨sp, ls, hsp, hge, -, -⟩ := hfa s (List.contains_iff_mem.mp hms)
              rw [← hslot p s hs] at hsp
              have hlk := Footprints.spineOf_lookup hsp
              simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, hlk, beq_iff_eq, Option.some.injEq] at hm
              omega
            · split at hre <;> cases hre
          | cons _ _ => simp [rewriteSpecEntry] at hre
        | fields p => simp only [rewriteSpecEntry] at hre; split at hre <;> cases hre
        | pathFields p q =>
          cases q with
          | nil => simp only [rewriteSpecEntry] at hre; split at hre <;> cases hre
          | cons _ _ => simp [rewriteSpecEntry] at hre
        | _ => simp [rewriteSpecEntry] at hre
      | _ => simp [rewriteSpecEntry] at hre
  unfold EffectSpec.bnd
  cases hc1 : csp.cov (isConfined W) σ h l with
  | nil =>
    cases hc2 : (rewriteSpecWith pre slotOf csp).cov (isConfined W) σ h l with
    | nil => simp only [rewriteSpecWith]; cases csp.dflt <;> rfl
    | cons c2 cs2 =>
      have hc2_mem : c2 ∈ (rewriteSpecWith pre slotOf csp).cov (isConfined W) σ h l := by rw [hc2]; exact .head _
      obtain ⟨e', he', hce'⟩ := List.mem_map.mp hc2_mem
      obtain ⟨he'm, hm'⟩ := List.mem_filter.mp he'
      obtain ⟨⟨R, δ⟩, heS, hre⟩ := List.mem_filterMap.mp he'm
      have hge_dflt : csp.dflt.le e'.2 = true := by
        cases hEq : (e' == (R, δ)) with
        | true =>
          have := eq_of_beq hEq; subst this
          have hmem1 : δ ∈ csp.cov (isConfined W) σ h l :=
            List.mem_map.mpr ⟨(R, δ), List.mem_filter.mpr ⟨heS, hm'⟩, rfl⟩
          rw [hc1] at hmem1; cases hmem1
        | false =>
          exact (rewriteSpecEntry_props hre).2 (fun heq => by simp [heq] at hEq)
      rw [hce'] at hge_dflt
      exact change_le_trans_local hge_dflt (maxChanges_ge_mem (cs := c2 :: cs2) (.head _))
  | cons c1 cs1 =>
    refine maxChanges_le_of_all fun d hd => ?_
    have hd_mem : d ∈ csp.cov (isConfined W) σ h l := by rw [hc1]; exact hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd_mem
    obtain ⟨heS, hme⟩ := List.mem_filter.mp he
    obtain ⟨e', he'm, hme', hdeq⟩ := hmem_pres e heS hme
    have hmem2 : e.2 ∈ (rewriteSpecWith pre slotOf csp).cov (isConfined W) σ h l :=
      List.mem_map.mpr ⟨e', List.mem_filter.mpr ⟨he'm, hme'⟩, hdeq⟩
    cases hc2 : (rewriteSpecWith pre slotOf csp).cov (isConfined W) σ h l with
    | nil => rw [hc2] at hmem2; cases hmem2
    | cons x xs => rw [hc2] at hmem2; exact maxChanges_ge_mem hmem2


private theorem rewriteCalleeSpec_bnd_le {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {ρ σ : Env} {pre : SpecNode} {t : Tm} {csp : CallEffects.EffectSpec}
    (hmod : ∀ l < initial.length, isConfined W l = isConfined W₀ l)
    (hσ : RootsOk W σ)
    (hslot : ∀ p s, callPosSlot t p = some s → σ p = ρ s)
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j))
    (hmo : ∀ j ∈ pre.modOwned, ConfinedOrFresh initial.length W₀ (ρ j))
    (hma : ∀ j ∈ pre.modOwnedArr, ConfinedOrFreshArr initial.length W₀ h (ρ j))
    {l : Nat} (hlt₀ : l < initial.length) :
    (csp.bnd (isConfined W) σ h l).le ((rewriteCalleeSpec pre t csp).bnd (isConfined W) σ h l) = true :=
  rewriteSpecWith_bnd_le hmod hσ hslot hfa hmo hma hlt₀

/-- **Single-node soundness on normal return / normal exit**: if `checkNode` accepts
and `SpecAt` holds on entry to `l`, then after normal execution of `node.expression`
to `v` in `h'`, `spec.Holds entry initial h'` holds, `freshRegion` implies
`FreshRegionAt initial.length h' v` when `node.continuation = .ret`, and `SpecAt`
holds at every normal exit target. -/
theorem checkNode_sound_normal_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv = true)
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
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    spec.Holds (isConfined W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  unfold checkNode at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  cases hsc : stepCheck G images codes sums spec (onThrow || node.handler.isSome) c node stepK deriv (tbl.at l) with
  | none => rw [hsc] at hchk; cases hchk
  | some post =>
    rw [hsc] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hretOk, hnormOk⟩, _⟩ := hchk
    have hlen_step : s.h.length ≤ h'.length := steps_len_le hsteps
    have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len hlen_step
    have hpost_core :
        spec.Holds (isConfined W₀) ε.env ε.heap h' ∧
        (∀ p ∈ post.links, HeapKnowledge.readPath ε.heap (ε.env p.2.1) p.2.2 = some (push v ρ p.1)) ∧
        (∀ j ∈ post.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c', some c' ∈ ls → ε.heap.length ≤ c') ∧
        (∀ j ∈ post.freshArr, FreshRegionAt ε.heap.length h' (push v ρ j)) ∧
        (∀ p ∈ post.orFresh, OrFreshPath ε.heap h' (ε.env p.2.1) p.2.2 (push v ρ p.1)) ∧
        (∀ p ∈ post.orFreshCell,
          FreshObjectAt ε.heap.length (push v ρ p.1) ∧
          ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
            h'[loc]? = some u ∧ OrFreshPath ε.heap h' (ε.env p.2.1) p.2.2 u) ∧
        (∀ j ∈ post.modOwned, ConfinedOrFresh ε.heap.length W₀ (push v ρ j)) ∧
        (∀ j ∈ post.modOwnedArr, ConfinedOrFreshArr ε.heap.length W₀ h' (push v ρ j)) ∧
        (∀ j ∈ post.modNested, ConfinedNested ε.heap.length W₀ (push v ρ j)) ∧
        (∀ j ∈ post.modLazy,
          ConfinedOrFresh ε.heap.length W₀ (push v ρ j) ∧
          ∃ loc, (fieldsOf (push v ρ j)).lookup cellKey = some loc ∧
            ∀ u, h'[loc]? = some u →
            ConfinedOrFreshArr ε.heap.length W₀ h' u) ∧
        (∀ p ∈ post.modGetFn, ConfinedGetPair ε.heap.length W₀ (push v ρ p.1) (push v ρ p.2)) := by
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
        have hholds' : spec.Holds (isConfined W₀) ε.env ε.heap h' :=
          EffectSpec.compose_step hsat.holds hpost_nil (fun _ hm => by cases hm)
        have hse_nil : stepSpinesExtend [] = true := rfl
        have hkc_nil : stepKeepsCellKey [] = true := rfl
        have hsh_l := shift_links_ok (v := v) hsat.links
        have hsh_fs := shift_freshSpines_ok (v := v) hsat.freshSpines
        have hsh_fa := shift_freshArr_of_post (v := v) hse_nil hsat.len s.ok hρ hpost_nil hsat.freshArr
        have hsh_of := shift_orFresh_of_post (v := v) hse_nil hsat.len s.ok hρ hρ hpost_nil hsat.orFresh
        have hsh_ofc := shift_orFreshCell_of_post (v := v) hse_nil hkc_nil hsat.len s.ok hρ hρ hpost_nil hsat.orFreshCell
        have hsh_mo := shift_modOwned_ok (v := v) hsat.modOwned
        have hsh_ma := shift_modOwnedArr_of_post (v := v) hse_nil hsat.len s.ok hρ hρ hpost_nil hsat.modOwnedArr
        have hsh_mn := shift_modNested_ok (v := v) hsat.modNested
        have hsh_ml := shift_modLazy_of_post (v := v) hse_nil hkc_nil hsat.len s.ok hρ hρ hpost_nil hsat.modLazy
        have hsh_mg := shift_modGetFn_ok (v := v) hsat.modGetFn
        have hvar_eq : ∀ j, node.expression = .var j → v = ρ j := by
          intro j heq
          have hjlt : j < c.context.length := by
            have := h1.2; rw [heq] at this; simpa [ProgramCertificates.checkScope] using this
          rw [heq] at hsteps; simp only [instantiate] at hsteps
          exact (steps_val_eq (hval_lt j hjlt) hsteps).2
        refine ⟨hholds', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
                    exact (hcell v hget).1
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
                    rw [hh_eq]; exact hcell v hget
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
              have hholds' : spec.Holds (isConfined W₀) ε.env ε.heap h' := by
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
              refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
                shift_freshArr_of_post hse_cell hsat.len s.ok hρ hpost_cell hsat.freshArr,
                shift_orFresh_of_post hse_cell hsat.len s.ok hρ hρ hpost_cell hsat.orFresh, ?_,
                shift_modOwned_ok hsat.modOwned,
                shift_modOwnedArr_of_post hse_cell hsat.len s.ok hρ hρ hpost_cell hsat.modOwnedArr,
                shift_modNested_ok hsat.modNested,
                (fun _ h => by cases h),
                shift_modGetFn_ok hsat.modGetFn⟩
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
      have ⟨hinst_m, hdense_m, hfield_m, helem_m⟩ := hnonPure h1f
      cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
      | some i =>
        rw [h3] at hsc; dsimp only at hsc
        split at hsc
        · rename_i hfit
          cases hsc
          have hspe := ExpressionEffects.denseWriteSlot_sound h3 he s.ok hkS (hinst_m.symm ▸ hsafe)
          have hpost_m : Post (ExpressionEffects.elemWriteFrame i .keep) ρm s.h h' :=
            GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hinst_m.symm ▸ hsteps) hval
          have hpost : Post (ExpressionEffects.elemWriteFrame i .keep) ρ s.h h' := by
            have hi_eq := hdense_m i h3
            refine ⟨hpost_m.1, fun loc u hu => ?_⟩
            obtain ⟨u', hu', hr⟩ := hpost_m.2 loc u hu
            refine ⟨u', hu', hr.imp_right ?_⟩
            rintro ⟨e, he_m, hmem, hch⟩
            refine ⟨e, he_m, ?_, hch⟩
            simp only [ExpressionEffects.elemWriteFrame, List.mem_cons, List.not_mem_nil, or_false] at he_m
            rcases he_m with rfl | rfl <;> simpa [Footprints.Region.mem, hi_eq] using hmem
          have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
          have hholds' := stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb
            (fun _ _ h => Option.some.inj h ▸ rfl) hsat.modOwned hsat.modOwnedArr hfit
          have hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
          have hkc : stepKeepsCellKey (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
          exact ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
            shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr,
            shift_orFresh_of_post hse hsat.len s.ok hρ hρ hpost hsat.orFresh,
            shift_orFreshCell_of_post hse hkc hsat.len s.ok hρ hρ hpost hsat.orFreshCell,
            shift_modOwned_ok hsat.modOwned,
            shift_modOwnedArr_of_post hse hsat.len s.ok hρ hρ hpost hsat.modOwnedArr,
            shift_modNested_ok hsat.modNested,
            shift_modLazy_of_post hse hkc hsat.len s.ok hρ hρ hpost hsat.modLazy,
            shift_modGetFn_ok hsat.modGetFn⟩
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
            have hspe := ExpressionEffects.fieldWriteStep_sound h4 he s.ok (hinst_m.symm ▸ hsafe)
            have hpost_m : Post (ExpressionEffects.fieldWriteFrame i f) ρm s.h h' :=
              (GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hinst_m.symm ▸ hsteps) hval).1
            have hpost : Post (ExpressionEffects.fieldWriteFrame i f) ρ s.h h' := by
              have hi_eq := hfield_m i f h4
              refine ⟨hpost_m.1, fun loc u hu => ?_⟩
              obtain ⟨u', hu', hr⟩ := hpost_m.2 loc u hu
              refine ⟨u', hu', hr.imp_right ?_⟩
              rintro ⟨e, he_m, hmem, hch⟩
              refine ⟨e, he_m, ?_, hch⟩
              simp only [ExpressionEffects.fieldWriteFrame, List.mem_singleton] at he_m
              subst he_m; simpa [Footprints.Region.mem, hi_eq] using hmem
            have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
            have hholds' := stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb
              (fun _ _ h => Option.some.inj h ▸ rfl) hsat.modOwned hsat.modOwnedArr hfit
            refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, ?_,
              shift_modOwned_ok hsat.modOwned, ?_, shift_modNested_ok hsat.modNested, ?_, shift_modGetFn_ok hsat.modGetFn⟩
            · intro j hj
              by_cases hse : stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hse, ↓reduceIte] at hj
                exact shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr j hj
              · simp only [hse] at hj; cases hj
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
                exact shift_modLazy_of_post hkc.1 hkc.2 hsat.len s.ok hρ hρ hpost hsat.modLazy j hj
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
                      obtain ⟨⟨rfl, hult⟩, humem⟩ := hmatch
                      have hoilt : oi < c.context.length := by
                        simp only [ExpressionEffects.fieldWriteStep, HeapExpressionRules.writeSlots] at h4
                        cases hoig : c.context[oi]? with
                        | none => simp [hoig] at h4
                        | some _ => exact (List.getElem?_eq_some_iff.mp hoig).1
                      simp only [instantiate] at hsteps
                      exact shift_modLazy_of_writeArr hse hsat.len s.ok hρ (hval_lt oi hoilt) (hval_lt u hult)
                        (hρ u) hval hpost hsteps (hsat.modOwnedArr u humem) hsat.modLazy j hj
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
              have hspe := ExpressionEffects.elemWriteStep_sound h5 he s.ok (hinst_m.symm ▸ hsafe)
              have hpost_m : Post (ExpressionEffects.elemWriteFrame i δ) ρm s.h h' :=
                (GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn (hinst_m.symm ▸ hsteps) hval).1
              have hpost : Post (ExpressionEffects.elemWriteFrame i δ) ρ s.h h' := by
                have hi_eq := helem_m i δ h5
                refine ⟨hpost_m.1, fun loc u hu => ?_⟩
                obtain ⟨u', hu', hr⟩ := hpost_m.2 loc u hu
                refine ⟨u', hu', hr.imp_right ?_⟩
                rintro ⟨e, he_m, hmem, hch⟩
                refine ⟨e, he_m, ?_, hch⟩
                simp only [ExpressionEffects.elemWriteFrame, List.mem_cons, List.not_mem_nil, or_false] at he_m
                rcases he_m with rfl | rfl <;> simpa [Footprints.Region.mem, hi_eq] using hmem
              have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
              have hholds' := stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb
                (fun _ _ h => Option.some.inj h ▸ rfl) hsat.modOwned hsat.modOwnedArr hfit
              have hkc : stepKeepsCellKey (ExpressionEffects.elemWriteFrame i δ) = true := by
                cases δ <;> rfl
              refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, ?_,
                shift_modOwned_ok hsat.modOwned, ?_, shift_modNested_ok hsat.modNested, ?_, shift_modGetFn_ok hsat.modGetFn⟩
              · intro j hj
                by_cases hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hse, ↓reduceIte] at hj
                  exact shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr j hj
                · simp only [hse] at hj; cases hj
              · intro p hp
                by_cases hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hse, ↓reduceIte] at hp
                  exact shift_orFresh_of_post hse hsat.len s.ok hρ hρ hpost hsat.orFresh p hp
                · simp only [hse] at hp; cases hp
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
                  exact shift_modLazy_of_post_within hsw_ok hkc hsat.len s.ok hρ hρ hpost (fun _ h => by cases h) hsat.modLazy j hj
                · simp only [hsw_ok] at hj; cases hj
            · cases hsc
          | none =>
            rw [h5] at hsc; dsimp only at hsc
            -- Branch 6: Call with checked derivation `deriv`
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
                    cases hsc
                    have hsp_call := call_deriv_safePost hdc_ops.1 hdc_ops.2 heff hcodes hsums he hkS (hinst_m.symm ▸ href)
                    have hcp := GraphCode.returnsPost_of_safePost hsp_call k h' v hkn (hinst_m.symm ▸ hsteps) hval
                    rw [hinst_m] at hcp
                    let σ := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
                      (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression))
                    have hσ_ok : RootsOk s.W σ := callEnv_refsOk href
                    have hpost : Post eff.schema.normal.frame σ s.h h' :=
                      CallEffects.Effect.callPost_within hcp
                    simp only [callFitsSpec, Bool.and_eq_true, Bool.or_eq_true] at hcf
                    have hholds' : spec.Holds (isConfined W₀) ε.env ε.heap h' := by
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
                          refine spec_compose_spec hok₀ hρ₀ hmod hwf hwfR hcov hkeeps hsat.holds hcall_sp.1 fun m hmlt u hu => ?_
                          obtain ⟨w, hw, hch⟩ := hcall_sp.2 m u hu
                          have hle1 := rewriteCalleeSpec_bnd_le (csp := csp) hmod hσ_ok (fun p sl hsl => callPosSlot_sound hsl)
                            hsat.freshArr hsat.modOwned hsat.modOwnedArr hmlt
                          have hle2 := EffectSpec.bnd_renameM_le (modLoc := isConfined s.W) hsub (rewriteCalleeSpec (tbl.at l) node.expression csp) s.h m
                          exact ⟨w, hw, hch.mono (change_le_trans_local hle1 hle2)⟩
                      · have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hσ_ok hwf hsat
                          (fun p sl hsl => callPosSlot_sound hsl)
                        exact stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hσ_ok hroles hwf hsat.holds hpost hreb
                          (fun p sl hsl => callPosSlot_sound hsl) hsat.modOwned hsat.modOwnedArr hsf
                    refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, ?_,
                      ?_, ?_, shift_modNested_ok hsat.modNested, ?_, shift_modGetFn_ok hsat.modGetFn⟩
                    · intro j hj
                      simp only [List.mem_append] at hj
                      rcases hj with hj | hj
                      · by_cases hfr_res : eff.schema.normal.freshRegionResult = true
                        · simp only [hfr_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
                          obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := CallEffects.Effect.callPost_freshRegion hfr_res hcp
                          exact ⟨sp, ls, hsp, Nat.le_trans hsat.len hge, hls, fun c' hc' => Nat.le_trans hsat.len (hcs c' hc')⟩
                        · simp only [hfr_res] at hj; cases hj
                      · by_cases hse : stepSpinesExtend eff.schema.normal.frame = true
                        · simp only [hse, ↓reduceIte] at hj
                          exact shift_freshArr_of_post hse hsat.len s.ok hσ_ok hpost hsat.freshArr j hj
                        · simp only [hse] at hj; cases hj
                    · intro p hp
                      by_cases hse : stepSpinesExtend eff.schema.normal.frame = true
                      · simp only [hse, ↓reduceIte] at hp
                        exact shift_orFresh_of_post hse hsat.len s.ok hσ_ok hρ hpost hsat.orFresh p hp
                      · simp only [hse] at hp; cases hp
                    · intro p hp
                      by_cases hkc : (stepSpinesExtend eff.schema.normal.frame &&
                          stepKeepsCellKey eff.schema.normal.frame) = true
                      · simp only [hkc, ↓reduceIte] at hp
                        simp only [Bool.and_eq_true] at hkc
                        exact shift_orFreshCell_of_post hkc.1 hkc.2 hsat.len s.ok hσ_ok hρ hpost hsat.orFreshCell p hp
                      · simp only [hkc] at hp; cases hp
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
                      by_cases hsw_ok : stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures = true
                      · simp only [hsw_ok, ↓reduceIte] at hj
                        exact shift_modOwnedArr_of_post_within hsw_ok hsat.len s.ok hσ_ok hρ hpost
                          (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.modOwnedArr j hj
                      · simp only [hsw_ok] at hj; cases hj
                    · intro j hj
                      by_cases hkl : (stepSpinesWithin eff.schema.normal.frame eff.schema.normal.ensures &&
                          stepKeepsCellKey eff.schema.normal.frame) = true
                      · simp only [hkl, ↓reduceIte] at hj
                        simp only [Bool.and_eq_true] at hkl
                        exact shift_modLazy_of_post_within hkl.1 hkl.2 hsat.len s.ok hσ_ok hρ hpost
                          (fun x hx => CallEffects.Effect.callPost_spineWithin hx hcp) hsat.modLazy j hj
                      · simp only [hkl] at hj; cases hj
                  · cases hsc
              · cases hsc
    obtain ⟨hholds', hlinks', hfs', hfa', hof', hofc', hmo', hma', hmn', hml', hmg'⟩ := hpost_core
    refine ⟨hholds', ?_, ?_⟩
    · intro hret hfr
      rw [hret] at hretOk
      simp only [hfr, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hretOk
      simpa [push] using hfa' 0 hretOk
    · intro t pushed hmem
      have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
      obtain ⟨m, hm, U, hWext, hvref⟩ := safe_steps_world hkn hsteps hsafe
      have hroots : RootsOk U (push v ρ) := fun j => match j with
        | 0 => hvref
        | j + 1 => RefsOk_mono hWext (RefsOk_trunc hm (hρ j))
      exact specAt_edge hedge hwf hok₀ hρ₀ hroots hholds' hlen' hlinks' hfs' hfa' hof' hofc' hmo' hma' hmn' hml' hmg'

theorem checkNode_sound_normal {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv = true)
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
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    spec.Holds (isConfined W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' :=
  checkNode_sound_normal_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    he.1 (fun _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    hsat hsafe href hval hsteps hkn

/-- **Single-node soundness on exceptional exit** (generalized for masked typing). -/
theorem checkNode_sound_handler_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρm s.n s.W)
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
    ((onThrow = true ∨ node.handler.isSome = true) → spec.Holds (isConfined W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  unfold checkNode at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  cases hsc : stepCheck G images codes sums spec (onThrow || node.handler.isSome) c node stepK deriv (tbl.at l) with
  | none => rw [hsc] at hchk; cases hchk
  | some post =>
    rw [hsc] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨_, _⟩, hhandOk⟩ := hchk
    have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len (steps_len_le hsteps)
    have hholds_exc : (onThrow || node.handler.isSome) = true → spec.Holds (isConfined W₀) ε.env ε.heap h' := by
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
      have hinst_m := hnonPure h1f h1bf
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
      cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
      | some i =>
        have hspe := ExpressionEffects.denseWriteSlot_sound h3 he s.ok hkS (hinst_m.symm ▸ hsafe)
        have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_m.symm ▸ hsteps) hraise
        rw [heq]; exact hsat.holds
      | none =>
        rw [h3] at hsc; dsimp only at hsc
        cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
        | some ifp =>
          have hspe := ExpressionEffects.fieldWriteStep_sound h4 he s.ok (hinst_m.symm ▸ hsafe)
          have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_m.symm ▸ hsteps) hraise
          rw [heq]; exact hsat.holds
        | none =>
          rw [h4] at hsc; dsimp only at hsc
          cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
          | some idp =>
            have hspe := ExpressionEffects.elemWriteStep_sound h5 he s.ok (hinst_m.symm ▸ hsafe)
            have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_m.symm ▸ hsteps) hraise
            rw [heq]; exact hsat.holds
          | none =>
            rw [h5] at hsc; dsimp only at hsc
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
                    have hspe := call_deriv_safePostExc hdc_ops.1 hdc_ops.2 heff hcodes hsums he hkS (hinst_m.symm ▸ href)
                    have hce := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn (hinst_m.symm ▸ hsteps) hraise
                    rw [hinst_m] at hce
                    let σ := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
                      (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression))
                    have hσ_ok : RootsOk s.W σ := callEnv_refsOk href
                    have hpost : Post eff.schema.exceptional.frame σ s.h h' :=
                      CallEffects.Effect.callExc_exitFrame hce
                    simp only [callFitsSpec, Bool.and_eq_true, Bool.or_eq_true, hneed, Bool.not_true,
                      Bool.false_or] at hcf
                    have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hσ_ok hwf hsat
                      (fun p sl hsl => callPosSlot_sound hsl)
                    exact stepFrameFitsSpecMod_sound hok₀ hρ₀ s.ok hσ_ok hroles hwf hsat.holds hpost hreb
                      (fun p sl hsl => callPosSlot_sound hsl) hsat.modOwned hsat.modOwnedArr hcf.2
                  · cases hsc
              · cases hsc
    refine ⟨fun h => hholds_exc (Bool.or_eq_true_iff.mpr h), fun t ht => ?_⟩
    have hh' : spec.Holds (isConfined W₀) ε.env ε.heap h' := hholds_exc (by simp [ht])
    rw [ht] at hhandOk
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hhandOk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hfs, hfa⟩, hof⟩, hofc⟩, hma⟩, hml⟩, hlinks⟩, hmo⟩, hmn⟩, hmg⟩ := hhandOk
    refine ⟨hh', hlen', ?_, (fun j hj => by rw [hfs] at hj; cases hj),
      (fun j hj => by rw [hfa] at hj; cases hj),
      (fun p hp => by rw [hof] at hp; cases hp),
      (fun p hp => by rw [hofc] at hp; cases hp),
      ?_, (fun j hj => by rw [hma] at hj; cases hj), ?_,
      (fun j hj => by rw [hml] at hj; cases hj), ?_⟩
    · intro p hp
      have h1 := hlinks p hp
      cases hs : PointClaims.slot t.mapping p.1 with
      | zero => rw [hs] at h1; cases h1
      | succ j =>
        rw [hs] at h1
        have hmem := List.contains_iff_mem.mp h1
        simpa [mapEnv, hs, push] using hsat.links (j, p.2) hmem
    · intro j hj
      have h1 := hmo j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.modOwned j₀ (List.contains_iff_mem.mp h1)
    · intro j hj
      have h1 := hmn j hj
      cases hs : PointClaims.slot t.mapping j with
      | zero => rw [hs] at h1; cases h1
      | succ j₀ =>
        rw [hs] at h1
        simpa [mapEnv, hs, push] using hsat.modNested j₀ (List.contains_iff_mem.mp h1)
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

theorem checkNode_sound_handler {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    ((onThrow = true ∨ node.handler.isSome = true) → spec.Holds (isConfined W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' :=
  checkNode_sound_handler_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles he hkS
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    (fun _ _ => rfl) hsat hsafe href hraise hsteps hkn

/-- Soundness of `checkNode` on normal return / normal exit with an optional
externally verified caller-slot `extraSpec` (generalized for masked typing). -/
theorem checkNode_sound_normal_extra_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec = true)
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
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    {T : Fam}
    (hsafe : Safe (excOf G) T s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n)
    (hextra : ∀ csp, extraSpec = some csp → csp.Holds (isConfined s.W) ρ s.h h') :
    spec.Holds (isConfined W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  cases hes : extraSpec with
  | none =>
    rw [hes] at hchk
    exact checkNode_sound_normal_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS
      hval_lt hscoped (hnonPure hes) hsat hsafe href hval hsteps hkn
  | some csp =>
    rw [hes] at hchk
    have hc_holds := hextra csp hes
    unfold checkNode at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases hfits : extraFitsSpec spec (onThrow || node.handler.isSome) (tbl.at l) csp with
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
      have hholds' : spec.Holds (isConfined W₀) ε.env ε.heap h' := by
        refine spec_compose_spec hok₀ hρ₀ hmod hwf hwfR hcov hkeeps hsat.holds hc_holds.1 fun m hmlt u hu => ?_
        obtain ⟨w, hw, hch⟩ := hc_holds.2 m u hu
        have hle1 := rewriteSpecWith_bnd_le (slotOf := some) (csp := csp) hmod hρ
          (fun _ _ hs => by cases hs; rfl) hsat.freshArr hsat.modOwned hsat.modOwnedArr hmlt
        have hle2 := EffectSpec.bnd_renameM_le (modLoc := isConfined s.W) hsub (rewriteSpecWith (tbl.at l) some csp) s.h m
        exact ⟨w, hw, hch.mono (change_le_trans_local hle1 hle2)⟩
      refine ⟨hholds', fun hret hfr => ?_, fun t pushed hmem => ?_⟩
      · rw [hret] at hretOk; simp [hfr] at hretOk
      · have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
        obtain ⟨mU, hmU, U, hWext, hvU⟩ := safe_steps_world hkn hsteps hsafe
        have hroots' : RootsOk U (push v ρ) := fun i => by
          cases i with
          | zero => exact hvU
          | succ j => exact RefsOk_mono hWext (RefsOk_trunc hmU (hρ j))
        exact specAt_edge hedge hwf hok₀ hρ₀ hroots' hholds' hlen'
          (shift_links_ok hsat.links)
          (shift_freshSpines_ok hsat.freshSpines)
          (fun _ hj => by cases hj)
          (fun _ hp => by cases hp)
          (fun _ hp => by cases hp)
          (shift_modOwned_ok hsat.modOwned)
          (fun _ hj => by cases hj)
          (shift_modNested_ok hsat.modNested)
          (fun _ hj => by cases hj)
          (shift_modGetFn_ok hsat.modGetFn)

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
    (hextra : ∀ csp, extraSpec = some csp → csp.Holds (isConfined s.W) ρ s.h h') :
    spec.Holds (isConfined W₀) ε.env ε.heap h' ∧
    (node.continuation = .ret → freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' :=
  checkNode_sound_normal_extra_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    he.1 (fun _ _ => ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    hsat hsafe href hval hsteps hkn hextra

/-- Soundness of `checkNode` on throw / handler exit with an optional
`extraSpec` (generalized for masked typing). -/
theorem checkNode_sound_handler_extra_gen {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ ρm : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv (fun _ => false) extraSpec = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρm s.n s.W)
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
    (onThrow = true ∨ node.handler.isSome = true → spec.Holds (isConfined W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  cases hes : extraSpec with
  | none =>
    rw [hes] at hchk
    exact checkNode_sound_handler_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles he hkS
      hval_lt (hnonPure hes) hsat hsafe href hraise hsteps hkn
  | some csp =>
    rw [hes] at hchk
    unfold checkNode at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases hfits : extraFitsSpec spec (onThrow || node.handler.isSome) (tbl.at l) csp with
    | false => simp [hfits] at hchk
    | true =>
      simp only [extraFitsSpec, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hfits
      obtain ⟨hon, hhn⟩ := hfits.1.1.1.1.1
      refine ⟨fun h => ?_, fun t ht => by simp [ht] at hhn⟩
      rcases h with h1 | h2
      · rw [h1] at hon; cases hon
      · rw [h2] at hhn; cases hhn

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
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec W₀ tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    (onThrow = true ∨ node.handler.isSome = true → spec.Holds (isConfined W₀) ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec W₀ tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' :=
  checkNode_sound_handler_extra_gen hchk hwf hcodes hsums hok₀ hρ₀ hroles he hkS
    (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1)
    (fun _ _ _ => rfl) hsat hsafe href hraise hsteps hkn

end Check

/-! ## Untrusted `Table` proposer -/

section Propose
variable {ι : Type} [DecidableEq ι]

def listInterP {α : Type} [BEq α] (a b : List α) : List α :=
  a.filter b.contains

def mergeSpecNode (spec : CallEffects.EffectSpec) (a b : SpecNode) : SpecNode :=
  let orFreshA := (a.orFresh ++ (if specSpinesGrow spec then a.links else [])).eraseDups
  let orFreshB := (b.orFresh ++ (if specSpinesGrow spec then b.links else [])).eraseDups
  let orFresh :=
    ((orFreshA.filter fun (j, x, q) => orFreshB.contains (j, x, q) || b.freshArr.contains j) ++
     (orFreshB.filter fun (j, _, _) => a.freshArr.contains j)).eraseDups
  { links := listInterP a.links b.links
    freshSpines := listInterP a.freshSpines b.freshSpines
    freshArr := listInterP a.freshArr b.freshArr
    orFresh := orFresh
    orFreshCell := listInterP a.orFreshCell b.orFreshCell
    modOwned := listInterP a.modOwned b.modOwned
    modOwnedArr := listInterP a.modOwnedArr b.modOwnedArr
    modNested := listInterP a.modNested b.modNested
    modLazy := listInterP a.modLazy b.modLazy
    modGetFn := listInterP a.modGetFn b.modGetFn }

def mapOutSpec (post : SpecNode) (pushed : Bool) (m : Mapping) (dstWidth : Nat) : SpecNode :=
  let src := fun j =>
    let k := PointClaims.slot m j
    if pushed then k else k + 1
  let slots := List.range dstWidth
  { links := slots.flatMap fun j =>
      (post.links.filter (·.1 == src j)).map fun (_, x, q) => (j, x, q)
    freshSpines := slots.filter fun j => post.freshSpines.contains (src j)
    freshArr := slots.filter fun j => post.freshArr.contains (src j)
    orFresh := slots.flatMap fun j =>
      (post.orFresh.filter (·.1 == src j)).map fun (_, x, q) => (j, x, q)
    orFreshCell := slots.flatMap fun j =>
      (post.orFreshCell.filter (·.1 == src j)).map fun (_, x, q) => (j, x, q)
    modOwned := slots.filter fun j => post.modOwned.contains (src j)
    modOwnedArr := slots.filter fun j => post.modOwnedArr.contains (src j)
    modNested := slots.filter fun j => post.modNested.contains (src j)
    modLazy := slots.filter fun j => post.modLazy.contains (src j)
    modGetFn := slots.flatMap fun j =>
      slots.filterMap fun r => if post.modGetFn.contains (src j, src r) then some (j, r) else none }

def mapHandlerSpec (pre : SpecNode) (m : Mapping) (dstWidth : Nat) : SpecNode :=
  let slots := List.range dstWidth
  { links := slots.flatMap fun j =>
      match PointClaims.slot m j with
      | 0 => []
      | k + 1 => (pre.links.filter (·.1 == k)).map fun (_, x, q) => (j, x, q)
    modOwned := slots.filter fun j =>
      match PointClaims.slot m j with
      | 0 => false
      | k + 1 => pre.modOwned.contains k
    modNested := slots.filter fun j =>
      match PointClaims.slot m j with
      | 0 => false
      | k + 1 => pre.modNested.contains k
    modGetFn := slots.flatMap fun j =>
      match PointClaims.slot m j with
      | 0 => []
      | k₁ + 1 =>
        slots.filterMap fun r =>
          match PointClaims.slot m r with
          | 0 => none
          | k₂ + 1 => if pre.modGetFn.contains (k₁, k₂) then some (j, r) else none }

/-- Inspect the callee type of a call expression in `c.context` to predict
whether its normal frame keeps spines extending, keeps spines within entry +
fresh locations, keeps `cellKey`, produces a fresh plain array region, and
produces a fresh object. Untrusted: `checkNode` checks the actual selected
effect. -/
def callEffectHints (G : NormalGraph ι) (c : PointClaim ι) (t : Tm) :
    Bool × Bool × Bool × Bool × Bool × Bool :=
  let effectsOfTy (F : Ty ι) : List CallEffects.Effect :=
    (expand G F).flatMap fun cl => match cl with
      | .arrs a v => a.map (·.effect) ++ v.map (·.effect)
      | .ctors a v => a.map (·.effect) ++ v.map (·.effect)
      | .callable _ _ a v _ => a.map (·.effect) ++ v.map (·.effect)
      | _ => []
  let fromClause (k : PropKey) (cl : PositiveNormalization.Clause (Ty ι)) : List CallEffects.Effect :=
    let fromMethods (ms : List (MethodMembers.Sig (Ty ι))) : List CallEffects.Effect :=
      (ms.filter (·.key == k)).flatMap fun m => m.calls.map (·.effect) ++ m.rests.map (·.effect)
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
  if effs.isEmpty then (false, false, false, false, false, false)
  else
    let extOk := effs.any fun e => stepSpinesExtend e.schema.normal.frame
    let withinOk := effs.any fun e => stepSpinesWithin e.schema.normal.frame e.schema.normal.ensures
    let keepsC := effs.any fun e => stepSpinesExtend e.schema.normal.frame && stepKeepsCellKey e.schema.normal.frame
    let keepsLazy := effs.any fun e => stepSpinesWithin e.schema.normal.frame e.schema.normal.ensures && stepKeepsCellKey e.schema.normal.frame
    let freshRes := effs.any fun e => e.schema.normal.freshRegionResult
    let freshObj := effs.any fun e => e.schema.normal.freshObjectResult
    (extOk, withinOk, keepsC, keepsLazy, freshRes, freshObj)

def proposeStep (G : NormalGraph ι) (spec : CallEffects.EffectSpec)
    (c : PointClaim ι) (node : Node) (pre : SpecNode) : SpecNode :=
  let width := c.context.length
  let sh := pre.shift
  let t := node.expression
  if Purity.inspectTerm t && ProgramCertificates.checkScope width t then
    let outLinks := match t with
      | .var j => (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | _ => []
    let outFreshSpines := match t with
      | .var j => if pre.freshSpines.contains j then [0] else []
      | .arrLit _ => [0]
      | _ => []
    let outFreshArr := match t with
      | .var j => if pre.freshArr.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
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
    let outModNested := match t with
      | .var j => if pre.modNested.contains j then [0] else []
      | _ => []
    let outModLazy := match t with
      | .var j => if pre.modLazy.contains j then [0] else []
      | _ => []
    let outModGetFn := match t with
      | .var j => (pre.modGetFn.filter (·.1 == j)).map fun (_, r) => (0, r + 1)
      | .readAt k (.var r) => if k == .str "get" && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | .letE (.readAt k (.var r)) (.makeAt (.bound (.var 0) (.var r') []) [] []) =>
        if k == .str "get" && r' == r + 1 && r < width && pre.modNested.contains r then [(0, r + 1)] else []
      | _ => []
    { links := outLinks ++ sh.links
      freshSpines := outFreshSpines ++ sh.freshSpines
      freshArr := outFreshArr ++ sh.freshArr
      orFresh := outOrFresh ++ sh.orFresh
      orFreshCell := outOrFreshCell ++ sh.orFreshCell
      modOwned := outModOwned ++ sh.modOwned
      modOwnedArr := outModOwnedArr ++ sh.modOwnedArr
      modNested := outModNested ++ sh.modNested
      modLazy := outModLazy ++ sh.modLazy
      modGetFn := outModGetFn ++ sh.modGetFn }
  else if isPureThrow width t then
    sh
  else if isFreshCellWrite width spec pre t then
    { sh with modLazy := [] }
  else if let some (i, f) := ExpressionEffects.fieldWriteStep G c.context t then
    let frame := ExpressionEffects.fieldWriteFrame i f
    let extOk := stepSpinesExtend frame
    let keepsC := extOk && stepKeepsCellKey frame
    let keepsLazy := keepsC || (extOk && match t with
      | .writeAt kw (.var _) (.var u) => kw == cellKey && u < width && pre.modOwnedArr.contains u
      | _ => false)
    { links := sh.links
      freshSpines := sh.freshSpines
      freshArr := if extOk then sh.freshArr else []
      orFresh := if extOk then sh.orFresh else []
      orFreshCell := if keepsC then sh.orFreshCell else []
      modOwned := sh.modOwned
      modOwnedArr := if extOk then sh.modOwnedArr else []
      modNested := sh.modNested
      modLazy := if keepsLazy then sh.modLazy else []
      modGetFn := sh.modGetFn }
  else if let some (i, δ) := ExpressionEffects.elemWriteStep G c.context t then
    let frame := ExpressionEffects.elemWriteFrame i δ
    let extOk := stepSpinesExtend frame
    let withinOk := stepSpinesWithin frame
    { links := sh.links
      freshSpines := sh.freshSpines
      freshArr := if extOk then sh.freshArr else []
      orFresh := if extOk then sh.orFresh else []
      orFreshCell := if extOk then sh.orFreshCell else []
      modOwned := sh.modOwned
      modOwnedArr := if withinOk then sh.modOwnedArr else []
      modNested := sh.modNested
      modLazy := if withinOk then sh.modLazy else []
      modGetFn := sh.modGetFn }
  else
    let (extOk, withinOk, keepsC, keepsLazy, freshRes, freshObj) := callEffectHints G c t
    let isNestedGet := match t with
      | .invoke (.var fi) (.var ri) _ => pre.modGetFn.contains (fi, ri)
      | _ => false
    { links := sh.links
      freshSpines := sh.freshSpines
      freshArr := (if freshRes then [0] else []) ++ (if extOk then sh.freshArr else [])
      orFresh := if extOk then sh.orFresh else []
      orFreshCell := if keepsC then sh.orFreshCell else []
      modOwned := (if freshObj || isNestedGet then [0] else []) ++ sh.modOwned
      modOwnedArr := if withinOk then sh.modOwnedArr else []
      modNested := sh.modNested
      modLazy := if keepsLazy then sh.modLazy else []
      modGetFn := sh.modGetFn }

/-- Propose an untrusted `Table` for checking `spec` on `(P, claims, start)` via
bounded greatest-fixed-point propagation from `start`, seeded with `ce`. -/
def proposeTable (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (spec : CallEffects.EffectSpec) (ce : ConfinedEntry := {})
    (skipNodes : Nat → Bool := fun _ => false) : Table := Id.run do
  let pArr := P.toArray
  let cArr := claims.toArray
  let n := pArr.size
  let mut reached : Array Bool := Array.replicate n false
  let mut nodes : Array SpecNode := Array.replicate n {}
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
      modNested := ce.modNested
      modLazy := ce.modLazy
    }
    inQueue := inQueue.set! start true
    queue := queue.push start
  let maxSteps := n * 16 + 64
  for _ in List.range maxSteps do
    if qHead >= queue.size then break
    let l := queue[qHead]!
    qHead := qHead + 1
    inQueue := inQueue.set! l false
    match pArr[l]?, cArr[l]? with
    | some node, some cl =>
      let pre := nodes.getD l {}
      let post := if skipNodes l then
          let sh := pre.shift
          { links := sh.links, freshSpines := sh.freshSpines,
            modOwned := sh.modOwned, modNested := sh.modNested, modGetFn := sh.modGetFn }
        else proposeStep G spec cl node pre
      for (t, pushed) in LocalConfinement.normalExits node do
        if t.label < n then
          let dstWidth := match cArr[t.label]? with | some dc => dc.context.length | none => 0
          let cand := mapOutSpec post pushed t.mapping dstWidth
          if !reached.getD t.label false then
            reached := reached.set! t.label true
            nodes := nodes.set! t.label cand
            if !inQueue.getD t.label false then
              inQueue := inQueue.set! t.label true
              queue := queue.push t.label
          else
            let old := nodes.getD t.label {}
            let merged := mergeSpecNode spec old cand
            if merged != old then
              nodes := nodes.set! t.label merged
              if !inQueue.getD t.label false then
                inQueue := inQueue.set! t.label true
                queue := queue.push t.label
      match node.handler with
      | none => pure ()
      | some t =>
        if t.label < n then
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
            let merged : SpecNode := { links := listInterP old.links cand.links }
            if merged != old then
              nodes := nodes.set! t.label merged
              if !inQueue.getD t.label false then
                inQueue := inQueue.set! t.label true
                queue := queue.push t.label
    | _, _ => pure ()
  return { nodes }

end Propose

end Verification.EffectSpecCheck



