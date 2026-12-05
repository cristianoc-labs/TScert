module

public import Verification.Programs.TolerantFramesComposeYields
public import Verification.Semantics.Framing.AdmissibleCells

@[expose] public section

/-! # Tolerant frames: unconditional soundness of checked local-object confinement

When `SinglePass.run` accepts with `confinement = some conf`, `SinglePass.run`
has checked `framed == conf.framed` and `SinglePass.checkWalkConfinement` on
every visited node of the walk. This module composes `LocalConfinement.checkNode_sound_normal`
and `LocalConfinement.checkNode_sound_handler` with the single pass's walk
infrastructure (`TolerantFramesComposeYields`, `TolerantFramesGuaranteeWalk`)
to prove the exact ordinary `Target.GraphGuarantee` with zero client trust.

`run_sound_pass` then dispatches `Target.RunCall.Accepts` between the unframed
theorem (`run_sound_checked_unframed`) and the confined theorem
(`run_sound_checked_confined`), proving `Target.RunSound ι`. -/

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement Verification.HeapObservations

section Helpers
variable {ι : Type} [DecidableEq ι]

/-- Every normal exit of `SinglePass.Exit.ofNode` is listed by `LocalConfinement.normalExits`. -/
private theorem mem_normalExits_of_exit {node : Node} {t : Target} {pushed : Bool}
    {observed : Option BranchRefinement.Observation} {promote : Option Bool}
    (h : SinglePass.Exit.normal t pushed observed promote ∈ SinglePass.Exit.ofNode node) :
    (t, pushed) ∈ LocalConfinement.normalExits node := by
  cases node with
  | mk expr cont hand =>
    cases hand <;> cases cont <;> simp [SinglePass.Exit.ofNode, LocalConfinement.normalExits] at h ⊢
    all_goals (try simp_all)
    all_goals (rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp)

private theorem mem_program_expr {E : List Tm} {K : List (Continuation × Option Target)} {node : Node}
    (h : node ∈ GraphCode.program E K) : node.expression ∈ E := by
  obtain ⟨⟨e, k, x⟩, hz, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip hz).1

/-- If `SinglePass.framedAt conf.framedFull l = some Ss`, then every spec `S ∈ Ss`
comes from `conf.framedNodes`, `conf.outsideNodes`, or `conf.modOutsideNodes`
(with non-empty `publicSlots` or `directPathsAt l`). -/
private theorem framedAt_confined {conf : LocalConfinement.Table} {l : Nat} {Ss : List Confinement.FrameSpec}
    (h : SinglePass.framedAt conf.framedFull l = some Ss) :
    ∀ S ∈ Ss,
      (l ∈ conf.framedNodes ∧ S = .footprint (Confinement.confinedFootprint (conf.at l).owned (conf.at l).ownedArr)) ∨
      (∃ w, (l, w) ∈ conf.outsideNodes ∧ S = .outside w (conf.at l).holders) ∨
      (∃ sp, (l, sp) ∈ conf.modOutsideNodes ∧
        let ncList := if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then (conf.at l).noConfined else []
        ((conf.at l).publicSlots ≠ [] ∨ conf.directPathsAt l ≠ [] ∨ ncList ≠ []) ∧
        S = .modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields (conf.directPathsAt l) ncList) := by
  simp only [SinglePass.framedAt, Option.map_eq_some_iff] at h
  obtain ⟨⟨l', Ss'⟩, hfind, hSs⟩ := h
  simp only at hSs
  subst hSs
  have hmem := List.mem_of_find?_eq_some hfind
  have heq : l' = l := by
    have := List.find?_some hfind
    simpa only [beq_iff_eq] using this
  subst heq
  simp only [LocalConfinement.Table.framedFull, List.mem_filterMap] at hmem
  obtain ⟨l₀, _, hpair⟩ := hmem
  split at hpair
  · cases hpair
  · simp only [Option.some.injEq, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    intro S hS
    simp only [LocalConfinement.Table.specsAtFull, List.mem_append, List.mem_filterMap, List.mem_filter] at hS
    rcases hS with (hs1 | hs2) | hs3
    · split at hs1
      · rename_i hc
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        simp only [List.mem_singleton] at hs1
        exact .inl ⟨hc.1, hs1⟩
      · cases hs1
    · obtain ⟨⟨l₁, w⟩, ⟨hm_out, hbeq⟩, hopt⟩ := hs2
      have hl1 : l₁ = l₀ := by simpa using hbeq
      subst hl1
      split at hopt
      · cases hopt
      · simp only [Option.some.injEq] at hopt
        exact .inr (.inl ⟨w, hm_out, hopt.symm⟩)
    · obtain ⟨⟨l₁, sp⟩, ⟨hm_mod, hbeq⟩, hopt⟩ := hs3
      have hl1 : l₁ = l₀ := by simpa using hbeq
      subst hl1
      dsimp only at hopt
      by_cases hne_emp : ((conf.at l₁).publicSlots.isEmpty && (conf.directPathsAt l₁).isEmpty &&
          (if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then (conf.at l₁).noConfined else []).isEmpty) = true
      · simp only [hne_emp, ↓reduceIte] at hopt; cases hopt
      · simp only [Bool.eq_false_iff.mpr hne_emp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hopt
        have hne : (conf.at l₁).publicSlots ≠ [] ∨ conf.directPathsAt l₁ ≠ [] ∨ (if conf.modHolders.isSome && conf.modConfinedEntry.isEmpty then (conf.at l₁).noConfined else []) ≠ [] := by
          by_cases hp : (conf.at l₁).publicSlots = []
          · by_cases hd : conf.directPathsAt l₁ = []
            · right; right; intro hn; exact hne_emp (by rw [hp, hd, hn]; rfl)
            · exact .inr (.inl hd)
          · exact .inl hp
        exact .inr (.inr ⟨sp, hm_mod, hne, hopt.symm⟩)

/-- `checkWalkConfinement` guarantees `checkStartConfinement`. -/
private theorem start_ok_of_walkConfinement {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start inputsLen : Nat} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    (h : SinglePass.checkWalkConfinement G I codes sums P claims start inputsLen conf w = true) :
    SinglePass.checkStartConfinement inputsLen start conf = true := by
  simp only [SinglePass.checkWalkConfinement, Bool.and_eq_true] at h
  exact h.1.1

/-- `checkStartConfinement` discharges `ConfinedAt` at `start` (empty `Priv`). -/
private theorem confinedAt_of_start {inputsLen start : Nat} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hst : SinglePass.checkStartConfinement inputsLen start conf = true) :
    LocalConfinement.ConfinedAt conf widthFn start ρ m₀ h := by
  simp only [SinglePass.checkStartConfinement, Bool.and_eq_true, List.isEmpty_iff] at hst
  obtain ⟨⟨⟨⟨⟨ho, ha⟩, hs⟩, _⟩, _⟩, _⟩ := hst
  refine ⟨fun _ => False, fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [ho] at hx; cases hx
  · intro x hx; rw [ha] at hx; cases hx
  · intro x hx; rw [hs] at hx; cases hx
  · intro _ _ _ _ _ hf; exact hf

/-- `checkStartConfinement` discharges `OldPublicAt` at `start` from `PublicEntryHolds`. -/
private theorem oldPublicAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hst : SinglePass.checkStartConfinement inputsLen start conf = true)
    (hok : HeapOk k₀ W₀ h₀)
    (hpub : ModuleOwnership.PublicEntryHolds conf.modHolders inputsLen ρ W₀ h₀) :
    LocalConfinement.OldPublicAt conf start ρ W₀ h₀ h₀ := by
  simp only [SinglePass.checkStartConfinement, Bool.and_eq_true] at hst
  have hff : (conf.at start).freshFields = [] := List.isEmpty_iff.mp hst.1.2
  have h2 := hst.2
  cases hm : conf.modHolders with
  | none =>
    rw [hm] at h2
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h2
    exact LocalConfinement.oldPublicAt_empty h2.1 hff
  | some mh =>
    rw [hm] at h2 hpub
    obtain ⟨hcl, hdir⟩ := ModuleOwnership.oldPublic_of_entryPublic hok hpub
    refine ⟨fun _ => ⟨hcl, fun x hx => ?_⟩, fun x hx => by rw [hff] at hx; cases hx⟩
    have h1 := List.all_eq_true.mp h2 x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)

/-- `checkStartDirectPublic` discharges `DirectPublicAt` at `start` from `PublicEntryHolds`. -/
private theorem directPublicAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hst : SinglePass.checkStartDirectPublic inputsLen start conf = true)
    (hok : HeapOk k₀ W₀ h₀)
    (hpub : ModuleOwnership.PublicEntryHolds conf.modHolders inputsLen ρ W₀ h₀) :
    LocalConfinement.DirectPublicAt conf start ρ W₀ h₀ := by
  simp only [SinglePass.checkStartDirectPublic] at hst
  cases hm : conf.modHolders with
  | none =>
    rw [hm] at hst
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hst
    exact LocalConfinement.directPublicAt_empty hst.1
  | some mh =>
    rw [hm] at hst hpub
    obtain ⟨hcl, hdir⟩ := ModuleOwnership.oldPublic_of_entryPublic hok hpub
    refine fun _ => ⟨hcl, fun x hx => ?_⟩
    have h1 := List.all_eq_true.mp hst x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)

/-- `checkStartNoConfined` discharges `NoConfinedAt` at `start` from `PublicEntryHolds`
when `conf.modHolders.isSome = true`. -/
private theorem noConfinedAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hok : HeapOk k₀ W₀ h₀)
    (hpub : ModuleOwnership.PublicEntryHolds conf.modHolders inputsLen ρ W₀ h₀) :
    conf.modHolders.isSome = true →
    LocalConfinement.NoConfinedAt (fun _ => False) conf start ρ W₀ h₀ := by
  intro hms
  simp only [SinglePass.checkStartNoConfined, Bool.and_eq_true] at hst
  have hst2 := hst.2
  cases hm : conf.modHolders with
  | none => rw [hm] at hms; cases hms
  | some mh =>
    rw [hm] at hst2 hpub
    obtain ⟨Cl, hcl, hdir⟩ := ModuleOwnership.ClosedPublic.of_entryPublic hok hpub
    refine fun _ _ => ⟨Cl, fun _ hf => False.elim hf, hcl, fun x hx => ?_⟩
    cases hnp : conf.preservesPublicParams with
    | none =>
      rw [hnp] at hst2
      have h1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hst2).2 x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)
    | some np =>
      rw [hnp] at hst2
      have h1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hst2).2 x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
      exact hdir x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)

/-- `checkStartNoConfined` discharges `NoConfinedAt Cl₀` at `start` when
`conf.preservesPublicParams = some np`, `Cl₀` covers parameter slots `< np`,
and `PublicEntryHolds` holds when `conf.modHolders = some mh`. -/
private theorem noConfinedAt_of_start_pub {k₀ inputsLen start np : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap} {Cl₀ : Nat → Prop}
    (hnp : conf.preservesPublicParams = some np)
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hok : HeapOk k₀ W₀ h₀)
    (hpub : ModuleOwnership.PublicEntryHolds conf.modHolders inputsLen ρ W₀ h₀)
    (hcl₀ : ModuleOwnership.ClosedPublic W₀ h₀ Cl₀)
    (hargs : ∀ i, i < np → ModuleOwnership.DirectIn Cl₀ (ρ i)) :
    LocalConfinement.NoConfinedAt Cl₀ conf start ρ W₀ h₀ := by
  simp only [SinglePass.checkStartNoConfined, hnp, Bool.and_eq_true] at hst
  cases hm : conf.modHolders with
  | none =>
    rw [hm] at hst
    have hall := List.all_eq_true.mp hst.2.2
    refine fun _ _ => ⟨Cl₀, fun _ h => h, hcl₀, fun x hx => hargs x (decide_eq_true_eq.mp (hall x hx))⟩
  | some mh =>
    rw [hm] at hst hpub
    have hall := List.all_eq_true.mp hst.2.2
    obtain ⟨Clp, hclp, hdirp⟩ := ModuleOwnership.ClosedPublic.of_entryPublic hok hpub
    refine fun _ _ => ⟨fun l => Cl₀ l ∨ Clp l, fun _ h => Or.inl h,
      ModuleOwnership.ClosedPublic.union hcl₀ hclp, fun x hx => ?_⟩
    have h1 := hall x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact (hdirp x h1.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at h1; cases h1.2)).mono (fun _ => Or.inr)

/-- `checkStartNoConfined` discharges `ModConfinedAt` at `start` from the entry
slot confinement assumption. -/
private theorem modConfinedAt_of_start {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀}
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hmc : ∀ i ∈ conf.modConfinedEntry, ∀ k loc, (k, loc) ∈ Footprints.fieldsOf (ρ i) → isConfined W₀ loc = true) :
    LocalConfinement.ModConfinedAt conf start ρ W₀ := by
  simp only [SinglePass.checkStartNoConfined, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hst
  intro x hx k loc hkl
  exact hmc x (hst.1 x hx).2 k loc hkl

private theorem modConfinedAt_of_start_empty {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
    {ρ : Env} {W₀ : WorldT k₀}
    (hst : SinglePass.checkStartNoConfined inputsLen start conf = true)
    (hemp : conf.modConfinedEntry.isEmpty = true) :
    LocalConfinement.ModConfinedAt conf start ρ W₀ :=
  modConfinedAt_of_start hst fun i hi => by
    rw [List.isEmpty_iff.mp hemp] at hi; cases hi

/-- `checkWalkConfinement` gives `claims[l]? = some cl` and `LocalConfinement.checkNode = true`
for every visited label whose `P[l]?` and recorded `stepped` are known. -/
private theorem checkNode_of_walkConfinement {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start inputsLen : Nat} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    (h : SinglePass.checkWalkConfinement G I codes sums P claims start inputsLen conf w = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    ∃ cl, claims[l]? = some cl ∧
      LocalConfinement.checkNode G I codes sums claims conf l node cl st.stepK st.stepDeriv none false st.stepEffect = true := by
  simp only [SinglePass.checkWalkConfinement, Bool.and_eq_true] at h
  have hlt : l < P.length := by
    cases hlt : decide (l < P.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      have : P[l]? = none := List.getElem?_eq_none (by simpa using hlt)
      rw [this] at hP; cases hP
  have hall := List.all_eq_true.mp h.2 l (List.mem_range.mpr hlt)
  simp only [hlw, hvis, ↓reduceIte, hP, hst] at hall
  cases hcl : claims[l]? with
  | none => rw [hcl] at hall; cases hall
  | some cl =>
    rw [hcl] at hall
    exact ⟨cl, rfl, hall⟩

end Helpers

section ConfinedWalk
variable {ι : Type} [DecidableEq ι] [Hashable ι]

/-- Node assertion with the walk's mark, entry heap lower bound, role
preservation from `W₀`, local confinement invariant, and entry-old public
closure (`OldPublicAt`). -/
def confinedPreA {k₀ : Nat} (G : NormalGraph ι) (w : Walk ι) (startNames : List Nat)
    (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState)
    (ctx : Nat → List (Ty ι)) (stated : Nat → Option HeapKnowledge.Knowledge)
    (conf : LocalConfinement.Table) (widthFn : Nat → Nat)
    (Cl₀_pred : (Nat → Prop) → Prop := fun _ => False) (requireNc : Bool := false) : Nat → Assertion :=
  fun l ρ m s =>
    marked (passPreA G w startNames ε ctx stated) l ρ m s ∧
    ε.heap.length ≤ s.h.length ∧
    WBelow W₀ s ∧
    (∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc) ∧
    LocalConfinement.ConfinedAt conf widthFn l ρ ε.heap.length s.h ∧
    LocalConfinement.OldPublicAt conf l ρ W₀ ε.heap s.h ∧
    LocalConfinement.DirectPublicAt conf l ρ W₀ ε.heap ∧
    (conf.modHolders.isSome = true → conf.modConfinedEntry.isEmpty = true → LocalConfinement.NoConfinedAt (fun _ => False) conf l ρ s.W s.h) ∧
    (requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ → LocalConfinement.NoConfinedAt Cl₀ conf l ρ s.W s.h) ∧
    ((conf.modConfinedEntry.isEmpty = true ∨ requireNc = true) → LocalConfinement.ModConfinedAt conf l ρ s.W)

/-- Node assertion adding regional field stability (`StableNow`) on top of
`confinedPreA`. -/
def confinedPreU {k₀ : Nat} (G : NormalGraph ι) (w : Walk ι) (startNames : List Nat)
    (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState)
    (ctx : Nat → List (Ty ι)) (stated : Nat → Option HeapKnowledge.Knowledge)
    (conf : LocalConfinement.Table) (widthFn : Nat → Nat) (fields : List (Nat × String)) (h₀ : Heap)
    (Cl₀_pred : (Nat → Prop) → Prop := fun _ => False) (requireNc : Bool := false) :
    Nat → Assertion :=
  fun l ρ m s =>
    confinedPreA G w startNames W₀ ε ctx stated conf widthFn Cl₀_pred requireNc l ρ m s ∧
    GraphCode.ArgumentPathTracking.StableNow fields ε.env h₀ s.W

private theorem safe_steps_val_pos {Ξ T : Fam} :
    ∀ {k n : Nat} {W : WorldT n} {h h' : Heap} {t t' : Tm},
    k < n → WorldAdm W → HeapOk n W h → Steps k h t h' t' → Safe Ξ T n W h t → isVal t' = true →
    ∃ (m : Nat) (_ : 0 < m) (hm : m ≤ n) (U : WorldT m),
      WExt (trunc m hm W) U ∧ WorldAdm U ∧ HeapOk m U h' ∧ RefsOk U t' ∧ T m U t'
  | 0, 0, _, _, _, _, _, hlt, _, _, _, _, _ => by omega
  | 0, n + 1, W, _, _, _, _, _, hadm, hok, .refl, hs, hv => by
    obtain ⟨href, hstep⟩ := hs
    rcases hstep with (⟨_, hT⟩ | hth) | ⟨_, _, _, _, _, step', _, _⟩
    · exact ⟨n + 1, Nat.zero_lt_succ _, Nat.le_refl _, W, by rw [trunc_id]; exact WExt_refl _, hadm, hok, href, hT⟩
    · exact absurd hv (by simp [hth.not_val])
    · exact absurd step' (value_no_step hv)
  | k + 1, n + 1, W, _, _, _, _, hkn, _, _, .next step rest, hs, hv => by
    obtain ⟨_, hstep⟩ := hs
    rcases hstep with (⟨hv0, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, hadm₁, step', hok₁, hs'⟩
    · exact absurd step (value_no_step hv0)
    · exact absurd step hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det step step'
      obtain ⟨m, hpos, hm, U, hU, hadmU, hokU, htr, hT⟩ :=
        safe_steps_val_pos (Nat.lt_of_succ_lt_succ hkn) hadm₁ hok₁ rest hs' hv
      have hm' : m ≤ n + 1 := Nat.le_trans hm (Nat.le_succ n)
      have htr1 : WExt (trunc m hm' W) (trunc m hm W₁) := by
        simpa [trunc_trunc] using WExt_trunc hm hW₁
      exact ⟨m, hpos, hm', U, WExt_trans htr1 hU, hadmU, hokU, htr, hT⟩

private theorem roles_transfer {k₀ : Nat} {W₀ : WorldT k₀} {m₀ : Nat} {s s' : IndexedHeap}
    (ha : Admissible s s') (hm₀ : m₀ ≤ s.h.length)
    (hr : ∀ loc, loc < m₀ → roleAt s.W loc = roleAt W₀ loc) :
    ∀ loc, loc < m₀ → roleAt s'.W loc = roleAt W₀ loc := by
  intro loc hlt
  have hlen : (entries s.W).length = s.h.length := by
    have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have hltW : loc < (roles s.W).length := by rw [roles_length, hlen]; omega
  obtain ⟨r, hrl⟩ : ∃ r, roleAt s.W loc = some r := ⟨(roles s.W)[loc], List.getElem?_eq_getElem hltW⟩
  have htr : roleAt (trunc s'.n ha.1 s.W) loc = some r := by simp [roleAt_trunc, hrl]
  have hW' : roleAt s'.W loc = some r := WExt_roleAt ha.2 htr
  rw [hW', ← hrl, hr loc hlt]

omit [DecidableEq ι] [Hashable ι] in
theorem confinedPreU_adminClosed {k₀ : Nat} {G : NormalGraph ι} {w : Walk ι} {startNames : List Nat}
    {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {ctx : Nat → List (Ty ι)}
    {stated : Nat → Option HeapKnowledge.Knowledge} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {fields : List (Nat × String)} {h₀ : Heap} {Cl₀_pred : (Nat → Prop) → Prop} {requireNc : Bool} {m : Nat} :
    AdminClosed (confinedPreU G w startNames W₀ ε ctx stated conf widthFn fields h₀ Cl₀_pred requireNc) m := by
  intro l ρ s s' ha hh ⟨⟨hmk, hlen, hwb, hroles, hcf, hold, hdir, hncMod, hncPub, hmc⟩, hst⟩
  have hpu := passPreU_adminClosed (G := G) (w := w) (startNames := startNames) (ε := ε)
    (ctx := ctx) (stated := stated) (fields := fields) (h₀ := h₀) (m := m) l ρ s s' ha hh ⟨hmk, hst⟩
  exact ⟨⟨hpu.1, hh ▸ hlen, wBelow_transfer ha hwb, roles_transfer ha hlen hroles, hh ▸ hcf, hh ▸ hold, hdir,
    fun hms hme => LocalConfinement.noConfinedAt_transfer ha hh (hncMod hms hme),
    fun hreq Cl₀ hCl₀ => LocalConfinement.noConfinedAt_transfer ha hh (hncPub hreq Cl₀ hCl₀),
    fun hor => LocalConfinement.modConfinedAt_transfer ha (hmc hor)⟩, hpu.2⟩

omit [DecidableEq ι] [Hashable ι] in
theorem confinedPreA_adminClosed {k₀ : Nat} {G : NormalGraph ι} {w : Walk ι} {startNames : List Nat}
    {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {ctx : Nat → List (Ty ι)}
    {stated : Nat → Option HeapKnowledge.Knowledge} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {Cl₀_pred : (Nat → Prop) → Prop} {requireNc : Bool} {m : Nat} :
    AdminClosed (confinedPreA G w startNames W₀ ε ctx stated conf widthFn Cl₀_pred requireNc) m := by
  intro l ρ s s' ha hh ⟨hmk, hlen, hwb, hroles, hcf, hold, hdir, hncMod, hncPub, hmc⟩
  have hpu := passPreU_adminClosed (G := G) (w := w) (startNames := startNames) (ε := ε)
    (ctx := ctx) (stated := stated) (fields := []) (h₀ := s.h) (m := m) l ρ s s' ha hh
    ⟨hmk, fun _ hp => by simp at hp, fun _ hl => Footprints.HeapOk.isSpineCell_role s.ok hl⟩
  exact ⟨hpu.1, hh ▸ hlen, wBelow_transfer ha hwb, roles_transfer ha hlen hroles, hh ▸ hcf, hh ▸ hold, hdir,
    fun hms hme => LocalConfinement.noConfinedAt_transfer ha hh (hncMod hms hme),
    fun hreq Cl₀ hCl₀ => LocalConfinement.noConfinedAt_transfer ha hh (hncPub hreq Cl₀ hCl₀),
    fun hor => LocalConfinement.modConfinedAt_transfer ha (hmc hor)⟩

/-! ### World-indexed return postcondition (`SafePostExcV`) for checked graphs -/

private def NormalTargetV (pre : Nat → Assertion) (Tres : Fam) (Qret : WPost) (ρ : Env) (m : Nat)
    (s : IndexedHeap) (v : Val) : Continuation → Prop
  | .ret => Tres s.n s.W v ∧ Qret s.n s.W s.h v
  | k => NormalTarget pre Tres (fun _ => True) ρ m s v k

private structure NodeObligationsV (pre : Nat → Assertion) (Ξres Tres : Fam) (Qret : WPost) (Ξ T : Fam)
    (cn ce : Footprints.Closed) (Qn : Post) (Qe : Heap → Prop) (ρ : Env) (m : Nat)
    (s₀ : IndexedHeap) (k : Continuation) (x : Option Target) : Prop where
  shape : ∀ (j : Nat) (U : WorldT (j + 1)) (h : Heap) (v : Tm), isVal v = true → T (j + 1) U v →
    cn.Holds s₀.h h → Qn h v → ShapeOk v k
  normal : ∀ (s : IndexedHeap) (v : Tm), Action cn.fp ρ s₀ s → isVal v = true → Above T s v → Qn s.h v →
    NormalTargetV pre Tres Qret ρ m s v k
  raise : ∀ (s : IndexedHeap) (e : Tm), Action ce.fp ρ s₀ s → Scoped 0 e → Above Ξ s e → Qe s.h →
    RaiseTarget pre Ξres (fun _ => True) ρ m s e x

private def NodesCheckedV (P : Program) (pre : Nat → Assertion) (Ξres Tres : Fam) (Qret : WPost) (m : Nat) : Prop :=
  ∀ l ρ (s : IndexedHeap), pre l ρ m s → ∃ node, P[l]? = some node ∧
    (RefsOk s.W (instantiate 0 ρ node.expression) → RootsOk s.W ρ →
    ∃ (Ξ T : Fam) (cn ce : Footprints.Closed) (Qn : Post) (Qe : Heap → Prop),
      SafePostExc Ξ T (fun h' v => cn.Holds s.h h' ∧ Qn h' v) (fun h' => ce.Holds s.h h' ∧ Qe h')
        s.n s.W s.h (instantiate 0 ρ node.expression) ∧
      NodeObligationsV pre Ξres Tres Qret Ξ T cn ce Qn Qe ρ m s node.continuation node.handler)

private def EvalOkV (pre : Nat → Assertion) (Ξres Tres : Fam) (Qret : WPost) (m n : Nat) (W : WorldT n)
    (h : Heap) (t : Tm) (ρ : Env) (k : Continuation) (x : Option Target) : Prop :=
  ∃ (s₀ : IndexedHeap) (Ξ T : Fam) (cn ce : Footprints.Closed) (Qn : Post) (Qe : Heap → Prop),
    Reach s₀ n W ∧
    SafePostExc Ξ T (fun h' v => cn.Holds s₀.h h' ∧ Qn h' v) (fun h' => ce.Holds s₀.h h' ∧ Qe h') n W h t ∧
    NodeObligationsV pre Ξres Tres Qret Ξ T cn ce Qn Qe ρ m s₀ k x

private def GraphInvV (pre : Nat → Assertion) (Ξres Tres : Fam) (Qret : WPost) (m n : Nat) (W : WorldT n)
    (h : Heap) : ControlFlow.State → Prop
  | .at l ρ => ∀ (hp : 0 < n) (ha : WorldAdm W) (ho : HeapOk n W h), pre l ρ m ⟨n, W, h, hp, ha, ho⟩
  | .eval t ρ k x => 0 < n → EvalOkV pre Ξres Tres Qret m n W h t ρ k x
  | .done v => 0 < n → isVal v = true ∧ Tres n W v ∧ Qret n W h v
  | .raised v => 0 < n → Scoped 0 v ∧ Ξres n W v

private theorem graph_stepV {P : Program} {pre : Nat → Assertion} {Ξres Tres : Fam} {Qret : WPost} {m : Nat}
    (hnodes : NodesCheckedV P pre Ξres Tres Qret m) (hdown : AdminClosed pre m)
    {n : Nat} {W : WorldT (n + 1)} {h : Heap} {st : ControlFlow.State}
    (ha : WorldAdm W) (ho : HeapOk (n + 1) W h) (hPr : ∀ node ∈ P, RefsOk W node.expression)
    (hsr : StateRefs W st) (hinv : GraphInvV pre Ξres Tres Qret m (n + 1) W h st) :
    ((∃ v, st = .done v ∧ isVal v = true ∧ Tres (n + 1) W v ∧ Qret (n + 1) W h v) ∨
      (∃ v, st = .raised v ∧ Scoped 0 v ∧ Ξres (n + 1) W v)) ∨
    ∃ (U : WorldT n) (h' : Heap) (st' : ControlFlow.State),
      WExt (trunc n (Nat.le_succ n) W) U ∧ WorldAdm U ∧ Transition P h st h' st' ∧ HeapOk n U h' ∧
      StateRefs U st' ∧ GraphInvV pre Ξres Tres Qret m n U h' st' := by
  cases st with
  | done v =>
    obtain ⟨hv, hT, hQ⟩ := hinv (Nat.zero_lt_succ n)
    exact .inl (.inl ⟨v, rfl, hv, hT, hQ⟩)
  | raised v =>
    obtain ⟨hsc, hΞ⟩ := hinv (Nat.zero_lt_succ n)
    exact .inl (.inr ⟨v, rfl, hsc, hΞ⟩)
  | «at» l ρ =>
    have hpre := hinv (Nat.zero_lt_succ n) ha ho
    obtain ⟨node, hP, -⟩ := hnodes l ρ ⟨n + 1, W, h, Nat.zero_lt_succ n, ha, ho⟩ hpre
    have hnr : RefsOk (trunc n (Nat.le_succ n) W) (instantiate 0 ρ node.expression) :=
      RefsOk_trunc _ (node_refs (hPr node (List.mem_of_getElem? hP)) hsr)
    refine .inr ⟨trunc n (Nat.le_succ n) W, h, .eval (instantiate 0 ρ node.expression) ρ node.continuation node.handler,
      WExt_refl _, WorldAdm_trunc _ ha, .enter hP, HeapOk_trunc n W h ho,
      ⟨hnr, fun i => RefsOk_trunc _ (hsr i)⟩, fun hp => ?_⟩
    let s₀ : IndexedHeap := ⟨n, trunc n (Nat.le_succ n) W, h, hp, WorldAdm_trunc _ ha, HeapOk_trunc n W h ho⟩
    have hpre₀ := hdown l ρ ⟨n + 1, W, h, Nat.zero_lt_succ n, ha, ho⟩ s₀ ⟨Nat.le_succ n, WExt_refl _⟩ rfl hpre
    obtain ⟨node', hP', hck⟩ := hnodes l ρ s₀ hpre₀
    rw [hP] at hP'; cases hP'
    obtain ⟨Ξ, T, cn, ce, Qn, Qe, hsafe, hobl⟩ := hck hnr (fun i => RefsOk_trunc _ (hsr i))
    exact ⟨s₀, Ξ, T, cn, ce, Qn, Qe, ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩, hsafe, hobl⟩
  | eval t ρ k x =>
    obtain ⟨s₀, Ξ, T, cn, ce, Qn, Qe, hreach, hsaf, hob⟩ := hinv (Nat.zero_lt_succ n)
    obtain ⟨_, hstep⟩ := hsaf
    rcases hstep with (⟨hv, hT, hcn, hQn⟩ | ⟨⟨e, hre, hsc, hΞ⟩, hce, hQe⟩) | ⟨U, h', t', hW, haU, hst, hoU, hsaf'⟩
    · have hsh := hob.shape n W h t hv hT hcn hQn
      have hact : ∀ (hp : 0 < n), Action cn.fp ρ s₀ (below n W h hp ha ho) := fun hp => below_action hreach hcn
      have hnorm : ∀ (hp : 0 < n), NormalTargetV pre Tres Qret ρ m (below n W h hp ha ho) t k := fun hp =>
        hob.normal (below n W h hp ha ho) t (hact hp) hv ⟨W, rfl, hT⟩ hQn
      have ht_tr : RefsOk (trunc n (Nat.le_succ n) W) t := RefsOk_trunc _ hsr.1
      have hρ_tr : ∀ i, RefsOk (trunc n (Nat.le_succ n) W) (ρ i) := fun i => RefsOk_trunc _ (hsr.2 i)
      cases k with
      | ret =>
        refine .inr ⟨trunc n (Nat.le_succ n) W, h, .done t, WExt_refl _, WorldAdm_trunc _ ha, .ret hv,
          HeapOk_trunc n W h ho, ht_tr, fun hp => ⟨hv, (hnorm hp).1, (hnorm hp).2⟩⟩
      | bind l =>
        refine .inr ⟨trunc n (Nat.le_succ n) W, h, .at l.label (PointClaims.mapEnv l.mapping (push t ρ)),
          WExt_refl _, WorldAdm_trunc _ ha, .bind hv, HeapOk_trunc n W h ho,
          mapEnv_refs _ (push_refs ht_tr hρ_tr), fun hp _ _ => hnorm hp⟩
      | effect l =>
        refine .inr ⟨trunc n (Nat.le_succ n) W, h, .at l.label (PointClaims.mapEnv l.mapping ρ),
          WExt_refl _, WorldAdm_trunc _ ha, .effect hv, HeapOk_trunc n W h ho,
          mapEnv_refs _ hρ_tr, fun hp _ _ => hnorm hp⟩
      | branch y n' =>
        rcases hsh with rfl | rfl
        · refine .inr ⟨trunc n (Nat.le_succ n) W, h, .at y.label (PointClaims.mapEnv y.mapping ρ),
            WExt_refl _, WorldAdm_trunc _ ha, .yes, HeapOk_trunc n W h ho,
            mapEnv_refs _ hρ_tr, fun hp _ _ => ?_⟩
          rcases hnorm hp with ⟨-, hy⟩ | ⟨he, -⟩
          · exact hy
          · cases he
        · refine .inr ⟨trunc n (Nat.le_succ n) W, h, .at n'.label (PointClaims.mapEnv n'.mapping ρ),
            WExt_refl _, WorldAdm_trunc _ ha, .no, HeapOk_trunc n W h ho,
            mapEnv_refs _ hρ_tr, fun hp _ _ => ?_⟩
          rcases hnorm hp with ⟨he, -⟩ | ⟨-, hn⟩
          · cases he
          · exact hn
      | branchBind y n' =>
        rcases hsh with rfl | rfl
        · refine .inr ⟨trunc n (Nat.le_succ n) W, h, .at y.label (PointClaims.mapEnv y.mapping (push .tru ρ)),
            WExt_refl _, WorldAdm_trunc _ ha, .yesBind, HeapOk_trunc n W h ho,
            mapEnv_refs _ (push_refs ht_tr hρ_tr), fun hp _ _ => ?_⟩
          rcases hnorm hp with ⟨-, hy⟩ | ⟨he, -⟩
          · exact hy
          · cases he
        · refine .inr ⟨trunc n (Nat.le_succ n) W, h, .at n'.label (PointClaims.mapEnv n'.mapping (push .fls ρ)),
            WExt_refl _, WorldAdm_trunc _ ha, .noBind, HeapOk_trunc n W h ho,
            mapEnv_refs _ (push_refs ht_tr hρ_tr), fun hp _ _ => ?_⟩
          rcases hnorm hp with ⟨he, -⟩ | ⟨-, hn⟩
          · cases he
          · exact hn
      | tagBind tag y n' =>
        refine .inr ⟨trunc n (Nat.le_succ n) W, h,
          .at (if tagHoldsIn h tag t then y else n').label (PointClaims.mapEnv (if tagHoldsIn h tag t then y else n').mapping (push t ρ)),
          WExt_refl _, WorldAdm_trunc _ ha, .tagBind hv, HeapOk_trunc n W h ho,
          mapEnv_refs _ (push_refs ht_tr hρ_tr), fun hp _ _ => ?_⟩
        rcases hnorm hp with ⟨hq, hy⟩ | ⟨hq, hn⟩
        · simp only [below] at hq
          simp only [hq, ite_true]
          exact hy
        · simp only [below] at hq
          simp only [hq, Bool.false_eq_true, ite_false]
          exact hn
    · have hraise : ∀ (hp : 0 < n), RaiseTarget pre Ξres (fun _ => True) ρ m (below n W h hp ha ho) e x := fun hp =>
        hob.raise (below n W h hp ha ho) e (below_action hreach hce) hsc ⟨W, rfl, hΞ⟩ hQe
      have ht_tr : RefsOk (trunc n (Nat.le_succ n) W) t := RefsOk_trunc _ hsr.1
      have he_tr : RefsOk (trunc n (Nat.le_succ n) W) e := fun r' hr' => ht_tr r' (Kinds.raises_refs hre r' hr')
      have hρ_tr : ∀ i, RefsOk (trunc n (Nat.le_succ n) W) (ρ i) := fun i => RefsOk_trunc _ (hsr.2 i)
      cases x with
      | none =>
        refine .inr ⟨trunc n (Nat.le_succ n) W, h, .raised e, WExt_refl _, WorldAdm_trunc _ ha, .raise hre,
          HeapOk_trunc n W h ho, he_tr, fun hp => ⟨hsc, (hraise hp).1⟩⟩
      | some l =>
        refine .inr ⟨trunc n (Nat.le_succ n) W, h, .at l.label (PointClaims.mapEnv l.mapping (push e ρ)),
          WExt_refl _, WorldAdm_trunc _ ha, .handle hre, HeapOk_trunc n W h ho,
          mapEnv_refs _ (push_refs he_tr hρ_tr), fun hp _ _ => hraise hp⟩
    · refine .inr ⟨U, h', .eval t' ρ k x, hW, haU, .expr hst, hoU,
        ⟨SafePostExcW.refs hsaf', fun i => RefsOk_mono hW (RefsOk_trunc _ (hsr.2 i))⟩,
        fun _ => ⟨s₀, Ξ, T, cn, ce, Qn, Qe, hreach.step hW, hsaf', hob⟩⟩

private theorem graph_safeV {E : List Tm} {K : List (Continuation × Option Target)} {pre : Nat → Assertion}
    {Ξres Tres : Fam} {Qret : WPost} {m : Nat}
    (hnodes : NodesCheckedV (GraphCode.program E K) pre Ξres Tres Qret m) (hdown : AdminClosed pre m) :
    ∀ n (W : WorldT n) h ts st, GraphCode.Sim E K ts st → WorldAdm W → HeapOk n W h →
      (∀ e ∈ E, RefsOk W e) → StateRefs W st →
      GraphInvV pre Ξres Tres Qret m n W h st →
      SafePostExcV Ξres Tres Qret (fun _ _ _ _ => True) n W h ts := by
  intro n
  induction n with
  | zero => intro W h ts st sim _ _ hE hr _; exact GraphCode.sim_refs sim hE hr
  | succ n ih =>
    intro W h ts st sim ha ho hE hr hinv
    refine ⟨GraphCode.sim_refs sim hE hr, ?_⟩
    rcases graph_stepV hnodes hdown ha ho (GraphCode.program_refs hE) hr hinv with
      (⟨v, rfl, hv, hTv, hQv⟩ | ⟨v, rfl, hsc, hΞ⟩) | ⟨U, h', st', hx, hu, tr, hh, hrs, hi⟩
    · cases sim; exact .inl (.inl ⟨hv, hTv, hQv⟩)
    · cases sim with
      | raised hv hj => exact .inl (.inr ⟨v, .throwV hv hj, hsc, hΞ, trivial⟩)
    · obtain ⟨ts', step, sim'⟩ := GraphCode.sim_step sim tr
      exact .inr ⟨U, h', ts', hx, hu, step, hh,
        ih U h' ts' st' sim' hu hh (fun e he => RefsOk_mono hx (RefsOk_trunc _ (hE e he))) hrs hi⟩

/-- Core checked-nodes proof for confined walks, delivering world-indexed return
postcondition `Qret` (used for both ordinary `NodesChecked` and `PreservesClosedPublic`). -/
private theorem nodesChecked_confined_core {k₀ : Nat} {G : NormalGraph ι} {images images_c : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {given : Nat → Bool} {ctx : Nat → List (Ty ι)}
    {edgesIn : Nat → List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)}
    {fresh : Nat → Nat} {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {Tres : Fam}
    {Cl₀_pred : (Nat → Prop) → Prop} {requireNc : Bool} {m : Nat}
    (hreq_ok : requireNc = true → conf.preservesPublicParams.isSome = true)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hT : TraversedA G w startNames given ctx edgesIn fresh stated)
    (hheads : HeadsEntered G w startNames ε given m)
    (hnear : LinearNearFuelEq)
    (hcodes : CodesSound G codes)
    (hsums : SummariesSound G images_c sums)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l,
      ∃ ys,
        NodeYieldedR G w startNames ε ctx stated given edgesIn Tres m l r.node r.c r.entry r.st ys
          (framedK (ε := ε) (HeapExpressionRules.stableContext G r.c.context) (framedFOf conf.framedFull) (framedSOf conf.framedFull) l r.st.stepK) ∧
        claims[l]? = some r.c ∧
        LocalConfinement.checkNode G images_c codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv none false r.st.stepEffect = true) :
    NodesCheckedV P (confinedPreA G w startNames W₀ ε ctx stated conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) Cl₀_pred requireNc)
      (excOf G) Tres
      (fun _ V h' v => requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ →
        ∃ Cl' : Nat → Prop, (∀ loc, Cl₀ loc → Cl' loc) ∧
          ModuleOwnership.ClosedPublic V h' Cl' ∧ ModuleOwnership.DirectIn Cl' v) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  intro l ρ s ⟨⟨hp, hm⟩, hm₀, hwb, hroles, hcf, hold, hdir, hncMod, hncPub, hmc⟩
  obtain ⟨na, ys, hY, hcl, hchk⟩ := hacc l hp.1.1.1
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρ m s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρ s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  refine ⟨na.node, na.hP, fun hr hρ => ?_⟩
  obtain ⟨-, hkS, -, cn, ce, hparts⟩ := stepChecked_parts na.hstep hS na.wf na.below na.width he hcodes na.sums
  have hjY := hY.judged ρ s _ _ hS he hkS (hparts.1 hr hρ)
  obtain ⟨Extra, hjEx, hExtra⟩ : ∃ Extra : Fam,
      SafePostExc (excOf G) (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧ Extra j U u)
        (fun h' v => cn.Holds s.h h' ∧ HeapKnowledge.Holds na.st.stepOut ε (push v ρ) h')
        (fun h' => ce.Holds s.h h' ∧ True) s.n s.W s.h (instantiate 0 ρ na.node.expression) ∧
      (∀ (s' : IndexedHeap) v, Admissible s s' → isVal v = true →
        (∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v) →
        (∃ U : WorldT (s'.n + 1), trunc s'.n (Nat.le_succ _) U = s'.W ∧ Extra (s'.n + 1) U v) →
        (LocalConfinement.noConfinedPlainAlloc G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) na.st.stepEffect = true →
          ProgramTyping.PlainNew s.h.length s'.W) ∧
        (LocalConfinement.noConfinedCallPreserves G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
          ∃ pad : List Tm, (∀ a ∈ pad, a = .undef) ∧
            ModuleOwnership.PreservesClosedPublic s.W s.h
              (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
              (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad)
              s'.W s'.h v) ∧
        (LocalConfinement.callReturnsPublic G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv = true →
          ModuleOwnership.PublicValue s'.W s'.h v)) := by
    by_cases hpa : LocalConfinement.noConfinedPlainAlloc G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) na.st.stepEffect = true
    · have hpa' := hpa
      simp only [LocalConfinement.noConfinedPlainAlloc, Bool.and_eq_true] at hpa'
      have hhead := hpa'.1.1
      have hpin := hpa'.1.2
      have ⟨hsafe, hye⟩ : Safe (excOf G) (fun j U u => meaning G na.c.type j U u ∧ ProgramTyping.PlainNew s.h.length U)
          s.n s.W s.h (instantiate 0 ρ na.node.expression) ∧ ys = [] := by
        cases hsd : na.st.stepDeriv with
        | none =>
          rw [hsd] at hpa'
          cases hse : na.st.stepEffect with
          | none => rw [hse] at hpa'; cases hpa'.2
          | some eff =>
            rw [hse] at hpa'
            cases eff with
            | boundedWrite a i v sub =>
              refine ⟨IndexWrites.boundedWrite_sound_plain hpa'.2 he hkS s.adm s.ok hr,
                hY.yieldsEmpty ⟨
                  (by cases hex : na.node.expression <;> rw [hex] at hhead <;> simp [LocalConfinement.isPlainAllocHead] at hhead ⊢),
                  Or.inl (by rw [hsd]; rfl)⟩⟩
            | _ => cases hpa'.2
        | some d =>
          simp only [hsd, Bool.and_eq_true] at hpa'
          obtain ⟨⟨_, _⟩, ⟨⟨⟨hty_eq, htm_eq⟩, href_ctx⟩, hchk_tree⟩⟩ := hpa'
          have hty : (ProgramCertificates.claim d).type = na.c.type := beq_iff_eq.mp hty_eq
          have htm : (ProgramCertificates.claim d).term = na.node.expression := beq_iff_eq.mp htm_eq
          have hye : ys = [] := hY.yieldsEmpty ⟨
            (by cases hex : na.node.expression <;> rw [hex] at hhead <;> simp [LocalConfinement.isPlainAllocHead] at hhead ⊢),
            Or.inl (by
              rw [hsd]; simp only [Option.bind_some]
              cases d with
              | node jd rd psd =>
                cases rd <;> try rfl
                simp only [PromiseCalls.promiseOf]
                split
                · simp only [ProgramCertificates.claim] at htm
                  cases hex : na.node.expression <;> rw [htm, hex] <;> simp
                  rw [hex] at hhead; simp [LocalConfinement.isPlainAllocHead] at hhead
                · rfl)⟩
          have htyd := ProgramCertificates.checkTreeUsing_sound d hchk_tree hcodes hsums
          have hed : EnvOk G (ProgramCertificates.claim d).context ρ s.n s.W :=
            PromiseCalls.envOk_intRefines href_ctx he hkS.2.2.2.2.2
          have hsafe := ProgramTyping.HasTyUsing.sound_plainAlloc htyd
            (htm ▸ LocalConfinement.plainAllocInNc_isPlainAllocTerm hpin) hed s.adm s.ok (htm ▸ hr)
          rw [htm, hty] at hsafe
          exact ⟨hsafe, hye⟩
      refine ⟨fun _ U _ => ProgramTyping.PlainNew s.h.length U, ?_, ?_⟩
      · have hs' : SafePost (excOf G)
            (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧ ProgramTyping.PlainNew s.h.length U)
            (fun _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
          HeapObservations.consequence
            (fun _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, by rw [hye]; intro _ h; cases h⟩, h2⟩)
            (fun _ _ _ => trivial) (HeapObservations.of_safe hsafe)
        exact SafePostExc.conj_post hjY hs'
      · intro s' v _ _ _ ⟨U, hU, hpn⟩
        refine ⟨fun _ => fun loc hloc r hr' => hpn loc hloc r (by rw [← hU, roleAt_trunc] at hr'; exact hr'),
          (fun hcp => by
            simp only [LocalConfinement.noConfinedCallPreserves, Bool.and_eq_true] at hcp
            cases hex : na.node.expression <;> rw [hex] at hhead hcp <;> simp [LocalConfinement.isPlainAllocHead] at hhead hcp),
          fun hpr => by
            simp only [LocalConfinement.callReturnsPublic, Bool.and_eq_true] at hpr
            cases hex : na.node.expression <;> rw [hex] at hhead hpr <;> simp [LocalConfinement.isPlainAllocHead] at hhead hpr⟩
    · by_cases hcpOrPr : (LocalConfinement.noConfinedCallPreserves G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) ||
          LocalConfinement.callReturnsPublic G images_c codes sums na.c na.node na.st.stepK na.st.stepDeriv) = true
      · have hcomm : (match na.node.expression with | .invoke .. | .construct .. => true | _ => false) = true ∧
            ∃ d, na.st.stepDeriv = some d ∧ (ProgramCertificates.claim d).type == na.c.type ∧
              LocalConfinement.derivChecked G images_c codes sums na.c na.node na.st.stepK d = true ∧
              ExpressionEffects.selectedOperands d = true ∧ (PromiseCalls.promiseOf G d).isNone = true ∧
              ∃ eff, ExpressionEffects.selectedEffect d = some eff := by
          simp only [Bool.or_eq_true] at hcpOrPr
          rcases hcpOrPr with hcp | hpr
          · simp only [LocalConfinement.noConfinedCallPreserves, Bool.and_eq_true] at hcp
            cases hsd : na.st.stepDeriv with
            | none => rw [hsd] at hcp; cases hcp.2
            | some d =>
              simp only [hsd] at hcp
              cases hse : ExpressionEffects.selectedEffect d with
              | none => simp only [hse] at hcp; simp at hcp
              | some eff =>
                simp only [hse, Bool.and_eq_true] at hcp
                exact ⟨hcp.1, d, rfl, hcp.2.1.1.1.1, hcp.2.1.1.1.2, hcp.2.1.1.2, hcp.2.1.2, eff, hse⟩
          · simp only [LocalConfinement.callReturnsPublic, Bool.and_eq_true] at hpr
            cases hsd : na.st.stepDeriv with
            | none => rw [hsd] at hpr; cases hpr.2
            | some d =>
              simp only [hsd] at hpr
              cases hse : ExpressionEffects.selectedEffect d with
              | none => simp only [hse] at hpr; simp at hpr
              | some eff =>
                simp only [hse, Bool.and_eq_true] at hpr
                exact ⟨hpr.1, d, rfl, hpr.2.1.1.1.1, hpr.2.1.1.1.2, hpr.2.1.1.2, hpr.2.1.2, eff, hse⟩
        obtain ⟨hcall_head, d, hsd, hty_eq, hdrv, hsel_op, hprom, eff, hse⟩ := hcomm
        have hty : (ProgramCertificates.claim d).type = na.c.type := beq_iff_eq.mp hty_eq
        simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hdrv
        obtain ⟨⟨htm, href_ctx⟩, htree_or_req⟩ := hdrv
        have hye : ys = [] := hY.yieldsEmpty ⟨by
            cases hex : na.node.expression <;> rw [hex] at hcall_head <;> simp at hcall_head ⊢,
          .inl (by rw [hsd]; simpa using hprom)⟩
        have hed : EnvOk G (ProgramCertificates.claim d).context ρ s.n s.W :=
          PromiseCalls.envOk_intRefines href_ctx he hkS.2.2.2.2.2
        obtain ⟨pad, hpad, hv_call⟩ : ∃ pad : List Tm, (∀ a ∈ pad, a = .undef) ∧
            SafePostExcV (excOf G) (meaning G na.c.type)
              (eff.heldPost (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
                (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad) s.W s.h)
              (eff.heldExc (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
                (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad) s.W s.h)
              s.n s.W s.h (instantiate 0 ρ na.node.expression) := by
          rcases htree_or_req with hchk_t | hreq_t
          · obtain ⟨pad, hpad, _, hsV⟩ := ExpressionEffects.selected_exits_sound d hchk_t hsel_op hse hcodes hsums hed s.adm s.ok (htm ▸ hr)
            rw [htm, hty] at hsV
            exact ⟨pad, hpad, hsV⟩
          · obtain ⟨eff', hse', hrun_req⟩ := PromiseCalls.requiresTree_exits_sound hcodes hsums d hreq_t
            rw [hse] at hse'; cases hse'
            obtain ⟨pad, hpad, hsV⟩ := hrun_req hed hkS s.adm s.ok (htm ▸ hr)
            rw [htm, hty] at hsV
            exact ⟨pad, hpad, hsV⟩
        let Qcall := eff.heldPost (ExpressionEffects.receiverOf (instantiate 0 ρ na.node.expression))
          (ExpressionEffects.actualsOf (instantiate 0 ρ na.node.expression) ++ pad) s.W s.h
        refine ⟨fun j U u => ∀ h', isVal u = true → (∃ k, Steps k s.h (instantiate 0 ρ na.node.expression) h' u) →
            0 < j ∧ WorldAdm U ∧ HeapOk j U h' ∧ Qcall j U h' u, ?_, ?_⟩
        · have hs' : SafePost (excOf G)
              (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧
                ∀ h', isVal u = true → (∃ k, Steps k s.h (instantiate 0 ρ na.node.expression) h' u) →
                  0 < j ∧ WorldAdm U ∧ HeapOk j U h' ∧ Qcall j U h' u)
              (fun _ _ => True) s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
            HeapObservations.consequence
              (fun _ _ _ ⟨h1, h2⟩ => ⟨⟨h1, by rw [hye]; intro _ h; cases h⟩, h2⟩)
              (fun _ _ _ => trivial) (safePostExcV_into_result_ok s.adm s.ok hv_call)
          exact SafePostExc.conj_post hjY hs'
        · intro s' v _ hv ⟨k, _, hst⟩ ⟨U, hU, hQ⟩
          obtain ⟨hposU, hadmU, hokU, s₀, ⟨hs₀_h, hs₀_le, hs₀_wx⟩, hexitW⟩ := hQ s'.h hv ⟨k, hst⟩
          have hexit := hexitW s₀.pos s₀.adm s₀.ok hposU hadmU hokU
          refine ⟨fun hpa2 => absurd hpa2 hpa, fun hcp => ?_, fun hpr => ?_⟩
          · have hpcp_eff : eff.preservesClosedPublic = true := by
              simp only [LocalConfinement.noConfinedCallPreserves, hsd, hse, Bool.and_eq_true] at hcp
              exact hcp.2.2.1
            have hpcpU := hexit.2.2.1 rfl hpcp_eff
            refine ⟨pad, hpad, fun Cl hcl hrc hargs => ?_⟩
            have hcl₀ : ModuleOwnership.ClosedPublic s₀.W s₀.h Cl := by
              rw [hs₀_h]
              exact ⟨fun loc hloc =>
                  let ⟨r, hr', ho⟩ := hcl.1 loc hloc
                  ⟨r, WExt_roleAt hs₀_wx (by simp [roleAt_trunc, hr']), ho⟩,
                hcl.2.1, hcl.2.2⟩
            obtain ⟨Cl', hsub, hcl', hdv⟩ := hpcpU Cl hcl₀ hrc hargs
            exact ⟨Cl', hsub, hU ▸ (ModuleOwnership.ClosedPublic.trunc (Nat.le_succ s'.n)).mpr hcl', hdv⟩
          · have hpr_eff : eff.publicResult = true := by
              simp only [LocalConfinement.callReturnsPublic, hsd, hse, Bool.and_eq_true] at hpr
              exact hpr.2.2
            obtain ⟨Cl', hcl', hdv⟩ := hexit.2.2.2 rfl hpr_eff
            exact ⟨Cl', hU ▸ (ModuleOwnership.ClosedPublic.trunc (Nat.le_succ s'.n)).mpr hcl', hdv⟩
      · refine ⟨fun _ _ _ => True,
          SafePostExc.conj_post hjY (HeapObservations.consequence (fun _ _ _ h => ⟨h, trivial⟩) (fun _ _ h => h) hjY.post),
          fun _ _ _ _ _ _ => ⟨fun h => absurd h hpa,
            fun h => absurd (by simp [h]) hcpOrPr,
            fun h => absurd (by simp [h]) hcpOrPr⟩⟩
  obtain ⟨hj, ho⟩ :
      SafePostExc (excOf G) (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧ Extra j U u)
        (fun h' v => cn.Holds s.h h' ∧ (HeapKnowledge.Holds na.st.stepOut ε (push v ρ) h' ∧
          ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' v))
        (fun h' => ce.Holds s.h h' ∧ True) s.n s.W s.h (instantiate 0 ρ na.node.expression) ∧
      NodeObligationsV (confinedPreA G w startNames W₀ ε ctx stated conf widthFn Cl₀_pred requireNc) (excOf G) Tres
        (fun _ V h' v => requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ →
          ∃ Cl' : Nat → Prop, (∀ loc, Cl₀ loc → Cl' loc) ∧
            ModuleOwnership.ClosedPublic V h' Cl' ∧ ModuleOwnership.DirectIn Cl' v)
        (excOf G) (fun j U u => (meaning G na.c.type j U u ∧ PromiseCalls.YieldsOk G ys ρ j U u) ∧ Extra j U u) cn ce
        (fun h' v => HeapKnowledge.Holds na.st.stepOut ε (push v ρ) h' ∧ ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) h' v)
        (fun _ => True) ρ m s na.node.continuation na.node.handler := by
    obtain ⟨-, hn, hx⟩ := hparts
    refine ⟨SafePostExc.weaken (fun _ _ ⟨⟨hc, ho⟩, hk⟩ => ⟨hc, ho, hk⟩) (fun _ h => h) (safePostExc_trace_lt hjEx),
      ⟨fun _ _ _ _ _ hT _ _ => nodeShape_of na.hshape hT.1.1, ?_, ?_⟩⟩
    · intro s' v hact hv ⟨U, hU, ⟨hTv, hY_v⟩, hEx⟩ ⟨hout, k, hkn, hsteps⟩
      have hadm : Admissible s s' := hact.1
      have hT' : meaning G na.c.type s'.n s'.W v := by
        have := (meaning_adm G na.c.type).down_le (s'.n + 1) s'.n (Nat.le_succ _) U v hTv
        rwa [hU] at this
      have hy : PromiseCalls.YieldsOk G ys ρ s'.n s'.W v :=
        hY_v.transfer s'.n (Nat.le_succ _) s'.W (by rw [hU]; exact WExt_refl _)
      have hF := hn k s'.h v s' hsteps hv hact rfl hout
      have he' : EnvOk G (na.c.type :: na.c.context) (push v ρ) s'.n s'.W := (envOk_admissible hadm he).push hT'
      obtain ⟨hplain_s, hcall_s, hpubRet_s⟩ := hExtra s' v hadm hv ⟨k, hkn, hsteps⟩ ⟨U, hU, hEx⟩
      have hρ' : ∀ i, RefsOk s'.W (ρ i) := RootsOk.admissible hadm hρ
      have htb : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
        htbP na.node (List.mem_of_getElem? na.hP)
      obtain ⟨hfr, hout_cf, hexits_cf⟩ := LocalConfinement.checkNode_sound_normal hchk hcodes hsums hwl he he'
        hρ hρ' hkS hm₀ htb hcf hv hr hsteps hkn
      obtain ⟨_, hexits_old⟩ := LocalConfinement.checkNode_sound_oldPublic hchk hcodes hsums he he'
        hρ hρ' hkS hm₀ hroles hcf hold hv hr hsteps hkn
      obtain ⟨_, hexits_dir⟩ := LocalConfinement.checkNode_sound_directPublic hchk hcodes hsums hok₀ hwb.1 hwb.2 he he'
        hρ hρ' hkS hm₀ hroles hcf hold hdir hv hr hsteps hkn
      have hmod_cf := LocalConfinement.checkNode_sound_mod_nc hchk hcodes hsums hok₀ hwb.1 hwb.2 he
        hρ hkS hroles hcf hold hdir hncMod hv hr hsteps hkn
      have hexits_mc : ∀ (hor : conf.modConfinedEntry.isEmpty = true ∨ requireNc = true),
          ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
            LocalConfinement.ModConfinedAt conf t.label (PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W :=
        fun hor => LocalConfinement.checkNode_sound_modConfined hchk hadm he (hmc hor) hsteps
      have hexits_nc_mod : ∀ (hms : conf.modHolders.isSome = true) (hme : conf.modConfinedEntry.isEmpty = true),
          ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
            LocalConfinement.NoConfinedAt (fun _ => False) conf t.label (PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h :=
        fun hms hme => (LocalConfinement.checkNode_sound_noConfined hchk hcodes hsums hadm he he'
          hkS (hncMod hms hme) (hmc (.inl hme)) hv hr hsteps hkn hplain_s hcall_s hpubRet_s).1
      have hexits_nc_pub : ∀ (hreq : requireNc = true) (Cl₀ : Nat → Prop), Cl₀_pred Cl₀ →
          (∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
            LocalConfinement.NoConfinedAt Cl₀ conf t.label (PointClaims.mapEnv t.mapping (if pushed then push v ρ else ρ)) s'.W s'.h) ∧
          (conf.preservesPublicParams.isSome = true → na.node.continuation = .ret →
            ∃ Cl' : Nat → Prop, (∀ loc, Cl₀ loc → Cl' loc) ∧
              ModuleOwnership.ClosedPublic s'.W s'.h Cl' ∧ ModuleOwnership.DirectIn Cl' v) :=
        fun hreq Cl₀ hCl₀ => LocalConfinement.checkNode_sound_noConfined hchk hcodes hsums hadm he he'
          hkS (hncPub hreq Cl₀ hCl₀) (hmc (.inr hreq)) hv hr hsteps hkn hplain_s hcall_s hpubRet_s
      have hK : framedK (ε := ε) (HeapExpressionRules.stableContext G na.c.context)
          (framedFOf conf.framedFull) (framedSOf conf.framedFull) l na.st.stepK (push v ρ) s'.h := by
        intro hFl
        unfold framedFOf at hFl
        cases hfa : SinglePass.framedAt conf.framedFull l with
        | none => rw [hfa] at hFl; cases hFl
        | some Ss =>
          have hsupp : ∀ S ∈ framedSOf conf.framedFull l, S.SupportedIn na.st.stepK ρ s.h s'.h := by
            intro S hSmem
            simp only [framedSOf, hfa, Option.getD_some] at hSmem
            rcases framedAt_confined hfa S hSmem with ⟨hmem_fr, rfl⟩ | ⟨w, hmem_out, rfl⟩ | ⟨sp, hmem_mod, hne, rfl⟩
            · exact hfr hmem_fr
            · exact hout_cf w hmem_out na.st.stepK
            · exact hmod_cf sp hmem_mod hne
          exact framedKept_holds (HeapExpressionRules.stableContext_holds he hadm) hkS hsupp
      have hshape := nodeShape_of na.hshape (he'.2 0 _ rfl)
      have hm' : m ≤ s'.h.length := Nat.le_trans hm hadm.length_le
      have hm₀' : ε.heap.length ≤ s'.h.length := Nat.le_trans hm₀ hadm.length_le
      have hwb' := wBelow_transfer hadm hwb
      have hroles' := roles_transfer hadm hm₀ hroles
      by_cases hk : na.node.continuation = .ret
      · rw [hk]
        exact ⟨hY.ret hk ρ s' v hv hF hK he' hy, fun hreq Cl₀ hCl₀ => (hexits_nc_pub hreq Cl₀ hCl₀).2 (hreq_ok hreq) hk⟩
      · have hnt : NormalTarget (confinedPreA G w startNames W₀ ε ctx stated conf widthFn Cl₀_pred requireNc) Tres (fun _ => True) ρ m s' v na.node.continuation :=
          normalTarget_of_exits
            (Fn := fun ρ' m' s'' => ρ' = push v ρ ∧ s'' = s' ∧
              (StateHolds G ⟨na.st.result :: na.entry.names, na.st.store, na.entry.fresh⟩ (w.implies l)
                  startNames ε ρ' m' s'' ∧
                PromiseCalls.YieldsOk G ys ρ s''.n s''.W (ρ' 0) ∧
                HeapKnowledge.Holds na.st.stepOut ε ρ' s''.h ∧
                ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) s''.h (ρ' 0)) ∧
              framedK (ε := ε) (HeapExpressionRules.stableContext G na.c.context) (framedFOf conf.framedFull) (framedSOf conf.framedFull) l na.st.stepK ρ' s''.h)
            (fun t p o q hmem => by
              intro s'' v'' hv'' ⟨hρeq, hseq, hF'', hK''⟩ he'' hobs
              have hv_eq : v'' = v := by
                have h0 := congrFun hρeq 0
                simpa [push] using h0
              subst hseq hv_eq
              have hed := hY.exits t p o q hmem ρ s hS he hkS hm hr s'' v'' hv''
                ⟨⟨hF''.1, hF''.2.1, hF''.2.2.1, .inl hF''.2.2.2⟩, hK''⟩ he'' hobs
              have hpa := passPreA_of_edgeAJ hT hheads hnear hed
              have hcf' := hexits_cf t p (mem_normalExits_of_exit hmem)
              have hold' := hexits_old t p (mem_normalExits_of_exit hmem)
              have hdir' := hexits_dir t p (mem_normalExits_of_exit hmem)
              have hncMod' : conf.modHolders.isSome = true → conf.modConfinedEntry.isEmpty = true →
                  LocalConfinement.NoConfinedAt (fun _ => False) conf t.label (PointClaims.mapEnv t.mapping (if p then push v'' ρ else ρ)) s''.W s''.h :=
                fun hms hme => hexits_nc_mod hms hme t p (mem_normalExits_of_exit hmem)
              have hncPub' : requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ →
                  LocalConfinement.NoConfinedAt Cl₀ conf t.label (PointClaims.mapEnv t.mapping (if p then push v'' ρ else ρ)) s''.W s''.h :=
                fun hreq Cl₀ hCl₀ => (hexits_nc_pub hreq Cl₀ hCl₀).1 t p (mem_normalExits_of_exit hmem)
              have hmc' : (conf.modConfinedEntry.isEmpty = true ∨ requireNc = true) →
                  LocalConfinement.ModConfinedAt conf t.label (PointClaims.mapEnv t.mapping (if p then push v'' ρ else ρ)) s''.W :=
                fun hor => hexits_mc hor t p (mem_normalExits_of_exit hmem)
              exact ⟨⟨hpa, hm'⟩, hm₀', hwb', hroles', hcf', hold', hdir', hncMod', hncPub', hmc'⟩)
            (fun h => absurd h hk)
            (fun _ => trivial) s' v hv ⟨rfl, rfl, ⟨hF, hy, hout, ⟨k, hkn, hsteps⟩⟩, hK⟩ he' hshape
        cases hkc : na.node.continuation with
        | ret => exact absurd hkc hk
        | _ => rw [hkc] at hnt; exact hnt
    · intro s' e hact hsc ⟨U, hU, hΞ⟩ _
      have hadm : Admissible s s' := hact.1
      have hFe := hx s' hact
      have he' : EnvOk G na.c.context ρ s'.n s'.W := envOk_admissible hadm he
      have hΞ' : excOf G s'.n s'.W e := by
        have := (builtinExc_adm G _).down_le (s'.n + 1) s'.n (Nat.le_succ _) U e hΞ
        rwa [hU] at this
      cases hh : na.node.handler with
      | none => exact ⟨hΞ', trivial⟩
      | some t =>
        have hed := hY.handler t hh ρ s' e hFe he' hsc hΞ'
        have hpa := passPreA_of_edgeAJ hT hheads hnear hed
        have hcf' := LocalConfinement.checkNode_sound_handler hchk hh (m₀ := ε.heap.length) (h := s'.h)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hold' := LocalConfinement.checkNode_sound_oldPublic_handler hchk hh (W₀ := W₀) (h₀ := ε.heap) (h := s'.h)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hdir' := LocalConfinement.checkNode_sound_directPublic_handler hchk hh (W₀ := W₀) (h₀ := ε.heap)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hncMod' : conf.modHolders.isSome = true → conf.modConfinedEntry.isEmpty = true →
            LocalConfinement.NoConfinedAt (fun _ => False) conf t.label (PointClaims.mapEnv t.mapping (push e ρ)) s'.W s'.h :=
          fun _ _ => LocalConfinement.checkNode_sound_noConfined_handler hchk hh (W := s'.W) (h := s'.h)
            (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hncPub' : requireNc = true → ∀ Cl₀, Cl₀_pred Cl₀ →
            LocalConfinement.NoConfinedAt Cl₀ conf t.label (PointClaims.mapEnv t.mapping (push e ρ)) s'.W s'.h :=
          fun _ _ _ => LocalConfinement.checkNode_sound_noConfined_handler hchk hh (W := s'.W) (h := s'.h)
            (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hmc' : (conf.modConfinedEntry.isEmpty = true ∨ requireNc = true) →
            LocalConfinement.ModConfinedAt conf t.label (PointClaims.mapEnv t.mapping (push e ρ)) s'.W :=
          fun _ => LocalConfinement.checkNode_sound_modConfined_handler hchk hh (W := s'.W)
            (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        exact ⟨⟨hpa, Nat.le_trans hm hadm.length_le⟩, Nat.le_trans hm₀ hadm.length_le,
          wBelow_transfer hadm hwb, roles_transfer hadm hm₀ hroles, hcf', hold', hdir', hncMod', hncPub', hmc'⟩
  exact ⟨_, _, cn, ce, _, _, hj, ho⟩

/-- **Every checked node delivers `confinedPreA`**, using `LocalConfinement.checkNode_sound_normal`,
`LocalConfinement.checkNode_sound_oldPublic`, `LocalConfinement.checkNode_sound_directPublic`,
and `LocalConfinement.checkNode_sound_handler` to discharge both `framedK` at framed nodes and
`ConfinedAt` / `OldPublicAt` / `DirectPublicAt` at every normal and exceptional exit. -/
theorem nodesChecked_confined {k₀ : Nat} {G : NormalGraph ι} {images images_c : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {given : Nat → Bool} {ctx : Nat → List (Ty ι)}
    {edgesIn : Nat → List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)}
    {fresh : Nat → Nat} {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {Tres : Fam} {m : Nat}
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hT : TraversedA G w startNames given ctx edgesIn fresh stated)
    (hheads : HeadsEntered G w startNames ε given m)
    (hnear : LinearNearFuelEq)
    (hcodes : CodesSound G codes)
    (hsums : SummariesSound G images_c sums)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l,
      ∃ ys,
        NodeYieldedR G w startNames ε ctx stated given edgesIn Tres m l r.node r.c r.entry r.st ys
          (framedK (ε := ε) (HeapExpressionRules.stableContext G r.c.context) (framedFOf conf.framedFull) (framedSOf conf.framedFull) l r.st.stepK) ∧
        claims[l]? = some r.c ∧
        LocalConfinement.checkNode G images_c codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv none false r.st.stepEffect = true) :
    NodesChecked P (confinedPreA G w startNames W₀ ε ctx stated conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0))
      (excOf G) Tres (fun _ => True) (fun _ => True) m := by
  have hcore := nodesChecked_confined_core (Cl₀_pred := fun _ => False) (requireNc := false)
    (fun h => by cases h) hok₀ hT hheads hnear hcodes hsums htbP hacc
  intro l ρ s hpre
  obtain ⟨node, hP, hrun⟩ := hcore l ρ s hpre
  refine ⟨node, hP, fun hr hρ => ?_⟩
  obtain ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, hob⟩ := hrun hr hρ
  refine ⟨Ξ, T, cn, ce, Qn, Qe, hsaf, ⟨hob.shape, fun s' v ha hv hT' hQn => ?_, hob.raise⟩⟩
  have hn := hob.normal s' v ha hv hT' hQn
  cases hkc : node.continuation with
  | ret => rw [hkc] at hn; exact ⟨hn.1, trivial⟩
  | _ => rw [hkc] at hn; exact hn

/-- `NodesKeep` for `ensures` over `confinedPreA`, keeping framed facts at return nodes. -/
private theorem returnsEnsured_confined [Instantiates ι] {k₀ : Nat} {G : NormalGraph ι} {images images_c : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {m : Nat}
    {goal : ControlFlow.Goal ι} {ens : List HeapKnowledge.IndexFact}
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images_c sums)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l,
      claims[l]? = some r.c ∧
      LocalConfinement.checkNode G images_c codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv none false r.st.stepEffect = true ∧
      ReturnChecked r goal ens (SinglePass.framedAt conf.framedFull l)) :
    NodesKeep P (confinedPreA G w startNames W₀ ε ctx stated conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0))
      (fun _ _ _ => True) (fun h' v => GraphCode.EnsuresAt ens ε h' (push v ε.env)) (fun _ => True) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  intro l ρ s ⟨⟨hp, _⟩, hm₀, hwb, hroles, hcf, hold, hdir, hncMod, _⟩ _
  obtain ⟨na, hcl, hchk, hrc⟩ := hacc l hp.1.1.1
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρ m s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρ s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  refine ⟨na.node, na.hP, fun hr hρ k h' t' hst hk => ?_⟩
  obtain ⟨-, hkS, -, cn, ce, hj, hn, hx⟩ :=
    stepChecked_parts na.hstep hS na.wf na.below na.width he hcodes na.sums
  have hex := (stepExits_of (hj hr hρ) hn hx).2
  refine ⟨fun hv => ?_, fun _ _ => by cases na.node.handler <;> trivial⟩
  obtain ⟨s', ha, hh, -, hT, -, hF⟩ := (hex k h' t' hst hk).1 hv
  refine contKeeps_of (fun _ _ _ => trivial) fun hret => ?_
  obtain ⟨start, argName, yields, debugNode, answers, hr'⟩ := hrc hret
  have he' := envOk_admissible ha.1 he
  have he_push : EnvOk G (na.c.type :: na.c.context) (push t' ρ) s'.n s'.W := he'.push hT
  have hρ' : ∀ i, RefsOk s'.W (ρ i) := RootsOk.admissible ha.1 hρ
  have htb : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
    htbP na.node (List.mem_of_getElem? na.hP)
  have hsteps : Steps k s.h (instantiate 0 ρ na.node.expression) s'.h t' := hh ▸ hst
  obtain ⟨hfr, hout_cf, _⟩ := LocalConfinement.checkNode_sound_normal hchk hcodes hsums hwl he he_push
    hρ hρ' hkS hm₀ htb hcf hv hr hsteps hk
  have hmod_cf := LocalConfinement.checkNode_sound_mod_nc hchk hcodes hsums hok₀ hwb.1 hwb.2 he
    hρ hkS hroles hcf hold hdir hncMod hv hr hsteps hk
  have hK : framedK (ε := ε) (HeapExpressionRules.stableContext G na.c.context)
      (framedFOf conf.framedFull) (framedSOf conf.framedFull) l na.st.stepK (push t' ρ) s'.h := by
    intro hFl
    unfold framedFOf at hFl
    cases hfa : SinglePass.framedAt conf.framedFull l with
    | none => rw [hfa] at hFl; cases hFl
    | some Ss =>
      have hsupp : ∀ S ∈ framedSOf conf.framedFull l, S.SupportedIn na.st.stepK ρ s.h s'.h := by
        intro S hSmem
        simp only [framedSOf, hfa, Option.getD_some] at hSmem
        rcases framedAt_confined hfa S hSmem with ⟨hmem_fr, rfl⟩ | ⟨w, hmem_out, rfl⟩ | ⟨sp, hmem_mod, hne, rfl⟩
        · exact hfr hmem_fr
        · exact hout_cf w hmem_out na.st.stepK
        · exact hmod_cf sp hmem_mod hne
      exact framedKept_holds (HeapExpressionRules.stableContext_holds he ha.1) hkS hsupp
  have hF_kept : StateHolds G ⟨na.st.result :: na.entry.names,
      (SinglePass.keptStep (HeapExpressionRules.stableContext G na.c.context)
        (SinglePass.framedAt conf.framedFull l) na.entry na.st).store, na.entry.fresh⟩
      (w.implies l) startNames ε (push t' ρ) m s' :=
    stateHolds_keep hF (keptHolds_of_framedK hK)
  rcases returnCheck_ensures hr' with hnil | hempty | hctxe | hc
  · subst hnil; intro F hF'; cases hF'
  · exact (ExpressionEffects.emptyType_sound hempty hT).elim
  · obtain ⟨A, hA, hnil⟩ := List.any_eq_true.mp hctxe
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
    exact (ExpressionEffects.emptyType_sound hnil (he'.2 i A hi)).elim
  · rw [← hh]
    exact pass_return_ensures hF_kept he' passTracked_names hc

omit [DecidableEq ι] [Hashable ι] in
/-- Lift `NodesChecked` from `confinedPreA` to `confinedPreU` by adjoining
`StableNow`. -/
theorem nodesChecked_confined_U {k₀ : Nat} {P : Program} {G : NormalGraph ι} {w : Walk ι} {startNames : List Nat}
    {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {ctx : Nat → List (Ty ι)}
    {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {widthFn : Nat → Nat} {Ξres Tres : Fam} {m : Nat}
    (hw : NodesChecked P (confinedPreA G w startNames W₀ ε ctx stated conf widthFn) Ξres Tres
      (fun _ => True) (fun _ => True) m)
    (fields : List (Nat × String)) (h₀ : Heap) :
    NodesChecked P (confinedPreU G w startNames W₀ ε ctx stated conf widthFn fields h₀) Ξres Tres
      (fun _ => True) (fun _ => True) m :=
  (nodesCheckedR_stable (Ret := fun _ _ _ _ => True) (RetE := fun _ _ _ _ => True)
    (S := fun s => GraphCode.ArgumentPathTracking.StableNow fields ε.env h₀ s.W)
    (fun _ _ ha hs => hs.transfer ha.1 ha.2) hw.toR).toPlain

end ConfinedWalk

section ConfinedSound
variable {ι : Type} [Labels ι]

/-- **THE GRAPH THEOREM for a confined run**: when `c.confinement = some conf`
and `c.AcceptsWalk after`, `SinglePass.run` checked `c.framed = conf.framed`
and `checkWalkConfinement` on every visited node. Threading `ConfinedAt` and
`OldPublicAt` through `confinedPreU` yields `Target.GraphGuarantee` with
`publicEntry = conf.modHolders`. -/
theorem run_sound_checked_confined (hrun : RunTraversedC ι) (hyield : NodesYield ι) (hnear : LinearNearFuelEq)
    (hreg : RegionsHeld ι) {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {admits : MixedAssignment ι → Prop} {conf : LocalConfinement.Table}
    (hacc : c.AcceptsWalk after) (hconf : c.confinement = some conf) (hpoly : c.poly = none)
    (hscope : Target.CheckerScope G I c.passChecker admits)
    (hcodes : CodesSound G c.codes) (hfc : EffectSpecCheck.FreshCodesSound G c.freshCodes)
    (hsums : SummariesSound G I after.summaries.toList)
    (hfields : ∀ Φ regions exc, Target.regionOf c.regional = some (Φ, regions, exc) →
      GraphCode.ArgumentPathTracking.checkEntryFields G c.inputs regions = true) :
    Target.GraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices c.assertions
      c.bound c.ensures (Target.regionOf c.regional) (Target.specOf c.effectSpec) conf.modHolders
      conf.preservesPublicParams conf.modConfinedEntry := by
  have hp : RunPremises G I c after admits := ⟨hacc, hscope, hcodes, hsums, hfields⟩
  obtain ⟨r, hchk⟩ := hrun G I c after hacc hsums
  obtain ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ := hchk
  obtain ⟨hfr_eq, hwc⟩ := confinement_of_accepts hacc hconf hw
  have hdir_ok := startDirectPublic_of_accepts hacc hconf hpoly hw
  have hnc_ok := startNoConfined_of_accepts_any hacc hconf hw
  simp only [hpoly, SinglePass.combinedFramed, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hfr_eq hwc
  have hpf : c.poly.isSome = false := by simp [hpoly]
  have hsums_c : SummariesSound G (after.images I) after.summaries.toList :=
    ProgramCertificates.summariesSound_knownExt (after.images_knownExt I) hsums
  have hstart_ok := start_ok_of_walkConfinement hwc
  let widthFn : Nat → Nat := fun lbl => ((c.claims[lbl]?).map (·.context.length)).getD 0
  have hnode_conf : ∀ l (hl : r.w.visited l),
      c.claims[l]? = some (r.node l hl).c ∧
      LocalConfinement.checkNode G (after.images I) c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect = true := by
    intro l hl
    have hl' : (ofPass σ.walk (passHeads c)).visited l := hweq ▸ hl
    obtain ⟨lw, hlw, hvis⟩ := hl'
    have hstep_rec := hst_eq l hl
    simp only [hlw, Option.bind_some] at hstep_rec
    obtain ⟨cl, hcl, hchk_l⟩ := checkNode_of_walkConfinement hwc hlw hvis (r.node l hl).hP hstep_rec
    obtain ⟨_, env, _, _, _, _, _, _, _, hclaimed, _, _, _, _, _, _, _, _, hrc, _⟩ := (hd l hl).2
    have hlt : l < c.claims.length := by
      cases h : decide (l < c.claims.length) with
      | true => exact of_decide_eq_true h
      | false =>
        have : c.claims[l]? = none := List.getElem?_eq_none (by simpa using h)
        rw [this] at hcl; cases hcl
    have hcl_eq : cl = (r.node l hl).c := by
      have h1 : c.claims[l] = cl := by
        have := List.getElem?_eq_getElem hlt
        rw [hcl] at this
        exact Option.some.inj this.symm
      rw [hrc, hclaimed]
      simpa [hlt] using h1.symm
    subst hcl_eq
    exact ⟨hcl, hchk_l⟩
  have hwalk_of : ∀ (η : MixedAssignment ι), admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀)
      (ε : HeapKnowledge.EntryState) (m : Nat),
      HeapOk k₀ W₀ ε.heap →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesChecked c.P (confinedPreA (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn)
        (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (fun _ => True) (fun _ => True) m := by
    intro η hη k₀ W₀ ε m hok₀ htbP
    obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
    refine nodesChecked_confined (pc := pc') (W₀ := W₀) hok₀ (r.traversed.reassign η) (headsEntered_of_recorded r.heads) hnear
      (codesSound_reassign hcodes η) (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) htbP fun l hl => ?_
    obtain ⟨ys, hY⟩ := hyield G I c after admits hp r
      ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη ε m l hl
    obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
    refine ⟨(nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf, ys, ?_, hcl, ?_⟩
    · rw [hfr_eq] at hY; exact hY
    · exact (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l
  have hstable : ∀ (η : MixedAssignment ι), admits η →
      ∀ Φ regions exc, Target.regionOf c.regional = some (Φ, regions, exc) →
        ∀ ρ (s : IndexedHeap), EnvOk (reassign G η) c.inputs ρ s.n s.W →
          GraphCode.ArgumentPathTracking.StableNow (GraphCode.ArgumentPathTracking.stableFields regions) ρ s.h s.W := by
    intro η _ Φ regions exc hr ρ s he
    exact GraphCode.ArgumentPathTracking.checkEntryFields_sound
      ((checkEntryFields_reassign G η c.inputs regions).trans (hfields Φ regions exc hr)) he s.pos s.ok
  have hstartU : ∀ (η : MixedAssignment ι) (hη : admits η) {ρ : Env} {m : Nat} {s : IndexedHeap},
      EnvOk (reassign G η) c.inputs ρ s.n s.W → HeapSeparation.Holds c.entrySeparation ρ →
      HeapKnowledge.IndexHolds ⟨ρ, s.h⟩ c.entryIndices ρ s.h →
      ModuleOwnership.PublicEntryHolds conf.modHolders c.inputs.length ρ s.W s.h →
      m ≤ s.h.length →
      confinedPreU (reassign G η) r.w (List.range c.inputs.length) s.W ⟨ρ, s.h⟩ r.ctx r.stated conf widthFn
        (regionFields (Target.regionOf c.regional)) s.h (fun _ => False) false c.start ρ m s := by
    intro η hη ρ m s hv hs hi hpub hm
    refine ⟨⟨⟨r.start.entered η ρ m s hv hs hi, hm⟩, Nat.le_refl _,
      ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩, fun _ _ => rfl,
      confinedAt_of_start hstart_ok, oldPublicAt_of_start hstart_ok s.ok hpub,
      directPublicAt_of_start hdir_ok s.ok hpub,
      fun hms _ => noConfinedAt_of_start hnc_ok s.ok hpub hms,
      (fun h => by cases h),
      fun hor => hor.elim (modConfinedAt_of_start_empty hnc_ok) (fun h => by cases h)⟩, ?_⟩
    cases hr : Target.regionOf c.regional with
    | none => exact ⟨fun p hp' => by simp [regionFields] at hp', fun l hl => Footprints.HeapOk.isSpineCell_role s.ok hl⟩
    | some reg =>
      obtain ⟨Φ, regions, exc⟩ := reg
      simpa [regionFields] using hstable η hη Φ regions exc hr ρ s hv
  have hlabelled := assertionsLabelled_of_checked labelsChecked G I c after admits hp r
  exact
    { source := accepts_source hacc
      safe := fun η hη n W h ρ he hpub hPn hρ => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        cases n with
        | zero => exact hρ
        | succ n =>
          let s : IndexedHeap := ⟨n + 1, W, h, Nat.zero_lt_succ _, ha, ho⟩
          have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
            fun node hm => Confinement.refsOk_tmRefsBelow ho (hPn node hm)
          exact graph_safe_at (nodesChecked_confined_U (hwalk_of η hη W ⟨ρ, h⟩ 0 ho htbP)
              (regionFields (Target.regionOf c.regional)) h)
            confinedPreU_adminClosed (hstartU η hη (s := s) hv hs hi hpub (by simp)) hPn hρ
      bounded := fun Φ Ψ fr hb E K hP η hη n W h L d _ he hpub hgo _ _ => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        have hkeep := footprintKept_of_walk hp (fun l hl => (hd l hl).1) hpoly hη hb ⟨envOf L d, h⟩ h
        exact keeps_postExc (hP ▸ nodesChecked_confined_U (hwalk_of η hη W ⟨envOf L d, h⟩ h.length ho htbP)
            (regionFields (Target.regionOf c.regional)) h)
          confinedPreU_adminClosed (nodesKeep_anti (fun _ _ _ hu => hu.1.1.1.1) (hP ▸ hkeep)) (fun _ _ _ h => h)
          n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
          (fun hq ha' ho' => hstartU η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub (by simp))
          (.inr (Footprints.Closed.Holds.refl Φ h))
      ensured := fun hne E K hP η hη n W h L d _ he hpub hgo => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
        have hret := returnsEnsured_confined (pc := pc') (goal := c.goal) (ens := c.ensures)
          (W₀ := W) (ε := ⟨envOf L d, h⟩) (m := 0) (stated := r.stated) (conf := conf) ho
          (codesSound_reassign hcodes η) (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) htbP (fun l hl => by
            obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
            have hrc_k := ((hd l hl).1.ret hne).reassign hpc
            rw [hfr_eq] at hrc_k
            refine ⟨(nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf, hcl, ?_, fun hret => hrc_k hret⟩
            exact (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
              (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l)
        exact (keeps_postExc (hP ▸ nodesChecked_confined_U (hwalk_of η hη W ⟨envOf L d, h⟩ 0 ho htbP)
            (regionFields (Target.regionOf c.regional)) h)
          confinedPreU_adminClosed (nodesKeep_anti (fun _ _ _ hu => hu.1) (hP ▸ hret)) (fun _ _ _ h => h)
          n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
          (fun hq ha' ho' => hstartU η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub (by simp))
          (by simp [StateKeeps])).post
      regionally := fun Φ regions exc hr E K hP η hη n W h L d _ he hpub hgo => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        obtain ⟨X, hX⟩ := hreg G I c after admits hpoly hp r
          ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη Φ regions exc hr
        have hcat : GraphCode.ArgumentRegionGraph.InitHeapOk (envOf L d) h := ⟨n, W, ho, (GraphCode.goto_refs hgo).2⟩
        have hf : regionFields (Target.regionOf c.regional) = GraphCode.ArgumentPathTracking.stableFields regions := by
          simp [regionFields, hr]
        exact keeps_postExc (hP ▸ nodesChecked_confined_U (hwalk_of η hη W ⟨envOf L d, h⟩ h.length ho htbP)
            (regionFields (Target.regionOf c.regional)) h)
          confinedPreU_adminClosed (nodesKeep_anti (fun _ _ _ hu => ⟨hu.1.1.1.1, hf ▸ hu.2⟩) (hP ▸ (hX ⟨envOf L d, h⟩ h hcat).2))
          (fun _ _ _ h => h) n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
          (fun hq ha' ho' => hstartU η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub (by simp))
          (hX ⟨envOf L d, h⟩ h hcat).1
      specd := specd_of_walk (publicEntry := conf.modHolders) (by simp [hconf]) hp hfc ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ hpoly
        (pre := fun η _ W₀ ε _ => confinedPreU (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn
          (regionFields (Target.regionOf c.regional)) ε.heap)
        (fun η hη _ W₀ ε hok₀ htb => nodesChecked_confined_U (hwalk_of η hη W₀ ε ε.heap.length hok₀ htb)
          (regionFields (Target.regionOf c.regional)) ε.heap)
        (fun _ _ _ _ => confinedPreU_adminClosed)
        (fun _ _ _ _ _ _ _ hu => hu.1.1.1.1)
        (fun η hη _ W₀ ε htb l hl ρ s h' v k hu href hρ hv hsteps hkn x hx loc u hlk hget => by
          simp only [specConfOwned, hconf] at hx
          by_cases hfr_l : conf.framedNodes.contains l = true
          · simp only [hfr_l, ↓reduceIte] at hx
            obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
            obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
            let na := (nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf
            have hchk' := (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
              (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l
            have hpass := hu.1.1.1.1
            have hS : StateHolds (reassign G η) na.entry (r.w.implies l) (List.range c.inputs.length) ε ρ ε.heap.length s :=
              na.hentry ▸ hpass.1.2
            have he : EnvOk (reassign G η) na.c.context ρ s.n s.W := na.hctx ▸ hpass.2
            obtain ⟨-, hkS, -, _, _, hparts⟩ := stepChecked_parts na.hstep hS na.wf na.below na.width he (codesSound_reassign hcodes η) na.sums
            have hsafe := SafePostW.erase (SafePostExc.post (hparts.1 href hρ))
            obtain ⟨m', hpos', hm', W', hW', hadm', hok', hvref, hT⟩ := safe_steps_val_pos hkn s.adm s.ok hsteps hsafe hv
            let s' : IndexedHeap := ⟨m', W', h', hpos', hadm', hok'⟩
            have he' : EnvOk (reassign G η) (na.c.type :: na.c.context) (push v ρ) s'.n s'.W :=
              (he.transfer m' hm' W' hW').push hT
            have hρ' : ∀ j, RefsOk s'.W (ρ j) := fun j => RefsOk_mono hW' (RefsOk_trunc hm' (hρ j))
            have hwl : widthFn l = na.c.context.length := by
              change widthFn l = (r.node l hl).c.context.length
              simp [widthFn, hcl]
            have htb_l : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
              htb na.node (List.mem_of_getElem? na.hP)
            have hcf : LocalConfinement.ConfinedAt conf widthFn l ρ ε.heap.length s.h := hu.1.2.2.2.2.1
            have hm₀ : ε.heap.length ≤ s.h.length := hu.1.2.1
            obtain ⟨hfr, -, -⟩ := LocalConfinement.checkNode_sound_normal (s' := s') hchk' (codesSound_reassign hcodes η)
              (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) hwl he he' hρ hρ' hkS hm₀ htb_l hcf hv href hsteps hkn
            have hsupp := hfr (List.contains_iff_mem.mp hfr_l)
            have hmem_fp : (Footprints.Region.fields x, Footprints.Change.keep) ∈
                Confinement.confinedFootprint (conf.at l).owned (conf.at l).ownedArr :=
              List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
            have hrm : Footprints.Region.mem ρ s.h (Footprints.Region.fields x) loc = true := by
              simp only [Footprints.Region.mem, List.contains_iff_mem, Footprints.fieldLocs,
                List.mem_map, List.mem_filter, bne_iff_ne]
              have hlk_mem : (GraphCode.ArgumentRegionFresh.cellKey, loc) ∈ Footprints.fieldsOf (ρ x) := by
                revert hlk
                induction Footprints.fieldsOf (ρ x) with
                | nil => intro h; cases h
                | cons hd tl ih =>
                  obtain ⟨k, v⟩ := hd
                  intro h
                  simp only [List.lookup] at h
                  split at h
                  · rename_i heq
                    cases h
                    rw [beq_iff_eq.mp heq]
                    exact List.Mem.head _
                  · exact List.Mem.tail _ (ih h)
              refine ⟨(GraphCode.ArgumentRegionFresh.cellKey, loc),
                ⟨hlk_mem, ?_⟩, rfl⟩
              change GraphCode.ArgumentRegionFresh.cellKey ≠ arraySpineKey
              decide
            obtain ⟨v', hv', hch⟩ := hsupp _ hmem_fp loc u hrm hget
            exact hch ▸ hv'
          · rw [ite_eq_right hfr_l] at hx; cases hx)
        (fun η hη _ W₀ ε hok₀ htb l hl ρ s h' v k hu href hρ hv hsteps hkn x hx loc u hlk hget => by
          simp only [specConfOwnedArr, SinglePass.specConfOwnedArr, hconf, List.mem_append] at hx
          obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
          obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
          let na := (nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf
          have hchk' := (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
            (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l
          have hpass := hu.1.1.1.1
          have hS : StateHolds (reassign G η) na.entry (r.w.implies l) (List.range c.inputs.length) ε ρ ε.heap.length s :=
            na.hentry ▸ hpass.1.2
          have he : EnvOk (reassign G η) na.c.context ρ s.n s.W := na.hctx ▸ hpass.2
          obtain ⟨-, hkS, -, _, _, hparts⟩ := stepChecked_parts na.hstep hS na.wf na.below na.width he (codesSound_reassign hcodes η) na.sums
          have hsafe := SafePostW.erase (SafePostExc.post (hparts.1 href hρ))
          obtain ⟨m', hpos', hm', W', hW', hadm', hok', hvref, hT⟩ := safe_steps_val_pos hkn s.adm s.ok hsteps hsafe hv
          let s' : IndexedHeap := ⟨m', W', h', hpos', hadm', hok'⟩
          have he' : EnvOk (reassign G η) (na.c.type :: na.c.context) (push v ρ) s'.n s'.W :=
            (he.transfer m' hm' W' hW').push hT
          have hρ' : ∀ j, RefsOk s'.W (ρ j) := fun j => RefsOk_mono hW' (RefsOk_trunc hm' (hρ j))
          have hwl : widthFn l = na.c.context.length := by
            change widthFn l = (r.node l hl).c.context.length
            simp [widthFn, hcl]
          have htb_l : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
            htb na.node (List.mem_of_getElem? na.hP)
          obtain ⟨_, hm₀, hwb, hroles, hcf, hold, hdir, hncMod, _, _⟩ := hu.1
          have hrm : Footprints.Region.mem ρ s.h (Footprints.Region.spine x []) loc = true := by
            simp [Footprints.Region.mem, HeapKnowledge.readPath, hlk]
          rcases hx with hx_fr | hx_nc
          · by_cases hfr_l : conf.framedNodes.contains l = true
            · simp only [hfr_l, ↓reduceIte] at hx_fr
              obtain ⟨hfr, -, -⟩ := LocalConfinement.checkNode_sound_normal (s' := s') hchk' (codesSound_reassign hcodes η)
                (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) hwl he he' hρ hρ' hkS hm₀ htb_l hcf hv href hsteps hkn
              have hsupp := hfr (List.contains_iff_mem.mp hfr_l)
              have hmem_fp : (Footprints.Region.spine x [], Footprints.Change.keep) ∈
                  Confinement.confinedFootprint (conf.at l).owned (conf.at l).ownedArr :=
                List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hx_fr, by simp⟩)
              obtain ⟨v', hv', hch⟩ := hsupp _ hmem_fp loc u hrm hget
              exact hch ▸ hv'
            · rw [ite_eq_right hfr_l] at hx_fr; cases hx_fr
          · by_cases hcond : (conf.modHolders.isSome && conf.modConfinedEntry.isEmpty &&
                conf.modOutsideNodes.any (fun p => p.1 == l && SinglePass.specSpinesKeepNonConfined p.2)) = true
            · simp only [hcond, ↓reduceIte] at hx_nc
              simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨hmh, hme⟩, ⟨l', sp⟩, hmem_mod, rfl, hsk⟩ := hcond
              have hne : (conf.at l').noConfined ≠ [] := by intro h; rw [h] at hx_nc; cases hx_nc
              have hmod := LocalConfinement.checkNode_sound_mod_nc (s' := s') hchk' (codesSound_reassign hcodes η)
                (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) hok₀ hwb.1 hwb.2 he
                hρ hkS hroles hcf hold hdir hncMod hv href hsteps hkn sp hmem_mod
                (.inr (.inr (by simp [hmh, hme, hne])))
              have hq_empty : Footprints.SepQuery.empty.Sound ρ s.h := fun _ _ _ _ h => by
                simp [Footprints.SepQuery.empty] at h
              have hdisj_spine : ∀ R : CallEffects.EffectRegion,
                  R.disjointBase (Footprints.Region.spine x []) = R.disjointBase (Footprints.Region.spine 0 []) := fun R => by
                cases R <;> rfl
              have hkeeps : Confinement.specKeepsFootprint sp (r.node l' hl).st.stepK
                  [(Footprints.Region.spine x [], Footprints.Change.keep)]
                  (fun y => (conf.at l').publicSlots.contains y)
                  (conf.at l').owned (conf.at l').ownedArr (conf.at l').freshFields
                  .empty (conf.directPathsAt l') (conf.at l').noConfined = true := by
                simp only [SinglePass.specSpinesKeepNonConfined, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsk
                obtain ⟨hdflt, hentries⟩ := hsk
                simp only [Confinement.specKeepsFootprint, Confinement.specKeepsFootprintWithPairs,
                  List.all_cons, List.all_nil, Bool.and_true, Confinement.specBoundsEntry, Bool.or_eq_true]
                left
                simp only [Confinement.specBoundsRegion, Bool.or_eq_true, Bool.and_eq_true]
                right
                refine ⟨List.all_eq_true.mpr ?_, .inl (by simp [hdflt, Footprints.Change.le])⟩
                rintro ⟨R', c'⟩ hmem'
                have h1 := hentries (R', c') hmem'
                simp only [Bool.or_eq_true, beq_iff_eq] at h1
                rcases h1 with (rfl | rfl) | hdisj
                · simp [Footprints.Change.le]
                · simp [Confinement.regionRootOf]
                  exact .inr (.inr hx_nc)
                · rw [hdisj_spine]
                  simp [hdisj]
              have hsupp : Footprints.Supported [(Footprints.Region.spine x [], Footprints.Change.keep)] ρ s.h s'.h := by
                have hmod' : (Confinement.FrameSpec.modSpec sp (conf.at l').publicSlots (conf.at l').owned
                    (conf.at l').ownedArr (conf.at l').freshFields (conf.directPathsAt l') (conf.at l').noConfined).SupportedIn
                    (r.node l' hl).st.stepK ρ s.h s'.h := by
                  simpa [hmh, hme] using hmod
                exact hmod' .empty hq_empty _ hkeeps
              obtain ⟨v', hv', hch⟩ := hsupp _ (List.Mem.head _) loc u hrm hget
              exact hch ▸ hv'
            · rw [ite_eq_right hcond] at hx_nc; cases hx_nc)
        (fun η hη ρ s hv hs hi hpub => hstartU η hη hv hs hi hpub (Nat.le_refl _))
      asserted := fun η hη n W h ρ he hpub hPn hρ l k hl j h' ρ' hj hrun => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        cases n with
        | zero => omega
        | succ n =>
          let s : IndexedHeap := ⟨n + 1, W, h, Nat.zero_lt_succ _, ha, ho⟩
          have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
            fun node hm => Confinement.refsOk_tmRefsBelow ho (hPn node hm)
          obtain ⟨s', he', hp'⟩ := reached_pre (nodesChecked_confined_U (hwalk_of η hη W ⟨ρ, h⟩ 0 ho htbP)
              (regionFields (Target.regionOf c.regional)) h)
            confinedPreU_adminClosed (hstartU η hη (s := s) hv hs hi hpub (by simp)) hPn hρ (transitions_of_reachesIn hrun) hj
          exact he' ▸ hp'.1.1.1.2 k (hlabelled l k hl hp'.1.1.1.1.1.1)
      preservesPub := fun np hnp E K hP η hη n W h L d comp he hpub hmc hgo => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
        let Cl₀_pred : (Nat → Prop) → Prop := fun Cl₀ =>
          ModuleOwnership.ClosedPublic W h Cl₀ ∧ ∀ i, i < np → ModuleOwnership.DirectIn Cl₀ (envOf L d i)
        have hcore := nodesChecked_confined_core (Cl₀_pred := Cl₀_pred) (requireNc := true)
          (fun _ => by rw [hnp]; rfl) (pc := pc') (W₀ := W) (ε := ⟨envOf L d, h⟩) (m := 0)
          (Tres := GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
          ho (r.traversed.reassign η) (headsEntered_of_recorded r.heads) hnear
          (codesSound_reassign hcodes η) (Parametricity.summariesSound_reassign G η (after.images I) hsums_c) htbP fun l hl => by
            obtain ⟨ys, hY⟩ := hyield G I c after admits hp r
              ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη ⟨envOf L d, h⟩ 0 l hl
            obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
            refine ⟨(nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf, ys, ?_, hcl, ?_⟩
            · rw [hfr_eq] at hY; exact hY
            · exact (LocalConfinement.checkNode_reassign G η (after.images I) c.codes after.summaries.toList c.claims conf l
                (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv none false (r.node l hl).st.stepEffect).trans hchk_l
        have hsaf := graph_safeV (hP ▸ hcore) confinedPreA_adminClosed n W h (.goto E K c.start L d comp)
          (.at c.start (envOf L d)) .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
          (fun hpos ha' ho' => by
            let s : IndexedHeap := ⟨n, W, h, hpos, ha', ho'⟩
            exact ⟨⟨r.start.entered η (envOf L d) 0 s hv hs hi, Nat.zero_le _⟩, Nat.le_refl _,
              ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩, fun _ _ => rfl,
              confinedAt_of_start hstart_ok, oldPublicAt_of_start hstart_ok ho' hpub,
              directPublicAt_of_start hdir_ok ho' hpub,
              fun hms _ => noConfinedAt_of_start hnc_ok ho' hpub hms,
              fun _ Cl₀ ⟨hcl₀, hargs⟩ => noConfinedAt_of_start_pub hnp hnc_ok ho' hpub hcl₀ hargs,
              fun _ => modConfinedAt_of_start hnc_ok hmc⟩)
        exact SafePostExcV.weaken (fun _ _ _ _ hq Cl₀ hcl₀ hargs => hq rfl Cl₀ ⟨hcl₀, hargs⟩) (fun _ _ _ _ h => h) hsaf }

/-- **THE GRAPH THEOREM of the single pass**: dispatches `Target.RunCall.Accepts`
between the checked local-confinement walk (`run_sound_checked_confined`) and
the unframed walk (`run_sound_checked_unframed`). -/
theorem run_sound_pass (hrec : RecordsSound ι) (hchk : RecordsChecked ι) (hyield : NodesYield ι)
    (hnear : LinearNearFuelEq) (hreg : RegionsHeld ι) : Target.RunSound ι := by
  intro G I c after admits ⟨hacc, hmode, hpoly⟩ hscope hcodes hfc hsums hfields
  cases hconf : c.confinement with
  | some conf =>
    simp only [Target.publicEntryOf, Target.preservesPublicOf, Target.modConfinedOf]
    exact run_sound_checked_confined (run_traversedC hrec hchk) hyield hnear hreg hacc hconf hpoly hscope hcodes hfc hsums hfields
  | none =>
    have hnf : c.framed = [] := by
      rcases hmode with hcf | hnf
      · rw [hconf] at hcf; cases hcf
      · exact hnf
    simp only [Target.publicEntryOf, Target.preservesPublicOf, Target.modConfinedOf]
    exact run_sound_checked_unframed (run_traversedC hrec hchk) hyield hnear hreg hacc hnf hconf hpoly hscope hcodes hfc hsums hfields

end ConfinedSound

end Verification.TolerantFrames
