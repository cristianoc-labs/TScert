module

public import Verification.Programs.TolerantFramesComposeRunSound

@[expose] public section

/-! # Tolerant frames: soundness of checked closed `EffectSpec` and `FreshRegionAt`

When `SinglePass.run` accepts with `effectSpec = some g`, it has checked
`SinglePass.checkWalkEffectSpec` (`g.spec.wf`, `checkStartEntry g.table start`,
and `EffectSpecCheck.checkNode` on every visited node). This module proves:
1. `rolesPreserved_transfer`: `EffectSpecCheck.RolesPreserved W₀ s.W` is
   preserved by every admissible transition (`Admissible`).
2. `effectSpecKept_of_walk`: `NodesKeep` over `passPreT ∧ RolesPreserved`
   discharging `EffectSpecCheck.SpecAt`, `g.spec.Holds`, and `FreshRegionAt`
   via `EffectSpecCheck.checkNode_sound_normal` and `checkNode_sound_handler`.
3. `specd_of_walk`: packages `keeps_postExc` + `nodesCheckedR_stable` to
   discharge the `specd` field of `Target.GraphGuarantee` for both unframed
   and confined walks. -/

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.HeapObservations Verification.EffectSpecCheck Verification.Footprints

section Helpers
variable {ι : Type} [DecidableEq ι]

/-- `RolesPreserved W₀ s.W` transfers across any admissible step `Admissible s s'`. -/
theorem rolesPreserved_transfer {n₀ : Nat} {W₀ : WorldT n₀} {s s' : IndexedHeap}
    (ha : Admissible s s') (hr : EffectSpecCheck.RolesPreserved W₀ s.W) :
    EffectSpecCheck.RolesPreserved W₀ s'.W := by
  intro l role hl
  have h1 := hr l role hl
  exact WExt_roleAt ha.2 (by simpa [roleAt_trunc] using h1)

/-- Lift any `NodesChecked` with `RolesPreserved W₀ s.W`. -/
theorem nodesChecked_rolesPreserved {P : Program} {pre : Nat → Assertion} {Ξres Tres : Fam}
    {m n₀ : Nat} {W₀ : WorldT n₀}
    (hw : NodesChecked P pre Ξres Tres (fun _ => True) (fun _ => True) m) :
    NodesChecked P (fun l ρ m s => pre l ρ m s ∧ EffectSpecCheck.RolesPreserved W₀ s.W)
      Ξres Tres (fun _ => True) (fun _ => True) m :=
  (nodesCheckedR_stable (Ret := fun _ _ _ _ => True) (RetE := fun _ _ _ _ => True)
    (S := fun s => EffectSpecCheck.RolesPreserved W₀ s.W)
    (fun _ _ ha hr => rolesPreserved_transfer ha hr) hw.toR).toPlain

/-- `AdminClosed` lifts across adjoining `RolesPreserved W₀ s.W`. -/
theorem adminClosed_rolesPreserved {pre : Nat → Assertion} {m n₀ : Nat} {W₀ : WorldT n₀}
    (hac : AdminClosed pre m) :
    AdminClosed (fun l ρ m s => pre l ρ m s ∧ EffectSpecCheck.RolesPreserved W₀ s.W) m :=
  fun l ρ s s' ha hh ⟨hp, hr⟩ => ⟨hac l ρ s s' ha hh hp, rolesPreserved_transfer ha hr⟩

/-- `s.W` extends a truncation of `W₀` (`WBelow`), stronger than `RolesPreserved`
and preserved by every admissible transition (`Admissible`). -/
def WBelow {n₀ : Nat} (W₀ : WorldT n₀) (s : IndexedHeap) : Prop :=
  ∃ hs : s.n ≤ n₀, WExt (trunc s.n hs W₀) s.W

/-- `WBelow W₀ s` implies `RolesPreserved W₀ s.W`. -/
theorem rolesPreserved_of_wBelow {n₀ : Nat} {W₀ : WorldT n₀} {s : IndexedHeap}
    (hb : WBelow W₀ s) : EffectSpecCheck.RolesPreserved W₀ s.W := by
  obtain ⟨hs, hw⟩ := hb
  intro l role hl
  exact WExt_roleAt hw (by simpa [roleAt_trunc] using hl)

/-- `WBelow W₀ s` transfers across any admissible step `Admissible s s'`. -/
theorem wBelow_transfer {n₀ : Nat} {W₀ : WorldT n₀} {s s' : IndexedHeap}
    (ha : Admissible s s') (hb : WBelow W₀ s) : WBelow W₀ s' := by
  obtain ⟨hs, hw⟩ := hb
  have hs' : s'.n ≤ n₀ := Nat.le_trans ha.1 hs
  refine ⟨hs', WExt_trans ?_ ha.2⟩
  simpa [trunc_trunc] using WExt_trunc ha.1 hw

/-- Lift any `NodesChecked` with `WBelow W₀ s`. -/
theorem nodesChecked_wBelow {P : Program} {pre : Nat → Assertion} {Ξres Tres : Fam}
    {m n₀ : Nat} {W₀ : WorldT n₀}
    (hw : NodesChecked P pre Ξres Tres (fun _ => True) (fun _ => True) m) :
    NodesChecked P (fun l ρ m s => pre l ρ m s ∧ WBelow W₀ s)
      Ξres Tres (fun _ => True) (fun _ => True) m :=
  (nodesCheckedR_stable (Ret := fun _ _ _ _ => True) (RetE := fun _ _ _ _ => True)
    (S := fun s => WBelow W₀ s)
    (fun _ _ ha hb => wBelow_transfer ha hb) hw.toR).toPlain

/-- `AdminClosed` lifts across adjoining `WBelow W₀ s`. -/
theorem adminClosed_wBelow {pre : Nat → Assertion} {m n₀ : Nat} {W₀ : WorldT n₀}
    (hac : AdminClosed pre m) :
    AdminClosed (fun l ρ m s => pre l ρ m s ∧ WBelow W₀ s) m :=
  fun l ρ s s' ha hh ⟨hp, hb⟩ => ⟨hac l ρ s s' ha hh hp, wBelow_transfer ha hb⟩

/-- The `owned` local-confinement slots available to `EffectSpecCheck` at label `l`. -/
def specConfOwned (conf : Option LocalConfinement.Table) : Nat → List Nat :=
  match conf with
  | some tbl => fun l => if tbl.framedNodes.contains l then (tbl.at l).owned else []
  | none => fun _ => []

/-- The `ownedArr` local-confinement slots available to `EffectSpecCheck` at label `l`. -/
abbrev specConfOwnedArr (conf : Option LocalConfinement.Table) : Nat → List Nat :=
  SinglePass.specConfOwnedArr conf

/-- Unpack `checkWalkEffectSpec` at any visited node with known `P[l]?` and `stepped`. -/
private theorem checkNode_of_walkEffectSpec {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start : Nat} {g : EffectSpecCheck.Goal} {w : SinglePass.Walk ι}
    {pub : Option (List Nat)} {inWidth : Nat}
    {ce : EffectSpecCheck.ConfinedEntry} {confOwned : Nat → List Nat}
    {freshCodes : List (CodeEntry ι)} {useThrowOnly : Bool} {inTys : List (Ty ι)}
    {confOwnedArr : Nat → List Nat}
    (h : SinglePass.checkWalkEffectSpec G I codes sums P claims start g w (fun _ => none) pub inWidth ce confOwned freshCodes useThrowOnly inTys confOwnedArr = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    g.spec.wf = true ∧
    EffectSpecCheck.checkStartEntry g.table start g.confined = true ∧
    ∃ cl, claims[l]? = some cl ∧
      EffectSpecCheck.checkNode G I codes sums g.spec g.onThrow g.freshRegion g.table l
        node cl st.stepK st.stepDeriv (fun _ => false) none pub inWidth ce (confOwned l) freshCodes useThrowOnly inTys (confOwnedArr l) g.freshObj = true := by
  simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at h
  obtain ⟨⟨hwf, hstart⟩, hall⟩ := h
  have hlt : l < P.length := by
    cases hlt : decide (l < P.length) with
    | true => exact of_decide_eq_true hlt
    | false =>
      have : P[l]? = none := List.getElem?_eq_none (by simpa using hlt)
      rw [this] at hP; cases hP
  have h1 := List.all_eq_true.mp hall l (List.mem_range.mpr hlt)
  simp only [hlw, hvis, ↓reduceIte, hP, hst] at h1
  cases hcl : claims[l]? with
  | none => rw [hcl] at h1; cases h1
  | some cl =>
    rw [hcl] at h1
    exact ⟨hwf, hstart, cl, rfl, h1⟩

end Helpers

section SpecSound
variable {ι : Type} [Labels ι]

/-- **Per-node `NodesKeep` for a checked closed `EffectSpec` goal**: from
`P_pre` (entailing `passPreT` and `howned`) and `WBelow W₀ s`, every visited
node maintains `EffectSpecCheck.SpecAtFull` across normal and handler exits,
establishes `g.spec.Holds` (and `FreshRegionAt` when `g.freshRegion`) on return,
and establishes `g.onThrow = true → g.spec.Holds` on uncaught throws. -/
theorem effectSpecKept_of_walk {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {admits : MixedAssignment ι → Prop}
    (hp : RunPremises G I c after admits)
    (hfc : EffectSpecCheck.FreshCodesSound G c.freshCodes)
    {r : RunWalkA G I c} (hchk : WalkChecked c r) (hpoly : c.poly = none)
    {g : EffectSpecCheck.Goal} (hes : c.effectSpec = some g)
    {η : MixedAssignment ι} (hη : admits η)
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (he₀ : EnvOk (reassign G η) c.inputs ε.env n₀ W₀)
    (hpub : ModuleOwnership.PublicEntryHolds (c.confinement.bind (·.modHolders)) c.inputs.length ε.env W₀ ε.heap)
    (hce : g.confined.HoldsAlways ε.heap W₀ ε.env)
    {P_pre : Nat → Assertion}
    (hanti : ∀ l ρ s, P_pre l ρ ε.heap.length s →
      passPreT (reassign G η) r.w (List.range c.inputs.length) ε r.ctx l ρ ε.heap.length s)
    (howned : ∀ l (hl : r.w.visited l) ρ (s : IndexedHeap) h' v k,
      P_pre l ρ ε.heap.length s →
      RefsOk s.W (instantiate 0 ρ (r.node l hl).node.expression) →
      RootsOk s.W ρ →
      isVal v = true →
      Steps k s.h (instantiate 0 ρ (r.node l hl).node.expression) h' v →
      k < s.n →
      ∀ x ∈ specConfOwned c.confinement l, ∀ loc u,
        (fieldsOf (ρ x)).lookup GraphCode.ArgumentRegionFresh.cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hownedArr : ∀ l (hl : r.w.visited l) ρ (s : IndexedHeap) h' v k,
      P_pre l ρ ε.heap.length s →
      RefsOk s.W (instantiate 0 ρ (r.node l hl).node.expression) →
      RootsOk s.W ρ →
      isVal v = true →
      Steps k s.h (instantiate 0 ρ (r.node l hl).node.expression) h' v →
      k < s.n →
      ∀ x ∈ specConfOwnedArr c.confinement l, ∀ loc u,
        HeapKnowledge.elementsOf (ρ x) = some loc → s.h[loc]? = some u → h'[loc]? = some u) :
    EffectSpecCheck.checkStartEntry g.table c.start g.confined = true ∧
    NodesKeep c.P
      (fun l ρ m s => P_pre l ρ m s ∧ WBelow W₀ s)
      (fun l ρ h => EffectSpecCheck.SpecAtFull (reassign G η) c.freshCodes g.spec g.onThrow true W₀ g.table ε.env ε.heap l ρ h)
      (fun h' v => g.spec.Holds (CallEffects.WorldPreds.ofWorld W₀) ε.env ε.heap h' ∧
        (g.freshRegion = true → Footprints.FreshRegionAt ε.heap.length h' v) ∧
        (g.freshObj = true → Footprints.FreshObjectAt ε.heap.length v))
      (fun h' => g.onThrow = true → g.spec.Holds (CallEffects.WorldPreds.ofWorld W₀) ε.env ε.heap h')
      ε.heap.length := by
  obtain ⟨hacc, hscope, hcodes, hsums, _⟩ := hp
  obtain ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ := hchk
  have hwes := effectSpec_of_accepts hacc hes hw
  simp only [hpoly, Option.isSome_none, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hwes
  have hwf : g.spec.wf = true := by
    simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at hwes; exact hwes.1.1
  have hstart : EffectSpecCheck.checkStartEntry g.table c.start g.confined = true := by
    simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at hwes; exact hwes.1.2
  refine ⟨hstart, ?_⟩
  obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
  let I' := after.images I
  have hcodes' : CodesSound (reassign G η) c.codes := codesSound_reassign hcodes η
  have hfc' : EffectSpecCheck.FreshCodesSoundAt (reassign G η) c.freshCodes :=
    EffectSpecCheck.freshCodesSound_at hfc η
  have hsums' : SummariesSound (reassign G η) (I'.reassign η) after.summaries.toList :=
    Parametricity.summariesSound_reassign G η I' (ProgramCertificates.summariesSound_knownExt (after.images_knownExt I) hsums)
  intro l ρ s ⟨hP_pre, hwb⟩ hsatFull
  obtain ⟨hpass, hctx_ok⟩ := hanti l ρ s hP_pre
  have hroles : EffectSpecCheck.RolesPreserved W₀ s.W := rolesPreserved_of_wBelow hwb
  have hl : r.w.visited l := hpass.1
  let na0 := r.node l hl
  have hpf : c.poly.isSome = false := by simp [hpoly]
  let na : NodeChecked (reassign G η) (I.reassign η) c.codes pc' c.P r.w (List.range c.inputs.length) r.ctx l :=
    (nodeChecked_reassign hpc na0).castAllowPoly hpf
  have hl' : (ofPass σ.walk (passHeads c)).visited l := hweq ▸ hl
  obtain ⟨lw, hlw, hvis⟩ := hl'
  have hstep_rec := hst_eq l hl
  simp only [hlw, Option.bind_some] at hstep_rec
  obtain ⟨-, -, cl, hcl, hchk_l⟩ := checkNode_of_walkEffectSpec hwes hlw hvis na0.hP hstep_rec
  obtain ⟨_, _, _, _, _, _, _, _, _, hclaimed, _, _, _, _, _, _, _, _, hrc, _⟩ := (hd l hl).2
  have hlt_cl : l < c.claims.length := by
    cases h : decide (l < c.claims.length) with
    | true => exact of_decide_eq_true h
    | false =>
      have : c.claims[l]? = none := List.getElem?_eq_none (by simpa using h)
      rw [this] at hcl; cases hcl
  have hcl_eq : cl = na0.c := by
    have h1 : c.claims[l] = cl := by
      have := List.getElem?_eq_getElem hlt_cl
      rw [hcl] at this
      exact Option.some.inj this.symm
    change cl = (r.node l hl).c
    rw [hrc, hclaimed]
    simpa [hlt_cl] using h1.symm
  subst hcl_eq
  have hchk_re : EffectSpecCheck.checkNode (reassign G η) (I'.reassign η) c.codes after.summaries.toList
      g.spec g.onThrow g.freshRegion g.table l na.node na.c na.st.stepK na.st.stepDeriv
      (fun _ => false) none (c.confinement.bind (·.modHolders)) c.inputs.length
      g.confined (specConfOwned c.confinement l) c.freshCodes true c.inputs (specConfOwnedArr c.confinement l) g.freshObj = true := by
    have hre := EffectSpecCheck.checkNode_reassign G η I' c.codes after.summaries.toList
      g.spec g.onThrow g.freshRegion g.table l na0.node na0.c na0.st.stepK na0.st.stepDeriv
      (fun _ => false) none (c.confinement.bind (·.modHolders)) c.inputs.length
      g.confined (specConfOwned c.confinement l) c.freshCodes true c.inputs (specConfOwnedArr c.confinement l) g.freshObj
    exact hre.trans hchk_l
  have hS : StateHolds (reassign G η) na.entry (r.w.implies l) (List.range c.inputs.length) ε ρ ε.heap.length s :=
    na.hentry ▸ hpass.2
  have he : EnvOk (reassign G η) na.c.context ρ s.n s.W := na.hctx ▸ hctx_ok
  refine ⟨na.node, na.hP, fun href hρ => ?_⟩
  obtain ⟨-, hkS, -, _, _, hparts⟩ := stepChecked_parts na.hstep hS na.wf na.below na.width he hcodes' na.sums
  have hsafe := SafePostW.erase (SafePostExc.post (hparts.1 href hρ))
  intro j h' t' hsteps hjn
  refine ⟨fun hval => ?_, fun e hraise => ?_⟩
  · have hown_l : ∀ x ∈ specConfOwned c.confinement l, ∀ loc u,
        (fieldsOf (ρ x)).lookup GraphCode.ArgumentRegionFresh.cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u :=
      howned l hl ρ s h' t' j hP_pre href hρ hval hsteps hjn
    have hownArr_l : ∀ x ∈ specConfOwnedArr c.confinement l, ∀ loc u,
        HeapKnowledge.elementsOf (ρ x) = some loc → s.h[loc]? = some u → h'[loc]? = some u :=
      hownedArr l hl ρ s h' t' j hP_pre href hρ hval hsteps hjn
    obtain ⟨_, hret', hexits'⟩ := EffectSpecCheck.checkNode_sound_normal_full
      (G := reassign G η) (images := I'.reassign η) (codes := c.codes) (sums := after.summaries.toList)
      hchk_re hwf hcodes' hfc' hsums' hok₀ hρ₀ hroles hpub hce (fun _ => hwb) (fun _ => he₀) hown_l hownArr_l
      he hρ hkS hsatFull hsafe href hval hsteps hjn
    cases hk : na.node.continuation with
    | ret => exact hret' hk
    | bind tgt =>
      exact hexits' tgt true (by simp [LocalConfinement.normalExits, hk])
    | effect tgt =>
      exact hexits' tgt false (by simp [LocalConfinement.normalExits, hk])
    | branch y n =>
      exact ⟨fun _ => hexits' y false (by simp [LocalConfinement.normalExits, hk]),
             fun _ => hexits' n false (by simp [LocalConfinement.normalExits, hk])⟩
    | branchBind y n =>
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · subst hv; exact hexits' y true (by simp [LocalConfinement.normalExits, hk])
      · subst hv; exact hexits' n true (by simp [LocalConfinement.normalExits, hk])
    | tagBind tag y n =>
      by_cases ht : tagHoldsIn h' tag t' = true
      · simp only [ContKeeps, ht, ↓reduceIte]
        exact hexits' y true (by simp [LocalConfinement.normalExits, hk])
      · simp only [ContKeeps, ht]
        exact hexits' n true (by simp [LocalConfinement.normalExits, hk])
  · obtain ⟨hexc', hhand'⟩ := EffectSpecCheck.checkNode_sound_handler_full hchk_re hwf hcodes' hsums'
      hok₀ hρ₀ hroles hpub he hρ hkS hsatFull hsafe href hraise hsteps hjn
    cases hh : na.node.handler with
    | none => exact fun hot => hexc' (.inl hot)
    | some tgt => exact hhand' tgt hh

/-- **Discharge `Target.GraphGuarantee.specd`** from any `NodesChecked` walk
whose assertion entails `passPreT` and `howned`, for both unframed and confined runs. -/
theorem specd_of_walk {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {admits : MixedAssignment ι → Prop}
    (publicEntry : Option (List Nat) := none)
    (hpub_eq : publicEntry = c.confinement.bind (·.modHolders))
    (hp : RunPremises G I c after admits)
    (hfc : EffectSpecCheck.FreshCodesSound G c.freshCodes)
    {r : RunWalkA G I c} (hchk : WalkChecked c r) (hpoly : c.poly = none)
    {pre : MixedAssignment ι → (k₀ : Nat) → WorldT k₀ → HeapKnowledge.EntryState → Nat → Nat → Assertion}
    (hwalk : ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      HeapOk k₀ W₀ ε.heap →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesChecked c.P (pre η k₀ W₀ ε ε.heap.length) (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env)) (fun _ => True) (fun _ => True) ε.heap.length)
    (hac : ∀ η {k₀ : Nat} (W₀ : WorldT k₀) ε, AdminClosed (pre η k₀ W₀ ε ε.heap.length) ε.heap.length)
    (hanti : ∀ η {k₀ : Nat} (W₀ : WorldT k₀) ε l ρ s, pre η k₀ W₀ ε ε.heap.length l ρ ε.heap.length s →
      passPreT (reassign G η) r.w (List.range c.inputs.length) ε r.ctx l ρ ε.heap.length s)
    (howned : ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      ∀ l (hl : r.w.visited l) ρ (s : IndexedHeap) h' v k,
      pre η k₀ W₀ ε ε.heap.length l ρ ε.heap.length s →
      RefsOk s.W (instantiate 0 ρ (r.node l hl).node.expression) →
      RootsOk s.W ρ →
      isVal v = true →
      Steps k s.h (instantiate 0 ρ (r.node l hl).node.expression) h' v →
      k < s.n →
      ∀ x ∈ specConfOwned c.confinement l, ∀ loc u,
        (fieldsOf (ρ x)).lookup GraphCode.ArgumentRegionFresh.cellKey = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hownedArr : ∀ η, admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState),
      HeapOk k₀ W₀ ε.heap →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      ∀ l (hl : r.w.visited l) ρ (s : IndexedHeap) h' v k,
      pre η k₀ W₀ ε ε.heap.length l ρ ε.heap.length s →
      RefsOk s.W (instantiate 0 ρ (r.node l hl).node.expression) →
      RootsOk s.W ρ →
      isVal v = true →
      Steps k s.h (instantiate 0 ρ (r.node l hl).node.expression) h' v →
      k < s.n →
      ∀ x ∈ specConfOwnedArr c.confinement l, ∀ loc u,
        HeapKnowledge.elementsOf (ρ x) = some loc → s.h[loc]? = some u → h'[loc]? = some u)
    (hstart : ∀ η, admits η → ∀ ρ (s : IndexedHeap),
      EnvOk (reassign G η) c.inputs ρ s.n s.W → HeapSeparation.Holds c.entrySeparation ρ →
      HeapKnowledge.IndexHolds ⟨ρ, s.h⟩ c.entryIndices ρ s.h →
      ModuleOwnership.PublicEntryHolds publicEntry c.inputs.length ρ s.W s.h →
      pre η s.n s.W ⟨ρ, s.h⟩ s.h.length c.start ρ s.h.length s) :
    ∀ sp onThrow freshRegion freshObj ce, Target.specOf c.effectSpec = some (sp, onThrow, freshRegion, freshObj, ce) →
      ∀ E K, GraphCode.program E K = c.P → ∀ η, admits η → ∀ n W h L d comp,
      EntryHolds (reassign G η) c.inputs c.entrySeparation c.entryIndices (envOf L d) n W h →
      ModuleOwnership.PublicEntryHolds publicEntry c.inputs.length (envOf L d) W h →
      ce.HoldsAlways h W (envOf L d) →
      RefsOk W (.goto E K c.start L d comp) →
      SafePostExc (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (fun h' v => sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h' ∧
          (freshRegion = true → Footprints.FreshRegionAt h.length h' v) ∧
          (freshObj = true → Footprints.FreshObjectAt h.length v))
        (fun h' => onThrow = true → sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h')
        n W h (.goto E K c.start L d comp) := by
  intro sp onThrow freshRegion freshObj ce hsp E K hP η hη n W h L d comp he hpub hce hgo
  cases hes : c.effectSpec with
  | none => rw [hes] at hsp; cases hsp
  | some g =>
    rw [hes] at hsp
    simp only [Target.specOf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsp
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsp
    obtain ⟨hv, hs, hi, ha, ho⟩ := he
    have htb : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression := by
      intro node hm
      have hne : node.expression ∈ E := by
        obtain ⟨⟨e, k, x⟩, hz, rfl⟩ := List.mem_map.mp (hP.symm ▸ hm)
        exact (List.of_mem_zip hz).1
      exact Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression hne)
    obtain ⟨hstart_tbl, hkeep⟩ := effectSpecKept_of_walk (ε := ⟨envOf L d, h⟩) hp hfc hchk hpoly hes hη ho
      (GraphCode.goto_refs hgo).2 hv (hpub_eq ▸ hpub) hce (hanti η W ⟨envOf L d, h⟩)
      (howned η hη W ⟨envOf L d, h⟩ htb) (hownedArr η hη W ⟨envOf L d, h⟩ ho htb)
    have hnc := nodesChecked_wBelow (W₀ := W) (hwalk η hη W ⟨envOf L d, h⟩ ho htb)
    exact keeps_postExc (hP ▸ hnc) (adminClosed_wBelow (hac η W ⟨envOf L d, h⟩))
      (hP ▸ hkeep) (fun _ _ _ h' => h')
      n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
      (fun hq ha' ho' => ⟨hstart η hη (envOf L d) ⟨n, W, h, hq, ha', ho'⟩ hv hs hi hpub,
        ⟨Nat.le_refl n, by rw [trunc_id]; exact WExt_refl W⟩⟩)
      (.inr ⟨EffectSpecCheck.specAt_start hstart_tbl hce, EffectSpecCheck.freshClosuresAt_start hstart_tbl⟩)

end SpecSound

end Verification.TolerantFrames
