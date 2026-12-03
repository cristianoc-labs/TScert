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

/-- If `SinglePass.framedAt conf.framed l = some Ss`, then every spec `S ∈ Ss`
comes from `conf.framedNodes`, `conf.outsideNodes`, or `conf.modOutsideNodes`
(with non-empty `publicSlots`). -/
private theorem framedAt_confined {conf : LocalConfinement.Table} {l : Nat} {Ss : List Confinement.FrameSpec}
    (h : SinglePass.framedAt conf.framed l = some Ss) :
    ∀ S ∈ Ss,
      (l ∈ conf.framedNodes ∧ S = .footprint (Confinement.confinedFootprint (conf.at l).owned (conf.at l).ownedArr)) ∨
      (∃ w, (l, w) ∈ conf.outsideNodes ∧ S = .outside w (conf.at l).holders) ∨
      (∃ sp, (l, sp) ∈ conf.modOutsideNodes ∧ (conf.at l).publicSlots ≠ [] ∧
        S = .modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields) := by
  simp only [SinglePass.framedAt, Option.map_eq_some_iff] at h
  obtain ⟨⟨l', Ss'⟩, hfind, hSs⟩ := h
  simp only at hSs
  subst hSs
  have hmem := List.mem_of_find?_eq_some hfind
  have heq : l' = l := by
    have := List.find?_some hfind
    simpa only [beq_iff_eq] using this
  subst heq
  simp only [LocalConfinement.Table.framed, List.mem_filterMap] at hmem
  obtain ⟨l₀, _, hpair⟩ := hmem
  split at hpair
  · cases hpair
  · simp only [Option.some.injEq, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    intro S hS
    simp only [LocalConfinement.Table.specsAt, List.mem_append, List.mem_filterMap, List.mem_filter] at hS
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
      split at hopt
      · cases hopt
      · rename_i hne_emp
        simp only [Option.some.injEq] at hopt
        have hne : (conf.at l₁).publicSlots ≠ [] := fun he => hne_emp (by simp [he])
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
      LocalConfinement.checkNode G I codes sums claims conf l node cl st.stepK st.stepDeriv = true := by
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
    (conf : LocalConfinement.Table) (widthFn : Nat → Nat) : Nat → Assertion :=
  fun l ρ m s =>
    marked (passPreA G w startNames ε ctx stated) l ρ m s ∧
    ε.heap.length ≤ s.h.length ∧
    (∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc) ∧
    LocalConfinement.ConfinedAt conf widthFn l ρ ε.heap.length s.h ∧
    LocalConfinement.OldPublicAt conf l ρ W₀ ε.heap s.h

/-- Node assertion adding regional field stability (`StableNow`) on top of
`confinedPreA`. -/
def confinedPreU {k₀ : Nat} (G : NormalGraph ι) (w : Walk ι) (startNames : List Nat)
    (W₀ : WorldT k₀) (ε : HeapKnowledge.EntryState)
    (ctx : Nat → List (Ty ι)) (stated : Nat → Option HeapKnowledge.Knowledge)
    (conf : LocalConfinement.Table) (widthFn : Nat → Nat) (fields : List (Nat × String)) (h₀ : Heap) :
    Nat → Assertion :=
  fun l ρ m s =>
    confinedPreA G w startNames W₀ ε ctx stated conf widthFn l ρ m s ∧
    GraphCode.ArgumentPathTracking.StableNow fields ε.env h₀ s.W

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
    {widthFn : Nat → Nat} {fields : List (Nat × String)} {h₀ : Heap} {m : Nat} :
    AdminClosed (confinedPreU G w startNames W₀ ε ctx stated conf widthFn fields h₀) m := by
  intro l ρ s s' ha hh ⟨⟨hmk, hlen, hroles, hcf, hold⟩, hst⟩
  have hpu := passPreU_adminClosed (G := G) (w := w) (startNames := startNames) (ε := ε)
    (ctx := ctx) (stated := stated) (fields := fields) (h₀ := h₀) (m := m) l ρ s s' ha hh ⟨hmk, hst⟩
  exact ⟨⟨hpu.1, hh ▸ hlen, roles_transfer ha hlen hroles, hh ▸ hcf, hh ▸ hold⟩, hpu.2⟩

/-- **Every checked node delivers `confinedPreA`**, using `LocalConfinement.checkNode_sound_normal`,
`LocalConfinement.checkNode_sound_oldPublic`, and `LocalConfinement.checkNode_sound_handler`
to discharge both `framedK` at framed nodes and `ConfinedAt` / `OldPublicAt` at every normal
and exceptional exit. -/
theorem nodesChecked_confined {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {given : Nat → Bool} {ctx : Nat → List (Ty ι)}
    {edgesIn : Nat → List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)}
    {fresh : Nat → Nat} {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {Tres : Fam} {m : Nat}
    (hT : TraversedA G w startNames given ctx edgesIn fresh stated)
    (hheads : HeadsEntered G w startNames ε given m)
    (hnear : LinearNearFuelEq)
    (hcodes : CodesSound G codes)
    (hsums : SummariesSound G images sums)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l,
      ∃ ys,
        NodeYieldedR G w startNames ε ctx stated given edgesIn Tres m l r.node r.c r.entry r.st ys
          (framedK (ε := ε) (framedFOf conf.framed) (framedSOf conf.framed) l r.st.stepK) ∧
        claims[l]? = some r.c ∧
        LocalConfinement.checkNode G images codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv = true) :
    NodesChecked P (confinedPreA G w startNames W₀ ε ctx stated conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0))
      (excOf G) Tres (fun _ => True) (fun _ => True) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  intro l ρ s ⟨⟨hp, hm⟩, hm₀, hroles, hcf, hold⟩
  obtain ⟨na, ys, hY, hcl, hchk⟩ := hacc l hp.1.1.1
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρ m s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρ s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  refine ⟨na.node, na.hP, fun hr hρ => ?_⟩
  obtain ⟨-, hkS, -, cn, ce, hparts⟩ := stepChecked_parts na.hstep hS na.wf na.below na.width he hcodes na.sums
  have hjY := hY.judged ρ s _ _ hS he hkS (hparts.1 hr hρ)
  obtain ⟨hj, ho⟩ := nodeObligationsR_of_partsY
    (pre := confinedPreA G w startNames W₀ ε ctx stated conf widthFn)
    (Ξres := excOf G) (Tres := Tres) (Qres := fun _ => True) (Rres := fun _ => True) (x := na.node.handler)
    (Rn := fun _ => True) (Re := fun _ => True)
    hparts he hjY
    (fun _ _ _ hv => nodeShape_of na.hshape hv)
    (fun s' v hadm hv hF hy he' hout hrun _ => by
      obtain ⟨k, hkn, hsteps⟩ := hrun
      have hρ' : ∀ i, RefsOk s'.W (ρ i) := RootsOk.admissible hadm hρ
      have htb : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
        htbP na.node (List.mem_of_getElem? na.hP)
      obtain ⟨hfr, hout_cf, hexits_cf⟩ := LocalConfinement.checkNode_sound_normal hchk hcodes hsums hwl he he'
        hρ hρ' hkS hm₀ htb hcf hv hr hsteps hkn
      obtain ⟨hmod_cf, hexits_old⟩ := LocalConfinement.checkNode_sound_oldPublic hchk hcodes hsums he he'
        hρ hρ' hkS hm₀ hroles hcf hold hv hr hsteps hkn
      have hK : framedK (ε := ε) (framedFOf conf.framed) (framedSOf conf.framed) l na.st.stepK (push v ρ) s'.h := by
        intro hFl
        unfold framedFOf at hFl
        cases hfa : SinglePass.framedAt conf.framed l with
        | none => rw [hfa] at hFl; cases hFl
        | some Ss =>
          have hsupp : ∀ S ∈ framedSOf conf.framed l, S.SupportedIn na.st.stepK ρ s.h s'.h := by
            intro S hSmem
            simp only [framedSOf, hfa, Option.getD_some] at hSmem
            rcases framedAt_confined hfa S hSmem with ⟨hmem_fr, rfl⟩ | ⟨w, hmem_out, rfl⟩ | ⟨sp, hmem_mod, hne, rfl⟩
            · exact hfr hmem_fr
            · exact hout_cf w hmem_out na.st.stepK
            · exact hmod_cf sp hmem_mod hne
          exact framedKept_holds hkS hsupp
      have hshape := nodeShape_of na.hshape (he'.2 0 _ rfl)
      have hm' : m ≤ s'.h.length := Nat.le_trans hm hadm.length_le
      have hm₀' : ε.heap.length ≤ s'.h.length := Nat.le_trans hm₀ hadm.length_le
      have hroles' := roles_transfer hadm hm₀ hroles
      by_cases hk : na.node.continuation = .ret
      · rw [hk]
        exact ⟨hY.ret hk ρ s' v hv hF hK he' hy, trivial⟩
      · refine normalTarget_of_exits
          (Fn := fun ρ' m' s'' => ρ' = push v ρ ∧ s'' = s' ∧
            (StateHolds G ⟨na.st.result :: na.entry.names, na.st.store, na.entry.fresh⟩ (w.implies l)
                startNames ε ρ' m' s'' ∧
              PromiseCalls.YieldsOk G ys ρ s''.n s''.W (ρ' 0) ∧
              HeapKnowledge.Holds na.st.stepOut ε ρ' s''.h ∧
              ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) s''.h (ρ' 0)) ∧
            framedK (ε := ε) (framedFOf conf.framed) (framedSOf conf.framed) l na.st.stepK ρ' s''.h)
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
            exact ⟨⟨hpa, hm'⟩, hm₀', hroles', hcf', hold'⟩)
          (fun h => absurd h hk)
          (fun _ => trivial) s' v hv ⟨rfl, rfl, ⟨hF, hy, hout, ⟨k, hkn, hsteps⟩⟩, hK⟩ he' hshape)
    (fun s' e hadm hFe he' hsc hx _ => by
      cases hh : na.node.handler with
      | none => exact ⟨hx, trivial⟩
      | some t =>
        have hed := hY.handler t hh ρ s' e hFe he' hsc hx
        have hpa := passPreA_of_edgeAJ hT hheads hnear hed
        have hcf' := LocalConfinement.checkNode_sound_handler hchk hh (m₀ := ε.heap.length) (h := s'.h)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        have hold' := LocalConfinement.checkNode_sound_oldPublic_handler hchk hh (W₀ := W₀) (h₀ := ε.heap) (h := s'.h)
          (ρ := PointClaims.mapEnv t.mapping (push e ρ))
        exact ⟨⟨hpa, Nat.le_trans hm hadm.length_le⟩, Nat.le_trans hm₀ hadm.length_le,
          roles_transfer hadm hm₀ hroles, hcf', hold'⟩)
  exact ⟨_, _, cn, ce, _, _, hj, ho.toPlain (fun _ => trivial) (fun _ => trivial)⟩

/-- `NodesKeep` for `ensures` over `confinedPreA`, keeping framed facts at return nodes. -/
private theorem returnsEnsured_confined [Instantiates ι] {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {conf : LocalConfinement.Table} {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState} {m : Nat}
    {goal : ControlFlow.Goal ι} {ens : List HeapKnowledge.IndexFact}
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l,
      claims[l]? = some r.c ∧
      LocalConfinement.checkNode G images codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv = true ∧
      ReturnChecked r goal ens (SinglePass.framedAt conf.framed l)) :
    NodesKeep P (confinedPreA G w startNames W₀ ε ctx stated conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0))
      (fun _ _ _ => True) (fun h' v => GraphCode.EnsuresAt ens ε h' (push v ε.env)) (fun _ => True) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  intro l ρ s ⟨⟨hp, _⟩, hm₀, hroles, hcf, hold⟩ _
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
  obtain ⟨hmod_cf, _⟩ := LocalConfinement.checkNode_sound_oldPublic hchk hcodes hsums he he_push
    hρ hρ' hkS hm₀ hroles hcf hold hv hr hsteps hk
  have hK : framedK (ε := ε) (framedFOf conf.framed) (framedSOf conf.framed) l na.st.stepK (push t' ρ) s'.h := by
    intro hFl
    unfold framedFOf at hFl
    cases hfa : SinglePass.framedAt conf.framed l with
    | none => rw [hfa] at hFl; cases hFl
    | some Ss =>
      have hsupp : ∀ S ∈ framedSOf conf.framed l, S.SupportedIn na.st.stepK ρ s.h s'.h := by
        intro S hSmem
        simp only [framedSOf, hfa, Option.getD_some] at hSmem
        rcases framedAt_confined hfa S hSmem with ⟨hmem_fr, rfl⟩ | ⟨w, hmem_out, rfl⟩ | ⟨sp, hmem_mod, hne, rfl⟩
        · exact hfr hmem_fr
        · exact hout_cf w hmem_out na.st.stepK
        · exact hmod_cf sp hmem_mod hne
      exact framedKept_holds hkS hsupp
  have hF_kept : StateHolds G ⟨na.st.result :: na.entry.names,
      (SinglePass.keptStep (SinglePass.framedAt conf.framed l) na.entry na.st).store, na.entry.fresh⟩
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
    (hcodes : CodesSound G c.codes) (hsums : SummariesSound G I after.summaries.toList)
    (hfields : ∀ Φ regions exc, Target.regionOf c.regional = some (Φ, regions, exc) →
      GraphCode.ArgumentPathTracking.checkEntryFields G c.inputs regions = true) :
    Target.GraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices c.assertions
      c.bound c.ensures (Target.regionOf c.regional) (Target.specOf c.effectSpec) conf.modHolders := by
  have hp : RunPremises G I c after admits := ⟨hacc, hscope, hcodes, hsums, hfields⟩
  obtain ⟨r, hchk⟩ := hrun G I c after hacc hsums
  obtain ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ := hchk
  obtain ⟨hfr_eq, hwc⟩ := confinement_of_accepts hacc hconf hw
  simp only [hpoly, SinglePass.combinedFramed] at hfr_eq hwc
  have hpf : c.poly.isSome = false := by simp [hpoly]
  have hstart_ok := start_ok_of_walkConfinement hwc
  let widthFn : Nat → Nat := fun lbl => ((c.claims[lbl]?).map (·.context.length)).getD 0
  have hnode_conf : ∀ l (hl : r.w.visited l),
      c.claims[l]? = some (r.node l hl).c ∧
      LocalConfinement.checkNode G I c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv = true := by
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
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesChecked c.P (confinedPreA (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn)
        (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (fun _ => True) (fun _ => True) m := by
    intro η hη k₀ W₀ ε m htbP
    obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
    refine nodesChecked_confined (pc := pc') (W₀ := W₀) (r.traversed.reassign η) (headsEntered_of_recorded r.heads) hnear
      (codesSound_reassign hcodes η) (Parametricity.summariesSound_reassign G η I hsums) htbP fun l hl => ?_
    obtain ⟨ys, hY⟩ := hyield G I c after admits hp r
      ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη ε m l hl
    obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
    refine ⟨(nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf, ys, ?_, hcl, ?_⟩
    · rw [hfr_eq] at hY; exact hY
    · exact (LocalConfinement.checkNode_reassign G η I c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv).trans hchk_l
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
        (regionFields (Target.regionOf c.regional)) s.h c.start ρ m s := by
    intro η hη ρ m s hv hs hi hpub hm
    refine ⟨⟨⟨r.start.entered η ρ m s hv hs hi, hm⟩, Nat.le_refl _, fun _ _ => rfl,
      confinedAt_of_start hstart_ok, oldPublicAt_of_start hstart_ok s.ok hpub⟩, ?_⟩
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
          exact graph_safe_at (nodesChecked_confined_U (hwalk_of η hη W ⟨ρ, h⟩ 0 htbP)
              (regionFields (Target.regionOf c.regional)) h)
            confinedPreU_adminClosed (hstartU η hη (s := s) hv hs hi hpub (by simp)) hPn hρ
      bounded := fun Φ Ψ fr hb E K hP η hη n W h L d _ he hpub hgo _ _ => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
          fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr (hP.symm ▸ hm)))
        have hkeep := footprintKept_of_walk hp (fun l hl => (hd l hl).1) hpoly hη hb ⟨envOf L d, h⟩ h
        exact keeps_postExc (hP ▸ nodesChecked_confined_U (hwalk_of η hη W ⟨envOf L d, h⟩ h.length htbP)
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
          (W₀ := W) (ε := ⟨envOf L d, h⟩) (m := 0) (stated := r.stated) (conf := conf)
          (codesSound_reassign hcodes η) (Parametricity.summariesSound_reassign G η I hsums) htbP (fun l hl => by
            obtain ⟨hcl, hchk_l⟩ := hnode_conf l hl
            have hrc_k := ((hd l hl).1.ret hne).reassign hpc
            rw [hfr_eq] at hrc_k
            refine ⟨(nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpf, hcl, ?_, fun hret => hrc_k hret⟩
            exact (LocalConfinement.checkNode_reassign G η I c.codes after.summaries.toList c.claims conf l
              (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv).trans hchk_l)
        exact (keeps_postExc (hP ▸ nodesChecked_confined_U (hwalk_of η hη W ⟨envOf L d, h⟩ 0 htbP)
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
        exact keeps_postExc (hP ▸ nodesChecked_confined_U (hwalk_of η hη W ⟨envOf L d, h⟩ h.length htbP)
            (regionFields (Target.regionOf c.regional)) h)
          confinedPreU_adminClosed (nodesKeep_anti (fun _ _ _ hu => ⟨hu.1.1.1.1, hf ▸ hu.2⟩) (hP ▸ (hX ⟨envOf L d, h⟩ h hcat).2))
          (fun _ _ _ h => h) n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
          (fun hq ha' ho' => hstartU η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub (by simp))
          (hX ⟨envOf L d, h⟩ h hcat).1
      specd := specd_of_walk (publicEntry := conf.modHolders) hp ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ hpoly
        (pre := fun η _ W₀ ε _ => confinedPreU (reassign G η) r.w (List.range c.inputs.length) W₀ ε r.ctx r.stated conf widthFn
          (regionFields (Target.regionOf c.regional)) ε.heap)
        (fun η hη _ W₀ ε htb => nodesChecked_confined_U (hwalk_of η hη W₀ ε ε.heap.length htb)
          (regionFields (Target.regionOf c.regional)) ε.heap)
        (fun _ _ _ _ => confinedPreU_adminClosed)
        (fun _ _ _ _ _ _ _ hu => hu.1.1.1.1)
        (fun η hη ρ s hv hs hi hpub => hstartU η hη hv hs hi hpub (Nat.le_refl _))
      asserted := fun η hη n W h ρ he hpub hPn hρ l k hl j h' ρ' hj hrun => by
        obtain ⟨hv, hs, hi, ha, ho⟩ := he
        cases n with
        | zero => omega
        | succ n =>
          let s : IndexedHeap := ⟨n + 1, W, h, Nat.zero_lt_succ _, ha, ho⟩
          have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
            fun node hm => Confinement.refsOk_tmRefsBelow ho (hPn node hm)
          obtain ⟨s', he', hp'⟩ := reached_pre (nodesChecked_confined_U (hwalk_of η hη W ⟨ρ, h⟩ 0 htbP)
              (regionFields (Target.regionOf c.regional)) h)
            confinedPreU_adminClosed (hstartU η hη (s := s) hv hs hi hpub (by simp)) hPn hρ (transitions_of_reachesIn hrun) hj
          exact he' ▸ hp'.1.1.1.2 k (hlabelled l k hl hp'.1.1.1.1.1.1) }

/-- **THE GRAPH THEOREM of the single pass**: dispatches `Target.RunCall.Accepts`
between the checked local-confinement walk (`run_sound_checked_confined`) and
the unframed walk (`run_sound_checked_unframed`). -/
theorem run_sound_pass (hrec : RecordsSound ι) (hchk : RecordsChecked ι) (hyield : NodesYield ι)
    (hnear : LinearNearFuelEq) (hreg : RegionsHeld ι) : Target.RunSound ι := by
  intro G I c after admits ⟨hacc, hmode, hpoly⟩ hscope hcodes hsums hfields
  cases hconf : c.confinement with
  | some conf =>
    simp only [Target.publicEntryOf]
    exact run_sound_checked_confined (run_traversedC hrec hchk) hyield hnear hreg hacc hconf hpoly hscope hcodes hsums hfields
  | none =>
    have hnf : c.framed = [] := by
      rcases hmode with hcf | hnf
      · rw [hconf] at hcf; cases hcf
      · exact hnf
    simp only [Target.publicEntryOf]
    exact run_sound_checked_unframed (run_traversedC hrec hchk) hyield hnear hreg hacc hnf hpoly hscope hcodes hsums hfields

end ConfinedSound

end Verification.TolerantFrames
