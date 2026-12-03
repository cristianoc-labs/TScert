module

public import Verification.Programs.TolerantFramesConfined

@[expose] public section

/-! # Tolerant frames: unconditional soundness of effect-polymorphic runs

When `SinglePass.run` accepts with `poly = some g` and `confinement = some conf`,
`SinglePass.run` has checked:
1. `framed == SinglePass.combinedFramed conf (some g)` and
   `SinglePass.checkWalkConfinement` with `extraSpec := g.extraCallSpecAt`,
2. `SinglePass.checkWalkEffectSpec` when `effectSpec = some es`, and
3. `SinglePass.checkWalkPoly` (`checkGoalStart` and `checkGoalNode` at every
   visited node).

This module composes those checks with the single pass's walk infrastructure to
prove `Target.RunSoundPoly ι` with zero axioms and zero client trust:
- when `g.selfPoly = none`, an ordinary `Target.GraphGuarantee` for callers of
  effect-polymorphic functions (including `ensures` and `effectSpec`),
- when `g.selfPoly = some sp`, `Target.PolyGraphGuarantee` for effect-polymorphic
  HOFs and `Join<E, P>` wrappers (Rule **Bound**, **Anch**, **Meet**, **Inst**). -/

namespace Verification.TolerantFrames
open Verification Verification.SinglePass Verification.ProgramTyping Verification.ControlFlow
open Verification.PositiveGraphs Verification.PositiveRules Verification.ProgramCertificates
open Verification.LabelStore Verification.PositiveCertificates Verification.CertificateProducer
open Verification.GraphCode Verification.Confinement Verification.LocalConfinement
open Verification.HeapObservations Verification.CallEffects Verification.PolyCalls
open Verification.Footprints (Change Region fieldsOf)

/-! ## Section 1: Helpers and framing decomposition -/

section Helpers
variable {ι : Type} [DecidableEq ι]

private theorem mem_normalExits_of_exit_poly {node : Node} {t : Target} {pushed : Bool}
    {observed : Option BranchRefinement.Observation} {promote : Option Bool}
    (h : SinglePass.Exit.normal t pushed observed promote ∈ SinglePass.Exit.ofNode node) :
    (t, pushed) ∈ LocalConfinement.normalExits node := by
  cases node with
  | mk expr cont hand =>
    cases hand <;> cases cont <;> simp [SinglePass.Exit.ofNode, LocalConfinement.normalExits] at h ⊢
    all_goals (try simp_all)
    all_goals (rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp)

private theorem mem_program_expr_poly {E : List Tm} {K : List (Continuation × Option Target)} {node : Node}
    (h : node ∈ GraphCode.program E K) : node.expression ∈ E := by
  obtain ⟨⟨e, k, x⟩, hz, rfl⟩ := List.mem_map.mp h
  exact (List.of_mem_zip hz).1

private theorem roles_transfer_poly {k₀ : Nat} {W₀ : WorldT k₀} {m₀ : Nat} {s s' : IndexedHeap}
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

private theorem isConfined_trunc {n m : Nat} (hle : m ≤ n) (W : WorldT n) :
    isConfined (trunc m hle W) = isConfined W := by
  funext loc
  simp [isConfined, roleAt_trunc]

private theorem isConfined_of_roles_eq {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {m₀ : Nat}
    (hroles : ∀ loc, loc < m₀ → roleAt W loc = roleAt W₀ loc) {loc : Nat} (hlt : loc < m₀) :
    isConfined W loc = isConfined W₀ loc := by
  simp [isConfined, hroles loc hlt]

private theorem wext_compose {k₀ n₁ n₂ : Nat} {W₀ : WorldT k₀} {W₁ : WorldT n₁} {W₂ : WorldT n₂}
    (h1 : n₁ ≤ k₀) (h2 : n₂ ≤ n₁)
    (he1 : WExt (trunc n₁ h1 W₀) W₁) (he2 : WExt (trunc n₂ h2 W₁) W₂) :
    WExt (trunc n₂ (Nat.le_trans h2 h1) W₀) W₂ := by
  have ht : trunc n₂ (Nat.le_trans h2 h1) W₀ = trunc n₂ h2 (trunc n₁ h1 W₀) := by
    rw [trunc_trunc]
  rw [ht]
  exact WExt_trans (WExt_trunc h2 he1) he2

private theorem roles_of_wext {n m : Nat} {W : WorldT n} {V : WorldT m} {h : Heap}
    (hle : m ≤ n) (hw : WExt (trunc m hle W) V) (hok : HeapOk n W h)
    {loc : Nat} (hlt : loc < h.length) :
    roleAt V loc = roleAt W loc := by
  have hlen : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have hltW : loc < (roles W).length := by rw [roles_length, hlen]; omega
  obtain ⟨r, hrl⟩ : ∃ r, roleAt W loc = some r := ⟨(roles W)[loc], List.getElem?_eq_getElem hltW⟩
  have htr : roleAt (trunc m hle W) loc = some r := by simp [roleAt_trunc, hrl]
  rw [WExt_roleAt hw htr, hrl]

private theorem steps_length_le_poly : ∀ {k h₁ h₂ t₁ t₂}, Steps k h₁ t₁ h₂ t₂ → h₁.length ≤ h₂.length
  | _, _, _, _, _, .refl => Nat.le_refl _
  | _, _, _, _, _, .next hs hrest => Nat.le_trans (Footprints.step_length_le hs) (steps_length_le_poly hrest)

/-- Every location directly referenced inside `tmVals v` of a value with `RefsOk W v`
is `< h.length` when `HeapOk n W h`. -/
private theorem refsOk_noPrivRef_ge {n : Nat} {W : WorldT n} {h : Heap} {v : Val}
    {P : Nat → Prop}
    (hok : HeapOk n W h) (hrf : RefsOk W v) (hge : ∀ l, P l → h.length ≤ l) :
    CallEffects.NoPrivRef P v := by
  have hlen : (roles W).length = h.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  have lt_of_role : ∀ {l r}, roleAt W l = some r → l < h.length := fun {l _} hr => by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hr).1
  intro x hx l hdl hpl
  have hmem_vals : x ∈ TolerantFrames.Reach.vals TolerantFrames.Reach.allC TolerantFrames.Reach.Realm.all true true v := by
    rw [← PolyCalls.tmVals_eq_vals]; exact hx
  have hrfx : TolerantFrames.Reach.RefsOkN W x :=
    TolerantFrames.Reach.vals_refsOkN (TolerantFrames.Reach.RefsOk.refsOkN hrf) hmem_vals
  have hlt : l < h.length := by
    rcases hdl with ⟨fs, c, i, k, rfl, hlk⟩ | ⟨fs, f, len, i, rfl⟩ | ⟨ls, rfl, hmem⟩ | ⟨f, cs, rfl, hmem⟩
    · have hsr := hrfx (.slot k l) (TolerantFrames.Reach.slot_mem_refs (c := c) (i := i) (lookup_mem_pair hlk)) (by simp)
      simp only [RefOk] at hsr
      cases hr : roleAt W l with | none => rw [hr] at hsr; exact hsr.elim | some r => exact lt_of_role hr
    · have hsr := hrfx (.view l f len (fs.lookup arraySpineKey).isNone) (by simp [refs]) (by simp)
      obtain ⟨_, _, hrl⟩ := hsr; exact lt_of_role hrl
    · have hsr := hrfx (.elem l) (by simp [refs, spineRefs, hmem]) (by simp)
      obtain ⟨_, hrl⟩ := hsr; exact lt_of_role hrl
    · have hsr := hrfx (.elem l) (by simp [refs, hmem]) (by simp)
      obtain ⟨_, hrl⟩ := hsr; exact lt_of_role hrl
  exact Nat.not_lt.mpr (hge l hpl) hlt

private theorem noPrivRef_union {P Q : Nat → Prop} {t : Tm}
    (hp : CallEffects.NoPrivRef P t) (hq : CallEffects.NoPrivRef Q t) :
    CallEffects.NoPrivRef (fun l => P l ∨ Q l) t :=
  fun x hx l hdl h => h.elim (hp x hx l hdl) (hq x hx l hdl)

private theorem noPrivRef_mono {P Q : Nat → Prop} {t : Tm}
    (hsub : ∀ l, P l → Q l) (hq : CallEffects.NoPrivRef Q t) :
    CallEffects.NoPrivRef P t :=
  fun x hx l hdl hp => hq x hx l hdl (hsub l hp)

/-- Decompose `SinglePass.framedAt (SinglePass.combinedFramed conf (some g)) l`
into local-confinement specs plus `g.framedAt (some conf) l` specs. -/
private theorem framedAt_combined {conf : LocalConfinement.Table} {g : PolyCalls.Goal}
    {l : Nat} {Ss : List Confinement.FrameSpec}
    (h : SinglePass.framedAt (SinglePass.combinedFramed conf (some g)) l = some Ss) :
    ∀ S ∈ Ss,
      (l ∈ conf.framedNodes ∧ S = .footprint (Confinement.confinedFootprint (conf.at l).owned (conf.at l).ownedArr)) ∨
      (∃ w, (l, w) ∈ conf.outsideNodes ∧ S = .outside w (conf.at l).holders) ∨
      (∃ sp, (l, sp) ∈ conf.modOutsideNodes ∧ (conf.at l).publicSlots ≠ [] ∧
        S = .modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields) ∨
      (∃ ci, g.callInsts.find? (·.node == l) = some ci ∧
        (S = .modSpec ci.resultSpec ci.pubSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields ∨
         (PolyCalls.specOnlyPrivOwned (conf.at l).owned (conf.at l).ownedArr ci.resultSpec = true ∧
          S = .outside ci.width (conf.at l).holders))) ∨
      (∃ sp cb, g.callInsts.find? (·.node == l) = none ∧ g.selfPoly = some sp ∧
        sp.cbNodes.find? (·.node == l) = some cb ∧
        S = .modSpec cb.boundAtNode cb.pubSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields) := by
  simp only [SinglePass.framedAt, Option.map_eq_some_iff] at h
  obtain ⟨⟨l', Ss'⟩, hfind, hSs⟩ := h
  simp only at hSs
  subst hSs
  have hmem := List.mem_of_find?_eq_some hfind
  have heq : l' = l := by
    have := List.find?_some hfind
    simpa only [beq_iff_eq] using this
  subst heq
  simp only [SinglePass.combinedFramed, List.mem_filterMap] at hmem
  obtain ⟨l₀, _, hpair⟩ := hmem
  split at hpair
  · cases hpair
  · simp only [Option.some.injEq, Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl⟩ := hpair
    intro S hS
    simp only [List.mem_append] at hS
    rcases hS with hbase | hpoly
    · cases hfb : conf.framed.find? (·.1 == l₀) with
      | none => rw [hfb] at hbase; cases hbase
      | some p =>
        rw [hfb] at hbase
        simp only [Option.map_some, Option.getD_some] at hbase
        have hm := List.mem_of_find?_eq_some hfb
        have hpeq : p.1 = l₀ := by simpa only [beq_iff_eq] using List.find?_some hfb
        simp only [LocalConfinement.Table.framed, List.mem_filterMap] at hm
        obtain ⟨l₁, _, hp1⟩ := hm
        split at hp1
        · cases hp1
        · simp only [Option.some.injEq] at hp1
          have hl1 : l₁ = l₀ := by
            have := congrArg Prod.fst hp1
            simpa [hpeq] using this
          subst hl1
          have hp2 : p.2 = conf.specsAt l₁ := (congrArg Prod.snd hp1).symm
          rw [hp2] at hbase
          simp only [LocalConfinement.Table.specsAt, List.mem_append, List.mem_filterMap, List.mem_filter] at hbase
          rcases hbase with (hs1 | hs2) | hs3
          · split at hs1
            · rename_i hc
              simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
              simp only [List.mem_singleton] at hs1
              exact .inl ⟨hc.1, hs1⟩
            · cases hs1
          · obtain ⟨⟨l₂, w⟩, ⟨hm_out, hbeq⟩, hopt⟩ := hs2
            have hl2 : l₂ = l₁ := by simpa using hbeq
            subst hl2
            split at hopt
            · cases hopt
            · simp only [Option.some.injEq] at hopt
              exact .inr (.inl ⟨w, hm_out, hopt.symm⟩)
          · obtain ⟨⟨l₂, sp⟩, ⟨hm_mod, hbeq⟩, hopt⟩ := hs3
            have hl2 : l₂ = l₁ := by simpa using hbeq
            subst hl2
            split at hopt
            · cases hopt
            · rename_i hne_emp
              simp only [Option.some.injEq] at hopt
              have hne : (conf.at l₂).publicSlots ≠ [] := fun he => hne_emp (by simp [he])
              exact .inr (.inr (.inl ⟨sp, hm_mod, hne, hopt.symm⟩))
    · cases hfp : (g.framed (some conf)).find? (·.1 == l₀) with
      | none => rw [hfp] at hpoly; cases hpoly
      | some p =>
        rw [hfp] at hpoly
        simp only [Option.map_some, Option.getD_some] at hpoly
        have hm := List.mem_of_find?_eq_some hfp
        have hpeq : p.1 = l₀ := by simpa only [beq_iff_eq] using List.find?_some hfp
        simp only [PolyCalls.Goal.framed, List.mem_filterMap] at hm
        obtain ⟨l₁, _, hp1⟩ := hm
        split at hp1
        · cases hp1
        · simp only [Option.some.injEq] at hp1
          have hl1 : l₁ = l₀ := by
            have := congrArg Prod.fst hp1
            simpa [hpeq] using this
          subst hl1
          have hp2 : p.2 = g.framedAt (some conf) l₁ := (congrArg Prod.snd hp1).symm
          rw [hp2] at hpoly
          unfold PolyCalls.Goal.framedAt at hpoly
          dsimp only at hpoly
          cases hci : g.callInsts.find? (·.node == l₁) with
          | some ci =>
            simp only [hci] at hpoly
            split at hpoly
            · rename_i hpo
              simp only [List.mem_append, List.mem_singleton] at hpoly
              rcases hpoly with rfl | rfl
              · exact .inr (.inr (.inr (.inl ⟨ci, rfl, .inl rfl⟩)))
              · exact .inr (.inr (.inr (.inl ⟨ci, rfl, .inr ⟨hpo, rfl⟩⟩)))
            · simp only [List.mem_singleton] at hpoly
              exact .inr (.inr (.inr (.inl ⟨ci, rfl, .inl hpoly⟩)))
          | none =>
            simp only [hci] at hpoly
            cases hsp : g.selfPoly with
            | none => simp only [hsp] at hpoly; cases hpoly
            | some sp =>
              simp only [hsp] at hpoly
              cases hcb : sp.cbNodes.find? (·.node == l₁) with
              | none => simp only [hcb] at hpoly; cases hpoly
              | some cb =>
                simp only [hcb, List.mem_singleton] at hpoly
                exact .inr (.inr (.inr (.inr ⟨sp, cb, rfl, rfl, hcb, hpoly⟩)))

/-- Unpack `checkWalkConfinement` with `extraSpec` at a visited node. -/
private theorem checkNode_of_walkConfinement_extra {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start inputsLen : Nat} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    {extraSpec : Nat → Option CallEffects.EffectSpec} {extraConf : Bool}
    (h : SinglePass.checkWalkConfinement G I codes sums P claims start inputsLen conf w extraSpec extraConf = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    SinglePass.checkStartConfinement inputsLen start conf = true ∧
    ∃ cl, claims[l]? = some cl ∧
      LocalConfinement.checkNode G I codes sums claims conf l node cl st.stepK st.stepDeriv (extraSpec l) extraConf = true := by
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
    exact ⟨h.1.1, cl, rfl, hall⟩

/-- Unpack `checkWalkPoly` at a visited node. -/
private theorem checkNode_of_walkPoly {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start : Nat} {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    (h : SinglePass.checkWalkPoly G I codes sums P claims start inputs polyCodes g conf w = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    PolyCalls.checkGoalStart g start = true ∧
    ∃ cl, claims[l]? = some cl ∧
      PolyCalls.checkGoalNode G I codes sums inputs polyCodes g conf l node cl st.stepK st.stepDeriv = true := by
  simp only [SinglePass.checkWalkPoly, Bool.and_eq_true] at h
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
    exact ⟨h.1, cl, rfl, hall⟩

private theorem start_ok_of_walkConfinement_extra {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start inputsLen : Nat} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    {extraSpec : Nat → Option CallEffects.EffectSpec} {extraConf : Bool}
    (h : SinglePass.checkWalkConfinement G I codes sums P claims start inputsLen conf w extraSpec extraConf = true) :
    SinglePass.checkStartConfinement inputsLen start conf = true := by
  simp only [SinglePass.checkWalkConfinement, Bool.and_eq_true] at h
  exact h.1.1

private theorem start_ok_of_walkPoly {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start : Nat} {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table} {w : SinglePass.Walk ι}
    (h : SinglePass.checkWalkPoly G I codes sums P claims start inputs polyCodes g conf w = true) :
    PolyCalls.checkGoalStart g start = true := by
  simp only [SinglePass.checkWalkPoly, Bool.and_eq_true] at h
  exact h.1

private theorem confinedWith_of_start {inputsLen start : Nat} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hst : SinglePass.checkStartConfinement inputsLen start conf = true) :
    LocalConfinement.ConfinedWith conf widthFn start ρ m₀ h (fun _ => False) := by
  simp only [SinglePass.checkStartConfinement, Bool.and_eq_true, List.isEmpty_iff] at hst
  obtain ⟨⟨⟨⟨⟨ho, ha⟩, hs⟩, _⟩, _⟩, _⟩ := hst
  refine ⟨fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [ho] at hx; cases hx
  · intro x hx; rw [ha] at hx; cases hx
  · intro x hx; rw [hs] at hx; cases hx
  · intro _ _ _ _ _ hf; exact hf

private theorem oldPublicAt_of_start_poly {k₀ inputsLen start : Nat} {conf : LocalConfinement.Table}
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

/-- Turn `specOnlyPrivOwned` + `EffectSpec.Holds` at node `l` into
`(FrameSpec.outside (widthFn l) (conf.at l).holders).SupportedIn`. -/
private theorem outside_supportedIn_of_privOwned {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {l : Nat} {sp : CallEffects.EffectSpec}
    {modLoc : Nat → Bool} {ρ : Env} {h₀_len : Nat} {h h' : Heap} {Priv : Nat → Prop}
    (hpo : PolyCalls.specOnlyPrivOwned (conf.at l).owned (conf.at l).ownedArr sp = true)
    (hsp : sp.Holds modLoc ρ h h')
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ h₀_len h Priv) :
    ∀ k, (Confinement.FrameSpec.outside (widthFn l) (conf.at l).holders).SupportedIn k ρ h h' := by
  intro _ T hT e he loc v hmem hv
  have hnot_priv : ¬ Priv loc :=
    Confinement.outsideRegion_not_priv hcf.2.1 hcf.2.2.2.2.2 (List.all_eq_true.mp hT e he) hmem
  simp only [PolyCalls.specOnlyPrivOwned, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at hpo
  obtain ⟨hdflt, hall⟩ := hpo
  have hcov_k : ∀ c ∈ sp.cov modLoc ρ h loc, c = .keep := by
    intro c hc
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmR, hRm⟩, rfl⟩ := hc
    rcases hall (R, c') hmR with rfl | hpr
    · rfl
    · have hpr' : PolyCalls.isPrivOwnedRegion (conf.at l).owned (conf.at l).ownedArr R = true := by
        simp only [PolyCalls.isPrivOwnedRegion, beq_iff_eq]; exact hpr
      exact False.elim (hnot_priv (PolyCalls.privOwnedRegion_mem_priv hcf.2.2.1 hcf.2.2.2.1 hpr' hRm))
  have hbnd : sp.bnd modLoc ρ h loc = .keep := by
    unfold EffectSpec.bnd
    cases hcs : sp.cov modLoc ρ h loc with
    | nil => exact hdflt
    | cons d ds =>
      have hall_k : ∀ x ∈ d :: ds, x = .keep := fun x hx => hcov_k x (by rw [hcs]; exact hx)
      have hmax_k : ∀ (xs : List Change), (∀ x ∈ xs, x = .keep) → maxChanges xs = .keep := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons y ys ih =>
          have hy : y = .keep := hxs y (List.mem_cons_self ..)
          have hys : maxChanges ys = .keep := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
          subst hy; unfold maxChanges at hys ⊢; simp [hys, Change.max]
      exact hmax_k (d :: ds) hall_k
  obtain ⟨v', hv', hch⟩ := hsp.2 loc v hv
  rw [hbnd] at hch
  simp only [Change.Holds] at hch
  exact ⟨v', hv', hch ▸ Change.Holds.refl _ _ _⟩

/-- Turn a checked `EffectSpec.Holds modLoc` at node `l` (for any `modLoc` agreeing
with `isConfined W₀` below `h₀.length`) into `FrameSpec.modSpec.SupportedIn`. -/
private theorem modSpec_supportedIn_of_holds {k₀ : Nat} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {l : Nat} {sp : CallEffects.EffectSpec} {pubSlots : List Nat}
    {modLoc : Nat → Bool} {ε : HeapKnowledge.EntryState} {k : HeapKnowledge.Knowledge} {ρ : Env}
    {W₀ : WorldT k₀} {h₀ : Heap} {s : IndexedHeap} {h' : Heap} {Priv : Nat → Prop}
    (hwf : sp.wf = true)
    (hsp : sp.Holds modLoc ρ s.h h')
    (hmod : ∀ loc, loc < h₀.length → modLoc loc = isConfined W₀ loc)
    (hpub_sub : pubSlots.all (conf.at l).publicSlots.contains = true)
    (hk : HeapKnowledge.Holds k ε ρ s.h)
    (hρ : RootsOk s.W ρ)
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ h₀.length s.h Priv)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h) :
    (Confinement.FrameSpec.modSpec sp pubSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields).SupportedIn
      k ρ s.h h' := by
  intro T hT
  obtain ⟨hbd, _, hof, hoa, _, _⟩ := hcf
  obtain ⟨hold_pub, hff⟩ := hold
  have hpub_of : ∀ x, pubSlots.contains x = true →
      ModuleOwnership.OldPublicClosed W₀ h₀ s.h ∧ ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x) := by
    intro x hpx
    have hmem : x ∈ (conf.at l).publicSlots :=
      List.contains_iff_mem.mp (List.all_eq_true.mp hpub_sub x (List.contains_iff_mem.mp hpx))
    have hne : (conf.at l).publicSlots ≠ [] := fun he => by rw [he] at hmem; cases hmem
    obtain ⟨hcl, hdir⟩ := hold_pub hne
    exact ⟨hcl, hdir x hmem⟩
  exact Confinement.specKeepsFootprint_supported_gen hwf hT hsp hk s.ok hρ
    (fun x r loc hpx hr _ hm => by
      obtain ⟨hcl, hdir⟩ := hpub_of x hpx
      have hop := ModuleOwnership.oldPublic_region_mem hcl hdir r hr hm
      rw [hmod loc hop.1]
      exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hop)
    (fun x acc loc hpx _ hm => by
      obtain ⟨hcl, hdir⟩ := hpub_of x hpx
      have hop := ModuleOwnership.oldPublic_reachMem hcl hdir hm
      rw [hmod loc hop.1]
      exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hop)
    (fun x r r' loc hpx hr hlr _ hm => by
      obtain ⟨hcl, hdir⟩ := hpub_of x hpx
      have hlt0 := (ModuleOwnership.oldPublic_region_mem hcl hdir r hr hm).1
      cases hrm' : r'.mem ρ s.h loc with
      | false => rfl
      | true =>
        have hge := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
        exact absurd hlt0 (Nat.not_lt.mpr hge))
    (fun x acc r' loc hpx hlr _ hm => by
      obtain ⟨hcl, hdir⟩ := hpub_of x hpx
      have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl hdir hm).1
      cases hrm' : r'.mem ρ s.h loc with
      | false => rfl
      | true =>
        have hge := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
        exact absurd hlt0 (Nat.not_lt.mpr hge))

/-- `callArgSlotOf` agrees with `CallEffects.callEnv` at every mapped position. -/
private theorem callArgSlotOf_env {fn recv : Tm} {argTms : List Tm} {ρ : Env} {pos s : Nat}
    (h : PolyCalls.callArgSlotOf (.invoke fn recv argTms) pos = some s) :
    ρ s = CallEffects.callEnv (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) pos := by
  cases pos with
  | zero =>
    simp only [PolyCalls.callArgSlotOf] at h
    cases recv with
    | var j => simp only [Option.some.injEq] at h; subst h; simp [CallEffects.callEnv, instantiate]
    | _ => cases h
  | succ i =>
    simp only [PolyCalls.callArgSlotOf] at h
    cases hget : argTms[i]? with
    | none => rw [hget] at h; cases h
    | some a =>
      rw [hget] at h
      cases a with
      | var j =>
        simp only [Option.some.injEq] at h; subst h
        simp [CallEffects.callEnv, List.getD_eq_getElem?_getD, hget, instantiate]
      | _ => cases h

/-- `selfNodeSlot` agrees with `Target.selfCallEnv` under `LinksAt`. -/
private theorem selfNodeSlot_env {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {l : Nat} {ρ : Env}
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ)
    {pos s : Nat} (h : PolyCalls.selfNodeSlot sp l pos = some s) :
    ρ s = Target.selfCallEnv sp.receiverless L d pos := by
  simp only [PolyCalls.selfNodeSlot, Option.bind_eq_some_iff] at h
  obtain ⟨origPos, hpos, hslot⟩ := h
  simp only [PolyCalls.EntryLinkNode.slotOf, List.findSome?_eq_some_iff] at hslot
  obtain ⟨l1, ⟨s', op'⟩, l2, hsplit, hs', _⟩ := hslot
  have hmem : (s', op') ∈ (sp.links.at l).links := by rw [hsplit]; simp
  split at hs'
  · rename_i hopeq
    simp only [Option.some.injEq] at hs'; subst hs'
    have hop : op' = origPos := beq_iff_eq.mp hopeq
    subst hop
    have hreq : ρ s' = envOf L d op' := hln.1 s' op' hmem
    rw [hreq]
    unfold PolyCalls.selfEntryPos at hpos
    unfold Target.selfCallEnv
    cases hr : sp.receiverless with
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hpos ⊢
      subst hpos; rfl
    | true =>
      simp only [hr, ↓reduceIte] at hpos ⊢
      cases pos with
      | zero => cases hpos
      | succ i =>
        simp only [Option.some.injEq] at hpos; subst hpos; rfl
  · cases hs'

/-- `EffectSpec.bnd` agrees under two `modLoc` functions that match at `loc`. -/
private theorem effectSpec_bnd_modLoc_congr {sp : EffectSpec} {m₁ m₂ : Nat → Bool}
    {ρ : Env} {h : Heap} {loc : Nat} (heq : m₁ loc = m₂ loc) :
    sp.bnd m₁ ρ h loc = sp.bnd m₂ ρ h loc := by
  have hcov : sp.cov m₁ ρ h loc = sp.cov m₂ ρ h loc := by
    simp only [EffectSpec.cov]
    congr 1
    apply List.filter_congr
    intro ⟨R, c⟩ _
    cases R with
    | modState => simp [EffectRegion.mem, heq]
    | base _ => rfl
    | reach _ _ => rfl
  simp [EffectSpec.bnd, hcov]

/-- `PolyCodesSound` specialized to a fixed graph `G` (typically `reassign G₀ η`). -/
def PolyCodesSoundAt (G : NormalGraph ι) (pcs : List (PolyCodeEntry ι)) : Prop :=
  ∀ pce ∈ pcs,
    let e := pce.entry
    e.spine = none ∧
    match pce.kind with
    | .closed codeSpec =>
        ∀ (m : Nat) (V : WorldT m) (h : Heap)
          (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag),
          WorldAdm V → HeapOk m V h →
          isVal r_cb = true → CallArguments.Values args_cb →
          (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
          RefsOk V (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb) →
          meaning G e.row.receiver m V r_cb →
          ArgsShort (e.row.arguments.map (meaning G)) m V args_cb →
          caps.length = e.captures.length →
          (∀ i (hi : i < caps.length), meaning G (e.captures.getD i []) m V caps[i]) →
          SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
            (fun _ _ h' _ => codeSpec.Holds (isConfined V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h')
            (fun _ _ _ _ => True) m V h
            (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb)
    | .wrapper extra capCbIdx codeBound =>
        ∀ (m : Nat) (V : WorldT m) (h : Heap)
          (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag)
          (cbSig_cap : Fam × ArgFam)
          (I_cb : Val → List Val → Heap → Heap → Prop),
          WorldAdm V → HeapOk m V h →
          isVal r_cb = true → CallArguments.Values args_cb →
          (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
          RefsOk V (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb) →
          meaning G e.row.receiver m V r_cb →
          ArgsShort (e.row.arguments.map (meaning G)) m V args_cb →
          caps.length = e.captures.length →
          (∀ i (hi : i < caps.length), meaning G (e.captures.getD i []) m V caps[i]) →
          cbSigOf G (meaning G) (e.captures.getD capCbIdx []) cbSig_cap.1 cbSig_cap.2 →
          CallEffects.Anchored I_cb (caps.getD capCbIdx .nul) →
          (∀ r_c args_c h₁ h₂,
            CallEffects.Interleaved extra (fun _ => I_cb) 1 (isConfined V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁
              (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]) →
            codeBound.Same (isConfined V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁ →
            I_cb r_c args_c h₁ h₂ →
            codeBound.Holds (isConfined V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h₁ h₂) →
          (let cb := caps.getD capCbIdx .nul
           cb ≠ .undef → cb ≠ .nul →
           ∀ (m' : Nat) (hm' : m' < m) (V' : WorldT m'), WExt (trunc m' (Nat.le_of_lt hm') V) V' →
             WorldAdm V' → ∀ (h₁ : Heap), HeapOk m' V' h₁ → RefsOk V' cb →
               CallEffects.Interleaved extra (fun _ => I_cb) 1 (isConfined V)
                 (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁
                 (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]) →
               codeBound.Same (isConfined V)
                 (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁ →
               ∀ r_c, isVal r_c = true → cbSig_cap.1 m' V' r_c → RefsOk V' r_c →
               ∀ args_c, CallArguments.Values args_c → (∀ a ∈ args_c, RefsOk V' a) →
                 cbSig_cap.2 m' V' args_c →
                 ∃ res_c, CallArguments.Invoke ⟨cb, r_c, args_c⟩ res_c ∧
                   SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
                     (fun _ _ h₂ _ => I_cb r_c args_c h₁ h₂)
                     (fun _ _ _ _ => True) m' V' h₁ res_c) →
          SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
            (fun _ _ h' _ => CallEffects.Interleaved extra (fun _ => I_cb) 1 (isConfined V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h'
              (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]))
            (fun _ _ _ _ => True) m V h
            (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb)

omit [DecidableEq ι] in
private theorem polyCodesSound_at {G : NormalGraph ι} {pcs : List (PolyCodeEntry ι)}
    (h : PolyCodesSound G pcs) (η : MixedAssignment ι) :
    PolyCodesSoundAt (reassign G η) pcs := by
  intro pce hpce
  obtain ⟨hsp, hbody⟩ := h pce hpce
  refine ⟨hsp, ?_⟩
  cases hk : pce.kind with
  | closed codeSpec =>
    rw [hk] at hbody
    exact hbody η
  | wrapper extra capCbIdx codeBound =>
    rw [hk] at hbody
    exact hbody η

private theorem change_le_trans_poly {a b c : Change}
    (h1 : a.le b = true) (h2 : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp [Change.le, Change.rank] at h1 h2 ⊢

private theorem le_maxChanges_of_mem_poly {c : Change} {cs : List Change} (hm : c ∈ cs) :
    c.le (maxChanges cs) = true := by
  induction cs with
  | nil => cases hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | hr
    · change c.le (Change.max c (maxChanges rest)) = true
      cases c <;> cases maxChanges rest <;> rfl
    · change c.le (Change.max a (maxChanges rest)) = true
      have h1 := ih hr
      generalize maxChanges rest = m at h1 ⊢
      cases c <;> cases a <;> cases m <;> simp [Change.max, Change.le, Change.rank] at h1 ⊢

private theorem maxChanges_eq_keep_of_all {cs : List Change} (h : ∀ x ∈ cs, x = .keep) :
    maxChanges cs = .keep := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    change Change.max a (maxChanges rest) = .keep
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl

/-- A region with `regionReadsNoHeap R = true` and `R ≠ .modState` only selects
locations `< h₀.length` whenever `HeapOk n W h₀` and `RootsOk W ρ`. -/
private theorem regionReadsNoHeap_lt {n : Nat} {W : WorldT n} {h₀ h₁ : Heap} {ρ : Env}
    {modLoc : Nat → Bool} {R : EffectRegion}
    (hok : HeapOk n W h₀) (hρ : RootsOk W ρ)
    (hnh : regionReadsNoHeap R = true) (hne : R ≠ .modState)
    {loc : Nat} (hm : R.mem modLoc ρ h₁ loc = true) : loc < h₀.length := by
  have hlen : (roles W).length = h₀.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  have lt_of_field : ∀ (x : Nat) (fk : PropKey), (fk, loc) ∈ Footprints.fieldsOf (ρ x) → loc < h₀.length := by
    intro x fk hfl
    have hrf := hρ x
    have hmem : Ref.slot fk loc ∈ refs (ρ x) := by
      cases hv : ρ x with
      | objAt fs c oid =>
        rw [hv] at hfl
        exact TolerantFrames.Reach.slot_mem_refs (c := c) (i := oid) hfl
      | _ => simp [hv, Footprints.fieldsOf] at hfl
    have hro := hrf (.slot fk loc) hmem
    simp only [RefOk] at hro
    cases hrole : roleAt W loc with
    | none => rw [hrole] at hro; exact hro.elim
    | some _ => rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hrole).1
  cases R with
  | modState => exact absurd rfl hne
  | reach _ _ => simp [regionReadsNoHeap] at hnh
  | base r =>
    cases r with
    | field x fk =>
      simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hm
      cases hlk : (Footprints.fieldsOf (ρ x)).lookup fk with
      | none => rw [hlk] at hm; cases hm
      | some l' =>
        rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
        exact lt_of_field x fk (lookup_mem_pair hlk)
    | fields x =>
      simp only [EffectRegion.mem, Region.mem, List.elem_iff] at hm
      simp only [Footprints.fieldLocs, List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, l'⟩, ⟨hfl, _⟩, rfl⟩ := hm
      exact lt_of_field x fk hfl
    | spine x p =>
      cases p with
      | nil =>
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        cases hρx : ρ x with
        | objAt fs c oid =>
          rw [hρx] at hm; simp only [HeapKnowledge.elementsOf] at hm
          cases hlk : fs.lookup arraySpineKey with
          | none =>
            rw [hlk] at hm
            cases c with
            | view s fmt len =>
              simp only [Option.some.injEq] at hm; subst hm
              have hrf := hρ x; rw [hρx] at hrf
              have hmem : Ref.view s fmt len true ∈ refs (.objAt fs (.view s fmt len) oid) := by
                simp [refs, hlk]
              have hro := hrf (.view s fmt len true) hmem
              simp only [RefOk] at hro
              cases hrole : roleAt W s with
              | none => rw [hrole] at hro; obtain ⟨_, ⟨_, hbad⟩⟩ := hro; cases hbad
              | some _ => rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hrole).1
            | _ => simp at hm
          | some l' =>
            rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
            exact lt_of_field x arraySpineKey (by simp only [Footprints.fieldsOf, hρx]; exact lookup_mem_pair hlk)
        | _ => rw [hρx] at hm; simp [HeapKnowledge.elementsOf] at hm
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | cells _ => simp [regionReadsNoHeap] at hnh
    | all => simp [regionReadsNoHeap] at hnh
    | cls _ => simp [regionReadsNoHeap] at hnh
    | allFields => simp [regionReadsNoHeap] at hnh
    | path x p fk =>
      cases p with
      | nil =>
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        cases hlk : (Footprints.fieldsOf (ρ x)).lookup fk with
        | none => rw [hlk] at hm; cases hm
        | some l' =>
          rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
          exact lt_of_field x fk (lookup_mem_pair hlk)
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathFields x p =>
      cases p with
      | nil =>
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, List.elem_iff] at hm
        simp only [Footprints.fieldLocs, List.mem_map, List.mem_filter] at hm
        obtain ⟨⟨fk, l'⟩, ⟨hfl, _⟩, rfl⟩ := hm
        exact lt_of_field x fk hfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathCells _ _ => simp [regionReadsNoHeap] at hnh
    | elemSpines _ => simp [regionReadsNoHeap] at hnh

/-- Under `modStateBoundGuard totalSpec nc B`, every location `m ≥ s.h.length` has
`B.bnd (isConfined s.W) ρ h₁ m = .any` at any heap `h₁` where `totalSpec.Holds (isConfined s.W) ρ s.h h₁`
holds. -/
private theorem bnd_any_ge_of_guard {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap}
    {conf : LocalConfinement.Table} {widthFn : Nat → Nat} {l : Nat}
    {s : IndexedHeap} {h₁ : Heap} {ρ : Env} {totalSpec B : EffectSpec}
    (htot_wf : totalSpec.wf = true)
    (htot : totalSpec.Holds (isConfined s.W) ρ s.h h₁)
    (hρ : RootsOk s.W ρ)
    (hroles : ∀ loc, loc < h₀.length → roleAt s.W loc = roleAt W₀ loc)
    (hcf : LocalConfinement.ConfinedAt conf widthFn l ρ h₀.length s.h)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h)
    (hgd : PolyCalls.modStateBoundGuard totalSpec (conf.at l) B = true)
    {m : Nat} (hge : s.h.length ≤ m) :
    B.bnd (isConfined s.W) ρ h₁ m = .any := by
  simp only [PolyCalls.modStateBoundGuard, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, Bool.or_eq_true] at hgd
  obtain ⟨⟨hdflt, hBwf⟩, hent⟩ := hgd
  unfold EffectSpec.bnd
  cases hcov : B.cov (isConfined s.W) ρ h₁ m with
  | nil => exact hdflt
  | cons c cs =>
    have hc_mem : c ∈ B.cov (isConfined s.W) ρ h₁ m := by rw [hcov]; simp
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc_mem
    obtain ⟨⟨R, c'⟩, ⟨hmem, hrm⟩, hc_eq⟩ := hc_mem
    subst hc_eq
    have h1 := hent (R, c') hmem
    rcases h1.2 with (hnh | rfl) | hreach
    · exact absurd (regionReadsNoHeap_lt s.ok hρ hnh h1.1 hrm) (Nat.not_lt.mpr hge)
    · have hle : Change.any.le (maxChanges (.any :: cs)) = true :=
        le_maxChanges_of_mem_poly (by simp)
      cases hm : maxChanges (.any :: cs) <;> simp [hm, Change.le, Change.rank] at hle ⊢
    · cases R with
      | base _ | modState => simp at hreach
      | reach x acc =>
        simp only [List.contains_iff_mem] at hreach
        have hwfR : (EffectRegion.reach x acc).wf = true := List.all_eq_true.mp hBwf (.reach x acc, c') hmem
        have hpc : AccPath.prefixClosed acc = true := by simpa [EffectRegion.wf] using hwfR
        have hkeep : ∀ loc, CallEffects.reachMem acc ρ s.h x loc = true → h₁[loc]? = s.h[loc]? := by
          intro loc hloc
          have hlt : loc < s.h.length := CallEffects.reachMem_lt_length s.ok hρ hpc hloc
          have hbnd : totalSpec.bnd (isConfined s.W) ρ s.h loc = .keep := by
            obtain ⟨Priv, hbd_p, _, hof_p, hoa_p, _, _⟩ := hcf
            exact Confinement.specKeptReaches_bnd_gen htot_wf hreach s.ok hρ
              (fun y acc' loc' hpy _ hrm' => by
                have hpub_ne : (conf.at l).publicSlots ≠ [] := fun hemp => by rw [hemp] at hpy; cases hpy
                obtain ⟨hcl_old, hpub_old⟩ := hold.1 hpub_ne
                have hy := hpub_old y (List.contains_iff_mem.mp hpy)
                have hop := ModuleOwnership.oldPublic_reachMem hcl_old hy hrm'
                rw [isConfined_of_roles_eq hroles hop.1]
                exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hop)
              (fun y acc' r' loc' hpy hloc' _ hrm' => by
                have hpub_ne : (conf.at l).publicSlots ≠ [] := fun hemp => by rw [hemp] at hpy; cases hpy
                obtain ⟨hcl_old, hpub_old⟩ := hold.1 hpub_ne
                have hy := hpub_old y (List.contains_iff_mem.mp hpy)
                have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl_old hy hrm').1
                cases hrm'' : r'.mem ρ s.h loc' with
                | false => rfl
                | true =>
                  have hge0 := LocalConfinement.localRegion_mem_ge (fun l' hp => (hbd_p l' hp).1) hof_p hoa_p hold.2 hloc' hrm''
                  exact absurd hlt0 (Nat.not_lt.mpr hge0))
              hlt hloc
          obtain ⟨v, hv⟩ : ∃ v, s.h[loc]? = some v := ⟨s.h[loc], List.getElem?_eq_getElem hlt⟩
          obtain ⟨v', hv', hch⟩ := htot.2 loc v hv
          rw [hbnd] at hch; simp only [Change.Holds] at hch
          rw [hv', hv, hch]
        have hrm0 : CallEffects.reachMem acc ρ s.h x m = true := by
          rw [← CallEffects.reachMem_stable hpc hkeep m]; exact hrm
        exact absurd (CallEffects.reachMem_lt_length s.ok hρ hpc hrm0) (Nat.not_lt.mpr hge)

/-- If `specReadsNoHeap spec = true`, `spec.dflt = .keep`, and `¬ spec.hasModState`,
then for every `m ≥ h₀.length`, `spec.bnd modLoc ρ h₁ m = .keep`. -/
private theorem spec_keep_ge_of_noMod {n : Nat} {W : WorldT n} {h₀ h₁ : Heap} {ρ : Env}
    {modLoc : Nat → Bool} {sp : EffectSpec}
    (hok : HeapOk n W h₀) (hρ : RootsOk W ρ)
    (hnh : specReadsNoHeap sp = true) (hdflt : sp.dflt = .keep) (hnomod : sp.hasModState = false)
    {m : Nat} (hge : h₀.length ≤ m) :
    sp.bnd modLoc ρ h₁ m = .keep := by
  have hall_k : ∀ c ∈ sp.cov modLoc ρ h₁ m, c = .keep := by
    intro c hc_mem
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc_mem
    obtain ⟨⟨R, c'⟩, ⟨hmem, hrm⟩, rfl⟩ := hc_mem
    have hRnh : regionReadsNoHeap R = true := List.all_eq_true.mp hnh (R, c') hmem
    by_cases hR : R = .modState
    · subst hR
      by_cases hne : c' = .keep
      · exact hne
      · have : sp.hasModState = true := by
          simp only [EffectSpec.hasModState, List.any_eq_true]
          exact ⟨(.modState, c'), hmem, by simp [hne]⟩
        rw [this] at hnomod; cases hnomod
    · exact absurd (regionReadsNoHeap_lt hok hρ hRnh hR hrm) (Nat.not_lt.mpr hge)
  unfold EffectSpec.bnd
  cases hcov : sp.cov modLoc ρ h₁ m with
  | nil => exact hdflt
  | cons c cs => exact maxChanges_eq_keep_of_all (fun x hx => hall_k x (by rw [hcov]; exact hx))

end Helpers

/-! ## Section 2: `polyTree_sound` and `cbDerivSig_sound` -/

section PolyDerivSound
variable {ι : Type} [DecidableEq ι]

/-- Soundness of a local polymorphic `.app` rule (`allowPoly := true`). -/
private theorem polyApp_local_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {ps : List (Sequent ι)} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {eff : CallEffects.Effect} {pe : CallEffects.PolyEffect}
    (hpe : eff.poly = some pe)
    (hl : ProgramCertificates.LocalUsing G images j (.app eff) ps codes (sums := sums)
      (allowRequires := true) (allowPoly := true))
    (ht : ∀ p ∈ ps, HasTyUsing G images p.context p.term p.type)
    (hv : ∀ p ∈ ps, ExpressionEffects.valueTerm p.term = true ∧ checkScope p.context.length p.term = true)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hw : WorldAdm W) (hh : HeapOk n W h)
    (hq : eff.Requires (ExpressionEffects.receiverOf (instantiate 0 ρ j.term))
      (ExpressionEffects.actualsOf (instantiate 0 ρ j.term)) h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    ∃ (fn r : Val) (args : List Val) (paramTys : List (Ty ι)),
      instantiate 0 ρ j.term = .invoke fn r args ∧
      isVal fn = true ∧ isVal r = true ∧ CallArguments.Values args ∧
      RefsOk W fn ∧ RefsOk W r ∧ (∀ a ∈ args, RefsOk W a) ∧
      (∀ (jas : List (Sequent ι)) (jf jr : Sequent ι), ps = jf :: jr :: jas →
        paramTys = jas.map Sequent.type) ∧
      (∀ (m : Nat) (hm : m < n) (U : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W) U →
        WorldAdm U → HeapOk m U h →
        ∀ (cbSigs : Nat → Fam × ArgFam),
          (∀ c ∈ pe.callbacks, cbSigOf G (meaning G) (paramTys.getD c.param []) (cbSigs c.param).1 (cbSigs c.param).2) →
          ∀ (I : Nat → Val → List Val → Heap → Heap → Prop),
            (∀ c ∈ pe.callbacks, CallEffects.Anchored (I c.effectVar) (args.getD c.param .undef)) →
            (∀ idx B, pe.bounds[idx]? = some B →
              ∀ r_cb args_cb h₁ h₂,
                CallEffects.Interleaved pe.own I pe.bounds.length (isConfined U) (callEnv r args) h h₁
                  (fun P => CallEffects.NoPrivRef P fn) →
                B.Same (isConfined U) (callEnv r args) h h₁ →
                I idx r_cb args_cb h₁ h₂ → B.Holds (isConfined U) (callEnv r args) h₁ h₂) →
            (∀ c ∈ pe.callbacks,
              let cb := args.getD c.param .undef
              cb ≠ .undef → cb ≠ .nul →
              ∀ (m' : Nat) (hm' : m' < m) (V : WorldT m'), WExt (trunc m' (Nat.le_of_lt hm') U) V →
                WorldAdm V → ∀ (h₁ : Heap), HeapOk m' V h₁ → RefsOk V cb →
                  CallEffects.Interleaved pe.own I pe.bounds.length (isConfined U) (callEnv r args) h h₁
                    (fun P => CallEffects.NoPrivRef P fn) →
                  (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (isConfined U) (callEnv r args) h h₁) →
                  ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m' V r_cb → RefsOk V r_cb →
                  ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
                    (cbSigs c.param).2 m' V args_cb →
                    ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
                      SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
                        (fun _ _ h₂ _ => I c.effectVar r_cb args_cb h₁ h₂)
                        (fun _ _ _ _ => True) m' V h₁ res_cb) →
            ∃ result, CallArguments.Invoke ⟨fn, r, args⟩ result ∧
              SafePostExcV (excOf G) (meaning G j.type)
                (fun k' V' h' u => eff.exitPostW .normal r args U h k' V' h' u ∧
                  CallEffects.Interleaved pe.own I pe.bounds.length (isConfined U) (callEnv r args) h h'
                    (fun P => CallEffects.NoPrivRef P fn))
                (eff.exitPostW .exceptional r args U h) m U h result) := by
  rcases j with ⟨Γ, t, A⟩
  cases t <;> try exact (hl : False).elim
  rename_i f rtm argTms
  rcases ps with _ | ⟨jf, _ | ⟨jr, jas⟩⟩
  · exact (hl : False).elim
  · exact (hl : False).elim
  obtain ⟨hΓf, htf, hΓr, htr, hargs, hundef, hcontexts, hL⟩ := hl
  have hctx : ∀ p ∈ jf :: jr :: jas, p.context = Γ := by
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hΓf
    · exact hΓr
    · exact hcontexts p hp
  have htyped : ∀ p ∈ jf :: jr :: jas, HasTyUsing G images Γ p.term p.type := fun p hp => by
    simpa only [hctx p hp] using ht p hp
  have hvals : ∀ p ∈ jf :: jr :: jas, isVal (instantiate 0 ρ p.term) = true := fun p hp =>
    ExpressionEffects.valueTerm_instantiate (hv p hp).1 (hv p hp).2 (by simpa [hctx p hp] using he)
  have hrefsOf := ExpressionEffects.invoke_refs htf htr hargs hundef href
  have hactual : (jas.take argTms.length).map (fun p => instantiate 0 ρ p.term) = argTms.map (instantiate 0 ρ) := by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map (instantiate 0 ρ)) hargs
  have hargVals : CallArguments.Values (argTms.map (instantiate 0 ρ)) := by
    rw [← hactual]
    intro v hv'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv'
    exact hvals p (by simp [List.mem_of_mem_take hp])
  have hargRefs : ∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk W a := by
    rw [← hactual]
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact hrefsOf p (by simp [List.mem_of_mem_take hp])
  have hfnVal : isVal (instantiate 0 ρ f) = true := htf ▸ hvals jf (by simp)
  have hrVal : isVal (instantiate 0 ρ rtm) = true := htr ▸ hvals jr (by simp)
  have hfnRef : RefsOk W (instantiate 0 ρ f) := htf ▸ hrefsOf jf (by simp)
  have hrRef : RefsOk W (instantiate 0 ρ rtm) := htr ▸ hrefsOf jr (by simp)
  refine ⟨instantiate 0 ρ f, instantiate 0 ρ rtm, argTms.map (instantiate 0 ρ),
    jas.map Sequent.type, by simp [instantiate, instantiateArgs_eq_map],
    hfnVal, hrVal, hargVals, hfnRef, hrRef, hargRefs,
    fun jas' jf' jr' heq => by cases heq; rfl, ?_⟩
  intro m hm U hU huAdm huOk cbSigs hcbSigs I hanch hbound hcbOk
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hmem : ∀ p ∈ jf :: jr :: jas, meaning G p.type (n' + 1) W (instantiate 0 ρ p.term) := fun p hp =>
    safe_value_mem (hvals p hp) ((htyped p hp).sound (n' + 1) W h ρ he hw hh (hrefsOf p hp))
  split at hL
  · rename_i L S hF
    have hf := ((represents_raw hF (n' + 1) W _) (hmem jf (by simp))).1
    have hp := hf.2 _ hL.1
    simp only [List.map_map, Function.comp_def] at hp
    have hres : eff.promise = none := hL.2.1
    simp only [CallEffects.PromiseWith, hpe] at hp
    have hArgs := ExpressionEffects.argument_values (ps := jas)
      (fun p hp => htyped p (by simp [hp])) (fun p hp => hvals p (by simp [hp])) he hw hh
      (fun p hp => hrefsOf p (by simp [hp]))
    have ha_n : ArgsShort (jas.map (fun p => meaning G p.type)) (n' + 1) W (argTms.map (instantiate 0 ρ)) := by
      rw [← hactual]
      apply ArgsShort_of_pad (pad := (jas.drop argTms.length).map (fun p => instantiate 0 ρ p.term))
      · intro v hv'
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv'
        simp [hundef p hp', instantiate]
      · simpa [← List.map_append, List.take_append_drop] using hArgs
    have ha_m : ArgsShort (jas.map (fun p => meaning G p.type)) m U (argTms.map (instantiate 0 ρ)) :=
      ArgsShort_transfer (fun T hTm => by
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hTm; exact meaning_adm G p.type)
        ha_n m (Nat.le_of_lt hm) U hU
    have hr_m : meaning G jr.type m U (instantiate 0 ρ rtm) :=
      (meaning_adm G jr.type).mono m _ U hU _
        ((meaning_adm G jr.type).down_le (n' + 1) m (Nat.le_of_lt hm) W _ (htr ▸ hmem jr (by simp)))
    have hq' : eff.Requires (instantiate 0 ρ rtm) (argTms.map (instantiate 0 ρ)) h := by
      simpa [ExpressionEffects.receiverOf, ExpressionEffects.actualsOf, instantiate, instantiateArgs_eq_map] using hq
    have hfnRefU : RefsOk U (instantiate 0 ρ jf.term) := htf.symm ▸ RefsOk_mono hU (RefsOk_trunc _ hfnRef)
    have hrRefU : RefsOk U (instantiate 0 ρ rtm) := RefsOk_mono hU (RefsOk_trunc _ hrRef)
    have hargRefsU : ∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk U a :=
      fun a ha => RefsOk_mono hU (RefsOk_trunc _ (hargRefs a ha))
    have hpp := hp cbSigs (fun c hc => by
      have hcs := hcbSigs c hc
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at hcs
      cases hget : jas[c.param]? with
      | none =>
        simp [hget] at hcs
        obtain ⟨_, hmem0, _⟩ := hcs.2.2
        simp at hmem0
      | some a_1 =>
        simp only [hget, Option.map_some, Option.getD_some] at hcs
        simp only [List.getElem?_map, hget]
        exact ⟨a_1.type, rfl, hcs⟩)
      m hm U hU huAdm h huOk hfnRefU (instantiate 0 ρ rtm) hrVal hr_m hrRefU
      (argTms.map (instantiate 0 ρ)) hargVals hargRefsU
      (by simpa [List.map_map, Function.comp_def] using ha_m) hq'
      I hanch (htf.symm ▸ hbound) (htf.symm ▸ hcbOk)
    rw [CallEffects.Effect.result_none hres] at hpp
    simpa [htf, htr, instantiate, instantiateArgs_eq_map] using hpp
  · exact (hL : False).elim

/-- Soundness of `PolyCalls.polyTree` (with optional outer `.sub`). -/
private theorem polyTree_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {ε : HeapKnowledge.EntryState} {d : ProgramCertificates.Evidence ι}
    {eff : CallEffects.Effect} {pe : CallEffects.PolyEffect} {paramTys : List (Ty ι)}
    (hpt : PolyCalls.polyTree G images k codes sums d = true)
    (hsel : ExpressionEffects.selectedEffect d = some eff)
    (hpe : eff.poly = some pe)
    (hptys : PolyCalls.polyDerivParamTys d = some paramTys)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G (ProgramCertificates.claim d).context ρ n W)
    (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ (ProgramCertificates.claim d).term)) :
    ∃ (fn r : Val) (args : List Val),
      instantiate 0 ρ (ProgramCertificates.claim d).term = .invoke fn r args ∧
      isVal fn = true ∧ isVal r = true ∧ CallArguments.Values args ∧
      RefsOk W fn ∧ RefsOk W r ∧ (∀ a ∈ args, RefsOk W a) ∧
      (∀ (I : Nat → Val → List Val → Heap → Heap → Prop)
        (cbSigs : Nat → Fam × ArgFam),
        (∀ c ∈ pe.callbacks, cbSigOf G (meaning G) (paramTys.getD c.param []) (cbSigs c.param).1 (cbSigs c.param).2) →
        (∀ c ∈ pe.callbacks, CallEffects.Anchored (I c.effectVar) (args.getD c.param .undef)) →
        (∀ idx B, pe.bounds[idx]? = some B →
          ∀ r_cb args_cb h₁ h₂,
            CallEffects.Interleaved pe.own I pe.bounds.length (isConfined W) (callEnv r args) h h₁
              (fun P => CallEffects.NoPrivRef P fn) →
            B.Same (isConfined W) (callEnv r args) h h₁ →
            I idx r_cb args_cb h₁ h₂ → B.Holds (isConfined W) (callEnv r args) h₁ h₂) →
        (∀ c ∈ pe.callbacks,
          let cb := args.getD c.param .undef
          cb ≠ .undef → cb ≠ .nul →
          ∀ (m : Nat) (hm : m < n) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W) V →
            WorldAdm V → ∀ (h₁ : Heap), HeapOk m V h₁ → RefsOk V cb →
              CallEffects.Interleaved pe.own I pe.bounds.length (isConfined W) (callEnv r args) h h₁
                (fun P => CallEffects.NoPrivRef P fn) →
              (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (isConfined W) (callEnv r args) h h₁) →
              ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m V r_cb → RefsOk V r_cb →
              ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
                (cbSigs c.param).2 m V args_cb →
                ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
                  SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
                    (fun _ _ h₂ _ => I c.effectVar r_cb args_cb h₁ h₂)
                    (fun _ _ _ _ => True) m V h₁ res_cb) →
        SafePostExcV (excOf G) (meaning G (ProgramCertificates.claim d).type)
          (fun _ _ h' _ =>
            CallEffects.Interleaved pe.own I pe.bounds.length (isConfined W) (callEnv r args) h h'
              (fun P => CallEffects.NoPrivRef P fn))
          (fun _ _ _ _ => True) n W h (instantiate 0 ρ (ProgramCertificates.claim d).term)) := by
  have hApp : ∀ (p : ProgramCertificates.Evidence ι),
      PolyCalls.polyApp G images k codes sums p = true →
      ExpressionEffects.selectedEffect p = some eff →
      PolyCalls.polyDerivParamTys p = some paramTys →
      EnvOk G (ProgramCertificates.claim p).context ρ n W →
      RefsOk W (instantiate 0 ρ (ProgramCertificates.claim p).term) →
      ∃ (fn r : Val) (args : List Val),
        instantiate 0 ρ (ProgramCertificates.claim p).term = .invoke fn r args ∧
        isVal fn = true ∧ isVal r = true ∧ CallArguments.Values args ∧
        RefsOk W fn ∧ RefsOk W r ∧ (∀ a ∈ args, RefsOk W a) ∧
        (∀ (I : Nat → Val → List Val → Heap → Heap → Prop)
          (cbSigs : Nat → Fam × ArgFam),
          (∀ c ∈ pe.callbacks, cbSigOf G (meaning G) (paramTys.getD c.param []) (cbSigs c.param).1 (cbSigs c.param).2) →
          (∀ c ∈ pe.callbacks, CallEffects.Anchored (I c.effectVar) (args.getD c.param .undef)) →
          (∀ idx B, pe.bounds[idx]? = some B →
            ∀ r_cb args_cb h₁ h₂,
              CallEffects.Interleaved pe.own I pe.bounds.length (isConfined W) (callEnv r args) h h₁
                (fun P => CallEffects.NoPrivRef P fn) →
              B.Same (isConfined W) (callEnv r args) h h₁ →
              I idx r_cb args_cb h₁ h₂ → B.Holds (isConfined W) (callEnv r args) h₁ h₂) →
          (∀ c ∈ pe.callbacks,
            let cb := args.getD c.param .undef
            cb ≠ .undef → cb ≠ .nul →
            ∀ (m : Nat) (hm : m < n) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W) V →
              WorldAdm V → ∀ (h₁ : Heap), HeapOk m V h₁ → RefsOk V cb →
                CallEffects.Interleaved pe.own I pe.bounds.length (isConfined W) (callEnv r args) h h₁
                  (fun P => CallEffects.NoPrivRef P fn) →
                (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (isConfined W) (callEnv r args) h h₁) →
                ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m V r_cb → RefsOk V r_cb →
                ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
                  (cbSigs c.param).2 m V args_cb →
                  ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
                    SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
                      (fun _ _ h₂ _ => I c.effectVar r_cb args_cb h₁ h₂)
                      (fun _ _ _ _ => True) m V h₁ res_cb) →
          SafePostExcV (excOf G) (meaning G (ProgramCertificates.claim p).type)
            (fun _ _ h' _ =>
              CallEffects.Interleaved pe.own I pe.bounds.length (isConfined W) (callEnv r args) h h'
                (fun P => CallEffects.NoPrivRef P fn))
            (fun _ _ _ _ => True) n W h (instantiate 0 ρ (ProgramCertificates.claim p).term)) := by
    intro p hpa hselp hptp hep hrefp
    obtain ⟨jp, rp, psp⟩ := p
    cases rp with
    | app eff' =>
      simp only [ExpressionEffects.selectedEffect, Option.some.injEq] at hselp
      subst hselp
      simp only [PolyCalls.polyApp, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hpa
      obtain ⟨⟨⟨⟨_, hvals_b⟩, hl⟩, ht_b⟩, hreq_b⟩ := hpa
      have hht : ∀ q ∈ psp.map ProgramCertificates.claim, HasTyUsing G images q.context q.term q.type := by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        have hx' := List.all_eq_true.mp ht_b ⟨x, hx⟩ (List.mem_attach _ _)
        exact ProgramCertificates.checkTreeUsing_sound x hx' hcodes hsums
      have hhv : ∀ q ∈ psp.map ProgramCertificates.claim,
          ExpressionEffects.valueTerm q.term = true ∧ checkScope q.context.length q.term = true := by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        have hx' := List.all_eq_true.mp hvals_b x hx
        exact Bool.and_eq_true _ _ |>.mp hx'
      have hq : eff'.Requires (ExpressionEffects.receiverOf (instantiate 0 ρ jp.term))
          (ExpressionEffects.actualsOf (instantiate 0 ρ jp.term)) h := by
        rcases hreq_b with ⟨hreq_n, hpre_e⟩ | hph
        · exact CallEffects.Effect.requires_none (Option.isNone_iff_eq_none.mp hreq_n) (List.isEmpty_iff.mp hpre_e) _ _ h
        · exact PromiseCalls.preconditionHolds_sound hph (HeapKnowledge.unguardedByTypes_holds hep hk) (ρ := ρ)
      obtain ⟨fn, r, args, paramTys0, hinv, hfnV, hrV, haV, hfnR, hrR, haR, hpt_eq, hbuild⟩ :=
        polyApp_local_sound hpe hl hht hhv hep hw hh hq hrefp
      cases psp with
      | nil => simp [PolyCalls.polyDerivParamTys] at hptp
      | cons jf rest =>
        cases rest with
        | nil => simp [PolyCalls.polyDerivParamTys] at hptp
        | cons jr jas =>
          simp only [PolyCalls.polyDerivParamTys, Option.some.injEq] at hptp
          have hpeq := hpt_eq (jas.map claim) (claim jf) (claim jr) rfl
          have hsame : paramTys0 = paramTys := by
            rw [hpeq, ← hptp, List.map_map]; rfl
          subst hsame
          refine ⟨fn, r, args, hinv, hfnV, hrV, haV, hfnR, hrR, haR,
            fun I cbSigs hcbSigs hanch hbound hcbOk => ?_⟩
          cases n with
          | zero => exact hrefp
          | succ n' =>
            simp only [claim]
            rw [hinv]
            refine ⟨hinv ▸ hrefp, .inr ?_⟩
            let U := trunc n' (Nat.le_succ n') W
            have hUadm : WorldAdm U := WorldAdm_trunc _ hw
            have hUok : HeapOk n' U h := HeapOk_trunc n' W h hh
            have hUconf : isConfined U = isConfined W := isConfined_trunc _ W
            obtain ⟨res, hinv_res, hsafe⟩ :=
              hbuild n' (Nat.lt_succ_self n') U (WExt_refl _) hUadm hUok cbSigs hcbSigs I hanch
                (fun idx B hB r_cb args_cb h₁ h₂ hint hsm hI => by
                  rw [hUconf] at hint hsm ⊢; exact hbound idx B hB r_cb args_cb h₁ h₂ hint hsm hI)
                (fun c hc hne1 hne2 m' hm' V hV hVadm h₁ h₁ok hcbR hint hsm r_cb hrv hrS hrR args_cb haV' haR' haS => by
                  rw [hUconf] at hint hsm
                  exact hcbOk c hc hne1 hne2 m' (Nat.lt_trans hm' (Nat.lt_succ_self n')) V
                    (wext_compose (Nat.le_succ n') (Nat.le_of_lt hm') (WExt_refl _) hV)
                    hVadm h₁ h₁ok hcbR hint hsm r_cb hrv hrS hrR args_cb haV' haR' haS)
            refine ⟨U, h, res, WExt_refl _, hUadm, hinv_res.step h, hUok, ?_⟩
            exact SafePostExcV.weaken
              (fun _ _ _ _ hq => by rw [← hUconf]; exact hq.2)
              (fun _ _ _ _ _ => trivial) hsafe
    | _ => simp [PolyCalls.polyApp] at hpa
  cases d with
  | node j r ps =>
    cases r with
    | sub c =>
      cases ps with
      | cons p rest =>
        cases rest with
        | nil =>
          simp only [PolyCalls.polyTree, Bool.and_eq_true, decide_eq_true_eq] at hpt
          simp only [ExpressionEffects.selectedEffect] at hsel
          simp only [PolyCalls.polyDerivParamTys] at hptys
          obtain ⟨hsub_loc, hpa⟩ := hpt
          obtain ⟨hΓeq, hteq, hsub_ty⟩ := hsub_loc
          obtain ⟨fn, r, args, hinv, hfnV, hrV, haV, hfnR, hrR, haR, hrun⟩ :=
            hApp p hpa hsel hptys (hΓeq ▸ he) (hteq ▸ href)
          refine ⟨fn, r, args, hteq ▸ hinv, hfnV, hrV, haV, hfnR, hrR, haR,
            fun I cbSigs hcbSigs hanch hbound hcbOk => ?_⟩
          simp only [claim]
          exact hteq.symm ▸ SafePostExcV.mono_result
            (fun k' V' v hv => PositiveCertificates.acceptedUsing hsub_ty k' V' v hv)
            (hrun I cbSigs hcbSigs hanch hbound hcbOk)
        | cons _ _ => exact hApp _ hpt hsel hptys he href
      | nil => exact hApp _ hpt hsel hptys he href
    | _ => exact hApp _ hpt hsel hptys he href

/-- Every accepted `polyTree` has `selectedEffect = some eff` with `eff.poly.isSome = true`. -/
private theorem polyTree_selectedEffect_isPoly {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {p : ProgramCertificates.Evidence ι}
    (hpt : PolyCalls.polyTree G images k codes sums p = true) :
    ∃ eff, ExpressionEffects.selectedEffect p = some eff ∧ eff.poly.isSome = true := by
  have hApp : ∀ q, PolyCalls.polyApp G images k codes sums q = true →
      ∃ eff, ExpressionEffects.selectedEffect q = some eff ∧ eff.poly.isSome = true := by
    intro q hpa
    obtain ⟨jq, rq, psq⟩ := q
    cases rq with
    | app eff =>
      simp only [PolyCalls.polyApp, Bool.and_eq_true] at hpa
      exact ⟨eff, rfl, hpa.1.1.1.1⟩
    | _ => simp [PolyCalls.polyApp] at hpa
  cases p with
  | node j r ps =>
    cases r with
    | sub c =>
      cases ps with
      | cons q rest =>
        cases rest with
        | nil =>
          simp only [PolyCalls.polyTree, Bool.and_eq_true] at hpt
          simpa [ExpressionEffects.selectedEffect] using hApp q hpt.2
        | cons _ _ => exact hApp _ hpt
      | nil => exact hApp _ hpt
    | _ => exact hApp _ hpt

/-- From a checked `checkTreeUsing || requiresTree` derivation `d` of `.invoke (.var fnSlot) recv argTms`
matching `cbDerivSig d = some (rcTy, argTys)` (with value/scope checks on `recv` and `argTms`),
extract non-nullishness of `ρ fnSlot`, receiver typing, and argument typing. -/
private theorem cbDerivSig_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {d : ProgramCertificates.Evidence ι}
    {fnSlot : Nat} {recv : Tm} {argTms : List Tm} {rcTy : Ty ι} {argTys : List (Ty ι)}
    (hterm : (ProgramCertificates.claim d).term = .invoke (.var fnSlot) recv argTms)
    (hscope : ProgramCertificates.checkScope (ProgramCertificates.claim d).context.length
      (.invoke (.var fnSlot) recv argTms) = true)
    (hrecvV : ExpressionEffects.valueTerm recv = true)
    (hargsV : argTms.all ExpressionEffects.valueTerm = true)
    (htree : ProgramCertificates.checkTreeUsing G images d codes sums = true ∨
      PromiseCalls.requiresTree G images k codes sums d = true)
    (hsig : PolyCalls.cbDerivSig d = some (rcTy, argTys))
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT (n + 1)} {h : Heap}
    (he : EnvOk G (ProgramCertificates.claim d).context ρ (n + 1) W)
    (hw : WorldAdm W) (hh : HeapOk (n + 1) W h)
    (href : RefsOk W (instantiate 0 ρ (ProgramCertificates.claim d).term)) :
    ρ fnSlot ≠ .undef ∧ ρ fnSlot ≠ .nul ∧
    isVal (ρ fnSlot) = true ∧ RefsOk W (ρ fnSlot) ∧
    isVal (instantiate 0 ρ recv) = true ∧
    meaning G rcTy (n + 1) W (instantiate 0 ρ recv) ∧
    RefsOk W (instantiate 0 ρ recv) ∧
    CallArguments.Values (argTms.map (instantiate 0 ρ)) ∧
    (∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk W a) ∧
    ArgsShort (argTys.map (meaning G)) (n + 1) W (argTms.map (instantiate 0 ρ)) := by
  match d with
  | .node j r ps =>
    cases r with
    | sub c =>
      cases ps with
      | cons p rest =>
        cases rest with
        | nil =>
          simp only [PolyCalls.cbDerivSig] at hsig
          have ⟨hsub_loc, htree_p⟩ :
              ProgramCertificates.LocalUsing G images j (.sub c) [claim p] codes (sums := sums) ∧
              (ProgramCertificates.checkTreeUsing G images p codes sums = true ∨
               PromiseCalls.requiresTree G images k codes sums p = true) := by
            rcases htree with ht | hr
            · simp only [ProgramCertificates.checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq,
                List.all_eq_true] at ht
              exact ⟨ht.1, .inl (ht.2 ⟨p, by simp⟩ (List.mem_attach _ _))⟩
            · simp only [PromiseCalls.requiresTree, Bool.and_eq_true, decide_eq_true_eq] at hr
              refine ⟨hr.1, .inr ?_⟩
              cases p with
              | node jp rp psp =>
                cases rp with
                | sub _ => simp [PromiseCalls.requiresApp] at hr
                | _ => exact hr.2
          obtain ⟨hΓeq, hteq, _⟩ := hsub_loc
          exact cbDerivSig_sound (d := p) (hteq.trans hterm) (by rw [hΓeq]; exact hscope) hrecvV hargsV htree_p hsig
            hcodes hsums (by rw [hΓeq]; exact he) hw hh (by rw [hteq]; exact href)
        | cons _ _ => simp [PolyCalls.cbDerivSig] at hsig
      | nil => simp [PolyCalls.cbDerivSig] at hsig
    | app eff =>
      cases ps with
      | nil => simp [PolyCalls.cbDerivSig] at hsig
      | cons jf rest =>
        cases rest with
        | nil => simp [PolyCalls.cbDerivSig] at hsig
        | cons jr jas =>
          simp only [PolyCalls.cbDerivSig, Option.some.injEq, Prod.mk.injEq] at hsig
          obtain ⟨rfl, rfl⟩ := hsig
          have ⟨hl, hch⟩ :
              ProgramCertificates.LocalUsing G images j (.app eff) ((jf :: jr :: jas).map claim) codes
                (sums := sums) (allowRequires := true) ∧
              (∀ x ∈ jf :: jr :: jas, checkTreeUsing G images x codes sums = true) := by
            rcases htree with ht | hr
            · simp only [ProgramCertificates.checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at ht
              obtain ⟨hl0, hch0⟩ := ht
              have hl1 : LocalUsing G images j (.app eff) ((jf :: jr :: jas).map claim) codes
                  (sums := sums) (allowRequires := true) := by
                rcases j with ⟨Γ, tm, A⟩
                cases tm <;> try exact (hl0 : False).elim
                obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hl0
                refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
                split at a8
                · exact ⟨a8.1, a8.2.1, a8.2.2.1, .inl rfl⟩
                · exact (a8 : False).elim
              exact ⟨hl1, fun x hx => List.all_eq_true.mp hch0 ⟨x, hx⟩ (List.mem_attach _ _)⟩
            · simp only [PromiseCalls.requiresTree, PromiseCalls.requiresApp, Bool.and_eq_true,
                decide_eq_true_eq] at hr
              exact ⟨hr.1.1.2, fun x hx => List.all_eq_true.mp hr.1.2 ⟨x, hx⟩ (List.mem_attach _ _)⟩
          rcases j with ⟨Γ, tm, A⟩
          simp only [claim] at hterm hscope he href
          subst hterm
          obtain ⟨hΓf, htf, hΓr, htr, hargs, hundef, hcontexts, hL⟩ := hl
          simp only [checkScope, Bool.and_eq_true] at hscope
          obtain ⟨⟨hfn_sc, hrecv_sc⟩, hargs_sc⟩ := hscope
          have hctx : ∀ p ∈ (jf :: jr :: jas).map claim, p.context = Γ := by
            intro p hp
            simp only [List.map_cons, List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · exact hΓf
            · exact hΓr
            · exact hcontexts p hp
          have htyped : ∀ p ∈ (jf :: jr :: jas).map claim, HasTyUsing G images Γ p.term p.type := by
            intro p hp
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
            have htx := checkTreeUsing_sound x (hch x hx) hcodes hsums
            simpa only [hctx _ hp] using htx
          have hvals : ∀ p ∈ (jf :: jr :: jas).map claim, isVal (instantiate 0 ρ p.term) = true := by
            intro p hp
            simp only [List.map_cons, List.mem_cons] at hp
            rcases hp with rfl | rfl | hp
            · rw [htf]
              exact ExpressionEffects.valueTerm_instantiate (by simp [ExpressionEffects.valueTerm]) hfn_sc he
            · rw [htr]
              exact ExpressionEffects.valueTerm_instantiate hrecvV hrecv_sc he
            · obtain ⟨idx, hi, hget⟩ := List.getElem_of_mem hp
              by_cases hlt : idx < argTms.length
              · have hm_take : p ∈ (jas.map claim).take argTms.length := by
                  rw [List.mem_iff_getElem]
                  refine ⟨idx, by simp only [List.length_take]; omega, ?_⟩
                  simpa using hget
                have hm_arg : p.term ∈ argTms := by
                  rw [← hargs]; exact List.mem_map_of_mem hm_take
                have hsc_arg : checkScope Γ.length p.term = true := by
                  have := List.all_eq_true.mp (by simpa [checkScope] using hargs_sc) p.term hm_arg
                  exact this
                exact ExpressionEffects.valueTerm_instantiate (List.all_eq_true.mp hargsV p.term hm_arg) hsc_arg he
              · have hm_drop : p ∈ (jas.map claim).drop argTms.length := by
                  rw [List.mem_iff_getElem]
                  refine ⟨idx - argTms.length, by simp only [List.length_drop]; omega, ?_⟩
                  simp only [List.getElem_drop, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
                  exact hget
                rw [hundef p hm_drop]; rfl
          have hrefsOf := ExpressionEffects.invoke_refs htf htr hargs hundef href
          have hmem : ∀ p ∈ (jf :: jr :: jas).map claim, meaning G p.type (n + 1) W (instantiate 0 ρ p.term) :=
            fun p hp => safe_value_mem (hvals p hp) ((htyped p hp).sound (n + 1) W h ρ he hw hh (hrefsOf p hp))
          have hfn_ne : ρ fnSlot ≠ .undef ∧ ρ fnSlot ≠ .nul := by
            split at hL
            · rename_i L S hF
              have hmf := hmem (claim jf) (by simp)
              rw [htf] at hmf
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hmf
              have hcallable := ((represents_raw hF (n + 1) W _) hmf).1.1
              obtain ⟨_, _, _, hobj, _⟩ := hcallable
              constructor <;> intro heq <;> rw [heq] at hobj <;> cases hobj
            · exact (hL : False).elim
          have hfn_val : isVal (ρ fnSlot) = true := by
            have := hvals (claim jf) (by simp); rw [htf] at this
            simpa [instantiate] using this
          have hfn_ref : RefsOk W (ρ fnSlot) := by
            have := hrefsOf (claim jf) (by simp); rw [htf] at this
            simpa [instantiate] using this
          have hactual : ((jas.map claim).take argTms.length).map (fun p => instantiate 0 ρ p.term) =
              argTms.map (instantiate 0 ρ) := by
            simpa only [List.map_map, Function.comp_def] using congrArg (List.map (instantiate 0 ρ)) hargs
          have hArgs := ExpressionEffects.argument_values (ps := jas.map claim)
            (fun p hp => htyped p (by simp [hp])) (fun p hp => hvals p (by simp [hp])) he hw hh
            (fun p hp => hrefsOf p (by simp [hp]))
          have ha_n : ArgsShort ((jas.map claim).map (fun p => meaning G p.type)) (n + 1) W (argTms.map (instantiate 0 ρ)) := by
            rw [← hactual]
            apply ArgsShort_of_pad (pad := ((jas.map claim).drop argTms.length).map (fun p => instantiate 0 ρ p.term))
            · intro v hv'
              obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv'
              simp [hundef p hp', instantiate]
            · simpa [← List.map_append, List.take_append_drop] using hArgs
          have hargVals : CallArguments.Values (argTms.map (instantiate 0 ρ)) := by
            rw [← hactual]
            intro v hv'
            obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv'
            exact hvals p (by simp [List.mem_of_mem_take hp'])
          have hargRefs : ∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk W a := by
            rw [← hactual]
            intro a ha
            obtain ⟨p, hp', rfl⟩ := List.mem_map.mp ha
            exact hrefsOf p (by simp [List.mem_of_mem_take hp'])
          refine ⟨hfn_ne.1, hfn_ne.2, hfn_val, hfn_ref, htr ▸ hvals (claim jr) (by simp),
            htr ▸ hmem (claim jr) (by simp), htr ▸ hrefsOf (claim jr) (by simp),
            hargVals, hargRefs, ?_⟩
          simpa [List.map_map, Function.comp_def] using ha_n
    | _ => simp [PolyCalls.cbDerivSig] at hsig
termination_by sizeOf d

end PolyDerivSound

/-! ## Section 3: Splitting `StepChecked ... true` into ordinary vs poly steps -/

section StepPolySplit
variable {ι : Type} [DecidableEq ι] [Hashable ι]

/-- Split `StepChecked ... allowPoly := true` into either:
- `.inl`: an ordinary `StepChecked ... false` step (`stepChecked_parts` applies directly), or
- `.inr`: a polymorphic call step (`st.stepDeriv = some p`, `st.stepOut = {}`,
  `polyTree = true`, and a builder turning any `SafePostExc` of `node.expression`
  into `StepParts`). -/
private theorem stepChecked_poly_split {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {pc : PassChecker G images} {node : Node} {c : PointClaim ι}
    {entry : SinglePass.State} {ms : List Nat} {fresh : Nat} {answers : Answered G}
    {st : Stepped ι} {ans : Answered G} {ε : HeapKnowledge.EntryState}
    (h : StepChecked G images pc codes c node entry ms fresh answers ans st true)
    {I : List (PromiseCalls.Implication ι)} {start : List Nat} {ρ : Env} {m : Nat} {s : IndexedHeap}
    (hS : StateHolds G entry I start ε ρ m s) (w : StoreWF entry.store) (hnb : NamesBelow entry I start fresh)
    (hwidth : entry.names.length ≤ c.context.length)
    (he : EnvOk G c.context ρ s.n s.W)
    (hsum : SummariesSound G images answers.summaries.toList) :
    StepChecked G images pc codes c node entry ms fresh answers ans st false ∨
    (SummariesSound G images ans.summaries.toList ∧
      HeapKnowledge.Holds st.stepK ε ρ s.h ∧
      st.stepOut = HeapExpressionRules.ordinaryOutput (kOf G c entry ms true) ∧
      (∃ p eff, st.stepDeriv = some p ∧ ExpressionEffects.selectedEffect p = some eff ∧ eff.poly.isSome = true) ∧
      ((RefsOk s.W (instantiate 0 ρ node.expression) → RootsOk s.W ρ →
          SafePostExc (excOf G) (meaning G c.type)
            (fun h' _ => Footprints.Closed.top.Holds s.h h')
            (fun h' => Footprints.Closed.top.Holds s.h h') s.n s.W s.h (instantiate 0 ρ node.expression)) →
        StepParts G c.type Footprints.Closed.top Footprints.Closed.top node.expression st.stepOut ε
          (StateHolds G ⟨st.result :: entry.names, st.store, entry.fresh⟩ I start ε)
          (StateHolds G ⟨entry.names, entry.store.dropHeap (fun _ => false), entry.fresh⟩ I start ε) ρ m s)) := by
  have hS' := hS
  obtain ⟨η, hn, hst, hI, hF, hstart⟩ := hS'
  have hk := stateHolds_stepKnowledge hS he c.context.length ms (wholeOf G c.context entry.store node.expression)
  rcases h with hcopy | ⟨hc, effect, a0, hacc, hss⟩
  · exact .inl (.inl hcopy)
  · rcases hacc with hacc1 | ⟨images', hext, hacc2⟩
    · rcases hacc1 with hord | ⟨_, p, _, _, hpt, hres, _, _, _, hder, hstore, hK, hO⟩
      · exact .inl (.inr ⟨hc, effect, a0, .inl (.inl hord), hss⟩)
      · right
        obtain ⟨-, hs1⟩ := hss hsum
        obtain ⟨eff, hsel, hpoly⟩ := polyTree_selectedEffect_isPoly hpt
        have hkStep : HeapKnowledge.Holds st.stepK ε ρ s.h := by
          rw [hK]; split; exact hk.2; exact PromiseCalls.holds_withInts hk.2 hk.1
        refine ⟨hs1, hkStep, hO, ⟨p, eff, hder, hsel, hpoly⟩, fun hsafe => ?_⟩
        refine ⟨fun href hρ => ?_, fun k h' v s' hsteps hv ha hh hout => ?_, fun s' ha => stateHolds_throw hS w ha.1⟩
        · rw [hO]
          exact SafePostExc.weaken (fun h' v hq => ⟨hq, HeapExpressionRules.ordinaryOutput_holds hk.2 v h'⟩) (fun _ hq => ⟨hq, trivial⟩) (hsafe href hρ)
        · have hkv : NamesBelow entry I start st.result ∨ η st.result = v := by
            rcases resultOf_cases node.expression entry.names entry.store fresh with
              ⟨i, hi, hx, -⟩ | ⟨f, j, o, hi, ho, hy, -⟩ | ⟨hr1, -⟩
            · right; rw [hres]
              have hval : instantiate 0 ρ node.expression = ρ i := by rw [hi]; simp [instantiate]
              rw [hval] at hsteps
              have hi' : i < c.context.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hx).1 hwidth
              obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨_, List.getElem?_eq_getElem hi'⟩
              have hv0 : isVal (ρ i) = true := (meaning_value (he.2 i A hA)).1
              rw [PromiseCalls.steps_value hv0 hsteps]; exact (hn i _ hx).symm
            · right; rw [hres]
              obtain ⟨g, hg, hga, hgc, hgf, hgv⟩ := readName_some hy
              have hl : HeapLinks.Holds [g] η s.h := hst (.link g) (about_storeAll hg)
              have hval : instantiate 0 ρ node.expression = .readAt g.field (η g.cell) := by
                rw [hi, hgf, hgc, ← hn j o ho]; simp [instantiate]
              rw [hval] at hsteps; rw [← hgv]
              exact (link_read_value hl hga (fun _ _ hu => Reach.heap_isVal hu) hsteps hv).symm
            · left; rw [hres, hr1]; exact hnb
          rw [hstore]
          rw [hO] at hout
          exact stateHolds_pushed hn hI hF hstart ha.1 hkv (writing_spine w hn hkv hst (hh ▸ hout))
    · rcases hacc2 with hord | ⟨_, p, _, _, hpt, hres, _, _, _, hder, hstore, hK, hO⟩
      · exact .inl (.inr ⟨hc, effect, a0, .inr ⟨images', hext, .inl hord⟩, hss⟩)
      · right
        obtain ⟨-, hs1⟩ := hss hsum
        obtain ⟨eff, hsel, hpoly⟩ := polyTree_selectedEffect_isPoly hpt
        have hkStep : HeapKnowledge.Holds st.stepK ε ρ s.h := by
          rw [hK]; split; exact hk.2; exact PromiseCalls.holds_withInts hk.2 hk.1
        refine ⟨hs1, hkStep, hO, ⟨p, eff, hder, hsel, hpoly⟩, fun hsafe => ?_⟩
        refine ⟨fun href hρ => ?_, fun k h' v s' hsteps hv ha hh hout => ?_, fun s' ha => stateHolds_throw hS w ha.1⟩
        · rw [hO]
          exact SafePostExc.weaken (fun h' v hq => ⟨hq, HeapExpressionRules.ordinaryOutput_holds hk.2 v h'⟩) (fun _ hq => ⟨hq, trivial⟩) (hsafe href hρ)
        · have hkv : NamesBelow entry I start st.result ∨ η st.result = v := by
            rcases resultOf_cases node.expression entry.names entry.store fresh with
              ⟨i, hi, hx, -⟩ | ⟨f, j, o, hi, ho, hy, -⟩ | ⟨hr1, -⟩
            · right; rw [hres]
              have hval : instantiate 0 ρ node.expression = ρ i := by rw [hi]; simp [instantiate]
              rw [hval] at hsteps
              have hi' : i < c.context.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hx).1 hwidth
              obtain ⟨A, hA⟩ : ∃ A, c.context[i]? = some A := ⟨_, List.getElem?_eq_getElem hi'⟩
              have hv0 : isVal (ρ i) = true := (meaning_value (he.2 i A hA)).1
              rw [PromiseCalls.steps_value hv0 hsteps]; exact (hn i _ hx).symm
            · right; rw [hres]
              obtain ⟨g, hg, hga, hgc, hgf, hgv⟩ := readName_some hy
              have hl : HeapLinks.Holds [g] η s.h := hst (.link g) (about_storeAll hg)
              have hval : instantiate 0 ρ node.expression = .readAt g.field (η g.cell) := by
                rw [hi, hgf, hgc, ← hn j o ho]; simp [instantiate]
              rw [hval] at hsteps; rw [← hgv]
              exact (link_read_value hl hga (fun _ _ hu => Reach.heap_isVal hu) hsteps hv).symm
            · left; rw [hres, hr1]; exact hnb
          rw [hstore]
          rw [hO] at hout
          exact stateHolds_pushed hn hI hF hstart ha.1 hkv (writing_spine w hn hkv hst (hh ▸ hout))

end StepPolySplit

/-! ## Section 4: `checkCallInst_sound` (Rule **Inst**) -/

section CallInstSound
variable {ι : Type} [DecidableEq ι]

private theorem foldl_combineSpecs_ge_init (init : EffectSpec) (xs : List EffectSpec)
    (modLoc : Nat → Bool) (ρ : Env) (h : Heap) (loc : Nat) :
    (init.bnd modLoc ρ h loc).le ((xs.foldl combineSpecs init).bnd modLoc ρ h loc) = true := by
  induction xs generalizing init with
  | nil => exact Change.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact change_le_trans_poly (combineSpecs_bnd_ge_left init x modLoc ρ h loc) (ih (combineSpecs init x))

private theorem foldl_combineSpecs_ge_mem (init : EffectSpec) (xs : List EffectSpec)
    (modLoc : Nat → Bool) (ρ : Env) (h : Heap) (loc : Nat) {sp : EffectSpec} (hmem : sp ∈ xs) :
    (sp.bnd modLoc ρ h loc).le ((xs.foldl combineSpecs init).bnd modLoc ρ h loc) = true := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact change_le_trans_poly (combineSpecs_bnd_ge_right init sp modLoc ρ h loc)
        (foldl_combineSpecs_ge_init (combineSpecs init sp) rest modLoc ρ h loc)
    · exact ih (combineSpecs init x) hmem'

private theorem envOf_cap_slot {ar : Nat} {r_cb self : Val} {args_cb caps : List Val}
    {i : Nat} (hi : i < caps.length) :
    envOf (r_cb :: CallArguments.parameters ar args_cb ++ (caps ++ [self])) .nul (1 + ar + i) = caps[i] := by
  have hplen : (CallArguments.parameters ar args_cb).length = ar := by
    clear hi
    induction ar generalizing args_cb with
    | zero => rfl
    | succ ar' ih => cases args_cb <;> simp [CallArguments.parameters, ih]
  unfold envOf
  simp only [List.getD_eq_getElem?_getD, List.cons_append]
  rw [show 1 + ar + i = (ar + i) + 1 by omega]
  simp only [List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega)]
  have hsub : ar + i - (CallArguments.parameters ar args_cb).length = i := by omega
  rw [hsub, List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]

/-- `SafePostExcV` step runner: if `Steps k h t h' v` with `k < n` and `isVal v = true`,
extract the normal postcondition `Q` from `SafePostExcV`. -/
private theorem safePostExcV_run_post {Ξ T : Fam} {Q : WPost} {R : WExcV} :
    ∀ {n : Nat} {W : WorldT n} {h h' : Heap} {t v : Tm} {k : Nat},
      SafePostExcV Ξ T Q R n W h t →
      Steps k h t h' v → k < n → isVal v = true →
      ∃ (m : Nat) (U : WorldT m), Q m U h' v := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ hk _; omega
  | succ n' ih =>
    intro W h h' t v k hsafe hsteps hk hv
    obtain ⟨_, hs⟩ := hsafe
    cases hsteps with
    | refl =>
      rcases hs with (⟨_, _, hQ⟩ | ⟨e, hra, _, _, _⟩) | ⟨_, _, _, _, _, st, _, _⟩
      · exact ⟨n' + 1, W, hQ⟩
      · exact absurd hv (by rw [raises_not_val hra]; decide)
      · exact absurd st (value_no_step hv)
    | next st hrest =>
      rcases hs with (⟨hvt, _, _⟩ | ⟨e, hra, _, _, _⟩) | ⟨U, h₁, t₁, _, _, st', _, hs'⟩
      · exact absurd st (value_no_step hvt)
      · exact absurd st (raises_no_step hra)
      · obtain ⟨rfl, rfl⟩ := Step_det st st'
        exact ih hs' hrest (by omega) hv

/-- Bundle of enclosing `SelfPoly` assumptions active during a polymorphic HOF run. -/
private structure SelfPolyCtx {k₀ : Nat} (G : NormalGraph ι) (W₀ : WorldT k₀) (h₀ : Heap)
    (inputs : List (Ty ι)) (L : List Tm) (d : Tm) (sp : PolyCalls.SelfPoly) where
  hownNh : PolyCalls.specReadsNoHeap sp.pe.own = true
  cbSigs : Nat → Fam × ArgFam
  hcbSigs : ∀ p ∈ sp.cbEntrySlots,
    cbSigOf G (meaning G) (inputs.getD p.2 []) (cbSigs p.2).1 (cbSigs p.2).2
  I_outer : Nat → Val → List Val → Heap → Heap → Prop
  hanch : ∀ p ∈ sp.cbEntrySlots, CallEffects.Anchored (I_outer p.1) (envOf L d p.2)
  hbound : ∀ idx B, sp.pe.bounds[idx]? = some B →
    ∀ r_c args_c h₁ h₂,
      CallEffects.Interleaved sp.pe.own I_outer sp.pe.bounds.length (isConfined W₀)
        (Target.selfCallEnv sp.receiverless L d) h₀ h₁
        (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) →
      B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h₁ →
      I_outer idx r_c args_c h₁ h₂ →
      B.Holds (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₁ h₂
  hcbOk : ∀ p ∈ sp.cbEntrySlots,
    let cb := envOf L d p.2
    cb ≠ .undef → cb ≠ .nul →
    ∀ (m : Nat) (hm : m < k₀) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W₀) V →
      WorldAdm V → ∀ (h₁ : Heap), HeapOk m V h₁ → RefsOk V cb →
        CallEffects.Interleaved sp.pe.own I_outer sp.pe.bounds.length (isConfined W₀)
          (Target.selfCallEnv sp.receiverless L d) h₀ h₁
          (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) →
        (∀ B, sp.pe.bounds[p.1]? = some B →
          B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h₁) →
        ∀ r_c, isVal r_c = true → (cbSigs p.2).1 m V r_c → RefsOk V r_c →
        ∀ args_c, CallArguments.Values args_c → (∀ a ∈ args_c, RefsOk V a) →
          (cbSigs p.2).2 m V args_c →
          ∃ res_c, CallArguments.Invoke ⟨cb, r_c, args_c⟩ res_c ∧
            SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
              (fun _ _ h₂ _ => I_outer p.1 r_c args_c h₁ h₂)
              (fun _ _ _ _ => True) m V h₁ res_c

/-- Bundle of enclosing `SelfPoly` runtime state at a visited CFG node `l`. -/
private structure SelfPolyState {k₀ : Nat} {G : NormalGraph ι} {W₀ : WorldT k₀} {h₀ : Heap}
    {inputs : List (Ty ι)} {L : List Tm} {d : Tm} {sp : PolyCalls.SelfPoly}
    (ctx : SelfPolyCtx G W₀ h₀ inputs L d sp) (l : Nat) (ρ : Env) (h : Heap)
    (Priv : Nat → Prop) : Type where
  links : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ
  owned : Nat → Prop
  ownedGe : ∀ loc, owned loc → h₀.length ≤ loc
  ownedLt : ∀ loc, owned loc → loc < h.length
  privSub : ∀ loc, Priv loc → owned loc
  beforeCb : sp.isBeforeCb l = true → sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
    ∀ loc, h₀.length ≤ loc → loc < h.length → owned loc
  interleaved : CallEffects.InterleavedAt sp.pe.own ctx.I_outer sp.pe.bounds.length
    (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀
    (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) owned h
  boundsSame : ∀ B ∈ sp.pe.bounds,
    B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h

/-- Extract the elementwise correspondence from `xs.zipIdx.mapM f = some ys`. -/
private theorem list_zipIdx_mapM_getElem? {α β : Type} {f : α × Nat → Option β}
    {xs : List α} {ys : List β} (h : xs.zipIdx.mapM f = some ys) :
    ys.length = xs.length ∧
    ∀ k x, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f (x, k) = some y := by
  have hgen : ∀ (n : Nat) (xs : List α) (ys : List β),
      (xs.zipIdx n).mapM f = some ys →
      ys.length = xs.length ∧
      ∀ k x, xs[k]? = some x → ∃ y, ys[k]? = some y ∧ f (x, n + k) = some y := by
    intro n xs
    induction xs generalizing n with
    | nil =>
      intro ys hy
      simp only [List.zipIdx_nil, List.mapM_nil, Option.pure_def, Option.some.injEq] at hy
      subst hy; exact ⟨rfl, fun k _ hk => by simp at hk⟩
    | cons a rest ih =>
      intro ys hy
      simp only [List.zipIdx_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hy
      obtain ⟨b, hb, rest', hrest', rfl⟩ := hy
      obtain ⟨hlen, hall⟩ := ih (n + 1) rest' hrest'
      refine ⟨by simp [hlen], fun k x hk => ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact ⟨b, rfl, by simpa using hb⟩
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk ⊢
        obtain ⟨y, hy', hfy⟩ := hall k' x hk
        exact ⟨y, hy', by rwa [show n + (k' + 1) = n + 1 + k' by omega]⟩
  simpa using hgen 0 xs ys h

/-- Helper: `h₂` preserves `B_j.Same` for all `B_j ∈ sp.pe.bounds` given `specPreservesSame totalSpec B_jAt`
and `totalSpec.Holds modLoc ρ s.h h₂` where `modLoc` agrees with `isConfined W₀` below `h₀.length`. -/
private theorem boundsSame_of_totalSpec_mod {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {l : Nat}
    {totalSpec : EffectSpec} {modLoc : Nat → Bool} {h₀ : Heap} {s : IndexedHeap} {h₂ : Heap} {ρ : Env}
    (hρ : RootsOk s.W ρ)
    (hroles : ∀ loc, loc < h₀.length → roleAt s.W loc = roleAt W₀ loc)
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h)
    (hsame01 : ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ s.h)
    (hpres : sp.pe.bounds.all (fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => (conf.at l).publicSlots.contains x)) = true)
    (hmodEq : ∀ loc, loc < h₀.length → modLoc loc = isConfined W₀ loc)
    (hstep : totalSpec.Holds modLoc ρ s.h h₂) :
    ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h₂ := by
  intro B hB
  have h1 := List.all_eq_true.mp hpres B hB
  rcases Bool.or_eq_true_iff.mp h1 with hnh | hmp
  · exact effectSpec_same_of_noHeap hnh (isConfined W₀) _ (Nat.le_trans (hsame01 B hB).1 hstep.1)
  · cases hm : mapEffectSpec (selfNodeSlot sp l) B with
    | none => rw [hm] at hmp; cases hmp
    | some B_at =>
      rw [hm] at hmp
      have hsame01_at : B_at.Same modLoc ρ h₀ s.h := by
        refine ⟨(hsame01 B hB).1, fun loc hlt => ?_⟩
        rw [mapEffectSpec_bnd hm (fun _ _ hs => selfNodeSlot_env hln hs),
            mapEffectSpec_bnd hm (fun _ _ hs => selfNodeSlot_env hln hs),
            effectSpec_bnd_modLoc_congr (hmodEq loc hlt),
            effectSpec_bnd_modLoc_congr (hmodEq loc hlt)]
        exact (hsame01 B hB).2 loc hlt
      have hpub_mod : ∀ y acc loc, (conf.at l).publicSlots.contains y = true →
          reachMem acc ρ s.h y loc = true → modLoc loc = false := by
        intro y acc loc hpy hrm
        have hym : y ∈ (conf.at l).publicSlots := List.contains_iff_mem.mp hpy
        have hne : (conf.at l).publicSlots ≠ [] := fun he => by rw [he] at hym; cases hym
        obtain ⟨hcl, hdir⟩ := hold.1 hne
        have hop := ModuleOwnership.oldPublic_reachMem hcl (hdir y hym) hrm
        have hnc := ModuleOwnership.oldPublic_not_isConfined hroles hop
        rw [isConfined_of_roles_eq hroles hop.1] at hnc
        rw [hmodEq loc hop.1]; exact hnc
      have hsame02_at := specPreservesSame_sound s.ok hρ hpub_mod hmp hsame01_at hstep
      refine ⟨hsame02_at.1, fun loc hlt => ?_⟩
      have h2 := hsame02_at.2 loc hlt
      rw [mapEffectSpec_bnd hm (fun _ _ hs => selfNodeSlot_env hln hs),
          mapEffectSpec_bnd hm (fun _ _ hs => selfNodeSlot_env hln hs),
          effectSpec_bnd_modLoc_congr (hmodEq loc hlt),
          effectSpec_bnd_modLoc_congr (hmodEq loc hlt)] at h2
      exact h2

/-- Helper: `h₂` preserves `B_j.Same` for all `B_j ∈ sp.pe.bounds` given `specPreservesSame totalSpec B_jAt`
and `totalSpec.Holds (isConfined s.W) ρ s.h h₂`. -/
private theorem boundsSame_of_totalSpec {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {l : Nat}
    {totalSpec : EffectSpec} {h₀ : Heap} {s : IndexedHeap} {h₂ : Heap} {ρ : Env}
    (hρ : RootsOk s.W ρ)
    (hroles : ∀ loc, loc < h₀.length → roleAt s.W loc = roleAt W₀ loc)
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h)
    (hsame01 : ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ s.h)
    (hpres : sp.pe.bounds.all (fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => (conf.at l).publicSlots.contains x)) = true)
    (hstep : totalSpec.Holds (isConfined s.W) ρ s.h h₂) :
    ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h₂ :=
  boundsSame_of_totalSpec_mod hρ hroles hln hold hsame01 hpres
    (fun _ hlt => isConfined_of_roles_eq hroles hlt) hstep

/-- Soundness of `specOnlyPublicOrPriv`: when every non-`.keep` entry of `sp`
is either `Priv_conf`-owned or rooted at a `publicSlots` slot, and `sp` embeds
into `ownOuter` (with `hPcov` for `PrivE`), every location `m` outside
`PrivE ∨ owned_a` has `sp.bnd modLoc ρ h_a m = .keep`. -/
private theorem specOnlyPublicOrPriv_keep {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap}
    {s : IndexedHeap} {conf : LocalConfinement.Table} {l : Nat} {ρ : Env}
    {sp ownOuter : EffectSpec} {Priv_conf owned_a PrivE : Nat → Prop}
    {entryPub : Nat → Bool}
    (hof : OwnedFields ρ (conf.at l).owned Priv_conf)
    (hoa : OwnedArrays s.h ρ (conf.at l).ownedArr Priv_conf)
    (hpriv_sub : ∀ m, Priv_conf m → owned_a m)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ s.h)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (honly : PolyCalls.specOnlyPublicOrPriv (conf.at l) sp entryPub = true)
    (hle : ∀ m, m < h₀.length → (sp.bnd (isConfined s.W) ρ s.h m).le (ownOuter.bnd (isConfined W₀) ρ h₀ m) = true)
    (hPcov : ∀ m, m < h₀.length → ¬ PrivE m → isConfined W₀ m = false → ownOuter.bnd (isConfined W₀) ρ h₀ m = .keep)
    {modLoc : Nat → Bool} {h_a : Heap}
    (hnh : PolyCalls.specReadsNoHeap sp = true ∨ h_a = s.h)
    {m : Nat} (hnpE : ¬ PrivE m) (hnoa : ¬ owned_a m)
    (hentryPub : ∀ x, entryPub x = true → ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x) := by intro _ h; cases h) :
    sp.bnd modLoc ρ h_a m = .keep := by
  simp only [PolyCalls.specOnlyPublicOrPriv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at honly
  obtain ⟨hdflt, hall⟩ := honly
  have hall_k : ∀ c ∈ sp.cov modLoc ρ h_a m, c = .keep := by
    intro c hc
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
    rcases hall (R, c') hmem with (rfl | hp) | hpub
    · rfl
    · have hRm_s : R.mem (isConfined s.W) ρ s.h m = true := by
        cases R with
        | modState => simp [PolyCalls.isPrivOwnedRegion] at hp
        | reach _ _ => simp [PolyCalls.isPrivOwnedRegion] at hp
        | base r =>
          rcases hnh with hnh_s | rfl
          · have hnh_R : regionReadsNoHeap (.base r) = true :=
              List.all_eq_true.mp hnh_s (.base r, c') hmem
            rw [← regionMem_of_noHeap hnh_R (isConfined s.W) ρ s.h h_a m]; exact hRm
          · exact hRm
      exact absurd (hpriv_sub m (PolyCalls.privOwnedRegion_mem_priv hof hoa hp hRm_s)) hnoa
    · cases hrt : PolyCalls.effectRegionRoot R with
      | none => rw [hrt] at hpub; cases hpub
      | some x =>
        rw [hrt] at hpub
        have hRm_s : R.mem (isConfined s.W) ρ s.h m = true := by
          cases R with
          | modState => cases hrt
          | base r =>
            rcases hnh with hnh_s | rfl
            · have hnh_R : regionReadsNoHeap (.base r) = true :=
                List.all_eq_true.mp hnh_s (.base r, c') hmem
              rw [← regionMem_of_noHeap hnh_R (isConfined s.W) ρ s.h h_a m]; exact hRm
            · exact hRm
          | reach y acc =>
            rcases hnh with hnh_s | rfl
            · have hnh_R : regionReadsNoHeap (.reach y acc) = true :=
                List.all_eq_true.mp hnh_s (.reach y acc, c') hmem
              simp [regionReadsNoHeap] at hnh_R
            · exact hRm
        have hop : ModuleOwnership.OldPublic W₀ h₀ m := by
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hpub
          rcases hpub with hpub_slot | ⟨hRnh, hep⟩
          · have hx_mem : x ∈ (conf.at l).publicSlots := List.contains_iff_mem.mp hpub_slot
            have hne : (conf.at l).publicSlots ≠ [] := fun he => by rw [he] at hx_mem; cases hx_mem
            obtain ⟨hocl, hox⟩ := hold.1 hne
            cases R with
            | base r => exact ModuleOwnership.oldPublic_region_mem hocl (hox x hx_mem) r hrt hRm_s
            | reach y acc =>
              simp only [PolyCalls.effectRegionRoot, Option.some.injEq] at hrt; subst hrt
              exact ModuleOwnership.oldPublic_reachMem hocl (hox y hx_mem) hRm_s
            | modState => cases hrt
          · exact PolyCalls.directOldPublic_noHeap_mem hRnh hrt (hentryPub x hep) hRm_s
        have hlt0 : m < h₀.length := hop.1
        have hnc0 : isConfined W₀ m = false := by
          have := ModuleOwnership.oldPublic_not_isConfined hroles hop
          rwa [isConfined_of_roles_eq hroles hlt0] at this
        have hko := hPcov m hlt0 hnpE hnc0
        have hle_m := hle m hlt0
        rw [hko] at hle_m
        have hsp_k : sp.bnd (isConfined s.W) ρ s.h m = .keep := by
          cases hb : sp.bnd (isConfined s.W) ρ s.h m <;> simp [hb, Change.le, Change.rank] at hle_m ⊢
        have hc_in : c' ∈ sp.cov (isConfined s.W) ρ s.h m :=
          List.mem_map.mpr ⟨(R, c'), List.mem_filter.mpr ⟨hmem, hRm_s⟩, rfl⟩
        cases hcv : sp.cov (isConfined s.W) ρ s.h m with
        | nil => rw [hcv] at hc_in; cases hc_in
        | cons d ds =>
          have hle_c : c'.le (CallEffects.maxChanges (d :: ds)) = true :=
            le_maxChanges_of_mem_poly (by rwa [← hcv])
          have hm_k : CallEffects.maxChanges (d :: ds) = .keep := by
            simpa [EffectSpec.bnd, hcv] using hsp_k
          rw [hm_k] at hle_c
          cases c' <;> simp [Change.le, Change.rank] at hle_c ⊢
  unfold EffectSpec.bnd
  cases hcs : sp.cov modLoc ρ h_a m with
  | nil => exact hdflt
  | cons d ds => exact maxChanges_eq_keep_of_all (fun x hx => hall_k x (by rw [hcs]; exact hx))

/-- Helper: `checkOwnEmbed` + `fnSlot` capture link yields `hnoLeak_emb` for
`InterleavedAt.embed` with `noLeak₂ P := CallEffects.NoPrivRef P (ρ fnSlot)`. -/
private theorem hnoLeak_emb_of_capture {k₀ nEntry : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {l fnSlot : Nat} {ownInner ownOuter : EffectSpec}
    {h₀ : Heap} {s : IndexedHeap} {ρ : Env} {owned₁ : Nat → Prop}
    (hok₀ : HeapOk k₀ W₀ h₀) (hρ₀ : RootsOk W₀ (envOf L d))
    (hroles : ∀ loc, loc < h₀.length → roleAt s.W loc = roleAt W₀ loc)
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ)
    (howned_ge : ∀ loc, owned₁ loc → h₀.length ≤ loc)
    (hfn_cap : (sp.links.at l).links.any (fun (x, op) => x == fnSlot && PolyCalls.isOwnCaptureSlot sp nEntry op) = true)
    (hown_le : ∀ loc, loc < h₀.length →
      (ownInner.bnd (isConfined s.W) ρ s.h loc).le
        (ownOuter.bnd (isConfined W₀) ρ h₀ loc) = true)
    (hown_keep : ∀ loc, h₀.length ≤ loc → loc < s.h.length → ¬ owned₁ loc →
      ownInner.bnd (isConfined s.W) ρ s.h loc = .keep) :
    ∀ (Priv Extra : Nat → Prop),
      (∀ loc, Priv loc → loc < h₀.length) →
      (∀ loc, Extra loc → h₀.length ≤ loc) →
      (∀ loc, loc < h₀.length → ¬ Priv loc → isConfined W₀ loc = false →
        ownOuter.bnd (isConfined W₀) ρ h₀ loc = .keep) →
      (∀ j, PolyCalls.isOwnCaptureSlot sp nEntry j = true → CallEffects.NoPrivRef Priv (envOf L d j)) →
      CallEffects.NoPrivRef (fun loc => Priv loc ∨ ((owned₁ loc ∨ Extra loc) ∧ loc < s.h.length)) (ρ fnSlot) ∧
      (∀ loc, loc < s.h.length → ¬ (Priv loc ∨ ((owned₁ loc ∨ Extra loc) ∧ loc < s.h.length)) →
        isConfined s.W loc = false → ownInner.bnd (isConfined s.W) ρ s.h loc = .keep) := by
  intro Priv Extra _ hEge hPcov hnl1
  obtain ⟨⟨s', op⟩, hmem, hcond⟩ := List.any_eq_true.mp hfn_cap
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨rfl, hop_own⟩ := hcond
  have hfn_eq : ρ s' = envOf L d op := hln.1 s' op hmem
  constructor
  · rw [hfn_eq]
    refine noPrivRef_mono (Q := fun loc => Priv loc ∨ h₀.length ≤ loc) (fun loc hl => ?_)
      (noPrivRef_union (hnl1 op hop_own) (refsOk_noPrivRef_ge hok₀ (hρ₀ op) (fun _ h => h)))
    rcases hl with hp | ⟨ho | he, _⟩
    · exact .inl hp
    · exact .inr (howned_ge loc ho)
    · exact .inr (hEge loc he)
  · intro loc hlt1 hnp hnc
    by_cases hlt0 : loc < h₀.length
    · have hnc0 : isConfined W₀ loc = false := by
        rw [← isConfined_of_roles_eq hroles hlt0]; exact hnc
      have hko := hPcov loc hlt0 (fun h => hnp (.inl h)) hnc0
      have hle := hown_le loc hlt0
      rw [hko] at hle
      cases hb : ownInner.bnd (isConfined s.W) ρ s.h loc <;> simp [hb, Change.le, Change.rank] at hle ⊢
    · exact hown_keep loc (Nat.le_of_not_lt hlt0) hlt1 (fun h => hnp (.inr ⟨.inl h, hlt1⟩))

/-- If every entry of a well-formed `EffectSpec` is `.keep` on a heap-independent or
`reach` region, then any step satisfying `B.Holds` preserves `B.Same`. -/
private theorem stripPrivKeep_bnd_of_not_priv {nc : LocalConfinement.NodeConf} {B : EffectSpec}
    {modLoc : Nat → Bool} {ρ : Env} {h_s h_x : Heap} {Priv : Nat → Prop} {loc : Nat}
    (hof : Confinement.OwnedFields ρ nc.owned Priv)
    (hoa : Confinement.OwnedArrays h_s ρ nc.ownedArr Priv)
    (hnp : ¬ Priv loc) :
    (PolyCalls.stripPrivKeep nc B).bnd modLoc ρ h_x loc = B.bnd modLoc ρ h_x loc := by
  unfold EffectSpec.bnd; congr 1
  simp only [EffectSpec.cov, PolyCalls.stripPrivKeep]; congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro ⟨R, ch⟩ _
  cases hrm : R.mem modLoc ρ h_x loc with
  | false => simp
  | true =>
    simp only [Bool.true_and, Bool.not_eq_true']
    cases hnh : PolyCalls.regionReadsNoHeap R with
    | false => simp
    | true =>
      cases hpr : PolyCalls.isPrivOwnedRegion nc.owned nc.ownedArr R with
      | false => simp
      | true =>
        have hrm_s : R.mem modLoc ρ h_s loc = true := by
          rw [← regionMem_of_noHeap hnh modLoc ρ h_s h_x loc]; exact hrm
        exact absurd (PolyCalls.privOwnedRegion_mem_priv hof hoa hpr hrm_s) hnp

private theorem same_of_holds_allKeep {n : Nat} {W : WorldT n} {B : EffectSpec}
    {modLoc : Nat → Bool} {ρ : Env} {h₁ h₂ : Heap} {P : Nat → Prop}
    (hok₁ : HeapOk n W h₁) (hρ₁ : RootsOk W ρ)
    (hwf : B.wf = true)
    (hall : B.entries.all (fun (R, c) =>
      c == .keep && (regionReadsNoHeap R || match R with | .reach _ _ => true | _ => false)) = true)
    (hP : ∀ x acc c, (.reach x acc, c) ∈ B.entries → ∀ m, CallEffects.reachMem acc ρ h₁ x m = true → P m)
    (hlen : h₁.length ≤ h₂.length)
    (hholds : ∀ m v, P m → h₁[m]? = some v → ∃ v', h₂[m]? = some v' ∧ (B.bnd modLoc ρ h₁ m).Holds h₁.length v v') :
    B.Same modLoc ρ h₁ h₂ := by
  have hall' := List.all_eq_true.mp hall
  have hwf' := List.all_eq_true.mp hwf
  refine ⟨hlen, fun l _ => ?_⟩
  unfold EffectSpec.bnd; congr 1
  simp only [EffectSpec.cov]; congr 1
  apply List.filter_congr
  intro ⟨R, c⟩ hmem
  have h1 := hall' (R, c) hmem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1.2 with hnh | hrc
  · exact regionMem_of_noHeap hnh modLoc ρ h₁ h₂ l
  · cases R with
    | reach x acc =>
      have hwf_acc : CallEffects.AccPath.prefixClosed acc = true := by
        simpa [EffectRegion.wf] using hwf' (.reach x acc, c) hmem
      have hkeep : ∀ m, CallEffects.reachMem acc ρ h₁ x m = true → h₂[m]? = h₁[m]? := by
        intro m hm
        have hltm : m < h₁.length := CallEffects.reachMem_lt_length hok₁ hρ₁ hwf_acc hm
        obtain ⟨v, hv⟩ : ∃ v, h₁[m]? = some v := ⟨h₁[m], List.getElem?_eq_getElem hltm⟩
        have hmem_cov : c ∈ B.cov modLoc ρ h₁ m := by
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter]
          exact ⟨(.reach x acc, c), ⟨hmem, hm⟩, rfl⟩
        have hall_k : ∀ c' ∈ B.cov modLoc ρ h₁ m, c' = .keep := by
          intro c' hc'
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc'
          obtain ⟨⟨R', c''⟩, ⟨hmem', _⟩, rfl⟩ := hc'
          have h' := hall' (R', c'') hmem'
          simp only [Bool.and_eq_true, beq_iff_eq] at h'
          exact h'.1
        have hbnd : B.bnd modLoc ρ h₁ m = .keep := by
          unfold EffectSpec.bnd
          cases hcv : B.cov modLoc ρ h₁ m with
          | nil => rw [hcv] at hmem_cov; cases hmem_cov
          | cons hd tl =>
            exact maxChanges_eq_keep_of_all (fun y hy => hall_k y (by rw [hcv]; exact hy))
        obtain ⟨v', hv', hch⟩ := hholds m v (hP x acc c hmem m hm) hv
        rw [hbnd] at hch
        simp only [Change.Holds] at hch
        rw [hv', hv, hch]
      exact CallEffects.reachMem_stable hwf_acc hkeep l
    | _ => simp at hrc

/-- `checkForwardBound` soundness on bounds at ANY heap `h₁` (using `hof`/`hoa` at `h_s`):
when `checkForwardBound ... B_outer B_inner = true`, every location `m` with
`freshOwnedSlots.isEmpty = true ∨ ¬ Priv m` satisfies
`(B_outer.bnd modLoc₀ ρ h₁ m).le (B_inner.bnd modLoc₁ ρ h₁ m) = true`. -/
private theorem checkForwardBound_bnd {G : NormalGraph ι} {cbParamTy : Ty ι} {cbSlot width : Nat}
    {nc : LocalConfinement.NodeConf} {freshOwnedSlots : List Nat}
    {B_outer B_inner : EffectSpec} {h_s h₁ : Heap} {ρ : Env}
    {modLoc₀ modLoc₁ : Nat → Bool} {Priv : Nat → Prop}
    (hchk : checkForwardBound G cbParamTy cbSlot width nc freshOwnedSlots B_outer B_inner = true)
    (hof : OwnedFields ρ nc.owned Priv)
    (hoa : OwnedArrays h_s ρ nc.ownedArr Priv)
    {m : Nat} (hnp : freshOwnedSlots.isEmpty = true ∨ ¬ Priv m) :
    (B_outer.bnd modLoc₀ ρ h₁ m).le (B_inner.bnd modLoc₁ ρ h₁ m) = true := by
  simp only [checkForwardBound, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hchk
  obtain ⟨⟨⟨_, _⟩, ⟨hnoMod_out, hnoMod_in⟩⟩, hbndOk⟩ := hchk
  have hmod_R : ∀ (B : EffectSpec), B.entries.any (fun (R, _) => R == .modState) = false →
      ∀ (R : EffectRegion) (c : Change), (R, c) ∈ B.entries →
        R.mem modLoc₁ ρ h₁ m = R.mem modLoc₀ ρ h₁ m := by
    intro B hno R c hmem
    cases R with
    | modState =>
      have : B.entries.any (fun (R, _) => R == .modState) = true :=
        List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
      rw [this] at hno; cases hno
    | _ => rfl
  rcases hbndOk with heq | hb1
  · subst heq
    have hcov : B_inner.cov modLoc₁ ρ h₁ m = B_inner.cov modLoc₀ ρ h₁ m := by
      simp only [EffectSpec.cov]; congr 1
      apply List.filter_congr; intro ⟨R, c⟩ hmem; exact hmod_R B_inner hnoMod_in R c hmem
    simp only [EffectSpec.bnd, hcov]; exact Change.le_refl _
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem, Bool.not_eq_true'] at hb1
    obtain ⟨⟨⟨_, hd_in⟩, hall_out⟩, hall_in⟩ := hb1
    have h_all_out_k : ∀ p ∈ B_outer.entries, p.2 = .keep := hall_out
    have h_all_in_k : ∀ p ∈ B_inner.entries, p.2 = .keep := fun p hp => (hall_in p hp).1
    have hmax_keep : ∀ (a : Change) (xs : List Change), (∀ x ∈ a :: xs, x = .keep) → maxChanges (a :: xs) = .keep := by
      intro a xs; induction xs generalizing a with
      | nil => intro ha; change Change.max a .keep = .keep; rw [ha a (by simp)]; rfl
      | cons b ys ih =>
        intro ha
        have ha1 := ha a (by simp)
        have hys := ih b (fun x hx => ha x (by simp [hx]))
        change Change.max a (maxChanges (b :: ys)) = .keep
        rw [ha1, hys]; rfl
    have hsub_to_out : ∀ R', (R', .keep) ∈ B_outer.entries → R'.mem modLoc₀ ρ h₁ m = true →
        B_outer.bnd modLoc₀ ρ h₁ m = .keep := by
      intro R' hR'm hR'mem
      unfold EffectSpec.bnd
      have hkm : Change.keep ∈ B_outer.cov modLoc₀ ρ h₁ m :=
        List.mem_map.mpr ⟨(R', .keep), List.mem_filter.mpr ⟨hR'm, hR'mem⟩, rfl⟩
      cases hc : B_outer.cov modLoc₀ ρ h₁ m with
      | nil => rw [hc] at hkm; cases hkm
      | cons c cs =>
        exact hmax_keep c cs fun x hx => by
          rw [← hc] at hx
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hx
          obtain ⟨p, ⟨hpm, _⟩, rfl⟩ := hx; exact h_all_out_k p hpm
    cases hc : B_inner.cov modLoc₁ ρ h₁ m with
    | nil =>
      have hbin : B_inner.bnd modLoc₁ ρ h₁ m = .any := by
        simp only [EffectSpec.bnd, hc, hd_in]
      rw [hbin]
      cases B_outer.bnd modLoc₀ ρ h₁ m <;> rfl
    | cons c cs =>
      have hkin : B_inner.bnd modLoc₁ ρ h₁ m = .keep := by
        simp only [EffectSpec.bnd, hc]
        exact hmax_keep c cs fun x hx => by
          rw [← hc] at hx
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hx
          obtain ⟨p, ⟨hpm, _⟩, rfl⟩ := hx; exact h_all_in_k p hpm
      have hcm : c ∈ B_inner.cov modLoc₁ ρ h₁ m := by rw [hc]; simp
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hcm
      obtain ⟨⟨R, c'⟩, ⟨hRmem, hRm⟩, hc_eq⟩ := hcm
      subst hc_eq
      have hck := h_all_in_k (R, c') hRmem; subst hck
      have hOutKeep : B_outer.bnd modLoc₀ ρ h₁ m = .keep := by
        rcases (hall_in (R, .keep) hRmem).2 with hR_in_out | ⟨⟨hne, hnh⟩, hR_priv⟩
        · exact hsub_to_out R hR_in_out (by rw [← hmod_R B_outer hnoMod_out R .keep hR_in_out]; exact hRm)
        · rcases hnp with hemp | hnp'
          · rw [hemp] at hne; cases hne
          · have hRm_s : R.mem modLoc₁ ρ h_s m = true := by
              rw [← regionMem_of_noHeap hnh modLoc₁ ρ h_s h₁ m]; exact hRm
            exact absurd (PolyCalls.privOwnedRegion_mem_priv hof hoa hR_priv hRm_s) hnp'
      rw [hOutKeep, hkin]; rfl

/-- Helper: `B.Holds` transfers across `mapEffectSpec` when environments agree. -/
private theorem mapEffectSpec_holds_iff {f : Nat → Option Nat} {sp sp' : EffectSpec}
    {modLoc : Nat → Bool} {ρ ρ' : Env} {h₁ h₂ : Heap}
    (hmap : mapEffectSpec f sp = some sp')
    (henv : ∀ pos s, f pos = some s → ρ' s = ρ pos) :
    sp'.Holds modLoc ρ' h₁ h₂ ↔ sp.Holds modLoc ρ h₁ h₂ := by
  constructor <;> intro ⟨hlen, hbody⟩ <;> refine ⟨hlen, fun l v hv => ?_⟩
  · obtain ⟨v', hv', hch⟩ := hbody l v hv
    rw [mapEffectSpec_bnd hmap henv] at hch
    exact ⟨v', hv', hch⟩
  · obtain ⟨v', hv', hch⟩ := hbody l v hv
    rw [← mapEffectSpec_bnd hmap henv] at hch
    exact ⟨v', hv', hch⟩

/-- Helper: `B.Same` transfers across `mapEffectSpec` when environments agree. -/
private theorem mapEffectSpec_same_iff {f : Nat → Option Nat} {sp sp' : EffectSpec}
    {modLoc : Nat → Bool} {ρ ρ' : Env} {h₀ h₁ : Heap}
    (hmap : mapEffectSpec f sp = some sp')
    (henv : ∀ pos s, f pos = some s → ρ' s = ρ pos) :
    sp'.Same modLoc ρ' h₀ h₁ ↔ sp.Same modLoc ρ h₀ h₁ := by
  constructor <;> intro ⟨hlen, hbody⟩ <;> refine ⟨hlen, fun l hlt => ?_⟩
  · have h := hbody l hlt
    rw [mapEffectSpec_bnd hmap henv, mapEffectSpec_bnd hmap henv] at h; exact h
  · rw [mapEffectSpec_bnd hmap henv, mapEffectSpec_bnd hmap henv]; exact hbody l hlt

/-- Helper: `mapEffectSpec` preserves `dflt` and `hasModState` (both directions). -/
private theorem mapEffectSpec_dflt_hasModState_iff {f : Nat → Option Nat} {own own' : EffectSpec}
    (hmap : mapEffectSpec f own = some own') :
    own'.dflt = own.dflt ∧ own'.hasModState = own.hasModState := by
  unfold mapEffectSpec at hmap
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmap
  obtain ⟨es, hes, rfl⟩ := hmap
  refine ⟨rfl, ?_⟩
  have hgen : ∀ (xs ys : List (EffectRegion × Change)),
      xs.mapM (fun x => (mapEffectRegion f x.1).bind fun r' => some (r', x.2)) = some ys →
      ys.any (fun p => p.1 == .modState && p.2 != .keep) =
      xs.any (fun p => p.1 == .modState && p.2 != .keep) := by
    intro xs; induction xs with
    | nil => intro ys hys; cases hys; rfl
    | cons hd tl ih =>
      intro ys hys
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hys
      obtain ⟨_, ⟨R', hR', rfl⟩, rest, hrest, rfl⟩ := hys
      have hR_iff : (R' == EffectRegion.modState) = (hd.1 == EffectRegion.modState) := by
        cases h1 : hd.1 with
        | modState => rw [h1] at hR'; simp [mapEffectRegion] at hR'; subst hR'; rfl
        | base r =>
          rw [h1] at hR'; simp only [mapEffectRegion, Option.map_eq_some_iff] at hR'
          obtain ⟨_, _, rfl⟩ := hR'; rfl
        | reach x acc =>
          rw [h1] at hR'; simp only [mapEffectRegion, Option.map_eq_some_iff] at hR'
          obtain ⟨_, _, rfl⟩ := hR'; rfl
      simp only [List.any_cons, hR_iff, ih rest hrest]
  exact hgen own.entries es hes

/-- Helper: `InterleavedAt` transfers `own` across `mapEffectSpec` when environments agree. -/
private theorem interleavedAt_mapOwn {f : Nat → Option Nat} {own own' : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : Nat → Bool} {ρ ρ' : Env} {h₀ h : Heap}
    {noLeak₁ noLeak₂ : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hmap : mapEffectSpec f own = some own')
    (henv : ∀ pos s, f pos = some s → ρ' s = ρ pos)
    (hnl : ∀ P, noLeak₂ P → noLeak₁ P)
    (hint : CallEffects.InterleavedAt own I nVars modLoc ρ h₀ noLeak₁ owned h) :
    CallEffects.InterleavedAt own' I nVars modLoc ρ' h₀ noLeak₂ owned h := by
  have ⟨hd_eq, hm_eq⟩ := mapEffectSpec_dflt_hasModState_iff hmap
  induction hint with
  | refl => exact .refl
  | ownStep _ hown ih =>
    obtain ⟨hsc, hlen, hmod, hkeep, hmono, hnew, hdef, hcl_own⟩ := hown
    refine .ownStep ih ⟨hsc, hlen, ?_, ?_, hmono, hnew, ?_, ?_⟩
    · intro l v hlt hv
      obtain ⟨v', hv', hch⟩ := hmod l v hlt hv
      rw [← mapEffectSpec_bnd hmap henv] at hch
      exact ⟨v', hv', hch⟩
    · intro l hlt hk hd' hm' hno
      exact hkeep l hlt (fun hlt0 => by rw [← mapEffectSpec_bnd hmap henv]; exact hk hlt0)
        (hd_eq.symm.trans hd') (hm_eq.symm.trans hm') hno
    · intro hd' hm'
      exact hdef (hd_eq.symm.trans hd') (hm_eq.symm.trans hm')
    · intro Priv Extra hPlt hEge hPcov hnl2 hcl
      exact hcl_own Priv Extra hPlt hEge
        (fun l hlt0 hnp hnc => by rw [← mapEffectSpec_bnd hmap henv]; exact hPcov l hlt0 hnp hnc)
        (hnl Priv hnl2) hcl
  | cbStep _ hk hI ih => exact .cbStep ih hk hI

/-- Helper: `HeapOk` implies every stored cell is a value. -/
private theorem heapOk_vals {m : Nat} {V : WorldT m} {h₁ : Heap} (hok₁ : HeapOk m V h₁) :
    HeapVals h₁ := by
  intro l v hv
  have hl : l < h₁.length := (List.getElem?_eq_some_iff.mp hv).1
  have hlen : l < (entries V).length := by
    have := hok₁.1.1; simp only [toList, List.length_map] at this; omega
  obtain ⟨r, hr⟩ := roleAt_some hlen
  obtain ⟨u, hu, hcat, -⟩ := hok₁.2 l r hr
  rw [hv] at hu; cases hu
  cases r with
  | mk b o =>
    cases b with
    | field _ | cell _ | elem => exact sourceVal_isVal hcat
    | identity => subst hcat; rfl
    | spine f =>
      cases f with
      | array => obtain ⟨ls, rfl⟩ := hcat; rfl
      | view => obtain ⟨cs, rfl, -⟩ := hcat; rfl

/-- Helper: build `Anchored` step postcondition from `SafePostExcV` on `Invoke`. -/
private theorem invoke_anchored_safe {cbVal r_cb : Val} {args_cb : List Val} {res_cb : Tm}
    {m : Nat} {V : WorldT m} {h₁ : Heap} {Q : WPost}
    (_hadm : WorldAdm V) (hok₁ : HeapOk m V h₁)
    (hinv : CallArguments.Invoke ⟨cbVal, r_cb, args_cb⟩ res_cb)
    (hsafe : SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True) Q (fun _ _ _ _ => True) m V h₁ res_cb) :
    SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
      (fun k' V' h₂ u => Q k' V' h₂ u ∧ h₁.length ≤ h₂.length ∧
        ∀ (P : Nat → Prop), (∀ loc, P loc → loc < h₁.length) →
          CallEffects.ClosedOutRef h₁ P → CallEffects.NoPrivRef P cbVal →
          CallEffects.NoPrivRef P r_cb → (∀ a ∈ args_cb, CallEffects.NoPrivRef P a) →
          (∀ loc, P loc → h₂[loc]? = h₁[loc]?) ∧ CallEffects.ClosedOutRef h₂ P)
      (fun _ _ _ _ => True) m V h₁ res_cb := by
  have hh : HeapVals h₁ := heapOk_vals hok₁
  have hst := PolyCalls.safePostExcV_with_steps hsafe
  refine SafePostExcV.weaken (fun k' V' h₂ u ⟨hQ, steps, _, hsteps⟩ =>
    ⟨hQ, steps_length_le_poly hsteps, fun P hPlt hcl hcb hr hargs =>
      PolyCalls.steps_anchored_of_noPrivRef hh hsteps (PolyCalls.invoke_noPrivRef hinv hcb hr hargs) hPlt hcl⟩)
    (fun _ _ _ _ _ => trivial) hst

/-- Helper: `mapEffectSpec` preserves `specReadsNoHeap`. -/
private theorem mapEffectSpec_readsNoHeap {f : Nat → Option Nat} {sp sp' : EffectSpec}
    (hnh : PolyCalls.specReadsNoHeap sp = true)
    (hmap : PolyCalls.mapEffectSpec f sp = some sp') :
    PolyCalls.specReadsNoHeap sp' = true := by
  unfold PolyCalls.mapEffectSpec at hmap
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmap
  obtain ⟨es, hes, rfl⟩ := hmap
  simp only [PolyCalls.specReadsNoHeap, List.all_eq_true] at hnh ⊢
  have hgen : ∀ (xs ys : List (EffectRegion × Change)),
      xs.mapM (fun x => (PolyCalls.mapEffectRegion f x.1).bind fun r' => some (r', x.2)) = some ys →
      (∀ p ∈ xs, PolyCalls.regionReadsNoHeap p.1 = true) →
      ∀ p ∈ ys, PolyCalls.regionReadsNoHeap p.1 = true := by
    intro xs; induction xs with
    | nil =>
      intro ys hys _; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hys
      subst hys; intro _ hm; cases hm
    | cons hd tl ih =>
      intro ys hys hxs
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hys
      obtain ⟨_, ⟨R', hR', rfl⟩, rest, hrest, rfl⟩ := hys
      intro p hp; rcases List.mem_cons.mp hp with rfl | hpt
      · have hhd := hxs hd (by simp)
        cases hR0 : hd.1 with
        | modState => rw [hR0] at hR'; simp [PolyCalls.mapEffectRegion] at hR'; subst hR'; rfl
        | reach _ _ => rw [hR0] at hhd; simp [PolyCalls.regionReadsNoHeap] at hhd
        | base r0 =>
          rw [hR0] at hR' hhd
          simp only [PolyCalls.mapEffectRegion, Option.map_eq_some_iff] at hR'
          obtain ⟨r', hr', rfl⟩ := hR'
          cases r0 with
          | field x fk =>
            simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
            obtain ⟨_, _, rfl⟩ := hr'; rfl
          | fields x =>
            simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
            obtain ⟨_, _, rfl⟩ := hr'; rfl
          | spine x p =>
            cases p with
            | nil =>
              simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
            | cons _ _ => simp [PolyCalls.regionReadsNoHeap] at hhd
          | path x p fk =>
            cases p with
            | nil =>
              simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
            | cons _ _ => simp [PolyCalls.regionReadsNoHeap] at hhd
          | pathFields x p =>
            cases p with
            | nil =>
              simp only [PolyCalls.mapFootprintRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
            | cons _ _ => simp [PolyCalls.regionReadsNoHeap] at hhd
          | _ => simp [PolyCalls.regionReadsNoHeap] at hhd
      · exact ih rest hrest (fun q hq => hxs q (by simp [hq])) p hpt
  exact hgen sp.entries es hes hnh

/-- Helper: `mapEffectSpec` preserves `hasModState = false`. -/
private theorem mapEffectSpec_hasModState_false {f : Nat → Option Nat} {sp sp' : EffectSpec}
    (hm : sp.hasModState = false) (hmap : PolyCalls.mapEffectSpec f sp = some sp') :
    sp'.hasModState = false := by
  unfold PolyCalls.mapEffectSpec at hmap
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hmap
  obtain ⟨es, hes, rfl⟩ := hmap
  simp only [EffectSpec.hasModState, List.any_eq_false] at hm ⊢
  have hgen : ∀ (xs ys : List (EffectRegion × Change)),
      xs.mapM (fun x => (PolyCalls.mapEffectRegion f x.1).bind fun r' => some (r', x.2)) = some ys →
      (∀ p ∈ xs, ¬ ((p.1 == .modState && p.2 != .keep) = true)) →
      ∀ p ∈ ys, ¬ ((p.1 == .modState && p.2 != .keep) = true) := by
    intro xs; induction xs with
    | nil =>
      intro ys hys _; simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hys
      subst hys; intro _ hm; cases hm
    | cons hd tl ih =>
      intro ys hys hxs
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hys
      obtain ⟨_, ⟨R', hR', rfl⟩, rest, hrest, rfl⟩ := hys
      intro p hp; rcases List.mem_cons.mp hp with rfl | hpt
      · intro hbad; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbad
        obtain ⟨hRm, hne⟩ := hbad; subst hRm
        cases hR0 : hd.1 with
        | modState => exact hxs hd (by simp) (by simp [hR0, hne])
        | base _ => rw [hR0] at hR'; simp [PolyCalls.mapEffectRegion, Option.map_eq_some_iff] at hR'
        | reach _ _ => rw [hR0] at hR'; simp [PolyCalls.mapEffectRegion, Option.map_eq_some_iff] at hR'
      · exact ih rest hrest (fun q hq => hxs q (by simp [hq])) p hpt
  exact hgen sp.entries es hes hm

/-- Helper: `HeapOk` implies `CallEffects.HeapScoped`. -/
private theorem heapOk_scoped {m : Nat} {V : WorldT m} {h : Heap} (hok : HeapOk m V h) :
    CallEffects.HeapScoped h := by
  intro loc hlt v hv x hx l hdl
  have hlen : loc < (entries V).length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; omega
  obtain ⟨r, hr⟩ := roleAt_some hlen
  obtain ⟨u, hu, _, href⟩ := hok.2 loc r hr
  rw [hv] at hu; cases hu
  have hnp := refsOk_noPrivRef_ge hok href (fun _ h => h) x hx l hdl
  omega

/-- Helper: `(some x).bind f = f x`. -/
private theorem opt_some_bind {α β : Type} (x : α) (f : α → Option β) : (some x).bind f = f x := rfl

/-- Helper: `if b then some x else none = some y` yields `b = true ∧ x = y`. -/
private theorem opt_ite_some_none {α : Type} {b : Bool} {x y : α}
    (h : (if b = true then some x else none) = some y) : b = true ∧ x = y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, Option.some.inj h⟩

/-- Helper: `WExt (trunc m' hle W) V'` preserves `isConfined` on all locations of `h`. -/
private theorem wext_isConfined_eq {n m' : Nat} {hle : m' ≤ n} {W : WorldT n} {V' : WorldT m'}
    {h : Heap} (hok : HeapOk n W h) (hW' : WExt (trunc m' hle W) V') :
    ∀ loc, loc < h.length → isConfined V' loc = isConfined W loc := by
  intro loc hlt
  have hlen : loc < (entries W).length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; omega
  have hlen_t : loc < (entries (trunc m' hle W)).length := by simpa [entries_trunc] using hlen
  have hr : roleAt V' loc = roleAt W loc := by
    obtain ⟨ext, hW2⟩ := hW'
    simp only [roleAt, roles]
    rw [hW2, List.map_append, List.getElem?_append_left (by simpa using hlen_t)]
    simp only [entries_trunc, List.getElem?_map]
    cases (entries W)[loc]? <;> rfl
  simp [isConfined, hr]

/-- Helper: `(CallArguments.parameters n xs).length = n`. -/
private theorem parameters_len (n : Nat) (xs : List Val) :
    (CallArguments.parameters n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp [CallArguments.parameters, ih]
    | cons _ xs' => simp [CallArguments.parameters, ih]

/-- Helper: membership in `tmValsArgs` from membership in the list and `tmVals`. -/
private theorem mem_tmValsArgs_of_mem {x : Val} {t : Tm} {ts : List Tm}
    (ht : t ∈ ts) (hx : x ∈ CallEffects.tmVals t) : x ∈ CallEffects.tmValsArgs ts := by
  induction ts with
  | nil => cases ht
  | cons a xs' ih =>
    simp only [CallEffects.tmValsArgs, List.mem_append]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact .inl hx
    · exact .inr (ih hmem)

private theorem mem_of_mem_tmValsArgs {x : Val} {ts : List Tm}
    (hx : x ∈ CallEffects.tmValsArgs ts) : ∃ t ∈ ts, x ∈ CallEffects.tmVals t := by
  induction ts with
  | nil => simp [CallEffects.tmValsArgs] at hx
  | cons a xs' ih =>
    simp only [CallEffects.tmValsArgs, List.mem_append] at hx
    rcases hx with ha | hxs
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨t, ht, hxt⟩ := ih hxs
      exact ⟨t, by simp [ht], hxt⟩

/-- Helper: `RefsOk` for `CallArguments.graphEntry` (`rest = false`) from `RefsOk` on `cbVal`, `r_c`, `args_c`. -/
private theorem graphEntry_refsOk {m : Nat} {V : WorldT m} {arity : Nat} {E : List Tm}
    {K : List (ControlFlow.Continuation × Option ControlFlow.Target)} {start : Nat}
    {caps : List Tm} {cbVal r_c : Val} {args_c : List Val} {fs : List (PropKey × Nat)}
    {kind : Invoke} {comp : ComponentTag} {oid : Nat}
    (hcb_obj : cbVal = .objAt fs (.graph arity E K start caps kind false comp) oid)
    (hcbR : RefsOk V cbVal) (hrR : RefsOk V r_c) (haR : ∀ a ∈ args_c, RefsOk V a) :
    RefsOk V (CallArguments.graphEntry arity E K start caps cbVal false comp r_c args_c) := by
  have hparams : ∀ (n : Nat) (xs : List Val) (r : Ref),
      (∀ a ∈ xs, RefsOk V a) → r ∈ refsArgs (CallArguments.parameters n xs) → RefOk V r := by
    intro n; induction n with
    | zero => intro xs r _ hr; simp [CallArguments.parameters] at hr
    | succ n ih =>
      intro xs r hxs hr
      cases xs with
      | nil =>
        simp only [CallArguments.parameters, refsArgs, refs, List.nil_append] at hr
        exact ih [] r (fun _ h => by cases h) hr
      | cons a xs' =>
        simp only [CallArguments.parameters, refsArgs, List.mem_append] at hr
        rcases hr with ha | has
        · exact hxs a (by simp) r ha
        · exact ih xs' r (fun x hx => hxs x (by simp [hx])) has
  have hcb_ec : ∀ r ∈ refsArgs E ++ refsArgs caps, RefOk V r := fun r hr =>
    hcbR r (by rw [hcb_obj]; simp only [refs, List.mem_append]; exact .inr (List.mem_append.mp hr))
  intro r hr
  simp only [CallArguments.graphEntry, refs, List.mem_append] at hr
  rcases hr with (hE | hargs) | hnul
  · exact hcb_ec r (List.mem_append_left _ hE)
  · rw [refsArgs_eq] at hargs
    obtain ⟨a, ha, hra⟩ := List.mem_flatMap.mp hargs
    simp only [List.mem_cons, List.mem_append] at ha
    rcases ha with (rfl | hp) | (hc | hcb)
    · exact hrR r hra
    · exact hparams arity args_c r haR (by rw [refsArgs_eq]; exact List.mem_flatMap.mpr ⟨a, hp, hra⟩)
    · exact hcb_ec r (List.mem_append_right _ (by rw [refsArgs_eq]; exact List.mem_flatMap.mpr ⟨a, hc, hra⟩))
    · rcases hcb with rfl | hnil
      · exact hcbR r hra
      · cases hnil
  · simp at hnul

set_option maxHeartbeats 800000 in
/-- **Soundness of `checkCallInst` (Rule Inst)**. -/
private theorem checkCallInst_sound {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {inputs : List (Ty ι)}
    {polyCodes : List (PolyCodeEntry ι)} {g : PolyCalls.Goal} {conf : LocalConfinement.Table}
    {widthFn : Nat → Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {ci : PolyCalls.CallInst}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s : IndexedHeap} {Priv : Nat → Prop}
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp)
    (hchk : PolyCalls.checkCallInst G images codes sums inputs polyCodes g conf node c stepK deriv ci = true)
    (hcodes : CodesSound G codes)
    (hpolyCodes : PolyCodesSoundAt G polyCodes)
    (hsums : SummariesSound G images sums)
    (hwl : widthFn ci.node = c.context.length)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hρ₀ : RootsOk W₀ (envOf L d))
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hρ : RootsOk s.W ρ)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hle_n : s.n ≤ k₀) (hwext : WExt (trunc s.n hle_n W₀) s.W)
    (hm₀ : ε.heap.length ≤ s.h.length)
    (hroles : ∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc)
    (hcf : LocalConfinement.ConfinedWith conf widthFn ci.node ρ ε.heap.length s.h Priv)
    (hold : LocalConfinement.OldPublicAt conf ci.node ρ W₀ ε.heap s.h)
    (hclos : PolyCalls.ClosureAt g.closures ci.node ρ)
    (hspSt : ∀ {sp} (hsp : g.selfPoly = some sp), SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv) :
    ci.resultSpec.wf = true ∧
    ci.width = c.context.length ∧
    ci.pubSlots.all (conf.at ci.node).publicSlots.contains = true ∧
    ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
      LocalConfinement.isConfArrElemWrite c.context.length (conf.at ci.node) node.expression ||
      LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at ci.node)) = false ∧
    SafePostExcV (excOf G) (meaning G c.type)
      (fun _ _ h' _ =>
        ci.resultSpec.Holds (isConfined s.W) ρ s.h h' ∧
        ∀ {sp} (hsp : g.selfPoly = some sp),
          ∃ owned',
            (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
            (∀ loc, owned' loc → loc < h'.length) ∧
            (∀ loc, Priv loc → owned' loc) ∧
            ((sp.isBeforeCb ci.node = true ∧
              ci.insts.all (fun | .forwardVar .. | .joinInline .. => false | _ => true) = true) →
              sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
              ∀ loc, ε.heap.length ≤ loc → loc < h'.length → owned' loc) ∧
            CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
              (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
              (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) owned' h' ∧
            ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h')
      (fun _ _ _ _ => True) s.n s.W s.h (instantiate 0 ρ node.expression) := by
  cases hder : deriv with
  | none => rw [hder] at hchk; cases hchk
  | some drv =>
    rw [hder] at hchk
    unfold PolyCalls.checkCallInst at hchk
    cases hexpr : node.expression with
    | invoke fn recvTm argTms =>
      cases fn with
      | var fnSlot =>
        rw [hexpr] at hchk href
        dsimp only at hchk
        split at hchk; · cases hchk
        rename_i hderiv_not_false
        have hderivOk : ((claim drv).term == .invoke (.var fnSlot) recvTm argTms &&
            (claim drv).type == c.type &&
            PromiseCalls.intRefines G c.context (claim drv).context stepK.indices &&
            PolyCalls.polyTree G images stepK codes sums drv) = true := by
          cases h : ((claim drv).term == .invoke (.var fnSlot) recvTm argTms &&
            (claim drv).type == c.type &&
            PromiseCalls.intRefines G c.context (claim drv).context stepK.indices &&
            PolyCalls.polyTree G images stepK codes sums drv) with
          | true => rfl
          | false => simp [h] at hderiv_not_false
        simp only [Bool.and_eq_true, beq_iff_eq] at hderivOk
        obtain ⟨⟨⟨hterm_eq, hty_eq⟩, hint_ref⟩, hpt⟩ := hderivOk
        cases hsel : ExpressionEffects.selectedEffect drv with
        | none => rw [hsel] at hchk; cases hchk
        | some eff =>
          cases hptys : PolyCalls.polyDerivParamTys drv with
          | none => rw [hsel, hptys] at hchk; cases hchk
          | some paramTys =>
            rw [hsel, hptys] at hchk
            dsimp only at hchk
            cases hpe : eff.poly with
            | none => rw [hpe] at hchk; cases hchk
            | some calleePe =>
              rw [hpe] at hchk
              dsimp only at hchk
              split at hchk; · cases hchk
              rename_i hlen_insts
              have hlen_eq : ci.insts.length = calleePe.bounds.length := by simpa using hlen_insts
              split at hchk; · cases hchk
              rename_i hci_w
              have hci_width : ci.width = c.context.length := by simpa using hci_w
              split at hchk; · cases hchk
              rename_i hcbs_lt
              have hcbs_lt' : calleePe.callbacks.all (fun cb => cb.effectVar < calleePe.bounds.length) = true := by
                simpa using hcbs_lt
              split at hchk; · cases hchk
              rename_i hpub_ok
              have hpub_sub : ci.pubSlots.all (conf.at ci.node).publicSlots.contains = true := by
                simpa using hpub_ok
              cases hown_map : PolyCalls.mapEffectSpec (PolyCalls.callArgSlotOf (.invoke (.var fnSlot) recvTm argTms)) calleePe.own with
              | none => rw [hown_map] at hchk; cases hchk
              | some ownAtCaller =>
                rw [hown_map] at hchk
                dsimp only at hchk
                have ⟨hownEmbed, hchk⟩ := (show ∀ {b e : Bool}, (if (!b) = true then false else e) = true → b = true ∧ e = true from
                  fun {b e} h => by cases b <;> simp at h ⊢; exact h) hchk
                split at hchk
                · cases hchk
                · rename_i varSpecs hmapM
                  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
                  obtain ⟨⟨⟨⟨⟨hnotConfCall, hfreshAnchAll⟩, hmodGuardAll⟩, hres_eq⟩, hres_wf⟩, hpres_same⟩ := hchk
                  have hnot_flag : ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
                      LocalConfinement.isConfArrElemWrite c.context.length (conf.at ci.node) node.expression ||
                      LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at ci.node)) = false := by
                    rw [hder, hexpr]
                    unfold LocalConfinement.isConfArrElemWrite
                    simp [Purity.inspectTerm, isVal, hnotConfCall]
                  refine ⟨hres_wf, hci_width, hpub_sub, by rwa [hder, hexpr] at hnot_flag, ?_⟩
                  obtain ⟨hvs_len, hvs_get⟩ := list_zipIdx_mapM_getElem? hmapM
                  have heR : EnvOk G (claim drv).context ρ s.n s.W :=
                    PromiseCalls.envOk_intRefines hint_ref he hkS.2.2.2.2.2
                  obtain ⟨fnV, rV, argsV, hinv_eq, hfnV, hrV, haV, hfnR, hrR, haR, hpolyRun⟩ :=
                    polyTree_sound hpt hsel hpe hptys hcodes hsums heR hkS s.adm s.ok (hterm_eq.symm ▸ href)
                  have hinv_expr : instantiate 0 ρ (.invoke (.var fnSlot) recvTm argTms) = .invoke fnV rV argsV := by
                    rw [← hterm_eq]; exact hinv_eq
                  have hparts_eq : fnV = ρ fnSlot ∧ rV = instantiate 0 ρ recvTm ∧ argsV = argTms.map (instantiate 0 ρ) := by
                    simp only [instantiate, instantiateArgs_eq_map, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
                      Tm.invoke.injEq] at hinv_expr
                    exact ⟨hinv_expr.1.symm, hinv_expr.2.1.symm, hinv_expr.2.2.symm⟩
                  obtain ⟨rfl, rfl, rfl⟩ := hparts_eq
                  let totalSpec := varSpecs.foldl combineSpecs ownAtCaller
                  have htotal_eq : ci.resultSpec = totalSpec := hres_eq
                  have hcf_at : LocalConfinement.ConfinedAt conf widthFn ci.node ρ ε.heap.length s.h := ⟨Priv, hcf⟩
                  have hcf_bd := hcf.1
                  have hcf_cl := hcf.2.1
                  have hcf_of := hcf.2.2.1
                  have hcf_oa := hcf.2.2.2.1
                  have hcf_hl : HoldersCoverB c.context.length ρ (conf.at ci.node).holders Priv :=
                    hwl ▸ hcf.2.2.2.2.2
                  -- Build `cbSigs_inner`
                  let cbSigs_inner : Nat → Fam × ArgFam := fun pidx =>
                    match extractCbArrowUnique G (paramTys.getD pidx []) with
                    | some (rc, argTysCb) => (interT undefT (meaning G rc), ArgsShort (argTysCb.map (meaning G)))
                    | none => (fun _ _ _ => False, fun _ _ _ => False)
                  have hcbSigs_inner : ∀ cb ∈ calleePe.callbacks,
                      cbSigOf G (meaning G) (paramTys.getD cb.param [])
                        (cbSigs_inner cb.param).1 (cbSigs_inner cb.param).2 := by
                    intro cb hcb
                    have hk_lt : cb.effectVar < ci.insts.length := by
                      rw [hlen_eq]; exact of_decide_eq_true (List.all_eq_true.mp hcbs_lt' cb hcb)
                    obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[cb.effectVar]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
                    obtain ⟨vs, _, hcv⟩ := hvs_get cb.effectVar ik hik
                    have hcb_in_k : cb ∈ calleePe.callbacks.filter (·.effectVar == cb.effectVar) :=
                      List.mem_filter.mpr ⟨hcb, beq_self_eq_true _⟩
                    unfold checkCallInstVar at hcv
                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                    obtain ⟨B_k, _, B_at, _, hcv⟩ := hcv
                    have huniq : (extractCbArrowUnique G (paramTys.getD cb.param [])).isSome = true := by
                      cases ik with
                      | empty =>
                        dsimp only at hcv
                        obtain ⟨hok, _⟩ := opt_ite_some_none hcv
                        exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hok cb hcb_in_k)).1
                      | closed spec cbSlot polyCodeIdx =>
                        dsimp only at hcv
                        simp only [Option.bind_eq_some_iff] at hcv
                        obtain ⟨pce, _, hcv⟩ := hcv
                        cases hpcek : pce.kind with
                        | wrapper _ _ _ => rw [hpcek] at hcv; cases hcv
                        | closed codeSpec =>
                          rw [hpcek] at hcv; dsimp only at hcv
                          cases hsp0 : pce.entry.spine.isSome with
                          | true => rw [hsp0] at hcv; cases hcv
                          | false =>
                            rw [hsp0] at hcv
                            simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                            obtain ⟨⟨_, orig⟩, _, hcv⟩ := hcv
                            obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                            simp only [Bool.and_eq_true] at hall
                            have h1 := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall.1.1.2 cb hcb_in_k)).2
                            rw [beq_iff_eq.mp h1]; rfl
                      | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                        dsimp only at hcv
                        simp only [Option.bind_eq_some_iff] at hcv
                        obtain ⟨sp, _, B_out, _, B_outAt, _, es, _, oArr, _, hcv⟩ := hcv
                        obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                        have h1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hall).2 cb hcb_in_k
                        cases harg : argTms[cb.param]? with
                        | none => rw [harg] at h1; cases h1
                        | some a =>
                          rw [harg] at h1
                          cases a with
                          | var s' =>
                            simp only [Bool.and_eq_true, beq_iff_eq] at h1
                            rw [h1.1.2]; rfl
                          | _ => cases h1
                      | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
                        dsimp only at hcv
                        simp only [Option.bind_eq_some_iff] at hcv
                        obtain ⟨sp, _, B_out, _, B_outAt, _, es, _, oArr, _, pce, _, hcv⟩ := hcv
                        cases hpcek : pce.kind with
                        | closed _ => rw [hpcek] at hcv; cases hcv
                        | wrapper codeExtra capCbIdx codeBound =>
                          rw [hpcek] at hcv; dsimp only at hcv
                          cases hsp0 : pce.entry.spine.isSome with
                          | true => rw [hsp0] at hcv; cases hcv
                          | false =>
                            rw [hsp0] at hcv
                            simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                            obtain ⟨⟨_, orig⟩, _, outerCbSlot, _, hcv⟩ := hcv
                            obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                            simp only [Bool.and_eq_true] at hall
                            have h1 := List.all_eq_true.mp hall.2.2 cb hcb_in_k
                            simp only [Bool.and_eq_true, beq_iff_eq] at h1
                            rw [h1.1.1.2]; rfl
                    cases hu : extractCbArrowUnique G (paramTys.getD cb.param []) with
                    | none => rw [hu] at huniq; cases huniq
                    | some pair =>
                      dsimp only [cbSigs_inner]; rw [hu]; exact extractCbArrowUnique_exists hu
                  -- Helper: anchored step predicate
                  let AnchStep (cbVal : Val) (r_cb : Val) (args_cb : List Val) (h₁ h₂ : Heap) : Prop :=
                    ∀ (P : Nat → Prop), (∀ m, P m → m < h₁.length) →
                      CallEffects.ClosedOutRef h₁ P → CallEffects.NoPrivRef P cbVal →
                      CallEffects.NoPrivRef P r_cb → (∀ a ∈ args_cb, CallEffects.NoPrivRef P a) →
                      (∀ m, P m → h₂[m]? = h₁[m]?) ∧ CallEffects.ClosedOutRef h₂ P
                  let InertArgs (k : Nat) (r_cb : Val) (args_cb : List Val) : Prop :=
                    (calleePe.callbacks.filter (·.effectVar == k)).all
                      (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) = true →
                      ∀ (P : Nat → Prop), CallEffects.NoPrivRef P r_cb ∧ ∀ a ∈ args_cb, CallEffects.NoPrivRef P a
                  -- Construct `I_inner`
                  let I_inner : Nat → Val → List Val → Heap → Heap → Prop := fun k r_cb args_cb h₁ h₂ =>
                    if (calleePe.callbacks.filter (·.effectVar == k)).isEmpty then False
                    else InertArgs k r_cb args_cb ∧
                    match ci.insts[k]? with
                    | some (.closed spec cbSlot _) =>
                        CallEffects.HeapScoped h₁ ∧
                        h₁.length ≤ h₂.length ∧
                        (∃ modLoc, (∀ m, m < s.h.length → modLoc m = isConfined s.W m) ∧
                          spec.Holds modLoc ρ h₁ h₂) ∧
                        AnchStep (ρ cbSlot) r_cb args_cb h₁ h₂
                    | some (.forwardVar outerVar _ _) =>
                        ∃ (sp : PolyCalls.SelfPoly) (hsp : g.selfPoly = some sp),
                          (hsp ▸ sctx).I_outer outerVar r_cb args_cb h₁ h₂ ∧ h₁.length ≤ h₂.length
                    | some (.joinInline outerVar extra cbSlot polyCodeIdx _) =>
                        ∃ (sp : PolyCalls.SelfPoly) (hsp : g.selfPoly = some sp),
                          (∃ (m₁ : Nat) (V₁ : WorldT m₁), HeapOk m₁ V₁ h₁ ∧ RootsOk V₁ ρ) ∧
                          h₁.length ≤ h₂.length ∧
                          (∃ modLoc orig capCbIdx, (g.closures.at ci.node).find? (·.1 == cbSlot) = some (cbSlot, orig) ∧
                            (∀ pce', polyCodes[polyCodeIdx]? = some pce' →
                              match pce'.kind with | .wrapper _ ci_idx _ => ci_idx = capCbIdx | _ => True) ∧
                            (∀ m, m < s.h.length → modLoc m = isConfined s.W m) ∧
                            CallEffects.Interleaved extra (fun _ => fun r a h_a h_b =>
                                (hsp ▸ sctx).I_outer outerVar r a h_a h_b ∧
                                h_a.length ≤ h_b.length ∧
                                ((∀ pce', polyCodes[polyCodeIdx]? = some pce' →
                                    match pce'.kind with | .wrapper _ _ cb => cb ≠ ⟨[], .any⟩ | _ => True) →
                                  ∀ B_out B_outAt, sp.pe.bounds[outerVar]? = some B_out →
                                    mapEffectSpec (selfNodeSlot sp ci.node) B_out = some B_outAt →
                                    B_outAt.Same modLoc ρ h₁ h_a) ∧
                                (∀ es, (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2) = some es →
                                  PolyCalls.isInertCbParam G (inputs.getD es []) = true →
                                  ∀ P, CallEffects.NoPrivRef P r ∧ ∀ x ∈ a, CallEffects.NoPrivRef P x)) 1
                              modLoc ρ h₁ h₂ (fun P => ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx → CallEffects.NoPrivRef P (ρ orig.capSlots[i]))) ∧
                          AnchStep (ρ cbSlot) r_cb args_cb h₁ h₂
                    | _ => False
                  -- 1. `I_inner` always grows the heap
                  have hI_len : ∀ k r_cb args_cb h₁ h₂, k < calleePe.bounds.length →
                      I_inner k r_cb args_cb h₁ h₂ → h₁.length ≤ h₂.length := by
                    intro k r_cb args_cb h₁ h₂ _ hI
                    dsimp only [I_inner] at hI
                    split at hI; · exact False.elim hI
                    obtain ⟨_, hI⟩ := hI
                    cases hik : ci.insts[k]? with
                    | none => rw [hik] at hI; exact False.elim hI
                    | some ik =>
                      rw [hik] at hI
                      cases ik with
                      | empty => exact False.elim hI
                      | closed _ _ _ => exact hI.2.1
                      | forwardVar _ _ _ => obtain ⟨_, _, _, hlen⟩ := hI; exact hlen
                      | joinInline _ _ _ _ _ => obtain ⟨_, _, _, hlen, _⟩ := hI; exact hlen
                  -- Helper: `publicSlots` reachability avoids `isConfined s.W`
                  have hpub_mod : ∀ y acc loc, (conf.at ci.node).publicSlots.contains y = true →
                      reachMem acc ρ s.h y loc = true → isConfined s.W loc = false := by
                    intro y acc loc hpy hrm
                    have hym : y ∈ (conf.at ci.node).publicSlots := List.contains_iff_mem.mp hpy
                    have hne : (conf.at ci.node).publicSlots ≠ [] := fun he => by rw [he] at hym; cases hym
                    obtain ⟨hcl, hdir⟩ := hold.1 hne
                    exact ModuleOwnership.oldPublic_not_isConfined hroles
                      (ModuleOwnership.oldPublic_reachMem hcl (hdir y hym) hrm)
                  -- Helper: `B_outAt.Same (isConfined s.W) ρ s.h h_a` from `totalSpec.Holds` and `hpres_same`
                  have hB_outAt_same : ∀ {sp : PolyCalls.SelfPoly} (hsp : g.selfPoly = some sp)
                      {B_out B_outAt : EffectSpec} {h_a : Heap},
                      B_out ∈ sp.pe.bounds →
                      mapEffectSpec (selfNodeSlot sp ci.node) B_out = some B_outAt →
                      totalSpec.Holds (isConfined s.W) ρ s.h h_a →
                      B_outAt.Same (isConfined s.W) ρ s.h h_a := by
                    intro sp hsp B_out B_outAt h_a hBmem hBmap htot_a
                    have hps' : sp.pe.bounds.all (fun B_j =>
                        specReadsNoHeap B_j ||
                        match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
                        | none => false
                        | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => (conf.at ci.node).publicSlots.contains x)) = true := by
                      change sp.pe.bounds.all _ = true
                      have h := hpres_same; rw [hsp] at h; exact h
                    have h1 := List.all_eq_true.mp hps' B_out hBmem
                    rcases Bool.or_eq_true_iff.mp h1 with hnh | hmp
                    · exact effectSpec_same_of_noHeap (mapEffectSpec_readsNoHeap hnh hBmap) (isConfined s.W) ρ htot_a.1
                    · rw [hBmap] at hmp
                      exact specPreservesSame_sound s.ok hρ hpub_mod hmp (effectSpec_same_refl _ _ _ s.h) htot_a
                  -- Helper: `OwnStep` embedding of `ownInner` (from `h_s` to `h_a` → `h_b`) into `sp.pe.own`
                  have hEmbedOwnStep : ∀ {sp : PolyCalls.SelfPoly} (hsp : g.selfPoly = some sp)
                      {ownInner : EffectSpec} {h_a h_b : Heap} {owned_a owned_m owned_n : Nat → Prop}
                      {modLoc : Nat → Bool} {noLeak_in : (Nat → Prop) → Prop},
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      (∀ loc, owned_a loc → loc < h_a.length) →
                      (∀ loc, hst.owned loc ∨ owned_m loc → owned_a loc) →
                      (∀ loc, loc < s.h.length → owned_a loc → hst.owned loc) →
                      (∀ m, m < s.h.length → modLoc m = isConfined s.W m) →
                      (h_start_len : s.h.length ≤ h_a.length) →
                      (ownInner.bnd (isConfined s.W) ρ s.h = ownInner.bnd modLoc ρ s.h) →
                      (∀ ownOuter, mapEffectSpec (selfNodeSlot sp ci.node) sp.pe.own = some ownOuter →
                        checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) ownInner ownOuter = true) →
                      (PolyCalls.specOnlyPublicOrPriv (conf.at ci.node) ownInner = true ∨
                        ∀ (PrivE Extra : Nat → Prop), (∀ loc, PrivE loc → loc < ε.heap.length) →
                          (∀ loc, Extra loc → ε.heap.length ≤ loc) →
                          (∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef PrivE (envOf L d j)) →
                          noLeak_in (fun loc => PrivE loc ∨ ((hst.owned loc ∨ Extra loc) ∧ loc < s.h.length))) →
                      (∃ ownOuter, mapEffectSpec (selfNodeSlot sp ci.node) sp.pe.own = some ownOuter) →
                      ownInner.OwnStep modLoc ρ s.h owned_m owned_n h_a h_b noLeak_in →
                      sp.pe.own.OwnStep (isConfined W₀) (Target.selfCallEnv sp.receiverless L d)
                        ε.heap owned_a (fun loc => owned_a loc ∨ (owned_n loc ∧ h_a.length ≤ loc ∧ loc < h_b.length)) h_a h_b
                        (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                    intro sp hsp ownInner h_a h_b owned_a owned_m owned_n modLoc noLeak_in hst hlt_a hsub_a hold_a hmod_eq
                      hlen_sa _ hcoe_fn hnl_or ⟨ownOuter, hown_out_map⟩ hown_step
                    obtain ⟨hsc_in, hlen_in, hmod_in, hkeep_in, hmono_in, hnew_in, hdef_in, hcl_in⟩ := hown_step
                    have hcoe := hcoe_fn ownOuter hown_out_map
                    have hown_same_out : ownOuter.Same (isConfined W₀) ρ ε.heap s.h :=
                      effectSpec_same_of_noHeap (mapEffectSpec_readsNoHeap (hsp ▸ sctx).hownNh hown_out_map) (isConfined W₀) ρ hm₀
                    have ⟨hd_oo_eq, hm_oo_eq⟩ := mapEffectSpec_dflt_hasModState_iff hown_out_map
                    obtain ⟨hown_le_at, hown_keep_at, hown_nomod⟩ := checkOwnEmbed_sound s.ok hρ hm₀ hroles hcf
                      (fun loc hp => hst.privSub loc hp) hold
                      (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
                      hown_same_out (hwl ▸ hcoe)
                    have hown_le : ∀ loc, loc < ε.heap.length →
                        (ownInner.bnd modLoc ρ s.h loc).le
                          (sp.pe.own.bnd (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc) = true := by
                      intro loc hlt0
                      rw [effectSpec_bnd_modLoc_congr (hmod_eq loc (Nat.lt_of_lt_of_le hlt0 hm₀)),
                          ← mapEffectSpec_bnd hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs)]
                      exact hown_le_at loc hlt0
                    refine ⟨hsc_in, hlen_in, ?_, ?_, fun _ => .inl,
                      fun _ h => h.elim .inl (fun ⟨_, hr⟩ => .inr hr), ?_, ?_⟩
                    · intro loc v hlt0 hva
                      obtain ⟨v', hvb, hch2⟩ := hmod_in loc v (Nat.lt_of_lt_of_le hlt0 hm₀) hva
                      exact ⟨v', hvb, Change.Holds.trans hm₀ (Change.Holds.refl _ _ _) (hch2.mono (hown_le loc hlt0))⟩
                    · intro loc hlta hk0 hd_sp hm_sp hno_a
                      obtain ⟨hd_in, hm_in⟩ := hown_nomod (hd_oo_eq.trans hd_sp) (hm_oo_eq.trans hm_sp)
                      have hno1 : ¬ hst.owned loc := fun ho => hno_a (hsub_a loc (.inl ho))
                      have hno2 : ¬ owned_m loc := fun ho => hno_a (hsub_a loc (.inr ho))
                      apply hkeep_in loc hlta _ hd_in hm_in hno2
                      intro hlt1
                      rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt1)]
                      by_cases hlt0 : loc < ε.heap.length
                      · have hle := hown_le_at loc hlt0
                        rw [mapEffectSpec_bnd hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs),
                            hk0 hlt0] at hle
                        cases hb : ownInner.bnd (isConfined s.W) ρ s.h loc <;> simp [hb, Change.le, Change.rank] at hle ⊢
                      · exact hown_keep_at loc (Nat.le_of_not_lt hlt0) hlt1 hno1 (.inl (hm_oo_eq.trans hm_sp))
                    · intro hd_sp hm_sp loc hge hlt
                      obtain ⟨hd_in, hm_in⟩ := hown_nomod (hd_oo_eq.trans hd_sp) (hm_oo_eq.trans hm_sp)
                      exact .inr ⟨hdef_in hd_in hm_in loc hge hlt, hge, hlt⟩
                    · intro PrivE Extra hPlt hEge hPcov hnl1 hcl_a
                      have hPcov_at : ∀ loc, loc < ε.heap.length → ¬ PrivE loc → isConfined W₀ loc = false →
                          ownOuter.bnd (isConfined W₀) ρ ε.heap loc = .keep := by
                        intro loc hlt0 hnp hnc
                        rw [mapEffectSpec_bnd hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs)]
                        exact hPcov loc hlt0 hnp hnc
                      rcases hnl_or with honly | hnl_fn
                      · -- `specOnlyPublicOrPriv`: every `m < h_a.length` outside `PrivE ∨ owned_a ∨ Extra` is unchanged
                        have ⟨hd_in, hm_in⟩ : ownInner.dflt = .keep ∧ ownInner.hasModState = false := by
                          simp only [PolyCalls.specOnlyPublicOrPriv, Bool.and_eq_true, beq_iff_eq,
                            List.all_eq_true, Bool.or_eq_true] at honly
                          refine ⟨honly.1, ?_⟩
                          simp only [EffectSpec.hasModState, List.any_eq_false]
                          intro ⟨R, c⟩ hmem hbad
                          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbad
                          obtain ⟨rfl, hne⟩ := hbad
                          rcases honly.2 (.modState, c) hmem with (hk' | hp') | hr'
                          · exact hne hk'
                          · simp [PolyCalls.isPrivOwnedRegion] at hp'
                          · simp [PolyCalls.effectRegionRoot] at hr'
                        intro m hltb hnpb v hvb x hx l hdl hpl
                        have hlt_a : m < h_a.length := by
                          by_cases h : m < h_a.length
                          · exact h
                          · exact absurd (.inr (.inl (.inr ⟨hdef_in hd_in hm_in m (Nat.le_of_not_lt h) hltb, Nat.le_of_not_lt h, hltb⟩))) hnpb
                        have hno_a : ¬ owned_a m := fun h => hnpb (.inr (.inl (.inl h)))
                        have hno_m : ¬ owned_m m := fun h => hno_a (hsub_a m (.inr h))
                        have heq_m : h_b[m]? = h_a[m]? := by
                          apply hkeep_in m hlt_a _ hd_in hm_in hno_m
                          intro hlt1
                          exact specOnlyPublicOrPriv_keep hcf_of hcf_oa
                            (fun loc hp => hsub_a loc (.inl (hst.privSub loc hp))) hold hroles
                            honly hown_le_at hPcov_at (.inr rfl) (fun h => hnpb (.inl h)) hno_a
                        rw [heq_m] at hvb
                        have hl_lt_a : l < h_a.length := hsc_in m hlt_a v hvb x hx l hdl
                        have hpl_a : PrivE l ∨ owned_a l ∨ Extra l := by
                          rcases hpl with h | (h | ⟨_, hgea, _⟩) | h
                          · exact .inl h
                          · exact .inr (.inl h)
                          · omega
                          · exact .inr (.inr h)
                        exact hcl_a m hlt_a (fun h => h.elim (fun a => hnpb (.inl a))
                          (fun h => h.elim (fun a => hnpb (.inr (.inl (.inl a)))) (fun a => hnpb (.inr (.inr a)))))
                          v hvb x hx l hdl hpl_a
                      · let Priv' : Nat → Prop := fun loc => PrivE loc ∨ ((hst.owned loc ∨ Extra loc) ∧ loc < s.h.length)
                        let Extra' : Nat → Prop := fun loc => (owned_a loc ∨ Extra loc) ∧ s.h.length ≤ loc
                        have hPlt' : ∀ loc, Priv' loc → loc < s.h.length := fun loc hp =>
                          hp.elim (fun h => Nat.lt_of_lt_of_le (hPlt loc h) hm₀) (fun h => h.2)
                        have hEge' : ∀ loc, Extra' loc → s.h.length ≤ loc ∧ loc < h_a.length := fun loc ⟨hmo, hge⟩ =>
                          ⟨hge, hmo.elim (hlt_a loc) (fun he => (hEge loc he).2)⟩
                        have hcov2 : ∀ loc, loc < s.h.length → ¬ Priv' loc → modLoc loc = false →
                            ownInner.bnd modLoc ρ s.h loc = .keep := by
                          intro loc hlt1 hnp hnc
                          rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt1)]
                          rw [hmod_eq loc hlt1] at hnc
                          by_cases hlt0 : loc < ε.heap.length
                          · have hnc0 : isConfined W₀ loc = false := by
                              rw [← isConfined_of_roles_eq hroles hlt0]; exact hnc
                            have hko := hPcov_at loc hlt0 (fun h => hnp (.inl h)) hnc0
                            have hle := hown_le_at loc hlt0
                            rw [hko] at hle
                            cases hb : ownInner.bnd (isConfined s.W) ρ s.h loc <;> simp [hb, Change.le, Change.rank] at hle ⊢
                          · exact hown_keep_at loc (Nat.le_of_not_lt hlt0) hlt1 (fun h => hnp (.inr ⟨.inl h, hlt1⟩)) (.inr hnc)
                        have hnl2 := hnl_fn PrivE Extra hPlt (fun loc he => (hEge loc he).1) hnl1
                        have hiff : ∀ loc, (Priv' loc ∨ owned_m loc ∨ Extra' loc) ↔ (PrivE loc ∨ owned_a loc ∨ Extra loc) := by
                          intro loc; constructor
                          · rintro (hp | ho2 | ⟨hmo, _⟩)
                            · rcases hp with hp | ⟨ho1 | he, _⟩
                              · exact .inl hp
                              · exact .inr (.inl (hsub_a loc (.inl ho1)))
                              · exact .inr (.inr he)
                            · exact .inr (.inl (hsub_a loc (.inr ho2)))
                            · exact hmo.elim (fun hm => .inr (.inl hm)) (fun he => .inr (.inr he))
                          · rintro (hp | hm | he)
                            · exact .inl (.inl hp)
                            · by_cases hlt1 : loc < s.h.length
                              · exact .inl (.inr ⟨.inl (hold_a loc hlt1 hm), hlt1⟩)
                              · exact .inr (.inr ⟨.inl hm, Nat.le_of_not_lt hlt1⟩)
                            · by_cases hlt1 : loc < s.h.length
                              · exact .inl (.inr ⟨.inr he, hlt1⟩)
                              · exact .inr (.inr ⟨.inr he, Nat.le_of_not_lt hlt1⟩)
                        have hcl_a' : CallEffects.ClosedOutRef h_a (fun loc => Priv' loc ∨ owned_m loc ∨ Extra' loc) :=
                          fun a ha hnp u hu y hy b hdb hp =>
                            hcl_a a ha (fun h => hnp ((hiff a).mpr h)) u hu y hy b hdb ((hiff b).mp hp)
                        have hcl_b' := hcl_in Priv' Extra' hPlt' hEge' hcov2 hnl2 hcl_a'
                        have hiff2 : ∀ loc, (Priv' loc ∨ owned_n loc ∨ Extra' loc) ↔
                            (PrivE loc ∨ (owned_a loc ∨ (owned_n loc ∧ h_a.length ≤ loc ∧ loc < h_b.length)) ∨ Extra loc) := by
                          intro loc; constructor
                          · rintro (hp | hon | he)
                            · rcases (hiff loc).mp (.inl hp) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (.inl a))
                              · exact .inr (.inr a)
                            · rcases hnew_in loc hon with hom | hnew
                              · exact .inr (.inl (.inl (hsub_a loc (.inr hom))))
                              · exact .inr (.inl (.inr ⟨hon, hnew⟩))
                            · rcases (hiff loc).mp (.inr (.inr he)) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (.inl a))
                              · exact .inr (.inr a)
                          · rintro (hp | (ha | ⟨hon, _⟩) | he)
                            · rcases (hiff loc).mpr (.inl hp) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (hmono_in loc a))
                              · exact .inr (.inr a)
                            · rcases (hiff loc).mpr (.inr (.inl ha)) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (hmono_in loc a))
                              · exact .inr (.inr a)
                            · exact .inr (.inl hon)
                            · rcases (hiff loc).mpr (.inr (.inr he)) with a | a | a
                              · exact .inl a
                              · exact .inr (.inl (hmono_in loc a))
                              · exact .inr (.inr a)
                        intro m hltb hnpb v hvb x hx l hdl hpl
                        exact hcl_b' m hltb (fun h => hnpb ((hiff2 m).mp h)) v hvb x hx l hdl ((hiff2 l).mpr hpl)
                  -- Helper: embed a `.joinInline` wrapper's `InterleavedAt` into `totalSpec` and `SelfPoly`
                  have hJoin_embed : ∀ {sp : PolyCalls.SelfPoly} (hsp : g.selfPoly = some sp)
                      {outerVar : Nat} {extra B_out B_outAt : EffectSpec} {orig : PolyCalls.ClosureOrigin} {capCbIdx : Nat}
                      {h_a h_b : Heap} {modLoc : Nat → Bool} {owned_w owned_a owned_m : Nat → Prop},
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      sp.pe.bounds[outerVar]? = some B_out →
                      mapEffectSpec (selfNodeSlot sp ci.node) B_out = some B_outAt →
                      combineSpecs extra B_outAt ∈ varSpecs →
                      specReadsNoHeap extra = true →
                      extra.dflt = .keep →
                      B_outAt.entries.any (fun (R, _) => R == .modState) = false →
                      (∀ ownOuter, mapEffectSpec (selfNodeSlot sp ci.node) sp.pe.own = some ownOuter →
                        checkOwnEmbed c.context.length (conf.at ci.node) (sp.isBeforeCb ci.node) extra ownOuter = true) →
                      (PolyCalls.specOnlyPublicOrPriv (conf.at ci.node) extra = true ∨
                        orig.capSlots.zipIdx.all (fun (cs, ci_idx) =>
                          ci_idx == capCbIdx || PolyCalls.isInertTy G (c.context.getD cs []) ||
                          (sp.links.at ci.node).links.any fun (s', op) =>
                            s' == cs && PolyCalls.isOwnCaptureSlot sp inputs.length op) = true) →
                      (∀ cs ∈ orig.capSlots, cs < c.context.length) →
                      (∃ ownOuter, mapEffectSpec (selfNodeSlot sp ci.node) sp.pe.own = some ownOuter) →
                      (∀ m, m < s.h.length → modLoc m = isConfined s.W m) →
                      totalSpec.Holds (isConfined s.W) ρ s.h h_a →
                      (∀ loc, owned_a loc → ε.heap.length ≤ loc) →
                      (∀ loc, owned_a loc → loc < h_a.length) →
                      (∀ loc, hst.owned loc ∨ owned_m loc → owned_a loc) →
                      (∀ loc, loc < s.h.length → owned_a loc → hst.owned loc) →
                      CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
                        (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
                        (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
                        owned_a h_a →
                      (∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h_a) →
                      {I_w : Val → List Val → Heap → Heap → Prop} →
                      (∀ r a h1 h2, I_w r a h1 h2 → (hsp ▸ sctx).I_outer outerVar r a h1 h2 ∧ h1.length ≤ h2.length) →
                      CallEffects.InterleavedAt extra (fun _ => I_w) 1
                        modLoc ρ h_a (fun P => ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx → CallEffects.NoPrivRef P (ρ orig.capSlots[i])) owned_w h_b →
                      totalSpec.Holds (isConfined s.W) ρ s.h h_b ∧
                      ∃ owned',
                        (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
                        (∀ loc, owned' loc → loc < h_b.length) ∧
                        (∀ loc, hst.owned loc ∨ owned_m loc ∨ owned_w loc → owned' loc) ∧
                        (∀ loc, loc < s.h.length → owned' loc → hst.owned loc) ∧
                        CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
                          (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
                          (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
                          owned' h_b ∧
                        (∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h_b) := by
                    intro sp hsp outerVar extra B_out B_outAt orig capCbIdx h_a h_b modLoc owned_w owned_a owned_m hst
                      hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod hcoe_e hnl_e hcaps_lt hown_ex hmod_eq
                      htot_a hge_a hlt_a hsub_a hold_a hint_a hsame_a I_w hIw hwrap
                    have hout_lt : outerVar < sp.pe.bounds.length := (List.getElem?_eq_some_iff.mp hB_out).1
                    have hB_out_mem : B_out ∈ sp.pe.bounds := List.mem_of_getElem? hB_out
                    have hps_sp : sp.pe.bounds.all (fun B_j =>
                        specReadsNoHeap B_j ||
                        match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
                        | none => false
                        | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => (conf.at ci.node).publicSlots.contains x)) = true := by
                      change sp.pe.bounds.all _ = true
                      have h := hpres_same; rw [hsp] at h; exact h
                    induction hwrap with
                    | refl =>
                      exact ⟨htot_a, owned_a, hge_a, hlt_a, fun loc h => h.elim (fun h1 => hsub_a loc (.inl h1))
                        (fun h => h.elim (fun h2 => hsub_a loc (.inr h2)) False.elim), hold_a, hint_a, hsame_a⟩
                    | @ownStep owned_w1 owned_w2 h_1 h_2 h12 hown_w ih =>
                      obtain ⟨htot_1, owned_1, hge_1, hlt_1, hsub_1, hold_1, hint_1, hsame_1⟩ := ih
                      obtain ⟨hsc_w, hlen_w, hmod_w, hkeep_w, hmono_w, hnew_w, hdef_w, hcl_w⟩ := hown_w
                      have htot_2 : totalSpec.Holds (isConfined s.W) ρ s.h h_2 := by
                        refine ⟨Nat.le_trans htot_1.1 hlen_w, fun loc v hv0 => ?_⟩
                        have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                        obtain ⟨v₁, hv₁, hch₁⟩ := htot_1.2 loc v hv0
                        obtain ⟨v₂, hv₂, hch₂⟩ := hmod_w loc v₁ (Nat.lt_of_lt_of_le hlt0 htot_a.1) hv₁
                        rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt0),
                            (effectSpec_same_of_noHeap hextraNh (isConfined s.W) ρ htot_a.1).2 loc hlt0] at hch₂
                        have hle1 : (extra.bnd (isConfined s.W) ρ s.h loc).le
                            ((combineSpecs extra B_outAt).bnd (isConfined s.W) ρ s.h loc) = true :=
                          combineSpecs_bnd_ge_left extra B_outAt (isConfined s.W) ρ s.h loc
                        have hle2 := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (isConfined s.W) ρ s.h loc hcomb_mem
                        exact ⟨v₂, hv₂, Change.Holds.trans htot_a.1 hch₁ (hch₂.mono (change_le_trans_poly hle1 hle2))⟩
                      obtain ⟨ownOuter, hown_out_map⟩ := hown_ex
                      have hcoe := hcoe_e ownOuter hown_out_map
                      have hown_same_out : ownOuter.Same (isConfined W₀) ρ ε.heap s.h :=
                        effectSpec_same_of_noHeap (mapEffectSpec_readsNoHeap (hsp ▸ sctx).hownNh hown_out_map) (isConfined W₀) ρ hm₀
                      have ⟨hd_oo_eq, hm_oo_eq⟩ := mapEffectSpec_dflt_hasModState_iff hown_out_map
                      obtain ⟨he_le_at, he_keep_at, he_nomod⟩ := checkOwnEmbed_sound s.ok hρ hm₀ hroles hcf
                        (fun loc hp => hst.privSub loc hp) hold
                        (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
                        hown_same_out (hwl ▸ hcoe)
                      have he_le : ∀ loc, loc < ε.heap.length →
                          (extra.bnd modLoc ρ h_a loc).le
                            (sp.pe.own.bnd (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc) = true := by
                        intro loc hlt0
                        have hlt_s : loc < s.h.length := Nat.lt_of_lt_of_le hlt0 hm₀
                        rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                            (effectSpec_same_of_noHeap hextraNh (isConfined s.W) ρ htot_a.1).2 loc hlt_s,
                            ← mapEffectSpec_bnd hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs)]
                        exact he_le_at loc hlt0
                      let owned_2 : Nat → Prop := fun loc => owned_1 loc ∨ (owned_w2 loc ∧ h_1.length ≤ loc ∧ loc < h_2.length)
                      have hown_step_outer : sp.pe.own.OwnStep (isConfined W₀) (Target.selfCallEnv sp.receiverless L d)
                          ε.heap owned_1 owned_2 h_1 h_2
                          (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                        refine ⟨hsc_w, hlen_w, ?_, ?_, fun _ => .inl,
                          fun _ h => h.elim .inl (fun ⟨_, hr⟩ => .inr hr), ?_, ?_⟩
                        · intro loc v hlt0 hva
                          obtain ⟨v', hvb, hch2⟩ := hmod_w loc v (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt0 hm₀) htot_a.1) hva
                          exact ⟨v', hvb, Change.Holds.trans (Nat.le_trans hm₀ htot_a.1)
                            (Change.Holds.refl _ _ _) (hch2.mono (he_le loc hlt0))⟩
                        · intro loc hlt1 hk0 hd_sp hm_sp hno1
                          obtain ⟨hd_e, hm_e⟩ := he_nomod (hd_oo_eq.trans hd_sp) (hm_oo_eq.trans hm_sp)
                          have hno_w : ¬ owned_w1 loc := fun hw => hno1 (hsub_1 loc (.inr (.inr hw)))
                          apply hkeep_w loc hlt1 _ hd_e hm_e hno_w
                          intro hlt_a
                          by_cases hlt_s : loc < s.h.length
                          · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                (effectSpec_same_of_noHeap hextraNh (isConfined s.W) ρ htot_a.1).2 loc hlt_s]
                            by_cases hlt0 : loc < ε.heap.length
                            · have hle := he_le_at loc hlt0
                              rw [mapEffectSpec_bnd hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs),
                                  hk0 hlt0] at hle
                              cases hb : extra.bnd (isConfined s.W) ρ s.h loc <;>
                                simp [hb, Change.le, Change.rank] at hle ⊢
                            · exact he_keep_at loc (Nat.le_of_not_lt hlt0) hlt_s (fun ho => hno1 (hsub_1 loc (.inl ho))) (.inl (hm_oo_eq.trans hm_sp))
                          · exact spec_keep_ge_of_noMod s.ok hρ hextraNh hd_e hm_e (Nat.le_of_not_lt hlt_s)
                        · intro hd_sp hm_sp loc hge hlt
                          obtain ⟨hd_e, hm_e⟩ := he_nomod (hd_oo_eq.trans hd_sp) (hm_oo_eq.trans hm_sp)
                          exact .inr ⟨hdef_w hd_e hm_e loc hge hlt, hge, hlt⟩
                        · intro PrivE Extra hPlt hEge hPcov hnl1 hcl_1
                          have hPcov_at : ∀ loc, loc < ε.heap.length → ¬ PrivE loc → isConfined W₀ loc = false →
                              ownOuter.bnd (isConfined W₀) ρ ε.heap loc = .keep := by
                            intro loc hlt0 hnp hnc
                            rw [mapEffectSpec_bnd hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs)]
                            exact hPcov loc hlt0 hnp hnc
                          rcases hnl_e with honly | hcaps_ok
                          · have ⟨hd_e, hm_e⟩ : extra.dflt = .keep ∧ extra.hasModState = false := by
                              simp only [PolyCalls.specOnlyPublicOrPriv, Bool.and_eq_true, beq_iff_eq,
                                List.all_eq_true, Bool.or_eq_true] at honly
                              refine ⟨honly.1, ?_⟩
                              simp only [EffectSpec.hasModState, List.any_eq_false]
                              intro ⟨R, c⟩ hmem hbad
                              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbad
                              obtain ⟨rfl, hne⟩ := hbad
                              rcases honly.2 (.modState, c) hmem with (hk' | hp') | hr'
                              · exact hne hk'
                              · simp [PolyCalls.isPrivOwnedRegion] at hp'
                              · simp [PolyCalls.effectRegionRoot] at hr'
                            intro m hlt2 hnp2 v hv2 x hx l hdl hpl
                            have hlt_1 : m < h_1.length := by
                              by_cases h : m < h_1.length
                              · exact h
                              · exact absurd (.inr (.inl (.inr ⟨hdef_w hd_e hm_e m (Nat.le_of_not_lt h) hlt2, Nat.le_of_not_lt h, hlt2⟩))) hnp2
                            have hno1 : ¬ owned_1 m := fun h => hnp2 (.inr (.inl (.inl h)))
                            have hno_w : ¬ owned_w1 m := fun h => hno1 (hsub_1 m (.inr (.inr h)))
                            have heq_m : h_2[m]? = h_1[m]? := by
                              apply hkeep_w m hlt_1 _ hd_e hm_e hno_w
                              intro _
                              exact specOnlyPublicOrPriv_keep hcf_of hcf_oa
                                (fun loc hp => hsub_1 loc (.inl (hst.privSub loc hp))) hold hroles
                                honly he_le_at hPcov_at (.inl hextraNh) (fun h => hnp2 (.inl h)) hno1
                            rw [heq_m] at hv2
                            have hl_lt_1 : l < h_1.length := hsc_w m hlt_1 v hv2 x hx l hdl
                            have hpl_1 : PrivE l ∨ owned_1 l ∨ Extra l := by
                              rcases hpl with h | (h | ⟨_, hge1, _⟩) | h
                              · exact .inl h
                              · exact .inr (.inl h)
                              · omega
                              · exact .inr (.inr h)
                            exact hcl_1 m hlt_1 (fun h => h.elim (fun a => hnp2 (.inl a))
                              (fun h => h.elim (fun a => hnp2 (.inr (.inl (.inl a)))) (fun a => hnp2 (.inr (.inr a)))))
                              v hv2 x hx l hdl hpl_1
                          · let Priv' : Nat → Prop := fun loc =>
                              PrivE loc ∨ ((owned_1 loc ∨ Extra loc) ∧ loc < h_a.length)
                            let Extra' : Nat → Prop := fun loc =>
                              (owned_1 loc ∨ Extra loc) ∧ h_a.length ≤ loc
                            have hPlt' : ∀ loc, Priv' loc → loc < h_a.length := fun loc hp =>
                              hp.elim (fun h => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hPlt loc h) hm₀) htot_a.1) (fun h => h.2)
                            have hEge' : ∀ loc, Extra' loc → h_a.length ≤ loc ∧ loc < h_1.length := fun loc ⟨hmo, hge⟩ =>
                              ⟨hge, hmo.elim (hlt_1 loc) (fun he => (hEge loc he).2)⟩
                            have hcov' : ∀ loc, loc < h_a.length → ¬ Priv' loc → modLoc loc = false →
                                extra.bnd modLoc ρ h_a loc = .keep := by
                              intro loc hlta hnp hnc
                              by_cases hlt_s : loc < s.h.length
                              · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                    (effectSpec_same_of_noHeap hextraNh (isConfined s.W) ρ htot_a.1).2 loc hlt_s]
                                rw [hmod_eq loc hlt_s] at hnc
                                by_cases hlt0 : loc < ε.heap.length
                                · have hnc0 : isConfined W₀ loc = false := by
                                    rw [← isConfined_of_roles_eq hroles hlt0]; exact hnc
                                  have hko := hPcov_at loc hlt0 (fun h => hnp (.inl h)) hnc0
                                  have hle := he_le_at loc hlt0
                                  rw [hko] at hle
                                  cases hb : extra.bnd (isConfined s.W) ρ s.h loc <;>
                                    simp [hb, Change.le, Change.rank] at hle ⊢
                                · exact he_keep_at loc (Nat.le_of_not_lt hlt0) hlt_s
                                    (fun ho => hnp (.inr ⟨.inl (hsub_1 loc (.inl ho)), hlta⟩)) (.inr hnc)
                              · have hd_e : extra.dflt = .keep := hextraDflt
                                have hcov_nil : extra.cov modLoc ρ h_a loc = [] := by
                                  simp only [EffectSpec.cov, List.map_eq_nil_iff, List.filter_eq_nil_iff]
                                  intro ⟨R, c⟩ hmem
                                  have hnhR : regionReadsNoHeap R = true := List.all_eq_true.mp hextraNh (R, c) hmem
                                  cases R with
                                  | modState => simp [EffectRegion.mem, hnc]
                                  | base r =>
                                    simp only [EffectRegion.mem]
                                    cases hr : r.mem ρ h_a loc with
                                    | false => simp
                                    | true =>
                                      have hr_s : r.mem ρ s.h loc = true := by
                                        have := regionMem_of_noHeap (R := .base r) hnhR modLoc ρ s.h h_a loc
                                        simpa [EffectRegion.mem, hr] using this.symm
                                      have hlt := regionReadsNoHeap_lt (modLoc := modLoc) s.ok hρ hnhR (by simp) hr_s
                                      omega
                                  | reach _ _ => simp [regionReadsNoHeap] at hnhR
                                simp [EffectSpec.bnd, hcov_nil, hd_e]
                            have hnl' : ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx →
                                CallEffects.NoPrivRef Priv' (ρ orig.capSlots[i]) := by
                              intro i hi hne
                              have hmem_zi : (orig.capSlots[i], i) ∈ orig.capSlots.zipIdx := by
                                rw [List.mem_iff_getElem]
                                exact ⟨i, by simp [hi], by simp⟩
                              have hc1 := List.all_eq_true.mp hcaps_ok (orig.capSlots[i], i) hmem_zi
                              simp only [Bool.or_eq_true, beq_iff_eq] at hc1
                              rcases hc1 with (heq_ci | hinert) | hlink
                              · exact absurd heq_ci hne
                              · have hcs_lt := hcaps_lt orig.capSlots[i] (List.getElem_mem hi)
                                have hty := he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hcs_lt)
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcs_lt, Option.getD_some] at hinert
                                exact PolyCalls.isInertTy_noPrivRef hinert hty Priv'
                              · obtain ⟨⟨s', op⟩, hmem, hcond⟩ := List.any_eq_true.mp hlink
                                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                                obtain ⟨heq_s, hop_own⟩ := hcond
                                rw [← heq_s, hst.links.1 s' op hmem]
                                refine noPrivRef_mono (Q := fun loc => PrivE loc ∨ ε.heap.length ≤ loc) (fun loc hl => ?_)
                                  (noPrivRef_union (hnl1 op hop_own) (refsOk_noPrivRef_ge hok₀ (hρ₀ op) (fun _ h => h)))
                                rcases hl with hp | ⟨ho | he, _⟩
                                · exact .inl hp
                                · exact .inr (hge_1 loc ho)
                                · exact .inr (hEge loc he).1
                            have hiff : ∀ loc, (Priv' loc ∨ owned_w1 loc ∨ Extra' loc) ↔ (PrivE loc ∨ owned_1 loc ∨ Extra loc) := by
                              intro loc; constructor
                              · rintro (hp | hw | ⟨hmo, _⟩)
                                · rcases hp with hp | ⟨ho | he, _⟩
                                  · exact .inl hp
                                  · exact .inr (.inl ho)
                                  · exact .inr (.inr he)
                                · exact .inr (.inl (hsub_1 loc (.inr (.inr hw))))
                                · exact hmo.elim (fun ho => .inr (.inl ho)) (fun he => .inr (.inr he))
                              · rintro (hp | ho | he)
                                · exact .inl (.inl hp)
                                · by_cases hlta : loc < h_a.length
                                  · exact .inl (.inr ⟨.inl ho, hlta⟩)
                                  · exact .inr (.inr ⟨.inl ho, Nat.le_of_not_lt hlta⟩)
                                · by_cases hlta : loc < h_a.length
                                  · exact .inl (.inr ⟨.inr he, hlta⟩)
                                  · exact .inr (.inr ⟨.inr he, Nat.le_of_not_lt hlta⟩)
                            have hcl_1' : CallEffects.ClosedOutRef h_1 (fun loc => Priv' loc ∨ owned_w1 loc ∨ Extra' loc) :=
                              fun a ha hnp u hu y hy b hdb hp =>
                                hcl_1 a ha (fun h => hnp ((hiff a).mpr h)) u hu y hy b hdb ((hiff b).mp hp)
                            have hcl_2' := hcl_w Priv' Extra' hPlt' hEge' hcov' hnl' hcl_1'
                            have hiff2 : ∀ loc, (Priv' loc ∨ owned_w2 loc ∨ Extra' loc) ↔ (PrivE loc ∨ owned_2 loc ∨ Extra loc) := by
                              intro loc; constructor
                              · rintro (hp | hw2 | he)
                                · rcases (hiff loc).mp (.inl hp) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (.inl a))
                                  · exact .inr (.inr a)
                                · rcases hnew_w loc hw2 with hw1 | hnew
                                  · exact .inr (.inl (.inl (hsub_1 loc (.inr (.inr hw1)))))
                                  · exact .inr (.inl (.inr ⟨hw2, hnew⟩))
                                · rcases (hiff loc).mp (.inr (.inr he)) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (.inl a))
                                  · exact .inr (.inr a)
                              · rintro (hp | (ho1 | ⟨hw2, _⟩) | he)
                                · rcases (hiff loc).mpr (.inl hp) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (hmono_w loc a))
                                  · exact .inr (.inr a)
                                · rcases (hiff loc).mpr (.inr (.inl ho1)) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (hmono_w loc a))
                                  · exact .inr (.inr a)
                                · exact .inr (.inl hw2)
                                · rcases (hiff loc).mpr (.inr (.inr he)) with a | a | a
                                  · exact .inl a
                                  · exact .inr (.inl (hmono_w loc a))
                                  · exact .inr (.inr a)
                            intro m hlt2 hnp2 v hv2 x hx l hdl hpl
                            exact hcl_2' m hlt2 (fun h => hnp2 ((hiff2 m).mp h)) v hv2 x hx l hdl ((hiff2 l).mpr hpl)
                      refine ⟨htot_2, owned_2,
                        ?_, ?_, ?_, ?_, .ownStep hint_1 hown_step_outer,
                        boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hps_sp htot_2⟩
                      · intro loc h; rcases h with h1 | ⟨_, hge1, _⟩
                        · exact hge_1 loc h1
                        · exact Nat.le_trans hm₀ (Nat.le_trans htot_1.1 hge1)
                      · intro loc h; rcases h with h1 | ⟨_, _, hlt2⟩
                        · exact Nat.lt_of_lt_of_le (hlt_1 loc h1) hlen_w
                        · exact hlt2
                      · intro loc h; rcases h with ho | hm | hw2
                        · exact .inl (hsub_1 loc (.inl ho))
                        · exact .inl (hsub_1 loc (.inr (.inl hm)))
                        · rcases hnew_w loc hw2 with hw1 | hnew
                          · exact .inl (hsub_1 loc (.inr (.inr hw1)))
                          · exact .inr ⟨hw2, hnew⟩
                      · intro loc hlt_s h; rcases h with h1 | ⟨_, hge1, _⟩
                        · exact hold_1 loc hlt_s h1
                        · exact absurd hlt_s (Nat.not_lt.mpr (Nat.le_trans htot_1.1 hge1))
                    | @cbStep owned_w1 _ r_cb args_cb h_1 h_2 _ _ hI_w ih =>
                      obtain ⟨htot_1, owned_1, hge_1, hlt_1, hsub_1, hold_1, hint_1, hsame_1⟩ := ih
                      have hIw' := hIw r_cb args_cb h_1 h_2 hI_w
                      have hB_out_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_cb args_cb h_1 h_2
                        ⟨owned_1, hint_1⟩ (hsame_1 B_out hB_out_mem) hIw'.1
                      have hB_same_s1 := hB_outAt_same hsp hB_out_mem hB_outAt htot_1
                      have htot_2 : totalSpec.Holds (isConfined s.W) ρ s.h h_2 := by
                        refine ⟨Nat.le_trans htot_1.1 hIw'.2, fun loc v hv0 => ?_⟩
                        have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                        obtain ⟨v₁, hv₁, hch₁⟩ := htot_1.2 loc v hv0
                        obtain ⟨v₂, hv₂, hch₂⟩ := hB_out_holds.2 loc v₁ hv₁
                        rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch₂
                        have hmod_ind : B_outAt.bnd (isConfined W₀) ρ h_1 loc = B_outAt.bnd (isConfined s.W) ρ h_1 loc := by
                          unfold EffectSpec.bnd; congr 1
                          simp only [EffectSpec.cov]; congr 1
                          apply List.filter_congr; intro ⟨R, c⟩ hmem
                          cases R with
                          | modState =>
                            have : B_outAt.entries.any (fun (R, _) => R == .modState) = true :=
                              List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
                            rw [this] at hB_noMod; cases hB_noMod
                          | _ => rfl
                        rw [hmod_ind, hB_same_s1.2 loc hlt0] at hch₂
                        have hle1 : (B_outAt.bnd (isConfined s.W) ρ s.h loc).le
                            ((combineSpecs extra B_outAt).bnd (isConfined s.W) ρ s.h loc) = true :=
                          combineSpecs_bnd_ge_right extra B_outAt (isConfined s.W) ρ s.h loc
                        have hle2 := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (isConfined s.W) ρ s.h loc hcomb_mem
                        exact ⟨v₂, hv₂, Change.Holds.trans htot_1.1 hch₁ (hch₂.mono (change_le_trans_poly hle1 hle2))⟩
                      exact ⟨htot_2, owned_1, hge_1, fun loc ho => Nat.lt_of_lt_of_le (hlt_1 loc ho) hIw'.2,
                        hsub_1, hold_1, .cbStep hint_1 hout_lt hIw'.1,
                        boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hps_sp htot_2⟩
                  -- 2. Every `I_inner` step satisfies `totalSpec` at `s.h` (for `l < s.h.length`)
                  -- and embeds into `SelfPoly` (when `g.selfPoly = some sp`)!
                  have hRun_props : ∀ {owned_in : Nat → Prop} {h₁ : Heap},
                      CallEffects.InterleavedAt calleePe.own I_inner calleePe.bounds.length
                        (isConfined s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h
                        (fun P => CallEffects.NoPrivRef P (ρ fnSlot)) owned_in h₁ →
                      totalSpec.Holds (isConfined s.W) ρ s.h h₁ ∧
                      (∀ {sp} (hsp : g.selfPoly = some sp),
                         ∃ owned',
                           (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
                           (∀ loc, owned' loc → loc < h₁.length) ∧
                           (∀ loc, (hspSt hsp).owned loc ∨ owned_in loc → owned' loc) ∧
                           (∀ loc, loc < s.h.length → owned' loc → (hspSt hsp).owned loc) ∧
                           ((sp.isBeforeCb ci.node = true ∧
                             ci.insts.all (fun | .forwardVar .. | .joinInline .. => false | _ => true) = true) →
                             sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
                             ∀ loc, ε.heap.length ≤ loc → loc < h₁.length → owned' loc) ∧
                           CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
                             (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
                             (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) owned' h₁ ∧
                           ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h₁) := by
                    intro owned_in h₁ hrun
                    have hrun_at : CallEffects.InterleavedAt ownAtCaller I_inner calleePe.bounds.length
                        (isConfined s.W) ρ s.h (fun P => CallEffects.NoPrivRef P (ρ fnSlot)) owned_in h₁ :=
                      interleavedAt_mapOwn hown_map (fun _ _ hs => callArgSlotOf_env hs) (fun _ h => h) hrun
                    clear hrun
                    induction hrun_at with
                    | refl =>
                      refine ⟨EffectSpec.holds_refl _ _ _ _, fun {sp} hsp => ?_⟩
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      refine ⟨hst.owned, hst.ownedGe, hst.ownedLt, fun _ h => h.elim id False.elim, fun _ _ ho => ho,
                        fun ⟨hb, _⟩ hd hm loc hge hlt => hst.beforeCb hb hd hm loc hge hlt, hst.interleaved, hst.boundsSame⟩
                    | @ownStep owned_m owned_n h_a h_b h12 hown_step ih =>
                      obtain ⟨htot_a, hsp_a⟩ := ih
                      have htot_b : totalSpec.Holds (isConfined s.W) ρ s.h h_b := by
                        refine ⟨Nat.le_trans htot_a.1 hown_step.2.1, fun loc v hv0 => ?_⟩
                        have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                        obtain ⟨v₁, hv₁, hch₁⟩ := htot_a.2 loc v hv0
                        obtain ⟨v₂, hv₂, hch₂⟩ := hown_step.2.2.1 loc v₁ hlt0 hv₁
                        have hle := foldl_combineSpecs_ge_init ownAtCaller varSpecs (isConfined s.W) ρ s.h loc
                        exact ⟨v₂, hv₂, Change.Holds.trans (Nat.le_refl _) hch₁ (hch₂.mono hle)⟩
                      refine ⟨htot_b, fun {sp} hsp => ?_⟩
                      have hownEmbed_sp := hownEmbed; simp only [hsp] at hownEmbed_sp
                      have hpres_sp := hpres_same; simp only [hsp] at hpres_sp
                      obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      cases hown_out_map : mapEffectSpec (selfNodeSlot sp ci.node) sp.pe.own with
                      | none => rw [hown_out_map] at hownEmbed_sp; cases hownEmbed_sp
                      | some ownOuter =>
                        rw [hown_out_map] at hownEmbed_sp
                        simp only [Bool.and_eq_true, Bool.or_eq_true] at hownEmbed_sp
                        obtain ⟨hcoe, hfn_or⟩ := hownEmbed_sp
                        have hown_step_outer := hEmbedOwnStep hsp hlt_a hsub_a hold_a
                          (fun _ _ => rfl) htot_a.1 rfl
                          (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hcoe)
                          (hfn_or.elim .inl (fun hfn_cap => .inr fun PrivE Extra hPlt hEge hnl1 => by
                            obtain ⟨⟨s', op⟩, hmem, hcond⟩ := List.any_eq_true.mp hfn_cap
                            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                            obtain ⟨rfl, hop_own⟩ := hcond
                            rw [hst.links.1 s' op hmem]
                            refine noPrivRef_mono (Q := fun loc => PrivE loc ∨ ε.heap.length ≤ loc) (fun loc hl => ?_)
                              (noPrivRef_union (hnl1 op hop_own) (refsOk_noPrivRef_ge hok₀ (hρ₀ op) (fun _ h => h)))
                            rcases hl with hp | ⟨ho | he, _⟩
                            · exact .inl hp
                            · exact .inr (hst.ownedGe loc ho)
                            · exact .inr (hEge loc he)))
                          ⟨ownOuter, hown_out_map⟩ hown_step
                        refine ⟨fun loc => owned_a loc ∨ (owned_n loc ∧ h_a.length ≤ loc ∧ loc < h_b.length),
                          ?_, ?_, ?_, ?_, ?_,
                          .ownStep hint_a hown_step_outer,
                          boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_sp htot_b⟩
                        · intro loc h; rcases h with ha | ⟨_, hgea, _⟩
                          · exact hge_a loc ha
                          · exact Nat.le_trans hm₀ (Nat.le_trans htot_a.1 hgea)
                        · intro loc h; rcases h with ha | ⟨_, _, hltb⟩
                          · exact Nat.lt_of_lt_of_le (hlt_a loc ha) hown_step.2.1
                          · exact hltb
                        · intro loc h; rcases h with ho | hon
                          · exact .inl (hsub_a loc (.inl ho))
                          · rcases hown_step.2.2.2.2.2.1 loc hon with hom | hnew
                            · exact .inl (hsub_a loc (.inr hom))
                            · exact .inr ⟨hon, hnew⟩
                        · intro loc hlt1 h; rcases h with ha | ⟨_, hgea, _⟩
                          · exact hold_a loc hlt1 ha
                          · exact absurd hlt1 (Nat.not_lt.mpr (Nat.le_trans htot_a.1 hgea))
                        · intro hbef hd_sp hm_sp loc hge hltb
                          by_cases hlta : loc < h_a.length
                          · exact .inl (hbef_a hbef hd_sp hm_sp loc hge hlta)
                          · exact hown_step_outer.2.2.2.2.2.2.1 hd_sp hm_sp loc (Nat.le_of_not_lt hlta) hltb
                    | @cbStep owned_m k r_cb args_cb h_a h_b h12 hk hI ih =>
                      obtain ⟨htot_a, hsp_a⟩ := ih
                      have hk_lt : k < ci.insts.length := by rw [hlen_eq]; exact hk
                      obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[k]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
                      obtain ⟨vs_k, hvs_k, hcv⟩ := hvs_get k ik hik
                      have hvs_mem : vs_k ∈ varSpecs := List.mem_of_getElem? hvs_k
                      dsimp only [I_inner] at hI
                      split at hI; · exact False.elim hI
                      rename_i hcbs_ne
                      obtain ⟨_, hI⟩ := hI
                      rw [hik] at hI
                      unfold checkCallInstVar at hcv
                      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                      obtain ⟨B_k, hB_k, B_at, hB_at, hcv⟩ := hcv
                      cases ik with
                      | empty => exact False.elim hI
                      | closed spec cbSlot polyCodeIdx =>
                        obtain ⟨hsc_a, hlen_ab, ⟨modLoc, hmod_eq, hspec_ab⟩, hanch_ab⟩ := hI
                        simp only [Option.bind_eq_some_iff] at hcv
                        obtain ⟨pce, hpce, hcv⟩ := hcv
                        cases hpcek : pce.kind with
                        | wrapper _ _ _ => rw [hpcek] at hcv; cases hcv
                        | closed codeSpec =>
                          rw [hpcek] at hcv; dsimp only at hcv
                          cases hsp0 : pce.entry.spine.isSome with
                          | true => rw [hsp0] at hcv; cases hcv
                          | false =>
                            rw [hsp0] at hcv
                            simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                            obtain ⟨⟨_, orig⟩, horig, hcv⟩ := hcv
                            obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
                            simp only [Bool.and_eq_true, beq_iff_eq] at hall
                            obtain ⟨⟨⟨horigOk, hcbsOk⟩, ⟨⟨hmapCap, hspecNh⟩, hspecDflt⟩, hwithin⟩, hembedOk⟩ := hall
                            have htot_b : totalSpec.Holds (isConfined s.W) ρ s.h h_b := by
                              refine ⟨Nat.le_trans htot_a.1 hlen_ab, fun loc v hv0 => ?_⟩
                              have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                              obtain ⟨v₁, hv₁, hch₁⟩ := htot_a.2 loc v hv0
                              obtain ⟨v₂, hv₂, hch₂⟩ := hspec_ab.2 loc v₁ hv₁
                              rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt0),
                                  (effectSpec_same_of_noHeap hspecNh (isConfined s.W) ρ htot_a.1).2 loc hlt0] at hch₂
                              have hle := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (isConfined s.W) ρ s.h loc hvs_mem
                              exact ⟨v₂, hv₂, Change.Holds.trans htot_a.1 hch₁ (hch₂.mono hle)⟩
                            refine ⟨htot_b, fun {sp} hsp => ?_⟩
                            have hembed_sp := hembedOk; simp only [hsp] at hembed_sp
                            have hpres_sp := hpres_same; simp only [hsp] at hpres_sp
                            obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
                            let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                            cases hown_out_map : mapEffectSpec (selfNodeSlot sp ci.node) sp.pe.own with
                            | none => rw [hown_out_map] at hembed_sp; cases hembed_sp
                            | some ownOuter =>
                              rw [hown_out_map] at hembed_sp
                              simp only [Bool.and_eq_true] at hembed_sp
                              obtain ⟨hcoe_s, honly_s⟩ := hembed_sp
                              have hown_same_out : ownOuter.Same (isConfined W₀) ρ ε.heap s.h :=
                                effectSpec_same_of_noHeap (mapEffectSpec_readsNoHeap (hsp ▸ sctx).hownNh hown_out_map) (isConfined W₀) ρ hm₀
                              have ⟨hd_oo_eq, hm_oo_eq⟩ := mapEffectSpec_dflt_hasModState_iff hown_out_map
                              obtain ⟨hs_le_at, hs_keep_at, _⟩ := checkOwnEmbed_sound s.ok hρ hm₀ hroles hcf
                                (fun loc hp => hst.privSub loc hp) hold
                                (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_oo_eq.symm.trans hd) (hm_oo_eq.symm.trans hm) loc hge hlt)
                                hown_same_out (hwl ▸ hcoe_s)
                              have hs_le : ∀ loc, loc < ε.heap.length →
                                  (spec.bnd (isConfined s.W) ρ s.h loc).le
                                    (sp.pe.own.bnd (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc) = true := by
                                intro loc hlt0
                                rw [← mapEffectSpec_bnd hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs)]
                                exact hs_le_at loc hlt0
                              have hown_s : sp.pe.own.OwnStep (isConfined W₀) (Target.selfCallEnv sp.receiverless L d)
                                  ε.heap owned_a (fun loc => owned_a loc ∨ (h_a.length ≤ loc ∧ loc < h_b.length)) h_a h_b
                                  (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                                refine ⟨hsc_a, hlen_ab, ?_, ?_, fun _ => .inl, fun _ h => h, fun _ _ _ hge hlt => .inr ⟨hge, hlt⟩, ?_⟩
                                · intro loc v hlt0 hva
                                  have hlt_s : loc < s.h.length := Nat.lt_of_lt_of_le hlt0 hm₀
                                  obtain ⟨v', hvb, hch2⟩ := hspec_ab.2 loc v hva
                                  rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                      (effectSpec_same_of_noHeap hspecNh (isConfined s.W) ρ htot_a.1).2 loc hlt_s] at hch2
                                  exact ⟨v', hvb, Change.Holds.trans (Nat.le_trans hm₀ htot_a.1)
                                    (Change.Holds.refl _ _ _) (hch2.mono (hs_le loc hlt0))⟩
                                · intro loc hlta hk0 _ hm_sp hno_a
                                  have hm_oo : ownOuter.hasModState = false :=
                                    mapEffectSpec_hasModState_false hm_sp hown_out_map
                                  obtain ⟨v, hva⟩ : ∃ v, h_a[loc]? = some v := ⟨h_a[loc], List.getElem?_eq_getElem hlta⟩
                                  obtain ⟨v', hvb, hch⟩ := hspec_ab.2 loc v hva
                                  have hspec_k : spec.bnd modLoc ρ h_a loc = .keep := by
                                    by_cases hlt_s : loc < s.h.length
                                    · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                          (effectSpec_same_of_noHeap hspecNh (isConfined s.W) ρ htot_a.1).2 loc hlt_s]
                                      by_cases hlt0 : loc < ε.heap.length
                                      · have hle := hs_le loc hlt0
                                        rw [hk0 hlt0] at hle
                                        cases hb : spec.bnd (isConfined s.W) ρ s.h loc <;>
                                          simp [hb, Change.le, Change.rank] at hle ⊢
                                      · exact hs_keep_at loc (Nat.le_of_not_lt hlt0) hlt_s
                                          (fun ho => hno_a (hsub_a loc (.inl ho))) (.inl hm_oo)
                                    · exact spec_keep_ge_of_noMod s.ok hρ hspecNh hspecDflt
                                        (by
                                          simp only [PolyCalls.specOnlyPublicOrPriv, Bool.and_eq_true,
                                            List.all_eq_true, Bool.or_eq_true] at honly_s
                                          simp only [EffectSpec.hasModState, List.any_eq_false]
                                          intro ⟨R, c⟩ hmem hbad
                                          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hbad
                                          obtain ⟨rfl, hne⟩ := hbad
                                          rcases honly_s.2 (.modState, c) hmem with (hk' | hp') | hr'
                                          · exact hne (beq_iff_eq.mp hk')
                                          · simp [PolyCalls.isPrivOwnedRegion] at hp'
                                          · simp [PolyCalls.effectRegionRoot] at hr')
                                        (Nat.le_of_not_lt hlt_s)
                                  rw [hspec_k] at hch; simp only [Change.Holds] at hch
                                  rw [hvb, hva, hch]
                                · intro PrivE Extra _ _ hPcov _ hcl_a
                                  have hPcov_at : ∀ loc, loc < ε.heap.length → ¬ PrivE loc → isConfined W₀ loc = false →
                                      ownOuter.bnd (isConfined W₀) ρ ε.heap loc = .keep := by
                                    intro loc hlt0 hnp hnc
                                    rw [mapEffectSpec_bnd hown_out_map (fun _ _ hs => selfNodeSlot_env hst.links hs)]
                                    exact hPcov loc hlt0 hnp hnc
                                  intro m hltb hnpb v hvb x hx l hdl hpl
                                  have hlt_a : m < h_a.length := by
                                    by_cases h : m < h_a.length
                                    · exact h
                                    · exact absurd (.inr (.inl (.inr ⟨Nat.le_of_not_lt h, hltb⟩))) hnpb
                                  obtain ⟨v0, hva⟩ : ∃ v0, h_a[m]? = some v0 := ⟨h_a[m], List.getElem?_eq_getElem hlt_a⟩
                                  obtain ⟨v1, hvb1, hch⟩ := hspec_ab.2 m v0 hva
                                  have hspec_k : spec.bnd modLoc ρ h_a m = .keep :=
                                    specOnlyPublicOrPriv_keep hcf_of hcf_oa
                                      (fun loc hp => hsub_a loc (.inl (hst.privSub loc hp))) hold hroles
                                      honly_s hs_le_at hPcov_at (.inl hspecNh)
                                      (fun h => hnpb (.inl h)) (fun h => hnpb (.inr (.inl (.inl h))))
                                  rw [hspec_k] at hch; simp only [Change.Holds] at hch
                                  have hv_eq : h_a[m]? = some v := by rw [hva, ← hch, ← hvb1, hvb]
                                  have hl_lt_a : l < h_a.length := hsc_a m hlt_a v hv_eq x hx l hdl
                                  have hpl_a : PrivE l ∨ owned_a l ∨ Extra l := by
                                    rcases hpl with h | (h | ⟨hgea, _⟩) | h
                                    · exact .inl h
                                    · exact .inr (.inl h)
                                    · omega
                                    · exact .inr (.inr h)
                                  exact hcl_a m hlt_a (fun h => h.elim (fun a => hnpb (.inl a))
                                    (fun h => h.elim (fun a => hnpb (.inr (.inl (.inl a)))) (fun a => hnpb (.inr (.inr a)))))
                                    v hv_eq x hx l hdl hpl_a
                              refine ⟨fun loc => owned_a loc ∨ (h_a.length ≤ loc ∧ loc < h_b.length), ?_, ?_, ?_, ?_, ?_,
                                .ownStep hint_a hown_s,
                                boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_sp htot_b⟩
                              · intro loc h; rcases h with ha | ⟨hgea, _⟩
                                · exact hge_a loc ha
                                · exact Nat.le_trans hm₀ (Nat.le_trans htot_a.1 hgea)
                              · intro loc h; rcases h with ha | ⟨_, hltb⟩
                                · exact Nat.lt_of_lt_of_le (hlt_a loc ha) hlen_ab
                                · exact hltb
                              · intro loc h; exact .inl (hsub_a loc h)
                              · intro loc hlt1 h; rcases h with ha | ⟨hgea, _⟩
                                · exact hold_a loc hlt1 ha
                                · exact absurd hlt1 (Nat.not_lt.mpr (Nat.le_trans htot_a.1 hgea))
                              · intro hbef hd_sp hm_sp loc hge hltb
                                by_cases hlta : loc < h_a.length
                                · exact .inl (hbef_a hbef hd_sp hm_sp loc hge hlta)
                                · exact .inr ⟨Nat.le_of_not_lt hlta, hltb⟩
                      | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                        obtain ⟨sp, hsp, hI_out, hlen_ab⟩ := hI
                        have hpres_sp := hpres_same; simp only [hsp] at hpres_sp
                        obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
                        let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                        dsimp only at hcv
                        simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                        obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, hcv⟩ := hcv
                        obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
                        have hout_lt : outerVar < sp.pe.bounds.length := (List.getElem?_eq_some_iff.mp hB_out).1
                        have hB_out_mem : B_out ∈ sp.pe.bounds := List.mem_of_getElem? hB_out
                        have hB_out_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_cb args_cb h_a h_b
                          ⟨owned_a, hint_a⟩ (hsame_a B_out hB_out_mem) hI_out
                        have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState) = false := by
                          have hne_list : calleePe.callbacks.filter (·.effectVar == k) ≠ [] := by
                            intro heq; rw [heq] at hcbs_ne; exact hcbs_ne rfl
                          obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                          have hc1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hall).2 cb0 hcb0
                          cases harg : argTms[cb0.param]? with
                          | none => rw [harg] at hc1; cases hc1
                          | some a =>
                            rw [harg] at hc1
                            cases a with
                            | var s' =>
                              simp only [Bool.and_eq_true] at hc1
                              have hcfb := hc1.2
                              simp only [checkForwardBound, Bool.and_eq_true, Bool.not_eq_true'] at hcfb
                              exact hcfb.1.2.1
                            | _ => cases hc1
                        have hB_same_sa := hB_outAt_same hsp hB_out_mem hB_outAt htot_a
                        have htot_b : totalSpec.Holds (isConfined s.W) ρ s.h h_b := by
                          refine ⟨Nat.le_trans htot_a.1 hlen_ab, fun loc v hv0 => ?_⟩
                          have hlt0 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv0).1
                          obtain ⟨v₁, hv₁, hch₁⟩ := htot_a.2 loc v hv0
                          obtain ⟨v₂, hv₂, hch₂⟩ := hB_out_holds.2 loc v₁ hv₁
                          rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch₂
                          have hmod_ind : B_outAt.bnd (isConfined W₀) ρ h_a loc = B_outAt.bnd (isConfined s.W) ρ h_a loc := by
                            unfold EffectSpec.bnd; congr 1
                            simp only [EffectSpec.cov]; congr 1
                            apply List.filter_congr; intro ⟨R, c⟩ hmem
                            cases R with
                            | modState =>
                              have : B_outAt.entries.any (fun (R, _) => R == .modState) = true :=
                                List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
                              rw [this] at hB_noMod; cases hB_noMod
                            | _ => rfl
                          rw [hmod_ind, hB_same_sa.2 loc hlt0] at hch₂
                          have hle := foldl_combineSpecs_ge_mem ownAtCaller varSpecs (isConfined s.W) ρ s.h loc hvs_mem
                          exact ⟨v₂, hv₂, Change.Holds.trans htot_a.1 hch₁ (hch₂.mono hle)⟩
                        refine ⟨htot_b, fun {sp'} hsp' => ?_⟩
                        have hsp_eq : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst hsp_eq
                        refine ⟨owned_a, hge_a, fun loc ho => Nat.lt_of_lt_of_le (hlt_a loc ho) hlen_ab,
                          hsub_a, hold_a, fun ⟨_, hall'⟩ _ _ => ?_,
                          .cbStep hint_a hout_lt hI_out,
                          boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_sp htot_b⟩
                        have := List.all_eq_true.mp hall' (.forwardVar outerVar cbLinkParam freshOwnedSlots) (List.mem_of_getElem? hik)
                        cases this
                      | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
                        obtain ⟨sp, hsp, hsc_a, hlen_ab, ⟨modLoc, orig', capCbIdx', horig', hcapCbEq, hmod_eq, ⟨owned_w, hwrap⟩⟩, hanch_ab⟩ := hI
                        have hpres_sp := hpres_same; simp only [hsp] at hpres_sp
                        obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, hbef_a, hint_a, hsame_a⟩ := hsp_a hsp
                        let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                        dsimp only at hcv
                        simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                        obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, pce, hpce, hcv⟩ := hcv
                        cases hpcek : pce.kind with
                        | closed _ => rw [hpcek] at hcv; cases hcv
                        | wrapper codeExtra capCbIdx codeBound =>
                          have hcap_eq : capCbIdx = capCbIdx' := by
                            have := hcapCbEq pce hpce; rw [hpcek] at this; exact this
                          subst hcap_eq
                          rw [hpcek] at hcv; dsimp only at hcv
                          cases hsp0 : pce.entry.spine.isSome with
                          | true => rw [hsp0] at hcv; cases hcv
                          | false =>
                            rw [hsp0] at hcv
                            simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                            obtain ⟨⟨fst, orig⟩, horig, outerCbSlot, houterCb, hcv⟩ := hcv
                            have hfst : fst = cbSlot := by simpa using List.find?_some horig
                            subst fst
                            obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
                            have horig_eq : orig = orig' := by
                              rw [horig'] at horig; cases horig; rfl
                            subst horig_eq
                            simp only [Bool.and_eq_true, beq_iff_eq] at hall
                            obtain ⟨⟨⟨horigOk, ⟨⟨⟨hmapEx, hmapBd⟩, hextraNh⟩, hextraDflt⟩, hwithin⟩, hembedOk⟩, ⟨hfrExOk, hcbsOk⟩⟩ := hall
                            have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState) = false := by
                              have hne_list : calleePe.callbacks.filter (·.effectVar == k) ≠ [] := by
                                intro heq; rw [heq] at hcbs_ne; exact hcbs_ne rfl
                              obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                              have hc1 := List.all_eq_true.mp hcbsOk cb0 hcb0
                              simp only [Bool.and_eq_true] at hc1
                              have hcfb := hc1.2
                              simp only [checkForwardBound, Bool.and_eq_true, Bool.not_eq_true'] at hcfb
                              exact hcfb.1.2.1
                            cases hown_out_map : mapEffectSpec (selfNodeSlot sp ci.node) sp.pe.own with
                            | none => rw [hown_out_map] at hembedOk; cases hembedOk
                            | some ownOuter =>
                              rw [hown_out_map] at hembedOk
                              simp only [Bool.and_eq_true, Bool.or_eq_true] at hembedOk
                              obtain ⟨hcoe_e, hnl_e⟩ := hembedOk
                              have hcaps_lt : ∀ cs ∈ orig.capSlots, cs < c.context.length := by
                                intro cs hcs
                                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at horigOk
                                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hlen_cap⟩, hzip_cap⟩, _⟩, _⟩ := horigOk
                                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcs
                                have hi' : i < pce.entry.captures.length := by omega
                                have hmem_z : (orig.capSlots[i], pce.entry.captures[i]) ∈ orig.capSlots.zip pce.entry.captures := by
                                  rw [List.mem_iff_getElem]
                                  exact ⟨i, by simp; omega, by simp⟩
                                have hz := hzip_cap _ hmem_z
                                simp only [decide_eq_true_eq] at hz
                                exact hz.1
                              obtain ⟨htot_b, owned', hge', hlt', hsub', hold', hint', hsame'⟩ :=
                                hJoin_embed hsp hB_out hB_outAt hvs_mem hextraNh hextraDflt hB_noMod
                                  (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hcoe_e)
                                  hnl_e hcaps_lt ⟨ownOuter, hown_out_map⟩ hmod_eq
                                  htot_a hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hwrap
                              refine ⟨htot_b, fun {sp'} hsp' => ?_⟩
                              have hsp_eq : sp' = sp := Option.some.inj (hsp'.symm.trans hsp); subst hsp_eq
                              refine ⟨owned', hge', hlt', fun loc h => hsub' loc (h.elim .inl (fun hm => .inr (.inl hm))),
                                hold', fun ⟨_, hall'⟩ _ _ => ?_, hint', hsame'⟩
                              have := List.all_eq_true.mp hall' (.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots) (List.mem_of_getElem? hik)
                              cases this
                  -- 3. `hanch_inner`: every callback in `calleePe.callbacks` is anchored
                  have hanch_inner : ∀ cb ∈ calleePe.callbacks,
                      CallEffects.Anchored (I_inner cb.effectVar)
                        (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1)) := by
                    intro cb hcb P hPcb r_c args_c hPr hPargs h₁ h₂ hPlt hcl hI
                    have hk_lt : cb.effectVar < ci.insts.length := by
                      rw [hlen_eq]; exact of_decide_eq_true (List.all_eq_true.mp hcbs_lt' cb hcb)
                    obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[cb.effectVar]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
                    obtain ⟨_, _, hcv⟩ := hvs_get cb.effectVar ik hik
                    have hcb_in_k : cb ∈ calleePe.callbacks.filter (·.effectVar == cb.effectVar) :=
                      List.mem_filter.mpr ⟨hcb, beq_self_eq_true _⟩
                    dsimp only [I_inner] at hI
                    split at hI; · exact False.elim hI
                    obtain ⟨_, hI⟩ := hI
                    rw [hik] at hI
                    unfold checkCallInstVar at hcv
                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                    obtain ⟨B_k, _, B_at, _, hcv⟩ := hcv
                    cases ik with
                    | empty => exact False.elim hI
                    | closed spec cbSlot polyCodeIdx =>
                      obtain ⟨_, _, _, hanch_ab⟩ := hI
                      simp only [Option.bind_eq_some_iff] at hcv
                      obtain ⟨pce, _, hcv⟩ := hcv
                      cases hpcek : pce.kind with
                      | wrapper _ _ _ => rw [hpcek] at hcv; cases hcv
                      | closed codeSpec =>
                        rw [hpcek] at hcv; dsimp only at hcv
                        cases hsp0 : pce.entry.spine.isSome with
                        | true => rw [hsp0] at hcv; cases hcv
                        | false =>
                          rw [hsp0] at hcv
                          simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                          obtain ⟨⟨_, orig⟩, _, hcv⟩ := hcv
                          obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                          simp only [Bool.and_eq_true, beq_iff_eq] at hall
                          have h1 := List.all_eq_true.mp hall.1.1.2 cb hcb_in_k
                          simp only [Bool.and_eq_true, beq_iff_eq] at h1
                          have hcb_eq : callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1) = ρ cbSlot :=
                            (callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1)
                              (by simp [PolyCalls.callArgSlotOf, h1.1])).symm
                          rw [hcb_eq] at hPcb
                          exact hanch_ab P hPlt hcl hPcb hPr hPargs
                    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                      obtain ⟨sp, hsp, hI_out, _⟩ := hI
                      dsimp only at hcv
                      simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      obtain ⟨B_out, _, B_outAt, _, es, hes, oArr, _, hcv⟩ := hcv
                      obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                      simp only [Bool.and_eq_true] at hall
                      have h1 := List.all_eq_true.mp hall.2 cb hcb_in_k
                      cases harg : argTms[cb.param]? with
                      | none => rw [harg] at h1; cases h1
                      | some a =>
                        rw [harg] at h1
                        cases a with
                        | var s' =>
                          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
                          obtain ⟨⟨⟨rfl, hlink⟩, _⟩, _⟩ := h1
                          have hcb_eq : callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1) = envOf L d es := by
                            rw [← callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1) (s := s')
                              (by simp [PolyCalls.callArgSlotOf, harg])]
                            exact hst.links.1 s' es hlink
                          rw [hcb_eq] at hPcb
                          have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                            simp only [Option.map_eq_some_iff] at hes
                            obtain ⟨⟨k', e'⟩, hfind, rfl⟩ := hes
                            have hpred := List.find?_some hfind
                            simp only [beq_iff_eq] at hpred; subst hpred
                            exact List.mem_of_find?_eq_some hfind
                          exact (hsp ▸ sctx).hanch (outerVar, es) hes_mem P hPcb r_c args_c hPr hPargs h₁ h₂ hPlt hcl hI_out
                        | _ => cases h1
                    | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
                      obtain ⟨sp, hsp, _, _, _, hanch_ab⟩ := hI
                      dsimp only at hcv
                      simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                      obtain ⟨B_out, _, B_outAt, _, es, _, oArr, _, pce, _, hcv⟩ := hcv
                      cases hpcek : pce.kind with
                      | closed _ => rw [hpcek] at hcv; cases hcv
                      | wrapper _ _ _ =>
                        rw [hpcek] at hcv; dsimp only at hcv
                        cases hsp0 : pce.entry.spine.isSome with
                        | true => rw [hsp0] at hcv; cases hcv
                        | false =>
                          rw [hsp0] at hcv
                          simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                          obtain ⟨⟨_, orig⟩, _, outerCbSlot, _, hcv⟩ := hcv
                          obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                          simp only [Bool.and_eq_true] at hall
                          have h1 := List.all_eq_true.mp hall.2.2 cb hcb_in_k
                          simp only [Bool.and_eq_true, beq_iff_eq] at h1
                          have hcb_eq : callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1) = ρ cbSlot :=
                            (callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1)
                              (by simp [PolyCalls.callArgSlotOf, h1.1.1.1])).symm
                          rw [hcb_eq] at hPcb
                          exact hanch_ab P hPlt hcl hPcb hPr hPargs
                  -- Helper: `ClosedOutRef h₁ (Priv ∨ owned_in)` when `anyFresh = true`
                  have hClosed_fresh : ∀ {owned_in : Nat → Prop} {h₁ : Heap},
                      (ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true →
                      (fnSlot < c.context.length && !(conf.at ci.node).holders.contains fnSlot &&
                        (ownAtCaller.dflt == .keep && ownAtCaller.entries.all fun (R, ch) =>
                          ch == .keep || R == .modState || PolyCalls.isPrivOwnedRegion (conf.at ci.node).owned (conf.at ci.node).ownedArr R)) = true →
                      CallEffects.InterleavedAt calleePe.own I_inner calleePe.bounds.length
                        (isConfined s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h
                        (fun P => CallEffects.NoPrivRef P (ρ fnSlot)) owned_in h₁ →
                      CallEffects.ClosedOutRef h₁ (fun l => Priv l ∨ owned_in l) := by
                    intro owned_in h₁ hany hfn_own hrun
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
                      List.all_eq_true, Bool.or_eq_true] at hfn_own
                    obtain ⟨⟨hfn_lt, hfn_nh⟩, ⟨hown_dflt, hown_ents⟩⟩ := hfn_own
                    have hrun_at : CallEffects.InterleavedAt ownAtCaller I_inner calleePe.bounds.length
                        (isConfined s.W) ρ s.h (fun P => CallEffects.NoPrivRef P (ρ fnSlot)) owned_in h₁ :=
                      interleavedAt_mapOwn hown_map (fun _ _ hs => callArgSlotOf_env hs) (fun _ h => h) hrun
                    have hcl0 : CallEffects.ClosedOutRef s.h Priv :=
                      (PolyCalls.closedOutRef_iff_closedOut (heapOk_vals s.ok)).mpr hcf_cl
                    have hnl0 : CallEffects.NoPrivRef Priv (ρ fnSlot) := by
                      have hnh' : fnSlot ∉ (conf.at ci.node).holders := fun hm => by
                        rw [List.contains_iff_mem.mpr hm] at hfn_nh; cases hfn_nh
                      exact (PolyCalls.noPrivRef_iff_noPriv hfnV).mpr (hcf_hl fnSlot hfn_lt hnh')
                    have hcov0 : ∀ l, l < s.h.length → ¬ Priv l → isConfined s.W l = false →
                        ownAtCaller.bnd (isConfined s.W) ρ s.h l = .keep := by
                      intro l _ hnp hnc
                      have hall_k : ∀ c ∈ ownAtCaller.cov (isConfined s.W) ρ s.h l, c = .keep := by
                        intro c hc
                        simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
                        obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
                        rcases hown_ents (R, c') hmem with (rfl | rfl) | hpr
                        · rfl
                        · simp [EffectRegion.mem, hnc] at hRm
                        · exact absurd (PolyCalls.privOwnedRegion_mem_priv hcf_of hcf_oa hpr hRm) hnp
                      unfold EffectSpec.bnd
                      cases hcv : ownAtCaller.cov (isConfined s.W) ρ s.h l with
                      | nil => exact hown_dflt
                      | cons c cs =>
                        exact maxChanges_eq_keep_of_all (fun x hx => hall_k x (by rw [hcv]; exact hx))
                    refine PolyCalls.InterleavedAt.closedOut_preserved (fun l hp => (hcf_bd l hp).2)
                      hcov0 hnl0 hcl0 hI_len (fun k' r_c args_c h_a h_b P hk' hPlt _ hPsub hcl_a hI => ?_) hrun_at
                    have hk'_lt : k' < ci.insts.length := by rw [hlen_eq]; exact hk'
                    obtain ⟨ik', hik'⟩ : ∃ ik', ci.insts[k']? = some ik' := ⟨_, List.getElem?_eq_getElem hk'_lt⟩
                    dsimp only [I_inner] at hI
                    split at hI; · exact False.elim hI
                    rename_i hcbs'_ne
                    obtain ⟨hinert', hI⟩ := hI
                    rw [hik'] at hI
                    -- Extract `freshAnchAll` for `(ik', k')`
                    have hfa_k : ((calleePe.callbacks.filter (·.effectVar == k')).all
                        (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) &&
                        match ik' with
                        | .empty => true
                        | .closed _ cbSlot _ =>
                            cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                        | .joinInline _ _ cbSlot _ _ =>
                            cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                        | .forwardVar _ cbLinkParam _ =>
                            cbLinkParam < c.context.length && !(conf.at ci.node).holders.contains cbLinkParam) = true := by
                      have hfa : (ci.insts.zipIdx.all fun x =>
                          (calleePe.callbacks.filter (·.effectVar == x.2)).isEmpty ||
                          ((calleePe.callbacks.filter (·.effectVar == x.2)).all
                              (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) &&
                            match x.1 with
                            | .empty => true
                            | .closed _ cbSlot _ =>
                                cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                            | .joinInline _ _ cbSlot _ _ =>
                                cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                            | .forwardVar _ cbLinkParam _ =>
                                cbLinkParam < c.context.length && !(conf.at ci.node).holders.contains cbLinkParam)) = true := by
                        rcases Bool.or_eq_true_iff.mp hfreshAnchAll with hno | hyes
                        · rw [Bool.not_eq_true'] at hno
                          obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
                          have hbad := List.any_eq_false.mp hno x hx
                          cases x <;> simp at hxp <;> simp [hxp] at hbad
                        · exact hyes
                      have hmem_z : (ik', k') ∈ ci.insts.zipIdx := by
                        rw [List.mem_iff_getElem]
                        exact ⟨k', by simp [hk'_lt], by
                          rw [List.getElem_zipIdx]
                          simp [(List.getElem?_eq_some_iff.mp hik').2]⟩
                      have h1 := List.all_eq_true.mp hfa (ik', k') hmem_z
                      rcases Bool.or_eq_true_iff.mp h1 with hemp | hok
                      · exact absurd hemp hcbs'_ne
                      · cases ik' <;> exact hok
                    simp only [Bool.and_eq_true] at hfa_k
                    obtain ⟨hPr, hPargs⟩ := hinert' hfa_k.1 P
                    have hslot_np : ∀ sl, (sl < c.context.length && !(conf.at ci.node).holders.contains sl) = true →
                        CallEffects.NoPrivRef P (ρ sl) := by
                      intro sl hsl
                      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsl
                      have hnh' : sl ∉ (conf.at ci.node).holders := fun hm => by
                        rw [List.contains_iff_mem.mpr hm] at hsl; cases hsl.2
                      have hval_sl : isVal (ρ sl) = true := ObjectMerge.meaning_isVal (he.2 sl _ (List.getElem?_eq_getElem hsl.1))
                      exact noPrivRef_mono hPsub
                        (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_sl).mpr (hcf_hl sl hsl.1 hnh'))
                          (refsOk_noPrivRef_ge s.ok (hρ sl) (fun _ h => h)))
                    cases ik' with
                    | empty => exact False.elim hI
                    | closed spec cbSlot _ =>
                      exact hI.2.2.2 P hPlt hcl_a (hslot_np cbSlot hfa_k.2) hPr hPargs
                    | joinInline _ _ cbSlot _ _ =>
                      obtain ⟨_, _, _, _, _, hanch_ab⟩ := hI
                      exact hanch_ab P hPlt hcl_a (hslot_np cbSlot hfa_k.2) hPr hPargs
                    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                      obtain ⟨sp, hsp, hI_out, _⟩ := hI
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      obtain ⟨_, _, hcv'⟩ := hvs_get k' _ hik'
                      unfold checkCallInstVar at hcv'
                      simp only [hsp, opt_some_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv'
                      obtain ⟨_, _, _, _, _, _, _, _, es, hes, _, _, hcv'⟩ := hcv'
                      obtain ⟨hall', _⟩ := opt_ite_some_none hcv'
                      have hne_list : calleePe.callbacks.filter (·.effectVar == k') ≠ [] := by
                        intro heq; rw [heq] at hcbs'_ne; exact hcbs'_ne rfl
                      obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                      have hc1 := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hall').2 cb0 hcb0
                      cases harg : argTms[cb0.param]? with
                      | none => rw [harg] at hc1; cases hc1
                      | some a =>
                        rw [harg] at hc1
                        cases a with
                        | var s' =>
                          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc1
                          obtain ⟨⟨⟨rfl, hlink⟩, _⟩, _⟩ := hc1
                          have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                            simp only [Option.map_eq_some_iff] at hes
                            obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                            have hpred := List.find?_some hfind
                            simp only [beq_iff_eq] at hpred; subst hpred
                            exact List.mem_of_find?_eq_some hfind
                          have hnp_cb : CallEffects.NoPrivRef P (envOf L d es) := by
                            rw [← hst.links.1 s' es hlink]; exact hslot_np s' hfa_k.2
                          exact (hsp ▸ sctx).hanch (outerVar, es) hes_mem P hnp_cb r_c args_c hPr hPargs h_a h_b hPlt hcl_a hI_out
                        | _ => cases hc1
                  -- 4. `hbound_inner`: every `I_inner` step satisfies `calleePe.bounds`
                  have hbound_inner : ∀ idx B, calleePe.bounds[idx]? = some B →
                      ∀ r_c args_c h₁ h₂,
                        CallEffects.Interleaved calleePe.own I_inner calleePe.bounds.length
                          (isConfined s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h h₁
                          (fun P => CallEffects.NoPrivRef P (ρ fnSlot)) →
                        B.Same (isConfined s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h h₁ →
                        I_inner idx r_c args_c h₁ h₂ →
                        B.Holds (isConfined s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) h₁ h₂ := by
                    intro idx B hB r_c args_c h₁ h₂ ⟨owned_1, hrun_1⟩ hBsame hI
                    have hidx_lt : idx < ci.insts.length := by
                      rw [hlen_eq]; exact (List.getElem?_eq_some_iff.mp hB).1
                    obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[idx]? = some ik := ⟨_, List.getElem?_eq_getElem hidx_lt⟩
                    obtain ⟨vs_i, hvs_i, hcv⟩ := hvs_get idx ik hik
                    dsimp only [I_inner] at hI
                    split at hI; · exact False.elim hI
                    rename_i hcbs_ne
                    obtain ⟨hinert_i, hI⟩ := hI
                    rw [hik] at hI
                    unfold checkCallInstVar at hcv
                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                    obtain ⟨B_k, hB_k, B_at, hB_at, hcv⟩ := hcv
                    rw [hB] at hB_k; cases hB_k
                    have hB_same_at : B_at.Same (isConfined s.W) ρ s.h h₁ :=
                      (mapEffectSpec_same_iff hB_at (fun _ _ hs => by rw [hexpr] at hs; exact callArgSlotOf_env hs)).mpr hBsame
                    rw [← mapEffectSpec_holds_iff hB_at (fun _ _ hs => by rw [hexpr] at hs; exact callArgSlotOf_env hs)]
                    cases ik with
                    | empty => exact False.elim hI
                    | closed spec cbSlot polyCodeIdx =>
                      obtain ⟨_, hlen_12, ⟨modLoc, hmod_eq, hspec_12⟩, _⟩ := hI
                      simp only [Option.bind_eq_some_iff] at hcv
                      obtain ⟨pce, _, hcv⟩ := hcv
                      cases hpcek : pce.kind with
                      | wrapper _ _ _ => rw [hpcek] at hcv; cases hcv
                      | closed codeSpec =>
                        rw [hpcek] at hcv; dsimp only at hcv
                        cases hsp0 : pce.entry.spine.isSome with
                        | true => rw [hsp0] at hcv; cases hcv
                        | false =>
                          rw [hsp0] at hcv
                          simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                          obtain ⟨⟨_, orig⟩, _, hcv⟩ := hcv
                          obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                          simp only [Bool.and_eq_true, beq_iff_eq] at hall
                          obtain ⟨⟨_, ⟨⟨_, hspecNh⟩, hspecDflt⟩, hwithin⟩, _⟩ := hall
                          obtain ⟨htot_1, _⟩ := hRun_props hrun_1
                          refine ⟨hlen_12, fun loc v hv₁ => ?_⟩
                          obtain ⟨v₂, hv₂, hch⟩ := hspec_12.2 loc v hv₁
                          by_cases hlt_s : loc < s.h.length
                          · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                (effectSpec_same_of_noHeap hspecNh (isConfined s.W) ρ hB_same_at.1).2 loc hlt_s] at hch
                            rw [hB_same_at.2 loc hlt_s]
                            exact ⟨v₂, hv₂, hch.mono (checkWithinBound_sound s.ok hρ hroles hcf_at hold (hwl ▸ hwithin) loc hlt_s)⟩
                          · have hge_s : s.h.length ≤ loc := Nat.le_of_not_lt hlt_s
                            cases hms : spec.hasModState with
                            | true =>
                              have hmg1 := List.all_eq_true.mp hmodGuardAll (.closed spec cbSlot polyCodeIdx, idx) (by
                                rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt], by simp [(List.getElem?_eq_some_iff.mp hik).2]⟩)
                              rw [hexpr] at hB_at
                              simp only [hms, Bool.not_true, Bool.false_or, hB, Option.bind_some, hB_at] at hmg1
                              have hany := bnd_any_ge_of_guard (htotal_eq ▸ hres_wf) htot_1 hρ hroles hcf_at hold hmg1 hge_s
                              rw [hany]
                              exact ⟨v₂, hv₂, by simp [Change.Holds]⟩
                            | false =>
                              rw [spec_keep_ge_of_noMod s.ok hρ hspecNh hspecDflt hms hge_s] at hch
                              exact ⟨v₂, hv₂, hch.mono (by cases B_at.bnd (isConfined s.W) ρ h₁ loc <;> rfl)⟩
                    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                      obtain ⟨sp, hsp, hI_out, hlen_12⟩ := hI
                      dsimp only at hcv
                      simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, _, hcv⟩ := hcv
                      obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                      simp only [Bool.and_eq_true] at hall
                      obtain ⟨hfrExOk, hcbsOk⟩ := hall
                      have hne_list : calleePe.callbacks.filter (·.effectVar == idx) ≠ [] := by
                        intro heq; rw [heq] at hcbs_ne; exact hcbs_ne rfl
                      obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                      have hc1 := List.all_eq_true.mp hcbsOk cb0 hcb0
                      cases harg : argTms[cb0.param]? with
                      | none => rw [harg] at hc1; cases hc1
                      | some a =>
                        rw [harg] at hc1
                        cases a with
                        | var s' =>
                          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc1
                          obtain ⟨⟨⟨rfl, hlink⟩, _⟩, hcfb⟩ := hc1
                          obtain ⟨_, hsp_1⟩ := hRun_props hrun_1
                          obtain ⟨owned_a, _, _, _, _, _, hint_a, hsame_a⟩ := hsp_1 hsp
                          have hB_out_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_c args_c h₁ h₂
                            ⟨owned_a, hint_a⟩ (hsame_a B_out (List.mem_of_getElem? hB_out)) hI_out
                          refine ⟨hlen_12, fun loc v hv₁ => ?_⟩
                          cases hfr_e : freshOwnedSlots.isEmpty with
                          | true =>
                            obtain ⟨v₂, hv₂, hch⟩ := hB_out_holds.2 loc v hv₁
                            rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch
                            exact ⟨v₂, hv₂, hch.mono (checkForwardBound_bnd hcfb hcf_of hcf_oa (.inl hfr_e))⟩
                          | false =>
                            by_cases hp : Priv loc
                            · have hany : (ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true :=
                                List.any_eq_true.mpr ⟨.forwardVar outerVar s' freshOwnedSlots, List.mem_of_getElem? hik, by simp [hfr_e]⟩
                              rw [hfr_e, Bool.false_or] at hfrExOk
                              have hcl_1 := hClosed_fresh hany hfrExOk hrun_1
                              have hcfb' := hcfb
                              simp only [checkForwardBound, hfr_e, Bool.false_or, Bool.and_eq_true,
                                decide_eq_true_eq, Bool.not_eq_true'] at hcfb'
                              obtain ⟨⟨⟨⟨⟨⟨hinert_cb, hs'_lt⟩, hs'_nh⟩, _⟩, _⟩, _⟩, _⟩ := hcfb'
                              have hs'_nh' : s' ∉ (conf.at ci.node).holders := fun hm => by
                                rw [List.contains_iff_mem.mpr hm] at hs'_nh; cases hs'_nh
                              have hPbd := PolyCalls.InterleavedAt.owned_bounds hI_len
                                (interleavedAt_mapOwn hown_map (fun _ _ hs => callArgSlotOf_env hs) (fun _ h => h) hrun_1)
                              have hlen_s1 := PolyCalls.InterleavedAt.length_le hI_len
                                (interleavedAt_mapOwn hown_map (fun _ _ hs => callArgSlotOf_env hs) (fun _ h => h) hrun_1)
                              have hPlt : ∀ l, Priv l ∨ owned_1 l → l < h₁.length := fun l h =>
                                h.elim (fun h1 => Nat.lt_of_lt_of_le (hcf_bd l h1).2 hlen_s1) (fun h2 => (hPbd l h2).2)
                              have hval_s' : isVal (ρ s') = true := ObjectMerge.meaning_isVal (he.2 s' _ (List.getElem?_eq_getElem hs'_lt))
                              have hPcb : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (envOf L d es) := by
                                rw [← hst.links.1 s' es hlink]
                                exact noPrivRef_mono (fun l h => h.elim .inl (fun h2 => .inr (hPbd l h2).1))
                                  (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_s').mpr (hcf_hl s' hs'_lt hs'_nh'))
                                    (refsOk_noPrivRef_ge s.ok (hρ s') (fun _ h => h)))
                              have hfa_i : (calleePe.callbacks.filter (·.effectVar == idx)).all
                                  (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) = true := by
                                have hfa : (ci.insts.zipIdx.all fun x =>
                                    (calleePe.callbacks.filter (·.effectVar == x.2)).isEmpty ||
                                    ((calleePe.callbacks.filter (·.effectVar == x.2)).all
                                        (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) &&
                                      match x.1 with
                                      | .empty => true
                                      | .closed _ cbSlot _ =>
                                          cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                                      | .joinInline _ _ cbSlot _ _ =>
                                          cbSlot < c.context.length && !(conf.at ci.node).holders.contains cbSlot
                                      | .forwardVar _ cbLinkParam _ =>
                                          cbLinkParam < c.context.length && !(conf.at ci.node).holders.contains cbLinkParam)) = true := by
                                  rcases Bool.or_eq_true_iff.mp hfreshAnchAll with hno | hyes
                                  · rw [Bool.not_eq_true'] at hno
                                    obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
                                    have hbad := List.any_eq_false.mp hno x hx
                                    cases x <;> simp at hxp <;> simp [hxp] at hbad
                                  · exact hyes
                                have hmem_z : (.forwardVar outerVar s' freshOwnedSlots, idx) ∈ ci.insts.zipIdx := by
                                  rw [List.mem_iff_getElem]
                                  exact ⟨idx, by simp [hidx_lt], by rw [List.getElem_zipIdx]; simp [(List.getElem?_eq_some_iff.mp hik).2]⟩
                                rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hfa _ hmem_z) with hemp | hok
                                · exact absurd hemp hcbs_ne
                                · exact (Bool.and_eq_true _ _ |>.mp hok).1
                              obtain ⟨hPr, hPargs⟩ := hinert_i hfa_i (fun l => Priv l ∨ owned_1 l)
                              have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                                simp only [Option.map_eq_some_iff] at hes
                                obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                                have hpred := List.find?_some hfind
                                simp only [beq_iff_eq] at hpred; subst hpred
                                exact List.mem_of_find?_eq_some hfind
                              have hkeep := ((hsp ▸ sctx).hanch (outerVar, es) hes_mem _ hPcb r_c args_c hPr hPargs
                                h₁ h₂ hPlt hcl_1 hI_out).1 loc (.inl hp)
                              exact ⟨v, by rw [hkeep, hv₁], Change.Holds.refl _ _ _⟩
                            · obtain ⟨v₂, hv₂, hch⟩ := hB_out_holds.2 loc v hv₁
                              rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch
                              exact ⟨v₂, hv₂, hch.mono (checkForwardBound_bnd hcfb hcf_of hcf_oa (.inr hp))⟩
                        | _ => cases hc1
                    | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
                      obtain ⟨sp, hsp, ⟨m₁, V₁, hok_1, hρ_1⟩, hlen_12, ⟨modLoc, orig', capCbIdx', horig', hcapCbEq, hmod_eq, ⟨owned_w, hwrap⟩⟩, hanch_ab⟩ := hI
                      dsimp only at hcv
                      simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                      let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                      obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, _, pce, hpce, hcv⟩ := hcv
                      cases hpcek : pce.kind with
                      | closed _ => rw [hpcek] at hcv; cases hcv
                      | wrapper codeExtra capCbIdx codeBound =>
                        have hcap_eq : capCbIdx = capCbIdx' := by
                          have := hcapCbEq pce hpce; rw [hpcek] at this; exact this
                        subst hcap_eq
                        rw [hpcek] at hcv; dsimp only at hcv
                        cases hsp0 : pce.entry.spine.isSome with
                        | true => rw [hsp0] at hcv; cases hcv
                        | false =>
                          rw [hsp0] at hcv
                          simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                          obtain ⟨⟨fst, orig⟩, horig, outerCbSlot, houterCb, hcv⟩ := hcv
                          have hfst : fst = cbSlot := by simpa using List.find?_some horig
                          subst fst
                          obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
                          · have horig_eq : orig = orig' := by rw [horig'] at horig; cases horig; rfl
                            subst horig_eq
                            simp only [Bool.and_eq_true, beq_iff_eq] at hall
                            obtain ⟨⟨⟨horigOk, ⟨⟨⟨_, hmapBd⟩, hextraNh⟩, hextraDflt⟩, hwithin⟩, hembedOk⟩, ⟨hfrExOk, hcbsOk⟩⟩ := hall
                            have hne_list : calleePe.callbacks.filter (·.effectVar == idx) ≠ [] := by
                              intro heq; rw [heq] at hcbs_ne; exact hcbs_ne rfl
                            obtain ⟨cb0, hcb0⟩ := List.exists_mem_of_ne_nil _ hne_list
                            have hc1 := List.all_eq_true.mp hcbsOk cb0 hcb0
                            simp only [Bool.and_eq_true] at hc1
                            have hcfb := hc1.2
                            have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState) = false := by
                              have hcfb' := hcfb
                              simp only [checkForwardBound, Bool.and_eq_true, Bool.not_eq_true'] at hcfb'
                              exact hcfb'.1.2.1
                            cases hown_out_map : mapEffectSpec (selfNodeSlot sp ci.node) sp.pe.own with
                            | none => rw [hown_out_map] at hembedOk; cases hembedOk
                            | some ownOuter =>
                              rw [hown_out_map] at hembedOk
                              simp only [Bool.and_eq_true, Bool.or_eq_true] at hembedOk
                              obtain ⟨hcoe_e, hnl_e⟩ := hembedOk
                              have hcaps_lt : ∀ cs ∈ orig.capSlots, cs < c.context.length := by
                                intro cs hcs
                                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at horigOk
                                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hlen_cap⟩, hzip_cap⟩, _⟩, _⟩ := horigOk
                                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcs
                                have hi' : i < pce.entry.captures.length := by omega
                                have hmem_z : (orig.capSlots[i], pce.entry.captures[i]) ∈ orig.capSlots.zip pce.entry.captures := by
                                  rw [List.mem_iff_getElem]
                                  exact ⟨i, by simp; omega, by simp⟩
                                exact of_decide_eq_true (hzip_cap _ hmem_z).1
                              have hcomb_mem : combineSpecs extra B_outAt ∈ varSpecs :=
                                List.mem_of_getElem? hvs_i
                              obtain ⟨htot_1, hsp_1⟩ := hRun_props hrun_1
                              obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, _, hint_a, hsame_a⟩ := hsp_1 hsp
                              -- Induct on `hwrap`, maintaining `B_at.Holds h₁ h_cur`, `SelfPoly`, and (if `!freshOwnedSlots.isEmpty`) `ClosedOutRef`!
                              have hrun_at := interleavedAt_mapOwn hown_map (fun _ _ hs => callArgSlotOf_env hs) (fun _ h => h) hrun_1
                              have hPbd := PolyCalls.InterleavedAt.owned_bounds hI_len hrun_at
                              have hlen_s1 := PolyCalls.InterleavedAt.length_le hI_len hrun_at
                              have hcl_1_of_fr : freshOwnedSlots.isEmpty = false →
                                  CallEffects.ClosedOutRef h₁ (fun l => Priv l ∨ owned_1 l) := by
                                intro hfr_ne
                                have hany : (ci.insts.any fun | .forwardVar _ _ fr => !fr.isEmpty | .joinInline _ _ _ _ fr => !fr.isEmpty | _ => false) = true :=
                                  List.any_eq_true.mpr ⟨.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots,
                                    List.mem_of_getElem? hik, by simp [hfr_ne]⟩
                                have hfrEx' := hfrExOk
                                rw [hfr_ne, Bool.false_or] at hfrEx'
                                have hfn_own : (fnSlot < c.context.length && !(conf.at ci.node).holders.contains fnSlot &&
                                    (ownAtCaller.dflt == .keep && ownAtCaller.entries.all fun (R, ch) =>
                                      ch == .keep || R == .modState || PolyCalls.isPrivOwnedRegion (conf.at ci.node).owned (conf.at ci.node).ownedArr R)) = true := by
                                  simp only [Bool.and_eq_true] at hfrEx' ⊢; exact hfrEx'.1.1.1
                                exact hClosed_fresh hany hfn_own hrun_1
                              have hwrap_holds :
                                  (h₁.length ≤ h₂.length ∧
                                   ∀ loc v, (freshOwnedSlots.isEmpty = true ∨ ¬ Priv loc) → h₁[loc]? = some v →
                                     ∃ v₂, h₂[loc]? = some v₂ ∧ (B_at.bnd (isConfined s.W) ρ h₁ loc).Holds h₁.length v v₂) ∧
                                  (freshOwnedSlots.isEmpty = false →
                                    CallEffects.ClosedOutRef h₂ (fun l => Priv l ∨ owned_1 l ∨ owned_w l)) := by
                                clear hlen_12 hanch_ab
                                induction hwrap with
                                | refl =>
                                  refine ⟨⟨Nat.le_refl _, fun loc v _ hv => ⟨v, hv, Change.Holds.refl _ _ _⟩⟩, fun hfr_ne => ?_⟩
                                  have hcl_1 := hcl_1_of_fr hfr_ne
                                  intro m hm hnp v hv x hx l hdl hpl
                                  exact hcl_1 m hm (fun h => hnp (h.elim .inl (fun ho => .inr (.inl ho)))) v hv x hx l hdl
                                    (hpl.elim .inl (fun h => h.elim .inr False.elim))
                                | @ownStep owned_w1 owned_w2 h_a h_b h12 hown_w ih =>
                                  obtain ⟨hB_a, hcl_a⟩ := ih
                                  obtain ⟨_, hlen_w, hmod_w, _, _, _, _, hcl_w⟩ := hown_w
                                  have hB_b : h₁.length ≤ h_b.length ∧
                                      ∀ loc v, (freshOwnedSlots.isEmpty = true ∨ ¬ Priv loc) → h₁[loc]? = some v →
                                        ∃ v_b, h_b[loc]? = some v_b ∧ (B_at.bnd (isConfined s.W) ρ h₁ loc).Holds h₁.length v v_b := by
                                    refine ⟨Nat.le_trans hB_a.1 hlen_w, fun loc v hnp_loc hv₁ => ?_⟩
                                    have hlt1 : loc < h₁.length := (List.getElem?_eq_some_iff.mp hv₁).1
                                    obtain ⟨v_a, hva, hch₁⟩ := hB_a.2 loc v hnp_loc hv₁
                                    obtain ⟨v_b, hvb, hch₂⟩ := hmod_w loc v_a hlt1 hva
                                    by_cases hlt_s : loc < s.h.length
                                    · rw [effectSpec_bnd_modLoc_congr (hmod_eq loc hlt_s),
                                          (effectSpec_same_of_noHeap hextraNh (isConfined s.W) ρ hlen_s1).2 loc hlt_s] at hch₂
                                      have hle := checkWithinBound_sound s.ok hρ hroles hcf_at hold (hwl ▸ hwithin) loc hlt_s
                                      have hle' : (extra.bnd (isConfined s.W) ρ s.h loc).le (B_at.bnd (isConfined s.W) ρ s.h loc) = true := by
                                        cases hfr_e : freshOwnedSlots.isEmpty with
                                        | true => simpa [hfr_e] using hle
                                        | false =>
                                          have hnp : ¬ Priv loc := hnp_loc.elim (fun h => by rw [hfr_e] at h; cases h) id
                                          simp only [hfr_e, Bool.false_eq_true, ↓reduceIte] at hle
                                          rwa [stripPrivKeep_bnd_of_not_priv hcf_of hcf_oa hnp] at hle
                                      rw [← hB_same_at.2 loc hlt_s] at hle'
                                      exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_refl _) hch₁ (hch₂.mono hle')⟩
                                    · have hge_s : s.h.length ≤ loc := Nat.le_of_not_lt hlt_s
                                      cases hms : extra.hasModState with
                                      | true =>
                                        have hmg1 := List.all_eq_true.mp hmodGuardAll (.joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots, idx) (by
                                          rw [List.mem_iff_getElem]; exact ⟨idx, by simp [hidx_lt], by simp [(List.getElem?_eq_some_iff.mp hik).2]⟩)
                                        rw [hexpr] at hB_at
                                        simp only [hms, Bool.not_true, Bool.false_or, hB, Option.bind_some, hB_at] at hmg1
                                        have hany := bnd_any_ge_of_guard (htotal_eq ▸ hres_wf) htot_1 hρ hroles hcf_at hold hmg1 hge_s
                                        rw [hany]; exact ⟨v_b, hvb, by simp [Change.Holds]⟩
                                      | false =>
                                        rw [spec_keep_ge_of_noMod s.ok hρ hextraNh hextraDflt hms hge_s] at hch₂
                                        exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_refl _) hch₁
                                          (hch₂.mono (by cases B_at.bnd (isConfined s.W) ρ h₁ loc <;> rfl))⟩
                                  refine ⟨hB_b, fun hfr_ne => ?_⟩
                                  have hcl_a' := hcl_a hfr_ne
                                  rw [hfr_ne, Bool.false_or] at hfrExOk
                                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                                    List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hfrExOk
                                  obtain ⟨⟨⟨_, hcb_lt⟩, hcb_nh⟩, hextra_nl⟩ := hfrExOk
                                  have hPlt1 : ∀ l, Priv l ∨ owned_1 l → l < h₁.length := fun l h =>
                                    h.elim (fun h1 => Nat.lt_of_lt_of_le (hcf_bd l h1).2 hlen_s1) (fun h2 => (hPbd l h2).2)
                                  have hcov1 : ∀ l, l < h₁.length → ¬ (Priv l ∨ owned_1 l) → modLoc l = false →
                                      extra.bnd modLoc ρ h₁ l = .keep := by
                                    intro l _ hnp hnc
                                    have hall_k : ∀ c ∈ extra.cov modLoc ρ h₁ l, c = .keep := by
                                      intro c hc
                                      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
                                      obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
                                      rcases hextra_nl (R, c') hmem with (rfl | rfl) | hpr
                                      · rfl
                                      · simp [EffectRegion.mem, hnc] at hRm
                                      · have hnhR : regionReadsNoHeap R = true := List.all_eq_true.mp hextraNh (R, c') hmem
                                        have hRm_s : R.mem (isConfined s.W) ρ s.h l = true := by
                                          have := regionMem_of_noHeap hnhR (isConfined s.W) ρ s.h h₁ l
                                          cases R with
                                          | modState => simp [PolyCalls.isPrivOwnedRegion] at hpr
                                          | base r => rw [← this]; exact hRm
                                          | reach _ _ => simp [PolyCalls.isPrivOwnedRegion] at hpr
                                        exact absurd (PolyCalls.privOwnedRegion_mem_priv hcf_of hcf_oa hpr hRm_s)
                                          (fun hp => hnp (.inl hp))
                                    unfold EffectSpec.bnd
                                    cases hcv : extra.cov modLoc ρ h₁ l with
                                    | nil => exact hextraDflt
                                    | cons c cs =>
                                      exact maxChanges_eq_keep_of_all (fun x hx => hall_k x (by rw [hcv]; exact hx))
                                  have hnl1 : ∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx →
                                      CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (ρ orig.capSlots[i]) := by
                                    have hcb_nh' : cbSlot ∉ (conf.at ci.node).holders := fun hm => by
                                      rw [List.contains_iff_mem.mpr hm] at hcb_nh; cases hcb_nh
                                    have hval_cb : isVal (ρ cbSlot) = true :=
                                      ObjectMerge.meaning_isVal (he.2 cbSlot _ (List.getElem?_eq_getElem hcb_lt))
                                    have hcb_np : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (ρ cbSlot) :=
                                      noPrivRef_mono (fun l h => h.elim .inl (fun h2 => .inr (hPbd l h2).1))
                                        (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_cb).mpr (hcf_hl cbSlot hcb_lt hcb_nh'))
                                          (refsOk_noPrivRef_ge s.ok (hρ cbSlot) (fun _ h => h)))
                                    obtain ⟨fs, oid, hcb_eq⟩ := hclos cbSlot orig (List.mem_of_find?_eq_some horig)
                                    intro i hi _ x hx l hdl
                                    apply hcb_np x _ l hdl
                                    rw [hcb_eq]
                                    simp only [CallEffects.tmVals, List.mem_cons, List.mem_append]
                                    exact .inr (.inr (mem_tmValsArgs_of_mem (List.mem_map.mpr ⟨orig.capSlots[i], List.getElem_mem hi, rfl⟩) hx))
                                  have hcl_in : CallEffects.ClosedOutRef h_a (fun l => (Priv l ∨ owned_1 l) ∨ owned_w1 l ∨ False) :=
                                    fun a ha hnp u hu y hy b hdb hp =>
                                      hcl_a' a ha (fun h => hnp (h.elim (fun h1 => .inl (.inl h1))
                                        (fun h => h.elim (fun h2 => .inl (.inr h2)) (fun h3 => .inr (.inl h3)))))
                                        u hu y hy b hdb
                                        (hp.elim (fun h => h.elim .inl (fun h2 => .inr (.inl h2)))
                                          (fun h => h.elim (fun h3 => .inr (.inr h3)) False.elim))
                                  have hcl_out := hcl_w (fun l => Priv l ∨ owned_1 l) (fun _ => False)
                                    hPlt1 (fun _ h => False.elim h) hcov1 hnl1 hcl_in
                                  intro m hm hnp v hv x hx l hdl hpl
                                  exact hcl_out m hm (fun h => hnp (h.elim (fun h1 => h1.elim .inl (fun h2 => .inr (.inl h2)))
                                    (fun h => h.elim (fun h3 => .inr (.inr h3)) False.elim)))
                                    v hv x hx l hdl
                                    (hpl.elim (fun h1 => .inl (.inl h1))
                                      (fun h => h.elim (fun h2 => .inl (.inr h2)) (fun h3 => .inr (.inl h3))))
                                | @cbStep owned_w1 _ r_o args_o h_a h_b h12 _ hI_o ih =>
                                  obtain ⟨hB_a, hcl_a⟩ := ih
                                  obtain ⟨_, owned_wa, _, _, _, _, hint_wa, hsame_wa⟩ :=
                                    hJoin_embed hsp hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod
                                      (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hcoe_e)
                                      hnl_e hcaps_lt ⟨ownOuter, hown_out_map⟩ hmod_eq
                                      htot_1 hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) h12
                                  have hB_out_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_o args_o h_a h_b
                                    ⟨owned_wa, hint_wa⟩ (hsame_wa B_out (List.mem_of_getElem? hB_out)) hI_o.1
                                  have hB_same_1a_or : B_outAt.Same modLoc ρ h₁ h_a ∨ B_at.Same (isConfined s.W) ρ h₁ h_a := by
                                    rcases Bool.or_eq_true _ _ |>.mp hmapBd with hcb_top | hmapBd'
                                    · simp only [Bool.and_eq_true, beq_iff_eq] at hcb_top
                                      have hall_keep : B_at.entries.all (fun (R, c) =>
                                          c == .keep && (regionReadsNoHeap R || match R with | .reach _ _ => true | _ => false)) = true := by
                                        rw [List.all_eq_true]
                                        intro ⟨R, ch⟩ hmem
                                        have h1 := List.all_eq_true.mp hcb_top.2 (R, ch) hmem
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1 ⊢
                                        refine ⟨h1.1, h1.2.elim .inl (fun h2 => .inr ?_)⟩
                                        cases R <;> simp at h2 ⊢
                                      refine .inr (same_of_holds_allKeep hok_1 hρ_1 hcb_top.1.2 hall_keep ?_ hB_a.1 hB_a.2)
                                      intro x acc ch hmem m hm
                                      cases hfr_e : freshOwnedSlots.isEmpty with
                                      | true => exact .inl rfl
                                      | false =>
                                        right
                                        have h1 := List.all_eq_true.mp hcb_top.2 (.reach x acc, ch) hmem
                                        simp only [Bool.and_eq_true, regionReadsNoHeap, Bool.false_or,
                                          hfr_e, decide_eq_true_eq, Bool.not_eq_true'] at h1
                                        obtain ⟨hx_lt, hx_nh⟩ := h1.2
                                        have hx_nh' : x ∉ (conf.at ci.node).holders := fun hm' => by
                                          rw [List.contains_iff_mem.mpr hm'] at hx_nh; cases hx_nh
                                        have hval_x : isVal (ρ x) = true :=
                                          ObjectMerge.meaning_isVal (he.2 x _ (List.getElem?_eq_getElem hx_lt))
                                        have hx_np : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (ρ x) :=
                                          noPrivRef_mono (fun l h => h.elim .inl (fun h2 => .inr (hPbd l h2).1))
                                            (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_x).mpr (hcf_hl x hx_lt hx_nh'))
                                              (refsOk_noPrivRef_ge s.ok (hρ x) (fun _ h => h)))
                                        have hcl_1' := (PolyCalls.closedOutRef_iff_closedOut (heapOk_vals hok_1)).mp (hcl_1_of_fr hfr_e)
                                        have hno := PolyCalls.noPriv_reachMem hcl_1' ((PolyCalls.noPrivRef_iff_noPriv hval_x).mp hx_np) hm
                                        exact fun hp => hno (.inl hp)
                                    · by_cases hcb_eq : codeBound = ⟨[], .any⟩
                                      · subst hcb_eq
                                        have hBout : ⟨[], .any⟩ = B_outAt := by
                                          simpa [mapEffectSpec] using hmapBd'
                                        rw [← hBout]
                                        exact .inl ⟨hB_a.1, fun _ _ => rfl⟩
                                      · exact .inl (hI_o.2.2.1 (fun pce' hpce' => by
                                          rw [hpce] at hpce'; cases hpce'; rw [hpcek]; exact hcb_eq) B_out B_outAt hB_out hB_outAt)
                                  have hB_mod_eq : ∀ h_x loc, B_outAt.bnd (isConfined W₀) ρ h_x loc = B_outAt.bnd modLoc ρ h_x loc := by
                                    intro h_x loc
                                    unfold EffectSpec.bnd; congr 1
                                    simp only [EffectSpec.cov]; congr 1
                                    apply List.filter_congr; intro ⟨R, c⟩ hmem
                                    cases R with
                                    | modState =>
                                      have : B_outAt.entries.any (fun (R, _) => R == .modState) = true :=
                                        List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
                                      rw [this] at hB_noMod; cases hB_noMod
                                    | _ => rfl
                                  have hanch_o : freshOwnedSlots.isEmpty = false →
                                      (∀ l, (Priv l ∨ owned_1 l ∨ owned_w1 l) → h_b[l]? = h_a[l]?) ∧
                                      CallEffects.ClosedOutRef h_b (fun l => Priv l ∨ owned_1 l ∨ owned_w1 l) := by
                                    intro hfr_ne
                                    have hcl_a' := hcl_a hfr_ne
                                    have hcfb' := hcfb
                                    simp only [checkForwardBound, hfr_ne, Bool.false_or, Bool.and_eq_true,
                                      decide_eq_true_eq, Bool.not_eq_true'] at hcfb'
                                    obtain ⟨⟨⟨⟨⟨⟨hinert_out, hocs_lt⟩, hocs_nh⟩, _⟩, _⟩, _⟩, _⟩ := hcfb'
                                    have hocs_nh' : outerCbSlot ∉ (conf.at ci.node).holders := fun hm => by
                                      rw [List.contains_iff_mem.mpr hm] at hocs_nh; cases hocs_nh
                                    have hlen_1a := PolyCalls.InterleavedAt.length_le (fun _ _ _ _ _ _ h => h.2.1) h12
                                    have hbd_w := PolyCalls.InterleavedAt.owned_bounds (fun _ _ _ _ _ _ h => h.2.1) h12
                                    have hPlt_a : ∀ l, Priv l ∨ owned_1 l ∨ owned_w1 l → l < h_a.length := fun l h =>
                                      h.elim (fun h1 => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (hcf_bd l h1).2 hlen_s1) hlen_1a)
                                        (fun h => h.elim (fun h2 => Nat.lt_of_lt_of_le (hPbd l h2).2 hlen_1a)
                                          (fun h3 => (hbd_w l h3).2))
                                    have hPsub_s : ∀ l, Priv l ∨ owned_1 l ∨ owned_w1 l → Priv l ∨ s.h.length ≤ l := fun l h =>
                                      h.elim .inl (fun h => h.elim (fun h2 => .inr (hPbd l h2).1)
                                        (fun h3 => .inr (Nat.le_trans hlen_s1 (hbd_w l h3).1)))
                                    have hlink_ocs : (outerCbSlot, es) ∈ (sp.links.at ci.node).links := by
                                      simp only [List.contains_iff_mem] at horigOk
                                      exact horigOk.1.2
                                    have hval_ocs : isVal (ρ outerCbSlot) = true :=
                                      ObjectMerge.meaning_isVal (he.2 outerCbSlot _ (List.getElem?_eq_getElem hocs_lt))
                                    have hPcb : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l ∨ owned_w1 l) (envOf L d es) := by
                                      rw [← hst.links.1 outerCbSlot es hlink_ocs]
                                      exact noPrivRef_mono hPsub_s
                                        (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_ocs).mpr (hcf_hl outerCbSlot hocs_lt hocs_nh'))
                                          (refsOk_noPrivRef_ge s.ok (hρ outerCbSlot) (fun _ h => h)))
                                    obtain ⟨hPr_o, hPargs_o⟩ := hI_o.2.2.2 es hes hinert_out (fun l => Priv l ∨ owned_1 l ∨ owned_w1 l)
                                    have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                                      simp only [Option.map_eq_some_iff] at hes
                                      obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                                      have hpred := List.find?_some hfind
                                      simp only [beq_iff_eq] at hpred; subst hpred
                                      exact List.mem_of_find?_eq_some hfind
                                    exact (hsp ▸ sctx).hanch (outerVar, es) hes_mem _ hPcb r_o args_o hPr_o hPargs_o
                                      h_a h_b hPlt_a hcl_a' hI_o.1
                                  refine ⟨⟨Nat.le_trans hB_a.1 hI_o.2.1, fun loc v hnp_loc hv₁ => ?_⟩, fun hfr_ne => (hanch_o hfr_ne).2⟩
                                  have hlt1 : loc < h₁.length := (List.getElem?_eq_some_iff.mp hv₁).1
                                  obtain ⟨v_a, hva, hch₁⟩ := hB_a.2 loc v hnp_loc hv₁
                                  obtain ⟨v_b, hvb, hch₂⟩ := hB_out_holds.2 loc v_a hva
                                  rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs)] at hch₂
                                  rcases hB_same_1a_or with hB_same_1a | hB_at_same
                                  · rw [hB_mod_eq h_a loc, hB_same_1a.2 loc hlt1, ← hB_mod_eq h₁ loc] at hch₂
                                    have hle := checkForwardBound_bnd hcfb hcf_of hcf_oa hnp_loc
                                      (modLoc₀ := isConfined W₀) (modLoc₁ := isConfined s.W) (h₁ := h₁) (m := loc)
                                    exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_trans hB_a.1 (Nat.le_refl _)) hch₁ (hch₂.mono hle)⟩
                                  · have hle := checkForwardBound_bnd hcfb hcf_of hcf_oa hnp_loc
                                      (modLoc₀ := isConfined W₀) (modLoc₁ := isConfined s.W) (h₁ := h_a) (m := loc)
                                    rw [hB_at_same.2 loc hlt1] at hle
                                    exact ⟨v_b, hvb, Change.Holds.trans (Nat.le_trans hB_a.1 (Nat.le_refl _)) hch₁ (hch₂.mono hle)⟩
                              refine ⟨hwrap_holds.1.1, fun loc v hv₁ => ?_⟩
                              cases hfr_e : freshOwnedSlots.isEmpty with
                              | true => exact hwrap_holds.1.2 loc v (.inl hfr_e) hv₁
                              | false =>
                                by_cases hp : Priv loc
                                · have hfrEx' := hfrExOk
                                  rw [hfr_e, Bool.false_or] at hfrEx'
                                  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hfrEx'
                                  obtain ⟨⟨⟨_, hcb_lt⟩, hcb_nh⟩, _⟩ := hfrEx'
                                  have hcb_nh' : cbSlot ∉ (conf.at ci.node).holders := fun hm => by
                                    rw [List.contains_iff_mem.mpr hm] at hcb_nh; cases hcb_nh
                                  have hval_cb : isVal (ρ cbSlot) = true :=
                                    ObjectMerge.meaning_isVal (he.2 cbSlot _ (List.getElem?_eq_getElem hcb_lt))
                                  have hPlt1 : ∀ l, Priv l ∨ owned_1 l → l < h₁.length := fun l h =>
                                    h.elim (fun h1 => Nat.lt_of_lt_of_le (hcf_bd l h1).2 hlen_s1) (fun h2 => (hPbd l h2).2)
                                  have hcb_np : CallEffects.NoPrivRef (fun l => Priv l ∨ owned_1 l) (ρ cbSlot) :=
                                    noPrivRef_mono (fun l h => h.elim .inl (fun h2 => .inr (hPbd l h2).1))
                                      (noPrivRef_union ((PolyCalls.noPrivRef_iff_noPriv hval_cb).mpr (hcf_hl cbSlot hcb_lt hcb_nh'))
                                        (refsOk_noPrivRef_ge s.ok (hρ cbSlot) (fun _ h => h)))
                                  have hinert_all : (calleePe.callbacks.filter (·.effectVar == idx)).all
                                      (fun cb => PolyCalls.isInertCbParam G (paramTys.getD cb.param [])) = true := by
                                    rw [List.all_eq_true]
                                    intro cb hcbm
                                    have hcb1 := List.all_eq_true.mp hcbsOk cb hcbm
                                    simp only [Bool.and_eq_true, hfr_e, Bool.false_or] at hcb1
                                    exact hcb1.1.2
                                  obtain ⟨hPr_c, hPargs_c⟩ := hinert_i hinert_all (fun l => Priv l ∨ owned_1 l)
                                  have hkeep := (hanch_ab (fun l => Priv l ∨ owned_1 l) hPlt1 (hcl_1_of_fr hfr_e) hcb_np hPr_c hPargs_c).1 loc (.inl hp)
                                  exact ⟨v, by rw [hkeep, hv₁], Change.Holds.refl _ _ _⟩
                                · exact hwrap_holds.1.2 loc v (.inr hp) hv₁
                  -- 5. `hcbOk_inner`: calling any callback of `calleePe` satisfies `I_inner`
                  have hcbOk_inner : ∀ cb ∈ calleePe.callbacks,
                      let cbVal := callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ)) (cb.param + 1)
                      cbVal ≠ .undef → cbVal ≠ .nul →
                      ∀ (m' : Nat) (hm' : m' < s.n) (V' : WorldT m'), WExt (trunc m' (Nat.le_of_lt hm') s.W) V' →
                        WorldAdm V' → ∀ (h₁ : Heap), HeapOk m' V' h₁ → RefsOk V' cbVal →
                          CallEffects.Interleaved calleePe.own I_inner calleePe.bounds.length
                            (isConfined s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h h₁
                            (fun P => CallEffects.NoPrivRef P (ρ fnSlot)) →
                          (∀ B, calleePe.bounds[cb.effectVar]? = some B →
                            B.Same (isConfined s.W) (callEnv (instantiate 0 ρ recvTm) (argTms.map (instantiate 0 ρ))) s.h h₁) →
                          ∀ r_c, isVal r_c = true → (cbSigs_inner cb.param).1 m' V' r_c → RefsOk V' r_c →
                          ∀ args_c, CallArguments.Values args_c → (∀ a ∈ args_c, RefsOk V' a) →
                            (cbSigs_inner cb.param).2 m' V' args_c →
                            ∃ res_c, CallArguments.Invoke ⟨cbVal, r_c, args_c⟩ res_c ∧
                              SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True)
                                (fun _ _ h₂ _ => I_inner cb.effectVar r_c args_c h₁ h₂)
                                (fun _ _ _ _ => True) m' V' h₁ res_c := by
                    intro cb hcb cbVal hne_u hne_n m' hm' V' hW' hadm' h₁ hok₁ hcbR ⟨owned_1, hrun_1⟩ hBsame
                      r_c hr_val hr_sig hr_ref args_c ha_val ha_ref ha_sig
                    have hk_lt : cb.effectVar < ci.insts.length := by
                      rw [hlen_eq]; exact of_decide_eq_true (List.all_eq_true.mp hcbs_lt' cb hcb)
                    obtain ⟨ik, hik⟩ : ∃ ik, ci.insts[cb.effectVar]? = some ik := ⟨_, List.getElem?_eq_getElem hk_lt⟩
                    obtain ⟨vs_i, hvs_i, hcv⟩ := hvs_get cb.effectVar ik hik
                    have hcb_in_k : cb ∈ calleePe.callbacks.filter (·.effectVar == cb.effectVar) :=
                      List.mem_filter.mpr ⟨hcb, beq_self_eq_true _⟩
                    have hcbs_ne : (calleePe.callbacks.filter (·.effectVar == cb.effectVar)).isEmpty = false := by
                      cases h : (calleePe.callbacks.filter (·.effectVar == cb.effectVar)).isEmpty with
                      | false => rfl
                      | true => rw [List.isEmpty_iff.mp h] at hcb_in_k; cases hcb_in_k
                    have hinert_cb : InertArgs cb.effectVar r_c args_c := by
                      intro hall_in P
                      have hin1 := List.all_eq_true.mp hall_in cb hcb_in_k
                      dsimp only [cbSigs_inner] at hr_sig ha_sig
                      cases hu : extractCbArrowUnique G (paramTys.getD cb.param []) with
                      | none => rw [hu] at hr_sig; exact False.elim hr_sig
                      | some pair =>
                        rw [hu] at hr_sig ha_sig
                        have ⟨h1, h2⟩ := PolyCalls.isInertCbParam_sound hin1 (extractCbArrowUnique_exists hu) P
                        exact ⟨h1 m' V' r_c hr_sig, h2 m' V' args_c ha_sig⟩
                    have hsc_1 : CallEffects.HeapScoped h₁ := heapOk_scoped hok₁
                    have hmod_V' : ∀ m, m < s.h.length → isConfined V' m = isConfined s.W m :=
                      wext_isConfined_eq s.ok hW'
                    unfold checkCallInstVar at hcv
                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcv
                    obtain ⟨B_k, hB_k, B_at, hB_at, hcv⟩ := hcv
                    cases ik with
                    | empty =>
                      dsimp only at hcv
                      obtain ⟨hok_e, _⟩ := opt_ite_some_none hcv
                      have h1 := List.all_eq_true.mp hok_e cb hcb_in_k
                      simp only [Bool.and_eq_true] at h1
                      have h2 := h1.2
                      cases harg : argTms[cb.param]? with
                      | none =>
                        have hcb_u : cbVal = .undef := by
                          simp [cbVal, callEnv, List.getD_eq_getElem?_getD, harg]
                        exact absurd hcb_u hne_u
                      | some a =>
                        rw [harg] at h2
                        have hcb_a : cbVal = instantiate 0 ρ a := by
                          simp [cbVal, callEnv, List.getD_eq_getElem?_getD, harg]
                        cases a with
                        | undef => exact absurd (by simpa [instantiate] using hcb_a) hne_u
                        | nul => exact absurd (by simpa [instantiate] using hcb_a) hne_n
                        | var sl =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                          obtain ⟨⟨hsl, hpl⟩, huon⟩ := h2
                          have hcb_sl : cbVal = ρ sl := by simpa [instantiate] using hcb_a
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl, Option.getD_some] at hpl huon
                          rcases PolyCalls.isUndefOrNulTy_sound hpl huon (he.2 sl _ (List.getElem?_eq_getElem hsl)) with hu | hn
                          · exact absurd (hcb_sl.trans hu) hne_u
                          · exact absurd (hcb_sl.trans hn) hne_n
                        | _ => cases h2
                    | closed spec cbSlot polyCodeIdx =>
                      dsimp only at hcv
                      simp only [Option.bind_eq_some_iff] at hcv
                      obtain ⟨pce, hpce, hcv⟩ := hcv
                      cases hpcek : pce.kind with
                      | wrapper _ _ _ => rw [hpcek] at hcv; cases hcv
                      | closed codeSpec =>
                        rw [hpcek] at hcv; dsimp only at hcv
                        cases hsp0 : pce.entry.spine.isSome with
                        | true => rw [hsp0] at hcv; cases hcv
                        | false =>
                          rw [hsp0] at hcv
                          simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                          obtain ⟨⟨fst, orig⟩, horig, hcv⟩ := hcv
                          have hfst : fst = cbSlot := by simpa using List.find?_some horig
                          subst fst
                          obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                          simp only [Bool.and_eq_true, beq_iff_eq] at hall
                          obtain ⟨⟨⟨horigOk, hcbsOk⟩, ⟨⟨hmapCap, _⟩, _⟩, _⟩, _⟩ := hall
                          have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
                          simp only [Bool.and_eq_true, beq_iff_eq] at h1
                          have hcb_eq : cbVal = ρ cbSlot :=
                            (callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1)
                              (by simp [PolyCalls.callArgSlotOf, h1.1])).symm
                          obtain ⟨fs, oid, hcl_eq⟩ := hclos cbSlot orig (List.mem_of_find?_eq_some horig)
                          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at horigOk
                          obtain ⟨⟨⟨⟨⟨⟨⟨ha_eq, he_eq⟩, hk_eq⟩, hst_eq⟩, hkd_eq⟩, hrst_eq⟩, hlen_cap⟩, hzip_cap⟩ := horigOk
                          have hcb_obj : cbVal = .objAt fs (.graph pce.entry.arity pce.entry.exprs pce.entry.conts
                              pce.entry.start (orig.capSlots.map ρ) .call false orig.comp) oid := by
                            rw [hcb_eq, hcl_eq, ha_eq, he_eq, hk_eq, hst_eq, hkd_eq, hrst_eq]
                          have hinv : CallArguments.Invoke ⟨cbVal, r_c, args_c⟩
                              (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts pce.entry.start
                                (orig.capSlots.map ρ) cbVal false orig.comp r_c args_c) := by
                            rw [hcb_obj]; exact .graph hr_val ha_val rfl
                          refine ⟨_, hinv, ?_⟩
                          have hge_ref : RefsOk V' (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts
                              pce.entry.start (orig.capSlots.map ρ) cbVal false orig.comp r_c args_c) :=
                            graphEntry_refsOk hcb_obj hcbR hr_ref ha_ref
                          have hcaps_val : ∀ c ∈ orig.capSlots.map ρ, isVal c = true := by
                            intro v hv; obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hv
                            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsl
                            have hi' : i < pce.entry.captures.length := by omega
                            have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                              rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                            simp only [decide_eq_true_eq] at hz
                            exact ObjectMerge.meaning_isVal (he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hz.1))
                          have hcaps_ty : ∀ i (hi : i < (orig.capSlots.map ρ).length),
                              meaning G (pce.entry.captures.getD i []) m' V' (orig.capSlots.map ρ)[i] := by
                            intro i hi
                            simp only [List.length_map] at hi
                            have hi' : i < pce.entry.captures.length := by omega
                            have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                              rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                            simp only [decide_eq_true_eq] at hz
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]
                            have hty_s := he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hz.1)
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz.1, Option.getD_some] at hz
                            rw [← hz.2]
                            exact (meaning_adm G _).mono m' _ V' hW' _
                              ((meaning_adm G _).down_le s.n m' (Nat.le_of_lt hm') s.W _ hty_s)
                          have ⟨hr_e, ha_e⟩ : meaning G pce.entry.row.receiver m' V' r_c ∧
                              ArgsShort (pce.entry.row.arguments.map (meaning G)) m' V' args_c := by
                            dsimp only [cbSigs_inner] at hr_sig ha_sig
                            rw [h1.2] at hr_sig ha_sig
                            exact ⟨hr_sig.2, ha_sig⟩
                          have hpce_s := (hpolyCodes pce (List.mem_of_getElem? hpce)).2
                          rw [hpcek] at hpce_s
                          have hsafe_raw := hpce_s m' V' h₁ r_c args_c (orig.capSlots.map ρ) cbVal orig.comp
                            hadm' hok₁ hr_val ha_val hcaps_val (hcb_obj ▸ by simp [isVal]) (hcb_eq ▸ he.1 cbSlot) hge_ref hr_e ha_e
                            (by simp [hlen_cap]) hcaps_ty
                          have hsafe_anch := invoke_anchored_safe hadm' hok₁ hinv hsafe_raw
                          refine SafePostExcV.weaken (fun k'' V'' h₂ u ⟨hspec_c, hlen_12, hanch_12⟩ => ?_)
                            (fun _ _ _ _ _ => trivial) hsafe_anch
                          dsimp only [I_inner]
                          rw [hcbs_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hik]
                          refine ⟨hinert_cb, hsc_1, hlen_12, ⟨isConfined V', hmod_V', ?_⟩, hcb_eq ▸ hanch_12⟩
                          refine (mapEffectSpec_holds_iff hmapCap (fun pos sl hpos => ?_)).mpr hspec_c
                          split at hpos
                          · rename_i hge_p
                            have hlt_c : pos - (1 + pce.entry.arity) < orig.capSlots.length := (List.getElem?_eq_some_iff.mp hpos).1
                            have hsl_eq : orig.capSlots[pos - (1 + pce.entry.arity)] = sl := (List.getElem?_eq_some_iff.mp hpos).2
                            have hlen_p : (r_c :: CallArguments.parameters pce.entry.arity args_c).length = 1 + pce.entry.arity := by
                              simp [parameters_len]; omega
                            simp only [envOf]
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [parameters_len]; omega), Option.getD_some]
                            rw [List.getElem_append_right (by omega)]
                            rw [List.getElem_append_left (by simp [hlen_p]; omega)]
                            rw [List.getElem_map]
                            have hidx_eq : pos - (r_c :: CallArguments.parameters pce.entry.arity args_c).length =
                                pos - (1 + pce.entry.arity) := by omega
                            simp only [hidx_eq, hsl_eq]
                          · cases hpos
                    | forwardVar outerVar cbLinkParam freshOwnedSlots =>
                      dsimp only at hcv
                      cases hsp : g.selfPoly with
                      | none => rw [hsp] at hcv; cases hcv
                      | some sp =>
                        simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                        obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, hcv⟩ := hcv
                        obtain ⟨hall, _⟩ := opt_ite_some_none hcv
                        simp only [Bool.and_eq_true] at hall
                        have h1 := List.all_eq_true.mp hall.2 cb hcb_in_k
                        cases harg : argTms[cb.param]? with
                        | none => rw [harg] at h1; cases h1
                        | some a =>
                          rw [harg] at h1
                          cases a with
                          | var s' =>
                            simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
                            obtain ⟨⟨⟨rfl, hlink⟩, harr_eq⟩, hcfb⟩ := h1
                            let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                            have hcb_eq : cbVal = envOf L d es := by
                              dsimp only [cbVal]
                              rw [← callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1) (s := s')
                                (by simp [PolyCalls.callArgSlotOf, harg])]
                              exact hst.links.1 s' es hlink
                            have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                              simp only [Option.map_eq_some_iff] at hes
                              obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                              have hpred := List.find?_some hfind
                              simp only [beq_iff_eq] at hpred; subst hpred
                              exact List.mem_of_find?_eq_some hfind
                            obtain ⟨_, hsp_1⟩ := hRun_props hrun_1
                            obtain ⟨owned_a, _, _, _, _, _, hint_a, hsame_a⟩ := hsp_1 hsp
                            have hsig_eq : (cbSigs_inner cb.param).1 m' V' r_c ∧ (cbSigs_inner cb.param).2 m' V' args_c →
                                ((hsp ▸ sctx).cbSigs es).1 m' V' r_c ∧ ((hsp ▸ sctx).cbSigs es).2 m' V' args_c := by
                              intro ⟨hr1, ha1⟩
                              dsimp only [cbSigs_inner] at hr1 ha1
                              rw [harr_eq] at hr1 ha1
                              have hcb_out_sig := (hsp ▸ sctx).hcbSigs (outerVar, es) hes_mem
                              obtain ⟨hrc_eq, harg_eq⟩ := PolyCalls.extractCbArrowUnique_unique hoArr hcb_out_sig
                              rw [hrc_eq, harg_eq]; exact ⟨hr1, ha1⟩
                            obtain ⟨hr_o, ha_o⟩ := hsig_eq ⟨hr_sig, ha_sig⟩
                            have hm'_lt : m' < k₀ := Nat.lt_of_lt_of_le hm' hle_n
                            have hW'_0 : WExt (trunc m' (Nat.le_of_lt hm'_lt) W₀) V' :=
                              WExt_trans (by simpa [trunc_trunc] using WExt_trunc (Nat.le_of_lt hm') hwext) hW'
                            obtain ⟨res_c, hinv, hsafe⟩ := (hsp ▸ sctx).hcbOk (outerVar, es) hes_mem
                              (hcb_eq ▸ hne_u) (hcb_eq ▸ hne_n) m' hm'_lt V' hW'_0 hadm' h₁ hok₁ (hcb_eq ▸ hcbR)
                              ⟨owned_a, hint_a⟩ (fun B hB' => hsame_a B (List.mem_of_getElem? hB'))
                              r_c hr_val hr_o hr_ref args_c ha_val ha_ref ha_o
                            have hsafe_st := PolyCalls.safePostExcV_with_steps hsafe
                            refine ⟨res_c, hcb_eq ▸ hinv, SafePostExcV.weaken (fun k'' V'' h₂ u ⟨hIo, _, _, hsteps⟩ => ?_)
                              (fun _ _ _ _ _ => trivial) hsafe_st⟩
                            dsimp only [I_inner]
                            rw [hcbs_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hik]
                            exact ⟨hinert_cb, sp, hsp, hIo, steps_length_le_poly hsteps⟩
                          | _ => cases h1
                    | joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
                      dsimp only at hcv
                      cases hsp : g.selfPoly with
                      | none => rw [hsp] at hcv; cases hcv
                      | some sp =>
                        simp only [hsp, opt_some_bind, Option.bind_eq_some_iff] at hcv
                        obtain ⟨B_out, hB_out, B_outAt, hB_outAt, es, hes, oArr, hoArr, pce, hpce, hcv⟩ := hcv
                        cases hpcek : pce.kind with
                        | closed _ => rw [hpcek] at hcv; cases hcv
                        | wrapper codeExtra capCbIdx codeBound =>
                          rw [hpcek] at hcv; dsimp only at hcv
                          cases hsp0 : pce.entry.spine.isSome with
                          | true => rw [hsp0] at hcv; cases hcv
                          | false =>
                            rw [hsp0] at hcv
                            simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hcv
                            obtain ⟨⟨fst, orig⟩, horig, outerCbSlot, houterCb, hcv⟩ := hcv
                            have hfst : fst = cbSlot := by simpa using List.find?_some horig
                            subst fst
                            obtain ⟨hall, rfl⟩ := opt_ite_some_none hcv
                            simp only [Bool.and_eq_true, beq_iff_eq] at hall
                            obtain ⟨⟨⟨horigOk, ⟨⟨⟨hmapEx, hmapBd⟩, hextraNh⟩, hextraDflt⟩, _⟩, hembedOk⟩, ⟨_, hcbsOk⟩⟩ := hall
                            have h1 := List.all_eq_true.mp hcbsOk cb hcb_in_k
                            simp only [Bool.and_eq_true, beq_iff_eq] at h1
                            have hcb_eq : cbVal = ρ cbSlot :=
                              (callArgSlotOf_env (fn := .var fnSlot) (recv := recvTm) (argTms := argTms) (pos := cb.param + 1)
                                (by simp [PolyCalls.callArgSlotOf, h1.1.1.1])).symm
                            let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                            obtain ⟨fs, oid, hcl_eq⟩ := hclos cbSlot orig (List.mem_of_find?_eq_some horig)
                            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at horigOk
                            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha_eq, he_eq⟩, hk_eq⟩, hst_eq⟩, hkd_eq⟩, hrst_eq⟩, hlen_cap⟩, hzip_cap⟩, hlink_ocs⟩, hcap_arr⟩ := horigOk
                            have hcb_obj : cbVal = .objAt fs (.graph pce.entry.arity pce.entry.exprs pce.entry.conts
                                pce.entry.start (orig.capSlots.map ρ) .call false orig.comp) oid := by
                              rw [hcb_eq, hcl_eq, ha_eq, he_eq, hk_eq, hst_eq, hkd_eq, hrst_eq]
                            have hinv : CallArguments.Invoke ⟨cbVal, r_c, args_c⟩
                                (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts pce.entry.start
                                  (orig.capSlots.map ρ) cbVal false orig.comp r_c args_c) := by
                              rw [hcb_obj]; exact .graph hr_val ha_val rfl
                            refine ⟨_, hinv, ?_⟩
                            have hge_ref : RefsOk V' (CallArguments.graphEntry pce.entry.arity pce.entry.exprs pce.entry.conts
                                pce.entry.start (orig.capSlots.map ρ) cbVal false orig.comp r_c args_c) :=
                              graphEntry_refsOk hcb_obj hcbR hr_ref ha_ref
                            have hcaps_val : ∀ c ∈ orig.capSlots.map ρ, isVal c = true := by
                              intro v hv; obtain ⟨sl, hsl, rfl⟩ := List.mem_map.mp hv
                              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsl
                              have hi' : i < pce.entry.captures.length := by omega
                              have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                                rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                              simp only [decide_eq_true_eq] at hz
                              exact ObjectMerge.meaning_isVal (he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hz.1))
                            have hcaps_ty : ∀ i (hi : i < (orig.capSlots.map ρ).length),
                                meaning G (pce.entry.captures.getD i []) m' V' (orig.capSlots.map ρ)[i] := by
                              intro i hi
                              simp only [List.length_map] at hi
                              have hi' : i < pce.entry.captures.length := by omega
                              have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                                rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                              simp only [decide_eq_true_eq] at hz
                              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]
                              have hty_s := he.2 orig.capSlots[i] _ (List.getElem?_eq_getElem hz.1)
                              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz.1, Option.getD_some] at hz
                              rw [← hz.2]
                              exact (meaning_adm G _).mono m' _ V' hW' _
                                ((meaning_adm G _).down_le s.n m' (Nat.le_of_lt hm') s.W _ hty_s)
                            have ⟨hr_e, ha_e⟩ : meaning G pce.entry.row.receiver m' V' r_c ∧
                                ArgsShort (pce.entry.row.arguments.map (meaning G)) m' V' args_c := by
                              dsimp only [cbSigs_inner] at hr_sig ha_sig
                              rw [h1.1.1.2] at hr_sig ha_sig
                              exact ⟨hr_sig.2, ha_sig⟩
                            have hcap_cb_eq : (orig.capSlots.map ρ).getD capCbIdx .nul = envOf L d es := by
                              have hlt_cb : capCbIdx < orig.capSlots.length := (List.getElem?_eq_some_iff.mp houterCb).1
                              have hcb_el : orig.capSlots[capCbIdx] = outerCbSlot := (List.getElem?_eq_some_iff.mp houterCb).2
                              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt_cb]), Option.getD_some,
                                List.getElem_map, hcb_el]
                              exact hst.links.1 outerCbSlot es hlink_ocs
                            have hes_mem : (outerVar, es) ∈ sp.cbEntrySlots := by
                              simp only [Option.map_eq_some_iff] at hes
                              obtain ⟨⟨k0, e0⟩, hfind, rfl⟩ := hes
                              have hpred := List.find?_some hfind
                              simp only [beq_iff_eq] at hpred; subst hpred
                              exact List.mem_of_find?_eq_some hfind
                            have hmapCap_env : ∀ pos sl,
                                (if pos ≥ 1 + pce.entry.arity then orig.capSlots[pos - (1 + pce.entry.arity)]? else none) = some sl →
                                ρ sl = envOf (r_c :: CallArguments.parameters pce.entry.arity args_c ++
                                  (orig.capSlots.map ρ ++ [cbVal])) .nul pos := by
                              intro pos sl hpos
                              split at hpos
                              · rename_i hge_p
                                have hlt_c : pos - (1 + pce.entry.arity) < orig.capSlots.length := (List.getElem?_eq_some_iff.mp hpos).1
                                have hsl_eq : orig.capSlots[pos - (1 + pce.entry.arity)] = sl := (List.getElem?_eq_some_iff.mp hpos).2
                                have hlen_p : (r_c :: CallArguments.parameters pce.entry.arity args_c).length = 1 + pce.entry.arity := by
                                  simp [parameters_len]; omega
                                simp only [envOf]
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [parameters_len]; omega), Option.getD_some,
                                    List.getElem_append_right (by omega),
                                    List.getElem_append_left (by simp [hlen_p]; omega),
                                    List.getElem_map]
                                have hidx_eq : pos - (r_c :: CallArguments.parameters pce.entry.arity args_c).length =
                                    pos - (1 + pce.entry.arity) := by omega
                                simp only [hidx_eq, hsl_eq]
                              · cases hpos
                            let I_cb_w : Val → List Val → Heap → Heap → Prop := fun r a h_a h_b =>
                              (hsp ▸ sctx).I_outer outerVar r a h_a h_b ∧
                              h_a.length ≤ h_b.length ∧
                              ((∀ pce', polyCodes[polyCodeIdx]? = some pce' →
                                  match pce'.kind with | .wrapper _ _ cb => cb ≠ ⟨[], .any⟩ | _ => True) →
                                ∀ B_o B_oAt, sp.pe.bounds[outerVar]? = some B_o →
                                  mapEffectSpec (selfNodeSlot sp ci.node) B_o = some B_oAt →
                                  B_oAt.Same (isConfined V') ρ h₁ h_a) ∧
                              (∀ es', (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2) = some es' →
                                PolyCalls.isInertCbParam G (inputs.getD es' []) = true →
                                ∀ P, CallEffects.NoPrivRef P r ∧ ∀ x ∈ a, CallEffects.NoPrivRef P x)
                            have hB_noMod : B_outAt.entries.any (fun (R, _) => R == .modState) = false := by
                              have hcfb' := h1.2
                              simp only [checkForwardBound, Bool.and_eq_true, Bool.not_eq_true'] at hcfb'
                              exact hcfb'.1.2.1
                            have hB_mod_eq : ∀ h_x loc, B_outAt.bnd (isConfined W₀) ρ h_x loc = B_outAt.bnd (isConfined V') ρ h_x loc := by
                              intro h_x loc
                              unfold EffectSpec.bnd; congr 1
                              simp only [EffectSpec.cov]; congr 1
                              apply List.filter_congr; intro ⟨R, c⟩ hmem
                              cases R with
                              | modState =>
                                have : B_outAt.entries.any (fun (R, _) => R == .modState) = true :=
                                  List.any_eq_true.mpr ⟨(.modState, c), hmem, by simp⟩
                                rw [this] at hB_noMod; cases hB_noMod
                              | _ => rfl
                            cases hown_out_map : mapEffectSpec (selfNodeSlot sp ci.node) sp.pe.own with
                            | none => rw [hown_out_map] at hembedOk; cases hembedOk
                            | some ownOuter =>
                              rw [hown_out_map] at hembedOk
                              simp only [Bool.and_eq_true, Bool.or_eq_true] at hembedOk
                              obtain ⟨hcoe_e, hnl_e⟩ := hembedOk
                              have hcaps_lt : ∀ cs ∈ orig.capSlots, cs < c.context.length := by
                                intro cs hcs
                                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcs
                                have hi' : i < pce.entry.captures.length := by omega
                                have hz := hzip_cap (orig.capSlots[i], pce.entry.captures[i]) (by
                                  rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩)
                                exact of_decide_eq_true hz.1
                              have hcomb_mem : combineSpecs extra B_outAt ∈ varSpecs :=
                                List.mem_of_getElem? hvs_i
                              obtain ⟨htot_1, hsp_1⟩ := hRun_props hrun_1
                              obtain ⟨owned_a, hge_a, hlt_a, hsub_a, hold_a, _, hint_a, hsame_a⟩ := hsp_1 hsp
                              have hpce_s := (hpolyCodes pce (List.mem_of_getElem? hpce)).2
                              rw [hpcek] at hpce_s
                              have hcbSig_cap : cbSigOf G (meaning G) (pce.entry.captures.getD capCbIdx [])
                                  (interT undefT (meaning G oArr.1)) (ArgsShort (oArr.2.map (meaning G))) :=
                                PolyCalls.extractCbArrowUnique_exists hcap_arr
                              have hnl_caps_iff : ∀ P,
                                  (∀ (i : Nat) (_ : i < orig.capSlots.length), i ≠ capCbIdx → CallEffects.NoPrivRef P (ρ orig.capSlots[i])) →
                                  ∀ (i : Nat) (hi : i < (orig.capSlots.map ρ).length), i ≠ capCbIdx →
                                    CallEffects.NoPrivRef P (orig.capSlots.map ρ)[i] := by
                                intro P h i hi hne
                                rw [List.getElem_map]
                                exact h i (by simpa using hi) hne
                              have hsafe_raw := hpce_s m' V' h₁ r_c args_c (orig.capSlots.map ρ) cbVal orig.comp
                                (interT undefT (meaning G oArr.1), ArgsShort (oArr.2.map (meaning G))) I_cb_w
                                hadm' hok₁ hr_val ha_val hcaps_val (hcb_obj ▸ by simp [isVal]) (hcb_eq ▸ he.1 cbSlot) hge_ref hr_e ha_e
                                (by simp [hlen_cap]) hcaps_ty hcbSig_cap
                                (by
                                  rw [hcap_cb_eq]
                                  intro P hPcb r_o args_o hPr hPargs h_a h_b hPlt hcl hIo
                                  exact (hsp ▸ sctx).hanch (outerVar, es) hes_mem P hPcb r_o args_o hPr hPargs h_a h_b hPlt hcl hIo.1)
                                (by
                                  intro r_o args_o h_a h_b ⟨owned_w, hwrap_c⟩ hcbSame hIo
                                  have hwrap_at := interleavedAt_mapOwn hmapEx hmapCap_env hnl_caps_iff hwrap_c
                                  obtain ⟨_, owned_wa, _, _, _, _, hint_wa, hsame_wa⟩ :=
                                    hJoin_embed hsp hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod
                                      (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hcoe_e)
                                      hnl_e hcaps_lt ⟨ownOuter, hown_out_map⟩ hmod_V'
                                      htot_1 hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hwrap_at
                                  have hB_holds := (hsp ▸ sctx).hbound outerVar B_out hB_out r_o args_o h_a h_b
                                    ⟨owned_wa, hint_wa⟩ (hsame_wa B_out (List.mem_of_getElem? hB_out)) hIo.1
                                  rcases Bool.or_eq_true _ _ |>.mp hmapBd with hcb_top | hmapBd'
                                  · simp only [Bool.and_eq_true, beq_iff_eq] at hcb_top
                                    rw [hcb_top.1.1]
                                    refine ⟨hB_holds.1, fun loc v hv => ?_⟩
                                    obtain ⟨v', hv', _⟩ := hB_holds.2 loc v hv
                                    exact ⟨v', hv', by simp [EffectSpec.bnd, EffectSpec.cov, Change.Holds]⟩
                                  · rw [beq_iff_eq] at hmapBd'
                                    refine (mapEffectSpec_holds_iff hmapBd' hmapCap_env).mp ?_
                                    refine ⟨hB_holds.1, fun loc v hv => ?_⟩
                                    obtain ⟨v', hv', hch⟩ := hB_holds.2 loc v hv
                                    rw [← mapEffectSpec_bnd hB_outAt (fun _ _ hs => selfNodeSlot_env hst.links hs),
                                        hB_mod_eq h_a loc] at hch
                                    exact ⟨v', hv', hch⟩)
                                (by
                                  dsimp only; rw [hcap_cb_eq]
                                  intro hne_u' hne_n' m'' hm'' V'' hW'' hadm'' h_a hok_a hcbR_a ⟨owned_w, hwrap_c⟩ hcbSame
                                    r_o hr_val_o hr_sig_o hr_ref_o args_o ha_val_o ha_ref_o ha_sig_o
                                  have hwrap_at := interleavedAt_mapOwn hmapEx hmapCap_env hnl_caps_iff hwrap_c
                                  obtain ⟨_, owned_wa, _, _, _, _, hint_wa, hsame_wa⟩ :=
                                    hJoin_embed hsp hB_out hB_outAt hcomb_mem hextraNh hextraDflt hB_noMod
                                      (fun oo hoo => by rw [hown_out_map] at hoo; cases hoo; exact hcoe_e)
                                      hnl_e hcaps_lt ⟨ownOuter, hown_out_map⟩ hmod_V'
                                      htot_1 hge_a hlt_a hsub_a hold_a hint_a hsame_a (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) hwrap_at
                                  have hcb_out_sig := (hsp ▸ sctx).hcbSigs (outerVar, es) hes_mem
                                  obtain ⟨hrc_eq, harg_eq⟩ := PolyCalls.extractCbArrowUnique_unique hoArr hcb_out_sig
                                  have hm'_lt : m' < k₀ := Nat.lt_of_lt_of_le hm' hle_n
                                  have hW'_0 : WExt (trunc m' (Nat.le_of_lt hm'_lt) W₀) V' :=
                                    WExt_trans (by simpa [trunc_trunc] using WExt_trunc (Nat.le_of_lt hm') hwext) hW'
                                  have hm''_lt : m'' < k₀ := Nat.lt_trans hm'' hm'_lt
                                  have hW''_0 : WExt (trunc m'' (Nat.le_of_lt hm''_lt) W₀) V'' :=
                                    WExt_trans (by simpa [trunc_trunc] using WExt_trunc (Nat.le_of_lt hm'') hW'_0) hW''
                                  obtain ⟨res_o, hinv_o, hsafe_o⟩ := (hsp ▸ sctx).hcbOk (outerVar, es) hes_mem
                                    hne_u' hne_n' m'' hm''_lt V'' hW''_0 hadm'' h_a hok_a hcbR_a
                                    ⟨owned_wa, hint_wa⟩ (fun B hB' => hsame_wa B (List.mem_of_getElem? hB'))
                                    r_o hr_val_o (hrc_eq.symm ▸ hr_sig_o) hr_ref_o
                                    args_o ha_val_o ha_ref_o (harg_eq.symm ▸ ha_sig_o)
                                  have hsafe_ost := PolyCalls.safePostExcV_with_steps hsafe_o
                                  refine ⟨res_o, hinv_o, SafePostExcV.weaken (fun k3 V3 h_b u3 ⟨hIo, _, _, hsteps_o⟩ => ?_)
                                    (fun _ _ _ _ _ => trivial) hsafe_ost⟩
                                  refine ⟨hIo, steps_length_le_poly hsteps_o, ?_, ?_⟩
                                  · intro hne_top B_o B_oAt hBo hBoAt
                                    rw [hB_out] at hBo; cases hBo
                                    rw [hB_outAt] at hBoAt; cases hBoAt
                                    rcases Bool.or_eq_true _ _ |>.mp hmapBd with hcb_top | hmapBd'
                                    · simp only [Bool.and_eq_true, beq_iff_eq] at hcb_top
                                      exact absurd hcb_top.1.1 (by simpa [hpcek] using hne_top pce hpce)
                                    · rw [beq_iff_eq] at hmapBd'
                                      exact (mapEffectSpec_same_iff hmapBd' hmapCap_env).mpr hcbSame
                                  · intro es' hes' hinert_es P
                                    rw [hes] at hes'; cases hes'
                                    have ⟨h1, h2⟩ := PolyCalls.isInertCbParam_sound hinert_es (extractCbArrowUnique_exists hoArr) P
                                    exact ⟨h1 m'' V'' r_o hr_sig_o, h2 m'' V'' args_o ha_sig_o⟩)
                              have hsafe_anch := invoke_anchored_safe hadm' hok₁ hinv hsafe_raw
                              refine SafePostExcV.weaken (fun k'' V'' h₂ u ⟨⟨owned_w, hwrap_fin⟩, hlen_12, hanch_12⟩ => ?_)
                                (fun _ _ _ _ _ => trivial) hsafe_anch
                              dsimp only [I_inner]
                              rw [hcbs_ne]; simp only [Bool.false_eq_true, ↓reduceIte, hik]
                              refine ⟨hinert_cb, sp, hsp, ⟨m', V', hok₁, fun x => RefsOk_mono hW' (RefsOk_trunc (Nat.le_of_lt hm') (hρ x))⟩,
                                hlen_12, ⟨isConfined V', orig, capCbIdx, horig,
                                  fun pce' hp' => by rw [hpce] at hp'; cases hp'; rw [hpcek],
                                  hmod_V', ⟨owned_w, ?_⟩⟩, hcb_eq ▸ hanch_12⟩
                              exact interleavedAt_mapOwn hmapEx hmapCap_env hnl_caps_iff hwrap_fin
                  -- 6. Invoke `hpolyRun` and weaken to the goal postcondition!
                  have hrun_safe := hpolyRun I_inner cbSigs_inner hcbSigs_inner hanch_inner hbound_inner hcbOk_inner
                  rw [← hty_eq, ← hterm_eq, htotal_eq]
                  refine SafePostExcV.weaken (fun k' V' h' u ⟨owned_fin, hrun_fin⟩ => ?_)
                    (fun _ _ _ _ _ => trivial) hrun_safe
                  obtain ⟨htot_fin, hsp_fin⟩ := hRun_props hrun_fin
                  refine ⟨htot_fin, fun {sp} hsp => ?_⟩
                  obtain ⟨owned', hge', hlt', hsub', _, hbef', hint', hsame'⟩ := hsp_fin hsp
                  let hst : SelfPolyState (hsp ▸ sctx) ci.node ρ s.h Priv := hspSt hsp
                  exact ⟨owned', hge', hlt', fun loc hp => hsub' loc (.inl (hst.privSub loc hp)), hbef', hint', hsame'⟩
      | _ => rw [hexpr] at hchk; simp at hchk
    | _ => rw [hexpr] at hchk; simp at hchk

end CallInstSound


/-! ## Section 5: Soundness of `checkCbNode` and `checkOwnStep` -/

section SelfPolySteps
variable {ι : Type} [DecidableEq ι] [Hashable ι]

private theorem inspect_steps_prefix_poly : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → Purity.inspectTerm t = true → HeapVals h → h.IsPrefix h' := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hst _ _; cases hst; exact List.prefix_refl _
  | succ k ih =>
    intro h h' t t' hst hp hh
    cases hst with
    | next hs hrest =>
      obtain ⟨hpref, hp'⟩ := Purity.inspect_step hs hp hh
      exact hpref.trans (ih hrest hp' (step_heapVals hs hh))

private theorem steps_writeAt_inv {k : Nat} {h h' : Heap} {f : PropKey} {a b v : Val}
    (ha : isVal a = true) (hb : isVal b = true) (hv : isVal v = true)
    (hsteps : Steps k h (.writeAt f a b) h' v) :
    ∃ fs c oid loc, a = .objAt fs c oid ∧ fs.lookup f = some loc ∧ loc < h.length ∧
      h' = h.set loc b ∧ v = .nul := by
  cases hsteps with
  | refl => simp [isVal] at hv
  | next hst hrest =>
    cases hst with
    | writeC1 h1 => exact False.elim (value_no_step ha h1)
    | writeC2 _ h2 => exact False.elim (value_no_step hb h2)
    | writeField _ hlk hlt =>
      cases hrest with
      | refl => exact ⟨_, _, _, _, rfl, hlk, hlt, rfl, rfl⟩
      | next hs2 _ => exact False.elim (value_no_step (v := .nul) rfl hs2)

private theorem invoke_first_step {k : Nat} {h h' : Heap} {fnV rV v : Val} {argsV : List Val} {res : Tm}
    (hv : isVal v = true)
    (hinv : CallArguments.Invoke ⟨fnV, rV, argsV⟩ res)
    (hsteps : Steps k h (.invoke fnV rV argsV) h' v) :
    ∃ k', k = k' + 1 ∧ Steps k' h res h' v := by
  cases hsteps with
  | refl => simp [isVal] at hv
  | next hst hrest =>
    have hstep_inv := CallArguments.Invoke.step hinv h
    obtain ⟨rfl, rfl⟩ := Step_det hst hstep_inv
    exact ⟨_, rfl, hrest⟩

private theorem refsOk_lt_of_heapOk {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h) :
    ∀ {l r}, roleAt W l = some r → l < h.length := by
  have hlen : (roles W).length = h.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  intro l r hr
  rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hr).1

private theorem refsOk_field_lt {n : Nat} {W : WorldT n} {h : Heap} {v : Val} {k : PropKey} {l : Nat}
    (hok : HeapOk n W h) (hrf : RefsOk W v) (hlk : (fieldsOf v).lookup k = some l) : l < h.length := by
  cases v with
  | objAt fs c oid =>
    simp only [fieldsOf] at hlk
    have hmem := lookup_mem_pair hlk
    have hmem_obj : Ref.slot k l ∈ objRefs fs oid := by
      simp only [objRefs, List.mem_cons]
      exact .inr (List.mem_map.mpr ⟨(k, l), hmem, rfl⟩)
    have hsr : RefOk W (.slot k l) := hrf (.slot k l) (by
      cases c <;> simp only [refs, List.mem_append] <;> first | exact hmem_obj | exact .inl hmem_obj)
    simp only [RefOk] at hsr
    cases hr : roleAt W l with
    | none => rw [hr] at hsr; exact hsr.elim
    | some r => exact refsOk_lt_of_heapOk hok hr
  | _ => simp [fieldsOf] at hlk

private theorem refsOk_spine_lt {n : Nat} {W : WorldT n} {h : Heap} {v : Val} {sp : Nat}
    (hok : HeapOk n W h) (hrf : RefsOk W v)
    (hsp : (fieldsOf v).lookup arraySpineKey = some sp ∨ HeapKnowledge.descriptorSpine v = some sp) :
    sp < h.length := by
  rcases hsp with h1 | h2
  · exact refsOk_field_lt hok hrf h1
  · cases v with
    | objAt fs c oid =>
      cases c with
      | view sp' fmt len =>
        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at h2; subst h2
        have hsr := hrf (.view sp' fmt len (fs.lookup arraySpineKey).isNone) (by simp [refs])
        obtain ⟨_, _, hrl⟩ := hsr
        exact refsOk_lt_of_heapOk hok hrl
      | _ => simp [HeapKnowledge.descriptorSpine] at h2
    | _ => simp [HeapKnowledge.descriptorSpine] at h2

private theorem heapOk_get_refsOk {n : Nat} {W : WorldT n} {h : Heap} {l : Nat} {u : Val}
    (hok : HeapOk n W h) (hget : h[l]? = some u) : RefsOk W u := by
  have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hget).1
  have hlen : (roles W).length = h.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  obtain ⟨u', hu', hsh⟩ := hok.2 l (roles W)[l] (List.getElem?_eq_getElem (by omega))
  rw [hget] at hu'; cases hu'
  exact hsh.2

private theorem noPriv_field_not_priv {Priv : Nat → Prop} {u : Val} {k : PropKey} {l : Nat}
    (hnp : Confinement.NoPriv Priv u) (hlk : (fieldsOf u).lookup k = some l) : ¬ Priv l :=
  hnp l ⟨u, Reach.CodeReach.refl u, .key k, hlk⟩

private theorem noPriv_spine_not_priv {Priv : Nat → Prop} {u : Val} {sp : Nat}
    (hnp : Confinement.NoPriv Priv u)
    (hsp : (fieldsOf u).lookup arraySpineKey = some sp ∨ HeapKnowledge.descriptorSpine u = some sp) :
    ¬ Priv sp := by
  rcases hsp with h1 | h2
  · exact noPriv_field_not_priv hnp h1
  · exact hnp sp ⟨u, Reach.CodeReach.refl u, .view, h2⟩

private theorem spineCells_eq_and_props {n : Nat} {W : WorldT n} {h₁ h₂ : Heap} {Priv : Nat → Prop} {u : Val}
    (hok : HeapOk n W h₁) (hcl : Confinement.ClosedOut h₁ Priv)
    (hagree : ∀ l, l < h₁.length → ¬ Priv l → h₂[l]? = h₁[l]?)
    (hrf : RefsOk W u) (hnp : Confinement.NoPriv Priv u) :
    Footprints.spineCells h₂ u = Footprints.spineCells h₁ u ∧
    ∀ c, some c ∈ Footprints.spineCells h₁ u → c < h₁.length ∧ ¬ Priv c := by
  have hent : ∀ o : Option Nat,
      (∀ sp, o = some sp → sp < h₁.length ∧ ¬ Priv sp) →
      Footprints.entriesAt h₂ o = Footprints.entriesAt h₁ o ∧
      ∀ c, some c ∈ Footprints.entriesAt h₁ o → c < h₁.length ∧ ¬ Priv c := by
    intro o ho
    cases o with
    | none => exact ⟨rfl, fun _ h => by simp [Footprints.entriesAt] at h⟩
    | some sp =>
      obtain ⟨hlt, hnp_sp⟩ := ho sp rfl
      have hsp_eq := hagree sp hlt hnp_sp
      refine ⟨by simp [Footprints.entriesAt, hsp_eq], fun c hc => ?_⟩
      simp only [Footprints.entriesAt] at hc
      cases hget : h₁[sp]? with
      | none => rw [hget] at hc; cases hc
      | some w =>
        rw [hget] at hc; simp only [Option.bind_some] at hc
        have hrf_w := heapOk_get_refsOk hok hget
        have hnp_w := hcl sp hlt hnp_sp w hget
        cases hse : spineEntries w with
        | none => rw [hse] at hc; cases hc
        | some ls =>
          rw [hse, Option.getD_some] at hc
          obtain ⟨idx, hidx, hls_eq⟩ := List.mem_iff_getElem.mp hc
          have hnp_c : ¬ Priv c := hnp_w c ⟨w, Reach.CodeReach.refl w, .cell idx, by
            simp [Reach.next, hse, List.getElem?_eq_getElem hidx, hls_eq]⟩
          cases w with
          | arr ls' =>
            simp only [spineEntries, Option.some.injEq] at hse; subst hse
            have hsr := hrf_w (.elem c) (by simp [refs, spineRefs, hc])
            obtain ⟨_, hrl⟩ := hsr
            exact ⟨refsOk_lt_of_heapOk hok hrl, hnp_c⟩
          | viewSpine _ ls' =>
            simp only [spineEntries, Option.some.injEq] at hse; subst hse
            obtain ⟨c0, hc0, heq⟩ := List.mem_map.mp hc
            cases heq
            have hsr := hrf_w (.elem c) (by simp [refs, hc0])
            obtain ⟨_, hrl⟩ := hsr
            exact ⟨refsOk_lt_of_heapOk hok hrl, hnp_c⟩
          | _ => simp [spineEntries] at hse
  unfold Footprints.spineCells
  have h1 := hent ((fieldsOf u).lookup arraySpineKey) (fun sp hsp =>
    ⟨refsOk_field_lt hok hrf hsp, noPriv_field_not_priv hnp hsp⟩)
  have h2 := hent (HeapKnowledge.descriptorSpine u) (fun sp hsp =>
    ⟨refsOk_spine_lt hok hrf (.inr hsp), noPriv_spine_not_priv hnp (.inr hsp)⟩)
  refine ⟨by rw [h1.1, h2.1], fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc1 | hc2
  · exact h1.2 c hc1
  · exact h2.2 c hc2

private theorem list_filterMap_congr {α β : Type} {xs : List α} {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filterMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem list_flatMap_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem list_any_congr {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem reachMem_eq_of_noPriv_agree {n : Nat} {W : WorldT n} {h₁ h₂ : Heap} {Priv : Nat → Prop}
    {acc : List CallEffects.AccPath} {ρ : Env} {x : Nat}
    (hok : HeapOk n W h₁) (hcl : Confinement.ClosedOut h₁ Priv)
    (hagree : ∀ l, l < h₁.length → ¬ Priv l → h₂[l]? = h₁[l]?)
    (hrf : RefsOk W (ρ x)) (hnp : Confinement.NoPriv Priv (ρ x)) :
    ∀ l, CallEffects.reachMem acc ρ h₂ x l = CallEffects.reachMem acc ρ h₁ x l := by
  have hstep : ∀ (step : String) (u : Val), RefsOk W u → Confinement.NoPriv Priv u →
      CallEffects.stepVal h₂ step u = CallEffects.stepVal h₁ step u ∧
      ∀ w ∈ CallEffects.stepVal h₁ step u, RefsOk W w ∧ Confinement.NoPriv Priv w := by
    intro step u hrfu hnpu
    unfold CallEffects.stepVal
    split
    · obtain ⟨hsc_eq, hsc_pr⟩ := spineCells_eq_and_props hok hcl hagree hrfu hnpu
      rw [hsc_eq]
      constructor
      · apply list_filterMap_congr
        intro o ho
        cases o with
        | none => rfl
        | some c =>
          obtain ⟨hlt, hnpc⟩ := hsc_pr c ho
          simp only [Option.bind_some, hagree c hlt hnpc]
      · intro w hw
        obtain ⟨o, ho, hget⟩ := List.mem_filterMap.mp hw
        cases o with
        | none => cases hget
        | some c =>
          obtain ⟨hltc, hnpc⟩ := hsc_pr c ho
          simp only [Option.bind_some] at hget
          exact ⟨heapOk_get_refsOk hok hget, hcl c hltc hnpc w hget⟩
    · cases hlk : (fieldsOf u).lookup (.str step) with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some loc =>
        have hlt := refsOk_field_lt hok hrfu hlk
        have hnp_l := noPriv_field_not_priv hnpu hlk
        dsimp only
        rw [hagree loc hlt hnp_l]
        cases hget : h₁[loc]? with
        | none => exact ⟨rfl, fun _ h => by cases h⟩
        | some w =>
          refine ⟨rfl, fun w' hw' => ?_⟩
          simp only [List.mem_singleton] at hw'; subst hw'
          exact ⟨heapOk_get_refsOk hok hget, hcl loc hlt hnp_l w' hget⟩
  have hreach : ∀ (p : List String) (us : List Val),
      (∀ u ∈ us, RefsOk W u ∧ Confinement.NoPriv Priv u) →
      p.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₂ step)) us =
        p.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₁ step)) us ∧
      ∀ u ∈ p.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₁ step)) us,
        RefsOk W u ∧ Confinement.NoPriv Priv u := by
    intro p
    induction p with
    | nil => intro us hus; exact ⟨rfl, hus⟩
    | cons step rest ih =>
      intro us hus
      simp only [List.foldl_cons]
      have hfm : us.flatMap (CallEffects.stepVal h₂ step) = us.flatMap (CallEffects.stepVal h₁ step) :=
        list_flatMap_congr fun u hu => (hstep step u (hus u hu).1 (hus u hu).2).1
      rw [hfm]
      exact ih _ fun w hw => by
        obtain ⟨u, hu, hwu⟩ := List.mem_flatMap.mp hw
        exact (hstep step u (hus u hu).1 (hus u hu).2).2 w hwu
  intro l
  unfold CallEffects.reachMem
  apply list_any_congr
  intro e _
  obtain ⟨hrv_eq, hrv_pr⟩ := hreach e.path [ρ x] (by simp [hrf, hnp])
  change ((e.path.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₂ step)) [ρ x]).any _) =
         ((e.path.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h₁ step)) [ρ x]).any _)
  rw [hrv_eq]
  apply list_any_congr
  intro u hu
  have hsc := (spineCells_eq_and_props hok hcl hagree (hrv_pr u hu).1 (hrv_pr u hu).2).1
  simp only [CallEffects.accEntryLocs, hsc]

private theorem readPath_eq_of_prefix {n : Nat} {W : WorldT n} {h₁ h₂ : Heap}
    (hok : HeapOk n W h₁) (hpref : h₁.IsPrefix h₂) :
    ∀ (p : List String) (v : Val), RefsOk W v →
      HeapKnowledge.readPath h₂ v p = HeapKnowledge.readPath h₁ v p ∧
      ∀ u, HeapKnowledge.readPath h₁ v p = some u → RefsOk W u := by
  intro p
  induction p with
  | nil => intro v hv; exact ⟨rfl, fun u hu => by cases hu; exact hv⟩
  | cons k rest ih =>
    intro v hv
    cases v with
    | objAt fs c oid =>
      simp only [HeapKnowledge.readPath]
      cases hlk : fs.lookup (.str k) with
      | none => exact ⟨rfl, fun _ h => by cases h⟩
      | some loc =>
        have hlt := refsOk_field_lt hok hv (show (fieldsOf (.objAt fs c oid)).lookup (.str k) = some loc from hlk)
        have heq : h₂[loc]? = h₁[loc]? := by
          obtain ⟨ts, rfl⟩ := hpref
          rw [List.getElem?_append_left hlt]
        dsimp only
        rw [heq]
        cases hget : h₁[loc]? with
        | none => exact ⟨rfl, fun _ h => by cases h⟩
        | some w => exact ih w (heapOk_get_refsOk hok hget)
    | _ => simp [HeapKnowledge.readPath]

private theorem regionMem_eq_of_prefix {n : Nat} {W : WorldT n} {h₁ h₂ : Heap} {ρ : Env} {modLoc : Nat → Bool}
    (hok : HeapOk n W h₁) (hρ : RootsOk W ρ) (hpref : h₁.IsPrefix h₂) (R : EffectRegion)
    (hnoAF : R ≠ .base .allFields)
    {l : Nat} (hlt : l < h₁.length) :
    R.mem modLoc ρ h₂ l = R.mem modLoc ρ h₁ l := by
  have hagree : ∀ m, m < h₁.length → ¬ False → h₂[m]? = h₁[m]? := fun m hm _ => by
    obtain ⟨ts, rfl⟩ := hpref; rw [List.getElem?_append_left hm]
  have hcl : Confinement.ClosedOut h₁ (fun _ => False) := Confinement.ClosedOut.empty h₁
  have hnp : ∀ u, Confinement.NoPriv (fun _ => False) u := fun _ _ _ => id
  cases R with
  | modState => rfl
  | reach x acc => exact reachMem_eq_of_noPriv_agree hok hcl hagree (hρ x) (hnp (ρ x)) l
  | base r =>
    cases r with
    | field x k | fields x => rfl
    | cls _ => simp only [EffectRegion.mem, Region.mem, hagree l hlt id]
    | allFields => exact absurd rfl hnoAF
    | all => simp only [EffectRegion.mem, Region.mem, hlt, Nat.lt_of_lt_of_le hlt hpref.length_le, decide_true]
    | cells x =>
      simp only [EffectRegion.mem, Region.mem,
        (spineCells_eq_and_props hok hcl hagree (hρ x) (hnp (ρ x))).1]
    | path x p k =>
      simp only [EffectRegion.mem, Region.mem, (readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)).1]
    | pathFields x p =>
      simp only [EffectRegion.mem, Region.mem, (readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)).1]
    | spine x p =>
      simp only [EffectRegion.mem, Region.mem, (readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)).1]
    | pathCells x p =>
      simp only [EffectRegion.mem, Region.mem]
      obtain ⟨hrp_eq, hrp_ok⟩ := readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)
      rw [hrp_eq]
      cases hget : HeapKnowledge.readPath h₁ (ρ x) p with
      | none => rfl
      | some u =>
        simp only [(spineCells_eq_and_props hok hcl hagree (hrp_ok u hget) (hnp u)).1]
    | elemSpines x p =>
      simp only [EffectRegion.mem, Region.mem]
      obtain ⟨hrp_eq, hrp_ok⟩ := readPath_eq_of_prefix hok hpref p (ρ x) (hρ x)
      rw [hrp_eq]
      cases hget : HeapKnowledge.readPath h₁ (ρ x) p with
      | none => rfl
      | some u =>
        dsimp only
        obtain ⟨hsc_eq, hsc_pr⟩ := spineCells_eq_and_props hok hcl hagree (hrp_ok u hget) (hnp u)
        rw [hsc_eq]
        apply list_any_congr
        intro o ho
        cases o with
        | none => rfl
        | some c =>
          obtain ⟨hltc, _⟩ := hsc_pr c ho
          simp only [hagree c hltc id]

private theorem boundsSame_of_prefix {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {h₀ : Heap} {s : IndexedHeap} {h' : Heap}
    (hpref : s.h.IsPrefix h')
    (hle_n : s.n ≤ k₀) (hwext : WExt (trunc s.n hle_n W₀) s.W)
    (hρ₀ : RootsOk W₀ (envOf L d))
    (hnoAF : sp.pe.bounds.all (fun B_j => B_j.entries.all fun (R, _) => R != .base .allFields) = true)
    (hsame : ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ s.h) :
    ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h' := by
  have hρ_self : RootsOk s.W (Target.selfCallEnv sp.receiverless L d) := by
    intro i
    have h0 : RefsOk W₀ (Target.selfCallEnv sp.receiverless L d i) := by
      unfold Target.selfCallEnv
      split
      · cases i with
        | zero => intro r hr; simp [refs] at hr
        | succ j => exact hρ₀ j
      · exact hρ₀ i
    exact RefsOk_mono hwext (RefsOk_trunc hle_n h0)
  intro B hB
  have hB_noAF := List.all_eq_true.mp hnoAF B hB
  have hsB := hsame B hB
  refine ⟨Nat.le_trans hsB.1 hpref.length_le, fun loc hlt => ?_⟩
  rw [← hsB.2 loc hlt]
  unfold EffectSpec.bnd; congr 1
  simp only [EffectSpec.cov]; congr 1
  apply List.filter_congr
  intro ⟨R, c⟩ hmem
  have hR_ne : R ≠ .base .allFields := by
    have := List.all_eq_true.mp hB_noAF (R, c) hmem
    simpa [bne_iff_ne] using this
  exact regionMem_eq_of_prefix s.ok hρ_self hpref R hR_ne (Nat.lt_of_lt_of_le hlt hsB.1)

private theorem boundsSame_of_noPriv_agree {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {l : Nat} {h₀ : Heap} {s : IndexedHeap} {h' : Heap} {ρ : Env} {Priv : Nat → Prop}
    (hwl : widthFn l = width)
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ h₀.length s.h Priv)
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ)
    (hρ : RootsOk s.W ρ) (hm₀ : h₀.length ≤ s.h.length)
    (hlen : s.h.length ≤ h'.length)
    (hagree : ∀ loc, loc < s.h.length → ¬ Priv loc → h'[loc]? = s.h[loc]?)
    (hsame : ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ s.h)
    (hchk : sp.pe.bounds.all (fun B_j =>
      PolyCalls.specReadsNoHeap B_j ||
      match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt =>
        B_jAt.entries.all fun (R, _) =>
          PolyCalls.regionReadsNoHeap R ||
          match R with
          | .reach z _ => z < width && !(conf.at l).holders.contains z
          | _ => false) = true) :
    ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h' := by
  intro B hB
  have hsB := hsame B hB
  have h1 := List.all_eq_true.mp hchk B hB
  simp only [Bool.or_eq_true] at h1
  rcases h1 with hnh | hmap
  · exact PolyCalls.effectSpec_same_of_noHeap hnh _ _ (Nat.le_trans hm₀ hlen)
  · cases hmB : PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B with
    | none => rw [hmB] at hmap; cases hmap
    | some B_at =>
      rw [hmB] at hmap
      have hall := List.all_eq_true.mp hmap
      refine ⟨Nat.le_trans hsB.1 hlen, fun loc hlt => ?_⟩
      rw [← hsB.2 loc hlt]
      rw [← PolyCalls.mapEffectSpec_bnd hmB (fun _ _ hs => selfNodeSlot_env hln hs),
          ← PolyCalls.mapEffectSpec_bnd hmB (fun _ _ hs => selfNodeSlot_env hln hs)]
      unfold EffectSpec.bnd; congr 1
      simp only [EffectSpec.cov]; congr 1
      apply List.filter_congr
      intro ⟨R, c⟩ hmem
      have hR := hall (R, c) hmem
      simp only [Bool.or_eq_true] at hR
      rcases hR with hnhR | hreach
      · exact PolyCalls.regionMem_of_noHeap hnhR (isConfined W₀) ρ s.h h' loc
      · cases R with
        | reach z acc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hreach
          have hnp_z : Confinement.NoPriv Priv (ρ z) :=
            hcf.2.2.2.2.2 z (by rw [hwl]; exact hreach.1) (fun hmem_h => by
              rw [List.contains_iff_mem.mpr hmem_h] at hreach; cases hreach.2)
          exact reachMem_eq_of_noPriv_agree s.ok hcf.2.1 hagree (hρ z) hnp_z loc
        | _ => cases hreach

omit [DecidableEq ι] [Hashable ι] in
/-- Shared `OwnStep` builder whenever `s.h → h'` keeps every `< s.h.length`
location outside `Priv` (covers pure, `ownedArr`, `owned` field write, and
`confinedCallNormal`). -/
private theorem ownStep_of_keep_outside_priv {k₀ : Nat} {W₀ : WorldT k₀} {L : List Tm} {d : Tm}
    {inputs : List (Ty ι)} {sp : PolyCalls.SelfPoly} {h₀ : Heap} {s : IndexedHeap} {h' : Heap}
    {Priv owned : Nat → Prop}
    (hbd : ∀ loc, Priv loc → h₀.length ≤ loc ∧ loc < s.h.length)
    (hpriv_sub : ∀ loc, Priv loc → owned loc)
    (hlen : s.h.length ≤ h'.length)
    (hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → h'[loc]? = s.h[loc]?) :
    sp.pe.own.OwnStep (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀
      owned (fun loc => owned loc ∨ (s.h.length ≤ loc ∧ loc < h'.length)) s.h h'
      (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
  refine ⟨heapOk_scoped s.ok, hlen, ?_, ?_, fun _ => .inl, fun _ h => h, fun _ _ _ hge hlt => .inr ⟨hge, hlt⟩, ?_⟩
  · intro loc v hlt hv
    have hnp : ¬ Priv loc := fun hp => Nat.not_lt.mpr (hbd loc hp).1 hlt
    have hlt1 : loc < s.h.length := (List.getElem?_eq_some_iff.mp hv).1
    rw [← hkeep loc hlt1 hnp] at hv
    exact ⟨v, hv, Change.Holds.refl _ _ _⟩
  · intro loc hlt1 _ _ _ hno
    exact hkeep loc hlt1 (fun hp => hno (hpriv_sub loc hp))
  · intro PrivE Extra _ _ _ _ hcl1 loc hlt2 hnot v hget
    by_cases hlt1 : loc < s.h.length
    · have hnp : ¬ Priv loc := fun hp => hnot (.inr (.inl (.inl (hpriv_sub loc hp))))
      rw [hkeep loc hlt1 hnp] at hget
      have hnp1 := hcl1 loc hlt1 (fun h => hnot (by rcases h with h1 | h2 | h3 <;> simp_all)) v hget
      intro x hx m hdm hm
      rcases hm with h1 | (h2 | ⟨hge1, _⟩) | h3
      · exact hnp1 x hx m hdm (.inl h1)
      · exact hnp1 x hx m hdm (.inr (.inl h2))
      · exact Nat.not_lt.mpr hge1 (heapOk_scoped s.ok loc hlt1 v hget x hx m hdm)
      · exact hnp1 x hx m hdm (.inr (.inr h3))
    · exact False.elim (hnot (.inr (.inl (.inr ⟨Nat.le_of_not_lt hlt1, hlt2⟩))))

omit [Hashable ι] in
/-- `invokeNoLeak` + `checkScope` yields `NoPrivRef (PrivE ∨ owned ∨ Extra)` on
the instantiated call term. -/
private theorem invokeNoLeak_noPrivRef_scoped {k₀ : Nat} {G : NormalGraph ι} {W₀ : WorldT k₀}
    {L : List Tm} {d : Tm} {inputs : List (Ty ι)} {sp : PolyCalls.SelfPoly}
    {l : Nat} {c : PointClaim ι} {h₀ : Heap} {s : IndexedHeap} {ρ : Env} {t : Tm}
    {PrivE owned Extra : Nat → Prop}
    (hok₀ : HeapOk k₀ W₀ h₀) (hρ₀ : RootsOk W₀ (envOf L d))
    (he : EnvOk G c.context ρ s.n s.W)
    (hln : PolyCalls.LinksAt W₀ h₀ (envOf L d) sp.links l ρ)
    (hown_ge : ∀ loc, owned loc → h₀.length ≤ loc)
    (hext_ge : ∀ loc, Extra loc → h₀.length ≤ loc)
    (hnl : ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef PrivE (envOf L d j))
    (hscope : ProgramCertificates.checkScope c.context.length t = true)
    (hinl : PolyCalls.invokeNoLeak G c.context (sp.links.at l).links sp inputs.length t = true) :
    CallEffects.NoPrivRef (fun m => PrivE m ∨ owned m ∨ Extra m) (instantiate 0 ρ t) := by
  have hop : ∀ a : Tm, ProgramCertificates.checkScope c.context.length a = true →
      (match a with
       | .var sv => PolyCalls.isInertTy G (c.context.getD sv []) ||
           (sp.links.at l).links.any fun (s', origPos) => s' == sv && PolyCalls.isOwnCaptureSlot sp inputs.length origPos
       | .undef | .nul | .tru | .fls | .num _ | .str _ => true
       | _ => false) = true →
      CallEffects.NoPrivRef (fun m => PrivE m ∨ owned m ∨ Extra m) (instantiate 0 ρ a) := by
    intro a hsc ha
    cases a with
    | var sv =>
      have hlt : sv < c.context.length := by simpa [ProgramCertificates.checkScope] using hsc
      simp only [Bool.or_eq_true] at ha
      rcases ha with hinert | hany
      · have hty := he.2 sv _ (List.getElem?_eq_getElem hlt)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hinert
        simpa [instantiate] using PolyCalls.isInertTy_noPrivRef hinert hty (fun m => PrivE m ∨ owned m ∨ Extra m)
      · obtain ⟨⟨s', origPos⟩, hmem, hpred⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨rfl, hop_own⟩ := hpred
        have heq := hln.1 s' origPos hmem
        simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, heq]
        exact noPrivRef_union (hnl origPos hop_own)
          (refsOk_noPrivRef_ge hok₀ (hρ₀ origPos) (fun m hm => hm.elim (hown_ge m) (hext_ge m)))
    | undef | nul | tru | fls | num _ | str _ =>
      intro x hx _ _ _
      simp only [instantiate, CallEffects.tmVals] at hx
      cases hx
    | _ => simp at ha
  have hcheckScopes : ∀ {w : Nat} {ts : List Tm}, ProgramCertificates.checkScopes w ts = true →
      ∀ t ∈ ts, ProgramCertificates.checkScope w t = true := by
    intro w ts
    induction ts with
    | nil => intro _ _ ht; cases ht
    | cons a rest ih =>
      intro h t ht
      simp only [ProgramCertificates.checkScopes, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with rfl | hm
      · exact h.1
      · exact ih h.2 t hm
  cases t with
  | invoke fn recv args =>
    simp only [ProgramCertificates.checkScope, Bool.and_eq_true] at hscope
    simp only [PolyCalls.invokeNoLeak, Bool.and_eq_true, List.all_eq_true] at hinl
    obtain ⟨⟨hfn, hrecv⟩, hargs⟩ := hinl
    intro x hx m hdm hm
    simp only [instantiate, instantiateArgs_eq_map, CallEffects.tmVals, List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · exact hop fn hscope.1.1 hfn x h1 m hdm hm
    · exact hop recv hscope.1.2 hrecv x h2 m hdm hm
    · obtain ⟨a, ha, hxa⟩ := mem_of_mem_tmValsArgs h3
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
      exact hop a0 (hcheckScopes hscope.2 a0 ha0) (hargs a0 ha0) x hxa m hdm hm
  | _ => simp [PolyCalls.invokeNoLeak] at hinl

omit [Hashable ι] in
/-- **Soundness of `checkCbNode` (Rule Bound + Rule Anch)**: when a bounded-callback
call node returns normally in `k < s.n` steps, `cb.boundAtNode` holds at `isConfined W₀`,
`InterleavedAt` advances via `.cbStep`, and `B.Same` holds for all `B ∈ sp.pe.bounds`. -/
private theorem checkCbNode_sound {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {inputs : List (Ty ι)}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {cb : PolyCalls.CbCallNode}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s : IndexedHeap} {h' : Heap} {v : Val} {k : Nat} {Priv : Nat → Prop}
    {sctx : SelfPolyCtx G W₀ ε.heap inputs L d sp}
    (hchk : PolyCalls.checkCbNode G images codes sums inputs sp conf node c stepK deriv cb = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hρ : RootsOk s.W ρ)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hle_n : s.n ≤ k₀) (hwext : WExt (trunc s.n hle_n W₀) s.W)
    (hm₀ : ε.heap.length ≤ s.h.length)
    (hroles : ∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc)
    (hcf : LocalConfinement.ConfinedWith conf widthFn cb.node ρ ε.heap.length s.h Priv)
    (hold : LocalConfinement.OldPublicAt conf cb.node ρ W₀ ε.heap s.h)
    (hst : SelfPolyState sctx cb.node ρ s.h Priv)
    (hv : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    cb.boundAtNode.wf = true ∧
    cb.pubSlots.all (conf.at cb.node).publicSlots.contains = true ∧
    ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
      LocalConfinement.isConfArrElemWrite c.context.length (conf.at cb.node) node.expression ||
      LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at cb.node)) = false ∧
    cb.boundAtNode.Holds (isConfined W₀) ρ s.h h' ∧
    CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
      (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
      (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
      hst.owned h' ∧
    ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap h' := by
  cases hder : deriv with
  | none => rw [hder] at hchk; cases hchk
  | some drv =>
    rw [hder] at hchk
    unfold PolyCalls.checkCbNode at hchk
    cases hexpr : node.expression with
    | invoke fn recv argTms =>
      cases fn with
      | var fnSlot =>
        rw [hexpr] at hchk href hsteps
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hrecv_u⟩, hnotConfCall⟩, hsc⟩, hrv⟩, harv⟩, hpub⟩, htm_eq⟩, hint_ref⟩, htr⟩, hrest⟩ := hchk
        have hnot_flag : ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
            LocalConfinement.isConfArrElemWrite c.context.length (conf.at cb.node) node.expression ||
            LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at cb.node)) = false := by
          rw [hder, hexpr]
          unfold LocalConfinement.isConfArrElemWrite
          simp [Purity.inspectTerm, isVal, hnotConfCall]
        cases hfind : sp.cbEntrySlots.find? (·.1 == cb.cbVar) with
        | none => rw [hfind] at hrest; cases hrest
        | some p_es =>
          cases hB : sp.pe.bounds[cb.cbVar]? with
          | none => rw [hfind, hB] at hrest; cases hrest
          | some B_entry =>
            rw [hfind, hB] at hrest
            obtain ⟨var0, entrySlot⟩ := p_es
            have hvar0 : var0 = cb.cbVar := by simpa using List.find?_some hfind
            subst hvar0
            have hes_mem : (cb.cbVar, entrySlot) ∈ sp.cbEntrySlots := List.mem_of_find?_eq_some hfind
            have hcbVar_lt : cb.cbVar < sp.pe.bounds.length := (List.getElem?_eq_some_iff.mp hB).1
            simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hrest
            obtain ⟨⟨⟨⟨hlink, hmapB⟩, hwfB⟩, harrs⟩, hpres⟩ := hrest
            cases ha1 : PolyCalls.extractCbArrowUnique G (inputs.getD entrySlot []) with
            | none => rw [ha1] at harrs; cases harrs
            | some a1 =>
              cases ha2 : PolyCalls.extractCbArrowUnique G (c.context.getD cb.cbSlot []) with
              | none => rw [ha1, ha2] at harrs; cases harrs
              | some a2 =>
                rw [ha1, ha2] at harrs
                simp only [Bool.and_eq_true, beq_iff_eq] at harrs
                obtain ⟨ha_eq, hds⟩ := harrs
                subst ha_eq
                have heR : EnvOk G (claim drv).context ρ s.n s.W :=
                  PromiseCalls.envOk_intRefines hint_ref he hkS.2.2.2.2.2
                have hlen_ctx : (claim drv).context.length = c.context.length := by
                  simp only [PromiseCalls.intRefines, Bool.and_eq_true, beq_iff_eq] at hint_ref
                  exact hint_ref.1
                rcases s with ⟨sn, sW, sh, spos, sadm, sok⟩
                cases sn with
                | zero => omega
                | succ n' =>
                dsimp only at hkn hle_n hwext hm₀ hroles hcf hold hst hρ href heR hkS
                obtain ⟨hne_u, hne_n, hfn_v, hfn_r, hr_v, hr_ty, hr_r, ha_v, ha_r, ha_ty⟩ :=
                  cbDerivSig_sound htm_eq (by rw [hlen_ctx]; exact hsc) hrv harv
                    (Bool.or_eq_true_iff.mp htr) hds hcodes hsums heR sadm sok (htm_eq.symm ▸ href)
                have hcb_eq : ρ cb.cbSlot = envOf L d entrySlot := hst.links.1 cb.cbSlot entrySlot hlink
                have hn'_lt_sn : n' < n' + 1 := Nat.lt_succ_self n'
                have hn'_lt : n' < k₀ := Nat.lt_of_lt_of_le hn'_lt_sn hle_n
                let V' : WorldT n' := trunc n' (Nat.le_succ n') sW
                have hW'_0 : WExt (trunc n' (Nat.le_of_lt hn'_lt) W₀) V' := by
                  simpa [V', trunc_trunc] using WExt_trunc (Nat.le_succ n') hwext
                have hcb_sig := sctx.hcbSigs (cb.cbVar, entrySlot) hes_mem
                obtain ⟨hrc_eq, harg_eq⟩ := PolyCalls.extractCbArrowUnique_unique ha1 hcb_sig
                have hr_ty' : (sctx.cbSigs entrySlot).1 n' V' (instantiate 0 ρ recv) := by
                  rw [hrc_eq]
                  exact ⟨by rw [hrecv_u]; rfl, (meaning_adm G a1.1).down_le (n' + 1) n' (Nat.le_succ n') sW _ hr_ty⟩
                have ha_ty' : (sctx.cbSigs entrySlot).2 n' V' (argTms.map (instantiate 0 ρ)) := by
                  rw [harg_eq]
                  exact ArgsShort_transfer (fun A hA => by
                    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hA; exact meaning_adm G T)
                    ha_ty n' (Nat.le_succ n') V' (WExt_refl _)
                have hfn_r' : RefsOk V' (envOf L d entrySlot) := by
                  rw [← hcb_eq]; exact RefsOk_trunc (Nat.le_succ n') hfn_r
                have hr_r' : RefsOk V' (instantiate 0 ρ recv) :=
                  RefsOk_trunc (Nat.le_succ n') hr_r
                have ha_r' : ∀ a ∈ argTms.map (instantiate 0 ρ), RefsOk V' a := fun a ha =>
                  RefsOk_trunc (Nat.le_succ n') (ha_r a ha)
                obtain ⟨res_c, hinv, hsafe_c⟩ := sctx.hcbOk (cb.cbVar, entrySlot) hes_mem
                  (hcb_eq ▸ hne_u) (hcb_eq ▸ hne_n) n' hn'_lt V' hW'_0
                  (WorldAdm_trunc (Nat.le_succ n') sadm) sh
                  (HeapOk_trunc n' sW sh sok) hfn_r'
                  ⟨hst.owned, hst.interleaved⟩ (fun B hB' => hst.boundsSame B (List.mem_of_getElem? hB'))
                  (instantiate 0 ρ recv) hr_v hr_ty' hr_r'
                  (argTms.map (instantiate 0 ρ)) ha_v ha_r' ha_ty'
                have hinst_eq : instantiate 0 ρ (.invoke (.var cb.cbSlot) recv argTms) =
                    .invoke (ρ cb.cbSlot) (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) := by
                  simp [instantiate, instantiateArgs_eq_map]
                rw [hinst_eq] at hsteps
                obtain ⟨k', hk_eq, hsteps'⟩ := invoke_first_step hv (hcb_eq.symm ▸ hinv) hsteps
                obtain ⟨_, _, hI⟩ := safePostExcV_run_post hsafe_c hsteps' (by omega) hv
                have hB_holds := sctx.hbound cb.cbVar B_entry hB
                  (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) sh h'
                  ⟨hst.owned, hst.interleaved⟩ (hst.boundsSame B_entry (List.mem_of_getElem? hB)) hI
                have hB_at : cb.boundAtNode.Holds (isConfined W₀) ρ sh h' :=
                  (mapEffectSpec_holds_iff hmapB (fun _ _ hs => selfNodeSlot_env hst.links hs)).mpr hB_holds
                refine ⟨hwfB, hpub, by rwa [hder, hexpr] at hnot_flag, hB_at, hst.interleaved.cbStep hcbVar_lt hI, ?_⟩
                exact boundsSame_of_totalSpec_mod (s := ⟨n' + 1, sW, sh, spos, sadm, sok⟩)
                  hρ hroles hst.links hold hst.boundsSame hpres (fun _ _ => rfl) hB_at
      | _ => rw [hexpr] at hchk; cases hchk
    | _ => rw [hexpr] at hchk; cases hchk

omit [Hashable ι] in
/-- Structural-recursion helper: `selectedOperands` + checked tree implies `checkScope`
on the top-level claim term. -/
private theorem selectedOperands_checkScope {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {stepK : HeapKnowledge.Knowledge} :
    ∀ (e : ProgramCertificates.Evidence ι),
      ExpressionEffects.selectedOperands e = true →
      (ProgramCertificates.checkTreeUsing G images e codes sums = true ∨
       PromiseCalls.requiresTree G images stepK codes sums e = true) →
      ProgramCertificates.checkScope (claim e).context.length (claim e).term = true
  | .node je re pse, ho, ht => by
    have hcs_all : ∀ {w : Nat} {ts : List Tm}, (∀ a ∈ ts, ProgramCertificates.checkScope w a = true) →
        ProgramCertificates.checkScopes w ts = true := by
      intro w ts
      induction ts with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro ha
        simp only [ProgramCertificates.checkScopes, Bool.and_eq_true]
        exact ⟨ha a (by simp), ih (fun b hb => ha b (by simp [hb]))⟩
    cases re with
    | sub prf =>
      cases pse with
      | cons q rs =>
        cases rs with
        | nil =>
          simp only [ExpressionEffects.selectedOperands] at ho
          have hloc : LocalUsing G images je (.sub prf) [claim q] codes (sums := sums) ∧
              (checkTreeUsing G images q codes sums = true ∨
               PromiseCalls.requiresTree G images stepK codes sums q = true) := by
            rcases ht with h1 | h2
            · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
              exact ⟨h1.1, .inl (h1.2 ⟨q, by simp⟩ (List.mem_attach _ _))⟩
            · simp only [PromiseCalls.requiresTree, Bool.and_eq_true, decide_eq_true_eq] at h2
              refine ⟨h2.1, .inr ?_⟩
              cases q with
              | node _ rq _ =>
                cases rq with
                | sub _ => simp [PromiseCalls.requiresApp] at h2
                | _ => exact h2.2
          obtain ⟨hΓe, hte, _⟩ := hloc.1
          simp only [claim]
          rw [← hΓe, ← hte]
          exact selectedOperands_checkScope q ho hloc.2
        | cons _ _ => simp [ExpressionEffects.selectedOperands] at ho
      | nil => simp [ExpressionEffects.selectedOperands] at ho
    | app eff =>
      simp only [ExpressionEffects.selectedOperands, List.all_eq_true, Bool.and_eq_true] at ho
      have hloc : LocalUsing G images je (.app eff) (pse.map claim) codes (sums := sums) (allowRequires := true) := by
        rcases ht with h1 | h2
        · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
          cases pse with
          | nil => cases je with | mk _ tm _ => cases tm <;> exact h1.1.elim
          | cons jf rest =>
            cases rest with
            | nil => cases je with | mk _ tm _ => cases tm <;> exact h1.1.elim
            | cons jr jas =>
              rcases je with ⟨Γ, tm, A⟩
              cases tm <;> try exact (h1.1 : False).elim
              obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1.1
              refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
              split at a8
              · exact ⟨a8.1, a8.2.1, a8.2.2.1, .inl rfl⟩
              · exact (a8 : False).elim
        · simp only [PromiseCalls.requiresTree, PromiseCalls.requiresApp, Bool.and_eq_true, decide_eq_true_eq] at h2
          exact h2.1.1.2
      cases pse with
      | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
      | cons jf rest =>
        cases rest with
        | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
        | cons jr jas =>
          rcases je with ⟨Γ, tm, A⟩
          cases tm <;> try exact (hloc : False).elim
          rename_i fn' recv' args'
          obtain ⟨hΓf, htf, hΓr, htr, hargs, _, hctxs, _⟩ := hloc
          have hsf := (ho jf (by simp)).2; rw [hΓf, htf] at hsf
          have hsr := (ho jr (by simp)).2; rw [hΓr, htr] at hsr
          simp only [claim, ProgramCertificates.checkScope, Bool.and_eq_true, hsf, hsr, true_and]
          apply hcs_all
          intro a ha
          rw [← hargs] at ha
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          have hp' := List.mem_of_mem_take hp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
          have hsx := (ho x (by simp [hx])).2
          rw [hctxs (claim x) hp'] at hsx; exact hsx
    | callRest eff k u flags P =>
      simp only [ExpressionEffects.selectedOperands, Bool.and_eq_true, List.all_eq_true] at ho
      have hloc : LocalUsing G images je (.callRest eff k u flags P) (pse.map claim) codes (sums := sums) := by
        rcases ht with h1 | h2
        · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.1
        · simp [PromiseCalls.requiresTree, PromiseCalls.requiresApp] at h2
      cases pse with
      | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
      | cons jf rest =>
        cases rest with
        | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
        | cons jr jas =>
          rcases je with ⟨Γ, tm, A⟩
          cases tm <;> try exact (hloc : False).elim
          obtain ⟨hΓf, htf, hΓr, htr, hctxs, _, _, hargs, _⟩ := hloc
          have hsf := ho.1 jf (by simp); rw [hΓf, htf] at hsf
          have hsr := ho.1 jr (by simp); rw [hΓr, htr] at hsr
          simp only [claim, ProgramCertificates.checkScope, Bool.and_eq_true, hsf, hsr, true_and]
          apply hcs_all
          intro a ha
          rw [hargs] at ha
          rcases List.mem_append.mp ha with ha1 | ha2
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha1
            have hp' := List.mem_of_mem_take hp
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
            have hsx := ho.1 x (by simp [hx])
            rw [hctxs (claim x) hp'] at hsx; exact hsx
          · obtain ⟨⟨b, p⟩, hbp, rfl⟩ := List.mem_map.mp ha2
            have hp' := List.mem_of_mem_drop (List.of_mem_zip hbp).2
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
            have hsx := ho.1 x (by simp [hx])
            rw [hctxs (claim x) hp'] at hsx
            cases b <;> simpa [spreadTerm, ProgramCertificates.checkScope] using hsx
    | construct eff =>
      simp only [ExpressionEffects.selectedOperands, List.all_eq_true, Bool.and_eq_true] at ho
      have hloc : LocalUsing G images je (.construct eff) (pse.map claim) codes (sums := sums) (allowRequires := true) := by
        rcases ht with h1 | h2
        · simp only [checkTreeUsing_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
          cases pse with
          | nil => cases je with | mk _ tm _ => cases tm <;> exact h1.1.elim
          | cons jf jas =>
            rcases je with ⟨Γ, tm, A⟩
            cases tm <;> try exact (h1.1 : False).elim
            obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1.1
            refine ⟨a1, a2, a3, a4, a5, ?_⟩
            split at a6
            · exact ⟨a6.1, .inl (a6.2.resolve_right (fun h => Bool.noConfusion h.1))⟩
            · exact (a6 : False).elim
        · simp only [PromiseCalls.requiresTree, PromiseCalls.requiresApp, Bool.and_eq_true, decide_eq_true_eq] at h2
          exact h2.1.1.2
      cases pse with
      | nil => rcases je with ⟨_, tm, _⟩; cases tm <;> exact hloc.elim
      | cons jf jas =>
        rcases je with ⟨Γ, tm, A⟩
        cases tm <;> try exact (hloc : False).elim
        obtain ⟨hΓf, htf, hargs, _, hctxs, _⟩ := hloc
        have hsf := (ho jf (by simp)).2; rw [hΓf, htf] at hsf
        simp only [claim, ProgramCertificates.checkScope, Bool.and_eq_true, hsf, true_and]
        apply hcs_all
        intro a ha
        rw [← hargs] at ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        have hp' := List.mem_of_mem_take hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp'
        have hsx := (ho x (by simp [hx])).2
        rw [hctxs (claim x) hp'] at hsx; exact hsx
    | _ => simp [ExpressionEffects.selectedOperands] at ho

omit [Hashable ι] in
set_option maxHeartbeats 600000 in
/-- **Soundness of `checkOwnStep`**: when a non-callback, non-poly-call node
inside `SelfPoly` returns normally in `k < s.n` steps, `InterleavedAt` advances
via `.ownStep` and `B.Same` holds for all `B ∈ sp.pe.bounds`. -/
private theorem checkOwnStep_sound {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {inputs : List (Ty ι)}
    {sp : PolyCalls.SelfPoly} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : IndexedHeap} {v : Val} {k : Nat} {Priv : Nat → Prop}
    {sctx : SelfPolyCtx G W₀ ε.heap inputs L d sp}
    (hchk : PolyCalls.checkOwnStep G images codes sums inputs.length sp conf l node c stepK deriv = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : widthFn l = c.context.length)
    (hok₀ : HeapOk k₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ (envOf L d))
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hρ : RootsOk s.W ρ)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hle_n : s.n ≤ k₀) (hwext : WExt (trunc s.n hle_n W₀) s.W)
    (hm₀ : ε.heap.length ≤ s.h.length)
    (hroles : ∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc)
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ ε.heap.length s.h Priv)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ ε.heap s.h)
    (hpubEntry : ModuleOwnership.PublicEntryHolds conf.modHolders inputs.length (envOf L d) W₀ ε.heap)
    (hst : SelfPolyState sctx l ρ s.h Priv)
    (harrKeep : LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?)
    (hconfCallKeep : LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?)
    (hv : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    ∃ owned',
      (∀ loc, hst.owned loc → owned' loc) ∧
      (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
      (∀ loc, owned' loc → loc < s'.h.length) ∧
      (∀ loc, s.h.length ≤ loc → loc < s'.h.length →
        ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
         LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression ||
         LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l)) = true →
        owned' loc) ∧
      (sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
        ∀ loc, s.h.length ≤ loc → loc < s'.h.length → owned' loc) ∧
      CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
        (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
        (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
        owned' s'.h ∧
      ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h := by
  have hlen_step : s.h.length ≤ s'.h.length := steps_length_le_poly hsteps
  have hpack_add :
      CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
        (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
        (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
        (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s'.h →
      (∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h) →
      ∃ owned',
        (∀ loc, hst.owned loc → owned' loc) ∧
        (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
        (∀ loc, owned' loc → loc < s'.h.length) ∧
        (∀ loc, s.h.length ≤ loc → loc < s'.h.length →
          ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
           LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression ||
           LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l)) = true →
          owned' loc) ∧
        (sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
          ∀ loc, s.h.length ≤ loc → loc < s'.h.length → owned' loc) ∧
        CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
          (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
          (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
          owned' s'.h ∧
        ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h :=
    fun hint hsame =>
      ⟨fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length),
       fun _ => .inl,
       fun loc h => h.elim (hst.ownedGe loc) (fun h1 => Nat.le_trans hm₀ h1.1),
       fun loc h => h.elim (fun ho => Nat.lt_of_lt_of_le (hst.ownedLt loc ho) hlen_step) (fun h1 => h1.2),
       fun _ h1 h2 _ => .inr ⟨h1, h2⟩,
       fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩,
       hint, hsame⟩
  unfold PolyCalls.checkOwnStep at hchk
  dsimp only at hchk
  -- Branch 1: Pure / allocating (`Purity.inspectTerm`)
  split at hchk
  · rename_i hpure
    simp only [Bool.and_eq_true] at hpure
    have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
      HeapExpressionRules.inspect_instantiate (d := 0) hpure.1 (by simpa using hpure.2) he
    have hpref : s.h.IsPrefix s'.h :=
      inspect_steps_prefix_poly hsteps hinst (Confinement.heapVals_of_indexed s)
    have hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := fun loc hlt _ => by
      obtain ⟨ts, hts⟩ := hpref; rw [← hts, List.getElem?_append_left hlt]
    exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step hkeep))
      (boundsSame_of_prefix hpref hle_n hwext hρ₀ hchk hst.boundsSame)
  -- Branch 2: Confined array element write (`isConfArrElemWrite`)
  · rename_i hnot_pure
    split at hchk
    · rename_i harr
      have hkeep := harrKeep harr
      exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step hkeep))
        (boundsSame_of_noPriv_agree hwl hcf hst.links hρ hm₀ hlen_step hkeep hst.boundsSame hchk)
    -- Remaining branches: match `node.expression`
    · rename_i hnot_arr
      have hfallback :
          (if LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) &&
              (sp.pe.bounds.all fun B_j =>
                PolyCalls.specReadsNoHeap B_j ||
                match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                | none => false
                | some B_jAt =>
                  B_jAt.entries.all fun (R, _) =>
                    PolyCalls.regionReadsNoHeap R ||
                    match R with
                    | .reach z _ => z < c.context.length && !(conf.at l).holders.contains z
                    | _ => false) then true
           else
             match LocalConfinement.modCallSpec G images codes sums c node stepK deriv,
                   PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) sp.pe.own with
             | some callSpec, some ownAtNode =>
               let entryPub := PolyCalls.isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links
               PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) callSpec ownAtNode entryPub &&
               (PolyCalls.specOnlyPublicOrPriv (conf.at l) callSpec entryPub ||
                ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
                 PolyCalls.invokeNoLeak G c.context (sp.links.at l).links sp inputs.length node.expression)) &&
               (sp.pe.bounds.all fun B_j =>
                 PolyCalls.specReadsNoHeap B_j ||
                 match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                 | none => false
                 | some B_jAt => PolyCalls.specPreservesSame callSpec B_jAt (fun x => (conf.at l).publicSlots.contains x))
             | _, _ => false) = true →
          ∃ owned',
            (∀ loc, hst.owned loc → owned' loc) ∧
            (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
            (∀ loc, owned' loc → loc < s'.h.length) ∧
            (∀ loc, s.h.length ≤ loc → loc < s'.h.length →
              ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
               LocalConfinement.isConfArrElemWrite c.context.length (conf.at l) node.expression ||
               LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l)) = true →
              owned' loc) ∧
            (sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
              ∀ loc, s.h.length ≤ loc → loc < s'.h.length → owned' loc) ∧
            CallEffects.InterleavedAt sp.pe.own sctx.I_outer sp.pe.bounds.length
              (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
              (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))
              owned' s'.h ∧
            ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h := by
        intro hfb
        split at hfb
        · rename_i hcc
          simp only [Bool.and_eq_true] at hcc
          have hkeep := hconfCallKeep hcc.1
          exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step hkeep))
            (boundsSame_of_noPriv_agree hwl hcf hst.links hρ hm₀ hlen_step hkeep hst.boundsSame hcc.2)
        · cases hms : LocalConfinement.modCallSpec G images codes sums c node stepK deriv with
          | none => rw [hms] at hfb; cases hfb
          | some callSpec =>
            cases hownMap : PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) sp.pe.own with
            | none => rw [hms, hownMap] at hfb; cases hfb
            | some ownAtNode =>
              rw [hms, hownMap] at hfb
              simp only [Bool.and_eq_true, Bool.or_eq_true] at hfb
              obtain ⟨⟨hcoe, hleak⟩, hpres⟩ := hfb
              obtain ⟨_, hcs_holds⟩ := LocalConfinement.modCallSpec_sound hms hcodes hsums he hkS hv href hsteps hkn
              have hownAt_nh := mapEffectSpec_readsNoHeap sctx.hownNh hownMap
              have hsame_out : ownAtNode.Same (isConfined W₀) ρ ε.heap s.h :=
                PolyCalls.effectSpec_same_of_noHeap hownAt_nh _ _ hm₀
              have ⟨hd_at_eq, hm_at_eq⟩ := mapEffectSpec_dflt_hasModState_iff hownMap
              have hentryPub : ∀ x,
                  PolyCalls.isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links x = true →
                  ModuleOwnership.DirectOldPublic W₀ ε.heap (ρ x) := by
                intro x hx
                unfold PolyCalls.isEntryPublicSlot at hx
                cases hmh : conf.modHolders with
                | none => rw [hmh] at hx; cases hx
                | some mh =>
                  rw [hmh] at hx hpubEntry
                  obtain ⟨⟨s0, op⟩, hmem_ln, hp_ln⟩ := List.any_eq_true.mp hx
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hp_ln
                  obtain ⟨⟨rfl, hop_lt⟩, hop_not⟩ := hp_ln
                  rw [hst.links.1 s0 op hmem_ln]
                  exact (ModuleOwnership.oldPublic_of_entryPublic hok₀ hpubEntry).2 op hop_lt
                    (fun hm => by rw [List.contains_iff_mem.mpr hm] at hop_not; cases hop_not)
              obtain ⟨hle_own, hkeep_own, hdflt_own⟩ := PolyCalls.checkOwnEmbed_sound s.ok hρ hm₀ hroles
                hcf hst.privSub hold
                (fun hb hd hm loc hge hlt => hst.beforeCb hb (hd_at_eq.symm.trans hd) (hm_at_eq.symm.trans hm) loc hge hlt)
                hsame_out (hwl.symm ▸ hcoe) hentryPub
              have hown_bnd_eq : ∀ loc,
                  ownAtNode.bnd (isConfined W₀) ρ ε.heap loc =
                  sp.pe.own.bnd (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc := fun loc =>
                PolyCalls.mapEffectSpec_bnd hownMap (fun _ _ hs => selfNodeSlot_env hst.links hs) (isConfined W₀) ε.heap loc
              have hsame_end := boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres hcs_holds
              have hmod_step : ∀ loc u, loc < ε.heap.length → s.h[loc]? = some u →
                  ∃ u', s'.h[loc]? = some u' ∧
                    (sp.pe.own.bnd (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc).Holds ε.heap.length u u' := by
                intro loc u hlt0 hu
                obtain ⟨u', hu', hch⟩ := hcs_holds.2 loc u hu
                have hch' : (sp.pe.own.bnd (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc).Holds s.h.length u u' :=
                  hch.mono (by rw [← hown_bnd_eq loc]; exact hle_own loc hlt0)
                exact ⟨u', hu', Change.Holds.trans hm₀ (Change.Holds.refl _ _ _) hch'⟩
              have hkeep_step : ∀ loc, loc < s.h.length →
                  (loc < ε.heap.length → sp.pe.own.bnd (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc = .keep) →
                  sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false → ¬ hst.owned loc →
                  s'.h[loc]? = s.h[loc]? := by
                intro loc hlt1 hkp hd_o hms_o hno
                obtain ⟨u, hu⟩ : ∃ u, s.h[loc]? = some u := ⟨s.h[loc], List.getElem?_eq_getElem hlt1⟩
                obtain ⟨u', hu', hch⟩ := hcs_holds.2 loc u hu
                have hcb_k : callSpec.bnd (isConfined s.W) ρ s.h loc = .keep := by
                  by_cases hlt0 : loc < ε.heap.length
                  · have h1 := hle_own loc hlt0
                    rw [hown_bnd_eq loc, hkp hlt0] at h1
                    cases hb : callSpec.bnd (isConfined s.W) ρ s.h loc <;> simp [hb, Change.le, Change.rank] at h1 ⊢
                  · exact hkeep_own loc (Nat.le_of_not_lt hlt0) hlt1 hno (.inl (hm_at_eq.trans hms_o))
                rw [hcb_k] at hch; simp only [Change.Holds] at hch; rw [hu', hch, hu]
              rcases hleak with honly | ⟨hms_or, hinl⟩
              · have hownStep : sp.pe.own.OwnStep (isConfined W₀) (Target.selfCallEnv sp.receiverless L d)
                    ε.heap hst.owned (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s.h s'.h
                    (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                  refine ⟨heapOk_scoped s.ok, hcs_holds.1, hmod_step, hkeep_step,
                    fun _ => .inl, fun _ h => h, fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩, ?_⟩
                  intro PrivE Extra _ _ hPcov _ hcl1 loc hlt2 hnot u hget
                  by_cases hlt1 : loc < s.h.length
                  · have hcs_k : callSpec.bnd (isConfined s.W) ρ s.h loc = .keep :=
                      specOnlyPublicOrPriv_keep hcf.2.2.1 hcf.2.2.2.1 hst.privSub hold hroles honly hle_own
                        (fun m hlt0 hnp hnc => by rw [hown_bnd_eq m]; exact hPcov m hlt0 hnp hnc)
                        (.inr rfl) (fun h => hnot (.inl h)) (fun h => hnot (.inr (.inl (.inl h)))) hentryPub
                    obtain ⟨u₀, hu₀⟩ : ∃ u₀, s.h[loc]? = some u₀ := ⟨s.h[loc], List.getElem?_eq_getElem hlt1⟩
                    obtain ⟨u', hu', hch⟩ := hcs_holds.2 loc u₀ hu₀
                    rw [hcs_k] at hch; simp only [Change.Holds] at hch
                    rw [hu', hch] at hget; cases hget
                    have hnp1 := hcl1 loc hlt1 (fun h => hnot (by rcases h with h1 | h2 | h3 <;> simp_all)) u hu₀
                    intro x hx m hdm hm
                    rcases hm with h1 | (h2 | ⟨hge1, _⟩) | h3
                    · exact hnp1 x hx m hdm (.inl h1)
                    · exact hnp1 x hx m hdm (.inr (.inl h2))
                    · exact Nat.not_lt.mpr hge1 (heapOk_scoped s.ok loc hlt1 u hu₀ x hx m hdm)
                    · exact hnp1 x hx m hdm (.inr (.inr h3))
                  · exact False.elim (hnot (.inr (.inl (.inr ⟨Nat.le_of_not_lt hlt1, hlt2⟩))))
                exact hpack_add (hst.interleaved.ownStep hownStep) hsame_end
              · -- `invokeNoLeak`: `ownAtNode.hasModState = true ∨ ownAtNode.dflt ≠ .keep`, keep `owned' := hst.owned`!
                have hnot_dm : ¬ (sp.pe.own.dflt = .keep ∧ sp.pe.own.hasModState = false) := by
                  rintro ⟨hd0, hm0⟩
                  rcases hms_or with hm_t | hd_ne
                  · rw [hm_at_eq, hm0] at hm_t; cases hm_t
                  · simp only [bne_iff_ne] at hd_ne
                    exact hd_ne (hd_at_eq.trans hd0)
                have hsc_e : ProgramCertificates.checkScope c.context.length node.expression = true := by
                  unfold LocalConfinement.modCallSpec at hms
                  cases hder : deriv with
                  | none => rw [hder] at hms; cases hms
                  | some drv =>
                    rw [hder] at hms; dsimp only at hms
                    split at hms
                    · rename_i hdc_ops
                      simp only [Bool.and_eq_true] at hdc_ops
                      obtain ⟨hdc, hops⟩ := hdc_ops
                      simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
                      have hlen_c : (claim drv).context.length = c.context.length := by
                        have := hdc.1.2
                        simp only [PromiseCalls.intRefines, Bool.and_eq_true, beq_iff_eq] at this
                        exact this.1
                      have hsc_d := selectedOperands_checkScope (G := G) (images := images) (codes := codes)
                        (sums := sums) (stepK := stepK) drv hops (Bool.or_eq_true_iff.mp hdc.2)
                      rw [← hlen_c, ← hdc.1.1]; exact hsc_d
                    · cases hms
                have hownStep : sp.pe.own.OwnStep (isConfined W₀) (Target.selfCallEnv sp.receiverless L d)
                    ε.heap hst.owned hst.owned s.h s'.h
                    (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                  refine ⟨heapOk_scoped s.ok, hcs_holds.1, hmod_step, hkeep_step,
                    fun _ h => h, fun _ => .inl, fun hd0 hm0 => False.elim (hnot_dm ⟨hd0, hm0⟩), ?_⟩
                  intro PrivE Extra hPlt hEge _ hnl hcl1
                  have hnr := invokeNoLeak_noPrivRef_scoped hok₀ hρ₀ he hst.links hst.ownedGe
                    (fun loc he => (hEge loc he).1) hnl hsc_e hinl
                  have hbdP : ∀ m, PrivE m ∨ hst.owned m ∨ Extra m → m < s.h.length := fun m hm => by
                    rcases hm with hp | ho | he
                    · exact Nat.lt_of_lt_of_le (hPlt m hp) hm₀
                    · exact hst.ownedLt m ho
                    · exact (hEge m he).2
                  exact (PolyCalls.steps_anchored_of_noPrivRef (heapOk_vals s.ok) hsteps hnr hbdP hcl1).2
                by_cases hcc_t : LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true
                · exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step (hconfCallKeep hcc_t))) hsame_end
                · exact ⟨hst.owned, fun _ h => h, hst.ownedGe,
                    fun loc ho => Nat.lt_of_lt_of_le (hst.ownedLt loc ho) hlen_step,
                    fun _ _ _ hfl => by
                      simp only [Bool.or_eq_true] at hfl
                      rcases hfl with (hp | ha) | hc
                      · exact absurd hp hnot_pure
                      · exact absurd ha hnot_arr
                      · exact absurd hc hcc_t,
                    fun hd0 hm0 => False.elim (hnot_dm ⟨hd0, hm0⟩),
                    hst.interleaved.ownStep hownStep, hsame_end⟩
      -- Now match `node.expression` for Case 2 (`.writeAt f (.var x) (.var y)`) vs fallback
      by_cases h_is_wa : ∃ f x y, node.expression = .writeAt f (.var x) (.var y)
      · obtain ⟨f, x, y, hexpr⟩ := h_is_wa
        rw [hexpr] at hchk hsteps href
        dsimp only at hchk
        split at hchk
        · rename_i hxy
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
          obtain ⟨hx_lt, hy_lt⟩ := hxy
          have hx_v : isVal (ρ x) = true := ObjectMerge.meaning_isVal (he.2 x _ (List.getElem?_eq_getElem hx_lt))
          have hy_v : isVal (ρ y) = true := ObjectMerge.meaning_isVal (he.2 y _ (List.getElem?_eq_getElem hy_lt))
          simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
          obtain ⟨fs, cd, oid, loc, hρx_eq, hlk, hloc_lt, hh'_eq, _⟩ := steps_writeAt_inv hx_v hy_v hv hsteps
          -- Case 2a: write to locally confined `owned` object
          split at hchk
          · rename_i h2a
            simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at h2a
            obtain ⟨⟨hf_ne, hx_own⟩, hbounds_ok⟩ := h2a
            have hloc_priv : Priv loc := hcf.2.2.1 x hx_own loc (by
              simp only [Footprints.fieldLocs, hρx_eq, fieldsOf, List.mem_map, List.mem_filter, bne_iff_ne]
              exact ⟨(f, loc), ⟨lookup_mem_pair hlk, hf_ne⟩, rfl⟩)
            have hkeep : ∀ m, m < s.h.length → ¬ Priv m → s'.h[m]? = s.h[m]? := fun m _ hnpm => by
              have hne : loc ≠ m := fun heq => hnpm (heq ▸ hloc_priv)
              rw [hh'_eq, List.getElem?_set_ne hne]
            exact hpack_add (hst.interleaved.ownStep (ownStep_of_keep_outside_priv hcf.1 hst.privSub hlen_step hkeep))
              (boundsSame_of_noPriv_agree hwl hcf hst.links hρ hm₀ hlen_step hkeep hst.boundsSame hbounds_ok)
          -- Case 2b: direct write to entry-linked param field covered by `sp.pe.own`
          · split at hchk
            · rename_i h2b
              simp only [Bool.and_eq_true, Bool.or_eq_true] at h2b
              obtain ⟨⟨hany_ln, hin_pub⟩, hpres_2b⟩ := h2b
              obtain ⟨⟨sx, origPos⟩, hln_mem, hpred_ln⟩ := List.any_eq_true.mp hany_ln
              simp only [Bool.and_eq_true, beq_iff_eq] at hpred_ln
              obtain ⟨hsx, hany_own⟩ := hpred_ln
              subst sx
              obtain ⟨⟨R_o, ch_o⟩, hRo_mem, hRo_pred⟩ := List.any_eq_true.mp hany_own
              simp only [Bool.and_eq_true, beq_iff_eq] at hRo_pred
              obtain ⟨hch_o, hRo_match⟩ := hRo_pred
              subst ch_o
              cases R_o with
              | base r_o =>
                cases r_o with
                | field p fk =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRo_match
                  obtain ⟨hsep_p, hfk⟩ := hRo_match
                  subst fk
                  have hρx_entry : ρ x = envOf L d origPos := hst.links.1 x origPos hln_mem
                  have hself_p : Target.selfCallEnv sp.receiverless L d p = ρ x := by
                    rw [hρx_entry]
                    unfold PolyCalls.selfEntryPos at hsep_p
                    unfold Target.selfCallEnv
                    cases hr : sp.receiverless <;> simp only [hr, ↓reduceIte, Bool.false_eq_true] at hsep_p ⊢
                    · cases hsep_p; rfl
                    · cases p with
                      | zero => cases hsep_p
                      | succ i => cases hsep_p; rfl
                  have hloc_lt0 : loc < ε.heap.length :=
                    refsOk_field_lt hok₀ (hρ₀ origPos) (by rw [← hρx_entry, hρx_eq]; exact hlk)
                  have hRo_mem_loc : (EffectRegion.base (.field p f)).mem (isConfined W₀)
                      (Target.selfCallEnv sp.receiverless L d) ε.heap loc = true := by
                    simp [EffectRegion.mem, Region.mem, hself_p, hρx_eq, fieldsOf, hlk]
                  have hown_any : sp.pe.own.bnd (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc = .any := by
                    have hc_in : Change.any ∈ sp.pe.own.cov (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc :=
                      List.mem_map.mpr ⟨(.base (.field p f), .any), List.mem_filter.mpr ⟨hRo_mem, hRo_mem_loc⟩, rfl⟩
                    unfold EffectSpec.bnd
                    cases hcs : sp.pe.own.cov (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap loc with
                    | nil => rw [hcs] at hc_in; cases hc_in
                    | cons d0 ds =>
                      have hle := le_maxChanges_of_mem_poly (c := .any) (cs := d0 :: ds) (by rwa [← hcs])
                      cases hm : CallEffects.maxChanges (d0 :: ds) <;> simp [hm, Change.le, Change.rank] at hle ⊢
                  have hstep_spec : (⟨[(.base (.field x f), .any)], .keep⟩ : EffectSpec).Holds (isConfined s.W) ρ s.h s'.h := by
                    refine ⟨by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, fun m u hu => ?_⟩
                    by_cases hml : m = loc
                    · subst hml
                      have hmem_xf : (EffectRegion.base (.field x f)).mem (isConfined s.W) ρ s.h m = true := by
                        simp [EffectRegion.mem, Region.mem, hρx_eq, fieldsOf, hlk]
                      have hb_m : (⟨[(.base (.field x f), .any)], .keep⟩ : EffectSpec).bnd (isConfined s.W) ρ s.h m = .any := by
                        simp [EffectSpec.bnd, EffectSpec.cov, hmem_xf, CallEffects.maxChanges, Change.max, Change.le, Change.rank]
                      exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hb_m]; trivial⟩
                    · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                  have hownStep : sp.pe.own.OwnStep (isConfined W₀) (Target.selfCallEnv sp.receiverless L d)
                      ε.heap hst.owned (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s.h s'.h
                      (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                    refine ⟨heapOk_scoped s.ok, by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, ?_, ?_,
                      fun _ => .inl, fun _ h => h, fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩, ?_⟩
                    · intro m u hlt0 hu
                      by_cases hml : m = loc
                      · subst hml
                        exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hown_any]; trivial⟩
                      · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                    · intro m hlt1 hkp _ _ _
                      have hne : loc ≠ m := fun hml => by subst hml; have := hkp hloc_lt0; rw [hown_any] at this; cases this
                      rw [hh'_eq, List.getElem?_set_ne hne]
                    · intro PrivE Extra _ _ hPcov _ hcl1 m _ hnot u hget
                      by_cases hml : m = loc
                      · subst hml
                        rw [hh'_eq, List.getElem?_set_self hloc_lt] at hget; cases hget
                        rcases hin_pub with hinert | hpubx
                        · have hty_y := he.2 y _ (List.getElem?_eq_getElem hy_lt)
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some] at hinert
                          exact PolyCalls.isInertTy_noPrivRef hinert hty_y _
                        · have hx_mem : x ∈ (conf.at l).publicSlots := List.contains_iff_mem.mp hpubx
                          have hne_pub : (conf.at l).publicSlots ≠ [] := fun he => by rw [he] at hx_mem; cases hx_mem
                          obtain ⟨hocl, hox⟩ := hold.1 hne_pub
                          have hop : ModuleOwnership.OldPublic W₀ ε.heap m :=
                            ModuleOwnership.oldPublic_region_mem hocl (hox x hx_mem) (.field x f) rfl
                              (by simp [Region.mem, hρx_eq, fieldsOf, hlk])
                          have hnc0 : isConfined W₀ m = false := by
                            have := ModuleOwnership.oldPublic_not_isConfined hroles hop
                            rwa [isConfined_of_roles_eq hroles hop.1] at this
                          have hpe : PrivE m := Classical.byContradiction fun hnpE => by
                            have := hPcov m hop.1 hnpE hnc0
                            rw [hown_any] at this; cases this
                          exact False.elim (hnot (.inl hpe))
                      · rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml)] at hget
                        have hlt1 : m < s.h.length := (List.getElem?_eq_some_iff.mp hget).1
                        have hnp1 := hcl1 m hlt1 (fun h => hnot (by rcases h with h1 | h2 | h3 <;> simp_all)) u hget
                        intro z hz loc2 hdm hm2
                        rcases hm2 with h1 | (h2 | ⟨hge1, _⟩) | h3
                        · exact hnp1 z hz loc2 hdm (.inl h1)
                        · exact hnp1 z hz loc2 hdm (.inr (.inl h2))
                        · exact Nat.not_lt.mpr hge1 (heapOk_scoped s.ok m hlt1 u hget z hz loc2 hdm)
                        · exact hnp1 z hz loc2 hdm (.inr (.inr h3))
                  exact hpack_add (hst.interleaved.ownStep hownStep)
                    (boundsSame_of_totalSpec hρ hroles hst.links hold hst.boundsSame hpres_2b hstep_spec)
                | _ => simp at hRo_match
              | _ => simp at hRo_match
            -- Case 2c: write to module-confined `modOwned` object covered by `@state: any`
            · split at hchk
              · rename_i h2c
                simp only [Bool.and_eq_true, List.contains_iff_mem] at h2c
                obtain ⟨⟨⟨⟨hx_mod, hnoCb⟩, hinert_y⟩, hms_own⟩, hpres_2c⟩ := h2c
                have hcf_x : ModuleOwnership.ConfinedOrFresh ε.heap.length W₀ (ρ x) := hst.links.2 x hx_mod
                have hty_y := he.2 y _ (List.getElem?_eq_getElem hy_lt)
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some] at hinert_y
                have hown_ms : (EffectRegion.modState, Change.any) ∈ sp.pe.own.entries := by
                  obtain ⟨⟨R0, c0⟩, hm0, hp0⟩ := List.any_eq_true.mp hms_own
                  simp only [Bool.and_eq_true, beq_iff_eq] at hp0
                  obtain ⟨rfl, rfl⟩ := hp0; exact hm0
                have hown_bnd_ms : ∀ m, isConfined W₀ m = true →
                    sp.pe.own.bnd (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap m = .any := by
                  intro m hm
                  have hc_in : Change.any ∈ sp.pe.own.cov (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap m :=
                    List.mem_map.mpr ⟨(.modState, .any), List.mem_filter.mpr ⟨hown_ms, hm⟩, rfl⟩
                  unfold EffectSpec.bnd
                  cases hcs : sp.pe.own.cov (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap m with
                  | nil => rw [hcs] at hc_in; cases hc_in
                  | cons d0 ds =>
                    have hle := le_maxChanges_of_mem_poly (c := .any) (cs := d0 :: ds) (by rwa [← hcs])
                    cases hmx : CallEffects.maxChanges (d0 :: ds) <;> simp [hmx, Change.le, Change.rank] at hle ⊢
                have hown_has_ms : sp.pe.own.hasModState = true := by
                  simp only [EffectSpec.hasModState]
                  exact List.any_eq_true.mpr ⟨(.modState, .any), hown_ms, by simp⟩
                have hloc_disj := hcf_x f loc (by rw [hρx_eq]; exact lookup_mem_pair hlk)
                have hownStep : sp.pe.own.OwnStep (isConfined W₀) (Target.selfCallEnv sp.receiverless L d)
                    ε.heap hst.owned (fun loc => hst.owned loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) s.h s'.h
                    (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) := by
                  refine ⟨heapOk_scoped s.ok, by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, ?_, ?_,
                    fun _ => .inl, fun _ h => h, fun _ _ _ h1 h2 => .inr ⟨h1, h2⟩, ?_⟩
                  · intro m u hlt0 hu
                    by_cases hml : m = loc
                    · subst hml
                      rcases hloc_disj with hge0 | hconf0
                      · omega
                      · exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hown_bnd_ms m hconf0]; trivial⟩
                    · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                  · intro _ _ _ _ hms_f _
                    rw [hown_has_ms] at hms_f; cases hms_f
                  · intro PrivE Extra _ _ _ _ hcl1 m _ hnot u hget
                    by_cases hml : m = loc
                    · subst hml
                      rw [hh'_eq, List.getElem?_set_self hloc_lt] at hget; cases hget
                      exact PolyCalls.isInertTy_noPrivRef hinert_y hty_y _
                    · rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml)] at hget
                      have hlt1 : m < s.h.length := (List.getElem?_eq_some_iff.mp hget).1
                      have hnp1 := hcl1 m hlt1 (fun h => hnot (by rcases h with h1 | h2 | h3 <;> simp_all)) u hget
                      intro z hz loc2 hdm hm2
                      rcases hm2 with h1 | (h2 | ⟨hge1, _⟩) | h3
                      · exact hnp1 z hz loc2 hdm (.inl h1)
                      · exact hnp1 z hz loc2 hdm (.inr (.inl h2))
                      · exact Nat.not_lt.mpr hge1 (heapOk_scoped s.ok m hlt1 u hget z hz loc2 hdm)
                      · exact hnp1 z hz loc2 hdm (.inr (.inr h3))
                refine hpack_add (hst.interleaved.ownStep hownStep) ?_
                by_cases hlt0 : loc < ε.heap.length
                · have hconf0 : isConfined W₀ loc = true := hloc_disj.resolve_left (Nat.not_le.mpr hlt0)
                  have hms_holds : CallEffects.EffectSpec.modStateOnly.Holds (isConfined W₀) ρ s.h s'.h := by
                    refine ⟨by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, fun m u hu => ?_⟩
                    by_cases hml : m = loc
                    · subst hml
                      have hb : CallEffects.EffectSpec.modStateOnly.bnd (isConfined W₀) ρ s.h m = .any := by
                        simp [EffectSpec.modStateOnly, EffectSpec.bnd, EffectSpec.cov, EffectRegion.mem, hconf0,
                          CallEffects.maxChanges, Change.max, Change.le, Change.rank]
                      exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hb]; trivial⟩
                    · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                  exact boundsSame_of_totalSpec_mod hρ hroles hst.links hold hst.boundsSame hpres_2c
                    (fun _ _ => rfl) hms_holds
                · have hms_holds : CallEffects.EffectSpec.modStateOnly.Holds
                      (fun m => isConfined W₀ m || decide (m = loc)) ρ s.h s'.h := by
                    refine ⟨by rw [hh'_eq, List.length_set]; exact Nat.le_refl _, fun m u hu => ?_⟩
                    by_cases hml : m = loc
                    · subst hml
                      have hb : CallEffects.EffectSpec.modStateOnly.bnd
                          (fun m' => isConfined W₀ m' || decide (m' = m)) ρ s.h m = .any := by
                        simp [EffectSpec.modStateOnly, EffectSpec.bnd, EffectSpec.cov, EffectRegion.mem,
                          CallEffects.maxChanges, Change.max, Change.le, Change.rank]
                      exact ⟨ρ y, by rw [hh'_eq, List.getElem?_set_self hloc_lt], by rw [hb]; trivial⟩
                    · exact ⟨u, by rw [hh'_eq, List.getElem?_set_ne (Ne.symm hml), hu], Change.Holds.refl _ _ _⟩
                  exact boundsSame_of_totalSpec_mod hρ hroles hst.links hold hst.boundsSame hpres_2c
                    (fun m hm => by
                      have hne : m ≠ loc := fun heq => hlt0 (heq ▸ hm)
                      simp [hne]) hms_holds
              · cases hchk
        · cases hchk
      · have hfb_eq : (match node.expression with
            | .writeAt f (.var x) (.var y) =>
              if x < c.context.length && y < c.context.length then
                if f != CallArguments.arraySpineField && (conf.at l).owned.contains x &&
                    (sp.pe.bounds.all fun B_j =>
                      PolyCalls.specReadsNoHeap B_j ||
                      match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                      | none => false
                      | some B_jAt =>
                        B_jAt.entries.all fun (R, _) =>
                          PolyCalls.regionReadsNoHeap R ||
                          match R with
                          | .reach z _ => z < c.context.length && !(conf.at l).holders.contains z
                          | _ => false) then true
                else if (sp.links.at l).links.any (fun (s, origPos) =>
                    s == x &&
                    sp.pe.own.entries.any (fun (R, ch) =>
                      ch == .any &&
                      match R with
                      | .base (.field p fk) => PolyCalls.selfEntryPos sp.receiverless p == some origPos && fk == f
                      | _ => false)) &&
                    (PolyCalls.isInertTy G (c.context.getD y []) || (conf.at l).publicSlots.contains x) &&
                    (sp.pe.bounds.all fun B_j =>
                      PolyCalls.specReadsNoHeap B_j ||
                      match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                      | none => false
                      | some B_jAt => PolyCalls.specPreservesSame ⟨[(.base (.field x f), .any)], .keep⟩ B_jAt (fun x => (conf.at l).publicSlots.contains x)) then true
                else if (sp.links.at l).modOwned.contains x && sp.isBeforeCb l &&
                    PolyCalls.isInertTy G (c.context.getD y []) &&
                    sp.pe.own.entries.any (fun (R, ch) => ch == .any && R == .modState) &&
                    (sp.pe.bounds.all fun B_j =>
                      PolyCalls.specReadsNoHeap B_j ||
                      match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                      | none => false
                      | some B_jAt => PolyCalls.specPreservesSame CallEffects.EffectSpec.modStateOnly B_jAt (fun x => (conf.at l).publicSlots.contains x)) then true
                else false
              else false
            | _ =>
              if LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) &&
                  (sp.pe.bounds.all fun B_j =>
                    PolyCalls.specReadsNoHeap B_j ||
                    match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                    | none => false
                    | some B_jAt =>
                      B_jAt.entries.all fun (R, _) =>
                        PolyCalls.regionReadsNoHeap R ||
                        match R with
                        | .reach z _ => z < c.context.length && !(conf.at l).holders.contains z
                        | _ => false) then true
              else
                match LocalConfinement.modCallSpec G images codes sums c node stepK deriv,
                      PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) sp.pe.own with
                | some callSpec, some ownAtNode =>
                  let entryPub := PolyCalls.isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links
                  PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) callSpec ownAtNode entryPub &&
                  (PolyCalls.specOnlyPublicOrPriv (conf.at l) callSpec entryPub ||
                   ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
                    PolyCalls.invokeNoLeak G c.context (sp.links.at l).links sp inputs.length node.expression)) &&
                  (sp.pe.bounds.all fun B_j =>
                    PolyCalls.specReadsNoHeap B_j ||
                    match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                    | none => false
                    | some B_jAt => PolyCalls.specPreservesSame callSpec B_jAt (fun x => (conf.at l).publicSlots.contains x))
                | _, _ => false) =
            (if LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv (conf.at l) &&
                (sp.pe.bounds.all fun B_j =>
                  PolyCalls.specReadsNoHeap B_j ||
                  match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                  | none => false
                  | some B_jAt =>
                    B_jAt.entries.all fun (R, _) =>
                      PolyCalls.regionReadsNoHeap R ||
                      match R with
                      | .reach z _ => z < c.context.length && !(conf.at l).holders.contains z
                      | _ => false) then true
             else
               match LocalConfinement.modCallSpec G images codes sums c node stepK deriv,
                     PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) sp.pe.own with
               | some callSpec, some ownAtNode =>
                 let entryPub := PolyCalls.isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links
                 PolyCalls.checkOwnEmbed c.context.length (conf.at l) (sp.isBeforeCb l) callSpec ownAtNode entryPub &&
                 (PolyCalls.specOnlyPublicOrPriv (conf.at l) callSpec entryPub ||
                  ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
                   PolyCalls.invokeNoLeak G c.context (sp.links.at l).links sp inputs.length node.expression)) &&
                 (sp.pe.bounds.all fun B_j =>
                   PolyCalls.specReadsNoHeap B_j ||
                   match PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l) B_j with
                   | none => false
                   | some B_jAt => PolyCalls.specPreservesSame callSpec B_jAt (fun x => (conf.at l).publicSlots.contains x))
               | _, _ => false) := by
          cases hex : node.expression with
          | writeAt f a b =>
            cases a with
            | var x =>
              cases b with
              | var y => exact absurd ⟨f, x, y, hex⟩ h_is_wa
              | _ => rfl
            | _ => rfl
          | _ => rfl
        exact hfallback (hfb_eq ▸ hchk)

end SelfPolySteps

/-! ## Section 6: Unified polymorphic single-pass walk (`polyPreA`, `nodesChecked_poly`, `run_sound_pass_poly`) -/

section PolyWalk
variable {ι : Type} [DecidableEq ι] [Hashable ι]

/-- Node assertion for an effect-polymorphic single-pass run (`c.poly = some g`,
`c.confinement = some conf`): carries the walk's mark, budget bound `s.n ≤ k₀`
and `WExt`, entry heap lower bound, role preservation from `W₀`, `OldPublicAt`,
`ClosureAt`, and an existential `Priv` witnessing BOTH `ConfinedWith ... Priv`
AND (when `g.selfPoly = some sp`) `SelfPolyState ... Priv`. -/
private def polyPreA {k₀ : Nat} (G : NormalGraph ι) (w : Walk ι) (startNames : List Nat)
    (W₀ : WorldT k₀) (inputs : List (Ty ι)) (L : List Tm) (d : Tm) (ε : HeapKnowledge.EntryState)
    (ctx : Nat → List (Ty ι)) (stated : Nat → Option HeapKnowledge.Knowledge)
    (g : PolyCalls.Goal) (conf : LocalConfinement.Table) (widthFn : Nat → Nat)
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp) :
    Nat → Assertion :=
  fun l ρ m s =>
    marked (passPreA G w startNames ε ctx stated) l ρ m s ∧
    (∃ hle : s.n ≤ k₀, WExt (trunc s.n hle W₀) s.W) ∧
    ε.heap.length ≤ s.h.length ∧
    (∀ loc, loc < ε.heap.length → roleAt s.W loc = roleAt W₀ loc) ∧
    LocalConfinement.OldPublicAt conf l ρ W₀ ε.heap s.h ∧
    PolyCalls.ClosureAt g.closures l ρ ∧
    ∃ Priv : Nat → Prop,
      LocalConfinement.ConfinedWith conf widthFn l ρ ε.heap.length s.h Priv ∧
      ∀ {sp} (hsp : g.selfPoly = some sp), Nonempty (SelfPolyState (hsp ▸ sctx) l ρ s.h Priv)

omit [DecidableEq ι] [Hashable ι] in
private theorem polyPreA_adminClosed {k₀ : Nat} {G : NormalGraph ι} {w : Walk ι} {startNames : List Nat}
    {W₀ : WorldT k₀} {inputs : List (Ty ι)} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState}
    {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp}
    {m : Nat} :
    AdminClosed (polyPreA G w startNames W₀ inputs L d ε ctx stated g conf widthFn sctx) m := by
  intro l ρ s s' ha hh ⟨hmk, ⟨hle, hwext⟩, hlen, hroles, hold, hclos, Priv, hcf, hspSt⟩
  have hmk' : marked (passPreA G w startNames ε ctx stated) l ρ m s' :=
    ⟨passPreA_adminClosed l ρ s s' ha hh hmk.1, Nat.le_trans hmk.2 ha.length_le⟩
  exact ⟨hmk', ⟨Nat.le_trans ha.1 hle, wext_compose hle ha.1 hwext ha.2⟩,
    hh ▸ hlen, roles_transfer_poly ha hlen hroles, hh ▸ hold, hclos, Priv, hh ▸ hcf,
    fun {sp} hsp => hh ▸ hspSt hsp⟩

private theorem checkBeforeCbNode_normal {g : PolyCalls.Goal} {sp : PolyCalls.SelfPoly}
    {l : Nat} {node : Node} {t : Target} {pushed : Bool}
    (hchk : PolyCalls.checkBeforeCbNode g sp l node = true)
    (hmem : (t, pushed) ∈ LocalConfinement.normalExits node)
    (hnext : sp.isBeforeCb t.label = true) :
    sp.isBeforeCb l = true ∧
    sp.cbNodes.all (fun cb => cb.node != l) = true ∧
    g.callInsts.all (fun ci => ci.node != l || ci.insts.all fun
      | .forwardVar .. | .joinInline .. => false
      | .empty | .closed .. => true) = true := by
  simp only [PolyCalls.checkBeforeCbNode, Bool.and_eq_true, List.all_eq_true] at hchk
  have h1 := hchk.1 (t, pushed) hmem
  simp only [hnext, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, List.any_eq_false] at h1
  refine ⟨h1.1, List.all_eq_true.mpr (fun cb hcb => ?_), List.all_eq_true.mpr (fun ci hci => ?_)⟩
  · have := h1.2.1 cb hcb; simpa using this
  · have := h1.2.2 ci hci
    simp only [beq_iff_eq, not_and] at this
    by_cases heq : ci.node = l
    · simp only [heq, bne_self_eq_false, Bool.false_or, List.all_eq_true]
      have hna := this heq
      intro ik hik
      cases ik with
      | empty => rfl
      | closed _ _ _ => rfl
      | forwardVar _ _ _ => exact False.elim (hna (List.any_eq_true.mpr ⟨_, hik, rfl⟩))
      | joinInline _ _ _ _ _ => exact False.elim (hna (List.any_eq_true.mpr ⟨_, hik, rfl⟩))
    · simp [heq]

private theorem checkBeforeCbNode_handler {g : PolyCalls.Goal} {sp : PolyCalls.SelfPoly}
    {l : Nat} {node : Node} {t : Target}
    (hchk : PolyCalls.checkBeforeCbNode g sp l node = true)
    (hh : node.handler = some t) :
    sp.isBeforeCb t.label = false := by
  simp only [PolyCalls.checkBeforeCbNode, hh, Bool.and_eq_true] at hchk
  cases hchk.2

/-- Result postcondition `Qres` for `nodesChecked_poly`: `True` when `g.selfPoly = none`,
`Interleaved` when `g.selfPoly = some sp`. -/
private def polyQres {k₀ : Nat} {G : NormalGraph ι} {W₀ : WorldT k₀} {inputs : List (Ty ι)}
    {L : List Tm} {d : Tm} {h₀ : Heap} {g : PolyCalls.Goal}
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ h₀ inputs L d sp) :
    Heap → Prop :=
  fun h' => ∀ {sp} (hsp : g.selfPoly = some sp),
    CallEffects.Interleaved sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
      (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) h₀ h'
      (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j))

/-- **Every checked node of a polymorphic walk delivers `polyPreA` and `polyQres`**,
dispatching between ordinary steps (`stepChecked_parts`) and polymorphic call steps
(`stepChecked_poly_split` + `checkCallInst_sound`), and checking `checkCbNode_sound`
and `checkOwnStep_sound` when `g.selfPoly = some sp`. -/
private theorem nodesChecked_poly {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {given : Nat → Bool} {ctx : Nat → List (Ty ι)}
    {edgesIn : Nat → List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)}
    {fresh : Nat → Nat} {stated : Nat → Option HeapKnowledge.Knowledge}
    {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {Tres : Fam} {m : Nat}
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp)
    (hT : TraversedA G w startNames given ctx edgesIn fresh stated)
    (hheads : HeadsEntered G w startNames ε given m)
    (hnear : LinearNearFuelEq)
    (hcodes : CodesSound G codes)
    (hpolyCodes : PolyCodesSoundAt G polyCodes)
    (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hρ₀ : RootsOk W₀ (envOf L d))
    (hpubEntry : ∀ sp, g.selfPoly = some sp →
      ModuleOwnership.PublicEntryHolds conf.modHolders inputs.length (envOf L d) W₀ ε.heap)
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l true,
      ∃ ys,
        NodeYieldedR G w startNames ε ctx stated given edgesIn Tres m l r.node r.c r.entry r.st ys
          (framedK (ε := ε) (framedFOf (SinglePass.combinedFramed conf (some g)))
            (framedSOf (SinglePass.combinedFramed conf (some g))) l r.st.stepK) ∧
        claims[l]? = some r.c ∧
        LocalConfinement.checkNode G images codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv
          (g.extraCallSpecAt l) g.selfPoly.isNone = true ∧
        PolyCalls.checkGoalNode G images codes sums inputs polyCodes g conf l r.node r.c r.st.stepK r.st.stepDeriv = true) :
    NodesChecked P
      (polyPreA G w startNames W₀ inputs L d ε ctx stated g conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) sctx)
      (excOf G) Tres (polyQres sctx) (fun _ => True) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  let fr := SinglePass.combinedFramed conf (some g)
  intro l ρ s ⟨⟨hp, hm⟩, ⟨hle_n, hwext⟩, hm₀, hroles, hold, hclos, Priv, hcf, hspSt_ne⟩
  obtain ⟨na, ys, hY, hcl, hchk_conf, hchk_goal⟩ := hacc l hp.1.1.1
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρ m s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρ s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  have hρ_val_lt : ∀ i, i < na.c.context.length → isVal (ρ i) = true := fun i hi =>
    ObjectMerge.meaning_isVal (he.2 i _ (List.getElem?_eq_getElem hi))
  refine ⟨na.node, na.hP, fun hr hρ => ?_⟩
  simp only [PolyCalls.checkGoalNode, Bool.and_eq_true] at hchk_goal
  obtain ⟨⟨hclos_chk, hself_meta⟩, ⟨hinst_ok, hself_ok⟩⟩ := hchk_goal
  -- Helper: finish `NodeObligations` given `StepParts`, `hkS`, and the step-specific facts.
  have hfinish : ∀ {cn ce : Footprints.Closed}
      (hkS : HeapKnowledge.Holds na.st.stepK ε ρ s.h)
      (hparts : StepParts G na.c.type cn ce na.node.expression na.st.stepOut ε
        (StateHolds G ⟨na.st.result :: na.entry.names, na.st.store, na.entry.fresh⟩ (w.implies l) startNames ε)
        (StateHolds G ⟨na.entry.names, na.entry.store.dropHeap (fun _ => false), na.entry.fresh⟩ (w.implies l) startNames ε)
        ρ m s)
      (hsp_ex_of : ∀ (s' : IndexedHeap) v k, isVal v = true → Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v → k < s.n →
        ∀ sp_ex, g.extraCallSpecAt l = some sp_ex →
          ∃ modLoc, (∀ loc, loc < ε.heap.length → modLoc loc = isConfined W₀ loc) ∧ sp_ex.Holds modLoc ρ s.h s'.h)
      (hextra_spec : ∀ (s' : IndexedHeap) v k, isVal v = true → Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v → k < s.n →
        (LocalConfinement.isConfArrElemWrite na.c.context.length (conf.at l) na.node.expression = true →
          ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) →
        (LocalConfinement.confinedCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l) = true →
          ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) →
        (∀ ci, g.callInsts.find? (·.node == l) = some ci →
          ci.resultSpec.wf = true ∧ ci.width = na.c.context.length ∧ ci.pubSlots.all (conf.at l).publicSlots.contains = true ∧
          ∃ modLoc, (∀ loc, loc < ε.heap.length → modLoc loc = isConfined W₀ loc) ∧ ci.resultSpec.Holds modLoc ρ s.h s'.h) ∧
        (∀ sp cb, g.callInsts.find? (·.node == l) = none → g.selfPoly = some sp →
          sp.cbNodes.find? (·.node == l) = some cb →
          cb.boundAtNode.wf = true ∧ cb.pubSlots.all (conf.at l).publicSlots.contains = true ∧
          cb.boundAtNode.Holds (isConfined W₀) ρ s.h s'.h) ∧
        (∀ {sp} (hsp : g.selfPoly = some sp),
          ∃ owned',
            (∀ loc, owned' loc → ε.heap.length ≤ loc) ∧
            (∀ loc, owned' loc → loc < s'.h.length) ∧
            (∀ loc, Priv loc → owned' loc) ∧
            (∀ loc, s.h.length ≤ loc → loc < s'.h.length →
              ((Purity.inspectTerm na.node.expression && checkScope na.c.context.length na.node.expression) ||
               LocalConfinement.isConfArrElemWrite na.c.context.length (conf.at l) na.node.expression ||
               LocalConfinement.confinedCallNormal G images codes sums na.c na.node na.st.stepK na.st.stepDeriv (conf.at l)) = true →
              owned' loc) ∧
            (∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits na.node →
              sp.isBeforeCb t.label = true → sp.pe.own.dflt = .keep → sp.pe.own.hasModState = false →
              ∀ loc, ε.heap.length ≤ loc → loc < s'.h.length → owned' loc) ∧
            CallEffects.InterleavedAt sp.pe.own (hsp ▸ sctx).I_outer sp.pe.bounds.length
              (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap
              (fun P => ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) owned' s'.h ∧
            ∀ B ∈ sp.pe.bounds, B.Same (isConfined W₀) (Target.selfCallEnv sp.receiverless L d) ε.heap s'.h)),
      ∃ (Ξ T : Fam) (cn' ce' : Footprints.Closed) (Qn : Post) (Qe : Heap → Prop),
        SafePostExc Ξ T (fun h' v => cn'.Holds s.h h' ∧ Qn h' v) (fun h' => ce'.Holds s.h h' ∧ Qe h')
          s.n s.W s.h (instantiate 0 ρ na.node.expression) ∧
        NodeObligations (polyPreA G w startNames W₀ inputs L d ε ctx stated g conf widthFn sctx)
          (excOf G) Tres (polyQres sctx) (fun _ => True) Ξ T cn' ce' Qn Qe ρ m s na.node.continuation na.node.handler := by
    intro cn ce hkS hparts hsp_ex_of hextra_spec
    have hjY := hY.judged ρ s _ _ hS he hkS (hparts.1 hr hρ)
    obtain ⟨hj, ho⟩ := nodeObligationsR_of_partsY
      (pre := polyPreA G w startNames W₀ inputs L d ε ctx stated g conf widthFn sctx)
      (Ξres := excOf G) (Tres := Tres) (Qres := polyQres sctx) (Rres := fun _ => True) (x := na.node.handler)
      (Rn := fun _ => True) (Re := fun _ => True)
      hparts he hjY
      (fun _ _ _ hv => nodeShape_of na.hshape hv)
      (fun s' v hadm hv hF hy he' hout hrun _ => by
        obtain ⟨k, hkn, hsteps⟩ := hrun
        have hρ' : ∀ i, RefsOk s'.W (ρ i) := RootsOk.admissible hadm hρ
        have htb : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
          htbP na.node (List.mem_of_getElem? na.hP)
        have hsp_ex := hsp_ex_of s' v k hv hsteps hkn
        obtain ⟨hfr_cf, hout_cf, harrKeep, hconfCallKeep, Priv', hPriv'_sub, hexits_cf⟩ :=
          LocalConfinement.checkNode_sound_normal_with hchk_conf hcodes hsums hwl he he'
            hρ hρ' hkS hm₀ htb hcf hv hr hsteps hkn
            (fun _ sp_ex hsp => by obtain ⟨modLoc, _, hholds⟩ := hsp_ex sp_ex hsp; exact ⟨modLoc, hholds⟩)
        obtain ⟨hci_sp, hcb_sp, hself_next⟩ :=
          hextra_spec s' v k hv hsteps hkn harrKeep hconfCallKeep
        obtain ⟨hmod_cf, hexits_old⟩ := LocalConfinement.checkNode_sound_oldPublic_extra hchk_conf hcodes hsums he he'
          hρ hρ' hkS hm₀ hroles ⟨Priv, hcf⟩ hold hv hr hsteps hkn hsp_ex
        have hK : framedK (ε := ε) (framedFOf fr) (framedSOf fr) l na.st.stepK (push v ρ) s'.h := by
          intro hFl
          unfold framedFOf at hFl
          cases hfa : SinglePass.framedAt fr l with
          | none => rw [hfa] at hFl; cases hFl
          | some Ss =>
            have hsupp : ∀ S ∈ framedSOf fr l, S.SupportedIn na.st.stepK ρ s.h s'.h := by
              intro S hSmem
              simp only [framedSOf, hfa, Option.getD_some] at hSmem
              rcases framedAt_combined hfa S hSmem with
                  ⟨hmem_fr, rfl⟩ | ⟨w0, hmem_out, rfl⟩ | ⟨sp0, hmem_mod, hne, rfl⟩ |
                  ⟨ci0, hci_find, hci_s⟩ | ⟨sp0, cb0, hci_none, hsp0, hcb_find, rfl⟩
              · exact hfr_cf hmem_fr
              · exact hout_cf w0 hmem_out na.st.stepK
              · exact hmod_cf sp0 hmem_mod hne
              · obtain ⟨hwf_c, hci_w, hpub_c, modLoc, hmod_c, hsp_c⟩ := hci_sp ci0 hci_find
                rcases hci_s with rfl | ⟨hpo, rfl⟩
                · exact modSpec_supportedIn_of_holds hwf_c hsp_c hmod_c hpub_c hkS hρ hcf hold
                · rw [hci_w, ← hwl]
                  exact outside_supportedIn_of_privOwned hpo hsp_c hcf na.st.stepK
              · obtain ⟨hwf_b, hpub_b, hsp_b⟩ := hcb_sp sp0 cb0 hci_none hsp0 hcb_find
                exact modSpec_supportedIn_of_holds hwf_b hsp_b (fun _ _ => rfl) hpub_b hkS hρ hcf hold
            exact framedKept_holds hkS hsupp
        have hshape := nodeShape_of na.hshape (he'.2 0 _ rfl)
        have hm' : m ≤ s'.h.length := Nat.le_trans hm hadm.length_le
        have hm₀' : ε.heap.length ≤ s'.h.length := Nat.le_trans hm₀ hadm.length_le
        have hroles' := roles_transfer_poly hadm hm₀ hroles
        have hwext' : ∃ hle' : s'.n ≤ k₀, WExt (trunc s'.n hle' W₀) s'.W :=
          ⟨Nat.le_trans hadm.1 hle_n, wext_compose hle_n hadm.1 hwext hadm.2⟩
        by_cases hk : na.node.continuation = .ret
        · rw [hk]
          refine ⟨hY.ret hk ρ s' v hv hF hK he' hy, fun {sp} hsp => ?_⟩
          obtain ⟨owned', _, _, _, _, _, hint', _⟩ := hself_next hsp
          exact ⟨owned', hint'⟩
        · have hnt : NormalTarget (polyPreA G w startNames W₀ inputs L d ε ctx stated g conf widthFn sctx)
              Tres (fun _ => True) ρ m s' v na.node.continuation :=
            normalTarget_of_exits
              (Fn := fun ρ' m' s'' => ρ' = push v ρ ∧ s'' = s' ∧
                (StateHolds G ⟨na.st.result :: na.entry.names, na.st.store, na.entry.fresh⟩ (w.implies l)
                    startNames ε ρ' m' s'' ∧
                  PromiseCalls.YieldsOk G ys ρ s''.n s''.W (ρ' 0) ∧
                  HeapKnowledge.Holds na.st.stepOut ε ρ' s''.h ∧
                  ∃ k, k < s.n ∧ Steps k s.h (instantiate 0 ρ na.node.expression) s''.h (ρ' 0)) ∧
                framedK (ε := ε) (framedFOf fr) (framedSOf fr) l na.st.stepK ρ' s''.h)
              (fun t p o q hmem => by
                intro s'' v'' hv'' ⟨hρeq, hseq, hF'', hK''⟩ he'' hobs
                have hv_eq : v'' = v := by
                  have h0 := congrFun hρeq 0
                  simpa [push] using h0
                subst s''
                subst v''
                have hed := hY.exits t p o q hmem ρ s hS he hkS hm hr s' v hv ⟨hF'', hK''⟩ he'' hobs
                have hpa := passPreA_of_edgeAJ hT hheads hnear hed
                have hne_ex := mem_normalExits_of_exit_poly hmem
                have hcf' := hexits_cf t p hne_ex
                have hold' := hexits_old t p hne_ex
                have hclos' := PolyCalls.checkClosureNode_sound_normal hclos_chk hclos hv hsteps t p hne_ex
                have hsp_next : ∀ {sp} (hsp : g.selfPoly = some sp),
                    Nonempty (SelfPolyState (hsp ▸ sctx) t.label
                      (PointClaims.mapEnv t.mapping (if p = true then push v ρ else ρ)) s'.h Priv') := by
                  intro sp hsp
                  obtain ⟨owned', hge', hlt', hsub', halloc', hbef', hint', hsame'⟩ := hself_next hsp
                  have hst_prev : SelfPolyState (hsp ▸ sctx) l ρ s.h Priv := Classical.choice (hspSt_ne hsp)
                  rw [hsp] at hself_meta
                  simp only [Bool.and_eq_true] at hself_meta
                  have hln' := PolyCalls.checkEntryLinksNode_sound_normal hself_meta.1 hst_prev.links hρ_val_lt hsteps t p hne_ex
                  exact ⟨{
                    links := hln'
                    owned := owned'
                    ownedGe := hge'
                    ownedLt := hlt'
                    privSub := fun loc hp' => by
                      rcases hPriv'_sub loc hp' with hp0 | ⟨hflag, hge1, hlt2⟩
                      · exact hsub' loc hp0
                      · simp only [hsp, Option.isNone_some, Bool.false_and, Bool.or_false] at hflag
                        exact halloc' loc hge1 hlt2 hflag
                    beforeCb := hbef' t p hne_ex
                    interleaved := hint'
                    boundsSame := hsame'
                  }⟩
                exact ⟨⟨hpa, hm'⟩, hwext', hm₀', hroles', hold', hclos', Priv', hcf', hsp_next⟩)
              (fun h => absurd h hk)
              (fun _ => trivial) s' v hv ⟨rfl, rfl, ⟨hF, hy, hout, ⟨k, hkn, hsteps⟩⟩, hK⟩ he' hshape
          cases hck : na.node.continuation <;> simp_all [NormalTarget])
      (fun s' e hadm hFe he' hsc hx _ => by
        cases hh : na.node.handler with
        | none => exact ⟨hx, trivial⟩
        | some t =>
          have hed := hY.handler t hh ρ s' e hFe he' hsc hx
          have hpa := passPreA_of_edgeAJ hT hheads hnear hed
          have hcf' := LocalConfinement.checkNode_sound_handler_with hchk_conf hh (m₀ := ε.heap.length) (h := s'.h)
            (ρ := PointClaims.mapEnv t.mapping (push e ρ))
          have hold' := LocalConfinement.checkNode_sound_oldPublic_handler hchk_conf hh (W₀ := W₀) (h₀ := ε.heap) (h := s'.h)
            (ρ := PointClaims.mapEnv t.mapping (push e ρ))
          have hclos' := PolyCalls.checkClosureNode_sound_handler hclos_chk hh
            (ρ' := PointClaims.mapEnv t.mapping (push e ρ))
          exact ⟨⟨hpa, Nat.le_trans hm hadm.length_le⟩,
            ⟨Nat.le_trans hadm.1 hle_n, wext_compose hle_n hadm.1 hwext hadm.2⟩,
            Nat.le_trans hm₀ hadm.length_le,
            roles_transfer_poly hadm hm₀ hroles, hold', hclos', fun _ => False, hcf',
            fun {sp} hsp => by
              rw [hsp] at hself_meta
              simp only [Bool.and_eq_true, PolyCalls.checkBeforeCbNode, hh] at hself_meta
              cases hself_meta.2.2⟩)
    exact ⟨_, _, cn, ce, _, _, hj, ho.toPlain (fun _ => trivial) (fun _ => trivial)⟩
  -- Now split `na.hstep` into ordinary vs polymorphic call.
  rcases stepChecked_poly_split na.hstep hS na.wf na.below na.width he na.sums with
      hord | ⟨_, hkS, _, ⟨drv, eff_p, hdrv, hsel_p, hpe_p⟩, hbuild⟩
  · obtain ⟨-, hkS, -, cn, ce, hparts⟩ := stepChecked_parts hord hS na.wf na.below na.width he hcodes na.sums
    cases hci_f : g.callInsts.find? (·.node == l) with
    | some ci =>
      have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
      subst hci_eq
      rw [hci_f] at hinst_ok
      obtain ⟨hwf_c, hci_w, hpub_c, hnot_fl, hsafe_c⟩ := checkCallInst_sound sctx hinst_ok hcodes hpolyCodes hsums hwl
        hok₀ hρ₀ he hkS hρ hr hle_n hwext hm₀ hroles hcf hold hclos
        (fun hsp => Classical.choice (hspSt_ne hsp))
      refine hfinish hkS hparts (fun s' v k hv hsteps hkn sp_ex hex => by
        obtain ⟨_, _, hres_h, _⟩ := safePostExcV_run_post hsafe_c hsteps hkn hv
        simp only [PolyCalls.Goal.extraCallSpecAt, hci_f, Option.map_some, Option.some.injEq] at hex; subst hex
        exact ⟨isConfined s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩)
        (fun s' v k hv hsteps hkn _ _ => ?_)
      obtain ⟨_, _, hres_h, hsp_fin⟩ := safePostExcV_run_post hsafe_c hsteps hkn hv
      refine ⟨fun ci' hci' => ?_, fun _ _ hc _ _ => ?_, fun {sp} hsp => ?_⟩
      · rw [hci_f] at hci'; cases hci'
        exact ⟨hwf_c, hci_w, hpub_c, isConfined s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩
      · rw [hci_f] at hc; cases hc
      · obtain ⟨owned', hge', hlt', hsub', hbef', hint', hsame'⟩ := hsp_fin hsp
        refine ⟨owned', hge', hlt', hsub', fun _ _ _ hfl => ?_,
          fun t p hmem hnext hd_sp hm_sp => ?_, hint', hsame'⟩
        · rw [hnot_fl] at hfl; cases hfl
        · rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
          obtain ⟨hbef_l, _, hci_all⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
          have hci_ok := List.all_eq_true.mp hci_all ci (List.mem_of_find?_eq_some hci_f)
          simp only [bne_self_eq_false, Bool.false_or] at hci_ok
          have hci_ok' : (ci.insts.all fun | .forwardVar .. | .joinInline .. => false | _ => true) = true :=
            List.all_eq_true.mpr fun x hx => by have := List.all_eq_true.mp hci_ok x hx; cases x <;> simp at this ⊢
          exact hbef' ⟨hbef_l, hci_ok'⟩ hd_sp hm_sp
    | none =>
      refine hfinish hkS hparts
        (fun _ _ _ _ _ _ _ hex => by simp only [PolyCalls.Goal.extraCallSpecAt, hci_f] at hex; cases hex)
        (fun s' v k hv hsteps hkn harrKeep hconfCallKeep => ?_)
      refine ⟨fun _ hci' => ?_, fun sp cb _ hsp hcb_f => ?_, fun {sp} hsp => ?_⟩
      · rw [hci_f] at hci'; cases hci'
      · have hcb_eq : cb.node = l := by simpa using List.find?_some hcb_f
        subst hcb_eq
        rw [hsp, hci_f] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok
        obtain ⟨hwf_b, hpub_b, _, hbh, _, _⟩ := checkCbNode_sound hself_ok hcodes hsums he hkS hρ hr
          hle_n hwext hm₀ hroles hcf hold (Classical.choice (hspSt_ne hsp)) hv hsteps hkn
        exact ⟨hwf_b, hpub_b, hbh⟩
      · rw [hsp, hci_f] at hself_ok; dsimp only at hself_ok
        have hst_prev : SelfPolyState (hsp ▸ sctx) l ρ s.h Priv := Classical.choice (hspSt_ne hsp)
        cases hcb : sp.cbNodes.find? (·.node == l) with
        | some cb =>
          rw [hcb] at hself_ok
          have hcb_eq : cb.node = l := by simpa using List.find?_some hcb
          subst hcb_eq
          obtain ⟨_, _, hnot_fl, _, hint', hsame'⟩ := checkCbNode_sound hself_ok hcodes hsums he hkS hρ hr
            hle_n hwext hm₀ hroles hcf hold hst_prev hv hsteps hkn
          refine ⟨hst_prev.owned, hst_prev.ownedGe,
            fun loc ho => Nat.lt_of_lt_of_le (hst_prev.ownedLt loc ho) (steps_length_le_poly hsteps),
            hst_prev.privSub,
            fun _ _ _ hfl => ?_,
            fun t p hmem hnext _ _ => ?_, hint', hsame'⟩
          · rw [hnot_fl] at hfl; cases hfl
          · rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
            obtain ⟨_, hcb_all, _⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
            have hcontra := List.all_eq_true.mp hcb_all cb (List.mem_of_find?_eq_some hcb)
            simp at hcontra
        | none =>
          rw [hcb] at hself_ok
          obtain ⟨owned', hmono', hge', hlt', halloc', hdef', hint', hsame'⟩ :=
            checkOwnStep_sound hself_ok hcodes hsums hwl hok₀ hρ₀ he hkS hρ hr
              hle_n hwext hm₀ hroles hcf hold (hpubEntry sp hsp) hst_prev harrKeep hconfCallKeep hv hsteps hkn
          refine ⟨owned', hge', hlt', fun loc hp => hmono' loc (hst_prev.privSub loc hp),
            halloc', fun t p hmem hnext hd_sp hm_sp loc hge0 hlt2 => ?_, hint', hsame'⟩
          rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
          obtain ⟨hbef_l, _, _⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
          by_cases hlt1 : loc < s.h.length
          · exact hmono' loc (hst_prev.beforeCb hbef_l hd_sp hm_sp loc hge0 hlt1)
          · exact hdef' hd_sp hm_sp loc (Nat.le_of_not_lt hlt1) hlt2
  · cases hci_f : g.callInsts.find? (·.node == l) with
    | none =>
      rw [hci_f] at hinst_ok; dsimp only at hinst_ok
      rw [hdrv] at hinst_ok; dsimp only at hinst_ok
      rw [hsel_p] at hinst_ok; dsimp only at hinst_ok
      rw [hpe_p] at hinst_ok; cases hinst_ok
    | some ci =>
      have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
      subst hci_eq
      rw [hci_f] at hinst_ok
      obtain ⟨hwf_c, hci_w, hpub_c, hnot_fl, hsafe_c⟩ := checkCallInst_sound sctx hinst_ok hcodes hpolyCodes hsums hwl
        hok₀ hρ₀ he hkS hρ hr hle_n hwext hm₀ hroles hcf hold hclos
        (fun hsp => Classical.choice (hspSt_ne hsp))
      have hsafe_top : SafePostExc (excOf G) (meaning G na.c.type)
          (fun h' _ => Footprints.Closed.top.Holds s.h h') (fun h' => Footprints.Closed.top.Holds s.h h')
          s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
        SafePostExc.weaken (fun _ _ h => Footprints.Closed.holds_top.mpr h.2)
          (fun _ h => Footprints.Closed.holds_top.mpr h.2)
          (SafePostExc.grow (Nat.le_refl _) (SafePostExcV.iff_lift (Q := fun _ _ _ _ => True) (R := fun _ _ _ => True) |>.mp
            (SafePostExcV.weaken (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) hsafe_c)))
      have hparts := hbuild (fun _ _ => hsafe_top)
      refine hfinish hkS hparts (fun s' v k hv hsteps hkn sp_ex hex => by
        obtain ⟨_, _, hres_h, _⟩ := safePostExcV_run_post hsafe_c hsteps hkn hv
        simp only [PolyCalls.Goal.extraCallSpecAt, hci_f, Option.map_some, Option.some.injEq] at hex; subst hex
        exact ⟨isConfined s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩)
        (fun s' v k hv hsteps hkn _ _ => ?_)
      obtain ⟨_, _, hres_h, hsp_fin⟩ := safePostExcV_run_post hsafe_c hsteps hkn hv
      refine ⟨fun ci' hci' => ?_, fun _ _ hc _ _ => ?_, fun {sp} hsp => ?_⟩
      · rw [hci_f] at hci'; cases hci'
        exact ⟨hwf_c, hci_w, hpub_c, isConfined s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩
      · rw [hci_f] at hc; cases hc
      · obtain ⟨owned', hge', hlt', hsub', hbef', hint', hsame'⟩ := hsp_fin hsp
        refine ⟨owned', hge', hlt', hsub', fun _ _ _ hfl => ?_,
          fun t p hmem hnext hd_sp hm_sp => ?_, hint', hsame'⟩
        · rw [hnot_fl] at hfl; cases hfl
        · rw [hsp] at hself_meta; simp only [Bool.and_eq_true] at hself_meta
          obtain ⟨hbef_l, _, hci_all⟩ := checkBeforeCbNode_normal hself_meta.2 hmem hnext
          have hci_ok := List.all_eq_true.mp hci_all ci (List.mem_of_find?_eq_some hci_f)
          simp only [bne_self_eq_false, Bool.false_or] at hci_ok
          have hci_ok' : (ci.insts.all fun | .forwardVar .. | .joinInline .. => false | _ => true) = true :=
            List.all_eq_true.mpr fun x hx => by have := List.all_eq_true.mp hci_ok x hx; cases x <;> simp at this ⊢
          exact hbef' ⟨hbef_l, hci_ok'⟩ hd_sp hm_sp

/-- Extract `SafePostExc` carrying `Qres` on normal return directly from `NodesChecked`. -/
private theorem graph_postExc_of_nodesChecked {E : List Tm} {K : List (Continuation × Option Target)}
    {pre : Nat → Assertion} {Ξres Tres : Fam} {Qres Rres : Heap → Prop} {m : Nat}
    (hnodes : NodesChecked (GraphCode.program E K) pre Ξres Tres Qres Rres m)
    (hdown : AdminClosed pre m) :
    ∀ n (W : WorldT n) h ts st, GraphCode.Sim E K ts st → WorldAdm W → HeapOk n W h →
      (∀ e ∈ E, RefsOk W e) → StateRefs W st →
      GraphInv pre Ξres Tres Qres Rres m n W h st →
      SafePostExc Ξres Tres (fun h' _ => Qres h') (fun h' => Rres h') n W h ts := by
  intro n
  induction n with
  | zero => intro W h ts st sim _ _ hE hr _; exact GraphCode.sim_refs sim hE hr
  | succ n ih =>
    intro W h ts st sim ha ho hE hr hinv
    refine ⟨GraphCode.sim_refs sim hE hr, ?_⟩
    rcases graph_step hnodes hdown ha ho (GraphCode.program_refs hE) hr hinv with
        (⟨v, rfl, hv, hTv⟩ | ⟨v, rfl, hsc, hΞ⟩) | ⟨U, h', st', hx, hu, tr, hh, hrs, hi⟩
    · cases sim
      exact .inl (.inl ⟨hv, hTv, (hinv (Nat.zero_lt_succ n)).2.2⟩)
    · cases sim with
      | raised hv hj =>
        exact .inl (.inr ⟨⟨v, .throwV hv hj, hsc, hΞ⟩, (hinv (Nat.zero_lt_succ n)).2.2⟩)
    · obtain ⟨ts', step, sim'⟩ := GraphCode.sim_step sim tr
      exact .inr ⟨U, h', ts', hx, hu, step, hh, ih U h' ts' st' sim' hu hh
        (fun e he => RefsOk_mono hx (RefsOk_trunc (Nat.le_succ n) (hE e he))) hrs hi⟩

/-- Combine two world-independent `SafePostExc` postconditions on the same deterministic term. -/
private theorem safePostExc_and_both {Ξ T : Fam} {Q₁ Q₂ : Heap → Tm → Prop} {R₁ R₂ : Heap → Prop} :
    ∀ {n W₁ W₂ h t},
      SafePostExc Ξ T Q₁ R₁ n W₁ h t → SafePostExc Ξ T Q₂ R₂ n W₂ h t →
      SafePostExc Ξ T (fun h' u => Q₁ h' u ∧ Q₂ h' u) (fun h' => R₁ h' ∧ R₂ h') n W₁ h t
  | 0, _, _, _, _, h1, _ => h1
  | _ + 1, _, _, _, _, h1, h2 => by
    refine ⟨h1.1, ?_⟩
    rcases h1.2 with (⟨hv, ht, hq1⟩ | ⟨hth, hr1⟩) | ⟨U, h', t', hx, hu, st1, hh1, hn1⟩
    · rcases h2.2 with (⟨_, _, hq2⟩ | ⟨hth2, _⟩) | ⟨_, _, _, _, _, st2, _, _⟩
      · exact .inl (.inl ⟨hv, ht, hq1, hq2⟩)
      · exact absurd hth2 (val_not_thrown hv)
      · exact absurd st2 (value_no_step hv)
    · rcases h2.2 with (⟨hv2, _, _⟩ | ⟨_, hr2⟩) | ⟨_, _, _, _, _, st2, _, _⟩
      · exact absurd hth (val_not_thrown hv2)
      · exact .inl (.inr ⟨hth, hr1, hr2⟩)
      · exact absurd st2 hth.no_step
    · rcases h2.2 with (⟨hv2, _, _⟩ | ⟨hth2, _⟩) | ⟨U2, h2', t2', _, _, st2, _, hn2⟩
      · exact absurd st1 (value_no_step hv2)
      · exact absurd st1 hth2.no_step
      · obtain ⟨rfl, rfl⟩ := Step_det st1 st2
        exact .inr ⟨U, h', t', hx, hu, st1, hh1, safePostExc_and_both hn1 hn2⟩

/-- `NodesKeep` for `ensures` over `polyPreA` (handling both ordinary and polymorphic call nodes,
and keeping framed facts at return nodes). -/
private theorem returnsEnsured_poly [Instantiates ι] {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table}
    {W₀ : WorldT k₀} {L : List Tm} {d : Tm} {ε : HeapKnowledge.EntryState} {m : Nat}
    {goal : ControlFlow.Goal ι} {ens : List HeapKnowledge.IndexFact}
    (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs L d sp)
    (hcodes : CodesSound G codes)
    (hpolyCodes : PolyCodesSoundAt G polyCodes)
    (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hρ₀ : RootsOk W₀ (envOf L d))
    (htbP : ∀ node ∈ P, Confinement.TmRefsBelow ε.heap.length node.expression)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l true,
      claims[l]? = some r.c ∧
      LocalConfinement.checkNode G images codes sums claims conf l r.node r.c r.st.stepK r.st.stepDeriv
        (g.extraCallSpecAt l) g.selfPoly.isNone = true ∧
      PolyCalls.checkGoalNode G images codes sums inputs polyCodes g conf l r.node r.c r.st.stepK r.st.stepDeriv = true ∧
      ReturnChecked r goal ens (SinglePass.framedAt (SinglePass.combinedFramed conf (some g)) l)) :
    NodesKeep P
      (polyPreA G w startNames W₀ inputs L d ε ctx stated g conf
        (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) sctx)
      (fun _ _ _ => True)
      (fun h' v => GraphCode.EnsuresAt ens ε h' (push v ε.env))
      (fun _ => True) m := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  let fr := SinglePass.combinedFramed conf (some g)
  intro l ρ s ⟨⟨hp, _⟩, ⟨hle_n, hwext⟩, hm₀, hroles, hold, hclos, Priv, hcf, hspSt_ne⟩ _
  obtain ⟨na, hcl, hchk_conf, hchk_goal, hrc⟩ := hacc l hp.1.1.1
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρ m s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρ s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  simp only [PolyCalls.checkGoalNode, Bool.and_eq_true] at hchk_goal
  obtain ⟨⟨_, _⟩, hinst_ok, hself_ok⟩ := hchk_goal
  refine ⟨na.node, na.hP, fun hr hρ k h' t' hst hk => ?_⟩
  have hparts_of : ∃ (cn ce : Footprints.Closed),
      HeapKnowledge.Holds na.st.stepK ε ρ s.h ∧
      StepParts G na.c.type cn ce na.node.expression na.st.stepOut ε
        (StateHolds G ⟨na.st.result :: na.entry.names, na.st.store, na.entry.fresh⟩ (w.implies l) startNames ε)
        (StateHolds G ⟨na.entry.names, na.entry.store.dropHeap (fun _ => false), na.entry.fresh⟩ (w.implies l) startNames ε)
        ρ m s ∧
      (∀ (s' : IndexedHeap) (v : Val), isVal v = true →
        Steps k s.h (instantiate 0 ρ na.node.expression) s'.h v →
        (∀ sp_ex, g.extraCallSpecAt l = some sp_ex →
          ∃ modLoc, (∀ loc, loc < ε.heap.length → modLoc loc = isConfined W₀ loc) ∧ sp_ex.Holds modLoc ρ s.h s'.h) ∧
        (∀ ci, g.callInsts.find? (·.node == l) = some ci →
          ci.resultSpec.wf = true ∧ ci.width = na.c.context.length ∧ ci.pubSlots.all (conf.at l).publicSlots.contains = true ∧
          ∃ modLoc, (∀ loc, loc < ε.heap.length → modLoc loc = isConfined W₀ loc) ∧ ci.resultSpec.Holds modLoc ρ s.h s'.h) ∧
        (∀ sp cb, g.callInsts.find? (·.node == l) = none → g.selfPoly = some sp →
          sp.cbNodes.find? (·.node == l) = some cb →
          cb.boundAtNode.wf = true ∧ cb.pubSlots.all (conf.at l).publicSlots.contains = true ∧
          cb.boundAtNode.Holds (isConfined W₀) ρ s.h s'.h)) := by
    rcases stepChecked_poly_split na.hstep hS na.wf na.below na.width he na.sums with
        hord | ⟨_, hkS, _, ⟨drv, eff_p, hdrv, hsel_p, hpe_p⟩, hbuild⟩
    · obtain ⟨-, hkS, -, cn, ce, hparts⟩ := stepChecked_parts hord hS na.wf na.below na.width he hcodes na.sums
      refine ⟨cn, ce, hkS, hparts, fun s' v hv hsteps => ?_⟩
      cases hci_f : g.callInsts.find? (·.node == l) with
      | some ci =>
        have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
        subst hci_eq; rw [hci_f] at hinst_ok
        obtain ⟨hwf_c, hci_w, hpub_c, _, hsafe_c⟩ := checkCallInst_sound sctx hinst_ok hcodes hpolyCodes hsums hwl
          hok₀ hρ₀ he hkS hρ hr hle_n hwext hm₀ hroles hcf hold hclos
          (fun hsp => Classical.choice (hspSt_ne hsp))
        obtain ⟨_, _, hres_h, _⟩ := safePostExcV_run_post hsafe_c hsteps hk hv
        refine ⟨fun sp_ex hex => ?_, fun ci' hci' => ?_, fun _ _ hc _ _ => by cases hc⟩
        · simp only [PolyCalls.Goal.extraCallSpecAt, hci_f, Option.map_some, Option.some.injEq] at hex; subst hex
          exact ⟨isConfined s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩
        · cases hci'
          exact ⟨hwf_c, hci_w, hpub_c, isConfined s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩
      | none =>
        refine ⟨fun _ hex => by simp [PolyCalls.Goal.extraCallSpecAt, hci_f] at hex,
          fun _ hci' => (by cases hci'), fun sp cb _ hsp hcb_f => ?_⟩
        have hcb_eq : cb.node = l := by simpa using List.find?_some hcb_f
        subst hcb_eq
        rw [hsp, hci_f] at hself_ok; dsimp only at hself_ok; rw [hcb_f] at hself_ok
        obtain ⟨hwf_b, hpub_b, _, hbh, _, _⟩ := checkCbNode_sound hself_ok hcodes hsums he hkS hρ hr
          hle_n hwext hm₀ hroles hcf hold (Classical.choice (hspSt_ne hsp)) hv hsteps hk
        exact ⟨hwf_b, hpub_b, hbh⟩
    · cases hci_f : g.callInsts.find? (·.node == l) with
      | none =>
        rw [hci_f] at hinst_ok; dsimp only at hinst_ok
        rw [hdrv] at hinst_ok; dsimp only at hinst_ok
        rw [hsel_p] at hinst_ok; dsimp only at hinst_ok
        rw [hpe_p] at hinst_ok; cases hinst_ok
      | some ci =>
        have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
        subst hci_eq; rw [hci_f] at hinst_ok
        obtain ⟨hwf_c, hci_w, hpub_c, _, hsafe_c⟩ := checkCallInst_sound sctx hinst_ok hcodes hpolyCodes hsums hwl
          hok₀ hρ₀ he hkS hρ hr hle_n hwext hm₀ hroles hcf hold hclos
          (fun hsp => Classical.choice (hspSt_ne hsp))
        have hsafe_top : SafePostExc (excOf G) (meaning G na.c.type)
            (fun h' _ => Footprints.Closed.top.Holds s.h h') (fun h' => Footprints.Closed.top.Holds s.h h')
            s.n s.W s.h (instantiate 0 ρ na.node.expression) :=
          SafePostExc.weaken (fun _ _ h => Footprints.Closed.holds_top.mpr h.2)
            (fun _ h => Footprints.Closed.holds_top.mpr h.2)
            (SafePostExc.grow (Nat.le_refl _) (SafePostExcV.iff_lift (Q := fun _ _ _ _ => True) (R := fun _ _ _ => True) |>.mp
              (SafePostExcV.weaken (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) hsafe_c)))
        refine ⟨.top, .top, hkS, hbuild (fun _ _ => hsafe_top), fun s' v hv hsteps => ?_⟩
        obtain ⟨_, _, hres_h, _⟩ := safePostExcV_run_post hsafe_c hsteps hk hv
        refine ⟨fun sp_ex hex => ?_, fun ci' hci' => ?_, fun _ _ hc _ _ => by cases hc⟩
        · simp only [PolyCalls.Goal.extraCallSpecAt, hci_f, Option.map_some, Option.some.injEq] at hex; subst hex
          exact ⟨isConfined s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩
        · cases hci'
          exact ⟨hwf_c, hci_w, hpub_c, isConfined s.W, fun loc hlt => isConfined_of_roles_eq hroles hlt, hres_h⟩
  obtain ⟨cn, ce, hkS, ⟨hj, hn, hx⟩, hextra⟩ := hparts_of
  have hex := (stepExits_of (hj hr hρ) hn hx).2
  refine ⟨fun hv => ?_, fun e _ => ?_⟩
  · obtain ⟨s', ha, hh, -, hT, -, hF⟩ := (hex k h' t' hst hk).1 hv
    refine contKeeps_of (fun _ _ _ => trivial) fun hret => ?_
    obtain ⟨start, argName, yields, debugNode, answers, hr'⟩ := hrc hret
    have he' := envOk_admissible ha.1 he
    have he_push : EnvOk G (na.c.type :: na.c.context) (push t' ρ) s'.n s'.W := he'.push hT
    have hρ' : ∀ i, RefsOk s'.W (ρ i) := RootsOk.admissible ha.1 hρ
    have htb : Confinement.TmRefsBelow ε.heap.length na.node.expression :=
      htbP na.node (List.mem_of_getElem? na.hP)
    have hsteps : Steps k s.h (instantiate 0 ρ na.node.expression) s'.h t' := hh ▸ hst
    obtain ⟨hsp_ex, hci_sp, hcb_sp⟩ := hextra s' t' hv hsteps
    obtain ⟨hfr_cf, hout_cf, _, _, _, _, _⟩ :=
      LocalConfinement.checkNode_sound_normal_with hchk_conf hcodes hsums hwl he he_push
        hρ hρ' hkS hm₀ htb hcf hv hr hsteps hk
        (fun _ sp_ex hsp => by obtain ⟨modLoc, _, hholds⟩ := hsp_ex sp_ex hsp; exact ⟨modLoc, hholds⟩)
    obtain ⟨hmod_cf, _⟩ := LocalConfinement.checkNode_sound_oldPublic_extra hchk_conf hcodes hsums he he_push
      hρ hρ' hkS hm₀ hroles ⟨Priv, hcf⟩ hold hv hr hsteps hk hsp_ex
    have hK : framedK (ε := ε) (framedFOf fr) (framedSOf fr) l na.st.stepK (push t' ρ) s'.h := by
      intro hFl
      unfold framedFOf at hFl
      cases hfa : SinglePass.framedAt fr l with
      | none => rw [hfa] at hFl; cases hFl
      | some Ss =>
        have hsupp : ∀ S ∈ framedSOf fr l, S.SupportedIn na.st.stepK ρ s.h s'.h := by
          intro S hSmem
          simp only [framedSOf, hfa, Option.getD_some] at hSmem
          rcases framedAt_combined hfa S hSmem with
              ⟨hmem_fr, rfl⟩ | ⟨w0, hmem_out, rfl⟩ | ⟨sp0, hmem_mod, hne, rfl⟩ |
              ⟨ci0, hci_find, hci_s⟩ | ⟨sp0, cb0, hci_none, hsp0, hcb_find, rfl⟩
          · exact hfr_cf hmem_fr
          · exact hout_cf w0 hmem_out na.st.stepK
          · exact hmod_cf sp0 hmem_mod hne
          · obtain ⟨hwf_c, hci_w, hpub_c, modLoc, hmod_c, hsp_c⟩ := hci_sp ci0 hci_find
            rcases hci_s with rfl | ⟨hpo, rfl⟩
            · exact modSpec_supportedIn_of_holds hwf_c hsp_c hmod_c hpub_c hkS hρ hcf hold
            · rw [hci_w, ← hwl]
              exact outside_supportedIn_of_privOwned hpo hsp_c hcf na.st.stepK
          · obtain ⟨hwf_b, hpub_b, hsp_b⟩ := hcb_sp sp0 cb0 hci_none hsp0 hcb_find
            exact modSpec_supportedIn_of_holds hwf_b hsp_b (fun _ _ => rfl) hpub_b hkS hρ hcf hold
        exact framedKept_holds hkS hsupp
    have hF_kept : StateHolds G ⟨na.st.result :: na.entry.names,
        (SinglePass.keptStep (SinglePass.framedAt fr l) na.entry na.st).store, na.entry.fresh⟩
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
  · cases na.node.handler <;> trivial

omit [Hashable ι] in
/-- Unpack `checkWalkEffectSpec` with `extraSpec` at a visited node. -/
private theorem checkNode_of_walkEffectSpec_extra {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {P : Program} {claims : List (PointClaim ι)}
    {start : Nat} {es : EffectSpecCheck.Goal} {w : SinglePass.Walk ι}
    {extraSpec : Nat → Option CallEffects.EffectSpec}
    (h : SinglePass.checkWalkEffectSpec G I codes sums P claims start es w extraSpec = true)
    {l : Nat} {lw : SinglePass.LabelWalk ι} {node : Node} {st : SinglePass.Stepped ι}
    (hlw : w.labels[l]? = some lw) (hvis : lw.visited = true)
    (hP : P[l]? = some node) (hst : lw.stepped = some st) :
    es.spec.wf = true ∧
    EffectSpecCheck.checkStartEntry es.table start es.confined = true ∧
    ∃ cl, claims[l]? = some cl ∧
      EffectSpecCheck.checkNode G I codes sums es.spec es.onThrow es.freshRegion es.table l
        node cl st.stepK st.stepDeriv (fun _ => false) (extraSpec l) = true := by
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

/-- `NodesKeep` for checked closed `EffectSpec` on a polymorphic caller (`g.selfPoly = none`). -/
private theorem effectSpecKept_poly {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {pc : PassChecker G images} {P : Program}
    {claims : List (PointClaim ι)} {w : Walk ι} {startNames : List Nat}
    {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {inputs : List (Ty ι)} {polyCodes : List (PolyCodeEntry ι)}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table} {es : EffectSpecCheck.Goal}
    {W₀ : WorldT k₀} {ε : HeapKnowledge.EntryState}
    (hnone : g.selfPoly = none)
    (hwf : es.spec.wf = true)
    (hcodes : CodesSound G codes)
    (hpolyCodes : PolyCodesSoundAt G polyCodes)
    (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk k₀ W₀ ε.heap)
    (hρ₀ : RootsOk W₀ ε.env)
    (hacc : ∀ l, w.visited l → ∃ r : NodeChecked G images codes pc P w startNames ctx l true,
      claims[l]? = some r.c ∧
      PolyCalls.checkGoalNode G images codes sums inputs polyCodes g conf l r.node r.c r.st.stepK r.st.stepDeriv = true ∧
      EffectSpecCheck.checkNode G images codes sums es.spec es.onThrow es.freshRegion es.table l
        r.node r.c r.st.stepK r.st.stepDeriv (fun _ => false) (g.extraCallSpecAt l) = true) :
    NodesKeep P
      (fun l ρ m s =>
        polyPreA G w startNames W₀ inputs [] .nul ε ctx stated g conf
          (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) (by rw [hnone]; exact PUnit.unit) l ρ m s ∧
        EffectSpecCheck.RolesPreserved W₀ s.W)
      (fun l ρ h => EffectSpecCheck.SpecAt es.spec W₀ es.table ε.env ε.heap l ρ h)
      (fun h' v => es.spec.Holds (isConfined W₀) ε.env ε.heap h' ∧
        (es.freshRegion = true → Footprints.FreshRegionAt ε.heap.length h' v))
      (fun h' => es.onThrow = true → es.spec.Holds (isConfined W₀) ε.env ε.heap h')
      ε.heap.length := by
  let widthFn : Nat → Nat := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  let sctx0 : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx G W₀ ε.heap inputs [] .nul sp :=
    by rw [hnone]; exact PUnit.unit
  have hρ_nil : RootsOk W₀ (envOf [] .nul) := fun _ r hr => by simp [envOf, refs] at hr
  intro l ρ s ⟨⟨⟨hp, _⟩, ⟨hle_n, hwext⟩, hm₀, hroles_w, hold, hclos, Priv, hcf, _⟩, hroles⟩ hsat
  obtain ⟨na, hcl, hchk_goal, hchk_es⟩ := hacc l hp.1.1.1
  have hS : StateHolds G na.entry (w.implies l) startNames ε ρ ε.heap.length s := na.hentry ▸ hp.1.1.2
  have he : EnvOk G na.c.context ρ s.n s.W := na.hctx ▸ hp.1.2
  have hwl : widthFn l = na.c.context.length := by simp [widthFn, hcl]
  refine ⟨na.node, na.hP, fun href hρ => ?_⟩
  simp only [PolyCalls.checkGoalNode, Bool.and_eq_true] at hchk_goal
  have hinst_ok := hchk_goal.2.1
  have hstep_info :
      ∃ (hkS : HeapKnowledge.Holds na.st.stepK ε ρ s.h)
        (hsafe : Safe (excOf G) (meaning G na.c.type) s.n s.W s.h (instantiate 0 ρ na.node.expression)),
      ∀ (j : Nat) (h' : Heap) (v : Val), isVal v = true →
        Steps j s.h (instantiate 0 ρ na.node.expression) h' v → j < s.n →
        ∀ csp, g.extraCallSpecAt l = some csp → csp.Holds (isConfined s.W) ρ s.h h' := by
    rcases stepChecked_poly_split na.hstep hS na.wf na.below na.width he na.sums with
        hord | ⟨_, hkS, _, ⟨drv, eff_p, hdrv, hsel_p, hpe_p⟩, _⟩
    · obtain ⟨-, hkS, -, _, _, hparts⟩ := stepChecked_parts hord hS na.wf na.below na.width he hcodes na.sums
      refine ⟨hkS, SafePostW.erase (SafePostExc.post (hparts.1 href hρ)), fun j h' v hv hsteps hjn csp hcsp => ?_⟩
      simp only [PolyCalls.Goal.extraCallSpecAt] at hcsp
      cases hci_f : g.callInsts.find? (·.node == l) with
      | none => rw [hci_f] at hcsp; cases hcsp
      | some ci =>
        rw [hci_f] at hcsp hinst_ok; simp only [Option.map_some, Option.some.injEq] at hcsp; subst hcsp
        have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
        subst hci_eq
        obtain ⟨_, _, _, _, hsafe_c⟩ := checkCallInst_sound sctx0 hinst_ok hcodes hpolyCodes hsums hwl
          hok₀ hρ_nil he hkS hρ href hle_n hwext hm₀ hroles_w hcf hold hclos
          (fun hsp => by rw [hnone] at hsp; cases hsp)
        obtain ⟨_, _, hres_h, _⟩ := safePostExcV_run_post hsafe_c hsteps hjn hv
        exact hres_h
    · cases hci_f : g.callInsts.find? (·.node == l) with
      | none =>
        rw [hci_f] at hinst_ok; dsimp only at hinst_ok
        rw [hdrv] at hinst_ok; dsimp only at hinst_ok
        rw [hsel_p] at hinst_ok; dsimp only at hinst_ok
        rw [hpe_p] at hinst_ok; cases hinst_ok
      | some ci =>
        have hci_eq : ci.node = l := by simpa using List.find?_some hci_f
        subst hci_eq; rw [hci_f] at hinst_ok
        obtain ⟨_, _, _, _, hsafe_c⟩ := checkCallInst_sound sctx0 hinst_ok hcodes hpolyCodes hsums hwl
          hok₀ hρ_nil he hkS hρ href hle_n hwext hm₀ hroles_w hcf hold hclos
          (fun hsp => by rw [hnone] at hsp; cases hsp)
        refine ⟨hkS, SafePostW.erase (SafePostExcV.post hsafe_c), fun j h' v hv hsteps hjn csp hcsp => ?_⟩
        simp only [PolyCalls.Goal.extraCallSpecAt, hci_f, Option.map_some, Option.some.injEq] at hcsp; subst hcsp
        obtain ⟨_, _, hres_h, _⟩ := safePostExcV_run_post hsafe_c hsteps hjn hv
        exact hres_h
  obtain ⟨hkS, hsafe, hextra_h⟩ := hstep_info
  intro j h' t' hsteps hjn
  refine ⟨fun hval => ?_, fun e hraise => ?_⟩
  · obtain ⟨hholds', hret', hexits'⟩ := EffectSpecCheck.checkNode_sound_normal_extra
      hchk_es hwf hcodes hsums hok₀ hρ₀ hroles he hρ hkS hsat hsafe href hval hsteps hjn
      (hextra_h j h' t' hval hsteps hjn)
    cases hk : na.node.continuation with
    | ret => exact ⟨hholds', hret' hk⟩
    | bind tgt => exact hexits' tgt true (by simp [LocalConfinement.normalExits, hk])
    | effect tgt => exact hexits' tgt false (by simp [LocalConfinement.normalExits, hk])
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
  · obtain ⟨hexc', hhand'⟩ := EffectSpecCheck.checkNode_sound_handler_extra
      hchk_es hwf hcodes hsums hok₀ hρ₀ hroles he hkS hsat hsafe href hraise hsteps hjn
    cases hh : na.node.handler with
    | none => exact fun hot => hexc' (.inl hot)
    | some tgt => exact hhand' tgt hh

end PolyWalk

section PolySound
variable {ι : Type} [Labels ι]

/-- **THE GRAPH THEOREM for an effect-polymorphic run**: when `c.poly = some g`,
`c.confinement = some conf`, `c.regional = none`, `c.bound = none`, and
`c.AcceptsWalk after`, `SinglePass.run` checked `c.framed = combinedFramed conf (some g)`,
`checkWalkConfinement`, `checkWalkPoly`, and (when present) `checkWalkEffectSpec`.
Delivers `Target.GraphGuarantee` when `g.selfPoly = none` and
`Target.PolyGraphGuarantee` when `g.selfPoly = some sp`. -/
theorem run_sound_checked_poly (hrun : RunTraversedC ι) (hyield : NodesYield ι) (hnear : LinearNearFuelEq)
    {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {admits : MixedAssignment ι → Prop}
    {g : PolyCalls.Goal} {conf : LocalConfinement.Table}
    (hacc : c.AcceptsWalk after) (hpoly : c.poly = some g) (hconf : c.confinement = some conf)
    (hreg : c.regional = none) (_hbound : c.bound = none)
    (hscope : Target.CheckerScope G I c.passChecker admits)
    (hcodes : CodesSound G c.codes)
    (hpolyCodes : PolyCalls.PolyCodesSound G c.polyCodes)
    (hsums : SummariesSound G I after.summaries.toList) :
    match g.selfPoly with
    | none =>
        Target.GraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices
          c.assertions none c.ensures none (Target.specOf c.effectSpec) conf.modHolders
    | some sp =>
        Target.PolyGraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices
          c.ensures sp conf.modHolders := by
  have hfields : ∀ Φ regions exc, Target.regionOf c.regional = some (Φ, regions, exc) →
      GraphCode.ArgumentPathTracking.checkEntryFields G c.inputs regions = true := by
    intro _ _ _ hr; rw [hreg] at hr; cases hr
  have hp : RunPremises G I c after admits := ⟨hacc, hscope, hcodes, hsums, hfields⟩
  obtain ⟨r, hchk⟩ := hrun G I c after hacc hsums
  obtain ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ := hchk
  obtain ⟨hfr_eq, hwc⟩ := confinement_of_accepts hacc hconf hw
  have hwp := poly_of_accepts hacc hpoly hconf hw
  simp only [hpoly] at hfr_eq hwc
  have hpt : c.poly.isSome = true := by simp [hpoly]
  have hstart_conf := start_ok_of_walkConfinement_extra hwc
  have hstart_poly := start_ok_of_walkPoly hwp
  let widthFn : Nat → Nat := fun lbl => ((c.claims[lbl]?).map (·.context.length)).getD 0
  have hnode_checks : ∀ l (hl : r.w.visited l),
      c.claims[l]? = some (r.node l hl).c ∧
      LocalConfinement.checkNode G I c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv
        (g.extraCallSpecAt l) g.selfPoly.isNone = true ∧
      PolyCalls.checkGoalNode G I c.codes after.summaries.toList c.inputs c.polyCodes g conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv = true := by
    intro l hl
    have hl' : (ofPass σ.walk (passHeads c)).visited l := hweq ▸ hl
    obtain ⟨lw, hlw, hvis⟩ := hl'
    have hstep_rec := hst_eq l hl
    simp only [hlw, Option.bind_some] at hstep_rec
    obtain ⟨_, cl, hcl, hchk_c⟩ := checkNode_of_walkConfinement_extra hwc hlw hvis (r.node l hl).hP hstep_rec
    obtain ⟨_, cl2, hcl2, hchk_g⟩ := checkNode_of_walkPoly hwp hlw hvis (r.node l hl).hP hstep_rec
    rw [hcl] at hcl2; cases hcl2
    obtain ⟨_, _, _, _, _, _, _, _, _, hclaimed, _, _, _, _, _, _, _, _, hrc, _⟩ := (hd l hl).2
    have hlt : l < c.claims.length := (List.getElem?_eq_some_iff.mp hcl).1
    have hcl_eq : cl = (r.node l hl).c := by
      have h1 : c.claims[l] = cl := (List.getElem?_eq_some_iff.mp hcl).2
      rw [hrc, hclaimed]; simpa [hlt] using h1.symm
    subst hcl_eq
    exact ⟨hcl, hchk_c, hchk_g⟩
  have hwalk_of : ∀ (η : MixedAssignment ι), admits η → ∀ {k₀ : Nat} (W₀ : WorldT k₀)
      (L : List Tm) (d : Tm) (ε : HeapKnowledge.EntryState) (m : Nat)
      (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx (reassign G η) W₀ ε.heap c.inputs L d sp),
      HeapOk k₀ W₀ ε.heap → RootsOk W₀ (envOf L d) →
      (∀ sp, g.selfPoly = some sp → ModuleOwnership.PublicEntryHolds conf.modHolders c.inputs.length (envOf L d) W₀ ε.heap) →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesChecked c.P
        (polyPreA (reassign G η) r.w (List.range c.inputs.length) W₀ c.inputs L d ε r.ctx r.stated g conf widthFn sctx)
        (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument ε.env))
        (polyQres sctx) (fun _ => True) m := by
    intro η hη k₀ W₀ L d ε m sctx hok₀ hρ₀ hpubE htbP
    obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
    refine nodesChecked_poly (pc := pc') sctx (r.traversed.reassign η) (headsEntered_of_recorded r.heads) hnear
      (codesSound_reassign hcodes η) (polyCodesSound_at hpolyCodes η)
      (Parametricity.summariesSound_reassign G η I hsums) hok₀ hρ₀ hpubE htbP fun l hl => ?_
    obtain ⟨ys, hY⟩ := hyield G I c after admits hp r
      ⟨dead, hd, hgiven, hmerging, σ, reach, hw, hweq, hst_eq⟩ η hη ε m l hl
    obtain ⟨hcl, hchk_c, hchk_g⟩ := hnode_checks l hl
    refine ⟨(nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpt, ys, ?_, hcl, ?_, ?_⟩
    · rw [hfr_eq] at hY; exact hY
    · exact (LocalConfinement.checkNode_reassign G η I c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv
        (g.extraCallSpecAt l) g.selfPoly.isNone).trans hchk_c
    · exact (PolyCalls.checkGoalNode_reassign G η I c.codes after.summaries.toList c.inputs c.polyCodes g conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv).trans hchk_g
  have hens_of : ∀ (η : MixedAssignment ι), admits η → c.ensures ≠ [] → ∀ {k₀ : Nat} (W₀ : WorldT k₀)
      (L : List Tm) (d : Tm) (ε : HeapKnowledge.EntryState) (m : Nat)
      (sctx : match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx (reassign G η) W₀ ε.heap c.inputs L d sp),
      HeapOk k₀ W₀ ε.heap → RootsOk W₀ (envOf L d) →
      (∀ node ∈ c.P, Confinement.TmRefsBelow ε.heap.length node.expression) →
      NodesKeep c.P
        (polyPreA (reassign G η) r.w (List.range c.inputs.length) W₀ c.inputs L d ε r.ctx r.stated g conf widthFn sctx)
        (fun _ _ _ => True)
        (fun h' v => GraphCode.EnsuresAt c.ensures ε h' (push v ε.env))
        (fun _ => True) m := by
    intro η hη hne k₀ W₀ L d ε m sctx hok₀ hρ₀ htbP
    obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
    refine returnsEnsured_poly (pc := pc') (goal := c.goal) sctx (codesSound_reassign hcodes η)
      (polyCodesSound_at hpolyCodes η) (Parametricity.summariesSound_reassign G η I hsums) hok₀ hρ₀ htbP fun l hl => ?_
    obtain ⟨hcl, hchk_c, hchk_g⟩ := hnode_checks l hl
    have hrc0 := ((hd l hl).1.ret hne).reassign hpc
    rw [hfr_eq] at hrc0
    refine ⟨(nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpt, hcl, ?_, ?_, ?_⟩
    · exact (LocalConfinement.checkNode_reassign G η I c.codes after.summaries.toList c.claims conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv
        (g.extraCallSpecAt l) g.selfPoly.isNone).trans hchk_c
    · exact (PolyCalls.checkGoalNode_reassign G η I c.codes after.summaries.toList c.inputs c.polyCodes g conf l
        (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv).trans hchk_g
    · exact fun hret => hrc0 hret
  have hclos_start : PolyCalls.checkClosureStart g.closures c.start = true := by
    simp only [PolyCalls.checkGoalStart, Bool.and_eq_true] at hstart_poly
    exact hstart_poly.1
  have hlabelled := assertionsLabelled_of_checked labelsChecked G I c after admits hp r
  cases hsp_case : g.selfPoly with
  | none =>
    let sctx0 : ∀ {η k₀} (W₀ : WorldT k₀) (h₀ : Heap),
        match g.selfPoly with | none => PUnit | some sp => SelfPolyCtx (reassign G η) W₀ h₀ c.inputs [] .nul sp :=
      fun _ _ => by rw [hsp_case]; exact PUnit.unit
    have hρ_nil : ∀ {k₀} (W₀ : WorldT k₀), RootsOk W₀ (envOf [] .nul) := fun _ _ r hr => by simp [envOf, refs] at hr
    have hstartA : ∀ (η : MixedAssignment ι) (_ : admits η) {ρ : Env} {m : Nat} {s : IndexedHeap},
        EnvOk (reassign G η) c.inputs ρ s.n s.W → HeapSeparation.Holds c.entrySeparation ρ →
        HeapKnowledge.IndexHolds ⟨ρ, s.h⟩ c.entryIndices ρ s.h →
        ModuleOwnership.PublicEntryHolds conf.modHolders c.inputs.length ρ s.W s.h →
        m ≤ s.h.length →
        polyPreA (reassign G η) r.w (List.range c.inputs.length) s.W c.inputs [] .nul ⟨ρ, s.h⟩
          r.ctx r.stated g conf widthFn (sctx0 s.W s.h) c.start ρ m s := by
      intro η _ ρ m s hv hs hi hpub hm
      refine ⟨⟨r.start.entered η ρ m s hv hs hi, hm⟩,
        ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩,
        Nat.le_refl _, fun _ _ => rfl,
        oldPublicAt_of_start_poly hstart_conf s.ok hpub,
        PolyCalls.closureAt_of_start hclos_start,
        fun _ => False, confinedWith_of_start hstart_conf,
        fun hsp => by rw [hsp_case] at hsp; cases hsp⟩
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
            exact graph_safe_at (hwalk_of η hη W [] .nul ⟨ρ, h⟩ 0 (sctx0 W h) ho (hρ_nil W) (fun _ hs => by rw [hsp_case] at hs; cases hs) htbP)
              polyPreA_adminClosed (hstartA η hη (s := s) hv hs hi hpub (by simp)) hPn hρ
        bounded := fun _ _ _ hb => by cases hb
        ensured := fun hne E K hP η hη n W h L d _ he hpub hgo => by
          obtain ⟨hv, hs, hi, ha, ho⟩ := he
          have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
            fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr_poly (hP.symm ▸ hm)))
          exact (keeps_postExc (hP ▸ hwalk_of η hη W [] .nul ⟨envOf L d, h⟩ 0 (sctx0 W h) ho (hρ_nil W) (fun _ hs => by rw [hsp_case] at hs; cases hs) htbP)
            polyPreA_adminClosed
            (hP ▸ hens_of η hη hne W [] .nul ⟨envOf L d, h⟩ 0 (sctx0 W h) ho (hρ_nil W) htbP)
            (fun _ _ _ h => h) n W h _ _ .goto ha ho (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
            (fun hq ha' ho' => hstartA η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub (by simp))
            (by simp [StateKeeps])).post
        regionally := fun _ _ _ hr => by cases hr
        specd := fun sp onThrow freshRegion ce hsp E K hP η hη n W h L d _ he hpub hce hgo => by
          cases hes : c.effectSpec with
          | none => simp [Target.specOf, hes] at hsp
          | some es =>
            simp only [Target.specOf, hes] at hsp
            cases hsp
            obtain ⟨hv, hs, hi, ha, ho⟩ := he
            have hwes := effectSpec_of_accepts hacc hes hw
            simp only [hpoly] at hwes
            have hwf : es.spec.wf = true := by
              simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at hwes; exact hwes.1.1
            have hst_es : EffectSpecCheck.checkStartEntry es.table c.start es.confined = true := by
              simp only [SinglePass.checkWalkEffectSpec, Bool.and_eq_true] at hwes; exact hwes.1.2
            have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
              fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr_poly (hP.symm ▸ hm)))
            obtain ⟨pc', hpc⟩ := scope_reassign hscope hη
            have hkeep_es := effectSpecKept_poly (pc := pc') (stated := r.stated) (W₀ := W) (ε := ⟨envOf L d, h⟩)
              hsp_case hwf (codesSound_reassign hcodes η) (polyCodesSound_at hpolyCodes η)
              (Parametricity.summariesSound_reassign G η I hsums) ho (GraphCode.goto_refs hgo).2
              (fun l hl => by
                obtain ⟨hcl, _, hchk_g⟩ := hnode_checks l hl
                have hl' : (ofPass σ.walk (passHeads c)).visited l := hweq ▸ hl
                obtain ⟨lw, hlw, hvis⟩ := hl'
                have hstep_rec := hst_eq l hl
                simp only [hlw, Option.bind_some] at hstep_rec
                obtain ⟨_, _, cl, hcl2, hchk_es⟩ := checkNode_of_walkEffectSpec_extra hwes hlw hvis (r.node l hl).hP hstep_rec
                rw [hcl] at hcl2; cases hcl2
                refine ⟨(nodeChecked_reassign hpc (r.node l hl)).castAllowPoly hpt, hcl, ?_, ?_⟩
                · exact (PolyCalls.checkGoalNode_reassign G η I c.codes after.summaries.toList c.inputs c.polyCodes g conf l
                    (r.node l hl).node (r.node l hl).c (r.node l hl).st.stepK (r.node l hl).st.stepDeriv).trans hchk_g
                · exact (EffectSpecCheck.checkNode_reassign G η I c.codes after.summaries.toList
                    es.spec es.onThrow es.freshRegion es.table l (r.node l hl).node (r.node l hl).c
                    (r.node l hl).st.stepK (r.node l hl).st.stepDeriv (fun _ => false) (g.extraCallSpecAt l)).trans hchk_es)
            have hq_true : polyQres (G := reassign G η) (sctx0 (η := η) W h) = fun _ => True := by
              funext _; simp [polyQres, hsp_case]
            have hwalk_tr : NodesChecked c.P
                (polyPreA (reassign G η) r.w (List.range c.inputs.length) W c.inputs [] .nul ⟨envOf L d, h⟩
                  r.ctx r.stated g conf widthFn (sctx0 W h))
                (excOf (reassign G η)) (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
                (fun _ => True) (fun _ => True) h.length :=
              hq_true ▸ hwalk_of η hη W [] .nul ⟨envOf L d, h⟩ h.length (sctx0 W h) ho (hρ_nil W) (fun _ hs => by rw [hsp_case] at hs; cases hs) htbP
            exact keeps_postExc
              (hP ▸ nodesChecked_rolesPreserved (W₀ := W) hwalk_tr)
              (adminClosed_rolesPreserved (W₀ := W) polyPreA_adminClosed)
              (hP ▸ hkeep_es) (fun _ _ _ h => h) n W h _ _ .goto ha ho
              (GraphCode.goto_refs hgo).1 (GraphCode.goto_refs hgo).2
              (fun hq ha' ho' => ⟨hstartA η hη (s := ⟨n, W, h, hq, ha', ho'⟩) hv hs hi hpub (Nat.le_refl _),
                fun _ _ hr => hr⟩)
              (EffectSpecCheck.specAt_start hst_es hce)
        asserted := fun η hη n W h ρ he hpub hPn hρ l k hl j h' ρ' hj hrun => by
          obtain ⟨hv, hs, hi, ha, ho⟩ := he
          cases n with
          | zero => omega
          | succ n =>
            let s : IndexedHeap := ⟨n + 1, W, h, Nat.zero_lt_succ _, ha, ho⟩
            have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
              fun node hm => Confinement.refsOk_tmRefsBelow ho (hPn node hm)
            obtain ⟨s', he', hp'⟩ := reached_pre
              (hwalk_of η hη W [] .nul ⟨ρ, h⟩ 0 (sctx0 W h) ho (hρ_nil W) (fun _ hs => by rw [hsp_case] at hs; cases hs) htbP)
              polyPreA_adminClosed (hstartA η hη (s := s) hv hs hi hpub (by simp)) hPn hρ
              (transitions_of_reachesIn hrun) hj
            exact he' ▸ hp'.1.1.2 k (hlabelled l k hl hp'.1.1.1.1.1) }
  | some sp =>
    have hsp_start : sp.pe.own.wf = true ∧ PolyCalls.specReadsNoHeap sp.pe.own = true ∧
        sp.pe.bounds.all (·.wf) = true ∧
        PolyCalls.checkEntryLinksStart sp.links c.start sp.confined = true := by
      simp only [PolyCalls.checkGoalStart, hsp_case, Bool.and_eq_true] at hstart_poly
      exact ⟨hstart_poly.2.1.1.1, hstart_poly.2.1.1.2, hstart_poly.2.1.2, hstart_poly.2.2⟩
    refine { source := accepts_source hacc, polySafe := ?_ }
    intro E K hP η hη n W h L d comp he hpub hce hgo cbSigs hcbSigs I hanch hbound_I hcbOk
    obtain ⟨hv, hs, hi, ha, ho⟩ := he
    have hρ₀ : RootsOk W (envOf L d) := (GraphCode.goto_refs hgo).2
    have htbP : ∀ node ∈ c.P, Confinement.TmRefsBelow h.length node.expression :=
      fun node hm => Confinement.refsOk_tmRefsBelow ho ((GraphCode.goto_refs hgo).1 node.expression (mem_program_expr_poly (hP.symm ▸ hm)))
    let sctx_sp : SelfPolyCtx (reassign G η) W h c.inputs L d sp :=
      { cbSigs := cbSigs
        hcbSigs := hcbSigs
        I_outer := I
        hanch := hanch
        hbound := hbound_I
        hcbOk := hcbOk
        hownNh := hsp_start.2.1 }
    let Pctx : Option PolyCalls.SelfPoly → Type := fun o =>
      match o with | none => PUnit | some sp' => SelfPolyCtx (reassign G η) W h c.inputs L d sp'
    let sctx : Pctx g.selfPoly := hsp_case.symm ▸ (sctx_sp : Pctx (some sp))
    have hsctx_eq : (hsp_case ▸ sctx : Pctx (some sp)) = sctx_sp :=
      (fun {a b : Option PolyCalls.SelfPoly} (heq : a = b) (x : Pctx b) => by
        subst heq; rfl : ∀ {a b : Option PolyCalls.SelfPoly} (heq : a = b) (x : Pctx b),
          (heq ▸ (heq.symm ▸ x : Pctx a) : Pctx b) = x) hsp_case sctx_sp
    have hstartP : ∀ (hq : 0 < n) (ha' : WorldAdm W) (ho' : HeapOk n W h),
        polyPreA (reassign G η) r.w (List.range c.inputs.length) W c.inputs L d ⟨envOf L d, h⟩
          r.ctx r.stated g conf widthFn sctx c.start (envOf L d) h.length ⟨n, W, h, hq, ha', ho'⟩ := by
      intro hq ha' ho'
      refine ⟨⟨r.start.entered η (envOf L d) h.length ⟨n, W, h, hq, ha', ho'⟩ hv hs hi, Nat.le_refl _⟩,
        ⟨Nat.le_refl _, by rw [trunc_id]; exact WExt_refl _⟩,
        Nat.le_refl _, fun _ _ => rfl,
        oldPublicAt_of_start_poly hstart_conf ho' hpub,
        PolyCalls.closureAt_of_start hclos_start,
        fun _ => False, confinedWith_of_start hstart_conf,
        fun {sp'} hsp' => by
          have heq_sp : sp' = sp := by rw [hsp_case] at hsp'; exact Option.some.inj hsp'.symm
          subst heq_sp
          exact ⟨{
            links := PolyCalls.linksAt_of_start hce hsp_start.2.2.2
            owned := fun _ => False
            ownedGe := fun _ hf => False.elim hf
            ownedLt := fun _ hf => False.elim hf
            privSub := fun _ hf => False.elim hf
            beforeCb := fun _ _ _ _ h1 h2 => by dsimp only at h1 h2; omega
            interleaved := .refl
            boundsSame := fun B _ => ⟨Nat.le_refl _, fun _ _ => rfl⟩
          }⟩⟩
    have hnodes := hP ▸ hwalk_of η hη W L d ⟨envOf L d, h⟩ h.length sctx ho hρ₀ (fun _ _ => hpub) htbP
    have hsafe_int := graph_postExc_of_nodesChecked hnodes polyPreA_adminClosed n W h
      (.goto E K c.start L d comp) (.at c.start (envOf L d)) .goto ha ho
      (GraphCode.goto_refs hgo).1 hρ₀ hstartP
    by_cases hne : c.ensures = []
    · exact SafePostExcV.weaken
        (fun _ _ h' v hq => ⟨by simpa [hsctx_eq, sctx_sp] using hq hsp_case, fun h => absurd hne h⟩)
        (fun _ _ _ _ _ => trivial) (SafePostExcV.iff_lift.mpr hsafe_int)
    · have hsafe_ens := keeps_postExc hnodes polyPreA_adminClosed
        (hP ▸ hens_of η hη hne W L d ⟨envOf L d, h⟩ h.length sctx ho hρ₀ htbP)
        (fun _ _ _ h => h) n W h (.goto E K c.start L d comp) (.at c.start (envOf L d)) .goto ha ho
        (GraphCode.goto_refs hgo).1 hρ₀ hstartP (by simp [StateKeeps])
      exact SafePostExcV.weaken
        (fun _ _ h' v ⟨hq1, hq2⟩ => ⟨by simpa [hsctx_eq, sctx_sp] using hq1 hsp_case, fun _ => hq2⟩)
        (fun _ _ _ _ _ => trivial)
        (SafePostExcV.iff_lift.mpr (safePostExc_and_both hsafe_int hsafe_ens))

/-- **THE POLYMORPHIC GRAPH THEOREM of the single pass**: proves `Target.RunSoundPoly ι`
from `RecordsSound`, `RecordsChecked`, `NodesYield`, and `LinearNearFuelEq`. -/
theorem run_sound_pass_poly (hrec : RecordsSound ι) (hchk : RecordsChecked ι)
    (hyield : NodesYield ι) (hnear : LinearNearFuelEq) : Target.RunSoundPoly ι :=
  fun _ _ _ _ _ _ _ hacc hpoly hconf hreg hbound hscope hcodes hpolyCodes hsums =>
    run_sound_checked_poly (run_traversedC hrec hchk) hyield hnear
      hacc hpoly hconf hreg hbound hscope hcodes hpolyCodes hsums

end PolySound

end Verification.TolerantFrames
