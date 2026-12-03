module

public import Verification.Programs.TolerantFramesExitChecks
public import Verification.Programs.TolerantFramesExitAux

@[expose] public section

/-! # Exit delivery from the checked step's execution

The normal exit assertion retains an execution within the initial budget
and the entry mark's bound. The checked freshness flag therefore supplies
`AfterStep`'s freshness premise.
-/
namespace Verification.TolerantFrames
open Verification SinglePass Footprints HeapObservations
open ProgramTyping ControlFlow CertificateProducer PositiveCertificates PositiveGraphs ProgramCertificates
open PositiveRules HeapExpressionRules LabelStore

section Execution
variable {ι : Type} [Labels ι]

/-- Checked exits deliver from an actual step execution, including the
freshness of a newly allocated result. -/
theorem nodeExitsY_of_checks {G : NormalGraph ι} {images : InstanceImageCheck G} {w : Walk ι}
    {startNames : List Nat} {ctx : Nat → List (Ty ι)} {stated : Nat → Option HeapKnowledge.Knowledge}
    {given : Nat → Bool}
    {edgesIn : Nat → List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)}
    {l : Nat} {node : Node} {c : PointClaim ι} {entry : SinglePass.State} {st : Stepped ι}
    {ys : List (PromiseCalls.Yield ι)} {here outFresh : Bool} {ysA : List (PromiseCalls.Yield ι)} {thrown : Nat}
    {TT : Ty ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (η : MixedAssignment ι)
    (hc : NodeExitsChecked (reassign G η) (images.reassign η) w startNames ctx stated given edgesIn l node c entry st ys
      here outFresh ysA thrown TT)
    (hf : outFresh = passOutFreshChecked G images codes sums c node entry st.stepK (SinglePass.derivOf c node st))
    (hshape : SinglePass.passShapeCheck' G c.type node.continuation = true) (wf : StoreWF entry.store)
    (hwidth : entry.names.length ≤ c.context.length) (hnd : startNames.Nodup)
    (hsub : SubtypeAnswersSound (reassign G η) (images.reassign η))
    (hcodes : CodesSound (reassign G η) codes) (hsums : SummariesSound (reassign G η) (images.reassign η) sums)
    (m : Nat) :
    NodeExitsY (reassign G η) w startNames ε ctx stated given edgesIn m l node c entry st ys := by
  have hshape' : SinglePass.passShapeCheck' (reassign G η) c.type node.continuation = true := by
    rw [passShapeCheck'_reassign]; exact hshape
  have hd := nodeExitsYF_of_checks hc hshape' wf hnd hsub (ε := ε) m
  refine ⟨?_, hd.handler⟩
  intro t pushed observed promote hmem ρ s hS he hkS hm hrf s' v hv hF he' ho
  obtain ⟨hS', hy, hout, hrun_or⟩ := hF
  apply hd.exits t pushed observed promote hmem ρ s' v hv _ he' ho
  refine ⟨hS', hy, hout, fun hfr _ => ?_⟩
  have hfr' : passOutFreshChecked (reassign G η) (images.reassign η) codes sums c node entry st.stepK (SinglePass.derivOf c node st) = true := by
    rw [passOutFreshChecked_reassign, ← hf]
    exact hfr
  rcases hrun_or with ⟨k, hk, hrun⟩ | ⟨hnv, hna, hne⟩
  · exact passOutFreshChecked_fresh hfr' hcodes hsums hS he hwidth hm hkS hrf hk hrun hv
  · exfalso
    unfold passOutFreshChecked at hfr'
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hfr'
    rcases hfr' with (h1 | h2) | ⟨⟨hfr_eff, _⟩, hsdc⟩
    · cases hx : node.expression <;> simp [hx] at hnv h1
      rw [hnv] at h1; cases h1
    · rw [hna] at h2; cases h2
    unfold SinglePass.derivOf at hfr_eff hsdc
    cases hsd : st.stepDeriv with
    | none =>
      rw [hsd] at hfr_eff
      simp [ExpressionEffects.selectedEffect] at hfr_eff
    | some d =>
      rw [hsd] at hne hfr_eff hsdc
      simp only [Option.getD_some, Option.bind_some] at hne hfr_eff hsdc
      cases hse : ExpressionEffects.selectedEffect d with
      | none => rw [hse] at hfr_eff; cases hfr_eff
      | some eff =>
        rw [hse] at hfr_eff hne
        simp only [Option.all_some, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hne
        have ⟨hpoly, hinv_node⟩ := hne.resolve_left (by simp [hfr_eff])
        simp only [SinglePass.stepDerivChecked, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hsdc
        obtain ⟨h1, h2⟩ := selectedEffect_poly_not_tree (G := reassign G η) (images := images.reassign η)
          (codes := codes) (sums := sums) (k := st.stepK) d hse hpoly (hsdc.1.1.symm ▸ hinv_node)
        rcases hsdc.2 with h | h <;> simp_all

end Execution
end Verification.TolerantFrames
