module

public import Verification.Programs.TolerantFramesWalkReassignCall
public import Verification.Programs.TolerantFramesWalkReassignSelect
public import Verification.Programs.TolerantFramesStepLinkSound

@[expose] public section

/-! # Tolerant frames: a node's step at a reassignment, its searches as oracles

`checkedStep` takes the evidence of a step from the direct call or the
search `expressionEffectUsing`, then applies its checker's `select` to that
evidence and checks its tree (`checkedStep_ok`: the step's acceptance is
`StepAccepted` at the returned evidence). The searches are oracles here:
their results are not required to be equal at `reassign G η`. What carries
a node's step to `reassign G η` is that the evidence returned at `G`, once
`select` and the tree check run on it, is accepted at `reassign G η` too
(`stepAccepted_reassign`): `select` is the same result there
(`PassCheckerReassign`, proved for the ordinary checker by
`ordinarySelect_reassign` and for a qualified body by
`Parametricity.checkBodyStep_reassign` at a body subtyping of the reassigned
graph with the same check), and the tree check, the preservation test and
the step's facts are the same functions there.

`StepChecked` is a step's acceptance with its searches as oracles: the
conditions `checkedStep_ok` reads, at some evidence and some answers whose
read summaries stay checked. `stepChecked_of_step` gives it from an
accepted `checkedStep` at `G`; `stepChecked_reassign` carries it to
`reassign G η`, the answers reassigned.

Parts of the searches' results the pass uses without a check of this
module: the derivation `deriv` the search returns (the step's
`stepDeriv`, read by the footprint check behind `derivChecked`), and the
answers the searches return (the subtype cache, whose entries the pass
reads back as results, and the read summaries, kept checked by
`DirectKeepsSummaries` and `SearchKeepsSummaries` at `G`). -/
namespace Verification.TolerantFrames
open Verification SinglePass Footprints HeapObservations
open ProgramTyping ControlFlow CertificateProducer PositiveCertificates PositiveGraphs ProgramCertificates
open PositiveRules HeapExpressionRules

section Transport
variable {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)

/-- A pass checker at `reassign G η` whose `select` is the same result as
`pc`'s at `G`, and which checks the step's tree where `pc` does. -/
def PassCheckerReassign (pc : PassChecker G images) (pc' : PassChecker (reassign G η) (images.reassign η)) : Prop :=
  pc'.selectChecks = pc.selectChecks ∧ (∀ j k e codes sums,
    (pc'.checker.select j k e codes sums).value = (pc.checker.select j k e codes sums).value) ∧
    ∀ j k e codes sums, pc'.checker.normal j k e codes sums = pc.checker.normal j k e codes sums

/-- **The ordinary checker at a reassignment** (`ordinarySelect_reassign`). -/
theorem passCheckerReassign_ordinary : PassCheckerReassign G η images .ordinary .ordinary :=
  ⟨rfl, fun j k e codes sums => by
    simp only [PassChecker.checker]
    rw [ordinarySelect_reassign], fun j k e codes sums => by
    simp only [PassChecker.checker, Checker.ordinary, Checker.keepingStable, Checker.boundedWrites,
      Checker.indexing, Checker.emptyArrays, Checker.negatingSlots, Checker.ensuringCalls, Checker.elementCalls,
      Checker.requiringCalls, Checker.allocatingCalls, Checker.keepingOwnCalls, Checker.keepingCalls, Checker.steps,
      Parametricity.keepsCall_reassign, Parametricity.freshCall_reassign, Parametricity.ownCall_reassign,
      Parametricity.elementsCall_reassign, Parametricity.requiresCall_reassign]⟩

/-- **A qualified body's checker at a reassignment**: at a body subtyping
of the reassigned graph with the same check (`Parametricity.checkBodyStep_reassign`;
a qualified checker's `select` is its `run`). -/
theorem passCheckerReassign_qualified (body : BodySubtyping G) (body' : BodySubtyping (reassign G η))
    (same : body'.check = body.check)
    (ord : ∀ {A B p}, checkUsing G images A B p = true → body.check A B p = true) :
    PassCheckerReassign G η images (.qualified body ord)
      (.qualified body' fun h => by
        rw [same]; exact ord ((Parametricity.check_reassign G η images _ _ _).symm.trans h)) :=
  ⟨rfl, fun j k e codes sums =>
    Parametricity.checkBodyStep_reassign G η images body body' same ord
      (fun h => by rw [same]; exact ord ((Parametricity.check_reassign G η images _ _ _).symm.trans h)) j k e codes sums,
    fun j k e codes sums => by
    simp only [PassChecker.checker, Checker.withSubtyping, Checker.keepingStable, Checker.elementCalls,
      Checker.requiringCalls, Checker.allocatingCalls, Checker.keepingOwnCalls, Checker.keepingCalls,
      Checker.subtypingSteps, Parametricity.keepsCall_reassign, Parametricity.freshCall_reassign,
      Parametricity.ownCall_reassign, Parametricity.elementsCall_reassign, Parametricity.requiresCall_reassign]⟩

omit [DecidableEq ι] in
theorem kOf_reassign (c : PointClaim ι) (entry : SinglePass.State) (ms : List Nat) (whole : Bool) :
    kOf (reassign G η) c entry ms whole = kOf G c entry ms whole := rfl

theorem passTreeCheck_reassign {pc : PassChecker G images} {pc' : PassChecker (reassign G η) (images.reassign η)}
    (hs : pc'.selectChecks = pc.selectChecks) (kE : HeapKnowledge.Knowledge) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (e : StepEvidence ι) :
    passTreeCheck pc' kE codes sums e = passTreeCheck pc kE codes sums e := by
  unfold passTreeCheck
  rw [hs]
  split
  · rfl
  · rw [Parametricity.checkTree_reassign G η images _ codes sums, Parametricity.requiresTree_reassign]

theorem passWholeCheck_reassign (kE : HeapKnowledge.Knowledge) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (pre : Option (ProgramCertificates.Evidence ι)) :
    passWholeCheck (reassign G η) (images.reassign η) kE codes sums pre = passWholeCheck G images kE codes sums pre := by
  cases pre with
  | none => rfl
  | some p => simp only [passWholeCheck, Parametricity.requiresTree_reassign]

/-- **The evidence a search returned at `G`, re-checked, is accepted at
`reassign G η`**: where the pass accepts the step at `G` at the evidence
`effect` (`StepAccepted`: the selected output, the tree check, the result,
the store after the step), it accepts it at `reassign G η` with a checker
whose `select` is the same result there. -/
theorem stepAccepted_reassign {pc : PassChecker G images} {pc' : PassChecker (reassign G η) (images.reassign η)}
    (hpc : PassCheckerReassign G η images pc pc') {codes : CodeEntry ι → Bool} {c : PointClaim ι} {node : Node}
    {entry : SinglePass.State} {ms : List Nat} {fresh : Nat} {effect : StepEvidence ι}
    {sums : List (ReadSummary ι)} {st : Stepped ι} {allowPoly : Bool}
    (h : StepAccepted G images pc codes c node entry ms fresh effect sums st allowPoly) :
    StepAccepted (reassign G η) (images.reassign η) pc' codes c node entry ms fresh effect sums st allowPoly := by
  rcases h with ⟨out, pre, hsel, htree, hres, hfr, hcp, hef, hpres, hwrit⟩ |
    ⟨hallow, ⟨p, hsel, hclm, hpoly, hres, hfr, hcp, hef, hder, hst, hk, ho⟩ |
      ⟨hmk, hres, hfr, hcp, hst, hk, ho, hder, hef⟩⟩
  · left
    refine ⟨out, pre, ?_, ?_, hres, hfr, hcp, hef, ?_, ?_⟩
    · rw [hpc.2.1, kOf_reassign]; exact hsel
    · rw [passTreeCheck_reassign G η images hpc.1, kOf_reassign]; exact htree
    · intro hp
      rw [hpc.2.2, kOf_reassign] at hp
      exact hpres hp
    · intro hp
      rw [hpc.2.2, kOf_reassign] at hp
      obtain ⟨out', hwc, hsel', hrest⟩ := hwrit hp
      refine ⟨out', ?_, ?_, hrest⟩
      · rw [passWholeCheck_reassign, kOf_reassign]; exact hwc
      · rw [hpc.2.1, kOf_reassign]; exact hsel'
  · right
    refine ⟨hallow, .inl ⟨p, hpc.1.trans hsel, ?_, ?_, hres, hfr, hcp, hef, hder, ?_, ?_, ?_⟩⟩
    · rw [hclm]; rfl
    · rw [kOf_reassign, PolyCalls.polyTree_reassign]; exact hpoly
    · rw [kOf_reassign]; exact hst
    · exact hk
    · rw [kOf_reassign]; exact ho
  · right
    refine ⟨hallow, .inr ⟨hmk, hres, hfr, hcp, hst, ?_, ho, hder, hef⟩⟩
    rw [kOf_reassign]; exact hk

end Transport

section Oracle
variable {ι : Type} [DecidableEq ι] [Hashable ι] [Instantiates ι]

omit [Instantiates ι] in
/-- **A step at a reassignment, its searches as oracles**: a step accepted
at `G` from answers whose summaries are checked is accepted at
`reassign G η` with a checker whose `select` is the same result there, the
answers reassigned; the evidence is the one the searches returned at `G`,
re-checked at `reassign G η`, so no invariance of the searches is used. -/
theorem stepChecked_reassign {G : NormalGraph ι} {η : MixedAssignment ι} {images : InstanceImageCheck G}
    {pc : PassChecker G images} {pc' : PassChecker (reassign G η) (images.reassign η)}
    (hpc : PassCheckerReassign G η images pc pc') {codes : CodeEntry ι → Bool} {c : PointClaim ι} {node : Node}
    {entry : SinglePass.State} {ms : List Nat} {fresh : Nat} {answers ans : Answered G} {st : Stepped ι}
    {allowPoly : Bool}
    (h : StepChecked G images pc codes c node entry ms fresh answers ans st allowPoly)
    (hsum : SummariesSound G images answers.summaries.toList) :
    StepChecked (reassign G η) (images.reassign η) pc' codes c node entry ms fresh (Answered.reassign answers η)
      (Answered.reassign ans η) st allowPoly := by
  rcases h with ⟨x, hc, hr, hs, hf, hcp, hk, ho, rfl⟩ | ⟨hc, effect, a0, hacc, hss⟩
  · exact .inl ⟨x, hc, hr, hs, hf, hcp, hk, ho, rfl⟩
  · obtain ⟨hs0, hs1⟩ := hss hsum
    have hacc' : StepAccepted (reassign G η) (images.reassign η) pc' codes c node entry ms fresh effect
          (Answered.reassign ans η).summaries.toList st allowPoly ∨
        ∃ images', KnownExt (images.reassign η) images' ∧
          StepAccepted (reassign G η) images' .ordinary codes c node entry ms fresh effect
            (Answered.reassign ans η).summaries.toList st allowPoly := by
      rcases hacc with hacc | ⟨images', hext, hacc⟩
      · exact .inl (stepAccepted_reassign G η images hpc hacc)
      · exact .inr ⟨images'.reassign η, hext.reassign η,
          stepAccepted_reassign G η images' (passCheckerReassign_ordinary G η images') hacc⟩
    exact .inr ⟨hc, effect, Answered.reassign a0 η, hacc', fun _ =>
      ⟨Parametricity.summariesSound_reassign G η images hs0, Parametricity.summariesSound_reassign G η images hs1⟩⟩

end Oracle

end Verification.TolerantFrames
