module

public import Verification.Programs.CertificateProducer

@[expose] public section

/-! # Graph evidence is parametric in the assignment

A graph's parameter rows mean what its assignment `env` gives them, and a
graph's `meaning` reads them there. No check reads `env`: every checker reads a
graph through its rows, schemes, parameter kinds and meets. This file proves
it for the whole graph checker, `CertificateProducer.acceptUsing`, with any
proved instance image checker: acceptance of a graph is acceptance of every
reassignment of it by the same checker (`accept_reassign`). The
safety theorem for accepted evidence then holds at every assignment
(`accepted_at`), so a body checked once with its type parameters as opaque
parameter rows is safe at every instantiation of them.

Most checkers are definitionally independent of `env`; the lemmas below are
for the ones whose unfolding the kernel does not do on its own: the recursive
checkers, the inductive subtyping judgment, and the checkers built on them. -/
namespace Verification.Parametricity
open PositiveNormalization PositiveGraphs PositiveRules ProgramTyping ProgramCertificates
  PositiveCertificates PointClaims BranchRefinement HeapExpressionRules ControlFlow

variable {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)

omit [DecidableEq ι] in

omit [DecidableEq ι] in

theorem expand_reassign (F : List ι) : expand (reassign G η) F = expand G F := rfl

/-- Fixing the assignment erases an earlier reassignment of image metadata. -/
theorem images_reassign_fixed (images : InstanceImageCheck G) :
    (images.reassign η).reassign (ParameterAssignment.empty .mixed) =
      images.reassign (ParameterAssignment.empty .mixed) := by
  cases hs : images.sub <;>
    simp only [InstanceImageCheck.reassign, hs, Option.map_none, Option.map_some] <;> rfl

/-- Reassigning parameter meanings preserves execution policy. -/
theorem budget_reassign (images : InstanceImageCheck G) :
    (images.reassign η).budget = images.budget := rfl

/-- Reassigning parameter meanings preserves the proved inclusions. -/
theorem known_reassign (images : InstanceImageCheck G) :
    (images.reassign η).known = images.known := rfl

/-! Every checker below takes a proved instance image checker. Its check is
the same function at every reassignment (`InstanceImageCheck.reassign`). -/
variable (images : InstanceImageCheck G)

theorem proposal_reassign (S T : List ι) (p : SubtypeChoices ι) :
    p.proposal (reassign G η) S T = p.proposal G S T := rfl

theorem compareUsingCore_reassign (instantiation : List ι → List ι → Proposals ι)
    (members : Table ι → List (KnownInstance ι)) (depth : Nat) (path : Table ι) (S T : List ι) :
    compareUsingCore (reassign G η) (images.reassign η) instantiation members depth path S T =
      compareUsingCore G images instantiation members depth path S T := by
  unfold compareUsingCore
  dsimp only
  change ComparisonResult.map (fun x => x.choices)
      (compareUsingCoreState (reassign (reassign G η) _)
        ((images.withoutKnown.reassign η).reassign _) instantiation members depth path S T []).fst = _
  rw [images_reassign_fixed]
  rfl

theorem compareUsing_reassign (S T : List ι) (instantiation : List ι → List ι → Proposals ι)
    (members : Table ι → List (KnownInstance ι)) :
    compareUsing (reassign G η) (images.reassign η) S T instantiation members =
      compareUsing G images S T instantiation members := by
  simp only [compareUsing, budget_reassign, known_reassign, compareUsingCore_reassign]

theorem check_reassign (S T : List ι) (p : SubtypeChoices ι) :
    PositiveCertificates.checkUsing (reassign G η) (images.reassign η) S T p =
      PositiveCertificates.checkUsing G images S T p := by
  simp only [PositiveCertificates.checkUsing, proposal_reassign, compareUsing_reassign]

/-- The subtype checker as a function of its graph. -/
theorem check_fun_reassign :
    PositiveCertificates.checkUsing (reassign G η) (images.reassign η) =
      PositiveCertificates.checkUsing G images := by
  funext S T p; exact check_reassign G η images S T p

theorem checkEdge_reassign (Γ Δ : List (List ι)) (ps : EdgeEvidence ι) :
    checkEdgeUsing (reassign G η) (images.reassign η) Γ Δ ps = checkEdgeUsing G images Γ Δ ps := by
  induction ps generalizing Γ Δ with
  | nil => cases Γ <;> cases Δ <;> rfl
  | cons p ps ih =>
    cases Γ <;> cases Δ <;>
      rw [checkEdgeUsing_eq (reassign G η) (images.reassign η), checkEdgeUsing_eq G images] <;>
      simp only [check_reassign, ih]

theorem checkMapped_reassign (Γ Δ : List (List ι)) (m : Mapping) (ps : EdgeEvidence ι) :
    checkMappedUsing (reassign G η) (images.reassign η) Γ Δ m ps =
      checkMappedUsing G images Γ Δ m ps := by
  cases m <;> simp only [checkMappedUsing_eq, checkEdge_reassign, check_fun_reassign]

theorem allocBuiltinsUsing_reassign (parts : List (PropKey × List ι)) :
    allocBuiltinsUsing (images.reassign η) parts = allocBuiltinsUsing images parts := by
  unfold allocBuiltinsUsing
  rfl

theorem builtinArrayLabel_reassign :
    BranchRefinement.builtinArrayLabel (reassign G η) = BranchRefinement.builtinArrayLabel G := by
  funext L
  unfold BranchRefinement.builtinArrayLabel
  simp only [builtinsFree_reassign]
  rfl

theorem arraySlice_reassign (A B : List ι) :
    BranchRefinement.arraySlice (reassign G η) A B = BranchRefinement.arraySlice G A B := by
  unfold BranchRefinement.arraySlice
  simp only [builtinArrayLabel_reassign]
  rfl

theorem checkObservedSub_reassign (A B : List ι) (o : Observation) (p : SubtypeChoices ι) :
    checkObservedSubUsing (reassign G η) (images.reassign η) A B o p =
      checkObservedSubUsing G images A B o p := by
  cases o <;> simp only [checkObservedSubUsing_eq, check_reassign, arraySlice_reassign] <;> rfl

theorem fieldRefinements_reassign (o : Observation) (fields : List (Nat × PropKey)) (A B : List ι)
    (j : Nat) (p : SubtypeChoices ι) :
    fieldRefinements o fields A B j (reassign G η) (images.reassign η) p =
      fieldRefinements o fields A B j G images p := by
  cases o <;> simp only [fieldRefinements_eq, check_fun_reassign] <;> rfl

theorem optionalRefinements_reassign (o : Observation) (optionals : List (Nat × PropKey)) (A B : List ι)
    (j : Nat) :
    optionalRefinements o optionals A B j (reassign G η) = optionalRefinements o optionals A B j G := rfl

theorem presentRefinements_reassign (o : Observation) (optionals : List (Nat × PropKey)) (A B : List ι)
    (j : Nat) (p : SubtypeChoices ι) :
    presentRefinements o optionals A B j (reassign G η) (images.reassign η) p =
      presentRefinements o optionals A B j G images p := by
  cases o <;> simp only [presentRefinements_eq, check_fun_reassign] <;> rfl

theorem cellRefinements_reassign (cells : HeapFacts.Facts) (A B : List ι) (j : Nat) (p : SubtypeChoices ι) :
    cellRefinements cells A B j (reassign G η) (images.reassign η) p =
      cellRefinements cells A B j G images p := by
  simp only [cellRefinements_eq, check_fun_reassign]
  rfl

theorem hasKeyRefinement_reassign (A B : List ι) (o : Observation) (p : SubtypeChoices ι) :
    hasKeyRefinement (reassign G η) (images.reassign η) A B o p =
      hasKeyRefinement G images A B o p := by
  cases o with
  | boolean _ => rfl
  | tag t q =>
    cases t <;> cases q <;> simp only [hasKeyRefinement_eq, check_reassign] <;> rfl

theorem checkObserved_reassign (Γ Δ : List (List ι)) (tested : Nat) (o : Observation)
    (m : Mapping) (ps : EdgeEvidence ι) (fields optionals : List (Nat × PropKey)) (cells : HeapFacts.Facts) :
    checkObservedUsing (reassign G η) (images.reassign η) Γ Δ tested o m ps fields optionals cells =
      checkObservedUsing G images Γ Δ tested o m ps fields optionals cells := by
  simp only [checkObservedUsing_eq, checkObservedSub_reassign, hasKeyRefinement_reassign, check_fun_reassign,
    fieldRefinements_reassign, optionalRefinements_reassign, presentRefinements_reassign, cellRefinements_reassign]
  rfl

theorem CallProofs_reassign (q : CallEffects.Arrow (List ι)) (c : CallEffects.MethodArrow (List ι))
    (ps : List (SubtypeChoices ι) × SubtypeChoices ι) :
    CallProofsUsing (reassign G η) (images.reassign η) q c ps = CallProofsUsing G images q c ps := by
  simp only [CallProofsUsing, check_reassign]

theorem RestProofs_reassign (q : CallEffects.RestArrow (List ι)) (c : CallEffects.MethodRestArrow (List ι))
    (ps : List (SubtypeChoices ι) × SubtypeChoices ι × SubtypeChoices ι) :
    RestProofsUsing (reassign G η) (images.reassign η) q c ps = RestProofsUsing G images q c ps := by
  simp only [RestProofsUsing, check_reassign]

/-- A generic closure's capture check reads the graph's rows only. -/
theorem capturesFree_reassign (s : SchemeRow ι) (Cs : List (List ι)) :
    capturesFree (reassign G η) s Cs = capturesFree G s Cs := by
  simp only [capturesFree, captureDomain, readsFrom_reassign, freeMapOf_reassign]
  rfl

private theorem decide_RestSpine_reassign (S P : Ty ι) :
    decide (RestSpine (reassign G η) S P) = decide (RestSpine G S P) :=
  decide_eq_decide.mpr Iff.rfl

private theorem offersChecked_reassign (codes : CodeEntry ι → Bool) (arity : Nat)
    (E : List Tm) (K : List (ControlFlow.Continuation × Option ControlFlow.Target)) (start : Nat)
    (Cs : List (Ty ι)) (rest : Bool) (L : List (CallEffects.Arrow (Ty ι))) (S : List (CallEffects.RestArrow (Ty ι))) (As : List (Ty ι)) :
    offersChecked (reassign G η) codes arity E K start Cs rest L S As =
      offersChecked G codes arity E K start Cs rest L S As := by
  unfold offersChecked
  simp only [decide_RestSpine_reassign]

theorem graphCodesChecked_reassign (A : List ι) (codes : CodeEntry ι → Bool) (kind : Invoke) (arity : Nat)
    (E : List Tm) (K : List (ControlFlow.Continuation × Option ControlFlow.Target)) (start : Nat)
    (Cs : List (List ι)) :
    graphCodesChecked (reassign G η) A codes kind arity E K start Cs =
      graphCodesChecked G A codes kind arity E K start Cs := by
  unfold graphCodesChecked
  simp only [capturesFree_reassign, offersChecked_reassign]
  rfl

private theorem ctorSchemeChecked_reassign (A U : Ty ι) (codes : CodeEntry ι → Bool)
    (arity : Nat) (E : List Tm) (K : List (ControlFlow.Continuation × Option ControlFlow.Target))
    (start : Nat) (Cs : List (Ty ι)) :
    ctorSchemeChecked (reassign G η) A U codes arity E K start Cs =
      ctorSchemeChecked G A U codes arity E K start Cs := by
  unfold ctorSchemeChecked
  simp only [capturesFree_reassign]
  rfl

theorem Local_reassign (j : Sequent ι) (r : Rule ι) (ps : List (Sequent ι))
    (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := []) :
    LocalUsing (reassign G η) (images.reassign η) j r ps codes (sums := sums) =
      LocalUsing G images j r ps codes (sums := sums) := by
  unfold LocalUsing MemberProofsUsing
  simp (config := { iota := false }) only [check_fun_reassign, CallProofs_reassign, RestProofs_reassign, graphCodesChecked_reassign,
    ctorSchemeChecked_reassign, allocBuiltinsUsing_reassign, offersChecked_reassign]
  rfl

theorem LocalRequires_reassign (j : Sequent ι) (r : Rule ι) (ps : List (Sequent ι))
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (allow : Bool) (allowPoly : Bool := false) :
    LocalUsing (reassign G η) (images.reassign η) j r ps codes (sums := sums) (allowRequires := allow) (allowPoly := allowPoly) =
      LocalUsing G images j r ps codes (sums := sums) (allowRequires := allow) (allowPoly := allowPoly) := by
  unfold LocalUsing MemberProofsUsing
  simp (config := { iota := false }) only [check_fun_reassign, CallProofs_reassign, RestProofs_reassign, graphCodesChecked_reassign,
    ctorSchemeChecked_reassign, allocBuiltinsUsing_reassign, offersChecked_reassign]
  rfl

/-- A body's explicit subsumption procedure is held fixed while its
semantic assignment changes. Its soundness is supplied at that assignment. -/
theorem LocalWith_reassign (j : Sequent ι) (r : Rule ι) (ps : List (Sequent ι))
    (codes : CodeEntry ι → Bool)
    (subtype : Ty ι → Ty ι → SubtypeChoices ι → Bool) (sums : List (ReadSummary ι)) :
    LocalUsing (reassign G η) (images.reassign η) j r ps codes subtype sums =
      LocalUsing G images j r ps codes subtype sums := by
  unfold LocalUsing MemberProofsUsing
  simp (config := { iota := false }) only [check_fun_reassign, CallProofs_reassign, RestProofs_reassign,
    graphCodesChecked_reassign, ctorSchemeChecked_reassign, allocBuiltinsUsing_reassign, offersChecked_reassign]
  rfl

theorem checkTreeWith_reassign
    (subtype : Ty ι → Ty ι → SubtypeChoices ι → Bool)
    (e : ProgramCertificates.Evidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    checkTreeWith (reassign G η) (images.reassign η) subtype e codes sums =
      checkTreeWith G images subtype e codes sums := by
  match e with
  | .node j r ps =>
    rw [checkTreeWith, checkTreeWith]
    simp only [LocalWith_reassign]
    congr 1
    congr 1
    funext x
    exact checkTreeWith_reassign subtype x.val codes sums
termination_by sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem x.property
  simp only [ProgramCertificates.Evidence.node.sizeOf_spec]
  omega

theorem checkTree_reassign (e : ProgramCertificates.Evidence ι)
    (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := []) :
    checkTreeUsing (reassign G η) (images.reassign η) e codes sums = checkTreeUsing G images e codes sums := by
  match e with
  | .node j r ps =>
    rw [checkTreeUsing_eq, checkTreeUsing_eq]
    simp only [Local_reassign]
    congr 1
    congr 1
    funext x
    exact checkTree_reassign x.val codes sums
termination_by sizeOf e
decreasing_by
  have := List.sizeOf_lt_of_mem x.property
  simp only [ProgramCertificates.Evidence.node.sizeOf_spec]
  omega

/-- A read summary's check reads the graph through its rows and the image
check through its comparison only: it is the same check at every
reassignment (`readSummary_reassign`). -/
theorem checkReadSummary_reassign (s : ReadSummary ι) :
    checkReadSummary (reassign G η) (images.reassign η) s = checkReadSummary G images s := by
  simp only [checkReadSummary_eq, check_reassign]
  rfl

/-- **Summaries transport.** A table checked at the graph is sound at every
reassignment of its parameter rows, with the reassigned image check. -/
theorem summariesSound_reassign {sums : List (ReadSummary ι)} (h : SummariesSound G images sums) :
    SummariesSound (reassign G η) (images.reassign η) sums := fun s hs =>
  (checkReadSummary_reassign G η images s).trans (h s hs)

theorem checkStep_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge) (e : StepEvidence ι)
    (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := []) :
    checkStepUsing (reassign G η) (images.reassign η) j k e codes sums = checkStepUsing G images j k e codes sums := by
  cases e <;> simp only [checkStepUsing_eq, checkTree_reassign, checkObservedSub_reassign, check_reassign] <;> rfl

theorem carries_reassign (Γ : List (List ι)) (facts : HeapKnowledge.Knowledge) (xs : List (PromiseCalls.Implication ι))
    (sources : List Nat) (t : Target) (c : NodeEvidence ι) :
    carries (reassign G η) Γ facts xs sources t c = carries G Γ facts xs sources t c := rfl

omit [DecidableEq ι] in
theorem unsatisfiable_reassign (Γ : List (List ι)) :
    unsatisfiable (reassign G η) Γ = unsatisfiable G Γ := rfl

omit [DecidableEq ι] in
theorem fieldSets_reassign : ∀ (Els : List (List ι)),
    HeapExpressionRules.fieldSets (reassign G η) Els = HeapExpressionRules.fieldSets G Els
  | [] => rfl
  | El :: rest => by
    simp only [HeapExpressionRules.fieldSets, fieldSets_reassign rest]
    rfl

omit [DecidableEq ι] in
theorem typeValues_reassign (Γ : List (List ι)) (i : Nat) :
    HeapExpressionRules.typeValues (reassign G η) Γ i = HeapExpressionRules.typeValues G Γ i := rfl

theorem withTypedCells_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (m : Mapping)
    (facts : HeapKnowledge.Knowledge) :
    withTypedCells (reassign G η) Γ k m facts = withTypedCells G Γ k m facts := by
  simp only [withTypedCells, HeapExpressionRules.typedCells, HeapExpressionRules.typedFieldSet, expand_reassign,
    fieldSets_reassign, typeValues_reassign]

theorem checkTarget_reassign (P : Program) (C : ControlFlow.Certificate ι) (Γ : List (List ι)) (t : Target)
    (p : EdgeEvidence ι) (facts : HeapKnowledge.Knowledge) (xs : List (PromiseCalls.Implication ι))
    (sources : List Nat) :
    checkTargetUsing (reassign G η) (images.reassign η) P C Γ t p facts xs sources =
      checkTargetUsing G images P C Γ t p facts xs sources := by
  simp only [checkTargetUsing_eq, checkMapped_reassign, carries_reassign, unsatisfiable_reassign,
    withTypedCells_reassign]
  rfl

theorem checkBranchTarget_reassign (P : Program) (C : ControlFlow.Certificate ι) (Γ : List (List ι))
    (o : Observation) (t : Target) (p : EdgeEvidence ι) (facts : HeapKnowledge.Knowledge)
    (xs : List (PromiseCalls.Implication ι)) (sources : List Nat) :
    checkBranchTargetUsing (reassign G η) (images.reassign η) P C Γ o t p facts xs sources =
      checkBranchTargetUsing G images P C Γ o t p facts xs sources := by
  simp only [checkBranchTargetUsing_eq, checkObserved_reassign, carries_reassign, branchUnreachable, unsatisfiable_reassign,
    withTypedCells_reassign]
  rfl

theorem fieldYield_reassign (Γ : List (List ι)) (links : HeapLinks.Links) (y : PromiseCalls.Yield ι)
    (i : Nat) (tag : Tag) (q : Bool) :
    PromiseCalls.fieldYield (reassign G η) (images.reassign η) Γ links y i tag q =
      PromiseCalls.fieldYield G images Γ links y i tag q := by
  unfold PromiseCalls.fieldYield
  simp only [check_fun_reassign]
  rfl

theorem observedTag_reassign (Γ : List (List ι)) (y : PromiseCalls.Yield ι) (i : Nat) (tag : Tag) (q : Bool) :
    PromiseCalls.observedTag (reassign G η) (images.reassign η) Γ y i tag q =
      PromiseCalls.observedTag G images Γ y i tag q := by
  unfold PromiseCalls.observedTag
  simp only [checkObservedSub_reassign]

theorem memberYield_reassign (Γ : List (List ι)) (links : HeapLinks.Links) (y : PromiseCalls.Yield ι)
    (ts : List Tag) (i : Nat) :
    PromiseCalls.memberYield (reassign G η) (images.reassign η) Γ links y ts i =
      PromiseCalls.memberYield G images Γ links y ts i := by
  unfold PromiseCalls.memberYield
  simp only [check_fun_reassign, observedTag_reassign, fieldYield_reassign]
  rfl

theorem comparisonYield_reassign (Γ : List (List ι)) (links : HeapLinks.Links) (y : PromiseCalls.Yield ι)
    (a b : Nat) :
    PromiseCalls.comparisonYield (reassign G η) (images.reassign η) Γ links y a b =
      PromiseCalls.comparisonYield G images Γ links y a b := by
  unfold PromiseCalls.comparisonYield
  simp only [memberYield_reassign]
  rfl

theorem memberFollows_reassign (Γ : List (List ι)) (links : HeapLinks.Links) (t : Tm) (y : PromiseCalls.Yield ι) :
    PromiseCalls.memberFollows (reassign G η) (images.reassign η) Γ links t y =
      PromiseCalls.memberFollows G images Γ links t y := by
  unfold PromiseCalls.memberFollows
  simp only [memberYield_reassign]

theorem yieldFollows_reassign (Γ : List (List ι)) (xs : List (PromiseCalls.Implication ι))
    (links : HeapLinks.Links) (t : Tm) :
    PromiseCalls.yieldFollows (reassign G η) (images.reassign η) Γ xs links t =
      PromiseCalls.yieldFollows G images Γ xs links t := by
  funext y
  unfold PromiseCalls.yieldFollows
  simp only [observedTag_reassign, fieldYield_reassign, memberFollows_reassign, comparisonYield_reassign]

theorem promiseOf_reassign (e : ProgramCertificates.Evidence ι) :
    PromiseCalls.promiseOf (reassign G η) e = PromiseCalls.promiseOf G e := rfl

theorem checkYields_reassign (c : NodeEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    checkYields (reassign G η) (images.reassign η) c codes sums = checkYields G images c codes sums := by
  unfold checkYields
  rw [promiseOf_reassign, yieldFollows_reassign]
  simp only [checkTree_reassign]
  rfl

theorem refineBy_reassign : PromiseCalls.refineBy (reassign G η) = PromiseCalls.refineBy G := rfl

theorem checkReturn_reassign (goal : ControlFlow.Goal ι) (c : NodeEvidence ι) :
    (checkReturnResult (reassign G η) (images.reassign η) goal c).accepted =
      (checkReturnResult G images goal c).accepted := by
  have within : ∀ facts T, (checkReturnResult.argumentWithin (reassign G η) (images.reassign η) c facts T).accepted =
      (checkReturnResult.argumentWithin G images c facts T).accepted := by
    intro facts T
    unfold checkReturnResult.argumentWithin
    rw [refineBy_reassign]
    split
    · split
      · split
        · simp only [ProgramCertificates.checkSubtypeUsing_accepted, check_reassign]
        · rfl
      · rfl
    · rfl
  cases goal <;> simp only [checkReturnResult, CheckResult.accepted_bind, CheckResult.accepted_orElse,
    CheckResult.accepted_ofBool, within] <;> rfl

theorem checkHandler_reassign (P : Program) (C : ControlFlow.Certificate ι) (node : Node) (c : NodeEvidence ι) :
    checkHandlerUsing (reassign G η) (images.reassign η) P C node c =
      checkHandlerUsing G images P C node c := by
  simp only [checkHandlerUsing_eq, checkTarget_reassign]
  rfl

omit [DecidableEq ι] in
theorem withStable_reassign :
    HeapExpressionRules.withStable (reassign G η) = HeapExpressionRules.withStable G := rfl

theorem checkStepResult_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    (checkStepResult (reassign G η) (images.reassign η) j k e codes sums).value =
      (checkStepResult G images j k e codes sums).value :=
  checkStep_reassign G η images j k e codes sums

theorem entryKnows_reassign (inputs : List (List ι)) (S : HeapSeparation.Separation)
    (I : List HeapKnowledge.IndexAtom) (k : HeapKnowledge.Knowledge) :
    ControlFlow.entryKnows (reassign G η) inputs S I k = ControlFlow.entryKnows G inputs S I k := rfl

theorem keepsCall_reassign (j : Sequent ι) (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    PromiseCalls.keepsCall (reassign G η) (images.reassign η) j e codes sums =
      PromiseCalls.keepsCall G images j e codes sums := by
  unfold PromiseCalls.keepsCall
  split
  · rename_i p
    rw [promiseOf_reassign]
    congr 1
    exact checkTree_reassign G η images p codes sums
  · rfl

theorem keepingCalls_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.steps (reassign G η) (images.reassign η)).keepingCalls.run j k e codes sums).value =
      ((Checker.steps G images).keepingCalls.run j k e codes sums).value := by
  simp only [Checker.keepingCalls, keepsCall_reassign]
  split
  · rfl
  · exact checkStepResult_value_reassign G η images j k e codes sums

theorem freshCall_reassign (j : Sequent ι) (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    PromiseCalls.freshCall (reassign G η) (images.reassign η) j e codes sums =
      PromiseCalls.freshCall G images j e codes sums := by
  unfold PromiseCalls.freshCall
  split
  · rename_i p
    rw [checkTree_reassign G η images p codes sums]
  · rfl

theorem ownCallChecked_reassign (j : Sequent ι) (e : StepEvidence ι) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) :
    PromiseCalls.ownCallChecked (reassign G η) (images.reassign η) j e codes sums =
      PromiseCalls.ownCallChecked G images j e codes sums := by
  unfold PromiseCalls.ownCallChecked
  split
  · rename_i p
    rw [checkTree_reassign G η images p codes sums]
  · rfl

theorem ownCall_reassign (j : Sequent ι) (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    PromiseCalls.ownCall (reassign G η) (images.reassign η) j e codes sums =
      PromiseCalls.ownCall G images j e codes sums := by
  simp only [PromiseCalls.ownCall, ownCallChecked_reassign]

theorem keepingOwnCalls_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.steps (reassign G η) (images.reassign η)).keepingCalls.keepingOwnCalls.run j k e codes sums).value =
      ((Checker.steps G images).keepingCalls.keepingOwnCalls.run j k e codes sums).value := by
  simp only [Checker.keepingOwnCalls, ownCall_reassign]
  split
  · rfl
  · exact keepingCalls_value_reassign G η images j k e codes sums

theorem allocatingCalls_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.steps (reassign G η) (images.reassign η)).keepingCalls.keepingOwnCalls.allocatingCalls.run j k e codes sums).value =
      ((Checker.steps G images).keepingCalls.keepingOwnCalls.allocatingCalls.run j k e codes sums).value := by
  simp only [Checker.allocatingCalls, freshCall_reassign]
  split
  · rfl
  · exact keepingOwnCalls_value_reassign G η images j k e codes sums

theorem elementsCall_reassign (j : Sequent ι) (e : StepEvidence ι) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) :
    PromiseCalls.elementsCall (reassign G η) (images.reassign η) j e codes sums =
      PromiseCalls.elementsCall G images j e codes sums := by
  unfold PromiseCalls.elementsCall
  split
  · rename_i p _
    rw [checkTree_reassign G η images p codes sums]
    rfl
  · rfl

omit [DecidableEq ι] in
theorem typeExcludes_reassign (A : Ty ι) (t : HeapKnowledge.GuardTag) :
    HeapKnowledge.typeExcludes (reassign G η) A t = HeapKnowledge.typeExcludes G A t := rfl

omit [DecidableEq ι] in
theorem releaseTypedGuarded_reassign (Γ : List (Ty ι)) :
    ∀ a : HeapKnowledge.IndexAtom,
      HeapKnowledge.releaseTypedGuarded (reassign G η) Γ a = HeapKnowledge.releaseTypedGuarded G Γ a
  | ⟨.guarded s [] t B, none, _⟩ => by
    simp only [HeapKnowledge.releaseTypedGuarded, typeExcludes_reassign]
    cases Γ[s]? <;> simp only [releaseTypedGuarded_reassign Γ { fact := B }]
  | ⟨.guarded _ (_ :: _) _ _, none, _⟩ | ⟨.guarded _ _ _ _, some _, _⟩
  | ⟨.index _, _, _⟩ | ⟨.length _ _, _, _⟩ | ⟨.bound _ _ _, _, _⟩
  | ⟨.int _, _, _⟩ | ⟨.pastSafe _, _, _⟩ | ⟨.linear _, _, _⟩
  | ⟨.either _ _, _, _⟩ | ⟨.element _ _ _, _, _⟩ | ⟨.fieldRead _ _ _, _, _⟩
  | ⟨.every _ _ _ _ _, _, _⟩ | ⟨.atIndex _ _ _ _ _, _, _⟩ | ⟨.apart _ _ _ _, _, _⟩ | ⟨.spineApart _ _ _ _, _, _⟩ | ⟨.elemSpineApart _ _ _ _, _, _⟩ | ⟨.bufferApart _ _ _ _, _, _⟩ | ⟨.same _ _, _, _⟩ => by
    simp [HeapKnowledge.releaseTypedGuarded]

omit [DecidableEq ι] in
theorem unguardedByTypes_reassign (Γ : List (Ty ι)) (k : HeapKnowledge.Knowledge) :
    HeapKnowledge.unguardedByTypes (reassign G η) Γ k = HeapKnowledge.unguardedByTypes G Γ k := by
  have h : HeapKnowledge.releaseTypedGuarded (reassign G η) Γ = HeapKnowledge.releaseTypedGuarded G Γ :=
    funext (releaseTypedGuarded_reassign G η Γ)
  simp only [HeapKnowledge.unguardedByTypes, h]
  rfl

theorem requiresApp_reassign (k : HeapKnowledge.Knowledge) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (p : ProgramCertificates.Evidence ι) :
    PromiseCalls.requiresApp (reassign G η) (images.reassign η) k codes sums p =
      PromiseCalls.requiresApp G images k codes sums p := by
  unfold PromiseCalls.requiresApp
  split
  · simp only [LocalRequires_reassign, checkTree_reassign, unguardedByTypes_reassign]
  · simp only [LocalRequires_reassign, checkTree_reassign, unguardedByTypes_reassign]
  · rfl

/-- The refinement by integer facts reads no assignment. -/
theorem intRefines_reassign (Γ Δ : List (Ty ι)) (as : List HeapKnowledge.IndexAtom) :
    PromiseCalls.intRefines (reassign G η) Γ Δ as = PromiseCalls.intRefines G Γ Δ as := rfl

omit [DecidableEq ι] in
theorem intRefine_reassign (Γ : List (Ty ι)) (as : List HeapKnowledge.IndexAtom) :
    PromiseCalls.intRefine (reassign G η) Γ as = PromiseCalls.intRefine G Γ as := rfl

theorem requiresTree_reassign (k : HeapKnowledge.Knowledge) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (p : ProgramCertificates.Evidence ι) :
    PromiseCalls.requiresTree (reassign G η) (images.reassign η) k codes sums p =
      PromiseCalls.requiresTree G images k codes sums p := by
  unfold PromiseCalls.requiresTree
  split
  · simp only [Local_reassign, requiresApp_reassign]
  · exact requiresApp_reassign G η images k codes sums _

theorem requiresCall_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge) (e : StepEvidence ι)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    PromiseCalls.requiresCall (reassign G η) (images.reassign η) j k e codes sums =
      PromiseCalls.requiresCall G images j k e codes sums := by
  unfold PromiseCalls.requiresCall
  split
  · rename_i p
    rw [requiresTree_reassign]
  · rfl

theorem requiringCalls_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.steps (reassign G η) (images.reassign η)).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.run
        j k e codes sums).value =
      ((Checker.steps G images).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.run j k e codes sums).value := by
  simp only [Checker.requiringCalls, requiresCall_reassign]
  split
  · rfl
  · exact allocatingCalls_value_reassign G η images j k e codes sums

theorem elementCalls_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.steps (reassign G η) (images.reassign η)).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.run
        j k e codes sums).value =
      ((Checker.steps G images).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.run
        j k e codes sums).value := by
  simp only [Checker.elementCalls, elementsCall_reassign]
  split
  · rfl
  · exact requiringCalls_value_reassign G η images j k e codes sums

/-- **The call layers read their base at a reassignment as they read it at
the graph**: their predicates and outputs are the graph's. -/
theorem callLayers_value_reassign {b : Checker G images} {b' : Checker (reassign G η) (images.reassign η)}
    (hb : ∀ j k e codes sums, (b'.run j k e codes sums).value = (b.run j k e codes sums).value)
    (j : Sequent ι) (k : HeapKnowledge.Knowledge) (e : StepEvidence ι)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    (b'.keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.run j k e codes sums).value =
      (b.keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.run j k e codes sums).value := by
  simp only [Checker.elementCalls, Checker.requiringCalls, Checker.allocatingCalls, Checker.keepingOwnCalls,
    Checker.keepingCalls, elementsCall_reassign, requiresCall_reassign, freshCall_reassign, ownCall_reassign,
    keepsCall_reassign]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact hb j k e codes sums

/-- Descriptor evidence may vary with the assignment while the executable
body comparison stays fixed. -/
theorem checkBodyStep_reassign (body : BodySubtyping G)
    (body' : BodySubtyping (reassign G η)) (same : body'.check = body.check)
    (ord : ∀ {A B p}, checkUsing G images A B p = true → body.check A B p = true)
    (ord' : ∀ {A B p}, checkUsing (reassign G η) (images.reassign η) A B p = true → body'.check A B p = true)
    (j : Sequent ι) (k : HeapKnowledge.Knowledge) (e : StepEvidence ι)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.withSubtyping (reassign G η) (images.reassign η) body' ord').run j k e codes sums).value =
      ((Checker.withSubtyping G images body ord).run j k e codes sums).value := by
  simp only [Checker.withSubtyping, Checker.keepingStable, CheckResult.map, withStable_reassign]
  congr 1
  refine callLayers_value_reassign G η images (fun j k e codes sums => ?_) j k e codes sums
  cases e <;> simp only [Checker.subtypingSteps, CheckResult.value_bind_const,
    CheckResult.accepted_ofBool, same, checkTreeWith_reassign,
    checkStepResult_value_reassign] <;> rfl

omit [DecidableEq ι] in
theorem stableFirst_reassign :
    HeapExpressionRules.stableFirst (reassign G η) = HeapExpressionRules.stableFirst G := rfl

theorem stepPathTys_reassign (Ts : List (List ι)) (p : List String) :
    HeapExpressionRules.stepPathTys (reassign G η) Ts p = HeapExpressionRules.stepPathTys G Ts p := by
  induction p generalizing Ts with
  | nil => rfl
  | cons f q ih => simp only [HeapExpressionRules.stepPathTys, expand_reassign, ih]

theorem pathTys_reassign (Γ : List (List ι)) (x : Nat) (p : List String) :
    HeapExpressionRules.pathTys (reassign G η) Γ x p = HeapExpressionRules.pathTys G Γ x p := by
  unfold HeapExpressionRules.pathTys
  cases Γ[x]? with
  | none => rfl
  | some A => exact stepPathTys_reassign G η [A] p

theorem arrayPathOf_reassign :
    HeapExpressionRules.arrayPathOf (reassign G η) = HeapExpressionRules.arrayPathOf G := by
  funext Γ x p
  unfold HeapExpressionRules.arrayPathOf
  rw [pathTys_reassign]
  rfl

theorem viewPathOf_reassign :
    HeapExpressionRules.viewPathOf (reassign G η) = HeapExpressionRules.viewPathOf G := by
  funext Γ x p
  unfold HeapExpressionRules.viewPathOf
  rw [pathTys_reassign]
  rfl

theorem stableAtOf_reassign (Γ : List (List ι)) :
    HeapExpressionRules.stableAtOf (reassign G η) Γ = HeapExpressionRules.stableAtOf G Γ := by
  funext x p k
  unfold HeapExpressionRules.stableAtOf
  rw [pathTys_reassign]
  rfl

omit [DecidableEq ι] in
theorem nonNumberSlot_reassign :
    HeapExpressionRules.nonNumberSlot (reassign G η) = HeapExpressionRules.nonNumberSlot G := rfl

theorem typesPathSpinesApart_reassign (Γ : List (List ι)) (x : Nat) (p : List String) (y : Nat) (q : List String) :
    HeapExpressionRules.typesPathSpinesApart (reassign G η) Γ x p y q =
      HeapExpressionRules.typesPathSpinesApart G Γ x p y q := by
  unfold HeapExpressionRules.typesPathSpinesApart
  rw [pathTys_reassign, pathTys_reassign]
  cases HeapExpressionRules.pathTys G Γ x p <;> cases HeapExpressionRules.pathTys G Γ y q <;> rfl

theorem typesElemSpinesApart_reassign (Γ : List (List ι)) (x y : Nat) (q : List String) :
    HeapExpressionRules.typesElemSpinesApart (reassign G η) Γ x y q =
      HeapExpressionRules.typesElemSpinesApart G Γ x y q := by
  unfold HeapExpressionRules.typesElemSpinesApart
  rw [pathTys_reassign]
  cases Γ[x]? <;> cases HeapExpressionRules.pathTys G Γ y q <;> rfl

theorem typesPathCellsApart_reassign (Γ : List (List ι)) (x : Nat) (p : List String) (y : Nat) (q : List String) :
    HeapExpressionRules.typesPathCellsApart (reassign G η) Γ x p y q =
      HeapExpressionRules.typesPathCellsApart G Γ x p y q := by
  unfold HeapExpressionRules.typesPathCellsApart
  rw [pathTys_reassign, pathTys_reassign]
  cases HeapExpressionRules.pathTys G Γ x p <;> cases HeapExpressionRules.pathTys G Γ y q <;> rfl

theorem typeSpineQuery_reassign (Γ : List (List ι)) :
    HeapExpressionRules.typeSpineQuery (reassign G η) Γ = HeapExpressionRules.typeSpineQuery G Γ := by
  unfold HeapExpressionRules.typeSpineQuery
  congr 1; funext r s
  simp [typesPathSpinesApart_reassign, typesElemSpinesApart_reassign, typesPathCellsApart_reassign]

theorem callQuery_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) :
    PromiseCalls.callQuery (reassign G η) Γ k = PromiseCalls.callQuery G Γ k := by
  unfold PromiseCalls.callQuery
  rw [typeSpineQuery_reassign]

theorem growSpineKept_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (t : Tm) (s : Nat) (p : List String) :
    PromiseCalls.growSpineKept (reassign G η) Γ k t s p = PromiseCalls.growSpineKept G Γ k t s p := by
  unfold PromiseCalls.growSpineKept
  cases PromiseCalls.receiverSlot t <;> simp [callQuery_reassign]

theorem growElemSpinesKept_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (t : Tm) (s : Nat) (p : List String) :
    PromiseCalls.growElemSpinesKept (reassign G η) Γ k t s p = PromiseCalls.growElemSpinesKept G Γ k t s p := by
  unfold PromiseCalls.growElemSpinesKept
  cases PromiseCalls.receiverSlot t <;> simp [callQuery_reassign]

theorem growBoundKept_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (t : Tm) (s : Nat)
    (p : List String) (first : Nat → String → Bool) (pushed : Option Nat) (b : HeapKnowledge.Bound) :
    PromiseCalls.growBoundKept (reassign G η) Γ k t s p first pushed b =
      PromiseCalls.growBoundKept G Γ k t s p first pushed b := by
  cases b with
  | project kd ep =>
    unfold PromiseCalls.growBoundKept
    rw [growElemSpinesKept_reassign]
    cases pushed <;> simp [growSpineKept_reassign]
  | parallel s' p' sh kd ep =>
    simp only [PromiseCalls.growBoundKept, growElemSpinesKept_reassign]
  | _ => rfl

theorem growBodyKept_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (t : Tm) (s : Nat)
    (p : List String) (first : Nat → String → Bool) (pushed : Option Nat) (B : HeapKnowledge.BodyClause) :
    PromiseCalls.growBodyKept (reassign G η) Γ k t s p first pushed B =
      PromiseCalls.growBodyKept G Γ k t s p first pushed B := by
  induction B with
  | clause C =>
    unfold PromiseCalls.growBodyKept
    rw [show PromiseCalls.growBoundKept (reassign G η) Γ k t s p first pushed =
      PromiseCalls.growBoundKept G Γ k t s p first pushed from
      funext (growBoundKept_reassign G η Γ k t s p first pushed)]
  | guarded tgt g b ih =>
    unfold PromiseCalls.growBodyKept
    rw [ih]
  | either A B ihA ihB =>
    unfold PromiseCalls.growBodyKept
    rw [ihA, ihB]

theorem effectKept_reassign (stable : Nat → String → Bool) (arrayPath : Nat → List String → Bool)
    (Γ : List (List ι)) (eff : CallEffects.Effect) (t : Tm) (k : HeapKnowledge.Knowledge) :
    PromiseCalls.effectKept (reassign G η) Γ stable arrayPath eff t k =
      PromiseCalls.effectKept G Γ stable arrayPath eff t k := by
  simp only [PromiseCalls.effectKept, typeSpineQuery_reassign, stableAtOf_reassign, callQuery_reassign]

omit [DecidableEq ι] in
theorem valuesAt_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (i : Nat) :
    HeapExpressionRules.valuesAt (reassign G η) Γ k i = HeapExpressionRules.valuesAt G Γ k i := rfl

omit [DecidableEq ι] in
theorem appendParallelSlot_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (i s' : Nat)
    (p' : List String) (sh : HeapKnowledge.IndexShift) :
    PromiseCalls.appendParallelSlot (reassign G η) Γ k i s' p' sh =
      PromiseCalls.appendParallelSlot G Γ k i s' p' sh := rfl

omit [DecidableEq ι] in
theorem appendedBody_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (i a : Nat)
    (B : HeapKnowledge.BodyClause) :
    PromiseCalls.appendedBody (reassign G η) Γ k i a B = PromiseCalls.appendedBody G Γ k i a B := by
  induction B with
  | guarded t g b ih =>
    cases t with
    | self ep =>
      simp only [PromiseCalls.appendedBody, valuesAt_reassign, ih]
    | parallel s' p' sh ep =>
      simp only [PromiseCalls.appendedBody, appendParallelSlot_reassign, valuesAt_reassign, ih]
  | either A B ihA ihB =>
    simp only [PromiseCalls.appendedBody, ihA, ihB]
  | clause C =>
    induction C with
    | atom F =>
      have ht : PromiseCalls.appendTerm (reassign G η) Γ k i a = PromiseCalls.appendTerm G Γ k i a := by
        funext b; cases b <;> simp [PromiseCalls.appendTerm, appendParallelSlot_reassign]
      have htk : PromiseCalls.appendTermOrKeep (reassign G η) Γ k i a = PromiseCalls.appendTermOrKeep G Γ k i a := by
        funext b; cases b <;> simp [PromiseCalls.appendTermOrKeep, appendParallelSlot_reassign]
      simp only [PromiseCalls.appendedBody, PromiseCalls.appendedLinearViaAtIndex, ht, htk]
    | either A B ihA ihB =>
      unfold PromiseCalls.appendedBody
      rw [ihA, ihB]

theorem growIndexBoundKept_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (t : Tm) (b : HeapKnowledge.IndexBound) :
    PromiseCalls.growIndexBoundKept (reassign G η) Γ k t b = PromiseCalls.growIndexBoundKept G Γ k t b := by
  cases b with
  | mk bs _ =>
    cases bs <;> simp only [PromiseCalls.growIndexBoundKept, growSpineKept_reassign]

theorem spineDisjointFromA_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (a s : Nat)
    (p : List String) :
    IndexWrites.spineDisjointFromA (reassign G η) Γ k a s p = IndexWrites.spineDisjointFromA G Γ k a s p := by
  unfold IndexWrites.spineDisjointFromA
  rw [typesPathSpinesApart_reassign]

theorem elemSpinesDisjointFromA_reassign (Γ : List (List ι)) (a s : Nat) :
    IndexWrites.elemSpinesDisjointFromA (reassign G η) Γ a s = IndexWrites.elemSpinesDisjointFromA G Γ a s := rfl

theorem termKeptByDenseAppend_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (a : Nat) :
    IndexWrites.termKeptByDenseAppend (reassign G η) Γ k a = IndexWrites.termKeptByDenseAppend G Γ k a := by
  funext t
  simp only [IndexWrites.termKeptByDenseAppend, spineDisjointFromA_reassign]

theorem bodyClauseKeptByDenseAppend_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (a s : Nat)
    (allow : Bool) :
    IndexWrites.bodyClauseKeptByDenseAppend (reassign G η) Γ k a s allow =
      IndexWrites.bodyClauseKeptByDenseAppend G Γ k a s allow := by
  funext B
  simp only [IndexWrites.bodyClauseKeptByDenseAppend, spineDisjointFromA_reassign,
    elemSpinesDisjointFromA_reassign, termKeptByDenseAppend_reassign]

theorem factKeptByDenseAppend_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (a : Nat) :
    IndexWrites.factKeptByDenseAppend (reassign G η) Γ k a =
      IndexWrites.factKeptByDenseAppend G Γ k a := by
  funext F
  induction F generalizing k with
  | guarded _ p _ B ih =>
    cases p <;> simp only [IndexWrites.factKeptByDenseAppend, ih]
  | either A B ihA ihB => simp only [IndexWrites.factKeptByDenseAppend, ihA, ihB]
  | every _ p _ _ _ =>
    cases p <;> simp only [IndexWrites.factKeptByDenseAppend, spineDisjointFromA_reassign,
      termKeptByDenseAppend_reassign, bodyClauseKeptByDenseAppend_reassign]
  | atIndex _ p _ _ _ =>
    cases p <;> simp only [IndexWrites.factKeptByDenseAppend, spineDisjointFromA_reassign,
      termKeptByDenseAppend_reassign, bodyClauseKeptByDenseAppend_reassign]
  | linear _ => simp only [IndexWrites.factKeptByDenseAppend, termKeptByDenseAppend_reassign]
  | element _ _ _ => simp only [IndexWrites.factKeptByDenseAppend, spineDisjointFromA_reassign, termKeptByDenseAppend_reassign]
  | _ => rfl

theorem resolveParallelAppend_reassign (K : Linear.Known HeapKnowledge.Term) (Γ : List (List ι))
    (k : HeapKnowledge.Knowledge) (a : Nat) (aCls : List Nat) (i : Nat) (parWritten : Option Nat)
    (s' : Nat) (p' : List String) :
    IndexWrites.resolveParallelAppend K (reassign G η) Γ k a aCls i parWritten s' p' =
      IndexWrites.resolveParallelAppend K G Γ k a aCls i parWritten s' p' := by
  simp only [IndexWrites.resolveParallelAppend, spineDisjointFromA_reassign]
  rfl

theorem atIndexAppendVal_reassign (K : Linear.Known HeapKnowledge.Term) (Γ : List (List ι))
    (k : HeapKnowledge.Knowledge) (a s' i : Nat) (kd : HeapKnowledge.Term.Kind) :
    IndexWrites.atIndexAppendVal K (reassign G η) Γ k a s' i kd =
      IndexWrites.atIndexAppendVal K G Γ k a s' i kd := by
  simp only [IndexWrites.atIndexAppendVal, spineDisjointFromA_reassign, elemSpinesDisjointFromA_reassign,
    termKeptByDenseAppend_reassign]

theorem bodyClauseForAppend_reassign (K : Linear.Known HeapKnowledge.Term) (Γ : List (List ι))
    (k : HeapKnowledge.Knowledge) (a : Nat) (aCls : List Nat) (i selfS : Nat)
    (selfSlot parWritten : Option Nat) (B : HeapKnowledge.BodyClause) :
    IndexWrites.bodyClauseForAppend K (reassign G η) Γ k a aCls i selfS selfSlot parWritten B =
      IndexWrites.bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten B := by
  have hb : IndexWrites.boundForAppend K (reassign G η) Γ k a aCls i selfS selfSlot parWritten =
      IndexWrites.boundForAppend K G Γ k a aCls i selfS selfSlot parWritten := by
    funext b
    cases b <;> simp only [IndexWrites.boundForAppend, resolveParallelAppend_reassign,
      atIndexAppendVal_reassign]
  induction B with
  | clause _ => simp only [IndexWrites.bodyClauseForAppend, hb]
  | guarded tgt tag b ih =>
    cases tgt <;> simp only [IndexWrites.bodyClauseForAppend, ih, resolveParallelAppend_reassign,
      spineDisjointFromA_reassign]
  | either A B ihA ihB => simp only [IndexWrites.bodyClauseForAppend, ihA, ihB]

theorem bodyClauseAsAtIndex_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (a i selfSlot : Nat)
    (B : HeapKnowledge.BodyClause) :
    IndexWrites.bodyClauseAsAtIndex (reassign G η) Γ k a i selfSlot B =
      IndexWrites.bodyClauseAsAtIndex G Γ k a i selfSlot B := by
  induction B with
  | clause _ => rfl
  | either _ _ _ _ => rfl
  | guarded tgt tag b ih =>
    cases tgt with
    | self _ => simp only [IndexWrites.bodyClauseAsAtIndex, ih]
    | parallel s' p' sh ep =>
      cases p' with
      | cons _ _ => rfl
      | nil =>
        cases ep with
        | cons _ _ => rfl
        | nil =>
          cases b with
          | guarded _ _ _ => rfl
          | either _ _ => rfl
          | clause _ => simp only [IndexWrites.bodyClauseAsAtIndex, spineDisjointFromA_reassign]

theorem bodyHoldsAtAppend_reassign (K : Linear.Known HeapKnowledge.Term) (Γ : List (List ι))
    (k : HeapKnowledge.Knowledge) (gs : List (Nat × HeapKnowledge.GuardTag)) (a : Nat) (aCls : List Nat)
    (i selfS : Nat) (selfSlot parWritten : Option Nat) (body : List HeapKnowledge.BodyClause) :
    IndexWrites.bodyHoldsAtAppend K (reassign G η) Γ k gs a aCls i selfS selfSlot parWritten body =
      IndexWrites.bodyHoldsAtAppend K G Γ k gs a aCls i selfS selfSlot parWritten body := by
  simp only [IndexWrites.bodyHoldsAtAppend, bodyClauseForAppend_reassign, bodyClauseAsAtIndex_reassign,
    factKeptByDenseAppend_reassign]
  rfl

theorem denseAppendAtomsCore_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (a i v : Nat) :
    IndexWrites.denseAppendAtomsCore (reassign G η) Γ k a i v = IndexWrites.denseAppendAtomsCore G Γ k a i v := by
  simp only [IndexWrites.denseAppendAtomsCore, IndexWrites.appendSelfSlot, factKeptByDenseAppend_reassign,
    bodyHoldsAtAppend_reassign, bodyClauseKeptByDenseAppend_reassign, termKeptByDenseAppend_reassign,
    spineDisjointFromA_reassign]
  rfl
theorem everyGrown_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (t : Tm) :
    PromiseCalls.everyGrown (reassign G η) Γ k t = PromiseCalls.everyGrown G Γ k t := by
  funext a
  unfold PromiseCalls.everyGrown
  split
  · rename_i s p st0 st1 body _
    rw [show PromiseCalls.growBodyKept (reassign G η) Γ k t s p (PromiseCalls.growFirst k t) none =
      PromiseCalls.growBodyKept G Γ k t s p (PromiseCalls.growFirst k t) none from
      funext (growBodyKept_reassign G η Γ k t s p (PromiseCalls.growFirst k t) none)]
    simp only [growIndexBoundKept_reassign]
    congr 2
    cases t <;> try rfl
    rename_i f r args
    cases r <;> try rfl
    cases args <;> try rfl
    rename_i x rest
    cases x <;> cases rest <;> try rfl
    dsimp only
    rw [show PromiseCalls.growBodyKept (reassign G η) Γ k (.invoke f (.var _) [.var _]) s p (PromiseCalls.growFirst k (.invoke f (.var _) [.var _])) (some _) =
      PromiseCalls.growBodyKept G Γ k (.invoke f (.var _) [.var _]) s p (PromiseCalls.growFirst k (.invoke f (.var _) [.var _])) (some _) from
      funext (growBodyKept_reassign G η Γ k _ s p _ (some _))]
    rw [show PromiseCalls.appendedBody (reassign G η) Γ k _ _ = PromiseCalls.appendedBody G Γ k _ _ from
      funext (appendedBody_reassign G η Γ k _ _)]
  · rfl

theorem appendKept_reassign (Γ : List (List ι)) (eff : CallEffects.Effect) (t : Tm) (k : HeapKnowledge.Knowledge) :
    PromiseCalls.appendKept (reassign G η) Γ eff t k = PromiseCalls.appendKept G Γ eff t k := by
  simp only [PromiseCalls.appendKept, everyGrown_reassign]
  split
  · congr 1; congr 1
    cases t <;> try rfl
    rename_i f r args
    cases r <;> try rfl
    cases args <;> try rfl
    rename_i x rest
    cases x <;> cases rest <;> try rfl
    dsimp only
    split
    · split <;> simp only [denseAppendAtomsCore_reassign]
    · rfl
  · rfl

theorem writeKept_reassign (Γ : List (List ι)) (eff : CallEffects.Effect) (t : Tm) (k : HeapKnowledge.Knowledge) :
    PromiseCalls.writeKept (reassign G η) Γ eff t k = PromiseCalls.writeKept G Γ eff t k := by
  have hev : ∀ b i x, PromiseCalls.everyParallelViewWritten (reassign G η) Γ k b i x =
      PromiseCalls.everyParallelViewWritten G Γ k b i x := by
    intro b i x; funext a
    unfold PromiseCalls.everyParallelViewWritten
    cases a.fact <;> simp only [arrayPathOf_reassign]
  unfold PromiseCalls.writeKept
  cases t <;> try rfl
  rename_i f r args
  cases args <;> try rfl
  rename_i a1 r1; cases a1 <;> cases r1 <;> try rfl
  rename_i a2 r2; cases a2 <;> cases r2 <;> try rfl
  rename_i a3 r3; cases a3 <;> cases r3 <;> try rfl
  dsimp only
  split <;> simp only [hev]

omit [DecidableEq ι] in
theorem linearAppendKept_reassign (Γ : List (List ι)) (eff : CallEffects.Effect) (t : Tm) (k : HeapKnowledge.Knowledge) :
    PromiseCalls.linearAppendKept (reassign G η) Γ eff t k = PromiseCalls.linearAppendKept G Γ eff t k := rfl

omit [DecidableEq ι] in
theorem pushElemAtoms_reassign (Γ : List (List ι)) (eff : CallEffects.Effect) (t : Tm) (k : HeapKnowledge.Knowledge) :
    PromiseCalls.pushElemAtoms (reassign G η) Γ eff t k = PromiseCalls.pushElemAtoms G Γ eff t k := rfl

theorem shallowCopyKept_reassign (Γ : List (List ι)) (eff : CallEffects.Effect) (t : Tm) (k : HeapKnowledge.Knowledge) :
    PromiseCalls.shallowCopyKept (reassign G η) Γ eff t k = PromiseCalls.shallowCopyKept G Γ eff t k := by
  unfold PromiseCalls.shallowCopyKept
  simp only [arrayPathOf_reassign]

theorem ensuresCall_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge) (e : StepEvidence ι)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    PromiseCalls.ensuresCall (reassign G η) (images.reassign η) j k e codes sums =
      PromiseCalls.ensuresCall G images j k e codes sums := by
  unfold PromiseCalls.ensuresCall
  split
  · rename_i p
    simp only [checkTree_reassign, requiresTree_reassign, stableFirst_reassign, arrayPathOf_reassign,
      effectKept_reassign, appendKept_reassign, writeKept_reassign, linearAppendKept_reassign, pushElemAtoms_reassign]
  · rfl

theorem withEnsures_reassign (stable : Nat → String → Bool) (Γ : List (List ι)) (eff : CallEffects.Effect)
    (t : Tm) (k0 k : HeapKnowledge.Knowledge) :
    PromiseCalls.withEnsures stable (reassign G η) Γ eff t k0 k =
      PromiseCalls.withEnsures stable G Γ eff t k0 k := by
  unfold PromiseCalls.withEnsures
  rw [arrayPathOf_reassign, effectKept_reassign, appendKept_reassign, writeKept_reassign, linearAppendKept_reassign,
    pushElemAtoms_reassign, shallowCopyKept_reassign]
  rfl

omit [DecidableEq ι] in
theorem grownRegions_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (t : Tm) :
    IndexWrites.grownRegions (reassign G η) Γ k t = IndexWrites.grownRegions G Γ k t := rfl

theorem ensuringCalls_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.steps (reassign G η) (images.reassign η)).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls.run
        j k e codes sums).value =
      ((Checker.steps G images).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls.run
        j k e codes sums).value := by
  simp only [Checker.ensuringCalls, ensuresCall_reassign, stableFirst_reassign]
  split
  · simp only [CheckResult.map, grownRegions_reassign, withEnsures_reassign]
    rw [elementCalls_value_reassign]
  · exact elementCalls_value_reassign G η images j k e codes sums

theorem negatingSlots_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.steps (reassign G η) (images.reassign η)).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls.negatingSlots.run
        j k e codes sums).value =
      ((Checker.steps G images).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls.negatingSlots.run
        j k e codes sums).value := by
  simp only [Checker.negatingSlots]
  split
  · simp only [CheckResult.map]
    rw [ensuringCalls_value_reassign]
  · exact ensuringCalls_value_reassign G η images j k e codes sums

theorem indexing_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.steps (reassign G η) (images.reassign η)).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls.negatingSlots.indexing.run
        j k e codes sums).value =
      ((Checker.steps G images).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls.negatingSlots.indexing.run
        j k e codes sums).value := by
  simp only [Checker.indexing, Checker.emptyArrays, CheckResult.map]
  rw [negatingSlots_value_reassign]
  rfl

theorem boundedWriteCheck_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge) (a i v : Nat)
    (p : SubtypeChoices ι) :
    IndexWrites.boundedWriteCheck (reassign G η) (images.reassign η) j k a i v p =
      IndexWrites.boundedWriteCheck G images j k a i v p := by
  unfold IndexWrites.boundedWriteCheck
  simp only [check_reassign]
  rfl

theorem boundedReadCheck_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge) (a i : Nat)
    (p : SubtypeChoices ι) :
    IndexWrites.boundedReadCheck (reassign G η) (images.reassign η) j k a i p =
      IndexWrites.boundedReadCheck G images j k a i p := by
  unfold IndexWrites.boundedReadCheck
  simp only [check_reassign]
  rfl

theorem keepsLengths_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge) (a i : Nat) :
    IndexWrites.keepsLengths (reassign G η) j k a i = IndexWrites.keepsLengths G j k a i := rfl

theorem keepsDenseSpine_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge) (a i : Nat) :
    IndexWrites.keepsDenseSpine (reassign G η) j k a i = IndexWrites.keepsDenseSpine G j k a i := rfl

theorem writeFrameAtoms_reassign (Γ : List (List ι)) (stable : Nat → String → Bool)
    (k : HeapKnowledge.Knowledge) (a : Nat) (dense : Bool) :
    IndexWrites.writeFrameAtoms (reassign G η) Γ stable k a dense =
      IndexWrites.writeFrameAtoms G Γ stable k a dense := by
  unfold IndexWrites.writeFrameAtoms
  rw [arrayPathOf_reassign, typeSpineQuery_reassign]

theorem writeFrameLinks_reassign (Γ : List (List ι)) (stable : Nat → String → Bool)
    (k : HeapKnowledge.Knowledge) (a : Nat) (dense : Bool) :
    IndexWrites.writeFrameLinks (reassign G η) Γ stable k a dense =
      IndexWrites.writeFrameLinks G Γ stable k a dense := by
  unfold IndexWrites.writeFrameLinks
  rw [arrayPathOf_reassign, typeSpineQuery_reassign]

omit [DecidableEq ι] in
theorem writeAtoms_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (a : Nat) :
    IndexWrites.writeAtoms (reassign G η) Γ k a = IndexWrites.writeAtoms G Γ k a := rfl

theorem growOutput_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge) :
    IndexWrites.growOutput (reassign G η) j k = IndexWrites.growOutput G j k := rfl

theorem atLengthAtoms_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge) (a i : Nat) :
    IndexWrites.atLengthAtoms (reassign G η) j k a i = IndexWrites.atLengthAtoms G j k a i := rfl

theorem denseAppendAtoms_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (a i v : Nat) :
    IndexWrites.denseAppendAtoms (reassign G η) Γ k a i v = IndexWrites.denseAppendAtoms G Γ k a i v := by
  simp only [IndexWrites.denseAppendAtoms, denseAppendAtomsCore_reassign]
  rfl

theorem overwriteAtoms_reassign (Γ : List (List ι)) (k : HeapKnowledge.Knowledge) (a i v : Nat) :
    IndexWrites.overwriteAtoms (reassign G η) Γ k a i v =
      IndexWrites.overwriteAtoms G Γ k a i v := by
  simp only [IndexWrites.overwriteAtoms, viewPathOf_reassign, nonNumberSlot_reassign]
  rfl

theorem boundedWrites_value_reassign (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (e : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ((Checker.steps (reassign G η) (images.reassign η)).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls.negatingSlots.indexing.boundedWrites.run
        j k e codes sums).value =
      ((Checker.steps G images).keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls.negatingSlots.indexing.boundedWrites.run
        j k e codes sums).value := by
  simp only [Checker.boundedWrites]
  split
  · rw [boundedWriteCheck_reassign, keepsLengths_reassign, keepsDenseSpine_reassign, writeAtoms_reassign,
      growOutput_reassign, stableFirst_reassign, writeFrameAtoms_reassign, writeFrameLinks_reassign,
      atLengthAtoms_reassign, overwriteAtoms_reassign, denseAppendAtoms_reassign, valuesAt_reassign]
  · rw [boundedReadCheck_reassign]
  · simp only [CheckResult.map]
    rw [indexing_value_reassign, growOutput_reassign]

theorem checkNode_reassign (Rty : ControlFlow.Goal ι) (P : Program) (C : ControlFlow.Certificate ι) (node : Node)
    (c : NodeEvidence ι) (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := []) :
    checkNodeUsing (sums := sums) (reassign G η) (images.reassign η) Rty P C node c codes =
      checkNodeUsing (sums := sums) G images Rty P C node c codes := by
  simp only [checkNodeUsing_eq, Checker.ordinary, Checker.keepingStable, CheckResult.map,
    withStable_reassign, checkHandler_reassign, boundedWrites_value_reassign, checkTarget_reassign,
    checkBranchTarget_reassign, checkYields_reassign, checkReturn_reassign]
  rfl

theorem checkGraph_reassign (Rty : ControlFlow.Goal ι) (P : Program) (C : ControlFlow.Certificate ι)
    (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := []) :
    checkGraphUsing (sums := sums) (reassign G η) (images.reassign η) Rty P C codes =
      checkGraphUsing (sums := sums) G images Rty P C codes := by
  simp only [checkGraphUsing_eq, checkNode_reassign]

theorem checkEntry_reassign (Rty : ControlFlow.Goal ι) (P : Program) (C : ControlFlow.Certificate ι) (start : Nat)
    (inputs : List (List ι)) (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := [])
    (entrySeparation : HeapSeparation.Separation := {}) (entryIndices : List HeapKnowledge.IndexAtom := []) :
    checkEntryUsing (sums := sums) (entrySeparation := entrySeparation) (entryIndices := entryIndices)
        (reassign G η) (images.reassign η) Rty P C start inputs codes =
      checkEntryUsing (sums := sums) (entrySeparation := entrySeparation) (entryIndices := entryIndices)
        G images Rty P C start inputs codes := by
  simp only [checkEntryUsing_eq, checkGraph_reassign, entryKnows_reassign]

end Verification.Parametricity
