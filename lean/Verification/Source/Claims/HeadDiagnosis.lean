module

public import Verification.Source.Claims.Json
import all Verification.Source.Claims.Json
public import Verification.Programs.SinglePassDiagnosis

@[expose] public section

/-! # A member's lacking loop-head proposals, in one walk

The proposals a member's main graph states at its loop heads that some
edge into their head lacks: the diagnosing walk (`SinglePass.lackingFacts`)
over the member's graph at the arguments `FilePlans.passMember` gives its
main run, each found left out of its head as the walk goes. Its result
only chooses the candidates of the member's next run; that run is the
pass's, and decides. -/
namespace Verification.SourceClaimJson
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore

def outcomeIsAccepted {ι : Type} : SinglePass.Outcome ι → Bool
  | .accepted => true
  | _ => false

def anyCodeFailed {ι α : Type} (runs : List (CodeRun ι α)) : Bool :=
  runs.any fun c => !outcomeIsAccepted c.outcome

def lackingMain (f : FilePlans) (fuel i : Nat) («given» : Option (Std.HashMap String Json))
    (droppable : Nat → List HeapKnowledge.Candidate) (layer : Option SinglePass.PassLayer)
    (name : String)
    (r : SourceRequest (EquationStore.Checked f.F.equations f.F.primitive)
      (EquationStore.CheckedLabel f.F.equations f.F.primitive))
    (pool : List (Ty (EquationStore.CheckedLabel f.F.equations f.F.primitive)))
    (known : List (ProgramCertificates.Evidence (EquationStore.CheckedLabel f.F.equations f.F.primitive)))
    (table : List (CodeEntry (EquationStore.CheckedLabel f.F.equations f.F.primitive)))
    (sumsAnswers : CertificateProducer.Answered (StoreView.graph f.F.store))
    (framed : List (Nat × List Confinement.FrameSpec))
    (allowPoly : Bool := false) :
    List (Nat × SinglePass.LeftOut) :=
  let G : NormalGraph (EquationStore.CheckedLabel f.F.equations f.F.primitive) := StoreView.graph f.F.store
  let I : PositiveCertificates.InstanceImageCheck G := StoreView.images f.F.store
  let bounded := !(r.footprint == .top && !r.onThrow && !r.fresh) &&
    !(!r.fresh && r.program.all fun n => Purity.pureTerm n.expression)
  let bound := if bounded then some (RunBound.ofRequest r.footprint r.onThrow r.fresh) else none
  let line := given.bind fun m => m.get? (f.fr.unitId i)
  let main : GivenHeads _ := match line with
    | some l => match (l.getObjVal? "graph").bind (GivenHeads.fromJson r.program.length) with
      | Except.ok g => g
      | Except.error _ => {}
    | none => {}
  let regional := r.regional.map fun (Φ, regions) =>
    let (names, heads) := match line.bind fun l => (l.getObjVal? "regional").toOption with
      | some j => (regionalFromJson r.program.length j).toOption.getD ([], #[])
      | none => ([], #[])
    ({ Φ, regions, exc := r.stated.any (·.onThrow), names, heads } : SinglePass.Regional)
  let givenFresh := proposeFreshHeads G r.program r.claims r.start
  SinglePass.runRecorded "diagnose" (if regional.isSome then "regions" else "direct")
    (runDigests r line "main" (boundText bound regional)) (fun _ => 0) fun _ =>
  SinglePass.lackingFacts G I droppable true pool fuel r.program r.claims r.start r.inputs r.goal r.assertions r.cuts
    r.candidates r.entryIndices [] known (GraphCode.admits table) r.aliases
    (SinglePass.PassChecker.ofLayer layer name r.inputs.length (layerSites r.program r.claims r.sourceMap)) sumsAnswers bound
    main.implies main.args r.ensures main.inputs r.entrySeparation regional framed givenFresh allowPoly

/-- **Member `i`'s lacking proposals**, by head (facts, or one of the
head's implications, `SinglePass.LeftOut`): the main graph's diagnosing
walk (`SinglePass.lackingFacts`) at the arguments of `passMember`'s main
run, `droppable` the facts at a head that may be left out; none where the
member has no main run (a qualified body, a code request not accepted, a
request refused before its run). -/
def FilePlans.lackingAt (f : FilePlans) (fuel : Nat) (i : Nat) («given» : Option (Std.HashMap String Json))
    (droppable : Nat → List HeapKnowledge.Candidate) (layer : Option SinglePass.PassLayer := none) :
    List (Nat × SinglePass.LeftOut) :=
  let G : NormalGraph (EquationStore.CheckedLabel f.F.equations f.F.primitive) := StoreView.graph f.F.store
  let I : PositiveCertificates.InstanceImageCheck G := StoreView.images f.F.store
  let answers : CertificateProducer.Answered G := {}
  match f.plans[i]? with
  | some (.ok (.graph name _ r)) =>
    if r.qualification.isSome then [] else
    let labels := r.searchLabels
    match ExpressionClaims.produceUsing G I labels (StoreView.valid r.types)
        (StoreView.projection r.types) fuel r.obligations { answers with summaries := #[], summaryAnswers := {} } with
    | .error _ => []
    | .ok (e, next) =>
    let (rendered, next) := ExpressionClaims.renderKnownUsing G I labels (StoreView.valid r.types) r.nodePlans next
    let vocabBase := CertificateProducer.vocabularyBase G labels
    let pool := CertificateProducer.vocabularyFrom vocabBase r.claims r.inputs
    let line := given.bind fun m => m.get? (f.fr.unitId i)
    -- The code requests in order, as `passMember` passes them; the main
    -- graph's walk over the table of those accepted.
    let codeStep := fun (table : List (CodeEntry _)) (sumsAnswers : CertificateProducer.Answered G)
        ((q, ci) : CodeRequest _ × Nat) =>
      let refuse := fun (o : SinglePass.Outcome _) => ({ index := ci, outcome := o, answers := sumsAnswers, line := "" } : CodeRun _ _)
      let hints := (r.codeHints[ci]?).getD {}
      let rq := q.asRequest r.toRequest
      let eff := q.entry.row.effect
      let conditions := ProgramTyping.codeConditions q.entry
      if !conditions then refuse (.refused "its signature")
      else if !RequestJson.asyncAdmits q.async eff then refuse (.refused "an async footprint")
      else
      let codeBound := ProgramTyping.codeBound q.entry
      let codePool := CertificateProducer.vocabularyFrom vocabBase rq.claims rq.inputs
      let codeGiven : GivenHeads _ := codeGivenAt (f.fr.unitId i) given rq.program.length ci
      let (o, _, a, _) := SinglePass.runRecorded "code" "direct"
          (runDigests r line s!"code {ci}" (boundText codeBound none)) (fun x => x.2.1.visited) fun _ =>
        SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs q.entry.goal hints.requirements
        hints.cuts hints.candidates rq.entryIndices [] (e ++ rendered) (GraphCode.admits table) r.aliases
        .ordinary sumsAnswers #[] 1000000000 codeBound codeGiven.implies codeGiven.args
      ({ index := ci, outcome := o.asRefusal, answers := a, line := "" } : CodeRun _ _)
    let (codeRuns, table, sumsAnswers) := codesInOrder (·.1.entry) codeStep [] next r.codes.zipIdx
    if anyCodeFailed codeRuns then [] else
    if isPolyUnit G r then
      let nParams := r.inputs.length - r.siblings.length
      let (gPoly, confPoly) := PolyCalls.proposePolyGoal G r.program r.claims r.start
        r.poly (!r.receiver) r.confinedEntry r.publicEntry [] none nParams
      lackingMain f fuel i given droppable layer name r pool (e ++ rendered) table sumsAnswers
        (SinglePass.combinedFramed confPoly (some gPoly)) true
    else
      lackingMain f fuel i given droppable layer name r pool (e ++ rendered) table sumsAnswers
        (((proposeConfinement (f.fr.isInitialization i) G r.program r.claims r.start [] r.publicEntry (r.effectSpec.isSome && r.publicEntry.isSome) (if r.preservesPublic then some (r.inputs.length - r.siblings.length) else none) r.confinedEntry.modOwned).map (·.framedFull)).getD [])
  | _ => []

/-- `lackingAt` at `layer := none` reusing a precomputed `MemberPrep`. -/
def FilePlans.lackingAtPrepared (f : FilePlans) (fuel : Nat) (i : Nat)
    («given» : Option (Std.HashMap String Json))
    (droppable : Nat → List HeapKnowledge.Candidate) (prep : MemberPrep f.F) :
    List (Nat × SinglePass.LeftOut) :=
  match f.plans[i]? with
  | some (.ok (.graph name _ r)) =>
    if r.qualification.isSome then [] else
    if anyCodeFailed prep.codeRuns then [] else
    lackingMain f fuel i given droppable none name r prep.pool (prep.e ++ prep.rendered) prep.table prep.sumsAnswers
      ((prep.confinement.map (·.framedFull)).getD [])
  | _ => []

private theorem codesInOrder_outcome_eq {κ ε ι α : Type} {entry : κ → ε}
    {step₁ step₂ : List ε → α → κ → CodeRun ι α}
    (hstep : ∀ t a q,
      let c₁ := step₁ t a q; let c₂ := step₂ t a q
      outcomeIsAccepted c₁.outcome = outcomeIsAccepted c₂.outcome ∧
      (outcomeIsAccepted c₁.outcome = true → c₁.answers = c₂.answers)) :
    ∀ t a qs,
      let r₁ := codesInOrder entry step₁ t a qs
      let r₂ := codesInOrder entry step₂ t a qs
      anyCodeFailed r₁.1 = anyCodeFailed r₂.1 ∧
      (anyCodeFailed r₁.1 = false → r₁.2 = r₂.2)
  | t, a, [] => ⟨rfl, fun _ => rfl⟩
  | t, a, q :: qs => by
    simp only [codesInOrder, anyCodeFailed]
    have ⟨ho, ha⟩ := hstep t a q
    cases hc₁ : (step₁ t a q).outcome <;> cases hc₂ : (step₂ t a q).outcome <;>
      simp only [hc₁, hc₂, outcomeIsAccepted] at ho ha
    · have ha' := ha trivial
      rw [ha']
      have ih := codesInOrder_outcome_eq (entry := entry) hstep (t ++ [entry q]) (step₂ t a q).answers qs
      simp only [anyCodeFailed] at ih
      refine ⟨by simpa [hc₁, hc₂, outcomeIsAccepted] using ih.1, fun h => ?_⟩
      have h' : (codesInOrder entry step₁ (t ++ [entry q]) (step₂ t a q).answers qs).1.any
          (fun c => !outcomeIsAccepted c.outcome) = false := by
        simpa [hc₁, outcomeIsAccepted] using h
      exact Prod.ext (congrArg Prod.fst (ih.2 h')) (congrArg Prod.snd (ih.2 h'))
    all_goals first
      | exact absurd ho (by decide)
      | exact ⟨by simp [hc₁, hc₂, outcomeIsAccepted], fun h => by simp [hc₁, outcomeIsAccepted] at h⟩

private theorem if_eq_of_outcome {ι α β γ : Type} {r₁ r₂ : List (CodeRun ι α) × β × α} {d : γ}
    (k : β → α → γ)
    (h : anyCodeFailed r₁.1 = anyCodeFailed r₂.1 ∧ (anyCodeFailed r₁.1 = false → r₁.2 = r₂.2)) :
    (if anyCodeFailed r₁.1 then d else k r₁.2.1 r₁.2.2) =
    (if anyCodeFailed r₂.1 then d else k r₂.2.1 r₂.2.2) := by
  rw [h.1]
  split
  · rfl
  · rename_i hf
    have heq := h.2 (by simpa [h.1] using hf)
    rw [congrArg Prod.fst heq, congrArg Prod.snd heq]

theorem lackingAtPrepared_eq {f g : FilePlans} {fuel i : Nat}
    {given₀ gv : Option (Std.HashMap String Json)} {droppable : Nat → List HeapKnowledge.Candidate}
    {prep : MemberPrep f.F} (hF : g.F = f.F)
    (hprep : f.prepareMember fuel i given₀ = some prep)
    (hsame : SameMemberPrep f g i)
    (hcodes : codesOfLine (f.fr.unitId i) gv = codesOfLine (f.fr.unitId i) given₀) :
    g.lackingAtPrepared fuel i gv droppable (hF ▸ prep) =
      g.lackingAt fuel i gv droppable none := by
  rcases f with ⟨pf, frf, Ff, plansf, slotsf, prf, pdf⟩
  rcases g with ⟨pg, frg, Fg, plansg, slotsg, prg, pdg⟩
  dsimp only at hF
  subst hF
  obtain ⟨_, hfr, n₁, p₁, r₁, r₂, hf, hg, hr⟩ := hsame
  dsimp only at hfr hf hg hprep hcodes ⊢
  subst hfr
  have hsl : r₂.searchLabels = r₁.searchLabels := by rw [hr]; exact searchLabels_with_candidates r₁ r₂.candidates
  have hch : r₂.codeHints = r₁.codeHints := by rw [hr]; exact codeHints_with_candidates r₁ r₂.candidates
  have hal : r₂.aliases = r₁.aliases := by rw [hr]; exact aliases_with_candidates r₁ r₂.candidates
  generalize r₂.candidates = cs at hr
  unfold FilePlans.prepareMember at hprep
  dsimp only at hprep
  rw [hf] at hprep
  dsimp only [SinglePass.timedKind] at hprep
  by_cases h1 : (!(RequestJson.asyncEffects r₁.async r₁.footprint && (!r₁.async || !r₁.fresh) &&
      RequestJson.statedWithin r₁.async r₁.footprint r₁.onThrow r₁.fresh r₁.stated)) = true
  · rw [ite_eq_left h1] at hprep; cases hprep
  rw [ite_eq_right h1] at hprep
  by_cases h2 : ((!(r₁.footprint == .top && !r₁.onThrow && !r₁.fresh) &&
      !(!r₁.fresh && r₁.program.all fun n => Purity.pureTerm n.expression)) &&
      !(r₁.footprint != .top || r₁.fresh)) = true
  · rw [ite_eq_left h2] at hprep; cases hprep
  rw [ite_eq_right h2] at hprep
  by_cases h3 : (!r₁.ensures.isEmpty && r₁.qualification.isSome) = true
  · rw [ite_eq_left h3] at hprep; cases hprep
  rw [ite_eq_right h3] at hprep
  by_cases h4 : r₁.qualification.isSome = true
  · rw [ite_eq_left h4] at hprep; cases hprep
  rw [ite_eq_right h4] at hprep
  by_cases h5 : isPolyUnit (StoreView.graph Fg.store) r₁ = true
  · rw [ite_eq_left h5] at hprep; cases hprep
  rw [ite_eq_right h5] at hprep
  cases he : ExpressionClaims.produceUsing (StoreView.graph Fg.store) (StoreView.images Fg.store)
      r₁.searchLabels (StoreView.valid r₁.types) (StoreView.projection r₁.types) fuel r₁.obligations
      { summaries := #[], summaryAnswers := {} } with
  | error _ => rw [he] at hprep; cases hprep
  | ok en =>
    rw [he] at hprep
    simp only [SinglePass.runRecorded] at hprep
    have hprepEq := Option.some.inj hprep
    have hpe := congrArg MemberPrep.e hprepEq
    have hpr := congrArg MemberPrep.rendered hprepEq
    have hpp := congrArg MemberPrep.pool hprepEq
    have hpc := congrArg MemberPrep.confinement hprepEq
    have hpcr := congrArg MemberPrep.codeRuns hprepEq
    have hpt := congrArg MemberPrep.table hprepEq
    have hps := congrArg MemberPrep.sumsAnswers hprepEq
    dsimp only at hpe hpr hpp hpc hpcr hpt hps
    have hq : r₁.qualification = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hx => h4 (by simp [hx])
    have hnp : isPolyUnit (StoreView.graph Fg.store) { r₁ with qualification := none, candidates := cs } = false := by
      have : isPolyUnit (StoreView.graph Fg.store) { r₁ with qualification := none, candidates := cs } =
          isPolyUnit (StoreView.graph Fg.store) r₁ := by rfl
      rw [this]; exact Bool.eq_false_iff.mpr h5
    unfold FilePlans.lackingAtPrepared FilePlans.lackingAt
    dsimp only
    rw [hg]
    simp only [hsl, hch, hal]
    rw [hr]
    simp only [hq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, he, SinglePass.runRecorded]
    rw [← hpe, ← hpr, ← hpp, ← hpc]
    simp only [hnp, Bool.false_eq_true, ↓reduceIte]
    apply if_eq_of_outcome (r₁ := (prep.codeRuns, prep.table, prep.sumsAnswers))
      (fun table sumsAnswers =>
        lackingMain ⟨pg, frg, Fg, plansg, slotsg, prg, pdg⟩ fuel i gv droppable none n₁
          { r₁ with qualification := none, candidates := cs }
          (CertificateProducer.vocabulary (StoreView.graph Fg.store) r₁.searchLabels r₁.claims r₁.inputs)
          (en.1 ++ (ExpressionClaims.renderKnownUsing (StoreView.graph Fg.store) (StoreView.images Fg.store)
            r₁.searchLabels (StoreView.valid r₁.types) r₁.nodePlans en.2).1)
          table sumsAnswers
          (((proposeConfinement (frg.isInitialization i) (StoreView.graph Fg.store) r₁.program r₁.claims r₁.start [] r₁.publicEntry (r₁.effectSpec.isSome && r₁.publicEntry.isSome) (if r₁.preservesPublic then some (r₁.inputs.length - r₁.siblings.length) else none) r₁.confinedEntry.modOwned).map (·.framedFull)).getD []))
    dsimp only
    rw [← hpcr, ← hpt, ← hps]
    apply codesInOrder_outcome_eq
    intro table sumsAnswers qc
    rcases qc with ⟨q, ci⟩
    dsimp only
    split
    · exact ⟨rfl, fun h => by cases h⟩
    · split
      · exact ⟨rfl, fun h => by cases h⟩
      · rw [codeGivenAt_eq hcodes]
        cases ho : (SinglePass.run (StoreView.graph Fg.store) (StoreView.images Fg.store) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1.asRefusal <;>
          simp [outcomeIsAccepted]

end Verification.SourceClaimJson
