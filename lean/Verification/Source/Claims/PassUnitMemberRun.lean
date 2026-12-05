module

public import Verification.Source.Claims.PassUnitWrapper
import all Verification.Source.Claims.PassUnitWrapper
import all Verification.Source.Claims.Json

@[expose] public section

/-! # The single pass's unit theorem: what an accepted member run establishes

`passMember_sound` proves `PassMemberSound`: where `FilePlans.passMember`,
returns a run whose outcome is acceptance, the member is `MemberAccepted`,
at every value of every argument, the observation asked included. The proof follows the function's own steps: the
plan through `certify`, the request's own conditions, the qualified run or
each code request's run in order (`codesInOrder_accepted`) and the main
graph's route (direct, the regional fallback, the fallback then the stated
regions), each step's refusals excluded by the outcome.
docs/SINGLE-PASS-THEOREM.md, section 3. -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore


/-- A pure `Except` value is the value it returns. -/
theorem except_pure_ok {ε α : Type} {a b : α} (h : (pure a : Except ε α) = .ok b) : b = a := by
  cases h; rfl

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- **The codes in order, every run accepted** (proved): where each step
the wrapper takes is `CodeRunAccepted` when its outcome is acceptance,
`codesInOrder` returning only accepted runs threads `CodesAccepted` and
returns the table extended by every code's entry. -/
theorem codesInOrder_accepted {G : NormalGraph ι} {I : PositiveCertificates.InstanceImageCheck G}
    (r : SourceRequest σ ι)
    (step : List (CodeEntry ι) → CertificateProducer.Answered G → CodeRequest ι × Nat →
      CodeRun ι (CertificateProducer.Answered G))
    (hstep : ∀ table a x, (step table a x).outcome = .accepted →
      CodeRunAccepted G I r table x.1 x.2 a (step table a x).answers) :
    ∀ (qs : List (CodeRequest ι × Nat)) table a runs t a',
      codesInOrder (·.1.entry) step table a qs = (runs, t, a') → (∀ c ∈ runs, c.outcome = .accepted) →
      CodesAccepted G I r table qs a a' ∧ t = table ++ qs.map (·.1.entry) := by
  intro qs
  induction qs with
  | nil =>
    intro table a runs t a' h _
    simp only [codesInOrder, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨rfl, by simp⟩
  | cons x rest ih =>
    intro table a runs t a' h hall
    obtain ⟨q, ci⟩ := x
    unfold codesInOrder at h
    generalize hc : step table a (q, ci) = c at h
    cases ho : c.outcome with
    | accepted =>
      simp only [ho] at h
      generalize hrec : codesInOrder (·.1.entry) step (table ++ [q.entry]) c.answers rest = R at h
      obtain ⟨cs, t', a''⟩ := R
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hca, ht⟩ := ih _ _ _ _ _ hrec (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
      refine ⟨⟨c.answers, ?_, hca⟩, by simp [ht]⟩
      have := hstep table a (q, ci) (by rw [hc]; exact ho)
      rwa [hc] at this
    | _ =>
      simp only [ho, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      have := hall c (List.mem_singleton_self c)
      rw [ho] at this; cases this

theorem codesInOrderPoly_accepted {G : NormalGraph ι} {I : PositiveCertificates.InstanceImageCheck G}
    (r : SourceRequest σ ι)
    (canSkip mustSkip : CodeRequest ι × Nat → Bool)
    (skipRun : CodeRequest ι × Nat → CertificateProducer.Answered G → CodeRun ι (CertificateProducer.Answered G))
    (step : List (CodeEntry ι) → CertificateProducer.Answered G → CodeRequest ι × Nat →
      CodeRun ι (CertificateProducer.Answered G))
    (hstep : ∀ table a x, (step table a x).outcome = .accepted →
      CodeRunAccepted G I r table x.1 x.2 a (step table a x).answers) :
    ∀ (qs : List (CodeRequest ι × Nat)) table a runs t acc a',
      codesInOrderPoly (·.1.entry) canSkip mustSkip skipRun step table a qs = (runs, t, acc, a') →
      (∀ c ∈ runs, c.outcome = .accepted) →
      CodesAccepted G I r table acc a a' ∧ t = table ++ acc.map (·.1.entry) ∧
      ∀ p ∈ qs, p ∈ acc ∨ canSkip p = true := by
  intro qs
  induction qs with
  | nil =>
    intro table a runs t acc a' h _
    simp only [codesInOrderPoly, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, by simp, fun _ hp => nomatch hp⟩
  | cons x rest ih =>
    intro table a runs t acc a' h hall
    obtain ⟨q, ci⟩ := x
    unfold codesInOrderPoly at h
    by_cases hms : (mustSkip (q, ci) && canSkip (q, ci)) = true
    · simp only [hms, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hms
      generalize hrec : codesInOrderPoly (·.1.entry) canSkip mustSkip skipRun step table a rest = R at h
      obtain ⟨cs, t', acc', a''⟩ := R
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨hca, ht, hcov⟩ := ih _ _ _ _ _ _ hrec (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
      refine ⟨hca, ht, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr hms.2
      · exact hcov p hp
    · have hms' : (mustSkip (q, ci) && canSkip (q, ci)) = false := Bool.eq_false_iff.mpr hms
      simp only [hms', Bool.false_eq_true, ↓reduceIte] at h
      generalize hc : step table a (q, ci) = c at h
      cases ho : c.outcome with
      | accepted =>
        simp only [ho] at h
        generalize hrec : codesInOrderPoly (·.1.entry) canSkip mustSkip skipRun step (table ++ [q.entry]) c.answers rest = R at h
        obtain ⟨cs, t', acc', a''⟩ := R
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hca, ht, hcov⟩ := ih _ _ _ _ _ _ hrec (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
        refine ⟨⟨c.answers, ?_, hca⟩, by simp [ht], fun p hp => ?_⟩
        · have := hstep table a (q, ci) (by rw [hc]; exact ho)
          rwa [hc] at this
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact .inl (List.mem_cons_self ..)
          · exact (hcov p hp).imp_left (List.mem_cons_of_mem _)
      | _ =>
        simp only [ho] at h
        by_cases hcs : canSkip (q, ci) = true
        · simp only [hcs, ↓reduceIte] at h
          generalize hrec : codesInOrderPoly (·.1.entry) canSkip mustSkip skipRun step table a rest = R at h
          obtain ⟨cs, t', acc', a''⟩ := R
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨hca, ht, hcov⟩ := ih _ _ _ _ _ _ hrec (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
          refine ⟨hca, ht, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact .inr hcs
          · exact hcov p hp
        · have hcs' : canSkip (q, ci) = false := Bool.eq_false_iff.mpr hcs
          simp only [hcs', Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨rfl, -, -, -⟩ := h
          have := hall c (List.mem_singleton_self c)
          rw [ho] at this; cases this
end

/-- The read summaries' check this proof names is the wrapper's. -/
theorem summariesChecked_eq {σ ι : Type} [Labels ι] [StoreView σ ι] (r : SourceRequest σ ι)
    (s : List (ProgramCertificates.ReadSummary ι)) :
    summariesChecked r s = SourceClaimJson.summariesChecked r s := by rfl

/-- A run's outcome read as a refusal is acceptance only where the run
accepted. -/
theorem asRefusal_accepted {ι : Type} {o : SinglePass.Outcome ι} (h : o.asRefusal = .accepted) :
    o = .accepted := by
  cases o <;> simp_all [SinglePass.Outcome.asRefusal]

private theorem ite_eq_left_of {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_iff.mpr fun hc => absurd h hc

private theorem ite_eq_right_of {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right_iff.mpr fun hc => absurd hc h

private theorem checkPolyCodeOne_accepted {σ ι : Type} [Labels ι] [StoreView σ ι]
    {G : NormalGraph ι} {I : PositiveCertificates.InstanceImageCheck G}
    (r : SourceRequest σ ι) (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι)) (codes : CodeEntry ι → Bool)
    (a : CertificateProducer.Answered G)
    (x : CodeRequest ι × Nat × PolyCalls.PolyCodeKind × List HeapKnowledge.IndexAtom)
    {pce? : Option (PolyCalls.PolyCodeEntry ι)} {a' : CertificateProducer.Answered G}
    (h : SourceClaimJson.checkPolyCodeOne G I r vocabBase fuel knownEv codes a x = (pce?, a')) :
    match pce? with
    | none => a' = a
    | some pce => PolyCodeRunAccepted G I codes pce a a' := by
  obtain ⟨q, ci, kind, entryFacts⟩ := x
  unfold SourceClaimJson.checkPolyCodeOne at h
  dsimp only at h
  split at h
  · cases h; rfl
  rename_i hpre0
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq,
    Option.isNone_iff_eq_none, List.isEmpty_iff] at hpre0
  obtain ⟨⟨⟨hsp, harity⟩, hpre⟩, hprom⟩ := hpre0
  cases kind with
  | closed codeSpec =>
    dsimp only at h
    let rq := q.asRequest r.toRequest
    let hints := (r.codeHints[ci]?).getD {}
    let codePool := CertificateProducer.vocabularyFrom vocabBase rq.claims rq.inputs
    let table := EffectSpecCheck.proposeTable G rq.program rq.claims rq.start codeSpec
    let specG : EffectSpecCheck.Goal := { spec := codeSpec, onThrow := false, freshRegion := false, table := table }
    let conf := LocalConfinement.propose G rq.program rq.claims rq.start none
    let fr' := if conf.modHolders.isNone then conf.framedFull else []
    let conf' := if conf.modHolders.isNone then some conf else none
    have hpair_eq : (if conf.modHolders.isNone then (conf.framedFull, some conf) else ([], none)) = (fr', conf') := by
      dsimp only [fr', conf']; cases conf.modHolders <;> rfl
    change (let (fr'', conf'') := if conf.modHolders.isNone then (conf.framedFull, some conf) else ([], none)
      let (o, _, a₁, _) := SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs
        q.entry.goal hints.requirements hints.cuts hints.candidates (rq.entryIndices ++ entryFacts) [] knownEv
        codes r.aliases .ordinary a #[] 1000000000 none #[] #[] [] #[] {} none false false none false
        fr'' conf'' #[] (some specG)
      match o with
      | .accepted => (some { entry := q.entry, kind := .closed codeSpec, entryFacts := entryFacts }, a₁)
      | _ => (none, a)) = (pce?, a') at h
    rw [hpair_eq] at h
    dsimp only at h
    generalize hrun : SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs
      q.entry.goal hints.requirements hints.cuts hints.candidates (rq.entryIndices ++ entryFacts) [] knownEv
      codes r.aliases .ordinary a #[] 1000000000 none #[] #[] [] #[] {} none false false none false
      fr' conf' #[] (some specG) = runRes at h
    obtain ⟨o, cnt, a₁, tr⟩ := runRes
    cases o with
    | accepted =>
      cases h
      have hpub : Verification.TolerantFrames.Target.publicEntryOf conf' = none := by
        dsimp only [conf', Verification.TolerantFrames.Target.publicEntryOf]
        cases hmh : conf.modHolders <;> simp [hmh]
      have hfr_or : conf'.isSome ∨ fr' = [] := by
        dsimp only [conf', fr']
        cases conf.modHolders <;> simp
      refine PolyCodeRunAccepted.closed codeSpec
        { pool := codePool, fuel, P := rq.program, claims := rq.claims, start := rq.start, inputs := rq.inputs,
          goal := q.entry.goal, assertions := hints.requirements, cuts := hints.cuts, candidates := hints.candidates,
          entryIndices := rq.entryIndices ++ entryFacts, suggestions := [], known := knownEv, codes := codes,
          aliases := r.aliases, passChecker := .ordinary, answers := a, reference := #[], debugNode := 1000000000,
          bound := none, givenImplies := #[], givenArgs := #[], ensures := [], givenInputs := #[],
          entrySeparation := {}, observe := none, tracing := false, observeEntry := false, regional := none,
          framed := fr', confinement := conf', givenFresh := #[], effectSpec := some specG }
        hsp harity hpre hprom rfl rfl rfl (by simp [rq, CodeRequest.asRequest, hsp]) rfl (by simp [rq, CodeRequest.asRequest]) rfl rfl rfl rfl rfl rfl rfl rfl hpub rfl
        ⟨⟨cnt, tr, ?_⟩, hfr_or, rfl⟩
      unfold RunCall.result
      exact hrun
    | _ => cases h; rfl
  | wrapper extra capCbIdx codeBound capNonEscaping =>
    dsimp only at h
    split at h
    · cases h; rfl
    rename_i hcap
    have hcapLt : capCbIdx < q.entry.captures.length := by
      simpa [Bool.not_eq_true, decide_eq_true_eq] using hcap
    let rq := q.asRequest r.toRequest
    let hints := (r.codeHints[ci]?).getD {}
    let codePool := CertificateProducer.vocabularyFrom vocabBase rq.claims rq.inputs
    let peW : CallEffects.PolyEffect :=
      { own := extra, bounds := [codeBound], callbacks := [{ param := 0, effectVar := 0, nonEscaping := capNonEscaping }] }
    generalize hpair : PolyCalls.proposePolyGoal G rq.program rq.claims rq.start (some peW) false {} none []
      (some [(0, 1 + q.entry.arity + capCbIdx)]) (1 + q.entry.arity) = pair at h
    obtain ⟨gW0, confW⟩ := pair
    let gW : PolyCalls.Goal :=
      { gW0 with scopedSlots := (ScopedCallbacks.proposeScopedTable rq.program rq.claims rq.start
          (if capNonEscaping then [1 + q.entry.arity + capCbIdx] else []) []) }
    dsimp only at h
    split at h
    · cases h; rfl
    rename_i hmh
    have hmhNone : confW.modHolders = none := by
      simpa [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hmh
    split at h
    · cases h; rfl
    rename_i spW hspW
    split at h
    · rename_i hmatch
      generalize hrun : SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs
        q.entry.goal hints.requirements hints.cuts hints.candidates (rq.entryIndices ++ entryFacts) [] knownEv
        codes r.aliases .ordinary a #[] 1000000000 none #[] #[] [] #[] {} none false false none false
        (SinglePass.combinedFramed confW (some gW)) (some confW) #[] none (some gW) [] = runRes at h
      obtain ⟨o, cnt, a₁, tr⟩ := runRes
      cases o with
      | accepted =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmatch
        obtain ⟨⟨⟨⟨hpe, hcbs⟩, hrecv⟩, hce⟩, hnp⟩ := hmatch
        refine PolyCodeRunAccepted.wrapper extra capCbIdx codeBound capNonEscaping gW confW spW
          { pool := codePool, fuel, P := rq.program, claims := rq.claims, start := rq.start, inputs := rq.inputs,
            goal := q.entry.goal, assertions := hints.requirements, cuts := hints.cuts, candidates := hints.candidates,
            entryIndices := rq.entryIndices ++ entryFacts, suggestions := [], known := knownEv, codes := codes,
            aliases := r.aliases, passChecker := .ordinary, answers := a, reference := #[], debugNode := 1000000000,
            bound := none, givenImplies := #[], givenArgs := #[], ensures := [], givenInputs := #[],
            entrySeparation := {}, observe := none, tracing := false, observeEntry := false, regional := none,
            framed := SinglePass.combinedFramed confW (some gW), confinement := some confW,
            givenFresh := #[], effectSpec := none, poly := some gW, polyCodes := [] }
          hsp harity hpre hprom hcapLt rfl hspW hpe hcbs hrecv hce hnp hmhNone
          rfl rfl (by simp [rq, CodeRequest.asRequest, hsp]) rfl (by simp [rq, CodeRequest.asRequest]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          ⟨cnt, tr, ?_⟩
        unfold RunCall.result
        exact hrun
      | _ => cases h; rfl
    · cases h; rfl

private theorem checkPolyCodes_accepted {σ ι : Type} [Labels ι] [StoreView σ ι]
    {G : NormalGraph ι} {I : PositiveCertificates.InstanceImageCheck G}
    (r : SourceRequest σ ι) (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι)) (codes : CodeEntry ι → Bool) :
    ∀ (cands : List (CodeRequest ι × Nat × PolyCalls.PolyCodeKind × List HeapKnowledge.IndexAtom))
      (a : CertificateProducer.Answered G),
      let res := SourceClaimJson.checkPolyCodes (SourceClaimJson.checkPolyCodeOne G I r vocabBase fuel knownEv codes) cands a
      PolyCodesAccepted G I codes res.1 a res.2
  | [], _ => rfl
  | x :: rest, a => by
    dsimp only [SourceClaimJson.checkPolyCodes]
    generalize h1 : SourceClaimJson.checkPolyCodeOne G I r vocabBase fuel knownEv codes a x = p1
    obtain ⟨pce?, a₁⟩ := p1
    have hacc1 := checkPolyCodeOne_accepted r vocabBase fuel knownEv codes a x h1
    have hrest := checkPolyCodes_accepted (I := I) r vocabBase fuel knownEv codes rest a₁
    cases pce? with
    | none =>
      dsimp only at hacc1 ⊢
      subst hacc1
      exact hrest
    | some pce =>
      dsimp only at hacc1 ⊢
      exact ⟨a₁, hacc1, hrest⟩

private theorem checkFreshCodeOne_accepted {σ ι : Type} [Labels ι] [StoreView σ ι]
    {G : NormalGraph ι} {I : PositiveCertificates.InstanceImageCheck G}
    (r : SourceRequest σ ι) (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι)) (codes : CodeEntry ι → Bool)
    (a : CertificateProducer.Answered G) (x : CodeRequest ι × Nat)
    {ce? : Option (CodeEntry ι)} {a' : CertificateProducer.Answered G}
    (h : SourceClaimJson.checkFreshCodeOne G I r vocabBase fuel knownEv codes a x = (ce?, a')) :
    match ce? with
    | none => a' = a
    | some ce => FreshCodeRunAccepted G I codes ce a a' := by
  obtain ⟨q, ci⟩ := x
  unfold SourceClaimJson.checkFreshCodeOne at h
  dsimp only at h
  split at h
  · cases h; rfl
  rename_i hpre0
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq,
    Option.isNone_iff_eq_none, List.isEmpty_iff] at hpre0
  obtain ⟨⟨⟨hsp, harity⟩, hpre⟩, _⟩ := hpre0
  let rq := q.asRequest r.toRequest
  let hints := (r.codeHints[ci]?).getD {}
  let codePool := CertificateProducer.vocabularyFrom vocabBase rq.claims rq.inputs
  let codeSpec := EffectSpecCheck.captureFieldsSpec q.entry
  let table := EffectSpecCheck.proposeTable G rq.program rq.claims rq.start codeSpec
  let specG : EffectSpecCheck.Goal := { spec := codeSpec, onThrow := false, freshRegion := false, table := table }
  let conf := LocalConfinement.propose G rq.program rq.claims rq.start none
  let fr' := if conf.modHolders.isNone then conf.framedFull else []
  let conf' := if conf.modHolders.isNone then some conf else none
  have hpair_eq : (if conf.modHolders.isNone then (conf.framedFull, some conf) else ([], none)) = (fr', conf') := by
    dsimp only [fr', conf']; cases conf.modHolders <;> rfl
  change (let (fr'', conf'') := if conf.modHolders.isNone then (conf.framedFull, some conf) else ([], none)
    let (o, _, a₁, _) := SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs
      q.entry.goal hints.requirements hints.cuts hints.candidates rq.entryIndices [] knownEv
      codes r.aliases .ordinary a #[] 1000000000 none #[] #[] [] #[] {} none false false none false
      fr'' conf'' #[] (some specG)
    match o with
    | .accepted => (some q.entry, a₁)
    | _ => (none, a)) = (ce?, a') at h
  rw [hpair_eq] at h
  dsimp only at h
  generalize hrun : SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs
    q.entry.goal hints.requirements hints.cuts hints.candidates rq.entryIndices [] knownEv
    codes r.aliases .ordinary a #[] 1000000000 none #[] #[] [] #[] {} none false false none false
    fr' conf' #[] (some specG) = runRes at h
  obtain ⟨o, cnt, a₁, tr⟩ := runRes
  cases o with
  | accepted =>
    cases h
    have hpub : Verification.TolerantFrames.Target.publicEntryOf conf' = none := by
      dsimp only [conf', Verification.TolerantFrames.Target.publicEntryOf]
      cases hmh : conf.modHolders <;> simp [hmh]
    have hfr_or : conf'.isSome ∨ fr' = [] := by
      dsimp only [conf', fr']
      cases conf.modHolders <;> simp
    refine ⟨{
      pool := codePool, fuel, P := rq.program, claims := rq.claims, start := rq.start, inputs := rq.inputs,
      goal := q.entry.goal, assertions := hints.requirements, cuts := hints.cuts, candidates := hints.candidates,
      entryIndices := rq.entryIndices, suggestions := [], known := knownEv, codes := codes,
      aliases := r.aliases, passChecker := .ordinary, answers := a, reference := #[], debugNode := 1000000000,
      bound := none, givenImplies := #[], givenArgs := #[], ensures := [], givenInputs := #[],
      entrySeparation := {}, observe := none, tracing := false, observeEntry := false, regional := none,
      framed := fr', confinement := conf', givenFresh := #[], effectSpec := some specG
    },
      hsp, harity, hpre, rfl, rfl, (by simp [rq, CodeRequest.asRequest, hsp]), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpub, rfl,
      ⟨⟨cnt, tr, ?_⟩, hfr_or, rfl⟩⟩
    unfold RunCall.result
    exact hrun
  | _ => cases h; rfl

private theorem checkFreshCodes_accepted {σ ι : Type} [Labels ι] [StoreView σ ι]
    {G : NormalGraph ι} {I : PositiveCertificates.InstanceImageCheck G}
    (r : SourceRequest σ ι) (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι)) (codes : CodeEntry ι → Bool) :
    ∀ (cands : List (CodeRequest ι × Nat)) (a : CertificateProducer.Answered G),
      let res := SourceClaimJson.checkFreshCodes (SourceClaimJson.checkFreshCodeOne G I r vocabBase fuel knownEv codes) cands a
      FreshCodesAccepted G I codes res.1 a res.2
  | [], _ => rfl
  | x :: rest, a => by
    dsimp only [SourceClaimJson.checkFreshCodes]
    generalize h1 : SourceClaimJson.checkFreshCodeOne G I r vocabBase fuel knownEv codes a x = p1
    obtain ⟨ce?, a₁⟩ := p1
    have hacc1 := checkFreshCodeOne_accepted r vocabBase fuel knownEv codes a x h1
    have hrest := checkFreshCodes_accepted (I := I) r vocabBase fuel knownEv codes rest a₁
    cases ce? with
    | none =>
      dsimp only at hacc1 ⊢
      subst hacc1
      exact hrest
    | some ce =>
      dsimp only at hacc1 ⊢
      exact ⟨a₁, hacc1, hrest⟩

private theorem computeFreshCodes_accepted {σ ι : Type} [Labels ι] [StoreView σ ι]
    {G : NormalGraph ι} {I : PositiveCertificates.InstanceImageCheck G}
    (r : SourceRequest σ ι) (vocabBase : CertificateProducer.VocabularyBase ι) (fuel : Nat)
    (knownEv : List (ProgramCertificates.Evidence ι)) (codes : CodeEntry ι → Bool)
    (a : CertificateProducer.Answered G) :
    let res := SourceClaimJson.computeFreshCodes G I r vocabBase fuel knownEv codes a
    FreshCodesAccepted G I codes res.1 a res.2 := by
  unfold SourceClaimJson.computeFreshCodes
  split
  · exact checkFreshCodes_accepted r vocabBase fuel knownEv codes r.codes.zipIdx a
  · rfl

private theorem passPolyMember_accepted {σ ι : Type} [Labels ι] [StoreView σ ι]
    {G : NormalGraph ι} {I : PositiveCertificates.InstanceImageCheck G}
    (name : String) (r : SourceRequest σ ι) (vocabBase : CertificateProducer.VocabularyBase ι) (pool : List (Ty ι))
    (fuel debugNode : Nat) (e rendered : List (ProgramCertificates.Evidence ι))
    (codeRuns : List (SourceClaimJson.CodeRun ι (CertificateProducer.Answered G)))
    (codes : CodeEntry ι → Bool) (sumsAnswers : CertificateProducer.Answered G)
    (reference : Array HeapKnowledge.Knowledge)
    (givenImplies : Array (List (PromiseCalls.Implication ι)))
    (givenArgs : Array (List Nat)) (givenInputs : Array (List (Nat × Nat)))
    (givenFresh : Array (List Nat)) (counting : Bool)
    (fr : List (Nat × List Confinement.FrameSpec)) (fb : Bool)
    (hacc : (SourceClaimJson.passPolyMember G I name r vocabBase pool fuel debugNode e rendered codeRuns
      codes sumsAnswers reference givenImplies givenArgs givenInputs givenFresh counting false none).accepted = true) :
    r.regional = none ∧ MainAcceptedAt G I r codes fr fb sumsAnswers := by
  unfold SourceClaimJson.passPolyMember at hacc
  split at hacc
  · simp [SourceClaimJson.MemberRun.accepted] at hacc
  rename_i hcond1
  have hcond1' : (r.footprint == .top && !r.onThrow && !r.fresh && r.regional.isNone && !r.preservesPublic) = true := by
    cases h : (r.footprint == .top && !r.onThrow && !r.fresh && r.regional.isNone && !r.preservesPublic)
    · exact absurd (by simp [h]) hcond1
    · rfl
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hcond1'
  obtain ⟨⟨⟨⟨hfp, hot⟩, hfr⟩, hreg⟩, hppFalse⟩ := hcond1'
  split at hacc
  · simp [SourceClaimJson.MemberRun.accepted] at hacc
  rename_i hcond2
  dsimp only at hacc
  let step := SourceClaimJson.checkPolyCodeOne G I r vocabBase fuel (e ++ rendered) codes
  generalize hcwf : (if !(SourceClaimJson.polyCodeCandidates G r).any (·.cb.nonEscaping) then _ else _) = candsWithFacts at hacc
  generalize hpc : SourceClaimJson.checkPolyCodes step candsWithFacts sumsAnswers = pcPair at hacc
  obtain ⟨polyCodes, polyAnswers⟩ := pcPair
  dsimp only at hacc
  generalize hgp : PolyCalls.proposePolyGoal G r.program r.claims r.start r.poly (!r.receiver) r.confinedEntry
    r.publicEntry polyCodes none (r.inputs.length - r.siblings.length) = gpPair at hacc
  obtain ⟨gPoly0, confPoly⟩ := gpPair
  dsimp only at hacc
  let scopedMkNodes : List (Nat × Nat) := r.program.zipIdx.filterMap fun (nd, l) =>
    match nd.expression with
    | .makeAt (.graph ar E K st caps .call false _) _ _ =>
      polyCodes.zipIdx.findSome? fun (pce, idx) =>
        let ce := pce.entry
        if !codes ce && ce.spine.isNone && ce.arity == ar && ce.exprs == E &&
           ce.conts == K && ce.start == st && ce.captures.length == caps.length then
          some (l, idx)
        else none
    | _ => none
  let gPolyRaw : PolyCalls.Goal :=
    { gPoly0 with
      scopedSlots := (ScopedCallbacks.proposeScopedTable r.program r.claims r.start
        (match r.poly with
          | none => []
          | some pe => pe.callbacks.filterMap fun cb =>
              if cb.nonEscaping then some (if !r.receiver then cb.param else cb.param + 1) else none)
        (scopedMkNodes.map Prod.fst))
      scopedMkNodes := scopedMkNodes }
  suffices ∀ (gPoly : PolyCalls.Goal),
      (let confOk := confPoly.modHolders.isNone || confPoly.modHolders == r.publicEntry
       let matchOk := match r.poly, gPoly.selfPoly with
         | none, none => true
         | some pe, some sp =>
           sp.pe == pe && sp.confined == r.confinedEntry && sp.receiverless == !r.receiver &&
           sp.nParams == (r.inputs.length - r.siblings.length) &&
           sp.cbEntrySlots == pe.callbacks.map fun cb => (cb.effectVar, if !r.receiver then cb.param else cb.param + 1)
         | _, _ => false
       if !confOk || !matchOk then
         ({ name, codes := codeRuns, outcome := .refused "effect polymorphism" } : SourceClaimJson.MemberRun ι (CertificateProducer.Answered G))
       else
         let specG := if r.poly.isNone then SourceClaimJson.buildSpecGoal G r (skipNodes := fun l => gPoly.callInsts.any (·.node == l)) (polyMode := true) else none
         let (o, counts, after, trace) := SinglePass.run G I pool fuel r.program r.claims r.start r.inputs
           r.goal r.assertions r.cuts r.candidates r.entryIndices [] (e ++ rendered) codes r.aliases
           (SinglePass.PassChecker.ofLayer none name r.inputs.length (SourceClaimJson.layerSites r.program r.claims r.sourceMap))
           polyAnswers reference debugNode none givenImplies givenArgs r.ensures givenInputs r.entrySeparation
           none false false none false
           (SinglePass.combinedFramed confPoly (some gPoly)) (some confPoly) givenFresh specG (some gPoly) polyCodes
         let mainRun : SourceClaimJson.MainRun ι (CertificateProducer.Answered G) :=
           { route := .direct, outcome := o.asRefusal, counts, after, trace, fallbackAfter := none }
         let obligations := ExpressionClaims.checkAllResult (RequestJson.graph r.toRequest) (StoreView.images r.types)
           (StoreView.valid r.types) r.obligations e codes after.summaries.toList
         let sumsOk := SourceClaimJson.summariesChecked r after.summaries.toList
         let finalO : SinglePass.Outcome ι := match mainRun.outcome with
           | .accepted => if !sumsOk then .refused "a read summary" else if !obligations.accepted then .refused "an expression claim" else .accepted
           | other => other
         { name, codes := codeRuns, main := some mainRun, summaries := some sumsOk,
           obligations := some obligations.accepted, outcome := finalO, line := SourceClaimJson.countsLine counting name counts }).accepted = true →
      r.regional = none ∧ MainAcceptedAt G I r codes fr fb sumsAnswers from
    this gPolyRaw hacc
  intro gPoly hacc
  dsimp only at hacc
  generalize hrun : SinglePass.run G I pool fuel r.program r.claims r.start r.inputs
      r.goal r.assertions r.cuts r.candidates r.entryIndices [] (e ++ rendered) codes r.aliases
      (SinglePass.PassChecker.ofLayer none name r.inputs.length (SourceClaimJson.layerSites r.program r.claims r.sourceMap))
      polyAnswers reference debugNode none givenImplies givenArgs r.ensures givenInputs r.entrySeparation
      none false false none false
      (SinglePass.combinedFramed confPoly (some gPoly)) (some confPoly) givenFresh
      (if r.poly.isNone then SourceClaimJson.buildSpecGoal G r (skipNodes := fun l => gPoly.callInsts.any (·.node == l)) (polyMode := true) else none)
      (some gPoly) polyCodes = runRes at hacc
  obtain ⟨o, counts, after, trace⟩ := runRes
  cases hconfOk : (confPoly.modHolders.isNone || confPoly.modHolders == r.publicEntry) with
  | false => simp [hconfOk, SourceClaimJson.MemberRun.accepted] at hacc
  | true =>
  simp only [hconfOk, Bool.not_true, Bool.false_or] at hacc
  have hstep : (match r.poly, gPoly.selfPoly with
      | none, none => specOf (if r.poly.isNone then SourceClaimJson.buildSpecGoal G r (skipNodes := fun l => gPoly.callInsts.any (·.node == l)) (polyMode := true) else none) = SourceClaimJson.specGoalOf r
      | some pe, some sp =>
          sp.pe = pe ∧ sp.confined = r.confinedEntry ∧ sp.receiverless = !r.receiver ∧
          sp.nParams = r.inputs.length - r.siblings.length ∧
          sp.cbEntrySlots = pe.callbacks.map (fun cb => (cb.effectVar, if !r.receiver then cb.param else cb.param + 1)) ∧
          r.effectSpec = none ∧ r.freshRegion = false ∧ r.freshObj = false
      | _, _ => False) ∧
      (o = .accepted ∧ SourceClaimJson.summariesChecked r after.summaries.toList = true) := by
    have hbody : (match (match o.asRefusal with
          | .accepted =>
            if !SourceClaimJson.summariesChecked r after.summaries.toList then (SinglePass.Outcome.refused "a read summary" : SinglePass.Outcome ι)
            else if !(ExpressionClaims.checkAllResult (RequestJson.graph r.toRequest) (StoreView.images r.types)
              (StoreView.valid r.types) r.obligations e codes after.summaries.toList).accepted then .refused "an expression claim"
            else .accepted
          | other => other) with
          | .accepted => true
          | _ => false) = true →
        o = .accepted ∧ SourceClaimJson.summariesChecked r after.summaries.toList = true := by
      intro hb
      cases o with
      | accepted =>
        simp only [SinglePass.Outcome.asRefusal] at hb
        cases hs : SourceClaimJson.summariesChecked r after.summaries.toList <;>
          cases hob : (ExpressionClaims.checkAllResult (RequestJson.graph r.toRequest) (StoreView.images r.types)
            (StoreView.valid r.types) r.obligations e codes after.summaries.toList).accepted <;>
          simp [hs, hob] at hb
        exact ⟨rfl, rfl⟩
      | _ => simp [SinglePass.Outcome.asRefusal] at hb
    cases hrp : r.poly with
    | none =>
      cases hsp : gPoly.selfPoly with
      | none =>
        simp only [hrp, hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, SourceClaimJson.MemberRun.accepted] at hacc
        refine ⟨?_, hbody hacc⟩
        simp only [Option.isNone_none, ↓reduceIte, SourceClaimJson.buildSpecGoal, specOf, Option.map_map]
        cases SourceClaimJson.specGoalOf r <;> rfl
      | some sp =>
        simp [hrp, hsp, SourceClaimJson.MemberRun.accepted] at hacc
    | some pe =>
      cases hsp : gPoly.selfPoly with
      | none => simp [hrp, hsp, SourceClaimJson.MemberRun.accepted] at hacc
      | some sp =>
        simp only [hrp, hsp] at hacc
        cases hm : (sp.pe == pe && sp.confined == r.confinedEntry && sp.receiverless == !r.receiver &&
          sp.nParams == (r.inputs.length - r.siblings.length) &&
          sp.cbEntrySlots == pe.callbacks.map fun cb => (cb.effectVar, if !r.receiver then cb.param else cb.param + 1)) with
        | false =>
          simp only [hm, Bool.not_false, ↓reduceIte, SourceClaimJson.MemberRun.accepted] at hacc
          cases hacc
        | true =>
          simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, SourceClaimJson.MemberRun.accepted] at hacc
          refine ⟨?_, hbody hacc⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          simp only [hrp, Option.isSome_some, Bool.true_and, Bool.or_eq_true, not_or, Bool.not_eq_true,
            Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hcond2
          exact ⟨hm.1.1.1.1, hm.1.1.1.2, hm.1.1.2, hm.1.2, hm.2, hcond2.1.1, hcond2.1.2, hcond2.2⟩
  obtain ⟨hmatchProp, rfl, hsok⟩ := hstep
  have hpubSub : Verification.TolerantFrames.Target.publicEntryOf (some confPoly) = none ∨
      Verification.TolerantFrames.Target.publicEntryOf (some confPoly) = r.publicEntry := by
    simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hconfOk
    exact hconfOk
  have hpcAcc : PolyCodesAccepted G I codes polyCodes sumsAnswers polyAnswers := by
    have := checkPolyCodes_accepted (I := I) r vocabBase fuel (e ++ rendered) codes candsWithFacts sumsAnswers
    rwa [hpc] at this
  refine ⟨hreg, MainAcceptedAt.poly gPoly confPoly
    { pool := pool, fuel := fuel, P := r.program, claims := r.claims, start := r.start, inputs := r.inputs,
      goal := r.goal, assertions := r.assertions, cuts := r.cuts, candidates := r.candidates,
      entryIndices := r.entryIndices, suggestions := [], known := e ++ rendered, codes := codes,
      aliases := r.aliases, passChecker := .ordinary, answers := polyAnswers, reference := reference,
      debugNode := debugNode, bound := none, givenImplies := givenImplies, givenArgs := givenArgs,
      ensures := r.ensures, givenInputs := givenInputs, entrySeparation := r.entrySeparation,
      observe := none, tracing := false, observeEntry := false, regional := none,
      framed := SinglePass.combinedFramed confPoly (some gPoly), confinement := some confPoly,
      givenFresh := givenFresh,
      effectSpec := if r.poly.isNone then SourceClaimJson.buildSpecGoal G r (skipNodes := fun l => gPoly.callInsts.any (·.node == l)) (polyMode := true) else none,
      poly := some gPoly, polyCodes := polyCodes }
    after polyAnswers hfp hot hfr hreg hppFalse
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpubSub, fun h => by rw [hppFalse] at h; cases h⟩
    rfl rfl rfl rfl hmatchProp hpcAcc ⟨counts, trace, ?_⟩ hsok⟩
  unfold RunCall.result
  dsimp only [SinglePass.PassChecker.ofLayer] at hrun ⊢
  exact hrun

/-- **What an accepted graph run establishes** (proved): `passMemberGraph`,
its walks framing the nodes `fr` and the footprint's fallback allowed where
`fb`, the member's plan, conditions, code runs and main runs as
`GraphAccepted` states them. -/
theorem passMemberGraph_accepted (f : FilePlans) (fuel : Nat) (compare : Bool) (debugNode repeats : Nat)
    (given : Option (Std.HashMap String Json)) (observe : Option String) (counting : Bool) (j : Nat)
    (fr : List (Nat × List Confinement.FrameSpec)) (fb : Bool) m
    (h : f.passMemberGraph fuel j compare debugNode repeats given observe counting (framed := fr) (fallback := fb) =
      .ok m) (hacc : m.accepted = true) :
    GraphAccepted f j fr fb := by
  unfold FilePlans.passMemberGraph at h
  extract_lets G I answers reference line tracing at h
  obtain ⟨plan, hplan, h⟩ := except_bind_ok h
  obtain ⟨cp, hcert, h⟩ := except_bind_ok h
  have hgraph : ∃ name pos r, plan = .graph name pos r ∧ cp = .graph name pos r := by
    cases plan with
    | graph n' p' r' =>
      simp only [FunctionPlan.certify, pure, Except.pure, Except.ok.injEq] at hcert
      exact ⟨n', p', r', rfl, hcert.symm⟩
  obtain ⟨name, pos, r, rfl, rfl⟩ := hgraph
  have hplanAt : PlanAt f j name pos r := by
    unfold PlanAt
    cases hp : f.plans[j]? with
    | none => rw [hp] at hplan; cases hplan
    | some x =>
      rw [hp] at hplan; simp only [Option.getD_some] at hplan; subst hplan
      rfl
  split at h
  rename_i name' pos' r' heq
  cases heq
  extract_lets bounded bound labels vocabBase pool main givenImplies givenArgs givenInputs givenFresh G' I' pool' observed regionalOf regional confProp confOwned confOwnedArr fallback claimAt place at h
  by_cases hdecl : (!(RequestJson.asyncEffects r.async r.footprint && (!r.async || !r.fresh) &&
      RequestJson.statedWithin r.async r.footprint r.onThrow r.fresh r.stated)) = true
  · rw [ite_eq_left_of hdecl] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp [MemberRun.accepted, MemberRun.before] at hacc
  rw [ite_eq_right_of hdecl] at h
  have hdecl' : declaredEffect r = true := by
    simpa only [declaredEffect, Bool.not_eq_true', Bool.not_eq_false] using hdecl
  by_cases hbd : (bounded && !(r.footprint != .top || r.fresh)) = true
  · rw [ite_eq_left_of hbd] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp [MemberRun.accepted, MemberRun.before] at hacc
  rw [ite_eq_right_of hbd] at h
  by_cases hens : (!r.ensures.isEmpty && r.qualification.isSome) = true
  · rw [ite_eq_left_of hens] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp [MemberRun.accepted, MemberRun.before] at hacc
  rw [ite_eq_right_of hens] at h
  obtain ⟨en, hen, h⟩ := except_bind_ok h
  split at h
  rename_i e next
  split at h
  rename_i rendered next' hrend
  split at h
  · rename_i q hq
    split at h
    · have := except_pure_ok h; subst this; simp [MemberRun.accepted, MemberRun.before] at hacc
    rename_i hfp
    split at h
    · have := except_pure_ok h; subst this; simp [MemberRun.accepted, MemberRun.before] at hacc
    rename_i hreg
    split at h
    · have := except_pure_ok h; subst this; simp [MemberRun.accepted, MemberRun.before] at hacc
    rename_i hspfr
    split at h
    · have := except_pure_ok h; subst this; simp [MemberRun.accepted, MemberRun.before] at hacc
    rename_i hpolyQ
    split at h
    · have := except_pure_ok h; subst this; simp [MemberRun.accepted, MemberRun.before] at hacc
    rename_i hcodes
    split at h
    rename_i o counts after tr hrun
    extract_lets sums sumsOk obligations outcome at h
    have := except_pure_ok h; subst this
    simp only [MemberRun.accepted, outcome] at hacc
    obtain ⟨ho, hsok, hobl⟩ : o = .accepted ∧ sumsOk = true ∧ obligations.accepted = true := by
      cases o with
      | accepted =>
        refine ⟨rfl, ?_⟩
        cases hs : sumsOk <;> cases hb : obligations.accepted <;> simp only [hs, hb] at hacc <;> simp at hacc
        exact ⟨rfl, rfl⟩
      | _ => simp at hacc
    subst ho
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne,
      Bool.not_eq_true, not_or, ne_eq, Decidable.not_not] at hfp
    obtain ⟨⟨hfp, hot⟩, hfr⟩ := hfp
    simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hreg
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
      Option.isNone_iff_eq_none] at hspfr
    obtain ⟨⟨⟨hspNone, hfrReg⟩, hfrObj⟩, hppQ⟩ := hspfr
    have hpolyNoneQ : r.poly = none := by
      simpa only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using hpolyQ
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, Decidable.not_not] at hcodes
    simp only [hq, Option.isSome_some, Bool.and_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
      Decidable.not_not] at hens
    simp only [CertificateProducer.timed] at hrun
    refine GraphAccepted.qualified name pos r q
      { pool := pool', fuel, P := r.program, claims := r.claims, start := r.start, inputs := r.inputs,
        goal := r.goal, assertions := r.assertions, cuts := r.cuts, candidates := r.candidates,
        entryIndices := r.entryIndices, suggestions := [], known := e ++ rendered, codes := GraphCode.admits [],
        aliases := r.aliases, passChecker := .qualified q.body q.ordinary,
        answers := { summaries := next'.summaries, summaryAnswers := next'.summaryAnswers },
        reference := #[], debugNode, bound := none, givenImplies := givenImplies, givenArgs := givenArgs,
        ensures := r.ensures, givenInputs := givenInputs, entrySeparation := r.entrySeparation, observe := none,
        tracing := false, observeEntry := false, regional := none, effectSpec := none }
      _ after hplanAt hq hdecl' hfp hot hfr hens hreg hspNone hfrReg hfrObj hppQ hpolyNoneQ hcodes
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, fun h => by rw [hppQ] at h; cases h⟩ rfl rfl rfl rfl ⟨⟨counts, tr, ?_⟩, Or.inr rfl, rfl⟩ hsok
    unfold RunCall.result
    dsimp only
    exact hrun
  · rename_i hq
    extract_lets codeStep at h
    split at h
    rename_i codeRuns table accCodes sumsAnswers hcio
    split at h
    · rename_i c hc
      have := except_pure_ok h; subst this
      have := List.find?_some hc
      simp only [MemberRun.accepted] at hacc
      revert this hacc; cases c.outcome <;> simp
    rename_i hfind
    have hall : ∀ c ∈ codeRuns, c.outcome = .accepted := by
      intro c hc
      have := List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr hfind) c hc
      revert this; cases c.outcome <;> simp
    have hstep : ∀ table a x, (codeStep table a x).outcome = .accepted →
        CodeRunAccepted G I r table x.1 x.2 a (codeStep table a x).answers := by
      intro table a x hacc'
      obtain ⟨q, ci⟩ := x
      generalize hcs : codeStep table a (q, ci) = cr at hacc' ⊢
      unfold codeStep at hcs
      split at hcs
      rename_i q ci heqx
      cases heqx
      extract_lets refuse hints rq eff conditions codeBound' codePool codeGiven codeImplies codeArgs at hcs
      split at hcs
      · subst hcs; simp [refuse] at hacc'
      rename_i hcond
      split at hcs
      · subst hcs; simp [refuse] at hacc'
      rename_i hasync
      split at hcs
      rename_i o cnt a' tr hrun
      generalize hor : o.asRefusal = O at hcs
      cases O <;> subst hcs <;> (try simp at hacc')
      have ho : o = .accepted := by cases o <;> simp [SinglePass.Outcome.asRefusal] at hor ⊢
      subst ho
      have hcond' : conditions = true := by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hcond
      refine ⟨hcond',
        by simpa only [Bool.not_eq_true', Bool.not_eq_false] using hasync,
        { pool := codePool, fuel, P := rq.program, claims := rq.claims, start := rq.start, inputs := rq.inputs,
          goal := q.entry.goal, assertions := hints.requirements, cuts := hints.cuts, candidates := hints.candidates,
          entryIndices := rq.entryIndices, suggestions := [], known := e ++ rendered,
          codes := GraphCode.admits table, aliases := r.aliases, passChecker := .ordinary, answers := a,
          reference := #[], debugNode := 1000000000, bound := codeBound', givenImplies := codeImplies,
          givenArgs := codeArgs, ensures := [], givenInputs := #[], entrySeparation := {}, observe := none,
          tracing := false, observeEntry := false, regional := none, effectSpec := none },
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨cnt, tr, ?_⟩, Or.inr rfl, rfl⟩⟩
      unfold RunCall.result
      dsimp only
      exact hrun
    have ⟨hcodesAcc, htable', hcov⟩ :
        CodesAccepted G I r [] accCodes next' sumsAnswers ∧
        table = accCodes.map (·.1.entry) ∧
        ∀ p ∈ r.codes.zipIdx, p ∈ accCodes ∨
          ((codeHintsAt r p.2).requirements = [] ∧ RequestJson.asyncAdmits p.1.async p.1.entry.row.effect = true) := by
      by_cases hpu : isPolyUnit G r = true
      · simp only [hpu, ↓reduceIte] at hcio
        unfold polyCodesInOrder at hcio
        obtain ⟨hca, ht, hc⟩ := codesInOrderPoly_accepted (I := I) r _ _ _ codeStep hstep _ _ _ _ _ _ _ hcio hall
        refine ⟨hca, by rwa [List.nil_append] at ht, fun p hp => (hc p hp).imp_right fun hsk => ?_⟩
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hsk
        exact hsk
      · simp only [hpu, Bool.false_eq_true, ↓reduceIte] at hcio
        generalize hc0 : codesInOrder (·.1.entry) codeStep [] next' r.codes.zipIdx = R0 at hcio
        obtain ⟨rs0, t0, a0⟩ := R0
        simp only [Prod.mk.injEq] at hcio
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hcio
        obtain ⟨hca, ht⟩ := codesInOrder_accepted (I := I) r codeStep hstep _ _ _ _ _ _ hc0 hall
        exact ⟨hca, by rwa [List.nil_append] at ht, fun p hp => .inl hp⟩
    extract_lets codes freshPair walk jp at h
    split at h
    · have := except_pure_ok h; subst this; simp [MemberRun.accepted] at hacc
    obtain ⟨u, hfor, h⟩ := except_bind_ok h
    have hq' : r.qualification = none := Option.eq_none_iff_forall_ne_some.mpr fun q h => hq q h
    split at h
    · have hm_eq := except_pure_ok h; subst hm_eq
      obtain ⟨hregNone, hmainPoly⟩ := passPolyMember_accepted name r vocabBase pool fuel debugNode e rendered codeRuns codes sumsAnswers
        reference givenImplies givenArgs givenInputs givenFresh counting fr fb hacc
      have hcodesEq : codes = GraphCode.admits (accCodes.map (·.1.entry)) := by simp only [codes, htable']
      rw [hcodesEq] at hmainPoly
      exact GraphAccepted.ordinary name pos r accCodes _ sumsAnswers hplanAt hq' hdecl'
        (fun _ _ hr => by rw [hregNone] at hr; cases hr) hcov hcodesAcc hmainPoly
    rename_i hnotPoly
    have hpolyNone : r.poly = none := by
      simp only [SourceClaimJson.isPolyUnit, Bool.or_eq_true, not_or, Bool.not_eq_true,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnotPoly
      exact hnotPoly.1.1
    have hjp : (∀ Φ regions, r.regional = some (Φ, regions) → r.async = false ∧ r.fresh = false ∧
          GraphCode.ArgumentPathTracking.checkEntryFields (RequestJson.graph r.toRequest) r.inputs regions = true) →
        ∀ m', jp () = .ok m' → m'.accepted = true → GraphAccepted f j fr fb := by
      intro hregs m' h hacc
      unfold jp at h
      split at h
      rename_i o₀ counts₀ after₀ trace₀ hwalk
      extract_lets mainRun counts trace obligations sumsOk o₁ o₂ checked jp₂ at h
      have hj : jp₂ () = .ok m' := by
        generalize o₂ = O at h
        split at h
        · split at h
          · exfalso
            have := except_pure_ok h; subst this
            simp [checked, MemberRun.accepted] at hacc
          · exact h
        · exact h
      unfold jp₂ at hj
      -- The observation rerun's outcome replaces a refusal only where it is
      -- no acceptance: an accepted outcome is the main run's own.
      have h21 : o₂ = .accepted → o₁ = .accepted := by
        intro hO; unfold o₂ at hO
        generalize o₁ = O at hO ⊢
        generalize observed = Ob at hO
        cases O <;> cases Ob <;> simp only at hO ⊢
        all_goals first
          | exact hO
          | (split at hO
             · cases hO
             · split at hO
               · cases hO
               · rename_i hne; exact (hne hO).elim)
      generalize hO : o₂ = O at hj
      cases O <;> (have := except_pure_ok hj; subst this) <;>
        (try simp only [checked, MemberRun.accepted] at hacc) <;> (try simp at hacc)
      have h1 : o₁ = .accepted := h21 hO
      obtain ⟨hmo, hsok, hobl⟩ : mainRun.outcome = .accepted ∧ sumsOk = true ∧ obligations.accepted = true := by
        unfold o₁ at h1
        generalize mainRun.outcome = O at h1 ⊢
        cases O <;> simp only [reduceCtorEq] at h1
        refine ⟨rfl, ?_⟩
        cases hs : sumsOk <;> cases hb : obligations.accepted <;> simp only [hs, hb] at h1 <;> simp at h1
        exact ⟨rfl, rfl⟩
      have hsok' : SourceClaimJson.summariesChecked r mainRun.after.summaries.toList = true ∧
          mainRun.fallbackAfter.all (fun a => SourceClaimJson.summariesChecked r a.summaries.toList) = true := by
        simpa only [sumsOk, Bool.and_eq_true] using hsok
      have hcodesEq : codes = GraphCode.admits (accCodes.map (·.1.entry)) := by simp only [codes, htable']
      have hfreshAcc : FreshCodesAccepted G I (GraphCode.admits (accCodes.map (·.1.entry))) freshPair.1 sumsAnswers freshPair.2 := by
        rw [← hcodesEq]
        exact computeFreshCodes_accepted r vocabBase fuel (e ++ rendered) codes sumsAnswers
      have mk : ∀ k bnd rg sg, (walk k bnd rg sg).1 = .accepted → ∃ c : RunCall G I,
          MainCall r c (GraphCode.admits (accCodes.map (·.1.entry))) .ordinary freshPair.2 ∧
          c.bound = bnd ∧ c.regional = rg ∧ c.effectSpec = sg ∧ c.poly = none ∧ c.freshCodes = freshPair.1 ∧
          (c.confinement.isSome ∨ c.framed = fr) ∧ c.result = walk k bnd rg sg := by
        intro k bnd rg sg hwalkAcc
        let mkCall : List (Nat × List Confinement.FrameSpec) → Option LocalConfinement.Table → RunCall G I :=
          fun fr' conf' =>
            { pool := pool, fuel := fuel, P := r.program, claims := r.claims, start := r.start, inputs := r.inputs,
              goal := r.goal, assertions := r.assertions, cuts := r.cuts, candidates := r.candidates,
              entryIndices := r.entryIndices, suggestions := [], known := e ++ rendered, codes := codes,
              aliases := r.aliases, passChecker := .ordinary, answers := freshPair.2, reference := reference, debugNode := debugNode,
              bound := bnd, givenImplies := givenImplies, givenArgs := givenArgs, ensures := r.ensures,
              givenInputs := givenInputs,
              entrySeparation := r.entrySeparation, observe := SourceClaimJson.observedIn observe k observed, tracing := tracing, observeEntry := false,
              regional := rg, framed := fr', confinement := conf', givenFresh := givenFresh, effectSpec := sg,
              freshCodes := freshPair.1 }
        have hmain : ∀ fr' conf',
            (Verification.TolerantFrames.Target.publicEntryOf conf' = none ∨
              Verification.TolerantFrames.Target.publicEntryOf conf' = r.publicEntry) →
            (r.preservesPublic = true →
              Verification.TolerantFrames.Target.preservesPublicOf conf' = some (r.inputs.length - r.siblings.length) ∧
              ∀ i ∈ Verification.TolerantFrames.Target.modConfinedOf conf', i ∈ r.confinedEntry.modOwned) →
            MainCall r (mkCall fr' conf') (GraphCode.admits (accCodes.map (·.1.entry))) .ordinary freshPair.2 :=
          fun _ _ hpe hpp => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcodesEq, rfl, rfl, rfl, rfl, hpe, hpp⟩
        have hwalk_eq : walk k bnd rg sg = SourceClaimJson.runWithConfinement
            (fun fr' conf' => (mkCall fr' conf').result) fr [] confProp r.preservesPublic := by
          simp only [walk, SinglePass.work, SinglePass.runRecorded, probeTrace_nil, mkCall, RunCall.result,
            SinglePass.PassChecker.ofLayer, freshPair]
        rw [hwalk_eq] at hwalkAcc ⊢
        unfold SourceClaimJson.runWithConfinement at hwalkAcc ⊢
        cases hcf : confProp with
        | none =>
          rw [hcf] at hwalkAcc
          dsimp only at hwalkAcc ⊢
          cases hpp : r.preservesPublic with
          | true => simp [hpp] at hwalkAcc
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨mkCall fr none, hmain fr none (Or.inl rfl) (fun h => by rw [hpp] at h; cases h), rfl, rfl, rfl, rfl, rfl, Or.inr rfl, by simp only [List.append_nil]⟩
        | some conf =>
          rw [hcf] at hwalkAcc
          dsimp only at hwalkAcc ⊢
          simp only [List.append_nil] at hwalkAcc ⊢
          have hpe := SourceClaimJson.proposeConfinement_modHolders hcf
          have hppConf := SourceClaimJson.proposeConfinement_preservesPublicParams hcf
          have hmcConf := SourceClaimJson.proposeConfinement_modConfinedEntry hcf
          have hppGoal : r.preservesPublic = true →
              Verification.TolerantFrames.Target.preservesPublicOf (some conf) = some (r.inputs.length - r.siblings.length) ∧
              ∀ i ∈ Verification.TolerantFrames.Target.modConfinedOf (some conf), i ∈ r.confinedEntry.modOwned := by
            intro h
            exact ⟨by simpa [Verification.TolerantFrames.Target.preservesPublicOf, h] using hppConf,
              fun i hi => by simpa [Verification.TolerantFrames.Target.modConfinedOf, h] using hmcConf i hi⟩
          generalize hres : (mkCall conf.framedFull (some conf)).result = res at hwalkAcc ⊢
          rcases res with ⟨res1, res2⟩
          dsimp only at hwalkAcc ⊢
          cases res1 with
          | refused w l p =>
            by_cases hlc : w = "local confinement" ∧ l = none ∧ p = none
            · obtain ⟨rfl, rfl, rfl⟩ := hlc
              cases hpp : r.preservesPublic with
              | true =>
                simp only [hpp, Bool.true_or, ↓reduceIte] at hwalkAcc
                cases hwalkAcc
              | false =>
                have hppNone : conf.preservesPublicParams = none := by simpa [hpp] using hppConf
                simp only [hppNone, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
                exact ⟨mkCall fr none, hmain fr none (Or.inl rfl) (fun h => by rw [hpp] at h; cases h), rfl, rfl, rfl, rfl, rfl, Or.inr rfl, rfl⟩
            · refine ⟨mkCall conf.framedFull (some conf), hmain conf.framedFull (some conf) hpe hppGoal, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, ?_⟩
              rw [hres]
              split
              · rename_i heq; injection heq with hw hl hp; exact absurd ⟨hw, hl, hp⟩ hlc
              · rfl
          | _ =>
            exact ⟨mkCall conf.framedFull (some conf), hmain conf.framedFull (some conf) hpe hppGoal, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, hres⟩
      have hrof : ∀ k Φ R ex, regionOf (some (regionalOf k Φ R ex)) = some (Φ, R, ex) := by
        intro k Φ R ex; simp only [regionOf, regionalOf, Option.map_some]
      have hspec : regionOf regional = regionalSpec r := by
        simp only [regional, regionalSpec]
        cases r.regional with
        | none => rfl
        | some p => obtain ⟨Φ, R⟩ := p; exact hrof _ _ _ _
      have hsof : specOf (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr) = specGoalOf r := by
        simp only [buildSpecGoal, specOf, Option.map_map]
        cases specGoalOf r with
        | none => rfl
        | some x => rfl
      have hrun0 : walk .footprint bound regional (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr) = (o₀, counts₀, after₀, trace₀) := hwalk
      refine GraphAccepted.ordinary name pos r accCodes _ sumsAnswers hplanAt hq' hdecl' hregs hcov hcodesAcc ?_
      have hs1 := hsok'.1
      have hs2 := hsok'.2
      have hmo' := hmo
      unfold mainRun at hs1 hs2 hmo'
      revert hs1 hs2 hmo'
      split
      · rename_i l
        split
        · rename_i hfr
          have hfr' : r.fresh = false := by simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfr; exact hfr.1
          have hfb : fb = true := by simp only [Bool.and_eq_true] at hfr; exact hfr.2
          generalize hw1 : walk .fallback none (some fallback) (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr) = W1
          obtain ⟨o1, n1, a1, t1⟩ := W1
          cases o1 with
          | accepted =>
            obtain ⟨c₁, hm₁, hb₁, hrg₁, hsg₁, hp₁, hfc₁, hf₁, hres₁⟩ :=
              mk .fallback none (some fallback) (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr) (by rw [hw1])
            have hreg₁ : regionOf c₁.regional = some (r.footprint, [], r.onThrow) := by
              rw [hrg₁]; exact hrof _ _ _ _
            have hsp₁ : specOf c₁.effectSpec = specGoalOf r := by rw [hsg₁]; exact hsof
            have hacc₁ : c₁.AcceptsAt a1 fr := ⟨⟨n1, t1, by rw [hres₁, hw1]⟩, hf₁, hp₁⟩
            generalize hR : regional = R at hspec ⊢
            cases R with
            | some rg =>
              intro hs1 hs2 hmo'
              dsimp only at hs1 hs2 hmo'
              have ho2 := asRefusal_accepted hmo'
              obtain ⟨c₂, hm₂, hb₂, hrg₂, hsg₂, hp₂, hfc₂, hf₂, hres₂⟩ := mk .regions none (some rg) (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr) ho2
              have hw2 : walk .regions none (some rg) (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr) = (.accepted, (walk .regions none (some rg) (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr)).2.1,
                  (walk .regions none (some rg) (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr)).2.2.1,
                  (walk .regions none (some rg) (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr)).2.2.2) := Prod.ext ho2 rfl
              refine MainAcceptedAt.fallback c₁ a1 freshPair.2 hfb hpolyNone hfr' (hfc₁ ▸ hfreshAcc) hm₁ hb₁ hreg₁ hsp₁ hacc₁ ?_
                (Or.inr ⟨c₂, _, hfc₂.trans hfc₁.symm, hm₂, hb₂, by rw [hrg₂, ← hspec], by rw [hsg₂]; exact hsof,
                  ⟨⟨_, _, by rw [hres₂]; exact hw2⟩, hf₂, hp₂⟩, by rw [summariesChecked_eq]; exact hs1⟩)
              rw [summariesChecked_eq]; simpa only [Option.all_some] using hs2
            | none =>
              intro hs1 _ _
              dsimp only at hs1
              refine MainAcceptedAt.fallback c₁ a1 freshPair.2 hfb hpolyNone hfr' (hfc₁ ▸ hfreshAcc) hm₁ hb₁ hreg₁ hsp₁ hacc₁ hs1 (Or.inl ?_)
              cases h' : r.regional with
              | none => rfl
              | some p => simp only [regional, h', Option.map_some, reduceCtorEq] at hR
          | refused w =>
            intro hs1 _ hmo'
            unfold SourceClaimJson.tryClosedSpec at hs1 hmo'
            by_cases hcond : (true && !r.fresh && r.confinedEntry == {} && r.effectSpec.isNone && r.regional.isNone) = true
            · simp only [hcond, ↓reduceIte] at hs1 hmo'
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at hcond
              obtain ⟨⟨⟨⟨_, _⟩, hceEmpty⟩, hspNone⟩, hregNone⟩ := hcond
              generalize hw2 : walk .fallback none none (some (closedSpecFallbackGoal G r confOwned freshPair.1 true confOwnedArr)) = W2 at hs1 hmo'
              obtain ⟨o2, n2, a2, t2⟩ := W2
              cases o2 with
              | accepted =>
                dsimp only at hs1
                obtain ⟨c2, hm2, hb2, hrg2, hsg2, hp2, hfc2, hf2, hres2⟩ :=
                  mk .fallback none none (some (closedSpecFallbackGoal G r confOwned freshPair.1 true confOwnedArr)) (by rw [hw2])
                exact MainAcceptedAt.closedSpec c2 a2 freshPair.2 hfb hpolyNone hregNone hfr' hceEmpty hspNone (hfc2 ▸ hfreshAcc) hm2 hb2 hrg2
                  (by rw [hsg2]; rfl) ⟨⟨n2, t2, by rw [hres2, hw2]⟩, hf2, hp2⟩ hs1
              | refused _ lacks _ => cases lacks <;> simp at hmo'
              | _ => simp at hmo'
            · simp only [hcond] at hmo'
              simp at hmo'
          | _ => intro _ _ hmo'; simp [SinglePass.Outcome.asRefusal] at hmo'
        · intro _ _ hmo'; simp [SinglePass.Outcome.asRefusal] at hmo'
      · rename_i o₀' hne
        intro hs1 _ hmo'
        unfold SourceClaimJson.tryRegionalSpec at hs1 hmo'
        cases o₀ with
        | accepted =>
          dsimp only at hs1
          obtain ⟨c, hm, hb, hrg, hsg, hp, hfc, hf, hres⟩ := mk .footprint bound regional (buildSpecGoal G r confOwned freshPair.1 true confOwnedArr) (by rw [hrun0])
          exact MainAcceptedAt.direct c after₀ freshPair.2 hpolyNone (hfc ▸ hfreshAcc) hm (hb.trans rfl) (by rw [hrg]; exact hspec) (by rw [hsg]; exact hsof)
            ⟨⟨counts₀, trace₀, by rw [hres, hrun0]⟩, hf, hp⟩ hs1
        | _ =>
          cases hrr : r.regional with
          | none =>
            simp [hrr, SinglePass.Outcome.asRefusal] at hmo'
          | some p =>
            obtain ⟨Φ, regions⟩ := p
            simp only [hrr] at hs1 hmo'
            by_cases hcond : (fb && !r.fresh && !r.freshRegion && !r.freshObj && r.effectSpec.isNone &&
                r.footprint == Footprints.Closed.top && !r.onThrow) = true
            · simp only [hcond, ↓reduceIte] at hs1 hmo'
              simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, beq_iff_eq] at hcond
              obtain ⟨⟨⟨⟨⟨⟨hfb, hfr⟩, hfrReg⟩, hfrObj⟩, hspNone⟩, hfp⟩, hot⟩ := hcond
              generalize hw2 : walk .regions none none (some (regionalSpecFallbackGoal G r Φ regions confOwned freshPair.1 true confOwnedArr)) = W2 at hs1 hmo'
              obtain ⟨o2, n2, a2, t2⟩ := W2
              cases o2 with
              | accepted =>
                dsimp only at hs1
                obtain ⟨c, hm, hb, hrg, hsg, hp, hfc, hf, hres⟩ :=
                  mk .regions none none (some (regionalSpecFallbackGoal G r Φ regions confOwned freshPair.1 true confOwnedArr)) (by rw [hw2])
                exact MainAcceptedAt.regionalSpec Φ regions c a2 freshPair.2 hfb hpolyNone hrr hfr hfrReg hfrObj hspNone hfp hot (hfc ▸ hfreshAcc) hm hb hrg
                  (by rw [hsg]; rfl) ⟨⟨n2, t2, by rw [hres, hw2]⟩, hf, hp⟩ hs1
              | refused _ lacks _ => cases lacks <;> simp [SinglePass.Outcome.asRefusal] at hmo'
              | _ =>
                simp [SinglePass.Outcome.asRefusal] at hmo'
            · simp [hcond, SinglePass.Outcome.asRefusal] at hmo'
    split at h
    · rename_i Φ regions hr
      split at h
      · have := except_pure_ok h; subst this; simp [MemberRun.accepted] at hacc
      · rename_i hc
        refine hjp (fun Φ' regions' hr' => ?_) m h hacc
        rw [hr] at hr'; cases hr'
        simpa only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_false', and_assoc] using hc
    · rename_i hr
      exact hjp (fun Φ' regions' hr' => absurd hr' (hr Φ' regions')) m h hacc

/-- **What an accepted graph run establishes** (proved,
`passMemberGraph_accepted` framing no node, the fallback allowed): the
member's plan, conditions, code runs and main runs as `MemberAccepted`
states them. -/
theorem passMemberGraph_sound (f : FilePlans) (fuel : Nat) (compare : Bool) (debugNode repeats : Nat)
    (given : Option (Std.HashMap String Json)) (observe : Option String) (counting : Bool) (j : Nat) m
    (h : f.passMemberGraph fuel j compare debugNode repeats given observe counting = .ok m) (hacc : m.accepted = true) :
    MemberAccepted f j := by
  cases passMemberGraph_accepted f fuel compare debugNode repeats given observe counting j [] true m h hacc with
  | ordinary name pos r accCodes a₀ a₁ hp hq hd hr hcov hc hm => exact .ordinary name pos r accCodes a₀ a₁ hp hq hd hr hcov hc hm
  | qualified name pos r q c a₀ after hp hq hd hf ho hfr he hr hsp hfrReg hfrObj hpp hpoly hc hm hb hrg hspC hfc hacc hs =>
    exact .qualified name pos r q c a₀ after hp hq hd hf ho hfr he hr hsp hfrReg hfrObj hpp hpoly hc hm hb hrg hspC hfc hacc hs

/-- **What an accepted member run establishes** (proved): a member's run
is `passMemberGraph`'s. -/
theorem passMember_sound : PassMemberSound := by
  intro f fuel compare debugNode repeats given observe counting j m h hacc
  unfold FilePlans.passMember at h
  exact passMemberGraph_sound f fuel compare debugNode repeats given observe counting j m h hacc

/-- **H3** (proved): `passGroup` accepting a group makes every member
`MemberAccepted`, at every value of every argument. -/
theorem passGroupChecks : PassGroupChecks := passGroupChecks_of_sound passMember_sound

end Verification.SourceClaimJson.PassUnit
