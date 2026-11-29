module

public import Verification.Programs.TolerantFramesWrites

@[expose] public section

/-! # Tolerant frames: the pass's selected output under its own tree check

The pass takes a step's output from `Checker.select` (`SinglePass.lean` 1260
for a direct call, 1335 for every writing step) or from the search, whose
output is `select`'s (`CertificateProducer.expressionEffectUsing`, its last
loop). `Checker.steps`' `select` skips the derivation's tree check
(`tree := false`), and the pass checks the tree once (lines 1271–1282): by
`checkTreeUsing … codes` or by `PromiseCalls.requiresTree`, both at the
step's knowledge (`passTreeOk`). This module states what that pair gives:

- `Checker.passSteps`: the base checker whose `run` is `Checker.steps`'
  `select` where `passTreeOk` holds; its soundness (`passSteps_sound`) covers
  the tree accepted by `requiresTree` alone (an `ordinary` step: the call's
  type; any other kind: impossible, `requiresTree` roots at a call) and
  `typedRead`'s optional-field branch with codes;
- `Checker.passOrdinary`: the layers of `Checker.ordinary` over that base
  (`ordinaryOver`); where `passTreeOk` holds, `Checker.ordinary`'s `select`
  is `passOrdinary`'s `run`, exactly (`ordinary_select_eq`), so every
  theorem stated for a checker's `run` holds of the pass's selected output
  (`ordinary_select_sound`);
- `withSubtyping`'s `select` is its `run` (`withSubtyping_select`).

`typedRead`'s optional-field branch: the checker's `run` checks its tree with
no codes, the pass with codes; its output is sound with the codes
(`typedRead_optional_sound`), and no theorem here depends on `run` accepting
it. -/
namespace Verification.TolerantFrames
variable {ε : Verification.HeapKnowledge.EntryState}
open Verification Footprints HeapObservations
open Verification.SinglePass (Atom)

section Select
variable {ι : Type} [DecidableEq ι]
open ProgramTyping PositiveCertificates ProgramCertificates PositiveGraphs PositiveRules HeapExpressionRules

/-! ## The pass's tree check -/

/-- The derivation the pass checks (`SinglePass.lean` 1271–1273): a sliced
read's proof at the location's contract, else the step's proof. -/
def passTree : StepEvidence ι → Option (ProgramCertificates.Evidence ι)
  | .slicedRead _ _ _ e _ => some e
  | e => e.proof?

/-- The pass's tree check (`SinglePass.lean` 1276–1282, `selectChecks`
false): the derivation accepted by `checkTreeUsing` with the codes, or by
`requiresTree` at the step's knowledge. -/
def passTreeOk (G : NormalGraph ι) (images : InstanceImageCheck G) (k : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (e : StepEvidence ι) : Bool :=
  match passTree e with
  | some p => checkTreeUsing G images p codes sums || PromiseCalls.requiresTree G images k codes sums p
  | none => true

/-- A tree `checkTreeUsing` accepts passes the check at every knowledge: the
whole-facts `select` (line 1335) at a tree the narrow check (line 1276)
accepted by `checkTreeUsing`. -/
theorem passTreeOk_of_tree {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {e : StepEvidence ι}
    (ht : ∀ p, passTree e = some p → checkTreeUsing G images p codes sums = true) (k : HeapKnowledge.Knowledge) :
    passTreeOk G images k codes sums e = true := by
  unfold passTreeOk
  split
  · rename_i p hp; simp [ht p hp]
  · rfl

/-- A term of a call or a construction. -/
def callTerm : Tm → Bool
  | .invoke .. | .construct .. => true
  | _ => false

/-- **`requiresApp` roots at a call**: its rule is `.app` or `.construct`,
whose local check fixes the claimed term's shape. -/
theorem requiresApp_term {G : NormalGraph ι} {images : InstanceImageCheck G} {k : HeapKnowledge.Knowledge}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {p : ProgramCertificates.Evidence ι}
    (hc : PromiseCalls.requiresApp G images k codes sums p = true) : callTerm (claim p).term = true := by
  obtain ⟨j, r, ps⟩ := p
  cases r <;> simp only [PromiseCalls.requiresApp, Bool.false_eq_true] at hc
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨-, hl⟩, -⟩, -⟩ := hc
    simp only [LocalUsing] at hl
    simp only [claim]
    split at hl
    · rename_i hj _; rw [hj]; rfl
    · exact hl.elim

/-- **`requiresTree` roots at a call**, possibly under one subsumption, which
keeps the term. -/
theorem requiresTree_term {G : NormalGraph ι} {images : InstanceImageCheck G} {k : HeapKnowledge.Knowledge}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {p : ProgramCertificates.Evidence ι}
    (hc : PromiseCalls.requiresTree G images k codes sums p = true) : callTerm (claim p).term = true := by
  unfold PromiseCalls.requiresTree at hc
  split at hc
  · rename_i j c q
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hl, ha⟩ := hc
    obtain ⟨-, hterm, -⟩ := hl
    have := requiresApp_term ha
    simp only [claim] at this ⊢
    rw [← hterm]; exact this
  · exact requiresApp_term hc

/-! ## `select` against `run` at the base -/

theorem checkedOutput_value_tree (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (m : Bool) (out : HeapKnowledge.Knowledge) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (b : Bool) :
    (checkedOutput G images e m out codes sums b).value =
      if m && (treeChecked G images e codes sums b).accepted then some out else none := by
  rw [checkedOutput, CheckResult.value_bind_const, CheckResult.accepted_ofBool, CheckResult.value_map_const]
  cases m <;> simp

theorem treeChecked_false (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    (treeChecked G images e codes sums false).accepted = true := rfl

theorem treeChecked_accepted {G : NormalGraph ι} {images : InstanceImageCheck G}
    {e : ProgramCertificates.Evidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (ht : checkTreeUsing G images e codes sums = true) (b : Bool) :
    (treeChecked G images e codes sums b).accepted = true := by
  cases b
  · rfl
  · exact ht

/-- **Where the pass's tree is accepted by `checkTreeUsing`, `select` is
`run`** at the base, for every kind but `typedRead` (whose optional-field
branch `run` checks with no codes). -/
theorem select_value_eq {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι}
    {k : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hnt : ∀ i q, e ≠ .typedRead i q)
    (ht : ∀ p, passTree e = some p → checkTreeUsing G images p codes sums = true) :
    (checkStepResult G images j k e codes sums (tree := false)).value =
      (checkStepResult G images j k e codes sums).value := by
  cases e with
  | typedRead i q => exact absurd rfl (hnt i q)
  | ordinary p | pure p | reading p | created p =>
    have h := ht p rfl
    simp only [checkStepResult, checkedOutput_value_tree, CheckResult.value_bind_const, treeChecked_accepted h]
  | allocated p =>
    have h := ht p rfl
    simp only [checkStepResult]
    rcases allocationSlots j.term with _ | s₁ <;> rcases mergeSlots j.term with _ | ⟨d, a, b⟩ <;>
      rcases spineSlots j.term with _ | s₃ <;>
      simp only [checkedOutput_value_tree, treeChecked_accepted h]
  | written i v R p =>
    have h := ht p rfl
    simp only [checkStepResult]
    rcases writeSlots j.term with _ | ⟨f, i', v'⟩ <;> simp only [checkedOutput_value_tree, treeChecked_accepted h]
  | slicedRead tag q i p sub =>
    have h := ht p rfl
    simp only [checkStepResult]
    rcases readSlot j.term with _ | ⟨f, i'⟩ <;> simp only [CheckResult.value_bind_const, treeChecked_accepted h]
  | _ => rfl

/-- The tree the pass checks is claimed at the step's context and term. -/
theorem select_claim_term {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι}
    {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {p : ProgramCertificates.Evidence ι}
    (hc : (checkStepResult G images j k e codes sums (tree := false)).value = some out)
    (hp : passTree e = some p) : (claim p).context = j.context ∧ (claim p).term = j.term := by
  cases e <;> simp only [passTree, StepEvidence.proof?, Option.some.injEq, reduceCtorEq] at hp <;> subst hp <;>
    simp only [checkStepResult, checkedOutput_value_tree, CheckResult.value_bind_const, treeChecked_false,
      Bool.and_true, CheckResult.accepted_ofBool] at hc
  all_goals (repeat' split at hc)
  all_goals try simp only [CheckResult.value_orElse, checkedOutput_value_tree, CheckResult.value_bind_const,
    treeChecked_false, Bool.and_true, CheckResult.accepted_ofBool] at hc
  all_goals (repeat' split at hc)
  all_goals simp_all

/-- **No kind but `ordinary` accepts a call's term.** -/
theorem select_call_none {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι}
    {k : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hcall : callTerm j.term = true) (hno : ∀ q, e ≠ .ordinary q) :
    (checkStepResult G images j k e codes sums (tree := false)).value = none := by
  obtain ⟨Γ, t, T⟩ := j
  cases t <;> simp only [callTerm, Bool.false_eq_true] at hcall
  all_goals
    cases e
    all_goals first
      | exact absurd rfl (hno _)
      | simp [checkStepResult, checkedOutput_value_tree, readSlot, writeSlots, allocationSlots, mergeSlots,
          spineSlots, Purity.pureTerm, Purity.inspectTerm, isVal, CheckResult.value_bind_const,
          CheckResult.fromOption, CheckResult.value_failure]

/-- **What `select` at the base and the pass's tree check give**: `run`'s
acceptance with the same output; or an `ordinary` step whose tree only
`requiresTree` accepts, output `ordinaryOutput`; or `typedRead`'s
optional-field branch with its tree accepted with the codes. -/
theorem passSteps_value {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι}
    {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hok : passTreeOk G images k codes sums e = true)
    (hc : (checkStepResult G images j k e codes sums (tree := false)).value = some out) :
    checkStepUsing G images j k e codes sums = some out ∨
    (∃ p, e = .ordinary p ∧ claim p = j ∧ out = ordinaryOutput k ∧
      PromiseCalls.requiresTree G images k codes sums p = true) ∨
    (∃ i p fld Ref, e = .typedRead i p ∧ claim p = j ∧ j.term = .readAt fld (.var i) ∧ j.context[i]? = some Ref ∧
      optionalOperand (expand G Ref) fld = true ∧ checkTreeUsing G images p codes sums = true ∧
      out = readFrame k i fld true) := by
  cases hpt : passTree e with
  | none =>
    left
    cases e <;> simp only [passTree, StepEvidence.proof?, reduceCtorEq] at hpt <;> exact hc
  | some p =>
    have hok' : (checkTreeUsing G images p codes sums || PromiseCalls.requiresTree G images k codes sums p) = true := by
      simpa [passTreeOk, hpt] using hok
    by_cases ht : checkTreeUsing G images p codes sums = true
    · by_cases hty : ∃ i q, e = .typedRead i q
      · obtain ⟨i, q, rfl⟩ := hty
        simp only [passTree, StepEvidence.proof?, Option.some.injEq] at hpt
        subst hpt
        simp only [checkStepResult] at hc
        split at hc
        · rename_i fld i' hslot
          simp only [CheckResult.value_orElse, checkedOutput_value_tree, treeChecked_false, Bool.and_true] at hc
          split at hc
          · rename_i hm
            left
            simp only [Option.orElse, Option.some.injEq] at hc
            subst hc
            simp only [checkStepUsing, checkStepResult, hslot, CheckResult.value_orElse, checkedOutput_value_tree,
              treeChecked_accepted ht, Bool.and_true, hm, ite_true, Option.orElse]
          · right; right
            simp only [Option.orElse] at hc
            split at hc
            · rename_i hm2
              simp only [decide_eq_true_eq] at hm2
              obtain ⟨hj, rfl, hany⟩ := hm2
              cases hi : j.context[i']? with
              | none => simp [hi] at hany
              | some Ref =>
                simp only [hi, Option.any_some] at hany
                cases hc
                exact ⟨i', q, fld, Ref, rfl, hj, readSlot_eq hslot, hi, hany, ht, rfl⟩
            · cases hc
        · cases hc
      · left
        have hnt : ∀ i q, e ≠ .typedRead i q := fun i q h => hty ⟨i, q, h⟩
        rw [checkStepUsing, ← select_value_eq hnt (fun p' hp' => by rw [hpt] at hp'; cases hp'; exact ht)]
        exact hc
    · have hreq : PromiseCalls.requiresTree G images k codes sums p = true := by simpa [ht] using hok'
      have hcall := requiresTree_term hreq
      rw [(select_claim_term hc hpt).2] at hcall
      by_cases hord : ∃ q, e = .ordinary q
      · obtain ⟨q, rfl⟩ := hord
        simp only [passTree, StepEvidence.proof?, Option.some.injEq] at hpt
        subst hpt
        right; left
        simp only [checkStepResult, checkedOutput_value_tree, treeChecked_false, Bool.and_true] at hc
        split at hc
        · rename_i hm
          simp only [decide_eq_true_eq] at hm
          cases hc
          exact ⟨q, rfl, hm.1, rfl, hreq⟩
        · cases hc
      · rw [select_call_none hcall (fun q h => hord ⟨q, h⟩)] at hc
        cases hc

/-- **`typedRead`'s optional-field branch is sound with the codes**: where
the pass's tree check accepts the read's derivation with the codes
(`checkTreeUsing … codes`) at the read `fld` of slot `i` of a type with that
field optional, the output `readFrame k i fld true` holds after the read.
This is the branch the checker's `run` checks with no codes; the pass's
selection reaches it by `passSteps_value`'s third case alone. -/
theorem typedRead_optional_sound {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι}
    {k : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {i : Nat}
    {p : ProgramCertificates.Evidence ι} {fld : PropKey} {Ref : Ty ι}
    (hj : claim p = j) (ht : j.term = .readAt fld (.var i)) (hi : j.context[i]? = some Ref)
    (hopt : optionalOperand (expand G Ref) fld = true) (htree : checkTreeUsing G images p codes sums = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePost (excOf G) (meaning G j.type) (fun h' v => HeapKnowledge.Holds (readFrame k i fld true) ε (push v ρ) h') n W h
      (instantiate 0 ρ j.term) := by
  have typed := checkTreeUsing_sound p htree hcodes hsums
  rw [hj, ht] at typed
  rw [ht] at href ⊢
  simpa [instantiate] using optionalRead_sound typed hi hopt he hk hw hh (by simpa [instantiate] using href)

/-- **The base's selected output under the pass's tree check is sound**: the
consequence `Checker.sound` states for `run`. -/
theorem passSteps_sound {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι}
    {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hok : passTreeOk G images k codes sums e = true)
    (hc : (checkStepResult G images j k e codes sums (tree := false)).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) (hρ : (∃ i v R q, e = .written i v R q) → RootsOk W ρ) :
    SafePost (excOf G) (meaning G j.type) (fun h' v => HeapKnowledge.Holds out ε (push v ρ) h') n W h
      (instantiate 0 ρ j.term) := by
  rcases passSteps_value hok hc with hu | ⟨p, rfl, hj, rfl, hreq⟩ | ⟨i, p, fld, Ref, rfl, hj, ht, hi, hopt, htree, rfl⟩
  · exact checkStep_sound hu hcodes hsums he hk hw hh href hρ
  · obtain ⟨eff, -, hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums p hreq
    subst hj
    apply of_value_property _ (erase (hs he hk hw hh href))
    intro _ _ heap v _
    exact ordinaryOutput_holds hk v heap
  · exact typedRead_optional_sound hj ht hi hopt htree hcodes hsums he hk hw hh href

/-! ## The checker the pass's selection runs -/

/-- The base checker whose `run` is `Checker.steps`' `select` where the
pass's tree check holds. -/
@[nospecialize] def passSteps (G : NormalGraph ι) (images : InstanceImageCheck G) : Checker G images where
  run := fun j k e codes sums =>
    if passTreeOk G images k codes sums e then checkStepResult G images j k e codes sums (tree := false) else failure
  sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hρ
    split at hc
    · exact passSteps_sound ‹_› hc hcodes hsums he hk hw hh href fun _ => hρ
    · cases hc
  normal := fun _ _ e _ _ => stepsNormal e
  normal_sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hn
    obtain ⟨hord, hwr⟩ := stepsNormal_empty hn
    split at hc
    · rename_i hok
      have hs := erase (passSteps_sound hok hc hcodes hsums he hk hw hh href
        fun ⟨i, v, R, q, hq⟩ => absurd hq (hwr i v R q))
      rcases passSteps_value hok hc with hu | ⟨p, rfl, -⟩ | ⟨i, p, fld, Ref, rfl, -, ht, hi, -⟩
      · exact base_keeps hu hord hwr hcodes hsums he hk hw hh href
      · exact absurd rfl (hord p)
      · refine inspection_keeps hs ?_ hw hh
        rw [ht]
        simpa [instantiate, Purity.inspectTerm] using
          slot_inspect he (List.getElem?_eq_some_iff.mp hi).1
    · cases hc

/-- The layers of `Checker.ordinary` over a base checker. -/
@[nospecialize] def ordinaryOver {G : NormalGraph ι} {images : InstanceImageCheck G} (base : Checker G images) :
    Checker G images :=
  base.keepingCalls.keepingOwnCalls.allocatingCalls.requiringCalls.elementCalls.ensuringCalls
    |>.negatingSlots.indexing.boundedWrites.keepingStable

/-- `Checker.ordinary`'s layers over `passSteps`. -/
@[nospecialize] def passOrdinary (G : NormalGraph ι) (images : InstanceImageCheck G) : Checker G images :=
  ordinaryOver (passSteps G images)

/-- **Under the pass's tree check, `Checker.ordinary`'s `select` is
`passOrdinary`'s `run`**: every layer reads its base at the same step. -/
theorem ordinary_select_eq {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι}
    {k : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hok : passTreeOk G images k codes sums e = true) :
    (Checker.ordinary G images).select j k e codes sums = (passOrdinary G images).run j k e codes sums := by
  simp only [Checker.ordinary, passOrdinary, ordinaryOver, Checker.keepingStable, Checker.boundedWrites,
    Checker.indexing, Checker.emptyArrays, Checker.negatingSlots, Checker.ensuringCalls, Checker.elementCalls,
    Checker.requiringCalls, Checker.allocatingCalls, Checker.keepingOwnCalls, Checker.keepingCalls,
    Checker.steps, passSteps, hok, ite_true]

/-- **The pass's selected output is `passOrdinary`'s `run`**: the premise
every step theorem of this development takes of a checker's `run`. -/
theorem select_run {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι}
    {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hok : passTreeOk G images k codes sums e = true)
    (hsel : ((Checker.ordinary G images).select j k e codes sums).value = some out) :
    ((passOrdinary G images).run j k e codes sums).value = some out := by
  rw [← ordinary_select_eq hok]; exact hsel

/-- **The pass's selected output is sound**: from the Boolean conditions the
pass evaluates (`select` at line 1260 or 1335, the tree check at 1276–1282),
the conclusion `Checker.sound` states for `run`. -/
theorem ordinary_select_sound {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι}
    {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hok : passTreeOk G images k codes sums e = true)
    (hsel : ((Checker.ordinary G images).select j k e codes sums).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) (hρ : RootsOk W ρ) :
    SafePost (excOf G) (meaning G j.type) (fun h' v => HeapKnowledge.Holds out ε (push v ρ) h') n W h
      (instantiate 0 ρ j.term) :=
  (passOrdinary G images).sound (select_run hok hsel) hcodes hsums he hk hw hh href hρ

/-- **A qualified body's `select` is its `run`** (`selectChecks`, line 1276). -/
theorem withSubtyping_select {G : NormalGraph ι} {images : InstanceImageCheck G} (subtyping : BodySubtyping G)
    (ord : ∀ {A B p}, PositiveCertificates.checkUsing G images A B p = true → subtyping.check A B p = true) :
    (Checker.withSubtyping G images subtyping ord).select = (Checker.withSubtyping G images subtyping ord).run := rfl

/-! ## The pass's checker

The pass runs a `SinglePass.PassChecker`: `ordinary`, whose `select` takes a
derivation as given and whose tree the pass checks, or `qualified`, whose
`select` is its `run` (`PassChecker.select_eq_run`). Its tree check at the
step's facts (`SinglePass.lean` 1325–1333) is `passTreeCheck`; before a
writing step's `select` over every fact, a tree only `requiresTree` accepted
is checked again there (1386–1388, `passWholeCheck`). -/

variable {G : NormalGraph ι} {images : InstanceImageCheck G}

/-- The pass's tree check at the step's facts `kE` (`SinglePass.lean`
1325–1333): `none` where the pass refuses the step, else `some pre` with
`pre` the tree only `requiresTree` accepted (`preconditioned`), if any. A
checker whose `select` is its `run` checks no tree here. -/
def passTreeCheck (pc : SinglePass.PassChecker G images) (kE : HeapKnowledge.Knowledge) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (e : StepEvidence ι) : Option (Option (ProgramCertificates.Evidence ι)) :=
  match (if pc.selectChecks then none else passTree e) with
  | none => some none
  | some p =>
    if checkTreeUsing G images p codes sums then some none
    else if PromiseCalls.requiresTree G images kE codes sums p then some (some p) else none

/-- The pass's check over every fact `kE'` before a writing step's `select`
(`SinglePass.lean` 1386–1388): the tree only `requiresTree` accepted at the
step's facts is accepted by `requiresTree` at `kE'`. -/
def passWholeCheck (G : NormalGraph ι) (images : InstanceImageCheck G) (kE' : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) : Option (ProgramCertificates.Evidence ι) → Bool
  | some p => PromiseCalls.requiresTree G images kE' codes sums p
  | none => true

/-- The checker whose `run` the pass's selected output is: `passOrdinary`
for the ordinary checker, the qualified body's checker itself. -/
@[nospecialize] def passRunChecker : SinglePass.PassChecker G images → Checker G images
  | .ordinary => passOrdinary G images
  | .qualified s o => Checker.withSubtyping G images s o
  | .extended c => c

/-- **The pass's tree check gives `passTreeOk` at the step's facts**, for the
ordinary checker. -/
theorem passTreeCheck_ok {pc : SinglePass.PassChecker G images} {kE : HeapKnowledge.Knowledge} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {e : StepEvidence ι} {pre : Option (ProgramCertificates.Evidence ι)}
    (hc : passTreeCheck pc kE codes sums e = some pre) (hs : pc.selectChecks = false) :
    passTreeOk G images kE codes sums e = true := by
  unfold passTreeCheck at hc
  rw [hs] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  unfold passTreeOk
  split at hc
  · rename_i hp; rw [hp]
  · rename_i p hp
    rw [hp]
    split at hc
    · rename_i ht; simp [ht]
    · split at hc
      · rename_i hr; simp [hr]
      · cases hc

/-- **The pass's two checks give `passTreeOk` over every fact** (the premise
of `ordinary_select_eq` at a writing step's `select`, `SinglePass.lean`
1390): a tree `checkTreeUsing` accepted passes at every knowledge, and a tree
only `requiresTree` accepted at `kE` is checked again at `kE'`. -/
theorem passWholeCheck_ok {pc : SinglePass.PassChecker G images} {kE kE' : HeapKnowledge.Knowledge}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {e : StepEvidence ι}
    {pre : Option (ProgramCertificates.Evidence ι)}
    (hc : passTreeCheck pc kE codes sums e = some pre) (hw : passWholeCheck G images kE' codes sums pre = true)
    (hs : pc.selectChecks = false) : passTreeOk G images kE' codes sums e = true := by
  unfold passTreeCheck at hc
  rw [hs] at hc
  simp only [Bool.false_eq_true, ite_false] at hc
  unfold passTreeOk
  split at hc
  · rename_i hp; rw [hp]
  · rename_i p hp
    rw [hp]
    split at hc
    · rename_i ht; simp [ht]
    · split at hc
      · cases hc; simp only [passWholeCheck] at hw; simp [hw]
      · cases hc

/-- **The pass's selected output is its checker's `run`**: where the
checker's `select` checks nothing, under `passTreeOk`, `passOrdinary`'s `run`
(`select_run`); a qualified body's `select` is its `run`. -/
theorem pass_select_run {pc : SinglePass.PassChecker G images} {j : Sequent ι} {k out : HeapKnowledge.Knowledge}
    {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hok : pc.selectChecks = false → passTreeOk G images k codes sums e = true)
    (hsel : (pc.checker.select j k e codes sums).value = some out) :
    ((passRunChecker pc).run j k e codes sums).value = some out := by
  cases pc with
  | ordinary => exact select_run (hok rfl) hsel
  | qualified s o => exact hsel
  | extended c => exact hsel

/-- **The output the pass applies at a step over its own facts is its
checker's `run`**: from the tree check (`passTreeCheck`) and `select` at the
step's facts (`SinglePass.lean` 1302, 1313). -/
theorem pass_select_narrow {pc : SinglePass.PassChecker G images} {j : Sequent ι} {kE out : HeapKnowledge.Knowledge}
    {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {pre : Option (ProgramCertificates.Evidence ι)}
    (hc : passTreeCheck pc kE codes sums e = some pre)
    (hsel : (pc.checker.select j kE e codes sums).value = some out) :
    ((passRunChecker pc).run j kE e codes sums).value = some out :=
  pass_select_run (passTreeCheck_ok hc) hsel

/-- **The output the pass applies at a writing step is its checker's `run`
over every fact**: from the tree check at the step's facts, the check over
every fact (`passWholeCheck`) and `select` over every fact (`SinglePass.lean`
1390). -/
theorem pass_select_whole {pc : SinglePass.PassChecker G images} {j : Sequent ι} {kE kE' out : HeapKnowledge.Knowledge}
    {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {pre : Option (ProgramCertificates.Evidence ι)}
    (hc : passTreeCheck pc kE codes sums e = some pre) (hw : passWholeCheck G images kE' codes sums pre = true)
    (hsel : (pc.checker.select j kE' e codes sums).value = some out) :
    ((passRunChecker pc).run j kE' e codes sums).value = some out :=
  pass_select_run (passWholeCheck_ok hc hw) hsel

/-- **The pass's checker and the checker whose `run` its selection is state
one normal effect**: the layers read the same base effect. -/
theorem passRunChecker_normal (pc : SinglePass.PassChecker G images) :
    (passRunChecker pc).normal = pc.checker.normal := by
  cases pc <;> rfl

/-- **The pass's selected output is sound**, at either checker: the
conclusion `Checker.sound` states for `run`. -/
theorem pass_select_sound {pc : SinglePass.PassChecker G images} {j : Sequent ι} {k out : HeapKnowledge.Knowledge}
    {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hok : pc.selectChecks = false → passTreeOk G images k codes sums e = true)
    (hsel : (pc.checker.select j k e codes sums).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) (hρ : RootsOk W ρ) :
    SafePost (excOf G) (meaning G j.type) (fun h' v => HeapKnowledge.Holds out ε (push v ρ) h') n W h
      (instantiate 0 ρ j.term) :=
  (passRunChecker pc).sound (pass_select_run hok hsel) hcodes hsums he hk hw hh href hρ

end Select

end Verification.TolerantFrames
