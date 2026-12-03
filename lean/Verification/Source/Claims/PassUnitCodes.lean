module

public import Verification.Source.Claims.PassUnit
public import Verification.Programs.CodeConditions

@[expose] public section

/-! # The single pass's unit theorem: the code table

The code requests of a unit, each passed over its own graph against the
codes admitted before it (`FilePlans.passGroup`'s loop over `r.codes`), and
the induction that makes the table they build sound
(`codesAccepted_sound`), the pass's counterpart of
`GraphCode.extendTable_sound`. -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore
open PositiveCertificates (InstanceImageCheck)
open HeapExpressionRules (Checker)
open CertificateProducer (Answered)

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- **A code request's run, as `passGroup` makes it**: its conditions hold,
an async code's signature admits every change (`RequestJson.asyncAdmits`), and a call
of the pass over its graph from its start, given its frame as inputs, at its
goal, its requirements as assertions, its entry indices, the codes `table`
admits, the ordinary checker, starting from the answers `a`, at its bound,
with no postcondition, separation or regional option, accepted leaving
`a'`. -/
def CodeRunAccepted (G : NormalGraph ι) (I : InstanceImageCheck G) (r : SourceRequest σ ι)
    (table : List (CodeEntry ι)) (q : CodeRequest ι) (ci : Nat) (a a' : Answered G) : Prop :=
  codeConditions q.entry = true ∧ RequestJson.asyncAdmits q.async q.entry.row.effect = true ∧
  ∃ c : RunCall G I, c.P = (codeRequest r q).program ∧ c.claims = q.claims ∧ c.start = q.entry.start ∧
    c.inputs = codeFrame q.entry.arity q.entry.row q.entry.captures q.entry.spine ∧ c.goal = q.entry.goal ∧ c.assertions = (codeHintsAt r ci).requirements ∧
    c.entryIndices = GraphCode.codeEntryIndices q.entry ∧ c.codes = GraphCode.admits table ∧
    c.passChecker = .ordinary ∧ c.answers = a ∧ c.bound = codeBound q.entry ∧ c.ensures = [] ∧
    c.entrySeparation = {} ∧ c.regional = none ∧ c.effectSpec = none ∧ c.confinement = none ∧ c.Accepts a'

/-- The code requests `rest` (with their positions) accepted in order, each
against `table` and the codes accepted before it, the answers threaded from
`a` to `a'`. -/
def CodesAccepted (G : NormalGraph ι) (I : InstanceImageCheck G) (r : SourceRequest σ ι) :
    List (CodeEntry ι) → List (CodeRequest ι × Nat) → Answered G → Answered G → Prop
  | _, [], a, a' => a' = a
  | table, (q, ci) :: rest, a, a' => ∃ a₁, CodeRunAccepted G I r table q ci a a₁ ∧
      CodesAccepted G I r (table ++ [q.entry]) rest a₁ a'

end

section
variable {ι : Type}

/-- The goal a code's graph is checked at is its signature's result, its
promise included (as in `GraphCode.codeChecked_sound`). -/
theorem code_goal (G : NormalGraph ι) (c : CodeEntry ι) (L : List Tm) :
    GoalHolds G c.goal (c.goal.argument (envOf L .nul)) =
      c.row.effect.result (meaning G c.row.result) (framePromised c.row.effect (frameOffset c.spine) L) := by
  rcases hpr : c.row.effect.promise with _ | (p | p)
  · have hg : c.goal = .plain c.row.result := by simp [CodeEntry.goal, hpr]
    rw [hg, CallEffects.Effect.result_none hpr]
    rfl
  · have hg : c.goal = .guards c.row.result (frameOffset c.spine + p) := by
      simp [CodeEntry.goal, hpr]
    rw [hg]
    simp only [CallEffects.Effect.result, framePromised, hpr, CallEffects.TypePromise.result,
      CallEffects.TypePromise.param]
    rfl
  · have hg : c.goal = .asserts c.row.result (frameOffset c.spine + p) := by
      simp [CodeEntry.goal, hpr]
    rw [hg]
    simp only [CallEffects.Effect.result, framePromised, hpr, CallEffects.TypePromise.result,
      CallEffects.TypePromise.param]
    rfl

/-- **A code's run from a frame** (proved): a code whose graph is safe at every
assignment from `inputs`, the separation `sep` and the entry facts `indices`
at `goal`, and within its bound (`codeRunBound`) where it has one, run as its
node lists from any frame `(L, d)` meeting those entry conditions, is safe at
`goal`, returning within its normal exit's bound with a fresh result where the
signature states one and throwing within its exceptional exit's bound
(`exitBounds`). With no bound, both exits' bounds are `⊤` and every run keeps
the old locations, or a pure body changes nothing; with one, the run checked
within both exits' bounds (`RunBound`), an exceptional bound of `⊤` met by the
heap's growth. Shared by code requests (`codeSpec_of_clauses`), module rows
(`rowSpec_of_clauses`) and receiverless module rows (`receiverDropSound`). -/
theorem codeRun_of_clauses {G : NormalGraph ι} {c : CodeEntry ι}
    {inputs : List (Ty ι)} {sep : HeapSeparation.Separation}
    {indices : List HeapKnowledge.IndexAtom} {goal : ControlFlow.Goal ι}
    {comp : ComponentTag}
    (hsafeG : ∀ η n W h ρ, EntryHolds (reassign G η) inputs sep indices ρ n W h →
      (∀ node ∈ GraphCode.program c.exprs c.conts, RefsOk W node.expression) → (∀ i, RefsOk W (ρ i)) →
      SafeGraph (excOf (reassign G η)) (GraphCode.program c.exprs c.conts)
        (GoalHolds (reassign G η) goal (goal.argument ρ)) n W h (.at c.start ρ))
    (hboundG : ∀ Φ Ψ fresh, codeRunBound c = some (⟨Φ, Ψ⟩, fresh) → ∀ η n W h L d,
      EntryHolds (reassign G η) inputs sep indices (envOf L d) n W h →
      RefsOk W (.goto c.exprs c.conts c.start L d comp) →
      (∀ v ∈ L, isVal v = true) → isVal d = true →
      HeapObservations.SafePostExc (excOf (reassign G η))
        (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
        (fun h' v => Φ.Holds h h' ∧ (fresh = true → Footprints.FreshAt h.length v))
        (fun h' => Ψ ≠ .top → Ψ.Holds h h') n W h (.goto c.exprs c.conts c.start L d comp)) :
    ∀ η n W heap L d,
      EntryHolds (reassign G η) inputs sep indices (envOf L d) n W heap →
      RefsOk W (.goto c.exprs c.conts c.start L d comp) →
      (∀ v ∈ L, isVal v = true) → isVal d = true →
      HeapObservations.SafePostExc (excOf (reassign G η))
        (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
        (fun h' v => (exitBounds c.row.effect).normal.Holds heap h' ∧
          (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v))
        (fun h' => (exitBounds c.row.effect).exceptional.Holds heap h') n W heap
        (.goto c.exprs c.conts c.start L d comp) := by
  intro η n W heap L d hentry href hvalues hd
  have hgraph := hsafeG η n W heap (envOf L d) hentry (GraphCode.program_refs (GraphCode.goto_refs href).1)
    (GraphCode.goto_refs href).2
  have hsafe : Safe (excOf (reassign G η)) (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
      n W heap (.goto c.exprs c.conts c.start L d comp) :=
    GraphCode.safe_of_sim n W heap .goto (GraphCode.goto_refs href).1 hgraph
  by_cases htop : ((exitBounds c.row.effect).normal == .top && (exitBounds c.row.effect).exceptional == .top &&
      !c.row.effect.schema.normal.freshResult) = true
  · -- Both exits' bounds `⊤` and no fresh result: the run is given no
    -- bound, and every run keeps the old locations on either exit.
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at htop
    have hg := SafePostExc.grow (b := heap.length) (Nat.le_refl _)
      (HeapObservations.SafePostExc.of_post (R := fun _ => True) (fun _ => trivial) (Footprints.Closed.top_safe hsafe))
    exact HeapObservations.SafePostExc.weaken
      (fun h' v hp => ⟨by rw [htop.1.1]; exact hp.1, fun hf => by simp [htop.2] at hf⟩)
      (fun h' hr => by rw [htop.1.2]; exact Footprints.Closed.holds_top.mpr hr.2) hg
  · by_cases hpure : c.row.effect.schema.normal.freshResult = false ∧ c.exprs.all Purity.pureTerm = true
    · -- A pure body changes nothing: within every bound.
      have hp : ∀ e ∈ c.exprs, Purity.pureTerm e = true := List.all_eq_true.mp hpure.2
      exact HeapObservations.SafePostExc.weaken
        (fun h' v hq => ⟨Footprints.Closed.Holds.mono (Footprints.Closed.empty_le _)
            hq, fun hf => by simp [hpure.1] at hf⟩)
        (fun h' hq => Footprints.Closed.Holds.mono (Footprints.Closed.empty_le _) hq)
        (CallEffects.pure_safe_exc (.goto hp hvalues hd) hsafe)
    · have hbound : codeRunBound c = some (⟨(exitBounds c.row.effect).normal, (exitBounds c.row.effect).exceptional⟩,
          c.row.effect.schema.normal.freshResult) := by
        have h1 := Bool.eq_false_iff.mpr htop
        have h2 : (!c.row.effect.schema.normal.freshResult && c.exprs.all Purity.pureTerm) = false := by
          cases hfr : c.row.effect.schema.normal.freshResult <;> cases hal : c.exprs.all Purity.pureTerm <;> simp_all
        simp only [codeRunBound, runBounds, h1, h2, Bool.false_or]
        rfl
      have hb := hboundG _ _ _ hbound η n W heap L d hentry href hvalues hd
      refine HeapObservations.SafePostExc.weaken (fun h' v hq => hq.1) (fun h' hq => ?_)
        (SafePostExc.grow (b := heap.length) (Nat.le_refl _) hb)
      -- A throw within the exceptional bound, or, where that is `⊤`, by
      -- the heap's growth.
      by_cases hex : (exitBounds c.row.effect).exceptional = .top
      · rw [hex]; exact Footprints.Closed.holds_top.mpr hq.2
      · exact hq.1 hex

/-- **A code safe from its frame, within its bound, meets its signature**
(proved): a code meeting its conditions, whose graph is safe at every
assignment from its frame (`codeFrame`) at its goal, and within its bound
(`codeBound`) where it has one, run as its node lists, is graph code at its
signature at every assignment: its run (`codeRun_of_clauses` at no
separation) establishes every postcondition its signature exports on both
exits (`codeObligations_sound`). -/
theorem codeSpec_of_clauses {G : NormalGraph ι} {c : CodeEntry ι}
    (hcond : codeConditions c = true)
    (hsafeG : ∀ η n W h ρ, EntryHolds (reassign G η) (codeFrame c.arity c.row c.captures c.spine) {}
      (GraphCode.codeEntryIndices c) ρ n W h →
      (∀ node ∈ GraphCode.program c.exprs c.conts, RefsOk W node.expression) → (∀ i, RefsOk W (ρ i)) →
      SafeGraph (excOf (reassign G η)) (GraphCode.program c.exprs c.conts)
        (GoalHolds (reassign G η) c.goal (c.goal.argument ρ)) n W h (.at c.start ρ))
    (hboundG : ∀ Φ Ψ fresh, codeBound c = some (⟨Φ, Ψ⟩, fresh) → ∀ η n W h L d comp,
      EntryHolds (reassign G η) (codeFrame c.arity c.row c.captures c.spine) {} (GraphCode.codeEntryIndices c)
        (envOf L d) n W h → RefsOk W (.goto c.exprs c.conts c.start L d comp) →
        (∀ v ∈ L, isVal v = true) → isVal d = true →
      HeapObservations.SafePostExc (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (fun h' v => Φ.Holds h h' ∧ (fresh = true → Footprints.FreshAt h.length v))
        (fun h' => Ψ ≠ .top → Ψ.Holds h h') n W h (.goto c.exprs c.conts c.start L d comp)) :
    ∀ η, c.Spec (reassign G η) := by
  intro η
  obtain ⟨harity, hbelow, _hreq, hx, hfr⟩ := codeConditions_spec hcond
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hcond
  have hof : o.freshResult = c.row.effect.schema.normal.freshResult := by
    have ho' := ho
    unfold codeObligations at ho'
    split at ho' <;> cases ho'
    rfl
  refine ⟨harity, hbelow, fun hs => ⟨allocStable_of_established hx (hfr hs), framesAtLocation_spec_none (hfr hs)⟩, ?_⟩
  intro n W heap L comp he hw hh href hvalues hpre r args _hframe
  have hrun := codeRun_of_clauses (c := c) (inputs := codeFrame c.arity c.row c.captures c.spine)
    (sep := {}) (indices := GraphCode.codeEntryIndices c) (goal := c.goal) (comp := comp) hsafeG
    (fun Φ Ψ fresh hb η n W h L d => hboundG Φ Ψ fresh (by rw [codeBound_eq hcond]; exact hb) η n W h L d comp)
    η n W heap L .nul ⟨he, HeapSeparation.empty_holds _, GraphCode.codeEntryIndices_holds hpre, hw, hh⟩
    href hvalues rfl
  rw [code_goal] at hrun
  rw [← hof] at hrun
  exact codeObligations_sound ho hw hh hrun

/-- **A code whose run guarantees its graph meets its signature** (proved):
a code meeting its conditions, whose graph is guaranteed at every assignment
from its frame (`codeFrame`), at its goal and its bound (`codeBound`), is
graph code at its signature at every assignment. The pass's counterpart of
`GraphCode.codeChecked_sound`: its premises are the guarantee and the
conditions, in place of the certificate check. -/
theorem codeSpec_of_guarantee {G : NormalGraph ι} {c : CodeEntry ι}
    {assertions : List (Nat × HeapKnowledge.Knowledge)}
    (hcond : codeConditions c = true)
    (hg : GraphGuarantee G (fun _ => True) (GraphCode.program c.exprs c.conts) c.start c.goal
      (codeFrame c.arity c.row c.captures c.spine) {} (GraphCode.codeEntryIndices c) assertions
      (codeBound c) [] none none none) :
    ∀ η, c.Spec (reassign G η) :=
  codeSpec_of_clauses hcond
    (fun η n W h ρ he hP hρ => hg.safe η trivial n W h ρ he trivial hP hρ)
    (fun _ _ _ hb η n W h L d comp he hgo hvals hd => hg.bounded _ _ _ hb c.exprs c.conts rfl η trivial n W h L d comp he trivial hgo hvals hd)

end

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- A sound summary table stays sound on a sub-table. -/
theorem summariesSound_sub {G : NormalGraph ι} {I : InstanceImageCheck G}
    {s t : List (ProgramCertificates.ReadSummary ι)} (hs : ∀ x ∈ s, x ∈ t)
    (ht : ProgramCertificates.SummariesSound G I t) : ProgramCertificates.SummariesSound G I s :=
  fun x hx => ht x (hs x hx)

/-- The table of codes admitting one entry more. -/
theorem codesSound_snoc {G : NormalGraph ι} {table : List (CodeEntry ι)} {e : CodeEntry ι}
    (ht : ProgramCertificates.CodesSound G (GraphCode.admits table)) (he : ∀ η, e.Spec (reassign G η)) :
    ProgramCertificates.CodesSound G (GraphCode.admits (table ++ [e])) := by
  intro c hc η
  simp only [GraphCode.admits, List.contains_append, Bool.or_eq_true, List.contains_cons,
    List.contains_nil, Bool.or_false, beq_iff_eq, List.contains_iff_mem] at hc
  rcases hc with hc | rfl
  · exact ht c (by simp [GraphCode.admits, hc]) η
  · exact he η

/-- The code runs keep the read summaries they start from (under
`RunKeepsSummaries`). -/
theorem codesAccepted_keeps {G : NormalGraph ι} {I : InstanceImageCheck G} {r : SourceRequest σ ι}
    (hkeep : RunKeepsSummaries ι) :
    ∀ {table rest a a'}, CodesAccepted G I r table rest a a' →
      ∀ s ∈ a.summaries.toList, s ∈ a'.summaries.toList
  | _, [], a, a', h => by
    simp only [CodesAccepted] at h; subst h; exact fun _ hs => hs
  | table, (q, ci) :: rest, a, a', h => by
    obtain ⟨a₁, ⟨_, _, c, -, -, -, -, -, -, -, -, -, hans, -, -, -, -, -, -, ⟨counts, trace, hres⟩, -⟩, hrest⟩ := h
    intro s hs
    have h1 := hkeep G I c s (hans ▸ hs)
    rw [hres] at h1
    exact codesAccepted_keeps hkeep hrest s h1

/-- **The table the pass builds is sound** (proved, under `RunSound` and
`RunKeepsSummaries`): code requests accepted in order, each against the
table of those before it, starting from a sound table, with the summaries
the last run leaves within a sound table, extend it to a sound table. The pass's counterpart of
`GraphCode.extendTable_sound`: each step's premise is an accepted run of
the pass (`CodeRunAccepted`) in place of `codeCheckedUsing`, and the
summaries are the final ones the wrapper checks. -/
theorem codesAccepted_sound {G : NormalGraph ι} {I : InstanceImageCheck G} {r : SourceRequest σ ι}
    (hrun : RunSound ι) (hkeep : RunKeepsSummaries ι)
    {final : List (ProgramCertificates.ReadSummary ι)} (hfinal : ProgramCertificates.SummariesSound G I final) :
    ∀ {table rest a a'}, CodesAccepted G I r table rest a a' →
      (∀ s ∈ a'.summaries.toList, s ∈ final) →
      ProgramCertificates.CodesSound G (GraphCode.admits table) →
      ProgramCertificates.CodesSound G (GraphCode.admits (table ++ rest.map (·.1.entry)))
  | table, [], a, a', _, _, ht => by simpa using ht
  | table, (q, ci) :: rest, a, a', h, hsub, ht => by
    obtain ⟨a₁, ⟨hcond, -, c, hP, -, hst, hin, hgoal, has, hidx, hcodes, hchk, hans, hbd, hens, hsep, hreg, hsp, hcf, hacc⟩,
      hrest⟩ := h
    have hsums : ProgramCertificates.SummariesSound G I a₁.summaries.toList :=
      summariesSound_sub (fun s hs => hsub s (codesAccepted_keeps hkeep hrest s hs)) hfinal
    have hscope : CheckerScope G I c.passChecker (fun _ => True) := hchk ▸ Verification.TolerantFrames.Target.CheckerScope.ordinary
    have hg := hrun G I c a₁ _ hacc hscope (hcodes ▸ ht) hsums
      (fun _ _ _ h => by rw [hreg] at h; cases h)
    rw [hP, hgoal, hst, hin, hsep, hidx, hbd, hens, hreg, hsp, hcf] at hg
    have hspec := codeSpec_of_guarantee hcond hg
    have := codesAccepted_sound hrun hkeep hfinal hrest hsub (codesSound_snoc ht hspec)
    simpa [List.append_assoc] using this

/-- **Each accepted code's graph is guaranteed** (proved, under `RunSound`
and `RunKeepsSummaries`): in the setting of `codesAccepted_sound`, every
code request of `rest` has the guarantee of its run, its requirements
included. -/
theorem codesAccepted_guarantees {G : NormalGraph ι} {I : InstanceImageCheck G} {r : SourceRequest σ ι}
    (hrun : RunSound ι) (hkeep : RunKeepsSummaries ι)
    {final : List (ProgramCertificates.ReadSummary ι)} (hfinal : ProgramCertificates.SummariesSound G I final) :
    ∀ {table rest a a'}, CodesAccepted G I r table rest a a' →
      (∀ s ∈ a'.summaries.toList, s ∈ final) →
      ProgramCertificates.CodesSound G (GraphCode.admits table) →
      ∀ p ∈ rest, GraphGuarantee G (fun _ => True) (GraphCode.program p.1.entry.exprs p.1.entry.conts)
        p.1.entry.start p.1.entry.goal (codeFrame p.1.entry.arity p.1.entry.row p.1.entry.captures p.1.entry.spine)
        {} (GraphCode.codeEntryIndices p.1.entry) (codeHintsAt r p.2).requirements (codeBound p.1.entry) [] none none none
  | _, [], _, _, _, _, _ => fun _ hp => nomatch hp
  | table, (q, ci) :: rest, a, a', h, hsub, ht => by
    obtain ⟨a₁, ⟨hcond, -, c, hP, -, hst, hin, hgoal, has, hidx, hcodes, hchk, hans, hbd, hens, hsep, hreg, hsp, hcf, hacc⟩,
      hrest⟩ := h
    have hsums : ProgramCertificates.SummariesSound G I a₁.summaries.toList :=
      summariesSound_sub (fun s hs => hsub s (codesAccepted_keeps hkeep hrest s hs)) hfinal
    have hscope : CheckerScope G I c.passChecker (fun _ => True) := hchk ▸ Verification.TolerantFrames.Target.CheckerScope.ordinary
    have hg := hrun G I c a₁ _ hacc hscope (hcodes ▸ ht) hsums
      (fun _ _ _ h => by rw [hreg] at h; cases h)
    rw [hP, hgoal, hst, hin, hsep, hidx, hbd, hens, hreg, hsp, has, hcf] at hg
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hg
    · exact codesAccepted_guarantees hrun hkeep hfinal hrest hsub (codesSound_snoc ht (codeSpec_of_guarantee hcond hg)) p hp

end

end Verification.SourceClaimJson.PassUnit
