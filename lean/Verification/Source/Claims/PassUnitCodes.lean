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
    c.entrySeparation = {} ∧ c.regional = none ∧ c.effectSpec = none ∧ c.confinement = none ∧
    c.freshCodes = [] ∧ c.Accepts a'

/-- The code requests `rest` (with their positions) accepted in order, each
against `table` and the codes accepted before it, the answers threaded from
`a` to `a'`. -/
def CodesAccepted (G : NormalGraph ι) (I : InstanceImageCheck G) (r : SourceRequest σ ι) :
    List (CodeEntry ι) → List (CodeRequest ι × Nat) → Answered G → Answered G → Prop
  | _, [], a, a' => a' = a
  | table, (q, ci) :: rest, a, a' => ∃ a₁, CodeRunAccepted G I r table q ci a a₁ ∧
      CodesAccepted G I r (table ++ [q.entry]) rest a₁ a'

/-- One verified inline closure for polymorphic call instantiation, accepted by
either a closed `EffectSpec` run or a `Join` wrapper polymorphic run. -/
inductive PolyCodeRunAccepted (G : NormalGraph ι) (I : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (pce : PolyCalls.PolyCodeEntry ι) (a a' : Answered G) : Prop where
  | closed (codeSpec : CallEffects.EffectSpec) (c : RunCall G I) :
      pce.entry.spine = none →
      pce.entry.arity ≤ pce.entry.row.arguments.length →
      pce.entry.row.effect.pre = [] →
      pce.entry.row.effect.promise = none →
      pce.kind = .closed codeSpec →
      c.P = GraphCode.program pce.entry.exprs pce.entry.conts →
      c.start = pce.entry.start →
      c.inputs = codeFrame pce.entry.arity pce.entry.row pce.entry.captures none →
      c.goal = pce.entry.goal →
      c.entryIndices = GraphCode.codeEntryIndices pce.entry ++ pce.entryFacts →
      c.entrySeparation = {} →
      c.codes = codes →
      c.passChecker = .ordinary →
      c.answers = a →
      c.bound = none →
      c.ensures = [] →
      c.regional = none →
      specOf c.effectSpec = some (codeSpec, false, false, false, {}) →
      Verification.TolerantFrames.Target.publicEntryOf c.confinement = none →
      c.freshCodes = [] →
      c.Accepts a' →
      PolyCodeRunAccepted G I codes pce a a'
  | wrapper (extra : CallEffects.EffectSpec) (capCbIdx : Nat) (codeBound : CallEffects.EffectSpec)
      (capNonEscaping : Bool)
      (g : PolyCalls.Goal) (conf : LocalConfinement.Table) (sp : PolyCalls.SelfPoly) (c : RunCall G I) :
      pce.entry.spine = none →
      pce.entry.arity ≤ pce.entry.row.arguments.length →
      pce.entry.row.effect.pre = [] →
      pce.entry.row.effect.promise = none →
      capCbIdx < pce.entry.captures.length →
      pce.kind = .wrapper extra capCbIdx codeBound capNonEscaping →
      g.selfPoly = some sp →
      sp.pe = { own := extra, bounds := [codeBound], callbacks := [{ param := 0, effectVar := 0, nonEscaping := capNonEscaping }] } →
      sp.cbEntrySlots = [(0, 1 + pce.entry.arity + capCbIdx)] →
      sp.receiverless = false →
      sp.confined = {} →
      sp.nParams = 1 + pce.entry.arity →
      conf.modHolders = none →
      c.P = GraphCode.program pce.entry.exprs pce.entry.conts →
      c.start = pce.entry.start →
      c.inputs = codeFrame pce.entry.arity pce.entry.row pce.entry.captures none →
      c.goal = pce.entry.goal →
      c.entryIndices = GraphCode.codeEntryIndices pce.entry ++ pce.entryFacts →
      c.entrySeparation = {} →
      c.codes = codes →
      c.passChecker = .ordinary →
      c.answers = a →
      c.bound = none →
      c.ensures = [] →
      c.regional = none →
      c.poly = some g →
      c.confinement = some conf →
      c.polyCodes = [] →
      c.AcceptsWalk a' →
      PolyCodeRunAccepted G I codes pce a a'

/-- Inline polymorphic closures accepted in order, threading read summaries. -/
def PolyCodesAccepted (G : NormalGraph ι) (I : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) :
    List (PolyCalls.PolyCodeEntry ι) → Answered G → Answered G → Prop
  | [], a, a' => a' = a
  | pce :: rest, a, a' => ∃ a₁, PolyCodeRunAccepted G I codes pce a a₁ ∧
      PolyCodesAccepted G I codes rest a₁ a'

/-- One verified fresh-capture local closure, accepted by `SinglePass.run`
against `EffectSpecCheck.captureFieldsSpec ce`. -/
def FreshCodeRunAccepted (G : NormalGraph ι) (I : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (ce : CodeEntry ι) (a a' : Answered G) : Prop :=
  ∃ c : RunCall G I,
    ce.spine = none ∧
    ce.arity ≤ ce.row.arguments.length ∧
    ce.row.effect.pre = [] ∧
    c.P = GraphCode.program ce.exprs ce.conts ∧
    c.start = ce.start ∧
    c.inputs = codeFrame ce.arity ce.row ce.captures none ∧
    c.goal = ce.goal ∧
    c.entryIndices = GraphCode.codeEntryIndices ce ∧
    c.entrySeparation = {} ∧
    c.codes = codes ∧
    c.passChecker = .ordinary ∧
    c.answers = a ∧
    c.bound = none ∧
    c.ensures = [] ∧
    c.regional = none ∧
    specOf c.effectSpec = some (EffectSpecCheck.captureFieldsSpec ce, false, false, false, {}) ∧
    Verification.TolerantFrames.Target.publicEntryOf c.confinement = none ∧
    c.freshCodes = [] ∧
    c.Accepts a'

/-- Verified fresh-capture local closures accepted in order, threading read summaries. -/
def FreshCodesAccepted (G : NormalGraph ι) (I : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) :
    List (CodeEntry ι) → Answered G → Answered G → Prop
  | [], a, a' => a' = a
  | ce :: rest, a, a' => ∃ a₁, FreshCodeRunAccepted G I codes ce a a₁ ∧
      FreshCodesAccepted G I codes rest a₁ a'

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
  obtain ⟨harity, hbelow, _hreq, hpoly, hx, hfr⟩ := codeConditions_spec hcond
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hcond
  have hof : o.freshResult = c.row.effect.schema.normal.freshResult := by
    have ho' := ho
    unfold codeObligations at ho'
    split at ho' <;> cases ho'
    rfl
  refine ⟨harity, hbelow, hpoly, fun hs => ⟨allocStable_of_established hx (hfr hs), framesAtLocation_spec_none (hfr hs), framesAtLocation_preservesClosedPublic_false hx (hfr hs)⟩, ?_⟩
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
    obtain ⟨a₁, ⟨_, _, c, -, -, -, -, -, -, -, -, -, hans, -, -, -, -, -, -, -, ⟨counts, trace, hres⟩, -⟩, hrest⟩ := h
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
    obtain ⟨a₁, ⟨hcond, -, c, hP, -, hst, hin, hgoal, has, hidx, hcodes, hchk, hans, hbd, hens, hsep, hreg, hsp, hcf, hfc_nil, hacc⟩,
      hrest⟩ := h
    have hsums : ProgramCertificates.SummariesSound G I a₁.summaries.toList :=
      summariesSound_sub (fun s hs => hsub s (codesAccepted_keeps hkeep hrest s hs)) hfinal
    have hscope : CheckerScope G I c.passChecker (fun _ => True) := hchk ▸ Verification.TolerantFrames.Target.CheckerScope.ordinary
    have hfc_s : EffectSpecCheck.FreshCodesSound G c.freshCodes := by rw [hfc_nil]; intro _ hx; cases hx
    have hg := hrun G I c a₁ _ hacc hscope (hcodes ▸ ht) hfc_s hsums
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
    obtain ⟨a₁, ⟨hcond, -, c, hP, -, hst, hin, hgoal, has, hidx, hcodes, hchk, hans, hbd, hens, hsep, hreg, hsp, hcf, hfc_nil, hacc⟩,
      hrest⟩ := h
    have hsums : ProgramCertificates.SummariesSound G I a₁.summaries.toList :=
      summariesSound_sub (fun s hs => hsub s (codesAccepted_keeps hkeep hrest s hs)) hfinal
    have hscope : CheckerScope G I c.passChecker (fun _ => True) := hchk ▸ Verification.TolerantFrames.Target.CheckerScope.ordinary
    have hfc_s : EffectSpecCheck.FreshCodesSound G c.freshCodes := by rw [hfc_nil]; intro _ hx; cases hx
    have hg := hrun G I c a₁ _ hacc hscope (hcodes ▸ ht) hfc_s hsums
      (fun _ _ _ h => by rw [hreg] at h; cases h)
    rw [hP, hgoal, hst, hin, hsep, hidx, hbd, hens, hreg, hsp, has, hcf] at hg
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hg
    · exact codesAccepted_guarantees hrun hkeep hfinal hrest hsub (codesSound_snoc ht (codeSpec_of_guarantee hcond hg)) p hp

/-- The polymorphic inline code runs keep the read summaries they start from. -/
theorem polyCodesAccepted_keeps {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} (hkeep : RunKeepsSummaries ι) :
    ∀ {pcs a a'}, PolyCodesAccepted G I codes pcs a a' →
      ∀ s ∈ a.summaries.toList, s ∈ a'.summaries.toList
  | [], a, a', h => by simp only [PolyCodesAccepted] at h; subst h; exact fun _ hs => hs
  | pce :: rest, a, a', ⟨a₁, hrun, hrest⟩ => by
    intro s hs
    have h1 : s ∈ a₁.summaries.toList := by
      cases hrun with
      | closed _ c _ _ _ _ _ _ _ _ _ _ _ _ _ hans _ _ _ _ _ _ hacc =>
        obtain ⟨⟨_, _, hres⟩, _, _⟩ := hacc
        have h := hkeep G I c s (hans ▸ hs)
        rwa [hres] at h
      | wrapper _ _ _ _ _ _ _ c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hans _ _ _ _ _ _ hacc =>
        obtain ⟨_, _, hres⟩ := hacc
        have h := hkeep G I c s (hans ▸ hs)
        rwa [hres] at h
    exact polyCodesAccepted_keeps hkeep hrest s h1

omit [Labels ι] in
private theorem caps_envOk {G : NormalGraph ι} {Cs : List (Ty ι)} {caps : List Val} {self : Val}
    {m : Nat} {V : WorldT m}
    (hlen : caps.length = Cs.length)
    (hsc_self : Scoped 0 self)
    (hcaps_ty : ∀ i (hi : i < caps.length), meaning G (Cs.getD i []) m V caps[i]) :
    EnvOk G Cs (envOf (caps ++ [self]) .nul) m V := by
  refine ⟨fun i => ?_, fun i A hA => ?_⟩
  · by_cases hi : i < caps.length
    · have hty := hcaps_ty i hi
      simpa [envOf, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, hi] using (meaning_value hty).2
    · by_cases heq : i = caps.length
      · subst heq; simpa [envOf, List.getD_eq_getElem?_getD] using hsc_self
      · have hge : (caps ++ [self]).length ≤ i := by simp; omega
        simp [envOf, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Scoped]
  · have hi : i < Cs.length := (List.getElem?_eq_some_iff.mp hA).1
    have hci : i < caps.length := by omega
    have hty := hcaps_ty i hci
    rw [List.getD_eq_getElem?_getD, hA, Option.getD_some] at hty
    simpa [envOf, List.getD_eq_getElem?_getD, List.getElem?_append_left hci, hci] using hty

omit [Labels ι] in
private theorem codeEntryIndices_empty_holds {e : CodeEntry ι} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {h : Heap} (hsp : e.spine = none) (hpre : e.row.effect.pre = []) :
    HeapKnowledge.IndexHolds ε (GraphCode.codeEntryIndices e) ρ h := by
  intro a ha
  simp [GraphCode.codeEntryIndices, hsp, hpre] at ha

private theorem parameters_take_of_le : ∀ {ar k : Nat} (_ : ar ≤ k) (xs : List Val),
    CallArguments.parameters ar (xs.take k) = CallArguments.parameters ar xs
  | 0, _, _, _ => rfl
  | _ + 1, 0, h, _ => by omega
  | ar + 1, k + 1, h, [] => rfl
  | ar + 1, k + 1, h, x :: xs => by
    simp [CallArguments.parameters, parameters_take_of_le (Nat.le_of_succ_le_succ h) xs]

/-- **Verified inline polymorphic closures are sound** (`PolyCalls.PolyCodesSound`). -/
theorem polyCodesAccepted_sound {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool}
    (hrun : RunSound ι) (hrunPoly : RunSoundPoly ι) (hkeep : RunKeepsSummaries ι)
    (ht : ProgramCertificates.CodesSound G codes)
    {final : List (ProgramCertificates.ReadSummary ι)} (hfinal : ProgramCertificates.SummariesSound G I final) :
    ∀ {pcs a a'}, PolyCodesAccepted G I codes pcs a a' →
      (∀ s ∈ a'.summaries.toList, s ∈ final) →
      PolyCalls.PolyCodesSound G pcs
  | [], _, _, _, _ => fun _ hp => nomatch hp
  | pce :: rest, a, a', ⟨a₁, hone, hrest⟩, hsub => by
    have hsums : ProgramCertificates.SummariesSound G I a₁.summaries.toList :=
      summariesSound_sub (fun s hs => hsub s (polyCodesAccepted_keeps hkeep hrest s hs)) hfinal
    have hrestS := polyCodesAccepted_sound hrun hrunPoly hkeep ht hfinal hrest hsub
    intro p hp
    rcases List.mem_cons.mp hp with heq | hp
    · subst p
      cases hone with
      | closed codeSpec c hsp harity hpre hprom hkind hP hst hin hgoal hidx hsep hcd hchk _ hbd hens hreg hspec hpub hfc_nil hacc =>
        refine ⟨hsp, ?_⟩
        rw [hkind]
        have hfc_s : EffectSpecCheck.FreshCodesSound G c.freshCodes := by rw [hfc_nil]; intro _ hx; cases hx
        have hg := hrun G I c a₁ (fun _ => True) hacc (hchk ▸ .ordinary) (hcd ▸ ht) hfc_s hsums
          (fun _ _ _ h => by rw [hreg] at h; cases h)
        rw [hP, hst, hin, hgoal, hsep, hidx, hbd, hens, hreg, hspec, hpub] at hg
        intro η m V h r_cb args_cb caps self comp hadm hok hr_v ha_v hc_v hs_v hsc_self hge_ref hr_t ha_t hclen hc_t hentryF
        have hcaps_ok : EnvOk (reassign G η) pce.entry.captures (envOf (caps ++ [self]) .nul) m V :=
          caps_envOk hclen hsc_self hc_t
        have hx : WExt (trunc m (Nat.le_refl m) V) V := by rw [trunc_id]; exact WExt_refl V
        have henv : EnvOk (reassign G η) (codeFrame pce.entry.arity pce.entry.row pce.entry.captures none)
            (envOf (r_cb :: CallArguments.parameters pce.entry.arity args_cb ++ (caps ++ [self])) .nul) m V := by
          rw [← parameters_take_of_le harity args_cb]
          exact frame_envOk harity hcaps_ok (Nat.le_refl m) hx hr_t ha_t
        have hidx_both : HeapKnowledge.IndexHolds
            ⟨envOf (r_cb :: CallArguments.parameters pce.entry.arity args_cb ++ (caps ++ [self])) .nul, h⟩
            (GraphCode.codeEntryIndices pce.entry ++ pce.entryFacts)
            (envOf (r_cb :: CallArguments.parameters pce.entry.arity args_cb ++ (caps ++ [self])) .nul) h := by
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact codeEntryIndices_empty_holds hsp hpre a ha
          · exact hentryF a ha
        have hentry : EntryHolds (reassign G η) (codeFrame pce.entry.arity pce.entry.row pce.entry.captures none)
            {} (GraphCode.codeEntryIndices pce.entry ++ pce.entryFacts)
            (envOf (r_cb :: CallArguments.parameters pce.entry.arity args_cb ++ (caps ++ [self])) .nul) m V h :=
          ⟨henv, HeapSeparation.empty_holds _, hidx_both, hadm, hok⟩
        have hsp_run := hg.specd codeSpec false false false {} rfl pce.entry.exprs pce.entry.conts rfl η trivial
          m V h (r_cb :: CallArguments.parameters pce.entry.arity args_cb ++ (caps ++ [self])) .nul comp
          hentry trivial (EffectSpecCheck.ConfinedEntry.holdsAlways_empty h V _) hge_ref
        rw [code_goal, CallEffects.Effect.result_none hprom] at hsp_run
        exact HeapObservations.SafePostExcV.consequence_below'
          (fun _ _ _ _ hu => hu) (fun _ _ _ _ hu => hu)
          (fun _ _ _ _ _ hq => hq.1) (fun _ _ _ _ _ _ => trivial)
          (HeapObservations.SafePostExcV.iff_lift.mpr hsp_run)
      | wrapper extra capCbIdx codeBound capNonEscaping g conf sp c hsp harity hpre hprom hcapLt hkind hspEq hpeEq hcbSlots hrecv hceEq hnParams hmodNone
          hP hst hin hgoal hidx hsep hcd hchk _ hbd hens hreg hpoly hconf hpcNil hacc =>
        refine ⟨hsp, ?_⟩
        rw [hkind]
        have hpg0 := hrunPoly G I c a₁ (fun _ => True) g conf hacc hpoly hconf hreg hbd
          (hchk ▸ .ordinary) (hcd ▸ ht) (by rw [hpcNil]; intro _ hx; cases hx) hsums
        rw [hspEq] at hpg0
        dsimp only at hpg0
        rw [hP, hst, hin, hgoal, hsep, hidx, hens, hmodNone] at hpg0
        intro η m V h r_cb args_cb caps self comp cbSig_cap I_cb hadm hok hr_v ha_v hc_v hs_v hsc_self hge_ref
          hr_t ha_t hclen hc_t hentryF hcbSig_cap hanch hbound hcbOk
        have hx : WExt (trunc m (Nat.le_refl m) V) V := by rw [trunc_id]; exact WExt_refl V
        let L := r_cb :: CallArguments.parameters pce.entry.arity args_cb ++ (caps ++ [self])
        have hpar_len : ∀ k (xs : List Tm), (CallArguments.parameters k xs).length = k := by
          intro k; induction k with
          | zero => intro xs; rfl
          | succ k ih => intro xs; cases xs <;> simp [CallArguments.parameters, ih]
        have hpre_len : (r_cb :: CallArguments.parameters pce.entry.arity args_cb).length = 1 + pce.entry.arity := by
          simp only [List.length_cons, hpar_len]; omega
        have henv_cap : ∀ i (hi : i < caps.length), envOf L .nul (1 + pce.entry.arity + i) = caps[i] := by
          intro i hi
          simp only [envOf, L, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
          have hsub : 1 + pce.entry.arity + i - (r_cb :: CallArguments.parameters pce.entry.arity args_cb).length = i := by
            omega
          rw [hsub, List.getElem?_eq_getElem hi]; rfl
        have hsp_sc_eq : sp.scopedEntrySlots = if capNonEscaping then [1 + pce.entry.arity + capCbIdx] else [] := by
          simp only [PolyCalls.SelfPoly.scopedEntrySlots, hcbSlots, hpeEq, hnParams]
          cases capNonEscaping
          · rfl
          · have hge : 1 + pce.entry.arity + capCbIdx ≥ 1 + pce.entry.arity := Nat.le_add_right _ _
            simp [hge]
        have hsc_env : PolyCalls.ScopedEnvOk (reassign G η) sp.scopedEntrySlots
            (codeFrame pce.entry.arity pce.entry.row pce.entry.captures none) (envOf L .nul) m V := by
          cases hne_c : capNonEscaping with
          | false =>
            have hcaps_ok : EnvOk (reassign G η) pce.entry.captures (envOf (caps ++ [self]) .nul) m V :=
              caps_envOk hclen hsc_self (fun i hi => by simpa [hne_c] using hc_t i hi)
            have henv : EnvOk (reassign G η) (codeFrame pce.entry.arity pce.entry.row pce.entry.captures none)
                (envOf L .nul) m V := by
              dsimp only [L]
              rw [← parameters_take_of_le harity args_cb]
              exact frame_envOk harity hcaps_ok (Nat.le_refl m) hx hr_t ha_t
            rw [hsp_sc_eq, hne_c]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact PolyCalls.ScopedEnvOk.of_envOk henv
          | true =>
            have hci : capCbIdx < caps.length := by omega
            have hcap_sc : CallEffects.ScopedArg (meaning (reassign G η) (pce.entry.captures.getD capCbIdx [])) m V caps[capCbIdx] := by
              simpa [hne_c] using hc_t capCbIdx hci
            obtain ⟨u_cap, hu_cap⟩ : ∃ u, meaning (reassign G η) (pce.entry.captures.getD capCbIdx []) m V u := by
              rcases hcap_sc with h1 | ⟨⟨u, hu⟩, _, _⟩
              · exact ⟨caps[capCbIdx], h1⟩
              · exact ⟨u, hu⟩
            let caps' := caps.set capCbIdx u_cap
            have hclen' : caps'.length = pce.entry.captures.length := by simp [caps', hclen]
            have hcaps_ok' : EnvOk (reassign G η) pce.entry.captures (envOf (caps' ++ [self]) .nul) m V := by
              refine caps_envOk hclen' hsc_self fun i hi => ?_
              have hi0 : i < caps.length := by simpa [caps'] using hi
              by_cases heq : i = capCbIdx
              · subst heq
                simpa [caps'] using hu_cap
              · have hti : meaning (reassign G η) (pce.entry.captures.getD i []) m V caps[i] := by
                  simpa [hne_c, beq_iff_eq, heq] using hc_t i hi0
                simpa [caps', List.getElem_set_ne (Ne.symm heq)] using hti
            let L' := r_cb :: CallArguments.parameters pce.entry.arity args_cb ++ (caps' ++ [self])
            have henv' : EnvOk (reassign G η) (codeFrame pce.entry.arity pce.entry.row pce.entry.captures none)
                (envOf L' .nul) m V := by
              dsimp only [L']
              rw [← parameters_take_of_le harity args_cb]
              exact frame_envOk harity hcaps_ok' (Nat.le_refl m) hx hr_t ha_t
            have hL_eq : ∀ j, j ≠ 1 + pce.entry.arity + capCbIdx → envOf L .nul j = envOf L' .nul j := by
              intro j hjne
              simp only [envOf, L, L', List.getD_eq_getElem?_getD]
              by_cases hj1 : j < (r_cb :: CallArguments.parameters pce.entry.arity args_cb).length
              · rw [List.getElem?_append_left hj1, List.getElem?_append_left hj1]
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hj1), List.getElem?_append_right (Nat.le_of_not_lt hj1)]
                by_cases hk : j - (r_cb :: CallArguments.parameters pce.entry.arity args_cb).length < caps.length
                · have hk' : j - (r_cb :: CallArguments.parameters pce.entry.arity args_cb).length < caps'.length := by simpa [caps'] using hk
                  rw [List.getElem?_append_left hk, List.getElem?_append_left hk',
                    List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk']
                  have hne_k : capCbIdx ≠ j - (r_cb :: CallArguments.parameters pce.entry.arity args_cb).length := by omega
                  simp only [caps']
                  rw [List.getElem_set_ne hne_k]
                · have hk' : ¬ j - (r_cb :: CallArguments.parameters pce.entry.arity args_cb).length < caps'.length := by simpa [caps'] using hk
                  rw [List.getElem?_append_right (Nat.le_of_not_lt hk), List.getElem?_append_right (Nat.le_of_not_lt hk')]
                  simp [caps']
            refine ⟨fun j => ?_, fun j A hjA => ?_⟩
            · by_cases hjeq : j = 1 + pce.entry.arity + capCbIdx
              · subst hjeq; rw [henv_cap capCbIdx hci]
                rcases hcap_sc with h1 | ⟨_, hsc1, _⟩
                · exact (meaning_value h1).2
                · exact hsc1
              · rw [hL_eq j hjeq]; exact henv'.1 j
            · rw [hsp_sc_eq, hne_c]; simp only [↓reduceIte, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq]
              by_cases hjeq : j = 1 + pce.entry.arity + capCbIdx
              · subst hjeq; simp only [↓reduceIte]
                have hA_eq : pce.entry.captures.getD capCbIdx [] = A := by
                  simp only [codeFrame, bodyFrame, List.cons_append] at hjA
                  rw [show 1 + pce.entry.arity + capCbIdx = (pce.entry.arity + capCbIdx) + 1 by omega,
                    List.getElem?_cons_succ,
                    List.getElem?_append_right (by rw [List.length_take, Nat.min_eq_left harity]; omega)] at hjA
                  simp only [List.length_take, Nat.min_eq_left harity, Nat.add_sub_cancel_left] at hjA
                  simp [List.getD_eq_getElem?_getD, hjA]
                rw [henv_cap capCbIdx hci, ← hA_eq]; exact hcap_sc
              · simp only [hjeq, ↓reduceIte]
                rw [hL_eq j hjeq]; exact henv'.2 j A hjA
        have hidx_both : HeapKnowledge.IndexHolds ⟨envOf L .nul, h⟩
            (GraphCode.codeEntryIndices pce.entry ++ pce.entryFacts) (envOf L .nul) h := by
          intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact codeEntryIndices_empty_holds hsp hpre a ha
          · exact hentryF a ha
        have hentry : Verification.TolerantFrames.Target.ScopedEntryHolds (reassign G η) sp.scopedEntrySlots
            (codeFrame pce.entry.arity pce.entry.row pce.entry.captures none)
            {} (GraphCode.codeEntryIndices pce.entry ++ pce.entryFacts) (envOf L .nul) m V h :=
          ⟨hsc_env, HeapSeparation.empty_holds _, hidx_both, hadm, hok⟩
        have hcf_len : (codeFrame pce.entry.arity pce.entry.row pce.entry.captures none).length =
            1 + pce.entry.arity + pce.entry.captures.length := by
          simp only [codeFrame, bodyFrame, List.length_cons, List.length_append, List.length_take,
            Nat.min_eq_left harity]
          omega
        have hcap_at : envOf L .nul (1 + pce.entry.arity + capCbIdx) = caps.getD capCbIdx .nul := by
          have hci : capCbIdx < caps.length := by omega
          rw [henv_cap capCbIdx hci, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hci, Option.getD_some]
        have hin_cap : (codeFrame pce.entry.arity pce.entry.row pce.entry.captures none).getD
            (1 + pce.entry.arity + capCbIdx) [] = pce.entry.captures.getD capCbIdx [] := by
          simp only [codeFrame, bodyFrame, List.getD_eq_getElem?_getD, List.cons_append]
          rw [show 1 + pce.entry.arity + capCbIdx = (pce.entry.arity + capCbIdx) + 1 by omega,
            List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [List.length_take, Nat.min_eq_left harity]; omega)]
          simp [List.length_take, Nat.min_eq_left harity]
        have hnoLeak_eq : (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp
              (codeFrame pce.entry.arity pce.entry.row pce.entry.captures none).length j = true →
              CallEffects.NoPrivRef P (envOf L .nul j)) =
            (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]) := by
          funext P; apply propext; constructor
          · intro ⟨_, h⟩ i hi hne
            rw [← henv_cap i hi]
            refine h (1 + pce.entry.arity + i) ?_
            simp only [PolyCalls.isOwnCaptureSlot, hcbSlots, List.any_cons, List.any_nil, Bool.or_false,
              Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · intro h
            refine ⟨by rw [hpeEq], fun j hj => ?_⟩
            simp only [PolyCalls.isOwnCaptureSlot, hcbSlots, List.any_cons, List.any_nil, Bool.or_false,
              Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hj
            have hi : j - (1 + pce.entry.arity) < caps.length := by omega
            have hne : j - (1 + pce.entry.arity) ≠ capCbIdx := by omega
            have hj_eq : j = 1 + pce.entry.arity + (j - (1 + pce.entry.arity)) := by omega
            rw [hj_eq, henv_cap _ hi]
            exact h _ hi hne
        have hselfEnv : selfCallEnv sp.receiverless L .nul = envOf L .nul := by
          simp [selfCallEnv, hrecv]
        have hsafe := hpg0.polySafe pce.entry.exprs pce.entry.conts rfl η trivial m V h L .nul comp
          hentry trivial (by rw [hceEq]; exact EffectSpecCheck.ConfinedEntry.holds_empty h V _) hge_ref
          (fun _ => cbSig_cap)
          (by intro p hp; rw [hcbSlots] at hp; simp only [List.mem_singleton] at hp; subst hp
              rw [hin_cap]; exact hcbSig_cap)
          (fun _ => I_cb)
          (by intro p hp; rw [hcbSlots] at hp; simp only [List.mem_singleton] at hp; subst hp
              rw [hcap_at]; exact hanch)
          (by intro idx B hB r_c args_c h₁ h₂ hint hsame hI
              rw [hnoLeak_eq] at hint
              rw [hpeEq] at hB hint
              dsimp only at hB hint
              simp only [List.length_singleton] at hint
              rw [hselfEnv] at hint hsame ⊢
              cases idx with
              | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hB; subst hB
                exact hbound r_c args_c h₁ h₂ hint hsame hI
              | succ k => simp at hB)
          (by intro p hp
              rw [hcbSlots] at hp; simp only [List.mem_singleton] at hp; subst hp
              dsimp only; rw [hcap_at, hnoLeak_eq, hpeEq, hselfEnv]
              dsimp only; simp only [List.length_singleton]
              intro hne_u hne_n m' hm' V' hW' hadm' h₁ hok₁ hcbR hint hsame r_c hr_val hr_sig hr_ref
                args_c ha_val ha_ref ha_sig _
              exact hcbOk hne_u hne_n m' hm' V' hW' hadm' h₁ hok₁ hcbR hint (hsame codeBound rfl)
                r_c hr_val hr_sig hr_ref args_c ha_val ha_ref ha_sig)
        rw [hnoLeak_eq, hpeEq, hselfEnv, code_goal, CallEffects.Effect.result_none hprom] at hsafe
        dsimp only at hsafe; simp only [List.length_singleton] at hsafe
        exact HeapObservations.SafePostExcV.consequence_below'
          (fun _ _ _ _ hu => hu) (fun _ _ _ _ hu => hu)
          (fun _ _ _ _ _ hq => hq.1) (fun _ _ _ _ _ _ => trivial) hsafe
    · exact hrestS p hp

/-- The fresh-capture inline code runs keep the read summaries they start from. -/
theorem freshCodesAccepted_keeps {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} (hkeep : RunKeepsSummaries ι) :
    ∀ {fcs a a'}, FreshCodesAccepted G I codes fcs a a' →
      ∀ s ∈ a.summaries.toList, s ∈ a'.summaries.toList
  | [], a, a', h => by simp only [FreshCodesAccepted] at h; subst h; exact fun _ hs => hs
  | ce :: rest, a, a', ⟨a₁, hrun, hrest⟩ => by
    intro s hs
    obtain ⟨c, -, -, -, -, -, -, -, -, -, -, -, hans, -, -, -, -, -, -, hacc⟩ := hrun
    obtain ⟨⟨counts, trace, hres⟩, -⟩ := hacc
    have h1 := hkeep G I c s (hans ▸ hs)
    rw [hres] at h1
    exact freshCodesAccepted_keeps hkeep hrest s h1

/-- Every accepted fresh-capture inline code entry satisfies `EffectSpecCheck.FreshCodeSound`
under `RunSound` and `RunKeepsSummaries`. -/
theorem freshCodesAccepted_sound {G : NormalGraph ι} {I : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool}
    (hrun : RunSound ι) (hkeep : RunKeepsSummaries ι)
    (ht : ProgramCertificates.CodesSound G codes)
    {final : List (ProgramCertificates.ReadSummary ι)} (hfinal : ProgramCertificates.SummariesSound G I final) :
    ∀ {fcs a a'}, FreshCodesAccepted G I codes fcs a a' →
      (∀ s ∈ a'.summaries.toList, s ∈ final) →
      EffectSpecCheck.FreshCodesSound G fcs
  | [], _, _, _, _ => fun _ h => nomatch h
  | ce :: rest, a, a', ⟨a₁, hone, hrest⟩, hsub => by
    have hsums : ProgramCertificates.SummariesSound G I a₁.summaries.toList :=
      summariesSound_sub (fun s hs => hsub s (freshCodesAccepted_keeps hkeep hrest s hs)) hfinal
    have hrestS := freshCodesAccepted_sound hrun hkeep ht hfinal hrest hsub
    intro p hp
    rcases List.mem_cons.mp hp with heq | hp
    · subst p
      obtain ⟨c, hsp, harity, hpre, hP, hst, hin, hgoal, hidx, hsep, hcd, hchk, _, hbd, hens, hreg, hspec, hpub, hfc_nil, hacc⟩ := hone
      have hfc_s : EffectSpecCheck.FreshCodesSound G c.freshCodes := by rw [hfc_nil]; intro _ hx; cases hx
      have hg := hrun G I c a₁ (fun _ => True) hacc (hchk ▸ .ordinary) (hcd ▸ ht) hfc_s hsums
        (fun _ _ _ h => by rw [hreg] at h; cases h)
      rw [hP, hst, hin, hgoal, hsep, hidx, hbd, hens, hreg, hspec, hpub] at hg
      refine ⟨hsp, harity, hpre, ?_⟩
      intro η m V h r_cb args_cb caps self comp hadm hok hr_v ha_v hc_v hs_v hsc_self hge_ref hr_t ha_t hclen hc_t
      have hcaps_ok : EnvOk (reassign G η) ce.captures (envOf (caps ++ [self]) .nul) m V :=
        caps_envOk hclen hsc_self hc_t
      have hx : WExt (trunc m (Nat.le_refl m) V) V := by rw [trunc_id]; exact WExt_refl V
      have henv : EnvOk (reassign G η) (codeFrame ce.arity ce.row ce.captures none)
          (envOf (r_cb :: CallArguments.parameters ce.arity args_cb ++ (caps ++ [self])) .nul) m V :=
        frame_envOk harity hcaps_ok (Nat.le_refl m) hx hr_t ha_t
      have hentry : EntryHolds (reassign G η) (codeFrame ce.arity ce.row ce.captures none)
          {} (GraphCode.codeEntryIndices ce)
          (envOf (r_cb :: CallArguments.parameters ce.arity args_cb ++ (caps ++ [self])) .nul) m V h :=
        ⟨henv, HeapSeparation.empty_holds _, codeEntryIndices_empty_holds hsp hpre, hadm, hok⟩
      have hsp_run := hg.specd (EffectSpecCheck.captureFieldsSpec ce) false false false {} rfl
        ce.exprs ce.conts rfl η trivial m V h
        (r_cb :: CallArguments.parameters ce.arity args_cb ++ (caps ++ [self])) .nul comp
        hentry trivial (EffectSpecCheck.ConfinedEntry.holdsAlways_empty h V _) hge_ref
      exact HeapObservations.SafePostExcV.consequence_below'
        (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ hq => hq.1) (fun _ _ _ _ _ _ => trivial)
        (HeapObservations.SafePostExcV.iff_lift.mpr hsp_run)
    · exact hrestS p hp

end

end Verification.SourceClaimJson.PassUnit
