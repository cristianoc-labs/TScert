module

public import Verification.Source.RequestJson
public import Verification.Programs.SinglePass

@[expose] public section

/-! # Tolerant frames: the unit lane's statement of the graph theorem

The definitions below are copied from the unit lane, branch
`engine-proof-unit`, `lean/Verification/Source/Claims/PassUnit.lean` at
c99647d3 (`ReachesIn`, `EntryHolds`, `GraphGuarantee`, `CheckerScope`,
`RunCall`, `RunCall.result`, `RunCall.Accepts`, `regionOf`, `RunSound`,
`RunKeepsSummaries`), each declaration syntactically identical to its
source but `EntryHolds` and `GraphGuarantee`, which read their facts at the
run's entry state (`HeapKnowledge.EntryState`: the environment and heap the
run starts in); that module is not on this branch, so it cannot be imported. The
namespace is this lane's, and the opened namespaces are the source's but
`SourceElaboration`, which no copied declaration reads. `run_sound`
(`TolerantFramesRunSound`) proves `RunSound` from the graph-level proof's
named hypotheses. -/
namespace Verification.TolerantFrames.Target
open Lean ProgramTyping RequestJson ControlFlow PositiveGraphs PositiveRules LabelStore
open PositiveCertificates (InstanceImageCheck)
open HeapExpressionRules (Checker)
open CertificateProducer (Answered)

/-! ## Reachability of the graph machine -/

/-- `ReachesIn P k h s h' s'`: the graph machine of `P` goes from `s` on heap
`h` to `s'` on heap `h'` in exactly `k` transitions. -/
inductive ReachesIn (P : Program) : Nat → Heap → State → Heap → State → Prop where
  | refl : ReachesIn P 0 h s h s
  | step : Transition P h s h₁ s₁ → ReachesIn P k h₁ s₁ h' s' → ReachesIn P (k + 1) h s h' s'

section
variable {ι : Type} [Labels ι]

/-! ## Entry conditions and graph guarantees -/

/-- What a request assumes of its entry: an environment meeting its inputs'
types at budget `n` and world `W`, its entry separation and index facts, an
admissible world and a heap the world types. -/
def EntryHolds (G : NormalGraph ι) (inputs : List (Ty ι)) (sep : HeapSeparation.Separation)
    (idx : List HeapKnowledge.IndexAtom) (ρ : Env) (n : Nat) (W : WorldT n) (h : Heap) : Prop :=
  EnvOk G inputs ρ n W ∧ HeapSeparation.Holds sep ρ ∧ HeapKnowledge.IndexHolds ⟨ρ, h⟩ idx ρ h ∧
    WorldAdm W ∧ HeapOk n W h

omit [Labels ι] in
/-- **The entry contract does not give valid references**: an object
identity at a location no world entry gives a role meets the type `unknown`
(`topT`), and an environment binding past the inputs is constrained to be
closed only (`EnvOk`); its reference is invalid. Reference validity of an
entry's bindings (`RootsOk`) is a condition of the entry beside
`EntryHolds`. -/
theorem entry_roots_not_derived (G : NormalGraph ι) (n : Nat) :
    let W : WorldT n := ofEntries []
    let v : Tm := .objAt [] .absent 0
    PositiveNormalization.topT n W v ∧ EnvOk G [] (fun _ => v) n W ∧ ¬ RootsOk W (fun _ => v) := by
  refine ⟨⟨rfl, trivial⟩, ⟨fun _ => trivial, fun i A h => by simp at h⟩, fun h => ?_⟩
  have := h 0 (.ident 0) (by simp [refs, objRefs])
  simp [RefOk, roleAt, roles] at this

/-- **What an accepted run of a graph guarantees**: its node expressions
mention no location; at every assignment
`admits` lets through: safety from every entry meeting `inputs`; within a
footprint where `bound` names one; the stated postcondition where `ensures`
is not empty; within the regional bound where `regional` names one (each of
these three for the term running any node lists whose graph is `P`); and each
stated assertion true at every state reached at its label within the
budget. -/
structure GraphGuarantee (G : NormalGraph ι) (admits : MixedAssignment ι → Prop) (P : Program)
    (start : Nat) (goal : Goal ι) (inputs : List (Ty ι)) (sep : HeapSeparation.Separation)
    (idx : List HeapKnowledge.IndexAtom) (assertions : List (Nat × HeapKnowledge.Knowledge))
    (bound : Option RunBound) («ensures» : List HeapKnowledge.IndexFact)
    (regional : Option (Footprints.Closed × List Footprints.ArgumentSpineRegion × Bool))
    (effectSpec : Option (CallEffects.EffectSpec × Bool × Bool × EffectSpecCheck.ConfinedEntry) := none)
    (publicEntry : Option (List Nat) := none) : Prop where
  /-- The graph's node expressions mention no location
  (`ObjectCoherence.sourceTerm`): their references are valid in every world
  (`ControlFlow.program_source_refsOk`). -/
  source : P.all (fun node => ObjectCoherence.sourceTerm node.expression) = true
  safe : ∀ η, admits η → ∀ n W h ρ, EntryHolds (reassign G η) inputs sep idx ρ n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length ρ W h →
    (∀ node ∈ P, RefsOk W node.expression) → (∀ i, RefsOk W (ρ i)) →
    SafeGraph (excOf (reassign G η)) P (GoalHolds (reassign G η) goal (goal.argument ρ)) n W h (.at start ρ)
  bounded : ∀ Φ Ψ fresh, bound = some (⟨Φ, Ψ⟩, fresh) → ∀ E K, GraphCode.program E K = P →
    ∀ η, admits η → ∀ n W h L d comp,
    EntryHolds (reassign G η) inputs sep idx (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length (envOf L d) W h →
    RefsOk W (.goto E K start L d comp) →
    (∀ v ∈ L, isVal v = true) → isVal d = true →
    HeapObservations.SafePostExc (excOf (reassign G η))
      (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
      (fun h' v => Φ.Holds h h' ∧ (fresh = true → Footprints.FreshAt h.length v))
      (fun h' => Ψ ≠ .top → Ψ.Holds h h') n W h (.goto E K start L d comp)
  ensured : «ensures» ≠ [] → ∀ E K, GraphCode.program E K = P → ∀ η, admits η → ∀ n W h L d comp,
    EntryHolds (reassign G η) inputs sep idx (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length (envOf L d) W h →
    RefsOk W (.goto E K start L d comp) →
    HeapObservations.SafePost (excOf (reassign G η))
      (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
      (fun h' v => GraphCode.EnsuresAt «ensures» ⟨envOf L d, h⟩ h' (push v (envOf L d))) n W h (.goto E K start L d comp)
  regionally : ∀ Φ regions exc, regional = some (Φ, regions, exc) → ∀ E K, GraphCode.program E K = P →
    ∀ η, admits η → ∀ n W h L d comp,
    EntryHolds (reassign G η) inputs sep idx (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length (envOf L d) W h →
    RefsOk W (.goto E K start L d comp) →
    HeapObservations.SafePostExc (excOf (reassign G η))
      (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
      (fun h' _ => Footprints.ArgumentSpineRegionsWithin Φ regions (envOf L d) h h')
      (fun h' => exc = true → Footprints.ArgumentSpineRegionsWithin Φ regions (envOf L d) h h')
      n W h (.goto E K start L d comp)
  specd : ∀ sp onThrow freshRegion ce, effectSpec = some (sp, onThrow, freshRegion, ce) →
    ∀ E K, GraphCode.program E K = P → ∀ η, admits η → ∀ n W h L d comp,
    EntryHolds (reassign G η) inputs sep idx (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length (envOf L d) W h →
    ce.Holds h W (envOf L d) →
    RefsOk W (.goto E K start L d comp) →
    HeapObservations.SafePostExc (excOf (reassign G η))
      (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
      (fun h' v => sp.Holds (isConfined W) (envOf L d) h h' ∧ (freshRegion = true → Footprints.FreshRegionAt h.length h' v))
      (fun h' => onThrow = true → sp.Holds (isConfined W) (envOf L d) h h')
      n W h (.goto E K start L d comp)
  asserted : ∀ η, admits η → ∀ n W h ρ, EntryHolds (reassign G η) inputs sep idx ρ n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length ρ W h →
    (∀ node ∈ P, RefsOk W node.expression) → (∀ i, RefsOk W (ρ i)) →
    ∀ l k, (l, k) ∈ assertions → ∀ j h' ρ', j < n → ReachesIn P j h (.at start ρ) h' (.at l ρ') →
      HeapKnowledge.Holds k ⟨ρ, h⟩ ρ' h'

/-- The assignments a pass checker's acceptance covers: every one for the
ordinary checker, a qualified body's admitted instances for its checker
(`SinglePass.PassChecker.qualified` at the body's subtyping). -/
inductive CheckerScope (G : NormalGraph ι) (I : InstanceImageCheck G) :
    SinglePass.PassChecker G I → (MixedAssignment ι → Prop) → Prop where
  | ordinary : CheckerScope G I .ordinary (fun _ => True)
  | qualified (q : QualifiedBody G I) : CheckerScope G I (.qualified q.body q.ordinary) q.Admits

/-! ## A call of the pass -/

/-- One call of `SinglePass.run`: every argument it takes, over the graph
`G` and image check `I`. -/
structure RunCall (G : NormalGraph ι) (I : InstanceImageCheck G) where
  pool : List (Ty ι)
  fuel : Nat
  P : Program
  claims : List (CertificateProducer.PointClaim ι)
  start : Nat
  inputs : List (Ty ι)
  goal : Goal ι
  assertions : List (Nat × HeapKnowledge.Knowledge)
  cuts : List Nat
  candidates : List (Nat × List HeapKnowledge.Candidate)
  entryIndices : List HeapKnowledge.IndexAtom
  suggestions : List (ProgramCertificates.Sequent ι)
  known : List (ProgramCertificates.Evidence ι)
  codes : CodeEntry ι → Bool
  aliases : List (ι × ι)
  passChecker : SinglePass.PassChecker G I
  answers : Answered G
  reference : Array HeapKnowledge.Knowledge
  debugNode : Nat
  bound : Option RunBound
  givenImplies : Array (List (PromiseCalls.Implication ι))
  givenArgs : Array (List Nat)
  «ensures» : List HeapKnowledge.IndexFact
  givenInputs : Array (List (Nat × Nat))
  entrySeparation : HeapSeparation.Separation
  observe : Option Nat
  tracing : Bool
  observeEntry : Bool
  regional : Option SinglePass.Regional
  /-- The framed nodes with the supports their returns keep
  (`SinglePass.framedAt`); none by default. -/
  framed : List (Nat × List Confinement.FrameSpec) := []
  /-- Checked local-object confinement table, when framing confined local
  objects across arbitrary-effect calls; none by default. -/
  confinement : Option LocalConfinement.Table := none
  /-- The slots stated fresh at each loop head other than the start; empty by default. -/
  givenFresh : Array (List Nat) := #[]
  /-- Checked closed `EffectSpec` (and optional `FreshRegionAt` return) goal; none by default. -/
  effectSpec : Option EffectSpecCheck.Goal := none

/-- The call's result. -/
def RunCall.result {G : NormalGraph ι} {I : InstanceImageCheck G} (c : RunCall G I) :
    SinglePass.Outcome ι × SinglePass.Counts × Answered G × SinglePass.Trace :=
  SinglePass.run G I c.pool c.fuel c.P c.claims c.start c.inputs c.goal c.assertions c.cuts c.candidates
    c.entryIndices c.suggestions c.known c.codes c.aliases c.passChecker c.answers c.reference c.debugNode
    c.bound c.givenImplies c.givenArgs c.ensures c.givenInputs c.entrySeparation c.observe c.tracing
    c.observeEntry c.regional false c.framed c.confinement c.givenFresh c.effectSpec

/-- The call's walk accepted, leaving the answers `after`, its framed
nodes' exits reading the facts their returns keep. -/
def RunCall.AcceptsWalk {G : NormalGraph ι} {I : InstanceImageCheck G} (c : RunCall G I) (after : Answered G) :
    Prop :=
  ∃ counts trace, c.result = (.accepted, counts, after, trace)

/-- **The call accepted**, leaving the answers `after`: its walk accepted
(`AcceptsWalk`) either with a checked local-confinement table or with no
framed node. -/
def RunCall.Accepts {G : NormalGraph ι} {I : InstanceImageCheck G} (c : RunCall G I) (after : Answered G) : Prop :=
  c.AcceptsWalk after ∧ (c.confinement.isSome ∨ c.framed = [])

/-- Whether the call frames the node `l` (`SinglePass.framedAt`). -/
def RunCall.framedF {G : NormalGraph ι} {I : InstanceImageCheck G} (c : RunCall G I) (l : Nat) : Bool :=
  (SinglePass.framedAt c.framed l).isSome

/-- The supports the call's framed node `l` keeps; none at another node. -/
def RunCall.framedS {G : NormalGraph ι} {I : InstanceImageCheck G} (c : RunCall G I) (l : Nat) :
    List Confinement.FrameSpec :=
  (SinglePass.framedAt c.framed l).getD []

/-- A regional option's bound, regions and throw flag. -/
def regionOf (rg : Option SinglePass.Regional) :
    Option (Footprints.Closed × List Footprints.ArgumentSpineRegion × Bool) :=
  rg.map fun g => (g.Φ, g.regions, g.exc)

/-- An effect-spec goal's spec, throw flag, fresh-region return flag, and confined entry seed. -/
def specOf (es : Option EffectSpecCheck.Goal) :
    Option (CallEffects.EffectSpec × Bool × Bool × EffectSpecCheck.ConfinedEntry) :=
  es.map fun g => (g.spec, g.onThrow, g.freshRegion, g.confined)

/-- The entry-publicness assumption of a confinement table (`none` when no
caller-side `@state` framing is active). -/
def publicEntryOf (cf : Option LocalConfinement.Table) : Option (List Nat) :=
  cf.bind (·.modHolders)

/-- **The graph-level hypothesis** (the tolerant-frames lane's target): an
accepted call of the pass, whose checker covers `admits`, run with sound
codes and with the read summaries it leaves sound, and with each region's
entry field condition, guarantees what its options ask (`GraphGuarantee`)
from every entry meeting the inputs it is given. The pass checks the start's
context against those inputs itself (`SinglePass.entryRefusal`). Every
other argument is a free proposal: the candidates, given implications,
arguments and inputs, known evidence, cached answers, reference and pool are
arbitrary. -/
def RunSound (ι : Type) [Labels ι] : Prop :=
  ∀ (G : NormalGraph ι) (I : InstanceImageCheck G) (c : RunCall G I) (after : Answered G)
    (admits : MixedAssignment ι → Prop),
    c.Accepts after → CheckerScope G I c.passChecker admits →
    ProgramCertificates.CodesSound G c.codes → ProgramCertificates.SummariesSound G I after.summaries.toList →
    (∀ Φ regions exc, regionOf c.regional = some (Φ, regions, exc) →
      GraphCode.ArgumentPathTracking.checkEntryFields G c.inputs regions = true) →
    GraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices c.assertions c.bound
      c.ensures (regionOf c.regional) (specOf c.effectSpec) (publicEntryOf c.confinement)

/-- **The pass keeps the read summaries it was given**: every summary of
the answers a call starts from is among those it leaves. -/
def RunKeepsSummaries (ι : Type) [Labels ι] : Prop :=
  ∀ (G : NormalGraph ι) (I : InstanceImageCheck G) (c : RunCall G I),
    ∀ s ∈ c.answers.summaries.toList, s ∈ c.result.2.2.1.summaries.toList

end

end Verification.TolerantFrames.Target
