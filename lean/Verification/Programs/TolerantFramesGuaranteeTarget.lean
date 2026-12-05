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

/-- Entry condition generalized for `nonEscaping` callback slots `S` (`ScopedEnvOk`).
Reduces to `EntryHolds` when `S = []`. -/
def ScopedEntryHolds (G : NormalGraph ι) (S : List Nat) (inputs : List (Ty ι))
    (sep : HeapSeparation.Separation) (idx : List HeapKnowledge.IndexAtom)
    (ρ : Env) (n : Nat) (W : WorldT n) (h : Heap) : Prop :=
  PolyCalls.ScopedEnvOk G S inputs ρ n W ∧ HeapSeparation.Holds sep ρ ∧
    HeapKnowledge.IndexHolds ⟨ρ, h⟩ idx ρ h ∧ WorldAdm W ∧ HeapOk n W h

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
    (effectSpec : Option (CallEffects.EffectSpec × Bool × Bool × Bool × EffectSpecCheck.ConfinedEntry) := none)
    (publicEntry : Option (List Nat) := none)
    (preservesPublic : Option Nat := none)
    (modConfinedEntry : List Nat := []) : Prop where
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
  specd : ∀ sp onThrow freshRegion freshObj ce, effectSpec = some (sp, onThrow, freshRegion, freshObj, ce) →
    ∀ E K, GraphCode.program E K = P → ∀ η, admits η → ∀ n W h L d comp,
    EntryHolds (reassign G η) inputs sep idx (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length (envOf L d) W h →
    ce.HoldsAlways h W (envOf L d) →
    RefsOk W (.goto E K start L d comp) →
    HeapObservations.SafePostExc (excOf (reassign G η))
      (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
      (fun h' v => sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h' ∧
        (freshRegion = true → Footprints.FreshRegionAt h.length h' v) ∧
        (freshObj = true → Footprints.FreshObjectAt h.length v))
      (fun h' => onThrow = true → sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h')
      n W h (.goto E K start L d comp)
  asserted : ∀ η, admits η → ∀ n W h ρ, EntryHolds (reassign G η) inputs sep idx ρ n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length ρ W h →
    (∀ node ∈ P, RefsOk W node.expression) → (∀ i, RefsOk W (ρ i)) →
    ∀ l k, (l, k) ∈ assertions → ∀ j h' ρ', j < n → ReachesIn P j h (.at start ρ) h' (.at l ρ') →
      HeapKnowledge.Holds k ⟨ρ, h⟩ ρ' h'
  preservesPub : ∀ np, preservesPublic = some np →
    ∀ E K, GraphCode.program E K = P → ∀ η, admits η → ∀ n W h L d comp,
    EntryHolds (reassign G η) inputs sep idx (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length (envOf L d) W h →
    (∀ i ∈ modConfinedEntry, ∀ k loc, (k, loc) ∈ Footprints.fieldsOf (envOf L d i) → isConfined W loc = true) →
    RefsOk W (.goto E K start L d comp) →
    HeapObservations.SafePostExcV (excOf (reassign G η))
      (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
      (fun _ V h' v => ∀ Cl₀ : Nat → Prop, ModuleOwnership.ClosedPublic W h Cl₀ →
        (∀ i, i < np → ModuleOwnership.DirectIn Cl₀ (envOf L d i)) →
        ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧
          ModuleOwnership.ClosedPublic V h' Cl' ∧ ModuleOwnership.DirectIn Cl' v)
      (fun _ _ _ _ => True) n W h (.goto E K start L d comp)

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
  /-- Checked effect-polymorphic goal (HOF body or polymorphic call sites); none by default. -/
  poly : Option PolyCalls.Goal := none
  /-- Verified inline closures for polymorphic call instantiation; empty by default. -/
  polyCodes : List (PolyCalls.PolyCodeEntry ι) := []
  /-- Verified fresh-capture local closures for `EffectSpecCheck`; empty by default. -/
  freshCodes : List (CodeEntry ι) := []

/-- The call's result. -/
def RunCall.result {G : NormalGraph ι} {I : InstanceImageCheck G} (c : RunCall G I) :
    SinglePass.Outcome ι × SinglePass.Counts × Answered G × SinglePass.Trace :=
  SinglePass.run G I c.pool c.fuel c.P c.claims c.start c.inputs c.goal c.assertions c.cuts c.candidates
    c.entryIndices c.suggestions c.known c.codes c.aliases c.passChecker c.answers c.reference c.debugNode
    c.bound c.givenImplies c.givenArgs c.ensures c.givenInputs c.entrySeparation c.observe c.tracing
    c.observeEntry c.regional false c.framed c.confinement c.givenFresh c.effectSpec c.poly c.polyCodes c.freshCodes

/-- The call's walk accepted, leaving the answers `after`, its framed
nodes' exits reading the facts their returns keep. -/
def RunCall.AcceptsWalk {G : NormalGraph ι} {I : InstanceImageCheck G} (c : RunCall G I) (after : Answered G) :
    Prop :=
  ∃ counts trace, c.result = (.accepted, counts, after, trace)

/-- **The call accepted**, leaving the answers `after`: its walk accepted
(`AcceptsWalk`) either with a checked local-confinement table or with no
framed node, and with no polymorphic effect goal. -/
def RunCall.Accepts {G : NormalGraph ι} {I : InstanceImageCheck G} (c : RunCall G I) (after : Answered G) : Prop :=
  c.AcceptsWalk after ∧ (c.confinement.isSome ∨ c.framed = []) ∧ c.poly = none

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

/-- An effect-spec goal's spec, throw flag, fresh-region return flag, fresh-object return flag, and confined entry seed. -/
def specOf (es : Option EffectSpecCheck.Goal) :
    Option (CallEffects.EffectSpec × Bool × Bool × Bool × EffectSpecCheck.ConfinedEntry) :=
  es.map fun g => (g.spec, g.onThrow, g.freshRegion, g.freshObj, g.confined)

/-- The entry-publicness assumption of a confinement table (`none` when no
caller-side `@state` framing is active). -/
def publicEntryOf (cf : Option LocalConfinement.Table) : Option (List Nat) :=
  cf.bind (·.modHolders)

/-- The callee-side `PreservesClosedPublic` parameter count of a confinement table. -/
def preservesPublicOf (cf : Option LocalConfinement.Table) : Option Nat :=
  cf.bind (·.preservesPublicParams)

/-- The module-confined entry slots of a confinement table. -/
def modConfinedOf (cf : Option LocalConfinement.Table) : List Nat :=
  (cf.map (·.modConfinedEntry)).getD []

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
    ProgramCertificates.CodesSound G c.codes → EffectSpecCheck.FreshCodesSound G c.freshCodes →
    ProgramCertificates.SummariesSound G I after.summaries.toList →
    (∀ Φ regions exc, regionOf c.regional = some (Φ, regions, exc) →
      GraphCode.ArgumentPathTracking.checkEntryFields G c.inputs regions = true) →
    GraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices c.assertions c.bound
      c.ensures (regionOf c.regional) (specOf c.effectSpec) (publicEntryOf c.confinement)
      (preservesPublicOf c.confinement) (modConfinedOf c.confinement)

/-- The call environment viewed in callee row positions (`0` = receiver, `i + 1` = param `i`)
for a `SelfPoly` unit: shifts `L` by 1 when `receiverless = true`, or uses `envOf L d` directly. -/
def selfCallEnv (receiverless : Bool) (L : List Tm) (d : Tm) : Env :=
  if receiverless then fun | 0 => .undef | i + 1 => envOf L d i else envOf L d

/-- **What an accepted polymorphic HOF or `Join` wrapper run guarantees**:
its node expressions mention no location, and for every admitted assignment
and every anchored, bound-respecting callback effect instantiation `I`,
executing the graph terminates safely with `CallEffects.Interleaved` and any
stated `ensures` postcondition. -/
structure PolyGraphGuarantee (G : NormalGraph ι) (admits : MixedAssignment ι → Prop) (P : Program)
    (start : Nat) (goal : Goal ι) (inputs : List (Ty ι)) (sep : HeapSeparation.Separation)
    (idx : List HeapKnowledge.IndexAtom) («ensures» : List HeapKnowledge.IndexFact)
    (sp : PolyCalls.SelfPoly) (publicEntry : Option (List Nat) := none) : Prop where
  source : P.all (fun node => ObjectCoherence.sourceTerm node.expression) = true
  polySafe : ∀ E K, GraphCode.program E K = P → ∀ η, admits η → ∀ n W h L d comp,
    ScopedEntryHolds (reassign G η) sp.scopedEntrySlots inputs sep idx (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds publicEntry inputs.length (envOf L d) W h →
    sp.confined.Holds h W (envOf L d) →
    RefsOk W (.goto E K start L d comp) →
    ∀ (cbSigs : Nat → Fam × ArgFam × Fam),
      (∀ p ∈ sp.cbEntrySlots,
        cbSigOf (reassign G η) (meaning (reassign G η)) (inputs.getD p.2 [])
          (cbSigs p.2).1 (cbSigs p.2).2.1 (cbSigs p.2).2.2) →
      ∀ (I : Nat → Val → List Val → Heap → Heap → Prop),
        (∀ p ∈ sp.cbEntrySlots, CallEffects.Anchored (I p.1) (envOf L d p.2)) →
        (∀ idx B, sp.pe.bounds[idx]? = some B →
          ∀ r_c args_c h₁ h₂,
            CallEffects.Interleaved sp.pe.own I sp.pe.bounds.length (CallEffects.WorldPreds.ofWorld W)
              (selfCallEnv sp.receiverless L d) h h₁
              (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) →
            B.Same (CallEffects.WorldPreds.ofWorld W) (selfCallEnv sp.receiverless L d) h h₁ →
            I idx r_c args_c h₁ h₂ →
            B.Holds (CallEffects.WorldPreds.ofWorld W) (selfCallEnv sp.receiverless L d) h₁ h₂) →
        (∀ p ∈ sp.cbEntrySlots,
          let cb := envOf L d p.2
          cb ≠ .undef → cb ≠ .nul →
          ∀ (m : Nat) (hm : m < n) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W) V →
            WorldAdm V → ∀ (h₁ : Heap), HeapOk m V h₁ → RefsOk V cb →
              CallEffects.Interleaved sp.pe.own I sp.pe.bounds.length (CallEffects.WorldPreds.ofWorld W)
                (selfCallEnv sp.receiverless L d) h h₁
                (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) →
              (∀ B, sp.pe.bounds[p.1]? = some B →
                B.Same (CallEffects.WorldPreds.ofWorld W) (selfCallEnv sp.receiverless L d) h h₁) →
              ∀ r_c, isVal r_c = true → (cbSigs p.2).1 m V r_c → RefsOk V r_c →
              ∀ args_c, CallArguments.Values args_c → (∀ a ∈ args_c, RefsOk V a) →
                (cbSigs p.2).2.1 m V args_c →
                sp.cbPreHolds p (selfCallEnv sp.receiverless L d) r_c args_c h₁ →
                ∃ res_c, CallArguments.Invoke ⟨cb, r_c, args_c⟩ res_c ∧
                  HeapObservations.SafePostExcV (excOf (reassign G η)) (cbSigs p.2).2.2
                    (fun _ _ h₂ _ => I p.1 r_c args_c h₁ h₂)
                    (fun _ _ _ _ => True) m V h₁ res_c) →
        HeapObservations.SafePostExcV (excOf (reassign G η))
          (GoalHolds (reassign G η) goal (goal.argument (envOf L d)))
          (fun _ _ h' v =>
            CallEffects.Interleaved sp.pe.own I sp.pe.bounds.length (CallEffects.WorldPreds.ofWorld W)
              (selfCallEnv sp.receiverless L d) h h'
              (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp inputs.length j = true → CallEffects.NoPrivRef P (envOf L d j)) ∧
            («ensures» ≠ [] → GraphCode.EnsuresAt «ensures» ⟨envOf L d, h⟩ h' (push v (envOf L d))))
          (fun _ _ _ _ => True) n W h (.goto E K start L d comp)

/-- **The graph-level soundness theorem for polymorphic runs**: an accepted
run with `c.poly = some g`, `c.confinement = some conf`, sound codes, sound
inline `polyCodes`, and sound final summaries guarantees `GraphGuarantee` when
`g.selfPoly = none` (a caller of polymorphic HOFs) and `PolyGraphGuarantee`
when `g.selfPoly = some sp` (a polymorphic HOF or `Join` wrapper). -/
def RunSoundPoly (ι : Type) [Labels ι] : Prop :=
  ∀ (G : NormalGraph ι) (I : InstanceImageCheck G) (c : RunCall G I) (after : Answered G)
    (admits : MixedAssignment ι → Prop) (g : PolyCalls.Goal) (conf : LocalConfinement.Table),
    c.AcceptsWalk after → c.poly = some g → c.confinement = some conf →
    c.regional = none → c.bound = none →
    CheckerScope G I c.passChecker admits →
    ProgramCertificates.CodesSound G c.codes →
    PolyCalls.PolyCodesSound G c.polyCodes →
    ProgramCertificates.SummariesSound G I after.summaries.toList →
    match g.selfPoly with
    | none =>
        GraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices
          c.assertions none c.ensures none (specOf c.effectSpec) conf.modHolders
    | some sp =>
        PolyGraphGuarantee G admits c.P c.start c.goal c.inputs c.entrySeparation c.entryIndices
          c.ensures sp conf.modHolders

/-- **The pass keeps the read summaries it was given**: every summary of
the answers a call starts from is among those it leaves. -/
def RunKeepsSummaries (ι : Type) [Labels ι] : Prop :=
  ∀ (G : NormalGraph ι) (I : InstanceImageCheck G) (c : RunCall G I),
    ∀ s ∈ c.answers.summaries.toList, s ∈ c.result.2.2.1.summaries.toList

end

end Verification.TolerantFrames.Target
