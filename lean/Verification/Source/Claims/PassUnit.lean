module

public import Verification.Source.Claims.FragmentFront
public import Verification.Programs.TolerantFramesGuaranteeTarget
public import Verification.Semantics.Safety.SafeRet

@[expose] public section

/-! # The single pass's unit theorem: definitions

What an accepted unit of mode 8 (`FilePlans.passGroup`) means, stated
without certificates (`RequestSafe`, `PassUnitSafe`), and the interface the
graph-level proof of `SinglePass.run` supplies (`RunSound`). The statements
and the theorems built on them are presented in
docs/SINGLE-PASS-THEOREM.md. -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore
open PositiveCertificates (InstanceImageCheck)
open HeapExpressionRules (Checker)
open CertificateProducer (Answered)

/-! ## The run-level statements

The graph machine's reachability, what an accepted call of the pass
guarantees and the two run-level statements (`RunSound`,
`RunKeepsSummaries`) are the graph proof's own definitions
(`Verification.TolerantFrames.Target`). -/

export Verification.TolerantFrames.Target (ReachesIn EntryHolds GraphGuarantee PolyGraphGuarantee CheckerScope RunCall
  RunCall.result RunCall.Accepts regionOf specOf selfCallEnv RunSound RunSoundPoly RunKeepsSummaries)


/-- The term that runs a program graph from `start`, frame `L`, receiver `d`,
its frames tagged `comp`, the component whose code it is. -/
def gotoOf (P : Program) (start : Nat) (L : List Tm) (d : Tm) (comp : ComponentTag) : Tm :=
  .goto (P.map (·.expression)) (P.map fun n => (n.continuation, n.handler)) start L d comp

/-! ## Certificate-independent safety of a request and of a unit -/

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- The request a code request of `r` is checked as. -/
abbrev codeRequest (r : SourceRequest σ ι) (q : CodeRequest ι) : Request σ ι := q.asRequest r.toRequest

/-- The hints of `r`'s code request at `ci`, as the pass reads them. -/
def codeHintsAt (r : SourceRequest σ ι) (ci : Nat) : RequestJson.CodeHints := (r.codeHints[ci]?).getD {}

/-- Safety at every admitted assignment, from every entry (for non-polymorphic requests). -/
def SafeClause (r : SourceRequest σ ι) : Prop :=
  r.poly = none →
  ∀ η, r.Admits η → ∀ n W h ρ,
    EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices ρ n W h →
    ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length ρ W h →
    RootsOk W ρ →
    SafeGraph (excOf (reassign (RequestJson.graph r.toRequest) η)) r.program
      (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument ρ)) n W h (.at r.start ρ)

/-- Within the claimed footprint, and returning fresh where promised, when the
declaration claims either. -/
def FootprintClause (r : SourceRequest σ ι) : Prop :=
  r.footprint ≠ .top ∨ r.onThrow = true ∨ r.fresh = true →
    ∀ η n W h (L : List Tm) (d : Tm),
      EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
        (envOf L d) n W h →
      ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length (envOf L d) W h →
      RootsOk W (envOf L d) →
      (∀ v ∈ L, isVal v = true) → isVal d = true →
      HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
        (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument (envOf L d)))
        (fun h' v => r.footprint.Holds h h' ∧ (r.fresh = true → Footprints.FreshAt h.length v))
        (fun h' => r.onThrow = true → r.footprint.Holds h h') n W h (gotoOf r.program r.start L d r.comp)

/-- Meeting the stated postcondition where the declaration states one (non-polymorphic requests;
for effect-polymorphic requests, `ensures` is established conditionally inside `PolyClause`). -/
def EnsuresClause (r : SourceRequest σ ι) : Prop :=
  r.poly = none → r.ensures ≠ [] → ∀ η n W h (L : List Tm) (d : Tm),
    EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
      (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length (envOf L d) W h →
    RootsOk W (envOf L d) →
    HeapObservations.SafePost (excOf (reassign (RequestJson.graph r.toRequest) η))
      (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument (envOf L d)))
      (fun h' v => GraphCode.EnsuresAt r.ensures ⟨envOf L d, h⟩ h' (push v (envOf L d))) n W h (gotoOf r.program r.start L d r.comp)

/-- Within the stated regional bound where the declaration states regions. -/
def RegionalClause (r : SourceRequest σ ι) : Prop :=
  ∀ Φ regions, r.regional = some (Φ, regions) → ∀ η n W h (L : List Tm) (d : Tm),
    EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
      (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length (envOf L d) W h →
    RootsOk W (envOf L d) →
    HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
      (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument (envOf L d)))
      (fun h' _ => Footprints.ArgumentSpineRegionsWithin Φ regions (envOf L d) h h')
      (fun h' => r.stated.any (·.onThrow) = true →
        Footprints.ArgumentSpineRegionsWithin Φ regions (envOf L d) h h')
      n W h (gotoOf r.program r.start L d r.comp)

/-- Each stated assertion of the graph true at every state reached at its
label within the budget, at every admitted assignment (for non-polymorphic requests). -/
def AssertionsClause (r : SourceRequest σ ι) : Prop :=
  r.poly = none →
  ∀ η, r.Admits η → ∀ n W h ρ,
    EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices ρ n W h →
    ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length ρ W h →
    RootsOk W ρ →
    ∀ l k, (l, k) ∈ r.assertions → ∀ j h' ρ', j < n → ReachesIn r.program j h (.at r.start ρ) h' (.at l ρ') →
      HeapKnowledge.Holds k ⟨ρ, h⟩ ρ' h'

/-- Each stated assertion of each code's graph true at every state reached
at its label within the budget, from every frame meeting its signature. -/
def CodeAssertionsClause (r : SourceRequest σ ι) : Prop :=
  ∀ ci q, r.codes[ci]? = some q → ∀ η n W h ρ,
    EntryHolds (reassign (RequestJson.graph r.toRequest) η) (codeRequest r q).inputs {}
      (codeRequest r q).entryIndices ρ n W h →
    RootsOk W ρ →
    ∀ l k, (l, k) ∈ (codeHintsAt r ci).requirements → ∀ j h' ρ', j < n →
      ReachesIn (codeRequest r q).program j h (.at (codeRequest r q).start ρ) h' (.at l ρ') →
      HeapKnowledge.Holds k ⟨ρ, h⟩ ρ' h'

/-- Within the stated closed `EffectSpec` and returning a fresh array region
where promised (`EffectSpecCheck`). -/
def SpecClause (r : SourceRequest σ ι) : Prop :=
  (∀ sp ot, r.effectSpec = some (sp, ot) → ∀ η n W h (L : List Tm) (d : Tm),
    EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
      (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length (envOf L d) W h →
    r.confinedEntry.HoldsAlways h W (envOf L d) →
    RootsOk W (envOf L d) →
    HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
      (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument (envOf L d)))
      (fun h' _ => sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h')
      (fun h' => ot = true → sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h')
      n W h (gotoOf r.program r.start L d r.comp)) ∧
  (r.freshRegion = true → ∀ η n W h (L : List Tm) (d : Tm),
    EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
      (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length (envOf L d) W h →
    r.confinedEntry.HoldsAlways h W (envOf L d) →
    RootsOk W (envOf L d) →
    HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
      (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument (envOf L d)))
      (fun h' v => Footprints.FreshRegionAt h.length h' v)
      (fun _ => True)
      n W h (gotoOf r.program r.start L d r.comp)) ∧
  (r.freshObj = true → ∀ η n W h (L : List Tm) (d : Tm),
    EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
      (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length (envOf L d) W h →
    r.confinedEntry.HoldsAlways h W (envOf L d) →
    RootsOk W (envOf L d) →
    HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
      (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument (envOf L d)))
      (fun _ v => Footprints.FreshObjectAt h.length v)
      (fun _ => True)
      n W h (gotoOf r.program r.start L d r.comp))

/-- Effect-polymorphic safety and `Interleaved` guarantee where the declaration
states `E extends AtMost<P>` (`r.poly = some pe`). -/
def PolyClause (r : SourceRequest σ ι) : Prop :=
  ∀ pe, r.poly = some pe →
    ∃ sp : PolyCalls.SelfPoly,
      sp.pe = pe ∧
      sp.confined = r.confinedEntry ∧
      sp.receiverless = !r.receiver ∧
      sp.nParams = r.inputs.length - r.siblings.length ∧
      sp.cbEntrySlots = pe.callbacks.map (fun c => (c.effectVar, if !r.receiver then c.param else c.param + 1)) ∧
      PolyGraphGuarantee (RequestJson.graph r.toRequest) r.Admits r.program r.start r.goal
        r.inputs r.entrySeparation r.entryIndices r.ensures sp r.publicEntry

/-- Callee-side closed-public partition preservation where promised (`r.preservesPublic = true`),
certified by `LocalConfinement` over the first `r.inputs.length - r.siblings.length` entry slots. -/
def PreservesPublicClause (r : SourceRequest σ ι) : Prop :=
  r.preservesPublic = true → ∀ η n W h (L : List Tm) (d : Tm),
    EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
      (envOf L d) n W h →
    ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length (envOf L d) W h →
    r.confinedEntry.Holds h W (envOf L d) →
    RootsOk W (envOf L d) →
    HeapObservations.SafePostExcV (excOf (reassign (RequestJson.graph r.toRequest) η))
      (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument (envOf L d)))
      (fun _ V h' v => ∀ Cl₀ : Nat → Prop, ModuleOwnership.ClosedPublic W h Cl₀ →
        (∀ i, i < r.inputs.length - r.siblings.length → ModuleOwnership.DirectIn Cl₀ (envOf L d i)) →
        ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧
          ModuleOwnership.ClosedPublic V h' Cl' ∧ ModuleOwnership.DirectIn Cl' v)
      (fun _ _ _ _ => True)
      n W h (gotoOf r.program r.start L d r.comp)

/-- **A request is safe** (`RequestsSafe`'s semantic conjuncts, no
certificate): at every admitted assignment its graph is safe from every
entry meeting its inputs, separation and index facts (`EntryHolds`: its
contracts, an admissible kinded world and a heap that world types) whose
bindings have valid references (`RootsOk`); it meets its claimed
footprint, fresh result, postcondition, regional bound, closed effect
specification, polymorphic effect contract, and closed-public preservation;
each stated assertion of its graph and of each of its codes holds at every
state reached at its label within the budget. -/
def RequestSafe (r : SourceRequest σ ι) : Prop :=
  SafeClause r ∧ FootprintClause r ∧ EnsuresClause r ∧ RegionalClause r ∧ AssertionsClause r ∧
    CodeAssertionsClause r ∧ SpecClause r ∧ PolyClause r ∧ PreservesPublicClause r
end

/-! ## Assertions at reached states -/

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- **A stated assertion at a state**: the state runs the code `P` at the
label `l` with the frame `envOf L' d'`, and `k` holds there, read from the
entry environment `ρ` and heap `h`. -/
def AssertedAt (P : Program) (assertions : List (Nat × HeapKnowledge.Knowledge)) (ρ : Env) (h : Heap)
    (h' : Heap) (t' : Tm) : Prop :=
  ∀ l k, (l, k) ∈ assertions → ∀ (L' : List Tm) (d' : Tm) (c' : ComponentTag),
    t' = gotoOf P l L' d' c' → HeapKnowledge.Holds k ⟨ρ, h⟩ (envOf L' d') h'

end

/-! ## A unit's members -/

/-- **A member is safe**: its plan crosses the exhaustive certification
boundary (`FunctionPlan.certify`), and the request of the certified plan is
safe for every execution (`RequestSafe`). -/
def MemberSafe (f : FilePlans) (i : Nat) : Prop :=
  ∃ p c, f.plans[i]? = some (.ok p) ∧ p.certify = .ok c ∧
    match c with
    | .graph _ _ r => RequestSafe r

/-- **A unit is safe**: every member of its group is. -/
def PassUnitSafe (f : FilePlans) (i : Nat) : Prop :=
  ∀ j ∈ f.fr.group i, MemberSafe f j

end Verification.SourceClaimJson.PassUnit
