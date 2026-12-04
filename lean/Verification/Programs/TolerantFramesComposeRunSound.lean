module

public import Verification.Programs.TolerantFramesNodeExitTrace
public import Verification.Programs.TolerantFramesRunSound
public import Verification.Programs.TolerantFramesNodeCallFresh
public import Verification.Programs.TolerantFramesNodeReturns
public import Verification.Programs.TolerantFramesComposeShape
public import Verification.Programs.TolerantFramesNodeLabels
public import Verification.Programs.TolerantFramesNodeYieldChecks

@[expose] public section

/-! # Tolerant frames: the driver's checks at the nodes it visits

The driver checks each node it visits: under a footprint bound, the bound
(`BoundChecked`, with `outFresh` as `run` computes it, in the call's
no-return region `dead`), and where the call states a postcondition, the
return (`ReturnChecked`), and the yields it keeps (`NodeYieldChecks`)
(`NodePassChecked`). A walk is checked
(`WalkChecked`) where every visited node is, in one no-return region. The
graph theorem's per-node premises are stated at a checked walk, the
record's: `RegionsHeld` here, `NodesYield` in `TolerantFramesComposeYields`. -/
namespace Verification.TolerantFrames
open Verification Footprints HeapObservations
open ProgramTyping ControlFlow CertificateProducer PositiveCertificates PositiveGraphs ProgramCertificates
open PositiveRules LabelStore

section Checked
variable {ι : Type} [Labels ι]

/-- **What the driver checks at a node it visits** (`run`, "The footprint
bound at this node" and a return's checks), at the node's checked step
`r`: under the call's bound `(⟨Φ, Ψ⟩, fr)`, `BoundChecked` in the no-return
region `dead`; where the call states a postcondition, `ReturnChecked`; the
yields it kept (`r.ys`) checked (`NodeYieldChecks`) over a sound summary
table. -/
structure NodePassChecked {G : NormalGraph ι} {I : InstanceImageCheck G} (c : Target.RunCall G I)
    (dead : List Bool) {w : Walk ι} {ctx : Nat → List (Ty ι)} {l : Nat}
    (r : NodeChecked G I c.codes c.passChecker c.P w (List.range c.inputs.length) ctx l c.poly.isSome) : Prop where
  bound : ∀ Φ Ψ fr, c.bound = some (⟨Φ, Ψ⟩, fr) → BoundChecked r Φ Ψ dead fr
  ret : c.ensures ≠ [] → ReturnChecked r c.goal c.ensures (SinglePass.framedAt c.framed l)
  yields : ∃ sums : List (ReadSummary ι), SummariesSound G I sums ∧
    NodeYieldChecks G I c.codes sums w (List.range c.inputs.length) c.goal c.ensures l r.node r.c r.entry r.st r.ys
      (SinglePass.framedAt c.framed l)

/-- **A checked walk**: every visited node has `NodePassChecked`, in one
no-return region, and `NodeExitTrace` at the same chosen node. The walk is
the returned driver record and each chosen step is its label's recorded step. -/
def WalkChecked {G : NormalGraph ι} {I : InstanceImageCheck G} (c : Target.RunCall G I) (r : RunWalkA G I c) :
    Prop :=
  ∃ dead, (∀ l (hl : r.w.visited l), NodePassChecked c dead (r.node l hl) ∧ NodeExitTrace c r.edgesIn (r.node l hl)) ∧
    r.given = passHeads c ∧
    (∀ t, r.given t = false → 2 ≤ (r.w.incoming t).length → (passMerging c)[t]! = true) ∧
    ∃ σ reach, RunCall.walk c = .ok (σ, reach) ∧ r.w = ofPass σ.walk (passHeads c) ∧
      ∀ l (hl : r.w.visited l), (σ.walk.labels[l]?).bind (·.stepped) = some (r.node l hl).st

/-- A checked walk uses the setup's head table. -/
theorem WalkChecked.givenAgreement {G : NormalGraph ι} {I : InstanceImageCheck G}
    {c : Target.RunCall G I} {r : RunWalkA G I c} (h : WalkChecked c r) : r.given = passHeads c :=
  h.choose_spec.2.1

/-- Two incoming states at a non-head require the setup's merge flag. -/
theorem WalkChecked.mergingOfIncoming {G : NormalGraph ι} {I : InstanceImageCheck G}
    {c : Target.RunCall G I} {r : RunWalkA G I c} (h : WalkChecked c r) :
    ∀ t, r.given t = false → 2 ≤ (r.w.incoming t).length → (passMerging c)[t]! = true :=
  h.choose_spec.2.2.1

variable (ι) in
/-- **(Named hypothesis) An accepted call records a checked walk**: an
accepted call whose final summaries are sound records a walk
(`RunWalkA`) whose visited nodes the driver checked (`WalkChecked`). -/
def RunTraversedC : Prop :=
  ∀ (G : NormalGraph ι) (I : InstanceImageCheck G) (c : Target.RunCall G I) (after : Answered G),
    c.AcceptsWalk after → SummariesSound G I after.summaries.toList → ∃ r : RunWalkA G I c, WalkChecked c r

variable (ι) in
/-- **(Named hypothesis) The regional check keeps its facts** at every
admitted reassigned graph, over a checked walk, at the node assertion with
the traversed fields fixed (`RegionsKeptS`), its facts holding at the
start. -/
def RegionsHeld : Prop :=
  ∀ (G : NormalGraph ι) (I : InstanceImageCheck G) (c : Target.RunCall G I) after admits,
    c.poly = none →
    RunPremises G I c after admits → ∀ r : RunWalkA G I c, WalkChecked c r → ∀ η, admits η →
      ∀ Φ regions exc, Target.regionOf c.regional = some (Φ, regions, exc) →
        ∃ X : HeapKnowledge.EntryState → Heap → Nat → Env → Heap → Prop, ∀ ε h₀,
          GraphCode.ArgumentRegionGraph.InitHeapOk ε.env h₀ →
          X ε h₀ c.start ε.env h₀ ∧
          RegionsKeptS c.P (reassign G η) r.w (List.range c.inputs.length) ε r.ctx (X ε h₀) Φ regions h₀ exc

end Checked

end Verification.TolerantFrames
