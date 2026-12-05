module

public import Verification.Source.Claims.PassUnitPlans
public import Verification.Programs.TolerantFramesComposeYields

@[expose] public section

/-! # The single pass's unit theorem: a member and the headline

What `FilePlans.passGroup` establishes of a member it accepts, stated as
`MemberAccepted` (the wrapper's checks, each the exact call or condition
the wrapper makes), the theorem that such a member is safe
(`member_safe`, under `RunSound` and `RunKeepsSummaries`), and the
headline from mode 8's exact acceptance condition (`passUnit_safe`). -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore
open PositiveCertificates (InstanceImageCheck)
open HeapExpressionRules (Checker)
open CertificateProducer (Answered)

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- The bound the main graph's run is given, as `passGroup` computes it
(`bounded`): none for the footprint letting everything change on normal
return alone, none for a pure graph promising no fresh result, the claimed
footprint, fresh flag and throw flag otherwise (`RunBound.ofRequest`). -/
def mainBound (r : SourceRequest σ ι) : Option RunBound :=
  if (!(r.footprint == .top && !r.onThrow && !r.fresh) &&
      !(!r.fresh && r.program.all fun n => Purity.pureTerm n.expression)) = true then
    some (RunBound.ofRequest r.footprint r.onThrow r.fresh)
  else none

/-- The regional option the unit's stated regions give the run (`regionalOf
"regional"`): their bound and regions, a throw bounded where the stated
effect bounds one. -/
def regionalSpec (r : SourceRequest σ ι) :
    Option (Footprints.Closed × List Footprints.ArgumentSpineRegion × Bool) :=
  r.regional.map fun (Φ, regions) => (Φ, regions, r.stated.any (·.onThrow))

/-- The read summaries a run leaves, checked as `passGroup` checks them
(`validSummary`, `checkReadSummariesResult`) over the request's graph and
image check. -/
def summariesChecked (r : SourceRequest σ ι) (sums : List (ProgramCertificates.ReadSummary ι)) : Bool :=
  sums.all (RequestJson.validSummary (StoreView.valid r.types)) &&
    (ProgramCertificates.checkReadSummariesResult (RequestJson.graph r.toRequest) (StoreView.images r.types)
      sums).accepted

/-- The declared effect's conditions `passGroup` checks first. -/
def declaredEffect (r : SourceRequest σ ι) : Bool :=
  RequestJson.asyncEffects r.async r.footprint && (!r.async || !r.fresh) &&
    RequestJson.statedWithin r.async r.footprint r.onThrow r.fresh r.stated

/-- A call of the pass over a request's own graph, as `passGroup` makes it:
the request's program, claims, start, inputs, goal, assertions, entry
indices, postcondition and entry separation, the codes `codes` admits, the
pass checker `checker`, from the answers `a`. -/
def MainCall {G : NormalGraph ι} {I : InstanceImageCheck G} (r : SourceRequest σ ι) (c : RunCall G I)
    (codes : CodeEntry ι → Bool) (checker : SinglePass.PassChecker G I) (a : Answered G) : Prop :=
  c.P = r.program ∧ c.claims = r.claims ∧ c.start = r.start ∧ c.inputs = r.inputs ∧ c.goal = r.goal ∧
    c.assertions = r.assertions ∧
    c.entryIndices = r.entryIndices ∧ c.codes = codes ∧ c.passChecker = checker ∧ c.answers = a ∧
    c.ensures = r.ensures ∧ c.entrySeparation = r.entrySeparation ∧
    ((Verification.TolerantFrames.Target.publicEntryOf c.confinement = none ∨
      Verification.TolerantFrames.Target.publicEntryOf c.confinement = r.publicEntry) ∧
     (r.preservesPublic = true →
      Verification.TolerantFrames.Target.preservesPublicOf c.confinement = some (r.inputs.length - r.siblings.length) ∧
      ∀ i ∈ Verification.TolerantFrames.Target.modConfinedOf c.confinement, i ∈ r.confinedEntry.modOwned))

/-- **A run accepted at framed nodes `fr`**: its walk accepted, framing
those nodes, with no polymorphic effect goal. -/
def _root_.Verification.TolerantFrames.Target.RunCall.AcceptsAt {G : NormalGraph ι} {I : InstanceImageCheck G}
    (c : RunCall G I) (after : Answered G) (fr : List (Nat × List Confinement.FrameSpec)) : Prop :=
  c.AcceptsWalk after ∧ (c.confinement.isSome ∨ c.framed = fr) ∧ c.poly = none

/-- **The main graph accepted** as `passGroup` accepts it, its walks framing
the nodes `fr`: directly, at its bound and stated regions; or, the bound
refused and the fallback allowed (`fb`), by the footprint's regional
fallback (no regions), followed by the stated regions' run where it states
any; or, for an effect-polymorphic HOF or polymorphic caller, via the
polymorphic pass (`poly`). Each accepted run's read summaries checked. -/
inductive MainAcceptedAt (G : NormalGraph ι) (I : InstanceImageCheck G) (r : SourceRequest σ ι)
    (codes : CodeEntry ι → Bool) (fr : List (Nat × List Confinement.FrameSpec)) (fb : Bool) (a : Answered G) : Prop where
  | direct (c : RunCall G I) (after a_fc : Answered G) :
      r.poly = none →
      FreshCodesAccepted G I codes c.freshCodes a a_fc →
      MainCall r c codes .ordinary a_fc → c.bound = mainBound r → regionOf c.regional = regionalSpec r →
      specOf c.effectSpec = specGoalOf r →
      c.AcceptsAt after fr → summariesChecked r after.summaries.toList = true → MainAcceptedAt G I r codes fr fb a
  | fallback (c₁ : RunCall G I) (a₁ a_fc : Answered G) : fb = true →
      r.poly = none →
      r.fresh = false →
      FreshCodesAccepted G I codes c₁.freshCodes a a_fc →
      MainCall r c₁ codes .ordinary a_fc → c₁.bound = none →
      regionOf c₁.regional = some (r.footprint, [], r.onThrow) → specOf c₁.effectSpec = specGoalOf r →
      c₁.AcceptsAt a₁ fr →
      summariesChecked r a₁.summaries.toList = true →
      (r.regional = none ∨ ∃ (c₂ : RunCall G I) (a₂ : Answered G),
        c₂.freshCodes = c₁.freshCodes ∧ MainCall r c₂ codes .ordinary a_fc ∧
        c₂.bound = none ∧ regionOf c₂.regional = regionalSpec r ∧ specOf c₂.effectSpec = specGoalOf r ∧
        c₂.AcceptsAt a₂ fr ∧ summariesChecked r a₂.summaries.toList = true) →
      MainAcceptedAt G I r codes fr fb a
  | regionalSpec (Φ : Footprints.Closed) (regions : List Footprints.ArgumentSpineRegion)
      (c : RunCall G I) (after a_fc : Answered G) :
      fb = true → r.poly = none → r.regional = some (Φ, regions) → r.fresh = false → r.freshRegion = false → r.freshObj = false →
      r.effectSpec = none → r.footprint = .top → r.onThrow = false →
      FreshCodesAccepted G I codes c.freshCodes a a_fc →
      MainCall r c codes .ordinary a_fc → c.bound = none → c.regional = none →
      specOf c.effectSpec = some (CallEffects.EffectSpec.ofFootprint (Φ.fp ++ regions.map Footprints.ArgumentSpineRegion.entry),
        r.stated.any (·.onThrow), false, false, {}) →
      c.AcceptsAt after fr → summariesChecked r after.summaries.toList = true →
      MainAcceptedAt G I r codes fr fb a
  | closedSpec (c : RunCall G I) (after a_fc : Answered G) :
      fb = true → r.poly = none → r.regional = none → r.fresh = false → r.confinedEntry = {} →
      r.effectSpec = none →
      FreshCodesAccepted G I codes c.freshCodes a a_fc →
      MainCall r c codes .ordinary a_fc → c.bound = none → c.regional = none →
      specOf c.effectSpec = some (CallEffects.EffectSpec.ofFootprint r.footprint.fp, r.onThrow, r.freshRegion, r.freshObj, {}) →
      c.AcceptsAt after fr → summariesChecked r after.summaries.toList = true →
      MainAcceptedAt G I r codes fr fb a
  | poly (g : PolyCalls.Goal) (conf : LocalConfinement.Table) (c : RunCall G I)
      (after a₁ : Answered G) :
      r.footprint = .top → r.onThrow = false → r.fresh = false → r.regional = none → r.preservesPublic = false →
      MainCall r c codes .ordinary a₁ →
      c.bound = none → c.regional = none →
      c.poly = some g → c.confinement = some conf →
      (match r.poly, g.selfPoly with
        | none, none => specOf c.effectSpec = specGoalOf r
        | some pe, some sp =>
            sp.pe = pe ∧ sp.confined = r.confinedEntry ∧ sp.receiverless = !r.receiver ∧
            sp.nParams = r.inputs.length - r.siblings.length ∧
            sp.cbEntrySlots = pe.callbacks.map (fun cb => (cb.effectVar, if !r.receiver then cb.param else cb.param + 1)) ∧
            r.effectSpec = none ∧ r.freshRegion = false ∧ r.freshObj = false
        | _, _ => False) →
      PolyCodesAccepted G I codes c.polyCodes a a₁ →
      c.AcceptsWalk after →
      summariesChecked r after.summaries.toList = true →
      MainAcceptedAt G I r codes fr fb a

/-- **The main graph accepted** as `passGroup` accepts it: framing no node,
directly or by the fallback (`MainAcceptedAt`). -/
abbrev MainAccepted (G : NormalGraph ι) (I : InstanceImageCheck G) (r : SourceRequest σ ι)
    (codes : CodeEntry ι → Bool) (a : Answered G) : Prop :=
  MainAcceptedAt G I r codes [] true a

end


/-- **A graph plan's run accepted** (`passMemberGraph`'s, its walks framing
the nodes `fr`, the footprint's fallback allowed where `fb`): unqualified,
its code requests accepted in order and its main graph over their table
(`MainAcceptedAt`); or a qualified body accepted by one call at its
checker, as `MemberAccepted` states them. -/
inductive GraphAccepted (f : FilePlans) (i : Nat) (fr : List (Nat × List Confinement.FrameSpec)) (fb : Bool) : Prop where
  | ordinary (name : String) (pos : Span) (r : Req f)
      (acceptedCodes : List (CodeRequest (EquationStore.CheckedLabel f.F.equations f.F.primitive) × Nat))
      (a₀ a₁ : Answered (StoreView.graph f.F.store)) :
      PlanAt f i name pos r → r.qualification = none → declaredEffect r = true →
      (∀ Φ regions, r.regional = some (Φ, regions) → r.async = false ∧ r.fresh = false ∧
        GraphCode.ArgumentPathTracking.checkEntryFields (RequestJson.graph r.toRequest) r.inputs regions = true) →
      (∀ p ∈ r.codes.zipIdx, p ∈ acceptedCodes ∨
        ((codeHintsAt r p.2).requirements = [] ∧ RequestJson.asyncAdmits p.1.async p.1.entry.row.effect = true)) →
      CodesAccepted (StoreView.graph f.F.store) (StoreView.images f.F.store) r [] acceptedCodes a₀ a₁ →
      MainAcceptedAt (StoreView.graph f.F.store) (StoreView.images f.F.store) r
        (GraphCode.admits (acceptedCodes.map (·.1.entry))) fr fb a₁ →
      GraphAccepted f i fr fb
  | qualified (name : String) (pos : Span) (r : Req f)
      (q : QualifiedBody (RequestJson.graph r.toRequest) (StoreView.images r.types))
      (c : RunCall (RequestJson.graph r.toRequest) (StoreView.images r.types))
      (a₀ after : Answered (RequestJson.graph r.toRequest)) :
      PlanAt f i name pos r → r.qualification = some q → declaredEffect r = true →
      r.footprint = .top → r.onThrow = false → r.fresh = false → r.ensures = [] → r.regional = none →
      r.effectSpec = none → r.freshRegion = false → r.freshObj = false → r.preservesPublic = false → r.poly = none →
      r.codes = [] → MainCall r c (GraphCode.admits []) (.qualified q.body q.ordinary) a₀ → c.bound = none → c.regional = none →
      c.effectSpec = none → c.freshCodes = [] →
      c.Accepts after → summariesChecked r after.summaries.toList = true → GraphAccepted f i fr fb

/-- **A member as `passGroup` accepts it.** Its plan is a graph request;
its declared effect's conditions hold; then either it is unqualified, each
stated region meets its entry conditions, its code requests are accepted in
order (`CodesAccepted`) and its graph over their table (`MainAccepted`); or
it is a qualified body, at the footprint letting everything change on
normal return alone, with no postcondition, regions or codes, accepted by
one call at its checker, its read summaries checked. -/
inductive MemberAccepted (f : FilePlans) (i : Nat) : Prop where
  | ordinary (name : String) (pos : Span) (r : Req f)
      (acceptedCodes : List (CodeRequest (EquationStore.CheckedLabel f.F.equations f.F.primitive) × Nat))
      (a₀ a₁ : Answered (StoreView.graph f.F.store)) :
      PlanAt f i name pos r → r.qualification = none → declaredEffect r = true →
      (∀ Φ regions, r.regional = some (Φ, regions) → r.async = false ∧ r.fresh = false ∧
        GraphCode.ArgumentPathTracking.checkEntryFields (RequestJson.graph r.toRequest) r.inputs regions = true) →
      (∀ p ∈ r.codes.zipIdx, p ∈ acceptedCodes ∨
        ((codeHintsAt r p.2).requirements = [] ∧ RequestJson.asyncAdmits p.1.async p.1.entry.row.effect = true)) →
      CodesAccepted (StoreView.graph f.F.store) (StoreView.images f.F.store) r [] acceptedCodes a₀ a₁ →
      MainAccepted (StoreView.graph f.F.store) (StoreView.images f.F.store) r
        (GraphCode.admits (acceptedCodes.map (·.1.entry))) a₁ →
      MemberAccepted f i
  | qualified (name : String) (pos : Span) (r : Req f)
      (q : QualifiedBody (RequestJson.graph r.toRequest) (StoreView.images r.types))
      (c : RunCall (RequestJson.graph r.toRequest) (StoreView.images r.types))
      (a₀ after : Answered (RequestJson.graph r.toRequest)) :
      PlanAt f i name pos r → r.qualification = some q → declaredEffect r = true →
      r.footprint = .top → r.onThrow = false → r.fresh = false → r.ensures = [] → r.regional = none →
      r.effectSpec = none → r.freshRegion = false → r.freshObj = false → r.preservesPublic = false → r.poly = none →
      r.codes = [] → MainCall r c (GraphCode.admits []) (.qualified q.body q.ordinary) a₀ → c.bound = none → c.regional = none →
      c.effectSpec = none → c.freshCodes = [] →
      c.Accepts after → summariesChecked r after.summaries.toList = true → MemberAccepted f i

/-- **H3, the wrapper's statement**: `passGroup` accepting a group makes
every member `MemberAccepted`, at every value of every argument. Proved
(`passGroupChecks_of_sound passMember_sound`, PassUnitWrapper and
PassUnitMemberRun). -/
def PassGroupChecks : Prop :=
  ∀ (f : FilePlans) (fuel : Nat) (group : List Nat) (compare : Bool) (debugNode repeats : Nat)
    (given : Option (Std.HashMap String Json)) (observe : Option String) (counting located : Bool)
    (deps : List String),
    (f.passGroup fuel group compare debugNode repeats given observe counting located).2 = .ok deps →
    ∀ j ∈ group, MemberAccepted f j

end Verification.SourceClaimJson.PassUnit
