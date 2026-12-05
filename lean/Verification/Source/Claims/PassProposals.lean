module

public import Verification.Source.Claims.MemberSettle
public import Verification.Source.Synthesis.ExitProposals

public section

/-! **Proposals by the pass** ([proposals by the pass](../../../../docs/drafts/proposals-by-the-pass.md)):
what the front proposes about a body's unwritten effect is computed with
the pass's own steps on that body. A function's unwritten effect is a
per-exit summary (`SourceElaboration.ClassSummary`): each checked step's
local summary, independent of any enclosing bound, composed over the body's
graph by the rules of `ClassSummary` (`composeGraph`: Seq-Eff on both
exits, choice at joins, a caught throw entering its handler). A step's
local summary is read on one of the two routes the pass checks a footprint
by: the direct node-by-node check, from its visit's certificate
(`localSummary`), and the regional fallback, whose alternatives
(`ArgumentRegionGraph.stepEffects`' kinds) are rebased to the entry
through the regional facts (`rebaseAll`) and read in the closed language
(`regional`). The returned function's footprint is read off the returned
value's checked type. A plan reads a summary's projection
(`ClassSummary.project`, whose schema is above the summary's,
`ClassSummary.project_entails`). A proposal decides nothing: the
function's own unit checks it, and its callers read it. -/
namespace Verification.SourceClaimJson

/-- A written-footprint stand-in: the effect a function or an import would
state if written, supplied apart from the source, as its complete per-exit
summary (`SourceElaboration.ClassSummary`), with the footprint of the
function it returns. The command line supplies none. -/
structure StandIn where
  name : String
  summary : SourceElaboration.ClassSummary := ⟨some .top, some .top⟩
  resultFootprint : Footprints.Closed := .top
  returnAlias : Option Nat := none
  fresh : Bool := false
  freshRegion : Bool := false
  freshObj : Bool := false
  poly : Option CallEffects.PolyEffect := none
  preservesPublic : Bool := false
  deriving DecidableEq

/-- **A stand-in in today's effect format**: its summary's projection
(`ClassSummary.project`, an upper bound at each exit), where a plan's
footprint and throw bound are written. -/
def StandIn.effect (s : StandIn) : CallEffects.Effect := s.summary.project

/-- The closed footprint the claims document writes for a stand-in
(`ClassSummary.format`). -/
def StandIn.footprint (s : StandIn) : Footprints.Closed := s.summary.format.1

/-- The throw flag the claims document writes for a stand-in
(`ClassSummary.format`). -/
def StandIn.onThrow (s : StandIn) : Bool := s.summary.format.2

/-- The stand-in of today's format: the summary of a closed footprint and a
throw bound (`ClassSummary.ofFormat`). -/
def StandIn.ofFormat (name : String) (c : Footprints.Closed) (t : Bool) (r : Footprints.Closed := .top)
    (retAlias : Option Nat := none) (fresh : Bool := false) (freshRegion : Bool := false)
    (freshObj : Bool := false)
    (poly : Option CallEffects.PolyEffect := none) (preservesPublic : Bool := false) : StandIn :=
  ⟨name, SourceElaboration.ClassSummary.ofFormat c t, r, retAlias, fresh, freshRegion, freshObj, poly, preservesPublic⟩

/-- The stand-ins of a file: for the file's functions and for its imports. -/
structure StandIns where
  functions : List StandIn := []
  imports : List StandIn := []

namespace PassProposals
open Lean ProgramTyping ControlFlow CertificateProducer PositiveCertificates PositiveGraphs ProgramCertificates
open SourceElaboration LabelStore RequestJson
open HeapKnowledge (Knowledge)

abbrev Closed := Verification.Footprints.Closed

/-! ## The closed lattice -/

/-- Every normalized closed footprint (`Footprints.Closed.normal`), in an order
extending the components' rank order: a footprint comes after every footprint
below it. -/
def ascending : List Closed :=
  let vs := [Footprints.Change.keep, .init, .scalar, .any]
  let as := [Footprints.Change.keep, .extend, .grow, .any]
  let ws := [Footprints.Change.keep, .grow, .any]
  ((vs.flatMap fun v => as.flatMap fun a => ws.map fun w => Footprints.Closed.mk v a w).mergeSort fun a b =>
    a.value.rank + a.array.rank + a.view.rank ≤ b.value.rank + b.array.rank + b.view.rank)

def keepAll : Closed := ⟨.keep, .keep, .keep⟩

/-- The join: each component's larger change, an upper bound in `Closed.le`
and in the order `Footprint.le` reads changes in. -/
def join (a b : Closed) : Closed := ⟨a.value.max b.value, a.array.max b.array, a.view.max b.view⟩

def joinOpt : Option Closed → Option Closed → Option Closed
  | some a, some b => some (join a b)
  | _, _ => none

/-- The least footprint, by `ascending`, a monotone predicate accepts:
every footprint above an accepted one is accepted, so the first accepted is
minimal. -/
def leastAccepted (p : Closed → Bool) : Option Closed := ascending.find? p

/-- The closed language's reading of a frame: the least closed footprint
whose frame includes it, as `stepWithin` reads inclusion. -/
def ofFrame (fp : Footprints.Footprint) : Option Closed :=
  leastAccepted fun c => Footprints.Footprint.le Footprints.intrinsicClasses (c.fp ++ fp) c.fp

section
variable {ι : Type} [DecidableEq ι] [Hashable ι] [Instantiates ι]

/-! ## A step's local effect

Every step the pass checks has its local effect on each route, read from
its evidence: on the direct route its visit's certificate (`localSummary`),
on the regional route the least closed footprint its check accepts there. -/

/-- The parts of the regional route's closed check (`checkClosedNode`) that
read no bound, computed once for a step: its scope, whether it is an
inspection, its derivation's tree checked at its term, and an empty result
or entry. -/
structure ClosedParts where
  scope : Bool
  inspect : Bool
  tree : Bool
  empty : Bool
  emptyEntry : Bool

def closedParts (G : NormalGraph ι) (images : InstanceImageCheck G) (sums : List (ReadSummary ι))
    (c : NodeEvidence ι) (t : Tm) : ClosedParts :=
  { scope := ProgramCertificates.checkScope (ControlFlow.entry c).length t
    inspect := ExpressionEffects.check G (ControlFlow.entry c) t
    tree := decide ((ProgramCertificates.claim c.expression).term = t) &&
      (ProgramCertificates.checkTreeUsing G images c.expression (sums := sums) ||
        PromiseCalls.requiresTree G images (ControlFlow.entryFacts G c) (fun _ => false) sums c.expression)
    empty := ExpressionEffects.emptyType G (ControlFlow.result c)
    emptyEntry := (ControlFlow.entry c).any (fun A => ExpressionEffects.emptyType G A) }

/-- The closed check at `Φ` from its parts. -/
def ClosedParts.at (p : ClosedParts) (G : NormalGraph ι) (Φ : Closed) (c : NodeEvidence ι) (t : Tm) (thr : Bool) :
    Bool :=
  let w := GraphCode.writeWithinAt G Φ c t
  let sel := GraphCode.selectedWithinAt Φ [] c.expression
  let selT := GraphCode.selectedThrowsWithinAt Φ [] c.expression
  p.scope && (!thr || ((p.inspect || w) || (p.tree && selT) || p.emptyEntry)) &&
    (((p.inspect || w) || (p.tree && sel)) || p.empty)

omit [Hashable ι] [Instantiates ι] in
/-- **The closed check from its parts is the closed check** (proved). -/
theorem closedParts_at (G : NormalGraph ι) (images : InstanceImageCheck G) (sums : List (ReadSummary ι))
    (Φ : Closed) (c : NodeEvidence ι) (t : Tm) (thr : Bool) :
    (closedParts G images sums c t).at G Φ c t thr =
      GraphCode.ArgumentRegionGraph.checkClosedNode G images sums Φ c t thr := by
  simp only [closedParts, ClosedParts.at, GraphCode.ArgumentRegionGraph.checkClosedNode, GraphCode.throwsWithin,
    Bool.and_assoc]

/-- A step's local effect on the regional route, its throw bounded where
`thr`: the least of its alternatives, each rebased to the entry through the
regional facts `rs` and read in the closed language (`ofFrame`): the closed
check (`checkClosedNode`), a call's frame (`callStep`), an element write's
frame (`elemWriteStep`), a field write's (`fieldWriteStep`). -/
def regional (G : NormalGraph ι) (images : InstanceImageCheck G) (sums : List (ReadSummary ι))
    (rs : SinglePass.RegionState) (cEv : NodeEvidence ι) (t : Tm) (thr : Bool)
    (parts : ClosedParts := closedParts G images sums cEv t) : Option Closed :=
  -- (the parts no bound enters checked once, `closedParts_at`)
  let closed := leastAccepted fun Φ => parts.at G Φ cEv t thr
  let rebased := fun (se : GraphCode.ArgumentRegionGraph.StepEffect) =>
    let ev := GraphCode.ArgumentRegionGraph.nodeRebase .empty [] rs.facts rs.values rs.fields se
    let n := ofFrame (Footprints.rebaseAll ev se.normal)
    if thr then joinOpt n (ofFrame (Footprints.rebaseAll ev se.raised)) else n
  let call := (GraphCode.ArgumentRegionGraph.callStep G images sums cEv t).bind rebased
  let write := (ExpressionEffects.elemWriteStep G (ControlFlow.entry cEv) t).bind fun w =>
    rebased (GraphCode.ArgumentRegionGraph.writeStepEffect w)
  let field := (ExpressionEffects.fieldWriteStep G (ControlFlow.entry cEv) t).bind fun w =>
    rebased (GraphCode.ArgumentRegionGraph.fieldStepEffect w)
  ascending.find? fun Φ => [closed, call, write, field].any fun a => a.any (·.le Φ)

/-- A step's local effects on the regional route with its throw bounded
where `handled` and with it bounded (`regional` at both, the bound-free
parts checked once): the same where `handled`. -/
def regionalBoth (G : NormalGraph ι) (images : InstanceImageCheck G) (sums : List (ReadSummary ι))
    (rs : SinglePass.RegionState) (cEv : NodeEvidence ι) (t : Tm) (handled : Bool) : Option Closed × Option Closed :=
  let parts := closedParts G images sums cEv t
  let raised := regional G images sums rs cEv t true parts
  (if handled then raised else regional G images sums rs cEv t false parts, raised)
end

/-! ## A member's interface -/

/-- What a member's own steps establish of its interface: its per-exit
summary (the closed bounds of its normal and exceptional exits), the
footprint of the function it returns, and the transfers its two runs
visited. -/
structure Established where
  summary : SourceElaboration.ClassSummary
  result : Closed
  returnAlias : Option Nat := none
  fresh : Bool := false
  freshRegion : Bool := false
  freshObj : Bool := false
  preservesPublic : Bool := false
  visits : Nat

/-- The labels of a file's plans. -/
abbrev Label (f : FilePlans) : Type := EquationStore.CheckedLabel f.F.equations f.F.primitive

/-- What the direct route reads of a member's visited steps (`directRead`):
its body's summary composed over the graph (`composeGraph`), none where the
composition does not settle; the returned values' functions' footprint,
whether any return was visited, any call position returned unchanged at
every reachable return, and whether every reachable return yields a fresh
array spine (`VisitRecord.outFresh`). -/
structure DirectRead where
  summary : Option SourceElaboration.ClassSummary
  result : Closed
  returns : Bool
  returnAlias : Option Nat := none
  fresh : Bool := false

/-- **A step's local summary from its visit's certificate**
(`SinglePass.StepCertificate`): at each exit, the meet of the closed bounds
below the mark (`Footprint.boundBelow`) of the exit specifications its
rules establish, each of which holds of the step (`Closed.holds_meet`);
`top` where no rule bounds that exit, and at both exits where the step's
scope check fails. Bound-independent: no enclosing bound is read. -/
def localSummary (q : SinglePass.StepCertificate) : SourceElaboration.ClassSummary :=
  let bound := fun (xs : List CallEffects.ExitSpec) =>
    match xs.map (fun x => Footprints.Footprint.boundBelow q.fresh x.frame) with
    | [] => Footprints.Closed.top
    | g :: gs => gs.foldl Footprints.Closed.meet g
  if q.scope then ⟨some (bound q.normal), some (bound q.exceptional)⟩
  else ⟨some .top, some .top⟩

/-- **A body's summary composed over its graph** (the note, §6: Seq-Eff on
both exits, choice at joins, a handler's entry at a caught throw; the rules
of `ClassSummary`): from the start label's entry, where nothing has
changed, each node `l` of local summary `S` at the bound `p` of the paths
reaching it passes `p ⊔ S.normal` to its successors (to the body's normal
exit at a return) and `p ⊔ S.exceptional` to its handler (to the body's
exceptional exit where it has none); the paths reaching a node join. A node
no visit reached has no local summary and passes nothing. The graph
worklist revisits a node when its entry rises, each at most 13 times (unreached, then three components of rank at
most 4). The composition is the least fixed point; an exit no visited
node reaches has no summary. -/
def composeGraph (nodes : Array Node) (start : Nat) (locals : Array (Option SourceElaboration.ClassSummary)) :
    Option SourceElaboration.ClassSummary :=
  let n := nodes.size
  let initial : Array (Option Closed) × SourceElaboration.ClassSummary :=
    ((Array.replicate n none).set! start (some keepAll), ⟨none, none⟩)
  let graph := (nodes.toList.map fun node => (node, ())).zipIdx
  let transfer := fun (((node, _), l) : (Node × Unit) × Nat)
      ((entry, out) : Array (Option Closed) × SourceElaboration.ClassSummary) => Id.run do
    match entry.getD l none, locals.getD l none with
    | some p, some S =>
      let N := SourceElaboration.ClassSummary.andThen (some p) S.normal
      let X := SourceElaboration.ClassSummary.andThen (some p) S.exceptional
      let mut entry := entry
      let mut out := out
      if node.continuation == .ret then out := { out with normal := SourceElaboration.ClassSummary.alt out.normal N }
      for t in successors node.continuation do
        entry := entry.set! t.label (SourceElaboration.ClassSummary.alt (entry.getD t.label none) N)
      match node.handler with
      | some t => entry := entry.set! t.label (SourceElaboration.ClassSummary.alt (entry.getD t.label none) X)
      | none => out := { out with exceptional := SourceElaboration.ClassSummary.alt out.exceptional X }
      return (entry, out)
    | _, _ => return (entry, out)
  (graphWorklist graph transfer (fun state l => state.1.getD l none) (16 * n + 2) initial).map (·.2)

/-- A step whose result type is empty never returns normally
(`ExpressionEffects.emptyType`, the pass's `deadNode`): its normal exit is
unreached. -/
def unreturning {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (claimed : Array (PointClaim ι)) (l : Nat)
    (S : SourceElaboration.ClassSummary) : SourceElaboration.ClassSummary :=
  match claimed[l]? with
  | some c => if ExpressionEffects.emptyType G c.type then { S with normal := none } else S
  | none => S

/-- The local summaries by label: each label's visits' summaries joined
(`ClassSummary.choice`). -/
def localsOf (n : Nat) (visits : List (Nat × SourceElaboration.ClassSummary)) :
    Array (Option SourceElaboration.ClassSummary) :=
  visits.foldl (init := Array.replicate n none) fun acc (l, S) =>
    if l < n then acc.set! l (some (match acc.getD l none with
      | some T => T.choice S
      | none => S)) else acc

section
variable {ι : Type} [DecidableEq ι] [Hashable ι] [Instantiates ι]

/-- **The direct route's summary of a member** from each visit's record of
its step's local certificate (`records`, `SinglePass.Walk.visits`): the
local summaries (`localSummary`) composed over the graph (`composeGraph`);
at each return the returned value's checked type's footprint (the join of
its signatures', `top` for a value of no function type). -/
def directRead (G : NormalGraph ι) (nodes : Array Node) (claimed : Array (PointClaim ι)) (start : Nat)
    (records : Array SinglePass.VisitRecord) (paramCount : Nat) (receiverless eligible : Bool) : DirectRead := Id.run do
  let n := nodes.size
  let mut result : Closed := keepAll
  let mut returns := false
  let mut retAliases : Option (List Nat) := none
  let mut freshResult := true
  for r in records do
    let l := r.label
    if l ≥ n then continue
    let node := nodes[l]!
    let c := claimed[l]!
    if node.continuation == .ret then
      returns := true
      if !r.outFresh then freshResult := false
      let T := match node.expression with
        | .var j => (c.context[j]?).getD c.type
        | _ => c.type
      result := join result (match PositiveRules.expand G T with
        | [.arrs L S] => if L.isEmpty && S.isEmpty then .top else
          ((L.map (·.effect)) ++ S.map (·.effect)).foldl (init := keepAll) fun acc e => join acc e.changeBound
        | _ => .top)
      if eligible && !(ExpressionEffects.emptyType G c.type || c.context.any (ExpressionEffects.emptyType G ·)) then
        let own := r.returnAliases.filter (· < paramCount)
        retAliases := match retAliases with
          | none => some own
          | some prev => some (prev.filter own.contains)
  let returnAlias := retAliases.bind fun qs => qs.head?.map fun q => if receiverless then q + 1 else q
  let locals := localsOf n (records.toList.map fun r => (r.label, unreturning G claimed r.label (localSummary r.certificate)))
  return ⟨composeGraph nodes start locals, result, returns, returnAlias, returns && freshResult⟩

end

/-- **A member's interface from its own steps**, given its plans and given
lines settled with its footprint open (`settledInterface`) and, where its
last settling run was the walk with no bound, that run's visits' records
(`grades`): the direct route's footprint from them
(`directRead`), else from a walk with no bound; and the regional route's,
where the direct route's footprint is more than keep/keep (no footprint is
below it): the walk under the regional fallback at `top` (its tables
`regionalInferred` there), each visited step's least regional
alternative (`regional`). The less of the two routes' footprints, the
throw bound where that route's throws are within it; the returned value's
checked type's footprint at every return. None where a run stops: the pass
establishes nothing of the member. A qualified or async body is `top` by
the language (`passMember`, `RequestJson.asyncEffects`). -/
def interface (f : FilePlans) (fuel : Nat) (i : Nat) («given» : Option (Std.HashMap String Json))
    (grades : Option (Array SinglePass.VisitRecord)) (visitsA : Nat)
    (prep : Option (MemberPrep f.F) := none) : Option Established := Id.run do
  let G : NormalGraph (Label f) := StoreView.graph f.F.store
  let I : PositiveCertificates.InstanceImageCheck G := StoreView.images f.F.store
  let answers : CertificateProducer.Answered G := {}
  let some (.ok plan) := f.plans[i]? | return none
  let .ok (.graph _ _ r) := plan.certify | return none
  if r.qualification.isSome || r.async then return some ⟨⟨some .top, some .top⟩, .top, none, false, false, false, false, 0⟩
  let (paramCount, receiverless, aliasEligible) := match f.fr.units[i]? with
    | some (fn, tps, none) =>
      (fn.params.length, !r.receiver,
        tps.isEmpty && !fn.async && !fn.convertsReceiver && fn.guard.isNone && !fn.params.any (·.rest))
    | _ => (0, true, false)
  let nodes := r.program.toArray
  let claimed := r.claims.toArray
  let n := nodes.size
  -- The walk the regional route (and, with no grades, the direct route,
  -- its visits recording their steps' local effects) runs: the code
  -- requests run first, as `passMember` checks them. When `prep` is supplied
  -- from the member's settling preparation, reuse its expression obligations,
  -- vocabulary, accepted nested code runs, and confinement table directly.
  let prepared : Unit → Option ((Option SinglePass.Regional →
      Except (SinglePass.WalkStop (Label f) G) (SinglePass.WalkState (Label f) G × Nat)) × (CodeEntry (Label f) → Bool)) :=
      fun _ => SinglePass.work "propose: preparation" (f.fr.workItem i) fun _ => do
    let line := given.bind fun m => m.get? (f.fr.unitId i)
    let main : GivenHeads _ := match line with
      | some l => match (l.getObjVal? "graph").bind (GivenHeads.fromJson r.program.length) with
        | Except.ok g => g
        | Except.error _ => {}
      | none => {}
    let (known, pool, givenFresh, table, sumsAnswers, framed) ← match prep with
      | some p =>
        if anyCodeFailed p.codeRuns then none
        else pure (p.e ++ p.rendered, p.pool, p.givenFresh, p.table, p.sumsAnswers, (p.confinement.map (·.framedFull)).getD [])
      | none =>
        let labels := r.searchLabels
        let .ok (e, next) := ExpressionClaims.produceUsing G I labels (StoreView.valid r.types)
          (StoreView.projection r.types) fuel r.obligations { answers with summaries := #[], summaryAnswers := {} }
          | none
        let (rendered, next) := ExpressionClaims.renderKnownUsing G I labels (StoreView.valid r.types) r.nodePlans next
        let vocabBase := CertificateProducer.vocabularyBase G labels
        let pool := CertificateProducer.vocabularyFrom vocabBase r.claims r.inputs
        let givenFresh := proposeFreshHeads G r.program r.claims r.start
        let codeStep := fun (table : List (CodeEntry _)) (sumsAnswers : CertificateProducer.Answered G)
            ((q, ci) : CodeRequest _ × Nat) =>
          let hints := (r.codeHints[ci]?).getD {}
          let rq := q.asRequest r.toRequest
          let eff := q.entry.row.effect
          -- (the code's conditions and bound are the check's own,
          -- `ProgramTyping.codeConditions` and `ProgramTyping.codeBound`: a
          -- proposal's run is the run the check makes)
          let conditions := ProgramTyping.codeConditions q.entry
          if !conditions || !RequestJson.asyncAdmits q.async eff then
            ({ index := ci, outcome := .refused s!"code {ci}", answers := sumsAnswers, line := "" } : CodeRun _ _)
          else
          let codeBound := ProgramTyping.codeBound q.entry
          let codePool := CertificateProducer.vocabularyFrom vocabBase rq.claims rq.inputs
          let codeGiven : GivenHeads _ := codeGivenAt (f.fr.unitId i) given rq.program.length ci
          let (o, _, a, _) := SinglePass.runRecorded "code" "direct"
              (runDigests r line s!"code {ci}" (boundText codeBound none)) (fun x => x.2.1.visited) fun _ =>
            SinglePass.run G I codePool fuel rq.program rq.claims rq.start rq.inputs q.entry.goal
            hints.requirements hints.cuts hints.candidates rq.entryIndices [] (e ++ rendered) (GraphCode.admits table)
            r.aliases .ordinary sumsAnswers #[] 1000000000 codeBound codeGiven.implies codeGiven.args
          { index := ci, outcome := o.asRefusal, answers := a, line := "" }
        let (codeRuns, table, sumsAnswers) := codesInOrder (·.1.entry) codeStep [] next r.codes.zipIdx
        if codeRuns.any fun c => !(c.outcome matches .accepted) then none
        else pure (e ++ rendered, pool, givenFresh, table, sumsAnswers,
          (((proposeConfinement (f.fr.isInitialization i) G r.program r.claims r.start [] r.publicEntry (r.effectSpec.isSome && r.publicEntry.isSome)).map (·.framedFull)).getD []))
    let codes := GraphCode.admits table
    pure (fun (rg : Option SinglePass.Regional) =>
      SinglePass.work "propose: member run" (f.fr.workItem i) fun _ =>
      SinglePass.runRecorded "propose-walk" (if rg.isSome then "regional-top" else "direct")
        (runDigests r line "main" (boundText none rg)) (fun x => match x with | .ok (σ, _) => σ.walk.visited | .error _ => 0) fun _ =>
      SinglePass.runWalk G I pool fuel r.program r.claims r.start r.inputs r.goal r.assertions r.cuts r.candidates
        r.entryIndices [] known codes r.aliases .ordinary sumsAnswers #[] 1000000000 none
        main.implies main.args r.ensures main.inputs r.entrySeparation none false false rg rg.isNone framed givenFresh, codes)
  -- (prepared once, where a walk needs it; `directWalk` memoizes `walk none`)
  let prepared := Thunk.mk prepared
  let directWalk := Thunk.mk fun _ =>
    match prepared.get with
    | none => none
    | some (walk, codes) => some (walk none, codes)
  let regionalWalk := Thunk.mk fun _ =>
    match prepared.get with
    | none => none
    | some (walk, codes) =>
      let tables := SinglePass.work "propose: regional tables" (f.fr.workItem i) fun _ => regionalInferred r .top [] none
      let (names, heads) := (regionalFromJson r.program.length tables).toOption.getD ([], #[])
      let rgTop : SinglePass.Regional := { Φ := .top, regions := [], exc := false, names, heads }
      some (walk (some rgTop), codes)
  let validWalk : Thunk (Option ((SinglePass.WalkState (Label f) G × Nat) × (CodeEntry (Label f) → Bool) × Bool)) := Thunk.mk fun _ =>
    let pick (isReg : Bool) (w : Option (Except (SinglePass.WalkStop (Label f) G) (SinglePass.WalkState (Label f) G × Nat) × (CodeEntry (Label f) → Bool))) :=
      match w with
      | some (.ok (σ, reach), codes) => if σ.walk.visited < reach then none else some ((σ, reach), codes, isReg)
      | _ => none
    pick false directWalk.get <|> pick true regionalWalk.get
  -- The direct route: the settling run's steps, else a walk with no bound (falling back to regional at `top`).
  let (read, visits, fromRegional) ← match grades with
    | some gs => pure (SinglePass.work "propose: direct read" (f.fr.workItem i) fun _ =>
        directRead G nodes claimed r.start gs paramCount receiverless aliasEligible, visitsA, false)
    | none =>
      let some ((σ, _), _, isReg) := validWalk.get | return none
      pure (directRead G nodes claimed r.start σ.walk.visits paramCount receiverless aliasEligible, σ.walk.visited, isReg)
  let normal := read.summary.bind (·.normal)
  -- The regional route: the walk under the regional fallback at `top`, run
  -- where the direct route's footprint is more than keep/keep (no footprint
  -- is below it).
  let (regionalS, visitsB) : Option SourceElaboration.ClassSummary × Nat :=
    if normal == some keepAll || r.effectSpec.isSome then (none, 0) else
    match regionalWalk.get with
    | none => (none, 0)
    | some (resB, _) =>
    match resB with
    | .ok (σB, reachB) =>
      if σB.walk.visited < reachB then (none, σB.walk.visited) else
      let sumsB := σB.answers.summaries.toList
      -- (each visited step's local summary: its effect on normal return and
      -- with its throw bounded, `regionalBoth`, `top` where none bounds an
      -- exit; composed over the graph, `composeGraph`)
      let locals := SinglePass.work "propose: regional local effects" (f.fr.workItem i) fun _ =>
        (List.range n).foldl (init := (Array.replicate n none : Array (Option SourceElaboration.ClassSummary))) fun acc l =>
        match σB.walk.labels[l]? with
        | some (lw : SinglePass.LabelWalk (Label f)) => match lw.visited, lw.entry, lw.stepped, lw.region with
          | true, some entry, some st, some rs =>
            let node : Node := nodes[l]!
            let c : PointClaim (Label f) := claimed[l]!
            let width := c.context.length
            let ordinaryEv : Option (OrdinaryEvidence (Label f)) := match st.stepDeriv, st.stepEffect with
              | some dv, _ => some (.proof dv)
              | none, some _ => some .effect
              | none, none => none
            let cEv : NodeEvidence _ := ⟨ordinaryEv, some ⟨c.context, node.expression, c.type⟩, [],
              {}, st.stepEffect, {}, none, [], [], [], none⟩
            -- A scoped inspection satisfies ClosedParts.at at the first
            -- closed bound, on both exits. No fact of its entry is read.
            let Γ := ControlFlow.entry cEv
            let (a, b) := if ExpressionEffects.check G Γ node.expression &&
                ProgramCertificates.checkScope Γ.length node.expression then (some keepAll, some keepAll)
              else
                let kHere := (SinglePass.materialize entry width (List.range width) true).1
                regionalBoth G I sumsB rs { cEv with knowledge := SinglePass.regionalFacts kHere st.stepK }
                  node.expression false
            acc.set! l (some (unreturning G claimed l ⟨some (a.getD .top), some (b.getD .top)⟩))
          | _, _, _, _ => acc
        | none => acc
      (composeGraph nodes r.start locals, σB.walk.visited)
    | .error _ => (none, 0)
  -- The route of the less normal bound, its summary (`top` at an exit no
  -- composition settles): the member's summary.
  let topS : SourceElaboration.ClassSummary := ⟨some .top, some .top⟩
  let (S, usedRegional) := match read.summary, regionalS with
    | some a, some b => if (b.normal.getD .top).le (a.normal.getD .top) && !(a.normal.getD .top).le (b.normal.getD .top)
        then (b, true) else (a, false)
    | some a, none => (a, false)
    | none, some b => (b, true)
    | none, none => (topS, false)
  let fresh := read.fresh && !usedRegional && !fromRegional &&
    r.stated.all (fun s => s.regions.isEmpty && s.spec.isNone && (S.normal.getD .top).le s.closed)
  let retAllInert : Bool :=
    (List.range n).all fun l =>
      match nodes[l]?, claimed[l]? with
      | some nd, some cl => !(nd.continuation matches .ret) || LocalConfinement.inertTy G cl.type
      | _, _ => true
  let (freshRegion, freshObj) : Bool × Bool :=
    if !retAllInert && r.regional.isNone && r.poly.isNone &&
        (r.effectSpec.isSome || r.stated.all (fun s => s.regions.isEmpty && s.spec.isNone)) then
      let (sp, ot, ce, pub, useTO) :
          CallEffects.EffectSpec × Bool × EffectSpecCheck.ConfinedEntry × Option (List Nat) × Bool :=
        match r.effectSpec with
        | some (sp, ot) => (sp, ot, r.confinedEntry, r.publicEntry, !ot)
        | none => ({ entries := [], dflt := .any }, false, {}, none, false)
      let wantFR := r.effectSpec.isSome || fresh || r.fresh
      match directWalk.get with
      | none => (false, false)
      | some (res, codes) =>
        match res with
        | .ok (σ, reach) =>
          if σ.walk.visited < reach then (false, false)
          else
            let confOpt : Option LocalConfinement.Table :=
              if r.effectSpec.isSome then
                let c := LocalConfinement.propose G r.program r.claims r.start r.publicEntry
                  (forcePublic := r.publicEntry.isSome) (enableDirectPublic := true) (enableNoConfined := true) (escapedBase := true)
                if (c.modHolders.isNone || c.modHolders == r.publicEntry) &&
                   SinglePass.checkWalkConfinement G (σ.answers.images I) codes σ.answers.summaries.toList
                     r.program r.claims r.start r.inputs.length c σ.walk then some c
                else none
              else none
            let ownedFn : Nat → List Nat := match confOpt with
              | some c => fun l => if c.framedNodes.contains l then (c.at l).owned else []
              | none => fun _ => []
            let ownedArrFn : Nat → List Nat := SinglePass.specConfOwnedArr confOpt
            let tbl := EffectSpecCheck.proposeTable G r.program r.claims r.start sp ce
              (fun _ => false) pub r.inputs.length ownedFn [] useTO r.inputs ownedArrFn
            let retNodes := (List.range n).filter fun l =>
              match σ.walk.labels[l]?, nodes[l]? with
              | some lw, some nd => lw.visited && (nd.continuation matches .ret)
              | _, _ => false
            let (candFR, candFO) :=
              if retNodes.isEmpty then (false, false)
              else
                retNodes.foldl (init := (wantFR, true)) fun (cfr, cfo) l =>
                  if !cfr && !cfo then (false, false)
                  else match nodes[l]?, claimed[l]? with
                  | some nd, some cl =>
                    let hint := EffectSpecCheck.classifyNode G false cl nd
                    let post := EffectSpecCheck.proposeStepHint G sp pub r.inputs.length ce (ownedFn l) [] r.inputs cl nd hint (tbl.at l) (ownedArrFn l)
                    (cfr && post.freshArr.contains 0, cfo && post.freshObjExact.contains 0)
                  | _, _ => (false, false)
            if !candFR && !candFO then (false, false)
            else
              let check (fr fo : Bool) : Bool :=
                let goal : EffectSpecCheck.Goal :=
                  { spec := sp, onThrow := ot, freshRegion := fr, freshObj := fo, confined := ce, table := tbl }
                SinglePass.checkWalkEffectSpec G (σ.answers.images I) codes σ.answers.summaries.toList
                  r.program r.claims r.start goal σ.walk (fun _ => none) pub r.inputs.length ce ownedFn [] useTO r.inputs ownedArrFn
              if candFR && candFO && check true true then (true, true)
              else (candFR && check true false, candFO && check false true)
        | .error _ => (false, false)
    else (false, false)
  let needsPreservesPublic : Bool :=
    match r.effectSpec with
    | some (sp, _) => !sp.isModStateOnly || !retAllInert
    | none => !retAllInert && (S.normal == some keepAll || r.stated.any (·.closed == keepAll))
  let preservesPublic : Bool :=
    if needsPreservesPublic && !r.async && r.poly.isNone && r.qualification.isNone then
      let np := r.inputs.length - r.siblings.length
      let pubForNc : Option (List Nat) := r.publicEntry <|> (if r.effectSpec.isNone then some r.confinedEntry.allSlots else none)
      if LocalConfinement.proposePreservesPublicOk G r.program r.claims r.start np pubForNc r.confinedEntry.modOwned then
        match validWalk.get with
        | none => false
        | some ((σ, _), codes, _) =>
          let conf := LocalConfinement.propose G r.program r.claims r.start pubForNc
            (forcePublic := r.effectSpec.isSome && r.publicEntry.isSome)
            (enableDirectPublic := true) (enableNoConfined := true)
            (preservesPublicParams := some np)
            (modConfinedEntry := r.confinedEntry.modOwned) (escapedBase := true)
          (conf.modHolders.isNone || conf.modHolders == pubForNc) &&
          SinglePass.checkWalkConfinement G (σ.answers.images I) codes σ.answers.summaries.toList
            r.program r.claims r.start r.inputs.length conf σ.walk &&
          SinglePass.checkStartDirectPublic r.inputs.length r.start conf &&
          SinglePass.checkStartNoConfined r.inputs.length r.start conf
      else false
    else false
  return some ⟨S, if read.returns then read.result else .top, read.returnAlias, fresh, freshRegion, freshObj, preservesPublic, visits + visitsB⟩

/-- A plan's request at `top` with no throw bound: its walk unbounded. -/
def openAt (f : FilePlans) (i : Nat) : FilePlans :=
  { f with plans := f.plans.zipIdx.map fun (p, j) => if j != i then p else p.map fun
    | .graph name pos r => .graph name pos { r with footprint := .top, onThrow := false } }

/-- Whether member `i`'s plan runs its main graph with no bound when open
(`passMember`'s `bounded`): no fresh result stated. -/
def openUnbounded (f : FilePlans) (i : Nat) : Bool :=
  match f.plans[i]? with
  | some (.ok (.graph _ _ r)) => !r.fresh && !r.freshRegion && !r.freshObj && !r.preservesPublic && r.regional.isNone && r.effectSpec.isNone && r.poly.isNone
  | _ => false

/-- The implications listed in `given` for unit `u`, as `(label, test, target)`. -/
private def implicationsIn («given» : Option (Std.HashMap String Json)) (u : String) :
    List (Nat × Nat × Nat) :=
  match given.bind (·.get? u) with
  | none => []
  | some line =>
    match ((line.getObjVal? "graph").bind Json.getArr?).toOption with
    | none => []
    | some rows =>
      rows.toList.flatMap fun row =>
        match (row.getObjValAs? Nat "label").toOption,
            ((row.getObjVal? "implies").bind Json.getArr?).toOption with
        | some l, some imps =>
          imps.toList.filterMap fun x => do
            let a ← (x.getObjValAs? Nat "test").toOption
            let b ← (x.getObjValAs? Nat "target").toOption
            pure (l, a, b)
        | _, _ => []

/-- The head candidates and implications dropped while settling member `i`
from `(orig, origGiven)` to `(settled, settledGiven)`. -/
private def settledDropsOf (orig settled : FilePlans) (origGiven settledGiven : Option (Std.HashMap String Json))
    (i : Nat) : SettledDrops :=
  let origCands : List (Nat × List HeapKnowledge.Candidate) := match orig.plans[i]? with
    | some (.ok (.graph _ _ r)) => r.candidates
    | _ => []
  let settledCands : List (Nat × List HeapKnowledge.Candidate) := match settled.plans[i]? with
    | some (.ok (.graph _ _ r)) => r.candidates
    | _ => []
  let candDrops := origCands.filterMap fun (l, cs) =>
    let kept := (settledCands.filter (·.1 == l)).flatMap (·.2)
    let dropped := cs.filter (!kept.contains ·)
    if dropped.isEmpty then none else some (l, dropped)
  let u := orig.fr.unitId i
  let settledImps := implicationsIn settledGiven u
  let implDrops := (implicationsIn origGiven u).filter (!settledImps.contains ·)
  (candDrops, implDrops)

/-- Member `i`'s plans and given lines settled with its footprint open, as
`passGroupMode8` settles them (`inferredSettle`'s runs and next states),
each run reporting its visits' records (`passMember`'s `grading`),
then its interface from its steps there: from the last run's, where that
run walked its graph with no bound. Also returns the proposals dropped
during settling (`SettledDrops`). -/
def settledInterface (f : FilePlans) (fuel : Nat) (i : Nat) : Option Established × SettledDrops :=
  let keepFp : Bool := match f.plans[i]? with
    | some (.ok (.graph _ _ r)) => r.footprint == keepAll && !r.onThrow
    | _ => false
  let f := if keepFp then f else openAt f i
  let given := some (f.computedGiven {} false false none [i])
  let f := f.withFreshApart false [i]
  let candidates : List (Nat × List HeapKnowledge.Candidate) := match f.plans[i]? with
    | some (.ok (.graph _ _ r)) => r.candidates
    | _ => []
  let heads := (candidates.filter fun (c : Nat × List HeapKnowledge.Candidate) => !c.2.isEmpty).length
  let readRun := fun (g : FilePlans)
      (res : Except String (MemberRun (EquationStore.CheckedLabel g.F.equations g.F.primitive)
        (CertificateProducer.Answered (StoreView.graph g.F.store)))) =>
    match res with
    | .ok m =>
      let why : Option (String × Option (Nat × List HeapKnowledge.Candidate)) := match m.outcome with
        | .refused w lacks _ => some (w, lacks)
        | _ => none
      -- The main graph's walk with no bound, where the run made it
      -- (`openUnbounded`, the direct route): its visits' records
      -- where it was accepted, its refusal kept (`none`) where not.
      let walked : Option (Option (Array SinglePass.VisitRecord × Nat)) :=
        if openUnbounded g i then match m.main with
          | some mr => if mr.route matches FootprintRoute.direct then
              (if mr.outcome matches .accepted then
                (if (MainRun.counts mr).grades.isEmpty then none
                  else some (some ((MainRun.counts mr).grades, (MainRun.counts mr).visited)))
                else some none) else none
          | none => none
        else none
      (why, walked)
    | .error _ => (none, none)
  match f.prepareMember fuel i given with
  | some prep =>
    let s := settleInferred
      (fun (g : { h : FilePlans // h.F = f.F }) gv => SinglePass.work "propose: settling run" (f.fr.workItem i) fun _ =>
        readRun g.1 (g.1.passMemberGraphPrepared fuel i gv false true (g.2.symm ▸ prep)))
      (fun res => res.1)
      (fun runs (g : { h : FilePlans // h.F = f.F }) gv w =>
        (g.1.inferredNextAllPrepared f given prep g.2 fuel false [] gv i w (runs % 2 == 0)).map fun
          | ⟨(g', gv', ls', d', _), hF'⟩ => (⟨g', hF'⟩, gv', ls', d'))
      (4 * heads + 3) ⟨f, rfl⟩ given [] 0 0
    let drops := settledDropsOf f s.state.1 given s.given i
    let prepLast : MemberPrep s.state.1.F := s.state.2.symm ▸ prep
    let est := SinglePass.work "propose: member interface" (f.fr.workItem i) fun _ =>
      match s.last.2 with
      | some none =>
        let tryReg : Bool := match s.state.1.plans[i]? with
          | some (.ok (.graph _ _ r)) => r.stated.any (·.closed == keepAll)
          | _ => false
        if tryReg then interface s.state.1 fuel i s.given none 0 (some prepLast) else none
      | some (some (gs, v)) => interface s.state.1 fuel i s.given (some gs) v (some prepLast)
      | none => interface s.state.1 fuel i s.given none 0 (some prepLast)
    (est, drops)
  | none =>
    let s := settleInferred
      (fun (g : FilePlans) gv => SinglePass.work "propose: settling run" (f.fr.workItem i) fun _ =>
        readRun g (g.passMember fuel i false 1000000000 1 gv none false true))
      (fun res => res.1)
      (fun runs (g : FilePlans) gv w => g.inferredNextAll fuel false [] gv i w (diagnose := runs % 2 == 0))
      (4 * heads + 3) f given [] 0 0
    let drops := settledDropsOf f s.state given s.given i
    let est := SinglePass.work "propose: member interface" (f.fr.workItem i) fun _ =>
      match s.last.2 with
      | some none =>
        let tryReg : Bool := match s.state.plans[i]? with
          | some (.ok (.graph _ _ r)) => r.stated.any (·.closed == keepAll)
          | _ => false
        if tryReg then interface s.state fuel i s.given none 0 none else none
      | some (some (gs, v)) => interface s.state fuel i s.given (some gs) v none
      | none => interface s.state fuel i s.given none 0 none
    (est, drops)

/-- The search depth of a proposal's runs: the pipeline's
(`pipeline/verify-source.mts`, `searchDepth`), which every check is given. -/
def proposalDepth : Nat := 12

/-! ## The fold over a file's functions -/

/-- What the functions of a file read of each other while proposed: the
summary of a function's written closed footprint and throw bound where it
states one without regions (`ClassSummary.ofFormat`), `top` where it states
one with regions. This is the reading of a statement the claims document
gives the function (`fragmentClaims`, a footprint and a throw flag, which
`RequestJson.statedWithin` compares with the statement), and changes with
that document's format. -/
def written (f : Fragment.Fn) : Option SourceElaboration.ClassSummary :=
  f.stated.map fun s => if s.regions.isEmpty && s.spec.isNone then .ofFormat s.closed s.onThrow else .ofFormat .top false

/-- Inference at one fixed front and member planner, shared across groups
and proposal rounds. The index selects a member and list equality checks every
ordered stand-in, including its normal and exceptional effects. -/
abbrev RoundAnswers := Std.HashMap Nat (List (List StandIn × Option Established × SettledDrops))

structure RoundState (σ : Type) where
  answers : RoundAnswers := {}
  planning : σ
  /-- The ordered final stand-ins used to plan the checked members. -/
  result : List StandIn := []

/-- Untrusted pre-check for `PassProposals`: whether callback parameter at
entry slot `entrySlot` satisfies the non-escape discipline (`checkScopedStart`
and `checkScopedNode`) under the current planned graph and confinement table.
Exact soundness is always re-verified by `ScopedCallbacks.checkGoalScopedNode`. -/
@[nospecialize] private def proposeNonEscapingChecked {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι]
    (G : PositiveGraphs.NormalGraph ι) (r : SourceElaboration.SourceRequest σ ι)
    (conf : LocalConfinement.Table) (entrySlot : Nat) : Bool := Id.run do
  let startCtx := (r.claims[r.start]?.map (·.context)).getD []
  if !(entrySlot < startCtx.length && PolyCalls.hasArrsClause G (startCtx.getD entrySlot [])) then
    return false
  let entryOk :=
    r.entryIndices.all (fun a => !a.fact.slots.contains entrySlot &&
      !a.fact.entrySlots.contains entrySlot && a.cond.all (· != entrySlot)) &&
    r.ensures.all (fun F => F.slots.all (fun s => s == 0 || s - 1 != entrySlot) &&
      !F.entrySlots.contains entrySlot) &&
    r.goal.slot.all (· != entrySlot)
  if !entryOk then return false
  let mut mkNodes : List Nat := []
  let mut st := ScopedCallbacks.proposeScopedTable r.program r.claims r.start [entrySlot] mkNodes
  for _ in List.range 4 do
    let nextMk := (List.range r.program.length).filter fun l =>
      match r.program[l]?, r.claims[l]? with
      | some nd, some c =>
        let S := st.at l
        !S.isEmpty && ScopedCallbacks.tmMentionsAny S 0 nd.expression && PolyCalls.isScopedMake G c nd
      | _, _ => false
    if nextMk == mkNodes then break
    mkNodes := nextMk
    st := ScopedCallbacks.proposeScopedTable r.program r.claims r.start [entrySlot] mkNodes
  if !r.assertions.all (fun (l, k) =>
      ScopedCallbacks.knowledgeDisjointFrom ((r.claims[l]?).map (·.context.length) |>.getD 0) (st.at l) k) then
    return false
  return (List.range r.program.length).all fun l =>
    match r.program[l]?, r.claims[l]? with
    | some node, some c =>
      let S := st.at l
      if S.isEmpty then true
      else
        let nc := conf.at l
        let boundsOk := S.all (· < c.context.length) &&
          nc.owned.all (!S.contains ·) && nc.ownedArr.all (!S.contains ·) &&
          nc.ownedSpines.all (!S.contains ·) && nc.freshFields.all (!S.contains ·)
        let exprOk :=
          if !ScopedCallbacks.tmMentionsAny S 0 node.expression then true
          else match node.expression with
            | .var s => S.contains s
            | .test tag (.var s) => S.contains s && ScopedCallbacks.tagSafeForMask tag
            | .makeAt (.graph _ _ _ _ _ .call false _) _ _ =>
                mkNodes.contains l && PolyCalls.isScopedMake G c node
            | .invoke (.var fnSlot) recv argTms =>
                if S.contains fnSlot then
                  !ScopedCallbacks.tmMentionsAny S 0 recv &&
                  !ScopedCallbacks.tmMentionsAnyList S 0 argTms &&
                  ScopedCallbacks.cbArrowIsOrdinary G (c.context.getD fnSlot [])
                else
                  !ScopedCallbacks.tmMentionsAny S 0 recv &&
                  match PolyCalls.polyCallSignatureAt G c node.expression with
                  | some (arrow, calleePe) =>
                    argTms.zipIdx.all (fun (a, idx) =>
                      !ScopedCallbacks.tmMentionsAny S 0 a ||
                      match a with
                      | .var _ => calleePe.callbacks.any fun cb => cb.param == idx && cb.nonEscaping
                      | _ => false) &&
                    arrow.effect.pre.all fun F =>
                      (F.slots ++ F.entrySlots).all fun pos =>
                        pos == 0 || match argTms[pos - 1]? with
                          | some t => !ScopedCallbacks.tmMentionsAny S 0 t
                          | none => true
                  | none => false
            | _ => false
        let resScoped :=
          mkNodes.contains l ||
          match node.expression with
          | .var s => S.contains s
          | _ => false
        boundsOk && exprOk && ScopedCallbacks.checkScopedCont r.claims st l node resScoped
    | _, _ => true

/-- **One function's proposal by the pass** (function `i`, of name and
position `f`): its member planned by `planOf` with each function `found`
names at its proposal, every other at `prior`'s, else at its written
effect, else `top`; a member of its own group (a cycle of two or more
functions) at its written effect or `top` whatever was found of it, so
the proposal is a function of the function and of the proposals of the
functions it reaches outside its group; its interface from its own steps
(`settledInterface`); the functions `controls` names at their stand-ins.
A written effect's footprint and throw bound are kept whole (their summary,
`ClassSummary.ofFormat`), its steps proposing its returned function's
footprint. A self-recursive function's own reads are found by a **bounded
search** of at most 25 rounds: a summary read, first both exits keeping
everything, joined exit by exit with what the steps establish
(`ClassSummary.choice`) until each exit they establish is within the one
read (`ClassSummary.within`); none where no round of the 25 stops. That 25
rounds suffice is argued, not proved: a round that does not stop raises a
component of an exit's bound, at most 4 times for each of the 3 components
of the 2 exits. The round that stops proposes the summary read; the
function's own unit checks it.
None where the pass
establishes nothing of it (callers read it at its written effect or `top`).
With `results` (`--force-proposals`, the adversarial proposal), each returned
function's footprint keep/keep. -/
@[nospecialize] def proposeOne {σ : Type} (fr : Front) (controls : List String) (force : List String) (prior : List StandIn)
    (found : List StandIn) (planOf : List StandIn → String → StateM σ (Except String FilePlans)) (i : Nat) (f : Fragment.Fn) :
    StateM (RoundState σ) (Option StandIn × SettledDrops) := do
  let cycle := (fr.group i).filterMap fun j => match fr.units[j]? with
    | some (g, _, none) => if j != i && (fr.group i).length > 1 then some g.name else none
    | _ => none
  let declared : List (String × Option SourceElaboration.ClassSummary) := fr.units.filterMap fun (g, _, c) =>
    if c.isNone && !controls.contains g.name then some (g.name, written g) else none
  let reads := fun (own : Option StandIn) => (found.filter (!cycle.contains ·.name)) ++ declared.filterMap fun (nm, w) =>
    if nm == f.name then own
    else if !cycle.contains nm && found.any (·.name == nm) then none
    else match (if cycle.contains nm then none else prior.find? (·.name == nm)), w with
      | some p, _ => some p
      | none, some S => some { name := nm, summary := S }
      | none, none => some { name := nm }
  let establish (own : Option StandIn) : StateM (RoundState σ) (Option Established × SettledDrops) := do
    let inputs := reads own
    let state ← get
    let previous := state.answers.getD i []
    if let some (_, answer, drops) := previous.find? (·.1 == inputs) then return (answer, drops)
    let (planned, planning) := (planOf inputs f.name).run state.planning
    let (answer, drops) : Option Established × SettledDrops := SinglePass.work "propose: establish" (fr.nameItem f.name) fun _ =>
      match planned.toOption with
      | none => (none, ([], []))
      | some fp =>
        match (List.range fp.fr.units.length).find? fun j => match fp.fr.units[j]? with
          | some (g, _, none) => g.name == f.name && g.namePos == f.namePos
          | _ => false with
        | none => (none, ([], []))
        | some j => settledInterface fp proposalDepth j
    set (σ := RoundState σ) { state with answers := state.answers.insert i ((inputs, answer, drops) :: previous), planning }
    return (answer, drops)
  -- A written effect bounds `summary` by `S`. When `S`'s normal exit already
  -- keeps everything (or `f` states spine regions) and `f.ret` cannot carry a
  -- returned-function footprint, nothing tighter can be inferred and `establish`
  -- is skipped. Otherwise infer a tighter summary within `S` (falling back to
  -- `S` if inference fails or does not tighten within `S`), so recursive
  -- functions with a conservative written bound (e.g. `values: "any"`) keep
  -- facts across recursive calls when their bodies actually preserve them.
  let canReturnFn := (resultWithFootprint fr.d.types f.ret keepAll).isOk
  let hasRegions := f.stated.any fun s => !s.regions.isEmpty || s.spec.isSome
  let hasSpec := f.stated.any (·.spec.isSome)
  let wantsFresh := f.stated.any (·.fresh)
  let inferRecursive (limit : Option SourceElaboration.ClassSummary) :
      StateM (RoundState σ) (Option Established × SettledDrops) := do
    -- A recursion assumption, per exit, found by a bounded search: first
    -- both exits keeping everything; kept where each exit of what the
    -- body establishes entails the assumption's (`ClassSummary.within`,
    -- `ClassSummary.within_weakens`), else widened to the join
    -- (`ClassSummary.choice`, `ClassSummary.within_choice`); none after
    -- 25 rounds that do not stop. (Argued, not proved: a round that does
    -- not stop raises a component of an exit's bound, at most 4 raises
    -- for each of the 3 components of the 2 exits.)
    let mut assumed : SourceElaboration.ClassSummary := .ofFormat keepAll true
    let mut lastDrops : SettledDrops := ([], [])
    for _ in List.range 25 do
      if let some lim := limit then
        if !assumed.within lim then return (none, lastDrops)
      let (got, drops) ← establish (some { name := f.name, summary := assumed })
      lastDrops := drops
      match got with
      | none => return (none, lastDrops)
      | some got =>
        if got.summary.within assumed then
          return (some { got with summary := assumed }, lastDrops)
        assumed := assumed.choice got.summary
    return (none, lastDrops)
  let tighterWithin (got S : SourceElaboration.ClassSummary) : Bool :=
    let (gfp, gon) := got.format
    let (sfp, son) := S.format
    got.within S && gfp.le sfp && (!son || gon)
  if let some basePe := f.basePolyEffect then do
    let proposePolyOnce (curPe : CallEffects.PolyEffect) : StateM (RoundState σ) CallEffects.PolyEffect := do
      let inputs := reads (some { name := f.name, poly := some curPe })
      let state ← get
      let (planned, planning) := (planOf inputs f.name).run state.planning
      set (σ := RoundState σ) { state with planning }
      return match planned.toOption with
        | none => curPe
        | some fp =>
          match (List.range fp.fr.units.length).find? fun j => match fp.fr.units[j]? with
            | some (g, _, none) => g.name == f.name && g.namePos == f.namePos
            | _ => false with
          | none => curPe
          | some j =>
            match fp.plans[j]? with
            | some (.ok (.graph _ _ r)) =>
              let G := StoreView.graph fp.F.store
              let conf := LocalConfinement.propose G r.program r.claims r.start r.publicEntry (forcePublic := true)
              let extraSpecs := r.polyCallArgs.map fun (l, args) =>
                (l, args.filterMap fun | .closed sp | .join _ sp => some sp | .var _ => none)
              let prop := PolyCalls.proposeOwnSpec G r.program r.claims r.start curPe (!r.receiver) r.confinedEntry conf extraSpecs
              let nextOwn := PolyCalls.combineSpecs curPe.own prop
              let recv := !r.receiver
              let nextCbs := curPe.callbacks.map fun cb =>
                if cb.callbackPre.isSome then { cb with nonEscaping := true }
                else if !cb.nonEscaping then cb
                else
                  let entrySlot := if recv then cb.param else cb.param + 1
                  { cb with nonEscaping := proposeNonEscapingChecked G r conf entrySlot }
              let candPe : CallEffects.PolyEffect := { curPe with own := nextOwn, callbacks := nextCbs }
              let nParams := if recv then f.params.length else 1 + f.params.length
              let nextConfined := PolyCalls.proposeOwnConfined G r.program r.claims r.start candPe recv nParams r.inputs.length r.confinedEntry conf extraSpecs
              { candPe with ownConfined := nextConfined }
            | _ => curPe
    let initPe : CallEffects.PolyEffect :=
      { basePe with callbacks := basePe.callbacks.map fun cb => { cb with nonEscaping := true } }
    let pe1 ← proposePolyOnce initPe
    let pe ← if (fr.mentions i).contains f.name && pe1 != initPe then proposePolyOnce pe1 else pure pe1
    return (some { name := f.name, poly := some pe }, ([], []))
  if (reads none).any fun s => s.poly.isSome && (fr.mentions i).contains s.name then
    return (none, ([], []))
  let infer : StateM (RoundState σ) (Option Established × SettledDrops) := do
    if let some S := written f then
      if (hasRegions && !hasSpec) && !canReturnFn && !wantsFresh then
        pure (some { summary := S, result := .top, visits := 0 }, ([], []))
      else if S.normal == some keepAll || hasRegions then do
        let (got, drops) ← establish (some { name := f.name, summary := S })
        return (got.map fun got => { got with summary := S }, drops)
      else do
        let (got, drops) ← if (fr.mentions i).contains f.name then inferRecursive (some S) else establish none
        match got with
        | some got =>
          if tighterWithin got.summary S then return (some got, drops)
          else if !canReturnFn && !wantsFresh && !got.freshRegion && !got.freshObj && !got.preservesPublic then return (some { summary := S, result := .top, visits := 0 }, ([], []))
          else
            let (gotS, dropsS) ← establish (some { name := f.name, summary := S })
            return (gotS.map fun g => { g with summary := S }, dropsS)
        | none =>
          if !canReturnFn && !wantsFresh then return (some { summary := S, result := .top, visits := 0 }, ([], []))
          else
            let (gotS, dropsS) ← establish (some { name := f.name, summary := S })
            return (gotS.map fun g => { g with summary := S }, dropsS)
    else if (fr.mentions i).contains f.name then inferRecursive none
    else establish none
  let (r, drops) ← infer
  return (r.map fun got =>
    let R := if force.contains "results" then keepAll else got.result
    let R := if (resultWithFootprint fr.d.types f.ret R).isOk then R else .top
    { name := f.name, summary := got.summary, resultFootprint := R, returnAlias := got.returnAlias,
      fresh := got.fresh, freshRegion := got.freshRegion, freshObj := got.freshObj,
      preservesPublic := got.preservesPublic },
    drops)

/-- Postorder over a finite graph with at most `size` vertices and
`size²` edges. A completed dependency terminates that path. -/
def postorder (size : Nat) (edges : Nat → List Nat) (roots : List Nat)
    (completed : Nat → Bool := fun _ => false) : List Nat := Id.run do
  let mut order := []
  let mut seen : Std.HashSet Nat := {}
  let mut stack := roots.map (·, false)
  for _ in [:roots.length + size * (size + 1) + 1] do
    match stack with
    | [] => break
    | (i, true) :: rest => stack := rest; order := i :: order
    | (i, false) :: rest =>
      if seen.contains i || completed i then stack := rest
      else
        seen := seen.insert i
        stack := ((edges i).map (·, false)) ++ (i, true) :: rest
  return order.reverse

/-- The functions a wanted unit reaches, callees first. -/
def calleesFirst (fr : Front) (wanted : List Nat) : List Nat :=
  postorder fr.edgeTable.size fr.edges wanted.reverse

/-- **A mutually recursive group's proposals by the pass**: solves all eligible
members of a multi-function group simultaneously by bounded fixed-point
iteration over `ClassSummary`. Unwritten members start at both exits keeping
everything (`keepAll`, `onThrow := true`), written members stay fixed at their
written summary, and any member whose own pass returns nothing drops to `top`
so its peers can still settle. Each round plans the group once (`planOf`) and
widens every member's assumption by `ClassSummary.choice` until every member's
established summary is within its assumption (`ClassSummary.within`). -/
@[nospecialize] def proposeGroup {σ : Type} (fr : Front) (controls : List String) (force : List String) (prior : List StandIn)
    (found : List StandIn) (planOf : List StandIn → String → StateM σ (Except String FilePlans))
    (grp : List Nat) (members : List (Nat × Fragment.Fn)) :
    StateM (RoundState σ) (List (String × Option StandIn × SettledDrops)) := do
  let groupNames : List String := grp.filterMap fun j => match fr.units[j]? with
    | some (g, _, none) => some g.name
    | _ => none
  let declared : List (String × Option SourceElaboration.ClassSummary) := fr.units.filterMap fun (g, _, c) =>
    if c.isNone && !controls.contains g.name then some (g.name, written g) else none
  let reads := fun (own : List (String × StandIn)) => (found.filter (!groupNames.contains ·.name)) ++ declared.filterMap fun (nm, w) =>
    if groupNames.contains nm then
      match own.lookup nm, w with
      | some s, _ => some s
      | none, some S => some { name := nm, summary := S }
      | none, none => some { name := nm }
    else if found.any (·.name == nm) then none
    else match prior.find? (·.name == nm), w with
      | some p, _ => some p
      | none, some S => some { name := nm, summary := S }
      | none, none => some { name := nm }
  let establishAll (own : List (String × StandIn)) (targets : List (Nat × Fragment.Fn)) :
      StateM (RoundState σ) (List (Nat × Fragment.Fn × Option Established × SettledDrops)) := do
    let inputs := reads own
    let mut state ← get
    let mut cached : List (Nat × Option Established × SettledDrops) := []
    let mut missing : List (Nat × Fragment.Fn) := []
    for (j, g) in targets do
      let previous := state.answers.getD j []
      match previous.find? (·.1 == inputs) with
      | some (_, ans, drops) => cached := cached ++ [(j, ans, drops)]
      | none => missing := missing ++ [(j, g)]
    if let some (_, lead) := missing.head? then
      let (planned, planning) := (planOf inputs lead.name).run state.planning
      state := { state with planning }
      for (j, g) in missing do
        let (answer, drops) : Option Established × SettledDrops := SinglePass.work "propose: establish" (fr.nameItem g.name) fun _ =>
          match planned.toOption with
          | none => (none, ([], []))
          | some fp =>
            match (List.range fp.fr.units.length).find? fun u => match fp.fr.units[u]? with
              | some (h, _, none) => h.name == g.name && h.namePos == g.namePos
              | _ => false with
            | none => (none, ([], []))
            | some u => settledInterface fp proposalDepth u
        let previous := state.answers.getD j []
        state := { state with answers := state.answers.insert j ((inputs, answer, drops) :: previous) }
        cached := cached ++ [(j, answer, drops)]
      set (σ := RoundState σ) state
    return targets.map fun (j, g) =>
      match cached.find? (·.1 == j) with
      | some (_, ans, drops) => (j, g, ans, drops)
      | none => (j, g, none, ([], []))
  let toStandIn (g : Fragment.Fn) (summary : SourceElaboration.ClassSummary) (got : Established) : StandIn :=
    let R := if force.contains "results" then keepAll else got.result
    let R := if (resultWithFootprint fr.d.types g.ret R).isOk then R else .top
    { name := g.name, summary, resultFootprint := R, returnAlias := got.returnAlias,
      fresh := got.fresh, freshRegion := got.freshRegion, freshObj := got.freshObj,
      preservesPublic := got.preservesPublic }
  let fixed : List (Nat × Fragment.Fn × SourceElaboration.ClassSummary) := members.filterMap fun (j, g) =>
    (written g).map (j, g, ·)
  let unwritten : List (Nat × Fragment.Fn) := members.filter fun (_, g) => (written g).isNone
  let mut active : List (Nat × Fragment.Fn × SourceElaboration.ClassSummary) :=
    unwritten.map fun (j, g) => (j, g, .ofFormat keepAll true)
  let mut failed : List (Nat × Fragment.Fn) := []
  let mut lastDrops : Std.HashMap String SettledDrops := {}
  let mut settled : List (String × Option StandIn × SettledDrops) := []
  let mut converged := active.isEmpty
  let maxRounds := min (24 * unwritten.length + 1) 60
  for _ in List.range maxRounds do
    if converged || active.isEmpty then break
    let own := (fixed ++ active).map fun (_, g, s) => (g.name, { name := g.name, summary := s })
    let results ← establishAll own (active.map fun (j, g, _) => (j, g))
    for (_, g, _, drops) in results do
      lastDrops := lastDrops.insert g.name drops
    let mut droppedAny := false
    let mut nextActive : List (Nat × Fragment.Fn × SourceElaboration.ClassSummary) := []
    let mut allWithin := true
    for ((j, g, assumed), (_, _, got, _)) in active.zip results do
      match got with
      | none =>
        failed := failed ++ [(j, g)]
        droppedAny := true
      | some est =>
        if !est.summary.within assumed then allWithin := false
        nextActive := nextActive ++ [(j, g, assumed.choice est.summary)]
    if droppedAny then
      active := active.filter fun (j, _, _) => !failed.any (·.1 == j)
    else if allWithin then
      settled := (active.zip results).map fun ((_, g, assumed), (_, _, got, drops)) =>
        match got with
        | some est => (g.name, some (toStandIn g assumed est), drops)
        | none => (g.name, none, drops)
      converged := true
    else
      active := nextActive
  if !converged then
    for (_, g, _) in active do
      settled := settled ++ [(g.name, none, lastDrops.getD g.name ([], []))]
  for (_, g) in failed do
    settled := settled ++ [(g.name, none, lastDrops.getD g.name ([], []))]
  -- Written members keep their written summary; establish returned-function
  -- footprints where their return type admits one.
  let finalOwn : List (String × StandIn) :=
    (fixed.map fun (_, g, s) => (g.name, { name := g.name, summary := s })) ++
    settled.filterMap fun (nm, opt, _) => opt.map (nm, ·)
  let fixedNeedFn := fixed.filter fun (_, g, _) => (resultWithFootprint fr.d.types g.ret keepAll).isOk
  let fixedGot ← if fixedNeedFn.isEmpty then pure []
    else establishAll finalOwn (fixedNeedFn.map fun (j, g, _) => (j, g))
  let mut fixedOut : List (String × Option StandIn × SettledDrops) := []
  for (j, g, s) in fixed do
    match fixedGot.find? (·.1 == j) with
    | some (_, _, some est, drops) => fixedOut := fixedOut ++ [(g.name, some (toStandIn g s est), drops)]
    | some (_, _, none, drops) => fixedOut := fixedOut ++ [(g.name, some { name := g.name, summary := s }, drops)]
    | none => fixedOut := fixedOut ++ [(g.name, some { name := g.name, summary := s }, ([], []))]
  let allOut := fixedOut ++ settled
  return members.map fun (_, g) =>
    match allOut.find? (·.1 == g.name) with
    | some entry => entry
    | none => (g.name, none, ([], []))

/-- **The declarations' proposals by the pass**: each function a wanted
unit reaches, callees first (`calleesFirst`; async functions `top` by the
language, stand-ins at their controls' footprints), proposed by
`proposeOne` (or `proposeGroup` for a mutually recursive group, solved
together once every external callee in `order` has been proposed); a function
`known` names taken as known (`none`: nothing proposed, read at its written
effect or `top`). Every function proposed and known, with its proposal and
the settled drops recorded during proposal. -/
@[nospecialize] def proposals {σ : Type} (fr : Front) (order : List Nat) (standIns : StandIns) (force : List String) (prior : List StandIn)
    (planOf : List StandIn → String → StateM σ (Except String FilePlans)) (known : List (String × Option StandIn) := []) :
    StateM (RoundState σ) (List (String × Option StandIn) × Std.HashMap String SettledDrops) := do
  let controls := standIns.functions.map (·.name)
  let mut out : List (String × Option StandIn) := []
  let mut dropped : Std.HashMap String SettledDrops := {}
  let eligible (idx : Nat) : Option (Nat × Fragment.Fn) :=
    match fr.units[idx]? with
    | some (g, _, none) =>
      if g.async || controls.contains g.name || known.any (·.1 == g.name) then none else some (idx, g)
    | _ => none
  for (i, pos) in order.zipIdx do
    let some (f, _, none) := fr.units[i]? | continue
    if f.async || controls.contains f.name || out.any (·.1 == f.name) then continue
    if let some (_, k) := known.find? (·.1 == f.name) then
      out := out ++ [(f.name, k)]
      continue
    let grp := fr.group i
    if grp.length > 1 then
      -- Defer a mutually recursive group until its last eligible member in
      -- `order`, so every external callee of every member is in `found`.
      let later := order.drop (pos + 1)
      if later.any fun j => grp.contains j && (eligible j).isSome then continue
      let mut members : List (Nat × Fragment.Fn) := []
      for j in grp do
        if let some (j, g) := eligible j then
          if !out.any (·.1 == g.name) && !members.any (·.2.name == g.name) then
            members := members ++ [(j, g)]
      let found := out.filterMap (·.2)
      let results ← proposeGroup fr controls force prior found planOf grp members
      for (nm, got, drops) in results do
        if !drops.1.isEmpty || !drops.2.isEmpty then
          dropped := dropped.insert nm drops
        out := out ++ [(nm, got)]
    else
      let found := out.filterMap (·.2)
      let (got, drops) ← proposeOne fr controls force prior found planOf i f
      if !drops.1.isEmpty || !drops.2.isEmpty then
        dropped := dropped.insert f.name drops
      out := out ++ [(f.name, got)]
  return (out, dropped)

end PassProposals

end Verification.SourceClaimJson
