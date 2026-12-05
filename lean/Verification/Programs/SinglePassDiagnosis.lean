module

public import Verification.Programs.SinglePass

@[expose] public section

/-! # The walk that names every lacking loop-head fact

The single pass stops at the first edge into a loop head that lacks one of
the head's given facts (`headExit`). Where those facts are proposals, each
lacking one costs a whole walk to find. The diagnosing walk is the same
walk (`visitEntry`, `visitStep`, `exitStep`) with one difference: an edge
into a head refused for lacking facts that `droppable` admits leaves them
out of the head's given state (`WalkEnv.given`), one refused for an
implication the head states leaves the head's implications out (with
`implied`), and the exit is taken again over the weaker state; the walk
goes on from there. Its result is what was left out, by head: facts, or
(`none`) the head's implications. The walk decides nothing: its verdict is
read by no check, and a member's verdict stays the pass's (`run`) at the
candidates the facts left out give. -/
namespace Verification.SinglePass
open ProgramTyping ControlFlow CertificateProducer PositiveCertificates PositiveGraphs ProgramCertificates
open HeapKnowledge (Knowledge IndexAtom)

section
variable {ι : Type} [DecidableEq ι] [Hashable ι] [Instantiates ι]

/-- The head of a refusal of an edge into a statement entry for an
implication it states, and the implication's tested and narrowed slots
where the refusal names them (`headExit`'s wording). -/
def implicationIn (why : String) : Option (Nat × Option (Nat × Nat)) :=
  match why.splitOn "into statement entry " with
  | _ :: rest :: _ => match rest.splitOn ": an implication" with
    | t :: after :: _ => t.toNat?.map fun t => (t, match (after.splitOn " ").filter (!·.isEmpty) with
      | [a, b] => match a.toNat?, b.toNat? with
        | some a, some b => some (a, b)
        | _, _ => none
      | _ => none)
    | _ => none
  | _ => none

/-- What the diagnosing walk leaves out of a head: given facts, or one of
its implications by its tested and narrowed slots (all of them where the
refusal names none). -/
inductive LeftOut where
  | facts (fs : List HeapKnowledge.Candidate)
  | implication (which : Option (Nat × Nat))

/-- The head's given state without the facts `drop`. -/
def weakenedAt {G : NormalGraph ι} {images : InstanceImageCheck G} (env : WalkEnv ι G images) (l : Nat)
    (drop : List HeapKnowledge.Candidate) : WalkEnv ι G images :=
  match env.given[l]? with
  | some (some req) =>
    let dropIdx := HeapKnowledge.Candidate.indices drop
    let dropLinks := HeapKnowledge.Candidate.links drop
    { env with given := env.given.set! l (some { req with
        indices := req.indices.filter (!dropIdx.contains ·)
        links := req.links.filter (!dropLinks.contains ·) }) }
  | _ => env

/-- One exit (`exitStep`), an edge into a head lacking facts `droppable`
admits taken again with them left out of the head's state, or refused for
an implication the head states taken again without the head's
implications (with `implied`), at most `k` times: the walk's environment, the facts left out by head, and the exits'
record; or where it stopped. -/
def exitDiagnosed (G : NormalGraph ι) (images : InstanceImageCheck G) (droppable : Nat → List HeapKnowledge.Candidate) (implied : Bool) (l : Nat)
    (en : Entered ι) (sd : StepDone ι G) (ysAll : List (PromiseCalls.Yield ι)) (outAll : Thunk Knowledge)
    (exi : Exit × Nat) :
    Nat → WalkEnv ι G images × List (Nat × LeftOut) × ExitsDone ι G →
      Except (WalkStop ι G) (WalkEnv ι G images × List (Nat × LeftOut) × ExitsDone ι G)
  | k, (env, dropped, acc) =>
    match exitStep G images env l en sd ysAll outAll acc exi with
    | .ok acc' => .ok (env, dropped, acc')
    | .error stop => match k, stop.outcome with
      | k + 1, .refused why lacks _ => match lacks with
        | some (t, missing) =>
          let left := (dropped.filter (·.1 == t)).flatMap fun x => match x.2 with
            | .facts fs => fs
            | .implication _ => []
          let open_ := (droppable t).filter (!left.contains ·)
          match open_.filter missing.contains with
          | [] => .error stop
          | named => exitDiagnosed G images droppable implied l en sd ysAll outAll exi k
              (weakenedAt env t named, dropped ++ [(t, .facts named)], acc)
        | none => match implicationIn why with
          | some (t, which) =>
            let held := (env.givenImplies[t]?).getD []
            if !implied || held.isEmpty then .error stop else
            -- (the implication the refusal names left out, all where it names none)
            let kept := match which with
              | some (a, b) => held.filter fun x => !(x.test == a && x.target == b)
              | none => []
            exitDiagnosed G images droppable implied l en sd ysAll outAll exi k
              ({ env with givenImplies := env.givenImplies.set! t kept }, dropped ++ [(t, .implication which)], acc)
          | none => .error stop
      | _, _ => .error stop

/-- A node's exits (`visitExits`), each diagnosed (`exitDiagnosed`). -/
def exitsDiagnosed (G : NormalGraph ι) (images : InstanceImageCheck G) (droppable : Nat → List HeapKnowledge.Candidate) (implied : Bool)
    (env : WalkEnv ι G images) (dropped : List (Nat × LeftOut)) (σ : WalkState ι G)
    (l : Nat) (en : Entered ι) (sd : StepDone ι G) :
    Except (WalkStop ι G) (WalkEnv ι G images × List (Nat × LeftOut) × ExitsDone ι G) :=
  let node := env.nodes[l]!
  let c := env.claimed[l]!
  let (yields, answers) := exitsYields G images env l en sd
  let ysAll := yieldsAtSlots en.entry.names (yields.getD [])
  let outAll : Thunk Knowledge := Thunk.mk fun _ => outAllOf G c sd.st.stepOut
  let regional : Except String (Option (RegionalDone ι)) := match env.regional with
    | none => .ok none
    | some rg => (regionalAt G images env l en sd rg answers σ.regionIn).map some
  match regional with
  | .error why => .error (WalkStop.mk (.refused why) sd.counts answers sd.trace)
  | .ok regional =>
    let regionIn := match regional with
      | some r => r.regionIn
      | none => σ.regionIn
    let acc0 : ExitsDone ι G :=
      { incoming := σ.walk.incoming, incomingImpl := σ.walk.incomingImpl, incomingEdges := σ.walk.incomingEdges,
        edges := σ.walk.edges, answers, counts := sd.counts, trace := sd.trace, indeg := σ.indeg, regionIn,
        incomingFrom := σ.incomingFrom, queue := σ.queue, unsat := σ.unsat, yields, regional }
    (Exit.ofNode node).zipIdx.foldlM (fun s exi =>
      exitDiagnosed G images droppable implied l en sd ysAll outAll exi (((droppable exi.1.target.label).length) + 2) s)
      (env, dropped, acc0)

/-- Backward CFG reachability: `canReach[v] = true` iff node `v` has a nonempty
path (`≥ 1` step) to some head `h` with `targets[h] = true`. A node that cannot
reach any target head has no edge leading into any target head, so skipping it
during the diagnosing walk leaves every state and check at every target head
unchanged. -/
def nodesReachingTargets (nodes : Array Node) (targets : Array Bool) : Array Bool := Id.run do
  let n := nodes.size
  let mut preds : Array (List Nat) := Array.replicate n []
  for u in [0:n] do
    for ex in Exit.ofNode nodes[u]! do
      let v := ex.target.label
      if v < n then
        preds := preds.modify v (u :: ·)
  let mut reach : Array Bool := Array.replicate n false
  let mut work : List Nat := []
  for h in [0:n] do
    if targets.getD h false then
      for p in preds.getD h [] do
        if !reach.getD p false then
          reach := reach.set! p true
          work := p :: work
  for _ in [0:n + 1] do
    match work with
    | [] => break
    | u :: rest =>
      work := rest
      for p in preds.getD u [] do
        if !reach.getD p false then
          reach := reach.set! p true
          work := p :: work
  return reach

/-- One node's visit (`visitBody`, `visit`), its exits diagnosed. Skips
maintaining `walk.labels` / `walk.visits` since `driveDiagnosed` only returns
the dropped head proposals. -/
def visitDiagnosed (G : NormalGraph ι) (images : InstanceImageCheck G) (droppable : Nat → List HeapKnowledge.Candidate) (implied : Bool)
    (env : WalkEnv ι G images) (dropped : List (Nat × LeftOut)) (σ : WalkState ι G) (l : Nat) :
    Except (WalkStop ι G) (WalkEnv ι G images × List (Nat × LeftOut) × WalkState ι G) :=
  match visitEntry G images env σ l with
  | .error stop => .error stop
  | .ok en => match visitStep G images env σ l en with
    | .error stop => .error stop
    | .ok sd =>
      let σx := { σ with walk := { σ.walk with labels := #[], visits := #[] } }
      let sdx := sd.light
      match exitsDiagnosed G images droppable implied env dropped σx l en (keptDone env l en sdx) with
      | .error stop => .error stop
      | .ok (env, dropped, ex) =>
        .ok (env, dropped,
          { walk := { labels := #[],
                      incoming := ex.incoming, incomingImpl := ex.incomingImpl, incomingEdges := ex.incomingEdges,
                      edges := ex.edges, visited := σ.walk.visited + 1 },
            answers := keepSummaries σ.answers ex.answers, counts := ex.counts, trace := ex.trace, indeg := ex.indeg,
            fresh := sdx.fresh, regionIn := ex.regionIn, incomingFrom := ex.incomingFrom, queue := ex.queue,
            unsat := ex.unsat, lastStamp := en.lastStamp, lastKind := sdx.lastKind })

/-- The walk on fuel (`drive`), each visit diagnosed: the facts left out by
head, up to where it ends or stops. Nodes that cannot reach any head holding
droppable proposals (`canReach`) are skipped. -/
def driveDiagnosed (G : NormalGraph ι) (images : InstanceImageCheck G) (droppable : Nat → List HeapKnowledge.Candidate) (implied : Bool)
    (canReach : Array Bool) :
    Nat → WalkEnv ι G images → List (Nat × LeftOut) → WalkState ι G → List (Nat × LeftOut)
  | 0, _, dropped, _ => dropped
  | fuel + 1, env, dropped, σ => match σ.queue with
    | [] => dropped
    | l :: rest =>
      if !canReach.getD l false then
        driveDiagnosed G images droppable implied canReach fuel env dropped { σ with queue := rest }
      else
        match visitDiagnosed G images droppable implied env dropped { σ with queue := rest } l with
        | .ok (env, dropped, σ') => driveDiagnosed G images droppable implied canReach fuel env dropped σ'
        | .error _ => dropped

/-- **The diagnosing walk over one graph** (`runWalk`'s arguments): the
setup, then the visits each diagnosed (`driveDiagnosed`); the given facts
`droppable` admits that some edge into their head lacks, by head, each left
out where found. -/
def lackingFacts (G : NormalGraph ι) (images : InstanceImageCheck G) (droppable : Nat → List HeapKnowledge.Candidate) (implied : Bool)
    (pool : List (Ty ι)) (fuel : Nat)
    (P : Program) (claims : List (PointClaim ι)) (start : Nat) (inputs : List (Ty ι)) (goal : Goal ι)
    (assertions : List (Nat × Knowledge)) (cuts : List Nat)
    (candidates : List (Nat × List HeapKnowledge.Candidate)) (entryIndices : List IndexAtom)
    (suggestions : List (Sequent ι)) (known : List (ProgramCertificates.Evidence ι)) (codes : CodeEntry ι → Bool)
    (aliases : List (ι × ι)) (passChecker : PassChecker G images)
    (answers : Answered G) (bound : Option RunBound)
    (givenImplies : Array (List (PromiseCalls.Implication ι))) (givenArgs : Array (List Nat))
    («ensures» : List HeapKnowledge.IndexFact) (givenInputs : Array (List (Nat × Nat)))
    (entrySeparation : HeapSeparation.Separation) (regional : Option Regional)
    (framed : List (Nat × List Confinement.FrameSpec) := [])
    (givenFresh : Array (List Nat) := #[]) (allowPoly : Bool := false) : List (Nat × LeftOut) :=
  match setup G images pool fuel P claims start inputs goal assertions cuts candidates entryIndices
      suggestions known codes aliases passChecker answers #[] 1000000000 bound givenImplies givenArgs ensures
      givenInputs entrySeparation none false false regional false framed givenFresh allowPoly with
  | .error _ => []
  | .ok (env, σ0) =>
    let targets : Array Bool := Array.ofFn fun (h : Fin env.n) =>
      !(droppable h.1).isEmpty || (implied && !(env.givenImplies.getD h.1 []).isEmpty)
    if !targets.any id then [] else
    let canReach := nodesReachingTargets env.nodes targets
    driveDiagnosed G images droppable implied canReach (env.n + 1) env [] σ0

end
end Verification.SinglePass
