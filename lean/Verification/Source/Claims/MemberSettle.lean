module

public import Verification.Source.Claims.Json
import all Verification.Source.Claims.Json
public import Verification.Source.Claims.TypeComparison
public import Verification.Source.Claims.HeadInference
public import Verification.Source.Claims.RegionInference
public import Verification.Source.Claims.InterfaceRows
public import Verification.Source.Claims.HeadDiagnosis

public section

/-! A member's runs until accepted or its refusal stands: the loop heads'
given facts and the computed given lines (`withHeadFacts`,
`computedGiven`), a refusal's next state (`inferredNext`), the settle loop
(`inferredSettle`), and mode 8's check of a group (`passGroupMode8`). -/
namespace Verification.SourceClaimJson
open Lean ProgramTyping SourceElaboration
open EquationGraphs (Tree)

/-- The plans with each unit's loop-head facts the given file states
(`headFacts`, `headFactsOfCodes`) as its statement entries' candidates, its
own graph's and each code request's: the search's and the single pass's
given invariants, in place of the claims'. With `entries` (the referee,
mode 9), the other statement entries' facts too (`entryFacts`): the search
holds at each statement entry only what its candidates there give. -/
def FilePlans.withHeadFacts (f : FilePlans) («given» : Std.HashMap String Json) (entries : Bool := false)
    (inferred : Bool := false) : FilePlans :=
  { f with plans := f.plans.zipIdx.map fun (p, i) => p.map (FunctionPlan.mapRequest fun r =>
      let line := given.get? (f.fr.unitId i)
      let field := fun (k : String) => (line.bind fun l => (l.getObjVal? k).toOption)
      let facts := fun (k : String) (sm : RequestJson.SourceMap) (cuts : List Nat) =>
        headFactsFromJson sm cuts ((field k).getD (Json.arr #[]))
      let ofCodes := fun (k : String) (ci : Nat) =>
        (((field k).bind fun cs => (cs.getArr?).toOption).bind (·[ci]?)).getD (Json.arr #[])
      { r with
        -- With `inferred`, the loop heads' proposals the lowering recorded
        -- (`HeadInference`) kept beside the given file's.
        candidates := (if inferred then r.candidates else []) ++ facts "headFacts" r.sourceMap (r.start :: r.cuts) ++
          (if entries then facts "entryFacts" r.sourceMap (r.start :: r.cuts) else [])
        codeSources := r.codeSources.zipIdx.map fun (c, ci) =>
          let start := ((r.codes[ci]?).map fun q => (q.asRequest r.toRequest).start).getD 0
          { c with candidates := headFactsFromJson c.sourceMap (start :: c.cuts) (ofCodes "headFactsOfCodes" ci) ++
            (if entries then headFactsFromJson c.sourceMap (start :: c.cuts) (ofCodes "entryFactsOfCodes" ci) else []) } }) }

/-- **The slots holding an input's entry value** at each node: the pairs
`(slot, input)` the seed states at the entry, carried along every edge to
each slot whose mapping reads a slot holding the input, those every
predecessor carries (`GraphCode.trackTable`'s propagation, each node's width
its claimed context's). Untrusted: the pass checks every edge into a head
against the pairs there. -/
def inputsTable (P : ControlFlow.Program) (widths : Array Nat) (start : Nat) (seed : GraphCode.Tracked) :
    List (Option GraphCode.Tracked) :=
  GraphCode.trackTableWithWidths P widths start seed

/-- **The implications a statement entry is proposed to hold**
(`PromiseCalls.Implication`, the given lines' `implies`): of each
`branchBind` whose `true` edge's target claims a slot at a type other than
the one the edge's source context holds there (a binding the test narrows
through a constant holding its value: `const p = x === 'a'; … if (p)`
claims `x : 'a'` on the `true` arm), `p = true ⟹ x : T`, `T` the target's
claim, at each statement entry from which the test is reached (whose source
span holds the test's, ends before it, or lies in the span of one that holds
it: a loop around the test reaches it again from after it) and whose
context describes both bindings, by descriptor. The search guesses at a
loop's head, in its first waiting round, the implications its entry edge
establishes (`CertificateProducer`'s `meetImplications` over the stating
edges); these are the ones a branch inside the loop reads. Untrusted: the
pass checks each on every edge into the entry (`SinglePass.run`, "an
implication"), and the front drops those an edge refuses
(`passGroupInferred`). -/
def branchImplications {σ ι : Type} [LabelStore.Labels ι] [LabelStore.StoreView σ ι] (r : SourceRequest σ ι) :
    List (Nat × List (PromiseCalls.Implication ι)) :=
  let entryAt := fun (l : Nat) => ((r.sourceMap[l]?).bind id : Option RequestJson.SourceMapEntry)
  let narrowed := r.program.zipIdx.flatMap fun (node, l) => match node.continuation with
    | .branchBind y _ => match r.claims[l]?, r.claims[y.label]?, entryAt l, entryAt y.label with
      | some c, some cy, some e, some ey =>
        let Γ := c.type :: c.context
        let width := cy.context.length
        match (List.range width).find? (PointClaims.slot y.mapping · == 0) with
        | none => []
        | some tested => match ey.context[tested]? with
          | some dt => if !dt.describes then [] else
            (List.range width).filterMap fun a => do
              guard (a != tested)
              let B ← cy.context[a]?
              let da ← ey.context[a]?
              guard da.describes
              guard (Γ[PointClaims.slot y.mapping a]? != some B)
              pure (e.pos, dt, da, B)
          | none => []
      | _, _, _, _ => []
    | _ => []
  let within := fun (a b : Span) => b.1 ≤ a.1 && a.2 ≤ b.2
  if narrowed.isEmpty then [] else
  let spans := r.cuts.filterMap fun h => (entryAt h).map (·.pos)
  r.cuts.filterMap fun h => do
    let eh ← entryAt h
    let xs := narrowed.filterMap fun (p, dt, da, B) => do
      -- (a head holding the branch, one before it, or one inside an entry
      -- holding it, whose context holds both bindings: a cut the
      -- implication crosses to reach the branch)
      guard (within p eh.pos || eh.pos.2 ≤ p.1 || spans.any fun q => within p q && within eh.pos q)
      let t ← eh.context.findIdx? (· == dt)
      let a ← eh.context.findIdx? (· == da)
      pure (⟨t, a, B⟩ : PromiseCalls.Implication ι)
    -- (one per tested and narrowed slot: the first branch's)
    let xs := xs.foldl (fun (acc : List (PromiseCalls.Implication ι)) x =>
      if acc.any fun y => y.test == x.test && y.target == x.target then acc else acc ++ [x]) []
    if xs.isEmpty then none else some (h, xs)

/-- Each unit of `group`'s given line computed from its plan where `given` has none: for
a unit whose postcondition names inputs (`@ensures`), the slots holding each
input's entry value at its statement entries (`inputsTable` from
`GraphCode.namedInputs`), the `graph` rows' `inputs` the pass reads; at its
statement entries, the implications its branches read
(`branchImplications`), the rows' `implies`; with `falseImplications`
(`--force-proposals head-implications`), each also stated at `undefined`
(`p = true ⟹ x : undefined`), the adversarial implication the pass's edge
check refuses. With
`falseInputs` (`--force-proposals head-inputs`), each pair also restated at the
next slot (`(s + 1, q)` beside `(s, q)`), the adversarial pair the pass's
edge check refuses, in place of a given line's. The regional checks'
tables at its statement entries (`regionalLines`), its `regional` and
`footprintRegional`; with `falseRegional` (`--force-proposals head-region-…`),
an entry of that kind no edge establishes added at each. -/
def FilePlans.computedGiven (f : FilePlans) («given» : Std.HashMap String Json) (falseInputs : Bool := false)
    (falseImplications : Bool := false) (falseRegional : Option String := none) (group : List Nat) :
    Std.HashMap String Json :=
  f.plans.zipIdx.foldl (init := given) fun m (p, i) =>
    let u := f.fr.unitId i
    -- (only the group's members: a member's run reads its own line alone,
    -- `passMember`)
    if !group.contains i then m else
    -- (forced, the given file's line replaced: the control holds beside it too)
    if m.contains u && !falseInputs && !falseImplications && falseRegional.isNone then m else match p with
    | .ok (.graph _ _ r) =>
      let implied := (branchImplications r).map fun (l, xs) =>
        (l, if falseImplications then xs ++ xs.map fun (x : PromiseCalls.Implication _) =>
          ({ x with type := [LabelStore.Labels.undef] } : PromiseCalls.Implication _) else xs)
      -- The regional checks' tables at the statement entries
      -- (`regionalLines`).
      let regional := regionalLines r falseRegional
      if r.ensures.isEmpty && implied.isEmpty && regional.isEmpty then m else
      let widths := (r.claims.map (·.context.length)).toArray
      let loopHeads := (SinglePass.loopHeadsRun r.program.toArray r.start).2.1
      let table := if r.ensures.isEmpty then [] else inputsTable r.program widths r.start (GraphCode.namedInputs r.ensures)
      let inputs := table.zipIdx.filterMap fun (t, l) => match t with
        | some ps@(_ :: _) => if l == r.start || r.cuts.contains l || loopHeads.getD l false then
            let ps := if falseInputs && l != r.start then
              ps ++ ps.filterMap fun (s, q) => if s + 1 < widths.getD l 0 && !ps.contains (s + 1, q) then some (s + 1, q) else none
              else ps
            some (l, ps) else none
        | _ => none
      let rows := ((inputs.map (·.1)) ++ implied.map (·.1)).eraseDups.map fun l =>
        let ps := ((inputs.find? (·.1 == l)).map (·.2)).getD []
        let xs := ((implied.find? (·.1 == l)).map (·.2)).getD []
        Json.mkObj [("label", toJson l), ("implies", Json.arr (xs.map fun x => Json.mkObj [("test", toJson x.test),
            ("target", toJson x.target), ("type", toJson x.type)]).toArray), ("arguments", Json.arr #[]),
          ("inputs", toJson (ps.map fun (a, b) => [a, b]))]
      m.insert u (Json.mkObj ([("unit", toJson u), ("graph", Json.arr rows.toArray), ("codes", Json.arr #[])] ++ regional))
    | .error _ => m

/-- The given file's loop-head facts of plan `i` (`headFacts`), by label:
the candidates no rerun drops. -/
def FilePlans.givenAt (f : FilePlans) («given» : Std.HashMap String Json) (i : Nat) :
    List (Nat × List HeapKnowledge.Candidate) :=
  match f.plans[i]?, given.get? (f.fr.unitId i) with
  | some (.ok (.graph _ _ r)), some line =>
    headFactsFromJson r.sourceMap (r.start :: r.cuts) ((line.getObjVal? "headFacts").toOption.getD (Json.arr #[]))
  | _, _ => []

/-- The candidates of plan `i` at the heads that read the facts of the head
at label `l` (each a label whose source span lies inside `l`'s, or after it
inside the loop holding `l`'s, the walk carrying a head's facts past its
loop) that state a fact of `drop` over the same bindings: each atom's slots
carried by their descriptors from `l`'s context to the other head's, by
label. -/
def FilePlans.laterDrops (f : FilePlans) (i l : Nat) (drop : List HeapKnowledge.Candidate) :
    List (Nat × List HeapKnowledge.Candidate) :=
  match f.plans[i]? with
  | some (.ok (.graph _ _ r)) =>
    let entryAt := fun (l : Nat) => ((r.sourceMap[l]?).bind id : Option RequestJson.SourceMapEntry)
    match entryAt l with
    | none => []
    | some e =>
      let within := fun (a b : Span) => b.1 ≤ a.1 && a.2 ≤ b.2 && a != b
      -- (the innermost head's span holding `l`'s)
      let outer := (r.candidates.filterMap fun (l', _) => (entryAt l').bind fun e' =>
        if within e.pos e'.pos then some e'.pos else none).foldl (fun (acc : Option Span) p =>
          match acc with
          | some q => if within p q then some p else some q
          | none => some p) none
      r.candidates.filterMap fun (l', as) =>
        if l' == l || as.isEmpty then none else match entryAt l' with
        | none => none
        | some e' =>
          let after := e.pos.2 ≤ e'.pos.1 && (outer.map fun q => within e'.pos q).getD true
          if !(within e'.pos e.pos || after) then none else
          let σ := fun (s : Nat) => do
            let d ← e.context[s]?
            if !d.describes then none else e'.context.findIdx? (· == d)
          let moved := drop.filterMap (HeapKnowledge.Candidate.mapM σ)
          match moved.filter as.contains with
          | [] => none
          | ds => some (l', ds)
  | _ => []

/-- An edge's refusal into a statement entry for an implication it does not
establish (`SinglePass.run`): the entry's label, and the implication's
tested and narrowed slots where the refusal names them
(`SinglePass.implicationIn`). -/
def implicationAt (why : String) : Option (Nat × Option (Nat × Nat)) := SinglePass.implicationIn why

/-- The given line of unit `u` with an implication at label `l` left out:
the one of tested and narrowed slots `which`, every one where `which` names
none. Each implication is a proposal of its own. -/
def withoutImplications («given» : Std.HashMap String Json) (u : String) (l : Nat) (which : Option (Nat × Nat) := none) :
    Option (Std.HashMap String Json) := do
  let line ← given.get? u
  let rows ← ((line.getObjVal? "graph").bind Json.getArr?).toOption
  let at_ := fun (row : Json) => (row.getObjValAs? Nat "label").toOption == some l
  let named := fun (x : Json) => match which with
    | some (a, b) => (x.getObjValAs? Nat "test").toOption == some a && (x.getObjValAs? Nat "target").toOption == some b
    | none => true
  let held := rows.any fun row => at_ row &&
    (((row.getObjVal? "implies").bind Json.getArr?).toOption.map (·.any named)).getD false
  guard held
  let rows := rows.map fun row => if !at_ row then row else
    let kept := (((row.getObjVal? "implies").bind Json.getArr?).toOption.getD #[]).filter (!named ·)
    row.setObjVal! "implies" (Json.arr kept)
  pure (given.insert u (line.setObjVal! "graph" (Json.arr rows)))

/-- The given line of unit `u` with its regional checks' tables
(`regional`, `footprintRegional`) left out, where it states any. -/
def withoutRegional («given» : Std.HashMap String Json) (u : String) : Option (Std.HashMap String Json) := do
  let line ← given.get? u
  let .obj kvs := line | none
  guard (kvs.contains "regional" || kvs.contains "footprintRegional")
  pure (given.insert u (.obj ((kvs.erase "regional").erase "footprintRegional")))

/-- The producer identifies an undischarged expression obligation by its
ordinal in the member's request on the diagnostic wire. -/
def expressionObligation? (reason : String) : Option (Nat × Bool) := do
  let [_, wire] := reason.splitOn "\nobligation-diagnostic: " | none
  let record ← (Json.parse wire).toOption
  let exhausted := (record.getObjValD "outcome").getObjValD "kind" == .str "exhausted"
  guard (record.getObjValD "kind" == .str (if exhausted then "direct-obligation" else "expression-claim"))
  let id ← (record.getObjValAs? String "id").toOption
  guard (id.startsWith "expression:")
  return (← (id.drop 11).toString.toNat?, exhausted)

/-- A member's run as the inferred route reads it (`passGroup`'s wording):
its line, its refusal where refused, and its failure, the refusal's text
located with `located` (`FilePlans.placeRefusal`), deferred: a settling
run's failure is read only where it is the member's last. -/
def FilePlans.inferredRun (g : FilePlans) (fuel : Nat) (compare : Bool) (debugNode repeats : Nat)
    (observe : Option String) (counting located : Bool) («given» : Option (Std.HashMap String Json)) (i : Nat)
    (layer : Option SinglePass.PassLayer := none) :
    String × Option (String × Option (Nat × List HeapKnowledge.Candidate)) × Option (Thunk PassDiagnostic) :=
  match g.passMember fuel i compare debugNode repeats given observe counting (layer := layer) with
  | .ok m =>
    -- (deferred: only the settled run's failure is reported, `inferredStep`)
    let failure : Option (Thunk PassDiagnostic) := match m.outcome with
      | .accepted => none
      | .refused w _ pre => some (Thunk.mk fun _ =>
        g.refusalData fuel located i w s!"single pass: {m.outcome} ({w.length})" pre)
      | .notHandled w => some (Thunk.pure (.text s!"single pass: {m.outcome} ({w.length})"))
      | o => some (Thunk.pure (.text s!"single pass: {o} ({(toString o).length})"))
    let why := match m.outcome with
      | .refused w lacks _ => some (w, lacks)
      | _ => none
    (s!"{m.name}: {m.outcome}; {m.line}", why, failure)
  | .error reason =>
    let rendered := g.beforePass i located reason
    let failure := Thunk.mk fun _ => match g.plans[i]?, g.fr.unitReferences[i]? with
      | some (.error _), some unit => PassDiagnostic.before unit rendered
      | some (.ok _), some unit =>
        match expressionObligation? reason with
        | some (index, exhausted) => .expression unit index exhausted rendered
        | none => .text rendered
      | _, _ => .text rendered
    (s!"refused before the pass: {rendered.take 200}", none, some failure)

/-- An implication left out, as a line names it. -/
def implicationShown : Option (Nat × Nat) → String
  | some (a, b) => s!"its implication from slot {a} to slot {b}"
  | none => "its implications"

/-- A candidate shown on a line. -/
def candidateShown : HeapKnowledge.Candidate → String
  | .index a => (reprStr a.fact).replace "\n" " " |>.replace "  " ""
  | .link g => (reprStr g).replace "\n" " " |>.replace "  " ""

/-- A regional check refused its own table without identifying a missing
edge fact. The deciding retry can discard that table directly. -/
private def regionalTableRefused (w : String × Option (Nat × List HeapKnowledge.Candidate)) : Bool :=
  w.2.isNone && ((w.1.dropPrefix "footprint by spine regions: ").toString.startsWith "spine regions")

/-- What a refusal `w` of member `i`'s run calls for (its text, and the entry
and lacking facts of a refusal of an edge into a statement entry, as data):
the plans and given lines of its next run, the lines saying what was left
out and how many facts, or none where the refusal stands. An implication an
edge refuses: the entry's proposed ones left out. A regional check refused
at the tables inferred for it (`regionalLines`), its own refusal stating no
lacking facts: the member without them, as with no given line. An edge into a statement
entry lacking facts, on any route (the regional fallback's included): the
candidates there among the lacking facts left out, the given file's
(`protect`) kept, and the same facts at the heads that read that head's
facts (`laterDrops`); a refusal lacking none of them stands. With `fixed` (an adversarial proposal forced)
the forced fact is never left out, nor an implication or a regional table. -/
def FilePlans.inferredNext (f : FilePlans) (fixed : Bool) (protect : List (Nat × List HeapKnowledge.Candidate))
    («given» : Option (Std.HashMap String Json)) (i : Nat) (w : String × Option (Nat × List HeapKnowledge.Candidate)) :
    Option (FilePlans × Option (Std.HashMap String Json) × List String × Nat) :=
  if let some (l, which) := implicationAt w.1 then
    if fixed then none else do
    let g ← given.bind (withoutImplications · (f.fr.unitId i) l which)
    pure (f, some g, [s!"inferred heads: dropped at {l}: {implicationShown which}"], 1)
  -- (a regional check's own refusal: a refusal stating the facts an edge
  -- lacks is that edge's, whichever route's run made it, the regional
  -- fallback's included, and is the next branch's)
  else if regionalTableRefused w then
    if fixed then none else do
    let g ← given.bind (withoutRegional · (f.fr.unitId i))
    pure (f, some g, ["inferred heads: dropped the regional tables"], 0)
  else do
    let (l, missing) ← w.2
    let candidates := match f.plans[i]? with
      | some (.ok (.graph _ _ r)) => r.candidates
      | _ => []
    let held := (candidates.filter (·.1 == l)).flatMap (·.2)
    let kept := (protect.filter (·.1 == l)).flatMap (·.2)
    -- (forced: the adversarial fact, a term at most `-1`, a spine or a
    -- region apart from itself, every element at most `-1`, or a read link
    -- from a slot to itself, kept)
    let forced := fun (c : HeapKnowledge.Candidate) => fixed && match c with
      | .index a => match a.fact with
        | .linear (.le [(_, 1)] (-1)) => true
        | .spineApart a p b q => a == b && p == q
        | .apart a p b q => a == b && p == q
        | .every _ _ _ _ [.clause (.atom (.le [(.elem, 1)] (-1)))] => true
        | _ => false
      | .link g => !g.alias && g.cell == g.value
    let open_ := held.filter fun a => !kept.contains a && !forced a
    guard !open_.isEmpty
    -- The candidates the edge lacks; a refusal lacking only facts no
    -- rerun leaves out (written, kept or forced) stands.
    let drop := open_.filter missing.contains
    guard !drop.isEmpty
    let f₁ := f.dropCandidates i l drop
    -- A fact an edge into a head refuses is left out at the heads that
    -- read that head's facts too (`laterDrops`: nested in its loop, or
    -- after it in the loop holding it), over the same bindings, the given
    -- file's kept: the pass would refuse it there in turn, a run each.
    let later := (f₁.laterDrops i l drop).filterMap fun (l', ds) =>
      let kept' := (protect.filter (·.1 == l')).flatMap (·.2)
      let ds := ds.filter fun a => !kept'.contains a && !forced a
      if ds.isEmpty then none else some (l', ds)
    let f₂ := later.foldl (fun (g : FilePlans) (l', ds) => g.dropCandidates i l' ds) f₁
    let lines := drop.map (fun a => s!"inferred heads: dropped at {l}: {candidateShown a}") ++
      later.flatMap fun (l', ds) => ds.map fun a => s!"inferred heads: dropped at {l'} (later): {candidateShown a}"
    let dropped := drop.length + (later.map (·.2.length)).sum
    pure (f₂, given, lines, dropped)

/-- Plan `i` with the candidates `ds` names left out, head by head. -/
def FilePlans.dropAll (f : FilePlans) (i : Nat) (ds : List (Nat × List HeapKnowledge.Candidate)) : FilePlans :=
  ds.foldl (fun (g : FilePlans) (x : Nat × List HeapKnowledge.Candidate) => g.dropCandidates i x.1 x.2) f

private def FilePlans.inferredNextAllFrom (f₁ : FilePlans) (g₁ : Option (Std.HashMap String Json))
    (ls : List String) (d : Nat) (protect : List (Nat × List HeapKnowledge.Candidate)) (i : Nat)
    (all : List (Nat × SinglePass.LeftOut)) :
    FilePlans × Option (Std.HashMap String Json) × List String × Nat :=
  let lacking := all.filterMap fun
    | (l, .facts fs) => some (l, fs)
    | (_, .implication _) => none
  let implied := (all.filterMap fun
    | (l, .implication which) => some (l, which)
    | (_, .facts _) => none).eraseDups
  let g₂ := implied.foldl (fun (g : Option (Std.HashMap String Json)) (l, which) =>
    match g.bind (withoutImplications · (f₁.fr.unitId i) l which) with
    | some g' => some g'
    | none => g) g₁
  let heads := (lacking.map (·.1)).eraseDups
  let found := heads.map fun l => (l, ((lacking.filter (·.1 == l)).flatMap (·.2)).eraseDups)
  let later := found.flatMap fun (l, drop) => (f₁.laterDrops i l drop).filterMap fun (l', ds) =>
    let kept := (protect.filter (·.1 == l')).flatMap (·.2)
    let ds := ds.filter (!kept.contains ·)
    if ds.isEmpty then none else some (l', ds)
  let lines := implied.map (fun (l, which) => s!"inferred heads: dropped at {l} (lacking): {implicationShown which}") ++
    found.flatMap (fun (l, ds) => ds.map fun a => s!"inferred heads: dropped at {l} (lacking): {candidateShown a}") ++
    later.flatMap fun (l', ds) => ds.map fun a => s!"inferred heads: dropped at {l'} (later): {candidateShown a}"
  (f₁.dropAll i (found ++ later), g₂, ls ++ lines,
    d + implied.length + (found.map (·.2.length)).sum + (later.map (·.2.length)).sum)

/-- **A refusal's next state, every lacking proposal left out at once**:
`inferredNext`'s, then the proposals the diagnosing walk over it finds
lacking on some edge into their head (`lackingAt`, the given file's
facts `protect` kept), those facts at the heads that read their head's
(`laterDrops`), and the implications of the heads it finds refusing one,
left out. A refusal of the regional tables alone retries without those
tables before gathering any missing edge facts. With `fixed` (an
adversarial proposal forced), use `inferredNext`'s state alone. -/
def FilePlans.inferredNextAll (f : FilePlans) (fuel : Nat) (fixed : Bool)
    (protect : List (Nat × List HeapKnowledge.Candidate)) («given» : Option (Std.HashMap String Json)) (i : Nat)
    (w : String × Option (Nat × List HeapKnowledge.Candidate)) (diagnose : Bool := true)
    (layer : Option SinglePass.PassLayer := none) :
    Option (FilePlans × Option (Std.HashMap String Json) × List String × Nat) :=
  match f.inferredNext fixed protect given i w with
  | none => none
  | some (f₁, g₁, ls, d) =>
    -- A rejected regional table gives a deciding retry on its own. A
    -- subsequent missing edge fact still takes the ordinary diagnostic route.
    -- On alternating rounds (`diagnose := false`), retry directly after
    -- `inferredNext` (+ `laterDrops`) before running another full diagnosing
    -- walk, avoiding a redundant full walk when one cascading drop settles.
    if fixed || !diagnose || regionalTableRefused w then some (f₁, g₁, ls, d) else
    let candidates := match f₁.plans[i]? with
      | some (.ok (.graph _ _ r)) => r.candidates
      | _ => []
    let droppable := fun (l : Nat) =>
      let kept := (protect.filter (·.1 == l)).flatMap (·.2)
      ((candidates.filter (·.1 == l)).flatMap (·.2)).filter (!kept.contains ·)
    let all := SinglePass.timedKind "inferred heads: diagnosing walk" fun _ =>
      SinglePass.work "check: diagnosing walk" (f₁.fr.workItem i) fun _ => f₁.lackingAt fuel i g₁ droppable (layer := layer)
    let lacking := all.filterMap fun
      | (l, .facts fs) => some (l, fs)
      | (_, .implication _) => none
    let implied := (all.filterMap fun
      | (l, .implication which) => some (l, which)
      | (_, .facts _) => none).eraseDups
    let g₂ := implied.foldl (fun (g : Option (Std.HashMap String Json)) (l, which) =>
      match g.bind (withoutImplications · (f₁.fr.unitId i) l which) with
      | some g' => some g'
      | none => g) g₁
    let heads := (lacking.map (·.1)).eraseDups
    let found := heads.map fun l => (l, ((lacking.filter (·.1 == l)).flatMap (·.2)).eraseDups)
    let later := found.flatMap fun (l, drop) => (f₁.laterDrops i l drop).filterMap fun (l', ds) =>
      let kept := (protect.filter (·.1 == l')).flatMap (·.2)
      let ds := ds.filter (!kept.contains ·)
      if ds.isEmpty then none else some (l', ds)
    let lines := implied.map (fun (l, which) => s!"inferred heads: dropped at {l} (lacking): {implicationShown which}") ++
      found.flatMap (fun (l, ds) => ds.map fun a => s!"inferred heads: dropped at {l} (lacking): {candidateShown a}") ++
      later.flatMap fun (l', ds) => ds.map fun a => s!"inferred heads: dropped at {l'} (later): {candidateShown a}"
    some (f₁.dropAll i (found ++ later), g₂, ls ++ lines,
      d + implied.length + (found.map (·.2.length)).sum + (later.map (·.2.length)).sum)

/-- What `settleInferred` ends with: the last state and given lines, the
lines saying what was left out, the facts dropped, the runs made, and the
last run. -/
structure Settled (S G R : Type) where
  state : S
  «given» : G
  lines : List String
  dropped : Nat
  runs : Nat
  last : R

/-- A member's runs until one is accepted or its refusal stands, at most
`n + 1`: each run `run` of the current plans and given lines, made once and
both read for its refusal and returned, a refusal's next state from
`next` (given the zero-based round index `runs`). -/
def settleInferred {S G R W : Type} (run : S → G → R) (refusal : R → Option W)
    (next : Nat → S → G → W → Option (S × G × List String × Nat)) :
    Nat → S → G → List String → Nat → Nat → Settled S G R
  | 0, f, g, ls, d, runs => ⟨f, g, ls, d, runs + 1, run f g⟩
  | n + 1, f, g, ls, d, runs =>
    let r := run f g
    match refusal r with
    | none => ⟨f, g, ls, d, runs + 1, r⟩
    | some w => match next runs f g w with
      | none => ⟨f, g, ls, d, runs + 1, r⟩
      | some (f', g', ls', d') => settleInferred run refusal next n f' g' (ls ++ ls') (d + d') (runs + 1)

/-- Member `i`'s runs (`settleInferred`): each `inferredRun`, a refusal's
next state from `inferredNextAll` (running the diagnosing walk on even
rounds), at most `4·h + 4` of a member with `h` statement entries holding
candidates. -/
def FilePlans.inferredSettle (f : FilePlans) (fuel : Nat) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (fixed compare : Bool) (debugNode repeats : Nat) (observe : Option String) (counting located : Bool)
    («given» : Option (Std.HashMap String Json)) (i : Nat) (layer : Option SinglePass.PassLayer := none) :
    Settled FilePlans (Option (Std.HashMap String Json))
      (String × Option (String × Option (Nat × List HeapKnowledge.Candidate)) × Option (Thunk PassDiagnostic)) :=
  let candidates : List (Nat × List HeapKnowledge.Candidate) := match f.plans[i]? with
    | some (.ok (.graph _ _ r)) => r.candidates
    | _ => []
  let heads := (candidates.filter fun (c : Nat × List HeapKnowledge.Candidate) => !c.2.isEmpty).length
  settleInferred
    (fun (g : FilePlans) gv => SinglePass.work "check: member run" (f.fr.workItem i) fun _ =>
      g.inferredRun fuel compare debugNode repeats observe counting located gv i (layer := layer))
    (fun res => res.2.1)
    (fun runs (g : FilePlans) gv w =>
      g.inferredNextAll fuel fixed (keep i) gv i w (diagnose := runs % 2 == 0) (layer := layer))
    (4 * heads + 3) f given [] 0 0

private def sameCodeLineCheck (u : String) (g₁ g₂ : Option (Std.HashMap String Json)) : Bool :=
  match codesOfLine u g₁, codesOfLine u g₂ with
  | none, none => true
  | some (.arr a), some (.arr b) => a.isEmpty && b.isEmpty
  | _, _ => false

private theorem codesOfLine_of_sameCodeLineCheck {u : String} {g₁ g₂ : Option (Std.HashMap String Json)}
    (h : sameCodeLineCheck u g₁ g₂ = true) : codesOfLine u g₁ = codesOfLine u g₂ := by
  unfold sameCodeLineCheck at h
  cases h1 : codesOfLine u g₁ with
  | none =>
    cases h2 : codesOfLine u g₂ with
    | none => rfl
    | some _ => simp [h1, h2] at h
  | some j1 =>
    cases j1 <;> cases h2 : codesOfLine u g₂ <;> simp [h1, h2] at h
    rename_i a j2
    cases j2 <;> simp [Array.isEmpty_iff] at h
    rename_i b
    rw [h.1, h.2]

private theorem dropCandidates_F (f : FilePlans) (i l : Nat) (drop : List HeapKnowledge.Candidate) :
    (f.dropCandidates i l drop).F = f.F := rfl

private theorem foldl_dropCandidates_F (f : FilePlans) (i : Nat) (ds : List (Nat × List HeapKnowledge.Candidate)) :
    (ds.foldl (fun (g : FilePlans) (x : Nat × List HeapKnowledge.Candidate) => g.dropCandidates i x.1 x.2) f).F = f.F := by
  induction ds generalizing f with
  | nil => rfl
  | cons x rest ih => exact (ih _).trans (dropCandidates_F f i x.1 x.2)

private theorem dropAll_F (f : FilePlans) (i : Nat) (ds : List (Nat × List HeapKnowledge.Candidate)) :
    (f.dropAll i ds).F = f.F := foldl_dropCandidates_F f i ds

private theorem SameMemberPrep.foldl_dropCandidates {f₀ g : FilePlans} {i : Nat}
    {ds : List (Nat × List HeapKnowledge.Candidate)} (h : SameMemberPrep f₀ g i) :
    SameMemberPrep f₀ (ds.foldl (fun (g : FilePlans) (x : Nat × List HeapKnowledge.Candidate) => g.dropCandidates i x.1 x.2) g) i := by
  induction ds generalizing g with
  | nil => exact h
  | cons x rest ih => exact ih h.dropCandidates

private theorem SameMemberPrep.dropAll {f₀ g : FilePlans} {i : Nat}
    {ds : List (Nat × List HeapKnowledge.Candidate)} (h : SameMemberPrep f₀ g i) :
    SameMemberPrep f₀ (g.dropAll i ds) i :=
  h.foldl_dropCandidates

private theorem inferredNext_F {f f' : FilePlans} {fixed : Bool}
    {protect : List (Nat × List HeapKnowledge.Candidate)}
    {gv gv' : Option (Std.HashMap String Json)} {i : Nat}
    {w : String × Option (Nat × List HeapKnowledge.Candidate)} {ls : List String} {d : Nat}
    (hn : f.inferredNext fixed protect gv i w = some (f', gv', ls, d)) : f'.F = f.F := by
  unfold FilePlans.inferredNext at hn
  split at hn
  · split at hn
    · cases hn
    · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨_, _, hf, _, _, _⟩
      exact congrArg FilePlans.F hf.symm
  · split at hn
    · split at hn
      · cases hn
      · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨_, _, hf, _, _, _⟩
        exact congrArg FilePlans.F hf.symm
    · cases hw : w.2 with
      | none => simp [hw] at hn
      | some p =>
        rcases p with ⟨l, missing⟩
        simp only [hw, Option.pure_def, Option.bind_eq_bind, Option.bind_some, guard,
          Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨_, _, _, _, hf, _, _, _⟩
        rw [← hf]
        exact (foldl_dropCandidates_F _ _ _).trans (dropCandidates_F f i l _)

private theorem inferredNext_props {f₀ f f' : FilePlans} {fixed : Bool}
    {protect : List (Nat × List HeapKnowledge.Candidate)}
    {gv gv' : Option (Std.HashMap String Json)} {i : Nat}
    {w : String × Option (Nat × List HeapKnowledge.Candidate)} {ls : List String} {d : Nat}
    (hs : SameMemberPrep f₀ f i)
    (hn : f.inferredNext fixed protect gv i w = some (f', gv', ls, d)) :
    SameMemberPrep f₀ f' i ∧
    (((implicationAt w.1).isSome || regionalTableRefused w) = false → gv' = gv) := by
  unfold FilePlans.inferredNext at hn
  split at hn
  · rename_i l which himp
    split at hn
    · cases hn
    · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hn
      rcases hn with ⟨_, _, hf, _, _, _⟩
      exact ⟨hf ▸ hs, fun h => by simp [himp] at h⟩
  · split at hn
    · rename_i hreg
      split at hn
      · cases hn
      · simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨_, _, hf, _, _, _⟩
        exact ⟨hf ▸ hs, fun h => by simp [hreg] at h⟩
    · cases hw : w.2 with
      | none => simp [hw] at hn
      | some p =>
        rcases p with ⟨l, missing⟩
        simp only [hw, Option.pure_def, Option.bind_eq_bind, Option.bind_some, guard,
          Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hn
        rcases hn with ⟨_, _, _, _, hf, hgv, _, _⟩
        refine ⟨?_, fun _ => hgv.symm⟩
        rw [← hf]
        exact hs.dropCandidates.foldl_dropCandidates

private theorem filterMap_implication_nil (all : List (Nat × SinglePass.LeftOut))
    (h : (all.any fun | (_, .implication _) => true | _ => false) = false) :
    (all.filterMap fun | (l, .implication which) => some (l, which) | (_, .facts _) => none) = [] := by
  induction all with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨l, lo⟩
    cases lo with
    | facts fs =>
      simp only [List.any_cons, Bool.false_or] at h
      simp only [List.filterMap_cons, ih h]
    | implication which =>
      simp only [List.any_cons, Bool.true_or] at h
      cases h

private def FilePlans.inferredRunPrepared (g : FilePlans) (fuel : Nat) (counting located : Bool)
    («given» : Option (Std.HashMap String Json)) (i : Nat) (prep : MemberPrep g.F) :
    String × Option (String × Option (Nat × List HeapKnowledge.Candidate)) × Option (Thunk PassDiagnostic) :=
  match g.passMemberGraphPrepared fuel i given counting false prep with
  | .ok m =>
    let failure : Option (Thunk PassDiagnostic) := match m.outcome with
      | .accepted => none
      | .refused w _ pre => some (Thunk.mk fun _ =>
        g.refusalData fuel located i w s!"single pass: {m.outcome} ({w.length})" pre)
      | .notHandled w => some (Thunk.pure (.text s!"single pass: {m.outcome} ({w.length})"))
      | o => some (Thunk.pure (.text s!"single pass: {o} ({(toString o).length})"))
    let why := match m.outcome with
      | .refused w lacks _ => some (w, lacks)
      | _ => none
    (s!"{m.name}: {m.outcome}; {m.line}", why, failure)
  | .error reason =>
    let rendered := g.beforePass i located reason
    let failure := Thunk.mk fun _ => match g.plans[i]?, g.fr.unitReferences[i]? with
      | some (.error _), some unit => PassDiagnostic.before unit rendered
      | some (.ok _), some unit =>
        match expressionObligation? reason with
        | some (index, exhausted) => .expression unit index exhausted rendered
        | none => .text rendered
      | _, _ => .text rendered
    (s!"refused before the pass: {rendered.take 200}", none, some failure)

private theorem FilePlans.inferredRunPrepared_eq {f₀ g : FilePlans} {fuel i : Nat}
    {counting located : Bool} {given₀ gv : Option (Std.HashMap String Json)} {prep : MemberPrep f₀.F}
    (hF : g.F = f₀.F) (hprep : f₀.prepareMember fuel i given₀ = some prep)
    (hsame : SameMemberPrep f₀ g i)
    (hcodes : codesOfLine (f₀.fr.unitId i) gv = codesOfLine (f₀.fr.unitId i) given₀) :
    g.inferredRunPrepared fuel counting located gv i (hF ▸ prep) =
      g.inferredRun fuel false 1000000000 1 none counting located gv i none := by
  unfold FilePlans.inferredRunPrepared FilePlans.inferredRun FilePlans.passMember
  rw [passMemberGraphPrepared_eq hF hprep hsame hcodes]

private def FilePlans.inferredNextAllPreparedAux (f : FilePlans) (f₀ : FilePlans)
    (given₀ : Option (Std.HashMap String Json)) (prep : MemberPrep f₀.F) (hF : f.F = f₀.F)
    (fuel : Nat) (fixed : Bool) (protect : List (Nat × List HeapKnowledge.Candidate))
    («given» : Option (Std.HashMap String Json)) (i : Nat)
    (w : String × Option (Nat × List HeapKnowledge.Candidate)) (diagnose : Bool) :
    (opt : Option (FilePlans × Option (Std.HashMap String Json) × List String × Nat)) →
    (f.inferredNext fixed protect given i w = opt) →
    Option ({ r : FilePlans × Option (Std.HashMap String Json) × List String × Nat × Bool // r.1.F = f₀.F })
  | none, _ => none
  | some (f₁, g₁, ls, d), hn =>
    have hF₁ : f₁.F = f₀.F := (inferredNext_F hn).trans hF
    let g₁Mod := (implicationAt w.1).isSome || regionalTableRefused w
    if fixed || !diagnose || regionalTableRefused w then some ⟨(f₁, g₁, ls, d, g₁Mod), hF₁⟩ else
    let candidates := match f₁.plans[i]? with
      | some (.ok (.graph _ _ r)) => r.candidates
      | _ => []
    let droppable := fun (l : Nat) =>
      let kept := (protect.filter (·.1 == l)).flatMap (·.2)
      ((candidates.filter (·.1 == l)).flatMap (·.2)).filter (!kept.contains ·)
    let all := SinglePass.timedKind "inferred heads: diagnosing walk" fun _ =>
      SinglePass.work "check: diagnosing walk" (f₁.fr.workItem i) fun _ =>
        if !g₁Mod || sameCodeLineCheck (f₀.fr.unitId i) g₁ given₀ then
          f₁.lackingAtPrepared fuel i g₁ droppable (hF₁ ▸ prep)
        else
          f₁.lackingAt fuel i g₁ droppable none
    let res := f₁.inferredNextAllFrom g₁ ls d protect i all
    have hF₂ : res.1.F = f₀.F := (dropAll_F f₁ i _).trans hF₁
    let hasImplied := all.any fun | (_, .implication _) => true | _ => false
    some ⟨(res.1, res.2.1, res.2.2.1, res.2.2.2, g₁Mod || hasImplied), hF₂⟩

def FilePlans.inferredNextAllPrepared (f : FilePlans) (f₀ : FilePlans)
    (given₀ : Option (Std.HashMap String Json)) (prep : MemberPrep f₀.F) (hF : f.F = f₀.F)
    (fuel : Nat) (fixed : Bool) (protect : List (Nat × List HeapKnowledge.Candidate))
    («given» : Option (Std.HashMap String Json)) (i : Nat)
    (w : String × Option (Nat × List HeapKnowledge.Candidate)) (diagnose : Bool) :
    Option ({ r : FilePlans × Option (Std.HashMap String Json) × List String × Nat × Bool // r.1.F = f₀.F }) :=
  f.inferredNextAllPreparedAux f₀ given₀ prep hF fuel fixed protect given i w diagnose
    (f.inferredNext fixed protect given i w) rfl

private theorem FilePlans.inferredNextAllPreparedAux_eq {f₀ f : FilePlans} {fuel i : Nat}
    {fixed diagnose : Bool} {protect : List (Nat × List HeapKnowledge.Candidate)}
    {given₀ gv : Option (Std.HashMap String Json)} {prep : MemberPrep f₀.F}
    {w : String × Option (Nat × List HeapKnowledge.Candidate)}
    (hF : f.F = f₀.F) (hprep : f₀.prepareMember fuel i given₀ = some prep)
    (hsame : SameMemberPrep f₀ f i)
    (hcodes : codesOfLine (f₀.fr.unitId i) gv = codesOfLine (f₀.fr.unitId i) given₀)
    (opt : Option (FilePlans × Option (Std.HashMap String Json) × List String × Nat))
    (hn : f.inferredNext fixed protect gv i w = opt) :
    match f.inferredNextAllPreparedAux f₀ given₀ prep hF fuel fixed protect gv i w diagnose opt hn,
          f.inferredNextAll fuel fixed protect gv i w diagnose none with
    | none, none => True
    | some ⟨(f', gv', ls', d', gvMod), _⟩, some (f'', gv'', ls'', d'') =>
        f' = f'' ∧ gv' = gv'' ∧ ls' = ls'' ∧ d' = d'' ∧
        SameMemberPrep f₀ f' i ∧ (gvMod = false → gv' = gv)
    | _, _ => False := by
  cases opt with
  | none =>
    simp only [FilePlans.inferredNextAllPreparedAux, FilePlans.inferredNextAll, hn]
  | some p =>
    rcases p with ⟨f₁, g₁, ls, d⟩
    have ⟨hs₁, hgv₁⟩ := inferredNext_props hsame hn
    simp only [FilePlans.inferredNextAllPreparedAux, FilePlans.inferredNextAll, hn]
    by_cases hskip : (fixed || !diagnose || regionalTableRefused w) = true
    · simp only [hskip, ↓reduceIte]
      exact ⟨trivial, trivial, trivial, trivial, hs₁, hgv₁⟩
    · simp only [hskip, SinglePass.timedKind, SinglePass.work]
      let candidates : List (Nat × List HeapKnowledge.Candidate) := match f₁.plans[i]? with
        | some (.ok (.graph _ _ r)) => r.candidates
        | _ => []
      let droppable := fun (l : Nat) =>
        let kept := (protect.filter (·.1 == l)).flatMap (·.2)
        ((candidates.filter (·.1 == l)).flatMap (·.2)).filter (!kept.contains ·)
      have hall : (if (!((implicationAt w.1).isSome || regionalTableRefused w) ||
          sameCodeLineCheck (f₀.fr.unitId i) g₁ given₀) = true then
          f₁.lackingAtPrepared fuel i g₁ droppable (((inferredNext_F hn).trans hF) ▸ prep)
        else
          f₁.lackingAt fuel i g₁ droppable none) =
        f₁.lackingAt fuel i g₁ droppable none := by
        split
        · rename_i hcond
          have hcodes₁ : codesOfLine (f₀.fr.unitId i) g₁ = codesOfLine (f₀.fr.unitId i) given₀ := by
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcond
            rcases hcond with hno | hchk
            · rw [hgv₁ hno]; exact hcodes
            · exact codesOfLine_of_sameCodeLineCheck hchk
          exact lackingAtPrepared_eq ((inferredNext_F hn).trans hF) hprep hs₁ hcodes₁
        · rfl
      change _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _ ∧ _ ∧ _
      rw [hall]
      unfold FilePlans.inferredNextAllFrom
      refine ⟨rfl, rfl, rfl, rfl, hs₁.dropAll, fun hmod => ?_⟩
      simp only [Bool.or_eq_false_iff] at hmod
      dsimp only
      have hnil := filterMap_implication_nil _ hmod.2
      simp only [hnil, List.eraseDups_nil, List.foldl_nil]
      exact hgv₁ (by simp [hmod.1.1, hmod.1.2])

private theorem FilePlans.inferredNextAllPrepared_eq {f₀ f : FilePlans} {fuel i : Nat}
    {fixed diagnose : Bool} {protect : List (Nat × List HeapKnowledge.Candidate)}
    {given₀ gv : Option (Std.HashMap String Json)} {prep : MemberPrep f₀.F}
    {w : String × Option (Nat × List HeapKnowledge.Candidate)}
    (hF : f.F = f₀.F) (hprep : f₀.prepareMember fuel i given₀ = some prep)
    (hsame : SameMemberPrep f₀ f i)
    (hcodes : codesOfLine (f₀.fr.unitId i) gv = codesOfLine (f₀.fr.unitId i) given₀) :
    match f.inferredNextAllPrepared f₀ given₀ prep hF fuel fixed protect gv i w diagnose,
          f.inferredNextAll fuel fixed protect gv i w diagnose none with
    | none, none => True
    | some ⟨(f', gv', ls', d', gvMod), _⟩, some (f'', gv'', ls'', d'') =>
        f' = f'' ∧ gv' = gv'' ∧ ls' = ls'' ∧ d' = d'' ∧
        SameMemberPrep f₀ f' i ∧ (gvMod = false → gv' = gv)
    | _, _ => False :=
  FilePlans.inferredNextAllPreparedAux_eq hF hprep hsame hcodes _ rfl

private def settleInferredPrepared (f₀ : FilePlans) (given₀ : Option (Std.HashMap String Json))
    (prep : MemberPrep f₀.F) (fuel : Nat) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (fixed counting located : Bool) (i : Nat) :
    Nat → (g : FilePlans) → g.F = f₀.F → Option (Std.HashMap String Json) → List String → Nat → Nat →
      Settled FilePlans (Option (Std.HashMap String Json))
        (String × Option (String × Option (Nat × List HeapKnowledge.Candidate)) × Option (Thunk PassDiagnostic))
  | 0, g, hF, gv, ls, d, runs =>
    ⟨g, gv, ls, d, runs + 1,
      SinglePass.work "check: member run" (f₀.fr.workItem i) fun _ =>
        g.inferredRunPrepared fuel counting located gv i (hF ▸ prep)⟩
  | n + 1, g, hF, gv, ls, d, runs =>
    let r := SinglePass.work "check: member run" (f₀.fr.workItem i) fun _ =>
      g.inferredRunPrepared fuel counting located gv i (hF ▸ prep)
    match r.2.1 with
    | none => ⟨g, gv, ls, d, runs + 1, r⟩
    | some w => match g.inferredNextAllPrepared f₀ given₀ prep hF fuel fixed (keep i) gv i w (runs % 2 == 0) with
      | none => ⟨g, gv, ls, d, runs + 1, r⟩
      | some ⟨(g', gv', ls', d', gvMod), hF'⟩ =>
        if !gvMod || sameCodeLineCheck (f₀.fr.unitId i) gv' given₀ then
          settleInferredPrepared f₀ given₀ prep fuel keep fixed counting located i n g' hF' gv' (ls ++ ls') (d + d') (runs + 1)
        else
          settleInferred
            (fun (g : FilePlans) gv => SinglePass.work "check: member run" (f₀.fr.workItem i) fun _ =>
              g.inferredRun fuel false 1000000000 1 none counting located gv i (layer := none))
            (fun res => res.2.1)
            (fun runs (g : FilePlans) gv w =>
              g.inferredNextAll fuel fixed (keep i) gv i w (diagnose := runs % 2 == 0) (layer := none))
            n g' gv' (ls ++ ls') (d + d') (runs + 1)

private theorem settleInferredPrepared_eq (f₀ : FilePlans) (given₀ : Option (Std.HashMap String Json))
    (prep : MemberPrep f₀.F) (fuel : Nat) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (fixed counting located : Bool) (i : Nat)
    (hprep : f₀.prepareMember fuel i given₀ = some prep) :
    ∀ n (g : FilePlans) (hF : g.F = f₀.F) (gv : Option (Std.HashMap String Json))
      (ls : List String) (d runs : Nat),
      SameMemberPrep f₀ g i →
      codesOfLine (f₀.fr.unitId i) gv = codesOfLine (f₀.fr.unitId i) given₀ →
      settleInferredPrepared f₀ given₀ prep fuel keep fixed counting located i n g hF gv ls d runs =
      settleInferred
        (fun (g : FilePlans) gv => SinglePass.work "check: member run" (f₀.fr.workItem i) fun _ =>
          g.inferredRun fuel false 1000000000 1 none counting located gv i (layer := none))
        (fun res => res.2.1)
        (fun runs (g : FilePlans) gv w =>
          g.inferredNextAll fuel fixed (keep i) gv i w (diagnose := runs % 2 == 0) (layer := none))
        n g gv ls d runs
  | 0, g, hF, gv, ls, d, runs, hsame, hcodes => by
    simp only [settleInferredPrepared, settleInferred, SinglePass.work,
      FilePlans.inferredRunPrepared_eq hF hprep hsame hcodes]
  | n + 1, g, hF, gv, ls, d, runs, hsame, hcodes => by
    simp only [settleInferredPrepared, settleInferred, SinglePass.work,
      FilePlans.inferredRunPrepared_eq hF hprep hsame hcodes]
    cases hr : (g.inferredRun fuel false 1000000000 1 none counting located gv i none).2.1 with
    | none => rfl
    | some w =>
      dsimp only
      have hnext := FilePlans.inferredNextAllPrepared_eq (f₀ := f₀) (f := g) (fuel := fuel) (i := i)
        (fixed := fixed) (diagnose := (runs % 2 == 0)) (protect := keep i) (given₀ := given₀) (gv := gv)
        (prep := prep) (w := w) hF hprep hsame hcodes
      cases h1 : g.inferredNextAllPrepared f₀ given₀ prep hF fuel fixed (keep i) gv i w (runs % 2 == 0) with
      | none =>
        cases h2 : g.inferredNextAll fuel fixed (keep i) gv i w (runs % 2 == 0) none with
        | none => rfl
        | some _ => simp only [h1, h2] at hnext
      | some r₁ =>
        cases h2 : g.inferredNextAll fuel fixed (keep i) gv i w (runs % 2 == 0) none with
        | none => simp only [h1, h2] at hnext
        | some r₂ =>
          simp only [h1, h2] at hnext ⊢
          rcases r₁ with ⟨⟨g', gv', ls', d', gvMod⟩, hF'⟩
          rcases r₂ with ⟨g'', gv'', ls'', d''⟩
          rcases hnext with ⟨rfl, rfl, rfl, rfl, hs', hgv'⟩
          dsimp only at hs' hgv' ⊢
          split
          · rename_i hcond
            have hcodes' : codesOfLine (f₀.fr.unitId i) gv' = codesOfLine (f₀.fr.unitId i) given₀ := by
              simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcond
              rcases hcond with hno | hchk
              · rw [hgv' hno]; exact hcodes
              · exact codesOfLine_of_sameCodeLineCheck hchk
            exact settleInferredPrepared_eq f₀ given₀ prep fuel keep fixed counting located i hprep
              n g' hF' gv' (ls ++ ls') (d + d') (runs + 1) hs' hcodes'
          · rfl

/-- Fast `@[csimp]` implementation of `FilePlans.inferredSettle`: precomputes
the loop-invariant `MemberPrep` once for standard runs and reuses it across
every settling round and diagnosing walk. -/
def FilePlans.inferredSettleFast (f : FilePlans) (fuel : Nat) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (fixed compare : Bool) (debugNode repeats : Nat) (observe : Option String) (counting located : Bool)
    («given» : Option (Std.HashMap String Json)) (i : Nat) (layer : Option SinglePass.PassLayer := none) :
    Settled FilePlans (Option (Std.HashMap String Json))
      (String × Option (String × Option (Nat × List HeapKnowledge.Candidate)) × Option (Thunk PassDiagnostic)) :=
  if !compare && debugNode == 1000000000 && repeats == 1 && observe.isNone && layer.isNone then
    match f.prepareMember fuel i given with
    | some prep =>
      let candidates : List (Nat × List HeapKnowledge.Candidate) := match f.plans[i]? with
        | some (.ok (.graph _ _ r)) => r.candidates
        | _ => []
      let heads := (candidates.filter fun (c : Nat × List HeapKnowledge.Candidate) => !c.2.isEmpty).length
      settleInferredPrepared f given prep fuel keep fixed counting located i (4 * heads + 3) f rfl given [] 0 0
    | none =>
      f.inferredSettle fuel keep fixed compare debugNode repeats observe counting located given i (layer := layer)
  else
    f.inferredSettle fuel keep fixed compare debugNode repeats observe counting located given i (layer := layer)

@[csimp] theorem FilePlans.inferredSettle_eq_fast :
    @FilePlans.inferredSettle = @FilePlans.inferredSettleFast := by
  funext f fuel keep fixed compare debugNode repeats observe counting located given i layer
  unfold FilePlans.inferredSettleFast
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at hcond
    rcases hcond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    cases hprep : f.prepareMember fuel i given with
    | none => rfl
    | some prep =>
      unfold FilePlans.inferredSettle
      exact (settleInferredPrepared_eq f given prep fuel keep fixed counting located i hprep
        _ f rfl given [] 0 0 (SameMemberPrep.of_prepareMember hprep) rfl).symm
  · rfl

/-- The state `passGroupInferred` carries across a group's members: the
plans, the given lines, the lines printed, the first failure, the facts
dropped and the runs made. -/
structure InferredAcc where
  plans : FilePlans
  «given» : Option (Std.HashMap String Json)
  lines : List String
  failed : Option PassDiagnostic
  dropped : Nat
  runs : Nat

/-- The observation a member's settling runs make: a refusal's
(`refusal`), which they settle by; none for the others, made once on the
settled state (`inferredStep`). -/
def settlingObservation (observe : Option String) : Option String :=
  if observe.map observedWhat == some "refusal" then observe else none

/-- One member `i` of `passGroupInferred`'s fold: its runs until accepted
or its refusal stands (`settleInferred`, `inferredNext`), at most `4·h + 4`
of a member with `h` statement entries holding candidates; an observation
of a node or an offset made on the settled state, its line added. -/
def FilePlans.inferredStep (fuel : Nat) (keep : Nat → List (Nat × List HeapKnowledge.Candidate)) (fixed compare : Bool)
    (debugNode repeats : Nat) (observe : Option String) (counting located : Bool) (acc : InferredAcc) (i : Nat)
    (layer : Option SinglePass.PassLayer := none) :
    InferredAcc :=
  let observe' := settlingObservation observe
  let f := acc.plans
  let candidates : List (Nat × List HeapKnowledge.Candidate) := match f.plans[i]? with
    | some (.ok (.graph _ _ r)) => r.candidates
    | _ => []
  let shown : List String := if observe != some "heads" then [] else
    let names := fun (l : Nat) => match f.plans[i]? with
      | some (.ok (.graph _ _ r)) =>
        ((((r.sourceMap[l]?).bind id).map fun (e : RequestJson.SourceMapEntry) =>
          e.context.map RequestJson.Descriptor.name).getD [])
      | _ => []
    let span := fun (l : Nat) => match f.plans[i]? with
      | some (.ok (.graph _ _ r)) => (((r.sourceMap[l]?).bind id).map (RequestJson.SourceMapEntry.pos))
      | _ => none
    candidates.flatMap fun (l, as) =>
      s!"inferred heads: span at {l}: {span l}" :: s!"inferred heads: slots at {l}: {names l}" :: as.map fun a =>
        s!"inferred heads: at {l}: {candidateShown a}"
  let s := f.inferredSettle fuel keep fixed compare debugNode repeats observe' counting located acc.given i (layer := layer)
  let observedLine : List String := match observe with
    | some w => if observedWhat w == "refusal" || w == "heads" then [] else
      [(s.state.inferredRun fuel compare debugNode repeats observe counting located s.given i (layer := layer)).1]
    | none => []
  { plans := s.state, given := s.given, lines := acc.lines ++ shown ++ s.lines ++ [s.last.1] ++ observedLine,
    failed := acc.failed.orElse fun _ => s.last.2.2.map Thunk.get, dropped := acc.dropped + s.dropped, runs := acc.runs + s.runs }

/-- **The pass over a group with proposed loop-head facts dropped where an
edge refuses them** (`passGroup`'s verdicts and lines): each member run
until accepted or its refusal stands (`inferredStep`). Each run is the pass
over the member's plan, so its verdict is the pass's on the facts that run
states: an accepted run needs no other. Beside the lines and the verdict,
the facts dropped and the runs made. -/
def FilePlans.passGroupInferred (f : FilePlans) (fuel : Nat) (group : List Nat)
    (keep : Nat → List (Nat × List HeapKnowledge.Candidate)) (fixed : Bool := false) (compare : Bool := false)
    (debugNode : Nat := 1000000000) (repeats : Nat := 1) («given» : Option (Std.HashMap String Json) := none)
    (observe : Option String := none) (counting : Bool := false) (located : Bool := false)
    (layer : Option SinglePass.PassLayer := none) (print : PassDiagnostic → String := PassDiagnostic.render) :
    List String × Except String (List String) × Nat × Nat :=
  let acc := group.foldl (fun acc i => FilePlans.inferredStep fuel keep fixed compare debugNode repeats observe counting located acc i
      (layer := layer))
    ⟨f, given, [], none, 0, 0⟩
  (acc.lines, (match acc.failed with
    | some reason => .error (print reason)
    | none => .ok (acc.plans.dependencies group)), acc.dropped, acc.runs)

/-- Apply head-candidate drops recorded while settling during `PassProposals`
to the members of `group`, preserving protected candidates (`keep`). -/
def FilePlans.applyProposalDropped (f : FilePlans) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (group : List Nat) : FilePlans :=
  group.foldl (init := f) fun acc j =>
    match acc.fr.units[j]? with
    | some (fn, _, none) =>
      match acc.proposalDropped.get? fn.name with
      | some (candDrops, _) =>
        let protect := keep j
        let filtered := candDrops.filterMap fun (l, ds) =>
          let kept := (protect.filter (·.1 == l)).flatMap (·.2)
          let ds := ds.filter (!kept.contains ·)
          if ds.isEmpty then none else some (l, ds)
        acc.dropAll j filtered
      | none => acc
    | _ => acc

/-- Remove implications dropped while settling during `PassProposals` from the
computed `given` map for the members of `group`. -/
def FilePlans.withoutProposalImplications (f : FilePlans) («given» : Std.HashMap String Json)
    (group : List Nat) : Std.HashMap String Json :=
  group.foldl (init := given) fun g j =>
    match f.fr.units[j]? with
    | some (fn, _, none) =>
      match f.proposalDropped.get? fn.name with
      | some (_, implDrops) =>
        implDrops.foldl (init := g) fun acc (l, a, b) =>
          (withoutImplications acc (f.fr.unitId j) l (some (a, b))).getD acc
      | none => g
    | _ => g

/-- **Mode 8's check of a group**: with `infer` (no given file, or a forced
head proposal), the given lines inference computes (`computedGiven`) and the
region separations allocations state at the group's loop heads
(`withFreshApart`), the pass run with proposed facts dropped where an edge
refuses them (`passGroupInferred`, the given file's facts `keep` kept);
else the pass at the given lines (`passGroup`). Beside the lines and the
verdict, the facts dropped and the runs made. -/
def FilePlans.passGroupMode8 (f : FilePlans) (infer : Bool) (force : List String)
    (keep : Nat → List (Nat × List HeapKnowledge.Candidate)) (fuel : Nat) (group : List Nat)
    (compare : Bool := false) (debugNode : Nat := 1000000000) (repeats : Nat := 1)
    («given» : Option (Std.HashMap String Json) := none) (observe : Option String := none)
    (counting : Bool := false) (located : Bool := false) (layer : Option SinglePass.PassLayer := none)
    (print : PassDiagnostic → String := PassDiagnostic.render) :
    List String × Except String (List String) × Nat × Nat :=
  if infer then
    let usePreSettled := !force.any (·.startsWith "head-") && layer.isNone
    let gv0 := f.computedGiven (given.getD {}) (force.contains "head-inputs")
      (force.contains "head-implications") (force.find? (·.startsWith "head-region-")) group
    let given := some (if usePreSettled then f.withoutProposalImplications gv0 group else gv0)
    let f₁ := f.withFreshApart (force.contains "head-apart") group
    let f₂ := if usePreSettled then f₁.applyProposalDropped keep group else f₁
    f₂.passGroupInferred fuel group keep
      (force.any (·.startsWith "head-")) compare debugNode repeats given observe counting located (layer := layer) (print := print)
  else
    let r := f.passGroup fuel group compare debugNode repeats given observe counting located
    (r.1, r.2, 0, 0)

/-- Rendering the failure cannot change the accepted dependencies. -/
theorem FilePlans.passGroupMode8_print (f : FilePlans) (force : List String)
    (keep : Nat → List (Nat × List HeapKnowledge.Candidate)) (fuel : Nat) (group : List Nat)
    («given» : Option (Std.HashMap String Json)) (counting : Bool) (print : PassDiagnostic → String) :
    (f.passGroupMode8 true force keep fuel group («given» := given) (counting := counting)
      (located := true) (print := print)).2.1.toOption =
    (f.passGroupMode8 true force keep fuel group («given» := given) (counting := counting)
      (located := true)).2.1.toOption := by
  simp only [passGroupMode8, ite_true, passGroupInferred]
  split <;> rfl

/-- Fold `inferredStep` over `group`, stopping once an earlier member fails.
Its verdict (`.2.1`) equals `passGroupInferred`'s (`passGroupInferredShort_verdict_eq`). -/
private def inferredFoldShort (fuel : Nat) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (fixed compare : Bool) (debugNode repeats : Nat) (observe : Option String)
    (counting located : Bool) (layer : Option SinglePass.PassLayer) :
    List Nat → InferredAcc → InferredAcc
  | [], acc => acc
  | i :: rest, acc =>
    if acc.failed.isSome then acc
    else inferredFoldShort fuel keep fixed compare debugNode repeats observe counting located layer rest
      (FilePlans.inferredStep fuel keep fixed compare debugNode repeats observe counting located acc i (layer := layer))

private theorem inferredStep_failed_some (fuel : Nat) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (fixed compare : Bool) (debugNode repeats : Nat) (observe : Option String)
    (counting located : Bool) (layer : Option SinglePass.PassLayer)
    (acc : InferredAcc) (i : Nat) {d : PassDiagnostic} (h : acc.failed = some d) :
    (FilePlans.inferredStep fuel keep fixed compare debugNode repeats observe counting located acc i (layer := layer)).failed = some d := by
  simp [FilePlans.inferredStep, h, Option.orElse]

private theorem foldl_inferredStep_failed_some (fuel : Nat) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (fixed compare : Bool) (debugNode repeats : Nat) (observe : Option String)
    (counting located : Bool) (layer : Option SinglePass.PassLayer)
    (group : List Nat) (acc : InferredAcc) {d : PassDiagnostic} (h : acc.failed = some d) :
    (group.foldl (fun acc i => FilePlans.inferredStep fuel keep fixed compare debugNode repeats observe counting located acc i (layer := layer)) acc).failed = some d := by
  induction group generalizing acc with
  | nil => exact h
  | cons i rest ih => exact ih _ (inferredStep_failed_some _ _ _ _ _ _ _ _ _ _ _ _ h)

private theorem inferredFoldShort_eq (fuel : Nat) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (fixed compare : Bool) (debugNode repeats : Nat) (observe : Option String)
    (counting located : Bool) (layer : Option SinglePass.PassLayer)
    (group : List Nat) (acc : InferredAcc) :
    let full := group.foldl (fun acc i => FilePlans.inferredStep fuel keep fixed compare debugNode repeats observe counting located acc i (layer := layer)) acc
    let short := inferredFoldShort fuel keep fixed compare debugNode repeats observe counting located layer group acc
    short.failed = full.failed ∧ (short.failed = none → short.plans = full.plans) := by
  induction group generalizing acc with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons i rest ih =>
    dsimp only [inferredFoldShort, List.foldl_cons]
    cases hf : acc.failed with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact ih _
    | some d =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hstep := inferredStep_failed_some fuel keep fixed compare debugNode repeats observe counting located layer acc i hf
      have hfull := foldl_inferredStep_failed_some fuel keep fixed compare debugNode repeats observe counting located layer rest _ hstep
      exact ⟨hf.trans hfull.symm, fun h => by rw [hf] at h; cases h⟩

/-- Short-circuiting variant of `passGroupInferred` for callers that discard
diagnostic lines after a refusal: skips remaining members once one fails. -/
def FilePlans.passGroupInferredShort (f : FilePlans) (fuel : Nat) (group : List Nat)
    (keep : Nat → List (Nat × List HeapKnowledge.Candidate)) (fixed : Bool := false) (compare : Bool := false)
    (debugNode : Nat := 1000000000) (repeats : Nat := 1) («given» : Option (Std.HashMap String Json) := none)
    (observe : Option String := none) (counting : Bool := false) (located : Bool := false)
    (layer : Option SinglePass.PassLayer := none) (print : PassDiagnostic → String := PassDiagnostic.render) :
    List String × Except String (List String) × Nat × Nat :=
  let acc := inferredFoldShort fuel keep fixed compare debugNode repeats observe counting located layer group
    ⟨f, given, [], none, 0, 0⟩
  (acc.lines, (match acc.failed with
    | some reason => .error (print reason)
    | none => .ok (acc.plans.dependencies group)), acc.dropped, acc.runs)

theorem FilePlans.passGroupInferredShort_verdict_eq (f : FilePlans) (fuel : Nat) (group : List Nat)
    (keep : Nat → List (Nat × List HeapKnowledge.Candidate)) (fixed compare : Bool)
    (debugNode repeats : Nat) («given» : Option (Std.HashMap String Json))
    (observe : Option String) (counting located : Bool)
    (layer : Option SinglePass.PassLayer) (print : PassDiagnostic → String) :
    (f.passGroupInferredShort fuel group keep fixed compare debugNode repeats given observe counting located layer print).2.1 =
    (f.passGroupInferred fuel group keep fixed compare debugNode repeats given observe counting located layer print).2.1 := by
  unfold FilePlans.passGroupInferredShort FilePlans.passGroupInferred
  have ⟨hf, hp⟩ := inferredFoldShort_eq fuel keep fixed compare debugNode repeats observe counting located layer group
    ⟨f, given, [], none, 0, 0⟩
  dsimp only at hf hp ⊢
  cases hs : (inferredFoldShort fuel keep fixed compare debugNode repeats observe counting located layer group
      ⟨f, given, [], none, 0, 0⟩).failed with
  | some d =>
    have hfull : (group.foldl (fun acc i => FilePlans.inferredStep fuel keep fixed compare debugNode repeats observe counting located acc i (layer := layer))
        ⟨f, given, [], none, 0, 0⟩).failed = some d := hf.symm.trans hs
    rw [hfull]
  | none =>
    have hfull : (group.foldl (fun acc i => FilePlans.inferredStep fuel keep fixed compare debugNode repeats observe counting located acc i (layer := layer))
        ⟨f, given, [], none, 0, 0⟩).failed = none := hf.symm.trans hs
    rw [hfull, hp hs]

/-- Short-circuiting variant of `passGroupMode8`: identical verdict to
`passGroupMode8` (`passGroupMode8Short_verdict_eq`). -/
def FilePlans.passGroupMode8Short (f : FilePlans) (infer : Bool) (force : List String)
    (keep : Nat → List (Nat × List HeapKnowledge.Candidate)) (fuel : Nat) (group : List Nat)
    (compare : Bool := false) (debugNode : Nat := 1000000000) (repeats : Nat := 1)
    («given» : Option (Std.HashMap String Json) := none) (observe : Option String := none)
    (counting : Bool := false) (located : Bool := false) (layer : Option SinglePass.PassLayer := none)
    (print : PassDiagnostic → String := PassDiagnostic.render) :
    List String × Except String (List String) × Nat × Nat :=
  if infer then
    let usePreSettled := !force.any (·.startsWith "head-") && layer.isNone
    let gv0 := f.computedGiven (given.getD {}) (force.contains "head-inputs")
      (force.contains "head-implications") (force.find? (·.startsWith "head-region-")) group
    let given := some (if usePreSettled then f.withoutProposalImplications gv0 group else gv0)
    let f₁ := f.withFreshApart (force.contains "head-apart") group
    let f₂ := if usePreSettled then f₁.applyProposalDropped keep group else f₁
    f₂.passGroupInferredShort fuel group keep
      (force.any (·.startsWith "head-")) compare debugNode repeats given observe counting located (layer := layer) (print := print)
  else
    let r := f.passGroup fuel group compare debugNode repeats given observe counting located
    (r.1, r.2, 0, 0)

theorem FilePlans.passGroupMode8Short_verdict_eq (f : FilePlans) (infer : Bool) (force : List String)
    (keep : Nat → List (Nat × List HeapKnowledge.Candidate)) (fuel : Nat) (group : List Nat)
    (compare : Bool := false) (debugNode : Nat := 1000000000) (repeats : Nat := 1)
    («given» : Option (Std.HashMap String Json) := none) (observe : Option String := none)
    (counting : Bool := false) (located : Bool := false) (layer : Option SinglePass.PassLayer := none)
    (print : PassDiagnostic → String := PassDiagnostic.render) :
    (f.passGroupMode8Short infer force keep fuel group compare debugNode repeats given observe counting located layer print).2.1 =
    (f.passGroupMode8 infer force keep fuel group compare debugNode repeats given observe counting located layer print).2.1 := by
  unfold FilePlans.passGroupMode8Short FilePlans.passGroupMode8
  split
  · exact FilePlans.passGroupInferredShort_verdict_eq ..
  · rfl

/-- Short-circuiting variant of `passGroupMode8` for module-interface checks
that check members of a multi-member SCC in a caller-chosen order (`checkOrder`,
a permutation of `group`, e.g. smallest-first) so a failing small member aborts
the SCC immediately. Returns `dependencies group` on success. -/
def FilePlans.passGroupMode8ShortOrdered (f : FilePlans) (infer : Bool) (force : List String)
    (keep : Nat → List (Nat × List HeapKnowledge.Candidate)) (fuel : Nat) (group checkOrder : List Nat)
    (compare : Bool := false) (debugNode : Nat := 1000000000) (repeats : Nat := 1)
    («given» : Option (Std.HashMap String Json) := none) (observe : Option String := none)
    (counting : Bool := false) (located : Bool := false) (layer : Option SinglePass.PassLayer := none)
    (print : PassDiagnostic → String := PassDiagnostic.render) :
    List String × Except String (List String) × Nat × Nat :=
  if infer then
    let usePreSettled := !force.any (·.startsWith "head-") && layer.isNone
    let gv0 := f.computedGiven (given.getD {}) (force.contains "head-inputs")
      (force.contains "head-implications") (force.find? (·.startsWith "head-region-")) group
    let given := some (if usePreSettled then f.withoutProposalImplications gv0 group else gv0)
    let f₁ := f.withFreshApart (force.contains "head-apart") group
    let f₂ := if usePreSettled then f₁.applyProposalDropped keep group else f₁
    let acc := inferredFoldShort fuel keep (force.any (·.startsWith "head-")) compare debugNode repeats observe
      counting located layer checkOrder ⟨f₂, given, [], none, 0, 0⟩
    (acc.lines, (match acc.failed with
      | some reason => .error (print reason)
      | none => .ok (acc.plans.dependencies group)), acc.dropped, acc.runs)
  else
    let r := f.passGroup fuel group compare debugNode repeats given observe counting located
    (r.1, r.2, 0, 0)

/-- The contracts the checks of a group's members read
(`SourceRequest.contractReads`), on the wire: reported with the group's
verdict. -/
def FilePlans.contractReads (f : FilePlans) (group : List Nat) : List Json :=
  f.plans.zipIdx.flatMap fun (p, j) =>
    if !group.contains j then [] else match p with
    | .ok p => p.parts.2.2.contractReads.map (·.toJson)
    | .error _ => []

/-- The plans with a false fact (`x - x ≤ -1` over slot 0) supplied at each
graph's start, the adversarial proposal of `--force-proposals start-facts`: the
pass's entry check refuses it. -/
def FilePlans.withFalseStartFact (f : FilePlans) : FilePlans :=
  let fact : HeapKnowledge.Candidate :=
    .index { fact := .linear (.le [(HeapKnowledge.Term.value 0, 1), (HeapKnowledge.Term.value 0, -1)] (-1)) }
  { f with plans := f.plans.map fun p => p.map (FunctionPlan.mapRequest fun r =>
      { r with candidates := (r.start, [fact]) :: r.candidates }) }

namespace PassUnit

/-- Mode 8's preparation of the planned file (`verifyUnitsFile`): its given
head facts, with `infer` beside the proposals inference recorded, then the
false start fact where `--force-proposals` names `start-facts`. -/
def preparedMode8 (force : List String) (givenLines : Std.HashMap String Json) (infer : Bool) (f : FilePlans) :
    FilePlans :=
  if force.contains "start-facts" then (f.withHeadFacts givenLines false infer).withFalseStartFact
  else f.withHeadFacts givenLines false infer

end PassUnit

end Verification.SourceClaimJson
