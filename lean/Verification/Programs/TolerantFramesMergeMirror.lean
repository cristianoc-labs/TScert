module

public import Verification.Programs.TolerantFramesMerge

@[expose] public section

/-! # Tolerant frames: the merge in parts

`SinglePass.mergeState` is one `do` block. This module states it as the
composition of its parts, each a function of what it reads, so that each
part's theorem is about a term of manageable size: the slots' names and each
predecessor's renaming (`mergeSlots`), each predecessor's facts restated at
the fresh names (`mergeVariants`), the facts every predecessor holds
(`mergeCommon`, `mergeMeet`), the names renamed away (`mergeRenamedAway`), the
facts each predecessor states beyond them (`mergeDiffs`), the weakest bounds
(`mergeBounds`), the entailed bounds (`mergeEntailed`), the guarded joins
(`mergeGuarded`), the fresh names (`mergeFresh`) and the implications
(`mergeImplies`). `mergeState_state` and `mergeState_implies` state that the
merge's result is that composition, by unfolding. -/
namespace Verification.TolerantFrames
open Verification Footprints HeapObservations
open Verification.SinglePass (Atom Store State)
open ProgramTyping PositiveGraphs

section Mirror
variable {ι : Type} [DecidableEq ι] [Hashable ι]

/-- The merge's names: a slot whose predecessors' names agree keeps the
name; a slot whose names differ takes the fresh name of their vector
(`phis`), drawn from `fresh` the first time the vector is met, each
predecessor renaming its name there to it. The result: the next fresh name,
the names, each predecessor's renaming and the vectors' fresh names. -/
def mergeSlots (preds : List State) (width fresh : Nat) :
    Nat × Array Nat × List (Std.HashMap Nat (List Nat)) × Std.HashMap (List Nat) Nat := Id.run do
  let mut fresh := fresh
  let arrs := preds.map (·.names.toArray)
  let mut names : Array Nat := Array.mkEmpty width
  let mut renames : List (Std.HashMap Nat (List Nat)) := arrs.map fun _ => {}
  let mut phis : Std.HashMap (List Nat) Nat := {}
  for i in List.range width do
    let ns := arrs.map (·.getD i 0)
    let n0 := ns.headD 0
    if ns.all (· == n0) then names := names.push n0
    else match phis.get? ns with
      | some φ => names := names.push φ
      | none =>
        names := names.push fresh
        phis := phis.insert ns fresh
        renames := (renames.zip ns).map fun (m, x) => m.insert x (fresh :: m.getD x [])
        fresh := fresh + 1
  return (fresh, names, renames, phis)

/-- Each predecessor's facts about the names it renames, restated at the
fresh names (`Atom.renameEach`), and its equalities (`mergeEqual`). -/
def mergeVariants (preds : List State) (names : Array Nat) (renames : List (Std.HashMap Nat (List Nat))) :
    List (Std.HashSet Atom) :=
  (preds.zip renames).map fun ((st : State), (m : Std.HashMap Nat (List Nat))) =>
    let equal := mergeEqual st names m
    let about := m.fold (fun (acc : List Atom) x _ => st.store.about x ++ acc) []
    (about.foldl (fun (acc : Std.HashSet Atom) a => acc.insertMany (Atom.renameEach m a)) {}).insertMany equal

/-- The first predecessor's store less each fact another lacks
(`Store.diff`). -/
def mergeCommon (preds : List State) : Store := Id.run do
  let s := preds.headD { names := [] }
  let mut met := s.store
  for q in preds.tail do
    for a in (SinglePass.timedKind "merge diff" fun _ => Store.diff met q.store).1 do met := met.remove a
  return met

/-- The restated facts every predecessor states, added. -/
def mergeMeet (met : Store) (variants : List (Std.HashSet Atom)) : Store :=
  let firstV := variants.headD {}
  SinglePass.timedKind "meet" fun _ => firstV.fold (fun (acc : Store) a =>
    if variants.tail.all (·.contains a) then acc.add a else acc) met

/-- The names a predecessor renames that no slot of the merge holds. -/
def mergeRenamedAway (live : Std.HashSet Nat) (renames : List (Std.HashMap Nat (List Nat))) : List Nat :=
  (CertificateProducer.keepFirst {} (renames.flatMap fun (m : Std.HashMap Nat (List Nat)) =>
    m.fold (fun acc x _ => if live.contains x then acc else x :: acc) [])).2.toList

/-- What each predecessor states beyond the met store `met0`: its facts the
met store lacks over names it does not rename, and its restatements the met
store lacks. -/
def mergeDiffs (live : Std.HashSet Nat) (preds : List State) (renames : List (Std.HashMap Nat (List Nat)))
    (variants : List (Std.HashSet Atom)) (met0 : Store) : List (List Atom) :=
  ((preds.zip renames).zip variants).map
    fun (((st : State), (m : Std.HashMap Nat (List Nat))), (v : Std.HashSet Atom)) =>
      ((SinglePass.timedKind "merge diff" fun _ => Store.diff met0 st.store).2.filter fun a =>
        !a.names.any fun x => m.contains x && !live.contains x) ++
        v.fold (fun acc a => if met0.live.contains a.canon then acc else a :: acc) []

/-- One predecessor's linear bounds by form and condition, the strongest of
each. -/
def boundsOf (d : List Atom) : Std.HashMap (Linear.Form HeapKnowledge.Term × Option Nat × Bool) Int :=
  d.foldl (fun acc a => match a with
    | .index ⟨.linear (.le F d), c, neg⟩ =>
      let F := Linear.normalize F
      acc.insert (F, c, neg) (match acc.get? (F, c, neg) with | some d' => min d d' | none => d)
    | _ => acc) {}

/-- One form's bound every predecessor states, at the weakest of their
bounds, added. -/
def weakestStep (bs : List (Std.HashMap (Linear.Form HeapKnowledge.Term × Option Nat × Bool) Int))
    (acc : Store) (key : Linear.Form HeapKnowledge.Term × Option Nat × Bool) (d : Int) : Store := Id.run do
  let mut weakest := d
  for b in bs do
    match b.get? key with
    | some d' => weakest := max weakest d'
    | none => return acc
  let (F, c, neg) := key
  return acc.add (.index ⟨.linear (.le F weakest), c, neg⟩)

/-- The weakest bounds every predecessor states, added to `met`. -/
def mergeBounds (diffs : List (List Atom)) (met : Store) : Store :=
  match diffs.map boundsOf with
  | b0 :: bs => b0.fold (weakestStep bs) met
  | [] => met

/-- Each predecessor's state at the merge's names. -/
def mergeViews (mergedNames : List Nat) (diffs : List (List Atom)) (met0 : Store) : List State :=
  diffs.map fun d => { names := mergedNames, store := d.foldl Store.add met0 }

/-- The linear bounds over the merge's names one predecessor states and
every predecessor's view holds or entails. -/
def mergeEntailed (live : Std.HashSet Nat) (diffs : List (List Atom)) (views : List State) (met : Store) : Store :=
  SinglePass.timedKind "meet entailed" fun _ => Id.run do
    let mut acc := met
    let mut seen : Std.HashSet Atom := {}
    for a in SinglePass.mergeEntailedCandidates live diffs views do
      if let .index ⟨.linear F, none, neg⟩ := a then
        if !seen.contains a && a.names.all live.contains && !acc.holds a then
          seen := seen.insert a
          if views.all fun (qs : State) => SinglePass.entailLinearView qs F neg then
            acc := acc.add a
    return acc

/-- The guarded facts a join keeps, at slots. -/
def mergeGuarded (width : Nat) (mergedNames : List Nat) (live : Std.HashSet Nat)
    (renames : List (Std.HashMap Nat (List Nat))) (met0 met : Store) (diffs : List (List Atom))
    (views : List State) : List HeapKnowledge.IndexAtom :=
  let tags : List HeapKnowledge.GuardTag := [.null, .undef, .tru, .fls]
  let tagged := diffs.flatMap fun d => d.filterMap fun a => match a with
    | .value f => if f.contents != {} && tags.any (fun g => HeapKnowledge.onlyTag f.contents g) then some f.slot else none
    | _ => none
  let seeds := (diffs.flatMap fun d => d.flatMap fun a => match a with
    | .index ⟨.guarded .., _, _⟩ | .index ⟨.spineApart .., _, _⟩ | .index ⟨.atIndex .., _, _⟩
    | .index ⟨.every .., _, _⟩ | .index ⟨.apart .., _, _⟩ | .link _ => a.names
    | _ => [])
  let seeds := if tagged.isEmpty then seeds else seeds ++ tagged ++
    (diffs.flatMap fun d => d.flatMap fun a => match a with
      | .index _ => a.names
      | _ => if a.names.any tagged.contains then a.names else [])
  let seedSlots := (CertificateProducer.keepFirst {} (seeds.filterMap mergedNames.idxOf?)).2.toList
  let projections := if seedSlots.isEmpty then [] else views.map fun ps => (SinglePass.materialize ps width seedSlots false).1
  let guarded0 : List HeapKnowledge.IndexAtom := if seedSlots.isEmpty then [] else Id.run do
    let common := (SinglePass.materialize { names := mergedNames, store := met0 } width seedSlots false).1
    let flat := projections.map fun (p : HeapKnowledge.Knowledge) =>
      { p with indices := p.indices.filter fun a => match a.fact with | .either _ _ => false | _ => true }
    let lowered := flat.map fun (p : HeapKnowledge.Knowledge) =>
      if p.indices.any (fun a => match a.fact with | .guarded _ (_ :: _) _ _ => true | _ => false) then
        let pSet : Std.HashSet HeapKnowledge.IndexAtom := Std.HashSet.ofList p.indices
        { p with indices := p.indices ++ ((HeapKnowledge.lowerGuards p.links p.indices).filter (!pSet.contains ·)) }
      else p
    let joined := SinglePass.timedKind "meet guarded" fun _ => CertificateProducer.joinGuarded lowered common
    let tagged := SinglePass.timedKind "meet tagged" fun _ =>
      let taggedSlots := tagged.filterMap mergedNames.idxOf?
      let projTags := flat.map HeapKnowledge.GuardTagTable.ofKnowledge
      let projAliases := projections.map (fun p => HeapLinks.aliasesMap p.links)
      let nullishPos := ((projections.zip projAliases).flatMap fun (o, amO) => o.values.flatMap fun f =>
        if f.contents == {} then [] else
        let cls := HeapLinks.aliasesOf amO f.slot
        if !cls.any taggedSlots.contains then [] else
        (tags.filter fun g => HeapKnowledge.onlyTag f.contents g).flatMap fun g =>
          cls.map (·, g)).eraseDups.filter fun (z, g) =>
            !projTags.all (fun tg => tg.check z [] g)
      let nullish := (nullishPos ++ nullishPos.filterMap fun (z, g) =>
        if (g == .null || g == .undef) && projTags.any (fun tg => tg.check z [] g.complement) then
          some (z, g.complement)
        else none).eraseDups
      if nullish.isEmpty then [] else
      let commonSet : Std.HashSet HeapKnowledge.IndexAtom := common.indices.foldl (·.insert ·) {}
      let projAll := (projections.zip projTags).zip projAliases
      let wantPairs := projections.length ≥ 3 || projections.any fun p =>
        p.indices.any fun a => match a.fact with
          | .guarded _ [] _ (.guarded _ [] _ B) => HeapKnowledge.impossibleFact B
          | _ => false
      let singleIndexCands := projAll.flatMap fun ((p, tagsP), amP) => p.indices.flatMap fun a =>
        if a.cond.isSome || commonSet.contains a then [] else match a.fact with
        | .either .. => []
        | .guarded s [] t B =>
            if HeapKnowledge.impossibleFact B then [] else
            let cls := HeapLinks.aliasesOf amP s
            nullish.filterMap fun (z, g) =>
              if cls.contains z then
                if !g.isPositive || g == t.complement then none
                else if t == g then
                  let c : HeapKnowledge.IndexAtom := { fact := .guarded z [] t B }
                  if commonSet.contains c then none else some c
                else match B with
                  | .guarded s' [] t' _ =>
                    if (HeapLinks.aliasesOf amP s').contains z && t' == g then some a else none
                  | .guarded .. => none
                  | _ =>
                    let c : HeapKnowledge.IndexAtom := { fact := .guarded z [] g (.guarded s [] t B) }
                    if commonSet.contains c then none else some c
              else match B with
                | .guarded .. => none
                | _ =>
                  if tagsP.check z [] g then none
                  else
                    let c : HeapKnowledge.IndexAtom := { fact := .guarded z [] g (.guarded s [] t B) }
                    if commonSet.contains c then none else some c
        | .guarded .. => []
        | F =>
            nullish.filterMap fun (z, g) =>
              if tagsP.check z [] g then none
              else
                let c : HeapKnowledge.IndexAtom := { fact := .guarded z [] g F }
                if commonSet.contains c then none else some c
      let linkCands := projAll.flatMap fun ((p, tagsP), amP) => p.links.flatMap fun l =>
        if l.alias || l.optional then [] else match l.field with
        | .str f =>
          let cls := HeapLinks.aliasesOf amP l.value
          nullish.filterMap fun (z, g) =>
            if g.isPositive && cls.contains z && !tagsP.check z [] g then
              let c : HeapKnowledge.IndexAtom := { fact := .guarded z [] g (.fieldRead z l.cell f) }
              if commonSet.contains c then none else some c
            else none
        | .sym _ => []
      let singleCands := (CertificateProducer.keepFirst {} (singleIndexCands ++ linkCands)).2.toList
      let keptSingle := CertificateProducer.filterTaggedFast flat projTags singleCands false
      if !wantPairs then keptSingle else
      let keptSingleSet : Std.HashSet HeapKnowledge.IndexAtom := keptSingle.foldl (·.insert ·) commonSet
      let pairRaw := projAll.flatMap fun ((p, tagsP), _) => p.indices.flatMap fun a =>
        if a.cond.isSome || commonSet.contains a then [] else match a.fact with
        | F@(.element ..) | F@(.linear ..) =>
            nullishPos.flatMap fun (z1, g1) =>
              if tagsP.check z1 [] g1 || keptSingleSet.contains { fact := .guarded z1 [] g1 F } then []
              else nullishPos.filterMap fun (z2, g2) =>
                if z1 < z2 && !tagsP.check z2 [] g2 && !keptSingleSet.contains { fact := .guarded z2 [] g2 F } then
                  let c : HeapKnowledge.IndexAtom := { fact := .guarded z1 [] g1 (.guarded z2 [] g2 F) }
                  if commonSet.contains c then none else some c
                else none
        | _ => []
      let pairCands := (CertificateProducer.keepFirst {} pairRaw).2.toList
      keptSingle ++ CertificateProducer.filterTaggedFast flat projTags pairCands false
    return joined ++ tagged
  let phiNames : Std.HashSet Nat := renames.foldl (fun acc m =>
    m.fold (fun acc _ φs => φs.foldl (·.insert ·) acc) acc) {}
  let disjoined : List HeapKnowledge.IndexAtom := SinglePass.timedKind "meet disjoined" fun _ =>
    let disjNameCands := SinglePass.mergeDisjCandidates live phiNames met diffs views
    if disjNameCands.isEmpty then [] else
    let candidates := (CertificateProducer.keepFirst {} (disjNameCands.filterMap fun a => match (Atom.index a).rename mergedNames.idxOf? with
      | some (.index x) => some x
      | _ => none)).2.toList
    if candidates.isEmpty then [] else
    let slots := (candidates.flatMap (·.fact.slots)).eraseDups
    let (withAt, plain) := candidates.partition (·.fact.hasAtIndex)
    let viewsK := if !seedSlots.isEmpty && slots.all seedSlots.contains then projections
      else views.map fun ps => (SinglePass.materialize ps width slots false).1
    let keptPlain := if plain.isEmpty then [] else
      let plainSet : Std.HashSet HeapKnowledge.IndexAtom := Std.HashSet.ofList plain
      let plainViews := viewsK.map fun p =>
        { p with indices := p.indices.filter fun x =>
          plainSet.contains x || match x.fact with | .either _ _ => false | _ => true }
      CertificateProducer.filterAllFast plainViews plain false
    let keptAt := if withAt.isEmpty then [] else
      let atViews := viewsK.map fun p =>
        { p with indices := p.indices.filter fun x =>
          withAt.contains x || match x.fact with | .either _ _ => x.fact.hasAtIndex | _ => true }
      CertificateProducer.filterAllFast atViews withAt true
    keptPlain ++ keptAt
  guarded0 ++ disjoined

/-- The guarded facts, renamed from slots to the merge's names, added. -/
def mergeAddGuarded (mergedNames : List Nat) (guarded : List HeapKnowledge.IndexAtom) (met : Store) : Store :=
  guarded.foldl (fun (acc : Store) x => match (Atom.index x).rename (mergedNames[·]?) with
    | some a => acc.add a
    | none => acc) met

/-- A name holds a fresh spine where every predecessor's does: each
predecessor's fresh names with their renames, intersected. -/
def mergeFresh (preds : List State) (renames : List (Std.HashMap Nat (List Nat))) : List Nat :=
  let freshLists := (preds.zip renames).map fun ((st : State), (m : Std.HashMap Nat (List Nat))) =>
    st.fresh.flatMap fun x => x :: m.getD x []
  match freshLists with
  | f0 :: fs => f0.filter fun x => fs.all (·.contains x)
  | [] => []

/-- The implications the merge establishes, at its names. -/
def mergeImplies (G : NormalGraph ι) (context : List (Ty ι))
    (edgesIn : List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping))
    (mergedNames : List Nat) : List (PromiseCalls.Implication ι) :=
  let width := context.length
  let some_ := edgesIn.any (fun (_, xs, _) => !xs.isEmpty) || Id.run do
    let some (Γ0, _, m0) := edgesIn.head? | return false
    for t in List.range width do
      let A0 := Γ0[PointClaims.slot m0 t]?
      let differs := edgesIn.any fun (Γ, _, m) => match Γ[PointClaims.slot m t]?, A0 with
        | some A, some B => !SinglePass.same A B
        | _, _ => true
      if differs && edgesIn.any (fun (Γ, _, m) => (Γ[PointClaims.slot m t]?).any (BranchRefinement.impossible G · (.boolean true))) then
        return true
    return false
  if !some_ then [] else
    let joinedImpl := SinglePass.timedKind "meet implications" fun _ =>
      CertificateProducer.meetImplications G edgesIn width context
    -- Each kept where every incoming edge establishes it
    -- (`PromiseCalls.impliesCheck`, as an edge into a target carries it).
    let joinedImpl := SinglePass.timedKind "meet implications checked" fun _ => joinedImpl.filter fun x =>
      edgesIn.all fun (Γ, xs, m) => PromiseCalls.impliesCheck G Γ xs m [x]
    (CertificateProducer.keepFirst {} (joinedImpl.filterMap fun (x : PromiseCalls.Implication ι) => do
      pure (⟨← mergedNames[x.test]?, ← mergedNames[x.target]?, x.type⟩ : PromiseCalls.Implication ι))).2.toList

/-- The merge's met store before its joins: the common facts, the restated
facts every predecessor states, the names renamed away dropped. -/
def mergeMet0 (preds : List State) (names : Array Nat) (renames : List (Std.HashMap Nat (List Nat))) : Store :=
  (mergeMeet (mergeCommon preds) (mergeVariants preds names renames)).drop
    (mergeRenamedAway (Std.HashSet.ofList names.toList) renames)

/-- The merge's store, from its parts. -/
def mergeStore (preds : List State) (width : Nat) (names : Array Nat) (renames : List (Std.HashMap Nat (List Nat))) :
    Store :=
  let live := Std.HashSet.ofList names.toList
  let variants := mergeVariants preds names renames
  let met0 := mergeMet0 preds names renames
  let diffs := mergeDiffs live preds renames variants met0
  let views := mergeViews names.toList diffs met0
  let met := mergeEntailed live diffs views (SinglePass.mergeSep diffs (mergeBounds diffs met0))
  mergeAddGuarded names.toList (mergeGuarded width names.toList live renames met0 met diffs views) met

/-- **The merge's state is the composition of its parts**, by unfolding. -/
theorem mergeState_state (G : NormalGraph ι) (context : List (Ty ι)) (preds : List State)
    (edgesIn : List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)) (fresh : Nat) :
    (SinglePass.mergeState G context preds edgesIn fresh).state =
      { names := (mergeSlots preds context.length fresh).2.1.toList,
        store := mergeStore preds context.length (mergeSlots preds context.length fresh).2.1
          (mergeSlots preds context.length fresh).2.2.1,
        fresh := mergeFresh preds (mergeSlots preds context.length fresh).2.2.1 } := rfl

/-- The merge's implications, by unfolding. -/
theorem mergeState_implies (G : NormalGraph ι) (context : List (Ty ι)) (preds : List State)
    (edgesIn : List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)) (fresh : Nat) :
    (SinglePass.mergeState G context preds edgesIn fresh).implies =
      mergeImplies G context edgesIn (mergeSlots preds context.length fresh).2.1.toList := rfl

/-- The merge's next fresh name, by unfolding. -/
theorem mergeState_fresh (G : NormalGraph ι) (context : List (Ty ι)) (preds : List State)
    (edgesIn : List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping)) (fresh : Nat) :
    (SinglePass.mergeState G context preds edgesIn fresh).fresh = (mergeSlots preds context.length fresh).1 := rfl

end Mirror

end Verification.TolerantFrames
