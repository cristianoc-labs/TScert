module

public import Verification.Source.Lowering.State

public section

/-! # Nodes that do nothing, left out

A lowered graph's node that does nothing is left out of the graph its
lowering returns, each edge into it going where its own edge goes: a check
of a slot at the slot's own type, whose value is discarded; a copy of a slot
at the slot's own type, the edge out of it reading the slot itself; a `nul`
whose value is discarded. The slots keep their values (a binding never
changes), so every edge reads the value the left-out node would have given.
A statement entry, a node stating an assertion or candidates, and the graph's
entry stay. -/
namespace Verification.SourceElaboration
open ControlFlow CertificateProducer RequestJson
open EquationGraphs (Tree)

/-- Which nodes the lowering leaves out. -/
structure Compaction where
  /-- A slot's check at its own type, its value discarded. -/
  checks : Bool := true
  /-- A slot's copy at its own type. -/
  copies : Bool := true
  /-- A `nul` whose value is discarded. -/
  discards : Bool := true

/-- The slot of the source context target slot `k` reads, through a mapping
(none: the same slot). -/
private def through (m : Option (Array Nat)) (k : Nat) : Nat :=
  match m with
  | none => k
  | some slots => slots.getD k 0

/-- How an edge into a left-out node continues: the node's own edge, with
the incoming mapping composed. `none` where the node is kept. -/
private def passOn (P : Array Node) (claims : Array (PointClaim Tree)) (c : Compaction) (pinned : Std.HashSet Nat)
    (l : Nat) : Option (Target × (Option (List Nat) → Option (List Nat))) := do
  if pinned.contains l then none
  let n ← P[l]?
  let claim ← claims[l]?
  if n.handler.isSome then none
  match n.expression, n.continuation with
  | .var i, .effect t =>
    if c.checks && claim.context[i]? == some claim.type then
      some (t, fun m1 => let a1 := m1.map List.toArray; let a2 := t.mapping.map List.toArray
        some ((List.range (match t.mapping with
        | some s => s.length
        | none => claim.context.length)).map fun k => through a1 (through a2 k)))
    else none
  | .nul, .effect t =>
    if c.discards then
      some (t, fun m1 => let a1 := m1.map List.toArray; let a2 := t.mapping.map List.toArray
        some ((List.range (match t.mapping with
        | some s => s.length
        | none => claim.context.length)).map fun k => through a1 (through a2 k)))
    else none
  | .var i, .bind t =>
    if c.copies && claim.context[i]? == some claim.type then
      some (t, fun m1 => let a1 := m1.map List.toArray; let a2 := t.mapping.map List.toArray
        some ((List.range (match t.mapping with
        | some s => s.length
        | none => claim.context.length + 1)).map fun k =>
          let s := through a2 k
          through a1 (if s == 0 then i else s - 1)))
    else none
  | _, _ => none

/-- The entries of `xs` at the labels kept. -/
private def keepAt {α : Type} (gone : Array Bool) (xs : List α) : List α :=
  (xs.zipIdx.filter fun (_, l) => !gone.getD l false).map (·.1)

/-- The program without the nodes that do nothing, its claims, source map,
assertions, candidates and statement entries renumbered, and the new label
of each kept node. -/
def compactGraph (c : Compaction) (program : List Node) (claims : List (PointClaim Tree))
    (sourceMap : List (Option SourceMapEntry)) (assertions : List (Nat × HeapKnowledge.Knowledge))
    (candidates : List (Nat × List HeapKnowledge.Candidate)) (cuts : List Nat) (entry : Nat) :
    List Node × List (PointClaim Tree) × List (Option SourceMapEntry) × List (Nat × HeapKnowledge.Knowledge) ×
      List (Nat × List HeapKnowledge.Candidate) × List Nat × (Nat → Nat) := Id.run do
  let P := program.toArray
  let C := claims.toArray
  let pinned : Std.HashSet Nat := ((entry :: cuts) ++ assertions.map (·.1) ++ candidates.map (·.1)).foldl
    (·.insert ·) {}
  -- For each left-out node, where its edge ends past left-out nodes, and the
  -- slot of the node's context each slot there reads: computed once each.
  let mut final : Array (Option (Nat × Array Nat)) := Array.replicate P.size none
  let mut gone : Array Bool := Array.replicate P.size false
  for l0 in [0:P.size] do
    if (passOn P C c pinned l0).isNone || (final[l0]!).isSome then continue
    -- The chain of left-out nodes from `l0`, at most as many as there are nodes.
    let mut chain : Array (Nat × Array Nat) := #[]
    let mut inChain : Std.HashSet Nat := {}
    let mut cur := l0
    let mut endsAt : Option (Nat × Array Nat) := none
    for _ in [0:P.size + 1] do
      match final[cur]! with
      | some r => endsAt := some r; break
      | none =>
        match passOn P C c pinned cur with
        | some (t, compose) =>
          if inChain.contains cur then break
          inChain := inChain.insert cur
          chain := chain.push (cur, ((compose none).getD []).toArray)
          cur := t.label
        | none => endsAt := some (cur, #[]); break
    match endsAt with
    | none => pure ()  -- a cycle of left-out nodes: they stay
    | some (f, M0) =>
      -- `M0` is empty where the chain ends at a kept node: its slots read
      -- the last left-out node's directly.
      let mut acc : Option (Array Nat) := if M0.isEmpty && (final[cur]!).isNone then none else some M0
      for (l, A) in chain.reverse do
        let M := match acc with
          | none => A
          | some M => M.map fun j => A.getD j 0
        final := final.set! l (some (f, M))
        gone := gone.set! l true
        acc := some M
  let resolve := fun (t : Target) => match final[t.label]?.join with
    | some (f, M) => let a1 := t.mapping.map List.toArray; (⟨f, some (M.toList.map fun j => through a1 j)⟩ : Target)
    | none => t
  let mut newLabel : Array Nat := Array.mkEmpty P.size
  let mut count := 0
  for l in [0:P.size] do
    newLabel := newLabel.push count
    if !gone[l]! then count := count + 1
  let relabel := fun (t : Target) => let r := resolve t; (⟨newLabel.getD r.label 0, r.mapping⟩ : Target)
  let fix : Continuation → Continuation
    | .ret => .ret
    | .bind t => .bind (relabel t)
    | .effect t => .effect (relabel t)
    | .branch y m => .branch (relabel y) (relabel m)
    | .branchBind y m => .branchBind (relabel y) (relabel m)
    | .tagBind tg y m => .tagBind tg (relabel y) (relabel m)
  let fixNode := fun (n : Node) => ({ n with continuation := fix n.continuation, handler := n.handler.map relabel } : Node)
  let program' := keepAt gone (program.map fixNode)
  let lab := fun l => newLabel.getD l 0
  return (program', keepAt gone claims, keepAt gone sourceMap, assertions.map fun (l, k) => (lab l, k),
    candidates.map fun (l, a) => (lab l, a), cuts.map lab, lab)

/-- Whether a slot descriptor names a synthetic expression temporary (`%eval@...%`). -/
private def isTempDescriptor (d : Descriptor) : Bool :=
  d.name.startsWith "%eval@"

mutual
/-- Free slot indices read by a term below `d` binders (exhaustive over `Tm`). -/
private def tmMentioned (d : Nat) : Tm → List Nat
  | .var i => if i ≥ d then [i - d] else []
  | .invoke f r args => tmMentioned d f ++ tmMentioned d r ++ tmMentionedList d args
  | .construct f args => tmMentioned d f ++ tmMentionedList d args
  | .letE a b => tmMentioned d a ++ tmMentioned (d + 1) b
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ | .arr _ | .viewSpine _ _ _ => []
  | .objAt _ call _ => callMentioned d call
  | .makeAt call _ inits => callMentioned d call ++ tmMentionedList d inits
  | .readAt _ a | .test _ a | .lenOf a | .spread a | .throw a => tmMentioned d a
  | .indexAt a b | .writeAt _ a b | .arith _ a b | .elemAt a b | .merge _ a b | .makeKey a b =>
      tmMentioned d a ++ tmMentioned d b
  | .ite c t e => tmMentioned d c ++ tmMentioned d t ++ tmMentioned d e
  | .setElem a b c => tmMentioned d a ++ tmMentioned d b ++ tmMentioned d c
  | .arrLit inits => tmMentionedList d inits
  | .goto _ _ _ env dflt _ => tmMentionedList d env ++ tmMentioned d dflt
  | .frame _ _ t env dflt _ _ _ => tmMentioned d t ++ tmMentionedList d env ++ tmMentioned d dflt

private def tmMentionedList (d : Nat) : List Tm → List Nat
  | [] => []
  | a :: as => tmMentioned d a ++ tmMentionedList d as

private def callMentioned (d : Nat) : CallCode → List Nat
  | .absent | .view .. => []
  | .bound t r pre => tmMentioned d t ++ tmMentioned d r ++ tmMentionedList d pre
  | .graph _ _ _ _ caps _ _ _ => tmMentionedList d caps
end

/-- Look up an old slot in a dense old-to-new index array storing `newIdx + 1`
(`0` means absent, falling back to `dflt`). -/
private def renGetD (ren : Array Nat) (i dflt : Nat) : Nat :=
  let v := ren.getD i 0
  if v == 0 then dflt else v - 1

mutual
/-- Remap free slot indices in a term below `d` binders through `ren` (exhaustive over `Tm`). -/
private def tmRemap (d : Nat) (ren : Array Nat) : Tm → Tm
  | .var i => if i ≥ d then .var (d + renGetD ren (i - d) (i - d)) else .var i
  | .invoke f r args => .invoke (tmRemap d ren f) (tmRemap d ren r) (tmRemapList d ren args)
  | .construct f args => .construct (tmRemap d ren f) (tmRemapList d ren args)
  | .letE a b => .letE (tmRemap d ren a) (tmRemap (d + 1) ren b)
  | t@(.nul) | t@(.undef) | t@(.tru) | t@(.fls) | t@(.num _) | t@(.str _) | t@(.bigint _)
  | t@(.sym _) | t@(.arr _) | t@(.viewSpine _ _ _) => t
  | .objAt fs call id => .objAt fs (callRemap d ren call) id
  | .makeAt call ns inits => .makeAt (callRemap d ren call) ns (tmRemapList d ren inits)
  | .readAt fld a => .readAt fld (tmRemap d ren a)
  | .indexAt a b => .indexAt (tmRemap d ren a) (tmRemap d ren b)
  | .writeAt fld a b => .writeAt fld (tmRemap d ren a) (tmRemap d ren b)
  | .test k a => .test k (tmRemap d ren a)
  | .ite c t e => .ite (tmRemap d ren c) (tmRemap d ren t) (tmRemap d ren e)
  | .arith op a b => .arith op (tmRemap d ren a) (tmRemap d ren b)
  | .arrLit inits => .arrLit (tmRemapList d ren inits)
  | .elemAt a b => .elemAt (tmRemap d ren a) (tmRemap d ren b)
  | .setElem a b c => .setElem (tmRemap d ren a) (tmRemap d ren b) (tmRemap d ren c)
  | .lenOf a => .lenOf (tmRemap d ren a)
  | .spread a => .spread (tmRemap d ren a)
  | .throw a => .throw (tmRemap d ren a)
  | .merge drop a b => .merge drop (tmRemap d ren a) (tmRemap d ren b)
  | .makeKey a b => .makeKey (tmRemap d ren a) (tmRemap d ren b)
  | .goto es cs l env dflt comp => .goto es cs l (tmRemapList d ren env) (tmRemap d ren dflt) comp
  | .frame es cs t env dflt k h comp =>
      .frame es cs (tmRemap d ren t) (tmRemapList d ren env) (tmRemap d ren dflt) k h comp

private def tmRemapList (d : Nat) (ren : Array Nat) : List Tm → List Tm
  | [] => []
  | a :: as => tmRemap d ren a :: tmRemapList d ren as

private def callRemap (d : Nat) (ren : Array Nat) : CallCode → CallCode
  | c@(.absent) | c@(.view ..) => c
  | .bound t r pre => .bound (tmRemap d ren t) (tmRemap d ren r) (tmRemapList d ren pre)
  | .graph ar es cs st caps k rest comp => .graph ar es cs st (tmRemapList d ren caps) k rest comp
end

/-- Outgoing targets of a node, each paired with whether the edge pushes a
result (or thrown value) at slot 0 before applying its mapping. -/
private def nodeTargets (n : Node) : List (Target × Bool) :=
  let cont := match n.continuation with
    | .ret => []
    | .effect t => [(t, false)]
    | .bind t => [(t, true)]
    | .branch y m => [(y, false), (m, false)]
    | .branchBind y m => [(y, true), (m, true)]
    | .tagBind _ y m => [(y, true), (m, true)]
  match n.handler with
  | some h => cont ++ [(h, true)]
  | none => cont

private def ruleSlots : ProgramCertificates.Rule Tree → List Nat
  | .unionVar i | .lenView i => [i]
  | _ => []

mutual
/-- Free slot indices referenced by rule payloads (`.unionVar`, `.lenView`) in a `DirectProof.Plan`. -/
private def planRuleSlots (d : Nat) : DirectProof.Plan Tree → List Nat
  | .cast _ child => planRuleSlots d child
  | .rule _ .letE [a, b] => planRuleSlots d a ++ planRuleSlots (d + 1) b
  | .rule _ r children =>
    let own := (ruleSlots r).filterMap fun i => if i ≥ d then some (i - d) else none
    own ++ planRuleSlotsList d children

private def planRuleSlotsList (d : Nat) : List (DirectProof.Plan Tree) → List Nat
  | [] => []
  | p :: ps => planRuleSlots d p ++ planRuleSlotsList d ps
end

private def ruleRemap (d : Nat) (ren : Array Nat) :
    ProgramCertificates.Rule Tree → ProgramCertificates.Rule Tree
  | .unionVar i => .unionVar (if i ≥ d then d + renGetD ren (i - d) (i - d) else i)
  | .lenView i => .lenView (if i ≥ d then d + renGetD ren (i - d) (i - d) else i)
  | r => r

private def remapPlanCtx (d : Nat) (ks : Array Nat) (ctx : List (ProgramTyping.Ty Tree)) : List (ProgramTyping.Ty Tree) :=
  let tail := (ctx.drop d).toArray
  ctx.take d ++ ks.toList.filterMap (tail[·]?)

mutual
/-- Remap a `DirectProof.Plan` after dropping dead slots outside `d` local `.letE` binders. -/
private def planRemap (d : Nat) (ks : Array Nat) (ren : Array Nat) :
    DirectProof.Plan Tree → DirectProof.Plan Tree
  | .cast j child =>
    .cast ⟨remapPlanCtx d ks j.context, tmRemap d ren j.term, j.type⟩ (planRemap d ks ren child)
  | .rule j .letE [a, b] =>
    let j' : ProgramCertificates.Sequent Tree := ⟨remapPlanCtx d ks j.context, tmRemap d ren j.term, j.type⟩
    .rule j' .letE [planRemap d ks ren a, planRemap (d + 1) ks ren b]
  | .rule j r children =>
    let j' : ProgramCertificates.Sequent Tree := ⟨remapPlanCtx d ks j.context, tmRemap d ren j.term, j.type⟩
    .rule j' (ruleRemap d ren r) (planRemapList d ks ren children)

private def planRemapList (d : Nat) (ks : Array Nat) (ren : Array Nat) :
    List (DirectProof.Plan Tree) → List (DirectProof.Plan Tree)
  | [] => []
  | p :: ps => planRemap d ks ren p :: planRemapList d ks ren ps
end

/-- Precomputed inverse of an explicit edge mapping `arr : Array Nat`, storing
for each source slot `s` an intrusive linked list of target slots `k` with
`arr[k] = s` (`head[s]` is the first `k`, `next[k]` the next, `arr.size` is
the sentinel), together with the source slots that map to two or more targets. -/
private structure EdgeInv where
  head : Array Nat
  next : Array Nat
  dupSrcs : Array Nat

private def buildEdgeInv (arr : Array Nat) : EdgeInv := Id.run do
  let m := arr.size
  if m == 0 then return ⟨#[], #[], #[]⟩
  let mut maxSrc := 0
  for s in arr do
    if s > maxSrc then maxSrc := s
  let mut head := Array.replicate (maxSrc + 1) m
  let mut next := Array.replicate m m
  let mut dupSrcs : Array Nat := #[]
  for h : k in [:m] do
    let s := arr[k]
    let prev := head[s]!
    if prev < m && next[prev]! == m then
      dupSrcs := dupSrcs.push s
    next := next.set! k prev
    head := head.set! s k
  return ⟨head, next, dupSrcs⟩

/-- Target slots reading `src` through an edge mapping (`none`: identity up to
`w`; `some inv`: the precomputed inverse of the explicit mapping). -/
private def targetSlotsInv (w : Nat) (inv? : Option EdgeInv) (src : Nat) : Array Nat :=
  match inv? with
  | none => if src < w then #[src] else #[]
  | some inv => Id.run do
    let m := inv.next.size
    let mut k := inv.head.getD src m
    let mut out : Array Nat := #[]
    while k < m do
      out := out.push k
      k := inv.next[k]!
    return out

/-- Drop dead synthetic expression temporaries (`%eval@...%`) from each
unpinned node's context via backward liveness over the CFG, keeping every user
binding, pinned node (`entry`, `cuts`, `assertions`, `candidates`), `readAt`
link-parent chain while its child slot is live, and live temporary intact, and
remapping any recorded `DirectProof.Plan` entries to the compacted contexts. -/
def pruneDeadSlots (program : List Node) (claims : List (PointClaim Tree)) (source : CodeSource) (entry : Nat)
    (graphPlans : List (Nat × DirectProof.Plan Tree) := []) :
    List Node × List (PointClaim Tree) × CodeSource × List (DirectProof.Plan Tree) := Id.run do
  let P := program.toArray
  let C := claims.toArray
  let SM := source.sourceMap.toArray
  let n := P.size
  if hCS : C.size != n then return (program, claims, source, graphPlans.map Prod.snd) else
  if hSMS : SM.size != n then return (program, claims, source, graphPlans.map Prod.snd) else
  have hC : C.size = n := by simpa using hCS
  have hSM : SM.size = n := by simpa using hSMS
  let pinned : Std.HashSet Nat := ((entry :: source.cuts) ++ source.assertions.map (·.1) ++
    source.candidates.map (·.1)).foldl (·.insert ·) {}
  -- For each node, record which slots are synthetic temporaries and which are
  -- unconditionally kept (pinned nodes keep every slot; unpinned nodes keep
  -- every non-temporary slot).
  let mut isTemp : Array (Array Bool) := Array.mkEmpty n
  let mut fixedKeep : Array (Array Nat) := Array.mkEmpty n
  let mut liveTemp : Array (Array Bool) := Array.mkEmpty n
  let mut work : Array (Nat × Nat) := #[]
  let mut hasAnyTemp := false
  for h : l in [:n] do
    have hlC : l < C.size := hC.symm ▸ h.2.1
    have hlSM : l < SM.size := hSM.symm ▸ h.2.1
    let w := C[l].context.length
    let sm? := SM[l]
    match pinned.contains l, sm? with
    | false, some sm =>
      if hlen : sm.context.length == w then
        let ctx := sm.context.toArray
        have hctx : ctx.size = w := by simpa [ctx] using hlen
        let mut temps : Array Bool := Array.mkEmpty w
        let mut fixed : Array Nat := #[]
        for hi : i in [:w] do
          have hictx : i < ctx.size := hctx.symm ▸ hi.2.1
          if isTempDescriptor ctx[i] then
            temps := temps.push true
            hasAnyTemp := true
          else
            temps := temps.push false
            fixed := fixed.push i
        let mut initLive : Array Bool := Array.replicate w false
        for s in tmMentioned 0 P[l].expression do
          if hs : s < temps.size then
            if temps[s] && !initLive[s]! then
              initLive := initLive.set! s true
              work := work.push (l, s)
        isTemp := isTemp.push temps
        fixedKeep := fixedKeep.push fixed
        liveTemp := liveTemp.push initLive
      else
        isTemp := isTemp.push (Array.replicate w false)
        fixedKeep := fixedKeep.push ((List.range w).toArray)
        liveTemp := liveTemp.push (Array.replicate w false)
    | _, _ =>
      isTemp := isTemp.push (Array.replicate w false)
      fixedKeep := fixedKeep.push ((List.range w).toArray)
      liveTemp := liveTemp.push (Array.replicate w false)
  if !hasAnyTemp then return (program, claims, source, graphPlans.map Prod.snd)
  -- Keep any temporary slot referenced by a recorded `DirectProof.Plan`'s rule payload.
  for (l, plan) in graphPlans do
    if l < n then
      let temps := isTemp[l]!
      for s in planRuleSlots 0 plan do
        if s < temps.size && temps[s]! && !liveTemp[l]![s]! then
          liveTemp := liveTemp.modify l (·.set! s true)
          work := work.push (l, s)
  -- Pre-convert each outgoing target's mapping to an array for O(1) lookup,
  -- and build predecessor adjacency once for backward passes.
  let targetArrs : Array (Array (Nat × Option (Array Nat) × Bool)) := P.map fun node =>
    ((nodeTargets node).map fun (t, pushes) => (t.label, t.mapping.map List.toArray, pushes)).toArray
  let mut preds : Array (List (Nat × Option (Array Nat) × Bool)) := Array.replicate n []
  for l in [0:n] do
    for (tl, m?, pushes) in targetArrs[l]! do
      if tl < n then
        preds := preds.modify tl ((l, m?, pushes) :: ·)
  -- Track `readAt` link-parent pairs `(child, parent)` forward across edges so
  -- that dropping an intermediate field-read temporary never severs a multi-hop
  -- field-read link chain while its child slot is still live. Also track slot
  -- aliases (e.g. a copy of a temp introduced before a read and dropped by the
  -- read's outgoing mapping) restricted to slots that can reach a `.readAt`
  -- receiver, so `readAt _ (var o)` links its result to any surviving alias of
  -- `o` without propagating aliases across unrelated slots. Skip entirely when
  -- the graph contains no `readAt`.
  let hasReadAt := P.any fun nd => match nd.expression with | .readAt _ (.var _) => true | _ => false
  let mut parentsOf : Array (Std.HashMap Nat (List Nat)) := if hasReadAt then Array.replicate n {} else #[]
  if hasReadAt then
    -- Backward reachability from `(l, o)` at every `.readAt _ (.var o)` node:
    -- an alias pair `(tl, a, b)` can contribute to `aliasMap[l].getD o []` only
    -- when `a` traces forward through edge mappings to some `.readAt` receiver.
    let mut reachesRead : Array (Std.HashSet Nat) := Array.replicate n {}
    let mut rwork : Array (Nat × Nat) := #[]
    for h : l in [:n] do
      if let Tm.readAt _ (.var o) := P[l].expression then
        if o < isTemp[l]!.size && !reachesRead[l]!.contains o then
          reachesRead := reachesRead.modify l (·.insert o)
          rwork := rwork.push (l, o)
    let mut ri := 0
    while ri < rwork.size do
      let (tl, k) := rwork[ri]!
      ri := ri + 1
      for (l, m?, pushes) in preds[tl]! do
        let src? : Option Nat := match m? with
          | none => some k
          | some arr => arr[k]?
        if let some src := src? then
          let w := isTemp[l]!.size
          let s? : Option Nat := if pushes then
            if src > 0 && src - 1 < w then some (src - 1) else none
          else
            if src < w then some src else none
          if let some s := s? then
            if !reachesRead[l]!.contains s then
              reachesRead := reachesRead.modify l (·.insert s)
              rwork := rwork.push (l, s)
    -- Lazily precompute inverse edge maps per node (`O(W)` once per queried
    -- edge, `O(1)` lookup per target slot).
    let mut edgeInvs : Array (Option (Array (Option EdgeInv))) := Array.replicate n none
    let getNodeInvs := fun (ei : Array (Option (Array (Option EdgeInv)))) (l : Nat) =>
      match ei[l]! with
      | some invs => (ei, invs)
      | none =>
        let edges := targetArrs[l]!
        let invs : Array (Option EdgeInv) := edges.map fun (e : Nat × Option (Array Nat) × Bool) => e.2.1.map buildEdgeInv
        (ei.set! l (some invs), invs)
    let mut aliasPairs : Array (Std.HashSet (Nat × Nat)) := Array.replicate n {}
    let mut aliasMap : Array (Std.HashMap Nat (List Nat)) := Array.replicate n {}
    let mut awork : Array (Nat × Nat × Nat) := #[]
    let addAlias := fun (ap : Array (Std.HashSet (Nat × Nat))) (am : Array (Std.HashMap Nat (List Nat)))
        (aw : Array (Nat × Nat × Nat)) (tl a b : Nat) =>
      let tTemps := isTemp[tl]!
      if a != b && a < tTemps.size && b < tTemps.size && (tTemps[a]! || tTemps[b]!) &&
          reachesRead[tl]!.contains a then
        if ap[tl]!.contains (a, b) then (ap, am, aw)
        else
          (ap.modify tl (·.insert (a, b)),
           am.modify tl (fun m => m.insert a (b :: m.getD a [])),
           aw.push (tl, a, b))
      else (ap, am, aw)
    for h : l in [:n] do
      let edges := targetArrs[l]!
      let needDup := edges.any fun e => e.1 < n && e.2.1.isSome && !reachesRead[e.1]!.isEmpty
      let isVar := match P[l].expression with | Tm.var _ => true | _ => false
      let needVar := isVar && edges.any fun e => e.2.2 && e.1 < n && !reachesRead[e.1]!.isEmpty
      if needDup || needVar then
        let (ei', invs) := getNodeInvs edgeInvs l
        edgeInvs := ei'
        for hei : ei in [:edges.size] do
          let (tl, _, pushes) := edges[ei]
          if tl < n && !reachesRead[tl]!.isEmpty then
            let inv? := invs[ei]!
            if let some inv := inv? then
              let m := inv.next.size
              let rSet := reachesRead[tl]!
              for s in inv.dupSrcs do
                let mut allKs : Array Nat := #[]
                let mut reachKs : Array Nat := #[]
                let mut k := inv.head.getD s m
                while k < m do
                  allKs := allKs.push k
                  if rSet.contains k then reachKs := reachKs.push k
                  k := inv.next[k]!
                for p in reachKs do
                  for k2 in allKs do
                    if p != k2 then
                      let (ap', am', aw') := addAlias aliasPairs aliasMap awork tl p k2
                      aliasPairs := ap'; aliasMap := am'; awork := aw'
            if pushes then
              if let Tm.var i := P[l].expression then
                let tw := isTemp[tl]!.size
                let rSet := reachesRead[tl]!
                let ks1 := targetSlotsInv tw inv? 0
                let ks2 := targetSlotsInv tw inv? (i + 1)
                for k1 in ks1 do
                  let r1 := rSet.contains k1
                  for k2 in ks2 do
                    if r1 then
                      let (ap', am', aw') := addAlias aliasPairs aliasMap awork tl k1 k2
                      aliasPairs := ap'; aliasMap := am'; awork := aw'
                    if rSet.contains k2 then
                      let (ap', am', aw') := addAlias aliasPairs aliasMap awork tl k2 k1
                      aliasPairs := ap'; aliasMap := am'; awork := aw'
    let mut ai := 0
    while ai < awork.size do
      let (u, a, b) := awork[ai]!
      ai := ai + 1
      let edges := targetArrs[u]!
      if edges.any fun e => e.1 < n && !reachesRead[e.1]!.isEmpty then
        let (ei', invs) := getNodeInvs edgeInvs u
        edgeInvs := ei'
        for hei : ei in [:edges.size] do
          let (tl, _, pushes) := edges[ei]
          if tl < n && !reachesRead[tl]!.isEmpty then
            let tw := isTemp[tl]!.size
            let inv? := invs[ei]!
            let srcA := if pushes then a + 1 else a
            let srcB := if pushes then b + 1 else b
            let rSet := reachesRead[tl]!
            for a' in targetSlotsInv tw inv? srcA do
              if rSet.contains a' then
                for b' in targetSlotsInv tw inv? srcB do
                  let (ap', am', aw') := addAlias aliasPairs aliasMap awork tl a' b'
                  aliasPairs := ap'; aliasMap := am'; awork := aw'
    let mut linkPairs : Array (Std.HashSet (Nat × Nat)) := Array.replicate n {}
    let mut lwork : Array (Nat × Nat × Nat) := #[]
    for h : l in [:n] do
      if let Tm.readAt _ (.var o) := P[l].expression then
        let origParents := o :: aliasMap[l]!.getD o []
        let edges := targetArrs[l]!
        if edges.any fun e => e.2.2 && e.1 < n then
          let (ei', invs) := getNodeInvs edgeInvs l
          edgeInvs := ei'
          for hei : ei in [:edges.size] do
            let (tl, _, pushes) := edges[ei]
            if pushes && tl < n then
              let tTemps := isTemp[tl]!
              let tw := tTemps.size
              let inv? := invs[ei]!
              let children := targetSlotsInv tw inv? 0
              if !children.isEmpty then
                let mut parents : Array Nat := #[]
                for op in origParents do
                  for kp in targetSlotsInv tw inv? (op + 1) do
                    if kp < tw && tTemps[kp]! then parents := parents.push kp
                if !parents.isEmpty then
                  for kc in children do
                    for kp in parents do
                      if kc != kp && !linkPairs[tl]!.contains (kc, kp) then
                        linkPairs := linkPairs.modify tl (·.insert (kc, kp))
                        parentsOf := parentsOf.modify tl (fun pm => pm.insert kc (kp :: pm.getD kc []))
                        lwork := lwork.push (tl, kc, kp)
    let mut li := 0
    while li < lwork.size do
      let (u, kc, kp) := lwork[li]!
      li := li + 1
      let edges := targetArrs[u]!
      if !edges.isEmpty then
        let (ei', invs) := getNodeInvs edgeInvs u
        edgeInvs := ei'
        for hei : ei in [:edges.size] do
          let (tl, _, pushes) := edges[ei]
          if tl < n then
            let tTemps := isTemp[tl]!
            let tw := tTemps.size
            let inv? := invs[ei]!
            let srcC := if pushes then kc + 1 else kc
            let srcP := if pushes then kp + 1 else kp
            let children := targetSlotsInv tw inv? srcC
            if !children.isEmpty then
              for kp' in targetSlotsInv tw inv? srcP do
                if kp' < tw && tTemps[kp']! then
                  for kc' in children do
                    if kc' != kp' && !linkPairs[tl]!.contains (kc', kp') then
                      linkPairs := linkPairs.modify tl (·.insert (kc', kp'))
                      parentsOf := parentsOf.modify tl (fun pm => pm.insert kc' (kp' :: pm.getD kc' []))
                      lwork := lwork.push (tl, kc', kp')
  -- Seed liveTemp once from fixedKeep of targets and from link-parents of
  -- fixedKeep slots.
  for l in [0:n] do
    let temps := isTemp[l]!
    let w := temps.size
    if hasReadAt then
      let pm := parentsOf[l]!
      for k in fixedKeep[l]! do
        for kp in pm.getD k [] do
          if kp < w && !liveTemp[l]![kp]! then
            liveTemp := liveTemp.modify l (·.set! kp true)
            work := work.push (l, kp)
    for (tl, m?, pushes) in targetArrs[l]! do
      if tl < n then
        for k in fixedKeep[tl]! do
          let src := through m? k
          let s? : Option Nat := if pushes then
            if src > 0 && src - 1 < w && temps[src - 1]! then some (src - 1) else none
          else
            if src < w && temps[src]! then some src else none
          if let some s := s? then
            if !liveTemp[l]![s]! then
              liveTemp := liveTemp.modify l (·.set! s true)
              work := work.push (l, s)
  -- Worklist of (node, liveTempSlot): each live (node, slot) pair is propagated at most once.
  let mut wi := 0
  while wi < work.size do
    let (tl, k) := work[wi]!
    wi := wi + 1
    -- Keep any link-parent temporary of `k` live at `tl`.
    if hasReadAt then
      let tw := liveTemp[tl]!.size
      for kp in parentsOf[tl]!.getD k [] do
        if kp < tw && !liveTemp[tl]![kp]! then
          liveTemp := liveTemp.modify tl (·.set! kp true)
          work := work.push (tl, kp)
    for (l, m?, pushes) in preds[tl]! do
      let temps := isTemp[l]!
      let w := temps.size
      let src := through m? k
      let s? : Option Nat := if pushes then
        if src > 0 && src - 1 < w && temps[src - 1]! then some (src - 1) else none
      else
        if src < w && temps[src]! then some src else none
      if let some s := s? then
        if !liveTemp[l]![s]! then
          liveTemp := liveTemp.modify l (·.set! s true)
          work := work.push (l, s)
  -- Build each node's kept slot array and dense old->new index map (`newIdx + 1`,
  -- empty when no slot is dropped at that node).
  let mut kept : Array (Array Nat) := Array.mkEmpty n
  let mut ren : Array (Array Nat) := Array.mkEmpty n
  let mut anyDropped := false
  for h : l in [:n] do
    have hlC : l < C.size := hC.symm ▸ h.2.1
    let w := C[l].context.length
    let temps := isTemp[l]!
    let lt := liveTemp[l]!
    let mut ks : Array Nat := Array.mkEmpty w
    for i in [0:w] do
      if !temps.getD i false || lt.getD i false then
        ks := ks.push i
    if ks.size < w then
      anyDropped := true
      let mut mp : Array Nat := Array.replicate w 0
      for hidx : idx in [:ks.size] do
        mp := mp.set! ks[idx] (idx + 1)
      ren := ren.push mp
    else
      ren := ren.push #[]
    kept := kept.push ks
  if !anyDropped then return (program, claims, source, graphPlans.map Prod.snd)
  -- Rewrite nodes, claims, and sourceMap.
  let rewriteTarget := fun (l : Nat) (pushes : Bool) (t : Target) => Id.run do
    if t.label >= n then return t
    let m? := t.mapping.map List.toArray
    let ks := kept[t.label]!
    let r := ren[l]!
    let srcW := isTemp[l]!.size
    let mapSrc := fun (s : Nat) =>
      if r.isEmpty then (if s < srcW then s else 0) else renGetD r s 0
    let expectedWidth := if pushes then kept[l]!.size + 1 else kept[l]!.size
    let mut isIdentity := ks.size == expectedWidth
    let mut newMapArr : Array Nat := Array.mkEmpty ks.size
    for hidx : idx in [:ks.size] do
      let k := ks[idx]
      let src := through m? k
      let mapped :=
        if pushes then
          if src == 0 then 0 else mapSrc (src - 1) + 1
        else mapSrc src
      if mapped != idx then isIdentity := false
      newMapArr := newMapArr.push mapped
    return ({ label := t.label, mapping := if isIdentity then none else some newMapArr.toList } : Target)
  let mut newProg : Array Node := Array.mkEmpty n
  let mut newClaims : Array (PointClaim Tree) := Array.mkEmpty n
  let mut newSM : Array (Option SourceMapEntry) := Array.mkEmpty n
  for h : l in [:n] do
    have hlC : l < C.size := hC.symm ▸ h.2.1
    have hlSM : l < SM.size := hSM.symm ▸ h.2.1
    let node := P[l]
    let cl := C[l]
    let r := ren[l]!
    let ks := kept[l]!
    let expr := if ks.size < cl.context.length then tmRemap 0 r node.expression else node.expression
    let cont := match node.continuation with
      | .ret => .ret
      | .effect t => .effect (rewriteTarget l false t)
      | .bind t => .bind (rewriteTarget l true t)
      | .branch y m => .branch (rewriteTarget l false y) (rewriteTarget l false m)
      | .branchBind y m => .branchBind (rewriteTarget l true y) (rewriteTarget l true m)
      | .tagBind tg y m => .tagBind tg (rewriteTarget l true y) (rewriteTarget l true m)
    let hdl := node.handler.map (rewriteTarget l true)
    newProg := newProg.push { expression := expr, continuation := cont, handler := hdl }
    if ks.size < cl.context.length then
      let ctxArr := cl.context.toArray
      newClaims := newClaims.push { cl with context := ks.toList.filterMap (ctxArr[·]?) }
      newSM := newSM.push (SM[l].map fun sm =>
        let smArr := sm.context.toArray
        { sm with context := ks.toList.filterMap (smArr[·]?) })
    else
      newClaims := newClaims.push cl
      newSM := newSM.push SM[l]
  let remappedPlans := graphPlans.map fun (l, plan) =>
    if hl : l < n then
      let ks := kept[l]!
      have hlC : l < C.size := hC.symm ▸ hl
      if ks.size < C[l].context.length then planRemap 0 ks ren[l]! plan else plan
    else plan
  let remappedPolyCallArgs := source.polyCallArgs.map fun (l, args) =>
    if l < n then
      let r := ren[l]!
      if r.isEmpty then (l, args)
      else (l, args.map (PolyCallArg.remap fun i => renGetD r i i))
    else (l, args)
  return (newProg.toList, newClaims.toList,
    { source with sourceMap := newSM.toList, polyCallArgs := remappedPolyCallArgs }, remappedPlans)

/-- The nodes the lowering leaves out (each kind its own step of the work). -/
def compaction : Compaction := ⟨true, true, true⟩

/-- A lowered graph with its source account, without the nodes that do
nothing and without dead synthetic expression temporaries, its entry's new
label, and its `DirectProof.Plan` entries remapped to the compacted contexts. -/
def compactLowered (program : List Node) (claims : List (PointClaim Tree)) (source : CodeSource) (entry : Nat)
    (graphPlans : List (Nat × DirectProof.Plan Tree) := []) :
    List Node × List (PointClaim Tree) × CodeSource × Nat × List (DirectProof.Plan Tree) :=
  let (p, c, sm, a, ca, cu, lab) := compactGraph compaction program claims source.sourceMap source.assertions
    source.candidates source.cuts entry
  let entry' := lab entry
  let plans' := graphPlans.map fun (l, plan) => (lab l, plan)
  let pca' := source.polyCallArgs.map fun (l, args) => (lab l, args)
  let (p, c, src, remapped) := pruneDeadSlots p c ⟨sm, a, ca, cu, pca'⟩ entry' plans'
  (p, c, src, entry', remapped)

end Verification.SourceElaboration
