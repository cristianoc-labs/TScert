module

public import Verification.Source.Claims.Json
public import Verification.Source.Claims.TypeComparison
public import Verification.Source.Claims.HeadInference
public import Verification.Source.Claims.RegionInference
public import Verification.Source.Claims.InterfaceRows
public import Verification.Source.Claims.HeadDiagnosis
public import Verification.Source.Claims.PassProposals

public section

/-! The claims-free front of the single pass (mode 8): a file's units
lowered from its fragment alone. The store holds the fragment's declarations
and annotations; each function's signature is its declaration's, at the
footprint it writes (`Modifies<…>`, else the ordinary effect); every
expression's and statement entry's type, and every `let`'s storage contract,
is the walk's (`Synthesis.retypeUnit`); the execution points are the flow
graphs' (`SourceFlow.pointId`); an import is read at its declared type, at
the footprint its module's units establish where the fragment resolves it
to one (`fragmentPlansWithModules`). The loop heads' facts are the given
file's (`FilePlans.passGroup`). -/
namespace Verification.SourceClaimJson
open Lean ProgramTyping SourceElaboration
open EquationGraphs (Tree)

/-- The generic closures a source tree creates, as their trees, outer first. -/
partial def genericLambdas : Json → List Json
  | .arr xs => xs.toList.flatMap genericLambdas
  | .obj kvs =>
    let j := Json.obj kvs
    let here := if (j.getObjValAs? String "k").toOption == some "lambda" &&
        ((j.getObjVal? "typeParams").toOption.bind (·.getArr?.toOption)).any (!·.isEmpty) then [j] else []
    here ++ kvs.toList.flatMap fun (_, v) => genericLambdas v
  | _ => []

/-- Whether an annotation contains a quantified callable. Inferred scheme
results leave nested scheme comparison to its existing source-signature
obligation (ClosureSetup.lean:258). -/
partial def nestedSchemeAnnotation : Json → Bool
  | .arr xs => xs.any nestedSchemeAnnotation
  | .obj kvs => (Json.obj kvs).getObjValD "k" == toJson "scheme" ||
      kvs.toList.any (fun (_, v) => nestedSchemeAnnotation v)
  | _ => false

/-- **A generic closure's scheme claim from its annotations** (mode 8): its
binders its own, each bound its written one (an earlier binder by name); its
receiver its written `this` (an arrow's, every value); its parameters and
result as written or proposed by the body walk, a defaulted parameter with `undefined`, an array rest its
element (`ClosureSetup.lambdaSetup`'s own signature); its effect the one it
writes, else, for an expression body that, with its defaults, calls nothing
(`Synthesis.mayCall`),
keeping values and spines and bounding its throws, else the ordinary effect;
the walk checks its body's effect within it (`Synthesis.walkLambda`). The
scheme row and the binders its body reads as rigid rows are then
`Scheme.closureRows`'s, as for a producer's scheme claim
(claims.ml:546-564). A guard, an async closure, a resolution-qualified binder or a rest of no array is claimed at
no scheme. -/
def writtenSchemes (force : List String := []) : ClosureSchemes := fun T body => do
  let action : Compiler (List (Expression Tree)) := do
    let mut out : List (Expression Tree) := []
    for j in genericLambdas body do
      let .ok (e@(.lambda pos receiver tps params defaults rest result guard stated async _ body)) := Fragment.decodeExpr j
        | continue
      if guard.isSome || async || tps.any (·.resolution.isSome) then continue
      if result.isNone && params.any (fun (_, ty) => nestedSchemeAnnotation ty) then continue
      let part (j : Json) : Compiler (Option (Ty Tree)) :=
        tryCatch (some <$> lower (Fragment.callableType j)) fun _ => pure none
      let names := tps.map (·.name)
      let bs ← tps.mapM (fun p => do
          match p.bound with
          | none => pure (some none)
          | some b => match ← part b with
            | some [l] =>
              match EquationStore.placeholderName (← table) l with
              | some m => pure (if names.contains m then some (some (ClaimType.param m)) else some (some (.labels [l])))
              | none => pure (some (some (.labels [l])))
            | some B => pure (some (some (.labels B)))
            | none => pure none)
      let some bounds := bs.mapM id | continue
      let fixed := if rest then params.dropLast else params
      let qs ← fixed.zipIdx.mapM fun ((_, ty), i) => do
        let A ← part ty
        pure (A.map fun A => if defaults.any (·.1 == i) then Synthesis.norm (A ++ [LabelStore.Labels.undef]) else A)
      let some ps := qs.mapM id | continue
      let G := SourceTypes.graph (← table)
      if result.isNone && ps.any (fun A => A.any (fun l => (G.schemes l).isSome)) then continue
      let restEl ← match rest, params.getLast? with
        | true, some (_, ty) => match Fragment.arrayElement ty (readonly := true) with
          | some el => pure (some (← part el))
          | none => pure (some none)
        | _, _ => pure none
      if restEl == some none then continue
      -- An unwritten result is the body's, as in expression_closures.ml:
      -- 266-272. This preliminary walk supplies only a proposal; the
      -- scheme introduction checks the body again at its rigid rows.
      let R ← match result with
        | some ret => part ret
        | none => tryCatch (do
          let (A, _) ← (Synthesis.walkLambda {} e none).run {}
          let some A := A | pure none
          let G := SourceTypes.graph (← table)
          pure ((ProgramTyping.callSigs G A).head?.map (·.result))) fun _ => pure none
      let some R := R | continue
      let recv ← match receiver with
        | some (annot, _) => part annot
        | none => pure (some [← lower (SourceTypes.use .source)])
      let some recv := recv | continue
      -- (`--force-proposals schemes`, and `literals`: keeping both, bounding its throws, the
      -- adversarial proposal)
      let effect := if force.contains "schemes" || force.contains "literals" then
          CallEffects.Effect.ofClosed ⟨.keep, .keep, .keep⟩ true else
        (stated.map (·.effect)).getD (match body with
        | .block .. => .ordinary
        | x => if Synthesis.mayCall x || defaults.any (Synthesis.mayCall ·.2) then .ordinary
          else CallEffects.Effect.ofClosed ⟨.keep, .keep, .keep⟩ true)
      let binders := (tps.zip bounds).map fun (p, b) =>
        ({ name := p.name, bound := b, resolution := none } : ResolutionWire.Binder (ClaimType Tree))
      let claim : ClaimType Tree :=
        .scheme binders (.labels recv) (ps.map .labels) (restEl.join.map .labels) (.labels R) effect
      out := out ++ [({ point := "", pos := pos, type := claim } : Expression Tree)]
    return out
  let ((es, T), _) ← runCompiler T [] (do return (← action, ← table))
  return (T, es)

/-- A type the front states by none of its own: the annotation's, which the
claims-free retyping reads (`retypeFromFragment`). -/
private def annotated (what : String) : Json :=
  Json.mkObj [("unavailable", toJson s!"not handled: {what} without its annotation")]

/-- **The fragment's claims document**: each function's identity, its
parameters' names, and the footprint its declaration writes (`Modifies<…>`)
or a stand-in names, else the ordinary effect; its types left to its
annotations, its points to the walk. The type table holds the primitives
alone. -/
def fragmentClaims (ast : Json) (fileKey : String) (standIns : StandIns := {}) (force : List String := []) :
    Except String Json := do
  -- The functions' identities and written effects, their annotations as
  -- the source spells them.
  let bare := ast.setObjVal! "declarations" (Json.mkObj [("roots", Json.arr #[]),
    ("definitions", Json.arr #[]), ("values", Json.arr #[]), ("symbols", Json.arr #[]),
    ("applications", Json.arr #[])])
  let all ← Fragment.decodeAstWithParams bare
  let init ← Fragment.decodeInit ast
  let primitives : List (PositiveGraphs.GraphRow Nat) := [.clauses [.nul], .clauses [.boolLit true],
    .clauses [.boolLit false], .clauses [.undef]]
  let functions := all.map fun (f, _) =>
    let (footprint, onThrow, resultFootprint, returnAlias, fresh, freshRegion, freshObj, poly, preservesPublic) := match standIns.functions.find? (·.name == f.name), f.stated with
      | some s, _ => (s.footprint, s.onThrow, s.resultFootprint, s.returnAlias, s.fresh, s.freshRegion, s.freshObj, s.poly, s.preservesPublic)
      -- A statement with spine regions or closed `EffectSpec` proposes `top`,
      -- its own check certifying the statement.
      | none, some s => if s.regions.isEmpty && s.spec.isNone && f.effectParams.isEmpty then (s.closed, s.onThrow, Footprints.Closed.top, none, false, false, false, none, false)
          else (.top, false, .top, none, false, false, false, none, false)
      -- Forced (`callees`): a function without a written footprint at
      -- keep/keep; (`throws`) bounding its throws too.
      | none, none =>
        if force.contains "throws" then (⟨.keep, .keep, .keep⟩, true, .top, none, false, false, false, none, false)
        else if force.contains "callees" then (⟨.keep, .keep, .keep⟩, false, .top, none, false, false, false, none, false)
        else (.top, false, .top, none, false, false, false, none, false)
    Json.mkObj ([("name", toJson f.name), ("namePos", toJson f.namePos),
      ("params", Json.arr (f.params.map fun p => Json.mkObj [("name", toJson p.name),
        ("type", annotated "a parameter's type"), ("current", Json.null)]).toArray),
      ("result", annotated "a result type"), ("entries", Json.arr #[]), ("expressions", Json.arr #[]),
      ("contracts", Json.arr #[]),
      ("exits", toJson (EffectJson.classExits footprint onThrow returnAlias fresh freshRegion freshObj)),
      ("resultExits", toJson (EffectJson.classExits resultFootprint false))] ++
      (match poly with | some pe => [("poly", EffectCodec.polyEffectJ pe)] | none => []) ++
      (if preservesPublic then [("preservesPublic", toJson true)] else []))
  let empty := Json.mkObj [("entries", Json.arr #[]), ("expressions", Json.arr #[]), ("contracts", Json.arr #[])]
  EffectCodec.document (Json.mkObj ([("file", toJson fileKey), ("sourceSha256", ast.getObjValD "sourceSha256"),
    ("types", toJson (primitives.map toJson)), ("functions", Json.arr functions.toArray),
    ("modules", Json.arr #[]), ("qualified", Json.arr #[])] ++
    (if init.isEmpty then [] else [("init", empty)])))

/-- A unit's flow graphs, its own and its nested closures', and their
entry prologues' sites (`prologueSites`). -/
def Front.flowGraphs (fr : Front) (f : Fragment.Fn) (init : Bool) :
    Except String (List SourceFlow.Graph × List (Span × List Span)) := do
  let owner := if init then (0, 0) else f.namePos
  let graph ← SourceFlow.build owner [] f.body
  let raw := if init then some (Json.mkObj [("body", (fr.ast.getObjVal? "init").toOption.getD (.arr #[]))])
    else fr.functionJsons.find? fun j =>
      (j.getObjValAs? String "name").toOption == some f.name &&
        (j.getObjValAs? Span "namePos").toOption == some f.namePos
  let nested ← match raw with
    | some j => SourceFlow.nestedGraphs j
    | none => pure []
  let prologues ← prologueSites (raw.getD .null)
  return (graph :: nested, prologues)

/-- The rules of the loop heads' proposals (`HeadInference.Rules`). -/
def headRules (force : List String) : HeadInference.Rules :=
  { counters := true, carried := true, falseCounters := force.contains "head-counters",
    falseCarried := force.contains "head-carried", falseSeparations := force.contains "head-separations",
    falsePaired := force.contains "head-paired", falseKinds := force.contains "head-kinds",
    falseArms := force.contains "head-arms", falseEnsures := force.contains "head-ensures",
    falseEntails := force.contains "head-entails", falseEvery := force.contains "head-every",
    falseExits := force.contains "head-exits", falseGuards := force.contains "head-guards",
    falseRestated := force.contains "head-restated", falseElements := force.contains "head-elements",
    falseCalled := force.contains "head-called", falseEliminated := force.contains "head-eliminated",
    falseLinks := force.contains "head-links" }

/-- The names of a statement list's early bindings (`Fragment.Binding.early`),
nested statements' included: a term rooted at one reads no initialized
binding (`termRoot`). -/
partial def earlyNames (ss : List Fragment.Stmt) : List String :=
  ss.flatMap fun
    | .constants _ bs | .mutables _ bs => (bs.filter (·.early)).map (·.name)
    | .ite _ _ t e => earlyNames t ++ earlyNames (e.getD [])
    | .loop _ _ b u _ => earlyNames b ++ earlyNames u
    | .block _ _ b | .forOf _ _ _ _ _ b => earlyNames b
    | .tryStmt _ b h f => earlyNames b ++ earlyNames ((h.map (·.2)).getD []) ++ earlyNames (f.getD [])
    | .closing _ c b => earlyNames c ++ earlyNames b
    | _ => []

/-- The kind of the `length` of a value of a type in claim form, its labels
read in the store `T`: a string's where each of its clauses but `null` and
`undefined` is a string, an array's where each holds an array spine, a typed
array's where each is a typed array's (`Clause.view`); a type in the
parser's form by its written type (`HeadInference.kindOfType`). -/
def lengthKindIn (T : EquationStore.State) (j : Json) : Option HeapKnowledge.Term.Kind :=
  match (Fragment.translate j).run T with
  | .error _ => HeadInference.kindOfType j
  | .ok (A, T) =>
    let field := fun (fs : List (Stored (List Tree))) (vs : List (PropKey × List Tree)) (k : PropKey) =>
      ((Stored.views fs).lookup k <|> vs.lookup k).isSome
    let kinds := (PositiveRules.expand (SourceTypes.graph T) A).filterMap fun c => match c with
      | .nul | .undef => none
      | .str | .strLit _ | .strIn _ => some (some HeapKnowledge.Term.Kind.strLength)
      | .refs fs _ vs .. =>
        some (if field fs vs SourceTypes.spineField then some .length else none)
      | .view .. => some (some .view)
      | _ => some none
    match kinds with
    | some k :: ks => if ks.all (· == some k) then some k else none
    | _ => none

/-- **A unit's claims from its fragment** (mode 8): the walk's types
(`retypeByWalk`) at each execution point (`SourceFlow.pointId`) of its flow
graphs, each point holding its node's sites' expressions and its statement
entry's bindings, where `checkPointSites` places a producer's; its
parameters' and result's types its annotations', each read where the
elaboration reads them. -/
def retypeFromFragment (force : List String := []) : Retype Synthesis.Walk := fun fr T f fc module scope cachedWalk => do
  let init := f.name.isEmpty
  let (schemes, generics) := fr.genericValues
  let (T, fc, completion, declarations, spanEntries, iteratorStartCurrents, exprsAt, reads) ← match cachedWalk with
    | some w => pure (Synthesis.retypeFromWalk T w fc "xec")
    | none => SinglePass.timedKind "lower: of elaborateSome, the walk" fun _ =>
        SinglePass.work "walk: retype" (fr.fnItem f) fun _ => Synthesis.retypeUnitWith T f fc (module.map (fun v => (v.1, moduleValueType v)) ++ schemes) generics "xec" force scope (initBinders := if init then fr.initBinders else []) (moduleCells := moduleCellNames module)
  let (graphs, prologues) ← fr.flowGraphs f init
  let owner := if init then (0, 0) else f.namePos
  let exprMap : Std.HashMap Span (SourceClaims.Candidate Tree) := fc.exprs.foldl (fun m (sp, c) => m.insert sp c) {}
  let envMap : Std.HashMap SourcePoint (List (String × SourceClaims.Candidate Tree)) :=
    fc.envs.foldl (fun m (pos, bs) => m.insert pos bs) {}
  -- A start several statements share (nested at one position): each node
  -- at its own statement's entry.
  let shared : Std.HashSet SourcePoint := Id.run do
    let mut seen : Std.HashSet SourcePoint := {}
    let mut twice : Std.HashSet SourcePoint := {}
    for (sp, _) in spanEntries.toList do
      if seen.contains sp.1 then twice := twice.insert sp.1 else seen := seen.insert sp.1
    return twice
  let currentMap : Std.HashMap SourcePoint (List (String × List (List PropKey × Ty Tree))) :=
    fc.entryCurrent.foldl (fun m (pos, cs) => m.insert pos cs) {}
  -- The loop heads' proposals (`HeadInference.proposals`), by each loop
  -- statement's start: the producer's door, its entry claims at the loop's
  -- execution point, each fact naming only bindings in scope at the head
  -- and initialized there (no early binding).
  let lengthKind := lengthKindIn T
  -- (each function's postcondition by its name, a call's facts)
  -- (an imported function's or another module value's, where no unit of
  -- the file names it: its signature's, `Effect.ensures`)
  let ensuresOf := fun (n : String) => match fr.units.find? (·.1.name == n) with
    | some (g, _, _) => g.ensures
    | none => match module.find? (·.1 == n) with
      | some v => match runCompiler T [] (moduleValueType v) with
        | .ok (A, r) => match PositiveRules.expand (SourceTypes.graph r.types) A with
          | [.arrs L _] => (L.find? (·.effect.promise.isNone)).map (·.effect.schema.normal.facts) |>.getD []
          | _ => []
        | .error _ => []
      | none => []
  let freshOf := fun (n : String) => match fr.units.find? (·.1.name == n) with
    | some (g, _, _) => g.stated.any (·.fresh) || (fr.d.functions.find? (·.name == n)).any (·.fresh)
    | none => match module.find? (·.1 == n) with
      | some v => match runCompiler T [] (moduleValueType v) with
        | .ok (A, r) => match PositiveRules.expand (SourceTypes.graph r.types) A with
          | [.arrs L _] => !L.isEmpty && L.all (·.effect.schema.normal.freshResult)
          | _ => false
        | .error _ => false
      | none => false
  let freshCallee := fun (sp : Span) => match exprMap.get? sp with
    | some (.ok A) => match PositiveRules.expand (SourceTypes.graph T) A with
      | [.arrs L _] | [.callable _ _ L _ _] => !L.isEmpty && L.all (·.effect.schema.normal.freshResult)
      | _ => false
    | _ => false
  let ensuresAt := fun (sp : Span) (arity : Nat) => match exprMap.get? sp with
    | some (.ok A) => match PositiveRules.expand (SourceTypes.graph T) A with
      | [.arrs L _] | [.callable _ _ L _ _] =>
        let matched := L.filter fun a => a.effect.promise.isNone && a.arguments.length == arity
        match matched with
        | [] => []
        | first :: rest => first.effect.schema.normal.facts.filter fun F =>
            rest.all fun a => a.effect.schema.normal.facts.contains F
      | _ => []
    | _ => []
  let heads : Std.HashMap SourcePoint (List HeadInference.Fact) :=
    (HeadInference.proposals
      { headRules force with
          kind := HeadInference.kindsOf f lengthKind
          arrays := HeadInference.arraysOf f lengthKind
          ensuresOf := ensuresOf
          ensuresAt := ensuresAt
          freshOf := freshOf
          freshCallee := freshCallee } f.body
      (if (headRules force).carried then HeadInference.entryOf f else [])).foldl (fun m (pos, fs) => m.insert pos fs) {}
  let early := (earlyNames f.body).eraseDups
  let headClaims (g : SourceFlow.Graph) (node : SourceFlow.Node) : List (SourcePoint × List HeadInference.Fact) :=
    let loopPos : Option SourcePoint := match node.action with
      | .branch (.loop pos ..) _ _ | .iteratorStep (.forOf pos ..) _ _ _ _ => some pos.1
      | _ => none
    match loopPos with
    | some pos =>
      if g.owner != owner then [] else
      -- (the parameters are the body's ambient bindings, in no node's scope)
      let inScope := fun (n : String) =>
        (node.scope.any (·.name == n) || f.params.any (·.name == n)) && !early.contains n
      -- (a spine separation names value bindings alone: no cell; and a
      -- binding it names whole, a value its type at the loop's entry makes
      -- an array, where the walk types it: no string, no null)
      let typed := (envMap.get? pos).getD []
      let holdsArray := fun (gs : List (String × List String × HeapKnowledge.GuardTag)) (n : String) =>
        match typed.lookup n with
        | some (.ok A) =>
          let field := fun (fs : List (Stored (List Tree))) (vs : List (PropKey × List Tree)) (k : PropKey) =>
            ((Stored.views fs).lookup k <|> vs.lookup k).isSome
          let guardedNull := gs.any fun (g, p, t) => g == n && p.isEmpty && t == .null
          let guardedUndef := gs.any fun (g, p, t) => g == n && p.isEmpty && t == .undef
          let cs := (PositiveRules.expand (SourceTypes.graph T) A).filter fun
            | .nul => !guardedNull
            | .undef => !guardedUndef
            | _ => true
          !cs.isEmpty && cs.all fun
            | .refs fs _ vs .. => field fs vs SourceTypes.spineField
            | .view .. => true
            | _ => false
        | _ => true
      let apartFits : HeadInference.Fact → Bool
        | .apart gs a pa b pb => (!pa.isEmpty || holdsArray gs a) && (!pb.isEmpty || holdsArray gs b)
        | _ => true
      -- (a read link names value bindings alone, no cell; for a field named
      -- `length`, skip when the receiver's type lowers `length` to a string,
      -- array-spine, or typed-array view length rather than a property read
      -- (`Lowering/Atoms.lean`: `.lenOf` / `lengthRead` emits no read link))
      let lengthLowered := fun (n : String) => match typed.lookup n with
        | some (.ok A) =>
          let field := fun (fs : List (Stored (List Tree))) (vs : List (PropKey × List Tree)) (k : PropKey) =>
            ((Stored.views fs).lookup k <|> vs.lookup k).isSome
          let cs := PositiveRules.expand (SourceTypes.graph T) A
          !cs.isEmpty && cs.all fun
            | .str | .strLit _ | .strIn _ | .view .. => true
            | .refs fs _ vs .. => field fs vs SourceTypes.spineField
            | _ => false
        | _ => false
      let linkFits : HeadInference.Fact → Bool
        | .readLink c _ f => f != "length" || !lengthLowered c
        | _ => true
      let fits := fun (F : HeadInference.Fact) => F.names.all inScope && match F with
        | .apart .. => F.names.all (fun n => !g.cells.any (·.name == n)) && apartFits F
        | .readLink .. => F.names.all (fun n => !g.cells.any (·.name == n)) && linkFits F
        | _ => true
      match (heads.get? pos).map (·.filter fits) with
      | some (fs@(_ :: _)) => [(node.source.1, fs)]
      | _ => []
    | none => []
  let sitesOf (g : SourceFlow.Graph) (node : SourceFlow.Node) (id : Nat) : List Span :=
    (actionSites node.action ++ (if id == g.entry then (prologues.lookup g.owner).getD [] else [])).eraseDups
  -- The spans that are sites of more than one statement (the parts a class's
  -- construction is lowered to share spans).
  let sharedSites : Std.HashSet Span := Id.run do
    let mut first : Std.HashMap Span Span := {}
    let mut out : Std.HashSet Span := {}
    for g in graphs do
      for (node, id) in g.nodes.toList.zipIdx do
        for sp in sitesOf g node id do
          match first.get? sp with
          | some src => if src != node.source then out := out.insert sp
          | none => first := first.insert sp node.source
    return out
  let points : List (String × SourceClaims.PointData Tree) := graphs.flatMap fun g => g.nodes.toList.zipIdx.map fun (node, id) =>
    let sites := sitesOf g node id
    -- The unit's completion holds the bindings where its body completes,
    -- each at the empty type where it never does.
    let own := if shared.contains node.source.1 then spanEntries.get? node.source else none
    let atEntry := match own with
      | some (vs, _) => vs.map fun (n, A) => (n, .ok A)
      | none => (envMap.get? node.source.1).getD []
    -- A statement of a finalizer's copy on a return's route: its entry
    -- in that copy.
    -- (a held return is `%return@p%`; a `for...of`'s `%return@p` is its
    -- iterator's `return` method)
    let route := (node.scope.find? fun d => d.name.startsWith "%return@" && d.name.endsWith "%").bind fun d =>
      declarations.get? (node.source.1, d.name)
    let declEntry := match node.action with
      | .declaration _ _ b _ => declarations.get? (node.source.1, b.name)
      | _ => none
    let bindings : List (String × SourceClaims.Candidate Tree) := if let some (vs, _) := route then
      vs.map fun (n, A) => (n, .ok A) else match node.action with
      | .finish => if g.owner != owner then atEntry else match completion with
        | some vs => vs.map fun (n, A) => (n, .ok A)
        | none => atEntry.map fun (n, _) => (n, .ok [])
      -- A declaration of a statement declaring several: the bindings before it.
      | .declaration _ _ _ _ => match declEntry with
        | some (vs, _) => vs.map fun (n, A) => (n, .ok A)
        | none => atEntry
      | _ => atEntry
    let facts := headClaims g node
    let row : SourceClaims.PointData Tree := {
      -- Each site's type as the walk records it; at a span sites of several
      -- statements share, as its own statement's walk records it.
      exprs := sites.filterMap fun sp =>
        ((if sharedSites.contains sp then exprsAt.get? (node.source, sp) else none) <|> exprMap.get? sp).map (sp, ·)
      envs := if bindings.isEmpty && (envMap.get? node.source.1).isNone then [] else [(node.source.1, bindings)]
      -- The member paths the walk narrowed there (their `current` contents).
      -- `iteratorStart` runs once before the `for...of` loop head, so it keeps
      -- the pre-loop narrowed paths; `iteratorStep` reads the loop-invariant
      -- ones, and a return-route finalizer copy reads its own currents.
      entryCurrent := match node.action with
        | .iteratorStart .. => match iteratorStartCurrents.get? node.source with
          | some cs => [(node.source.1, cs)]
          | none => []
        | _ => match route, own, currentMap.get? node.source.1 with
          | some (_, cs), _, _ | none, some (_, cs), _ | none, none, some cs =>
            if cs.isEmpty then [] else [(node.source.1, cs)]
          | none, none, none => []
      entryFacts := facts.map fun (pos, fs) => (pos, fs.filterMap HeadInference.Fact.claim)
      entrySpinesApart := facts.map fun (pos, fs) => (pos, fs.filterMap HeadInference.Fact.spinesClaim)
      entryEvery := facts.map fun (pos, fs) => (pos, fs.filterMap HeadInference.Fact.everyClaim)
      entryLinks := facts.map fun (pos, fs) => (pos, fs.filterMap HeadInference.Fact.linkClaim)
      entryElements := facts.map fun (pos, fs) => (pos, fs.filterMap HeadInference.Fact.elementClaim)
      entryFieldReads := facts.map fun (pos, fs) => (pos, fs.filterMap HeadInference.Fact.fieldReadClaim) }
    (SourceFlow.pointId g.owner id, row)
  -- Two graphs of one owner name a point once: its rows joined.
  let joined : Std.HashMap String (SourceClaims.PointData Tree) := points.foldl (fun m (id, row) =>
    match m.get? id with
    | some r => m.insert id { r with
        exprs := r.exprs ++ row.exprs.filter (fun (sp, _) => !r.exprs.any (·.1 == sp))
        envs := r.envs ++ row.envs.filter (fun (pos, _) => !r.envs.any (·.1 == pos))
        entryCurrent := r.entryCurrent ++ row.entryCurrent.filter (fun (pos, _) => !r.entryCurrent.any (·.1 == pos))
        entryFacts := r.entryFacts ++ row.entryFacts.filter (fun (pos, _) => !r.entryFacts.any (·.1 == pos))
        entrySpinesApart := r.entrySpinesApart ++
          row.entrySpinesApart.filter (fun (pos, _) => !r.entrySpinesApart.any (·.1 == pos))
        entryEvery := r.entryEvery ++
          row.entryEvery.filter (fun (pos, _) => !r.entryEvery.any (·.1 == pos))
        entryLinks := r.entryLinks ++
          row.entryLinks.filter (fun (pos, _) => !r.entryLinks.any (·.1 == pos))
        entryElements := r.entryElements ++
          row.entryElements.filter (fun (pos, _) => !r.entryElements.any (·.1 == pos))
        entryFieldReads := r.entryFieldReads ++
          row.entryFieldReads.filter (fun (pos, _) => !r.entryFieldReads.any (·.1 == pos)) }
    | none => m.insert id row) {}
  let points := (points.map (·.1)).eraseDups.filterMap fun id => (joined.get? id).map (id, ·)
  -- Its own footprint the one its callers read (`fragmentClaims`): written,
  -- a stand-in's or forced, which its own unit then establishes.
  -- A signature's interior replaces the claims at its body's execution
  -- points, the same overlay consumed by ClosureSetup.lambdaSetup.
  let arrowClaims := fc.arrowClaims.map fun (sp, rows) => (sp, rows.map fun row =>
    { row with points := points.map fun (id, point) => (id, {
        exprs := row.exprs.filter (fun (sp, _) => point.exprs.any (·.1 == sp))
        envs := row.envs.filter (fun (p, _) => point.envs.any (·.1 == p))
        entryCurrent := row.entryCurrent.filter (fun (p, _) => point.envs.any (·.1 == p)) }) })
  let fc := { fc with points, arrowClaims }
  if init then return (T, fc, reads)
  let action : Compiler ((List (String × SourceClaims.Candidate Tree) × SourceClaims.Candidate Tree) ×
      EquationStore.State) := do
    let params ← f.params.mapM fun p => do
      return (p.name, ← tryCatch (.ok <$> lower (Fragment.translate p.ty)) fun e =>
        pure (.error s!"not handled: the parameter '{p.name}''s annotation: {e}"))
    let ret ← tryCatch (do
        let ret ← match resultWithFootprint (← table) f.ret fc.resultFootprint with
          | .ok r => pure r
          | .error e => throw e
        .ok <$> lower (Fragment.translate ret)) fun e =>
      pure (.error s!"not handled: the result's annotation: {e}")
    return ((params, ret), ← table)
  let ((((params, ret), T), _)) ← runCompiler T [] action
  return (T, { fc with params, ret }, reads)

/-- **A unit's calls' type arguments from its walk** (mode 8): each call of a
generic module value at the type each binder takes there
(`Synthesis.Walk.instances`), a binder a resolution qualifies with the
certificate its type's form gives (`Synthesis.Walk.resolutions`). -/
def instancesFromWalk (force : List String := []) : Instances Synthesis.Walk := fun fr T f c module scope => do
  let calls := f.body.flatMap Fragment.Stmt.callees
  let used := fr.generics.filter fun g => calls.any (·.2.2.1 == g.name)
  let G := SourceTypes.graph T
  let hasSchemeRow := c.expressions.any fun e => match e.type with
    | .labels [l] => (G.schemes l).isSome
    | _ => false
  if used.isEmpty && !hasSchemeRow then return (T, c, none)
  let (schemes, generics) := fr.genericValues
  let init := f.name.isEmpty
  let (w, T) ← SinglePass.timedKind "lower: of elaborateSome, the walk" fun _ =>
    SinglePass.work "walk: instances" (fr.fnItem f) fun _ => Synthesis.walkUnit T f (module.map (fun v => (v.1, moduleValueType v)) ++ schemes) generics force scope
      (moduleCells := moduleCellNames module)
      (schemes := c.expressions.filterMap fun e => match e.type with
        | .labels A => some (e.pos, A)
        | _ => none)
      (initBinders := if init then fr.initBinders else [])
  let expressions := w.instances.filterMap fun (pos, θ) => do
    let (_, _, name, _) ← calls.find? (·.1 == pos)
    let g ← used.find? (·.name == name)
    -- Each binder but a resolution's observation and result, a qualified
    -- one with the certificate the walk checked.
    let hidden := g.resolution.flatMap (·.associated)
    let certificates := ((w.resolutions.find? (·.1 == pos)).map (·.2)).getD []
    let inst ← (g.binders.zipIdx.filter fun (_, i) => !hidden.contains i).mapM fun (n, _) => do
      let resolution := (certificates.lookup n).map fun c => ({ certificate := c } : ResolutionWire.Instance)
      return ({ name := n, type := .labels (← θ.lookup n), resolution } : Instantiation Tree)
    return ({ point := "", pos, type := .labels [], instantiate := some inst } : Expression Tree)
  return (T, { c with expressions := c.expressions ++ expressions }, some w)

/-- The front with its module constants and cells typed by the
initialization unit's walk: a constant at its initializer's computed type
with its annotation, a cell at its computed storage contract. -/
@[expose] def Front.withInitTypes (fr : Front) (force : List String := []) : Front := Id.run do
  if fr.init.isEmpty then return fr
  let some (f, _, some c) := fr.units.find? (·.2.2.isSome) | return fr
  let module := fr.moduleFunctions ++ fr.classSelves ++ fr.incomingConstants
  -- Its generic closures (a generic class's methods among them) claimed at
  -- the schemes their annotations state, as scheme rows, before the walk
  -- types the values holding them (`elaborateMember`'s order, the producer's
  -- claims.ml:546-564).
  let source := Json.mkObj [("body", (fr.ast.getObjVal? "init").toOption.getD (.arr #[]))]
  let atSchemes : Except String (EquationStore.State × Fragment.Fn × Function Tree) := do
    let closures := Scheme.genericClosures (source.getObjValD "body")
    if closures.isEmpty then return (fr.d.types, f, c)
    let (T, es) ← writtenSchemes force fr.d.types (source.getObjValD "body")
    let c := { c with expressions := c.expressions ++ es.filter fun e => !c.expressions.any (·.pos == e.pos) }
    let localCalls := (f.body.flatMap Fragment.Stmt.callees).filter fun call =>
      !fr.generics.any (·.name == call.2.2.1)
    let (T, c, scopes) ← Scheme.closureRows T [] closures localCalls c
    let source := Scheme.annotationAtScopes T scopes [] source
    let body ← Fragment.decodeInit (Json.mkObj [("init", source.getObjValD "body")])
    return (T, { f with body }, c)
  let (T0, f, c) := match atSchemes with
    | .ok r => r
    | .error _ => (fr.d.types, f, c)
  match retypeFromFragment force fr T0 f c.normalized module none none with
  | .error reason =>
    let failed := fun (v : ModuleValue Tree) => ((v.1, v.2.1, .error s!"not handled: the module initialization's walk: {reason}") : ModuleValue Tree)
    return { fr with moduleConstants := fr.moduleConstants.map failed }
  | .ok (T, ic, _) =>
    let typed : List (ModuleValue Tree) := fr.init.flatMap fun
      | .constants _ bs => (bs.filter fun b => !fr.classNames.contains b.name).map fun b =>
        (b.name, b.namePos, match ic.exprs.lookup b.init.span, b.annot with
          | some (.ok A), annot => .ok (.claimed (.ok A) annot)
          | _, some ty => .ok (.written ty)
          | some (.error m), none => .error s!"module constant '{b.name}': {m}"
          | none, none => .error s!"not handled: module constant '{b.name}': its initializer's type")
      | .mutables _ bs => (bs.filter (·.early)).map fun b =>
        (b.name, b.namePos, match ic.contracts.lookup (b.init.span, b.name) with
          | some C => .ok (.cell C)
          | none => .error s!"not handled: module cell '{b.name}': its storage contract")
      | _ => []
    return { fr with d := { fr.d with types := T }, moduleConstants := typed }

/-- The front with the functions the stand-ins name at their footprints:
their claims' and their slots', as `fragmentClaims` and `fileFront` state a
stand-in's. -/
def Front.withStandIns (fr : Front) (sis : List StandIn) : Front :=
  let d := { fr.d with functions := fr.d.functions.map fun c => match sis.find? (·.name == c.name) with
    | some s => { c with footprint := s.footprint, onThrow := s.onThrow, resultFootprint := s.resultFootprint, returnAlias := s.returnAlias, fresh := s.fresh, freshRegion := s.freshRegion, freshObj := s.freshObj, poly := s.poly, preservesPublic := s.preservesPublic }
    | none => c }
  let ordinary := fr.units.filterMap fun (f, tps, c) => if tps.isEmpty && c.isNone then some f else none
  let slots := ordinarySlots d ordinary (sis.map (·.name))
  let generics := fr.generics.map fun g => match g.withFootprint, sis.find? (·.name == g.name) with
    | some update, some s => { g with instantiate := update s.footprint s.onThrow s.fresh }
    | _, _ => g
  { fr with d, generics, moduleFunctions := fr.moduleFunctions.map fun v => ((slots.find? (·.1 == v.1)).getD v) }

/-- The claims document with the functions the stand-ins name at their
footprints, as `fragmentClaims` states a stand-in's. -/
def withStandIns (claims : Json) (sis : List StandIn) : Json :=
  claims.setObjVal! "functions" (Json.arr ((claims.getObjValAs? (Array Json) "functions").toOption.getD #[] |>.map fun j =>
    match sis.find? (some ·.name == (j.getObjValAs? String "name").toOption) with
    | some s =>
      let j1 := (j.setObjVal! "exits" (toJson (EffectJson.classExits s.footprint s.onThrow s.returnAlias s.fresh s.freshRegion s.freshObj))).setObjVal!
        "resultExits" (toJson (EffectJson.classExits s.resultFootprint false))
      let j2 := match s.poly with
        | some pe => j1.setObjVal! "poly" (EffectCodec.polyEffectJ pe)
        | none => j1
      if s.preservesPublic then j2.setObjVal! "preservesPublic" (toJson true) else j2
    | none => j))

/-- The front with each import that never returns read at the footprint
keeping values and spines: an import of one fixed signature whose declared
result is the empty type and that states no promise; an intrinsic is no
import. Its normal return
meets every footprint, having none; its throws stay unbounded. The reading
rests on the declared result alone, as every read of the import does. -/
def Front.withNeverImports (fr : Front) : Front := Id.run do
  let own := fr.units.map (·.1.name)
  let mut T := fr.d.types
  let mut out : List (ModuleValue Tree) := []
  for v in fr.moduleFunctions do
    let kept := out ++ [v]
    -- (an intrinsic, named `%…%`, keeps its reviewed contract)
    if own.contains v.1 || fr.qualifiedNames.contains v.1 || v.1.startsWith "%" ||
        v.1 == SourceElaboration.arrayPrototypeName then
      out := kept
      continue
    match runCompiler T [] (moduleValueType v) with
    | .ok (A, r) =>
      let T' := r.types
      match PositiveRules.expand (SourceTypes.graph T') A with
      | [.arrs [a] []] =>
        if a.effect.promise.isNone && (PositiveRules.expand (SourceTypes.graph T') a.result).isEmpty then
          match importedArrow T' A (QualifiedEffect.ofClosed ⟨.keep, .keep, .keep⟩ false .top) with
          | .ok J =>
            T := T'
            out := out ++ [(v.1, v.2.1, .ok (.written J))]
          | .error _ => out := kept
        else out := kept
      | _ => out := kept
    | .error _ => out := kept
  return { fr with d := { fr.d with types := T }, moduleFunctions := out }

/-- Whether a function's declaration states what a caller assumes beyond its
type and the ordinary effect: a postcondition or a guard's promise, which an
importer reads only at an entry its module establishes (`ordinaryImport`). -/
def Front.statesMore (fr : Front) (n : String) : Bool :=
  fr.units.any fun (f, _, c) => c.isNone && f.name == n &&
    (!f.ensures.isEmpty || f.guard.isSome || f.stated.any fun s => !s.regions.isEmpty || s.fresh || s.spec.isSome)

/-- Whether the front's claims state a function of that name at more than
the ordinary effect. -/
def Front.proposes (fr : Front) (n : String) : Bool :=
  fr.d.functions.any (fun c => c.name == n &&
    (c.footprint, c.onThrow, c.resultFootprint, c.returnAlias, c.fresh, c.freshRegion, c.freshObj, c.poly, c.preservesPublic) != (.top, false, .top, none, false, false, false, none, false)) ||
    fr.statesMore n


/-- The group planner's common input to initialization typing. A changed
stand-in read by the initializer requires typing that front separately. -/
def initializationFront (fr : Front) (force : List String) : Front × Thunk Front :=
  let fr := fr.withNeverImports
  (fr, Thunk.mk fun _ => SinglePass.work "prepare: initialization typing" s!"{fileItem fr.ast}#init"
    fun _ => fr.withInitTypes force)

/-- A stand-in-dependent initialization, tied to the front and force
settings at which it was typed. Equality is of complete ordered inputs. -/
structure TypedInitialization (fr : Front) (force : List String) where
  inputs : List StandIn
  typed : Front
  correct : typed = (fr.withStandIns inputs).withInitTypes force

/-- The selected operation's proposal order and the initializer reads.
In the returned-callable round each external group supplies its checked
slot at the same proposal it exported to the first round. -/
structure ProposalInputs where
  order : List Nat
  consumers : List String
  below : List (String × Option StandIn)
  inheritedReturn : Bool

/-- A worker's lowered front, with its shared initialization at one ordered
vector of qualified imports. Both components are determined by the lowered front
and the same force settings as the planner. -/
structure PlanningFront (force : List String) where
  claims : Json
  raw : Front
  qualified : List (String × QualifiedEffect)
  base : Thunk (Front × Thunk Front) := Thunk.mk fun _ => initializationFront (raw.withQualified qualified) force
  base_eq : base.get = initializationFront (raw.withQualified qualified) force := by rfl
  /-- Whole-file callee order in local indices and the initializer’s demand for their results. -/
  proposalInputs : Option ProposalInputs := none
  rounds : PassProposals.RoundState (List (TypedInitialization base.get.1 force)) := { planning := [] }

/-- Elaborate and check proposals over this qualified front. Each retained
initialization is a value of this same initialization computation. -/
def plansOnFront (ast claims : Json) (fr : Front) (frInit : Thunk Front)
    (names : Option (List String)) (standIns : StandIns) (force : List String)
    (qualified : List (String × QualifiedEffect)) (depends : List (String × List String))
    (closure proposed interfaceSlots : Bool) (known : List (String × Option StandIn))
    (cached : PassProposals.RoundState (List (TypedInitialization fr force)))
    (proposalInputs : Option ProposalInputs := none) :
    Except String (FilePlans × PassProposals.RoundState (List (TypedInitialization fr force))) := do
  let consumers := match proposalInputs with
    | some inputs => inputs.consumers
    | none => fr.init.flatMap stmtNames
  let initReads := Std.HashSet.ofList consumers
  let initWith (sis : List StandIn) : StateM (List (TypedInitialization fr force)) Front := do
    if sis.isEmpty then return frInit.get
    let effective : List StandIn := (fr.d.functions.map (·.name)).eraseDups.filterMap fun nm =>
      if !initReads.contains nm then none else
      match sis.find? (·.name == nm) with
      | some s =>
        if fr.d.functions.any fun c => c.name == nm &&
            (c.footprint, c.onThrow, c.resultFootprint, c.returnAlias, c.fresh, c.freshRegion, c.freshObj, c.poly, c.preservesPublic) !=
            (s.footprint, s.onThrow, s.resultFootprint, s.returnAlias, s.fresh, s.freshRegion, s.freshObj, s.poly, s.preservesPublic)
        then some s else none
      | none => none
    if effective.isEmpty then return frInit.get.withStandIns sis
    let remaining := sis.filter fun s => !effective.any (·.name == s.name)
    if let some entry := (← get).find? (·.inputs == effective) then
      return if remaining.isEmpty then entry.typed else entry.typed.withStandIns remaining
    let typed := SinglePass.work "prepare: initialization typing" s!"{fileItem ast}#init" fun _ =>
      (fr.withStandIns effective).withInitTypes force
    modify (⟨effective, typed, rfl⟩ :: ·)
    return if remaining.isEmpty then typed else typed.withStandIns remaining
  let wantedOf (fr : Front) (names : Option (List String)) : List Nat :=
    let selected := (fr.selected names).flatMap fr.group
    if closure then (selected ++ selected.flatMap fr.reach).eraseDups.flatMap fr.group |>.eraseDups else selected
  -- A function's member planned with the functions `sis` names at their
  -- footprints, as the plans below are: the proposals' runs read it.
  -- Skip `:init`, which `PassProposals` never settles.
  let planOf (sis : List StandIn) (name : String) : StateM (List (TypedInitialization fr force)) (Except String FilePlans) := do
    let fr' ← initWith sis
    return SinglePass.work "propose: member plans" (fr.nameItem name) fun _ => (do
    let members := ((fr'.selected (some [name])).flatMap fr'.group).filter (!fr'.isInitialization ·)
    let (T, plans) := fr'.elaborateSome (members.foldl (·.insert ·) {}) (some (retypeFromFragment force))
      (some (instancesFromWalk force)) (some (writtenSchemes force)) Synthesis.Walk.schemeEffects
    let F ← EquationStore.freeze T
    -- Provider identities are used by the final verdict only.
    let f : FilePlans := ⟨⟨ast, withStandIns claims sis, qualified, [], []⟩, fr', F,
      plans.map fun e => e.bind (FunctionPlan.over F), [], [], {}⟩
    return f.withHeadFacts {} false (inferred := true) : Except String FilePlans)
  -- The functions' footprints their own steps establish, as stand-ins
  -- (`PassProposals.proposals`); the claims and the front again where any
  -- is found.
  let order := match proposalInputs with
    | some inputs => inputs.order
    | none => PassProposals.calleesFirst fr (wantedOf fr names)
  let fold (prior : List StandIn) (answers : List (String × Option StandIn))
      (state : PassProposals.RoundState (List (TypedInitialization fr force))) :
      List StandIn × List String × Std.HashMap String SettledDrops × PassProposals.RoundState (List (TypedInitialization fr force)) :=
    SinglePass.timedKind "lower: declarations' footprints" fun _ =>
      let ((out, dropped), rounds) : (List (String × Option StandIn) × Std.HashMap String SettledDrops) × PassProposals.RoundState _ :=
        (PassProposals.proposals fr order standIns force prior planOf answers).run state
      let computed := out.filterMap (·.2) |>.filter fun s =>
        s.footprint != .top || s.resultFootprint != .top || s.returnAlias.isSome || s.fresh || s.freshRegion || s.freshObj || s.poly.isSome || s.preservesPublic
      let refused := if !force.isEmpty || !standIns.functions.isEmpty then [] else
        out.filterMap fun (n, o) => if o.isNone && !answers.any (·.1 == n) then some n else none
      (computed, refused, dropped, rounds)
  let (computed, refused, dropped, rounds) : List StandIn × List String × Std.HashMap String SettledDrops × PassProposals.RoundState _ :=
    if force.contains "callees" || force.contains "throws" then ([], [], {}, cached) else
    let (first, refused, dropped, rounds) := fold [] known cached
    if proposalInputs.any (·.inheritedReturn) || first.any (fun s => s.resultFootprint != .top && initReads.contains s.name) then
        SinglePass.work "propose: returned-callable round" (fileItem ast) fun _ => fold first ((proposalInputs.map (·.below)).getD []) rounds
    else (first, refused, dropped, rounds)
  let claims := if computed.isEmpty then claims else withStandIns claims computed
  let (fr, cached) := SinglePass.timedKind "lower: initialization's walk" fun _ => (initWith computed).run rounds.planning
  -- With `proposed`, the selected functions whose footprint is more than
  -- the ordinary effect alone, and what they reach.
  let names := if !proposed then names else names.map (·.filter fr.proposes)
  let wanted := wantedOf fr names
  let (T, plans) := SinglePass.timedKind "lower: elaborateSome" fun _ =>
    fr.elaborateSome (wanted.foldl (·.insert ·) {}) (some (retypeFromFragment force)) (some (instancesFromWalk force))
      (some (writtenSchemes force)) Synthesis.Walk.schemeEffects
  -- With `interfaceSlots`, each ordinary function's type as its callers
  -- read it, lowered into the store: the module's interface types.
  let own := (fr.units.filterMap fun (g, tps, c) => if tps.isEmpty && c.isNone then some g.name else none).eraseDups
  let (T, slotTypes) := if !interfaceSlots then (T, []) else
    fr.moduleFunctions.foldl (init := (T, ([] : List (String × Ty Tree)))) fun (T, acc) v =>
      if !own.contains v.1 then (T, acc) else
      match runCompiler T [] (moduleValueType v) with
      | .ok (A, r) => (r.types, acc ++ [(v.1, A)])
      | .error _ => (T, acc)
  let F ← SinglePass.timedKind "lower: freeze" fun _ => SinglePass.work "prepare: freeze" (fileItem ast) fun _ =>
    EquationStore.freeze T
  let plans := SinglePass.timedKind "lower: plans over the store" fun _ =>
    SinglePass.work "prepare: plans over the store" (fileItem ast) fun _ => plans.map fun e => e.bind (FunctionPlan.over F)
  let slots := slotTypes.filterMap fun (n, A) =>
    ((fromJson? (toJson A) : Except String (Ty (EquationStore.CheckedLabel F.equations F.primitive))).toOption).map (n, ·)
  return (⟨⟨ast, claims, qualified, [], depends⟩, fr, F, plans, slots, refused, dropped⟩, { rounds with planning := cached, result := computed })

/-- **A selected unit's plans from the fragment alone** (mode 8): the front
of `fragmentClaims`, no import planned, each import read at its declared
type, at its stand-in's footprint, or at the footprint `qualified` gives it
(an import whose module's units establish it, `fragmentPlansWithModules`),
the module values typed by the initialization's walk, and each selected
group's units elaborated over their computed types (`retypeFromFragment`),
the functions' footprints their own steps give (`PassProposals.proposals`),
those `known` names taken as given. With
`closure`, the selected groups and every group they reach; with
`proposed`, of the selected functions those whose footprint is more than
the ordinary effect. -/
def fragmentPlansAndFront (ast : Json) (fileKey : String) (budget : PositiveCertificates.SearchBudget)
    (names : Option (List String)) (standIns : StandIns := {}) (force : List String := [])
    (imported : List (String × QualifiedEffect) := [])
    (depends : List (String × List String) := []) (closure : Bool := false) (proposed : Bool := false)
    (front : Option (PlanningFront force) := none) (interfaceSlots : Bool := false)
    (known : List (String × Option StandIn) := []) :
    Except String (FilePlans × Option (PlanningFront force)) := do
  let ast := ast.setObjVal! "modules" (Json.arr #[])
  -- A stand-in's footprint first; then the footprint the module's units
  -- establish.
  let given := standIns.imports.map fun s => (s.name, QualifiedEffect.ofClosed s.footprint s.onThrow s.resultFootprint s.returnAlias s.fresh none s.freshRegion s.freshObj s.poly s.preservesPublic)
  let qualified := given ++ imported.filter fun q => !given.any (·.1 == q.1)
  let depends := depends.filter fun d => !given.any (·.1 == d.1)
  if let some supplied := front then
    if standIns.functions.isEmpty && standIns.imports.isEmpty then
      let prepared : PlanningFront force := if qualified == supplied.qualified then supplied else
        { raw := supplied.raw, claims := supplied.claims, qualified, proposalInputs := supplied.proposalInputs }
      let (f, rounds) ← plansOnFront ast prepared.claims prepared.base.get.1 prepared.base.get.2 names
        standIns force qualified depends closure proposed interfaceSlots known prepared.rounds prepared.proposalInputs
      return (f, some { prepared with rounds })
  let claims ← SinglePass.work "prepare: claims" (fileItem ast) fun _ => fragmentClaims ast fileKey standIns force
  let raw ← SinglePass.timedKind "lower: fileFront" fun _ =>
    SinglePass.work "prepare: file lowering" (fileItem ast) fun _ =>
      fileFront ast claims fileKey budget qualified (lenient := true)
  let (fr, frInit) := initializationFront raw force
  let (f, _) ← plansOnFront ast claims fr frInit names standIns force qualified depends closure proposed interfaceSlots known { planning := [] }
  return (f, none)

/-- The ordinary planner consumes the plans of the same group operation. -/
def fragmentPlansCore (ast : Json) (fileKey : String) (budget : PositiveCertificates.SearchBudget)
    (names : Option (List String)) (standIns : StandIns := {}) (force : List String := [])
    (imported : List (String × QualifiedEffect) := [])
    (depends : List (String × List String) := []) (closure : Bool := false) (proposed : Bool := false)
    (front : Option (PlanningFront force) := none) (interfaceSlots : Bool := false)
    (known : List (String × Option StandIn) := []) :
    Except String FilePlans := do
  return (← fragmentPlansAndFront ast fileKey budget names standIns force imported depends closure proposed
    front interfaceSlots known).1

/-- A module unit's identity on the wire: `module:<location>#<unit>`. -/
def moduleUnitId (location unit : String) : String := s!"module:{location}#{unit}"

/-- A module unit's group checked in the importer's invocation
(`fragmentPlansWithModules`): its identity and its members' on the wire
(`moduleUnitId`), the check's lines, and its verdict, accepted with its
dependencies on the wire. -/
structure ModuleVerdict where
  unit : String
  members : List String
  lines : List String
  verdict : Except String (List String)

abbrev Established := List ((String × String) × QualifiedEffect × String)

def readsOf (rs : List FragmentRead) (est : Established) :
    List ((String × QualifiedEffect) × (String × List String)) :=
  rs.filterMap fun r => (est.lookup (r.location, r.name)).map fun (p, u) => ((r.localName, p), (r.localName, [u]))

/-- Complete module candidates and their resolved imports, independent of
selection and measurement stand-ins. -/
def interfaceNeeds (sc : ImportScope) : Except String (List ModuleNeed) := do
  sc.modules.mapM fun m => do
    let names ← (← jArr m.document "functions").mapM fun f => f.getObjValAs? String "name"
    return { module := m, names, reads := (moduleReads sc m ("init" :: names)).toOption.getD [] }

/-- Discover only the `(module, function)` pairs reached from the importer's
selected units, closing transitively over each requested function's own reads
(`moduleReads`). Explicit `own` roots request every function of their module.
Each module's requested names are deduplicated and sorted canonically. -/
def requestedInterfaceNeeds (sc : ImportScope) (ast : Json) (names : Option (List String))
    («given» fixed own : List String := []) : Except String (List ModuleNeed) := do
  let roots ← importerReads sc ast names given fixed
  let mut needed : Std.HashMap String (List String) := {}
  for r in roots do
    let cur := needed.getD r.location []
    if !cur.contains r.name then needed := needed.insert r.location (cur ++ [r.name])
  for loc in own do
    if let some m := sc.modules.find? (·.location == loc) then
      let ns ← (← jArr m.document "functions").mapM fun f => f.getObjValAs? String "name"
      let cur := needed.getD loc []
      needed := needed.insert loc (cur ++ ns).eraseDups
  let mut processed : Std.HashMap String (List String) := {}
  let mut readsByMod : Std.HashMap String (List FragmentRead) := {}
  let maxSteps := sc.modules.foldl (fun acc m =>
    acc + ((jArr m.document "functions").toOption.getD []).length + 1) 1
  for _ in [0:maxSteps] do
    let mut changed := false
    for m in sc.modules do
      let want := needed.getD m.location []
      let done := processed.getD m.location []
      let fresh := want.filter fun n => !done.contains n
      if !fresh.isEmpty then
        changed := true
        let newReads := (moduleReads sc m fresh).toOption.getD []
        let prevReads := readsByMod.getD m.location []
        readsByMod := readsByMod.insert m.location (prevReads ++ newReads).eraseDups
        for r in newReads do
          if r.location != m.location then
            let cur := needed.getD r.location []
            if !cur.contains r.name then
              needed := needed.insert r.location (cur ++ [r.name])
        processed := processed.insert m.location (done ++ fresh)
    if !changed then break
  let mut needs : List ModuleNeed := []
  for m in sc.modules do
    let ns := (needed.getD m.location []).eraseDups.mergeSort (· ≤ ·)
    if own.contains m.location || !ns.isEmpty then
      let reads := (readsByMod.getD m.location []).eraseDups
      needs := needs ++ [{ module := m, names := ns, reads }]
  return needs

/-- The SCC DAG in dependency order; lexicographic module identities break
all ties, including member order within a component. -/
def interfaceComponents (needs : List ModuleNeed) : List (List ModuleNeed) := Id.run do
  let sorted := needs.mergeSort (fun a b => a.module.location ≤ b.module.location)
  let reach := fun (start : String) => Id.run do
    let mut seen := [start]
    for _ in needs do
      seen := (seen ++ (needs.filter fun n => seen.contains n.module.location).flatMap
        (fun n => n.reads.map (·.location))).eraseDups
    return seen
  let mut left := sorted
  let mut components : List (List ModuleNeed) := []
  for n in sorted do
    if !left.any (·.module.location == n.module.location) then continue
    let component := left.filter fun m => (reach n.module.location).contains m.module.location &&
      (reach m.module.location).contains n.module.location
    components := components ++ [component]
    left := left.filter fun m => !component.any (·.module.location == m.module.location)
  let mut out : List (List ModuleNeed) := []
  let mut done : List String := []
  for _ in components do
    let some c := components.find? (fun c =>
      !c.any (fun n => done.contains n.module.location) &&
      c.all (fun n => n.reads.all (fun r => done.contains r.location || c.any (·.module.location == r.location))))
      | break
    out := out ++ [c]
    done := done ++ c.map (·.module.location)
  return out

/-- The plans with each unit's capture of an import read at an entry
checked: the store-map check from the entry's rows to the type the unit
reads it at (`importerRowsAgree`); a refused one refuses the unit. (An
import read at its entry: its slot the entry's reading, `importedArrow`; one
read otherwise, a never-returning import at its declared type, is read at
its declaration's contract.) The importer's reads (`groupImports`)
and a module's own reads of the entries published before it
(`establishStep`) alike. -/
def FilePlans.refuseRows (f : FilePlans) (reads : List FragmentRead) (established : Established)
    (tables : List (String × RowTable)) : FilePlans :=
  let atEntry := reads.filter fun r => match established.lookup (r.location, r.name),
      f.fr.imported.find? (·.1 == r.localName), f.fr.moduleFunctions.find? (·.1 == r.localName) with
    | some (q, _), some (_, _, U), some (_, _, .ok (.written J)) =>
      match importedArrow f.fr.d.types U q with
      | .ok J' => J' == J
      | .error _ => false
    | _, _, _ => false
  if atEntry.isEmpty then f else
  -- Check each distinct `(location, name, A)` once, reusing one verified store
  -- map per imported module table across all its imported functions and all
  -- units in the file that capture them.
  let checked : Std.HashMap (String × String × List (EquationStore.CheckedLabel f.F.equations f.F.primitive)) Bool := Id.run do
    let mut results : Std.HashMap (String × String × List (EquationStore.CheckedLabel f.F.equations f.F.primitive)) Bool := {}
    let mut byModule : Std.HashMap String (VerifiedImporterMap (EquationStore.CheckedLabel f.F.equations f.F.primitive)) := {}
    for (p, j) in f.plans.zipIdx do
      if p.isOk then
        for (n, A) in f.captures j do
          for r in atEntry do
            if r.localName == n then
              let key := (r.location, r.name, A)
              if !results.contains key then
                let mut ok := false
                match tables.lookup r.location with
                | none => pure ()
                | some t =>
                  match byModule.get? r.location with
                  | some cached =>
                    if checkImporterEntry t cached r.name A then
                      ok := true
                    else match SinglePass.work "rows: importer check" (f.fr.nameItem n) fun _ =>
                        importerRowsMap f.F.store t r.name A with
                      | some _ => ok := true
                      | none => pure ()
                  | none =>
                    match SinglePass.work "rows: importer check" (f.fr.nameItem n) fun _ =>
                        importerRowsMap f.F.store t r.name A with
                    | some mp =>
                      byModule := byModule.insert r.location mp
                      ok := true
                    | none => pure ()
                results := results.insert key ok
    return results
  { f with plans := f.plans.zipIdx.map fun (p, j) => p.bind fun plan =>
    match (f.captures j).find? fun (n, A) => atEntry.any fun r => r.localName == n &&
        !(checked.getD (r.location, r.name, A) false) with
    | some (n, _) => .error s!"signature rows differ: the import '{n}', its module's interface rows refused by the store-map check"
    | none => .ok plan }

/-- Check every capture of a certified callee against its self-contained
`RowTable` via `importerRowsMap`, refusing any unit whose capture disagrees.
Applies uniformly to same-file and cross-file certified callees. -/
def FilePlans.refuseCalleeRows (f : FilePlans) (checks : List (String × String × RowTable)) : FilePlans :=
  if checks.isEmpty then f else
  let checked : Std.HashMap (String × List (EquationStore.CheckedLabel f.F.equations f.F.primitive)) Bool := Id.run do
    let mut results : Std.HashMap (String × List (EquationStore.CheckedLabel f.F.equations f.F.primitive)) Bool := {}
    for (p, j) in f.plans.zipIdx do
      if p.isOk then
        for (n, A) in f.captures j do
          if let some (_, remoteName, t) := checks.find? (·.1 == n) then
            let key := (n, A)
            if !results.contains key then
              let ok := (SinglePass.work "rows: callee check" (f.fr.nameItem n) fun _ =>
                importerRowsMap f.F.store t remoteName A).isSome
              results := results.insert key ok
    return results
  { f with plans := f.plans.zipIdx.map fun (p, j) => p.bind fun plan =>
    match (f.captures j).find? fun (n, A) => checks.any (·.1 == n) && !(checked.getD (n, A) false) with
    | some (n, _) => .error s!"signature rows differ: the callee '{n}', its interface rows refused by the store-map check"
    | none => .ok plan }

/-- The groups of a module's prepared plans its step checks: every group the
selected functions whose claims propose more than the ordinary effect reach,
by leader. -/
def establishChecked (m : ModuleNeed) (fm : FilePlans) : List Nat :=
  let wanted := fm.fr.selected (some (m.names.filter fm.fr.proposes))
  let reach := (wanted ++ wanted.flatMap fm.fr.reach).eraseDups.filterMap fun j => (fm.fr.group j).head?
  let openRefused := fun (l : Nat) =>
    fm.fr.group l == [l] && match fm.fr.units[l]?, fm.plans[l]? with
      | some (f, _, none), some (.ok (.graph _ _ r)) =>
        fm.proposalRefused.contains f.name && f.stated.isNone && !(fm.fr.mentions l).contains f.name &&
          r.footprint == .top && !r.onThrow && !r.fresh && !r.freshRegion && !r.freshObj && !r.preservesPublic && r.regional.isNone && r.effectSpec.isNone && r.poly.isNone
      | _, _ => false
  fm.fr.leaders.filter fun l => reach.contains l && !openRefused l

/-- The units a step establishes: the least set holding each accepted unit
(with its dependencies on the wire) whose every dependency is in it or among
the units `earlier` established before, grown once per accepted unit. -/
def establishedUnits (accepted : List (String × List String)) (earlier : List String) : List String :=
  go (accepted.length + 1) []
where
  go : Nat → List String → List String
    | 0, ok => ok
    | n + 1, ok =>
      let next := accepted.filter fun (u, deps) => !ok.contains u &&
        deps.all fun d => ok.contains d || earlier.contains d
      if next.isEmpty then ok else go n (ok ++ next.map (·.1))

/-- A function's entry where its step publishes one: its unit's group a
leader whose identity is in `ok`, at the footprint the module's claim of the
function states, where that is more than the ordinary effect; else the note
saying why it has none. -/
def establishEntry (location : String) (fm : FilePlans) (ok : List String) (n : String) :
    Except String ((String × String) × QualifiedEffect × String) :=
  match (List.range fm.fr.units.length).find? fun i => match fm.fr.units[i]? with
      | some (f, _, none) => f.name == n
      | _ => false with
  | none => .error s!"{location}#{n}: no unit"
  | some i => match (fm.fr.group i).head?, fm.fr.units[i]? with
    | some l, some f => match fm.fr.d.functions.find? fun c => c.name == n && c.namePos == f.1.namePos with
      | some c =>
        let u := moduleUnitId location (fm.fr.unitId l)
        let p := publishedEffect f.1 c
        if p == QualifiedEffect.ofClosed .top false .top && !fm.fr.statesMore n then .error s!"{location}#{n}: the ordinary effect"
        else if !ok.contains u then
          .error s!"{location}#{n}: proposed {(toJson p.1.closed).compress} onThrow {p.1.onThrow}, not established"
        else .ok ((location, n), p, u)
      | none => .error ""
    | _, _ => .error ""

/-- The goal of a code entry whose function is declared without `this`: the
signature's result, under its promise where it states one (the unit lane's
`PassUnit.receiverlessGoal`). -/
def receiverlessGoal {ι : Type} (c : CodeEntry ι) : ControlFlow.Goal ι :=
  match c.row.effect.promise with
  | some (.guards p) => .guards c.row.result p
  | some (.asserts p) => .asserts c.row.result p
  | none => .plain c.row.result

/-- **The plain row beside a promise row**: the signature `p` with the
result `R` and no promise, its receiver, actuals and every other part of its
effect kept. A guard's interface states it beside its promise row, both run
by the same code. -/
def promisePlain {ι : Type} (p : CallEffects.Arrow (Ty ι)) (R : Ty ι) : CallEffects.Arrow (Ty ι) :=
  { p with result := R, effect := { p.effect with promise := none } }

/-- **A plain result admits a promise's results**: `true` and `false` for a
guard's, `undefined` for an assertion's (`booleanMember`, `admitsUndef`). -/
def promiseAdmits {ι : Type} [DecidableEq ι] (G : PositiveGraphs.NormalGraph ι) (R : Ty ι) : CallEffects.TypePromise → Bool
  | .guards _ => BranchRefinement.booleanMember G R true && BranchRefinement.booleanMember G R false
  | .asserts _ => PromiseCalls.admitsUndef G R

/-- The slot map from a frame with a receiver in front to the frame past it
(the unit lane's `PassUnit.pastReceiver`). -/
def layoutPastReceiver (s : Nat) : Option Nat := if s = 0 then none else some (s - 1)

/-- A layout's verdict on one function on its own: the functions of its file
its code captures (`ok`), or why it is outside the laid-out set. -/
inductive LayoutOwn where
  | ok (callees : List String)
  | outside (why : String)

open LabelStore in
/-- **A function's own layout conditions** (`ModuleLayout`'s `shape`, the
unit lane's restated U3, but the callees' membership): unit `i`'s function
has one interface, the type its file's units capture it at, else its
interface slot; it presents one clause of signatures (`expand`) its code's
kind offers (`KindOffers`); its captures are its slots, each of a file
function read at that function's interface; and each signature row is
realized by some member `j` of the file (`RowRealized`): `j`'s plan is
unqualified, runs this function's code from its start at the row's frame
with its captures (`codeFrame`, or past the receiver for a function without
`this`), at the row's goal, postcondition (past the receiver,
`IndexFact.pastReceiver`), and its run's bound (`UnitIsCode.bound`), with an entry separation
naming only captures that are no function of the file, the module cells
(`ModuleLayout.apart`), and the code's entry facts (renamed past the
receiver, each fact of the request one of `mapIndices pastReceiver`), and
the row conditions hold (`rowConditions`). -/
def FilePlans.layoutOwnIn (f : FilePlans) (scope : Option (List Nat)) (i : Nat) : LayoutOwn := Id.run do
  let G := StoreView.graph f.F.store
  let fr := f.fr
  let allFns : List String := (fr.units.filterMap fun (fn, tps, c) =>
    if tps.isEmpty && c.isNone then some fn.name else none).eraseDups
  let own : List String := match scope with
    | none => allFns
    | some idxs => (idxs.filterMap fun j => match fr.units[j]? with
        | some (fn, tps, none) => if tps.isEmpty then some fn.name else none
        | _ => none).eraseDups
  let captured := fun (j : Nat) => match f.plans[j]? with
    | some (.ok (.graph _ _ r)) =>
      let names := fr.captureNames j
      if names.length > r.inputs.length then none
      else some (r, names.zip (r.inputs.drop (r.inputs.length - names.length)))
    | _ => none
  let readers := (List.range fr.units.length).filterMap captured
  let ifaceOf := fun (n : String) => (readers.flatMap fun (_, cs) => cs.filter (·.1 == n)).map (·.2) |>.eraseDups
  let some (fn, tps, initClaims) := fr.units[i]? | return .outside "no unit"
  if initClaims.isSome then return .outside "the initialization"
  if !tps.isEmpty then return .outside "a generic function's interface is a scheme"
  let some (r, caps) := captured i | return .outside "its plan or its captures"
  if r.qualification.isSome then return .outside "a qualified request"
  let mut callees : List String := []
  for (n, A) in caps do
    if own.contains n then
      match ifaceOf n with
      | [B] => if A != B then return .outside s!"capture '{n}' at another type than its interface"
      | _ => return .outside s!"'{n}' read at {(ifaceOf n).length} types"
      callees := callees ++ [n]
  let iface ← match ifaceOf fn.name, f.slots.lookup fn.name with
    | [A], _ => pure A
    | [], some A => pure A
    | [], none => return .outside "no interface type"
    | _, _ => return .outside s!"'{fn.name}' read at {(ifaceOf fn.name).length} types"
  let some (L, Sg) := (match PositiveRules.expand G iface with
      | [.arrs L Sg] => some (L, Sg)
      | _ => none) | return .outside "its interface is not one clause of signatures"
  let kind := if fn.convertsReceiver then Invoke.sloppy else Invoke.call
  if !(offerRows L Sg).all (fun p => kindOffers G kind p.receiver) then
    return .outside "its code's kind does not offer its signatures"
  let captures := caps.map (·.2)
  let before := r.inputs.take (r.inputs.length - captures.length)
  let receiverless := !(fn.params.head?.any (·.name == "this"))
  let arity := if receiverless then before.length else before.length - 1
  let exprs := r.program.map (·.expression)
  let conts := r.program.map fun n => (n.continuation, n.handler)
  -- The members whose plans run this code: the candidates of each row.
  let members := (List.range fr.units.length).filterMap fun (j : Nat) => match f.plans[j]? with
    | some (.ok (.graph _ _ q)) =>
      if q.start == r.start && q.program.map (·.expression) == exprs &&
          q.program.map (fun n => (n.continuation, n.handler)) == conts then some q else none
    | _ => none
  -- A row is realized at its own goal, or, where it is the plain row beside
  -- a promise row of the clause (`promisePlain`) whose result admits the
  -- promise's results (`promiseAdmits`), through that promise row
  -- (`RowRealized`, `rowSpec_plain_of_promise`).
  let rows := (offerRows L Sg).map fun p =>
    match (offerRows L Sg).find? fun p' => match p'.effect.promise with
        | some π => p.effect.promise.isNone && promisePlain p' p.result == p && promiseAdmits G p.result π
        | none => false with
    | some p' => p'
    | none => p
  for p in rows do
    let e : CodeEntry _ := ⟨arity, exprs, conts, r.start, captures, p, none⟩
    let eff := p.effect
    if !ProgramTyping.rowConditions e then
      return .outside "the code's conditions"
    -- A function declared without `this` states no postcondition of its
    -- receiver, in either state (`IndexFact.pastReceiver`).
    let receiverlessEnsures := eff.schema.normal.facts.mapM HeapKnowledge.IndexFact.pastReceiver
    if receiverless && receiverlessEnsures.isNone then
      return .outside "a postcondition of the receiver"
    let goal := if receiverless then receiverlessGoal e else e.goal
    let facts := GraphCode.codeEntryIndices e
    let past := HeapKnowledge.mapIndices layoutPastReceiver facts
    -- The entry separation names module cells alone, by level: each capture
    -- that is no function of the file (`ModuleLayout.apart`).
    let cellLevel := fun (l : Nat) => l < captures.length &&
      match caps[captures.length - 1 - l]? with
      | some (n, _) => !allFns.contains n
      | none => false
    let sepOk := fun (q : SourceRequest _ _) => q.entrySeparation.facts.isEmpty ||
      q.entrySeparation.depth == q.inputs.length &&
        q.entrySeparation.facts.all fun a => cellLevel a.slot && a.partners.all fun pt => cellLevel pt.1
    let ensuresOk := fun (q : SourceRequest _ _) =>
      (if receiverless then receiverlessEnsures == some q.ensures else q.ensures == eff.schema.normal.facts)
    let regionalOk := fun (q : SourceRequest _ _) => match q.regional with
      | some (Φ, qregs) =>
        let regs := eff.schema.normal.frame.filterMap EffectJson.spineRegionOf
        let normalFrame := Φ.fp ++ regs.map Footprints.ArgumentSpineRegion.entry
        q.poly.isNone && eff.spec.isNone && eff.poly.isNone && !eff.schema.normal.freshResult &&
        !eff.schema.normal.freshRegionResult && !eff.schema.normal.freshObjectResult &&
        (!eff.preservesPublic || (q.preservesPublic && q.siblings.length == captures.length)) &&
        (if receiverless then regs.mapM Footprints.ArgumentSpineRegion.pastReceiver == some qregs else regs == qregs) &&
        eff.schema.normal.frame == normalFrame &&
        (eff.schema.exceptional.frame == Parity.topEffect ||
          (q.stated.any (·.onThrow) && eff.schema.exceptional.frame == normalFrame))
      | none => false
    let specOk := fun (q : SourceRequest _ _) => match q.effectSpec, eff.spec with
      | some (qsp, _), some esp =>
        q.poly.isNone && eff.poly.isNone && !eff.schema.normal.freshResult &&
        (!eff.schema.normal.freshRegionResult || q.freshRegion) &&
        (!eff.schema.normal.freshObjectResult || q.freshObj) &&
        (!eff.preservesPublic || (q.preservesPublic && q.siblings.length == captures.length)) &&
        (if receiverless then EffectJson.effectSpecPastReceiver esp == some qsp else esp == qsp) &&
        (ProgramTyping.exitBounds eff).normal == .top &&
        (ProgramTyping.exitBounds eff).exceptional == .top
      | _, _ => false
    let closedOk := fun (q : SourceRequest _ _) =>
      decide (ProgramTyping.RunBound.ofRequest q.footprint q.onThrow q.fresh =
        (ProgramTyping.exitBounds eff, eff.schema.normal.freshResult)) &&
      q.poly.isNone && eff.spec.isNone && eff.poly.isNone &&
      (!eff.schema.normal.freshRegionResult || q.freshRegion) &&
      (!eff.schema.normal.freshObjectResult || q.freshObj) &&
      (!eff.preservesPublic || (q.preservesPublic && q.siblings.length == captures.length))
    let polyOk := fun (q : SourceRequest _ _) => match q.poly, eff.poly with
      | some qpe, some epe =>
        qpe == epe &&
        q.receiver == !receiverless &&
        q.siblings.length == captures.length &&
        eff.spec.isNone && !eff.schema.normal.freshResult &&
        !eff.schema.normal.freshRegionResult && !eff.schema.normal.freshObjectResult && !eff.preservesPublic &&
        (ProgramTyping.exitBounds eff).normal == .top &&
        (ProgramTyping.exitBounds eff).exceptional == .top &&
        (!receiverless ||
          ((EffectJson.effectSpecPastReceiver epe.own).isSome &&
            epe.bounds.all fun B => (EffectJson.effectSpecPastReceiver B).isSome))
      | _, _ => false
    let frameOk := fun (q : SourceRequest _ _) =>
      q.qualification.isNone &&
      q.inputs == (if receiverless then p.arguments.take arity ++ captures else codeFrame arity p captures none) &&
      sepOk q && ensuresOk q &&
      (if receiverless then q.entryIndices.all past.contains else q.entryIndices == facts) &&
      (closedOk q || regionalOk q || specOk q || polyOk q)
    if !members.any fun q => frameOk q && q.toRequest.goal == goal then
      if members.any frameOk then return .outside "its goal"
      return .outside "no member realizes a signature row (its frame, entry facts or effect)"
  return .ok callees

def FilePlans.layoutOwn (f : FilePlans) (i : Nat) : LayoutOwn :=
  f.layoutOwnIn none i

/-- **The laid-out set** `D` (`ModuleLayout.D`) within `scope` (`none` = whole
file, `some group` = one SCC where non-member same-file callees are outside
slots discharged by `EdgeRowCheck`). -/
def FilePlans.laidOutIn (f : FilePlans) (scope : Option (List Nat)) : List String × List (String × String) :=
  let idxs := scope.getD (List.range f.fr.units.length)
  let own := idxs.filterMap fun i => match f.fr.units[i]? with
    | some (fn, _, none) => some (fn.name, f.layoutOwnIn scope i)
    | _ => none
  let start := own.filterMap fun (n, o) => match o with | .ok cs => some (n, cs) | .outside .. => none
  let rec shrink : Nat → List (String × List String) → List (String × List String)
    | 0, d => d
    | k + 1, d =>
      let d' := d.filter fun (_, cs) => cs.all fun c => d.any (·.1 == c)
      if d'.length == d.length then d else shrink k d'
  let D := (shrink (start.length + 1) start).map (·.1)
  let outside := own.filterMap fun (n, o) => match o with
    | .outside w => some (n, w)
    | .ok _ => if D.contains n then none else some (n, "a callee outside the laid-out set")
  (D.eraseDups, outside)

def FilePlans.laidOut (f : FilePlans) : List String × List (String × String) :=
  f.laidOutIn none

/-- **One module's step of the interface computation**: the module planned
over its document at its names, reading the entries `established` before it
(`fragmentPlansCore`), prepared (`prepare`); each group its proposals reach
checked (`check`); the entries it publishes (`establishEntry`) over the units
it establishes (`establishedUnits`); its verdicts and notes. It reads
`established` and nothing else of the steps before it. -/
def establishStep (budget : PositiveCertificates.SearchBudget) (force : List String)
    (prepare : String → FilePlans → FilePlans)
    (check : FilePlans → List Nat → List String × Except String (List String))
    (established : Established) (tables : List (String × RowTable)) (m : ModuleNeed) :
    Established × List ModuleVerdict × List String × List (String × RowTable) :=
  let location := m.module.location
  let foreign := m.reads.filter (·.location != location)
  let rs := readsOf foreign established
  let forced : StandIns := if force.contains "imports" then
      { functions := m.names.map fun n => StandIn.ofFormat n ⟨.keep, .keep, .keep⟩ true } else {}
  let planned := SinglePass.timedKind "lower: modules' plans" fun _ =>
    fragmentPlansCore m.module.document location budget (some m.names) forced force (rs.map (·.1)) (rs.map (·.2))
      (closure := true) (proposed := true) (interfaceSlots := true)
  match planned with
  | .error e => ([], [], [s!"{location}: its plans: {e.take 200}"], [])
  | .ok fm =>
    -- The module's own reads of entries published before it, checked by
    -- rows as an importer's are (`FilePlans.refuseRows`).
    let fm := (prepare location fm).refuseRows foreign established tables
    let toCheck := establishChecked m fm
    -- Each function checked, at the footprint its claim states.
    let checkedNotes := (toCheck.flatMap fm.fr.group).filterMap fun j => match fm.fr.units[j]? with
      | some (g, _, none) => (fm.fr.d.functions.find? fun c => c.name == g.name && c.namePos == g.namePos).map fun c =>
        s!"{location}#{g.name}: checked at {(toJson c.footprint).compress} onThrow {c.onThrow}"
      | _ => none
    -- Each group the reads reach, checked; accepted with its dependencies,
    -- each a group of the module or a module unit established before.
    let wire := fun (d : String) => if d.startsWith "module:" then d else moduleUnitId location d
    let verdicts := toCheck.map fun l =>
      let group := fm.fr.group l
      let (lines, v) := SinglePass.timedKind "modules: pass" fun _ => check fm group
      (⟨moduleUnitId location (fm.fr.unitId l), group.map (fun j => moduleUnitId location (fm.fr.unitId j)),
        lines, v.map (·.map wire)⟩ : ModuleVerdict)
    let accepted := verdicts.filterMap fun mv => match mv.verdict with
      | .ok deps => some (mv.unit, deps)
      | .error _ => none
    -- A group is established where it and, transitively, every group it
    -- depends on was accepted.
    let ok := establishedUnits accepted (established.map (·.2.2))
    let entries := m.names.map (establishEntry location fm ok)
    -- Each entry's interface type in the module's store, its rows a table
    -- of their own (`encodeRowTable`), decoded; an entry published where
    -- the store-map check relates the two (`moduleRowsAgree`).
    let candidates := entries.filterMap (·.toOption)
    let ifaces := candidates.filterMap fun e => (fm.slots.lookup e.1.2).map (e.1.2, ·)
    let (rows, ifs, pos) := encodeRowTableWithMap fm.F.store ifaces
    let table := decodeRowTable rows ifs
    let tableOk := match table with
      | .ok t => SinglePass.work "rows: publication check" (fileItem fm.fr.ast) fun _ =>
          checkModuleTable fm.F.store t pos
      | .error _ => false
    -- An entry is published where its function is laid out (`laidOut`):
    -- the cross-module theorem's step layouts are about those.
    let (laid, outsideD) := fm.laidOut
    let checked := candidates.map fun e => if !laid.contains e.1.2 then
        Except.error s!"{location}#{e.1.2}: not laid out: {((outsideD.find? (·.1 == e.1.2)).map (·.2)).getD ""}"
      else match fm.slots.lookup e.1.2, table with
      | some I, .ok t =>
        if (tableOk && checkModuleEntry t pos e.1.2 I) ||
            (SinglePass.work "rows: publication check" (fm.fr.nameItem e.1.2) fun _ =>
              moduleRowsAgree fm.F.store t e.1.2 I) then Except.ok e
        else .error s!"{location}#{e.1.2}: its interface rows refused by the store-map check"
      | none, _ => .error s!"{location}#{e.1.2}: no interface type"
      | _, .error w => .error s!"{location}#{e.1.2}: its interface rows: {w}"
    let published := checked.filterMap (·.toOption)
    (published, verdicts, checkedNotes ++ (entries ++ checked).filterMap (fun
      | .error e => if e.isEmpty then none else some e
      | .ok _ => none), match table with
      | .ok t => if published.isEmpty then [] else [(location, t)]
      | .error _ => [])

/-- The steps over a component's modules in order, each reading the entries
published before it: the fold `establishModules` makes. -/
def establishFold (budget : PositiveCertificates.SearchBudget) (force : List String)
    (prepare : String → FilePlans → FilePlans)
    (check : FilePlans → List Nat → List String × Except String (List String))
    (prior : List (String × RowTable) := []) :
    List ModuleNeed → Established × List ModuleVerdict × List String × List (String × RowTable) →
      Established × List ModuleVerdict × List String × List (String × RowTable)
  | [], acc => acc
  | m :: ms, (est, vs, ns, ts) =>
    let (es, vs', ns', ts') := establishStep budget force prepare check est (prior ++ ts) m
    establishFold budget force prepare check prior ms (est ++ es, vs ++ vs', ns ++ ns', ts ++ ts')

/-- The canonical component computation. Every candidate's required groups
are checked without measurement stand-ins. Incoming footprints are closed
results of predecessor components. Each module is one step
(`establishStep`) over the entries published before it (`establishFold`). -/
def establishModules (needs : List ModuleNeed) (budget : PositiveCertificates.SearchBudget)
    (force : List String) (incoming : Established)
    (prepare : String → FilePlans → FilePlans)
    (check : FilePlans → List Nat → List String × Except String (List String))
    (incomingTables : List (String × RowTable) := []) :
    Except String (Established × List ModuleVerdict × List String × List (String × RowTable)) :=
  .ok (establishFold budget force prepare check incomingTables needs (incoming, [], [], []))

/-- Keep only unchecked groups in `live` whose wire dependencies all lie in
`satisfied` or in the surviving live set (fixed-point shrunk) and that are
transitively reachable from at least one requested root in `rootLeaders`.
Any group outside this set can never contribute to publishing an entry for
`m.names` in `establishStep`. -/
def pruneLiveGroups (live : List Nat) (uidOf : Nat → String) (depsOf : Nat → List String)
    (satisfied : Std.HashSet String) (rootLeaders : List Nat) : List Nat := Id.run do
  let mut cur := live
  for _ in List.range (cur.length + 1) do
    let curIds : Std.HashSet String := cur.foldl (fun s l => s.insert (uidOf l)) {}
    let next := cur.filter fun l => (depsOf l).all fun d => satisfied.contains d || curIds.contains d
    if next.length == cur.length then break
    cur := next
  let byUid : Std.HashMap String Nat := cur.foldl (fun m l => m.insert (uidOf l) l) {}
  let mut seen : Std.HashSet Nat := {}
  let mut stack : List Nat := rootLeaders.filter fun l => byUid.contains (uidOf l)
  for r in stack do seen := seen.insert r
  for _ in List.range (cur.length * (cur.length + 1) + 1) do
    let some l := stack.head? | break
    stack := stack.tail
    for d in depsOf l do
      if let some dl := byUid.get? d then
        if !seen.contains dl then
          seen := seen.insert dl
          stack := dl :: stack
  return cur.filter seen.contains

/-- Publish the established entries and row table for module `location` given
its planned `fm`, laid-out set `laid`, accepted wire unit IDs `ok`, and
requested export names `names`. -/
def publishEstablishedEntries (location : String) (fm : FilePlans)
    (laid : List String) (ok : List String) (names : List String) :
    Established × List (String × RowTable) :=
  let entries := names.map (establishEntry location fm ok)
  let candidates := entries.filterMap (·.toOption)
  let ifaces := candidates.filterMap fun e => (fm.slots.lookup e.1.2).map (e.1.2, ·)
  let (rows, ifs, pos) := encodeRowTableWithMap fm.F.store ifaces
  let table := decodeRowTable rows ifs
  let tableOk := match table with
    | .ok t => SinglePass.work "rows: publication check" (fileItem fm.fr.ast) fun _ =>
        checkModuleTable fm.F.store t pos
    | .error _ => false
  let checked := candidates.map fun e => if !laid.contains e.1.2 then
      Except.error ""
    else match fm.slots.lookup e.1.2, table with
    | some I, .ok t =>
      if (tableOk && checkModuleEntry t pos e.1.2 I) ||
          (SinglePass.work "rows: publication check" (fm.fr.nameItem e.1.2) fun _ =>
            moduleRowsAgree fm.F.store t e.1.2 I) then Except.ok e
      else .error ""
    | _, _ => .error ""
  let published := checked.filterMap (·.toOption)
  (published, match table with
    | .ok t => if published.isEmpty then [] else [(location, t)]
    | .error _ => [])

/-- A document's values by their local names, each with the module and name
of its declaration: its imports and the globals it reads. -/
def documentValues (document : Json) : List (String × String × String) :=
  ((jArr (document.getObjValD "declarations") "values").toOption.getD []).filterMap fun v => (do
    let local_ ← (← v.getObjVal? "binding").getObjValAs? String "local"
    let q ← v.getObjVal? "declaration"
    return (local_, ← q.getObjValAs? String "module", ← q.getObjValAs? String "name")).toOption

/-- **The names a module's document leaves unbound for a read of one of its
names**: where the document binds `name` nowhere (no function, no function
it could not lower, no name its top-level code binds), that name; else each
name the code the read reaches mentions (`name`'s functions, the functions
they mention, transitively, and the top-level code where one of them reads
a name it binds) that the document binds nowhere, its values included (its
imports and the globals it reads), each with the module it is read in. A
value the document imports from another module of the fragment is followed
there the same way. A module the fragment does not list (a declaration
alone) binds every name it declares. -/
def unboundReads (sc : ImportScope) (location name : String) : List (String × String) := Id.run do
  let mut pending : List (String × String) := [(location, name)]
  let mut seen : List (String × String) := []
  let mut out : List (String × String) := []
  for _ in [0:sc.modules.length * 64 + 1] do
    let some (l, n) := pending.head? | break
    pending := pending.drop 1
    if seen.contains (l, n) then continue
    seen := seen ++ [(l, n)]
    let some m := sc.modules.find? (·.location == l) | continue
    let some decoded := sc.code[l]? | continue
    let .ok dm := decoded.get | continue
    let (fs, init) := (dm.functions, dm.init)
    let values := documentValues m.document
    let owned := init.flatMap Fragment.Stmt.bound
    let own := fs.map (·.name) ++ m.absent.map (·.1) ++ owned
    if !own.contains n then
      out := out ++ [(l, n)]
      continue
    -- The code the read reaches: functions by name, the top-level code
    -- where a name it binds is reached.
    let intrinsic := fun (x : String) => x.startsWith "%" || x.startsWith "?" || x == "this"
    let mut set := [n]
    let mut withInit := owned.contains n
    let mut mentions : List String := []
    for _ in [0:fs.length + 2] do
      -- (a name the body declares at its top level binds the whole body,
      -- a closure reading it before its declaration included)
      let bodies := (fs.filter fun f => set.contains f.name).flatMap fun f =>
        (Fragment.stmtsFreeNames f.body).filter fun x =>
          !(f.params.map (·.name)).contains x && !(f.body.flatMap Fragment.Stmt.bound).contains x
      let found := ((if withInit then Fragment.stmtsFreeNames init else []) ++ bodies).eraseDups.filter
        (!intrinsic ·)
      let reachesInit := withInit || found.any owned.contains
      let next := (set ++ found.filter (fs.map (·.name)).contains).eraseDups
      let done := next.length == set.length && reachesInit == withInit
      set := next
      withInit := reachesInit
      mentions := found
      if done then break
    for x in mentions do
      if own.contains x then continue
      match values.find? (·.1 == x) with
      | some (_, l', n') => pending := pending ++ [(l', n')]
      | none => out := out ++ [(l, x)]
  return out.eraseDups

/-- Each import of the importer whose declaration names a module of the
fragment, by its local name, with the names that module's document leaves
unbound for it (`unboundReads`), where there are any. -/
def unboundImports (sc : ImportScope) (ast : Json) : List (String × List (String × String)) :=
  if sc.modules.isEmpty then [] else
  (documentValues ast).filterMap fun (local_, l, n) =>
    if !sc.modules.any (·.location == l) then none else
    match unboundReads sc l n with
    | [] => none
    | us => some (local_, us)

/-- The plans with each unit that reads an import of `unbound` refused, at
the first call of it in the unit's code, else at the unit: `unbound name
<name> in <module>, read through the import '<local>'`. -/
def FilePlans.refuseUnbound (f : FilePlans) (unbound : List (String × List (String × String))) : FilePlans :=
  if unbound.isEmpty then f else
  { f with plans := f.plans.zipIdx.map fun (p, j) =>
    match (f.fr.captureNames j).findSome? fun n => (unbound.lookup n).map (n, ·) with
    | none => p
    | some (n, us) =>
      let (l, x) := us.head?.getD ("", n)
      let reason := s!"unbound name {x} in {l}, read through the import '{n}'"
      let at_ := (f.fr.units[j]?).bind fun (fn, _, _) =>
        ((Fragment.stmtsCallees fn.body).find? (·.2.2.1 == n)).map (·.2.1)
      .error (match at_ with
        | some (a, b) => s!"source refusal at [{a},{b}): {reason}"
        | none => reason) }

/-- **The proposals a group's planning gave its members** (`fragmentPlansCore`'s
`PassProposals.proposals`): each function member, async ones aside, at the
footprint its claims state where more than the ordinary effect, else none
(read at its written effect or `top`). -/
def FilePlans.groupProposals (f : FilePlans) (i : Nat) : List (String × Option StandIn) :=
  (f.fr.group i).filterMap fun j => match f.fr.units[j]? with
    | some (g, _, none) => if g.async then none else
      some (g.name, (f.fr.d.functions.find? (·.name == g.name)).bind fun c =>
        if c.footprint == .top && !c.onThrow && c.resultFootprint == .top && c.returnAlias.isNone && !c.fresh && !c.freshRegion && !c.freshObj && c.poly.isNone && !c.preservesPublic then none
        else some (StandIn.ofFormat g.name c.footprint c.onThrow c.resultFootprint c.returnAlias c.fresh c.freshRegion c.freshObj c.poly c.preservesPublic))
    | _ => none

/-- The module scope and unbound import reads depend only on the fragment.
A file worker shares this value across the groups it checks. -/
structure PlanImports where
  scope : ImportScope
  code : Thunk (Except String ImporterCode)
  unbound : List (String × List (String × String))
  reads : Option (Bool × Except String (List (String × FragmentRead))) := none

def planImportsIn (ast : Json) (sc : ImportScope) : PlanImports :=
  ⟨sc, Thunk.mk fun _ => decodeImporter ast, unboundImports sc ast, none⟩

/-- `planImportsIn` with module reads precomputed and `ast`'s `"modules"`
array dropped, so the worker does not retain transitive module documents. -/
def planImportsSlim (ast : Json) (sc : ImportScope) : PlanImports :=
  let ast' := ast.setObjVal! "modules" (Json.arr #[])
  let hasModules := !sc.modules.isEmpty
  let entries : Except String (List (String × FragmentRead)) :=
    if !hasModules then .ok []
    else (jField ast' "declarations").map (documentReadsEntries sc.modules sc.code)
  { scope := ⟨[], {}⟩
    code := Thunk.mk fun _ => decodeImporter ast'
    unbound := unboundImports sc ast'
    reads := some (hasModules, entries) }

def planImports (ast : Json) : Except String PlanImports :=
  (ImportScope.of ast).map (planImportsIn ast)

/-- The reads of a selected group, with their established effects and
provider identities, and the file's unbound reads. -/
structure GroupImports where
  reads : List FragmentRead
  qualified : List (String × QualifiedEffect)
  depends : List (String × List String)
  unbound : List (String × List (String × String))

def groupImports (imports : Except String PlanImports) (ast : Json) (names : Option (List String))
    (standIns : StandIns) (established : Established) : Except String GroupImports := do
  let ctx ← imports
  let reads ← if established.isEmpty then pure [] else
    match ctx.reads with
    | some (hasModules, entries) =>
      importerReadsFromEntries hasModules entries names
        (standIns.imports.map StandIn.name) (standIns.functions.map StandIn.name) ctx.code
    | none =>
      importerReads ctx.scope ast names (standIns.imports.map StandIn.name) (standIns.functions.map StandIn.name) ctx.code
  let rs := readsOf reads established
  return ⟨reads, rs.map (·.1), rs.map (·.2), ctx.unbound⟩

/-- Elaboration at the group's imports, followed by row and binding checks. -/
def GroupImports.plan (imports : GroupImports) (ast : Json) (fileKey : String) (budget : PositiveCertificates.SearchBudget)
    (names : Option (List String)) (standIns : StandIns) (force : List String) (established : Established)
    (tables : List (String × RowTable)) (front : Option (PlanningFront force))
    (known : List (String × Option StandIn)) (interfaceSlots : Bool := false) :
    Except String (FilePlans × Option (PlanningFront force)) := do
  let (f, updated) ← fragmentPlansAndFront ast fileKey budget names standIns force imports.qualified imports.depends
    (front := front) (interfaceSlots := interfaceSlots) (known := known)
  return ((f.refuseRows imports.reads established tables).refuseUnbound imports.unbound, updated)

/-- The importer planned with the scope and unbound reads of this fragment. -/
def fragmentPlansFromInterfaces (ast : Json) (fileKey : String) (budget : PositiveCertificates.SearchBudget)
    (names : Option (List String)) (standIns : StandIns) (force : List String) (established : Established)
    (tables : List (String × RowTable) := []) (front : Option (PlanningFront force) := none)
    (known : List (String × Option StandIn) := []) :
    Except String FilePlans :=
  do
  let imports ← groupImports (planImports ast) ast names standIns established
  return (← imports.plan ast fileKey budget names standIns force established tables front known).1

/-- Direct invocation uses the same canonical component computation as
stored interfaces. Its result is local to this invocation. -/
def fragmentPlansWithModules (ast : Json) (fileKey : String) (budget : PositiveCertificates.SearchBudget)
    (names : Option (List String)) (standIns : StandIns := {}) (force : List String := [])
    (prepare : String → FilePlans → FilePlans := fun _ f => f)
    (check : FilePlans → List Nat → List String × Except String (List String) := fun _ _ => ([], .error "not checked")) :
    Except String (FilePlans × List ModuleVerdict × List String) := do
  let needs ← requestedInterfaceNeeds (← ImportScope.of ast) ast names
    (standIns.imports.map StandIn.name) (standIns.functions.map StandIn.name)
  -- The components in order, each established from the entries of those
  -- before it.
  let (established, verdicts, notes, tables) := (interfaceComponents needs).foldl (init := (([] : Established),
      ([] : List ModuleVerdict), ([] : List String), ([] : List (String × RowTable)))) fun (est, vs, ns, ts) component =>
    let (es, vs', ns', ts') := establishFold budget force prepare check ts component (est, [], [], [])
    (es, vs ++ vs', ns ++ ns', ts ++ ts')
  let f ← fragmentPlansFromInterfaces ast fileKey budget names standIns force established tables
  return (f, verdicts, notes)

/-- `fragmentPlansWithModules`' importer plans, its module units unchecked:
every import at its declared type or stand-in. -/
def fragmentPlans (ast : Json) (fileKey : String) (budget : PositiveCertificates.SearchBudget)
    (names : Option (List String)) (standIns : StandIns := {}) (force : List String := []) : Except String FilePlans :=
  fragmentPlansCore ast fileKey budget names standIns force

end Verification.SourceClaimJson
