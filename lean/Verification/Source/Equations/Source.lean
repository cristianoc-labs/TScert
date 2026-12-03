module

public import Verification.Source.Equations.Annotations

public section

/-! Section references follow `RECURSIVE-EQUATIONS.md`. -/
namespace Verification.EquationLowering
open Lean EquationGraphs PositiveGraphs PositiveNormalization PositiveRules PositiveCertificates
  CallEffects

/-! ### Lowering a source for the source path -/

/-- The constructor that supplies a class binding's type parameters. A
class without static fields may bind its internal constructor directly. -/
def classConstructor (bindings : Array Json) (binding : Json) : Json := Id.run do
  let init := binding.getObjValD "init"
  let some name := (binding.getObjValAs? String "name").toOption | return init
  let name := Json.str (name ++ ".[[class]]")
  if kindOf init != some "id" || init.getObjValD "name" != name then return init
  return ((bindings.find? fun b => b.getObjValD "name" == name).map (·.getObjValD "init")).getD init

private partial def explicitConstructorNames (j : Json) : List String :=
  match j with
  | .arr xs => xs.toList.flatMap explicitConstructorNames
  | .obj fields =>
    let here := if kindOf j == some "new" && (j.getObjValAs? (Array Json) "typeArgs").toOption.any (!·.isEmpty) then
      ((j.getObjValD "callee").getObjValAs? String "name").toOption.filter (·.endsWith ".[[class]]")
    else none
    here.toList ++ fields.toList.flatMap (fun (_, v) => explicitConstructorNames v)
  | _ => []

/-- A generic module value's type, its binders their name placeholders: a
function's signature (receiver, parameters, rest element, result, effect and
optional type-guard promise), a construct signature (parameters and result),
or any other type. -/
inductive GenericType where
  | function (receiver : Option Union) (params : List Union) (rest : Option Union) (result : Union)
      (effect : CallEffects.Effect := .ordinary)
      (guard : Option (CallEffects.TypePromise × Union) := none)
  /-- A generic class: its construct signatures, each its parameters, result
  and effect, every instance meeting all of them, and its static fields,
  each readonly or not, which name none of its binders. -/
  | construct (signatures : List (List Union × Union × CallEffects.Effect))
      (statics : List (PropKey × Bool × Union) := [])
  | other (type : Union)

def GenericType.map (f : Union → Union) : GenericType → GenericType
  | .function r ps e res eff g =>
      .function (r.map f) (ps.map f) (e.map f) (f res) eff (g.map fun (p, u) => (p, f u))
  | .construct ss fs => .construct (ss.map fun (ps, res, e) => (ps.map f, f res, e))
      (fs.map fun (k, r, t) => (k, r, f t))
  | .other t => .other (f t)

/-- Replace a generic function's closed footprint, throw bound, and fresh flag
when its effect states no argument regions (matching `ordinarySlots`). -/
def GenericType.withClosed (fp : Footprints.Closed) (onThrow : Bool) (fresh : Bool := false) :
    GenericType → GenericType
  | .function r ps e res eff g =>
      let eff' := if !eff.schema.normal.frame.nonClasses.isEmpty then eff
        else CallEffects.Effect.ofStated fp eff.promise onThrow (eff.schema.normal.freshResult || fresh)
          eff.pre eff.schema.normal.facts []
      .function r ps e res eff' g
  | t => t

/-- A generic module value: a generic module function, a generic class or a
generic imported value. Its type and its binders' bounds have the binders
as their name placeholders; an instance substitutes them
(`EquationStore.rebind`). -/
structure GenericValue where
  name : String
  pos : Span
  binders : List String
  /-- Source binders with no written bound, for inference proposals. -/
  widenBinders : List String := []
  resolution : List ResolutionSlots
  type : Except String GenericType
  bounds : List (String × Option Union)
  /-- The binders typing both a value and a rest's argument lists: each one's
  rest is its packed name's placeholder, which an instance gives the argument
  lists of the binder's array (`packedName`). -/
  packed : List String := []
  /-- Whether this generic value is a function declared in this module (not
  an import or generic class), whose footprint proposals update its closed
  effect (`Front.withStandIns`). -/
  ownFunction : Bool := false

/-- A source lowered for the source path. -/
structure SourceLowering where
  /-- The store the units grow: the heads, hash-consed and compacted. -/
  store : State
  /-- Each annotation, by its path in the function tree. -/
  annotations : List (String × Union)
  /-- Each array or tuple annotation's parts, by its path. -/
  arrays : List (String × ArrayParts)
  /-- Each imported value's type, by its local name, with its span. -/
  values : List (String × Span × Union)
  generics : List GenericValue
  /-- Each generic unit's binders, by its path: an owned parameter of the
  unit's head, with its declared bound over those parameters (`enterUnit`). -/
  units : List (String × List (String × Tree × Option Union))
  /-- The module initialization's binders: every generic class's, one per
  name, the first class's. -/
  initBinders : List (String × Tree × Option Union)
  /-- The claims document, its label lists spelled as trees (§9.2). -/
  claims : Json

/-- A generic value's type term: a function or construct signature by its
parts, so that several instances conjoin as one callable; any other type
whole. A rest is the pack of its element (`lowerRest`). -/
def genericType (ctx : Ctx) (term : Json) : M GenericType := do
  match (term.getObjValAs? String "k").toOption with
  | some "function" =>
    fieldsExactly term ["k", "receiver", "params", "rest", "result", "effect", "span"]
    let effect : CallEffects.Effect ← fromJson? (← field term "effect")
    let recv ← field term "receiver"
    let receiver ← if recv == .null then pure none else some <$> lowerType ctx recv
    let params ← (← arr term "params").toList.mapM (lowerType ctx)
    let restTerm ← field term "rest"
    -- A rest is its element's claim; a pack binder has no claim form.
    if kindOf restTerm == some "pack" then return .other (← lowerType ctx term)
    let rest ← if restTerm == .null then pure none else some <$> lowerType ctx restTerm
    return .function receiver params rest (← lowerType ctx (← field term "result")) effect
  | some "constructor" => constructorType term
  -- Several construct signatures of one generic class, under its binders:
  -- each a construct signature, all with the same static fields.
  | some "intersection" =>
    let parts ← arr term "parts"
    if parts.isEmpty || !parts.all (kindOf · == some "constructor") then return .other (← lowerType ctx term)
    fieldsExactly term ["k", "parts", "span"]
    let forms ← parts.toList.mapM constructorType
    let mut signatures := []
    let mut statics : Option (List (PropKey × Bool × Union)) := none
    for form in forms do
      match form with
      | .construct ss fs =>
        if statics.isSome && statics != some fs then
          throw s!"{ctx.site}: a generic class's construct signatures state the same static fields"
        statics := some fs
        signatures := signatures ++ ss
      | _ => return .other (← lowerType ctx term)
    return .construct signatures (statics.getD [])
  | _ => return .other (← lowerType ctx term)
where
  constructorType (term : Json) : M GenericType := do
    let hasStatics := (term.getObjVal? "statics").isOk
    fieldsExactly term (["k", "params", "rest", "result", "effect", "span"] ++
      (if hasStatics then ["statics"] else []))
    let effect : CallEffects.Effect ← fromJson? (← field term "effect")
    if (← field term "rest") != .null then return .other (← lowerType ctx term)
    let params ← (← arr term "params").toList.mapM (lowerType ctx)
    let statics ← if !hasStatics then pure [] else (← arr term "statics").toList.mapM fun f => do
      let readonly := (f.getObjVal? "readonly").isOk
      fieldsExactly f (["name", "type"] ++ (if readonly then ["readonly"] else []))
      if readonly then
        if (← field f "readonly") != .bool true then
          throw s!"{ctx.site}: a static field's readonly mark is `true`, left out otherwise"
      return (← PropKey.decode (← field f "name"), readonly, ← lowerType ctx (← field f "type"))
    return .construct [(params, ← lowerType ctx (← field term "result"), effect)] statics

/-- A type term with each rest typed by one of `names` typed by its packed
name instead. A nested scheme binding the name hides it. -/
partial def renamePacks (names : List String) (j : Json) : Json :=
  if names.isEmpty then j else
  match j with
  | .obj kvs =>
    if kindOf j == some "pack" then
      let operand := j.getObjValD "of"
      match kindOf operand, operand.getObjValAs? String "name" with
      | some "binder", .ok n =>
        if names.contains n then j.setObjVal! "of" (operand.setObjVal! "name" (.str (packedName n))) else j
      | _, _ => j.setObjVal! "of" (renamePacks names operand)
    else
      let hidden := if kindOf j == some "scheme" then
        ((j.getObjValAs? (Array Json) "binders").toOption.getD #[]).toList.filterMap
          fun b => (b.getObjValAs? String "name").toOption
        else []
      let inner := names.filter (!hidden.contains ·)
      Json.mkObj (kvs.toList.map fun (k, v) => (k, renamePacks inner v))
  | .arr xs => .arr (xs.map (renamePacks names))
  | j => j

/-- A module function's rest typed by one of its own type parameters,
`...args: T` (`{"k":"pack","of":{"k":"binder","name":"T"}}`): that parameter's
name and declared bound. -/
def packRest (f : Json) : Option (String × Json) := do
  let .ok params := f.getObjValAs? (Array Json) "params" | none
  let p ← params.back?
  if !(p.getObjVal? "rest").isOk then none
  let ty := p.getObjValD "type"
  if kindOf ty != some "pack" then none
  let of := ty.getObjValD "of"
  if kindOf of != some "binder" then none
  let .ok n := of.getObjValAs? String "name" | none
  let .ok tps := f.getObjValAs? (Array Json) "typeParams" | none
  let tp ← tps.find? fun tp => tp.getObjValD "name" == .str n
  return (n, tp.getObjValD "bound")

/-- A module function as its body sees it: a rest typed by its own type
parameter is the array the call collects at that parameter's bound, the
elements every instance's argument list has (EXPRESSION-TYPING.md, "Judgments
and constructor views"). Its signature keeps the pack. -/
def restView (f : Json) : Json :=
  match packRest f, f.getObjValAs? (Array Json) "params" with
  | some (_, bound), .ok params =>
    let last := params.back!
    f.setObjVal! "params" (.arr (params.pop.push (last.setObjVal! "type" bound)))
  | _, _ => f

/-- Lower a generic module value's pieces with its binders as placeholders.
Its declared bounds are checked at each instance a call names
(`Scheme.moduleInstances`), not here. -/
private def decodeStatedJson (j : Json) (specJ : Option Json := none) : Except String (Option EffectJson.StatedEffect) :=
  if j == .null then
    if specJ.isSome then throw "a stated effect specification requires stated exits"
    else pure none
  else do
    let s ← EffectJson.StatedEffect.ofExits (← EffectCodec.decodeExits j)
    let spec ← specJ.mapM EffectCodec.decodeSpec
    pure (some { s with spec })

private def bodyModulePath (module : String) : Bool :=
  let ends := fun (x : String) => module.endsWith x
  (ends ".ts" || ends ".mts" || ends ".cts" || ends ".tsx" || ends ".js" || ends ".mjs" || ends ".cjs") &&
    !(ends ".d.ts" || ends ".d.mts" || ends ".d.cts")

/-- Strip uncertified caller-assumed effects from a generic import of a module
with a body (matching `ordinaryImport`), keeping preconditions. -/
private partial def stripBodyGenericType (term : Json) : Except String Json := do
  match (term.getObjValAs? String "k").toOption with
  | some "function" =>
    let effect : CallEffects.Effect ← fromJson? (← field term "effect")
    let ordinary : CallEffects.Effect :=
      { CallEffects.Effect.ofFootprint .top with pre := effect.pre, requires := effect.requires }
    if ordinary == effect then pure term
    else pure (term.setObjVal! "effect" (← EffectJson.effectJson ordinary))
  | some "intersection" =>
    let parts ← arr term "parts"
    let parts' ← parts.mapM stripBodyGenericType
    pure (term.setObjVal! "parts" (.arr parts'))
  | _ => pure term

private def genericOf (name : String) (pos : Span) (path : String) (node : Json) (tps : Array Json)
    (type : List (String × Binding) → M GenericType) (packed : List String := [])
    (ownFunction : Bool := false) : M GenericValue := do
  let (scope, _) ← bindNames [] [] node tps
  let scope := (← packed.mapM fun n => do
    return (packedName n, ({ pack := true, value := [← placeholder (packedName n) .arguments] } : Binding))) ++ scope
  let parameters ← sourceParameters tps
  let binders := parameters.flatMap fun (n, r) => ResolutionWire.ownedNames n r
  let t ← tryCatch (do return Except.ok (← type scope)) fun e => pure (.error e)
  let bounds ← tps.toList.mapM fun p => do
    let n ← (str p "name" : Except String String)
    let b := p.getObjValD "bound"
    let ctx : Ctx := { binders := scope, site := s!"{path}: the bound of {n}" }
    if (scope.lookup n).any (·.pack) then
      if b == .null then throw s!"{path}: an argument pack needs its bound"
      return (n, some (← packBound ctx b))
    if b == .null then return (n, some [← ground "source" sourceValueClauses])
    return (n, some (← lowerType ctx b))
  let widenBinders := tps.toList.filterMap fun p =>
    if p.getObjValD "bound" == .null then (p.getObjValAs? String "name").toOption else none
  return { name, pos, binders, widenBinders, resolution := ResolutionWire.groups parameters, type := t, bounds, packed, ownFunction }

/-- Everything the source path lowers, in one run: the declarations, every
annotation, the imported values, the generic units' binders, the producer's
rows and the claims. -/
def lowerSource (ast claims : Json) : M (List (String × Union) × List (String × Span × Union) ×
    List GenericValue × List (String × List (String × Tree × Option Union)) ×
    List (String × Tree × Option Union) × Json) := do
  primitives
  let ds := (← get).doc
  let excluded ← match ds[0]? with
    | some d =>
      if ImplicitDependency.arrayProto.selects d.identity then
        let names ← (← arr d.expression "fields").mapM fun f => do PropKey.decode (← field f "name")
        pure (RequestJson.arrayExcludedKeys names.toList)
      else pure (RequestJson.arrayExcludedKeys [])
    | none => pure (RequestJson.arrayExcludedKeys [])
  modify fun s => { s with excluded }
  -- Every declaration: heads now, aliases where they are used.
  for i in [:ds.size] do
    if ds[i]!.isHead then let _ ← declHead i
  -- The built-in array prototype.
  let proto ← protoLabel
  modify fun s => { s with proto := match proto with | .app h _ => some h | _ => none }
  -- A document listing `ArrayProto` states the built-ins, whatever its
  -- code lowers: the store's arrays, their prototype and their `unknown`.
  if ds[0]?.any (ImplicitDependency.arrayProto.selects ·.identity) then
    modify fun s => { s with arrays := true }
    let _ ← ground "unknown" [.source]
  drain
  -- Every written application's bound obligations.
  for entry in ← arr (ast.getObjValD "declarations") "applications" do
    writtenObligations entry
  let functionTrees := (ast.getObjValAs? (Array Json) "functions").toOption.getD #[]
  let annotations ← walk "/functions" [] [] (.arr (functionTrees.map restView))
  -- Generic module functions: their binders, and their types at them.
  let mut generics : List GenericValue := []
  let mut units : List (String × List (String × Tree × Option Union)) := []
  for (f, i) in functionTrees.toList.zipIdx do
    let tps := (f.getObjValAs? (Array Json) "typeParams").toOption.getD #[]
    if tps.isEmpty then continue
    let path := s!"/functions/{i}"
    let _ ← enterUnit path [] (restView f) tps
    units := units ++ [(path, (((← get).unitBinders.lookup path).getD []))]
    let name ← str f "name"
    let pos ← (fromJson? (← field f "namePos") : Except String Span)
    -- A declaration with overloads, one unit per overload: its value is
    -- generic once, at every overload's signature under the binders they
    -- share, as an imported declaration with overloads is.
    let overloads := functionTrees.toList.filter fun g => g.getObjValD "name" == .str name
    if overloads.length > 1 then
      if functionTrees.toList.take i |>.any (·.getObjValD "name" == .str name) then continue
      generics := generics ++ [← genericOf name pos path f tps fun scope => do
        let ctx : Ctx := { binders := scope, site := path }
        let parts ← overloads.mapM fun g => do
          let params ← arr g "params"
          if params.any (fun p => (p.getObjVal? "rest").isOk || p.getObjValD "type" == .null) ||
              g.getObjValD "retType" == .null then
            throw s!"{path}: an overload's type needs every parameter's annotation and its result's, and no rest"
          return Json.mkObj [("k", .str "function"), ("receiver", .null),
            ("params", .arr (params.map (·.getObjValD "type"))), ("rest", .null),
            ("result", g.getObjValD "retType"), ("effect", ← EffectJson.effectJson CallEffects.Effect.ordinary),
            ("span", g.getObjValD "namePos")]
        return .other (← lowerType ctx (Json.mkObj [("k", .str "intersection"), ("parts", .arr parts.toArray),
          ("span", toJson pos)]))]
      continue
    generics := generics ++ [← genericOf name pos path f tps (ownFunction := true) fun scope => do
      -- Its signature by its parameters' annotations, stated effect,
      -- precondition, postcondition and guard (matching `moduleArrow`).
      let ctx : Ctx := { binders := scope, site := path }
      let stated ← decodeStatedJson (← field f "stated") (f.getObjVal? "statedSpec").toOption
      let reqs : List HeapKnowledge.IndexFact ← fromJson? (← field f "requires")
      let ens : List HeapKnowledge.IndexFact ← fromJson? (← field f "ensures")
      let effect := match stated with
        | some s =>
          let base := if !s.regions.isEmpty then CallEffects.Effect.ofStated s.closed none s.onThrow false reqs ens s.regions
            else CallEffects.Effect.ofStated s.closed none s.onThrow s.fresh reqs ens []
          { base with spec := s.spec }
        | none => CallEffects.Effect.ofStated .top none false false reqs ens []
      -- A rest typed by its own type parameter is that parameter as an
      -- argument pack, which each call instantiates.
      if (packRest f).isSome then
        let params ← arr f "params"
        if params.any (·.getObjValD "type" == .null) || f.getObjValD "retType" == .null then
          throw s!"{path}: a generic module function's type needs every parameter's and its result's annotation"
        let (recv, restParams) := match params.toList with
          | p :: ps => if (p.getObjValAs? String "name").toOption == some "this" then (p.getObjValD "type", ps.toArray)
              else (.null, params)
          | [] => (.null, params)
        return .other (← lowerType ctx (Json.mkObj [("k", .str "function"), ("receiver", recv),
          ("params", .arr (restParams.pop.map (·.getObjValD "type"))), ("rest", restParams.back!.getObjValD "type"),
          ("result", f.getObjValD "retType"), ("effect", ← EffectJson.effectJson effect),
          ("span", toJson (← (fromJson? (← field f "namePos") : Except String Span)))]))
      let rawParams ← arr f "params"
      let (receiver, paramList) ← match rawParams.toList with
        | p :: ps =>
          if (p.getObjValAs? String "name").toOption == some "this" then do
            let ty ← field p "type"
            if ty == .null then
              throw s!"{path}: a generic module function's type needs every parameter's annotation"
            pure (some (← lowerType ctx ty), ps)
          else pure (none, rawParams.toList)
        | [] => pure (none, [])
      let mut params := []
      let mut rest := none
      for p in paramList do
        let ty ← field p "type"
        if ty == .null then
          throw s!"{path}: a generic module function's type needs every parameter's annotation"
        if (p.getObjVal? "rest").isOk then
          if kindOf ty != some "array" || (← bool ty "readonly") then
            throw s!"{path}: a generic module function's rest parameter needs a mutable array contract"
          rest := some (← lowerType ctx (← field ty "element"))
        else params := params ++ [← lowerType ctx ty]
      let result ← field f "retType"
      if result == .null then throw s!"{path}: a generic module function's type needs its result's annotation"
      let guardVal ← field f "guard"
      let guard ← if guardVal == .null then pure none else do
        fieldsExactly guardVal ["param", "asserts", "type", "span"]
        let some gp := (← field guardVal "param").getNat?.toOption | throw s!"{path}: a guard's parameter is a position"
        let asserts ← bool guardVal "asserts"
        let gty ← lowerType ctx (← field guardVal "type")
        pure (some (if asserts then CallEffects.TypePromise.asserts gp else .guards gp, gty))
      return .function receiver params rest (← lowerType ctx result) effect guard]
  let init := ast.getObjValD "init"
  let targets := explicitConstructorNames init
  let constructorPacks ← ((init.getArr?.toOption.getD #[]).toList.flatMap fun st =>
    ((st.getObjValAs? (Array Json) "bindings").toOption.getD #[]).toList).flatMapM fun b => do
      if !(b.getObjValAs? String "name").toOption.any targets.contains then return []
      let ctor := b.getObjValD "init"
      let params := (ctor.getObjValAs? (Array Json) "typeParams").toOption.getD #[]
      let names ← sourceNames params
      names.filterM fun n => binderPacked n ctor
  modify fun s => { s with constructorPacks := constructorPacks.eraseDups }
  let _classes ← classScope init
  let initBinders := ((← get).unitBinders.reverse.filter (·.1.startsWith "/init/")).flatMap (·.2)
    |>.foldl (fun (acc : List (String × Tree × Option Union)) (n, t, B) =>
      if (acc.lookup n).isSome then acc else acc ++ [(n, t, B)]) []
  -- The top-level code reads every generic class's binders by name, each
  -- with its declared bound, as a class's own code does.
  let ctors : List Json := match init with
    | .arr sts => sts.toList.flatMap fun st => match st.getObjVal? "bindings" with
      | .ok (.arr bs) => bs.toList.filterMap fun b =>
        let c := b.getObjValD "init"
        if (c.getObjValAs? String "k").toOption == some "ctor" &&
            ((c.getObjValAs? (Array Json) "typeParams").toOption.getD #[]).size > 0 then some c else none
      | _ => []
    | _ => []
  let (initScope, initBounds) ← ctors.foldlM (fun (acc : List (String × Binding) × List (Tree × Union)) c => do
    let tps := (c.getObjValAs? (Array Json) "typeParams").toOption.getD #[]
    let (scope, bounds) ← bindNames [] [] c tps
    let fresh := scope.filter fun (n, _) => (acc.1.lookup n).isNone
    return (acc.1 ++ fresh, acc.2 ++ bounds.filter fun (q, _) => !acc.2.any (·.1 == q))) ([], [])
  let initAnnotations ← walk "/init" initScope initBounds init
  -- Generic classes: their construct signatures at their binders.
  let .arr sts := init | throw "the module initialization is a list"
  for (st, si) in sts.toList.zipIdx do
    if (st.getObjValAs? String "k").toOption != some "const" then continue
    let .ok (.arr bs) := st.getObjVal? "bindings" | continue
    for (b, bi) in bs.toList.zipIdx do
      let ctor := classConstructor bs b
      if (ctor.getObjValAs? String "k").toOption != some "ctor" then continue
      let tps := (ctor.getObjValAs? (Array Json) "typeParams").toOption.getD #[]
      if tps.isEmpty then continue
      let path := s!"/init/{si}/bindings/{bi}"
      let name ← str b "name"
      let pos ← (fromJson? (← field b "namePos") : Except String Span)
      -- A binder typing both a value and a rest's argument lists in the
      -- class's construct signature: its rest reads its packed name, which
      -- each instance gives the argument lists of its array (`instancePack`).
      let packed := tps.toList.filterMap fun p => do
        let n ← (p.getObjValAs? String "name").toOption
        let u := binderUse n (b.getObjValD "annot")
        if u.pack && u.value then some n else none
      generics := generics ++ [← genericOf name pos path ctor tps (packed := packed) fun scope => do
        genericType { binders := scope, site := s!"{path}/annot" } (← field b "annot")]
  -- Imported values: a generic one is instantiated at each call.
  let mut values := []
  let document := ast.getObjValD "declarations"
  for (v, vi) in ((document.getObjValAs? (Array Json) "values").toOption.getD #[]).toList.zipIdx do
    fieldsExactly v ["binding", "declaration", "construct", "typeParams", "type"]
    let binding ← field v "binding"
    fieldsExactly binding ["local", "imported", "specifier", "span"]
    let name ← str binding "local"
    let span ← (fromJson? (← field binding "span") : Except String Span)
    let _ ← bool v "construct"
    let path := s!"/declarations/values/{vi}"
    let tps ← arr v "typeParams"
    if tps.isEmpty then
      values := values ++ [(name, span, ← lowerType { site := path } (← field v "type"))]
    else
      -- A binder typing both a value and a rest's argument lists: its rest
      -- reads its packed name (EXPRESSION-TYPING.md, "Judgments and constructor
      -- views").
      let packed := tps.toList.filterMap fun p => do
        let n ← (p.getObjValAs? String "name").toOption
        let u := binderUse n (v.getObjValD "type")
        if u.pack && u.value then some n else none
      let decl ← field v "declaration"
      let modPath := (decl.getObjValAs? String "module").toOption.getD ""
      let v := renamePacks packed v
      let v ← if bodyModulePath modPath then do
          pure (v.setObjVal! "type" (← stripBodyGenericType (← field v "type")))
        else pure v
      let _ ← enterUnit path [] v tps
      units := units ++ [(path, (((← get).unitBinders.lookup path).getD []))]
      let generic ← genericOf name span path v tps (packed := packed) fun scope => do
        genericType { binders := scope, site := path } (← field v "type")
      generics := generics ++ [generic]
  -- The stable non-thenable family resolution descriptors are relative to:
  -- the intrinsic module's `%Stable%`, by its declaration identity.
  for d in ds do
    if ImplicitDependency.stable.selects d.identity then
      if !d.parameters.isEmpty || !d.bases.isEmpty then
        throw "the stable-value intrinsic takes no parameters"
      let stable ← lowerType { site := "/declarations/definitions/%Stable%" } d.expression
      modify fun s => { s with nativeStable := some stable }
  -- The producer's rows and the claims.
  let types ← arr claims "types"
  let P ← (producerRows types : Except String ProducerRows)
  modify fun s => { s with rows := P }
  -- Rows 0 to 3 are the primitive values: null, true, false, undefined.
  let primitives : List (GraphRow Nat) := [.clauses [.nul], .clauses [.boolLit true],
    .clauses [.boolLit false], .clauses [.undef]]
  if types.toList.take 4 != primitives.map toJson then
    throw "invalid source claims: the type table must start with the primitives"
  let claims ← documentForm (fun A => do return unionJson (← claimUnion [] A)) claims
  drain
  -- Every producer row has its head before the heads are hash-consed, so a
  -- row equal to a declaration's literal is merged with it (§8.1) whether or
  -- not a unit's elaboration names it first. A row whose lowering is refused
  -- is left to the unit that names it, which meets the refusal there.
  for n in [4:P.rows.size] do
    let saved ← get
    try
      let _ ← rowHead n
      drain
    catch _ => set saved
  return (annotations ++ initAnnotations, values, generics, units, initBinders, claims)


end Verification.EquationLowering
