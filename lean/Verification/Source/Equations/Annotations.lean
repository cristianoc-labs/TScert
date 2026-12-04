module

public import Verification.Source.Equations.Core
public import Verification.Source.ResolutionWire

@[expose] public section

/-! Section references follow `RECURSIVE-EQUATIONS.md`. -/
namespace Verification.EquationLowering
open Lean EquationGraphs PositiveGraphs PositiveNormalization PositiveRules PositiveCertificates
  CallEffects

/-! ### Units and annotations -/

/-- The fields of the function tree that hold a source annotation. -/
def annotationFields : List String :=
  ["annot", "functionType", "bagType", "type", "result", "bound", "retType", "domain"]

/-- The terms a unit's scheme reads: its parameters' and result's types and
its binders' bounds. -/
def unitTerms (node : Json) : Json :=
  let tps := (node.getObjValAs? (Array Json) "typeParams").toOption.getD #[]
  let params := (node.getObjValAs? (Array Json) "params").toOption.getD #[]
  .arr (tps.map (·.getObjValD "bound") ++ params.map (·.getObjValD "type") ++
    #[node.getObjValD "retType", node.getObjValD "result", node.getObjValD "type"])

/-- Decode ownership before allocating source input and associated slots. -/
def sourceParameters (tps : Array Json) : Except String (List (String × Option ResolutionWire.Slots)) := do
  let parameters ← tps.toList.mapM fun p => do
    fieldsExactly p ["name", "bound", "resolution"]
    return (← str p "name", ← fromJson? (← field p "resolution"))
  ResolutionWire.validateOwnership parameters
  return parameters

/-- Expanded allocation entries give every source-value slot its source view.
Qualification remains on the owning scheme; associated observation and result
slots have no independent scheme bounds. -/
def expandedSourceParameters (tps : Array Json) : Except String (Array Json) := do
  let parameters ← sourceParameters tps
  return (tps.toList.zip parameters).flatMap (fun (p, (name, slots)) =>
    let entry (n : String) (bound : Json) := Json.mkObj [
      ("name", toJson n), ("bound", bound), ("resolution", .null)]
    entry name (if p.getObjValD "bound" == .null then
      Json.mkObj [("k", .str "atom"), ("name", .str "unknown"), ("span", toJson ([0, 0] : List Nat))]
      else p.getObjValD "bound") ::
      (slots.map fun s => s.names.map (entry ·
        (Json.mkObj [("k", .str "atom"), ("name", .str "unknown"), ("span", toJson ([0, 0] : List Nat))]))).getD []) |>.toArray

def sourceNames (tps : Array Json) : Except String (List String) := do
  return (← sourceParameters tps).flatMap fun (n, s) => ResolutionWire.ownedNames n s

/-- Whether `node`'s terms use the binder `n` as a packed one: as a value and
as a rest's argument lists, or as the argument of a declaration's packed
parameter, whose instance's argument lists the application reads. -/
partial def binderPacked (n : String) (node : Json) : M Bool := do
  let u := binderUse n node
  if u.value && u.pack then return true
  let rec scan : Json → M Bool
    | .obj fields => do
      if fields.toList.lookup "k" == some (.str "reference") then
        let j := Json.obj fields
        if let .ok args := j.getObjValAs? (Array Json) "args" then
          let i ← tryCatch (some <$> referenceIndex j) fun _ => pure none
          if let some i := i then
            let packed ← packedOf i
            for (a, p) in args.toList.zipIdx do
              if packed.contains p && a.getObjValD "k" == .str "binder" &&
                  a.getObjValD "name" == .str n then return true
      for (_, v) in fields.toList do
        if ← scan v then return true
      return false
    | .arr xs => do
      for x in xs.toList do
        if ← scan x then return true
      return false
    | _ => return false
  scan node

/-- Enter a generic unit's binders: the unit is a head of its own, lifted over
the enclosing binders its scheme names, whose binders are `bound(f, A⃗, j)`,
met with its bound when it has one (§8.1). -/
def enterUnit (path : String) (scope : List (String × Binding)) (node : Json) (tps : Array Json) :
    M (List (String × Binding)) := do
  let tps ← expandedSourceParameters tps
  let names ← sourceNames tps
  let ctx : Ctx := { binders := scope, site := path, source := true }
  let named := (mentions names (unitTerms node)).filter fun it => match it with
    | .binder n => (scope.lookup n).isSome
    | _ => false
  let items := liftedItems ctx named
  let args ← items.mapM fun it => (ctxValue ctx it : Except String Union)
  let name := (node.getObjValAs? String "name").toOption.getD path
  -- A binder the unit's terms use both as a value and as a rest's argument
  -- lists is packed: one row, read in both components (EXPRESSION-TYPING.md,
  -- "Packed binders").
  let packed ← names.filterM fun n => binderPacked n node
  let constructorPacks := (← get).constructorPacks
  let split := if kindOf node == some "ctor" then packed.filter constructorPacks.contains else []
  let packed := packed.filter (!split.contains ·)
  let packs := split.map packedName
  let d : Draft :=
    { name, kind := .unit path, kinds := items.map fun _ => .value,
      binders := (names.map fun n => ⟨n, if packed.contains n then .packed else .value⟩) ++
        (packs.map fun n => ⟨n, .arguments⟩) }
  let u ← alloc s!"unit|{path}" d fun u => some (.unit u (liftedCtx ctx items u) node)
  let rigid := names.zipIdx.map fun (n, j) =>
    (n, ({ pack := false, value := [mkBound u args j], packed := packed.contains n } : Binding))
  let mut inner := rigid ++ scope
  let mut bounds : List (Tree × Union) := []
  let mut bounded : List (String × Binding × Option Union) := []
  for (p, (n, r)) in tps.toList.zip rigid do
    let b := p.getObjValD "bound"
    if b == .null then bounded := bounded ++ [(n, r, none)]
    else
      let B ← lowerType { ctx with binders := inner, bounds }
        b
      bounded := bounded ++ [(n, r, some B)]
      inner := (n, { pack := false, value := meetUnions [r.value, B] }) :: inner
      if let [q] := r.value then bounds := bounds ++ [(q, B)]
  -- A packed binder is its row, in both components: its values under its
  -- name, its argument lists under its packed name; its bound is checked at
  -- its instances. A value binder's values are within its bound.
  let packRows := (packs.zipIdx names.length).map fun (n, j) => (n, mkBound u args j)
  let bindings := (bounded.flatMap fun (n, r, B) =>
    if r.packed then [(n, r), (packedName n, { pack := true, value := r.value })] else
    match B with
    | none => [(n, r)]
    | some B => [(n, ({ pack := false, value := meetUnions [r.value, B] } : Binding))]) ++
    packRows.map (fun (n, t) => (n, { pack := true, value := [t] }))
  -- A packed binder, and its argument lists, are its row itself.
  let owned := (bounded.flatMap fun (n, r, B) => match r.value with
    | [t] => if r.packed then [(n, t, none), (packedName n, t, none)] else [(n, t, B)]
    | _ => []) ++ packRows.map (fun (n, t) => (n, t, none))
  modify fun s => { s with scopes := (path, bindings) :: s.scopes, unitBinders := (path, owned) :: s.unitBinders }
  return bindings ++ scope

/-- A node's binders as their name placeholders: what each name stands for
is decided where the unit or closure is checked (`EquationStore.rebind`). A
name used as an argument pack is a placeholder of that kind. -/
def bindNames (scope : List (String × Binding)) (bounds : List (Tree × Union)) (node : Json)
    (tps : Array Json) : M (List (String × Binding) × List (Tree × Union)) := do
  let tps ← expandedSourceParameters tps
  let names ← sourceNames tps
  let constructorPacks := (← get).constructorPacks
  let split := if kindOf node == some "ctor" then constructorPacks else []
  let bound ← names.mapM fun n => do
    let u := binderUse n node
    -- Used as both, a packed binder: a value binder whose rest reads its
    -- argument lists, under its packed name.
    if ← binderPacked n node then
      if split.contains n then return (n, ({ pack := false, value := [← placeholder n .value] } : Binding))
      return (n, ({ pack := false, value := [← placeholder n .packed], packed := true } : Binding))
    let pack := u.pack
    return (n, ({ pack, value := [← placeholder n (if pack then .arguments else .value)] } : Binding))
  let lists : List (String × Binding) ← bound.filterMapM fun (n, b) => do
    if b.packed then return some (packedName n, { pack := true, value := b.value })
    if split.contains n && (← binderPacked n node) then
      return some (packedName n, { pack := true, value := [← placeholder (packedName n) .arguments] })
    return none
  let inner := bound ++ lists ++ scope
  -- A value binder's declared bound, read where an application over it
  -- checks a declaration's bound (`closeObligation`).
  let mut out := bounds
  for (p, (n, b)) in tps.toList.zip bound do
    let t := p.getObjValD "bound"
    if t == .null || b.pack then continue
    let B ← lowerType { binders := inner, bounds := out, site := s!"the bound of {n}", source := true } t
    if let [q] := b.value then out := (q, B) :: out
  return (inner, out)

/-- A written application's bound obligations (SOURCE-CONTRACTS.md, "Written
applications"): its scope's binder groups bound in order, each binder's
fresh name a placeholder bounded by its assumption, and each argument (the
written one or the default) within its parameter's bound at the arguments,
both lowered there, recorded where the application is written. -/
def writtenObligations (entry : Json) : M Unit := do
  fieldsExactly entry ["scope", "reference", "parameters", "args", "bounds", "span", "site"]
  let site ← str entry "site"
  let mut scope : List (String × Binding) := []
  let mut bounds : List (Tree × Union) := []
  for level in ← arr entry "scope" do
    let .arr tps := level | throw s!"{site}: a written application's scope is a list of binder groups"
    (scope, bounds) ← bindNames scope bounds entry tps
  let name ← str (← field entry "reference") "name"
  let parameters ← arr entry "parameters"
  let args ← arr entry "args"
  let uppers ← arr entry "bounds"
  if args.size != parameters.size || uppers.size != parameters.size then
    throw s!"{site}: a written application states one argument and one bound per parameter"
  let ctx : Ctx := { binders := scope, bounds, site := s!"{site}: a written application", source := true }
  let pos : Option Span := match entry.getObjValD "span" with
    | .null => none
    | s => (fromJson? s).toOption
  for ((p, a), b) in (parameters.zip args).zip uppers do
    fieldsExactly p ["name", "span"]
    let actual ← lowerType ctx a
    let upper ← if b == .null then pure [← ground "source" sourceValueClauses] else lowerType ctx b
    modify fun s => { s with obligations := s.obligations ++ [⟨actual, upper, ctx.bounds,
      s!"{ctx.site}: the type argument for {name}'s {p.getObjValD "name" |>.compress} at {(p.getObjValD "span").compress}", pos⟩] }

/-- An array or tuple type's parts. -/
def arrayParts (ctx : Ctx) (term : Json) : M (Option ArrayParts) := do
  match kindOf term with
  | some "array" =>
    let element ← lowerType ctx (← field term "element")
    return some ⟨[], [], some element, ← bool term "readonly", ← field term "presence"⟩
  | some "tuple" =>
    let required ← (← arr term "required").toList.mapM (lowerType ctx)
    let optional ← (← arr term "optional").toList.mapM (lowerType ctx)
    let restTerm ← field term "rest"
    let rest ← if restTerm == .null then pure none else some <$> lowerType ctx restTerm
    return some ⟨required, optional, rest, ← bool term "readonly", ← field term "presence"⟩
  | _ => return none

/-- Every annotation of the function tree lowered in its scope, keyed by its
path. A binder is its name placeholder (`bindNames`). -/
partial def walk (path : String) (scope : List (String × Binding)) (bounds : List (Tree × Union))
    (j : Json) (constructorParams : Bool := false) : M (List (String × Union)) := do
  match j with
  | .arr xs => return (← xs.toList.zipIdx.mapM fun (x, i) =>
      walk s!"{path}/{i}" scope bounds x constructorParams).flatten
  | .obj kvs =>
    let tps := (j.getObjValAs? (Array Json) "typeParams").toOption.getD #[]
    let (scope, bounds) ← if tps.isEmpty then pure (scope, bounds) else bindNames scope bounds j tps
    let ctx : Ctx := { binders := scope, site := path, bounds, source := true }
    let mut out := []
    for (name, value) in kvs.toList do
      let here := s!"{path}/{name}"
      if annotationFields.contains name && value != .null then
        out := out ++ [(here, ← lowerType { ctx with site := here } value)]
        -- A constructor's fixed parameters keep the original equation
        -- applications so their inherited types substitute inside bounds.
        if !(constructorParams && name == "type") then
          if let some parts ← arrayParts { ctx with site := here } value then
            modify fun s => { s with arrayAnnotations := s.arrayAnnotations ++ [(here, parts)] }
      else if name == "typeArgs" then
        let .arr values := value | throw s!"{here}: type arguments are a list"
        for (v, i) in values.toList.zipIdx do
          out := out ++ [(s!"{here}/{i}", ← lowerType { ctx with site := s!"{here}/{i}" } v)]
      -- A resolution, a precondition (`requires`), a function's
      -- postconditions (`ensures`) and a loop's invariant (`invariant`), index
      -- facts, hold no type annotation.
      else if name != "resolution" && name != "requires" && name != "ensures" && name != "invariant" &&
          name != "effectParams" && name != "polyCallbacks" && name != "callbackRequires" && name != "effectArgs" then
        let constructorParams := (kindOf j == some "ctor" && name == "lambda") ||
          (constructorParams && kindOf j == some "lambda" && name == "params")
        out := out ++ (← walk here scope bounds value constructorParams)
    return out
  | _ => return []

/-- The top-level code's scope: every generic class's binders, one per
spelling. -/
def classScope (init : Json) : M (List (String × Binding)) := do
  let mut scope := []
  let .arr sts := init | return []
  for (st, si) in sts.toList.zipIdx do
    if kindOf st != some "const" then continue
    let .ok (.arr bs) := st.getObjVal? "bindings" | continue
    for (b, bi) in bs.toList.zipIdx do
      let init := b.getObjValD "init"
      if kindOf init != some "ctor" then continue
      let tps := (init.getObjValAs? (Array Json) "typeParams").toOption.getD #[]
      if tps.isEmpty then continue
      let inner ← enterUnit s!"/init/{si}/bindings/{bi}/init" [] init tps
      for (n, v) in inner do
        if (scope.lookup n).isNone then scope := scope ++ [(n, v)]
  return scope


end Verification.EquationLowering
