module

public import Verification.Source.RequestCli
public import Verification.Source.SliceWire
public import Verification.Source.Claims.PassUnitInterfaces
import all Verification.Source.Claims.FragmentFront
import all Verification.Source.Claims.MemberSettle
import all Verification.Source.Claims.PassUnitPlans

public section

/-! # Per-SCC unit verification, interfaces, and persistent unit worker

Implements the additive per-SCC verification unit (`UnitInput`, `UnitInterface`,
`MemberInterface`, `FunctionInterface`, `BindingInterface`, `CalleeAssumption`,
`UnitOutput`), the pure unit checker (`checkUnit`, `unitResult`), module
inspection and relative unit projection (`inspectModule`, `projectUnit`), and
the CLI entry points (`--check-unit 8` and `--unit-worker 8`). -/

namespace Verification.UnitCheck
open Lean SourceClaimJson GroupProjection

/-! ## Data model -/

/-- A function member's published interface: self-contained, independent of the
function's body, file byte offsets, or sibling declarations. -/
structure FunctionInterface where
  name : String
  certified : Bool
  effect : QualifiedEffect
  ensures : List HeapKnowledge.IndexFact := []
  guard : Option CallEffects.TypePromise := none
  rowTable : RowTable := RowTable.empty
  unit : String := ""

/-- The ordinary (uncertified) fallback interface for a function member. -/
def FunctionInterface.ordinary (name : String) (unit : String := "") : FunctionInterface :=
  { name, certified := false, effect := QualifiedEffect.ofClosed .top false .top,
    ensures := [], guard := none, rowTable := RowTable.empty, unit }

/-- A top-level binding's published interface produced by `:init`, carrying its
`BindingKind`, whether the module owns it as a mutable cell, and its
self-contained `BindingEnvironment`. -/
structure BindingInterface where
  name : String
  kind : BindingKind
  ownedCell : Bool
  bindingEnv : BindingEnvironment

/-- One member entry of a `UnitInterface`: either a function or a top-level binding. -/
inductive MemberInterface where
  | function (iface : FunctionInterface)
  | binding (iface : BindingInterface)

/-- Canonical interface published by checking one SCC unit (sorted by member name). -/
structure UnitInterface where
  members : List (String × MemberInterface) := []

/-- How a caller SCC assumes a direct callee (same-file or cross-file uniformly):
- `ordinary`: declared TS signature at `.top`; no `RowTable` needed.
- `stated`: explicit stated annotation assumed optimistically; caller emits an
  `assumed` `RowTable` for link-time `rowTablesAgree`.
- `certified`: verified interface from the callee SCC; `RowTable` checked inside
  this unit via `importerRowsMap`.
- `sameFile`: accepted same-file callee whose contract is not cross-module
  `RowTable`-certifiable (e.g. generic, rest-variadic, or non-laid-out);
  ignored (ordinary) if supplied for a cross-file import. -/
inductive CalleeAssumption where
  | ordinary
  | stated (effect : QualifiedEffect)
      (post : List HeapKnowledge.IndexFact)
      (promise : Option CallEffects.TypePromise)
      (unit : String)
  | certified (effect : QualifiedEffect)
      (post : List HeapKnowledge.IndexFact)
      (promise : Option CallEffects.TypePromise)
      (rowTable : RowTable)
      (unit : String)
  | sameFile (effect : QualifiedEffect)
      (post : List HeapKnowledge.IndexFact)
      (promise : Option CallEffects.TypePromise)
      (unit : String)

/-- Complete self-contained input for checking one SCC unit. -/
structure UnitInput where
  members : List UnitRef
  ast : Json
  initOrder : Option String := none
  ownedCells : List String := []
  confinedBindings : List ModuleConfinement.ConfinedBinding := []
  callees : List (String × CalleeAssumption) := []
  bindings : List (String × BindingInterface) := []
  bindingStubs : List (String × Span × Option Json) := []
  unbound : List (String × List (String × String)) := []
  missing : MissingReads := default
  mode : Nat := 8
  fuel : Nat := 64
  budget : PositiveCertificates.SearchBudget := {}
  force : List String := []
  counting : Bool := false
  familySelection : String := ""

/-- Verdict produced by checking one SCC unit. -/
inductive UnitVerdict where
  | accepted (unit : UnitRef) (members : List UnitRef)
      (depends : List String) (localDepends : List UnitRef) (contracts : List Json)
  | refused (unit : UnitRef) (members : List UnitRef)
      (storedFailure : StoredFailure) (elaboration : Option String)
      (contracts : List Json)

/-- Complete output of `checkUnit`: verdict, canonical interface for all SCC
members (ordinary fallback if refused), and caller-side `RowTable`s for every
captured `Stated` callee to be link-checked with `rowTablesAgree`. -/
structure UnitOutput where
  verdict : UnitVerdict
  interface : UnitInterface
  assumed : List (String × RowTable) := []

end Verification.UnitCheck

/-! ## Canonical replay wire for `UnitInput` -/

namespace Verification.ReplayKey
open Lean

replay_codec ConfinedKind for ModuleConfinement.ConfinedKind
replay_codec ConfinedBinding for ModuleConfinement.ConfinedBinding
replay_codec BindingInterface for UnitCheck.BindingInterface
replay_codec CalleeAssumption for UnitCheck.CalleeAssumption
replay_codec UnitInput for UnitCheck.UnitInput

end Verification.ReplayKey

namespace Verification.UnitCheck
open Lean SourceClaimJson GroupProjection

/-- Canonical, newline-free wire string for content-addressed `"unit"` keying. -/
def UnitInput.wire (u : UnitInput) : String :=
  ReplayText.encode (ReplayKey.put u)

/-- Exact decoder for `UnitInput.wire`. -/
def UnitInput.decodeWire (s : String) : Except String UnitInput := do
  let j ← ReplayText.decode s
  match ReplayKey.get j with
  | some u => .ok u
  | none => .error "invalid unit input wire"

theorem UnitInput.decodeWire_wire (u : UnitInput) : UnitInput.decodeWire u.wire = .ok u := by
  simp [UnitInput.wire, UnitInput.decodeWire, EffectCodec.ok_bind]

/-- Equal canonical wire strings denote equal `UnitInput` values (proved). -/
theorem UnitInput.wire_injective {u v : UnitInput} (h : u.wire = v.wire) : u = v :=
  Except.ok.inj (u.decodeWire_wire.symm.trans ((congrArg UnitInput.decodeWire h).trans v.decodeWire_wire))

/-! ## JSON codecs for `--check-unit 8` and `--unit-worker 8` -/

def encodeQualifiedEffect (q : QualifiedEffect) : Json :=
  Json.mkObj ([
    ("exits", toJson q.1.exits),
    ("resultExits", toJson (EffectJson.classExits q.2 false))
  ] ++ (match q.1.spec with | some sp => [("spec", EffectCodec.effectSpecJ sp)] | none => [])
    ++ (match q.1.poly with | some pe => [("poly", EffectCodec.polyEffectJ pe)] | none => [])
    ++ (if q.1.preservesPublic then [("preservesPublic", toJson true)] else []))

def decodeQualifiedEffect (j : Json) : Except String QualifiedEffect := do
  let hasSpec := (j.getObjVal? "spec").isOk
  let hasPoly := (j.getObjVal? "poly").isOk
  let hasPreservesPublic := (j.getObjVal? "preservesPublic").isOk
  fieldsExactly j (["exits", "resultExits"] ++
    (if hasSpec then ["spec"] else []) ++ (if hasPoly then ["poly"] else []) ++
    (if hasPreservesPublic then ["preservesPublic"] else []))
  let s ← EffectJson.StatedEffect.ofExits (← fromJson? (← jField j "exits"))
  let spec ← if hasSpec then some <$> EffectCodec.decodeSpec (← jField j "spec") else pure none
  let poly ← if hasPoly then some <$> EffectCodec.decodePoly (← jField j "poly") else pure none
  let preservesPublic ← if hasPreservesPublic then do
      let b ← (fromJson? (← jField j "preservesPublic") : Except String Bool)
      if !b then throw "preservesPublic: must be true when present"
      pure b
    else pure false
  let s := { s with spec, poly, preservesPublic }
  let (ret, rt, ra, rf, rfr, rfo) ← EffectJson.classOfExits (← fromJson? (← jField j "resultExits"))
  if rt || ra.isSome || rf || rfr || rfo then throw "a returned function's exits bound no throw"
  return (s, ret)

def decodeBindingKind (j : Json) : Except String BindingKind := do
  match ← j.getStr? with
  | "written" => pure .written
  | "claimed" => pure .claimed
  | "cell" => pure .cell
  | other => throw s!"unknown binding kind '{other}'"

def encodeBindingEnv (env : BindingEnvironment) : Json :=
  ReplayKey.put env

def decodeBindingEnv (j : Json) : Except String BindingEnvironment :=
  match ReplayKey.get j with
  | some env => .ok env
  | none => .error "invalid binding environment"

def encodeFunctionInterface (fi : FunctionInterface) : Json :=
  Json.mkObj [
    ("kind", toJson "function"),
    ("name", toJson fi.name),
    ("certified", toJson fi.certified),
    ("effect", encodeQualifiedEffect fi.effect),
    ("ensures", toJson fi.ensures),
    ("guard", toJson fi.guard),
    ("rowTable", fi.rowTable.toWire),
    ("unit", toJson fi.unit)
  ]

def decodeFunctionInterface (j : Json) : Except String FunctionInterface := do
  fieldsExactly j ["kind", "name", "certified", "effect", "ensures", "guard", "rowTable", "unit"]
  unless (← j.getObjValAs? String "kind") == "function" do throw "expected function interface"
  let name ← j.getObjValAs? String "name"
  let certified ← j.getObjValAs? Bool "certified"
  let effect ← decodeQualifiedEffect (← jField j "effect")
  let ensures : List HeapKnowledge.IndexFact ← fromJson? (← jField j "ensures")
  let guard : Option CallEffects.TypePromise ← fromJson? (← jField j "guard")
  let rowTable ← decodeFullRowTable (← jField j "rowTable")
  let unit ← j.getObjValAs? String "unit"
  return { name, certified, effect, ensures, guard, rowTable, unit }

def encodeBindingInterface (bi : BindingInterface) : Json :=
  Json.mkObj [
    ("kind", toJson "binding"),
    ("name", toJson bi.name),
    ("bindingKind", toJson bi.kind),
    ("ownedCell", toJson bi.ownedCell),
    ("bindingEnv", encodeBindingEnv bi.bindingEnv)
  ]

def decodeBindingInterface (j : Json) : Except String BindingInterface := do
  fieldsExactly j ["kind", "name", "bindingKind", "ownedCell", "bindingEnv"]
  unless (← j.getObjValAs? String "kind") == "binding" do throw "expected binding interface"
  let name ← j.getObjValAs? String "name"
  let kind ← decodeBindingKind (← jField j "bindingKind")
  let ownedCell ← j.getObjValAs? Bool "ownedCell"
  let bindingEnv ← decodeBindingEnv (← jField j "bindingEnv")
  return { name, kind, ownedCell, bindingEnv }

def encodeMemberInterface : MemberInterface → Json
  | .function fi => encodeFunctionInterface fi
  | .binding bi => encodeBindingInterface bi

def decodeMemberInterface (j : Json) : Except String MemberInterface := do
  match ← j.getObjValAs? String "kind" with
  | "function" => .function <$> decodeFunctionInterface j
  | "binding" => .binding <$> decodeBindingInterface j
  | other => throw s!"unknown member interface kind '{other}'"

def encodeUnitInterface (ui : UnitInterface) : Json :=
  Json.mkObj [("members", Json.arr (ui.members.map fun (n, m) => toJson (n, encodeMemberInterface m)).toArray)]

def decodeUnitInterface (j : Json) : Except String UnitInterface := do
  fieldsExactly j ["members"]
  let rows : List (String × Json) ← fromJson? (← jField j "members")
  let members ← rows.mapM fun (n, mj) => return (n, ← decodeMemberInterface mj)
  return { members }

def encodeCalleeAssumption : CalleeAssumption → Json
  | .ordinary => Json.mkObj [("kind", toJson "ordinary")]
  | .stated effect ensures guard unit => Json.mkObj [
      ("kind", toJson "stated"),
      ("effect", encodeQualifiedEffect effect),
      ("ensures", toJson ensures),
      ("guard", toJson guard),
      ("unit", toJson unit)
    ]
  | .certified effect ensures guard rowTable unit => Json.mkObj [
      ("kind", toJson "certified"),
      ("effect", encodeQualifiedEffect effect),
      ("ensures", toJson ensures),
      ("guard", toJson guard),
      ("rowTable", rowTable.toWire),
      ("unit", toJson unit)
    ]
  | .sameFile effect ensures guard unit => Json.mkObj [
      ("kind", toJson "sameFile"),
      ("effect", encodeQualifiedEffect effect),
      ("ensures", toJson ensures),
      ("guard", toJson guard),
      ("unit", toJson unit)
    ]

def decodeCalleeAssumption (j : Json) : Except String CalleeAssumption := do
  match ← j.getObjValAs? String "kind" with
  | "ordinary" =>
    fieldsExactly j ["kind"]
    return .ordinary
  | "stated" =>
    fieldsExactly j ["kind", "effect", "ensures", "guard", "unit"]
    let effect ← decodeQualifiedEffect (← jField j "effect")
    let ensures : List HeapKnowledge.IndexFact ← fromJson? (← jField j "ensures")
    let guard : Option CallEffects.TypePromise ← fromJson? (← jField j "guard")
    let unit ← j.getObjValAs? String "unit"
    return .stated effect ensures guard unit
  | "certified" =>
    fieldsExactly j ["kind", "effect", "ensures", "guard", "rowTable", "unit"]
    let effect ← decodeQualifiedEffect (← jField j "effect")
    let ensures : List HeapKnowledge.IndexFact ← fromJson? (← jField j "ensures")
    let guard : Option CallEffects.TypePromise ← fromJson? (← jField j "guard")
    let rowTable ← decodeFullRowTable (← jField j "rowTable")
    let unit ← j.getObjValAs? String "unit"
    return .certified effect ensures guard rowTable unit
  | "sameFile" =>
    fieldsExactly j ["kind", "effect", "ensures", "guard", "unit"]
    let effect ← decodeQualifiedEffect (← jField j "effect")
    let ensures : List HeapKnowledge.IndexFact ← fromJson? (← jField j "ensures")
    let guard : Option CallEffects.TypePromise ← fromJson? (← jField j "guard")
    let unit ← j.getObjValAs? String "unit"
    return .sameFile effect ensures guard unit
  | other => throw s!"unknown callee assumption kind '{other}'"

def encodeBudget (b : PositiveCertificates.SearchBudget) : Json :=
  Json.mkObj [
    ("rounds", toJson b.rounds),
    ("select", toJson b.select),
    ("rerun", toJson b.rerun)
  ]

def decodeBudget (j : Json) : Except String PositiveCertificates.SearchBudget := do
  fieldsExactly j ["rounds", "select", "rerun"]
  return {
    rounds := ← j.getObjValAs? Nat "rounds"
    select := ← j.getObjValAs? Bool "select"
    rerun := ← j.getObjValAs? Bool "rerun"
  }

def decodeImplicitDependency (j : Json) : Except String EquationLowering.ImplicitDependency := do
  match ← j.getStr? with
  | "arrayProto" => pure .arrayProto
  | "stable" => pure .stable
  | "promise" => pure .promise
  | other => throw s!"unknown implicit dependency '{other}'"

def decodeMissingReads (j : Json) : Except String MissingReads := do
  fieldsExactly j ["definitions", "roots", "values", "resolution"]
  let definitions : List Json ← fromJson? (← jField j "definitions")
  let roots : List String ← fromJson? (← jField j "roots")
  let values : List String ← fromJson? (← jField j "values")
  let resArr ← jArr j "resolution"
  let resolution ← resArr.mapM decodeImplicitDependency
  return { definitions, roots, values, resolution }

def encodeUnitInput (u : UnitInput) : Json :=
  Json.mkObj [
    ("members", toJson u.members),
    ("ast", u.ast),
    ("initOrder", toJson u.initOrder),
    ("ownedCells", toJson u.ownedCells),
    ("confinedBindings", toJson u.confinedBindings),
    ("callees", Json.arr (u.callees.map fun (n, c) => toJson (n, encodeCalleeAssumption c)).toArray),
    ("bindings", Json.arr (u.bindings.map fun (n, b) => toJson (n, encodeBindingInterface b)).toArray),
    ("bindingStubs", toJson u.bindingStubs),
    ("unbound", toJson u.unbound),
    ("missing", toJson u.missing),
    ("mode", toJson u.mode),
    ("fuel", toJson u.fuel),
    ("budget", encodeBudget u.budget),
    ("force", toJson u.force),
    ("counting", toJson u.counting),
    ("familySelection", toJson u.familySelection)
  ]

def decodeUnitInput (j : Json) : Except String UnitInput := do
  fieldsExactly j [
    "members", "ast", "initOrder", "ownedCells", "confinedBindings", "callees", "bindings", "bindingStubs",
    "unbound", "missing", "mode", "fuel", "budget", "force", "counting", "familySelection"
  ]
  let members : List UnitRef ← fromJson? (← jField j "members")
  let ast ← jField j "ast"
  let initOrder : Option String ← fromJson? (← jField j "initOrder")
  let ownedCells : List String ← fromJson? (← jField j "ownedCells")
  let confinedBindings : List ModuleConfinement.ConfinedBinding ← fromJson? (← jField j "confinedBindings")
  let rawCallees : List (String × Json) ← fromJson? (← jField j "callees")
  let callees ← rawCallees.mapM fun (n, cj) => return (n, ← decodeCalleeAssumption cj)
  let rawBindings : List (String × Json) ← fromJson? (← jField j "bindings")
  let bindings ← rawBindings.mapM fun (n, bj) => return (n, ← decodeBindingInterface bj)
  let bindingStubs : List (String × Span × Option Json) ← fromJson? (← jField j "bindingStubs")
  let unbound : List (String × List (String × String)) ← fromJson? (← jField j "unbound")
  let missing ← decodeMissingReads (← jField j "missing")
  let mode ← j.getObjValAs? Nat "mode"
  let fuel ← j.getObjValAs? Nat "fuel"
  let budget ← decodeBudget (← jField j "budget")
  let force : List String ← fromJson? (← jField j "force")
  let counting ← j.getObjValAs? Bool "counting"
  let familySelection ← j.getObjValAs? String "familySelection"
  return {
    members, ast, initOrder, ownedCells, confinedBindings, callees, bindings, bindingStubs,
    unbound, missing, mode, fuel, budget, force, counting, familySelection
  }

def encodeUnitVerdict : UnitVerdict → Json
  | .accepted unit members depends localDepends contracts =>
    Json.mkObj [
      ("accepted", toJson true),
      ("unit", toJson unit),
      ("members", toJson members),
      ("depends", toJson depends),
      ("localDepends", toJson localDepends),
      ("contracts", Json.arr (contracts.eraseDups.toArray.qsort (·.compress < ·.compress)))
    ]
  | .refused unit members failure elaboration contracts =>
    Json.mkObj [
      ("accepted", toJson false),
      ("unit", toJson unit),
      ("members", toJson members),
      ("refusal", toJson failure),
      ("elaboration", toJson elaboration),
      ("contracts", Json.arr (contracts.eraseDups.toArray.qsort (·.compress < ·.compress)))
    ]

def encodeUnitOutput (o : UnitOutput) : Json :=
  Json.mkObj [
    ("verdict", encodeUnitVerdict o.verdict),
    ("interface", encodeUnitInterface o.interface),
    ("assumed", Json.arr (o.assumed.map fun (n, t) => toJson (n, t.toWire)).toArray)
  ]

/-- Whether serialized `UnitOutput` JSON bytes record an accepted verdict. -/
def unitOutputAccepted (bytes : String) : Bool :=
  (do
    let j ← Json.parse bytes
    let v ← j.getObjVal? "verdict"
    v.getObjValAs? Bool "accepted").toOption == some true

/-! ## Core per-SCC unit checker -/

private def stripFunctionContract (fn : Json) : Json :=
  match fn with
  | .obj m =>
    (Json.obj ((((m.erase "statedSpec").erase "effectParams").erase "polyCallbacks").erase "callbackRequires")).setObjVal! "stated" Json.null
      |>.setObjVal! "guard" Json.null
      |>.setObjVal! "ensures" (.arr #[])
  | other => other

private def guardMatchesPromise (g : Json) (p : CallEffects.TypePromise) : Bool :=
  match g.getObjValAs? Nat "param", g.getObjValAs? Bool "asserts" with
  | .ok param, .ok asserts =>
    let gp : CallEffects.TypePromise := if asserts then .asserts param else .guards param
    gp == p
  | _, _ => false

/-- Rewrite a non-member function stub so its contract is controlled strictly
by `CalleeAssumption` (never by arbitrary unverified stub JSON). Any stub not
explicitly marked `.stated` or `.certified` in `u.callees` is stripped to the
ordinary contract (`stated := null`, `guard := null`, `ensures := []`). -/
private def applyCalleeAssumptionToStub (fn : Json) : Option CalleeAssumption → Json
  | none | some .ordinary => stripFunctionContract fn
  | some (.stated eff post promise _)
  | some (.certified eff post promise _ _)
  | some (.sameFile eff post promise _) =>
    match fn with
    | .obj m =>
      let s := eff.1
      let statedJson : Json :=
        if s.regions.isEmpty && s.closed == .top && !s.fresh && !s.freshRegion && !s.freshObj && s.spec.isNone then Json.null
        else toJson ({ s with retAlias := if s.regions.isEmpty then none else s.retAlias } : EffectJson.StatedEffect).exits
      let guardJson : Json := match promise with
        | none => Json.null
        | some p =>
          let existing := fn.getObjValD "guard"
          if guardMatchesPromise existing p then existing else Json.null
      let base := (Json.obj ((((m.erase "statedSpec").erase "effectParams").erase "polyCallbacks").erase "callbackRequires")).setObjVal! "stated" statedJson
        |>.setObjVal! "guard" guardJson
        |>.setObjVal! "ensures" (toJson post)
      match s.spec with
      | some sp => base.setObjVal! "statedSpec" (EffectCodec.effectSpecJ sp)
      | none => base
    | other => other

/-- The initialization `UnitRef` carried by an SCC's member list, defaulting to
`.initialization` when no initialization unit is a member. -/
def unitInitRef (members : List UnitRef) : UnitRef :=
  (members.find? UnitRef.isInit).getD .initialization

/-- The AST consumed by `checkUnit`: `modules` cleared, and every non-member
function stub rewritten strictly according to `u.callees` (unlisted or
`.ordinary` stubs stripped to ordinary contracts). -/
def unitAst (u : UnitInput) : Json := Id.run do
  let ast := u.ast.setObjVal! "modules" (.arr #[])
  let memberFnNames : Std.HashSet String := u.members.foldl (init := {}) fun s r =>
    match r with
    | .declaration n _ => s.insert n
    | .initialization | .initStmt _ => s
  let fns := (ast.getObjValAs? (Array Json) "functions").toOption.getD #[]
  let fns' := fns.map fun fn =>
    let name := (fn.getObjValAs? String "name").toOption.getD ""
    if memberFnNames.contains name then fn
    else applyCalleeAssumptionToStub fn (u.callees.lookup name)
  return ast.setObjVal! "functions" (.arr fns')

/-- Build the unit's lowered `Front`, lowering any incoming `bindingStubs`
annotations through `lowerEquationFront` in the same equation pass and
installing `BindingInterface` environments via `BindingEnvironment.merge` and
`BindingEnvironment.install`. -/
def unitFront (u : UnitInput) : Except String (Json × Front) := do
  let ast := unitAst u
  let key ← ast.getObjValAs? String "file"
  let claims ← SinglePass.work "unit: claims" key fun _ => fragmentClaims ast key {} u.force
  let ownInit : Array Json := (ast.getObjValAs? (Array Json) "init").toOption.getD #[]
  let stubStmts : Array Json := u.bindingStubs.toArray.map fun (n, pos, annot) =>
    Json.mkObj [
      ("k", "const"), ("pos", toJson pos),
      ("bindings", Json.arr #[Json.mkObj [
        ("name", toJson n), ("namePos", toJson pos),
        ("annot", annot.getD .null),
        ("init", Json.mkObj [("k", "lit"), ("pos", toJson pos), ("lit", Json.mkObj [("a", "undefined")])]),
        ("early", toJson false)
      ]])
    ]
  let eqAst := if stubStmts.isEmpty then ast else ast.setObjVal! "init" (.arr (ownInit ++ stubStmts))
  let source ← SinglePass.work "unit: lower equations" key fun _ => lowerEquationFront eqAst claims u.budget ∅
  let prep ← SinglePass.work "unit: prepare equations" key fun _ => prepareEquationFront eqAst key source
  let (cleanPrep, loweredStubs) :=
    if stubStmts.isEmpty then (prep, u.bindingStubs)
    else
      let prepInit : Array Json := (prep.ast.getObjValAs? (Array Json) "init").toOption.getD #[]
      let trimmedAst := prep.ast.setObjVal! "init" (.arr (prepInit.extract 0 ownInit.size))
      let stubs' := u.bindingStubs.zipIdx.map fun ((n, pos, _), idx) =>
        let annotOpt : Option Json := do
          let stmt ← prepInit[ownInit.size + idx]?
          let bs ← (stmt.getObjValAs? (Array Json) "bindings").toOption
          let b ← bs[0]?
          let a := b.getObjValD "annot"
          if a.isNull then none else some a
        (n, pos, annotOpt)
      ({ prep with ast := trimmedAst }, stubs')
  let raw ← SinglePass.work "unit: build front" key fun _ =>
    fileFrontFrom ast (Thunk.mk fun _ => .ok cleanPrep) [] (lenient := true)
  let raw ← if u.bindings.isEmpty then pure raw
    else (BindingEnvironment.merge (u.bindings.map (·.2.bindingEnv))).install raw loweredStubs
  return (claims, raw)

/-- Plan one SCC unit over its lowered front: installs `GroupImports` with
`interfaceSlots := true`, checks cross-file `RowTable`s via `refuseRows`,
checks unbound reads via `refuseUnbound`, and checks same-file certified callee
`RowTable`s via `refuseCalleeRows`. -/
def unitPlan (u : UnitInput) (imports : GroupImports) (est : Established)
    (tables : List (String × RowTable)) (sameFileChecks : List (String × String × RowTable))
    (names : Option (List String)) (front : PlanningFront u.force)
    (known : List (String × Option StandIn)) : Except String (FilePlans × Option (PlanningFront u.force)) := do
  let key ← (unitAst u).getObjValAs? String "file"
  let memberNames : List String := (u.members.filterMap fun
    | .declaration n _ => some n
    | .initialization | .initStmt _ => none).eraseDups
  let forced : StandIns := if u.force.contains "imports" then
      { functions := memberNames.map fun n => StandIn.ofFormat n ⟨.keep, .keep, .keep⟩ true } else {}
  let (f, updated) ← imports.plan (unitAst u) key u.budget names forced u.force est tables (some front) known
    (interfaceSlots := true)
  return (f.refuseCalleeRows sameFileChecks, updated)

/-- Every plan produced by `unitPlan` is over its frozen store (proved). -/
theorem unitPlan_overStore {u : UnitInput} {imports : GroupImports} {est : Established}
    {tables : List (String × RowTable)} {sameFileChecks : List (String × String × RowTable)}
    {names : Option (List String)} {front : PlanningFront u.force}
    {known : List (String × Option StandIn)} {f₀ : FilePlans} {updated : Option (PlanningFront u.force)}
    (hp : unitPlan u imports est tables sameFileChecks names front known = .ok (f₀, updated)) :
    PassUnit.OverStore f₀ := by
  unfold unitPlan at hp
  obtain ⟨_, _, hp⟩ := PassUnit.except_bind_ok hp
  obtain ⟨⟨f₁, _⟩, h1, h2⟩ := PassUnit.except_bind_ok hp
  cases h2
  exact PassUnit.refuseCalleeRows_overStore (PassUnit.groupImportsPlan_overStore h1)

private def standInOfEffect (name : String) (eff : QualifiedEffect) : Option StandIn :=
  if eff.1.regions.isEmpty && (eff.1.spec.isNone || eff.1.poly.isSome || eff.1.freshRegion || eff.1.freshObj || eff.1.preservesPublic) then
    some (StandIn.ofFormat name eff.1.closed eff.1.onThrow eff.2 eff.1.retAlias eff.1.fresh eff.1.freshRegion eff.1.freshObj eff.1.poly eff.1.preservesPublic)
  else none

/-- Partitioned callee inputs computed from `u.callees` and `fr`. -/
structure UnitImportData where
  imports : GroupImports
  est : Established
  tables : List (String × RowTable)
  sameFileChecks : List (String × String × RowTable)
  known : List (String × Option StandIn)
  statedNames : List String

/-- Partition `u.callees` into cross-file `GroupImports` + `Established` +
`RowTable`s, same-file certified `RowTable` checks, same-file `known` stand-ins,
and the list of `Stated` callee local names requiring caller-side `assumed`
row tables. -/
def unitImports (u : UnitInput) (fr : Front) (memberIndices : List Nat) : UnitImportData := Id.run do
  let importedNames : Std.HashSet String := fr.imported.foldl (fun s (n, _, _) => s.insert n) {}
  let memberNames : Std.HashSet String := memberIndices.foldl (init := {}) fun s j =>
    match fr.units[j]? with
    | some (fn, _, none) => s.insert fn.name
    | _ => s
  let mut reads : List FragmentRead := []
  let mut qualified : List (String × QualifiedEffect) := []
  let mut depends : List (String × List String) := []
  let mut est : Established := []
  let mut tables : List (String × RowTable) := []
  let mut sameFileChecks : List (String × String × RowTable) := []
  let mut known : List (String × Option StandIn) := []
  let mut statedNames : List String := []
  for (localName, assumption) in u.callees do
    if importedNames.contains localName then
      match assumption with
      | .ordinary | .sameFile .. => pure ()
      | .stated eff _ _ uid =>
        qualified := qualified ++ [(localName, eff)]
        if !uid.isEmpty then depends := depends ++ [(localName, [uid])]
        statedNames := statedNames ++ [localName]
      | .certified eff _ _ tbl uid =>
        let remoteName := (tbl.interfaces.head?.map Prod.fst).getD localName
        let loc := s!"callee:{localName}"
        let depId := if uid.isEmpty then s!"callee:{localName}#{remoteName}" else uid
        reads := reads ++ [⟨localName, loc, remoteName⟩]
        qualified := qualified ++ [(localName, eff)]
        depends := depends ++ [(localName, [depId])]
        est := est ++ [((loc, remoteName), eff, depId)]
        tables := tables ++ [(loc, tbl)]
    else
      match assumption with
      | .ordinary =>
        known := known ++ [(localName, none)]
      | .stated eff _ _ _ =>
        known := known ++ [(localName, standInOfEffect localName eff)]
        statedNames := statedNames ++ [localName]
      | .certified eff _ _ tbl _ =>
        let remoteName := (tbl.interfaces.head?.map Prod.fst).getD localName
        known := known ++ [(localName, standInOfEffect localName eff)]
        sameFileChecks := sameFileChecks ++ [(localName, remoteName, tbl)]
      | .sameFile eff _ _ _ =>
        known := known ++ [(localName, standInOfEffect localName eff)]
  -- Every non-member function stub in `ast.functions` not named in `u.callees`
  -- receives an explicit `none` so `PassProposals` never proposes on empty bodies.
  for (fn, _, initClaims) in fr.units do
    if initClaims.isNone && !memberNames.contains fn.name && !known.any (·.1 == fn.name) then
      known := known ++ [(fn.name, none)]
  return {
    imports := ⟨reads, qualified, depends, u.unbound⟩,
    est, tables, sameFileChecks, known, statedNames := statedNames.eraseDups
  }

/-- The exact soundness premise established when `checkUnit` accepts `u`:
`u.mode = 8`, `unitFront u` lowers to `(claims, raw)`, `u.members` maps via
`UnitNames.ofFront` to leader `i` and `membersIdx`, `unitImports u fr membersIdx`
supplies the unit's callee assumptions and row-table checks, `unitPlan` succeeds
with `(f₀, updated)`, `i` is selected, and `passGroupMode8` accepts `f.fr.group i`. -/
@[expose] def UnitPremise (u : UnitInput) : Prop :=
  ∃ (claims : Json) (raw : Front) (leader : UnitRef) (i : Nat) (membersIdx : List Nat)
    (updated : Option (PlanningFront u.force)) (f₀ : FilePlans) (deps : List String),
    u.mode = 8 ∧
    unitFront u = .ok (claims, raw) ∧
    u.members.head? = some leader ∧
    let hasInit := u.members.any UnitRef.isInit
    let owned := (u.ownedCells ++ (u.bindings.filter (·.2.ownedCell)).map (·.1)).eraseDups
    let initOrd := if hasInit then u.initOrder <|> raw.initOrder else u.initOrder
    let fr₀ := { raw with moduleOwned := owned, moduleConfined := u.confinedBindings, initOrder := initOrd, initRef := unitInitRef u.members }
    let refs := (UnitNames.ofFront fr₀).references
    (refs.finIdxOf? leader).map Fin.val = some i ∧
    u.members.mapM (fun id => match (Std.HashMap.ofList refs.toList.zipIdx).get? id with
      | some j => Except.ok j | none => .error s!"missing unit member {repr id}") = .ok membersIdx ∧
    let fr := { fr₀ with groupTable := membersIdx.foldl (fun gs j => gs.setIfInBounds j membersIdx) fr₀.groupTable }
    let imp := unitImports u fr membersIdx
    let order := (PassProposals.calleesFirst fr membersIdx).filter (!fr.isInitialization ·)
    let front : PlanningFront u.force := {
      claims, raw := fr, qualified := imp.imports.qualified,
      proposalInputs := some ⟨order, fr.init.flatMap SourceElaboration.stmtNames, imp.known, false⟩
    }
    let names := some [memberName (fr.unitId i)]
    unitPlan u imp.imports imp.est imp.tables imp.sameFileChecks names front imp.known = .ok (f₀, updated) ∧
    i ∈ (PassUnit.preparedMode8 u.force {} true f₀).fr.selected names ∧
    (let f := PassUnit.preparedMode8 u.force {} true f₀
     (f.passGroupMode8 true u.force (f.givenAt {}) u.fuel (f.fr.group i)
       (counting := u.counting) (located := true)).2.1) = .ok deps

private abbrev UnitAcceptance (u : UnitInput) := { ok : Bool // ok = true → UnitPremise u }

private def noUnitAcceptance (u : UnitInput) : UnitAcceptance u :=
  ⟨false, fun h => by contradiction⟩

private def success {ε α : Type} (x : Except ε α) : Except ε { a // x = .ok a } :=
  match x with
  | .ok a => .ok ⟨a, rfl⟩
  | .error e => .error e

private def encodeUnitFailure (failure : PassDiagnostic) : String :=
  (toJson (StoredFailure.ofFailure failure)).compress

/-- The ordinary fallback `UnitInterface` emitted whenever a unit is refused. -/
private def ordinaryFallbackInterface (members : List UnitRef) : UnitInterface :=
  let names := (members.filterMap fun
    | .declaration n _ => some n
    | .initialization | .initStmt _ => none).eraseDups.mergeSort (· ≤ ·)
  { members := names.map fun n => (n, .function (FunctionInterface.ordinary n)) }

private def guardPromise (g : Fragment.Guard) : CallEffects.TypePromise :=
  if g.asserts then .asserts g.param else .guards g.param

/-- Build the canonical `UnitInterface` for an accepted SCC unit `f` at leader `i`.
Uses SCC-scoped `laidOutIn` so non-member same-file callees are treated as
outside slots (discharged by `EdgeRowCheck`) rather than internal linked members. -/
private def publishUnitInterface (f : FilePlans) (i : Nat) : UnitInterface := Id.run do
  let (laid, _) := f.laidOutIn (some (f.fr.group i))
  let captured := fun (j : Nat) => match f.plans[j]? with
    | some (.ok (.graph _ _ r)) =>
      let names := f.fr.captureNames j
      if names.length > r.inputs.length then none
      else some (names.zip (r.inputs.drop (r.inputs.length - names.length)))
    | _ => none
  let readers := (List.range f.fr.units.length).filterMap captured
  let ifaceOf := fun (n : String) =>
    (readers.flatMap fun cs => cs.filter (·.1 == n)).map (·.2) |>.eraseDups
  let mut out : List (String × MemberInterface) := []
  let mut seenFn : Std.HashSet String := {}
  let unitWire := f.fr.unitId i
  for j in f.fr.group i do
    match f.fr.units[j]? with
    | some (fn, tps, none) =>
      if seenFn.contains fn.name then continue
      seenFn := seenFn.insert fn.name
      let published :=
        match f.fr.d.functions.find? (fun c => c.name == fn.name && c.namePos == fn.namePos) with
        | some c =>
          let eff := publishedEffect fn c
          let sameFileIface : FunctionInterface := {
            name := fn.name, certified := false, effect := eff, ensures := fn.ensures,
            guard := fn.guard.map guardPromise, rowTable := RowTable.empty, unit := unitWire
          }
          let ifaceOpt := match ifaceOf fn.name, f.slots.lookup fn.name with
            | [A], _ => some A
            | [], some A => some A
            | _, _ => none
          match tps.isEmpty && laid.contains fn.name, ifaceOpt with
          | true, some I =>
            match encodeBoundedRowTableWithMap f.F.store [(fn.name, I)] with
            | some (rows, ifs, pos) =>
              match decodeRowTable rows ifs with
              | .ok t =>
                -- `t` holds only this function's reachable region under the bijection `pos`,
                -- so if `checkModuleTable` rejects, `moduleRowsAgree` cannot succeed.
                let ok := checkModuleTable f.F.store t pos && checkModuleEntry t pos fn.name I
                if ok then
                  ({ sameFileIface with certified := true, rowTable := t } : FunctionInterface)
                else sameFileIface
              | .error _ => sameFileIface
            | none => sameFileIface
          | _, _ => sameFileIface
        | none => FunctionInterface.ordinary fn.name unitWire
      out := out ++ [(fn.name, .function published)]
    | some (_, _, some _) =>
      for (name, _, slot) in f.fr.moduleConstants do
        if let some env := bindingEnvironment f.fr [name] then
          let kindOpt : Option BindingKind := match slot with
            | .ok (.written _) => some .written
            | .ok (.claimed (.ok _) _) => some .claimed
            | .ok (.cell (.ok _)) => some .cell
            | _ => none
          if let some kind := kindOpt then
            let ownedCell := f.fr.moduleOwned.contains name
            out := out ++ [(name, .binding { name, kind, ownedCell, bindingEnv := env })]
    | none => pure ()
  return { members := out.mergeSort (fun a b => a.1 ≤ b.1) }

/-- Encode and verify caller-side `RowTable`s for every `Stated` callee captured
by any member of `f.fr.group i`. Fails if any captured type cannot be verified
against its encoded `RowTable`. -/
private def buildAssumedTables (f : FilePlans) (i : Nat) (statedNames : List String) :
    Except String (List (String × RowTable)) := do
  if statedNames.isEmpty then return []
  let caps := (f.fr.group i).flatMap f.captures
  let mut out : List (String × RowTable) := []
  for localName in statedNames do
    let matching := (caps.filter (·.1 == localName)).map (·.2) |>.eraseDups
    match matching with
    | [] => continue
    | A :: rest =>
      let some (rows, ifs, pos) := encodeBoundedRowTableWithMap f.F.store [(localName, A)]
        | throw s!"assumed callee '{localName}': caller interface rows exceed bounded finite table"
      let t ← decodeRowTable rows ifs
      let ok0 := checkModuleTable f.F.store t pos && checkModuleEntry t pos localName A
      let okRest := rest.all fun A' => moduleRowsAgree f.F.store t localName A'
      unless ok0 && okRest do
        throw s!"assumed callee '{localName}': caller interface rows refused by the store-map check"
      out := out ++ [(localName, t)]
  return out

/-- Pure per-SCC unit check carrying an acceptance proof token (`UnitPremise u`). -/
private def computeUnit (u : UnitInput) : UnitOutput × UnitAcceptance u :=
  let leader := u.members.headD .initialization
  let fallback := ordinaryFallbackInterface u.members
  let run : Except String (UnitOutput × UnitAcceptance u) := do
    if hmode : u.mode = 8 then
      let ⟨(claims, raw), hfront⟩ ← success (unitFront u)
      let hasInit := u.members.any UnitRef.isInit
      let owned := (u.ownedCells ++ (u.bindings.filter (·.2.ownedCell)).map (·.1)).eraseDups
      let initOrd := if hasInit then u.initOrder <|> raw.initOrder else u.initOrder
      let fr₀ := { raw with moduleOwned := owned, moduleConfined := u.confinedBindings, initOrder := initOrd, initRef := unitInitRef u.members }
      let refs := (UnitNames.ofFront fr₀).references
      let some ⟨leaderRef, hleader⟩ := u.members.head?.attach | throw "empty unit member list"
      let some ⟨idx, hidx⟩ := (refs.finIdxOf? leaderRef).attach | throw "missing unit leader"
      let i := idx.val
      let indices := Std.HashMap.ofList refs.toList.zipIdx
      let indexOf := fun (id : UnitRef) => match indices.get? id with
        | some j => Except.ok j
        | none => .error s!"missing unit member {repr id}"
      let ⟨membersIdx, hmembers⟩ ← success (u.members.mapM indexOf)
      unless (fr₀.group i).mergeSort (· ≤ ·) == membersIdx.mergeSort (· ≤ ·) do
        throw "unit input changes group membership"
      let groups := membersIdx.foldl (fun gs j => gs.setIfInBounds j membersIdx) fr₀.groupTable
      let fr := { fr₀ with groupTable := groups }
      let imp := unitImports u fr membersIdx
      let order := (PassProposals.calleesFirst fr membersIdx).filter (!fr.isInitialization ·)
      let front : PlanningFront u.force := {
        claims, raw := fr, qualified := imp.imports.qualified,
        proposalInputs := some ⟨order, fr.init.flatMap SourceElaboration.stmtNames, imp.known, false⟩
      }
      let names := some [memberName (fr.unitId i)]
      let ⟨(f₀, updated), hp⟩ ← success (unitPlan u imp.imports imp.est imp.tables imp.sameFileChecks names front imp.known)
      let f := PassUnit.preparedMode8 u.force {} true f₀
      let contracts := f.contractReads (f.fr.group i)
      if hsel : i ∈ f.fr.selected names then
        let printed := (f.passGroupMode8 true u.force (f.givenAt {}) u.fuel (f.fr.group i)
          (counting := u.counting) (located := true) (print := encodeUnitFailure)).2.1
        match hprint : printed with
        | .ok deps =>
          let assumed ← buildAssumedTables f i imp.statedNames
          let iface := publishUnitInterface f i
          have hacc : (f.passGroupMode8 true u.force (f.givenAt {}) u.fuel (f.fr.group i)
              (counting := u.counting) (located := true)).2.1 = .ok deps := by
            have same := f.passGroupMode8_print u.force (f.givenAt {}) u.fuel (f.fr.group i)
              none u.counting encodeUnitFailure
            change printed.toOption = _ at same
            rw [hprint] at same
            cases hreal : (f.passGroupMode8 true u.force (f.givenAt {}) u.fuel (f.fr.group i)
                (counting := u.counting) (located := true)).2.1 with
            | error _ => simp [hreal, Except.toOption] at same
            | ok ds =>
              simp only [hreal, Except.toOption, Option.some.injEq] at same
              rw [same]
          let permit : UnitAcceptance u := ⟨true, fun _ =>
            ⟨claims, raw, leaderRef, i, membersIdx, updated, f₀, deps,
              hmode, hfront, hleader, congrArg (Option.map Fin.val) hidx, hmembers, hp, hsel, hacc⟩⟩
          let uNames := UnitNames.ofFront f.fr
          let mut extDeps : List String := []
          let mut locDeps : List UnitRef := []
          for d in deps do
            match uNames.fromWire.get? d with
            | some ref => locDeps := locDeps ++ [ref]
            | none => extDeps := extDeps ++ [d]
          return (⟨.accepted leader u.members extDeps.eraseDups locDeps.eraseDups contracts, iface, assumed⟩, permit)
        | .error rawFail =>
          let failure : StoredFailure := match Json.parse rawFail >>= fromJson? with
            | .ok sf => sf
            | .error _ => .text rawFail
          let elaboration := f.elaborationRefusal (some [memberName (f.fr.unitId i)])
          return (⟨.refused leader u.members failure elaboration contracts, fallback, []⟩, noUnitAcceptance u)
      else
        throw "unit leader is not selected"
    else
      throw "unit mode must be 8"
  match run with
  | .ok res => res
  | .error reason =>
    (⟨.refused leader u.members (.planning reason) (some reason) [], fallback, []⟩, noUnitAcceptance u)

/-- Check one SCC unit, returning its `UnitOutput`. -/
def checkUnit (u : UnitInput) : UnitOutput :=
  (computeUnit u).1

/-- Publish a unit's serialized output bytes, certifying that any accepted
output carries `UnitPremise u`. -/
def unitResult (u : UnitInput) : Except String (UnitOutput × String) :=
  let (out, permit) := computeUnit u
  let bytes := (encodeUnitOutput out).compress
  if permit.val || !unitOutputAccepted bytes then .ok (out, bytes)
  else .error "refused unit encoded an accepted verdict"

/-- Equal canonical wire strings yield equal `unitResult` outputs (proved). -/
theorem unitResult_of_wire {u v : UnitInput} (h : u.wire = v.wire) :
    unitResult u = unitResult v := by
  rw [UnitInput.wire_injective h]

/-- An accepted replayed unit output whose canonical input wire matches `u`
establishes `UnitPremise u` (proved). -/
theorem replayedUnitAccepted_premise {u v : UnitInput} (h : u.wire = v.wire)
    {out : UnitOutput} {bytes : String} (hpub : unitResult v = .ok (out, bytes))
    (hacc : unitOutputAccepted bytes = true) : UnitPremise u := by
  obtain rfl := UnitInput.wire_injective h
  unfold unitResult at hpub
  dsimp only at hpub
  split at hpub
  · rename_i hguard
    cases hpub
    have hp : (computeUnit u).2.val = true := by
      simp [hacc] at hguard
      exact hguard
    exact (computeUnit u).2.property hp
  · cases hpub

/-! ## Module inspection and per-SCC unit projection (for Stage 2 `UnitScheduler`) -/

/-- Conservative check that a Fragment return type AST cannot expand to a
callable (excludes `ref` aliases, functions, schemes, objects, intersections,
type parameters, and `unknown`). -/
private partial def isNonCallableReturn (j : Json) : Bool :=
  match j.getObjValAs? String "k" with
  | .ok "atom" =>
    match j.getObjValAs? String "name" with
    | .ok n => ["number", "string", "boolean", "void", "undefined", "null", "never", "bigint", "symbol"].contains n
    | .error _ => false
  | .ok "literal" | .ok "array" | .ok "tuple" => true
  | .ok "union" =>
    match j.getObjValAs? (Array Json) "parts" with
    | .ok ms => !ms.isEmpty && ms.all isNonCallableReturn
    | .error _ => false
  | _ => false

private partial def isPrimitiveReturn (j : Json) : Bool :=
  match j.getObjValAs? String "k" with
  | .ok "atom" =>
    match j.getObjValAs? String "name" with
    | .ok n => ["number", "string", "boolean", "void", "undefined", "null", "never", "bigint", "symbol"].contains n
    | .error _ => false
  | .ok "literal" => true
  | .ok "union" =>
    match j.getObjValAs? (Array Json) "parts" with
    | .ok ms => !ms.isEmpty && ms.all isPrimitiveReturn
    | .error _ => false
  | _ => false

/-- Partition of a module's top-level initialization statements `0 .. count - 1`:
statements with `isSeparable[k] = true` are verified as standalone
`UnitRef.initStmt k` units communicating via `BindingInterface`; all remaining
coupled statements are verified together in the residual `UnitRef.initialization`
unit. -/
structure InitPartition where
  count : Nat
  isSeparable : Array Bool
  deriving Inhabited

def InitPartition.separableIndices (p : InitPartition) : List Nat :=
  (List.range p.count).filter fun k => p.isSeparable.getD k false

def InitPartition.residualIndices (p : InitPartition) : List Nat :=
  (List.range p.count).filter fun k => !(p.isSeparable.getD k false)

def InitPartition.ownerOf (p : InitPartition) (k : Nat) : UnitRef :=
  if p.isSeparable.getD k false then .initStmt k else .initialization

/-- Every top-level initialization statement index `k < p.count` belongs to
exactly one initialization unit: either its own `UnitRef.initStmt k` or the
residual `UnitRef.initialization` unit (proved). -/
theorem InitPartition.covers_all (p : InitPartition) (k : Nat) (hk : k < p.count) :
    (k ∈ p.separableIndices ∧ k ∉ p.residualIndices) ∨
    (k ∉ p.separableIndices ∧ k ∈ p.residualIndices) := by
  simp only [separableIndices, residualIndices, List.mem_filter, List.mem_range, hk, true_and]
  cases p.isSeparable.getD k false <;> simp

private def isClassCtorBinding (b : Fragment.Binding) : Bool :=
  match b.init with
  | .ctor .. => true
  | _ => false

/-- Whether an unannotated `const` binding's initializer can depend on
`Synthesis.lean`'s `following` lookahead (evolving `[]`, first-use array/object
hints on `.arrayLit`/`.alloc`/`.invoke`, nested open-record paths on `.alloc`/
`.ifBody`, or `generalCalls` on `.invoke`). -/
private def isUnannotatedContextualConst (b : Fragment.Binding) : Bool :=
  b.annot.isNone && match b.init with
    | .arrayLit .. | .alloc .. | .ifBody .. | .invoke .. => true
    | _ => false

/-- Whether a single top-level initialization statement is directly representable
across a `BindingInterface` boundary without cross-statement `.early` const,
class metadata (`sourceClasses` / `generics` / `classSelves`), non-early `let`,
destructuring, expression effects, or structured control-flow coupling. -/
private def stmtDirectlySeparable (classes genericClasses : List String) : Fragment.Stmt → Bool
  | .constants _ bs =>
    !bs.any (·.early) &&
    !bs.any isClassCtorBinding &&
    !bs.any fun b => classes.contains b.name || genericClasses.contains b.name
  | .mutables _ bs => bs.all (·.early)
  | _ => false

/-- Partition a module's top-level initialization statements into standalone
`UnitRef.initStmt k` units and a residual `UnitRef.initialization` unit.

General rule:
1. Only pure binding declarations whose post-state is represented by
   `BindingInterface` (non-early, non-class `const` and early module-cell
   `let`) are eligible for separation.
2. Coupling is symmetric across mentions of non-cell bindings: any statement
   reading a coupled binding, any non-cell binding mentioned by a coupled
   statement (such as an `.effect` assertion/mutation or `.ite` guard), any
   forward/self read of a non-cell binding (`j > k`), and any unannotated
   contextual `const` read by a later initialization statement (`k > j`) are
   coupled into `.initialization` to preserve exact scope, narrowing, and
   `following` lookahead semantics.
3. Any SCC that would contain two distinct init units collapses those init
   statements into `.initialization` at fixed point, guaranteeing every SCC has
   at most one init `UnitRef`. -/
def partitionInit (all : List (Fragment.Fn × List Fragment.TypeParam))
    (init : List Fragment.Stmt) (classes genericClasses : List String) : InitPartition := Id.run do
  let m := init.length
  if m ≤ 1 then return ⟨m, Array.replicate m false⟩
  let stmts := init.toArray
  let mentionsAt : Array (List String) := stmts.map fun s => (SourceElaboration.stmtNames s).eraseDups
  let mut ownerIdx : Std.HashMap String Nat := {}
  let mut duplicateNames : Std.HashSet String := {}
  let mut cellBindings : Std.HashSet String := {}
  let mut contextualConstBindings : Std.HashSet String := {}
  let mut ownTargets : Array (List String) := Array.replicate m []
  for h : k in [:m] do
    let s := stmts[k]
    let bound := Fragment.Stmt.bound s
    let targets := (bound ++ bound.map Fragment.selfBindingOf).eraseDups
    ownTargets := ownTargets.set! k targets
    for nm in targets do
      if ownerIdx.contains nm then duplicateNames := duplicateNames.insert nm
      else ownerIdx := ownerIdx.insert nm k
    match s with
    | .mutables _ bs =>
      for b in bs do
        if b.early then cellBindings := cellBindings.insert b.name
    | .constants _ bs =>
      for b in bs do
        if isUnannotatedContextualConst b then
          contextualConstBindings := contextualConstBindings.insert b.name
    | _ => pure ()
  let directSep : Array Bool := stmts.map (stmtDirectlySeparable classes genericClasses)
  let mut sep : Array Bool := directSep
  -- Any statement declaring a duplicate name stays coupled.
  for h : k in [:m] do
    if (ownTargets.getD k []).any duplicateNames.contains then
      sep := sep.set! k false
  let fnMentions : Array (List String) := all.toArray.map fun (fn, _) =>
    (fn.body.flatMap SourceElaboration.stmtNames).eraseDups
  -- Outer fixed point: coupling propagation + SCC collision collapse.
  for _ in [:m + 1] do
    -- Step 1: Propagate coupling across binding reads, intrinsically coupled
    -- statement mentions of non-cell bindings, forward non-cell reads, and
    -- later reads of unannotated contextual constants.
    let mut propChanged := true
    for _ in [:m + 1] do
      if !propChanged then break
      propChanged := false
      for k in [:m] do
        for nm in mentionsAt.getD k [] do
          if let some j := ownerIdx.get? nm then
            if j ≠ k then
              let kSep := sep.getD k false
              let jSep := sep.getD j false
              if kSep && !jSep then
                sep := sep.set! k false
                propChanged := true
              else if !(directSep.getD k false) && jSep && !cellBindings.contains nm then
                sep := sep.set! j false
                propChanged := true
              else if (j > k && !cellBindings.contains nm) ||
                      (k > j && contextualConstBindings.contains nm) then
                if kSep then
                  sep := sep.set! k false
                  propChanged := true
                if jSep then
                  sep := sep.set! j false
                  propChanged := true
    -- Step 2: Check whether any SCC in the resulting unit graph holds >= 2 init units.
    let mut uTargets : Std.HashMap String (List Nat) := {}
    let mut uMentions : Array (List String) := #[]
    let mut uInitKind : Array (Option (Option Nat)) := #[] -- none = fn, some (some k) = initStmt k, some none = residual
    for ((fn, _), idx) in all.zipIdx do
      uTargets := uTargets.insert fn.name (idx :: uTargets.getD fn.name [])
      uMentions := uMentions.push (fnMentions.getD idx [])
      uInitKind := uInitKind.push none
    for k in [:m] do
      if sep.getD k false then
        let uIdx := uMentions.size
        for nm in ownTargets.getD k [] do
          uTargets := uTargets.insert nm (uIdx :: uTargets.getD nm [])
        uMentions := uMentions.push (mentionsAt.getD k [])
        uInitKind := uInitKind.push (some (some k))
    let residual := (List.range m).filter fun k => !(sep.getD k false)
    if !residual.isEmpty then
      let uIdx := uMentions.size
      let resNames := (residual.flatMap (ownTargets.getD · []) ++ genericClasses).eraseDups
      for nm in resNames do
        uTargets := uTargets.insert nm (uIdx :: uTargets.getD nm [])
      let resMentions := (residual.flatMap (mentionsAt.getD · [])).eraseDups
      uMentions := uMentions.push resMentions
      uInitKind := uInitKind.push (some none)
    let edgeTable := uMentions.zipIdx.map fun (ms, i) =>
      let found := ms.foldl (fun seen name =>
        (uTargets.getD name []).foldl (·.insert ·) seen) ({} : Std.HashSet Nat)
      ((found.erase i).toList.mergeSort (· ≤ ·))
    let mut sccChanged := false
    for component in Lean.SCC.scc (List.range edgeTable.size) (edgeTable.getD · []) do
      let initMembers := component.filterMap fun u => uInitKind.getD u none
      if initMembers.length ≥ 2 then
        for im in initMembers do
          if let some k := im then
            if sep.getD k false then
              sep := sep.set! k false
              sccChanged := true
    if !sccChanged then break
  -- If fewer than 2 init units would result, keep one monolithic `.initialization`.
  let sepCount := (List.range m).countP fun k => sep.getD k false
  let resCount := m - sepCount
  if sepCount == 0 || (sepCount == 1 && resCount == 0) then
    return ⟨m, Array.replicate m false⟩
  return ⟨m, sep⟩

/-- Pre-parsed and indexed per-module data cached inside `--unit-worker 8`
by `moduleId` so `inspect-module`, `check-applications`, `project-unit`, and
`render-refusal` parse and index each module once per worker rather than once
per SCC. -/
private structure PreparedModule where
  ast : Json
  declIndex : DeclarationIndex
  declSites : DeclarationSites
  all : List (Fragment.Fn × List Fragment.TypeParam)
  initStmts : List Fragment.Stmt
  genericClasses : List String
  initPartition : InitPartition
  moduleOwned : List String
  moduleConfined : List ModuleConfinement.ConfinedBinding
  fnRefs : List (Nat × UnitRef × Fragment.Fn)
  unitIds : List (UnitRef × String)
  initArr : Array Json
  hasArrayProto : Bool
  hasApplications : Bool
  initOrder : Option String

private def prepareModule (rawAst : Json) : Except String PreparedModule := do
  Fragment.symbolNumbersApart [rawAst]
  let ast ← Fragment.canonicalSymbols rawAst
  let declIndex ← DeclarationIndex.of (ast.getObjValD "declarations")
  let declSites := DeclarationSites.of ast "self.ts"
  let bare := ast.setObjVal! "modules" (.arr #[]) |>.setObjVal! "declarations" (Json.mkObj [
    ("roots", .arr #[]), ("definitions", .arr #[]), ("values", .arr #[]),
    ("symbols", .arr #[]), ("applications", .arr #[])
  ])
  let all ← Fragment.decodeAstWithParams bare
  let initStmts ← Fragment.decodeInit ast
  let omitted ← Fragment.decodeOmittedMentions ast
  let exported ← Fragment.decodeExportedBindings ast
  let moduleOwned := SourceElaboration.ownedModuleCells initStmts (all.map (·.1.body)) omitted
  let classes := SourceElaboration.sourceClasses initStmts
  let genericClasses := SourceClaimJson.genericClassNames (ast.getObjValD "init")
  let initPartition := partitionInit all initStmts classes genericClasses
  let moduleConfined := ModuleConfinement.classifyModule initStmts (all.map (·.1)) omitted exported false
  let mut fnCounts : Std.HashMap String Nat := {}
  let mut fnRefs : List (Nat × UnitRef × Fragment.Fn) := []
  let mut unitIds : List (UnitRef × String) := []
  for ((fn, _), idx) in all.zipIdx do
    let k := fnCounts.getD fn.name 0
    fnCounts := fnCounts.insert fn.name (k + 1)
    let ref : UnitRef := .declaration fn.name k
    fnRefs := fnRefs ++ [(idx, ref, fn)]
    unitIds := unitIds ++ [(ref, s!"{fn.name}@{fn.namePos.1}")]
  for k in initPartition.separableIndices do
    unitIds := unitIds ++ [(.initStmt k, s!"init:{k}")]
  if !initPartition.residualIndices.isEmpty then
    unitIds := unitIds ++ [(.initialization, "init")]
  let initArr : Array Json := (← jArr ast "init").toArray
  let hasArrayProto := declIndex.definitions.contains EquationLowering.arrayProtoIdentity
  let apps := ((ast.getObjValD "declarations").getObjValAs? (Array Json) "applications").toOption.getD #[]
  let initOrder : Option String :=
    if initStmts.isEmpty then none
    else match checkInitializationOrder ({ doc := #[] } : EquationStore.State) all initStmts with
      | .ok () => none
      | .error reason => some reason
  return {
    ast, declIndex, declSites, all, initStmts, genericClasses, initPartition, moduleOwned, moduleConfined,
    fnRefs, unitIds, initArr, hasArrayProto, hasApplications := !apps.isEmpty, initOrder
  }

/-- Extract a module's declaration graph metadata from a `PreparedModule`. -/
private def inspectPreparedModule (pm : PreparedModule) (location : String) (hasAbsent : Bool := false) :
    Except String Json := do
  let ast := pm.ast
  let all := pm.all
  let init := pm.initStmts
  let ownedCells := pm.moduleOwned
  let confinedBindings := if hasAbsent then [] else pm.moduleConfined
  let code := init ++ all.flatMap (·.1.body)
  let fnNames := (all.map (·.1.name)).eraseDups
  let stableFunctions := fnNames.filter fun n => !code.any (SourceElaboration.assignsStmt n)
  let classes := SourceElaboration.sourceClasses init
  let genericClasses := SourceClaimJson.genericClassNames (ast.getObjValD "init")
  let initBindings : List Json := init.zipIdx.flatMap fun (stmt, k) =>
    let ownerRef := pm.initPartition.ownerOf k
    match stmt with
    | .constants _ bs => (bs.filter fun b => !genericClasses.contains b.name).map fun b =>
      let written := b.annot.isSome && !b.early && !classes.contains b.name
      let ifaceJson : Json := if written then
          encodeBindingInterface {
            name := b.name, kind := .written, ownedCell := false,
            bindingEnv := { slots := [(b.name, .written, [])], heads := #[], origins := #[] }
          }
        else Json.null
      Json.mkObj [
        ("name", toJson b.name), ("written", toJson written),
        ("ownedCell", toJson false), ("interface", ifaceJson),
        ("owner", toJson ownerRef)
      ]
    | .mutables _ bs => (bs.filter (·.early)).map fun b =>
      Json.mkObj [
        ("name", toJson b.name), ("written", toJson false),
        ("ownedCell", toJson (ownedCells.contains b.name)), ("interface", Json.null),
        ("owner", toJson ownerRef)
      ]
    | _ => []
  let bound := init.flatMap Fragment.Stmt.bound
  let initTargetNames := (bound ++ bound.map Fragment.selfBindingOf ++ genericClasses).eraseDups
  let valueImports : Std.HashMap String Json := Id.run do
    let vals := ((ast.getObjValD "declarations").getObjValAs? (Array Json) "values").toOption.getD #[]
    let mut entries : List (String × Json) := []
    for v in vals do
      if let .ok localName := (v.getObjValD "binding").getObjValAs? String "local" then
        if let .ok decl := v.getObjVal? "declaration" then
          if let (.ok mod, .ok name, .ok span) :=
              (decl.getObjValAs? String "module", decl.getObjValAs? String "name",
               (fromJson? (decl.getObjValD "span") : Except String Span)) then
            entries := entries ++ [(localName, Json.mkObj [
              ("local", toJson localName), ("module", toJson mod),
              ("name", toJson name), ("span", toJson span)
            ])]
    -- Reject ambiguous duplicate localNames, matching `Imports.documentReads`.
    let names := entries.map Prod.fst
    let mut m : Std.HashMap String Json := {}
    for (localName, row) in entries do
      if names.count localName == 1 then
        m := m.insert localName row
    return m
  -- Build unit list and intra-file edge & SCC tables with partitioned init units.
  let mut fnCounts : Std.HashMap String Nat := {}
  let mut unitRefs : Array UnitRef := #[]
  let mut unitIds : List (UnitRef × String) := []
  let mut unitMentions : Array (List String) := #[]
  let mut targets : Std.HashMap String (List Nat) := {}
  let mut units : List Json := []
  for (fn, tps) in all do
    let idx := fnCounts.getD fn.name 0
    fnCounts := fnCounts.insert fn.name (idx + 1)
    let ref : UnitRef := .declaration fn.name idx
    let unitId := s!"{fn.name}@{fn.namePos.1}"
    let uIdx := unitRefs.size
    unitRefs := unitRefs.push ref
    unitIds := unitIds ++ [(ref, unitId)]
    targets := targets.insert fn.name (uIdx :: targets.getD fn.name [])
    let mentions := (fn.body.flatMap SourceElaboration.stmtNames).eraseDups
    unitMentions := unitMentions.push mentions
    let localDeps := mentions.filter fun n => fnNames.contains n
    let initReads := mentions.filter fun n => initTargetNames.contains n
    let impReads := mentions.filterMap valueImports.get?
    let hasStated := fn.stated.isSome || fn.guard.isSome || !fn.ensures.isEmpty || !fn.effectParams.isEmpty || !fn.callbackRequires.isEmpty
    let statedJson : Json := if !hasStated then Json.null else
      let polyOpt : Option CallEffects.PolyEffect := fn.basePolyEffect
      let eff : QualifiedEffect := match fn.stated with
        | some s => ({ s with poly := polyOpt }, .top)
        | none => QualifiedEffect.ofClosed .top false .top (poly := polyOpt)
      -- Parallel-eligible iff PassProposals skips tightening (`PassProposals.proposeOne`):
      -- explicit `stated` at `keepAll` or with spine regions, and a return type
      -- that cannot expand to a callable (`isNonCallableReturn`).
      let statedTight := fn.stated.any fun s =>
        (s.closed == ⟨.keep, .keep, .keep⟩ && !s.fresh && isPrimitiveReturn fn.ret) ||
        (!s.regions.isEmpty && s.spec.isNone)
      let parallelEligible := tps.isEmpty && !fn.async && !fn.params.any (·.rest) &&
        fn.effectParams.isEmpty && statedTight && isNonCallableReturn fn.ret
      Json.mkObj [
        ("effect", encodeQualifiedEffect eff),
        ("ensures", toJson fn.ensures),
        ("guard", toJson (fn.guard.map guardPromise)),
        ("parallelEligible", toJson parallelEligible)
      ]
    units := units ++ [Json.mkObj [
      ("ref", toJson ref),
      ("unitId", toJson unitId),
      ("name", toJson fn.name),
      ("namePos", toJson fn.namePos),
      ("localDeps", toJson localDeps),
      ("initBindingsRead", toJson initReads),
      ("imports", Json.arr impReads.toArray),
      ("stated", statedJson),
      ("async", toJson fn.async),
      ("generic", toJson (!tps.isEmpty))
    ]]
  let initArrStmts := init.toArray
  for k in pm.initPartition.separableIndices do
    if let some stmt := initArrStmts[k]? then
      let ref : UnitRef := .initStmt k
      let unitId := ref.initWire
      let uIdx := unitRefs.size
      unitRefs := unitRefs.push ref
      unitIds := unitIds ++ [(ref, unitId)]
      let ownBound := Fragment.Stmt.bound stmt
      let ownTargets := (ownBound ++ ownBound.map Fragment.selfBindingOf).eraseDups
      for nm in ownTargets do
        targets := targets.insert nm (uIdx :: targets.getD nm [])
      let mentions := (SourceElaboration.stmtNames stmt).eraseDups
      unitMentions := unitMentions.push mentions
      let localDeps := mentions.filter fun n => fnNames.contains n
      let initReads := mentions.filter fun n => initTargetNames.contains n && !ownTargets.contains n
      let impReads := mentions.filterMap valueImports.get?
      units := units ++ [Json.mkObj [
        ("ref", toJson ref),
        ("unitId", toJson unitId),
        ("name", toJson ":init"),
        ("namePos", toJson stmt.pos),
        ("localDeps", toJson localDeps),
        ("initBindingsRead", toJson initReads),
        ("imports", Json.arr impReads.toArray),
        ("stated", Json.null),
        ("async", toJson false),
        ("generic", toJson false)
      ]]
  let residualStmts := pm.initPartition.residualIndices.filterMap fun k => initArrStmts[k]?
  if !residualStmts.isEmpty then
    let uIdx := unitRefs.size
    unitRefs := unitRefs.push .initialization
    unitIds := unitIds ++ [(.initialization, "init")]
    let ownBound := residualStmts.flatMap Fragment.Stmt.bound
    let ownTargets := (ownBound ++ ownBound.map Fragment.selfBindingOf ++ genericClasses).eraseDups
    for nm in ownTargets do
      targets := targets.insert nm (uIdx :: targets.getD nm [])
    let mentions := (residualStmts.flatMap SourceElaboration.stmtNames).eraseDups
    unitMentions := unitMentions.push mentions
    let localDeps := mentions.filter fun n => fnNames.contains n
    let initReads := mentions.filter fun n => initTargetNames.contains n && !ownTargets.contains n
    let impReads := mentions.filterMap valueImports.get?
    units := units ++ [Json.mkObj [
      ("ref", toJson UnitRef.initialization),
      ("unitId", toJson "init"),
      ("name", toJson ":init"),
      ("namePos", toJson ((0, 0) : Span)),
      ("localDeps", toJson localDeps),
      ("initBindingsRead", toJson initReads),
      ("imports", Json.arr impReads.toArray),
      ("stated", Json.null),
      ("async", toJson false),
      ("generic", toJson false)
    ]]
  let edgeTable := unitMentions.zipIdx.map fun (ms, i) =>
    let found := ms.foldl (fun seen name =>
      (targets.getD name []).foldl (·.insert ·) seen) ({} : Std.HashSet Nat)
    ((found.erase i).toList.mergeSort (· ≤ ·))
  let vertices := List.range edgeTable.size
  let mut groupTable := Array.replicate edgeTable.size ([] : List Nat)
  for component in Lean.SCC.scc vertices (edgeTable.getD · []) do
    let group := component.mergeSort (· ≤ ·)
    for i in group do groupTable := groupTable.setIfInBounds i group
  let groups : List (List UnitRef) := vertices.filterMap fun i =>
    let g := groupTable.getD i []
    if g.head? == some i then some (g.filterMap fun j => unitRefs[j]?) else none
  return Json.mkObj [
    ("location", toJson location),
    ("units", Json.arr units.toArray),
    ("groups", toJson groups),
    ("unitIds", toJson unitIds),
    ("initBindings", Json.arr initBindings.toArray),
    ("ownedCells", toJson ownedCells),
    ("confinedBindings", toJson confinedBindings),
    ("stableFunctions", toJson stableFunctions),
    ("classes", toJson classes),
    ("hasApplications", toJson pm.hasApplications)
  ]

/-- Extract a module's declaration graph metadata so the TS `UnitScheduler`
computes Tarjan SCCs and classifies `stated` vs `inferred` edges without
duplicating Lean AST/effect decoding. -/
def inspectModule (rawAst : Json) (location : String) : Except String Json := do
  inspectPreparedModule (← prepareModule rawAst) location

/-- Check every written type application in `declarations.applications` once
for a module (replacing per-SCC `keepApplications := true` duplication). -/
private def checkModuleApplications (pm : PreparedModule) (budget : PositiveCertificates.SearchBudget) : Except String Json := do
  if !pm.hasApplications then return Json.mkObj [("ok", toJson true)]
  let emptyCode := Json.arr #[.arr #[], .arr #[]]
  let (declarations, _) := pm.declIndex.slice emptyCode [] pm.hasArrayProto (keepApplications := true)
  let minimalAst := pm.ast
    |>.setObjVal! "modules" (.arr #[])
    |>.setObjVal! "functions" (.arr #[])
    |>.setObjVal! "init" (.arr #[])
    |>.setObjVal! "declarations" declarations
  let key ← minimalAst.getObjValAs? String "file"
  let claims ← fragmentClaims minimalAst key {} []
  let _ ← lowerEquationFront minimalAst claims budget ∅
  return Json.mkObj [("ok", toJson true)]

private structure ProjectedUnit where
  input : UnitInput
  physicalInput : UnitInput
  sites : GroupProjection.Sites
  unitIds : List (UnitRef × String)

private def checkAllowedFields (j : Json) (required optional : List String) : Except String Unit := do
  let .obj kvs := j | throw "expected JSON object"
  for k in required do
    unless kvs.contains k do throw s!"missing required field '{k}'"
  for (k, _) in kvs do
    unless required.contains k || optional.contains k do throw s!"unexpected field '{k}'"

/-- Transitive closure of initialization statement indices whose bindings are
read by `members` / `bodyEntries`, keeping residual statements grouped and
omitting upstream initialization statements that call into `members`. -/
private def includeInitIndices (pm : PreparedModule) (members : List UnitRef)
    (bodyEntries : List (Nat × UnitRef × Fragment.Fn)) : List Nat := Id.run do
  let stmts := pm.initStmts.toArray
  let m := stmts.size
  let mut owners : Std.HashMap String (List Nat) := {}
  for h : k in [:m] do
    let bound := Fragment.Stmt.bound stmts[k]
    for nm in (bound ++ bound.map Fragment.selfBindingOf).eraseDups do
      owners := owners.insert nm (k :: owners.getD nm [])
  let residual := pm.initPartition.residualIndices
  for gc in pm.genericClasses do
    owners := owners.insert gc (residual ++ owners.getD gc [])
  let mut work : List Nat := match members.find? UnitRef.isInit with
    | some (.initStmt k) => [k]
    | some .initialization => residual
    | _ => []
  for (_, _, fn) in bodyEntries do
    for nm in SourceElaboration.moduleReadNames fn.body ++ fn.body.flatMap SourceElaboration.stmtNames do
      for k in owners.getD nm [] do
        work := k :: work
  let mut seen : Std.HashSet Nat := {}
  while !work.isEmpty do
    match work with
    | [] => break
    | k :: rest =>
      work := rest
      if seen.contains k then continue
      seen := seen.insert k
      if !(pm.initPartition.isSeparable.getD k false) then
        for r in residual do
          if !seen.contains r then work := r :: work
      if let some s := stmts[k]? then
        for nm in SourceElaboration.moduleReadNames [s] ++ SourceElaboration.stmtNames s do
          for j in owners.getD nm [] do
            if !seen.contains j then work := j :: work
  (List.range m).filter seen.contains

private def projectUnitRaw (pm : PreparedModule) (req : Json) (extraOptional : List String := []) : Except String ProjectedUnit := do
  checkAllowedFields req [
    "location", "members", "callees", "bindings",
    "unbound", "fuel", "budget", "force", "counting", "familySelection"
  ] ("ast" :: "moduleId" :: "includeInit" :: "needDeclMap" :: "hasAbsent" :: extraOptional)
  let _ ← req.getObjValAs? String "location"
  let members : List UnitRef ← fromJson? (← jField req "members")
  let rawCallees : List (String × Json) ← fromJson? (← jField req "callees")
  let callees ← rawCallees.mapM fun (n, cj) => return (n, ← decodeCalleeAssumption cj)
  let rawBindings : List (String × Json) ← fromJson? (← jField req "bindings")
  let bindings ← rawBindings.mapM fun (n, bj) => return (n, ← decodeBindingInterface bj)
  let unbound : List (String × List (String × String)) ← fromJson? (← jField req "unbound")
  let fuel ← req.getObjValAs? Nat "fuel"
  let budget ← decodeBudget (← jField req "budget")
  let force : List String ← fromJson? (← jField req "force")
  let counting ← req.getObjValAs? Bool "counting"
  let familySelection ← req.getObjValAs? String "familySelection"
  let includeInit : Bool ← match req.getObjVal? "includeInit" with
    | .ok v => fromJson? v
    | .error _ => pure false
  let hasAbsent : Bool ← match req.getObjVal? "hasAbsent" with
    | .ok v => fromJson? v
    | .error _ => pure false
  let ast := pm.ast
  let declIndex := pm.declIndex
  let declSites := pm.declSites
  let initStmts := pm.initStmts
  let moduleOwned := pm.moduleOwned
  let moduleConfined := if hasAbsent then [] else pm.moduleConfined
  let fnRefs := pm.fnRefs
  let unitIds := pm.unitIds
  -- Include all overloads sharing any member function's name so
  -- `sameCodeOverloads` and `ordinarySlots` see the complete overload family.
  let directBodyNames : Std.HashSet String := (fnRefs.filter fun (_, ref, _) => members.contains ref).foldl
    (fun s (_, _, fn) => s.insert fn.name) {}
  let bodyEntries := fnRefs.filter fun (_, ref, fn) => members.contains ref || directBodyNames.contains fn.name
  let bodyIndices := bodyEntries.map (·.1)
  let hasInit := members.any UnitRef.isInit
  let initArr := pm.initArr
  let initIndices : List Nat :=
    if includeInit then includeInitIndices pm members bodyEntries
    else match members.find? UnitRef.isInit with
      | some (.initStmt k) => [k]
      | some .initialization => pm.initPartition.residualIndices
      | _ => []
  let initArrStmts := initStmts.toArray
  let ownInitStmts : List Fragment.Stmt := initIndices.filterMap fun k => initArrStmts[k]?
  let bodyReads := (bodyEntries.flatMap fun (_, _, fn) =>
      SourceElaboration.moduleReadNames fn.body ++ fn.body.flatMap SourceElaboration.stmtNames) ++
    (if ownInitStmts.isEmpty then [] else SourceElaboration.moduleReadNames ownInitStmts ++ ownInitStmts.flatMap SourceElaboration.stmtNames)
  let calleeNames := callees.map Prod.fst
  let sigEntries := fnRefs.filter fun (idx, _, fn) =>
    !bodyIndices.contains idx && (bodyReads.contains fn.name || calleeNames.contains fn.name)
  let sigIndices := sigEntries.map (·.1)
  let effectiveBindings := if includeInit then [] else bindings
  let sliced ← sliceProgram ast bodyIndices sigIndices initIndices
  let extractStubs (stmts : Array Json) (slotNames : List String) : Except String (List (String × Span × Option Json)) := do
    let mut out : List (String × Span × Option Json) := []
    for statement in stmts do
      let bs := (statement.getObjValAs? (Array Json) "bindings").toOption.getD #[]
      for binding in bs do
        let name := (binding.getObjValAs? String "name").toOption.getD ""
        if slotNames.contains name && !out.any (·.1 == name) then
          let pos : Span ← fromJson? (binding.getObjValD "namePos")
          let annotVal := binding.getObjValD "annot"
          let annot : Option Json := if annotVal.isNull then none else some annotVal
          out := out ++ [(name, pos, annot)]
    return out
  let slotNames := effectiveBindings.map Prod.fst
  let physicalStubs ← if slotNames.isEmpty then pure [] else extractStubs initArr slotNames
  let canonStubs ← if slotNames.isEmpty then pure [] else
    extractStubs (initArr.map fun st => declSites.rows.getD st st) slotNames
  let physicalOrigins : List Json := effectiveBindings.flatMap fun (_, bi) =>
    bi.bindingEnv.origins.toList.filterMap (·.map fun id => declSites.physicalIds.getD id id)
  let physicalAnnots : List Json := physicalStubs.filterMap (·.2.2)
  let code := Json.arr #[sliced.getObjValD "functions", sliced.getObjValD "init",
    toJson physicalOrigins, toJson physicalAnnots]
  let hasCellBinding := effectiveBindings.any (·.2.kind == .cell)
  let names := (bodyReads ++ bodyEntries.map (·.2.2.name) ++ sigEntries.map (·.2.2.name) ++
    calleeNames ++ slotNames ++
    if hasCellBinding then [Fragment.throwUninitializedName] else []).eraseDups
  -- Keep `ArrayProto` whenever the file declares it (every imported module,
  -- every importing file, and every file using arrays), so same-file and
  -- cross-file SCC units share a consistent `builtins` presence for `BuiltinsRel`.
  let readBuiltins := pm.hasArrayProto || callees.any fun (_, a) => match a with
    | .certified _ _ _ tbl _ => tbl.builtins.isSome
    | _ => false
  let (declarations, missing) := declIndex.slice code names readBuiltins
    (captured := if hasCellBinding then [Fragment.throwUninitializedName] else []) (keepApplications := false)
  let sliced := sliced.setObjVal! "declarations" declarations
  let owned := ownedIn moduleOwned names code
  let confined := ModuleConfinement.confinedIn moduleConfined names
  let initOrder : Option String := if hasInit then pm.initOrder else none
  let (normAst, sites, normForce, normMissing, normStubs) :=
    normalizeUnitAst sliced declSites force missing canonStubs "self.ts"
  let unitInput : UnitInput := {
    members, ast := normAst, initOrder, ownedCells := owned, confinedBindings := confined,
    callees, bindings := effectiveBindings, bindingStubs := normStubs, unbound, missing := normMissing,
    mode := 8, fuel, budget, force := normForce, counting, familySelection
  }
  let physicalBindings := effectiveBindings.map fun (n, bi) =>
    (n, { bi with bindingEnv := { bi.bindingEnv with
      origins := bi.bindingEnv.origins.map (·.map fun id => declSites.physicalIds.getD id id) } })
  let physicalInput : UnitInput := {
    members, ast := sliced, initOrder, ownedCells := owned, confinedBindings := confined,
    callees, bindings := physicalBindings, bindingStubs := physicalStubs, unbound, missing,
    mode := 8, fuel, budget, force, counting, familySelection
  }
  return { input := unitInput, physicalInput, sites, unitIds }

/-- Build a canonical, self-relative `UnitInput`, its `wire` key, declaration
remapping table (`declMap`), and physical `unitIds` for one SCC of a parsed
module AST. -/
private def projectUnitWith (pm : PreparedModule) (req : Json) : Except String Json := do
  let p ← projectUnitRaw pm req
  let needDeclMap : Bool ← match req.getObjVal? "needDeclMap" with
    | .ok v => fromJson? v
    | .error _ => pure true
  let declMap := if needDeclMap then
      p.sites.declarations.toList.map fun (canon, phys) => toJson (canon, phys)
    else []
  return Json.mkObj [
    ("input", encodeUnitInput p.input),
    ("wire", toJson p.input.wire),
    ("declMap", Json.arr declMap.toArray),
    ("unitIds", toJson p.unitIds)
  ]

def projectUnit (req : Json) : Except String Json := do
  let pm ← prepareModule (← jField req "ast")
  projectUnitWith pm req

/-- Build the physical `FilePlans` for a unit (used only by `renderRefusal` on
refusals so diagnostic messages, `NodeRecord`s, and obligation failures print
in physical file coordinates). -/
private def planPhysicalUnit (u : UnitInput) : Except String (FilePlans × Nat) := do
  unless u.mode == 8 do throw "unit mode must be 8"
  let (claims, raw) ← unitFront u
  let hasInit := u.members.any UnitRef.isInit
  let owned := (u.ownedCells ++ (u.bindings.filter (·.2.ownedCell)).map (·.1)).eraseDups
  let initOrd := if hasInit then u.initOrder <|> raw.initOrder else u.initOrder
  let fr := { raw with moduleOwned := owned, moduleConfined := u.confinedBindings, initOrder := initOrd, initRef := unitInitRef u.members }
  let refs := (UnitNames.ofFront fr).references
  let some leaderRef := u.members.head? | throw "empty unit member list"
  let some idx := refs.finIdxOf? leaderRef | throw "missing unit leader"
  let i := idx.val
  let indices := Std.HashMap.ofList refs.toList.zipIdx
  let indexOf := fun (id : UnitRef) => match indices.get? id with
    | some j => Except.ok j
    | none => .error s!"missing unit member {repr id}"
  let membersIdx ← u.members.mapM indexOf
  let groups := membersIdx.foldl (fun gs j => gs.setIfInBounds j membersIdx) fr.groupTable
  let fr := { fr with groupTable := groups }
  let imp := unitImports u fr membersIdx
  let order := (PassProposals.calleesFirst fr membersIdx).filter (!fr.isInitialization ·)
  let front : PlanningFront u.force := {
    claims, raw := fr, qualified := imp.imports.qualified,
    proposalInputs := some ⟨order, fr.init.flatMap SourceElaboration.stmtNames, imp.known, false⟩
  }
  let names := some [memberName (fr.unitId i)]
  let (f₀, _) ← unitPlan u imp.imports imp.est imp.tables imp.sameFileChecks names front imp.known
  return (PassUnit.preparedMode8 u.force {} true f₀, i)

/-- Render a refused `UnitOutput.verdict` back into physical file coordinates
using `RequestCli.failureMessage`, `RequestCli.memberError`, and
`Sites.printContracts`. Called only on refusals. -/
private def renderRefusalWith (pm : PreparedModule) (req : Json) : Except String Json := do
  let p ← projectUnitRaw pm req ["verdict"]
  let verdict ← jField req "verdict"
  let failure : StoredFailure ← fromJson? (← jField verdict "refusal")
  let contractsText ← p.sites.printContracts (Json.mkObj [("contracts", verdict.getObjValD "contracts")])
  let contractsJson ← Json.parse contractsText
  let contracts := contractsJson.getObjValD "contracts"
  let rawElab : Option String ← match verdict.getObjVal? "elaboration" with
    | .ok .null | .error _ => pure none
    | .ok v => some <$> v.getStr?
  let needPlan := failure.readsPlan || rawElab.isSome
  let planResult : Except String (FilePlans × Nat) :=
    if needPlan then planPhysicalUnit p.physicalInput else .error "no physical plan needed"
  let plan := planResult.map Prod.fst
  let rendered ← RequestCli.failureMessage failure p.sites plan p.physicalInput.fuel
  let elaboration : Option String ← match failure with
    | .planning reason => pure (some (match plan with | .error msg => msg | .ok _ => reason))
    | .elaboration unit => match RequestCli.memberError plan unit with
      | .ok (why, _) => pure (some why)
      | .error _ => pure rawElab
    | _ => match planResult with
      | .ok (f, i) => pure (f.elaborationRefusal (some [memberName (f.fr.unitId i)]) <|> rawElab)
      | .error _ => pure rawElab
  return Json.mkObj [
    ("refusal", toJson rendered),
    ("elaboration", toJson elaboration),
    ("contracts", contracts)
  ]

def renderRefusal (req : Json) : Except String Json := do
  let pm ← prepareModule (← jField req "ast")
  renderRefusalWith pm req

/-! ## CLI entry points: `--check-unit 8` and `--unit-worker 8` -/

/-- One-shot CLI command `--check-unit 8 <unit-input.json>`: reads a `UnitInput`
JSON document, runs `unitResult`, prints the `UnitOutput` JSON line to stdout,
and exits 0 on an accepted verdict or 1 on a refusal. -/
def checkUnitFile (path : String) (budgetOverride : Option PositiveCertificates.SearchBudget := none)
    (forceOverride : List String := []) : IO UInt32 := do
  let raw ← RequestCli.readJson path
  match raw >>= decodeUnitInput with
  | .error e => RequestCli.refuse e
  | .ok u =>
    let u := match budgetOverride with | some b => { u with budget := b } | none => u
    let u := if forceOverride.isEmpty then u else { u with force := forceOverride }
    match unitResult u with
    | .error e => RequestCli.refuse e
    | .ok (out, bytes) =>
      RequestCli.printFlushed bytes
      match out.verdict with
      | .accepted .. => return 0
      | .refused .. => return 1

/-- Handle one JSON-line request of `--unit-worker 8`:
- `{"op": "check-unit", "input": <UnitInput>}`
- `{"op": "match-rows", "callee": <RowTable>, "calleeName": <String>, "caller": <RowTable>, "callerName": <String>}`
- `{"op": "inspect-module", "ast": <Fragment>, "location": <String>}`
- `{"op": "project-unit", ...}`
- `{"op": "render-refusal", ..., "verdict": <RefusedVerdict>}`
- `{"op": "unbound-imports", "ast": <Fragment>}` -/
private def resolvePreparedModule (cache : Std.HashMap String PreparedModule) (j : Json) :
    Except String (PreparedModule × Std.HashMap String PreparedModule) := do
  match j.getObjValAs? String "moduleId" with
  | .ok mid =>
    match cache[mid]? with
    | some pm => return (pm, cache)
    | none =>
      let rawAst ← jField j "ast"
      let pm ← prepareModule rawAst
      let cache' := if cache.size ≥ 8 then ({} : Std.HashMap String PreparedModule).insert mid pm else cache.insert mid pm
      return (pm, cache')
  | .error _ =>
    let rawAst ← jField j "ast"
    let pm ← prepareModule rawAst
    return (pm, cache)

private def handleWorkerRequestCached (cache : Std.HashMap String PreparedModule) (line : String) :
    Except String (String × Std.HashMap String PreparedModule) := do
  let j ← Json.parse line
  match ← j.getObjValAs? String "op" with
  | "check-unit" =>
    fieldsExactly j ["op", "input"]
    let u ← decodeUnitInput (← jField j "input")
    let (_, bytes) ← unitResult u
    return (bytes, cache)
  | "match-rows" =>
    fieldsExactly j ["op", "callee", "calleeName", "caller", "callerName"]
    let callee ← decodeFullRowTable (← jField j "callee")
    let calleeName ← j.getObjValAs? String "calleeName"
    let caller ← decodeFullRowTable (← jField j "caller")
    let callerName ← j.getObjValAs? String "callerName"
    let ok := rowTablesAgree callee calleeName caller callerName
    return ((Json.mkObj [("ok", toJson ok)]).compress, cache)
  | "inspect-module" =>
    checkAllowedFields j ["op", "location"] ["ast", "moduleId", "hasAbsent"]
    let (pm, cache') ← resolvePreparedModule cache j
    let loc ← j.getObjValAs? String "location"
    let hasAbsent : Bool ← match j.getObjVal? "hasAbsent" with
      | .ok v => fromJson? v
      | .error _ => pure false
    let res ← inspectPreparedModule pm loc hasAbsent
    return (res.compress, cache')
  | "check-applications" =>
    checkAllowedFields j ["op", "budget"] ["ast", "moduleId"]
    let (pm, cache') ← resolvePreparedModule cache j
    let budget ← decodeBudget (← jField j "budget")
    let res ← checkModuleApplications pm budget
    return (res.compress, cache')
  | "project-unit" =>
    let (pm, cache') ← resolvePreparedModule cache j
    let payload := match j with
      | .obj kvs => Json.mkObj (kvs.toList.filter (·.1 != "op"))
      | other => other
    let res ← projectUnitWith pm payload
    return (res.compress, cache')
  | "render-refusal" =>
    let (pm, cache') ← resolvePreparedModule cache j
    let payload := match j with
      | .obj kvs => Json.mkObj (kvs.toList.filter (·.1 != "op"))
      | other => other
    let res ← renderRefusalWith pm payload
    return (res.compress, cache')
  | "unbound-imports" =>
    fieldsExactly j ["op", "ast"]
    let rawAst ← jField j "ast"
    Fragment.symbolNumbersApart [rawAst]
    let ast ← Fragment.canonicalSymbols rawAst
    let sc ← ImportScope.of ast
    let unbound := SourceClaimJson.unboundImports sc ast
    return ((Json.mkObj [("unbound", toJson unbound)]).compress, cache)
  | other => throw s!"unknown unit-worker op '{other}'"

def handleWorkerRequest (line : String) : Except String String :=
  Prod.fst <$> handleWorkerRequestCached {} line

/-- Persistent stdin/stdout JSON-line worker (`--unit-worker 8`). Each input
line yields one flushed JSON line on stdout (`{"error": ...}` on malformed
requests) until stdin closes. Caches `PreparedModule` by `moduleId` in memory
across requests in the same worker. -/
def unitWorker : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut cache : Std.HashMap String PreparedModule := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    let (reply, nextCache) ← IO.lazyPure fun _ =>
      match handleWorkerRequestCached cache trimmed with
      | .ok (out, c') => (out, c')
      | .error msg => ((Json.mkObj [("error", toJson msg)]).compress, cache)
    cache := nextCache
    RequestCli.printFlushed reply
  return 0

end Verification.UnitCheck
