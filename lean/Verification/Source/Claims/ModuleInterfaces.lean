module

public import Verification.Source.Claims.FragmentFront

@[expose] public section

/-! Closed component results consumed at the stage-store replay boundary. -/
namespace Verification.SourceClaimJson
open Lean ProgramTyping SourceElaboration

/-- The complete module wire document represented by a decoded module. -/
def interfaceModuleJson (m : Fragment.ModuleAst) : Json :=
  Json.mkObj [("location", toJson m.location), ("sourceSha256", toJson m.sourceSha256),
    ("declarations", m.document.getObjValD "declarations"), ("init", m.document.getObjValD "init"),
    ("functions", m.document.getObjValD "functions"),
    ("exportedBindings", m.document.getObjValD "exportedBindings"),
    ("absent", toJson (m.absent.map fun (n, p, r) =>
      Json.mkObj [("name", toJson n), ("namePos", toJson p), ("reason", toJson r)]))]

/-- One projection per module, including an ordinary row for every function
whose stronger footprint has no closed check; a module with an established
entry carries its interface rows (`rows`), each established entry its
interface type in them (`interface`). -/
def encodeInterfaces (modules : List Fragment.ModuleAst) (est : Established) (tables : List (String × RowTable)) :
    Except String Json := do
  let rows ← modules.mapM fun m => do
    let table := tables.lookup m.location
    let entries ← (← jArr m.document "functions").mapM fun f => do
      let n ← f.getObjValAs? String "name"
      let p ← jField f "namePos"
      let value := match est.lookup (m.location, n) with
        | none => Json.null
        | some ((s, ret), u) => Json.mkObj ([("exits", toJson s.exits),
            ("resultExits", toJson (EffectJson.classExits ret false)), ("unit", toJson u),
            ("interface", toJson ((table.bind (·.interfaces.lookup n)).getD []))] ++
            (match s.spec with | some sp => [("spec", EffectCodec.effectSpecJ sp)] | none => []) ++
            (match s.poly with | some pe => [("poly", EffectCodec.polyEffectJ pe)] | none => []) ++
            (if s.preservesPublic then [("preservesPublic", toJson true)] else []))
      return Json.mkObj [("name", toJson n), ("namePos", p), ("established", value)]
    return Json.mkObj [("module", interfaceModuleJson m), ("entries", toJson entries),
      ("rows", (table.map RowTable.rowsWire).getD Json.null)]
  EffectCodec.document (Json.mkObj [("modules", toJson rows)])

/-- Decode a store-authorized result, requiring its exact shape and each
complete module document to match the importing fragment: its entries,
and each module's interface rows with its entries' interface types. -/
def decodeInterfaces (sc : ImportScope) (j : Json) : Except String (Established × List (String × RowTable)) := do
  fieldsExactly j ["modules"]
  let mut seen : List String := []
  let mut out : Established := []
  let mut tables : List (String × RowTable) := []
  for row in ← jArr j "modules" do
    fieldsExactly row ["module", "entries", "rows"]
    let m ← Fragment.decodeModule (← jField row "module")
    if seen.contains m.location then throw "duplicate interface module"
    seen := seen ++ [m.location]
    let some expected := sc.modules.find? (·.location == m.location)
      | throw s!"interface of unknown module {m.location}"
    if interfaceModuleJson expected != interfaceModuleJson m then throw s!"stale interface: {m.location}"
    let fs ← jArr m.document "functions"
    let entries ← jArr row "entries"
    if entries.length != fs.length then throw "incomplete interface"
    let mut ifaces : List (String × List Nat) := []
    for (entry, f) in entries.zip fs do
      fieldsExactly entry ["name", "namePos", "established"]
      let n ← entry.getObjValAs? String "name"
      if n != (← f.getObjValAs? String "name") || (← jField entry "namePos") != (← jField f "namePos") then
        throw "interface function identity mismatch"
      let e ← jField entry "established"
      if e == Json.null then continue
      let hasSpec := (e.getObjVal? "spec").isOk
      let hasPoly := (e.getObjVal? "poly").isOk
      let hasPreservesPublic := (e.getObjVal? "preservesPublic").isOk
      fieldsExactly e (["exits", "resultExits", "unit", "interface"] ++
        (if hasSpec then ["spec"] else []) ++ (if hasPoly then ["poly"] else []) ++
        (if hasPreservesPublic then ["preservesPublic"] else []))
      let at_ := fun (field : String) (msg : String) => s!"the interface entry {n} of {m.location}: {field}: {msg}"
      let s ← (do EffectJson.StatedEffect.ofExits (← fromJson? (← jField e "exits"))).mapError (at_ "exits")
      let spec ← if hasSpec then
          some <$> (EffectCodec.decodeSpec (← jField e "spec")).mapError (at_ "spec")
        else pure none
      let poly ← if hasPoly then
          some <$> (EffectCodec.decodePoly (← jField e "poly")).mapError (at_ "poly")
        else pure none
      let preservesPublic ← if hasPreservesPublic then do
          let b ← (fromJson? (← jField e "preservesPublic") : Except String Bool).mapError (at_ "preservesPublic")
          if !b then throw (at_ "preservesPublic" "must be true when present")
          pure b
        else pure false
      let s := { s with spec, poly, preservesPublic }
      let (ret, rt, ra, rf, rfr, rfo) ← (do EffectJson.classOfExits (← fromJson? (← jField e "resultExits"))).mapError (at_ "resultExits")
      if rt || ra.isSome || rf || rfr || rfo then throw (at_ "resultExits" "a returned function's established exits bound no throw")
      let u ← e.getObjValAs? String "unit"
      if !u.startsWith s!"module:{m.location}#" then throw "interface group identity mismatch"
      ifaces := ifaces ++ [(n, ← fromJson? (← jField e "interface"))]
      out := out ++ [((m.location, n), (s, ret), u)]
    match ← jField row "rows" with
    | .null => if !ifaces.isEmpty then throw "established entries without interface rows"
    | r =>
      if ifaces.isEmpty then throw "interface rows without an established entry"
      tables := tables ++ [(m.location, ← decodeRowTable r ifaces)]
  return (out, tables)

/-- Dependency discovery and canonical SCC order, shared with direct use. -/
def interfacePlan (ast selection : Json) : Except String Json := do
  let sc ← ImportScope.of ast
  fieldsExactly selection ["names", "imports", "functions", "own"]
  let names : Option (List String) ← fromJson? (← jField selection "names")
  let given : List String ← fromJson? (← jField selection "imports")
  let fixed : List String ← fromJson? (← jField selection "functions")
  let own : List String ← fromJson? (← jField selection "own")
  if own.any (fun l => !sc.modules.any (·.location == l)) then throw "unknown own module"
  let needs ← requestedInterfaceNeeds sc ast names given fixed own
  let components := (interfaceComponents needs).map fun c =>
    let dependencies := ((c.flatMap fun n => n.reads.map (·.location)).eraseDups.filter
      fun l => !c.any (·.module.location == l)).mergeSort (· ≤ ·)
    let reqNames := c.map fun n => Json.mkObj [("location", toJson n.module.location), ("names", toJson n.names)]
    Json.mkObj [("modules", toJson (c.map fun n => interfaceModuleJson n.module)),
      ("names", toJson reqNames), ("dependencies", toJson dependencies)]
  return Json.mkObj [("components", toJson components)]

end Verification.SourceClaimJson
