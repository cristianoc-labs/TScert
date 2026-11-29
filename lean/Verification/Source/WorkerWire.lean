module

public import Lean.Data.Json
public import Verification.Types.Decode

@[expose] public section

/-! The lines of mode 8's commands (docs/REQUEST-PROTOCOL.md, "The file
worker"): a unit's verdict, the file worker's preparation, and a request the
file worker reads. `pipeline/stage-execution.mts` declares the same lines
(`WorkerLine`, `WorkerRequest`); `tests/json-field-names.mts` compares their
field names. -/
namespace Verification.WorkerWire
open Lean

/-- A unit's verdict line: `{"unit","members","accepted","depends","elaboration","contracts"}`,
its group accepted with the units its verdict rests on; or
`{"unit","members","refusal","elaboration","contracts"}`; `elaboration` the first
elaboration refusal among its group's members, or null; `contracts` the
contracts its group's check read, each once, in their compressed text's
order (`SourceElaboration.ContractRead.toJson`), reporting only. -/
def verdictLine (unit : String) (members : List String) (verdict : Except String (List String))
    (elaboration : Option String) (contracts : List Json) : String :=
  let ext := ("elaboration", match elaboration with | some r => toJson r | none => Json.null)
  let read := ("contracts", Json.arr (contracts.eraseDups.toArray.qsort (·.compress < ·.compress)))
  (match verdict with
    | .ok deps => Json.mkObj ([("unit", toJson unit), ("members", toJson members)] ++
        [("accepted", toJson true)] ++
        [("depends", toJson deps), ext, read])
    | .error reason => Json.mkObj [("unit", toJson unit), ("members", toJson members),
        ("refusal", toJson reason), ext, read]).compress

/-- A contract a unit's check read, on its verdict line
(`SourceElaboration.ContractRead`): a member, `{"member":{"declaration","key"}}`,
the declaration's identity `{"module","name","span"}` as the declaration
document gives it and the key as the document writes one (a string, or
`{"symbol"}`), or a value of the declaration document,
`{"value":{"module","name","specifier","imported","local"}}`. -/
def memberRead (declaration key : Json) : Json :=
  Json.mkObj [("member", Json.mkObj [("declaration", declaration), ("key", key)])]

def valueRead (module name specifier imported localName : String) : Json :=
  Json.mkObj [("value", Json.mkObj [("module", toJson module), ("name", toJson name),
    ("specifier", toJson specifier), ("imported", toJson imported), ("local", toJson localName)])]

/-- A verdict line's elaboration refusal (`verdictLine`). -/
def lineElaboration (line : String) : Except String (Option String) := do
  let j ← Json.parse line
  let e ← j.getObjVal? "elaboration"
  if e.isNull then return none
  return some (← fromJson? e)

/-- The file worker's preparation line: `{"selected","established"}`, the
units the selection checks in the order their checks run, each
`{"unit","members"}`, and the module units the interfaces establish. -/
def preparedLine (selected : List (String × List String)) (established : List String) : String :=
  (Json.mkObj [("selected", Json.arr (selected.map fun (u, ms) =>
      Json.mkObj [("unit", toJson u), ("members", toJson ms)]).toArray),
    ("established", toJson established)]).compress

/-- A request line the file worker reads: `{"units"}`, the units to check by
their identities, or null for every selected unit in order. Any other shape
is refused. -/
def decodeRequest (text : String) : Except String (Option (List String)) := do
  let j ← Json.parse text
  fieldsExactly j ["units"]
  let u ← j.getObjVal? "units"
  if u.isNull then return none
  return some (← fromJson? u)

end Verification.WorkerWire
