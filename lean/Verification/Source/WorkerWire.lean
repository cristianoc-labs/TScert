module

public import Lean.Data.Json
public import Verification.Types.Decode

@[expose] public section

/-! The verdict line and contract-read encodings (`pipeline/stage-execution.mts`
declares the matching `ContractRead` and `VerdictLine` types;
`tests/json-field-names.mts` compares their field names). -/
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

end Verification.WorkerWire
