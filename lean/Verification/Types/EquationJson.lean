module

public import Lean.Data.Json
public import Verification.Types.EquationGraphs
public import Verification.Types.Decode

@[expose] public section

/-! The tree spelling of RECURSIVE-EQUATIONS §8: a nullary application is
its head's number; every other tree is an object with exactly its own fields,
one spelling each. Decoding refuses an unknown field, a missing one, and a
second spelling of the same tree (`{"app": h, "args": []}` for `h`, an owned
parameter's empty `args`). Both directions are linear in the tree. Source
claims carry graph labels in this spelling (`SourceClaimJson.graphClaim`). -/
namespace Verification.EquationGraphs
open Lean PositiveGraphs

def kindName : ParameterKind → String
  | .value => "value"
  | .arguments => "arguments"
  | .packed => "packed"
  | .spine => "spine"

def kindOf : String → Except String ParameterKind
  | "value" => .ok .value
  | "arguments" => .ok .arguments
  | "packed" => .ok .packed
  | "spine" => .ok .spine
  | k => .error s!"unknown parameter kind '{k}'"

mutual
def Tree.toJson : Tree → Json
  | .app h .nil => toJson h
  | .app h args => Json.mkObj [("app", toJson h), ("args", Json.arr args.toJsons.toArray)]
  | .bound h .nil i => Json.mkObj [("bound", toJson h), ("slot", toJson i)]
  | .bound h args i =>
    Json.mkObj [("bound", toJson h), ("args", Json.arr args.toJsons.toArray), ("slot", toJson i)]
  | .argument i => Json.mkObj [("arg", toJson i)]
  | .local i => Json.mkObj [("local", toJson i)]
  | .var o i k => Json.mkObj [("var", toJson i), ("owner", toJson o), ("kind", kindName k)]
  | .meet ps => Json.mkObj [("meet", Json.arr ps.toJsons.toArray)]
/-- A union's trees. -/
def Types.toJsons : Types → List Json
  | .nil => []
  | .cons t ts => t.toJson :: ts.toJsons
/-- Arguments, each a union spelled as an array of trees. -/
def Args.toJsons : Args → List Json
  | .nil => []
  | .cons ts args => Json.arr ts.toJsons.toArray :: args.toJsons
end

mutual
partial def Tree.fromJson (j : Json) : Except String Tree :=
  match j with
  | .num _ => match j.getNat? with
    | .ok h => .ok (.app h .nil)
    | .error _ => .error "a head is a natural number"
  | .obj kvs => do
    let fields := kvs.toList
    let has (k : String) := fields.any (·.1 == k)
    if has "app" then
      fieldsExactly j ["app", "args"]
      let args ← argsFromJson (← j.getObjVal? "args")
      if args matches .nil then throw "a nullary application is spelled as its head's number"
      return .app (← jNat j "app") args
    else if has "bound" then
      if has "args" then
        fieldsExactly j ["bound", "args", "slot"]
        let args ← argsFromJson (← j.getObjVal? "args")
        if args matches .nil then throw "an owned parameter with no arguments leaves out 'args'"
        return .bound (← jNat j "bound") args (← jNat j "slot")
      else
        fieldsExactly j ["bound", "slot"]
        return .bound (← jNat j "bound") .nil (← jNat j "slot")
    else if has "meet" then
      fieldsExactly j ["meet"]
      return .meet (← typesFromJson (← j.getObjVal? "meet"))
    else if has "arg" then
      fieldsExactly j ["arg"]
      return .argument (← jNat j "arg")
    else if has "local" then
      fieldsExactly j ["local"]
      return .local (← jNat j "local")
    else if has "var" then
      fieldsExactly j ["var", "owner", "kind"]
      return .var (← jNat j "owner") (← jNat j "var") (← kindOf (← (← j.getObjVal? "kind").getStr?))
    else throw s!"unknown tree with fields {fields.map (·.1)}"
  | _ => .error "a tree is a head number or an object"
/-- A union: an array of trees. -/
partial def typesFromJson (j : Json) : Except String Types := do
  let items ← j.getArr?
  items.toList.foldr (fun t acc => do return .cons (← Tree.fromJson t) (← acc)) (pure .nil)
/-- Arguments: an array of unions. -/
partial def argsFromJson (j : Json) : Except String Args := do
  let items ← j.getArr?
  items.toList.foldr (fun t acc => do return .cons (← typesFromJson t) (← acc)) (pure .nil)
end

end Verification.EquationGraphs
