module

public import Verification.Source.Claims.Json
public import Verification.Types.StoreMapsCheck

@[expose] public section

/-! # A module interface's rows and the store-map checks on them

An interface entry states the type its function is read at in its module's
store (its interface type) as rows of a table of its own: the module's rows
on the region its interface types reach, numbered from `0`, with the
built-ins. The module publishes an entry only where the store-map check
(`StoreMaps.matchStores`, proved sound by `matchStores_sound`) relates its
own store's interface type to the decoded table's; an importer reads an
entry only where the check relates the table's type to the type its own
store reads the import at. The two checks give the importer's slot type
the module's interface's meaning (`signatureAgrees_of_checks`,
docs/SINGLE-PASS-THEOREM.md, section 7). -/
namespace Verification.SourceClaimJson
open Lean ProgramTyping SourceElaboration LabelStore PositiveGraphs
open EquationGraphs (Tree)

/-- A module's interface rows, decoded: the table's rows by position, its
built-ins, and each published function's interface type as positions. -/
structure RowTable where
  rows : Array (GraphRow Nat)
  builtins : Option (ArrayBuiltins Nat)
  interfaces : List (String × List Nat)

/-- The graph a table presents. -/
def RowTable.graph (t : RowTable) : NormalGraph Nat :=
  NormalGraph.ofRowMap (fun n => t.rows.getD n (.clauses [])) t.builtins

/-- The labels a label's row names, as the store-map check's region needs
them: what it reads, its meet's parts, its scheme's binders and bounds'
binders. -/
@[nospecialize] def rowNeighbours {ι : Type} (G : NormalGraph ι) (i : ι) : List ι :=
  PositiveRules.reads G i ++ PositiveRules.meetParts G i ++
    match G.schemes i with
    | some s => s.binders ++ s.bounds.map (·.1)
    | none => []

/-- The region of a graph the roots reach, with the built-ins' types, in
the order first reached. Stops expanding at schemes with non-empty resolution
(`StoreMapsCheck.schemeOkB` refuses them), schemes nested past `maxSchemeDepth`
(preventing exponential `Tree` blowup on non-regular recursive schemes such as
`Promise<T>.then`), and caps the region size at `maxRows`. -/
@[nospecialize] def rowRegion {ι : Type} [BEq ι] [Hashable ι] (G : NormalGraph ι) (roots : List ι)
    (maxRows : Nat := 16384) (maxSchemeDepth : Nat := 6) : Array ι := Id.run do
  let start := roots ++ match G.builtins with
    | some b => b.proto ++ b.unknown
    | none => []
  let mut seen : Std.HashSet ι := {}
  let mut out : Array ι := #[]
  let mut stack : List (ι × Nat) := start.reverse.map (·, 0)
  while out.size < maxRows do
    match stack with
    | [] => break
    | (i, depth) :: rest =>
      stack := rest
      if seen.contains i then continue
      seen := seen.insert i
      out := out.push i
      let (stop, nextDepth) := match G.schemes i with
        | some s => (!s.resolution.isEmpty || depth >= maxSchemeDepth, depth + 1)
        | none => (false, depth)
      if !stop then
        stack := ((rowNeighbours G i).reverse.map (·, nextDepth)) ++ stack
  return out

/-- Bounded region traversal for single-unit row tables: aborts immediately
with `none` on any uncertifiable scheme (`s.resolution ≠ []`), nested scheme
past `maxSchemeDepth`, or region exceeding `maxRows`. -/
@[nospecialize] def rowRegionBounded {ι : Type} [BEq ι] [Hashable ι] (G : NormalGraph ι)
    (roots : List ι) (maxRows : Nat := 16384) (maxSchemeDepth : Nat := 6) : Option (Array ι) := Id.run do
  let start := roots ++ match G.builtins with
    | some b => b.proto ++ b.unknown
    | none => []
  let mut seen : Std.HashSet ι := {}
  let mut out : Array ι := #[]
  let mut stack : List (ι × Nat) := start.reverse.map (·, 0)
  while true do
    match stack with
    | [] => return some out
    | (i, depth) :: rest =>
      stack := rest
      if seen.contains i then continue
      if out.size >= maxRows then return none
      seen := seen.insert i
      out := out.push i
      let nextDepth ← match G.schemes i with
        | some s =>
          if !s.resolution.isEmpty || depth >= maxSchemeDepth then return none
          else pure (depth + 1)
        | none => pure depth
      stack := ((rowNeighbours G i).reverse.map (·, nextDepth)) ++ stack
  return none

/-- The built-ins on the wire. -/
def builtinsWire (b : Option (ArrayBuiltins Nat)) : Json :=
  match b with
  | some b => Json.mkObj [("proto", toJson b.proto), ("unknown", toJson b.unknown), ("keys", toJson b.keys)]
  | none => Json.null

/-- Canonical sorted deduplicated operand list for `RowTable` positions. -/
def canonNatList (S : List Nat) : List Nat :=
  (S.mergeSort (· ≤ ·)).eraseDups

/-- **A module's interface rows**: the rows of the store `T` on the region
the interface types `ifaces` reach, each label at its position in the
region, as a wire table (`types`, `builtins`), and each interface type as
positions in it. -/
def encodeRowTableWithMap {σ ι : Type} [Labels ι] [StoreView σ ι] (T : σ) (ifaces : List (String × List ι)) :
    Json × List (String × List Nat) × Std.HashMap ι Nat :=
  let G := StoreView.graph T
  let region := rowRegion G (ifaces.flatMap (·.2))
  let pos : Std.HashMap ι Nat := region.zipIdx.foldl (fun m (l, n) => m.insert l n) {}
  let at_ := fun (l : ι) => pos.getD l 0
  let rows := region.toList.map fun l => (StoreView.row T l).map at_ (fun S => canonNatList (S.map at_))
  let builtins := G.builtins.map fun b => ({ proto := b.proto.map at_, unknown := b.unknown.map at_, keys := b.keys } :
    ArrayBuiltins Nat)
  (Json.mkObj [("types", toJson rows), ("builtins", builtinsWire builtins)], ifaces.map fun (n, A) => (n, A.map at_), pos)

def encodeBoundedRowTableWithMap {σ ι : Type} [Labels ι] [StoreView σ ι] (T : σ)
    (ifaces : List (String × List ι)) : Option (Json × List (String × List Nat) × Std.HashMap ι Nat) := do
  let G := StoreView.graph T
  let region ← rowRegionBounded G (ifaces.flatMap (·.2))
  let pos : Std.HashMap ι Nat := region.zipIdx.foldl (fun m (l, n) => m.insert l n) {}
  let at_ := fun (l : ι) => pos.getD l 0
  let rows := region.toList.map fun l => (StoreView.row T l).map at_ (fun S => canonNatList (S.map at_))
  let builtins := G.builtins.map fun b => ({ proto := b.proto.map at_, unknown := b.unknown.map at_, keys := b.keys } :
    ArrayBuiltins Nat)
  return (Json.mkObj [("types", toJson rows), ("builtins", builtinsWire builtins)],
    ifaces.map fun (n, A) => (n, A.map at_), pos)

def encodeRowTable {σ ι : Type} [Labels ι] [StoreView σ ι] (T : σ) (ifaces : List (String × List ι)) :
    Json × List (String × List Nat) :=
  let (j, ifs, _) := encodeRowTableWithMap T ifaces
  (j, ifs)

/-- Keep the equations of the requested interfaces. The store map also
compares the two stores' array builtins, including their absence. -/
def RowTable.restrict (t : RowTable) (names : List String) : RowTable := Id.run do
  let interfaces := t.interfaces.filter (names.contains ·.1)
  let roots := interfaces.flatMap Prod.snd ++ t.builtins.toList.flatMap (fun b => b.proto ++ b.unknown)
  let mut order := #[]
  let mut positions : Std.HashMap Nat Nat := {}
  let mut pending := roots
  while let i :: rest := pending do
    pending := rest
    if positions.contains i then continue
    positions := positions.insert i order.size
    order := order.push i
    let row := t.rows[i]!
    let children := match row with
      | .param binder _ _ => [binder]
      | _ => row.operands.flatten
    pending := children ++ pending
  let index := fun i => positions[i]!
  let rows := order.map fun i => t.rows[i]!.map index (fun S => canonNatList (S.map index))
  let builtins := t.builtins.map fun b => {b with proto := b.proto.map index, unknown := b.unknown.map index}
  return ⟨rows, builtins, interfaces.map fun (n,A) => (n,A.map index)⟩

/-- An empty row table (used for ordinary/uncertified interfaces). -/
def RowTable.empty : RowTable := ⟨#[], none, []⟩

/-- A table's rows on the wire. -/
def RowTable.rowsWire (t : RowTable) : Json :=
  Json.mkObj [("types", toJson t.rows.toList), ("builtins", builtinsWire t.builtins)]

/-- A complete self-contained row table on the wire, including its interface roots. -/
def RowTable.toWire (t : RowTable) : Json :=
  Json.mkObj [("types", toJson t.rows.toList), ("builtins", builtinsWire t.builtins),
    ("interfaces", toJson t.interfaces)]

/-- Decode a module's interface rows, requiring their shape field by field
and every position in the table, with its functions' interface types. -/
def decodeRowTable (j : Json) (interfaces : List (String × List Nat)) : Except String RowTable := do
  fieldsExactly j ["types", "builtins"]
  let rows : List (GraphRow Nat) ← fromJson? (← jField j "types")
  let n := rows.length
  let inTable := fun (ls : List Nat) => ls.all (· < n)
  let named : GraphRow Nat → List Nat
    | .param l _ _ => [l]
    | r => r.operands.flatten
  unless rows.all (fun r => inTable (named r)) do throw "interface rows name a position outside their table"
  let builtins ← match ← jField j "builtins" with
    | .null => pure none
    | b => do
      fieldsExactly b ["proto", "unknown", "keys"]
      let proto : List Nat ← fromJson? (← jField b "proto")
      let unknown : List Nat ← fromJson? (← jField b "unknown")
      let keys : List PropKey ← fromJson? (← jField b "keys")
      unless inTable proto && inTable unknown do throw "interface built-ins outside their table"
      pure (some { proto, unknown, keys })
  unless interfaces.all (fun (_, A) => inTable A) do throw "an interface type outside its table"
  return ⟨rows.toArray, builtins, interfaces⟩

/-- Decode a self-contained row table (`RowTable.toWire`). -/
def decodeFullRowTable (j : Json) : Except String RowTable := do
  fieldsExactly j ["types", "builtins", "interfaces"]
  let interfaces : List (String × List Nat) ← fromJson? (← jField j "interfaces")
  decodeRowTable (Json.mkObj [("types", ← jField j "types"), ("builtins", ← jField j "builtins")]) interfaces

/-- The fuel of a store-map check from roots over a table of `n` rows. -/
def matchFuel (n : Nat) : Nat := 8 * n + 64

/-- **The module's check of an entry's rows**: the store-map check from the
module's interface type `I` in its store to the table's type for the
function, each table operand the module's renamed in canonical position order. -/
def moduleRowsAgree {σ ι : Type} [Labels ι] [StoreView σ ι] (T : σ) (t : RowTable) (name : String) (I : List ι) :
    Bool :=
  match t.interfaces.lookup name with
  | some A => (StoreMaps.matchStores (StoreView.graph T) t.graph canonNatList (matchFuel t.rows.size) I A).isSome
  | none => false

/-- Check the root-independent body of the store map `pos` from `T` to the
decoded table `t` once for the entire module. -/
def checkModuleTable {σ ι : Type} [Labels ι] [StoreView σ ι] (T : σ) (t : RowTable) (pos : Std.HashMap ι Nat) : Bool :=
  StoreMaps.checkMapBody (StoreView.graph T) t.graph canonNatList pos

/-- Check one entry's roots against an already-checked module map `pos`. -/
def checkModuleEntry {ι : Type} [Labels ι] (t : RowTable) (pos : Std.HashMap ι Nat) (name : String) (I : List ι) : Bool :=
  match t.interfaces.lookup name with
  | some A => StoreMaps.checkMapRoots pos I A
  | none => false

/-- A verified importer store map for a decoded `RowTable`, either forward
(`table → importer`) or backward (`importer → table`). -/
abbrev VerifiedImporterMap (ι : Type) [BEq ι] [Hashable ι] := Sum (Std.HashMap Nat ι) (Std.HashMap ι Nat)

/-- Check one read against an already-verified map for `t`, in O(|I|). -/
def checkImporterEntry {ι : Type} [Labels ι] (t : RowTable) (m : VerifiedImporterMap ι) (name : String) (A : List ι) : Bool :=
  have : Inhabited ι := ⟨Labels.nul⟩
  match t.interfaces.lookup name, m with
  | some I, .inl mp => StoreMaps.checkMapRoots mp I A
  | some I, .inr mp => StoreMaps.checkMapRoots mp A I
  | none, _ => false

/-- Find and verify an importer store map for `(t, name, A)`, returning the
verified map so later reads of the same module can reuse it. -/
def importerRowsMap {σ ι : Type} [Labels ι] [StoreView σ ι] (T : σ) (t : RowTable) (name : String) (A : List ι) :
    Option (VerifiedImporterMap ι) :=
  have : Inhabited ι := ⟨Labels.nul⟩
  match t.interfaces.lookup name with
  | some I =>
    match StoreMaps.matchStores t.graph (StoreView.graph T) (fun S => (S.mergeSort Labels.le).eraseDups)
        (matchFuel t.rows.size) I A with
    | some mp => some (.inl mp)
    | none => (StoreMaps.matchStores (StoreView.graph T) t.graph canonNatList (matchFuel t.rows.size) A I).map .inr
  | none => none

/-- **The importer's check of a read**: the store-map check from the
table's type for the function to the type `A` the importer's store reads it
at, each image operand a canonical union of the importer's store (sorted,
each label once); or, where that map is not one to one (two labels of the
table of one type, as a module's store may hold), the check from `A` to the
table's type. A store map's meanings are equal both ways
(`StoreMap.meaning_eq`), so either gives the agreement. -/
def importerRowsAgree {σ ι : Type} [Labels ι] [StoreView σ ι] (T : σ) (t : RowTable) (name : String) (A : List ι) :
    Bool :=
  have : Inhabited ι := ⟨Labels.nul⟩
  match t.interfaces.lookup name with
  | some I => (StoreMaps.matchStores t.graph (StoreView.graph T) (fun S => (S.mergeSort Labels.le).eraseDups)
      (matchFuel t.rows.size) I A).isSome ||
      (StoreMaps.matchStores (StoreView.graph T) t.graph canonNatList (matchFuel t.rows.size) A I).isSome
  | none => false

/-- **Link-time agreement between two row tables**: the callee's published row
table `tCallee` at `calleeName` and the caller's assumed row table `tCaller` at
`callerName` present semantically equal interface types — either identical
rows, built-ins and root positions, or related by a checked store map in either
direction. Used to link parallel `Stated` edges between SCC units. -/
def rowTablesAgree (tCallee : RowTable) (calleeName : String) (tCaller : RowTable) (callerName : String) : Bool :=
  match tCallee.interfaces.lookup calleeName, tCaller.interfaces.lookup callerName with
  | some I₁, some I₂ =>
    let fuel := matchFuel (max tCallee.rows.size tCaller.rows.size)
    decide (tCallee.rows = tCaller.rows ∧ tCallee.builtins = tCaller.builtins ∧ I₁ = I₂) ||
      (StoreMaps.matchStores tCallee.graph tCaller.graph canonNatList fuel I₁ I₂).isSome ||
      (StoreMaps.matchStores tCaller.graph tCallee.graph canonNatList fuel I₂ I₁).isSome
  | _, _ => false

/-- The module values unit `j`'s request captures, in its frame's order
after its parameters: the values its elaboration reaches
(`elaborateMember`), each of those its body mentions (`moduleReadNames`). -/
def Front.captureNames (fr : Front) (j : Nat) : List String :=
  match fr.units[j]? with
  | none => []
  | some (fn, _, initClaims) =>
    let base := if initClaims.isSome then fr.moduleFunctions ++ fr.classSelves ++ fr.incomingConstants
      else fr.moduleFunctions ++ fr.moduleConstants ++ fr.incomingConstants
    let generic := (fr.generics.filter fun g => !(initClaims.isSome && fr.classNames.contains g.name)).filter fun g =>
      (fn.body.flatMap Fragment.Stmt.callees).any (·.2.2.1 == g.name) || (Fragment.stmtsFreeNames fn.body).contains g.name
    let mentioned := moduleReadNames fn.body
    (base.map (·.1) ++ generic.map (·.name)).filter mentioned.contains

/-- Each unit's captures by name: the module values it reads, each at the
type its request's frame states (`captureNames`). -/
def FilePlans.captures (f : FilePlans) (j : Nat) : List (String × Ty (EquationStore.CheckedLabel f.F.equations f.F.primitive)) :=
  match f.plans[j]? with
  | some (.ok (.graph _ _ r)) =>
    let names := f.fr.captureNames j
    if names.length > r.inputs.length then [] else names.zip (r.inputs.drop (r.inputs.length - names.length))
  | _ => []

end Verification.SourceClaimJson
