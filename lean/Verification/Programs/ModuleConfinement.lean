module

public import Verification.Semantics.Reach.ModuleOwnership
public import Verification.Source.Fragment

@[expose] public section

/-! # Module-private confined state analysis and entry invariants

Two layers, both entirely inside Lean (zero TypeScript-side escape analysis):

1. **Whole-module classification (`classifyModule`)** over decoded `Fragment`
   top-level `init` statements, function bodies, `omittedMentions`, and
   `exportedBindings` (following the same architecture as
   `SourceElaboration.ownedModuleCells`, extended to all module-private
   containers, lazy typed arrays, nested containers, regexes, and closure
   factories). Every binding in `exportedBindings` or `omittedMentions` is
   excluded; when an imported module has `absent ≠ []`, no binding is
   classified as confined.

2. **Semantic entry invariants (`EntryConfined`)** over world-tagged ownership
   (`ModuleOwnership`): connects module-confined entry slots to
   `ConfinedClosed`, `DirectNoConfined`, `OwnConfined`, and `OwnConfinedArr`,
   and proves region disjointness, reach disjointness, write preservation, and
   trivial satisfaction on all-public worlds (`of_all_public`). -/
namespace Verification.ModuleConfinement

open Lean Verification Footprints ModuleOwnership

/-! ## Module-confined binding kinds -/

/-- Classification of a module-private binding whose storage lies in `@state`. -/
inductive ConfinedKind where
  /-- Unexported `let` variable cell (`Role.cell`): the binding's cell location
  is module-owned; values stored inside may escape unless never mutated through. -/
  | cell
  /-- Unexported `let` holding a lazily-allocated confined container (e.g. a
  typed array `let b: Int32Array | null = null; b = new Int32Array(n)`) that
  never escapes and is only assigned fresh allocations or null/undefined. -/
  | lazyContainer
  /-- Unexported `const` (or never-reassigned `let`) initialized with a fresh
  container (`{}`, `[]`, `new Map()`, `new WeakMap()`, `new Set()`,
  `new TypedArray(...)`) that never escapes and whose loaded entries are never
  mutated after load (depth-1 payload container). -/
  | container
  /-- Unexported `const` initialized with a fresh container whose loaded entries
  are mutated (depth-2 nested container, e.g. `WeakMap<K, Map<K2, V>>`): every
  value stored into the outer container is fresh, no loaded interior escapes,
  and values loaded from the inner container are not mutated after load unless
  overwritten with a fresh allocation. -/
  | nestedContainer
  /-- Unexported `const` initialized with a regex literal that never escapes. -/
  | regex
  /-- Unexported `const` initialized by a confined closure factory whose captured
  state is module-private. -/
  | closure
  deriving Repr, DecidableEq, BEq, Inhabited

instance : ToJson ConfinedKind where
  toJson
    | .cell => .str "cell"
    | .lazyContainer => .str "lazyContainer"
    | .container => .str "container"
    | .nestedContainer => .str "nestedContainer"
    | .regex => .str "regex"
    | .closure => .str "closure"

instance : FromJson ConfinedKind where
  fromJson?
    | .str "cell" => .ok .cell
    | .str "lazyContainer" => .ok .lazyContainer
    | .str "container" => .ok .container
    | .str "nestedContainer" => .ok .nestedContainer
    | .str "regex" => .ok .regex
    | .str "closure" => .ok .closure
    | j => .error s!"invalid ConfinedKind: {j}"

/-- One module-private confined binding and its classification. -/
structure ConfinedBinding where
  name : String
  kind : ConfinedKind
  deriving Repr, DecidableEq, BEq, Inhabited

instance : ToJson ConfinedBinding where
  toJson b := Json.mkObj [("name", toJson b.name), ("kind", toJson b.kind)]

instance : FromJson ConfinedBinding where
  fromJson? j := do
    let name ← j.getObjValAs? String "name"
    let kind ← fromJson? (← j.getObjVal? "kind")
    return { name, kind }

/-! ## Lexical helpers on `Fragment` AST -/

/-- Strip transparent type-assertion casts (`e as T`, `e!`, `e satisfies T`). -/
def unwrapCast : Fragment.Expr → Fragment.Expr
  | .cast _ _ e => unwrapCast e
  | e => e

/-- Built-in typed-array constructor names. -/
def typedArrayCtors : List String :=
  ["Int8Array", "Uint8Array", "Uint8ClampedArray",
   "Int16Array", "Uint16Array", "Int32Array", "Uint32Array",
   "Float32Array", "Float64Array", "BigInt64Array", "BigUint64Array"]

/-- Built-in container constructor names (excluding user-shadowed names). -/
def containerCtors : List String :=
  ["Map", "WeakMap", "Set", "WeakSet", "Array"] ++ typedArrayCtors

/-- Container methods that mutate the receiver container itself. -/
def containerMutatingMethods : List String :=
  ["set", "add", "delete", "clear", "push", "pop", "shift", "unshift",
   "splice", "fill", "sort", "reverse", "copyWithin"]

/-- Container mutating methods that return the receiver container itself (`this`),
so using their return value as an expression escapes the container. -/
def containerReturnSelfMethods : List String :=
  ["set", "add", "fill", "sort", "reverse", "copyWithin"]

/-- Container methods that read entries or query the receiver without escaping it. -/
def containerReadMethods : List String :=
  ["get", "has", "includes", "indexOf", "lastIndexOf", "at", "join"]

/-- Non-escaping scalar metadata properties of containers. -/
def scalarContainerProps : List String :=
  ["length", "size", "byteLength", "byteOffset", "BYTES_PER_ELEMENT"]

/-- Non-escaping properties and methods of a confined `RegExp`. -/
def regexReadProps : List String :=
  ["lastIndex", "source", "flags", "global", "ignoreCase", "multiline",
   "sticky", "unicode", "unicodeSets", "dotAll", "hasIndices"]

def regexMethods : List String := ["test", "exec"]

def regexStringMethods : List String :=
  ["replace", "replaceAll", "match", "matchAll", "search", "split"]

/-- Whether `e` is a literal primitive value (`null`, `undefined`, boolean, number,
string, bigint). -/
def isPrimitiveLit (e : Fragment.Expr) : Bool :=
  match unwrapCast e with
  | .lit _ _ => true
  | .unary _ .neg (.lit _ _) | .unary _ .plus (.lit _ _) | .unary _ .bitNot (.lit _ _) => true
  | _ => false

/-- Whether `e` is a fresh typed-array allocation (`new Int32Array(...)`, etc.),
provided the constructor name is not locally shadowed. -/
def isFreshTypedArrayAlloc (shadowed : List String) (e : Fragment.Expr) : Bool :=
  match unwrapCast e with
  | .construct _ callee _ _ _ =>
    match unwrapCast callee with
    | .var _ ctor => typedArrayCtors.contains ctor && !shadowed.contains ctor
    | _ => false
  | _ => false

/-- Whether `e` is a fresh `WeakMap` allocation (`new WeakMap(...)`),
provided `WeakMap` is not locally shadowed. -/
def isFreshWeakMapAlloc (shadowed : List String) (e : Fragment.Expr) : Bool :=
  match unwrapCast e with
  | .construct _ callee _ _ _ =>
    match unwrapCast callee with
    | .var _ ctor => ctor == "WeakMap" && !shadowed.contains ctor
    | _ => false
  | _ => false

/-- Whether `e` is a fresh container allocation (`{}`, `[]`, `new Map()`,
`new WeakMap()`, `new Set()`, `new TypedArray(...)`, etc.), provided the
constructor name is not locally shadowed. -/
def isFreshContainerAlloc (shadowed : List String) (e : Fragment.Expr) : Bool :=
  match unwrapCast e with
  | .alloc _ _ _ | .build _ _ _ | .arrayLit _ _ _ => true
  | .construct _ callee _ _ _ =>
    match unwrapCast callee with
    | .var _ ctor => containerCtors.contains ctor && !shadowed.contains ctor
    | _ => false
  | _ => false

/-- Whether `e` is a fresh regex literal allocation (`%RegExp:...%` or `new RegExp(...)`). -/
def isFreshRegexAlloc (shadowed : List String) (e : Fragment.Expr) : Bool :=
  match unwrapCast e with
  | .call _ callee _ _ _ _ =>
    match unwrapCast callee with
    | .var _ nm => nm.startsWith "%RegExp:"
    | _ => false
  | .construct _ callee _ _ _ =>
    match unwrapCast callee with
    | .var _ ctor => ctor == "RegExp" && !shadowed.contains ctor
    | _ => false
  | _ => false

/-- Whether `e` is a fresh or primitive module initializer. -/
def isFreshModuleInit (shadowed : List String) (e : Fragment.Expr) : Bool :=
  isPrimitiveLit e || isFreshContainerAlloc shadowed e

/-- Collect names bound directly by a statement list (for lexical shadowing). -/
def stmtBoundNames : Fragment.Stmt → List String
  | .constants _ bs | .mutables _ bs => bs.map (·.name)
  | .destructure _ pat _ _ => pat.names
  | _ => []

/-- Collect all top-level declared names (functions, variables, classes, enums)
to detect shadowing of built-in constructors like `Map` or `Int32Array`. -/
def topLevelDeclaredNames (init : List Fragment.Stmt) (fns : List Fragment.Fn) : List String :=
  (fns.map (·.name) ++ init.flatMap stmtBoundNames).eraseDups

/-! ## Usage and escape analysis on `Fragment` AST -/

mutual
/-- Whether `n` appears free (unshadowed) in expression `e`. -/
partial def exprMentions (n : String) : Fragment.Expr → Bool
  | .var _ m => m == n
  | .lit .. => false
  | .logical _ _ l r | .coalesce _ l r | .equality _ _ l r | .singletonTest _ _ _ _ l r
  | .write _ _ l r | .index _ _ l r | .elemAt _ l r | .arith _ _ l r | .inKeys _ l r
  | .comma _ l r | .optional _ _ l r | .withObject _ _ l r | .withValue _ l r _ _ =>
    exprMentions n l || exprMentions n r
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .cast _ _ e | .read _ _ e
  | .unary _ _ e => exprMentions n e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.any (exprMentions n)
  | .indexWrite _ _ a b c | .elemWrite _ a b c | .ifBody _ a b c =>
    exprMentions n a || exprMentions n b || exprMentions n c
  | .update _ _ t rhs _ => exprMentions n t || (rhs.map (exprMentions n)).getD false
  | .logicalAssign _ _ t rhs => exprMentions n t || exprMentions n rhs
  | .nullishAssign _ m _ rhs | .assign _ m _ rhs => m == n || exprMentions n rhs
  | .objectAssign _ t srcs => exprMentions n t || srcs.any (exprMentions n)
  | .arrayAssign _ ts rest rhs =>
    exprMentions n rhs ||
    ts.any (fun el => elemMentions n el) ||
    (rest.map fun r => elemMentions n r.2.2).getD false
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == n) then false
    else defaults.any (fun d => exprMentions n d.2) || exprMentions n body
  | .ctor _ lam statics => exprMentions n lam || statics.any (fun s => exprMentions n s.2)
  | .construct _ f args _ _ | .call _ f args _ _ _ | .invoke _ f args _ _ =>
    exprMentions n f || args.any (exprMentions n)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    exprMentions n f || exprMentions n r || args.any (exprMentions n)
  | .applyWithReceiver _ f r list _ =>
    exprMentions n f || exprMentions n r || (list.map (exprMentions n)).getD false
  | .block _ ss => stmtsMention n ss

partial def elemMentions (n : String) (el : Fragment.ArrayElem Fragment.Expr) : Bool :=
  exprMentions n el.target || (el.default_.map (exprMentions n)).getD false

partial def patMentions (n : String) : Fragment.Pattern Fragment.Expr → Bool
  | .name _ _ => false
  | .object _ props rest =>
    props.any (fun f => patMentions n f.2.1 || (f.2.2.map (exprMentions n)).getD false) ||
    (rest.map fun r => patMentions n r.2).getD false
  | .array _ elems rest =>
    elems.any (fun el => patMentions n el.2.1 || (el.2.2.map (exprMentions n)).getD false) ||
    (rest.map fun r => patMentions n r.2.2.2).getD false

partial def stmtMentions (n : String) : Fragment.Stmt → Bool
  | .ret _ e | .effect _ e | .throw _ e => exprMentions n e
  | .constants _ bs | .mutables _ bs => bs.any (fun b => exprMentions n b.init)
  | .destructure _ pat d init =>
    exprMentions n init || (d.map (exprMentions n)).getD false || patMentions n pat
  | .ite _ c thn els => exprMentions n c || stmtsMention n thn || (els.map (stmtsMention n)).getD false
  | .brk .. | .cont .. => false
  | .loop _ c body upd _ => exprMentions n c || stmtsMention n body || stmtsMention n upd
  | .block _ _ ss => stmtsMention n ss
  | .forOf _ bind _ _ iter body =>
    exprMentions n iter || (if bind == n then false else stmtsMention n body)
  | .tryStmt _ body handler fin =>
    stmtsMention n body ||
    (handler.map fun (p, ss) => if p.map (·.1) == some n then false else stmtsMention n ss).getD false ||
    (fin.map (stmtsMention n)).getD false
  | .closing _ c body => stmtsMention n c || stmtsMention n body

partial def stmtsMention (n : String) : List Fragment.Stmt → Bool
  | [] => false
  | s :: rest =>
    if stmtMentions n s then true
    else if (stmtBoundNames s).contains n then false
    else stmtsMention n rest
end

mutual
/-- Whether `n` is assigned anywhere (outside shadowed scopes) in `e`. -/
partial def exprAssigns (n : String) : Fragment.Expr → Bool
  | .var .. | .lit .. => false
  | .assign _ m _ rhs | .nullishAssign _ m _ rhs => m == n || exprAssigns n rhs
  | .update _ _ t rhs _ =>
    (match unwrapCast t with | .var _ m => m == n | _ => false) ||
    exprAssigns n t || (rhs.map (exprAssigns n)).getD false
  | .logicalAssign _ _ t rhs =>
    (match unwrapCast t with | .var _ m => m == n | _ => false) ||
    exprAssigns n t || exprAssigns n rhs
  | .logical _ _ l r | .coalesce _ l r | .equality _ _ l r | .singletonTest _ _ _ _ l r
  | .write _ _ l r | .index _ _ l r | .elemAt _ l r | .arith _ _ l r | .inKeys _ l r
  | .comma _ l r | .optional _ _ l r | .withObject _ _ l r | .withValue _ l r _ _ =>
    exprAssigns n l || exprAssigns n r
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .cast _ _ e | .read _ _ e
  | .unary _ _ e => exprAssigns n e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.any (exprAssigns n)
  | .indexWrite _ _ a b c | .elemWrite _ a b c | .ifBody _ a b c =>
    exprAssigns n a || exprAssigns n b || exprAssigns n c
  | .objectAssign _ t srcs => exprAssigns n t || srcs.any (exprAssigns n)
  | .arrayAssign _ ts rest rhs =>
    exprAssigns n rhs ||
    ts.any (fun el => elemAssigns n el) ||
    (rest.map fun r => elemAssigns n r.2.2).getD false
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == n) then false
    else defaults.any (fun d => exprAssigns n d.2) || exprAssigns n body
  | .ctor _ lam statics => exprAssigns n lam || statics.any (fun s => exprAssigns n s.2)
  | .construct _ f args _ _ | .call _ f args _ _ _ | .invoke _ f args _ _ =>
    exprAssigns n f || args.any (exprAssigns n)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    exprAssigns n f || exprAssigns n r || args.any (exprAssigns n)
  | .applyWithReceiver _ f r list _ =>
    exprAssigns n f || exprAssigns n r || (list.map (exprAssigns n)).getD false
  | .block _ ss => stmtsAssign n ss

partial def elemAssigns (n : String) (el : Fragment.ArrayElem Fragment.Expr) : Bool :=
  (match unwrapCast el.target with | .var _ m => m == n | _ => false) ||
  exprAssigns n el.target || (el.default_.map (exprAssigns n)).getD false

partial def stmtAssigns (n : String) : Fragment.Stmt → Bool
  | .ret _ e | .effect _ e | .throw _ e => exprAssigns n e
  | .constants _ bs | .mutables _ bs => bs.any (fun b => exprAssigns n b.init)
  | .destructure _ _ d init => exprAssigns n init || (d.map (exprAssigns n)).getD false
  | .ite _ c thn els => exprAssigns n c || stmtsAssign n thn || (els.map (stmtsAssign n)).getD false
  | .brk .. | .cont .. => false
  | .loop _ c body upd _ => exprAssigns n c || stmtsAssign n body || stmtsAssign n upd
  | .block _ _ ss => stmtsAssign n ss
  | .forOf _ bind _ _ iter body =>
    exprAssigns n iter || (if bind == n then false else stmtsAssign n body)
  | .tryStmt _ body handler fin =>
    stmtsAssign n body ||
    (handler.map fun (p, ss) => if p.map (·.1) == some n then false else stmtsAssign n ss).getD false ||
    (fin.map (stmtsAssign n)).getD false
  | .closing _ c body => stmtsAssign n c || stmtsAssign n body

partial def stmtsAssign (n : String) : List Fragment.Stmt → Bool
  | [] => false
  | s :: rest =>
    if stmtAssigns n s then true
    else if (stmtBoundNames s).contains n then false
    else stmtsAssign n rest
end

/-! ### Confined regex check -/

mutual
/-- Whether expression `e` lets confined regex `n` escape outside safe regex
property/method uses and `str.{replace,replaceAll,match,matchAll,search,split}(n, ...)`. -/
partial def regexExprEscapes (n : String) : Fragment.Expr → Bool
  | .var _ m => m == n
  | .lit .. => false
  | .read _ (.str prop) recv =>
    match unwrapCast recv with
    | .var _ m => if m == n then !regexReadProps.contains prop else false
    | _ => regexExprEscapes n recv
  | .write _ (.str "lastIndex") recv rhs =>
    let rOk := match unwrapCast recv with | .var _ m => m == n | _ => false
    if rOk then regexExprEscapes n rhs else regexExprEscapes n recv || regexExprEscapes n rhs
  | .call _ (.var _ fn) (s :: a :: rest) _ _ _ =>
    let isStrDispatch :=
      fn == "%Dispatch:match%" || fn == "%Dispatch:matchAll%" ||
      fn == "%Dispatch:replace%" || fn == "%Dispatch:replaceAll%" ||
      fn == "%Dispatch:search%" || fn == "%Dispatch:split%"
    if isStrDispatch then
      let argIsN := match unwrapCast a with | .var _ nm => nm == n | _ => false
      if argIsN then
        regexExprEscapes n s || rest.any (regexExprEscapes n)
      else
        regexExprEscapes n s || regexExprEscapes n a || rest.any (regexExprEscapes n)
    else
      regexExprEscapes n s || regexExprEscapes n a || rest.any (regexExprEscapes n)
  | .invoke _ (.read _ (.str m) recv) args _ _ =>
    let onSelf := match unwrapCast recv with | .var _ nm => nm == n | _ => false
    if onSelf then
      !regexMethods.contains m || args.any (regexExprEscapes n)
    else
      regexExprEscapes n recv || args.any (regexExprEscapes n)
  | .logical _ _ l r | .coalesce _ l r | .equality _ _ l r | .singletonTest _ _ _ _ l r
  | .write _ _ l r | .index _ _ l r | .elemAt _ l r | .arith _ _ l r | .inKeys _ l r
  | .comma _ l r | .optional _ _ l r | .withObject _ _ l r | .withValue _ l r _ _ =>
    regexExprEscapes n l || regexExprEscapes n r
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .cast _ _ e | .read _ _ e
  | .unary _ _ e => regexExprEscapes n e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.any (regexExprEscapes n)
  | .indexWrite _ _ a b c | .elemWrite _ a b c | .ifBody _ a b c =>
    regexExprEscapes n a || regexExprEscapes n b || regexExprEscapes n c
  | .update _ _ t rhs _ => regexExprEscapes n t || (rhs.map (regexExprEscapes n)).getD false
  | .logicalAssign _ _ t rhs => regexExprEscapes n t || regexExprEscapes n rhs
  | .nullishAssign _ m _ rhs | .assign _ m _ rhs => m == n || regexExprEscapes n rhs
  | .objectAssign _ t srcs => regexExprEscapes n t || srcs.any (regexExprEscapes n)
  | .arrayAssign _ ts rest rhs =>
    regexExprEscapes n rhs ||
    ts.any (fun el => regexExprEscapes n el.target || (el.default_.map (regexExprEscapes n)).getD false) ||
    (rest.map fun r => regexExprEscapes n r.2.2.target || (r.2.2.default_.map (regexExprEscapes n)).getD false).getD false
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == n) then false
    else defaults.any (fun d => regexExprEscapes n d.2) || regexExprEscapes n body
  | .ctor _ lam statics => regexExprEscapes n lam || statics.any (fun s => regexExprEscapes n s.2)
  | .construct _ f args _ _ | .call _ f args _ _ _ | .invoke _ f args _ _ =>
    regexExprEscapes n f || args.any (regexExprEscapes n)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    regexExprEscapes n f || regexExprEscapes n r || args.any (regexExprEscapes n)
  | .applyWithReceiver _ f r list _ =>
    regexExprEscapes n f || regexExprEscapes n r || (list.map (regexExprEscapes n)).getD false
  | .block _ ss => regexStmtsEscape n ss

partial def regexStmtEscapes (n : String) : Fragment.Stmt → Bool
  | .ret _ e | .effect _ e | .throw _ e => regexExprEscapes n e
  | .constants _ bs | .mutables _ bs => bs.any (fun b => regexExprEscapes n b.init)
  | .destructure _ _ d init => regexExprEscapes n init || (d.map (regexExprEscapes n)).getD false
  | .ite _ c thn els => regexExprEscapes n c || regexStmtsEscape n thn || (els.map (regexStmtsEscape n)).getD false
  | .brk .. | .cont .. => false
  | .loop _ c body upd _ => regexExprEscapes n c || regexStmtsEscape n body || regexStmtsEscape n upd
  | .block _ _ ss => regexStmtsEscape n ss
  | .forOf _ bind _ _ iter body =>
    regexExprEscapes n iter || (if bind == n then false else regexStmtsEscape n body)
  | .tryStmt _ body handler fin =>
    regexStmtsEscape n body ||
    (handler.map fun (p, ss) => if p.map (·.1) == some n then false else regexStmtsEscape n ss).getD false ||
    (fin.map (regexStmtsEscape n)).getD false
  | .closing _ c body => regexStmtsEscape n c || regexStmtsEscape n body

partial def regexStmtsEscape (n : String) : List Fragment.Stmt → Bool
  | [] => false
  | s :: rest =>
    if regexStmtEscapes n s then true
    else if (stmtBoundNames s).contains n then false
    else regexStmtsEscape n rest
end

/-! ### Confined container & nested-container analysis -/

/-- Whether `e` is a direct load of an entry from container `n` (`n.get(k)`,
`n.at(i)`, `n[k]`, `%ElementAt%(n, k)`, `%ByteAt%(n, k)`, or non-scalar `n.prop`). -/
def isContainerLoad (n : String) (e : Fragment.Expr) : Bool :=
  match unwrapCast e with
  | .invoke _ (.read _ (.str m) recv) _ _ _ =>
    (m == "get" || m == "at") &&
    (match unwrapCast recv with | .var _ nm => nm == n | _ => false)
  | .call _ (.var _ f) [recv, _] _ _ _ =>
    (f == "%ElementAt%" || f == "%ByteAt%") &&
    (match unwrapCast recv with | .var _ nm => nm == n | _ => false)
  | .index _ _ recv _ | .elemAt _ recv _ =>
    match unwrapCast recv with | .var _ nm => nm == n | _ => false
  | .read _ (.str prop) recv =>
    !scalarContainerProps.contains prop &&
    (match unwrapCast recv with | .var _ nm => nm == n | _ => false)
  | _ => false

/-- Whether `e` is a direct mutation on receiver `v` (field/index/elem write,
mutating method call, or update/logicalAssign on a member/index of `v`). -/
def isDirectMutationOn (v : String) (e : Fragment.Expr) : Bool :=
  match unwrapCast e with
  | .write _ _ recv _ | .indexWrite _ _ recv _ _ | .elemWrite _ recv _ _ =>
    match unwrapCast recv with | .var _ nm => nm == v | _ => false
  | .invoke _ (.read _ (.str m) recv) _ _ _ =>
    containerMutatingMethods.contains m &&
    (match unwrapCast recv with | .var _ nm => nm == v | _ => false)
  | .update _ _ target _ _ | .logicalAssign _ _ target _ =>
    match unwrapCast target with
    | .read _ _ recv | .index _ _ recv _ | .elemAt _ recv _ =>
      match unwrapCast recv with | .var _ nm => nm == v | _ => false
    | _ => false
  | _ => false

/-- Result of scanning a module for mentions of container `n`. -/
structure ContainerScan where
  /-- True if `n` itself escapes (returned, passed as arg, stored as rhs, aliased, reassigned). -/
  containerEscapes : Bool := false
  /-- True if any entry loaded from `n` is mutated directly or via a local variable. -/
  anyLoadedMutated : Bool := false
  /-- True if any entry loaded from `n` escapes (returned, passed as arg, aliased, stored outside `n`). -/
  anyLoadedEscapes : Bool := false
  /-- True if any value stored into `n` fails the freshness check for nested interiors. -/
  nonFreshStore : Bool := false
  /-- True if any value loaded two levels deep (from a loaded inner container) is mutated
  without first being overwritten by a fresh allocation. -/
  deepLoadedMutated : Bool := false
  deriving Repr, DecidableEq, Inhabited

def ContainerScan.merge (a b : ContainerScan) : ContainerScan :=
  { containerEscapes := a.containerEscapes || b.containerEscapes
    anyLoadedMutated := a.anyLoadedMutated || b.anyLoadedMutated
    anyLoadedEscapes := a.anyLoadedEscapes || b.anyLoadedEscapes
    nonFreshStore := a.nonFreshStore || b.nonFreshStore
    deepLoadedMutated := a.deepLoadedMutated || b.deepLoadedMutated }

mutual
/-- Whether a local variable `x` is only ever initialized/assigned with fresh
container allocations (or loads from parent container `parent`) in expression `e`. -/
partial def localOnlyFreshInExpr (shadowed : List String) (parent x : String) : Fragment.Expr → Bool
  | .assign _ m _ rhs | .nullishAssign _ m _ rhs =>
    (if m == x then isFreshContainerAlloc shadowed rhs || isContainerLoad parent rhs else true) &&
    localOnlyFreshInExpr shadowed parent x rhs
  | .logicalAssign _ _ t rhs =>
    let tIsX := match unwrapCast t with | .var _ m => m == x | _ => false
    (if tIsX then isFreshContainerAlloc shadowed rhs else true) &&
    localOnlyFreshInExpr shadowed parent x t && localOnlyFreshInExpr shadowed parent x rhs
  | .update _ _ t rhs _ =>
    let tIsX := match unwrapCast t with | .var _ m => m == x | _ => false
    !tIsX && localOnlyFreshInExpr shadowed parent x t &&
    (rhs.map (localOnlyFreshInExpr shadowed parent x)).getD true
  | .logical _ _ l r | .coalesce _ l r | .equality _ _ l r | .singletonTest _ _ _ _ l r
  | .write _ _ l r | .index _ _ l r | .elemAt _ l r | .arith _ _ l r | .inKeys _ l r
  | .comma _ l r | .optional _ _ l r | .withObject _ _ l r | .withValue _ l r _ _ =>
    localOnlyFreshInExpr shadowed parent x l && localOnlyFreshInExpr shadowed parent x r
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .cast _ _ e | .read _ _ e
  | .unary _ _ e => localOnlyFreshInExpr shadowed parent x e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.all (localOnlyFreshInExpr shadowed parent x)
  | .indexWrite _ _ a b c | .elemWrite _ a b c | .ifBody _ a b c =>
    localOnlyFreshInExpr shadowed parent x a && localOnlyFreshInExpr shadowed parent x b &&
    localOnlyFreshInExpr shadowed parent x c
  | .objectAssign _ t srcs =>
    localOnlyFreshInExpr shadowed parent x t && srcs.all (localOnlyFreshInExpr shadowed parent x)
  | .arrayAssign _ ts rest rhs =>
    localOnlyFreshInExpr shadowed parent x rhs &&
    ts.all (fun el =>
      !(match unwrapCast el.target with | .var _ m => m == x | _ => false) &&
      localOnlyFreshInExpr shadowed parent x el.target && (el.default_.map (localOnlyFreshInExpr shadowed parent x)).getD true) &&
    (rest.map fun r =>
      !(match unwrapCast r.2.2.target with | .var _ m => m == x | _ => false) &&
      localOnlyFreshInExpr shadowed parent x r.2.2.target && (r.2.2.default_.map (localOnlyFreshInExpr shadowed parent x)).getD true).getD true
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == x) then true
    else defaults.all (fun d => localOnlyFreshInExpr shadowed parent x d.2) &&
      localOnlyFreshInExpr shadowed parent x body
  | .ctor _ lam statics =>
    localOnlyFreshInExpr shadowed parent x lam &&
    statics.all (fun s => localOnlyFreshInExpr shadowed parent x s.2)
  | .construct _ f args _ _ | .call _ f args _ _ _ | .invoke _ f args _ _ =>
    localOnlyFreshInExpr shadowed parent x f && args.all (localOnlyFreshInExpr shadowed parent x)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    localOnlyFreshInExpr shadowed parent x f && localOnlyFreshInExpr shadowed parent x r &&
    args.all (localOnlyFreshInExpr shadowed parent x)
  | .applyWithReceiver _ f r list _ =>
    localOnlyFreshInExpr shadowed parent x f && localOnlyFreshInExpr shadowed parent x r &&
    (list.map (localOnlyFreshInExpr shadowed parent x)).getD true
  | .block _ ss => localOnlyFreshInStmts shadowed parent x ss
  | .var .. | .lit .. => true

partial def localOnlyFreshInStmt (shadowed : List String) (parent x : String) : Fragment.Stmt → Bool
  | .ret _ e | .effect _ e | .throw _ e => localOnlyFreshInExpr shadowed parent x e
  | .constants _ bs | .mutables _ bs => bs.all (fun b => localOnlyFreshInExpr shadowed parent x b.init)
  | .destructure _ _ d init =>
    localOnlyFreshInExpr shadowed parent x init && (d.map (localOnlyFreshInExpr shadowed parent x)).getD true
  | .ite _ c thn els =>
    localOnlyFreshInExpr shadowed parent x c && localOnlyFreshInStmts shadowed parent x thn &&
    (els.map (localOnlyFreshInStmts shadowed parent x)).getD true
  | .brk .. | .cont .. => true
  | .loop _ c body upd _ =>
    localOnlyFreshInExpr shadowed parent x c && localOnlyFreshInStmts shadowed parent x body &&
    localOnlyFreshInStmts shadowed parent x upd
  | .block _ _ ss => localOnlyFreshInStmts shadowed parent x ss
  | .forOf _ bind _ _ iter body =>
    localOnlyFreshInExpr shadowed parent x iter &&
    (if bind == x then true else localOnlyFreshInStmts shadowed parent x body)
  | .tryStmt _ body handler fin =>
    localOnlyFreshInStmts shadowed parent x body &&
    (handler.map fun (p, ss) => if p.map (·.1) == some x then true else localOnlyFreshInStmts shadowed parent x ss).getD true &&
    (fin.map (localOnlyFreshInStmts shadowed parent x)).getD true
  | .closing _ c body => localOnlyFreshInStmts shadowed parent x c && localOnlyFreshInStmts shadowed parent x body

partial def localOnlyFreshInStmts (shadowed : List String) (parent x : String) : List Fragment.Stmt → Bool
  | [] => true
  | s :: rest =>
    localOnlyFreshInStmt shadowed parent x s &&
    (if (stmtBoundNames s).contains x then true else localOnlyFreshInStmts shadowed parent x rest)
end

mutual
/-- Flow-sensitive check for a local variable `y` holding a depth-2 payload loaded
from an inner container (`let slots = inner.get(idx)`): returns `true` iff `y`
is never mutated while `isFresh = false` (i.e. before being assigned a fresh
allocation in the current block). -/
partial def deepPayloadSafeExpr (shadowed : List String) (y : String) (isFresh : Bool) : Fragment.Expr → Bool × Bool
  | .assign _ m _ rhs =>
    let (okR, f1) := deepPayloadSafeExpr shadowed y isFresh rhs
    if m == y then (okR, isFreshContainerAlloc shadowed rhs)
    else (okR, f1)
  | .nullishAssign _ m _ rhs =>
    let (okR, f1) := deepPayloadSafeExpr shadowed y isFresh rhs
    if m == y then (okR, isFresh && isFreshContainerAlloc shadowed rhs)
    else (okR, f1)
  | .write _ _ recv rhs =>
    let onY := match unwrapCast recv with | .var _ m => m == y | _ => false
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh recv
    let (ok2, f2) := deepPayloadSafeExpr shadowed y f1 rhs
    ((!onY || isFresh) && ok1 && ok2, f2)
  | .indexWrite _ _ recv k rhs =>
    let onY := match unwrapCast recv with | .var _ m => m == y | _ => false
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh recv
    let (ok2, f2) := deepPayloadSafeExpr shadowed y f1 k
    let (ok3, f3) := deepPayloadSafeExpr shadowed y f2 rhs
    ((!onY || isFresh) && ok1 && ok2 && ok3, f3)
  | .elemWrite _ recv k rhs =>
    let onY := match unwrapCast recv with | .var _ m => m == y | _ => false
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh recv
    let (ok2, f2) := deepPayloadSafeExpr shadowed y f1 k
    let (ok3, f3) := deepPayloadSafeExpr shadowed y f2 rhs
    ((!onY || isFresh) && ok1 && ok2 && ok3, f3)
  | .invoke _ (.read _ (.str m) recv) args _ _ =>
    let onY := match unwrapCast recv with | .var _ nm => nm == y | _ => false
    let mutOk := !(onY && containerMutatingMethods.contains m) || isFresh
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh recv
    let (ok2, f2) := args.foldl (fun (acc, f) a =>
      let (oa, fa) := deepPayloadSafeExpr shadowed y f a
      (acc && oa, fa)) (true, f1)
    (mutOk && ok1 && ok2, f2)
  | .update _ _ t rhs _ =>
    let onY := match unwrapCast t with
      | .read _ _ recv | .index _ _ recv _ | .elemAt _ recv _ =>
        match unwrapCast recv with | .var _ m => m == y | _ => false
      | _ => false
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh t
    let (ok2, f2) := match rhs with
      | some r => deepPayloadSafeExpr shadowed y f1 r
      | none => (true, f1)
    ((!onY || isFresh) && ok1 && ok2, f2)
  | .logicalAssign _ _ t rhs =>
    let onY := match unwrapCast t with
      | .read _ _ recv | .index _ _ recv _ | .elemAt _ recv _ =>
        match unwrapCast recv with | .var _ m => m == y | _ => false
      | _ => false
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh t
    let (ok2, f2) := deepPayloadSafeExpr shadowed y f1 rhs
    ((!onY || isFresh) && ok1 && ok2, f2)
  | .ifBody _ c thn els =>
    let (okC, fC) := deepPayloadSafeExpr shadowed y isFresh c
    let (okT, fT) := deepPayloadSafeExpr shadowed y fC thn
    let (okE, fE) := deepPayloadSafeExpr shadowed y fC els
    (okC && okT && okE, fT && fE)
  | .logical _ _ l r | .coalesce _ l r | .equality _ _ l r | .singletonTest _ _ _ _ l r
  | .index _ _ l r | .elemAt _ l r | .arith _ _ l r | .inKeys _ l r
  | .comma _ l r | .optional _ _ l r | .withObject _ _ l r | .withValue _ l r _ _ =>
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh l
    let (ok2, f2) := deepPayloadSafeExpr shadowed y f1 r
    (ok1 && ok2, f2)
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .cast _ _ e | .read _ _ e
  | .unary _ _ e => deepPayloadSafeExpr shadowed y isFresh e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ =>
    es.foldl (fun (acc, f) a =>
      let (oa, fa) := deepPayloadSafeExpr shadowed y f a
      (acc && oa, fa)) (true, isFresh)
  | .objectAssign _ t srcs =>
    let onY := match unwrapCast t with | .var _ m => m == y | _ => false
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh t
    let (ok2, f2) := srcs.foldl (fun (acc, f) a =>
      let (oa, fa) := deepPayloadSafeExpr shadowed y f a
      (acc && oa, fa)) (true, f1)
    ((!onY || isFresh) && ok1 && ok2, f2)
  | .call _ (.var _ "%ByteSet%") [recv, k, rhs] _ _ _ =>
    let onY := match unwrapCast recv with | .var _ m => m == y | _ => false
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh recv
    let (ok2, f2) := deepPayloadSafeExpr shadowed y f1 k
    let (ok3, f3) := deepPayloadSafeExpr shadowed y f2 rhs
    ((!onY || isFresh) && ok1 && ok2 && ok3, f3)
  | .construct _ f args _ _ | .call _ f args _ _ _ | .invoke _ f args _ _ =>
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh f
    let (ok2, f2) := args.foldl (fun (acc, f) a =>
      let (oa, fa) := deepPayloadSafeExpr shadowed y f a
      (acc && oa, fa)) (true, f1)
    (ok1 && ok2, f2)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh f
    let (ok2, f2) := deepPayloadSafeExpr shadowed y f1 r
    let (ok3, f3) := args.foldl (fun (acc, f) a =>
      let (oa, fa) := deepPayloadSafeExpr shadowed y f a
      (acc && oa, fa)) (true, f2)
    (ok1 && ok2 && ok3, f3)
  | .applyWithReceiver _ f r list _ =>
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh f
    let (ok2, f2) := deepPayloadSafeExpr shadowed y f1 r
    let (ok3, f3) := match list with
      | some l => deepPayloadSafeExpr shadowed y f2 l
      | none => (true, f2)
    (ok1 && ok2 && ok3, f3)
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == y) then (true, isFresh)
    else
      let okD := defaults.all (fun d => (deepPayloadSafeExpr shadowed y false d.2).1)
      let okB := (deepPayloadSafeExpr shadowed y false body).1
      (okD && okB, isFresh)
  | .ctor _ lam statics =>
    let okL := (deepPayloadSafeExpr shadowed y false lam).1
    let okS := statics.all (fun s => (deepPayloadSafeExpr shadowed y false s.2).1)
    (okL && okS, isFresh)
  | .arrayAssign _ _ _ rhs =>
    let (okR, fR) := deepPayloadSafeExpr shadowed y isFresh rhs
    (okR, fR)
  | .block _ ss => deepPayloadSafeStmts shadowed y isFresh ss
  | .var .. | .lit .. => (true, isFresh)

partial def deepPayloadSafeStmt (shadowed : List String) (y : String) (isFresh : Bool) : Fragment.Stmt → Bool × Bool
  | .ret _ e | .effect _ e | .throw _ e => deepPayloadSafeExpr shadowed y isFresh e
  | .constants _ bs | .mutables _ bs =>
    bs.foldl (fun (acc, f) b =>
      let (ob, fb) := deepPayloadSafeExpr shadowed y f b.init
      (acc && ob, fb)) (true, isFresh)
  | .destructure _ _ d init =>
    let (ok1, f1) := deepPayloadSafeExpr shadowed y isFresh init
    let (ok2, f2) := match d with
      | some de => deepPayloadSafeExpr shadowed y f1 de
      | none => (true, f1)
    (ok1 && ok2, f2)
  | .ite _ c thn els =>
    let (okC, fC) := deepPayloadSafeExpr shadowed y isFresh c
    let (okT, fT) := deepPayloadSafeStmts shadowed y fC thn
    let (okE, fE) := match els with
      | some es => deepPayloadSafeStmts shadowed y fC es
      | none => (true, fC)
    (okC && okT && okE, fT && fE)
  | .brk .. | .cont .. => (true, isFresh)
  | .loop _ c body upd _ =>
    let (okC, _) := deepPayloadSafeExpr shadowed y false c
    let (okB, _) := deepPayloadSafeStmts shadowed y false body
    let (okU, _) := deepPayloadSafeStmts shadowed y false upd
    (okC && okB && okU, false)
  | .block _ _ ss => deepPayloadSafeStmts shadowed y isFresh ss
  | .forOf _ bind _ _ iter body =>
    let (okI, fI) := deepPayloadSafeExpr shadowed y isFresh iter
    if bind == y then (okI, fI)
    else
      let (okB, _) := deepPayloadSafeStmts shadowed y false body
      (okI && okB, false)
  | .tryStmt _ body handler fin =>
    let (okB, fB) := deepPayloadSafeStmts shadowed y isFresh body
    let (okH, fH) := match handler with
      | some (p, ss) =>
        if p.map Prod.fst == some y then (true, fB)
        else deepPayloadSafeStmts shadowed y false ss
      | none => (true, fB)
    let (okF, fF) := match fin with
      | some ss => deepPayloadSafeStmts shadowed y (fB && fH) ss
      | none => (true, fB && fH)
    (okB && okH && okF, fF)
  | .closing _ c body =>
    let (okB, fB) := deepPayloadSafeStmts shadowed y isFresh body
    let (okC, fC) := deepPayloadSafeStmts shadowed y fB c
    (okB && okC, fC)

partial def deepPayloadSafeStmts (shadowed : List String) (y : String) (isFresh : Bool) : List Fragment.Stmt → Bool × Bool
  | [] => (true, isFresh)
  | s :: rest =>
    let (ok1, f1) := deepPayloadSafeStmt shadowed y isFresh s
    if (stmtBoundNames s).contains y then (ok1, f1)
    else
      let (ok2, f2) := deepPayloadSafeStmts shadowed y f1 rest
      (ok1 && ok2, f2)
end

/-- Result of analyzing a local variable `inner` that received a loaded entry from
module container `parent` (`let inner = parent.get(k)`). -/
structure LoadedLocalScan where
  mutated : Bool := false
  escapes : Bool := false
  deepMutated : Bool := false
  deriving Repr, DecidableEq, Inhabited

def LoadedLocalScan.merge (a b : LoadedLocalScan) : LoadedLocalScan :=
  { mutated := a.mutated || b.mutated
    escapes := a.escapes || b.escapes
    deepMutated := a.deepMutated || b.deepMutated }

mutual
/-- Scan expression `e` for uses of local `inner` (holding an entry loaded from
`parent`). Storing `inner` back into `parent.set(k, inner)` or `parent[k] = inner`
does not count as an escape; assigning `inner = new Container()` is allowed. -/
partial def scanLoadedLocalExpr (shadowed : List String) (parent inner : String) : Fragment.Expr → LoadedLocalScan
  | .var _ m => if m == inner then { escapes := true } else {}
  | .lit .. => {}
  | .equality _ _ l r =>
    let lIs := match unwrapCast l with | .var _ m => m == inner | _ => false
    let rIs := match unwrapCast r with | .var _ m => m == inner | _ => false
    let lLit := isPrimitiveLit l
    let rLit := isPrimitiveLit r
    if (lIs && rLit) || (rIs && lLit) then {}
    else (scanLoadedLocalExpr shadowed parent inner l).merge (scanLoadedLocalExpr shadowed parent inner r)
  | .singletonTest _ _ _ _ l r =>
    let lIs := match unwrapCast l with | .var _ m => m == inner | _ => false
    let rIs := match unwrapCast r with | .var _ m => m == inner | _ => false
    let lLit := isPrimitiveLit l
    let rLit := isPrimitiveLit r
    if (lIs && rLit) || (rIs && lLit) then {}
    else (scanLoadedLocalExpr shadowed parent inner l).merge (scanLoadedLocalExpr shadowed parent inner r)
  | .shapeTest _ _ _ e | .not _ e =>
    match unwrapCast e with
    | .var _ m => if m == inner then {} else scanLoadedLocalExpr shadowed parent inner e
    | _ => scanLoadedLocalExpr shadowed parent inner e
  | .assign _ m _ rhs =>
    if m == inner then
      let rhsFresh := isFreshContainerAlloc shadowed rhs
      let rhsScan := scanLoadedLocalExpr shadowed parent inner rhs
      { rhsScan with escapes := rhsScan.escapes || !rhsFresh }
    else scanLoadedLocalExpr shadowed parent inner rhs
  | .nullishAssign _ m _ rhs =>
    if m == inner then
      let rhsFresh := isFreshContainerAlloc shadowed rhs
      let rhsScan := scanLoadedLocalExpr shadowed parent inner rhs
      { rhsScan with escapes := rhsScan.escapes || !rhsFresh }
    else scanLoadedLocalExpr shadowed parent inner rhs
  | .read _ (.str _) recv =>
    match unwrapCast recv with
    | .var _ m =>
      if m == inner then {} else {}
    | _ => scanLoadedLocalExpr shadowed parent inner recv
  | .index _ _ recv k | .elemAt _ recv k =>
    let onInner := match unwrapCast recv with | .var _ m => m == inner | _ => false
    if onInner then scanLoadedLocalExpr shadowed parent inner k
    else (scanLoadedLocalExpr shadowed parent inner recv).merge (scanLoadedLocalExpr shadowed parent inner k)
  | .write _ _ recv rhs =>
    let onInner := match unwrapCast recv with | .var _ m => m == inner | _ => false
    let onParent := match unwrapCast recv with | .var _ m => m == parent | _ => false
    let rhsIsInner := match unwrapCast rhs with | .var _ m => m == inner | _ => false
    if onInner then
      let sR := scanLoadedLocalExpr shadowed parent inner rhs
      { sR with mutated := true }
    else if onParent && rhsIsInner then {}
    else (scanLoadedLocalExpr shadowed parent inner recv).merge (scanLoadedLocalExpr shadowed parent inner rhs)
  | .indexWrite _ _ recv k rhs =>
    let onInner := match unwrapCast recv with | .var _ m => m == inner | _ => false
    let onParent := match unwrapCast recv with | .var _ m => m == parent | _ => false
    let rhsIsInner := match unwrapCast rhs with | .var _ m => m == inner | _ => false
    if onInner then
      let sK := scanLoadedLocalExpr shadowed parent inner k
      let sR := scanLoadedLocalExpr shadowed parent inner rhs
      { sK.merge sR with mutated := true }
    else if onParent && rhsIsInner then
      scanLoadedLocalExpr shadowed parent inner k
    else
      ((scanLoadedLocalExpr shadowed parent inner recv).merge (scanLoadedLocalExpr shadowed parent inner k)).merge
        (scanLoadedLocalExpr shadowed parent inner rhs)
  | .elemWrite _ recv k rhs =>
    let onInner := match unwrapCast recv with | .var _ m => m == inner | _ => false
    let onParent := match unwrapCast recv with | .var _ m => m == parent | _ => false
    let rhsIsInner := match unwrapCast rhs with | .var _ m => m == inner | _ => false
    if onInner then
      let sK := scanLoadedLocalExpr shadowed parent inner k
      let sR := scanLoadedLocalExpr shadowed parent inner rhs
      { sK.merge sR with mutated := true }
    else if onParent && rhsIsInner then
      scanLoadedLocalExpr shadowed parent inner k
    else
      ((scanLoadedLocalExpr shadowed parent inner recv).merge (scanLoadedLocalExpr shadowed parent inner k)).merge
        (scanLoadedLocalExpr shadowed parent inner rhs)
  | .invoke _ (.read _ (.str m) recv) args _ _ =>
    let onInner := match unwrapCast recv with | .var _ nm => nm == inner | _ => false
    let onParent := match unwrapCast recv with | .var _ nm => nm == parent | _ => false
    if onInner then
      let argsScan := args.foldl (fun acc a => acc.merge (scanLoadedLocalExpr shadowed parent inner a)) {}
      if containerMutatingMethods.contains m then { argsScan with mutated := true }
      else if containerReadMethods.contains m then argsScan
      else { argsScan with escapes := true }
    else if onParent && m == "set" then
      -- `parent.set(k, inner)` storing `inner` back into `parent` does not escape `inner`.
      match args with
      | [k, v] =>
        let vIsInner := match unwrapCast v with | .var _ nm => nm == inner | _ => false
        if vIsInner then scanLoadedLocalExpr shadowed parent inner k
        else (scanLoadedLocalExpr shadowed parent inner k).merge (scanLoadedLocalExpr shadowed parent inner v)
      | _ => args.foldl (fun acc a => acc.merge (scanLoadedLocalExpr shadowed parent inner a)) {}
    else
      let rScan := scanLoadedLocalExpr shadowed parent inner recv
      args.foldl (fun acc a => acc.merge (scanLoadedLocalExpr shadowed parent inner a)) rScan
  | .update _ _ t rhs _ =>
    let onInner := match unwrapCast t with
      | .read _ _ recv | .index _ _ recv _ | .elemAt _ recv _ =>
        match unwrapCast recv with | .var _ m => m == inner | _ => false
      | _ => false
    if onInner then
      let sR := (rhs.map (scanLoadedLocalExpr shadowed parent inner)).getD {}
      { sR with mutated := true }
    else (scanLoadedLocalExpr shadowed parent inner t).merge ((rhs.map (scanLoadedLocalExpr shadowed parent inner)).getD {})
  | .logicalAssign _ _ t rhs =>
    let onInner := match unwrapCast t with
      | .read _ _ recv | .index _ _ recv _ | .elemAt _ recv _ =>
        match unwrapCast recv with | .var _ m => m == inner | _ => false
      | _ => false
    if onInner then
      let sR := scanLoadedLocalExpr shadowed parent inner rhs
      { sR with mutated := true }
    else (scanLoadedLocalExpr shadowed parent inner t).merge (scanLoadedLocalExpr shadowed parent inner rhs)
  | .logical _ _ l r | .coalesce _ l r | .arith _ _ l r | .inKeys _ l r
  | .comma _ l r | .optional _ _ l r | .withObject _ _ l r | .withValue _ l r _ _ =>
    (scanLoadedLocalExpr shadowed parent inner l).merge (scanLoadedLocalExpr shadowed parent inner r)
  | .tagMember _ _ _ _ _ e | .cast _ _ e | .read _ _ e | .unary _ _ e =>
    scanLoadedLocalExpr shadowed parent inner e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ =>
    es.foldl (fun acc a => acc.merge (scanLoadedLocalExpr shadowed parent inner a)) {}
  | .ifBody _ a b c =>
    ((scanLoadedLocalExpr shadowed parent inner a).merge (scanLoadedLocalExpr shadowed parent inner b)).merge
      (scanLoadedLocalExpr shadowed parent inner c)
  | .objectAssign _ t srcs =>
    srcs.foldl (fun acc a => acc.merge (scanLoadedLocalExpr shadowed parent inner a))
      (scanLoadedLocalExpr shadowed parent inner t)
  | .arrayAssign _ ts rest rhs =>
    let sR := scanLoadedLocalExpr shadowed parent inner rhs
    let sT := ts.foldl (fun acc el =>
      (acc.merge (scanLoadedLocalExpr shadowed parent inner el.target)).merge
        ((el.default_.map (scanLoadedLocalExpr shadowed parent inner)).getD {})) sR
    match rest with
    | some (_, _, el) => (sT.merge (scanLoadedLocalExpr shadowed parent inner el.target)).merge
        ((el.default_.map (scanLoadedLocalExpr shadowed parent inner)).getD {})
    | none => sT
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == inner) then {}
    else
      let sD : LoadedLocalScan := defaults.foldl (fun acc d => acc.merge (scanLoadedLocalExpr shadowed parent inner d.2)) {}
      sD.merge (scanLoadedLocalExpr shadowed parent inner body)
  | .ctor _ lam statics =>
    statics.foldl (fun acc s => acc.merge (scanLoadedLocalExpr shadowed parent inner s.2))
      (scanLoadedLocalExpr shadowed parent inner lam)
  | .call _ (.var _ "%ByteSet%") [recv, k, rhs] _ _ _ =>
    let onInner := match unwrapCast recv with | .var _ m => m == inner | _ => false
    let onParent := match unwrapCast recv with | .var _ m => m == parent | _ => false
    let rhsIsInner := match unwrapCast rhs with | .var _ m => m == inner | _ => false
    if onInner then
      let sK := scanLoadedLocalExpr shadowed parent inner k
      let sR := scanLoadedLocalExpr shadowed parent inner rhs
      { sK.merge sR with mutated := true }
    else if onParent && rhsIsInner then
      scanLoadedLocalExpr shadowed parent inner k
    else
      ((scanLoadedLocalExpr shadowed parent inner recv).merge (scanLoadedLocalExpr shadowed parent inner k)).merge
        (scanLoadedLocalExpr shadowed parent inner rhs)
  | .call _ (.var _ "%ByteLength%") [recv] _ _ _ =>
    match unwrapCast recv with
    | .var _ m => if m == inner then {} else {}
    | _ => scanLoadedLocalExpr shadowed parent inner recv
  | .call _ (.var _ "%ElementAt%") [recv, k] _ _ _
  | .call _ (.var _ "%ByteAt%") [recv, k] _ _ _ =>
    let onInner := match unwrapCast recv with | .var _ m => m == inner | _ => false
    if onInner then scanLoadedLocalExpr shadowed parent inner k
    else (scanLoadedLocalExpr shadowed parent inner recv).merge (scanLoadedLocalExpr shadowed parent inner k)
  | .construct _ f args _ _ | .call _ f args _ _ _ | .invoke _ f args _ _ =>
    args.foldl (fun acc a => acc.merge (scanLoadedLocalExpr shadowed parent inner a))
      (scanLoadedLocalExpr shadowed parent inner f)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    args.foldl (fun acc a => acc.merge (scanLoadedLocalExpr shadowed parent inner a))
      ((scanLoadedLocalExpr shadowed parent inner f).merge (scanLoadedLocalExpr shadowed parent inner r))
  | .applyWithReceiver _ f r list _ =>
    ((scanLoadedLocalExpr shadowed parent inner f).merge (scanLoadedLocalExpr shadowed parent inner r)).merge
      ((list.map (scanLoadedLocalExpr shadowed parent inner)).getD {})
  | .block _ ss => scanLoadedLocalStmts shadowed parent inner ss

partial def scanLoadedLocalStmt (shadowed : List String) (parent inner : String)
    (rest : List Fragment.Stmt) : Fragment.Stmt → LoadedLocalScan
  | .ret _ e | .effect _ e | .throw _ e => scanLoadedLocalExpr shadowed parent inner e
  | .constants _ bs | .mutables _ bs =>
    bs.foldl (fun acc b =>
      if isContainerLoad inner b.init then
        -- Depth-2 load `let slots = inner.get(idx)`: verify `slots` is never mutated before fresh assign.
        let (safe, _) := deepPayloadSafeStmts shadowed b.name false rest
        let sInit := scanLoadedLocalExpr shadowed parent inner b.init
        { acc.merge sInit with deepMutated := acc.deepMutated || !safe }
      else if (match unwrapCast b.init with | .var _ m => m == inner | _ => false) then
        -- Local alias `const b = inner`: counts as escape of `inner` and inherits any mutations of `b`.
        let aliasScan := scanLoadedLocalStmts shadowed parent b.name rest
        { acc.merge aliasScan with escapes := true }
      else acc.merge (scanLoadedLocalExpr shadowed parent inner b.init)) {}
  | .destructure _ _ d init =>
    (scanLoadedLocalExpr shadowed parent inner init).merge
      ((d.map (scanLoadedLocalExpr shadowed parent inner)).getD {})
  | .ite _ c thn els =>
    ((scanLoadedLocalExpr shadowed parent inner c).merge (scanLoadedLocalStmts shadowed parent inner thn)).merge
      ((els.map (scanLoadedLocalStmts shadowed parent inner)).getD {})
  | .brk .. | .cont .. => {}
  | .loop _ c body upd _ =>
    ((scanLoadedLocalExpr shadowed parent inner c).merge (scanLoadedLocalStmts shadowed parent inner body)).merge
      (scanLoadedLocalStmts shadowed parent inner upd)
  | .block _ _ ss => scanLoadedLocalStmts shadowed parent inner ss
  | .forOf _ bind _ _ iter body =>
    (scanLoadedLocalExpr shadowed parent inner iter).merge
      (if bind == inner then {} else scanLoadedLocalStmts shadowed parent inner body)
  | .tryStmt _ body handler fin =>
    ((scanLoadedLocalStmts shadowed parent inner body).merge
      ((handler.map fun (p, ss) =>
        if p.map (·.1) == some inner then {} else scanLoadedLocalStmts shadowed parent inner ss).getD {})).merge
      ((fin.map (scanLoadedLocalStmts shadowed parent inner)).getD {})
  | .closing _ c body =>
    (scanLoadedLocalStmts shadowed parent inner c).merge (scanLoadedLocalStmts shadowed parent inner body)

partial def scanLoadedLocalStmts (shadowed : List String) (parent inner : String) : List Fragment.Stmt → LoadedLocalScan
  | [] => {}
  | s :: rest =>
    let s1 := scanLoadedLocalStmt shadowed parent inner rest s
    if (stmtBoundNames s).contains inner then s1
    else s1.merge (scanLoadedLocalStmts shadowed parent inner rest)
end

/-- Check whether an expression `v` stored into container `n` is fresh in scope `scopeStmts`. -/
def isFreshStoredExpr (shadowed : List String) (n : String) (scopeStmts : List Fragment.Stmt)
    (v : Fragment.Expr) : Bool :=
  if isFreshContainerAlloc shadowed v then true
  else match unwrapCast v with
    | .var _ x =>
      -- `x` must be a local variable in `scopeStmts` whose initializer & all assignments are fresh or loads from `n`.
      let initOk := scopeStmts.any fun
        | .constants _ bs | .mutables _ bs =>
          bs.any fun b => b.name == x && (isFreshContainerAlloc shadowed b.init || isContainerLoad n b.init || isPrimitiveLit b.init)
        | _ => false
      initOk && localOnlyFreshInStmts shadowed n x scopeStmts
    | _ => false

mutual
/-- Scan an expression `e` for uses of module container `n` within `scopeStmts`. -/
partial def scanContainerExpr (shadowed : List String) (n : String) (scopeStmts : List Fragment.Stmt) :
    Fragment.Expr → ContainerScan
  | .var _ m => if m == n then { containerEscapes := true } else {}
  | .lit .. => {}
  | .read _ (.str prop) recv =>
    match unwrapCast recv with
    | .var _ m =>
      if m == n then
        if scalarContainerProps.contains prop then {}
        else { anyLoadedEscapes := true } -- uncaptured direct property load (caller handles local binding)
      else {}
    | _ => scanContainerExpr shadowed n scopeStmts recv
  | .index _ _ recv k | .elemAt _ recv k =>
    match unwrapCast recv with
    | .var _ m =>
      if m == n then
        let sK := scanContainerExpr shadowed n scopeStmts k
        { sK with anyLoadedEscapes := true }
      else (scanContainerExpr shadowed n scopeStmts recv).merge (scanContainerExpr shadowed n scopeStmts k)
    | _ => (scanContainerExpr shadowed n scopeStmts recv).merge (scanContainerExpr shadowed n scopeStmts k)
  | .write _ _ recv rhs =>
    let onN := match unwrapCast recv with | .var _ m => m == n | _ => false
    if onN then
      let sR := scanContainerExpr shadowed n scopeStmts rhs
      let nonFresh := !isFreshStoredExpr shadowed n scopeStmts rhs
      { sR with nonFreshStore := sR.nonFreshStore || nonFresh }
    else
      -- Direct mutation on a loaded entry: `n.get(k)!.x = rhs` or `n[k].x = rhs`
      let mutLoaded := isContainerLoad n recv
      let s1 := if mutLoaded then scanLoadSubexprs shadowed n scopeStmts recv else scanContainerExpr shadowed n scopeStmts recv
      let s2 := scanContainerExpr shadowed n scopeStmts rhs
      { s1.merge s2 with anyLoadedMutated := s1.anyLoadedMutated || s2.anyLoadedMutated || mutLoaded }
  | .indexWrite _ _ recv k rhs =>
    let onN := match unwrapCast recv with | .var _ m => m == n | _ => false
    if onN then
      let sK := scanContainerExpr shadowed n scopeStmts k
      let sR := scanContainerExpr shadowed n scopeStmts rhs
      let nonFresh := !isFreshStoredExpr shadowed n scopeStmts rhs
      { sK.merge sR with nonFreshStore := sK.nonFreshStore || sR.nonFreshStore || nonFresh }
    else
      let mutLoaded := isContainerLoad n recv
      let s1 := if mutLoaded then scanLoadSubexprs shadowed n scopeStmts recv else scanContainerExpr shadowed n scopeStmts recv
      let s2 := (scanContainerExpr shadowed n scopeStmts k).merge (scanContainerExpr shadowed n scopeStmts rhs)
      { s1.merge s2 with anyLoadedMutated := s1.anyLoadedMutated || s2.anyLoadedMutated || mutLoaded }
  | .elemWrite _ recv k rhs =>
    let onN := match unwrapCast recv with | .var _ m => m == n | _ => false
    if onN then
      let sK := scanContainerExpr shadowed n scopeStmts k
      let sR := scanContainerExpr shadowed n scopeStmts rhs
      let nonFresh := !isFreshStoredExpr shadowed n scopeStmts rhs
      { sK.merge sR with nonFreshStore := sK.nonFreshStore || sR.nonFreshStore || nonFresh }
    else
      let mutLoaded := isContainerLoad n recv
      let s1 := if mutLoaded then scanLoadSubexprs shadowed n scopeStmts recv else scanContainerExpr shadowed n scopeStmts recv
      let s2 := (scanContainerExpr shadowed n scopeStmts k).merge (scanContainerExpr shadowed n scopeStmts rhs)
      { s1.merge s2 with anyLoadedMutated := s1.anyLoadedMutated || s2.anyLoadedMutated || mutLoaded }
  | .invoke _ (.read _ (.str m) recv) args _ _ =>
    let onN := match unwrapCast recv with | .var _ nm => nm == n | _ => false
    if onN then
      let argsScan := args.foldl (fun acc a => acc.merge (scanContainerExpr shadowed n scopeStmts a)) {}
      if containerMutatingMethods.contains m then
        let storedVals : List Fragment.Expr :=
          if m == "set" then match args[1]? with | some v => [v] | none => []
          else if m == "push" || m == "add" || m == "unshift" then args
          else if m == "fill" then match args[0]? with | some v => [v] | none => []
          else if m == "splice" then args.drop 2
          else []
        let nonFresh := storedVals.any fun sv => !isFreshStoredExpr shadowed n scopeStmts sv
        let escapesSelf := containerReturnSelfMethods.contains m
        { argsScan with
          containerEscapes := argsScan.containerEscapes || escapesSelf
          nonFreshStore := argsScan.nonFreshStore || nonFresh }
      else if m == "get" || m == "at" || m == "slice" then
        { argsScan with anyLoadedEscapes := true }
      else if containerReadMethods.contains m then
        argsScan
      else
        { argsScan with containerEscapes := true }
    else
      let mutLoaded := isContainerLoad n recv && containerMutatingMethods.contains m
      let readLoaded := isContainerLoad n recv && containerReadMethods.contains m
      let s1 := if mutLoaded || readLoaded then scanLoadSubexprs shadowed n scopeStmts recv
        else scanContainerExpr shadowed n scopeStmts recv
      let s2 := args.foldl (fun acc a => acc.merge (scanContainerExpr shadowed n scopeStmts a)) {}
      { s1.merge s2 with anyLoadedMutated := s1.anyLoadedMutated || s2.anyLoadedMutated || mutLoaded }
  | .update _ _ target rhs _ =>
    let onNMember := match unwrapCast target with
      | .read _ _ recv | .index _ _ recv _ | .elemAt _ recv _ =>
        match unwrapCast recv with | .var _ m => m == n | _ => false
      | _ => false
    if onNMember then
      let sK := match unwrapCast target with
        | .index _ _ _ k | .elemAt _ _ k => scanContainerExpr shadowed n scopeStmts k
        | _ => {}
      let sR := (rhs.map (scanContainerExpr shadowed n scopeStmts)).getD {}
      sK.merge sR
    else (scanContainerExpr shadowed n scopeStmts target).merge ((rhs.map (scanContainerExpr shadowed n scopeStmts)).getD {})
  | .logicalAssign _ _ target rhs =>
    let onNMember := match unwrapCast target with
      | .read _ _ recv | .index _ _ recv _ | .elemAt _ recv _ =>
        match unwrapCast recv with | .var _ m => m == n | _ => false
      | _ => false
    if onNMember then
      let sK := match unwrapCast target with
        | .index _ _ _ k | .elemAt _ _ k => scanContainerExpr shadowed n scopeStmts k
        | _ => {}
      let sR := scanContainerExpr shadowed n scopeStmts rhs
      let nonFresh := !isFreshStoredExpr shadowed n scopeStmts rhs
      { sK.merge sR with nonFreshStore := sK.nonFreshStore || sR.nonFreshStore || nonFresh }
    else (scanContainerExpr shadowed n scopeStmts target).merge (scanContainerExpr shadowed n scopeStmts rhs)
  | .assign _ m _ rhs | .nullishAssign _ m _ rhs =>
    let sR := scanContainerExpr shadowed n scopeStmts rhs
    { sR with containerEscapes := sR.containerEscapes || m == n }
  | .logical _ _ l r | .coalesce _ l r | .equality _ _ l r | .singletonTest _ _ _ _ l r
  | .arith _ _ l r | .inKeys _ l r | .comma _ l r | .optional _ _ l r
  | .withObject _ _ l r | .withValue _ l r _ _ =>
    (scanContainerExpr shadowed n scopeStmts l).merge (scanContainerExpr shadowed n scopeStmts r)
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .cast _ _ e | .read _ _ e
  | .unary _ _ e => scanContainerExpr shadowed n scopeStmts e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ =>
    es.foldl (fun acc a => acc.merge (scanContainerExpr shadowed n scopeStmts a)) {}
  | .ifBody _ a b c =>
    ((scanContainerExpr shadowed n scopeStmts a).merge (scanContainerExpr shadowed n scopeStmts b)).merge
      (scanContainerExpr shadowed n scopeStmts c)
  | .objectAssign _ t srcs =>
    srcs.foldl (fun acc a => acc.merge (scanContainerExpr shadowed n scopeStmts a))
      (scanContainerExpr shadowed n scopeStmts t)
  | .arrayAssign _ ts rest rhs =>
    let sR := scanContainerExpr shadowed n scopeStmts rhs
    let sT := ts.foldl (fun acc el =>
      (acc.merge (scanContainerExpr shadowed n scopeStmts el.target)).merge
        ((el.default_.map (scanContainerExpr shadowed n scopeStmts)).getD {})) sR
    match rest with
    | some (_, _, el) => (sT.merge (scanContainerExpr shadowed n scopeStmts el.target)).merge
        ((el.default_.map (scanContainerExpr shadowed n scopeStmts)).getD {})
    | none => sT
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == n) then {}
    else
      let sD : ContainerScan := defaults.foldl (fun acc d => acc.merge (scanContainerExpr shadowed n scopeStmts d.2)) {}
      let innerScope := match body with | .block _ ss => ss | _ => []
      sD.merge (scanContainerExpr shadowed n innerScope body)
  | .ctor _ lam statics =>
    statics.foldl (fun acc s => acc.merge (scanContainerExpr shadowed n scopeStmts s.2))
      (scanContainerExpr shadowed n scopeStmts lam)
  | .call _ (.var _ "%ByteSet%") [recv, k, rhs] _ _ _ =>
    let onN := match unwrapCast recv with | .var _ m => m == n | _ => false
    if onN then
      let sK := scanContainerExpr shadowed n scopeStmts k
      let sR := scanContainerExpr shadowed n scopeStmts rhs
      let nonFresh := !isFreshStoredExpr shadowed n scopeStmts rhs
      { sK.merge sR with nonFreshStore := sK.nonFreshStore || sR.nonFreshStore || nonFresh }
    else
      let mutLoaded := isContainerLoad n recv
      let s1 := if mutLoaded then scanLoadSubexprs shadowed n scopeStmts recv else scanContainerExpr shadowed n scopeStmts recv
      let s2 := (scanContainerExpr shadowed n scopeStmts k).merge (scanContainerExpr shadowed n scopeStmts rhs)
      { s1.merge s2 with anyLoadedMutated := s1.anyLoadedMutated || s2.anyLoadedMutated || mutLoaded }
  | .call _ (.var _ "%ByteLength%") [recv] _ _ _ =>
    match unwrapCast recv with
    | .var _ m => if m == n then {} else {}
    | _ => scanContainerExpr shadowed n scopeStmts recv
  | .call _ (.var _ "%ElementAt%") [recv, k] _ _ _
  | .call _ (.var _ "%ByteAt%") [recv, k] _ _ _ =>
    match unwrapCast recv with
    | .var _ m =>
      if m == n then
        let sK := scanContainerExpr shadowed n scopeStmts k
        { sK with anyLoadedEscapes := true }
      else (scanContainerExpr shadowed n scopeStmts recv).merge (scanContainerExpr shadowed n scopeStmts k)
    | _ => (scanContainerExpr shadowed n scopeStmts recv).merge (scanContainerExpr shadowed n scopeStmts k)
  | .construct _ f args _ _ | .call _ f args _ _ _ | .invoke _ f args _ _ =>
    args.foldl (fun acc a => acc.merge (scanContainerExpr shadowed n scopeStmts a))
      (scanContainerExpr shadowed n scopeStmts f)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    args.foldl (fun acc a => acc.merge (scanContainerExpr shadowed n scopeStmts a))
      ((scanContainerExpr shadowed n scopeStmts f).merge (scanContainerExpr shadowed n scopeStmts r))
  | .applyWithReceiver _ f r list _ =>
    ((scanContainerExpr shadowed n scopeStmts f).merge (scanContainerExpr shadowed n scopeStmts r)).merge
      ((list.map (scanContainerExpr shadowed n scopeStmts)).getD {})
  | .block _ ss => scanContainerStmts shadowed n ss ss

/-- Scan only the index/argument subexpressions of a container load (`n.get(k)`,
`n[k]`) without flagging the loaded value itself as escaping. -/
partial def scanLoadSubexprs (shadowed : List String) (n : String) (scopeStmts : List Fragment.Stmt)
    (e : Fragment.Expr) : ContainerScan :=
  match unwrapCast e with
  | .invoke _ (.read _ _ _) args _ _ =>
    args.foldl (fun acc a => acc.merge (scanContainerExpr shadowed n scopeStmts a)) {}
  | .call _ (.var _ "%ElementAt%") [_, k] _ _ _
  | .call _ (.var _ "%ByteAt%") [_, k] _ _ _ =>
    scanContainerExpr shadowed n scopeStmts k
  | .index _ _ _ k | .elemAt _ _ k => scanContainerExpr shadowed n scopeStmts k
  | .read _ _ _ => {}
  | _ => scanContainerExpr shadowed n scopeStmts e

partial def scanContainerStmt (shadowed : List String) (n : String) (scopeStmts rest : List Fragment.Stmt) :
    Fragment.Stmt → ContainerScan
  | .ret _ e | .throw _ e => scanContainerExpr shadowed n scopeStmts e
  | .effect _ e =>
    -- A return-self mutating call (`n.set(...)`, `n.reverse()`, etc.) in
    -- statement position discards its return value and does not escape `n`.
    match unwrapCast e with
    | .invoke _ (.read _ (.str m) recv) args _ _ =>
      let onN := match unwrapCast recv with | .var _ nm => nm == n | _ => false
      if onN && containerMutatingMethods.contains m then
        let argsScan : ContainerScan := args.foldl (fun acc a => acc.merge (scanContainerExpr shadowed n scopeStmts a)) {}
        let storedVals : List Fragment.Expr :=
          if m == "set" then match args[1]? with | some v => [v] | none => []
          else if m == "push" || m == "add" || m == "unshift" then args
          else if m == "fill" then match args[0]? with | some v => [v] | none => []
          else if m == "splice" then args.drop 2
          else []
        let nonFresh := storedVals.any fun sv => !isFreshStoredExpr shadowed n scopeStmts sv
        { argsScan with nonFreshStore := argsScan.nonFreshStore || nonFresh }
      else scanContainerExpr shadowed n scopeStmts e
    | _ => scanContainerExpr shadowed n scopeStmts e
  | .constants _ bs | .mutables _ bs =>
    bs.foldl (fun acc b =>
      if isContainerLoad n b.init then
        -- Local binding receiving a loaded entry: `let inner = n.get(k)` or `const hit = n[k]`.
        let sSub := scanLoadSubexprs shadowed n scopeStmts b.init
        let lScan := scanLoadedLocalStmts shadowed n b.name rest
        acc.merge {
          containerEscapes := sSub.containerEscapes
          anyLoadedMutated := sSub.anyLoadedMutated || lScan.mutated
          anyLoadedEscapes := sSub.anyLoadedEscapes || lScan.escapes
          nonFreshStore := sSub.nonFreshStore
          deepLoadedMutated := sSub.deepLoadedMutated || lScan.deepMutated
        }
      else acc.merge (scanContainerExpr shadowed n scopeStmts b.init)) {}
  | .destructure _ _ d init =>
    (scanContainerExpr shadowed n scopeStmts init).merge
      ((d.map (scanContainerExpr shadowed n scopeStmts)).getD {})
  | .ite _ c thn els =>
    ((scanContainerExpr shadowed n scopeStmts c).merge (scanContainerStmts shadowed n scopeStmts thn)).merge
      ((els.map (scanContainerStmts shadowed n scopeStmts)).getD {})
  | .brk .. | .cont .. => {}
  | .loop _ c body upd _ =>
    ((scanContainerExpr shadowed n scopeStmts c).merge (scanContainerStmts shadowed n scopeStmts body)).merge
      (scanContainerStmts shadowed n scopeStmts upd)
  | .block _ _ ss => scanContainerStmts shadowed n scopeStmts ss
  | .forOf _ bind _ _ iter body =>
    (scanContainerExpr shadowed n scopeStmts iter).merge
      (if bind == n then {} else scanContainerStmts shadowed n scopeStmts body)
  | .tryStmt _ body handler fin =>
    ((scanContainerStmts shadowed n scopeStmts body).merge
      ((handler.map fun (p, ss) =>
        if p.map (·.1) == some n then {} else scanContainerStmts shadowed n scopeStmts ss).getD {})).merge
      ((fin.map (scanContainerStmts shadowed n scopeStmts)).getD {})
  | .closing _ c body =>
    (scanContainerStmts shadowed n scopeStmts c).merge (scanContainerStmts shadowed n scopeStmts body)

partial def scanContainerStmts (shadowed : List String) (n : String) (scopeStmts : List Fragment.Stmt) :
    List Fragment.Stmt → ContainerScan
  | [] => {}
  | s :: rest =>
    let s1 := scanContainerStmt shadowed n scopeStmts rest s
    if (stmtBoundNames s).contains n then s1
    else s1.merge (scanContainerStmts shadowed n scopeStmts rest)
end

/-! ### Lazy `let` container check -/

mutual
/-- Whether all assignments to `n` in `e` assign only a fresh typed array /
container or primitive (`null`/`undefined`), and `n` itself never escapes. -/
partial def lazyLetExprOk (shadowed : List String) (n : String) : Fragment.Expr → Bool
  | .var _ m => m != n
  | .lit .. => true
  | .equality _ _ l r | .singletonTest _ _ _ _ l r =>
    let lIs := match unwrapCast l with | .var _ m => m == n | _ => false
    let rIs := match unwrapCast r with | .var _ m => m == n | _ => false
    if (lIs && isPrimitiveLit r) || (rIs && isPrimitiveLit l) then true
    else lazyLetExprOk shadowed n l && lazyLetExprOk shadowed n r
  | .shapeTest _ _ _ e | .not _ e =>
    match unwrapCast e with | .var _ m => if m == n then true else lazyLetExprOk shadowed n e | _ => lazyLetExprOk shadowed n e
  | .assign _ m _ rhs | .nullishAssign _ m _ rhs =>
    if m == n then
      (isFreshContainerAlloc shadowed rhs || isPrimitiveLit rhs) && lazyLetExprOk shadowed n rhs
    else lazyLetExprOk shadowed n rhs
  | .read _ (.str prop) recv =>
    match unwrapCast recv with
    | .var _ m => if m == n then scalarContainerProps.contains prop else true
    | _ => lazyLetExprOk shadowed n recv
  | .index _ _ recv k | .elemAt _ recv k =>
    let onN := match unwrapCast recv with | .var _ m => m == n | _ => false
    if onN then lazyLetExprOk shadowed n k else lazyLetExprOk shadowed n recv && lazyLetExprOk shadowed n k
  | .indexWrite _ _ recv k rhs | .elemWrite _ recv k rhs =>
    let onN := match unwrapCast recv with | .var _ m => m == n | _ => false
    if onN then lazyLetExprOk shadowed n k && lazyLetExprOk shadowed n rhs
    else lazyLetExprOk shadowed n recv && lazyLetExprOk shadowed n k && lazyLetExprOk shadowed n rhs
  | .invoke _ (.read _ (.str m) recv) args _ _ =>
    let onN := match unwrapCast recv with | .var _ nm => nm == n | _ => false
    if onN then
      ((containerMutatingMethods.contains m && !containerReturnSelfMethods.contains m) ||
        containerReadMethods.contains m) &&
      args.all (lazyLetExprOk shadowed n)
    else lazyLetExprOk shadowed n recv && args.all (lazyLetExprOk shadowed n)
  | .logical _ _ l r | .coalesce _ l r | .write _ _ l r | .arith _ _ l r | .inKeys _ l r
  | .comma _ l r | .optional _ _ l r | .withObject _ _ l r | .withValue _ l r _ _ =>
    lazyLetExprOk shadowed n l && lazyLetExprOk shadowed n r
  | .tagMember _ _ _ _ _ e | .cast _ _ e | .read _ _ e | .unary _ _ e => lazyLetExprOk shadowed n e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.all (lazyLetExprOk shadowed n)
  | .ifBody _ a b c => lazyLetExprOk shadowed n a && lazyLetExprOk shadowed n b && lazyLetExprOk shadowed n c
  | .update _ _ t rhs _ => lazyLetExprOk shadowed n t && (rhs.map (lazyLetExprOk shadowed n)).getD true
  | .logicalAssign _ _ t rhs => lazyLetExprOk shadowed n t && lazyLetExprOk shadowed n rhs
  | .objectAssign _ t srcs => lazyLetExprOk shadowed n t && srcs.all (lazyLetExprOk shadowed n)
  | .arrayAssign _ ts rest rhs =>
    lazyLetExprOk shadowed n rhs &&
    ts.all (fun el => lazyLetExprOk shadowed n el.target && (el.default_.map (lazyLetExprOk shadowed n)).getD true) &&
    (rest.map fun r => lazyLetExprOk shadowed n r.2.2.target && (r.2.2.default_.map (lazyLetExprOk shadowed n)).getD true).getD true
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == n) then true
    else defaults.all (fun d => lazyLetExprOk shadowed n d.2) && lazyLetExprOk shadowed n body
  | .ctor _ lam statics => lazyLetExprOk shadowed n lam && statics.all (fun s => lazyLetExprOk shadowed n s.2)
  | .call _ (.var _ "%ByteLength%") [recv] _ _ _ =>
    match unwrapCast recv with
    | .var _ m => if m == n then true else true
    | _ => lazyLetExprOk shadowed n recv
  | .call _ (.var _ "%ElementAt%") [recv, k] _ _ _
  | .call _ (.var _ "%ByteAt%") [recv, k] _ _ _ =>
    let onN := match unwrapCast recv with | .var _ m => m == n | _ => false
    if onN then lazyLetExprOk shadowed n k else lazyLetExprOk shadowed n recv && lazyLetExprOk shadowed n k
  | .call _ (.var _ "%ByteSet%") [recv, k, rhs] _ _ _ =>
    let onN := match unwrapCast recv with | .var _ m => m == n | _ => false
    if onN then lazyLetExprOk shadowed n k && lazyLetExprOk shadowed n rhs
    else lazyLetExprOk shadowed n recv && lazyLetExprOk shadowed n k && lazyLetExprOk shadowed n rhs
  | .construct _ f args _ _ | .call _ f args _ _ _ | .invoke _ f args _ _ =>
    lazyLetExprOk shadowed n f && args.all (lazyLetExprOk shadowed n)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    lazyLetExprOk shadowed n f && lazyLetExprOk shadowed n r && args.all (lazyLetExprOk shadowed n)
  | .applyWithReceiver _ f r list _ =>
    lazyLetExprOk shadowed n f && lazyLetExprOk shadowed n r && (list.map (lazyLetExprOk shadowed n)).getD true
  | .block _ ss => lazyLetStmtsOk shadowed n ss

partial def lazyLetStmtOk (shadowed : List String) (n : String) (rest : List Fragment.Stmt) : Fragment.Stmt → Bool
  | .ret _ e | .throw _ e => lazyLetExprOk shadowed n e
  | .effect _ e =>
    match unwrapCast e with
    | .invoke _ (.read _ (.str m) recv) args _ _ =>
      let onN := match unwrapCast recv with | .var _ nm => nm == n | _ => false
      if onN && containerMutatingMethods.contains m then
        args.all (lazyLetExprOk shadowed n)
      else lazyLetExprOk shadowed n e
    | _ => lazyLetExprOk shadowed n e
  | .constants _ bs | .mutables _ bs =>
    bs.all fun b =>
      -- Allow `const x = n` or `const x = (n ??= new TypedArray(...))` if `x` itself never escapes!
      let isAlias := match unwrapCast b.init with
        | .var _ m => m == n
        | .nullishAssign _ m _ rhs => m == n && isFreshContainerAlloc shadowed rhs
        | _ => false
      if isAlias then
        let initOk := match unwrapCast b.init with
          | .nullishAssign _ _ _ rhs => lazyLetExprOk shadowed n rhs
          | _ => true
        initOk && lazyLetStmtsOk shadowed b.name rest
      else lazyLetExprOk shadowed n b.init
  | .destructure _ _ d init => lazyLetExprOk shadowed n init && (d.map (lazyLetExprOk shadowed n)).getD true
  | .ite _ c thn els =>
    lazyLetExprOk shadowed n c && lazyLetStmtsOk shadowed n thn && (els.map (lazyLetStmtsOk shadowed n)).getD true
  | .brk .. | .cont .. => true
  | .loop _ c body upd _ =>
    lazyLetExprOk shadowed n c && lazyLetStmtsOk shadowed n body && lazyLetStmtsOk shadowed n upd
  | .block _ _ ss => lazyLetStmtsOk shadowed n ss
  | .forOf _ bind _ _ iter body =>
    lazyLetExprOk shadowed n iter && (if bind == n then true else lazyLetStmtsOk shadowed n body)
  | .tryStmt _ body handler fin =>
    lazyLetStmtsOk shadowed n body &&
    (handler.map fun (p, ss) => if p.map (·.1) == some n then true else lazyLetStmtsOk shadowed n ss).getD true &&
    (fin.map (lazyLetStmtsOk shadowed n)).getD true
  | .closing _ c body => lazyLetStmtsOk shadowed n c && lazyLetStmtsOk shadowed n body

partial def lazyLetStmtsOk (shadowed : List String) (n : String) : List Fragment.Stmt → Bool
  | [] => true
  | s :: rest =>
    lazyLetStmtOk shadowed n rest s &&
    (if (stmtBoundNames s).contains n then true else lazyLetStmtsOk shadowed n rest)
end

mutual
/-- Whether `n` is assigned a fresh container somewhere in `e`. -/
partial def exprAssignsTypedArray (shadowed : List String) (n : String) : Fragment.Expr → Bool
  | .assign _ m _ rhs | .nullishAssign _ m _ rhs =>
    (m == n && isFreshContainerAlloc shadowed rhs) || exprAssignsTypedArray shadowed n rhs
  | .logical _ _ l r | .coalesce _ l r | .equality _ _ l r | .singletonTest _ _ _ _ l r
  | .write _ _ l r | .index _ _ l r | .elemAt _ l r | .arith _ _ l r | .inKeys _ l r
  | .comma _ l r | .optional _ _ l r | .withObject _ _ l r | .withValue _ l r _ _
  | .logicalAssign _ _ l r =>
    exprAssignsTypedArray shadowed n l || exprAssignsTypedArray shadowed n r
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .cast _ _ e | .read _ _ e
  | .unary _ _ e => exprAssignsTypedArray shadowed n e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.any (exprAssignsTypedArray shadowed n)
  | .indexWrite _ _ a b c | .elemWrite _ a b c | .ifBody _ a b c =>
    exprAssignsTypedArray shadowed n a || exprAssignsTypedArray shadowed n b ||
    exprAssignsTypedArray shadowed n c
  | .update _ _ t rhs _ =>
    exprAssignsTypedArray shadowed n t || (rhs.map (exprAssignsTypedArray shadowed n)).getD false
  | .objectAssign _ t srcs =>
    exprAssignsTypedArray shadowed n t || srcs.any (exprAssignsTypedArray shadowed n)
  | .arrayAssign _ ts rest rhs =>
    exprAssignsTypedArray shadowed n rhs ||
    ts.any (fun el => exprAssignsTypedArray shadowed n el.target || (el.default_.map (exprAssignsTypedArray shadowed n)).getD false) ||
    (rest.map fun r => exprAssignsTypedArray shadowed n r.2.2.target || (r.2.2.default_.map (exprAssignsTypedArray shadowed n)).getD false).getD false
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == n) then false
    else defaults.any (fun d => exprAssignsTypedArray shadowed n d.2) || exprAssignsTypedArray shadowed n body
  | .ctor _ lam statics =>
    exprAssignsTypedArray shadowed n lam || statics.any (fun s => exprAssignsTypedArray shadowed n s.2)
  | .construct _ f args _ _ | .call _ f args _ _ _ | .invoke _ f args _ _ =>
    exprAssignsTypedArray shadowed n f || args.any (exprAssignsTypedArray shadowed n)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    exprAssignsTypedArray shadowed n f || exprAssignsTypedArray shadowed n r ||
    args.any (exprAssignsTypedArray shadowed n)
  | .applyWithReceiver _ f r list _ =>
    exprAssignsTypedArray shadowed n f || exprAssignsTypedArray shadowed n r ||
    (list.map (exprAssignsTypedArray shadowed n)).getD false
  | .block _ ss => stmtsAssignTypedArray shadowed n ss
  | .var .. | .lit .. => false

partial def stmtAssignsTypedArray (shadowed : List String) (n : String) : Fragment.Stmt → Bool
  | .ret _ e | .effect _ e | .throw _ e => exprAssignsTypedArray shadowed n e
  | .constants _ bs | .mutables _ bs => bs.any (fun b => exprAssignsTypedArray shadowed n b.init)
  | .destructure _ _ d init =>
    exprAssignsTypedArray shadowed n init || (d.map (exprAssignsTypedArray shadowed n)).getD false
  | .ite _ c thn els =>
    exprAssignsTypedArray shadowed n c || stmtsAssignTypedArray shadowed n thn ||
    (els.map (stmtsAssignTypedArray shadowed n)).getD false
  | .brk .. | .cont .. => false
  | .loop _ c body upd _ =>
    exprAssignsTypedArray shadowed n c || stmtsAssignTypedArray shadowed n body ||
    stmtsAssignTypedArray shadowed n upd
  | .block _ _ ss => stmtsAssignTypedArray shadowed n ss
  | .forOf _ bind _ _ iter body =>
    exprAssignsTypedArray shadowed n iter || (if bind == n then false else stmtsAssignTypedArray shadowed n body)
  | .tryStmt _ body handler fin =>
    stmtsAssignTypedArray shadowed n body ||
    (handler.map fun (p, ss) => if p.map Prod.fst == some n then false else stmtsAssignTypedArray shadowed n ss).getD false ||
    (fin.map (stmtsAssignTypedArray shadowed n)).getD false
  | .closing _ c body => stmtsAssignTypedArray shadowed n c || stmtsAssignTypedArray shadowed n body

partial def stmtsAssignTypedArray (shadowed : List String) (n : String) : List Fragment.Stmt → Bool
  | [] => false
  | s :: rest =>
    stmtAssignsTypedArray shadowed n s ||
    (if (stmtBoundNames s).contains n then false else stmtsAssignTypedArray shadowed n rest)
end

/-! ### Confined closure factory check -/

mutual
/-- Whether expression `e` mutates only local bindings in `privNames` (and makes
no arbitrary calls that could mutate external state). -/
partial def factoryBodyOnlyPrivExpr (shadowed privNames : List String) : Fragment.Expr → Bool
  | .var .. | .lit .. => true
  | .assign _ m _ rhs | .nullishAssign _ m _ rhs =>
    privNames.contains m && factoryBodyOnlyPrivExpr shadowed privNames rhs
  | .logical _ _ l r | .coalesce _ l r | .equality _ _ l r | .singletonTest _ _ _ _ l r
  | .index _ _ l r | .elemAt _ l r | .arith _ _ l r | .inKeys _ l r | .comma _ l r =>
    factoryBodyOnlyPrivExpr shadowed privNames l && factoryBodyOnlyPrivExpr shadowed privNames r
  | .shapeTest _ _ _ e | .not _ e | .cast _ _ e | .read _ _ e | .unary _ _ e =>
    factoryBodyOnlyPrivExpr shadowed privNames e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ =>
    es.all (factoryBodyOnlyPrivExpr shadowed privNames)
  | .ifBody _ a b c =>
    factoryBodyOnlyPrivExpr shadowed privNames a &&
    factoryBodyOnlyPrivExpr shadowed privNames b &&
    factoryBodyOnlyPrivExpr shadowed privNames c
  | .construct _ callee args _ _ =>
    let okCtor := match unwrapCast callee with
      | .var _ ctor => (ctor == "RegExp" || containerCtors.contains ctor) && !shadowed.contains ctor
      | _ => false
    okCtor && args.all (factoryBodyOnlyPrivExpr shadowed privNames)
  | .block _ ss => factoryBodyOnlyPrivStmts shadowed privNames ss
  | _ => false

partial def factoryBodyOnlyPrivStmt (shadowed privNames : List String) : Fragment.Stmt → Bool
  | .ret _ e | .effect _ e | .throw _ e => factoryBodyOnlyPrivExpr shadowed privNames e
  | .constants _ bs | .mutables _ bs => bs.all (fun b => factoryBodyOnlyPrivExpr shadowed privNames b.init)
  | .ite _ c thn els =>
    factoryBodyOnlyPrivExpr shadowed privNames c &&
    factoryBodyOnlyPrivStmts shadowed privNames thn &&
    (els.map (factoryBodyOnlyPrivStmts shadowed privNames)).getD true
  | .block _ _ ss => factoryBodyOnlyPrivStmts shadowed privNames ss
  | .brk .. | .cont .. => true
  | _ => false

partial def factoryBodyOnlyPrivStmts (shadowed privNames : List String) : List Fragment.Stmt → Bool
  | [] => true
  | s :: rest =>
    factoryBodyOnlyPrivStmt shadowed privNames s &&
    factoryBodyOnlyPrivStmts shadowed (privNames ++ stmtBoundNames s) rest
end

/-- Whether top-level function `fn` is a confined closure factory: initializes
local `let`/`const` bindings with primitives and returns a lambda whose body
mutates only those local bindings (e.g. `lazyRegExp`). -/
def isConfinedFactoryFn (shadowed : List String) (fn : Fragment.Fn) : Bool :=
  let rec go (privs : List String) : List Fragment.Stmt → Bool
    | [.ret _ e] =>
      match unwrapCast e with
      | .lambda _ _ _ _ _ _ _ _ _ _ _ body =>
        !privs.isEmpty && factoryBodyOnlyPrivExpr shadowed privs body
      | _ => false
    | .mutables _ bs :: rest =>
      if bs.all (fun b => isPrimitiveLit b.init) then
        go (privs ++ bs.map (·.name)) rest
      else false
    | .constants _ bs :: rest =>
      if bs.all (fun b => isPrimitiveLit b.init) then
        go (privs ++ bs.map (·.name)) rest
      else false
    | _ => false
  go [] fn.body

mutual
/-- Whether confined closure binding `n` is only ever called directly (`n(...)`),
never escaping as a first-class value. -/
partial def closureExprEscapes (n : String) : Fragment.Expr → Bool
  | .var _ m => m == n
  | .lit .. => false
  | .call _ f args _ _ _ =>
    let onSelf := match unwrapCast f with | .var _ m => m == n | _ => false
    if onSelf then args.any (closureExprEscapes n)
    else closureExprEscapes n f || args.any (closureExprEscapes n)
  | .logical _ _ l r | .coalesce _ l r | .equality _ _ l r | .singletonTest _ _ _ _ l r
  | .write _ _ l r | .index _ _ l r | .elemAt _ l r | .arith _ _ l r | .inKeys _ l r
  | .comma _ l r | .optional _ _ l r | .withObject _ _ l r | .withValue _ l r _ _ =>
    closureExprEscapes n l || closureExprEscapes n r
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .cast _ _ e | .read _ _ e
  | .unary _ _ e => closureExprEscapes n e
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.any (closureExprEscapes n)
  | .indexWrite _ _ a b c | .elemWrite _ a b c | .ifBody _ a b c =>
    closureExprEscapes n a || closureExprEscapes n b || closureExprEscapes n c
  | .update _ _ t rhs _ => closureExprEscapes n t || (rhs.map (closureExprEscapes n)).getD false
  | .logicalAssign _ _ t rhs => closureExprEscapes n t || closureExprEscapes n rhs
  | .nullishAssign _ m _ rhs | .assign _ m _ rhs => m == n || closureExprEscapes n rhs
  | .objectAssign _ t srcs => closureExprEscapes n t || srcs.any (closureExprEscapes n)
  | .arrayAssign _ ts rest rhs =>
    closureExprEscapes n rhs ||
    ts.any (fun el => closureExprEscapes n el.target || (el.default_.map (closureExprEscapes n)).getD false) ||
    (rest.map fun r => closureExprEscapes n r.2.2.target || (r.2.2.default_.map (closureExprEscapes n)).getD false).getD false
  | .lambda _ _ _ params defaults _ _ _ _ _ _ body =>
    if params.any (fun p => p.1 == n) then false
    else defaults.any (fun d => closureExprEscapes n d.2) || closureExprEscapes n body
  | .ctor _ lam statics => closureExprEscapes n lam || statics.any (fun s => closureExprEscapes n s.2)
  | .construct _ f args _ _ | .invoke _ f args _ _ =>
    closureExprEscapes n f || args.any (closureExprEscapes n)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    closureExprEscapes n f || closureExprEscapes n r || args.any (closureExprEscapes n)
  | .applyWithReceiver _ f r list _ =>
    closureExprEscapes n f || closureExprEscapes n r || (list.map (closureExprEscapes n)).getD false
  | .block _ ss => closureStmtsEscape n ss

partial def closureStmtEscapes (n : String) : Fragment.Stmt → Bool
  | .ret _ e | .effect _ e | .throw _ e => closureExprEscapes n e
  | .constants _ bs | .mutables _ bs => bs.any (fun b => closureExprEscapes n b.init)
  | .destructure _ _ d init => closureExprEscapes n init || (d.map (closureExprEscapes n)).getD false
  | .ite _ c thn els => closureExprEscapes n c || closureStmtsEscape n thn || (els.map (closureStmtsEscape n)).getD false
  | .brk .. | .cont .. => false
  | .loop _ c body upd _ => closureExprEscapes n c || closureStmtsEscape n body || closureStmtsEscape n upd
  | .block _ _ ss => closureStmtsEscape n ss
  | .forOf _ bind _ _ iter body =>
    closureExprEscapes n iter || (if bind == n then false else closureStmtsEscape n body)
  | .tryStmt _ body handler fin =>
    closureStmtsEscape n body ||
    (handler.map fun (p, ss) => if p.map Prod.fst == some n then false else closureStmtsEscape n ss).getD false ||
    (fin.map (closureStmtsEscape n)).getD false
  | .closing _ c body => closureStmtsEscape n c || closureStmtsEscape n body

partial def closureStmtsEscape (n : String) : List Fragment.Stmt → Bool
  | [] => false
  | s :: rest =>
    if closureStmtEscapes n s then true
    else if (stmtBoundNames s).contains n then false
    else closureStmtsEscape n rest
end

/-! ### Whole-module classifier -/

/-- Classify every unexported, non-omitted module-level binding in `init` by
inspecting `init` and every function body in `fns`. Returns `[]` whenever
`hasAbsent = true` (an imported module with unlowered functions whose code
cannot be checked). -/
def classifyModule (init : List Fragment.Stmt) (fns : List Fragment.Fn)
    (omitted : List String) (exported : List String) (hasAbsent : Bool := false) :
    List ConfinedBinding :=
  if hasAbsent then [] else
  let shadowed := topLevelDeclaredNames init fns
  let fnBodies : List (List Fragment.Stmt) := fns.map fun fn =>
    -- Skip scanning bodies whose own parameter shadows `n` (handled per `n` below).
    fn.body
  let bodiesFor (n : String) : List (List Fragment.Stmt) :=
    fns.filterMap fun fn =>
      if fn.params.any (fun p => p.name == n) then none else some fn.body
  let isNeverReassigned (n : String) : Bool :=
    !stmtsAssign n init && !(bodiesFor n).any (stmtsAssign n)
  let classifyBinding (isConst : Bool) (b : Fragment.Binding) : Option ConfinedBinding :=
    let n := b.name
    if exported.contains n || omitted.contains n then none
    else if isConst || isNeverReassigned n then
      if isFreshRegexAlloc shadowed b.init then
        let escapes := regexStmtsEscape n init || (bodiesFor n).any (regexStmtsEscape n)
        if !escapes then some ⟨n, .regex⟩ else none
      else if isFreshContainerAlloc shadowed b.init then
        let scanInit := scanContainerStmts shadowed n init init
        let scanFns := (bodiesFor n).foldl (fun acc ss => acc.merge (scanContainerStmts shadowed n ss ss)) scanInit
        if scanFns.containerEscapes then
          if !isConst then some ⟨n, .cell⟩ else none
        else if !scanFns.anyLoadedMutated then
          if isFreshWeakMapAlloc shadowed b.init then none
          else some ⟨n, .container⟩
        else if !scanFns.nonFreshStore && !scanFns.anyLoadedEscapes && !scanFns.deepLoadedMutated then
          some ⟨n, .nestedContainer⟩
        else if !isConst then
          some ⟨n, .cell⟩
        else none
      else if (match unwrapCast b.init with
        | .call _ (.var _ fnName) _ _ _ _ =>
          fns.any fun fn => fn.name == fnName && isConfinedFactoryFn shadowed fn
        | _ => false) then
        let escapes := closureStmtsEscape n init || (bodiesFor n).any (closureStmtsEscape n)
        if !escapes then some ⟨n, .closure⟩ else if !isConst then some ⟨n, .cell⟩ else none
      else if !isConst then
        some ⟨n, .cell⟩
      else none
    else
      -- Reassigned unexported `let`: always a confined `.cell`; upgrades to `.lazyContainer`
      -- when initialized to primitive/fresh container, only assigned fresh containers or
      -- primitives, and never escapes.
      let initOk := isPrimitiveLit b.init || isFreshContainerAlloc shadowed b.init
      let hasContainer :=
        isFreshContainerAlloc shadowed b.init ||
        stmtsAssignTypedArray shadowed n init ||
        (bodiesFor n).any (stmtsAssignTypedArray shadowed n)
      if initOk && hasContainer && lazyLetStmtsOk shadowed n init && (bodiesFor n).all (lazyLetStmtsOk shadowed n) then
        some ⟨n, .lazyContainer⟩
      else
        some ⟨n, .cell⟩
  let raw := init.flatMap fun
    | .constants _ bs => bs.filterMap (classifyBinding true)
    | .mutables _ bs => bs.filterMap (classifyBinding false)
    | _ => []
  let _ := fnBodies
  raw

/-- Look up a binding's `ConfinedKind` in a module's confined bindings. -/
def lookupConfined (bs : List ConfinedBinding) (name : String) : Option ConfinedKind :=
  (bs.find? fun b => b.name == name).map (·.kind)

/-- Filter `bs` to the bindings whose names are mentioned by a unit's code. -/
def confinedIn (bs : List ConfinedBinding) (names : List String) : List ConfinedBinding :=
  bs.filter fun b => names.contains b.name

/-! ## Semantic entry invariants and framing theorems -/

/-- Module-confinement layout of a unit's entry slots `0 .. width - 1`. -/
structure EntryConfined where
  /-- Whether this unit relies on the global `ConfinedClosed` boundary invariant. -/
  active : Bool := false
  /-- Module ownership tag `o` for this unit's own module-confined bindings. -/
  owner : Option Nat := none
  /-- Entry slots holding module-owned `let` cells (`OwnConfined o W`). -/
  modCells : List Nat := []
  /-- Entry slots holding module-owned containers (`OwnConfined o W`). -/
  modOwned : List Nat := []
  /-- Entry slots holding module-owned arrays / typed arrays (`OwnConfinedArr o W h`). -/
  modOwnedArr : List Nat := []
  /-- Entry slots holding module-owned nested containers (`OwnConfined o W`). -/
  modNested : List Nat := []
  /-- Entry slots holding module-owned lazy containers (`OwnConfined o W`). -/
  modLazy : List Nat := []
  /-- Superset of entry slots `< width` that may directly reference confined locations. -/
  modHolders : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- Semantic satisfaction of `ec` at entry `(ρ, W, h)` of width `width`.
When `ec.active = false`, holds trivially (`True`). -/
def EntryConfined.Holds (ec : EntryConfined) (width : Nat) (ρ : Env) {n : Nat}
    (W : WorldT n) (h : Heap) : Prop :=
  ec.active = true →
    ConfinedClosed W h ∧
    (∀ i, i < width → i ∉ ec.modHolders → DirectNoConfined W (ρ i)) ∧
    (∀ o, ec.owner = some o →
      (∀ i ∈ ec.modCells, OwnConfined o W (ρ i)) ∧
      (∀ i ∈ ec.modOwned, OwnConfined o W (ρ i)) ∧
      (∀ i ∈ ec.modOwnedArr, OwnConfinedArr o W h (ρ i)) ∧
      (∀ i ∈ ec.modNested, OwnConfined o W (ρ i)) ∧
      (∀ i ∈ ec.modLazy, OwnConfined o W (ρ i)))

theorem EntryConfined.Holds.inactive {ec : EntryConfined} (hi : ec.active = false)
    {width : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} :
    ec.Holds width ρ W h := by
  intro hact; rw [hi] at hact; cases hact

theorem EntryConfined.Holds.trunc {ec : EntryConfined} {width : Nat} {ρ : Env}
    {k m : Nat} (hle : m ≤ k) {W : WorldT k} {h : Heap}
    (hh : ec.Holds width ρ W h) :
    ec.Holds width ρ (Verification.trunc m hle W) h := by
  intro hact
  obtain ⟨hcc, hpub, hown⟩ := hh hact
  refine ⟨?_, ?_, ?_⟩
  · intro loc hlt hnc v hv
    have hnc' : isConfined W loc = false := by rwa [isConfined_trunc] at hnc
    exact (DirectNoConfined.trunc hle).mpr (hcc loc hlt hnc' v hv)
  · intro i hi hnh
    exact (DirectNoConfined.trunc hle).mpr (hpub i hi hnh)
  · intro o ho
    obtain ⟨hc, hmo, hma, hmn, hml⟩ := hown o ho
    refine ⟨fun i hi => (OwnConfined.trunc hle).mpr (hc i hi),
            fun i hi => (OwnConfined.trunc hle).mpr (hmo i hi),
            fun i hi => ?_,
            fun i hi => (OwnConfined.trunc hle).mpr (hmn i hi),
            fun i hi => (OwnConfined.trunc hle).mpr (hml i hi)⟩
    obtain ⟨h1, h2⟩ := hma i hi
    refine ⟨(OwnConfined.trunc hle).mpr h1, fun l hl => ?_⟩
    simpa [roleAt_trunc] using h2 l hl

/-- Every concrete `Footprints.Region` rooted at a non-holder entry slot `x` is
disjoint from `isConfined W`. -/
theorem EntryConfined.Holds.public_region_disjoint {ec : EntryConfined} {width : Nat} {ρ : Env}
    {n : Nat} {W : WorldT n} {h : Heap} (hact : ec.active = true) (hh : ec.Holds width ρ W h)
    {x l : Nat} (hx : x < width) (hnh : x ∉ ec.modHolders)
    (r : Region) (hr : rootOf r = some x) (hmem : r.mem ρ h l = true) :
    isConfined W l = false := by
  obtain ⟨hcc, hpub, _⟩ := hh hact
  exact confined_region_disjoint hcc (hpub x hx hnh) r hr hmem

/-- Every declared-reach path (`AccPath`) rooted at a non-holder entry slot `x`
is disjoint from `isConfined W`. -/
theorem EntryConfined.Holds.public_reach_disjoint {ec : EntryConfined} {width : Nat} {ρ : Env}
    {n : Nat} {W : WorldT n} {h : Heap} (hact : ec.active = true) (hh : ec.Holds width ρ W h)
    {x l : Nat} (hx : x < width) (hnh : x ∉ ec.modHolders)
    (p : AccPath) (hre : AccPath.reaches h (ρ x) p l) :
    isConfined W l = false := by
  obtain ⟨hcc, hpub, _⟩ := hh hact
  exact confined_reach_disjoint hcc (hpub x hx hnh) hre

/-- Every location in an all-public world satisfies `DirectNoConfined` for any
`RefsOk` value. -/
theorem directNoConfined_of_all_public {k : Nat} {W : WorldT k}
    (hall : ∀ l r, roleAt W l = some r → r.owner = none) {v : Val} (hr : RefsOk W v) :
    DirectNoConfined W v := by
  refine ⟨fun key l hkl => ?_, fun s hs => ?_, fun ls l hse hmem => ?_⟩
  · cases v with
    | objAt fs c oid =>
      simp only [fieldsOf] at hkl
      have hrf : Ref.slot key l ∈ refs (.objAt fs c oid) := by
        have hmem : Ref.slot key l ∈ objRefs fs oid := by
          simp only [objRefs, List.mem_cons, List.mem_map]
          exact .inr ⟨(key, l), hkl, rfl⟩
        cases c <;> simp only [refs, List.mem_append] <;> first | exact hmem | exact .inl hmem
      have hok : SlotRole key (roleAt W l) := hr (.slot key l) hrf
      cases hrl : roleAt W l with
      | none => rw [hrl] at hok; exact False.elim hok
      | some r => exact ⟨r, rfl, hall l r hrl⟩
    | _ => simp [fieldsOf] at hkl
  · cases v with
    | objAt fs c oid =>
      cases c with
      | view s' f n =>
        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hs; subst hs
        have hrf : Ref.view s' f n (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view s' f n) oid) := by
          simp [refs]
        obtain ⟨_, buf, o, ho⟩ := hr _ hrf
        exact ⟨⟨.spine (.view f n buf), o⟩, ho, hall s' _ ho⟩
      | _ => simp [HeapKnowledge.descriptorSpine] at hs
    | _ => simp [HeapKnowledge.descriptorSpine] at hs
  · have hrf : Ref.elem l ∈ refs v := by
      cases v with
      | arr ls' =>
        simp only [spineEntries, Option.some.injEq] at hse; subst hse
        simp only [refs, spineRefs]
        exact List.mem_filterMap.mpr ⟨some l, hmem, rfl⟩
      | viewSpine f buf cs =>
        simp only [spineEntries, Option.some.injEq] at hse; subst hse
        simp only [List.mem_map, Option.some.injEq, exists_eq_right] at hmem
        simp only [refs, List.mem_cons, List.mem_map]
        exact .inr ⟨l, hmem, rfl⟩
      | _ => simp [spineEntries] at hse
    obtain ⟨o, ho⟩ := hr _ hrf
    exact ⟨⟨.elem, o⟩, ho, hall l _ ho⟩

/-- In an all-public world (`∀ l r, roleAt W l = some r → r.owner = none`),
`ConfinedClosed W h` follows directly from `Shaped W h`. -/
theorem confinedClosed_of_all_public {k : Nat} {W : WorldT k} {h : Heap}
    (hall : ∀ l r, roleAt W l = some r → r.owner = none) (hsh : Shaped W h)
    (hlen : h.length = (entries W).length) : ConfinedClosed W h := by
  intro m hm _ v hv
  obtain ⟨r, hr⟩ := roleAt_some (show m < (entries W).length by omega)
  obtain ⟨u, hu, _, href⟩ := hsh m r hr
  rw [hv] at hu; cases hu
  exact directNoConfined_of_all_public hall href

/-- On an all-public world, a public-only `EntryConfined` (no confined module
slots) holds automatically from `HeapOk` and `RootsOk`. -/
theorem EntryConfined.Holds.of_all_public {width : Nat} {ρ : Env} {n : Nat}
    {W : WorldT n} {h : Heap}
    (hall : ∀ l r, roleAt W l = some r → r.owner = none)
    (hh : HeapOk n W h) (hroots : RootsOk W ρ) :
    ({ active := true : EntryConfined }).Holds width ρ W h := by
  intro _
  refine ⟨confinedClosed_of_all_public hall hh.2 (by simpa using hh.1.1),
          fun i _ _ => directNoConfined_of_all_public hall (hroots i),
          fun _ ho => by cases ho⟩

/-- Writing to any field of an `OwnConfined o` object preserves `ConfinedClosed`
and keeps every old public location unchanged. -/
theorem OwnConfined.field_write_preserves {k o : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {obj : Val} (hown : OwnConfined o W obj)
    {key : PropKey} {l : Nat} (hkl : (key, l) ∈ fieldsOf obj) (v : Val) :
    ConfinedClosed W (h.set l v) ∧
    (∀ m < h.length, isConfined W m = false → (h.set l v)[m]? = h[m]?) := by
  obtain ⟨r, hr, ho⟩ := hown.1 key l hkl
  have hcf : isConfined W l = true := by simp [isConfined, hr, ho]
  refine ⟨hc.set_confined hcf v, fun m _ hnc => ?_⟩
  have hne : m ≠ l := fun heq => by subst heq; rw [hcf] at hnc; cases hnc
  exact List.getElem?_set_ne (Ne.symm hne)

/-- Writing to any element cell listed by an `OwnConfinedArr o` array's spines
preserves `ConfinedClosed` and keeps every old public location unchanged. -/
theorem OwnConfinedArr.elem_write_preserves {k o : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {arr : Val} (hown : OwnConfinedArr o W h arr)
    {l : Nat} (hl : some l ∈ spineCells h arr) (v : Val) :
    ConfinedClosed W (h.set l v) ∧
    (∀ m < h.length, isConfined W m = false → (h.set l v)[m]? = h[m]?) := by
  obtain ⟨r, hr, ho⟩ := hown.2 l hl
  have hcf : isConfined W l = true := by simp [isConfined, hr, ho]
  refine ⟨hc.set_confined hcf v, fun m _ hnc => ?_⟩
  have hne : m ≠ l := fun heq => by subst heq; rw [hcf] at hnc; cases hnc
  exact List.getElem?_set_ne (Ne.symm hne)

/-- **Framing via `Confinement.FrameSpec.outside` for `@state`-only transitions**:
under `ConfinedClosed W h` and `DirectNoConfined` on all slots `< width` outside
`holders`, any transition preserving every old public location
(`isConfined W l = false`) supports `FrameSpec.outside width holders`, letting
the existing `SinglePass` framing machinery keep every index fact, cell fact,
and read link rooted at those slots across `@state`-only calls. -/
theorem frameSpec_outside_of_keep_public {k : Nat} {W : WorldT k} {h h' : Heap} {ρ : Env}
    {width : Nat} {holders : List Nat}
    (hcc : ConfinedClosed W h)
    (hhl : ∀ y, y < width → y ∉ holders → DirectNoConfined W (ρ y))
    (hkeep : ∀ l < h.length, isConfined W l = false → h'[l]? = h[l]?) :
    (Confinement.FrameSpec.outside width holders).Supported ρ h h' := by
  intro _ T hT e he l v hmem hv
  have hout := List.all_eq_true.mp hT e he
  have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
  have hroot : ∃ x, x < width ∧ x ∉ holders ∧ rootOf e.1 = some x := by
    have toNotMem : ∀ x, (x < width && !holders.contains x) = true → x < width ∧ x ∉ holders := fun x hx => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx
      exact ⟨hx.1, fun hm => by rw [List.contains_iff_mem.mpr hm] at hx; cases hx.2⟩
    cases hr : e.1 with
    | field x _ | path x _ _ | spine x _ | cells x | pathCells x _ | elemSpines x _ =>
      rw [hr] at hout
      obtain ⟨hx, hnh⟩ := toNotMem x hout
      exact ⟨x, hx, hnh, rfl⟩
    | fields _ | pathFields _ _ | viewBuffer _ _ | cls _ | all | allFields =>
      rw [hr] at hout; cases hout
  obtain ⟨x, hx, hnh, hrx⟩ := hroot
  have hnc := confined_region_disjoint hcc (hhl x hx hnh) e.1 hrx hmem
  exact ⟨v, (hkeep l hlt hnc).trans hv, Change.Holds.refl _ _ _⟩

end Verification.ModuleConfinement
