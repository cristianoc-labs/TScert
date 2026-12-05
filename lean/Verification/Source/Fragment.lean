-- ResolutionWire.lean reads resolution slots on the wire; without it the fragment cannot represent a resolution-qualified binder.
module

public import Verification.Source.ResolutionWire
meta import Verification.Source.ResolutionWire
public import Verification.Source.EffectJson
meta import Verification.Source.EffectJson
public import Verification.Types.Claim
meta import Verification.Types.Claim

@[expose] public section

/-! # The fragment language

The subset of TypeScript this pipeline accepts, as an abstract syntax tree:
functions, statements, expressions and type parameters. The tree is declared on
the producer side in `tools/fragment.mts` and written by `tools/fragment-parse.mts`;
the decoders here read that JSON, so the two files describe one language.

Raw claims travel alongside the tree. Types remain JSON until consumed, so
unsupported unused claims do not become invented types; `FragmentTypes`
translates the ones consumed. -/
namespace Verification.Fragment
open Lean

/-- Whether a source key is one the model's representation of keys moves
(`escapedSpelling`): an array's spine, an object's prototype and a class's
prototype object's own key (`classKeyOf`) live under keys no source property
may name, the spine's `[]` and every name in double brackets, and a key
beginning with the escape `[!` is where the representation puts a key so
spelled. A source key is refused where its representation (`escapeKey`) is
not itself, so that a key the source spells and the same key computed at run
time (`propertyKey`) are one. -/
def reservedSourceKey (s : String) : Bool := escapedSpelling s.toList

/-- The key class `C`'s prototype object owns and no other object does:
`x instanceof C` looks for it along `x`'s prototype chain. -/
def classKeyOf (cls : String) : String := "[[" ++ cls ++ ".prototype]]"

/-- The module binding holding class `C`'s prototype object. -/
def prototypeBindingOf (cls : String) : String := cls ++ ".[[prototype]]"

/-- Class `C`'s own binding of its name, which its instance members read: the
class value, a module value of the initialization unit at the class's
construct signature (`SourceClaimJson`, the module values). -/
def selfBindingOf (cls : String) : String := cls ++ ".[[self]]"

#guard reservedSourceKey (classKeyOf "C") && reservedSourceKey "[[proto]]" && reservedSourceKey "[]" &&
  reservedSourceKey "[!x" && !reservedSourceKey "[x" && !reservedSourceKey "a" &&
  reservedSourceKey "[[host]]"

/-- A key the source spells: any but a reserved one. -/
def protoKeyName : String := "[[proto]]"

#guard PropKey.str protoKeyName == CallArguments.protoField

def sourceKey (s : String) : Except String String :=
  if reservedSourceKey s then throw s!"'{s}' is internal to the model, not a source property"
  else pure s

/-- The string keys a function owns or inherits from `Function.prototype`
that no other built-in prototype holds: node's `Object.getOwnPropertyNames`
of `Function.prototype` and of a function, less `length`, which an array owns
too, and `constructor` and `toString`, which `Object.prototype` holds
(`inKeyRefusal`). An object of the fragment that is no function owns one of
them only as a field the model keeps, or inherits it from a class's prototype
object, which the model's chain holds, or, an error, inherits `name` from
`Error.prototype`, which the model states on the error's link. A value a unit
receives meets the caller contract on its inherited keys. -/
def functionKeys : List String := ["name", "prototype", "apply", "bind", "call", "arguments", "caller"]

/-- The keys `%TypedArray%.prototype` holds beside those `inKeyRefusal`
refuses on every object: a typed array inherits them, and the model's view
owns none. -/
def typedArrayKeys : List String :=
  ["buffer", "byteLength", "byteOffset", "set", "subarray", "BYTES_PER_ELEMENT"]

/-- `key in o` looks the key up along `o`'s prototype chain; the model's test
(`Tag.hasKey`) asks whether the object owns it. The two agree for a key none
of the built-in prototypes an object of the fragment inherits from holds, and
that no own key of the built-in making the model leaves out names: an array's
`length` and indices, a function's `length`, `name` and `prototype`. The
names are node's (`Object.getOwnPropertyNames` of `Object.prototype`,
`Array.prototype` and `Function.prototype`), a trusted list: a builtins whose
prototypes hold another string key would answer `true` where the model
answers `false`. A key the model reserves for itself is refused too. A key a
function owns or inherits (`functionKeys`) is refused where the operand may
be a function, which the lowering decides from the operand's type
(`inOperand`). -/
def inKeyRefusal (key : String) : Option String :=
  let objectKeys := objectProtoKeys
  let arrayKeys := ["length", "at", "concat", "copyWithin", "fill", "find", "findIndex", "findLast",
    "findLastIndex", "lastIndexOf", "pop", "push", "reverse", "shift", "unshift", "slice", "sort",
    "splice", "includes", "indexOf", "join", "keys", "entries", "values", "forEach", "filter", "flat",
    "flatMap", "map", "every", "some", "reduce", "reduceRight", "toReversed", "toSorted",
    "toSpliced", "with"]
  -- A regular expression owns `lastIndex` and inherits the rest from
  -- `RegExp.prototype`; the model's regex states methods and no property.
  let regexpKeys := ["lastIndex", "source", "flags", "global", "ignoreCase", "multiline", "sticky",
    "unicode", "unicodeSets", "dotAll", "hasIndices", "exec", "test", "compile"]
  if reservedSourceKey key then some "the model reserves this key"
  else if regexpKeys.contains key then
    some "a regular expression owns it or inherits it from RegExp.prototype"
  else if objectKeys.contains key then some "every object inherits it from Object.prototype"
  else if arrayKeys.contains key then some "an array owns it or inherits it from Array.prototype"
  else if !key.isEmpty && key.all Char.isDigit && (key == "0" || key.front != '0') then
    some "an array index names an element, which the model keeps in the array's spine"
  else none

/-- A unary numeric operator: `-e`, `+e` and `~e`; and `typeof e`, the string
naming the operand's shape. -/
inductive UnaryOp where
  | neg | plus | bitNot | typeof
  deriving Repr, DecidableEq

/-- A family guard's audited behaviour on `undefined`, outside its domain
(HOST-FAMILIES.md, "Undefined arguments"): `unadmitted`, an argument the
domain obligation refuses; `throws`, a `TypeError` before any other step;
`answersFalse`, `false` with no other step. -/
inductive GuardUndefined where
  | unadmitted | «throws» | answersFalse
  deriving Repr, DecidableEq, Inhabited

/-- The test a logical assignment makes on the target's current value. -/
inductive LogicalOp where
  | nullish | orElse | andAlso
  deriving Repr, DecidableEq

/-- One element of an array assignment: position `index` is written to
`target`, a mutable local (`var`) or a field (`read`, `index`), with a
default when the read is undefined. -/
structure ArrayElem (Expr : Type) where
  index : Nat
  target : Expr
  default_ : Option Expr

/-- What a pattern binds at one place: a name, or a nested pattern over the
value found there. An object pattern reads its fields in order; an array
pattern reads its positions in order, a hole being a position no element
names, and its rest, at the position after its elements, collects the
positions from there on into a fresh array: by reads where it is not a
`slice`, and by a call of `%RestFrom:k%` (`restFromName`) where it is one.
An element's default replaces a read that is `undefined`. -/
inductive Pattern (Expr : Type) where
  | name (name : String) (namePos : Span)
  /-- An object pattern: its properties, then, with `rest`, the fresh object
  holding the source's other own enumerable properties, bound where its span
  is claimed. -/
  | object (pos : Span) (props : List (String × Pattern Expr × Option Expr))
      (rest : Option (Span × Pattern Expr))
  | array (pos : Span) (elems : List (Nat × Pattern Expr × Option Expr))
      (rest : Option (Nat × Span × Bool × Pattern Expr))

/-- The names a pattern binds, in the order it binds them. -/
partial def Pattern.names {Expr : Type} : Pattern Expr → List String
  | .name n _ => [n]
  | .object _ props rest => props.flatMap (fun (_, t, _) => t.names) ++
      ((rest.map fun (_, t) => t.names).getD [])
  | .array _ elems rest => elems.flatMap (fun (_, t, _) => t.names) ++
      ((rest.map fun (_, _, _, t) => t.names).getD [])

/-- Where a pattern stands in the source: a name's span, or the whole pattern's. -/
def Pattern.span {Expr : Type} : Pattern Expr → Span
  | .name _ p | .object p _ _ | .array p _ _ => p

/-- A pattern's defaults, in evaluation order. -/
partial def Pattern.defaults {Expr : Type} : Pattern Expr → List Expr
  | .name .. => []
  | .object _ props rest => props.flatMap (fun (_, t, d) => d.toList ++ t.defaults) ++
      ((rest.map fun (_, t) => t.defaults).getD [])
  | .array _ elems rest => elems.flatMap (fun (_, t, d) => d.toList ++ t.defaults) ++
      ((rest.map fun (_, _, _, t) => t.defaults).getD [])

/-- The intrinsic a slice rest after `k` positions calls (`intrinsics.mts`):
`<T>(xs: readonly [unknown?, …, ...T[]]) => T[]`, `k` optional positions, a
fresh array of `xs`'s elements from `k` to its current length, trusted. -/
def restFromName (k : Nat) : String := s!"%RestFrom:{k}%"

/-- A pattern's slice rests, each a call of its `%RestFrom:k%`: the rest's
span, which is the call's, and `k`. -/
partial def Pattern.slices {Expr : Type} : Pattern Expr → List (Span × Nat)
  | .name .. => []
  | .object _ props rest => props.flatMap (fun (_, t, _) => t.slices) ++
      ((rest.map fun (_, t) => t.slices).getD [])
  | .array _ elems rest => elems.flatMap (fun (_, t, _) => t.slices) ++
      ((rest.map fun (k, p, slice, t) => (if slice then [(p, k)] else []) ++ t.slices).getD [])

/-- The calls of the intrinsics slice rests make, as `Expr.callees` lists a
call: the call at the rest's span, the intrinsic read at its `...`. -/
def sliceCallees (slices : List (Span × Nat)) : List (Span × Span × String × List Json) :=
  slices.map fun (p, k) => (p, (p.1, p.1 + "...".length), restFromName k, [])

/-- A lexically scoped rigid binder. Bounds may mention outer or preceding
binders; the source decoder that consumes the expression checks that scope. -/
structure TypeParam where
  name : String
  bound : Option Json
  resolution : Option ResolutionWire.Slots

def decodeTypeParam (j : Json) : Except String TypeParam := do
  fieldsExactly j ["name", "bound", "resolution"]
  let name ← jStr (← jField j "name")
  if name.isEmpty then throw "empty type-parameter name"
  let b ← jField j "bound"
  let r ← jField j "resolution"
  let resolution ← if r == .null then pure none else some <$> fromJson? r
  ResolutionWire.validateOwnership [(name, resolution)]
  return ⟨name, if b == Json.null then none else some b, resolution⟩

def decodeTypeParams (raw : List Json) : Except String (List TypeParam) := do
  let parameters ← raw.mapM decodeTypeParam
  ResolutionWire.validateOwnership (parameters.map fun p => (p.name, p.resolution))
  return parameters

/-- A user-defined guard's promise (`x is T`, `asserts x is T`), written in
its result annotation: the actual it is about, by position among a call's
actuals, whether it is an assertion function's, and `T`'s annotation. -/
structure Guard where
  param : Nat
  asserts : Bool
  type : Json

/-- The property key a string or number literal type converts to. -/
def computedKey (literal : Json) : Except String String := do
  fieldsExactly literal ["k", "name", "text", "span"]
  if (← jStr (← jField literal "k")) != "literal" then throw "a computed key is checked at a literal"
  let text ← jStr (← jField literal "text")
  match ← jStr (← jField literal "name") with
  | "string" => return text
  | "number" => return numberToString (← numBits text)
  | _ => throw "a computed key is checked at a string or number literal"

/-- A call-site local effect region keyed by lexical root binding name (resolved
to a CFG slot during lowering). -/
inductive LocalEffectRegion where
  | all
  | allFields
  | modState
  | fields
  | cls (sel : Footprints.Selector)
  | path (root : String) (fields : List String) (key : PropKey)
  | pathFields (root : String) (fields : List String)
  | pathCells (root : String) (fields : List String)
  | reach (root : String) (acc : List CallEffects.AccPath)
  deriving Repr, DecidableEq

/-- A call-site closed effect literal over lexical root binding names. -/
structure LocalEffectSpec where
  entries : List (LocalEffectRegion × Footprints.Change)
  «else» : Footprints.Change
  deriving Repr, DecidableEq

/-- One explicit effect argument at a call site (`closed`, `var`, or `join`). -/
inductive EffectArg where
  | closed (spec : LocalEffectSpec)
  | var (name : String)
  | join (name : String) (extra : LocalEffectSpec)
  deriving Repr, DecidableEq

/-- One bounded effect parameter `E extends AtMost<P>` on a function declaration. -/
structure EffectParam where
  name : String
  bound : CallEffects.EffectSpec
  deriving Repr, DecidableEq

/-- One bounded callback parameter on a function declaration (`param` is the
0-based argument index, `effectVar` indexes `effectParams`). -/
structure PolyCallback where
  param : Nat
  effectVar : Nat
  deriving Repr, DecidableEq

/-- One `@callbackRequires` precondition on a bounded callback parameter (`param`
is the 0-based argument index, `arity` is its callback arity, and `facts` are
the elaborated index facts at positions `1..arity` and `1 + arity + m`). -/
structure CallbackRequires where
  param : Nat
  arity : Nat
  facts : List HeapKnowledge.IndexFact
  deriving Repr, DecidableEq

mutual
inductive Expr where
  | var (pos : Span) (name : String)
  | lit (pos : Span) (v : Claim.Val)
  | logical (pos : Span) (andOp : Bool) (left right : Expr)
  | coalesce (pos : Span) (left right : Expr)
  /-- An optional chain, `r?.b`, `r?.[k]`, `r?.(a)` and what follows them in
  the chain: the receiver once; `undefined` when it is null or undefined,
  else `body`, in which the variable `chainName` (spelled at `mark`, the
  `?.` token) is the receiver's value. -/
  | optional (pos mark : Span) (receiver body : Expr)
  /-- `o.m?.(a)`'s object: `object` once, then `body`, in which the variable
  `objectName` (first spelled at `mark`, the method's name) is its value, the
  call's receiver. -/
  | withObject (pos mark : Span) (object body : Expr)
  | shapeTest (pos : Span) (tag : Tag) (equal : Bool) (e : Expr)
  /-- A family guard's call (HOST-FAMILIES.md, "A guard on any argument"):
  the operand, evaluated once, at one more obligation, its guard's domain, then the test of
  its value, or of its field `field`, against each tag of the set in turn,
  `true` where one holds (`PromiseCalls.memberOn`). The field is read once.
  `onUndefined` is the guard's audited behaviour on `undefined`. -/
  | tagMember (pos : Span) (domain : Json) (field : Option PropKey) (tags : List Tag)
      (onUndefined : GuardUndefined) (e : Expr)
  /-- Strict equality awaiting a checked singleton operand from source claims. -/
  | equality (pos : Span) (equal : Bool) (left right : Expr)
  | singletonTest (pos : Span) (tag : Tag) (equal testLeft : Bool) (left right : Expr)
  | not (pos : Span) (e : Expr)
  /-- `e as T`, `e satisfies T`, `e!` or `e as const`: the operand's value. An
  annotation is an obligation the operand must meet, never a fact about it. -/
  | cast (pos : Span) (annot : Option Json) (e : Expr)
  /-- An object literal: one named field per initializer, in source order. A
  key is a string, or the symbol a `unique symbol` constant names
  (`[Symbol.iterator]`). -/
  | alloc (pos : Span) (names : List PropKey) (es : List Expr)
  /-- An object literal with spreads of values, in source order: a named
  field (`some k`) or a spread (`none`), each part evaluated where written and
  a spread's operand copied as soon as it is evaluated (SOURCE-MODEL.md, "Object
  literals"). -/
  | build (pos : Span) (names : List (Option String)) (es : List Expr)
  /-- A named read: a string key, or, for `e[k]` with `k` a `unique symbol`
  constant, that symbol's key. -/
  | read (pos : Span) (field : PropKey) (e : Expr)
  /-- A named write, keyed as a named read is. -/
  | write (pos : Span) (field : PropKey) (receiver rhs : Expr)
  /-- `e[key]`: the receiver, then the key, then the read of the field the
  key's claimed type names. The decoder leaves the field unresolved; the
  lowering fills it from the key's claim, a string singleton, and the key's
  expression obligation must establish it. -/
  | index (pos : Span) (field : Option String) (e key : Expr)
  | indexWrite (pos : Span) (field : Option String) (receiver key rhs : Expr)
  /-- An array literal: one element per initializer, in source order.
  `spreads` are the positions of the elements written with `...`, in
  order: each stands for the elements of its operand's spine, read where it
  is written. -/
  | arrayLit (pos : Span) (elems : List Expr) (spreads : List Nat)
  /-- `[a, b = d, ...r] = rhs`: the right side once, then, for each target
  in turn, its reference (a field's receiver, then its key), then its
  position of the spine, or its default when that read is undefined, written
  to the reference; the rest's target takes the fresh array of the positions
  after them, claimed at the rest's span; the value is the right side. -/
  | arrayAssign (pos : Span) (targets : List (ArrayElem Expr)) (rest : Option (Span × Bool × ArrayElem Expr))
      (rhs : Expr)
  /-- `e[key]` with a numeric key: an element read of the array's spine, and
  its assignment; resolved from `index` and `indexWrite` by the key's claim. -/
  | elemAt (pos : Span) (e key : Expr)
  | elemWrite (pos : Span) (receiver key rhs : Expr)
  /-- A binary operator on primitive operands, left operand first:
  arithmetic, `**`, a relational comparison, or `+` concatenating strings. A
  template literal is the concatenation of its parts, in order, starting from
  its first string. -/
  | arith (pos : Span) (op : Arith) (l r : Expr)
  /-- `key in e` with a key that is not a string literal: the key, then the
  operand, then the test of the key the key's claim names, one of a union of
  string singletons (`hasKey`). A string literal key is a `shapeTest`. -/
  | inKeys (pos : Span) (key e : Expr)
  /-- `left, right`: the left operand for its effects, its value discarded,
  then the right operand's value. `void e` is `e, undefined`. -/
  | comma (pos : Span) (left right : Expr)
  /-- A unary numeric operator on its operand's value. -/
  | unary (pos : Span) (op : UnaryOp) (e : Expr)
  /-- `target op= rhs`, or an increment when `rhs` is absent: the target's
  parts once, its value read, the right side, the operation, the write back.
  `post` makes the old value the expression's value. -/
  | update (pos : Span) (op : Arith) (target : Expr) (rhs : Option Expr) (post : Bool)
  /-- `target ??= rhs`, `||=` or `&&=`: the target's parts once, its value
  read, the test on it, and the right side written only on the writing arm.
  The Boolean forms need a Boolean target: truthiness is only that. -/
  | logicalAssign (pos : Span) (op : LogicalOp) (target rhs : Expr)
  /-- Read a local once; assign and return the RHS only when nullish. -/
  | nullishAssign (pos : Span) (name : String) (namePos : Span) (rhs : Expr)
  /-- Assignment to a mutable local, which is an expression: it yields the
  value written, where the calculus's write yields null. -/
  | assign (pos : Span) (name : String) (namePos : Span) (rhs : Expr)
  | withValue (pos : Span) (fn initial : Expr) (functionType bagType : Json)
  /-- `Object.assign(target, ...sources)` other than the callable form: the
  target, then each source, copied onto the target when it is evaluated; the
  value is the target. -/
  | objectAssign (pos : Span) (target : Expr) (sources : List Expr)
  /-- `params` are what the body reads. `defaults` names the positions a call
  may omit and the expression that replaces the `undefined` bound there; the
  advertised domain at such a position is the parameter's type with
  `undefined`. `receiver` is none for an arrow, whose `this` is a capture; an
  ordinary function binds the receiver of each call as `this`, at the
  annotation given here, by its code's kind: `sloppy` for sloppy code that
  reads `this`, whose call converts a receiver that is not an object, and
  `call` for any other (`Invoke`). `stated` is the effect its result
  annotation states (`Modifies<P, T>`), which some signature its code is
  checked at must cover over the annotation's whole domain (`lambdaSetup`).
  `async` is the definition's completion kind, its own `async` modifier: an
  async call returns a promise its body's throw rejects, so its effects are
  certified at `top` (`asyncEffects`). -/
  | lambda (pos : Span) (receiver : Option (Json × Invoke)) (typeParams : List TypeParam)
      (params : List (String × Json)) (defaults : List (Nat × Expr)) (rest : Bool)
      (result : Option Json) (guard : Option Guard) (stated : Option EffectJson.StatedEffect) (async : Bool) («requires» : List HeapKnowledge.IndexFact) (body : Expr)
  /-- A class value: its constructor `lambda` as construct-only code, and its
  static fields, each the binding its initializer bound, in member order. -/
  | ctor (pos : Span) (lam : Expr) (statics : List (PropKey × Expr))
  /-- `new callee(args)`: the callee, then the actuals, then its construct code.
  `spreads` marks tuple operands expanded at their required positions.
  `typeArgs` are the explicit type arguments written on it, empty where none
  are: the call's claimed instance must agree with them. -/
  | construct (pos : Span) (callee : Expr) (args : List Expr) (spreads : List Nat) (typeArgs : List Json)
  | bindWithReceiver (pos : Span) (callee receiver : Expr) (args : List Expr)
  | callWithReceiver (pos : Span) (callee receiver : Expr) (args : List Expr)
  /-- `f.apply(r, list)`: the target, the receiver and the list are saved,
  then the list's length and each index are read in order, before the call. No
  list, or a null or undefined one, gives no actuals when `requiredList` is false.
  Reflect.apply requires an array list and sets the field true. -/
  | applyWithReceiver (pos : Span) (callee receiver : Expr) (list : Option Expr) (requiredList : Bool)
  /-- `spreads` are the positions of the arguments written with `...`, in
  increasing order: each stands for the elements of its operand, read where it
  is written. `typeArgs` are the explicit type arguments written on the call,
  empty where none are: the call's claimed instance must agree with them. -/
  | call (pos : Span) (callee : Expr) (args : List Expr) (spreads : List Nat)
      (typeArgs : List Json) (effectArgs : List EffectArg := [])
  /-- A call through a property reference, `o.m(a)`: `callee` is the `read`
  (or `index`) of the method; its object is the receiver. The object is saved,
  the method read and saved, the actuals evaluated, then the saved method is
  invoked with the saved object. `typeArgs` are the explicit type arguments
  written on the call, empty where none are: they instantiate the method's
  leading binders, and the call's claimed instance must agree with them. -/
  | invoke (pos : Span) (callee : Expr) (args : List Expr) (spreads : List Nat)
      (typeArgs : List Json)
  /-- A source ternary, `cond ? thn : els`: its own expression claim supplies
  its result. -/
  | ifBody (pos : Span) (cond thn els : Expr)
  /-- A closure body written as statements, the body of a function: its
  parameters written as patterns or with defaults are destructured by its
  first statements, and a body that can complete returns `undefined` at its
  closing brace. Only a lambda's body is one. -/
  | block (pos : Span) (body : List Stmt)

/-- One declarator of a `const` or `let`. -/
structure Binding where
  name : String
  namePos : Span
  annot : Option Json
  init : Expr
  /-- An early binding (SOURCE-ELABORATION.md, "Lexical bindings before
  initialization"): a cell allocated where its statement list is entered,
  every mention a checked access. -/
  early : Bool := false

inductive Stmt where
  | ret (pos : Span) (e : Expr)
  /-- Immutable bindings, left to right, each initializer seeing the earlier
  ones. The statement is the entry; no cut separates its declarators. -/
  | constants (pos : Span) (bindings : List Binding)
  /-- Mutable locals, one private cell each. A binding's annotation is the
  storage contract every assignment is checked against; absent, the producer
  supplies one. What the initializer happens to produce is not what the
  binding may later hold. -/
  | mutables (pos : Span) (bindings : List Binding)
  /-- A pattern on a `const`, `const target = init`: the initializer once,
  then the target binds it, its default (a parameter's) replacing it where it
  is `undefined`. The parser also writes a parameter pattern or default as
  one, over the parameter's hidden name. -/
  | destructure (pos : Span) (target : Pattern Expr) (default_ : Option Expr) (init : Expr)
  | ite (pos : Span) (cond : Expr) (thn : List Stmt) (els : Option (List Stmt))
  /-- `break`: to the end of the nearest enclosing loop, or with a label, of
  the enclosing block of that label. -/
  | brk (pos : Span) (label : Option String)
  | cont (pos : Span)
  /-- `while (cond) body`, and the loop of `for (…; cond; update) body`: the
  end of the body and every `continue` targeting the loop run `update`, then
  return to the head. A `while` has none. Its invariant (ARITHMETIC.md,
  "Loop invariants") is index facts at positions, the `i`-th position the
  `i`-th name's binding at the head; none where the loop states none. -/
  | loop (pos : Span) (cond : Expr) (body : List Stmt) (update : List Stmt)
      (invariant : List String × List HeapKnowledge.IndexFact)
  /-- `{ body }`: its statements in a lexical scope of their own, and no entry
  of their own: the first statement's is the block's. A labeled block is where
  a `break` of its label goes: a lowered `switch` is made of them. -/
  | block (pos : Span) (label : Option String) (body : List Stmt)
  /-- `for (const name of iterable) body`: the iterable once, then the
  iteration intrinsic `iterate` (one of `iterateNames`, or a union's iteration
  of several (`isUnionIteration`), which the parser picks
  by the iterable's type) steps its iterator, binding each element to `name`
  for one run of the body. -/
  | forOf (pos : Span) (name : String) (namePos : Span) (iterate : String) (iterable : Expr)
      (body : List Stmt)
  | effect (pos : Span) (e : Expr)
  /-- `throw e`: `e`, then a throw of its value, which leaves the function
  unless an enclosing `try` catches it. -/
  | throw (pos : Span) (e : Expr)
  /-- `try { body } catch (param) { handler } finally { finalizer }`. A throw
  in the body goes to the handler, which binds the thrown value to `param`
  (`unknown`), when there is one; the finalizer runs on every way out of the
  body and the handler, a normal completion, a `return` or a throw, and then
  that way out resumes, unless the finalizer itself leaves. -/
  | tryStmt (pos : Span) (body : List Stmt)
      (handler : Option (Option (String × Span) × List Stmt)) (finalizer : Option (List Stmt))
  /-- The body of a `for...of` loop over an iterable the program defines, the
  last statement of its loop (the parser's lowering of the iterator
  protocol): `close`, IteratorClose, runs where `body` is left otherwise than
  by completing or by a `continue` of the loop: before a `break` of the loop
  leaves it, before a `return` returns, and, its own throws discarded, before
  a throw out of `body` resumes. -/
  | closing (pos : Span) (close : List Stmt) (body : List Stmt)
end

/-- The intrinsic a checked access of an early binding calls where the
binding is uninitialized (`intrinsics.mts`, SOURCE-ELABORATION.md, "Lexical
bindings before initialization"): `() => never`, throwing a fresh
`ReferenceError`. -/
def throwUninitializedName : String := "%ThrowUninitialized%"

/-- The intrinsic a `for...of` over an array steps (`intrinsics.mts`):
`<T>(xs: readonly T[]) => () => { readonly value: T } | null`, trusted. -/
def iterateName : String := "%Iterate%"

/-- The iteration intrinsics, one per kind of host iterable (`intrinsics.mts`):
an array's, a string's (by code point), a `Set`'s, a `Map`'s, a host
collection iterator's, a native regex's match iterator, an `Intl.Segments`'
segment iterator, and the entries a `for...in` over a dictionary visits.
Each is `() => { readonly value: E } | null` of the iterable at its
signature; none has a `return`, so an early exit calls nothing. A loop names
one of them and no other value. -/
def iterateNames : List String :=
  [iterateName, "%Iterate:string%", "%Iterate:Set%", "%Iterate:Map%", "%Iterate:Iterator%",
    "%Iterate:RegExpString%", "%Iterate:Segments%", "%Iterate:ForIn%"]

/-- The iteration of a union of host kinds (`unionIterationName` in
`intrinsics.mts`): two or more of the host kinds' intrinsics, `%Iterate:ForIn%`
aside, joined by `|`, a trusted value stepping whichever kind the iterable
is as that kind's intrinsic does. -/
def isUnionIteration (iterate : String) : Bool :=
  let parts := iterate.splitOn "|"
  parts.length > 1 && parts.all (fun p => iterateNames.contains p && p != "%Iterate:ForIn%")

/-- The name an optional chain's body reads its saved receiver by: no source
identifier is spelled so. -/
def chainName : String := "?."

/-- The name an optional method call's body reads its saved object by: no
source identifier is spelled so. -/
def objectName : String := "?.object"

mutual
/-- Lexical dependencies, including deferred bodies. Exhaustive so a new
executable source form cannot bypass parameter-initialization checks. -/
partial def Expr.freeNames : Expr → List String
  | .var _ n => [n]
  | .lit .. => []
  | .lambda _ receiver _ ps ds _ _ _ _ _ _ b =>
    -- An ordinary function binds its own `this`; an arrow captures it.
    ((ds.flatMap fun d => d.2.freeNames) ++ b.freeNames).filter
      (fun n => !(ps.map Prod.fst).contains n && (receiver.isNone || n != "this"))
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .unary _ _ e | .cast _ _ e | .read _ _ e => e.freeNames
  | .ctor _ e fs => e.freeNames ++ fs.flatMap (·.2.freeNames)
  | .construct _ f args _ _ => f.freeNames ++ args.flatMap Expr.freeNames
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.flatMap Expr.freeNames
  | .logical _ _ a b | .coalesce _ a b | .equality _ _ a b
  | .singletonTest _ _ _ _ a b | .write _ _ a b | .index _ _ a b
  | .elemAt _ a b | .arith _ _ a b | .logicalAssign _ _ a b | .comma _ a b | .inKeys _ a b
  | .withValue _ a b _ _ => a.freeNames ++ b.freeNames
  | .indexWrite _ _ a b c | .elemWrite _ a b c | .ifBody _ a b c =>
    a.freeNames ++ b.freeNames ++ c.freeNames
  | .update _ _ a b _ => a.freeNames ++ (b.map Expr.freeNames).getD []
  | .assign _ n _ e | .nullishAssign _ n _ e => n :: e.freeNames
  | .arrayAssign _ targets rest rhs => rhs.freeNames ++ targets.flatMap
      (fun q => q.target.freeNames ++ (q.default_.map Expr.freeNames).getD []) ++
      ((rest.map (·.2.2.target.freeNames)).getD []) ++
      -- A slice rest reads its `%RestFrom:k%`.
      (rest.filter (·.2.1)).toList.map (fun (_, _, q) => restFromName q.index)
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    f.freeNames ++ r.freeNames ++ args.flatMap Expr.freeNames
  | .applyWithReceiver _ f r list _ => f.freeNames ++ r.freeNames ++ (list.map Expr.freeNames).getD []
  | .call _ f args _ _ _ | .invoke _ f args _ _ => f.freeNames ++ args.flatMap Expr.freeNames
  | .objectAssign _ t ss => t.freeNames ++ ss.flatMap Expr.freeNames
  | .optional _ _ r b => r.freeNames ++ b.freeNames.filter (· != chainName)
  | .withObject _ _ o b => o.freeNames ++ b.freeNames.filter (· != objectName)
  | .block _ ss => stmtsFreeNames ss

/-- Every direct call of a named function: the call's span, the callee read's
span, the name, as `freeNames` binds names, and the explicit type arguments
written on the call. -/
partial def Expr.callees : Expr → List (Span × Span × String × List Json)
  | .var .. | .lit .. => []
  | .lambda _ _ _ ps ds _ _ _ _ _ _ b =>
    ((ds.flatMap fun d => d.2.callees) ++ b.callees).filter
      (fun c => !(ps.map Prod.fst).contains c.2.2.1)
  -- A read off a name instantiates it, as a call does, where it is a
  -- generic class value whose static field it reads.
  | .read p _ (.var q n) => [(p, q, n, [])]
  | .shapeTest _ _ _ e | .tagMember _ _ _ _ _ e | .not _ e | .unary _ _ e | .cast _ _ e | .read _ _ e => e.callees
  | .ctor _ e fs => e.callees ++ fs.flatMap (·.2.callees)
  | .construct p f args _ ts =>
    (match f with | .var q n => [(p, q, n, ts)] | _ => []) ++ f.callees ++ args.flatMap Expr.callees
  | .alloc _ _ es | .build _ _ es | .arrayLit _ es _ => es.flatMap Expr.callees
  | .logical _ _ a b | .coalesce _ a b | .equality _ _ a b
  | .singletonTest _ _ _ _ a b | .write _ _ a b | .index _ _ a b
  | .elemAt _ a b | .arith _ _ a b | .logicalAssign _ _ a b | .comma _ a b | .inKeys _ a b
  | .withValue _ a b _ _ => a.callees ++ b.callees
  | .indexWrite _ _ a b c | .elemWrite _ a b c | .ifBody _ a b c =>
    a.callees ++ b.callees ++ c.callees
  | .update _ _ a b _ => a.callees ++ (b.map Expr.callees).getD []
  | .assign _ _ _ e | .nullishAssign _ _ _ e => e.callees
  | .arrayAssign _ targets rest rhs => rhs.callees ++ targets.flatMap
      (fun q => q.target.callees ++ (q.default_.map Expr.callees).getD []) ++
      ((rest.map (·.2.2.target.callees)).getD []) ++
      sliceCallees ((rest.filter (·.2.1)).toList.map fun (p, _, q) => (p, q.index))
  | .bindWithReceiver _ f r args | .callWithReceiver _ f r args =>
    f.callees ++ r.callees ++ args.flatMap Expr.callees
  | .applyWithReceiver _ f r list _ => f.callees ++ r.callees ++ (list.map Expr.callees).getD []
  | .call p f args _ ts _ =>
    (match f with | .var q n => [(p, q, n, ts)] | _ => []) ++ f.callees ++ args.flatMap Expr.callees
  | .invoke _ f args _ _ => f.callees ++ args.flatMap Expr.callees
  | .objectAssign _ t ss => t.callees ++ ss.flatMap Expr.callees
  | .optional _ _ r b => r.callees ++ b.callees.filter (·.2.2.1 != chainName)
  | .withObject _ _ o b => o.callees ++ b.callees.filter (·.2.2.1 != objectName)
  | .block _ ss => stmtsCallees ss

/-- The names a statement binds for the statements after it. -/
partial def Stmt.bound : Stmt → List String
  | .constants _ bs | .mutables _ bs => bs.map (·.name)
  | .destructure _ t _ _ => t.names
  | _ => []

/-- A statement list's lexical dependencies: each statement's, less the names
the statement list binds (block declarations scope over the entire block,
including closures declared before a later `let`/`const`). -/
partial def stmtsFreeNames (ss : List Stmt) : List String :=
  let blockBound := ss.flatMap Stmt.bound
  (ss.flatMap Stmt.freeNames).filter (!blockBound.contains ·)

partial def Stmt.freeNames : Stmt → List String
  | .ret _ e | .effect _ e | .throw _ e => e.freeNames
  | .constants _ bs =>
    -- Each initializer sees the earlier declarators, and a function literal
    -- that is a constant's whole initializer its own binding: creating it
    -- runs nothing, so its reads of the constant are the recursive
    -- constant's self entry.
    (bs.zipIdx.flatMap fun (b, i) =>
      b.init.freeNames.filter fun n => !((bs.take (if b.init matches .lambda .. then i + 1 else i)).map (·.name)).contains n)
  | .mutables _ bs =>
    -- Each initializer sees the earlier declarators.
    (bs.zipIdx.flatMap fun (b, i) =>
      b.init.freeNames.filter fun n => !((bs.take i).map (·.name)).contains n)
  | .destructure _ t d init => init.freeNames ++ (d.toList ++ t.defaults).flatMap Expr.freeNames ++
    t.slices.map (restFromName ·.2)
  | .ite _ c t e => c.freeNames ++ stmtsFreeNames t ++ stmtsFreeNames (e.getD [])
  | .loop _ c b u _ => c.freeNames ++ stmtsFreeNames b ++ stmtsFreeNames u
  | .block _ _ b => stmtsFreeNames b
  -- The loop reads its iteration intrinsic, which no expression names.
  | .forOf _ name _ it i b => it :: i.freeNames ++ (stmtsFreeNames b).filter (· != name)
  | .tryStmt _ b h f => stmtsFreeNames b ++
    (match h with
     | some (some (name, _), hs) => (stmtsFreeNames hs).filter (· != name)
     | some (none, hs) => stmtsFreeNames hs
     | none => []) ++ stmtsFreeNames (f.getD [])
  | .closing _ c b => stmtsFreeNames b ++ stmtsFreeNames c
  | .brk .. | .cont .. => []

/-- A statement list's direct calls of named functions, less those of names
the statements before them bind. -/
partial def stmtsCallees : List Stmt → List (Span × Span × String × List Json)
  | [] => []
  | s :: rest => s.callees ++ (stmtsCallees rest).filter (!s.bound.contains ·.2.2.1)

/-- Every direct call of a named function in a statement. -/
partial def Stmt.callees : Stmt → List (Span × Span × String × List Json)
  | .ret _ e | .effect _ e | .throw _ e => e.callees
  | .tryStmt _ b h f => b.flatMap Stmt.callees ++ ((h.map (·.2)).getD []).flatMap Stmt.callees ++
    (f.getD []).flatMap Stmt.callees
  | .constants _ bs | .mutables _ bs => bs.flatMap fun b => b.init.callees
  | .destructure _ target d init => init.callees ++
    (d.toList ++ target.defaults).flatMap Expr.callees ++ sliceCallees target.slices
  | .ite _ c t e => c.callees ++ t.flatMap Stmt.callees ++ (e.getD []).flatMap Stmt.callees
  | .loop _ c b u _ => c.callees ++ b.flatMap Stmt.callees ++ u.flatMap Stmt.callees
  | .block _ _ b => b.flatMap Stmt.callees
  -- The loop calls its iteration intrinsic at its own span, reading it at
  -- the `for` keyword, which is no expression and has no claim.
  | .forOf p name _ it i b => (p, (p.1, p.1 + "for".length), it, []) :: i.callees ++
    (b.flatMap Stmt.callees).filter (·.2.2.1 != name)
  | .closing _ c b => b.flatMap Stmt.callees ++ c.flatMap Stmt.callees
  | .brk .. | .cont .. => []
end

/-- Closure conversion for acyclic forward captures. Only a literal closure's
allocation can move; every potentially effectful initializer keeps source order.
No pending binding may be read or exposed by another executing initializer.
A deferred closure is allocated exactly once, after its captures exist. Source
parameters are immutable in this fragment, and mutable outer captures retain
cell identity. Thus delaying this unobservable allocation preserves captures,
aliasing and effects (up to fresh-location renaming). Cyclic/escaping pending
closures require an explicit initialization frame and are refused here. -/
def parameterOrder (ps : List (String × Json)) (defaults : List (Nat × Expr)) :
    Except String (List Nat) := do
  let names := ps.map Prod.fst
  let dependencies (i : Nat) := ((defaults.lookup i).map Expr.freeNames).getD []
    |>.filter names.contains
  let ready (done : List Nat) (i : Nat) :=
    (dependencies i).all fun n => done.any fun j => names[j]? == some n
  let mut done := []
  let mut pending := []
  for i in List.range ps.length do
    if ready done i then done := done ++ [i]
    else
      match defaults.lookup i with
      | some (.lambda ..) => pending := pending ++ [i]
      | _ => throw "parameter default may only read initialized earlier parameters and captures; a pending closure cannot be invoked or exposed"
    -- At most one new dependency is discharged per iteration; the bounded
    -- fixpoint also handles chains of literal closures capturing one another.
    for _ in List.range ps.length do
      if let some j := pending.find? (ready done) then
        done := done ++ [j]
        pending := pending.filter (· != j)
  if !pending.isEmpty then throw "cyclic parameter-default captures require an initialization frame"
  return done

/-- Why sloppy code that reads `this` is refused at a receiver type that may
hold a value other than an object. -/
def sloppyReceiverReason : String :=
  "sloppy code that reads `this` needs a receiver type of objects only: a sloppy call replaces an undefined or primitive receiver by the global object or a wrapper object, which the model does not have"

def Expr.span : Expr → Span
  | .ifBody p _ _ _ | .equality p _ _ _ | .singletonTest p _ _ _ _ _ | .coalesce p _ _ | .logical p _ _ _ => p
  | .index p _ _ _ | .indexWrite p _ _ _ _ | .arith p _ _ _ | .update p _ _ _ _ | .logicalAssign p _ _ _ => p
  | .comma p _ _ | .inKeys p _ _ | .optional p _ _ _ | .withObject p _ _ _ | .block p _ => p
  | .arrayLit p _ _ | .elemAt p _ _ | .elemWrite p _ _ _ | .arrayAssign p _ _ _ => p
  | .var p _ | .lit p _ | .shapeTest p _ _ _ | .tagMember p _ _ _ _ _ | .not p _ | .unary p _ _ | .cast p _ _ | .alloc p _ _ | .build p _ _ | .read p _ _ | .write p _ _ _ | .assign p _ _ _ | .nullishAssign p _ _ _ | .withValue p _ _ _ _ | .objectAssign p _ _ | .lambda p _ _ _ _ _ _ _ _ _ _ _ | .call p _ _ _ _ _ | .invoke p _ _ _ _ | .callWithReceiver p _ _ _ | .bindWithReceiver p _ _ _ | .applyWithReceiver p _ _ _ _ | .ctor p _ _ | .construct p _ _ _ _ => p

/-- What evaluating an assignment target's reference evaluates: a field's
receiver, then its key; nothing for a local. -/
def Expr.referenceParts : Expr → List Expr
  | .read _ _ receiver => [receiver]
  | .index _ _ receiver key | .elemAt _ receiver key => [receiver, key]
  | _ => []

/-- The local an assignment target writes, if it is one. -/
def Expr.targetLocal : Expr → Option String
  | .var _ name => some name
  | _ => none

/-- One element of an array pattern, decoded with the given expression
decoder, since the structure is shared by statements and expressions. -/
def decodeArrayElem (decodeExpr : Json → Except String Expr) (q : Json) :
    Except String (ArrayElem Expr) := do
  fieldsExactly q ["index","target","default_"]
  let d ← jField q "default_"
  let dflt ← if d == .null then pure none else some <$> decodeExpr d
  return ⟨← (← jField q "index").getNat?, ← decodeExpr (← jField q "target"), dflt⟩

/-- A statement's own span. -/
def Stmt.pos : Stmt → Span
  | .ret p _ | .constants p _ | .mutables p _ | .destructure p _ _ _
  | .ite p _ _ _ | .loop p _ _ _ _ | .forOf p _ _ _ _ _ | .brk p _ | .cont p | .effect p _
  | .block p _ _ | .throw p _ | .tryStmt p _ _ _ | .closing p _ _ => p

structure Param where
  name : String
  ty : Json
  /-- A rest parameter stands for the required positions of its tuple
  contract, and binds the array its arguments are collected into. -/
  rest : Bool := false
structure Fn where
  name : String
  namePos : Span
  params : List Param
  ret : Json
  body : List Stmt
  /-- Whether a call of the function converts a receiver that is not an
  object, as a call of sloppy code does; a leading `this` parameter is the
  receiver. -/
  convertsReceiver : Bool
  /-- The promise its result annotation states, beside its plain result `ret`. -/
  guard : Option Guard := none
  /-- Its completion kind, its own `async` modifier (`asyncEffects`). -/
  async : Bool
  /-- The effect its result annotation states (`Modifies<P, T>`), which its
  unit's claim must lie within (`RequestJson.statedWithin`). -/
  stated : Option EffectJson.StatedEffect
  /-- Its precondition, index facts at the call's positions: `0` the
  receiver, `i + 1` the `i`-th actual (ARITHMETIC.md, 
  "Preconditions"). -/
  «requires» : List HeapKnowledge.IndexFact := []
  /-- The facts it states of its result, index facts at position `0`, the
  result: its record type's invariant (ARITHMETIC.md, "Type
  invariants"), which each of its returns establishes. -/
  «ensures» : List HeapKnowledge.IndexFact := []
  /-- Bounded effect parameters `E extends AtMost<P>`, separate from value
  `typeParams`. -/
  effectParams : List EffectParam := []
  /-- Bounded callback parameters mapping 0-based argument indices to
  `effectParams`. -/
  polyCallbacks : List PolyCallback := []
  /-- `@callbackRequires` preconditions attached to bounded callback parameters. -/
  callbackRequires : List CallbackRequires := []

/-- Build the base `CallEffects.PolyEffect` declared by `f`'s header
(`effectParams`, `polyCallbacks`, `callbackRequires`, and any stated `spec` as
initial `own`). Callbacks carrying `@callbackRequires` require `nonEscaping := true`. -/
def Fn.basePolyEffect (f : Fn) : Option CallEffects.PolyEffect :=
  if f.effectParams.isEmpty then none
  else some {
    own := (f.stated.bind (·.spec)).getD ⟨[], .keep⟩
    bounds := f.effectParams.map (·.bound)
    callbacks := f.polyCallbacks.map fun cb =>
      let pre := (f.callbackRequires.find? (·.param == cb.param)).map fun r => (r.arity, r.facts)
      { param := cb.param, effectVar := cb.effectVar, nonEscaping := pre.isSome, callbackPre := pre }
  }

def decodeLocalEffectRegion (j : Json) : Except String LocalEffectRegion := do
  match j with
  | .str "all" => pure .all
  | .str "allFields" => pure .allFields
  | .str "modState" => pure .modState
  | .str "fields" => pure .fields
  | .obj _ =>
    if (j.getObjVal? "cls").isOk then
      fieldsExactly j ["cls"]
      return .cls (← EffectCodec.selectorOf (← jField j "cls"))
    else if (j.getObjVal? "path").isOk then
      fieldsExactly j ["path"]
      let p ← jField j "path"
      fieldsExactly p ["root", "fields", "key"]
      return .path (← jStr (← jField p "root")) (← (← jArr p "fields").mapM jStr)
        (← EffectCodec.keyOf (← jField p "key"))
    else if (j.getObjVal? "pathFields").isOk then
      fieldsExactly j ["pathFields"]
      let p ← jField j "pathFields"
      fieldsExactly p ["root", "fields"]
      return .pathFields (← jStr (← jField p "root")) (← (← jArr p "fields").mapM jStr)
    else if (j.getObjVal? "pathCells").isOk then
      fieldsExactly j ["pathCells"]
      let p ← jField j "pathCells"
      fieldsExactly p ["root", "fields"]
      return .pathCells (← jStr (← jField p "root")) (← (← jArr p "fields").mapM jStr)
    else if (j.getObjVal? "reach").isOk then
      fieldsExactly j ["reach"]
      let p ← jField j "reach"
      fieldsExactly p ["root", "acc"]
      return .reach (← jStr (← jField p "root")) (← (← jArr p "acc").mapM EffectCodec.accPathOf)
    else throw "unknown local effect region"
  | _ => throw "expected local effect region"

def decodeLocalEffectSpec (j : Json) : Except String LocalEffectSpec := do
  fieldsExactly j ["entries", "else"]
  let entries ← (← jArr j "entries").mapM fun e => do
    fieldsExactly e ["region", "change"]
    return (← decodeLocalEffectRegion (← jField e "region"), ← EffectCodec.changeOf (← jField e "change"))
  let dflt ← EffectCodec.changeOf (← jField j "else")
  return ⟨entries, dflt⟩

def decodeEffectArg (j : Json) : Except String EffectArg := do
  if (j.getObjVal? "closed").isOk then
    fieldsExactly j ["closed"]
    return .closed (← decodeLocalEffectSpec (← jField j "closed"))
  else if (j.getObjVal? "var").isOk then
    fieldsExactly j ["var"]
    return .var (← jStr (← jField j "var"))
  else if (j.getObjVal? "join").isOk then
    fieldsExactly j ["join"]
    let p ← jField j "join"
    fieldsExactly p ["var", "extra"]
    return .join (← jStr (← jField p "var")) (← decodeLocalEffectSpec (← jField p "extra"))
  else throw "unknown effect argument"

def decodeEffectArgs (j : Json) : Except String (List EffectArg) := do
  match (j.getObjVal? "effectArgs").toOption with
  | none => pure []
  | some a =>
    let xs ← (← a.getArr?).toList.mapM decodeEffectArg
    if xs.isEmpty then throw "an empty effectArgs list is written by omitting it"
    pure xs

def effectArgsField (xs : List EffectArg) : List String :=
  if xs.isEmpty then [] else ["effectArgs"]

def decodeArith (j : Json) : Except String Arith := do
  match ← jStr j with
  | "add" => pure .add
  | "sub" => pure .sub
  | "mul" => pure .mul
  | "div" => pure .div
  | "pow" => pure .pow
  | "rem" => pure .rem
  | "xor" => pure .xor
  | "bitAnd" => pure .bitAnd
  | "bitOr" => pure .bitOr
  | "shl" => pure .shl
  | "shr" => pure .shr
  | "ushr" => pure .ushr
  | "lt" => pure .lt
  | "le" => pure .le
  | "gt" => pure .gt
  | "ge" => pure .ge
  | op => throw s!"unknown binary operator '{op}'"

/-- A pattern: a name, or a nonempty object or array pattern whose positions
increase, holes between them, and whose rest comes after them. -/
partial def decodePattern (decodeExpr : Json → Except String Expr) (j : Json) :
    Except String (Pattern Expr) := do
  let target (q : Json) : Except String (Pattern Expr × Option Expr) := do
    let d ← jField q "default_"
    let dflt ← if d == .null then pure none else some <$> decodeExpr d
    return (← decodePattern decodeExpr (← jField q "target"), dflt)
  match ← jStr (← jField j "k") with
  | "name" =>
    fieldsExactly j ["k","name","pos"]
    return .name (← jStr (← jField j "name")) (← jSpan j "pos")
  | "object" =>
    fieldsExactly j ["k","pos","props","rest"]
    let props ← (← jArr j "props").mapM fun q => do
      fieldsExactly q ["field","target","default_"]
      let (t, d) ← target q
      return (← sourceKey (← jStr (← jField q "field")), t, d)
    let rest ← match ← jField j "rest" with
      | .null => pure none
      | r => do
        fieldsExactly r ["pos","target"]
        pure (some (← jSpan r "pos", ← decodePattern decodeExpr (← jField r "target")))
    if props.isEmpty && rest.isNone then throw "an empty pattern binds nothing"
    return .object (← jSpan j "pos") props rest
  | "array" =>
    fieldsExactly j ["k","pos","elems","rest"]
    let elems ← (← jArr j "elems").mapM fun q => do
      fieldsExactly q ["index","target","default_"]
      let (t, d) ← target q
      return (← (← jField q "index").getNat?, t, d)
    let rest ← match ← jField j "rest" with
      | .null => pure none
      | r => do
        fieldsExactly r ["index","pos","target","slice"]
        pure (some (← (← jField r "index").getNat?, ← jSpan r "pos", ← (← jField r "slice").getBool?,
          ← decodePattern decodeExpr (← jField r "target")))
    let indices := elems.map (·.1) ++ (rest.map (·.1)).toList
    if indices.isEmpty then throw "an empty pattern binds nothing"
    if !(indices.zip (indices.drop 1)).all (fun (a, b) => a < b) then
      throw "array pattern positions must increase"
    return .array (← jSpan j "pos") elems rest
  | k => throw s!"unknown pattern kind {k}"

/-- Explicit type arguments, written only where the source has them. -/
def decodeTypeArgs (j : Json) : Except String (List Json) := do
  match (j.getObjVal? "typeArgs").toOption with
  | none => pure []
  | some written =>
    let ts := (← written.getArr?).toList
    if ts.isEmpty then throw "an empty type argument list is written by omitting it"
    pure ts

def typeArgsField (typeArgs : List Json) : List String :=
  if typeArgs.isEmpty then [] else ["typeArgs"]

/-- A call's or an array literal's spread positions, and its exact fields:
`fields`, then `spreads` when written, then the optional ones. -/
def decodeSpreads (j : Json) (arity : Nat) (optional : List String)
    (fields : List String := ["k","pos","callee","args"]) :
    Except String (List Nat) := do
  match (j.getObjVal? "spreads").toOption with
  | none => do
    fieldsExactly j (fields ++ optional)
    pure []
  | some marked => do
    fieldsExactly j (fields ++ "spreads" :: optional)
    let spreads ← (← marked.getArr?).toList.mapM fun i => do
      let i ← i.getNat?
      if i ≥ arity then throw "a spread position names no argument"
      pure i
    if spreads.isEmpty then throw "an empty spread list is written by omitting it"
    if !(spreads.zip spreads.tail).all (fun (a,b) => a < b) then
      throw "spread positions are listed once each, in order"
    pure spreads

/-- A jump's or block's label: a string, or null for none. -/
def decodeLabel (j : Json) : Except String (Option String) := do
  match ← jField j "label" with
  | .null => pure none
  | l => some <$> jStr l

/-- A callable definition's completion kind: whether it is async. -/
def decodeCompletion (j : Json) : Except String Bool := do
  match ← jStr j with
  | "sync" => pure false
  | "async" => pure true
  | k => throw s!"a definition completes `sync` or `async`, not {k}"

/-- The effect a definition's result annotation states, its exits in the
serialized effect's form (`EffectCodec.decodeExits`), or none: a closed
frame with the spine regions the frame lets change arbitrarily
(`"x[*]": "any"`, `"x.f[*]": "any"`), on a throw the same frame or `⊤`,
and a fresh result (`EffectJson.StatedEffect.ofExits`). A statement of
`top` without a fresh result states nothing, and is refused. With regions,
a fresh result beside them and a bound of `top` are refused. -/
def decodeStated (j : Json) (specJ : Option Json := none) : Except String (Option EffectJson.StatedEffect) :=
  match j with
  | .null =>
    if specJ.isSome then throw "a stated effect specification requires stated exits"
    else pure none
  | j => do
    let s ← EffectJson.StatedEffect.ofExits (← EffectCodec.decodeExits j)
    let spec ← specJ.mapM EffectCodec.decodeSpec
    let s := { s with spec }
    if spec.isSome then
      if !s.regions.Nodup then
        throw "a stated effect with regions states distinct positions"
      pure (some s)
    else if s.regions.isEmpty then
      if s.closed == .top && !s.fresh && !s.freshRegion && !s.freshObj then
        throw "a stated effect states a footprint below `top` or a fresh result"
      pure (some s)
    else
      if s.closed == .top || s.fresh || !s.regions.Nodup then
        throw "a stated effect with spine regions states a bound below `top` off them, distinct positions and no fresh result"
      pure (some s)

/-- A guard's promise as the Fragment states it, or none. -/
def decodeGuard : Json → Except String (Option Guard)
  | .null => pure none
  | g => do
    fieldsExactly g ["param", "asserts", "type", "span"]
    let some param := (← jField g "param").getNat?.toOption | throw "a guard's parameter is a position"
    return some ⟨param, ← (← jField g "asserts").getBool?, ← jField g "type"⟩

mutual
partial def decodeExpr (j : Json) : Except String Expr := do
  let p ← jSpan j "pos"
  match ← jStr (← jField j "k") with
  | "id" => do
    fieldsExactly j ["k","pos","name"]
    return .var p (← jStr (← jField j "name"))
  -- No declaration can bind the name `this`, so it names the receiver slot.
  | "this" =>
    fieldsExactly j ["k","pos"]
    return .var p "this"
  | "lit" => do
    fieldsExactly j ["k","pos","lit"]
    return .lit p (← decodeVal (← jField j "lit"))
  | "bin" =>
    fieldsExactly j ["k","pos","op","l","r"]
    let op ← jStr (← jField j "op")
    if op == "&&" || op == "||" then
      return .logical p (op == "&&") (← decodeExpr (← jField j "l")) (← decodeExpr (← jField j "r"))
    let left ← decodeExpr (← jField j "l")
    let right ← decodeExpr (← jField j "r")
    -- `x == null` and `x == undefined` hold exactly when `x` is either.
    if op == "==" || op == "!=" then
      match left, right with
      | _, .lit _ .vnull | _, .lit _ .vundef => return .singletonTest p .isNullish (op == "==") true left right
      | .lit _ .vnull, _ | .lit _ .vundef, _ => return .singletonTest p .isNullish (op == "==") false left right
      | _, _ =>
        let same := Expr.arith p .looseEq left right
        return if op == "==" then same else .not p same
    if op != "===" && op != "!==" then
      throw s!"unsupported source expression at [{p.1},{p.2}): binary operator outside the fragment ({op})"
    match left, right with
    | _, .lit _ .vnull => return .singletonTest p .isNul (op == "===") true left right
    | .lit _ .vnull, _ => return .singletonTest p .isNul (op == "===") false left right
    | _, .lit _ .vundef => return .singletonTest p .isUndef (op == "===") true left right
    | .lit _ .vundef, _ => return .singletonTest p .isUndef (op == "===") false left right
    | _, _ => return .equality p (op == "===") left right
  | "typeofTest" => do
    fieldsExactly j ["k","pos","shape","equal","e"]
    -- Each `typeof` result names one value shape.
    let tag ← match ← jStr (← jField j "shape") with
      | "number" => pure Tag.isNum | "string" => pure .isStr | "boolean" => pure .isBool
      | "undefined" => pure .isUndef | "function" => pure .isFun
      | "bigint" => pure .isBigint | "symbol" => pure .isSymbol
      | "object" => pure .typeofObject
      | other => throw s!"unsupported typeof test '{other}'"
    return .shapeTest p tag (← (← jField j "equal").getBool?) (← decodeExpr (← jField j "e"))
  | "inTest" => do
    fieldsExactly j ["k","pos","key","e"]
    match ← decodeExpr (← jField j "key") with
    | .lit _ (.vstr key) =>
      if let some reason := inKeyRefusal key then
        throw s!"unsupported source expression at [{p.1},{p.2}): `in` with the key '{key}': {reason}"
      return .shapeTest p (.hasKey (.str key)) true (← decodeExpr (← jField j "e"))
    | key => return .inKeys p key (← decodeExpr (← jField j "e"))
  | "instanceTest" => do
    -- `e instanceof C`, `C` a class the file declares at its top level, as
    -- TypeScript binds it: the operand, then a read of the class's
    -- prototype object, then the test of the key only that object owns
    -- (`Tag.hasKey`, which walks the operand's prototype chain). In the
    -- class's own instance members the read is of the class value, its
    -- own binding (`selfBindingOf`): the test is the key's either way. For
    -- a class another module declares, the read is of its import binding,
    -- whose name names the key.
    fieldsExactly j ["k","pos","e","proto","key"]
    let key ← jStr (← jField j "key")
    let proto ← decodeExpr (← jField j "proto")
    let .var _ binding := proto | throw "`instanceof` reads its class's prototype object"
    unless ((binding.dropEnd ".[[prototype]]".length).toString |> fun cls =>
        prototypeBindingOf cls == binding && classKeyOf cls == key) ||
        ((binding.dropEnd ".[[self]]".length).toString |> fun cls =>
          selfBindingOf cls == binding && classKeyOf cls == key) ||
        classKeyOf binding == key do
      throw s!"`instanceof` tests '{key}', not the key of the prototype '{binding}'"
    return .singletonTest p (.hasKey (.str key)) true true (← decodeExpr (← jField j "e")) proto
  | "tagMember" => do
    -- A family guard's call, which the parser writes only for a guard of the
    -- audited table at its exact tag set: its one argument, evaluated once.
    fieldsExactly j ["k","pos","domain","field","tags","onUndefined","e"]
    let d ← jField j "domain"
    if d == .null then throw "a family guard's call states its guard's domain"
    let field ← match ← jField j "field" with
      | .null => pure none
      | f => some <$> PropKey.decode f
    let tags ← (← jArr j "tags").mapM fun t => do
      match ← decodeVal t with
      | .vnum b =>
        if !numberEqual b b then throw "a tag set holds no NaN, which equals no value"
        pure (Tag.numEq b)
      | .vstr s => pure (Tag.strEq s)
      | _ => throw "a tag is a number or a string"
    let onUndefined ← match ← jStr (← jField j "onUndefined") with
      | "unadmitted" => pure GuardUndefined.unadmitted
      | "throws" => pure .throws
      | "false" => pure .answersFalse
      | b => throw s!"a family guard's behaviour on undefined is unadmitted, throws or false, not {b}"
    let e ← decodeExpr (← jField j "e")
    return .tagMember p d field tags.eraseDups onUndefined e
  | "arrayTest" => do
    -- `Array.isArray(e)`, which the parser writes only for the standard
    -- library's `Array` through its reviewed overlay entry.
    fieldsExactly j ["k","pos","e"]
    return .shapeTest p .isArray true (← decodeExpr (← jField j "e"))
  | "coalesce" => do
    fieldsExactly j ["k","pos","left","right"]
    return .coalesce p (← decodeExpr (← jField j "left")) (← decodeExpr (← jField j "right"))
  | "optional" => do
    fieldsExactly j ["k","pos","at","receiver","body"]
    return .optional p (← jSpan j "at") (← decodeExpr (← jField j "receiver")) (← decodeExpr (← jField j "body"))
  | "withObject" => do
    fieldsExactly j ["k","pos","at","object","body"]
    return .withObject p (← jSpan j "at") (← decodeExpr (← jField j "object")) (← decodeExpr (← jField j "body"))
  | "comma" => do
    fieldsExactly j ["k","pos","left","right"]
    return .comma p (← decodeExpr (← jField j "left")) (← decodeExpr (← jField j "right"))
  | "not" => do
    fieldsExactly j ["k","pos","e"]
    return .not p (← decodeExpr (← jField j "e"))
  | "unary" => do
    fieldsExactly j ["k","pos","op","e"]
    let op ← match ← jStr (← jField j "op") with
      | "neg" => pure UnaryOp.neg | "plus" => pure .plus | "bitNot" => pure .bitNot
      | "typeof" => pure .typeof
      | other => throw s!"unknown unary operator '{other}'"
    return .unary p op (← decodeExpr (← jField j "e"))
  | "cast" =>
    fieldsExactly j ["k","pos","cast","annot","e"]
    let kind ← jStr (← jField j "cast")
    if kind != "as" && kind != "satisfies" && kind != "nonNull" && kind != "const" then
      throw "unknown cast kind"
    let a ← jField j "annot"
    -- `e!` and `e as const` assert no type: their claim follows from the operand's.
    if (kind == "nonNull" || kind == "const") != (a == .null) then
      throw "a cast's annotation does not match its kind"
    return .cast p (if a == .null then none else some a) (← decodeExpr (← jField j "e"))
  | "alloc" =>
    fieldsExactly j (["k","pos","fields"] ++ ["proto","brand"].filter (fun k => (j.getObjVal? k).isOk))
    let fields ← jArr j "fields"
    -- A name the source spells, or a class's private name, which the
    -- declaration document lists as a symbol of its own.
    let parts ← fields.mapM fun f => do
      let key ← PropKey.decode (← jField f "name")
      if let .str s := key then discard <| sourceKey s
      let e ← decodeExpr (← jField f "e")
      -- A computed key `[k]: v` is its field `(k satisfies ℓ, v)`: the key
      -- expression checked at a string or number literal ℓ, then the value.
      -- The field's key is the one ℓ converts to (`ToPropertyKey`, a
      -- number's by its `ToString`).
      match (f.getObjVal? "computed").toOption with
      | none => fieldsExactly f ["name", "e"]
      | some computed => do
        -- Its key is compared with its literal before the annotations are
        -- read (`SourceClaimJson.computedGate`).
        fieldsExactly f ["name", "e", "computed"]
        if computed != .bool true then throw "a computed field is marked `true`"
        let .comma _ (.cast _ (some _) _) _ := e
          | throw "a computed key's field is its key's check at a literal, then its value"
      return (key, e)
    -- A class instance holds its class's prototype object under the key no
    -- source property spells: the parser's lowering of a class states it
    -- apart from the fields, never as a key.
    -- A class's prototype object that `instanceof` tests owns the class's
    -- key, at `undefined`, after its own prototype.
    let brand ← match (j.getObjVal? "brand").toOption with
      | some b => do
        fieldsExactly b ["key", "pos"]
        let key ← jStr (← jField b "key")
        unless key.startsWith "[[" && key.endsWith ".prototype]]" do
          throw s!"'{key}' is not a class's prototype key"
        pure [(PropKey.str key, Expr.lit (← jSpan b "pos") .vundef)]
      | none => pure []
    let parts := brand ++ parts
    match (j.getObjVal? "proto").toOption with
    | some e =>
      return .alloc p (.str protoKeyName :: parts.map Prod.fst) ((← decodeExpr e) :: parts.map Prod.snd)
    | none => return .alloc p (parts.map Prod.fst) (parts.map Prod.snd)
  | "build" =>
    fieldsExactly j (["k","pos","parts"] ++ ["proto"].filter (fun k => (j.getObjVal? k).isOk))
    let fields ← jArr j "parts"
    let parts ← fields.mapM fun f => do
      match (f.getObjVal? "spread").toOption with
      | some e => do
        fieldsExactly f ["spread"]
        return ((none : Option String), ← decodeExpr e)
      | none => do
        fieldsExactly f ["name", "e"]
        return (some (← sourceKey (← jStr (← jField f "name"))), ← decodeExpr (← jField f "e"))
    if !parts.any (·.1.isNone) then throw "an object literal with no spread is an allocation"
    -- A derived class's instance holds its prototype, as a class instance's
    -- allocation does, first.
    let parts ← match (j.getObjVal? "proto").toOption with
      | some e => pure ((some protoKeyName, ← decodeExpr e) :: parts)
      | none => pure parts
    return .build p (parts.map Prod.fst) (parts.map Prod.snd)
  | "read" => do
    fieldsExactly j ["k","pos","field","e"]
    let field ← PropKey.decode (← jField j "field")
    if let .str s := field then discard <| sourceKey s
    return .read p field (← decodeExpr (← jField j "e"))
  | "arith" => do
    fieldsExactly j ["k","pos","op","l","r"]
    return .arith p (← decodeArith (← jField j "op")) (← decodeExpr (← jField j "l")) (← decodeExpr (← jField j "r"))
  | "update" => do
    fieldsExactly j ["k","pos","op","target","rhs","post"]
    let rhs ← jField j "rhs"
    let rhs ← if rhs == .null then pure none else do pure (some (← decodeExpr rhs))
    let op ← decodeArith (← jField j "op")
    if op.relational then throw "a compound assignment computes; it does not compare"
    return .update p op (← decodeExpr (← jField j "target"))
      rhs (← (← jField j "post").getBool?)
  | "arrayLit" => do
    let elems ← (← jArr j "elems").mapM decodeExpr
    return .arrayLit p elems (← decodeSpreads j elems.length [] ["k","pos","elems"])
  | "arrayAssign" => do
    fieldsExactly j ["k","pos","targets","rest","rhs"]
    let targets ← (← jArr j "targets").mapM (decodeArrayElem decodeExpr)
    let rest ← match ← jField j "rest" with
      | .null => pure none
      | r => do
        fieldsExactly r ["index","pos","target","slice"]
        pure (some (← jSpan r "pos", ← (← jField r "slice").getBool?,
          (⟨← (← jField r "index").getNat?, ← decodeExpr (← jField r "target"), none⟩ : ArrayElem Expr)))
    let reference : ArrayElem Expr → Bool := fun q => match q.target with
      | .var .. | .read .. | .index .. => true
      | _ => false
    if !(targets.all reference && rest.all (reference ·.2.2)) then
      throw "an array assignment pattern writes a local or a field"
    let indices := targets.map (·.index) ++ (rest.map (·.2.2.index)).toList
    if indices.isEmpty then throw "an empty pattern binds nothing"
    if !(indices.zip (indices.drop 1)).all (fun (a, b) => a < b) then
      throw "array pattern positions must increase"
    return .arrayAssign p targets rest (← decodeExpr (← jField j "rhs"))
  | "index" => do
    fieldsExactly j ["k","pos","e","key"]
    return .index p none (← decodeExpr (← jField j "e")) (← decodeExpr (← jField j "key"))
  | "indexWrite" => do
    fieldsExactly j ["k","pos","receiver","key","rhs"]
    return .indexWrite p none (← decodeExpr (← jField j "receiver")) (← decodeExpr (← jField j "key"))
      (← decodeExpr (← jField j "rhs"))
  | "bindWithReceiver" => do
    fieldsExactly j ["k","pos","callee","receiver","args"]
    return .bindWithReceiver p (← decodeExpr (← jField j "callee"))
      (← decodeExpr (← jField j "receiver")) (← (← jArr j "args").mapM decodeExpr)
  | "callWithReceiver" => do
    fieldsExactly j ["k","pos","callee","receiver","args"]
    return .callWithReceiver p (← decodeExpr (← jField j "callee"))
      (← decodeExpr (← jField j "receiver")) (← (← jArr j "args").mapM decodeExpr)
  | "applyWithReceiver" => do
    fieldsExactly j ["k","pos","callee","receiver","list","requiredList"]
    let list ← match ← jField j "list" with
      | .null => pure none
      | l => some <$> decodeExpr l
    return .applyWithReceiver p (← decodeExpr (← jField j "callee"))
      (← decodeExpr (← jField j "receiver")) list (← (← jField j "requiredList").getBool?)
  | "withValue" => do
    fieldsExactly j ["k","pos","fn","initial","functionType","bagType"]
    return .withValue p (← decodeExpr (← jField j "fn")) (← decodeExpr (← jField j "initial"))
      (← jField j "functionType") (← jField j "bagType")
  | "objectAssign" => do
    fieldsExactly j ["k","pos","target","sources"]
    return .objectAssign p (← decodeExpr (← jField j "target")) (← (← jArr j "sources").mapM decodeExpr)
  | "ctor" => do
    -- A generic class's binders are the declaring unit's (`typeParams`);
    -- they are read where the unit's binders are, not here.
    fieldsExactly j (["k","pos","lambda"] ++
      (if (j.getObjVal? "typeParams").isOk then ["typeParams"] else []) ++
      (if (j.getObjVal? "statics").isOk then ["statics"] else []))
    -- Or the name of a class value bound earlier in the same declaration,
    -- whose constructor this one's code is (`decodeBindings`).
    let lam ← decodeExpr (← jField j "lambda")
    match lam with
    | .lambda _ none [] _ [] false _ _ none false [] _ | .var .. => pure ()
    | _ => throw "a class value is a constructor lambda with plain parameters"
    -- Its static fields, each read from the binding its initializer bound,
    -- under a name a source property spells; the list is left out when
    -- empty, its one spelling of none.
    let statics ← match (j.getObjVal? "statics").toOption with
      | none => pure []
      | some (.arr fs) => do
        if fs.isEmpty then throw "a class value's empty static field list is left out"
        fs.toList.mapM fun f => do
          fieldsExactly f ["name","e"]
          let key ← PropKey.decode (← jField f "name")
          if let .str name := key then discard <| sourceKey name
          let e ← decodeExpr (← jField f "e")
          let .var _ _ := e | throw "a class value's static field is the binding its initializer bound"
          pure (key, e)
      | some _ => throw "a class value's statics are a list"
    return .ctor p lam statics
  | "new" => do
    let typeArgs ← decodeTypeArgs j
    let args ← (← jArr j "args").mapM decodeExpr
    let spreads ← decodeSpreads j args.length (typeArgsField typeArgs)
    return .construct p (← decodeExpr (← jField j "callee")) args spreads typeArgs
  | "lambda" => do
    let hasSpec := (j.getObjVal? "statedSpec").isOk
    fieldsExactly j (["k","pos","typeParams","receiver","params","result","guard","stated","completion","requires","body"] ++
      (if hasSpec then ["statedSpec"] else []))
    -- An ordinary function records its receiver annotation and whether its
    -- code is strict, which decides its code's kind below.
    let receiver ← match ← jField j "receiver" with
      | .null => pure none
      | r => do
        fieldsExactly r ["type","strict"]
        pure (some (← jField r "type", ← (← jField r "strict").getBool?))
    let typeParams ← decodeTypeParams (← jArr j "typeParams")
    let async ← decodeCompletion (← jField j "completion")
    let raw ← jArr j "params"
    let restAt := raw.zipIdx.filterMap fun (param,i) =>
      if (param.getObjVal? "rest").toOption.isSome then some i else none
    if restAt.any (· != raw.length - 1) then
      throw "a rest parameter must be the last one"
    let params ← raw.mapM fun param => do
      let fields := ["name","type"] ++
        (if (param.getObjVal? "default").toOption.isSome then ["default"] else []) ++
        (if (param.getObjVal? "rest").toOption.isSome then ["rest"] else [])
      fieldsExactly param fields
      match (param.getObjVal? "rest").toOption with
      | none => pure ()
      | some marked =>
        if !(← marked.getBool?) then throw "a rest parameter is marked by `true`"
        if (param.getObjVal? "default").toOption.isSome then
          throw "a rest parameter cannot have a default"
      return (← jStr (← jField param "name"), ← jField param "type")
    let defaults ← raw.zipIdx.filterMapM fun (param,i) => do
      match (param.getObjVal? "default").toOption with
      | none => return none
      | some d => return some (i, ← decodeExpr d)
    let body ← decodeExpr (← jField j "body")
    -- Sloppy code that reads `this` observes the receiver conversion of a
    -- sloppy call: its code is `sloppy`, which binds objects only. A body
    -- that does not read `this` cannot tell the kinds apart.
    let readsThis := (body :: defaults.map Prod.snd).any (·.freeNames.contains "this")
    let receiver := receiver.map fun (annot, strict) =>
      (annot, if !strict && readsThis then Invoke.sloppy else Invoke.call)
    -- A result the source does not annotate is null: the producer's claim
    -- at the closure proposes it, and every claimed arrow's body is checked.
    let result ← jField j "result"
    let guard ← match (j.getObjVal? "guard").toOption with
      | some g => decodeGuard g
      | none => pure none
    let stated ← (decodeStated (← jField j "stated") (j.getObjVal? "statedSpec").toOption).mapError
      fun m => s!"the function at [{p.1},{p.2}): stated: {m}"
    return .lambda p receiver typeParams params defaults (!restAt.isEmpty)
      (if result == .null then none else some result) guard stated async (← fromJson? (← jField j "requires")) body
  | "conditional" => do
    fieldsExactly j ["k","pos","cond","then","else_"]
    return .ifBody p (← decodeExpr (← jField j "cond"))
      (← decodeExpr (← jField j "then")) (← decodeExpr (← jField j "else_"))
  | "blockBody" => do
    fieldsExactly j ["k","pos","body"]
    return .block p (← (← jArr j "body").mapM decodeStmt)
  | "apply" => do
    let args ← (← jArr j "args").mapM decodeExpr
    let typeArgs ← decodeTypeArgs j
    let effectArgs ← decodeEffectArgs j
    let spreads ← decodeSpreads j args.length (typeArgsField typeArgs ++ effectArgsField effectArgs)
    return .call p (← decodeExpr (← jField j "callee")) args spreads typeArgs effectArgs
  | "invoke" => do
    let args ← (← jArr j "args").mapM decodeExpr
    let typeArgs ← decodeTypeArgs j
    let spreads ← decodeSpreads j args.length (typeArgsField typeArgs)
    let callee ← decodeExpr (← jField j "callee")
    match callee with
    | .read .. | .index .. => pure ()
    | _ => throw "a method call's target is a property reference"
    return .invoke p callee args spreads typeArgs
  | "write" => do
    fieldsExactly j ["k","pos","field","receiver","rhs"]
    let field ← PropKey.decode (← jField j "field")
    if let .str s := field then discard <| sourceKey s
    return .write p field (← decodeExpr (← jField j "receiver")) (← decodeExpr (← jField j "rhs"))
  | "logicalAssign" => do
    fieldsExactly j ["k","pos","op","target","rhs"]
    let op ← match ← jStr (← jField j "op") with
      | "nullish" => pure LogicalOp.nullish
      | "or" => pure .orElse
      | "and" => pure .andAlso
      | op => throw s!"unknown logical assignment '{op}'"
    return .logicalAssign p op (← decodeExpr (← jField j "target")) (← decodeExpr (← jField j "rhs"))
  | "nullishAssign" => do
    fieldsExactly j ["k","pos","name","namePos","rhs"]
    return .nullishAssign p (← jStr (← jField j "name")) (← jSpan j "namePos")
      (← decodeExpr (← jField j "rhs"))
  | "assign" => do
    fieldsExactly j ["k","pos","name","namePos","rhs"]
    return .assign p (← jStr (← jField j "name")) (← jSpan j "namePos")
      (← decodeExpr (← jField j "rhs"))
  | _ => throw s!"unsupported source expression at [{p.1},{p.2}): expression outside the stateful fragment"

/-- The declarators of a `const` or `let`: at least one, in source order. -/
partial def decodeBindings (j : Json) : Except String (List Binding) := do
  fieldsExactly j ["k","pos","bindings"]
  let bindings ← (← jArr j "bindings").mapM fun b => do
    fieldsExactly b ["name","namePos","annot","init","early"]
    let a ← jField b "annot"
    let name ← jStr (← jField b "name")
    let namePos ← jSpan b "namePos"
    let init ← decodeExpr (← jField b "init")
    let early ← (← jField b "early").getBool?
    return ({ name, namePos, annot := if a == .null then none else some a, init, early } : Binding)
  if bindings.isEmpty then throw "a declaration needs a binding"
  -- A class value whose code is that of a class value bound earlier in the
  -- declaration, by name: its static initializers construct the class
  -- through that one before it exists. It is that constructor, allocated
  -- again with the class's static fields; its body is written once.
  bindings.mapM fun b => match b.init with
    | .ctor p (.var _ h) fs =>
      match bindings.find? (·.name == h) with
      | some ⟨_, _, _, .ctor _ lam@(.lambda ..) [], _⟩ => pure { b with init := .ctor p lam fs }
      | _ => throw s!"a class value's code names no class value '{h}' of its declaration"
    | _ => pure b

partial def decodeStmt (j : Json) : Except String Stmt := do
  let p ← jSpan j "pos"
  match ← jStr (← jField j "k") with
  | "return" => do
    fieldsExactly j ["k","pos","e"]
    return .ret p (← decodeExpr (← jField j "e"))
  | "effect" => do
    fieldsExactly j ["k","pos","e"]
    return .effect p (← decodeExpr (← jField j "e"))
  | "const" => return .constants p (← decodeBindings j)
  | "let" => return .mutables p (← decodeBindings j)
  | "destructure" =>
    fieldsExactly j ["k","pos","target","default_","init"]
    let d ← jField j "default_"
    let dflt ← if d == .null then pure none else some <$> decodeExpr d
    return .destructure p (← decodePattern decodeExpr (← jField j "target")) dflt
      (← decodeExpr (← jField j "init"))
  | "break" =>
    fieldsExactly j ["k","pos","label"]
    return .brk p (← decodeLabel j)
  | "continue" => do
    fieldsExactly j ["k","pos"]
    return .cont p
  | "throw" =>
    fieldsExactly j ["k","pos","e"]
    return .throw p (← decodeExpr (← jField j "e"))
  | "try" =>
    fieldsExactly j ["k","pos","body","handler","finalizer"]
    let handler ← match ← jField j "handler" with
      | .null => pure none
      | h => do
        fieldsExactly h ["param","body"]
        let param ← match ← jField h "param" with
          | .null => pure none
          | q => do
            fieldsExactly q ["name","namePos"]
            pure (some (← jStr (← jField q "name"), ← jSpan q "namePos"))
        pure (some (param, ← (← jArr h "body").mapM decodeStmt))
    let finalizer ← match ← jField j "finalizer" with
      | .null => pure none
      | .arr a => pure (some (← a.toList.mapM decodeStmt))
      | _ => throw "malformed finalizer"
    if handler.isNone && finalizer.isNone then throw "a try needs a catch or a finally"
    return .tryStmt p (← (← jArr j "body").mapM decodeStmt) handler finalizer
  | "while" =>
    fieldsExactly j ["k","pos","cond","body","update","invariant"]
    let invariant ← match ← jField j "invariant" with
      | .null => pure ([], [])
      | i => do
        fieldsExactly i ["names","facts"]
        pure ((← (← jArr i "names").mapM jStr), ← fromJson? (← jField i "facts"))
    return .loop p (← decodeExpr (← jField j "cond")) (← (← jArr j "body").mapM decodeStmt)
      (← (← jArr j "update").mapM decodeStmt) invariant
  | "block" =>
    fieldsExactly j ["k","pos","label","body"]
    return .block p (← decodeLabel j) (← (← jArr j "body").mapM decodeStmt)
  | "closing" =>
    fieldsExactly j ["k","pos","close","body"]
    return .closing p (← (← jArr j "close").mapM decodeStmt) (← (← jArr j "body").mapM decodeStmt)
  | "forOf" =>
    fieldsExactly j ["k","pos","name","namePos","iterate","iterable","body"]
    let iterate ← jStr (← jField j "iterate")
    if !(iterateNames.contains iterate || isUnionIteration iterate) then
      throw s!"a for...of loop steps an iteration intrinsic, not {iterate}"
    return .forOf p (← jStr (← jField j "name")) (← jSpan j "namePos") iterate
      (← decodeExpr (← jField j "iterable")) (← (← jArr j "body").mapM decodeStmt)
  | "if" =>
    fieldsExactly j ["k","pos","cond","then","else_"]
    let thn ← (← jArr j "then").mapM decodeStmt
    let els ← match ← jField j "else_" with
      | .null => pure none
      | .arr a => pure (some (← a.toList.mapM decodeStmt))
      | _ => throw "malformed else branch"
    return .ite p (← decodeExpr (← jField j "cond")) thn els
  | _ => throw "statement outside the stateful fragment"
end


def decodeFn (j : Json) : Except String (Fn × List TypeParam) := do
  let hasSpec := (j.getObjVal? "statedSpec").isOk
  let hasEffectParams := (j.getObjVal? "effectParams").isOk
  let hasPolyCallbacks := (j.getObjVal? "polyCallbacks").isOk
  let hasCallbackRequires := (j.getObjVal? "callbackRequires").isOk
  fieldsExactly j (["name", "namePos", "typeParams", "params", "retType", "guard", "stated", "requires", "ensures",
    "completion", "body", "strict"] ++
    (if hasSpec then ["statedSpec"] else []) ++
    (if hasEffectParams then ["effectParams"] else []) ++
    (if hasPolyCallbacks then ["polyCallbacks"] else []) ++
    (if hasCallbackRequires then ["callbackRequires"] else []))
  let typeParams ← decodeTypeParams (← jArr j "typeParams")
  let effectParams : List EffectParam ← if !hasEffectParams then pure [] else do
    let eps ← (← jArr j "effectParams").mapM fun ep => do
      fieldsExactly ep ["name", "bound"]
      return ⟨← jStr (← jField ep "name"), ← EffectCodec.decodeSpec (← jField ep "bound")⟩
    if eps.isEmpty then throw "an empty effectParams list is written by omitting it"
    pure eps
  let polyCallbacks : List PolyCallback ← if !hasPolyCallbacks then pure [] else do
    let pcs ← (← jArr j "polyCallbacks").mapM fun pc => do
      fieldsExactly pc ["param", "effectVar"]
      return ⟨← (← jField pc "param").getNat?, ← (← jField pc "effectVar").getNat?⟩
    if pcs.isEmpty then throw "an empty polyCallbacks list is written by omitting it"
    pure pcs
  let callbackRequires : List CallbackRequires ← if !hasCallbackRequires then pure [] else do
    let crs ← (← jArr j "callbackRequires").mapM fun cr => do
      fieldsExactly cr ["param", "arity", "facts"]
      return ⟨← (← jField cr "param").getNat?, ← (← jField cr "arity").getNat?,
        ← fromJson? (← jField cr "facts")⟩
    if crs.isEmpty then throw "an empty callbackRequires list is written by omitting it"
    pure crs
  let name ← jStr (← jField j "name")
  let namePos ← jSpan j "namePos"
  let stated ← (decodeStated (← jField j "stated") (j.getObjVal? "statedSpec").toOption).mapError
    fun m => s!"the function {name} at [{namePos.1},{namePos.2}): stated: {m}"
  let fn : Fn := ⟨name, namePos,
    ← (← jArr j "params").mapM (fun p => do
      fieldsExactly p (["name", "pos", "type"] ++ ["rest"].filter (fun k => (p.getObjVal? k).isOk))
      let rest ← match (p.getObjVal? "rest").toOption with
        | none => pure false
        | some b => do
          if !(← b.getBool?) then throw "a rest parameter is marked by `true`"
          pure true
      return ⟨← jStr (← jField p "name"), ← jField p "type", rest⟩),
    ← jField j "retType", ← (← jArr j "body").mapM decodeStmt, !(← (← jField j "strict").getBool?),
    ← decodeGuard (← jField j "guard"), ← decodeCompletion (← jField j "completion"),
    stated, ← fromJson? (← jField j "requires"), ← fromJson? (← jField j "ensures"),
    effectParams, polyCallbacks, callbackRequires⟩
  return (fn, typeParams)

/-! ### Canonical symbol numbers

A symbol key `{"symbol": i}` and a symbol literal `{"sym": {"id": i}}` (an
effect's) name the `i`-th entry of their document's `symbols`, a `unique
symbol` declaration's identity. Two documents list their symbols in their
own orders, so one index can name two symbols and one symbol two indices.
The single pass reads every document's symbol identities at their
canonical numbers instead: a function of the declaration identity alone
(`symbolNumber`), so every store a run builds, a module's and each
importer's, gives one symbol one key. Canonical numbers are at least
`symbolBase`, above every index, so renumbering a renumbered document
changes nothing. A symbol identity a document's `symbols` does not declare
(an index past them, or a number at least `symbolBase` that is no declared
identity's) is refused, and so are two identities of one number
(`symbolNumbersApart`). -/

/-- A document's symbol identities, from its `declarations`' `symbols`. -/
def documentSymbols (doc : Json) : Array Json :=
  ((doc.getObjValD "declarations").getObjValAs? (Array Json) "symbols").toOption.getD #[]

/-- **A symbol identity at its canonical number**: an index of the
document's `symbols` renumbered, a canonical number of one of them kept;
any other natural number is refused, naming `what` it is. An identity
written as a decimal string, which the effect codec reads as a natural
number beyond the safe range, is refused: every identity is below
`2 * symbolBase`, a safe number. Any other value is left to the reader that
reads it, which refuses it. -/
def canonicalSymbol (symbols : Array Json) (what : String) (v : Json) : Except String Json :=
  match v with
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then
      let i := n.mantissa.toNat
      if i < symbolBase then match symbols[i]? with
        | some id => .ok (toJson (symbolNumber id))
        | none => .error s!"{what} {i} names no unique symbol its document declares"
      else if symbols.any (symbolNumber · == i) then .ok v
      else .error s!"{what} {i} is the canonical number of no unique symbol its document declares"
    else .ok v
  | .str t => .error s!"{what} '{t}' is written as a string: an identity is a natural number below 2^41"
  | _ => .ok v

/-- Validate every symbol as the document is traversed. Return a replacement
only for subtrees containing a symbol field, so untouched objects and arrays
can be shared with the input. -/
partial def symbolChanges (symbols : Array Json) (skip : List String := []) :
    Json → Except String (Option Json)
  | .arr xs => do
    let mut changed := none
    for h : i in [:xs.size] do
      if let some v ← symbolChanges symbols [] xs[i] then
        changed := some ((changed.getD xs).set! i v)
    return changed.map Json.arr
  | .obj kvs => do
    let mut changed := none
    for (k, v) in kvs do
      if skip.contains k then continue
      let next ← match k, v with
        | "symbol", .num _ | "symbol", .str _ => some <$> canonicalSymbol symbols "a symbol key" v
        | "sym", .obj inner => do
          let nested ← symbolChanges symbols [] v
          if let some i := inner.get? "id" then
            return some ((nested.getD v).setObjVal! "id" (← canonicalSymbol symbols "a symbol literal" i))
          return nested
        | _, _ => symbolChanges symbols [] v
      if let some v' := next then changed := some ((changed.getD kvs).insert k v')
    return changed.map Json.obj
  | _ => return none

/-- A JSON value with each symbol identity at its canonical number, outside
the fields named in `skip`. -/
def renumberSymbols (symbols : Array Json) (skip : List String := []) (j : Json) : Except String Json := do
  return (← symbolChanges symbols skip j).getD j

/-- **A document at canonical symbol numbers**: its own symbol identities
renumbered by its own `symbols`, and each module document it carries
(`modules`) by that module's; an identity no document declares is refused. -/
def canonicalSymbols (doc : Json) : Except String Json := do
  let own ← renumberSymbols (documentSymbols doc) ["modules"] doc
  match doc.getObjVal? "modules" with
  | .ok (.arr ms) => return own.setObjVal! "modules" (.arr (← ms.mapM fun m => renumberSymbols (documentSymbols m) [] m))
  | _ => return own

/-- The symbol identities of documents and of the documents they carry. -/
def symbolIdentities (docs : List Json) : List Json :=
  docs.flatMap fun d => (documentSymbols d).toList ++ match d.getObjVal? "modules" with
    | .ok (.arr ms) => ms.toList.flatMap fun m => (documentSymbols m).toList
    | _ => []

/-- **Distinct identities have distinct numbers** over documents read
together, or the refusal naming two that share one. -/
def symbolNumbersApart (docs : List Json) : Except String Unit := do
  let mut seen : Std.HashMap Nat Json := {}
  for id in symbolIdentities docs do
    let n := symbolNumber id
    match seen.get? n with
    | some other =>
      if other != id then
        throw s!"two unique symbol declarations share one canonical number: {other.compress} and {id.compress}"
    | none => seen := seen.insert n id

/-- A program module a certified import may read: its artifact, the
module identity its declarations carry and the sha256 of the bytes lowered;
its document, as a fragment of that file; and the functions it could not
lower, each with the parser's reason. -/
structure ModuleAst where
  location : String
  sourceSha256 : String
  document : Json
  absent : List (String × Span × String)

def decodeModule (j : Json) : Except String ModuleAst := do
  fieldsExactly j ["location", "sourceSha256", "declarations", "init", "functions", "absent", "exportedBindings"]
  let location ← jStr (← jField j "location")
  let sha ← jStr (← jField j "sourceSha256")
  let absent ← (← jArr j "absent").mapM fun a => do
    fieldsExactly a ["name", "namePos", "reason"]
    let pos : Span ← match fromJson? (← jField a "namePos") with
      | .ok p => pure p
      | .error e => throw e
    return (← jStr (← jField a "name"), pos, ← jStr (← jField a "reason"))
  let exportedBindings ← jField j "exportedBindings"
  let document := Json.mkObj [("file", toJson location), ("sourceSha256", toJson sha),
    ("declarations", ← jField j "declarations"), ("init", ← jField j "init"),
    ("functions", ← jField j "functions"), ("modules", Json.arr #[]),
    ("omittedMentions", Json.arr #[]), ("exportedBindings", exportedBindings)]
  return ⟨location, sha, document, absent⟩

def decodeAstWithParams (j : Json) : Except String (List (Fn × List TypeParam)) := do
  fieldsExactly j ["file", "sourceSha256", "declarations", "init", "functions", "modules", "omittedMentions", "exportedBindings"]
  -- A document's modules are read apart from it (`planImports`).
  if !(← jArr j "modules").isEmpty then throw "a document's modules are read apart from it"
  let document ← jField j "declarations"
  fieldsExactly document ["roots", "definitions", "values", "symbols", "applications"]
  if !(← jArr document "roots").isEmpty || !(← jArr document "definitions").isEmpty ||
      !(← jArr document "values").isEmpty || !(← jArr document "symbols").isEmpty ||
      !(← jArr document "applications").isEmpty then
    throw "type declarations have no certified graph interpretation"
  (← jArr j "functions").mapM decodeFn

/-- The names code the lowering leaves out mentions (a census's omitted
functions and statements). -/
def decodeOmittedMentions (j : Json) : Except String (List String) := do
  (← jArr j "omittedMentions").mapM jStr

/-- Top-level binding names exported by the module (`export ...`, `export { ... }`,
and identifiers referenced by `export default ...`). -/
def decodeExportedBindings (j : Json) : Except String (List String) := do
  (← jArr j "exportedBindings").mapM jStr

/-- The module's top-level code, in source order. -/
def decodeInit (j : Json) : Except String (List Stmt) := do
  (← jArr j "init").mapM decodeStmt

end Verification.Fragment
