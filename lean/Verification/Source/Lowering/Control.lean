module

public import Verification.Source.Lowering.State
public import Verification.Source.Lowering.Types
public import Verification.Source.Lowering.Observations
public import Verification.Source.Lowering.Plans

public section

/-! Builds control transfers and their scope mappings. -/
namespace Verification.SourceElaboration
open CallEffects (Arrow RestArrow Contract Effect)
open Lean ProgramTyping PositiveRules ControlFlow CertificateProducer RequestJson
open Fragment LabelStore
open EquationGraphs (Tree)

section
variable {ι : Type} [Labels ι]

/-- Branch binding pushes the actual tested value. For a source variable test,
map that variable to the pushed value (the same immutable value), exposing its
proved singleton refinement. Other slots retain their ordinary identities. -/
def branchMapping (width : Nat) (tested : Option Nat) (target : Target) : Target :=
  ⟨target.label, some ((target.mapping.getD (List.range width)).map fun i =>
    if tested == some i then 0 else i+1)⟩

/-- Keep a pre-existing singleton fact rather than replacing it with the
branch witness. In particular, an impossible opposite edge must not force a
contradictory replacement of an otherwise valid immutable binding. -/
@[nospecialize] private def testedSlot (scope : List (ScopeBinding ι)) (Γ : List (Ty ι)) (cond : Fragment.Expr) : Option Nat :=
  do
    let (i, _) ← conditionVariable scope cond
    if Γ[i]? == some [Labels.tru] || Γ[i]? == some [Labels.fls] then none else some i

/-- Share polarity handling between conditionals and loop heads. The saved
condition is in slot zero. Only a syntactically identified immutable variable
may be replaced by the recovered Boolean witness. -/
@[nospecialize] def emitBranch (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree)) (cond : Fragment.Expr)
    (A : Ty Tree) (yes no : Target) : Compiler Target := do
  let G := SourceTypes.graph (← table)
  if let some (i, tag, equal) := conditionTag G scope Γ cond then
    let some C := Γ[i]? | throw "internal tag-guard slot mismatch"
    let adapt := fun t =>
      let mapped := branchMapping scope.length (some i) t
      ⟨mapped.label, some ((mapped.mapping.getD []).map
        (fun j => if j == 0 then 0 else j+1))⟩
    -- The source predicate has already run and all operand claims were checked.
    -- Reading the same immutable variable observes its tag without repeating
    -- any source expression or trusting the saved Boolean's annotation.
    return ← emitAt cond.span (.var (i+1))
      (.tagBind tag (adapt (if equal then yes else no)) (adapt (if equal then no else yes)))
      (A::Γ) C "tag-dispatch" (scope := held ⟨"",some cond.span⟩ :: scope)
  let tested := (testedSlot scope Γ cond).orElse fun _ =>
    match cond with
    | .read _ f (.var _ name) => do
      let j ← (valueSlot scope name).bind (longerWitness scope · f)
      if Γ[j]? == some [Labels.tru] || Γ[j]? == some [Labels.fls] then none else some j
    | _ => none
  -- Branch on the saved value; the edge maps discard its older copy and
  -- retain the new refinement slot supplied by branchBind.
  let adapt := fun t =>
    let mapped := branchMapping scope.length tested t
    ⟨mapped.label, some ((mapped.mapping.getD []).map
      (fun i => if i == 0 then 0 else i+1))⟩
  -- Negation is handled by swapping successors in compileCondition, so this
  -- dispatch always observes the saved operand itself, retaining its read link.
  -- A value that is not a Boolean is a condition by its truthiness.
  let transfer := if BranchRefinement.onlyBoolean G A then Continuation.branchBind (adapt yes) (adapt no)
    else .tagBind .truthy (adapt yes) (adapt no)
  emitAt cond.span (.var 0) transfer (A::Γ) A
    (scope := held ⟨"",some cond.span⟩ :: scope)

/-- Whether a condition holds an `Array.isArray` test. -/
def arrayTested : Fragment.Expr → Bool
  | .not _ e => arrayTested e
  | .logical _ _ l r => arrayTested l || arrayTested r
  | .shapeTest _ .isArray _ _ => true
  | _ => false

/-- What a call promises of its actual: a call whose callee's type holds a
promise signature (a type guard's, `asserts` false; an assertion function's,
`asserts` true), the callee a name, or a method or field of a name's object, of an
actual that is an immutable name. Of several promise signatures (overloads),
the first whose parameters hold the types of the actuals that are names. The
actual's slot and the promise's type filtered by the slot's
(`BranchRefinement.factFilter`), as the edge's refinement reads it; the graph
checker proves it from the callee's signature at the call
(`PromiseCalls.promiseCall_sound`). -/
@[nospecialize] def promiseNarrowing (G : PositiveGraphs.NormalGraph ι) (scope : List (ScopeBinding ι))
    (Γ : List (Ty ι)) (asserts : Bool) (e : Fragment.Expr) (original : String → String := id) :
    Option (Nat × Ty ι) := do
  let (callee, args) ← match e with
    | .call _ callee args [] [] _ | .invoke _ callee args [] [] => some (callee, args)
    | _ => none
  let slotType := fun (name : String) => do
    let i ← valueSlot scope (original name)
    return (i, ← Γ[i]?)
  -- The callee's signatures, as (parameters, result, effect).
  let sigs : List (List (Ty ι) × Ty ι × Effect) ← match callee with
    | .var _ f => do
      let (_, F) ← slotType f
      let [.arrs L _] := PositiveRules.expand G F | none
      pure (L.map fun s => (s.arguments, s.result, s.effect))
    | .read _ fld (.var _ o) => do
      let (_, O) ← slotType o
      match ProgramTyping.memberOf G O fld with
      | some m => pure (m.calls.map fun s => (s.arguments, s.result, s.effect))
      | none =>
        let F ← fieldRow G O fld
        let [.arrs L _] := PositiveRules.expand G F | none
        pure (L.map fun s => (s.arguments, s.result, s.effect))
    | _ => none
  let holds := fun (Ds : List (Ty ι)) => (args.zip Ds).all fun (a, D) => match a with
    | .var _ name => match slotType name with
      | some (_, A) => A.all D.contains
      | none => true
    | _ => true
  let promises := sigs.filterMap fun (Ds, T, effect) => match effect.promise, asserts with
    | some (.guards p), false | some (.asserts p), true => some (Ds, T, p)
    | _, _ => none
  let chosen := match promises with
    | [one] => [one]
    | _ => promises.filter fun (Ds, _, _) => holds Ds
  let (_, T, p) ← chosen.head?
  let .var _ name ← args[p]? | none
  let (j, A) ← slotType name
  return (j, BranchRefinement.factFilter G A T)

/-- The operands of the strict comparisons a condition's answer decides,
through negations and short-circuit operators. -/
def comparisonOperands : Fragment.Expr → List Fragment.Expr
  | .not _ e => comparisonOperands e
  | .logical _ _ a b => comparisonOperands a ++ comparisonOperands b
  | .arith _ .eq l r => [l, r]
  | _ => []

/-- Facts justified on the path to a short-circuit operand. Only immutable
source bindings are refined; every generated edge checks this candidate context.
A true conjunction / false disjunction establishes both operand outcomes. The
other outcome came from either operand: a slot both paths refine holds what
either refined it to (`joinContexts`), and any other slot keeps its input
type. A test of a field of an immutable binding's object refines the object
to the arms whose field can pass it (`fieldSlice`). A passed equality with a
singleton `single` names (`conditionSingletons`) leaves its operand that value
alone, which `tagMember` checks on the edge. A strict comparison that answered
`true` leaves an operand that is an immutable binding, or a field of one, the
union of its slices at the tags of the other operand's type (`equalityTags`,
the other's type from `Γ` or `typed`), as the comparison's yields state it
(`PromiseCalls.comparisonYield`). -/
@[nospecialize] def conditionContext (G : PositiveGraphs.NormalGraph ι) (scope : List (ScopeBinding ι)) (Γ : List (Ty ι))
    (cond : Fragment.Expr) (answer : Bool) (arrays : Option (Ty ι) := none)
    (single : Tag → Option ι := fun _ => none) (original : String → String := id)
    (kinds : List ι := []) (implied : String → List (Nat × Ty ι) := fun _ => [])
    (typed : Fragment.Expr → Option (Ty ι) := fun _ => none) : List (Ty ι) :=
  match cond with
  | .not _ e => conditionContext G scope Γ e (!answer) arrays single original kinds implied typed
  | .logical _ andOp left right =>
    if answer == andOp then
      conditionContext G scope (conditionContext G scope Γ left answer arrays single original kinds implied typed) right answer arrays single original kinds implied typed
    else
      joinContexts Γ (conditionContext G scope Γ left answer arrays single original kinds implied typed)
        (conditionContext G scope (conditionContext G scope Γ left (!answer) arrays single original kinds implied typed) right answer arrays single original kinds implied typed)
  | .arith _ .eq l r =>
    if !answer then Γ else
    let typeOf : Fragment.Expr → Option (Ty ι) := fun e => match e with
      | .var _ name => ((valueSlot scope name).bind (Γ[·]?)).orElse fun _ => typed e
      | e => typed e
    let narrow := fun (Δ : List (Ty ι)) (x y : Fragment.Expr) =>
      match (typeOf y).bind (PromiseCalls.equalityTags G) with
      | none => Δ
      | some tags => match x with
        | .var _ name => match valueSlot scope name with
          | some i => Δ.set i (PromiseCalls.memberSlotSlice G (Γ[i]?.getD []) tags true)
          | none => Δ
        | .read _ f (.var _ name) => match valueSlot scope name with
          | some i => Δ.set i (PromiseCalls.memberFieldSlice G (Γ[i]?.getD []) f tags true [])
          | none => Δ
        | _ => Δ
    narrow (narrow Γ l r) r l
  | .tagMember _ _ field tags onUndefined (.var _ saved) =>
    -- A family guard's test leaves the name's type, or its object's arms, as
    -- its answer's yields state them (`PromiseCalls.memberYield`); a saved
    -- operand, the name it was read from (`LoweringAtoms.memberNodes`).
    -- `undefined` answers no `true`, and where it throws, no `false` either
    -- (`guard-undefined`).
    let name := if (memberSlot scope (original saved)).isSome then original saved else saved
    match memberSlot scope name with
    | none => Γ
    | some i =>
      let A := Γ[i]?.getD []
      let A := if answer || onUndefined == .throws then BranchRefinement.tagSlice G A .isUndef false else A
      Γ.set i (match field with
        | none => PromiseCalls.memberSlotSlice G A tags answer
        | some f => PromiseCalls.memberFieldSlice G A f tags answer [])
  | _ =>
    let refineSlot := fun (A : Ty ι) (tag : Tag) (holds : Bool) =>
      match tag, holds, arrays with
      | .isArray, true, some R => arrayRefine G A R
      | _, _, _ =>
        let sliced := BranchRefinement.sourceRefine G kinds A tag holds
        match (if holds && !sliced.isEmpty then single tag else none) with
        | some l => [l]
        | none => sliced
    if let (true, some (j, T)) := (answer, promiseNarrowing G scope Γ false cond original) then Γ.set j T
    else if let some (i, tag, equal) := conditionTag G scope Γ cond then
      Γ.set i (refineSlot (Γ[i]?.getD []) tag (answer == equal))
    else if let some (i, f, tag, equal) := fieldConditionTag scope cond then
      -- The test's dispatch re-reads the field and records its link, which
      -- justifies the object's arms on the edge (`fieldSlice`, or `presentSlice`
      -- when the observation rules out `undefined`, so an optional key must be
      -- present).
      -- The longer path's witness, where the scope holds one, is the
      -- re-read (`compileConditionAtom`), which the test refines.
      let holds := answer == equal
      let Γ := match longerWitness scope i f with
        | some j => Γ.set j (refineSlot (Γ[j]?.getD []) tag holds)
        | none => Γ
      let slice := if BranchRefinement.excludesUndef (.tag tag holds)
        then BranchRefinement.presentSlice G (Γ[i]?.getD []) f tag holds
        else BranchRefinement.fieldSlice G (Γ[i]?.getD []) f tag holds
      Γ.set i slice
    else if let some i := testedSlot scope Γ cond then
      -- A tested Boolean is the outcome; any other tested value is of the
      -- labels its truthiness admits.
      if BranchRefinement.onlyBoolean G (Γ[i]?.getD []) then
        let Γ := Γ.set i (if answer then [Labels.tru] else [Labels.fls])
        -- A constant holding a condition's value, `true`: what the condition
        -- narrows (`constantImplications`), established on the edge by the
        -- constant's implications.
        match answer, cond with
        | true, .var _ name => (implied name).foldl (fun Γ (j, T) => Γ.set j T) Γ
        | _, _ => Γ
      else Γ.set i (BranchRefinement.sourceRefine G kinds (Γ[i]?.getD []) .truthy answer)
    else Γ
where
  /-- Two paths' contexts over the same slots: a slot either path leaves at
  its input type keeps it, and one both refine holds the labels of both. -/
  joinContexts (Γ L R : List (Ty ι)) : List (Ty ι) :=
    (List.range Γ.length).map fun j =>
      let g := Γ[j]?.getD []
      let l := L[j]?.getD g
      let r := R[j]?.getD g
      if l == g || r == g then g else l ++ r.filter fun a => !l.contains a

/-- The conditions a constant's implications are found for: a call (a
guard's), a test, and a conjunction of them. The producer finds the same
(`Refinement.implication_form`). -/
def implicationForm : Fragment.Expr → Bool
  | .call .. | .invoke .. | .tagMember .. | .shapeTest .. | .equality .. | .singletonTest .. | .inKeys .. => true
  | .arith _ op _ _ => op == .lt || op == .le || op == .gt || op == .ge || op == .eq
  | .logical _ true a b => implicationForm a && implicationForm b
  | _ => false

/-- What a constant holding a condition's value implies where it is `true`:
each slot holding a value (an immutable binding) the condition narrows
where it holds, at that narrowing. A proposal: the checker establishes it
through the constant's implications (`PromiseCalls.Implication`). -/
@[nospecialize] def constantImplications (G : PositiveGraphs.NormalGraph ι) (scope : List (ScopeBinding ι))
    (Γ : List (Ty ι)) (constants : List (String × Fragment.Expr)) (arrays : Option (Ty ι) := none)
    (single : Tag → Option ι := fun _ => none) (kinds : List ι := []) (name : String) : List (Nat × Ty ι) :=
  match constants.lookup name with
  | none => []
  | some init =>
    if !implicationForm init then [] else
    let narrowed := conditionContext G scope Γ init true arrays single id kinds
    (List.range Γ.length).filterMap fun j => do
      let b ← scope[j]?
      let .value := b.storage | none
      if b.source.name == name || b.witness.isSome then none
      let T ← narrowed[j]?
      if Γ[j]? == some T then none else some (j, T)

/-- The singleton label of each strict equality a condition's leaves test
whose passing leaves the operand that one value (`familyMember`): a string,
or a number other than a zero. -/
@[nospecialize] partial def conditionSingletons (G : PositiveGraphs.NormalGraph Tree)
    (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree)) : Fragment.Expr → Compiler (List (Tag × Tree))
  | .not _ e => conditionSingletons G scope Γ e
  | .logical _ _ l r => return (← conditionSingletons G scope Γ l) ++ (← conditionSingletons G scope Γ r)
  | e =>
    let tag? := (conditionTag G scope Γ e).map (·.2.1) <|> (fieldConditionTag scope e).map (·.2.2.1)
    match tag? with
    | some (.strEq s) => return [(.strEq s, ← lower (SourceTypes.use (.strLit s)))]
    | some (.numEq b) =>
      if b &&& 0x7fffffffffffffff != 0 then return [(.numEq b, ← lower (SourceTypes.use (.numLit b)))]
      else return []
    | _ => return []

/-- The lookup `conditionContext` reads singletons through. -/
def singletonOf (singles : List (Tag × Tree)) (tag : Tag) : Option Tree :=
  (singles.find? (·.1 == tag)).map (·.2)

/-- The fresh array an array pattern's rest collects from the array at slot
`obj` of `A`: the positions from `start` on, read into a spine. They are a
fixed list of reads where `A` is one tuple of required positions, whose
length is exact (`listT`); an array of any other length has a slice of
unknown length for its rest, which no list of reads is. The array is claimed
at the rest's span, like an array literal. The spine's term, the spine's
type and the array's claimed type. -/
@[nospecialize] def restArray (fc : SourceClaims.Function Tree) (A : Ty Tree) (obj start : Nat) (restPos : Span) :
    Compiler (Tm × Ty Tree × Ty Tree) := do
  let G := SourceTypes.graph (← table)
  let some S := spineOf G A | throw "an array rest needs one array contract: over a union of arrays of different lengths its rest is a slice of a length known only at run time"
  let [.list T []] := PositiveRules.expand G S | throw restOfUnknownLength
  if !T.optional.isEmpty || T.rest.isSome then throw restOfUnknownLength
  let C ← claimAt fc restPos
  let some Sr := spineOf (SourceTypes.graph (← table)) C | throw "an array rest needs an array claim"
  let n := T.required.length - start
  -- Each read runs where the rest is collected, after earlier pattern
  -- defaults. Its value is saved before the next read; the allocation
  -- then consumes only value slots, as an array literal does.
  let reads ← (List.range n).mapM fun j => do
    return Tm.elemAt (.readAt SourceTypes.spineField (.var (obj+j))) (← indexTerm (start + j))
  let _ ← arrayObject Sr
  let spine := reads.foldr Tm.letE (.arrLit ((List.range n).map fun j => .var (n-1-j)))
  return (spine, Sr, C)

/-- A slice rest's collection: the call of its `%RestFrom:k%`, `k` the
rest's index, on the array at slot `obj`, after the pattern's reads and
defaults (`Fragment.restFromName`). The array is claimed at the rest's span
with the call's instance. -/
@[nospecialize] def sliceCall (scope : List (ScopeBinding ι)) (obj k : Nat) : Except String Tm := do
  let some (i, _) := resolve scope (Fragment.restFromName k)
    | throw "internal lowering error: a slice rest without its intrinsic"
  return Tm.call (.var i) [.var obj]

/-- What a literal position of an array reads, by the array's contract: a
required position reads at its type, an optional or rest position at its type
or `undefined`, and a position no contract names is refused. A union of
array contracts reads at the union of their positions. -/
@[nospecialize] def positionRead (G : PositiveGraphs.NormalGraph Tree) (A : Ty Tree) (i : Nat) :
    Compiler (Ty Tree) := do
  -- The index is a literal of the read, typed at its singleton; the producer
  -- finds that singleton among the request's types.
  let label ← lower (SourceTypes.use (.numLit (bitsOfNat i)))
  recordHints [label]
  let alts ← (PositiveRules.expand G A).mapM fun c => do
    let spine ← match c with
      | .refs fs [] vs _ _ _ _ => match (Stored.views fs).lookup SourceTypes.spineField <|> vs.lookup SourceTypes.spineField with
        | some S => pure S
        | none => throw "an array pattern requires an array contract"
      | _ => throw "an array pattern requires an array contract"
    (PositiveRules.expand G spine).mapM fun c => do
      let .list T [] := c | throw "an array pattern requires an array contract"
      match T.required[i]?, ProgramTyping.positionTy T i with
      | some E, _ => pure E
      | none, some E => pure (E ++ [Labels.undef])
      | none, none =>
        -- A mutable tuple may have grown past its positions: `push` is
        -- allowed on it, so a position past them holds whatever was pushed.
        if T.readonly then throw s!"position {i} is outside the array's contract"
        else throw s!"position {i} is past the positions of a mutable tuple, which `push` may have extended with a value its type does not state there (TypeScript reads it as `undefined`, which is unsound)"
  pure alts.flatten.flatten.eraseDups


private instance : Hashable Descriptor := ⟨fun d => hash (d.name, d.span)⟩

/-- A jump from `scope` to a target over `targetScope`: the target's slots,
read through its own mapping, found in `scope` by descriptor, else by name
(an anonymous slot has no name of its own to be found by). -/
@[nospecialize] def jumpTo (scope : List (ScopeBinding Tree)) (target : Target) (targetScope : List (ScopeBinding Tree)) :
    Compiler Target := do
  -- Each descriptor's first slot, found in one pass, and each name's where
  -- a descriptor is not found.
  let bySource := scope.zipIdx.foldl (init := ({} : Std.HashMap Descriptor Nat))
    fun ds (b, i) => ds.insertIfNew b.source i
  let byName : Thunk (Std.HashMap String Nat) := Thunk.mk fun _ =>
    scope.zipIdx.foldl (init := {}) fun ns (b, i) => ns.insertIfNew b.source.name i
  let slots ← targetScope.mapM fun b =>
    match bySource[b.source]? with
    | some i => pure i
    | none => match byName.get[b.source.name]? with
      | some i => pure i
      | none => throw s!"internal lowering error: lost binding '{b.source.name}'"
  let slots := slots.toArray
  return ⟨target.label, some ((target.mapping.getD (List.range targetScope.length)).map
    fun i => slots[i]?.getD 0)⟩

end
end Verification.SourceElaboration
