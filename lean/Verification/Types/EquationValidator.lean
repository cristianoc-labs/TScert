module

public import Verification.Types.EquationGraphs

@[expose] public section

/-! The equation validator (RECURSIVE-EQUATIONS §2, §5): raw heads,
as a decoder or a lowering produces them, become `Equations` only when every
template is scoped, lexical and constructor-headed, every meet is in normal
form, and every parameter declares its kind. A refusal names the
head and the position. The checks decide the very predicates the kernel types
carry (`Tree.scoped`, `Tree.lexical`, `RowTemplate.wellBound`); the located
diagnosis only explains a refusal. -/
namespace Verification.EquationGraphs
open PositiveGraphs PositiveNormalization CallEffects

/-- Whether parts are in canonical order: each at most the next. -/
def canonicalOrder (ts : List Tree) : Bool :=
  (ts.zip ts.tail).all fun (a, b) => compare a b != .gt

/- Meet normal form at every meet: at least one part, in canonical order.
A singleton meet preserves the value-only interpretation of intersections.
Flatness is part of scoping. -/
mutual
def Tree.meetNormal : Tree → Bool
  | .app _ args | .bound _ args _ => args.meetNormal
  | .meet ps => decide (1 ≤ ps.toList.length) && canonicalOrder ps.toList && ps.meetNormal
  | .argument _ | .local _ | .var .. => true
def Types.meetNormal : Types → Bool
  | .nil => true
  | .cons t ts => t.meetNormal && ts.meetNormal
def Args.meetNormal : Args → Bool
  | .nil => true
  | .cons ts args => ts.meetNormal && args.meetNormal
end

/-- Where a tree may occur: a closed label, a template operand, or a template
bound (which cannot name a local). -/
inductive Place where
  | label
  | operand
  | bound
  deriving DecidableEq

/- The first problem in a tree, if any, as a located message. It explains
why `Tree.scoped`, `Tree.lexical` or `Tree.meetNormal` fails. -/
mutual
def Tree.problem (sig : Signature) (parameters locals : Nat) (place : Place) : Tree → Option String
  | .app h args =>
    match sig[h]? with
    | none => some s!"application of unknown head {h}"
    | some hd =>
      if args.toList.length != hd.parameters then
        some s!"head {h} takes {hd.parameters} arguments, given {args.toList.length}"
      else (args.problem sig parameters locals place 0).map (s!"head {h} " ++ ·)
  | .bound h args i =>
    if place != .label then some s!"owned parameter of head {h} in a template" else
    match sig[h]? with
    | none => some s!"owned parameter of unknown head {h}"
    | some hd =>
      if args.toList.length != hd.parameters then
        some s!"head {h} takes {hd.parameters} arguments, given {args.toList.length}"
      else if hd.binders.length ≤ i then
        some s!"head {h} binds {hd.binders.length} locals, slot {i} named"
      else (args.problem sig parameters locals place 0).map (s!"parameter of head {h} " ++ ·)
  | .argument i =>
    if place == .label then some s!"placeholder arg {i} in a closed label"
    else if parameters ≤ i then some s!"arg {i} out of range: {parameters} parameters"
    else none
  | .local i =>
    if place == .label then some s!"placeholder local {i} in a closed label"
    else if place == .bound then some s!"local {i} in a bound, which is read outside the scheme"
    else if locals ≤ i then some s!"local {i} out of range: {locals} locals"
    else none
  | .var .. => if place != .label then some "family variable in a template" else none
  | .meet ps =>
    if ps.toList.isEmpty then some "meet of no parts: at least one"
    else if ps.toList.any Tree.isMeet then some "meet with a meet as a part: parts are flat"
    else if !canonicalOrder ps.toList then some "meet parts not in canonical order"
    else (ps.problem sig parameters locals place 0).map ("meet " ++ ·)
def Types.problem (sig : Signature) (parameters locals : Nat) (place : Place) (index : Nat) :
    Types → Option String
  | .nil => none
  | .cons t ts => (t.problem sig parameters locals place).map (s!"part {index}: " ++ ·) <|>
      (ts.problem sig parameters locals place (index + 1))
def Args.problem (sig : Signature) (parameters locals : Nat) (place : Place) (index : Nat) :
    Args → Option String
  | .nil => none
  | .cons ts args => (ts.problem sig parameters locals place 0).map (s!"argument {index} " ++ ·) <|>
      (args.problem sig parameters locals place (index + 1))
end

/-- A closed tree as a label: scoped with no placeholders, and every meet in
normal form. -/
def Label.ofTree? (t : Tree) : Option (Label sig) :=
  if h : t.scoped sig 0 0 = true ∧ t.meetNormal = true then some ⟨t, h.1⟩ else none

/-- `Label.ofTree?` with the scope check over the signature as an array. -/
def Label.ofTreeIn? (headers : Array Header) (hh : headers = sig.toArray) (t : Tree) :
    Option (Label sig) :=
  if h : t.scopedIn headers 0 0 = true ∧ t.meetNormal = true then
    some ⟨t, by rw [hh, Tree.scopedIn_toArray] at h; exact h.1⟩
  else none

/-- A closed tree as a label, or the located reason it is not one; the scope
check reads the signature as an array. -/
def Label.ofTreeIn (sig : Signature) (headers : Array Header) (hh : headers = sig.toArray)
    (t : Tree) : Except String (Label sig) :=
  match Label.ofTreeIn? headers hh t with
  | some l => .ok l
  | none => .error ((t.problem sig 0 0 .label).getD "not a closed label")

/-- A head as a decoder or a lowering states it: its signature entry and its
body, whose operands are unions of trees. `name` is diagnostic only. -/
structure RawHead where
  name : String
  header : Header
  body : GraphRow Tree (List Tree)
  deriving Repr

def expressionOf? (sig : Signature) (h : Header) (t : Tree) : Option (Expression sig h) :=
  if hv : t.scoped sig h.parameters h.binders.length = true ∧ t.lexical true = true then
    some ⟨t, hv⟩ else none

def referenceOf? (sig : Signature) (h : Header) (t : Tree) : Option (Reference sig h) :=
  (expressionOf? sig h t).bind fun e => if hs : e.1.single = true then some ⟨e, hs⟩ else none

/-- The first problem among a row's operands, located. -/
def operandsProblem (sig : Signature) (h : Header) (place : Place) (what : String)
    (ops : List (List Tree)) : Option String :=
  ops.zipIdx.findSome? fun (U, oi) => U.zipIdx.findSome? fun (t, ti) =>
    (t.problem sig h.parameters h.binders.length place <|>
      (if t.meetNormal then none else some "meet not in normal form")).map
      (s!"{what} operand {oi} label {ti}: " ++ ·)

/-- Why a raw body is no template of its header, located. -/
def templateProblem (sig : Signature) (h : Header) : GraphRow Tree (List Tree) → Option String
  | .clauses cs =>
    if !h.binders.isEmpty then some s!"a clause row binds no locals, {h.binders.length} declared"
    else cs.zipIdx.findSome? fun (c, ci) => operandsProblem sig h .operand s!"clause {ci}" c.operands
  | .scheme bs sigs bounds rests _ _ =>
    if bs != (List.range h.binders.length).map Tree.local then
      some s!"a scheme binds exactly its {h.binders.length} locals, in order"
    else
      (sigs.zipIdx.findSome? fun (a, si) =>
        operandsProblem sig h .operand s!"signature {si}" a.operands) <|>
      (bounds.zipIdx.findSome? fun ((b, T), bi) =>
        (if bs.contains b then none else some s!"bound {bi}: not on a binder of the scheme") <|>
        operandsProblem sig h .bound s!"bound {bi}" [T]) <|>
      (rests.zipIdx.findSome? fun (r, ri) =>
        operandsProblem sig h .operand s!"variadic signature {ri}" r.operands)
  | .param .. => some "a parameter row is no template: parameters come from applications"
  | .meet .. => some "a meet row is no template: intersections are meet labels"

def toTemplateRow (sig : Signature) (head : Fin sig.length) :
    GraphRow Tree (List Tree) → RowTemplate sig head
  | .clauses cs => .clauses (cs.map (Clause.map (·.filterMap (expressionOf? sig sig[head]))))
  | .scheme bs sigs bounds rests resolution construct =>
    .scheme (bs.filterMap (referenceOf? sig sig[head]))
      (sigs.map (Arrow.map (·.filterMap (expressionOf? sig sig[head]))))
      (bounds.filterMap fun (b, T) =>
        (referenceOf? sig sig[head] b).map (·, T.filterMap (expressionOf? sig sig[head])))
      (rests.map (RestArrow.map (·.filterMap (expressionOf? sig sig[head])))) resolution construct
  | .param .. | .meet .. => .clauses []

def eraseRow (row : RowTemplate sig head) : GraphRow Tree (List Tree) :=
  row.map (fun r => r.1.1) (·.map (·.1))

/-- A raw body as a template of its head: converted, then required to be
exactly the raw body (nothing dropped), in normal form, and well bound. -/
def templateOf? (sig : Signature) (head : Fin sig.length) (raw : GraphRow Tree (List Tree)) :
    Except String (Template sig head) :=
  match templateProblem sig sig[head] raw with
  | some e => .error e
  | none =>
    let row := toTemplateRow sig head raw
    if eraseRow row != raw then .error "a label is not well formed"
    else if !(raw.operands.all (·.all Tree.meetNormal)) then .error "a meet is not in normal form"
    else if hw : row.wellBound head = true then .ok ⟨row, hw⟩
    else .error "the row does not bind exactly its locals"

/-- A head's parameter kinds: one per parameter. -/
def kindProblem (h : Header) : Option String :=
  if h.kinds.length == h.parameters then none
  else some s!"{h.kinds.length} parameter kinds for {h.parameters} parameters"

/-- **The equation validator.** Raw heads become equations only when every
head declares a kind per parameter and every body is a template
of its header (`templateOf?`). A refusal names the head. -/
def Equations.ofRaw (heads : List RawHead) : Except String Equations :=
  let sig : Signature := heads.map (·.header)
  let raw (i : Fin sig.length) : GraphRow Tree (List Tree) :=
    (heads[i.val]'(by simpa [sig] using i.isLt)).body
  let located := (List.finRange sig.length).findSome? fun i =>
    let hd := heads[i.val]'(by simpa [sig] using i.isLt)
    ((kindProblem hd.header) <|>
      (match templateOf? sig i (raw i) with
       | .error e => some e
       | .ok _ => none)).map (s!"head {i.val} ({hd.name}): " ++ ·)
  match located with
  | some e => .error e
  | none =>
    if hall : ∀ i : Fin sig.length, (templateOf? sig i (raw i)).toOption.isSome = true then
      .ok { signature := sig, body := fun i => (templateOf? sig i (raw i)).toOption.get (hall i) }
    else .error "equations: a head is not a template"

/-- The same equations, each template read once, each nullary head's row
computed once, and each row of an application at arguments or a meet that a
nullary head's row names computed at most once: `Equations.ofRaw` states a head's template as the validator's
result at that head, which reading a row would otherwise recompute, and
checking reads the rows of named types at every step. -/
def Equations.memo (E : Equations) : Equations :=
  let templates : Array ((h : Fin E.signature.length) × Template E.signature h) :=
    (List.finRange E.signature.length).toArray.map fun h => ⟨h, E.body h⟩
  let body : (h : Fin E.signature.length) → Template E.signature h := fun h =>
    match templates[h.val]? with
    | some ⟨g, t⟩ => if e : g = h then e ▸ t else E.body h
    | none => E.body h
  let rows : Array (Option { p : Label E.signature × GraphRow (Label E.signature) //
      p.2 = rowFrom E.signature body p.1 }) :=
    (List.range E.signature.length).toArray.map fun h =>
      if hs : (Tree.app h .nil).scoped E.signature 0 0 = true then
        some ⟨(⟨.app h .nil, hs⟩, rowFrom E.signature body ⟨.app h .nil, hs⟩), rfl⟩
      else none
  -- The nullary heads whose row is one literal, by that literal.
  let literals : Std.HashMap LitKey (Label E.signature) :=
    rows.foldl (fun m r => match r with
      | some p => match p.1.2 with
        | .clauses [.numLit b] => m.insert (.num b) p.1.1
        | .clauses [.strLit s] => m.insert (.str s) p.1.1
        | _ => m
      | none => m) {}
  -- The nullary head whose row is the one clause `int`.
  let intLabel : Option (Label E.signature) :=
    rows.toList.findSome? fun r => match r with
      | some p => match p.1.2 with
        | .clauses [.int] => some p.1.1
        | _ => none
      | none => none
  -- The applications at arguments and the meets the nullary heads' rows
  -- name, each one's row computed when first read.
  let named : Std.HashMap Tree { p : Label E.signature × Thunk (GraphRow (Label E.signature)) //
      p.2.get = rowFrom E.signature body p.1 } :=
    rows.foldl (fun m r => match r with
      | some p => p.1.2.operands.foldl (fun m ts => ts.foldl (fun m l => match l.1 with
          | .app _ (.cons ..) | .meet _ =>
            if m.contains l.1 then m else m.insert l.1 ⟨(l, Thunk.mk fun _ => rowFrom E.signature body l), rfl⟩
          | _ => m) m) m
      | none => m) {}
  { signature := E.signature, body, builtins := E.builtins, domain := E.domain
    headForms := Array.ofFn (fun h => (body h).1.form)
    headForms_ok := by
      intro h f he
      simpa [h.isLt] using he.symm
    literal := fun k => literals[k]?
    intLabel
    named := rows.toList.filterMap (·.map (·.1.1)) ++ named.toList.map (·.2.1.1)
    cached := fun l => match l.1 with
      | .app h .nil => match rows[h]? with
        | some (some p) => if l = p.1.1 then some p.1.2 else none
        | _ => none
      | t => match named[t]? with
        | some p => if l = p.1.1 then some p.1.2.get else none
        | none => none
    cached_row := by
      intro l r h
      split at h
      · split at h
        · next p _ =>
          split at h
          · next hl =>
            simp only [Option.some.injEq] at h
            rw [← h, p.2, ← hl]
          · contradiction
        · contradiction
      · split at h
        · next p _ =>
          split at h
          · next hl =>
            simp only [Option.some.injEq] at h
            rw [← h, p.2, ← hl]
          · contradiction
        · contradiction }

end Verification.EquationGraphs
