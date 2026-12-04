module

public import Verification.Semantics.Calculus.SafeIntegers
public import Verification.Semantics.Footprints.Linear

@[expose] public section

/-! # The step rules, as data

The rules of the note "Tolerant frames" (§6) for the arithmetic steps, the
string steps, the library functions and the typed array's steps, each
stated once as an
`ArithRule`: the operation, each operand's domain, the constant operand's
side condition and normalisation, the premises and the conclusion as
linear facts over the operands, the result and their lengths, with
coefficients computed from the bound constant, the result's domain, the
conclusion's element atoms, the effect, the trust and the paper's display.
`rules` lists them in the paper's order.

`ArithRule.Sound` is the soundness of one rule against the calculus: for
operand values in their domains meeting the premises, where the operation
gives a value, the value lies in the result's domain and meets the
conclusion. `rules_sound` proves it of every proved rule of `rules`; an
assumed rule names the native contracts it rests on.

The pass's producer (`IndexWrites.linearAtoms`) and the paper's derivation
(`Parity.Derivation.arith`) instantiate the numeric rules through one
substitution (`RuleFact.instantiate`) and one interpretation lemma
(`RuleFact.instantiate_holds`); their string facts are the string rules'
entries substituted (`Parity.Bridges.concatAtoms_entry` and its
neighbours). The verifier exports the rules with the declaration that
states each and its evidence (`RuleExport.ruleEntries`,
`verifier --export rules arithmetic`). -/
namespace Verification.ArithmeticRules
open Verification.SafeIntegers Verification.IndexNumbers Float.Model Float.Model.UnpackedFloat

/-! ## The datum -/

/-- A variable of an operation, the term a fact reads it at being its value. -/
inductive Base where
  | left | right | third | result
  deriving DecidableEq, Repr

/-- A rule's variables: its left operand, its right operand (or the
constant), its third operand (an element write's value), and its result,
each read at its value; and the length of any of them, `|x|`: a string's
UTF-16 length, a typed array's fixed length or an array's spine length, as
the variable's sort says. -/
inductive RuleVar where
  | left | right | third | result
  | len (x : Base)
  deriving DecidableEq, Repr

/-- The values an operand or a result ranges over: a safe integer, its
integer value the variable's, any number, which gives the variable no
value a fact may read, a string, an array, a typed array, or any value. -/
inductive Domain where
  | safeInteger | number | string | array | typedArray | value
  deriving DecidableEq, Repr

/-- A double in a domain, at an integer value; no double is a string or
an object. -/
def Domain.Admits : Domain → UInt64 → Int → Prop
  | .safeInteger, b, i => SafeInt b i
  | .number, _, _ | .value, _, _ => True
  | .string, _, _ | .array, _, _ | .typedArray, _, _ => False

/-- A value in a domain, at an integer value and a length: a safe integer's
double; any number's; a string whose UTF-16 length `n` is at most
`maxStringLength`. An object is admitted by a heap, which the datum's
soundness, over values, does not read: a rule over an object is assumed. -/
def Domain.AdmitsVal : Domain → Tm → Int → Int → Prop
  | .safeInteger, t, i, _ => ∃ b, t = .num b ∧ SafeInt b i
  | .number, t, _, _ => ∃ b, t = .num b
  | .string, t, _, n => ∃ s, t = .str s ∧ (utf16Units s).length ≤ maxStringLength ∧ n = (utf16Units s).length
  | .array, _, _, _ | .typedArray, _, _, _ => False
  | .value, _, _, _ => True

/-- How a rule reads its constant: as itself, or as a shift count, the
constant's `ToUint32` modulo 32 (`arithBits` on `<<`, `>>` and `>>>`). -/
inductive Normalisation where
  | identity | shiftCount
  deriving DecidableEq, Repr

/-- The constant as the rule reads it. For a safe integer `d`, the shift
count `d mod 32` is `ToUint32(d) mod 32` (`shiftCount_toUint32`). -/
def Normalisation.apply : Normalisation → Int → Int
  | .identity, d => d
  | .shiftCount, d => d % 32

/-- A constant operand: a safe integer, a literal or a value known to be
constant, within the bounds of its side condition, read by its
normalisation. -/
structure Constant where
  lower : Option Int
  upper : Option Int
  normalisation : Normalisation
  deriving DecidableEq, Repr

/-- The side condition of a constant: within its stated bounds. -/
def Constant.admits (c : Constant) (d : Int) : Bool :=
  (c.lower.all (· ≤ d)) && (c.upper.all (d ≤ ·))

/-- A right operand: an operand of a domain, a constant, or none, for an
operation of one operand. -/
inductive Right where
  | operand (d : Domain)
  | constant (c : Constant)
  | absent
  deriving DecidableEq, Repr

/-- A right operand's double in its domain, at an integer value: a
constant is a safe integer meeting its side condition. -/
def Right.Admits : Right → UInt64 → Int → Prop
  | .operand d, b, i => d.Admits b i
  | .constant c, b, i => SafeInt b i ∧ c.admits i = true
  | .absent, _, _ => True

/-- A right operand's value in its domain, at an integer value and length. -/
def Right.AdmitsVal : Right → Tm → Int → Int → Prop
  | .operand d, t, i, n => d.AdmitsVal t i n
  | .constant c, t, i, _ => ∃ b, t = .num b ∧ SafeInt b i ∧ c.admits i = true
  | .absent, _, _, _ => True

/-- The value a rule's coefficients read: the normalised constant, `0` for
a rule without one. -/
def Right.bound : Right → Int → Int
  | .operand _, _ | .absent, _ => 0
  | .constant c, d => c.normalisation.apply d

/-- A coefficient computed from the bound constant `k`:
`lit + byConstant·k + byPower·2^k`. -/
structure Coef where
  lit : Int := 0
  byConstant : Int := 0
  byPower : Int := 0
  deriving DecidableEq, Repr

def Coef.eval (c : Coef) (k : Int) : Int := c.lit + c.byConstant * k + c.byPower * 2 ^ k.toNat

/-- A linear fact over a rule's variables, `Σ aᵢ·vᵢ ≤ b`. -/
structure RuleFact where
  terms : List (RuleVar × Coef)
  bound : Coef
  deriving DecidableEq, Repr

/-- A fact's left side at a valuation. -/
def sumTerms (k : Int) (v : RuleVar → Int) : List (RuleVar × Coef) → Int
  | [] => 0
  | (x, a) :: t => a.eval k * v x + sumTerms k v t

def RuleFact.Holds (F : RuleFact) (k : Int) (v : RuleVar → Int) : Prop :=
  sumTerms k v F.terms ≤ F.bound.eval k

/-- **An operation** a rule states: one of the calculus's binary operators
(`binop`), a string's length read (`Step.lenStr`) and element read
(`Step.elemStr`), and a typed array's length read, element read and element
write (the natives `%ByteLength%`, `%ByteAt%` and `%ByteSet%`). -/
inductive Operation where
  | binary (op : Arith)
  | strLength | strRead
  | viewLength | viewRead | viewWrite
  /-- A call of a library method of the receiver `left`, at the arguments
  `right` and `third`, one of `methods` (the rule holds of each), the first
  argument a position in the receiver where `indexed`. -/
  | call (methods : List String) (indexed : Bool)
  /-- A construction of a library class at the argument `left`. -/
  | construct
  deriving DecidableEq, Repr

/-- **The value an operation gives** on its operands, the calculus's: `binop`,
a string's length where the string is within `maxStringLength` (a longer
model string throws), and the code unit at a numeric index. A typed array's
operations read the heap, which this function of values does not: they have
none here, and their rules are assumed. -/
def Operation.eval : Operation → Tm → Tm → Tm → Option Tm
  | .binary op, a, b, _ => binop op a b
  | .strLength, .str s, _, _ =>
    if (utf16Units s).length ≤ maxStringLength then some (.num (bitsOfNat (utf16Units s).length)) else none
  | .strRead, .str s, .num i, _ => some (codeUnitAt s i)
  | _, _, _, _ => none

/-- Whether an operation's value is a function of its operands' values. -/
def Operation.evaluates : Operation → Bool
  | .binary _ | .strLength | .strRead => true
  | .viewLength | .viewRead | .viewWrite | .call _ _ | .construct => false

/-- An atom of a rule's conclusion beyond linear facts: the element at an
index of a collection is a variable's value, converted to the typed array's
format where `converted` (`ViewFormat.conv`); and every other index of the
collection reads what it read before the step. -/
inductive RuleAtom where
  | elem (coll index value : RuleVar) (converted : Bool)
  | othersKept (coll index : RuleVar)
  /-- Where the first fact holds, the second does. -/
  | implies (hyp concl : RuleFact)
  deriving DecidableEq, Repr

/-- A region of an effect, the Tolerant frames note's grammar: the spines (`st`), the views
(`vw`), the values (`val`), and a variable's spine, cells, field or fields. -/
inductive Region where
  | st | vw | val
  | spine (x : RuleVar) | cells (x : RuleVar) | field (x : RuleVar) (f : String) | fields (x : RuleVar)
  deriving DecidableEq, Repr

/-- A change of a region, the Tolerant frames note's grammar. -/
inductive Change where
  | keep | init | scalar | extend | grow | any
  deriving DecidableEq, Repr

/-- How a rule is established: by its soundness theorem, or assumed of the
host, resting on the named native contracts. -/
inductive Trust where
  | proved
  | assumed (contracts : List String)
  deriving DecidableEq, Repr

/-- The paper's display a rule's row belongs to (presentation only). -/
inductive Display where
  | arithmetic | strings | views | library
  deriving DecidableEq, Repr

/-- **A rule** of a step: the paper's name (several triples of one rule
share it), the operation, the operands' domains, the premises, the result's
domain, the conclusion's linear facts and atoms, the effect, the trust and
the paper's display. -/
structure ArithRule where
  name : String
  op : Operation
  left : Domain
  right : Right
  third : Option Domain := none
  premises : List RuleFact
  result : Domain
  conclusion : List RuleFact
  atoms : List RuleAtom := []
  effect : List (Region × Change) := []
  /-- The result is a fresh allocation, which the effect does not name. -/
  allocates : Bool := false
  trust : Trust := .proved
  display : Display := .arithmetic
  deriving DecidableEq, Repr

/-- The sort a rule's variable ranges over. -/
inductive VarSort where
  | num | safeInt | string | array | typedArray | value
  deriving DecidableEq, Repr

/-- The values of a domain, as a sort. -/
def Domain.sort : Domain → VarSort
  | .safeInteger => .safeInt
  | .number => .num
  | .string => .string
  | .array => .array
  | .typedArray => .typedArray
  | .value => .value

/-- What a rule's variable is: an operand, the index of an element
operation, the value an element write stores, a constant, or the result. -/
inductive Role where
  | operand | index | written | argument | constant | result
  deriving DecidableEq, Repr

/-- Whether an operation reads or writes an element at its right operand. -/
def Operation.indexed : Operation → Bool
  | .strRead | .viewRead | .viewWrite => true
  | .call _ indexed => indexed
  | _ => false

/-- Whether an operation is a library function's call or construction,
whose operands other than the receiver are its arguments. -/
def Operation.library : Operation → Bool
  | .call _ _ | .construct => true
  | _ => false

/-- **A rule's variables with their roles and sorts**: each operand of its
domain's sort, the right one an index where the operation is indexed, a
constant a safe integer (`Right.AdmitsVal`), the third operand the written
value, and the result of its domain's sort. -/
def ArithRule.variables (r : ArithRule) : List (RuleVar × Role × VarSort) :=
  [(.left, if r.op = .construct then .argument else .operand, r.left.sort)] ++
    (match r.right with
     | .operand d => [(.right, if r.op.indexed then .index else if r.op.library then .argument else .operand, d.sort)]
     | .constant _ => [(.right, .constant, .safeInt)]
     | .absent => []) ++
    (match r.third with
     | some d => [(.third, if r.op.library then .argument else .written, d.sort)]
     | none => []) ++
    [(.result, .result, r.result.sort)]

/-- A valuation with the result set to `y`. -/
def resultAt (v : RuleVar → Int) (y : Int) : RuleVar → Int
  | .result => y
  | x => v x

/-- A valuation with the result at `y` and its length at `n`. -/
def resultAtLen (v : RuleVar → Int) (y n : Int) : RuleVar → Int
  | .result => y
  | .len .result => n
  | x => v x

theorem resultAtLen_self (v : RuleVar → Int) (y : Int) : resultAtLen v y (v (.len .result)) = resultAt v y := by
  funext x; cases x with
  | len b => cases b <;> rfl
  | _ => rfl

/-- **A rule's soundness against the calculus**: for operand values `a`,
`b` and `c` in their domains at the values and lengths `v`, meeting the
premises, where the operation gives a value `u` (a normal return), `u` lies
in the result's domain at a value `y` and length `n`, and the conclusion
holds with the result at `y` and `n`. An operation without a value here
(`Operation.evaluates`) makes it hold of no step: a proved rule has an
operation that evaluates (`rules_evaluate`). -/
def ArithRule.Sound (r : ArithRule) : Prop :=
  ∀ (a b c u : Tm) (v : RuleVar → Int),
    r.left.AdmitsVal a (v .left) (v (.len .left)) → r.right.AdmitsVal b (v .right) (v (.len .right)) →
    (∀ d, r.third = some d → d.AdmitsVal c (v .third) (v (.len .third))) →
    (∀ F ∈ r.premises, F.Holds (r.right.bound (v .right)) v) →
    r.op.eval a b c = some u →
    ∃ y n, r.result.AdmitsVal u y n ∧ ∀ F ∈ r.conclusion, F.Holds (r.right.bound (v .right)) (resultAtLen v y n)

/-- **A binary rule's soundness on the doubles of numbers**: for operand
doubles `a` and `b` in their domains at the values `v`, meeting the
premises, the result `arithBits` computes lies in the result's domain at a
value `y`, and the conclusion holds with the result at `y`. -/
def ArithRule.SoundBits (r : ArithRule) (o : Arith) : Prop :=
  ∀ (a b : UInt64) (v : RuleVar → Int),
    r.left.Admits a (v .left) → r.right.Admits b (v .right) →
    (∀ F ∈ r.premises, F.Holds (r.right.bound (v .right)) v) →
    ∃ y, r.result.Admits (arithBits o a b) y ∧
      ∀ F ∈ r.conclusion, F.Holds (r.right.bound (v .right)) (resultAt v y)

/-! ## The rules -/

/-- `Σ aᵢ·vᵢ ≤ b` with integer coefficients. -/
def fact (terms : List (RuleVar × Int)) (b : Int) : RuleFact :=
  ⟨terms.map fun (x, a) => (x, { lit := a }), { lit := b }⟩

/-- The shift count `d`, read modulo 32. -/
def shiftCount : Constant := ⟨none, none, .shiftCount⟩

/-- A factor, any safe integer read as itself. -/
def factor : Constant := ⟨none, none, .identity⟩

/-- The largest safe integer, `M = 2^53 − 1`. -/
def maxSafeInt : Int := 2 ^ 53 - 1

/-- **Add**: `|x + x'| ≤ M` gives `y = x + x'`. -/
def add : ArithRule where
  name := "Add"
  op := .binary .add
  left := .safeInteger
  right := .operand .safeInteger
  premises := [fact [(.left, -1), (.right, -1)] maxSafeInt, fact [(.left, 1), (.right, 1)] maxSafeInt]
  result := .safeInteger
  conclusion := [fact [(.result, 1), (.left, -1), (.right, -1)] 0, fact [(.result, -1), (.left, 1), (.right, 1)] 0]

/-- **Sub**: `|x − x'| ≤ M` gives `y = x − x'`. -/
def sub : ArithRule where
  name := "Sub"
  op := .binary .sub
  left := .safeInteger
  right := .operand .safeInteger
  premises := [fact [(.left, -1), (.right, 1)] maxSafeInt, fact [(.left, 1), (.right, -1)] maxSafeInt]
  result := .safeInteger
  conclusion := [fact [(.result, 1), (.left, -1), (.right, 1)] 0, fact [(.result, -1), (.left, 1), (.right, -1)] 0]

/-- **Scale**: `|c·x| ≤ M` gives `y = c·x`. -/
def scale : ArithRule where
  name := "Scale"
  op := .binary .mul
  left := .safeInteger
  right := .constant factor
  premises := [⟨[(.left, { byConstant := -1 })], { lit := maxSafeInt }⟩, ⟨[(.left, { byConstant := 1 })], { lit := maxSafeInt }⟩]
  result := .safeInteger
  conclusion := [⟨[(.result, { lit := 1 }), (.left, { byConstant := -1 })], {}⟩,
    ⟨[(.result, { lit := -1 }), (.left, { byConstant := 1 })], {}⟩]

/-- **Shr**: `-2^31 ≤ x < 2^31` gives `2^{d'}·y ≤ x ≤ 2^{d'}·y + 2^{d'} − 1`. -/
def shr : ArithRule where
  name := "Shr"
  op := .binary .shr
  left := .safeInteger
  right := .constant shiftCount
  premises := [fact [(.left, -1)] (2 ^ 31), fact [(.left, 1)] (2 ^ 31 - 1)]
  result := .safeInteger
  conclusion := [⟨[(.result, { byPower := 1 }), (.left, { lit := -1 })], {}⟩,
    ⟨[(.left, { lit := 1 }), (.result, { byPower := -1 })], { lit := -1, byPower := 1 }⟩]

/-- **Mask**, its range: for any number `x` and `0 ≤ x' < 2^31`,
`0 ≤ y ≤ x'`. -/
def maskRange : ArithRule where
  name := "Mask"
  op := .binary .bitAnd
  left := .number
  right := .operand .safeInteger
  premises := [fact [(.right, -1)] 0, fact [(.right, 1)] (2 ^ 31 - 1)]
  result := .safeInteger
  conclusion := [fact [(.result, -1)] 0, fact [(.result, 1), (.right, -1)] 0]

/-- **Mask**, its bound: for any number `x`, `0 ≤ x'` gives `y ≤ x'`. -/
def maskBound : ArithRule where
  name := "Mask"
  op := .binary .bitAnd
  left := .number
  right := .operand .safeInteger
  premises := [fact [(.right, -1)] 0]
  result := .safeInteger
  conclusion := [fact [(.result, 1), (.right, -1)] 0]

/-- **Shl**: `-2^31 ≤ 2^{d'}·x < 2^31` gives `y = 2^{d'}·x`. -/
def shl : ArithRule where
  name := "Shl"
  op := .binary .shl
  left := .safeInteger
  right := .constant shiftCount
  premises := [⟨[(.left, { byPower := -1 })], { lit := 2 ^ 31 }⟩, ⟨[(.left, { byPower := 1 })], { lit := 2 ^ 31 - 1 }⟩]
  result := .safeInteger
  conclusion := [⟨[(.result, { lit := 1 }), (.left, { byPower := -1 })], {}⟩,
    ⟨[(.result, { lit := -1 }), (.left, { byPower := 1 })], {}⟩]

/-- **Or**: `0 ≤ x < 2^31` and `0 ≤ x' < 2^31` give `x ≤ y`, `x' ≤ y` and
`y ≤ x + x'`. -/
def bitOr : ArithRule where
  name := "Or"
  op := .binary .bitOr
  left := .safeInteger
  right := .operand .safeInteger
  premises := [fact [(.left, -1)] 0, fact [(.left, 1)] (2 ^ 31 - 1), fact [(.right, -1)] 0, fact [(.right, 1)] (2 ^ 31 - 1)]
  result := .safeInteger
  conclusion := [fact [(.left, 1), (.result, -1)] 0, fact [(.right, 1), (.result, -1)] 0,
    fact [(.result, 1), (.left, -1), (.right, -1)] 0]

/-- The largest array length, `N = 2^32 − 1`. -/
def maxLength : Int := 2 ^ 32 - 1

/-- **Str-Length**: a string's length read gives `y = |s|`. -/
def strLength : ArithRule where
  name := "Str-Length"
  op := .strLength
  left := .string
  right := .absent
  premises := []
  result := .safeInteger
  conclusion := [fact [(.result, 1), (.len .left, -1)] 0, fact [(.result, -1), (.len .left, 1)] 0]
  display := .strings

/-- **Str-Read**: `0 ≤ i < |s|` and `i < N` give `|y| = 1`. -/
def strRead : ArithRule where
  name := "Str-Read"
  op := .strRead
  left := .string
  right := .operand .safeInteger
  premises := [fact [(.right, -1)] 0, fact [(.right, 1), (.len .left, -1)] (-1), fact [(.right, 1)] (maxLength - 1)]
  result := .string
  conclusion := [fact [(.len .result, 1)] 1, fact [(.len .result, -1)] (-1)]
  display := .strings

/-- **Concat**: a normal concatenation gives `|y| = |s| + |s'|`. -/
def concat : ArithRule where
  name := "Concat"
  op := .binary .add
  left := .string
  right := .operand .string
  premises := []
  result := .string
  conclusion := [fact [(.len .result, 1), (.len .left, -1), (.len .right, -1)] 0,
    fact [(.len .result, -1), (.len .left, 1), (.len .right, 1)] 0]
  display := .strings

/-- **View-Length**: a typed array's length read gives `y = |b|`, assumed
of `%ByteLength%`. -/
def viewLength : ArithRule where
  name := "View-Length"
  op := .viewLength
  left := .typedArray
  right := .absent
  premises := []
  result := .safeInteger
  conclusion := [fact [(.result, 1), (.len .left, -1)] 0, fact [(.result, -1), (.len .left, 1)] 0]
  trust := .assumed ["%ByteLength%"]
  display := .views

/-- **View-Read**: `0 ≤ i < |b|` gives `b[i] ≐ y`, assumed of `%ByteAt%`. -/
def viewRead : ArithRule where
  name := "View-Read"
  op := .viewRead
  left := .typedArray
  right := .operand .safeInteger
  premises := [fact [(.right, -1)] 0, fact [(.right, 1), (.len .left, -1)] (-1)]
  result := .number
  conclusion := []
  atoms := [.elem .left .right .result false]
  trust := .assumed ["%ByteAt%"]
  display := .views

/-- **View-Write**: `0 ≤ i < |b|` gives `b[i] ≐ conv_t(v)` and every other
index kept, with the effect `{vw: grow}`, assumed of `%ByteSet%`
(`ViewWrite`, `WriteAt`). -/
def viewWrite : ArithRule where
  name := "View-Write"
  op := .viewWrite
  left := .typedArray
  right := .operand .safeInteger
  third := some .number
  premises := [fact [(.right, -1)] 0, fact [(.right, 1), (.len .left, -1)] (-1)]
  result := .number
  conclusion := []
  atoms := [.elem .left .right .third true, .othersKept .left .right]
  effect := [(.vw, .grow)]
  trust := .assumed ["%ByteSet%", "ViewWrite", "WriteAt"]
  display := .views

/-- **View-Write-Any**: a write at any number has the effect `{vw: grow}`,
assumed of `%ByteSet%` (`ViewWrite`). -/
def viewWriteAny : ArithRule where
  name := "View-Write-Any"
  op := .viewWrite
  left := .typedArray
  right := .operand .number
  third := some .number
  premises := []
  result := .number
  conclusion := []
  effect := [(.vw, .grow)]
  trust := .assumed ["%ByteSet%", "ViewWrite"]
  display := .views

/-! ### Library functions

Each a contract of the host, assumed of the declaration the pass reads it
from: a method's entry of the prototype library spec (`tools/array-prototype.mts`)
or the typed arrays' construction form (`viewOfLength`,
`tools/library-globals.mts`). Each has the empty effect on its normal exit;
the construction also allocates. -/

/-- A valid position `i` of the receiver: `0 ≤ i < |s|`. -/
def positionPremises : List RuleFact := [fact [(.right, -1)] 0, fact [(.right, 1), (.len .left, -1)] (-1)]

/-- `s.charCodeAt(i)` at a valid position: `0 ≤ r ≤ 65535`. -/
def charCodeAt : ArithRule where
  name := "Char-Code-At"
  op := .call ["charCodeAt"] true
  left := .string
  right := .operand .safeInteger
  premises := positionPremises
  result := .safeInteger
  conclusion := [fact [(.result, -1)] 0, fact [(.result, 1)] 65535]
  trust := .assumed ["String.prototype.charCodeAt"]
  display := .library

/-- `s.codePointAt(i)` at a valid position: `0 ≤ r ≤ 0x10FFFF`. -/
def codePointAt : ArithRule where
  name := "Code-Point-At"
  op := .call ["codePointAt"] true
  left := .string
  right := .operand .safeInteger
  premises := positionPremises
  result := .safeInteger
  conclusion := [fact [(.result, -1)] 0, fact [(.result, 1)] 0x10FFFF]
  trust := .assumed ["String.prototype.codePointAt"]
  display := .library

/-- `s.codePointAt(i)` at a valid position: a code point past `0xFFFF`
takes two positions, `r > 0xFFFF ⇒ i + 2 ≤ |s|`. -/
def codePointPair : ArithRule where
  name := "Code-Point-At"
  op := .call ["codePointAt"] true
  left := .string
  right := .operand .safeInteger
  premises := positionPremises
  result := .safeInteger
  conclusion := []
  atoms := [.implies (fact [(.result, -1)] (-0x10000)) (fact [(.right, 1), (.len .left, -1)] (-2))]
  trust := .assumed ["String.prototype.codePointAt"]
  display := .library

/-- `s.indexOf(u)` and `s.lastIndexOf(u)`: `-1 ≤ r ≤ |s|`. -/
def indexOf : ArithRule where
  name := "Index-Of"
  op := .call ["indexOf", "lastIndexOf"] false
  left := .string
  right := .operand .string
  premises := []
  result := .safeInteger
  conclusion := [fact [(.result, -1)] 1, fact [(.result, 1), (.len .left, -1)] 0]
  trust := .assumed ["String.prototype.indexOf", "String.prototype.lastIndexOf"]
  display := .library

/-- `s.indexOf(u)` and `s.lastIndexOf(u)` at a nonempty `u`: `r < |s|`. -/
def indexOfNonempty : ArithRule where
  name := "Index-Of"
  op := .call ["indexOf", "lastIndexOf"] false
  left := .string
  right := .operand .string
  premises := [fact [(.len .right, -1)] (-1)]
  result := .safeInteger
  conclusion := [fact [(.result, 1), (.len .left, -1)] (-1)]
  trust := .assumed ["String.prototype.indexOf", "String.prototype.lastIndexOf"]
  display := .library

/-- `s.slice(a, b)` at `0 ≤ a ≤ b ≤ |s|`: `|r| = b − a`. -/
def slice : ArithRule where
  name := "Slice"
  op := .call ["slice"] false
  left := .string
  right := .operand .safeInteger
  third := some .safeInteger
  premises := [fact [(.right, -1)] 0, fact [(.right, 1), (.third, -1)] 0, fact [(.third, 1), (.len .left, -1)] 0]
  result := .string
  conclusion := [fact [(.len .result, 1), (.third, -1), (.right, 1)] 0,
    fact [(.len .result, -1), (.third, 1), (.right, -1)] 0]
  trust := .assumed ["String.prototype.slice"]
  display := .library

/-- `xs.indexOf(v)` of an array: `-1 ≤ r < |xs|`. -/
def arrayIndexOf : ArithRule where
  name := "Array-Index-Of"
  op := .call ["indexOf"] false
  left := .array
  right := .operand .value
  premises := []
  result := .safeInteger
  conclusion := [fact [(.result, -1)] 1, fact [(.result, 1), (.len .left, -1)] (-1)]
  trust := .assumed ["Array.prototype.indexOf"]
  display := .library

/-- `new C(n)` of a typed array at `0 ≤ n`: `|r| = n`, a fresh view. -/
def newView : ArithRule where
  name := "New-View"
  op := .construct
  left := .number
  right := .absent
  premises := [fact [(.left, -1)] 0]
  result := .typedArray
  conclusion := [fact [(.len .result, 1), (.left, -1)] 0, fact [(.len .result, -1), (.left, 1)] 0]
  allocates := true
  trust := .assumed ["viewOfLength"]
  display := .library

/-- The rules, in the paper's order. -/
def rules : List ArithRule :=
  [add, sub, scale, shr, maskRange, maskBound, shl, bitOr, strLength, strRead, concat,
    charCodeAt, codePointAt, codePointPair, indexOf, indexOfNonempty, slice, arrayIndexOf, newView,
    viewLength, viewRead, viewWrite, viewWriteAny]

/-! ## Numbers through `ToInt32` -/

/-- **The shift count of a safe integer** `d` is `d mod 32`. -/
theorem shiftCount_toUint32 {y : UInt64} {d : Int} (hy : SafeInt y d) :
    ((toUint32 y % 32 : Nat) : Int) = d % 32 := by
  have h := toInt32_safe hy
  unfold toUint32
  simp only [h]
  unfold wrapInt32
  dsimp only
  split <;> split <;> omega

/-- The two's-complement conjunction with a natural is at most that natural. -/
theorem intAnd_le_right (j : Int) (m : Nat) : 0 ≤ intAnd j m ∧ intAnd j m ≤ m := by
  cases j with
  | ofNat a =>
    have := Nat.and_le_right (n := a) (m := m)
    simp only [intAnd, Int.ofNat_eq_natCast]; omega
  | negSucc a =>
    have : m ^^^ (a &&& m) ≤ m := Nat.le_of_testBit fun i h => by
      simp only [Nat.testBit_xor, Nat.testBit_and] at h
      cases hm : m.testBit i <;> simp_all
    simp only [intAnd, Int.ofNat_eq_natCast]; omega

/-- Clearing some of a natural's bits leaves at most it. -/
theorem xor_and_le (a b : Nat) : b ^^^ (a &&& b) ≤ b := Nat.le_of_testBit fun i h => by
  simp only [Nat.testBit_xor, Nat.testBit_and] at h
  cases hm : b.testBit i <;> simp_all

/-- The two's-complement conjunction of a natural with any integer is at
most that natural. -/
theorem intAnd_le_left (n : Nat) (j : Int) : intAnd n j ≤ n := by
  cases j with
  | ofNat b =>
    have := Nat.and_le_left (n := n) (m := b)
    simp only [intAnd, Int.ofNat_eq_natCast]; omega
  | negSucc b =>
    have := xor_and_le b n
    rw [Nat.and_comm] at this
    simp only [Int.ofNat_eq_natCast, intAnd]; omega

/-- The two's-complement conjunction of two signed 32-bit integers is one. -/
theorem intAnd_int32 {i j : Int} (hi : -2 ^ 31 ≤ i ∧ i < 2 ^ 31) (hj : -2 ^ 31 ≤ j ∧ j < 2 ^ 31) :
    -2 ^ 31 ≤ intAnd i j ∧ intAnd i j < 2 ^ 31 := by
  cases i with
  | ofNat a =>
    have := intAnd_le_left a j
    cases j with
    | ofNat b =>
      have := Nat.and_le_left (n := a) (m := b); simp only [intAnd, Int.ofNat_eq_natCast] at *; omega
    | negSucc b =>
      have := xor_and_le b a; rw [Nat.and_comm] at this
      simp only [intAnd, Int.ofNat_eq_natCast] at *; omega
  | negSucc a =>
    cases j with
    | ofNat b => have := xor_and_le a b; simp only [intAnd, Int.ofNat_eq_natCast] at *; omega
    | negSucc b =>
      have := Nat.or_lt_two_pow (n := 31) (x := a) (y := b) (by omega) (by omega)
      simp only [intAnd]; omega

theorem intAnd_comm (a b : Int) : intAnd a b = intAnd b a := by
  cases a <;> cases b <;> simp [intAnd, Nat.and_comm, Nat.or_comm]

/-- The disjunction of two naturals is at most their sum. -/
theorem or_le_add (a b : Nat) : a ||| b ≤ a + b := by
  induction a using Nat.div2Induction generalizing b with
  | _ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · have h1 := ih ha (b / 2)
      have hd : (a ||| b) / 2 = a / 2 ||| b / 2 := by
        have := Nat.shiftRight_or_distrib (a := a) (b := b) (i := 1)
        simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_one] using this
      have hm : (a ||| b) % 2 ≤ a % 2 + b % 2 := by
        have := (Nat.or_mod_two_eq_one (a := a) (b := b))
        omega
      omega

/-! ## Each rule's soundness -/

/-- The integer result of a 32-bit result, a safe integer. -/
theorem safe_int32 {i : Int} (hlo : -2 ^ 31 ≤ i) (hhi : i < 2 ^ 31) : SafeInt (int32Bits i) i :=
  safeInt_int32Bits (by omega)

theorem shr_bits : shr.SoundBits .shr := by
  intro a b v ha hb hp
  simp only [shr, shiftCount, Domain.Admits, Right.Admits, Right.bound, Normalisation.apply] at ha hb hp ⊢
  have h1 := hp _ (List.mem_cons_self ..)
  have h2 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, List.map_cons, List.map_nil] at h1 h2
  have hx := toInt32_small ha (by omega) (by omega)
  have hk := shiftCount_toUint32 hb.1
  generalize hK : (v .right % 32) = K at *
  have hK0 : 0 ≤ K := by omega
  have hn : toUint32 b % 32 = K.toNat := by omega
  have hP : (0 : Int) < 2 ^ K.toNat := Int.pow_pos (by decide)
  generalize hQ : (2 : Int) ^ K.toNat = Q at *
  have hlo := Int.emod_nonneg (v .left) (Int.ne_of_gt hP)
  have hhi := Int.emod_lt_of_pos (v .left) hP
  have he := Int.emod_add_mul_ediv (v .left) Q
  have hq0 : -2 ^ 31 ≤ v .left / Q := by
    rw [Int.le_ediv_iff_mul_le hP]
    have : (-2 ^ 31 : Int) * Q ≤ -2 ^ 31 * 1 := Int.mul_le_mul_of_nonpos_left (by decide) (show (1 : Int) ≤ Q from hP)
    omega
  have hq1 : v .left / Q < 2 ^ 31 := by
    rcases Int.lt_or_le (v .left) 0 with hn' | hn'
    · have : v .left / Q < 0 := Int.ediv_neg_of_neg_of_pos hn' hP
      omega
    · have := Int.ediv_le_self Q hn'; omega
  refine ⟨v .left / Q, ?_, ?_⟩
  · simp only [arithBits, hx, hn, hQ]
    exact safe_int32 hq0 hq1
  · intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl <;>
      simp only [RuleFact.Holds, sumTerms, Coef.eval, resultAt, Int.zero_mul, Int.zero_add, Int.add_zero, Int.one_mul, Int.neg_mul, hQ] <;> omega

theorem maskRange_bits : maskRange.SoundBits .bitAnd := by
  intro a b v _ hb hp
  simp only [maskRange, Domain.Admits, Right.Admits, Right.bound] at hb hp ⊢
  have h := fun F hF => hp F hF
  simp only [fact, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, RuleFact.Holds, sumTerms, Coef.eval] at h
  obtain ⟨hm0, hm1⟩ := h
  have hm := toInt32_small hb (by omega) (by omega)
  obtain ⟨hr0, hr1⟩ := intAnd_le_right (toInt32 a) (v .right).toNat
  rw [Int.toNat_of_nonneg (by omega)] at hr0 hr1
  refine ⟨intAnd (toInt32 a) (v .right), ?_, ?_⟩
  · simp only [arithBits, hm]
    exact safe_int32 (by omega) (by omega)
  · intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl <;>
      simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, resultAt, List.map_cons, List.map_nil] <;> omega

theorem maskBound_bits : maskBound.SoundBits .bitAnd := by
  intro a b v _ hb hp
  simp only [maskBound, Domain.Admits, Right.Admits, Right.bound] at hb hp ⊢
  have h0 := hp _ (List.mem_cons_self ..)
  simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, List.map_cons, List.map_nil] at h0
  have hr := intAnd_int32 (toInt32_range a) (toInt32_range b)
  have hle : intAnd (toInt32 a) (toInt32 b) ≤ v .right := by
    rw [intAnd_comm]
    rcases Int.lt_or_le (v .right) (2 ^ 31) with hs | hs
    · rw [toInt32_small hb (by omega) hs]
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v .right by omega)
      rw [hn]
      exact intAnd_le_left n _
    · have := intAnd_int32 (toInt32_range b) (toInt32_range a); omega
  refine ⟨intAnd (toInt32 a) (toInt32 b), ?_, ?_⟩
  · simp only [arithBits]
    exact safe_int32 hr.1 hr.2
  · intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    subst hF
    simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, resultAt, List.map_cons, List.map_nil]; omega

theorem shl_bits : shl.SoundBits .shl := by
  intro a b v ha hb hp
  simp only [shl, shiftCount, Domain.Admits, Right.Admits, Right.bound, Normalisation.apply] at ha hb hp ⊢
  have h1 := hp _ (List.mem_cons_self ..)
  have h2 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [RuleFact.Holds, sumTerms, Coef.eval, Int.zero_mul, Int.zero_add, Int.add_zero, Int.one_mul, Int.neg_mul] at h1 h2
  have hk := shiftCount_toUint32 hb.1
  generalize hK : (v .right % 32) = K at *
  have hn : toUint32 b % 32 = K.toNat := by omega
  have hP : (1 : Int) ≤ 2 ^ K.toNat := Int.pow_pos (by decide)
  generalize hQ : (2 : Int) ^ K.toNat = Q at *
  have hx : -2 ^ 31 ≤ v .left ∧ v .left < 2 ^ 31 := by
    rcases Int.lt_or_le (v .left) 0 with hs | hs
    · have : Q * v .left ≤ 1 * v .left := Int.mul_le_mul_of_nonpos_right hP (by omega)
      constructor <;> omega
    · have : 1 * v .left ≤ Q * v .left := Int.mul_le_mul_of_nonneg_right hP hs
      constructor <;> omega
  have hx32 := toInt32_small ha hx.1 hx.2
  have hw : wrapInt32 (v .left * Q) = v .left * Q := by
    unfold wrapInt32; dsimp only; rw [Int.mul_comm]; split <;> omega
  refine ⟨Q * v .left, ?_, ?_⟩
  · simp only [arithBits, hx32, hn, hQ, hw]
    rw [Int.mul_comm]
    exact safe_int32 (by omega) (by omega)
  · intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl <;>
      simp only [RuleFact.Holds, sumTerms, Coef.eval, resultAt, Int.zero_mul, Int.zero_add, Int.add_zero, Int.one_mul, Int.neg_mul, hQ] <;> omega

theorem bitOr_bits : bitOr.SoundBits .bitOr := by
  intro a b v ha hb hp
  simp only [bitOr, Domain.Admits, Right.Admits, Right.bound] at ha hb hp ⊢
  have h := fun F hF => hp F hF
  simp only [fact, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, RuleFact.Holds, sumTerms, Coef.eval] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hx := toInt32_small ha (by omega) (by omega)
  have hy := toInt32_small hb (by omega) (by omega)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v .left by omega)
  obtain ⟨n', hn'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v .right by omega)
  have hl := Nat.left_le_or (n := n) (m := n')
  have hr := Nat.right_le_or (n := n) (m := n')
  have hs := or_le_add n n'
  have hlt : n ||| n' < 2 ^ 31 := Nat.or_lt_two_pow (by omega) (by omega)
  refine ⟨((n ||| n' : Nat) : Int), ?_, ?_⟩
  · simp only [arithBits, hx, hy, hn, hn', intOr, Int.ofNat_eq_natCast]
    exact safe_int32 (by omega) (by omega)
  · intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl <;>
      simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, resultAt, List.map_cons, List.map_nil] <;> omega

/-- **Every rule is sound.** -/
theorem add_bits : add.SoundBits .add := by
  intro a b v ha hb hp
  simp only [add, Domain.Admits, Right.Admits, Right.bound] at ha hb hp ⊢
  have h := fun F hF => hp F hF
  simp only [fact, maxSafeInt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, RuleFact.Holds, sumTerms, Coef.eval] at h
  refine ⟨v .left + v .right, add_safe ha hb (by omega), fun F hF => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;>
    simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, resultAt, List.map_cons, List.map_nil] <;> omega

theorem sub_bits : sub.SoundBits .sub := by
  intro a b v ha hb hp
  simp only [sub, Domain.Admits, Right.Admits, Right.bound] at ha hb hp ⊢
  have h := fun F hF => hp F hF
  simp only [fact, maxSafeInt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, RuleFact.Holds, sumTerms, Coef.eval] at h
  refine ⟨v .left - v .right, sub_safe ha hb (by omega), fun F hF => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;>
    simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, resultAt, List.map_cons, List.map_nil] <;> omega

theorem scale_bits : scale.SoundBits .mul := by
  intro a b v ha hb hp
  simp only [scale, factor, Domain.Admits, Right.Admits, Right.bound, Normalisation.apply] at ha hb hp ⊢
  have h := fun F hF => hp F hF
  simp only [maxSafeInt, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, RuleFact.Holds, sumTerms, Coef.eval, Int.zero_mul, Int.zero_add, Int.add_zero,
    Int.one_mul, Int.neg_mul] at h
  refine ⟨v .left * v .right, mul_safe ha hb.1 (by rw [Int.mul_comm]; omega), fun F hF => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;>
    simp only [RuleFact.Holds, sumTerms, Coef.eval, resultAt, Int.zero_mul, Int.zero_add, Int.add_zero,
      Int.one_mul, Int.neg_mul] <;> rw [Int.mul_comm] <;> omega

/-! ## Instantiation

A rule is applied at a step by substituting a linear form plus a constant,
over the variables `V` of the side that applies it, for each of its
variables: the pass's producer substitutes slots, the derivation a
two-state's terms. -/

/-- A rule's variables substituted: each a linear form over `V` plus a
constant, or nothing. -/
abbrev Instance (V : Type) := RuleVar → Option (Linear.Form V × Int)

/-- An operand read by its domain: a safe integer by its form, which it
needs; any number by nothing. A string or an object has no value a
linear form denotes: a rule over one is not applied by substitution. -/
def Domain.bind {V : Type} : Domain → Option (Linear.Form V × Int) → Option (Option (Linear.Form V × Int))
  | .safeInteger, f => f.map some
  | .number, _ => some none
  | .string, _ | .array, _ | .typedArray, _ | .value, _ => none

/-- A right operand read by its kind: an operand by its domain, the bound
value `0`; a constant by its form, a constant `d` meeting the side
condition, bound at its normalisation. -/
def Right.bind {V : Type} : Right → Option (Linear.Form V × Int) → Option (Option (Linear.Form V × Int) × Int)
  | .operand d, f => (d.bind f).map (·, 0)
  | .constant c, some ([], d) => if c.admits d then some (some ([], d), c.normalisation.apply d) else none
  | .constant _, _ => none
  | .absent, _ => none

/-- **A rule's operands bound**: the instance of its operands (the result
has none) and the bound constant, from the forms the operands have. -/
def ArithRule.bind {V : Type} (r : ArithRule) (lf rf : Option (Linear.Form V × Int)) :
    Option (Instance V × Int) :=
  match r.left.bind lf, r.right.bind rf with
  | some l, some (rt, K) => some (fun | .left => l | .right => rt | _ => none, K)
  | _, _ => none

/-- An instance with the result's form set. -/
def Instance.withResult {V : Type} (σ : Instance V) (y : Option (Linear.Form V × Int)) : Instance V
  | .result => y
  | x => σ x

/-- An instance over `W`, each variable of each form renamed by `g`. -/
def Instance.rename {V W : Type} (g : V → W) (σ : Instance V) : Instance W :=
  fun x => (σ x).map fun (F, c) => (F.map fun (y, a) => (g y, a), c)

/-- The instance naming each variable, its value or its length, by a term
where `term` gives one. -/
def Instance.ofTerms {V : Type} (term : RuleVar → Option V) : Instance V :=
  fun x => (term x).map fun t => ([(t, 1)], 0)

/-- The terms of a fact substituted: their form and constant. -/
@[nospecialize] def instTerms {V : Type} (σ : Instance V) (k : Int) :
    List (RuleVar × Coef) → Option (Linear.Form V × Int)
  | [] => some ([], 0)
  | (x, a) :: t =>
    -- A term whose coefficient is `0` at `k` names no variable (`0·x` is
    -- the constant `0`), so a fact outlives the variable's slots.
    if a.eval k = 0 then instTerms σ k t
    else match σ x, instTerms σ k t with
      | some (F, c), some (G, d) => some (F.scale (a.eval k) ++ G, a.eval k * c + d)
      | _, _ => none

/-- **A fact substituted**: `Σ aᵢ·(Fᵢ + cᵢ) ≤ b` as `Σ aᵢ·Fᵢ ≤ b − Σ aᵢ·cᵢ`;
none where a variable it names has no form. -/
@[nospecialize] def RuleFact.instantiate {V : Type} (σ : Instance V) (k : Int) (F : RuleFact) :
    Option (Linear.Fact V) :=
  (instTerms σ k F.terms).map fun (G, d) => .le G (F.bound.eval k - d)

/-- Facts substituted, all or none. -/
@[nospecialize] def instantiateAll {V : Type} (σ : Instance V) (k : Int) :
    List RuleFact → Option (List (Linear.Fact V))
  | [] => some []
  | F :: Fs => match F.instantiate σ k, instantiateAll σ k Fs with
    | some G, some Gs => some (G :: Gs)
    | _, _ => none

/-- The values an instance denotes at a valuation of `V`: each variable with
a form is the form's value plus its constant. -/
def Instance.Denotes {V : Type} (σ : Instance V) (val : V → Int) (v : RuleVar → Int) : Prop :=
  ∀ x F c, σ x = some (F, c) → Linear.Form.eval val F + c = v x

theorem instTerms_eval {V : Type} {σ : Instance V} {val : V → Int} {v : RuleVar → Int} (hσ : σ.Denotes val v)
    (k : Int) : ∀ {ts : List (RuleVar × Coef)} {G : Linear.Form V} {d : Int}, instTerms σ k ts = some (G, d) →
      Linear.Form.eval val G + d = sumTerms k v ts
  | [], G, d, h => by simp only [instTerms, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | (x, a) :: t, G, d, h => by
    simp only [instTerms] at h
    split at h
    · rename_i h0
      have := instTerms_eval hσ k h
      simp only [sumTerms, h0, Int.zero_mul, Int.zero_add]; exact this
    split at h
    · rename_i F c G' d' hx ht
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e1 := hσ x F c hx
      have e2 := instTerms_eval hσ k ht
      simp only [sumTerms, Linear.Form.eval_append, Linear.Form.eval_scale]
      rw [← e1, ← e2, Int.mul_add]; omega
    · cases h

theorem instTerms_vars {V : Type} {σ : Instance V} {k : Int} :
    ∀ {ts : List (RuleVar × Coef)} {G : Linear.Form V} {d : Int}, instTerms σ k ts = some (G, d) →
      ∀ t ∈ G.map (·.1), ∃ x F c, σ x = some (F, c) ∧ t ∈ F.map (·.1)
  | [], G, d, h => by simp only [instTerms, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | (x, a) :: t, G, d, h => by
    simp only [instTerms] at h
    split at h
    · exact instTerms_vars h
    split at h
    · rename_i F c G' d' hx ht
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro u hu
      simp only [List.map_append, List.mem_append, Linear.Form.scale, List.map_map, Function.comp_def] at hu
      rcases hu with hu | hu
      · exact ⟨x, F, c, hx, by simpa using hu⟩
      · exact instTerms_vars ht u hu
    · cases h

/-- **The interpretation lemma**: a substituted fact holds at a valuation of
`V` exactly where the rule's fact holds at the values the instance denotes. -/
theorem RuleFact.instantiate_holds {V : Type} {σ : Instance V} {val : V → Int} {v : RuleVar → Int}
    (hσ : σ.Denotes val v) {k : Int} {F : RuleFact} {G : Linear.Fact V} (h : F.instantiate σ k = some G) :
    G.Holds val ↔ F.Holds k v := by
  simp only [RuleFact.instantiate, Option.map_eq_some_iff] at h
  obtain ⟨⟨G', d⟩, hG, rfl⟩ := h
  have := instTerms_eval hσ k hG
  simp only [Linear.Fact.Holds, RuleFact.Holds]
  omega

/-- A substituted fact names only variables of the instance's forms. -/
theorem RuleFact.instantiate_vars {V : Type} {σ : Instance V} {k : Int} {F : RuleFact} {G : Linear.Fact V}
    (h : F.instantiate σ k = some G) : ∀ t ∈ G.vars, ∃ x F c, σ x = some (F, c) ∧ t ∈ F.map (·.1) := by
  simp only [RuleFact.instantiate, Option.map_eq_some_iff] at h
  obtain ⟨⟨G', d⟩, hG, rfl⟩ := h
  exact instTerms_vars hG

theorem instTerms_rename {V W : Type} (g : V → W) (σ : Instance V) (k : Int) :
    ∀ ts : List (RuleVar × Coef), instTerms (σ.rename g) k ts =
      (instTerms σ k ts).map fun (G, d) => (G.map fun (y, a) => (g y, a), d)
  | [] => rfl
  | (x, a) :: t => by
    simp only [instTerms, Instance.rename, instTerms_rename g σ k t]
    split
    · rfl
    · cases σ x <;> cases instTerms σ k t <;>
        simp [Linear.Form.scale, Function.comp_def]

/-- A linear fact with each variable renamed by `g`. -/
def renameFact {V W : Type} (g : V → W) : Linear.Fact V → Linear.Fact W
  | .le G d => .le (G.map fun (y, a) => (g y, a)) d
  | .ne G d => .ne (G.map fun (y, a) => (g y, a)) d

/-- **Renaming commutes with substitution.** -/
theorem RuleFact.instantiate_rename {V W : Type} (g : V → W) (σ : Instance V) (k : Int) (F : RuleFact) :
    F.instantiate (σ.rename g) k = (F.instantiate σ k).map (renameFact g) := by
  simp only [RuleFact.instantiate, instTerms_rename, Option.map_map]
  cases instTerms σ k F.terms <;> rfl

theorem instantiateAll_rename {V W : Type} (g : V → W) (σ : Instance V) (k : Int) :
    ∀ Fs : List RuleFact, instantiateAll (σ.rename g) k Fs = (instantiateAll σ k Fs).map (·.map (renameFact g))
  | [] => rfl
  | F :: Fs => by
    simp only [instantiateAll, RuleFact.instantiate_rename, instantiateAll_rename g σ k Fs]
    cases F.instantiate σ k <;> cases instantiateAll σ k Fs <;> rfl

/-- A form plus a constant with each variable renamed by `g`. -/
def renamePair {V W : Type} (g : V → W) (f : Linear.Form V × Int) : Linear.Form W × Int :=
  (f.1.map fun (y, a) => (g y, a), f.2)

theorem Instance.rename_withResult {V W : Type} (g : V → W) (σ : Instance V) (y : Option (Linear.Form V × Int)) :
    (σ.withResult y).rename g = (σ.rename g).withResult (y.map (renamePair g)) := by
  funext x; cases x <;> rfl

theorem Instance.rename_rename {U V W : Type} (f : U → V) (g : V → W) (σ : Instance U) :
    (σ.rename f).rename g = σ.rename (g ∘ f) := by
  funext x
  simp only [Instance.rename, Option.map_map]
  cases σ x <;> simp [Function.comp_def]

/-- **Binding commutes with renaming**: the operands' forms renamed bind the
renamed instance, at the same constant. -/
theorem ArithRule.bind_rename {V W : Type} (g : V → W) (r : ArithRule) (lf rf : Option (Linear.Form V × Int)) :
    r.bind (lf.map (renamePair g)) (rf.map (renamePair g)) = (r.bind lf rf).map fun (σ, K) => (σ.rename g, K) := by
  have hl : r.left.bind (lf.map (renamePair g)) = (r.left.bind lf).map (·.map (renamePair g)) := by
    cases r.left <;> cases lf <;> rfl
  have hr : r.right.bind (rf.map (renamePair g)) = (r.right.bind rf).map fun (rt, K) => (rt.map (renamePair g), K) := by
    cases r.right with
    | operand d => cases d <;> cases rf <;> rfl
    | constant c =>
      match rf with
      | none => rfl
      | some ([], d) => simp only [Right.bind, Option.map_some, renamePair, List.map_nil]; split <;> rfl
      | some ((_ :: _), _) => rfl
    | absent => cases rf <;> rfl
  simp only [ArithRule.bind, hl, hr]
  cases r.left.bind lf <;> cases r.right.bind rf <;> try rfl
  rename_i rtK
  obtain ⟨rt, K⟩ := rtK
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  funext x; cases x <;> rfl

/-- Each fact of a list substituted all at once has its substitution. -/
theorem instantiateAll_mem {V : Type} {σ : Instance V} {k : Int} :
    ∀ {Fs : List RuleFact} {Gs : List (Linear.Fact V)}, instantiateAll σ k Fs = some Gs →
      ∀ F ∈ Fs, ∃ G ∈ Gs, F.instantiate σ k = some G
  | [], _, _, F, hF => by cases hF
  | F₀ :: Fs, Gs, h, F, hF => by
    simp only [instantiateAll] at h
    split at h
    · rename_i G Gs' hG hGs
      cases h
      rcases List.mem_cons.mp hF with rfl | hF
      · exact ⟨G, List.mem_cons_self .., hG⟩
      · obtain ⟨G', hG', he⟩ := instantiateAll_mem hGs F hF
        exact ⟨G', List.mem_cons_of_mem _ hG', he⟩
    · cases h

/-- Each fact of a substituted list is a fact's substitution. -/
theorem instantiateAll_mem' {V : Type} {σ : Instance V} {k : Int} :
    ∀ {Fs : List RuleFact} {Gs : List (Linear.Fact V)}, instantiateAll σ k Fs = some Gs →
      ∀ G ∈ Gs, ∃ F ∈ Fs, F.instantiate σ k = some G
  | [], Gs, h, G, hG => by simp only [instantiateAll, Option.some.injEq] at h; subst h; cases hG
  | F₀ :: Fs, Gs, h, G, hG => by
    simp only [instantiateAll] at h
    split at h
    · rename_i G₀ Gs' hG₀ hGs
      cases h
      rcases List.mem_cons.mp hG with rfl | hG
      · exact ⟨F₀, List.mem_cons_self .., hG₀⟩
      · obtain ⟨F', hF', he⟩ := instantiateAll_mem' hGs G hG
        exact ⟨F', List.mem_cons_of_mem _ hF', he⟩
    · cases h

/-- **A rule's operation computes its result on numbers**: the operator is
no comparison, and either it takes numbers alone, so that a step on it has
number operands, or each operand is a safe integer. -/
def ArithRule.numeric (r : ArithRule) (o : Arith) : Bool :=
  !o.relational && decide (o ≠ .eq) && decide (o ≠ .looseEq) &&
    (o.numberOnly || (decide (r.left = .safeInteger) && decide (r.right ≠ .operand .number)))

/-- A computing operator on two numbers gives `arithBits`. -/
theorem binop_num {op : Arith} (hrel : op.relational = false) (heq : op ≠ .eq) (hloose : op ≠ .looseEq)
    {x y : UInt64} {u : Tm} (hu : binop op (.num x) (.num y) = some u) : u = .num (arithBits op x y) := by
  unfold binop at hu
  rw [ite_eq_right heq, ite_eq_right hloose, hrel] at hu
  simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hu
  exact hu.symm

/-- A step of an operator on numbers alone has number operands. -/
theorem binop_numberOnly {op : Arith} (h : op.numberOnly = true) {a b u : Tm} (hu : binop op a b = some u) :
    ∃ x y, a = .num x ∧ b = .num y := by
  have hrel : op.relational = false := by cases op <;> simp_all [Arith.numberOnly, Arith.relational]
  have heq : op ≠ .eq := by rintro rfl; simp [Arith.numberOnly] at h
  have hloose : op ≠ .looseEq := by rintro rfl; simp [Arith.numberOnly] at h
  have hadd : (op == .add) = false := by cases op <;> first | rfl | simp [Arith.numberOnly] at h
  have hbig : ∀ i j, bigintArith op i j = none := by intro i j; cases op <;> simp_all [Arith.numberOnly, bigintArith]
  unfold binop at hu
  rw [ite_eq_right heq, ite_eq_right hloose, hrel] at hu
  simp only [Bool.false_eq_true, ite_false] at hu
  split at hu
  · exact ⟨_, _, rfl, rfl⟩
  · simp [hbig] at hu
  all_goals simp [hadd] at hu

/-! ## Operands exchanged -/

theorem sign_mul_comm (a b : Sign) : a * b = b * a := by cases a <;> cases b <;> rfl

/-- The model's sum of two doubles is symmetric: its NaN is one value. -/
theorem unpacked_add_comm (spec : Format) (x y : UnpackedFloat) :
    UnpackedFloat.add spec x y = UnpackedFloat.add spec y x := by
  cases x <;> cases y <;> simp only [UnpackedFloat.add]
  all_goals first
    | rfl
    | (rename_i a b; cases a <;> cases b <;> rfl)
    | (rw [Int.min_comm]; congr 1; omega)

theorem unpacked_mul_comm (spec : Format) (x y : UnpackedFloat) :
    UnpackedFloat.mul spec x y = UnpackedFloat.mul spec y x := by
  cases x <;> cases y <;> simp only [UnpackedFloat.mul, sign_mul_comm, Nat.mul_comm, Int.add_comm]

theorem intOr_comm (a b : Int) : intOr a b = intOr b a := by
  cases a <;> cases b <;> simp [intOr, Nat.and_comm, Nat.or_comm]

theorem intXor_comm (a b : Int) : intXor a b = intXor b a := by
  cases a <;> cases b <;> simp [intXor, Nat.xor_comm]

/-- **`arithBits` is symmetric** for `+`, `*`, `&`, `|` and `^`: the model's
sum and product, and the two's-complement operations. -/
theorem arithBits_comm {op : Arith} (h : op = .add ∨ op = .mul ∨ op = .bitAnd ∨ op = .bitOr ∨ op = .xor)
    (x y : UInt64) : arithBits op x y = arithBits op y x := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [arithBits_add, arithBits_add, unpacked_add_comm]
  · rw [arithBits_mul, arithBits_mul, unpacked_mul_comm]
  · simp only [arithBits, intAnd_comm]
  · simp only [arithBits, intOr_comm]
  · simp only [arithBits, intXor_comm]

/-- **The operators whose step is the same with its operands exchanged**,
on every pair of values (`binop_comm`): `&`, `|`, `^` and `*`. `+` is
not one: on two strings it concatenates, and on numbers alone it is
(`arithBits_comm`). -/
def _root_.Verification.Arith.commutes : Arith → Bool
  | .bitAnd | .bitOr | .xor | .mul => true
  | _ => false

theorem binop_comm_some {op : Arith} (h : op.commutes = true) {a b u : Tm} (hu : binop op a b = some u) :
    binop op b a = some u := by
  have hrel : op.relational = false := by cases op <;> simp_all [Arith.commutes, Arith.relational]
  have heq : op ≠ .eq := by rintro rfl; simp [Arith.commutes] at h
  have hloose : op ≠ .looseEq := by rintro rfl; simp [Arith.commutes] at h
  have hadd : (op == .add) = false := by cases op <;> first | rfl | simp [Arith.commutes] at h
  have hops : op = .add ∨ op = .mul ∨ op = .bitAnd ∨ op = .bitOr ∨ op = .xor := by
    cases op <;> simp_all [Arith.commutes]
  have hbig : ∀ i j, bigintArith op i j = bigintArith op j i := by
    intro i j; cases op <;> simp_all [Arith.commutes, bigintArith, Int.mul_comm, intXor_comm]
  unfold binop at hu ⊢
  rw [ite_eq_right heq, ite_eq_right hloose, hrel] at hu ⊢
  simp only [Bool.false_eq_true, ite_false] at hu ⊢
  split at hu
  · rw [← hu, arithBits_comm hops]
  · rw [hbig]; exact hu
  all_goals simp [hadd] at hu

/-- **A commuting operator's step is the same with its operands exchanged.** -/
theorem binop_comm {op : Arith} (h : op.commutes = true) (a b : Tm) : binop op a b = binop op b a := by
  cases hab : binop op a b with
  | some u => exact (binop_comm_some h hab).symm
  | none =>
    cases hba : binop op b a with
    | none => rfl
    | some u => rw [binop_comm_some h hba] at hab; cases hab

/-- Every code unit of a string is below `2^16`. -/
theorem utf16Units_lt (str : String) : ∀ u ∈ utf16Units str, u < 0x10000 := by
  intro u hu
  simp only [utf16Units, List.mem_flatMap] at hu
  obtain ⟨c, -, hc⟩ := hu
  have hv := c.valid
  have e : c.toNat = c.val.toNat := rfl
  have hlt : c.val.toNat < 0x110000 := by
    rcases hv with h | h
    · have := h; simp at this; omega
    · have := h.2; simp at this; omega
  split at hc
  · simp at hc; omega
  · simp at hc; omega

/-- **The string of one code unit has UTF-16 length one.** -/
theorem unitString_length (u : Nat) (hu : u < 0x10000) : (utf16Units (unitString u)).length = 1 := by
  unfold unitString
  split
  · decide
  · simp only [utf16Units, String.toList_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have : (Char.ofNat u).val.toNat < 0x10000 := by
      unfold Char.ofNat
      split
      · simp [Char.ofNatAux]; omega
      · decide
    have h2 : (Char.ofNat u).toNat < 0x10000 := this
    simp [h2]

/-! ## Soundness of each rule -/

/-- Whether a rule's operands and result are numbers, the domains whose
values are doubles. -/
def ArithRule.numericDomains (r : ArithRule) : Bool :=
  (r.left == .safeInteger || r.left == .number) && r.third.isNone &&
    (match r.right with
     | .operand d => d == .safeInteger || d == .number
     | .constant _ => true
     | .absent => false) &&
    (r.result == .safeInteger || r.result == .number)

theorem admitsVal_num {d : Domain} (hd : d = .safeInteger ∨ d = .number) {t : Tm} {i n : Int}
    (h : d.AdmitsVal t i n) : ∃ b, t = .num b ∧ d.Admits b i := by
  rcases hd with rfl | rfl
  · obtain ⟨b, rfl, hb⟩ := h; exact ⟨b, rfl, hb⟩
  · obtain ⟨b, rfl⟩ := h; exact ⟨b, rfl, trivial⟩

/-- **A binary rule over numbers is sound where it is sound on their
doubles**: its operator computes (no comparison), so `binop` on two numbers
gives `arithBits`. -/
theorem ArithRule.sound_of_bits {r : ArithRule} {o : Arith} (ho : r.op = .binary o)
    (hc : o.relational = false ∧ o ≠ .eq ∧ o ≠ .looseEq) (hd : r.numericDomains = true) (h : r.SoundBits o) :
    r.Sound := by
  intro a b c u v ha hb _ hp hu
  simp only [ArithRule.numericDomains, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hd
  obtain ⟨⟨⟨hl, -⟩, hrt⟩, hres⟩ := hd
  obtain ⟨x, rfl, hx⟩ := admitsVal_num hl ha
  obtain ⟨y, rfl, hy⟩ : ∃ y, b = .num y ∧ r.right.Admits y (v .right) := by
    cases hr : r.right with
    | operand d =>
      rw [hr] at hrt hb
      exact admitsVal_num (by simpa using hrt) hb
    | constant c =>
      rw [hr] at hb
      obtain ⟨y, rfl, hs, hadm⟩ := hb
      exact ⟨y, rfl, hs, hadm⟩
    | absent => rw [hr] at hrt; simp at hrt
  rw [ho] at hu
  simp only [Operation.eval] at hu
  have hu' := binop_num hc.1 hc.2.1 hc.2.2 hu
  subst hu'
  obtain ⟨z, hz, hconc⟩ := h x y v hx hy hp
  refine ⟨z, v (.len .result), ?_, by rw [resultAtLen_self]; exact hconc⟩
  rcases hres with hres | hres <;> rw [hres] at hz ⊢
  · exact ⟨_, rfl, hz⟩
  · exact ⟨_, rfl⟩

theorem add_sound : add.Sound := ArithRule.sound_of_bits rfl ⟨rfl, by decide, by decide⟩ rfl add_bits
theorem sub_sound : sub.Sound := ArithRule.sound_of_bits rfl ⟨rfl, by decide, by decide⟩ rfl sub_bits
theorem scale_sound : scale.Sound := ArithRule.sound_of_bits rfl ⟨rfl, by decide, by decide⟩ rfl scale_bits
theorem shr_sound : shr.Sound := ArithRule.sound_of_bits rfl ⟨rfl, by decide, by decide⟩ rfl shr_bits
theorem maskRange_sound : maskRange.Sound := ArithRule.sound_of_bits rfl ⟨rfl, by decide, by decide⟩ rfl maskRange_bits
theorem maskBound_sound : maskBound.Sound := ArithRule.sound_of_bits rfl ⟨rfl, by decide, by decide⟩ rfl maskBound_bits
theorem shl_sound : shl.Sound := ArithRule.sound_of_bits rfl ⟨rfl, by decide, by decide⟩ rfl shl_bits
theorem bitOr_sound : bitOr.Sound := ArithRule.sound_of_bits rfl ⟨rfl, by decide, by decide⟩ rfl bitOr_bits

/-- The double of a natural below `2^53` denotes it. -/
theorem safeInt_bitsOfNat {L : Nat} (hL : L < 2 ^ 53) : SafeInt (bitsOfNat L) (L : Int) :=
  ⟨by omega, .inl ⟨by omega, by simp⟩⟩

theorem strLength_sound : strLength.Sound := by
  intro a b c u v ha _ _ _ hu
  simp only [strLength, Domain.AdmitsVal] at ha hu ⊢
  obtain ⟨s, rfl, hmax, hn⟩ := ha
  simp only [Operation.eval, ite_eq_left hmax, Option.some.injEq] at hu
  subst hu
  refine ⟨(utf16Units s).length, 0, ⟨_, rfl, safeInt_bitsOfNat (by simp [maxStringLength] at hmax; omega)⟩, ?_⟩
  intro F hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;>
    simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, resultAtLen, List.map_cons, List.map_nil] <;> omega

theorem strRead_sound : strRead.Sound := by
  intro a b c u v ha hb _ hp hu
  simp only [strRead, Domain.AdmitsVal, Right.AdmitsVal] at ha hb hp hu ⊢
  obtain ⟨s, rfl, hmax, hn⟩ := ha
  obtain ⟨i, rfl, hi⟩ := hb
  have h := fun F hF => hp F hF
  simp only [fact, maxLength, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, RuleFact.Holds, sumTerms, Coef.eval] at h
  obtain ⟨h0, h1, h2⟩ := h
  simp only [Operation.eval, Option.some.injEq] at hu
  subst hu
  have hidx : indexOfBits i = some (v .right).toNat :=
    SafeIntegers.indexOfBits_safe hi (by omega) (by simp [maxArrayLength]; omega)
  have hlt : (v .right).toNat < (utf16Units s).length := by omega
  obtain ⟨w, hw⟩ : ∃ w, (utf16Units s)[(v .right).toNat]? = some w := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hcu : codeUnitAt s i = .str (unitString w) := by simp [codeUnitAt, hidx, hw]
  have hlen := unitString_length w (utf16Units_lt s w (List.mem_of_getElem? hw))
  refine ⟨0, 1, ⟨_, hcu, by simp [hlen, maxStringLength], by simp [hlen]⟩, ?_⟩
  intro F hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;>
    simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, resultAtLen, List.map_cons, List.map_nil] <;> omega

theorem concat_sound : concat.Sound := by
  intro a b c u v ha hb _ _ hu
  simp only [concat, Domain.AdmitsVal, Right.AdmitsVal] at ha hb hu ⊢
  obtain ⟨s, rfl, hms, hns⟩ := ha
  obtain ⟨t, rfl, hmt, hnt⟩ := hb
  simp only [Operation.eval] at hu
  have hc : concatString s t = some u := by
    simpa (config := { decide := true }) [binop, Arith.relational] using hu
  unfold concatString concatOver at hc
  split at hc
  · cases hc
  · rename_i hover
    simp only [Option.some.injEq] at hc
    subst hc
    have hlen : (utf16Units (s ++ t)).length = (utf16Units s).length + (utf16Units t).length := by
      simp [utf16Units, String.toList_append]
    simp only [decide_eq_true_eq] at hover
    refine ⟨0, (utf16Units (s ++ t)).length, ⟨_, rfl, by omega, rfl⟩, ?_⟩
    intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl <;>
      simp only [fact, RuleFact.Holds, sumTerms, Coef.eval, resultAtLen, List.map_cons, List.map_nil] <;> omega

/-- **Every proved rule is sound**; each other is assumed, naming its
contracts. -/
theorem rules_sound : ∀ r ∈ rules, r.trust = .proved → r.Sound := by
  intro r hr ht
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact add_sound
  · exact sub_sound
  · exact scale_sound
  · exact shr_sound
  · exact maskRange_sound
  · exact maskBound_sound
  · exact shl_sound
  · exact bitOr_sound
  · exact strLength_sound
  · exact strRead_sound
  · exact concat_sound
  all_goals cases ht

/-- **A binary rule over numbers is sound on doubles**, as the pass and the
derivation apply it. -/
theorem rules_bits : ∀ r ∈ rules, ∀ o, r.op = .binary o → r.numericDomains = true → r.SoundBits o := by
  intro r hr o ho hd
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [add, sub, scale, shr, maskRange, maskBound, shl, bitOr, strLength, strRead, concat, viewLength,
      viewRead, viewWrite, viewWriteAny, charCodeAt, codePointAt, codePointPair, indexOf, indexOfNonempty, slice,
      arrayIndexOf, newView, Operation.binary.injEq, reduceCtorEq] at ho
  all_goals first
    | (simp [ArithRule.numericDomains, concat] at hd; done)
    | (subst ho; first
        | exact add_bits
        | exact sub_bits
        | exact scale_bits
        | exact shr_bits
        | exact maskRange_bits
        | exact maskBound_bits
        | exact shl_bits
        | exact bitOr_bits)

/-- **The rules' operators compute on numbers**, for the binary rules over
numbers. -/
theorem rules_numeric : ∀ r ∈ rules, ∀ o, r.op = .binary o → r.numericDomains = true → r.numeric o = true := by
  intro r hr o ho hd
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [add, sub, scale, shr, maskRange, maskBound, shl, bitOr, strLength, strRead, concat, viewLength,
      viewRead, viewWrite, viewWriteAny, charCodeAt, codePointAt, codePointPair, indexOf, indexOfNonempty, slice,
      arrayIndexOf, newView, Operation.binary.injEq, reduceCtorEq] at ho
  all_goals first
    | (simp [ArithRule.numericDomains, concat] at hd; done)
    | (subst ho; decide)

/-- A rule whose left operand is a number has numbers for its result and no
third operand. -/
theorem rules_closed : ∀ r ∈ rules, ∀ o, r.op = .binary o → (r.left = .safeInteger ∨ r.left = .number) →
    r.third = none ∧ (r.result = .safeInteger ∨ r.result = .number) := by
  intro r hr o ho hl
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [add, sub, scale, shr, maskRange, maskBound, shl, bitOr, strLength, strRead, concat, viewLength,
      viewRead, viewWrite, viewWriteAny, charCodeAt, codePointAt, codePointPair, indexOf, indexOfNonempty, slice,
      arrayIndexOf, newView]

/-- A proved rule's operation has a value: its soundness states something. -/
theorem rules_evaluate : ∀ r ∈ rules, r.trust = .proved → r.op.evaluates = true := by
  intro r hr ht
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | cases ht

/-- **A step of a rule's operation**: its result is `arithBits` of its
number operands, which an operand of a safe integer is. -/
theorem ArithRule.operation {r : ArithRule} {o : Arith} (hn : r.numeric o = true) {a b u : Tm}
    (hu : binop o a b = some u) (ha : r.left = .safeInteger → ∃ x, a = .num x)
    (hb : r.right ≠ .operand .number → ∃ y, b = .num y) :
    ∃ x y, a = .num x ∧ b = .num y ∧ u = .num (arithBits o x y) := by
  simp only [ArithRule.numeric, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at hn
  obtain ⟨⟨⟨hrel, heq⟩, hloose⟩, hnum⟩ := hn
  have hnum' : (∃ x, a = .num x) ∧ (∃ y, b = .num y) := by
    rcases hnum with hnum | ⟨hl, hr⟩
    · obtain ⟨x, y, rfl, rfl⟩ := binop_numberOnly hnum hu
      exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    · exact ⟨ha hl, hb hr⟩
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hnum'
  exact ⟨x, y, rfl, rfl, binop_num hrel heq hloose hu⟩

/-- **A rule applied**: where a rule's operands are bound from forms
(`ArithRule.bind`) that denote, at a valuation of `V`, the safe integers of
the step's operands, and its substituted premises hold, a step of its
operation gives a number in the result's domain at a value `y`, and the
conclusion holds at the values the instance denotes, with the result at
`y`. -/
theorem ArithRule.apply {V : Type} {r : ArithRule} (hr : r ∈ rules) {o : Arith} (ho : r.op = .binary o)
    {lf rf : Option (Linear.Form V × Int)}
    {σ : Instance V} {K : Int} (h : r.bind lf rf = some (σ, K)) {val : V → Int} {a b u : Tm}
    (hl : r.left = .safeInteger → ∀ F c, lf = some (F, c) → ∃ x, a = .num x ∧ SafeInt x (Linear.Form.eval val F + c))
    (hrt : r.right ≠ .operand .number → ∀ F c, rf = some (F, c) → ∃ y, b = .num y ∧ SafeInt y (Linear.Form.eval val F + c))
    (hu : binop o a b = some u)
    (hp : ∀ F ∈ r.premises, ∃ G, F.instantiate σ K = some G ∧ G.Holds val) :
    ∃ v y bits, σ.Denotes val v ∧ u = .num bits ∧ r.result.Admits bits y ∧
      ∀ F ∈ r.conclusion, F.Holds K (resultAt v y) := by
  simp only [ArithRule.bind] at h
  split at h
  · rename_i l rt K' hlb hrb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    -- The left operand's value and evidence.
    obtain ⟨vl, hdl, hal⟩ : ∃ vl : Int, (∀ F c, l = some (F, c) → Linear.Form.eval val F + c = vl) ∧
        (r.left = .safeInteger → ∃ x, a = .num x ∧ SafeInt x vl) := by
      cases hd : r.left <;> rw [hd] at hlb <;>
        first | (simp [Domain.bind] at hlb; done) | simp only [Domain.bind, Option.map_eq_some_iff, Option.some.injEq] at hlb
      · obtain ⟨⟨F, c⟩, hf, rfl⟩ := hlb
        obtain ⟨x, hx, hs⟩ := hl hd F c hf
        exact ⟨_, (fun F' c' he => by cases he; rfl), fun _ => ⟨x, hx, hs⟩⟩
      · subst hlb
        exact ⟨0, (fun _ _ he => by cases he), fun he => by cases he⟩
    obtain ⟨vr, hdr, hK, har⟩ : ∃ vr : Int, (∀ F c, rt = some (F, c) → Linear.Form.eval val F + c = vr) ∧
        K' = r.right.bound vr ∧ (r.right ≠ .operand .number → ∃ y, b = .num y ∧ r.right.Admits y vr) := by
      cases hd : r.right with
      | operand d =>
        rw [hd] at hrb
        cases d <;> simp only [Right.bind, Domain.bind, Option.map_eq_some_iff, Option.map_map,
          Function.comp_def, Prod.mk.injEq] at hrb
        rotate_left 2
        all_goals try (simp at hrb; done)
        · obtain ⟨⟨F, c⟩, hf, rfl, rfl⟩ := hrb
          obtain ⟨y, hy, hs⟩ := hrt (by rw [hd]; simp) F c hf
          exact ⟨_, (fun F' c' he => by cases he; rfl), rfl, fun _ => ⟨y, hy, hs⟩⟩
        · simp at hrb
          obtain ⟨rfl, rfl⟩ := hrb
          exact ⟨0, (fun _ _ he => by cases he), rfl, fun hne => absurd rfl hne⟩
      | constant c =>
        rw [hd] at hrb
        match hrf : rf, hrb with
        | some ([], dv), hrb =>
          simp only [Right.bind] at hrb
          split at hrb
          · rename_i hadm
            simp only [Option.some.injEq, Prod.mk.injEq] at hrb
            obtain ⟨rfl, rfl⟩ := hrb
            obtain ⟨y, hy, hs⟩ := hrt (by rw [hd]; simp) [] dv rfl
            simp only [Linear.Form.eval, Int.zero_add] at hs
            exact ⟨dv, (fun F' c' he => by cases he; simp [Linear.Form.eval]), rfl,
              fun _ => ⟨y, hy, hs, hadm⟩⟩
          · cases hrb
        | some ((_ :: _), _), hrb => simp [Right.bind] at hrb
        | none, hrb => simp [Right.bind] at hrb
      | absent => rw [hd] at hrb; simp [Right.bind] at hrb
    subst hK
    have hnd : r.numericDomains = true := by
      have hleft : r.left = .safeInteger ∨ r.left = .number := by
        cases hd : r.left <;> rw [hd] at hlb <;> simp [Domain.bind] at hlb ⊢
      obtain ⟨h3, hres⟩ := rules_closed r hr o ho hleft
      have hright : (match r.right with
          | .operand d => d == .safeInteger || d == .number
          | .constant _ => true
          | .absent => false) = true := by
        cases hd : r.right with
        | operand d => rw [hd] at hrb; cases d <;> simp [Right.bind, Domain.bind] at hrb ⊢
        | constant c => rfl
        | absent => rw [hd] at hrb; simp [Right.bind] at hrb
      simp only [ArithRule.numericDomains, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        Option.isNone_iff_eq_none]
      exact ⟨⟨⟨hleft, h3⟩, hright⟩, hres⟩
    let v : RuleVar → Int := fun | .left => vl | .right => vr | _ => 0
    have hσ : Instance.Denotes (fun | .left => l | .right => rt | _ => none) val v := by
      intro x F c hx
      cases x
      · exact hdl F c hx
      · exact hdr F c hx
      all_goals cases hx
    obtain ⟨x, y, rfl, rfl, rfl⟩ := ArithRule.operation (rules_numeric r hr o ho hnd) hu
      (fun hd => (hal hd).imp fun _ h => h.1) (fun hd => (har hd).imp fun _ h => h.1)
    have hadl : r.left.Admits x (v .left) := by
      cases hd : r.left
      · obtain ⟨x', hx', hs⟩ := hal hd; cases hx'; exact hs
      · trivial
      all_goals rw [hd] at hlb; simp [Domain.bind] at hlb
    have hadr : r.right.Admits y (v .right) := by
      by_cases hd : r.right = .operand .number
      · rw [hd]; trivial
      · obtain ⟨y', hy', hs⟩ := har hd; cases hy'; exact hs
    have hprem : ∀ F ∈ r.premises, F.Holds (r.right.bound (v .right)) v := by
      intro F hF
      obtain ⟨G, hG, hh⟩ := hp F hF
      exact (RuleFact.instantiate_holds hσ hG).mp hh
    obtain ⟨res, hres, hconc⟩ := rules_bits r hr o ho hnd x y v hadl hadr hprem
    exact ⟨v, res, _, hσ, rfl, hres, hconc⟩
  · cases h

/-- **The forms of a bound instance**: the left operand's where its domain
is the safe integers, the right one's where it is not any number, and no
form for the result. -/
theorem ArithRule.bind_forms {V : Type} {r : ArithRule} {lf rf : Option (Linear.Form V × Int)} {σ : Instance V}
    {K : Int} (h : r.bind lf rf = some (σ, K)) :
    (∀ f, σ .left = some f → r.left = .safeInteger ∧ lf = some f) ∧
      (∀ f, σ .right = some f → r.right ≠ .operand .number ∧ rf = some f) ∧
      ∀ x, x ≠ .left → x ≠ .right → σ x = none := by
  simp only [ArithRule.bind] at h
  split at h
  · rename_i l rt K' hlb hrb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun f hx => ?_, fun f hx => ?_, fun x h1 h2 => by cases x <;> simp_all⟩
    · cases hd : r.left <;> rw [hd] at hlb <;>
        first | (simp [Domain.bind] at hlb; done) | simp only [Domain.bind, Option.map_eq_some_iff, Option.some.injEq] at hlb
      · obtain ⟨f', hf, rfl⟩ := hlb; cases hx; exact ⟨rfl, hf⟩
      · subst hlb; cases hx
    · cases hd : r.right with
      | operand d =>
        rw [hd] at hrb
        cases d <;> simp [Right.bind, Domain.bind] at hrb
        · obtain ⟨a, b, hf, rfl, rfl⟩ := hrb; cases hx; exact ⟨by simp, hf⟩
        · obtain ⟨rfl, rfl⟩ := hrb; cases hx
      | constant c =>
        rw [hd] at hrb
        match hrf : rf, hrb with
        | some ([], dv), hrb =>
          simp only [Right.bind] at hrb
          split at hrb
          · simp only [Option.some.injEq, Prod.mk.injEq] at hrb
            obtain ⟨rfl, rfl⟩ := hrb; cases hx; exact ⟨by simp, rfl⟩
          · cases hrb
        | some ((_ :: _), _), hrb => simp [Right.bind] at hrb
        | none, hrb => simp [Right.bind] at hrb
      | absent => rw [hd] at hrb; simp [Right.bind] at hrb
  · cases h

/-- An instance denoting `v` with the result's form denoting `y` denotes
`v` with the result at `y`. -/
theorem Instance.denotes_withResult {V : Type} {σ : Instance V} {val : V → Int} {v : RuleVar → Int}
    (hσ : ∀ x, x ≠ .result → ∀ F c, σ x = some (F, c) → Linear.Form.eval val F + c = v x)
    {yf : Option (Linear.Form V × Int)} {y : Int} (hy : ∀ F c, yf = some (F, c) → Linear.Form.eval val F + c = y) :
    (σ.withResult yf).Denotes val (resultAt v y) := by
  intro x F c hx
  by_cases hr : x = .result
  · subst hr; exact hy F c hx
  · have he : (σ.withResult yf) x = σ x := by cases x <;> simp_all [Instance.withResult]
    have hv : resultAt v y x = v x := by cases x <;> simp_all [resultAt]
    rw [he] at hx
    rw [hv]
    exact hσ x hr F c hx

/-- The base variable a variable reads. -/
def RuleVar.base : RuleVar → Base
  | .left => .left | .right => .right | .third => .third | .result => .result
  | .len b => b

/-- The variable of a base. -/
def Base.var : Base → RuleVar
  | .left => .left | .right => .right | .third => .third | .result => .result

/-- The terms a rule's facts may name: a variable's value where its sort is
the safe integers (a constant is one), and its length where it is a
string, an array or a typed array. A fact naming any other has no value. -/
def ArithRule.integerVar (r : ArithRule) (x : RuleVar) : Bool :=
  match ((r.variables.find? (·.1 == x.base.var)).map (·.2.2) : Option VarSort), x with
  | some VarSort.safeInt, .left | some VarSort.safeInt, .right | some VarSort.safeInt, .third
  | some VarSort.safeInt, .result => true
  | some VarSort.string, .len _ | some VarSort.array, .len _ | some VarSort.typedArray, .len _ => true
  | _, _ => false

/-- Every fact of a rule names only terms with integer values. -/
def ArithRule.factsInteger (r : ArithRule) : Bool :=
  (r.premises ++ r.conclusion).all fun F => F.terms.all fun (x, _) => r.integerVar x

-- A proved rule's facts name integers alone; an assumed one may read a
-- fact over a number as the note does, holding of an integer alone.
#guard rules.all fun r => r.trust != .proved || r.factsInteger

end Verification.ArithmeticRules
