module

public import Verification.Paper.TolerantFrames.ParityEvidence
public import Verification.Semantics.Footprints.StepRelations
public import Verification.Semantics.Facts.HeapKnowledge
public import Verification.Semantics.Footprints.ArithmeticRules

@[expose] public section

/-! # Parity derivations: two-state formulas and the checked consequence

The two-state formulas and the checked derivation of the design
`docs/drafts/parity-interfaces.md`, I4 ("Two-state formulas", "Checked
derivations", "Arithmetic indices and range conditions"), over the assertion
arena (`ParityAssertions`). A formula is read at a `TwoState`: the
environments and states at a command's entry (`before`, the note's `old`)
and at one of its exits (`after`), with one invocation mark.

`Derivation arena Γ F` is a checked derivation of `F` from the premises `Γ`;
its constructors are the rule schemas of the note "Tolerant frames"
(`docs/drafts/tolerant-frames-note/note.tex`) that read no region
membership: the connectives, guards, witnesses, substitution, the laws of the
modality (§4, Proposition "Laws"), the axioms (Grow) and (Dense) (§5,
Proposition "Axioms of the atoms"), Frame and Frame⁺ (§6, "Programs"),
linear arithmetic by `Linear.check` certificates, and the arithmetic of
bound facts: the arithmetic rules of `ArithmeticRules.rules`, the UTF-16 length of a string, a string's element
read, the length of a concatenation, and the sum at the `2^53` boundary.
`RawDerivation` is the untrusted finite proof data `checkDerivation` checks
into a derivation, and `Derivation.sound` is the common consequence theorem. -/
namespace Verification.Parity
open Verification Footprints HeapKnowledge TolerantFrames

/-! ## Two-state formulas -/

namespace TwoState

/-- The two-state with the environment of phase `p` replaced. -/
def withEnv (s : TwoState) : Phase → Env → TwoState
  | .before, η => { s with beforeEnv := η }
  | .after, η => { s with afterEnv := η }

/-- The two-state with entry and exit exchanged. -/
def swap (s : TwoState) : TwoState := ⟨s.afterEnv, s.beforeEnv, s.mark, s.after, s.before⟩

@[simp] theorem env_withEnv (s : TwoState) (p : Phase) (η : Env) : (s.withEnv p η).env p = η := by
  cases p <;> rfl

@[simp] theorem state_withEnv (s : TwoState) (p q : Phase) (η : Env) : (s.withEnv p η).state q = s.state q := by
  cases p <;> cases q <;> rfl

@[simp] theorem mark_withEnv (s : TwoState) (p : Phase) (η : Env) : (s.withEnv p η).mark = s.mark := by
  cases p <;> rfl

@[simp] theorem env_swap (s : TwoState) (p : Phase) : s.swap.env p = s.env p.swap := by cases p <;> rfl
@[simp] theorem state_swap (s : TwoState) (p : Phase) : s.swap.state p = s.state p.swap := by cases p <;> rfl

end TwoState

@[simp] theorem stepValue_tag (s : TwoState) (p : Phase) (t : Term) :
    stepValue s (tagVar p t) = termAt (s.env p) (s.state p).h t := by
  cases p <;> rfl

theorem stepValue_swap (s : TwoState) (v : StepVar) : stepValue s.swap v = stepValue s (stepSwap v) := by
  cases v <;> rfl

/-- A fact with its variables renamed. -/
def renameFact {V W : Type} (g : V → W) : Linear.Fact V → Linear.Fact W
  | .le f d => .le (f.map fun (x, c) => (g x, c)) d
  | .ne f d => .ne (f.map fun (x, c) => (g x, c)) d

private theorem eval_rename {V W : Type} (g : V → W) (v : W → Int) (f : Linear.Form V) :
    Linear.Form.eval v (f.map fun (x, c) => (g x, c)) = Linear.Form.eval (v ∘ g) f := by
  induction f with
  | nil => rfl
  | cons p t ih => obtain ⟨x, c⟩ := p; simp only [List.map_cons, Linear.Form.eval, ih, Function.comp]

/-- **A renamed fact holds where the fact holds of the renamed valuation.** -/
theorem factAt_rename {V W : Type} (g : V → W) (val : W → Option Int) (F : Linear.Fact V) :
    FactAt val (renameFact g F) ↔ FactAt (val ∘ g) F := by
  have hv : (renameFact g F).vars = F.vars.map g := by
    cases F <;> simp [renameFact, Linear.Fact.vars, Function.comp_def]
  unfold FactAt
  rw [hv]
  have hh : (renameFact g F).Holds (fun x => (val x).getD 0) ↔ F.Holds (fun x => ((val ∘ g) x).getD 0) := by
    cases F <;> simp only [renameFact, Linear.Fact.Holds, eval_rename] <;> rfl
  rw [hh]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp]

/-- A linear fact over current terms read in phase `p`. -/
def tagFact (p : Phase) (F : Linear.Fact Term) : Linear.Fact StepVar := renameFact (tagVar p) F

theorem factAt_tag (s : TwoState) (p : Phase) (F : Linear.Fact Term) :
    FactAt (stepValue s) (tagFact p F) ↔ FactAt (termAt (s.env p) (s.state p).h) F := by
  rw [tagFact, factAt_rename]
  exact Iff.of_eq (congrArg (FactAt · F) (funext fun t => stepValue_tag s p t))

/-- Whether a post reads the entry state. -/
def OperationPostF.readsBefore : OperationPost → Bool
  | .lengthsKept .. | .boundedWrite .. | .push .. | .fact .. | .spineExtends .. | .spineWithin .. | .viewWrite .. | .shallowCopy .. => true
  | _ => false

/-- The conjunction of a list of formulas. -/
def conj : List Formula → Formula
  | [] => .truth
  | F :: t => .and F (conj t)

theorem holds_conj {arena : AssertionArena} {s : TwoState} :
    ∀ {l : List Formula}, Holds arena s (conj l) ↔ ∀ F ∈ l, Holds arena s F
  | [] => by simp [conj, Holds]
  | F :: t => by simp only [conj, Holds, holds_conj, List.mem_cons, forall_eq_or_imp]

/-- Entry and exit exchanged in a formula reading states alone. -/
def FormulaF.swap : Formula → Formula
  | .at p a => .at p.swap a
  | .linear F => .linear (renameFact stepSwap F)
  | .defined v => .defined (stepSwap v)
  | .and F G => .and F.swap G.swap
  | F => F

/-- A formula reading the two states symmetrically: assertions, linear
facts and their connectives. -/
def FormulaF.swappable : Formula → Bool
  | .at _ _ | .linear _ | .defined _ | .truth | .falsity => true
  | .and F G => F.swappable && G.swappable
  | _ => false

theorem holds_swap {arena : AssertionArena} {s : TwoState} :
    ∀ {F : Formula}, F.swappable = true → (Holds arena s.swap F.swap ↔ Holds arena s F)
  | .at p a, _ => by cases p <;> rfl
  | .linear F, _ => by
    simp only [FormulaF.swap, Holds, factAt_rename]
    exact Iff.of_eq (congrArg (FactAt · F) (funext fun v => by cases v <;> rfl))
  | .defined v, _ => by cases v <;> rfl
  | .and F G, h => by
    simp only [FormulaF.swappable, Bool.and_eq_true] at h
    simp only [FormulaF.swap, Holds, holds_swap h.1, holds_swap h.2]
  | .truth, _ => Iff.rfl
  | .falsity, _ => Iff.rfl

/-! ## The arithmetic conclusions -/

/-- The safe integer a path reads at the exit. -/
def av (p : Path) : StepVar := .after (p.term .value)

/-- The UTF-16 length of the string a path reads at the exit. -/
def alen (p : Path) : StepVar := .after (p.term .strLength)

/-- The note's (Grow) atom `y ≤ |x|`. -/
def lowerFact (y x : Nat) : Linear.Fact Term := .le [(Term.value y, 1), (Term.length x, -1)] 0

/-- A linear fact over current terms read at the exit. -/
def lin (G : Linear.Fact Term) : Formula := .linear (tagFact .after G)

/-- The safe integer a path reads, as a current term. -/
abbrev vt (p : Path) : Term := p.term .value

/-- **An operand with its value evidence** (the note, §6, "Arithmetic
steps": the constants are literals or variables with a known constant
value): a path read as its own safe integer, a path proved equal
to a constant, or a literal number. These are the operands of the pass's
producers (`IndexWrites.operandForm`: a slot the knowledge states a safe
integer, that slot's checked constant `knownConstant`, or a literal). -/
inductive Operand where
  | var (p : Path)
  | const (p : Path) (c : Int)
  | literal (b : UInt64)
  deriving DecidableEq

/-- The witness an operation reads the operand at. -/
def Operand.witness : Operand → Witness
  | .var p | .const p _ => .path p
  | .literal b => .literal (.num b)

/-- The operand's value as a linear form over current terms plus a constant. -/
def Operand.form : Operand → Option (Linear.Form Term × Int)
  | .var p => some ([(vt p, 1)], 0)
  | .const _ c => some ([], c)
  | .literal b => (SafeIntegers.safeIntOfBits b).map fun i => ([], i)

/-- The evidence an operand's form needs: a path's safe integer defined, a
path's value equal to the constant, nothing for a literal. -/
def Operand.premise : Operand → Formula
  | .var p => .defined (.after (vt p))
  | .const p c => conj [lin (.le [(vt p, 1)] c), lin (.le [(vt p, -1)] (-c))]
  | .literal _ => .truth

/-- The result a path reads is a safe integer (`IndexFact.int`). -/
def safeFact (y : Path) : Formula := .defined (.after (vt y))

/-- **A rule's operands bound at a two-state** (`ArithmeticRules.ArithRule.bind`):
the operands' forms over current terms. -/
def ruleInstance (r : ArithmeticRules.ArithRule) (l rt : Operand) :
    Option (ArithmeticRules.Instance Term × Int) :=
  r.bind l.form rt.form

/-- The evidence a rule's operands need: each operand's that its domain
reads as a safe integer, a constant's. -/
def ruleEvidence (r : ArithmeticRules.ArithRule) (l rt : Operand) : Formula :=
  conj ((if r.left = .safeInteger then [l.premise] else []) ++
    (if r.right = .operand .number then [] else [rt.premise]))

/-- The result's form of a rule at a two-state: the safe integer the path
reads, where the result is one. -/
def resultTerm (y : Path) : ArithmeticRules.Domain → Option (Linear.Form Term × Int)
  | .safeInteger => some ([(vt y, 1)], 0)
  | _ => none

/-- The formula of the result's domain: the path reads a safe integer. -/
def resultFacts (y : Path) : ArithmeticRules.Domain → List Formula
  | .safeInteger => [safeFact y]
  | _ => []

/-- A rule's premises at a two-state, each a linear fact over current terms. -/
def rulePremises (r : ArithmeticRules.ArithRule) (l rt : Operand) : Option Formula :=
  match ruleInstance r l rt with
  | some (σ, K) => (ArithmeticRules.instantiateAll σ K r.premises).map fun ps => conj (ps.map lin)
  | none => none

/-- **A rule's conclusion at a two-state**: the result's domain and each
conclusion over current terms, the result the path `y` reads. -/
def ruleConclusion (r : ArithmeticRules.ArithRule) (l rt : Operand) (y : Path) : Option Formula :=
  match ruleInstance r l rt with
  | some (σ, K) => (ArithmeticRules.instantiateAll (σ.withResult (resultTerm y r.result)) K r.conclusion).map
      fun cs => conj (resultFacts y r.result ++ cs.map lin)
  | none => none

/-- `y = F + c` as two current linear facts. -/
def exactTermFacts (y : Path) (F : Linear.Form Term) (c : Int) : Linear.Fact Term × Linear.Fact Term :=
  (.le ((vt y, 1) :: F.scale (-1)) c, .le ((vt y, -1) :: F) (-c))

/-- `y` a safe integer and `y = F + c` (`IndexWrites.valueAtoms`). -/
def valueFacts (y : Path) (F : Linear.Form Term) (c : Int) : Formula :=
  conj [safeFact y, lin (exactTermFacts y F c).1, lin (exactTermFacts y F c).2]

/-- `x = |s|`: the operand is a string's length. -/
def lengthEq (x s : Path) : Formula :=
  conj [lin (.le [(vt x, 1), (s.term .strLength, -1)] 0), lin (.le [(vt x, -1), (s.term .strLength, 1)] 0)]

/-- The operand is one: the literal `1`, or a path whose safe integer is `1`
(`IndexWrites.stringLengthPlusOne`'s `isOne`). -/
def oneFacts : Operand → Option Formula
  | .literal b => if SafeIntegers.safeIntOfBits b = some 1 then some .truth else none
  | .var p => some (conj [lin (.le [(vt p, 1)] 1), lin (.le [(vt p, -1)] (-1))])
  | .const _ _ => none

/-- A term's lower and upper string-length range. -/
def strRange (t : StepVar) : Formula :=
  conj [.linear (.le [(t, -1)] 0), .linear (.le [(t, 1)] (2 ^ 53 - 1))]

/-- `|y| = |x| + |z|`. -/
def concatFacts (x z y : Path) : Formula :=
  conj [.linear (.le [(alen y, 1), (alen x, -1), (alen z, -1)] 0),
    .linear (.le [(alen y, -1), (alen x, 1), (alen z, 1)] 0)]

/-- `y = |x|`. -/
def lengthReadFacts (x y : Path) : Formula :=
  conj [safeFact y, .linear (.le [(av y, 1), (alen x, -1)] 0), .linear (.le [(av y, -1), (alen x, 1)] 0)]

/-- `|y| = 1`. -/
def unitFacts (y : Path) : Formula :=
  conj [.linear (.le [(alen y, 1)] 1), .linear (.le [(alen y, -1)] (-1))]

/-- A valid string index: `0 ≤ i`, `i + 1 ≤ |x|`, and `i ≤ 2^32 − 2`. The
last bound is the code-unit model's: a string's element read (`codeUnitAt`)
reads its index through `indexOfBits`, which denotes indices below
`2^32 − 1` alone. -/
def stringIndexFacts (x i : Path) : Formula :=
  conj [.linear (.le [(av i, -1)] 0), .linear (.le [(av i, 1), (alen x, -1)] (-1)),
    .linear (.le [(av i, 1)] (2 ^ 32 - 2))]

/-- Linear certificate check: the certificate concludes the goal from the
facts, and the goal names only terms the facts name. -/
def linearCheck (Fs : List (Linear.Fact StepVar)) (defs : List StepVar) (steps : List (Linear.Step StepVar))
    (G : Linear.Fact StepVar) : Bool :=
  (match Linear.check Fs steps with
    | some out => out.contains G
    | none => false) && G.vars.all fun x => defs.contains x || Fs.any fun F => F.vars.contains x

/-! ## The exact postconditions of writes -/

/-- The length of the array at entry slot `x`. -/
def lenB (x : Nat) : StepVar := .before (Term.length x)
/-- The length of the array at exit slot `x`. -/
def lenA (x : Nat) : StepVar := .after (Term.length x)

/-- `|x'| = old(|x|) + k`. -/
def lengthStep (x x' : Nat) (k : Int) : Formula :=
  conj [.linear (.le [(lenA x', 1), (lenB x, -1)] k), .linear (.le [(lenB x, 1), (lenA x', -1)] (-k))]

/-- `i = old(|x|)` and `old(|x|) < N`: Write-End's premise. -/
def atEndFacts (x i : Nat) : Formula :=
  conj [.linear (.le [(.before (Term.value i), 1), (lenB x, -1)] 0),
    .linear (.le [(lenB x, 1), (.before (Term.value i), -1)] 0), .linear (.le [(lenB x, 1)] (maxArrayLength - 1))]

/-! ## Reading a formula one slot further -/

/-- A two-state variable of phase `p` read one slot further. -/
def shiftVar (p : Phase) : StepVar → StepVar
  | .before t => if p = .before then .before (Term.now t.kind (t.slot + 1) t.path) else .before t
  | .after t => if p = .after then .after (Term.now t.kind (t.slot + 1) t.path) else .after t

def OperationPostF.shift : OperationPost → OperationPost
  | .arith op l r y => .arith op l.shift r.shift ⟨y.root + 1, y.fields⟩
  | .stringLength x y => .stringLength ⟨x.root + 1, x.fields⟩ ⟨y.root + 1, y.fields⟩
  | .stringRead x i y => .stringRead ⟨x.root + 1, x.fields⟩ i.shift ⟨y.root + 1, y.fields⟩
  | .lengthsKept x x' => .lengthsKept x (x' + 1)
  | .boundedWrite x i x' => .boundedWrite x i (x' + 1)
  | .push x x' args => .push x (x' + 1) args
  | .fact p l F => .fact p (if p = .after then l + 1 else l) F
  | .freshSpine x => .freshSpine (x + 1)
  | .freshObject x => .freshObject (x + 1)
  | .freshRegion x => .freshRegion (x + 1)
  | .freshBuffer x => .freshBuffer (x + 1)
  | .elementsWhen x v y R => .elementsWhen (x + 1) v (y + 1) R
  | .spineExtends x => .spineExtends x
  | .spineWithin x => .spineWithin x
  | .viewWrite x i v f => .viewWrite x i v f
  | .shallowCopy x x' => .shallowCopy x (x' + 1)

/-- **`F'` is `F` with the valuation of phase `p` read one slot further**:
assertions by the shift substitution of the slots below `n`, terms of phase
`p` at their next slot, an entry transition with its roots renamed, an exit
operation and an exit transport with their roots shifted. -/
def shiftFormula (nodes : Array AssertionNode) (p : Phase) (n : Nat) : Formula → Formula → Bool
  | .at q a, .at q' a' => q == q' && (if q = p then substCheck nodes (Substitution.shift n) a.index a'.index else a == a')
  | .linear F, .linear F' => F' == renameFact (shiftVar p) F
  | .defined v, .defined v' => v' == shiftVar p v
  | .transition Φ, .transition Φ' => if p = .before then Φ' == Footprint.rename (· + 1) Φ else Φ' == Φ
  | .operation q, .operation q' => if p = .after then q' == q.shift else !q.readsBefore && q' == q
  | .transport θ, .transport θ' => p == .after && !θ.boxed && θ.stable.isEmpty && θ' == ⟨θ.images.map Witness.shift, false, []⟩
  | .and F G, .and F' G' => shiftFormula nodes p n F F' && shiftFormula nodes p n G G'
  | .truth, .truth => true
  | .falsity, .falsity => true
  | _, _ => false

/-- A scalar variable at the index term `k`: the index is `k`, a parameter
is itself. -/
def boundAt (k : Term) : Bound → Option Term
  | .index => some k
  | .free t => some t
  | _ => none

/-- The atomic clauses of a scalar body reading the index and the
parameters alone, at the index `k`. -/
def everyInstances (body : List (LinearClause Bound)) (k : Term) : List (Linear.Fact Term) :=
  body.filterMap fun
    | .atom F => F.mapVars (boundAt k)
    | _ => none

/-! ## Derivations -/

/-- **A checked derivation of one two-state formula** (I4, `Derivation`).
`Γ` holds the premises. Each constructor is a rule schema of the note, its
side conditions decided on the arena. -/
inductive Derivation (arena : AssertionArena) : List Formula → Formula → Type where
  /-- A premise. -/
  | assumption {Γ F} (h : F ∈ Γ) : Derivation arena Γ F
  | truth {Γ} : Derivation arena Γ .truth
  | falseElim {Γ F} (d : Derivation arena Γ .falsity) : Derivation arena Γ F
  | andIntro {Γ F G} (d : Derivation arena Γ F) (e : Derivation arena Γ G) : Derivation arena Γ (.and F G)
  | andLeft {Γ F G} (d : Derivation arena Γ (.and F G)) : Derivation arena Γ F
  | andRight {Γ F G} (d : Derivation arena Γ (.and F G)) : Derivation arena Γ G
  | cut {Γ F G} (d : Derivation arena Γ F) (e : Derivation arena (F :: Γ) G) : Derivation arena Γ G
  /-- The assertion `true`, at either phase. -/
  | atTruth {Γ p a} (hn : arena.nodes[a.index]? = some .truth) : Derivation arena Γ (.at p a)
  /-- The assertion `false` proves anything. -/
  | atFalse {Γ p a F} (hn : arena.nodes[a.index]? = some .falsity) (d : Derivation arena Γ (.at p a)) :
      Derivation arena Γ F
  | atAndIntro {Γ p a l r} (hn : arena.nodes[a.index]? = some (.and l r))
      (dl : Derivation arena Γ (.at p l)) (dr : Derivation arena Γ (.at p r)) : Derivation arena Γ (.at p a)
  | atAndLeft {Γ p a l r} (hn : arena.nodes[a.index]? = some (.and l r)) (d : Derivation arena Γ (.at p a)) :
      Derivation arena Γ (.at p l)
  | atAndRight {Γ p a l r} (hn : arena.nodes[a.index]? = some (.and l r)) (d : Derivation arena Γ (.at p a)) :
      Derivation arena Γ (.at p r)
  /-- `g ⊢ g ∨ A`. -/
  | guardLeft {Γ p a g b} (hn : arena.nodes[a.index]? = some (.guarded g b)) (d : Derivation arena Γ (.at p g)) :
      Derivation arena Γ (.at p a)
  /-- `A ⊢ g ∨ A`. -/
  | guardRight {Γ p a g b} (hn : arena.nodes[a.index]? = some (.guarded g b)) (d : Derivation arena Γ (.at p b)) :
      Derivation arena Γ (.at p a)
  /-- Cases on `g ∨ A`. -/
  | guardCases {Γ p a g b F} (hn : arena.nodes[a.index]? = some (.guarded g b)) (d : Derivation arena Γ (.at p a))
      (dg : Derivation arena (.at p g :: Γ) F) (db : Derivation arena (.at p b :: Γ) F) : Derivation arena Γ F
  /-- `π` defined and `A[π/v]` give `∃v. A`. -/
  | existsIntro {Γ p a b c e} (w : Path) (n : Nat) (hn : arena.nodes[a.index]? = some (.existsValue b))
      (hc : substCheck arena.nodes (Substitution.instantiate (.path w) n) b.index c.index = true)
      (he : arena.nodes[e.index]? = some (.atom (.equal w (.path w))))
      (de : Derivation arena Γ (.at p e)) (dc : Derivation arena Γ (.at p c)) : Derivation arena Γ (.at p a)
  /-- `A[ℓ/v]` gives `∃v. A` for a literal `ℓ`. -/
  | existsIntroLiteral {Γ p a b c} (ℓ : Val) (n : Nat) (hn : arena.nodes[a.index]? = some (.existsValue b))
      (hc : substCheck arena.nodes (Substitution.instantiate (.literal ℓ) n) b.index c.index = true)
      (dc : Derivation arena Γ (.at p c)) : Derivation arena Γ (.at p a)
  /-- Open `∃v. B` at phase `p`: the eigenvariable is slot `0` of that
  phase's valuation; the ambient premises `Γ'` and the conclusion `G'` are
  formulas of `Γ` and `G` read one slot further, so the eigenvariable occurs
  in none of them. -/
  | existsElim {Γ Γ' p a b G G'} (n : Nat) (hn : arena.nodes[a.index]? = some (.existsValue b))
      (hΓ : Γ'.all (fun F' => Γ.any fun F => shiftFormula arena.nodes p n F F') = true)
      (hG : shiftFormula arena.nodes p n G G' = true)
      (d : Derivation arena Γ (.at p a)) (e : Derivation arena (.at p b :: Γ') G') : Derivation arena Γ G
  /-- `π ≐ π'` and `A[π/v]` give `A[π'/v]`. -/
  | equalitySubst {Γ p} {b c₁ c₂ e : AssertionRef} (w w' : Path) (n : Nat)
      (h₁ : substCheck arena.nodes (Substitution.instantiate (.path w) n) b.index c₁.index = true)
      (h₂ : substCheck arena.nodes (Substitution.instantiate (.path w') n) b.index c₂.index = true)
      (he : arena.nodes[e.index]? = some (.atom (.equal w (.path w'))))
      (de : Derivation arena Γ (.at p e)) (d : Derivation arena Γ (.at p c₁)) : Derivation arena Γ (.at p c₂)
  /-- A derivation reading the states symmetrically holds with entry and
  exit exchanged: a one-state derivation read before the command. -/
  | oldLift {Γ F} (hΓ : Γ.all FormulaF.swappable = true) (hF : F.swappable = true)
      (d : Derivation arena (Γ.map FormulaF.swap) F.swap) : Derivation arena Γ F
  /-- Law (a): `□_Φ A ⊢ A`. -/
  | boxElim {Γ p a b Φ} (hn : arena.nodes[a.index]? = some (.box Φ b)) (d : Derivation arena Γ (.at p a)) :
      Derivation arena Γ (.at p b)
  /-- Law (b): `□_Φ A ∧ □_Φ B ⊢ □_Φ (A ∧ B)`. -/
  | boxAndIntro {Γ p a c l r bl br Φ} (hn : arena.nodes[a.index]? = some (.box Φ c))
      (hc : arena.nodes[c.index]? = some (.and l r)) (hl : arena.nodes[bl.index]? = some (.box Φ l))
      (hr : arena.nodes[br.index]? = some (.box Φ r))
      (dl : Derivation arena Γ (.at p bl)) (dr : Derivation arena Γ (.at p br)) : Derivation arena Γ (.at p a)
  /-- Law (b): `□_Φ (A ∧ B) ⊢ □_Φ A`. -/
  | boxAndLeft {Γ p a c l r bl Φ} (hn : arena.nodes[a.index]? = some (.box Φ c))
      (hc : arena.nodes[c.index]? = some (.and l r)) (hl : arena.nodes[bl.index]? = some (.box Φ l))
      (d : Derivation arena Γ (.at p a)) : Derivation arena Γ (.at p bl)
  /-- Law (b): `□_Φ (A ∧ B) ⊢ □_Φ B`. -/
  | boxAndRight {Γ p a c l r br Φ} (hn : arena.nodes[a.index]? = some (.box Φ c))
      (hc : arena.nodes[c.index]? = some (.and l r)) (hr : arena.nodes[br.index]? = some (.box Φ r))
      (d : Derivation arena Γ (.at p a)) : Derivation arena Γ (.at p br)
  /-- Law (b): a context-free `A ⊢ B` gives `□_Φ A ⊢ □_Φ B`. -/
  | boxMono {Γ p a b x y Φ} (ha : arena.nodes[a.index]? = some (.box Φ x)) (hb : arena.nodes[b.index]? = some (.box Φ y))
      (e : Derivation arena [.at .after x] (.at .after y)) (d : Derivation arena Γ (.at p a)) :
      Derivation arena Γ (.at p b)
  /-- Law (c): `Φ ⊑ Ψ` under `K`, by an inclusion certificate, gives
  `K ∧ □_Ψ A ⊢ □_Φ A`. -/
  | boxAnti {Γ p a b x K Φ Ψ} (ev : InclusionEvidence) (hev : ev.check arena K Φ Ψ = true)
      (ha : arena.nodes[a.index]? = some (.box Ψ x)) (hb : arena.nodes[b.index]? = some (.box Φ x))
      (dK : Derivation arena Γ (.at p K)) (d : Derivation arena Γ (.at p a)) : Derivation arena Γ (.at p b)
  /-- Law (d): `g ∨ □_Φ A ⊢ □_Φ (g ∨ A)` for the invariant guard `g`. -/
  | boxGuard {Γ p a g bx x b c Φ} (ha : arena.nodes[a.index]? = some (.guarded g bx))
      (hbx : arena.nodes[bx.index]? = some (.box Φ x)) (hb : arena.nodes[b.index]? = some (.box Φ c))
      (hc : arena.nodes[c.index]? = some (.guarded g x)) (d : Derivation arena Γ (.at p a)) :
      Derivation arena Γ (.at p b)
  /-- Law (e): `D ∧ □_Φ A ⊢ □_Φ □_Φ A` for `Φ` rigid on the domain `D`, by
  a rigidity certificate. -/
  | boxIdem {Γ p a b x D Φ} (ev : RigidityEvidence) (hev : ev.check arena D Φ = true)
      (ha : arena.nodes[a.index]? = some (.box Φ x)) (hb : arena.nodes[b.index]? = some (.box Φ a))
      (dD : Derivation arena Γ (.at p D)) (d : Derivation arena Γ (.at p a)) : Derivation arena Γ (.at p b)
  /-- **The tolerant frame theorem** (the note, §5, Theorem "Tolerant
  frame"): `S` supports `A` in a context, `Φ` respects `S` under `K` (the
  note's pairwise definition), and the context holds throughout the modal
  domain of an assertion `g` derived from `K`: `K ∧ A ⊢ □_Φ A`. -/
  | tolerantFrame {Γ p K A b g Φ} (S : Footprint) (sev : SupportEvidence) (rev : RespectEvidence)
      (cev : ContextEvidence) (hs : sev.check arena A S = true) (hr : rev.check arena K S Φ = true)
      (hc : cev.check arena g = true) (hb : arena.nodes[b.index]? = some (.box Φ A))
      (e : Derivation arena [.at .after K] (.at .after g)) (dK : Derivation arena Γ (.at p K))
      (dA : Derivation arena Γ (.at p A)) : Derivation arena Γ (.at p b)
  /-- **(Rigid)** (the note, §5, Proposition "Axioms of the atoms"):
  `rigid(π) ∧ a(π) ⊢ □_Φ a(π)` where `a(y) ⊢ □_Φ a(y)` for a fresh `y`. The
  fresh `y` is slot `0` of the valuation the premise derivation reads, `a(π)`
  is `a` with `π` for `y` (capture-avoiding), and the premise's effect `Ψ` is
  `Φ` read one slot further, so it names no `y`. -/
  | rigidSubst {Γ p r a c bx bc} (π : Path) (n : Nat) (Φ : Footprint)
      (hr : rigidPathOf arena.nodes r = some π)
      (hc : substCheck arena.nodes (Substitution.instantiate (.path π) n) a.index c.index = true)
      (hbx : arena.nodes[bx.index]? = some (.box (Footprint.rename (· + 1) Φ) a))
      (hbc : arena.nodes[bc.index]? = some (.box Φ c))
      (e : Derivation arena [.at .after a] (.at .after bx))
      (dr : Derivation arena Γ (.at p r)) (dc : Derivation arena Γ (.at p c)) : Derivation arena Γ (.at p bc)
  /-- Bounded quantification over an empty range: `n ≤ 0` and `π` an
  array give `every(π, n, φ)`. -/
  | everyEmpty {Γ p a d} (π : Path) (n z : Term) (body : List (LinearClause Bound))
      (ha : arena.nodes[a.index]? = some (.atom (.every π n body)))
      (hd : arena.nodes[d.index]? = some (.atom (.dense π z))) (dd : Derivation arena Γ (.at p d))
      (dn : Derivation arena Γ (.linear (tagFact p (.le [(n, 1)] 0)))) : Derivation arena Γ (.at p a)
  /-- Bounded quantification at an index: `every(π, n, φ)` and `0 ≤ k < n`
  give each atomic clause of `φ` reading the index and the parameters, at
  `k`. -/
  | everyElim {Γ p a} (π : Path) (n k : Term) (body : List (LinearClause Bound)) (G : Linear.Fact Term)
      (ha : arena.nodes[a.index]? = some (.atom (.every π n body))) (hG : G ∈ everyInstances body k)
      (d : Derivation arena Γ (.at p a)) (dk : Derivation arena Γ (.linear (tagFact p (.le [(k, -1)] 0))))
      (dlt : Derivation arena Γ (.linear (tagFact p (.le [(k, 1), (n, -1)] (-1))))) :
      Derivation arena Γ (.linear (tagFact p G))
  /-- Frame (the note, §6): `old(□_Φ A) ∧ tr_Φ` gives `A` at the exit, its
  names transported by `θ`. -/
  | frame {Γ a b c Φ} (θ : Substitution) (ha : arena.nodes[a.index]? = some (.box Φ b))
      (hc : substCheck arena.nodes θ b.index c.index = true)
      (d : Derivation arena Γ (.at .before a)) (dt : Derivation arena Γ (.transition Φ))
      (dθ : Derivation arena Γ (.transport θ)) : Derivation arena Γ (.at .after c)
  /-- **A transport with rigid path images** (I5, "Substitution and
  marks": a substituted mutable path needs its agreement over the modal
  domain): a transport whose listed path images are rigid at the exit holds
  under every box. -/
  | transportRigid {Γ} (θ : Substitution) (rigid : List (Nat × AssertionRef))
      (hθ : θ.boxed = false ∧ θ.stable = rigid.map Prod.fst)
      (hr : rigid.all (fun ir => match rigidPathOf arena.nodes ir.2, θ.images[ir.1]? with
        | some q, some (.path q') => q == q'
        | _, _ => false) = true)
      (d : Derivation arena Γ (.transport { θ with stable := [] }))
      (dr : Derivation arena Γ (conj (rigid.map fun ir => .at .after ir.2))) : Derivation arena Γ (.transport θ)
  /-- Frame⁺ (the note, §6): for an effect rigid on the domain `D` the box
  itself holds at the exit. -/
  | framePlus {Γ a b c D Φ} (ev : RigidityEvidence) (hev : ev.check arena D Φ = true) (θ : Substitution)
      (ha : arena.nodes[a.index]? = some (.box Φ b)) (hc : substCheck arena.nodes θ a.index c.index = true)
      (dD : Derivation arena Γ (.at .before D)) (d : Derivation arena Γ (.at .before a))
      (dt : Derivation arena Γ (.transition Φ)) (dθ : Derivation arena Γ (.transport θ)) :
      Derivation arena Γ (.at .after c)
  /-- Linear arithmetic over defined terms, by a `Linear.check` certificate. -/
  | linear {Γ G} (Fs : List (Linear.Fact StepVar)) (defs : List StepVar) (steps : List (Linear.Step StepVar))
      (hc : linearCheck Fs defs steps G = true) (d : Derivation arena Γ (conj (Fs.map .linear)))
      (dd : Derivation arena Γ (conj (defs.map .defined))) : Derivation arena Γ (.linear G)
  /-- A linear fact defines each of its terms. -/
  | definedOfLinear {Γ F v} (hv : v ∈ F.vars) (d : Derivation arena Γ (.linear F)) : Derivation arena Γ (.defined v)
  /-- The atom `defined(t)` is the definedness of `t` at its phase. -/
  | definedToAtom {Γ p a t} (ha : arena.nodes[a.index]? = some (.atom (.defined t)))
      (d : Derivation arena Γ (.defined (tagVar p t))) : Derivation arena Γ (.at p a)
  | atomToDefined {Γ p a t} (ha : arena.nodes[a.index]? = some (.atom (.defined t)))
      (d : Derivation arena Γ (.at p a)) : Derivation arena Γ (.defined (tagVar p t))
  /-- `safeInt(π)` is the definedness of `π`'s safe integer. -/
  | safeIntToDefined {Γ p a π} (ha : arena.nodes[a.index]? = some (.atom (.safeInt π)))
      (d : Derivation arena Γ (.at p a)) : Derivation arena Γ (.defined (tagVar p (π.term .value)))
  | definedToSafeInt {Γ p a π} (ha : arena.nodes[a.index]? = some (.atom (.safeInt π)))
      (d : Derivation arena Γ (.defined (tagVar p (π.term .value)))) : Derivation arena Γ (.at p a)
  /-- A linear atom read as a linear formula of its phase. -/
  | atomToLinear {Γ p a} (F : Linear.Fact Term) (ha : arena.nodes[a.index]? = some (.atom (.linear F)))
      (d : Derivation arena Γ (.at p a)) : Derivation arena Γ (.linear (tagFact p F))
  /-- A linear formula of one phase read as a linear atom. -/
  | linearToAtom {Γ p a} (F : Linear.Fact Term) (ha : arena.nodes[a.index]? = some (.atom (.linear F)))
      (d : Derivation arena Γ (.linear (tagFact p F))) : Derivation arena Γ (.at p a)
  /-- Atoms are a first-order language: `π ≐ v` and the contents of `π`
  of a kind `v` is not of are contradictory. -/
  | atomClash {Γ p e c F} (π : Path) (v : Val) (R : CallEffects.ElemPred) (hv : R.mem v = false)
      (he : arena.nodes[e.index]? = some (.atom (.equal π (.literal v))))
      (hc : arena.nodes[c.index]? = some (.atom (.contents π R)))
      (de : Derivation arena Γ (.at p e)) (dc : Derivation arena Γ (.at p c)) : Derivation arena Γ F
  /-- **Operands exchanged**: a step of a commuting operator
  (`Arith.commutes`, `ArithmeticRules.binop_comm`) is the step with its
  operands exchanged. -/
  | commute {Γ op l r y} (hc : op.commutes = true) (d : Derivation arena Γ (.operation (.arith op l r y))) :
      Derivation arena Γ (.operation (.arith op r l y))
  /-- **An arithmetic rule** (the note, §6, "Arithmetic steps";
  `ArithmeticRules.rules`): of `y = l op r`, the operation's evidence, the
  operands' evidence their domains need and a derivation of the premises
  give the conclusion. -/
  | arith {Γ} (r : ArithmeticRules.ArithRule) (hr : r ∈ ArithmeticRules.rules) {o : Arith}
      (ho : r.op = .binary o) (l rt : Operand) (y : Path)
      (P G : Formula) (hP : rulePremises r l rt = some P) (hG : ruleConclusion r l rt y = some G)
      (dop : Derivation arena Γ (.operation (.arith o l.witness rt.witness y)))
      (de : Derivation arena Γ (ruleEvidence r l rt)) (dp : Derivation arena Γ P) : Derivation arena Γ G
  /-- **The sum given past the range** (the note, §6, "Arithmetic steps":
  for `x = slen(s)`, `y = x + 1` is the safe integer `x + 1` or `2^53`; the
  pass's `stringLengthPlusOne`): of
  `y = x + 1` (either order) with `x = |s|`, `pastSafe(y)` or `y` the exact
  sum, a safe integer. -/
  | lengthSuccessor {Γ g pg e e₀ e' e₁ e₂} (l r : Operand) (y s : Path) (lengthLeft : Bool) (x : Path)
      (fl : Linear.Form Term) (cl : Int) (fr : Linear.Form Term) (cr : Int) (one : Formula)
      (hl : l.form = some (fl, cl)) (hr : r.form = some (fr, cr))
      (hx : (if lengthLeft then l else r) = .var x) (hone : oneFacts (if lengthLeft then r else l) = some one)
      (hg : arena.nodes[g.index]? = some (.guarded pg e)) (hpg : arena.nodes[pg.index]? = some (.atom (.pastSafe y)))
      (he : arena.nodes[e.index]? = some (.and e₀ e')) (he₀ : arena.nodes[e₀.index]? = some (.atom (.safeInt y)))
      (he' : arena.nodes[e'.index]? = some (.and e₁ e₂))
      (he₁ : arena.nodes[e₁.index]? = some (.atom (.linear (exactTermFacts y (fl ++ fr) (cl + cr)).1)))
      (he₂ : arena.nodes[e₂.index]? = some (.atom (.linear (exactTermFacts y (fl ++ fr) (cl + cr)).2)))
      (dop : Derivation arena Γ (.operation (.arith .add l.witness r.witness y)))
      (dl : Derivation arena Γ l.premise) (dr : Derivation arena Γ r.premise)
      (dlen : Derivation arena Γ (lengthEq x s)) (done : Derivation arena Γ one) :
      Derivation arena Γ (.at .after g)
  /-- **A defined string has its UTF-16 length**, in `[0, 2^53 − 1]` (the
  note, §6, "Arithmetic steps": `0 ≤ slen(s) ≤ M`). -/
  | stringLength {Γ p a} (t : Term) (ht : t.kind = .strLength) (ha : arena.nodes[a.index]? = some (.atom (.defined t)))
      (d : Derivation arena Γ (.at p a)) : Derivation arena Γ (strRange (tagVar p t))
  /-- **Str-Length** (the note, §6, "Arithmetic steps"): a string's length
  read is its UTF-16 length, a safe integer (the pass's atoms on `lenOf` of
  a string). -/
  | stringLengthRead {Γ} (x y : Path) (dop : Derivation arena Γ (.operation (.stringLength x y))) :
      Derivation arena Γ (lengthReadFacts x y)
  /-- **Str-Read** (the note, §6, "Arithmetic steps"): a string's element
  read at a valid index is one code unit. The index bound
  `i ≤ 2^32 − 2` is the code-unit model's (`stringIndexFacts`). No producer
  of the pass emits this consequence: it is no replacement of one. -/
  | stringRead {Γ} (x i y : Path) (dop : Derivation arena Γ (.operation (.stringRead x (.path i) y)))
      (di : Derivation arena Γ (stringIndexFacts x i)) : Derivation arena Γ (unitFacts y)
  /-- **Concat** (the note, §6, "Arithmetic steps"): a normal
  concatenation has the sum of the operands' lengths (the pass's
  `concatAtoms`). -/
  | stringConcat {Γ} (x z y : Path) (dop : Derivation arena Γ (.operation (.arith .add (.path x) (.path z) y)))
      (dx : Derivation arena Γ (.linear (.le [(alen x, -1)] 0)))
      (dz : Derivation arena Γ (.linear (.le [(alen z, -1)] 0))) : Derivation arena Γ (concatFacts x z y)
  /-- **Write-In** (the note, §6, "Exact postconditions"): a write keeping
  the spines' lengths gives `|x| = old(|x|)`. -/
  | writeIn {Γ} (x x' : Nat) (dop : Derivation arena Γ (.operation (.lengthsKept x x')))
      (dl : Derivation arena Γ (.defined (lenB x))) : Derivation arena Γ (lengthStep x x' 0)
  /-- **Write-End** (the note, §6, "Exact postconditions"), its length:
  `i = |x| ∧ i < N` gives `|x| = old(|x|) + 1`. The element read `x[i] ≐ v`
  and the dense prefix are not stated: an array's element has no
  atom, and the dense prefix no theorem. -/
  | writeEnd {Γ} (x i x' : Nat) (dop : Derivation arena Γ (.operation (.boundedWrite x i x')))
      (de : Derivation arena Γ (atEndFacts x i)) : Derivation arena Γ (lengthStep x x' 1)
  /-- **Push** (the note, §6, "Exact postconditions"), its length, from the
  assumed contract `ReceiverAppends`: `|x| + k ≤ N` gives
  `|x| = old(|x|) + k` for `k` arguments. `y = |x|` is not stated: no
  theorem gives it. -/
  | pushPost {Γ} (x x' : Nat) (args : List Witness) (dop : Derivation arena Γ (.operation (.push x x' args)))
      (dl : Derivation arena Γ (.defined (lenB x)))
      (dm : Derivation arena Γ (.linear (.le [(lenB x, 1)] (maxArrayLength - args.length)))) :
      Derivation arena Γ (lengthStep x x' args.length)

/-! ## Raw derivations and their check -/

/-- **Untrusted finite proof data** (I4, `RawDerivation`): a rule tag per
step, the references and data the rule names, and `Linear.Step`
certificates. `checkDerivation` checks it into a `Derivation`. -/
inductive RawDerivation where
  | assumption
  | truth
  | falseElim (d : RawDerivation)
  | andIntro (d e : RawDerivation)
  | andLeft (other : Formula) (d : RawDerivation)
  | andRight (other : Formula) (d : RawDerivation)
  | cut (lemma : Formula) (d e : RawDerivation)
  | atTruth
  | atFalse (p : Phase) (a : AssertionRef) (d : RawDerivation)
  | atAndIntro (l r : AssertionRef) (dl dr : RawDerivation)
  | atAndLeft (a r : AssertionRef) (d : RawDerivation)
  | atAndRight (a l : AssertionRef) (d : RawDerivation)
  | guardLeft (g b : AssertionRef) (d : RawDerivation)
  | guardRight (g b : AssertionRef) (d : RawDerivation)
  | guardCases (p : Phase) (a g b : AssertionRef) (d dg db : RawDerivation)
  | existsIntro (b : AssertionRef) (w : Path) (n : Nat) (c e : AssertionRef) (de dc : RawDerivation)
  | existsIntroLiteral (b : AssertionRef) (ℓ : Val) (n : Nat) (c : AssertionRef) (dc : RawDerivation)
  | existsElim (p : Phase) (a b : AssertionRef) (n : Nat) (shifted : List Formula) (goal : Formula)
      (d e : RawDerivation)
  | equalitySubst (b : AssertionRef) (w w' : Path) (n : Nat) (c₁ e : AssertionRef) (de d : RawDerivation)
  | oldLift (d : RawDerivation)
  | boxElim (Φ : Footprint) (a : AssertionRef) (d : RawDerivation)
  | boxAndIntro (Φ : Footprint) (c l r bl br : AssertionRef) (dl dr : RawDerivation)
  | boxAndLeft (Φ : Footprint) (a c r : AssertionRef) (d : RawDerivation)
  | boxAndRight (Φ : Footprint) (a c l : AssertionRef) (d : RawDerivation)
  | boxMono (Φ : Footprint) (a x y : AssertionRef) (e d : RawDerivation)
  | boxAnti (ev : InclusionEvidence) (Ψ : Footprint) (a x K : AssertionRef) (dK d : RawDerivation)
  | boxGuard (Φ : Footprint) (a g bx x c : AssertionRef) (d : RawDerivation)
  | boxIdem (ev : RigidityEvidence) (a x D : AssertionRef) (dD d : RawDerivation)
  | tolerantFrame (S : Footprint) (sev : SupportEvidence) (rev : RespectEvidence) (cev : ContextEvidence)
      (K g : AssertionRef) (e dK dA : RawDerivation)
  | rigidSubst (π : Path) (n : Nat) (r a c bx : AssertionRef) (e dr dc : RawDerivation)
  | transportRigid (rigid : List (Nat × AssertionRef)) (d dr : RawDerivation)
  | sep (x y : Nat) (K : AssertionRef) (dK dA : RawDerivation)
  | everyFrame (x : Nat) (K : AssertionRef) (dK dA : RawDerivation)
  | init (dA : RawDerivation)
  | view (dA : RawDerivation)
  | everyEmpty (π : Path) (n z : Term) (body : List (LinearClause Bound)) (d : AssertionRef) (dd dn : RawDerivation)
  | everyElim (p : Phase) (a : AssertionRef) (π : Path) (n k : Term) (body : List (LinearClause Bound))
      (d dk dlt : RawDerivation)
  | grow (y x : Nat) (a : AssertionRef) (d : RawDerivation)
  | dense (x k : Nat) (a : AssertionRef) (d : RawDerivation)
  | frame (Φ : Footprint) (a b : AssertionRef) (θ : Substitution) (d dt dθ : RawDerivation)
  | framePlus (ev : RigidityEvidence) (Φ : Footprint) (a b D : AssertionRef) (θ : Substitution)
      (dD d dt dθ : RawDerivation)
  | linear (Fs : List (Linear.Fact StepVar)) (defs : List StepVar) (steps : List (Linear.Step StepVar))
      (d dd : RawDerivation)
  | definedOfLinear (F : Linear.Fact StepVar) (d : RawDerivation)
  | definedToAtom (t : Term) (d : RawDerivation)
  | atomToDefined (a : AssertionRef) (d : RawDerivation)
  | safeIntToDefined (a : AssertionRef) (π : Path) (d : RawDerivation)
  | definedToSafeInt (π : Path) (d : RawDerivation)
  | atomToLinear (p : Phase) (a : AssertionRef) (F : Linear.Fact Term) (d : RawDerivation)
  | linearToAtom (F : Linear.Fact Term) (d : RawDerivation)
  | atomClash (p : Phase) (π : Path) (v : Val) (R : CallEffects.ElemPred) (e c : AssertionRef)
      (de dc : RawDerivation)
  | commute (d : RawDerivation)
  | arith (rule : Nat) (l r : Operand) (y : Path) (dop de dp : RawDerivation)
  | lengthSuccessor (l r : Operand) (y s : Path) (lengthLeft : Bool) (pg e e₀ e' e₁ e₂ : AssertionRef)
      (dop dl dr dlen done : RawDerivation)
  | stringLength (t : Term) (a : AssertionRef) (d : RawDerivation)
  | stringLengthRead (x y : Path) (dop : RawDerivation)
  | stringRead (x i y : Path) (dop di : RawDerivation)
  | stringConcat (x z y : Path) (dop dx dz : RawDerivation)
  | writeIn (x x' : Nat) (dop dl : RawDerivation)
  | writeEnd (x i x' : Nat) (dop de : RawDerivation)
  | pushPost (x x' : Nat) (args : List Witness) (dop dl dm : RawDerivation)

/-- The node at a reference, where it is the stated one. -/
def node? (arena : AssertionArena) (a : AssertionRef) (n : AssertionNode) :
    Except String (PLift (arena.nodes[a.index]? = some n)) :=
  if h : arena.nodes[a.index]? = some n then .ok ⟨h⟩ else .error s!"node {a.index} is not the stated node"

def req (c : Prop) [Decidable c] (msg : String) : Except String (PLift c) :=
  if h : c then .ok ⟨h⟩ else .error msg

/-- **The derivation check** (I4, `checkDerivation`): checks scopes, every
premise, every node shape and every arithmetic certificate, building the
checked derivation of `goal` from `premises`. -/
def checkDerivation (arena : AssertionArena) (premises : List Formula) (goal : Formula) :
    RawDerivation → Except String (Derivation arena premises goal)
  | .assumption => do
    let ⟨h⟩ ← req (goal ∈ premises) "assumption: not a premise"
    pure (.assumption h)
  | .truth => match goal with
    | .truth => pure .truth
    | _ => .error "truth: goal is not true"
  | .falseElim d => do pure (.falseElim (← checkDerivation arena premises .falsity d))
  | .andIntro d e => match goal with
    | .and F G => do
      pure (.andIntro (← checkDerivation arena premises F d) (← checkDerivation arena premises G e))
    | _ => .error "andIntro: goal is no conjunction"
  | .andLeft G d => do pure (.andLeft (← checkDerivation arena premises (.and goal G) d))
  | .andRight F d => do pure (.andRight (← checkDerivation arena premises (.and F goal) d))
  | .cut F d e => do
    pure (.cut (← checkDerivation arena premises F d) (← checkDerivation arena (F :: premises) goal e))
  | .atTruth => match goal with
    | .at _ a => do let ⟨h⟩ ← node? arena a .truth; pure (.atTruth h)
    | _ => .error "atTruth: goal is no assertion"
  | .atFalse p a d => do
    let ⟨h⟩ ← node? arena a .falsity
    pure (.atFalse h (← checkDerivation arena premises (.at p a) d))
  | .atAndIntro l r dl dr => match goal with
    | .at p a => do
      let ⟨h⟩ ← node? arena a (.and l r)
      pure (.atAndIntro h (← checkDerivation arena premises (.at p l) dl) (← checkDerivation arena premises (.at p r) dr))
    | _ => .error "atAndIntro: goal is no assertion"
  | .atAndLeft a r d => match goal with
    | .at p l => do
      let ⟨h⟩ ← node? arena a (.and l r)
      pure (.atAndLeft h (← checkDerivation arena premises (.at p a) d))
    | _ => .error "atAndLeft: goal is no assertion"
  | .atAndRight a l d => match goal with
    | .at p r => do
      let ⟨h⟩ ← node? arena a (.and l r)
      pure (.atAndRight h (← checkDerivation arena premises (.at p a) d))
    | _ => .error "atAndRight: goal is no assertion"
  | .guardLeft g b d => match goal with
    | .at p a => do
      let ⟨h⟩ ← node? arena a (.guarded g b)
      pure (.guardLeft h (← checkDerivation arena premises (.at p g) d))
    | _ => .error "guardLeft: goal is no assertion"
  | .guardRight g b d => match goal with
    | .at p a => do
      let ⟨h⟩ ← node? arena a (.guarded g b)
      pure (.guardRight h (← checkDerivation arena premises (.at p b) d))
    | _ => .error "guardRight: goal is no assertion"
  | .guardCases p a g b d dg db => do
    let ⟨h⟩ ← node? arena a (.guarded g b)
    pure (.guardCases h (← checkDerivation arena premises (.at p a) d)
      (← checkDerivation arena (.at p g :: premises) goal dg) (← checkDerivation arena (.at p b :: premises) goal db))
  | .existsIntro b w n c e de dc => match goal with
    | .at p a => do
      let ⟨hn⟩ ← node? arena a (.existsValue b)
      let ⟨hc⟩ ← req (substCheck arena.nodes (Substitution.instantiate (.path w) n) b.index c.index = true)
        "existsIntro: not the instance"
      let ⟨he⟩ ← node? arena e (.atom (.equal w (.path w)))
      pure (.existsIntro w n hn hc he (← checkDerivation arena premises (.at p e) de)
        (← checkDerivation arena premises (.at p c) dc))
    | _ => .error "existsIntro: goal is no assertion"
  | .existsIntroLiteral b ℓ n c dc => match goal with
    | .at p a => do
      let ⟨hn⟩ ← node? arena a (.existsValue b)
      let ⟨hc⟩ ← req (substCheck arena.nodes (Substitution.instantiate (.literal ℓ) n) b.index c.index = true)
        "existsIntroLiteral: not the instance"
      pure (.existsIntroLiteral ℓ n hn hc (← checkDerivation arena premises (.at p c) dc))
    | _ => .error "existsIntroLiteral: goal is no assertion"
  | .existsElim p a b n Γ' G' d e => do
    let ⟨hn⟩ ← node? arena a (.existsValue b)
    let ⟨hΓ⟩ ← req (Γ'.all (fun F' => premises.any fun F => shiftFormula arena.nodes p n F F') = true)
      "existsElim: a premise is not read one slot further"
    let ⟨hG⟩ ← req (shiftFormula arena.nodes p n goal G' = true) "existsElim: the conclusion is not read one slot further"
    pure (.existsElim n hn hΓ hG (← checkDerivation arena premises (.at p a) d)
      (← checkDerivation arena (.at p b :: Γ') G' e))
  | .equalitySubst b w w' n c₁ e de d => match goal with
    | .at p c₂ => do
      let ⟨h₁⟩ ← req (substCheck arena.nodes (Substitution.instantiate (.path w) n) b.index c₁.index = true)
        "equalitySubst: not the first instance"
      let ⟨h₂⟩ ← req (substCheck arena.nodes (Substitution.instantiate (.path w') n) b.index c₂.index = true)
        "equalitySubst: not the second instance"
      let ⟨he⟩ ← node? arena e (.atom (.equal w (.path w')))
      pure (.equalitySubst w w' n h₁ h₂ he (← checkDerivation arena premises (.at p e) de)
        (← checkDerivation arena premises (.at p c₁) d))
    | _ => .error "equalitySubst: goal is no assertion"
  | .oldLift d => do
    let ⟨hΓ⟩ ← req (premises.all FormulaF.swappable = true) "oldLift: a premise reads a transition"
    let ⟨hF⟩ ← req (goal.swappable = true) "oldLift: the goal reads a transition"
    pure (.oldLift hΓ hF (← checkDerivation arena (premises.map FormulaF.swap) goal.swap d))
  | .boxElim Φ a d => match goal with
    | .at p b => do
      let ⟨h⟩ ← node? arena a (.box Φ b)
      pure (.boxElim h (← checkDerivation arena premises (.at p a) d))
    | _ => .error "boxElim: goal is no assertion"
  | .boxAndIntro Φ c l r bl br dl dr => match goal with
    | .at p a => do
      let ⟨hn⟩ ← node? arena a (.box Φ c)
      let ⟨hc⟩ ← node? arena c (.and l r)
      let ⟨hl⟩ ← node? arena bl (.box Φ l)
      let ⟨hr⟩ ← node? arena br (.box Φ r)
      pure (.boxAndIntro hn hc hl hr (← checkDerivation arena premises (.at p bl) dl)
        (← checkDerivation arena premises (.at p br) dr))
    | _ => .error "boxAndIntro: goal is no assertion"
  | .boxAndLeft Φ a c r d => match goal with
    | .at p bl => do
      let ⟨hn⟩ ← node? arena a (.box Φ c)
      match arena.nodes[bl.index]? with
      | some (.box _ l) => do
        let ⟨hc⟩ ← node? arena c (.and l r)
        let ⟨hl⟩ ← node? arena bl (.box Φ l)
        pure (.boxAndLeft hn hc hl (← checkDerivation arena premises (.at p a) d))
      | _ => .error "boxAndLeft: goal is no box"
    | _ => .error "boxAndLeft: goal is no assertion"
  | .boxAndRight Φ a c l d => match goal with
    | .at p br => do
      let ⟨hn⟩ ← node? arena a (.box Φ c)
      match arena.nodes[br.index]? with
      | some (.box _ r) => do
        let ⟨hc⟩ ← node? arena c (.and l r)
        let ⟨hr⟩ ← node? arena br (.box Φ r)
        pure (.boxAndRight hn hc hr (← checkDerivation arena premises (.at p a) d))
      | _ => .error "boxAndRight: goal is no box"
    | _ => .error "boxAndRight: goal is no assertion"
  | .boxMono Φ a x y e d => match goal with
    | .at p b => do
      let ⟨ha⟩ ← node? arena a (.box Φ x)
      let ⟨hb⟩ ← node? arena b (.box Φ y)
      pure (.boxMono ha hb (← checkDerivation arena [.at .after x] (.at .after y) e)
        (← checkDerivation arena premises (.at p a) d))
    | _ => .error "boxMono: goal is no assertion"
  | .boxAnti ev Ψ a x K dK d => match goal with
    | .at p b => do
      match arena.nodes[b.index]? with
      | some (.box Φ _) => do
        let ⟨hev⟩ ← req (ev.check arena K Φ Ψ = true) "boxAnti: the effects are not included"
        let ⟨ha⟩ ← node? arena a (.box Ψ x)
        let ⟨hb⟩ ← node? arena b (.box Φ x)
        pure (.boxAnti (K := K) ev hev ha hb (← checkDerivation arena premises (.at p K) dK)
          (← checkDerivation arena premises (.at p a) d))
      | _ => .error "boxAnti: goal is no box"
    | _ => .error "boxAnti: goal is no assertion"
  | .boxGuard Φ a g bx x c d => match goal with
    | .at p b => do
      let ⟨ha⟩ ← node? arena a (.guarded g bx)
      let ⟨hbx⟩ ← node? arena bx (.box Φ x)
      let ⟨hb⟩ ← node? arena b (.box Φ c)
      let ⟨hc⟩ ← node? arena c (.guarded g x)
      pure (.boxGuard ha hbx hb hc (← checkDerivation arena premises (.at p a) d))
    | _ => .error "boxGuard: goal is no assertion"
  | .boxIdem ev a x D dD d => match goal with
    | .at p b => do
      match arena.nodes[b.index]? with
      | some (.box Φ _) => do
        let ⟨hev⟩ ← req (ev.check arena D Φ = true) "boxIdem: the effect is not rigid on the domain"
        let ⟨ha⟩ ← node? arena a (.box Φ x)
        let ⟨hb⟩ ← node? arena b (.box Φ a)
        pure (.boxIdem ev hev ha hb (← checkDerivation arena premises (.at p D) dD)
          (← checkDerivation arena premises (.at p a) d))
      | _ => .error "boxIdem: goal is no box"
    | _ => .error "boxIdem: goal is no assertion"
  | .tolerantFrame S sev rev cev K g e dK dA => match goal with
    | .at p b => do
      match arena.nodes[b.index]? with
      | some (.box Φ A) => do
        let ⟨hs⟩ ← req (sev.check arena A S = true) "tolerantFrame: no support"
        let ⟨hr⟩ ← req (rev.check arena K S Φ = true) "tolerantFrame: the effect does not respect the support"
        let ⟨hc⟩ ← req (cev.check arena g = true) "tolerantFrame: the context evidence does not check"
        let ⟨hb⟩ ← node? arena b (.box Φ A)
        pure (.tolerantFrame S sev rev cev hs hr hc hb (← checkDerivation arena [.at .after K] (.at .after g) e)
          (← checkDerivation arena premises (.at p K) dK) (← checkDerivation arena premises (.at p A) dA))
      | _ => .error "tolerantFrame: goal is no box"
    | _ => .error "tolerantFrame: goal is no assertion"
  | .transportRigid rigid d dr => match goal with
    | .transport θ => do
      let ⟨hθ⟩ ← req (θ.boxed = false ∧ θ.stable = rigid.map Prod.fst) "transportRigid: not the certified slots"
      let ⟨hr⟩ ← req (rigid.all (fun ir => match rigidPathOf arena.nodes ir.2, θ.images[ir.1]? with
        | some q, some (.path q') => q == q'
        | _, _ => false) = true) "transportRigid: an image is not the rigid path"
      pure (.transportRigid θ rigid hθ hr (← checkDerivation arena premises (.transport { θ with stable := [] }) d)
        (← checkDerivation arena premises (conj (rigid.map fun ir => .at .after ir.2)) dr))
    | _ => .error "transportRigid: goal is no transport"
  | .rigidSubst π n r a c bx e dr dc => match goal with
    | .at p bc => do
      match arena.nodes[bc.index]? with
      | some (.box Φ c') => do
        let ⟨_⟩ ← req (c' = c) "rigidSubst: the goal is no box of the instance"
        let ⟨hr⟩ ← req (rigidPathOf arena.nodes r = some π) "rigidSubst: no rigidity of the path"
        let ⟨hc⟩ ← req (substCheck arena.nodes (Substitution.instantiate (.path π) n) a.index c'.index = true)
          "rigidSubst: not the instance at the path"
        let ⟨hbx⟩ ← node? arena bx (.box (Footprint.rename (· + 1) Φ) a)
        let ⟨hbc⟩ ← node? arena bc (.box Φ c')
        pure (.rigidSubst π n Φ hr hc hbx hbc (← checkDerivation arena [.at .after a] (.at .after bx) e)
          (← checkDerivation arena premises (.at p r) dr) (← checkDerivation arena premises (.at p c') dc))
      | _ => .error "rigidSubst: goal is no box"
    | _ => .error "rigidSubst: goal is no assertion"
  | .sep x y K dK dA => match goal with
    | .at p b => do
      match arena.nodes[b.index]? with
      | some (.box Φ A) => do
        let ⟨_⟩ ← req (Φ = [(.cls .values, .any), (.spine y [], .any)]) "sep: the effect is not {values: any, y.spine: any}"
        let ⟨_⟩ ← node? arena K (.separated (.var x) (.var y))
        let S : Footprint := [(.spine x [], .keep)]
        let rev : RespectEvidence := ⟨[.classes (.arrayAt K) .intrinsic, .spines K]⟩
        let ⟨hs⟩ ← req (SupportEvidence.lengths.check arena A S = true) "sep: the atom reads more than |x| and variables"
        let ⟨hr⟩ ← req (rev.check arena K S Φ = true) "sep: the effect does not respect the support"
        let ⟨hc⟩ ← req (ContextEvidence.truth.check arena K = true) "sep: no context"
        let ⟨hb⟩ ← node? arena b (.box Φ A)
        pure (.tolerantFrame S .lengths rev .truth hs hr hc hb (.assumption (List.mem_singleton.mpr rfl))
          (← checkDerivation arena premises (.at p K) dK) (← checkDerivation arena premises (.at p A) dA))
      | _ => .error "sep: goal is no box"
    | _ => .error "sep: goal is no assertion"
  | .everyFrame x K dK dA => match goal with
    | .at p b => do
      match arena.nodes[b.index]?, arena.nodes[K.index]? with
      | some (.box Φ A), some (.apart q z) => do
        let ⟨_⟩ ← req (q = .var x ∧ z.fields = []) "everyFrame: the separation is not apart(x, z)"
        let ⟨_⟩ ← req (Φ = [(.spine x [], .any), (.pathCells x [], .any)]) "everyFrame: the effect is not {x[*]: any}"
        let S : Footprint := [(.spine z.root [], .keep), (.pathCells z.root [], .keep)]
        let rev : RespectEvidence := ⟨[.swap (.spines K), .classes (.arrayAt K) .intrinsic,
          .classes .intrinsic (.arrayAt K), .swap (.cells K)]⟩
        let ⟨hs⟩ ← req (SupportEvidence.everyCells.check arena A S = true)
          "everyFrame: the atom is no every(z, t, φ) at a variable bound over scalars"
        let ⟨hr⟩ ← req (rev.check arena K S Φ = true) "everyFrame: the effect does not respect the support"
        let ⟨hc⟩ ← req (ContextEvidence.truth.check arena K = true) "everyFrame: no context"
        let ⟨hb⟩ ← node? arena b (.box Φ A)
        pure (.tolerantFrame S .everyCells rev .truth hs hr hc hb (.assumption (List.mem_singleton.mpr rfl))
          (← checkDerivation arena premises (.at p K) dK) (← checkDerivation arena premises (.at p A) dA))
      | _, _ => .error "everyFrame: goal is no box or the separation is no apartness"
    | _ => .error "everyFrame: goal is no assertion"
  | .init dA => match goal with
    | .at p b => do
      match arena.nodes[b.index]? with
      | some (.box Φ A) => do
        let ⟨_⟩ ← req (Φ = [(.cls .values, .init)]) "init: the effect is not {values: init}"
        let S : Footprint := [(.cls .values, .init), (.cls .spines, .keep)]
        let rev : RespectEvidence := ⟨[.classes .intrinsic .intrinsic]⟩
        let ⟨hs⟩ ← req (SupportEvidence.init.check arena A S = true) "init: the atom is no linear fact"
        let ⟨hr⟩ ← req (rev.check arena A S Φ = true) "init: the effect does not respect the support"
        let ⟨hc⟩ ← req (ContextEvidence.truth.check arena A = true) "init: no context"
        let ⟨hb⟩ ← node? arena b (.box Φ A)
        let d ← checkDerivation arena premises (.at p A) dA
        pure (.tolerantFrame S .init rev .truth hs hr hc hb (.assumption (List.mem_singleton.mpr rfl)) d d)
      | _ => .error "init: goal is no box"
    | _ => .error "init: goal is no assertion"
  | .view dA => match goal with
    | .at p b => do
      match arena.nodes[b.index]? with
      | some (.box Φ A) => do
        let rev : RespectEvidence := ⟨[]⟩
        let ⟨hs⟩ ← req (SupportEvidence.invariant.check arena A [] = true)
          "view: the atom reads more than variables and typed-array lengths"
        let ⟨hr⟩ ← req (rev.check arena A [] Φ = true) "view: no respect"
        let ⟨hc⟩ ← req (ContextEvidence.truth.check arena A = true) "view: no context"
        let ⟨hb⟩ ← node? arena b (.box Φ A)
        let d ← checkDerivation arena premises (.at p A) dA
        pure (.tolerantFrame [] .invariant rev .truth hs hr hc hb (.assumption (List.mem_singleton.mpr rfl)) d d)
      | _ => .error "view: goal is no box"
    | _ => .error "view: goal is no assertion"
  | .everyEmpty π n z body d dd dn => match goal with
    | .at p a => do
      let ⟨ha⟩ ← node? arena a (.atom (.every π n body))
      let ⟨hd⟩ ← node? arena d (.atom (.dense π z))
      pure (.everyEmpty π n z body ha hd (← checkDerivation arena premises (.at p d) dd)
        (← checkDerivation arena premises (.linear (tagFact p (.le [(n, 1)] 0))) dn))
    | _ => .error "everyEmpty: goal is no assertion"
  | .everyElim p a π n k body d dk dlt => do
    let ⟨ha⟩ ← node? arena a (.atom (.every π n body))
    match (everyInstances body k).find? (fun G => goal == .linear (tagFact p G)) with
    | some G => do
      let ⟨hG⟩ ← req (G ∈ everyInstances body k) "everyElim: not an instance"
      let ⟨hg⟩ ← req (goal = .linear (tagFact p G)) "everyElim: goal is not the instance"
      pure (hg.symm ▸ .everyElim π n k body G ha hG (← checkDerivation arena premises (.at p a) d)
        (← checkDerivation arena premises (.linear (tagFact p (.le [(k, -1)] 0))) dk)
        (← checkDerivation arena premises (.linear (tagFact p (.le [(k, 1), (n, -1)] (-1)))) dlt))
    | none => .error "everyElim: goal is no instance of the body"
  | .grow y x a d => match goal with
    | .at p b => do
      -- (Grow), the note's Proposition "Axioms of the atoms": the tolerant
      -- frame at the support `{x.spine: grow}` of `y ≤ |x|`, respected by
      -- `{values: any, spines: grow}` since `x` reads an array.
      let ⟨_⟩ ← node? arena a (.atom (.linear (lowerFact y x)))
      let S : Footprint := [(.spine x [], .grow)]
      let rev : RespectEvidence := ⟨[.classes (.arrayAt a) .intrinsic]⟩
      let ⟨hs⟩ ← req (SupportEvidence.lengths.check arena a S = true) "grow: no support"
      let ⟨hr⟩ ← req (rev.check arena a S growEffect.fp = true) "grow: the effect does not respect the support"
      let ⟨hc⟩ ← req (ContextEvidence.truth.check arena a = true) "grow: no context"
      let ⟨hb⟩ ← node? arena b (.box growEffect.fp a)
      let d ← checkDerivation arena premises (.at p a) d
      pure (.tolerantFrame S .lengths rev .truth hs hr hc hb (.assumption (List.mem_singleton.mpr rfl)) d d)
    | _ => .error "grow: goal is no assertion"
  | .dense x k a d => match goal with
    | .at p b => do
      -- (Dense), the note's Proposition "Axioms of the atoms": the tolerant
      -- frame at the support `{x.spine: grow}` of `dense(x, k)`, respected
      -- by `{values: any, spines: grow}` since `x` reads an array.
      let ⟨_⟩ ← node? arena a (.atom (.dense (Path.var x) (Term.value k)))
      let S : Footprint := [(.spine x [], .grow)]
      let rev : RespectEvidence := ⟨[.classes (.arrayAt a) .intrinsic]⟩
      let ⟨hs⟩ ← req (SupportEvidence.dense.check arena a S = true) "dense: no support"
      let ⟨hr⟩ ← req (rev.check arena a S growEffect.fp = true) "dense: the effect does not respect the support"
      let ⟨hc⟩ ← req (ContextEvidence.truth.check arena a = true) "dense: no context"
      let ⟨hb⟩ ← node? arena b (.box growEffect.fp a)
      let d ← checkDerivation arena premises (.at p a) d
      pure (.tolerantFrame S .dense rev .truth hs hr hc hb (.assumption (List.mem_singleton.mpr rfl)) d d)
    | _ => .error "dense: goal is no assertion"
  | .frame Φ a b θ d dt dθ => match goal with
    | .at .after c => do
      let ⟨ha⟩ ← node? arena a (.box Φ b)
      let ⟨hc⟩ ← req (substCheck arena.nodes θ b.index c.index = true) "frame: not the transported body"
      pure (.frame θ ha hc (← checkDerivation arena premises (.at .before a) d)
        (← checkDerivation arena premises (.transition Φ) dt) (← checkDerivation arena premises (.transport θ) dθ))
    | _ => .error "frame: goal is no exit assertion"
  | .framePlus ev Φ a b D θ dD d dt dθ => match goal with
    | .at .after c => do
      let ⟨hev⟩ ← req (ev.check arena D Φ = true) "framePlus: the effect is not rigid on the domain"
      let ⟨ha⟩ ← node? arena a (.box Φ b)
      let ⟨hc⟩ ← req (substCheck arena.nodes θ a.index c.index = true) "framePlus: not the transported box"
      pure (.framePlus ev hev θ ha hc (← checkDerivation arena premises (.at .before D) dD)
        (← checkDerivation arena premises (.at .before a) d)
        (← checkDerivation arena premises (.transition Φ) dt) (← checkDerivation arena premises (.transport θ) dθ))
    | _ => .error "framePlus: goal is no exit assertion"
  | .linear Fs defs steps d dd => match goal with
    | .linear G => do
      let ⟨hc⟩ ← req (linearCheck Fs defs steps G = true) "linear: the certificate does not conclude the goal"
      pure (.linear Fs defs steps hc (← checkDerivation arena premises (conj (Fs.map .linear)) d)
        (← checkDerivation arena premises (conj (defs.map .defined)) dd))
    | _ => .error "linear: goal is no linear fact"
  | .definedOfLinear F d => match goal with
    | .defined v => do
      let ⟨hv⟩ ← req (v ∈ F.vars) "definedOfLinear: the fact does not name the term"
      pure (.definedOfLinear hv (← checkDerivation arena premises (.linear F) d))
    | _ => .error "definedOfLinear: goal is no definedness"
  | .definedToAtom t d => match goal with
    | .at p a => do
      let ⟨ha⟩ ← node? arena a (.atom (.defined t))
      pure (.definedToAtom ha (← checkDerivation arena premises (.defined (tagVar p t)) d))
    | _ => .error "definedToAtom: goal is no assertion"
  | .atomToDefined a d => match goal with
    | .defined v => match v with
      | .before t => do
        let ⟨ha⟩ ← node? arena a (.atom (.defined t))
        pure (.atomToDefined (p := .before) ha (← checkDerivation arena premises (.at .before a) d))
      | .after t => do
        let ⟨ha⟩ ← node? arena a (.atom (.defined t))
        pure (.atomToDefined (p := .after) ha (← checkDerivation arena premises (.at .after a) d))
    | _ => .error "atomToDefined: goal is no definedness"
  | .safeIntToDefined a π d => do
    let ⟨ha⟩ ← node? arena a (.atom (.safeInt π))
    if hg : goal = .defined (tagVar .before (π.term .value)) then
      pure (hg.symm ▸ .safeIntToDefined (p := .before) ha (← checkDerivation arena premises (.at .before a) d))
    else if hg : goal = .defined (tagVar .after (π.term .value)) then
      pure (hg.symm ▸ .safeIntToDefined (p := .after) ha (← checkDerivation arena premises (.at .after a) d))
    else .error "safeIntToDefined: goal is not the path's safe integer"
  | .definedToSafeInt π d => match goal with
    | .at p a => do
      let ⟨ha⟩ ← node? arena a (.atom (.safeInt π))
      pure (.definedToSafeInt ha (← checkDerivation arena premises (.defined (tagVar p (π.term .value))) d))
    | _ => .error "definedToSafeInt: goal is no assertion"
  | .atomToLinear p a F d => do
    let ⟨ha⟩ ← node? arena a (.atom (.linear F))
    let ⟨hg⟩ ← req (goal = .linear (tagFact p F)) "atomToLinear: goal is not the atom's fact"
    pure (hg.symm ▸ .atomToLinear F ha (← checkDerivation arena premises (.at p a) d))
  | .linearToAtom F d => match goal with
    | .at p a => do
      let ⟨ha⟩ ← node? arena a (.atom (.linear F))
      pure (.linearToAtom F ha (← checkDerivation arena premises (.linear (tagFact p F)) d))
    | _ => .error "linearToAtom: goal is no assertion"
  | .atomClash p π v R e c de dc => do
    let ⟨hv⟩ ← req (R.mem v = false) "atomClash: the value is of the kind"
    let ⟨he⟩ ← node? arena e (.atom (.equal π (.literal v)))
    let ⟨hc⟩ ← node? arena c (.atom (.contents π R))
    pure (.atomClash π v R hv he hc (← checkDerivation arena premises (.at p e) de)
      (← checkDerivation arena premises (.at p c) dc))
  | .commute d => match goal with
    | .operation (.arith op r l y) => do
      let ⟨hc⟩ ← req (op.commutes = true) "commute: the operator does not commute"
      pure (.commute hc (← checkDerivation arena premises (.operation (.arith op l r y)) d))
    | _ => .error "commute: goal is no arithmetic operation"
  | .arith i l rt y dop de dp => do
    match hr : ArithmeticRules.rules[i]? with
    | some r =>
      match ho : r.op with
      | .binary o =>
        match hP : rulePremises r l rt, hG : ruleConclusion r l rt y with
        | some P, some G =>
          let ⟨hg⟩ ← req (goal = G) "arith: goal is not the rule's conclusion"
          pure (hg.symm ▸ .arith r (List.mem_of_getElem? hr) ho l rt y P G hP hG
            (← checkDerivation arena premises (.operation (.arith o l.witness rt.witness y)) dop)
            (← checkDerivation arena premises (ruleEvidence r l rt) de)
            (← checkDerivation arena premises P dp))
        | _, _ => .error "arith: the operands do not bind the rule"
      | _ => .error "arith: the rule's step is no binary operator"
    | none => .error "arith: no such rule"
  | .lengthSuccessor l r y s lengthLeft pg e e₀ e' e₁ e₂ dop dl dr dlen done => match goal with
    | .at .after g => do
      match hl : l.form, hr : r.form, hx : (if lengthLeft then l else r), hone : oneFacts (if lengthLeft then r else l) with
      | some (fl, cl), some (fr, cr), .var x, some one => do
        let ⟨hg⟩ ← node? arena g (.guarded pg e)
        let ⟨hpg⟩ ← node? arena pg (.atom (.pastSafe y))
        let ⟨he⟩ ← node? arena e (.and e₀ e')
        let ⟨he₀⟩ ← node? arena e₀ (.atom (.safeInt y))
        let ⟨he'⟩ ← node? arena e' (.and e₁ e₂)
        let ⟨he₁⟩ ← node? arena e₁ (.atom (.linear (exactTermFacts y (fl ++ fr) (cl + cr)).1))
        let ⟨he₂⟩ ← node? arena e₂ (.atom (.linear (exactTermFacts y (fl ++ fr) (cl + cr)).2))
        pure (.lengthSuccessor l r y s lengthLeft x fl cl fr cr one hl hr hx hone hg hpg he he₀ he' he₁ he₂
          (← checkDerivation arena premises (.operation (.arith .add l.witness r.witness y)) dop)
          (← checkDerivation arena premises l.premise dl) (← checkDerivation arena premises r.premise dr)
          (← checkDerivation arena premises (lengthEq x s) dlen) (← checkDerivation arena premises one done))
      | _, _, _, _ => .error "lengthSuccessor: no string length plus one"
    | _ => .error "lengthSuccessor: goal is no exit assertion"
  | .stringLength t a d => do
    let ⟨ht⟩ ← req (t.kind = .strLength) "stringLength: the term is no string length"
    let ⟨ha⟩ ← node? arena a (.atom (.defined t))
    match goal with
    | .and (.linear (.le [(v, _)] _)) _ =>
      let p : Phase := match v with
        | .before _ => .before
        | .after _ => .after
      let ⟨hg⟩ ← req (goal = strRange (tagVar p t)) "stringLength: goal is not the length's range"
      pure (hg.symm ▸ .stringLength t ht ha (← checkDerivation arena premises (.at p a) d))
    | _ => .error "stringLength: goal is not the length's range"
  | .stringLengthRead x y dop => do
    let ⟨hg⟩ ← req (goal = lengthReadFacts x y) "stringLengthRead: goal is not the read's facts"
    pure (hg.symm ▸ .stringLengthRead x y (← checkDerivation arena premises (.operation (.stringLength x y)) dop))
  | .stringRead x i y dop di => do
    let ⟨hg⟩ ← req (goal = unitFacts y) "stringRead: goal is not the unit's length"
    pure (hg.symm ▸ .stringRead x i y (← checkDerivation arena premises (.operation (.stringRead x (.path i) y)) dop)
      (← checkDerivation arena premises (stringIndexFacts x i) di))
  | .stringConcat x z y dop dx dz => do
    let ⟨hg⟩ ← req (goal = concatFacts x z y) "stringConcat: goal is not the concatenation's length"
    pure (hg.symm ▸ .stringConcat x z y
      (← checkDerivation arena premises (.operation (.arith .add (.path x) (.path z) y)) dop)
      (← checkDerivation arena premises (.linear (.le [(alen x, -1)] 0)) dx)
      (← checkDerivation arena premises (.linear (.le [(alen z, -1)] 0)) dz))
  | .writeIn x x' dop dl => do
    let ⟨hg⟩ ← req (goal = lengthStep x x' 0) "writeIn: goal is not the kept length"
    pure (hg.symm ▸ .writeIn x x' (← checkDerivation arena premises (.operation (.lengthsKept x x')) dop)
      (← checkDerivation arena premises (.defined (lenB x)) dl))
  | .writeEnd x i x' dop de => do
    let ⟨hg⟩ ← req (goal = lengthStep x x' 1) "writeEnd: goal is not the grown length"
    pure (hg.symm ▸ .writeEnd x i x' (← checkDerivation arena premises (.operation (.boundedWrite x i x')) dop)
      (← checkDerivation arena premises (atEndFacts x i) de))
  | .pushPost x x' args dop dl dm => do
    let ⟨hg⟩ ← req (goal = lengthStep x x' args.length) "pushPost: goal is not the appended length"
    pure (hg.symm ▸ .pushPost x x' args (← checkDerivation arena premises (.operation (.push x x' args)) dop)
      (← checkDerivation arena premises (.defined (lenB x)) dl)
      (← checkDerivation arena premises (.linear (.le [(lenB x, 1)] (maxArrayLength - args.length))) dm))


/-! ## Soundness of the arithmetic rules -/

section Arithmetic

theorem av_eq (s : TwoState) (p : Path) : stepValue s (av p) = (p.read s.afterEnv s.after.h).bind intValue := rfl

theorem alen_eq (s : TwoState) (p : Path) :
    stepValue s (alen p) = (p.read s.afterEnv s.after.h).bind strLengthOf := rfl

theorem av_some {s : TwoState} {p : Path} {i : Int} (h : stepValue s (av p) = some i) :
    ∃ b, p.read s.afterEnv s.after.h = some (.num b) ∧ SafeIntegers.SafeInt b i := by
  rw [av_eq] at h
  obtain ⟨v, hv, hi⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, rfl, hb⟩ := intValue_safe hi
  exact ⟨b, hv, hb⟩

theorem alen_some {s : TwoState} {p : Path} {n : Int} (h : stepValue s (alen p) = some n) :
    ∃ str, p.read s.afterEnv s.after.h = some (.str str) ∧ (utf16Units str).length ≤ maxStringLength ∧
      n = (utf16Units str).length := by
  rw [alen_eq] at h
  obtain ⟨v, hv, hn⟩ := Option.bind_eq_some_iff.mp h
  cases v <;> simp only [strLengthOf, reduceCtorEq] at hn
  rename_i str
  split at hn
  · cases hn; exact ⟨str, hv, by assumption, rfl⟩
  · cases hn

theorem factAt_defined {V : Type} {val : V → Option Int} {F : Linear.Fact V} (h : FactAt val F) {x : V}
    (hx : x ∈ F.vars) : ∃ i, val x = some i :=
  Option.isSome_iff_exists.mp (h.1 x hx)

theorem safeInt_nat {L : Nat} (hL : L ≤ maxStringLength) : SafeIntegers.SafeInt (bitsOfNat L) (L : Int) :=
  ⟨by simp [maxStringLength] at hL ⊢; omega, .inl ⟨by omega, by simp⟩⟩

theorem scale_vars {V : Type} (k : Int) (f : Linear.Form V) : (f.scale k).map (·.1) = f.map (·.1) := by
  simp [Linear.Form.scale, Function.comp_def]

theorem holds_lin {arena : AssertionArena} {s : TwoState} {G : Linear.Fact Term} :
    Holds arena s (lin G) ↔ FactAt (termAt s.afterEnv s.after.h) G :=
  factAt_tag s .after G

/-- A fact `a·y + G ≤ d` holds where `y` denotes `r`, `G`'s terms are
defined and the inequality holds of those values. -/
theorem factAt_cons {V : Type} {val : V → Option Int} {y : V} {r a d : Int} {G : Linear.Form V}
    (hy : val y = some r) (hG : ∀ t ∈ G.map (·.1), (val t).isSome)
    (h : a * r + Linear.Form.eval (fun t => (val t).getD 0) G ≤ d) : FactAt val (.le ((y, a) :: G) d) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [Linear.Fact.vars, List.map_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · simp [hy]
    · exact hG t ht
  · simp only [Linear.Fact.Holds, Linear.Form.eval, hy, Option.getD_some]; exact h

/-- **An operand denotes its form**: under its evidence, the operand's
witness reads a safe integer, the value of its form, whose terms are
defined. -/
theorem Operand.sound {arena : AssertionArena} {s : TwoState} {o : Operand} {F : Linear.Form Term} {c : Int}
    (hf : o.form = some (F, c)) (hp : Holds arena s o.premise) :
    (∀ t ∈ F.map (·.1), (termAt s.afterEnv s.after.h t).isSome) ∧
    ∃ b, o.witness.value s.afterEnv s.after.h = some (.num b) ∧
      SafeIntegers.SafeInt b (Linear.Form.eval (fun t => (termAt s.afterEnv s.after.h t).getD 0) F + c) := by
  cases o with
  | var p =>
    simp only [Operand.form, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have hd : (termAt s.afterEnv s.after.h (vt p)).isSome := hp
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hd
    rw [Path.termAt_term] at hi
    obtain ⟨v, hv, hiv⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨b, rfl, hs⟩ := intValue_safe hiv
    have hi' : termAt s.afterEnv s.after.h (vt p) = some i := by rw [Path.termAt_term, hv]; exact hiv
    refine ⟨by simp [hi'], b, hv, ?_⟩
    simpa [Linear.Form.eval, hi'] using hs
  | const p k =>
    simp only [Operand.form, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp only [Operand.premise, conj, Holds] at hp
    have h1 := holds_lin.mp hp.1
    have h2 := holds_lin.mp hp.2.1
    obtain ⟨i, hi⟩ := factAt_defined h1 (x := vt p) (by simp [Linear.Fact.vars])
    have e1 := h1.2
    have e2 := h2.2
    simp only [Linear.Fact.Holds, Linear.Form.eval, hi, Option.getD_some] at e1 e2
    rw [Path.termAt_term] at hi
    obtain ⟨v, hv, hiv⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨b, rfl, hs⟩ := intValue_safe hiv
    refine ⟨by simp, b, hv, ?_⟩
    simpa [Linear.Form.eval, show i = k by omega] using hs
  | literal b =>
    simp only [Operand.form, Option.map_eq_some_iff, Prod.mk.injEq] at hf
    obtain ⟨i, hi, rfl, rfl⟩ := hf
    exact ⟨by simp, b, rfl, by simpa [Linear.Form.eval] using SafeIntegers.safeIntOfBits_sound hi⟩

/-- An operation computing on two numbers gives `arithBits` at its result
(`ArithmeticRules.binop_num`). -/
theorem binop_operands {op : Arith} (hrel : op.relational = false) (heq : op ≠ .eq) (hloose : op ≠ .looseEq)
    {s : TwoState} {l r : Witness} {y : Path} {a b : UInt64} (hl : l.value s.afterEnv s.after.h = some (.num a))
    (hr : r.value s.afterEnv s.after.h = some (.num b)) (h : (OperationPostF.arith op l r y).Holds s) :
    y.read s.afterEnv s.after.h = some (.num (arithBits op a b)) := by
  obtain ⟨a', b', c', ha, hb, hy, hbin⟩ := h
  rw [hl] at ha; cases ha
  rw [hr] at hb; cases hb
  rw [ArithmeticRules.binop_num hrel heq hloose hbin] at hy
  exact hy

theorem result_term {s : TwoState} {y : Path} {bits : UInt64} {r : Int}
    (hy : y.read s.afterEnv s.after.h = some (.num bits)) (hs : SafeIntegers.SafeInt bits r) :
    termAt s.afterEnv s.after.h (vt y) = some r := by
  rw [Path.termAt_term, hy]; exact intValue_num hs

/-- **An arithmetic rule's conclusion holds** (`ArithmeticRules.ArithRule.apply`)
where the operation, the operands' evidence and the premises hold. -/
theorem arith_sound {arena : AssertionArena} {s : TwoState} {r : ArithmeticRules.ArithRule}
    (hr : r ∈ ArithmeticRules.rules) {o : Arith} (ho : r.op = .binary o) {l rt : Operand} {y : Path}
    {P G : Formula} (hP : rulePremises r l rt = some P) (hG : ruleConclusion r l rt y = some G)
    (hop : (OperationPostF.arith o l.witness rt.witness y).Holds s) (he : Holds arena s (ruleEvidence r l rt))
    (hp : Holds arena s P) : Holds arena s G := by
  simp only [rulePremises, ruleConclusion] at hP hG
  split at hP
  · rename_i σ K hbind
    simp only [hbind, Option.map_eq_some_iff] at hP hG
    obtain ⟨ps, hps, rfl⟩ := hP
    obtain ⟨cs, hcs, rfl⟩ := hG
    simp only [ruleEvidence, holds_conj, List.mem_append] at he
    obtain ⟨a, b, c, ha, hb, hy, hu⟩ := hop
    have hl : r.left = .safeInteger → ∀ F c, l.form = some (F, c) →
        ∃ x, a = .num x ∧ SafeIntegers.SafeInt x (Linear.Form.eval (fun t => (termAt s.afterEnv s.after.h t).getD 0) F + c) := by
      intro hd F c hf
      obtain ⟨-, x, hx, hs⟩ := Operand.sound hf (he _ (.inl (by simp [hd])))
      rw [hx] at ha; cases ha
      exact ⟨x, rfl, hs⟩
    have hrt : r.right ≠ .operand .number → ∀ F c, rt.form = some (F, c) →
        ∃ x, b = .num x ∧ SafeIntegers.SafeInt x (Linear.Form.eval (fun t => (termAt s.afterEnv s.after.h t).getD 0) F + c) := by
      intro hd F c hf
      obtain ⟨-, x, hx, hs⟩ := Operand.sound hf (he _ (.inr (by simp [hd])))
      rw [hx] at hb; cases hb
      exact ⟨x, rfl, hs⟩
    have hprem : ∀ F ∈ r.premises, ∃ G, F.instantiate σ K = some G ∧
        G.Holds (fun t => (termAt s.afterEnv s.after.h t).getD 0) := by
      intro F hF
      obtain ⟨G, hG, he'⟩ := ArithmeticRules.instantiateAll_mem hps F hF
      have := holds_conj.mp hp (lin G) (List.mem_map.mpr ⟨G, hG, rfl⟩)
      exact ⟨G, he', (holds_lin.mp this).2⟩
    obtain ⟨v, yv, bits, hσ, rfl, hres, hconc⟩ := ArithmeticRules.ArithRule.apply hr ho hbind hl hrt hu hprem
    have hdef : ∀ x f, σ x = some f → ∀ t ∈ f.1.map (·.1), (termAt s.afterEnv s.after.h t).isSome := by
      intro x f hx t ht
      obtain ⟨hfl, hfr, hfy⟩ := ArithmeticRules.ArithRule.bind_forms hbind
      cases x with
      | left =>
        obtain ⟨hd, hf⟩ := hfl f hx
        exact (Operand.sound hf (he _ (.inl (by simp [hd])))).1 t ht
      | right =>
        obtain ⟨hd, hf⟩ := hfr f hx
        exact (Operand.sound hf (he _ (.inr (by simp [hd])))).1 t ht
      | result => simp [hfy .result (by simp) (by simp)] at hx
      | third => simp [hfy .third (by simp) (by simp)] at hx
      | len z => simp [hfy (.len z) (by simp) (by simp)] at hx
    have hyv : r.result = .safeInteger → termAt s.afterEnv s.after.h (vt y) = some yv := by
      intro hd; rw [hd] at hres; exact result_term hy hres
    have hσ' : (σ.withResult (resultTerm y r.result)).Denotes (fun t => (termAt s.afterEnv s.after.h t).getD 0)
        (ArithmeticRules.resultAt v yv) := by
      refine ArithmeticRules.Instance.denotes_withResult (fun x _ F c hx => hσ x F c hx) (fun F c hf => ?_)
      cases hd : r.result <;> rw [hd] at hf <;>
        first | (simp [resultTerm] at hf; done) | simp only [resultTerm, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simp [Linear.Form.eval, hyv hd]
    refine holds_conj.mpr fun F hF => ?_
    rcases List.mem_append.mp hF with hF | hF
    · cases hd : r.result <;> rw [hd] at hF <;>
        first | (simp [resultFacts] at hF; done) | simp only [resultFacts, List.mem_singleton] at hF
      subst hF
      show (termAt s.afterEnv s.after.h (vt y)).isSome
      rw [hyv hd]; rfl
    · obtain ⟨G', hG', rfl⟩ := List.mem_map.mp hF
      obtain ⟨F', hF', he'⟩ := ArithmeticRules.instantiateAll_mem' hcs G' hG'
      refine holds_lin.mpr ⟨fun t ht => ?_, (ArithmeticRules.RuleFact.instantiate_holds hσ' he').mpr (hconc F' hF')⟩
      obtain ⟨x, f, c, hx, ht⟩ := ArithmeticRules.RuleFact.instantiate_vars he' t ht
      cases x with
      | result =>
        cases hd : r.result <;> simp only [ArithmeticRules.Instance.withResult, hd] at hx <;>
          first | (simp [resultTerm] at hx; done) | simp only [resultTerm, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht
        subst ht
        rw [hyv hd]; rfl
      | left => exact hdef .left (f, c) hx t ht
      | right => exact hdef .right (f, c) hx t ht
      | third => exact hdef .third (f, c) hx t ht
      | len z => exact hdef (.len z) (f, c) hx t ht
  · cases hP

/-- `y` is the safe integer `E + c`, `E` the value of `F`: the value facts. -/
theorem valueFacts_of {arena : AssertionArena} {s : TwoState} {y : Path} {F : Linear.Form Term} {c : Int}
    (hFd : ∀ t ∈ F.map (·.1), (termAt s.afterEnv s.after.h t).isSome)
    (hyv : termAt s.afterEnv s.after.h (vt y) =
      some (Linear.Form.eval (fun t => (termAt s.afterEnv s.after.h t).getD 0) F + c)) :
    Holds arena s (valueFacts y F c) := by
  have hFs : ∀ t ∈ (F.scale (-1)).map (·.1), (termAt s.afterEnv s.after.h t).isSome := by
    rw [scale_vars]; exact hFd
  simp only [valueFacts, exactTermFacts, conj, Holds]
  refine ⟨(show (termAt s.afterEnv s.after.h (vt y)).isSome by rw [hyv]; rfl),
    holds_lin.mpr (factAt_cons hyv hFs ?_), holds_lin.mpr (factAt_cons hyv hFd ?_), trivial⟩
  · rw [Linear.Form.eval_scale]; omega
  · omega

/-- **The sum at the `2^53` boundary**: two nonnegative safe integers whose
sum is at most `2^53` add exactly, or to the double `2^53`
(`SafeIntegers.add_safe`, `add_two53`). -/
theorem add_boundary {a b : UInt64} {i j : Int} (ha : SafeIntegers.SafeInt a i) (hb : SafeIntegers.SafeInt b j)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hs : i + j ≤ 2 ^ 53) :
    SafeIntegers.SafeInt (arithBits .add a b) (i + j) ∨ arithBits .add a b = SafeIntegers.pastSafeBits := by
  by_cases hlt : (i + j).natAbs < 2 ^ 53
  · exact .inl (SafeIntegers.add_safe ha hb hlt)
  · exact .inr (SafeIntegers.add_two53 ha hb (by omega))

theorem lengthSuccessor_sound {arena : AssertionArena} (hv : arena.Valid) {s : TwoState}
    {g pg e e₀ e' e₁ e₂ : AssertionRef} {l r : Operand} {y sp : Path} {lengthLeft : Bool} {x : Path}
    {fl fr : Linear.Form Term} {cl cr : Int} {one : Formula}
    (hl : l.form = some (fl, cl)) (hr : r.form = some (fr, cr))
    (hx : (if lengthLeft then l else r) = .var x) (hone : oneFacts (if lengthLeft then r else l) = some one)
    (hg : arena.nodes[g.index]? = some (.guarded pg e)) (hpg : arena.nodes[pg.index]? = some (.atom (.pastSafe y)))
    (he : arena.nodes[e.index]? = some (.and e₀ e')) (he₀ : arena.nodes[e₀.index]? = some (.atom (.safeInt y)))
    (he' : arena.nodes[e'.index]? = some (.and e₁ e₂))
    (he₁ : arena.nodes[e₁.index]? = some (.atom (.linear (exactTermFacts y (fl ++ fr) (cl + cr)).1)))
    (he₂ : arena.nodes[e₂.index]? = some (.atom (.linear (exactTermFacts y (fl ++ fr) (cl + cr)).2)))
    (hop : (OperationPostF.arith .add l.witness r.witness y).Holds s)
    (hpl : Holds arena s l.premise) (hpr : Holds arena s r.premise)
    (hlen : Holds arena s (lengthEq x sp)) (hon : Holds arena s one) :
    Holds arena s (.at .after g) := by
  obtain ⟨hld, a, hav, has⟩ := Operand.sound hl hpl
  obtain ⟨hrd, b, hbv, hbs⟩ := Operand.sound hr hpr
  have hy := binop_operands rfl (by decide) (by decide) hav hbv hop
  -- the length operand is in [0, 2^53 − 1], the other one is 1
  simp only [lengthEq, conj, Holds] at hlen
  have hl1 := holds_lin.mp hlen.1
  have hl2 := holds_lin.mp hlen.2.1
  obtain ⟨n, hn⟩ := factAt_defined hl1 (x := sp.term .strLength) (by simp [Linear.Fact.vars])
  obtain ⟨xi, hxi⟩ := factAt_defined hl1 (x := vt x) (by simp [Linear.Fact.vars])
  have hn' := hn
  simp only [termAt, Path.term, Term.now_kind, Option.bind_eq_some_iff] at hn'
  obtain ⟨w, -, hw⟩ := hn'
  have hnr := strLengthOf_range (v := w) hw
  have q1 := hl1.2
  have q2 := hl2.2
  simp only [Linear.Fact.Holds, Linear.Form.eval, hn, hxi, Option.getD_some] at q1 q2
  generalize hv' : (fun t => (termAt s.afterEnv s.after.h t).getD 0) = v at *
  have hsum : 0 ≤ Linear.Form.eval v fl + cl ∧ 0 ≤ Linear.Form.eval v fr + cr ∧
      (Linear.Form.eval v fl + cl) + (Linear.Form.eval v fr + cr) ≤ 2 ^ 53 := by
    have hxv : ∀ {o : Operand} {f c}, o = .var x → o.form = some (f, c) → Linear.Form.eval v f + c = xi := by
      intro o f c ho hf
      subst ho
      simp only [Operand.form, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      subst hv'; simp [Linear.Form.eval, hxi]
    have h1 : ∀ {o : Operand} {f c}, oneFacts o = some one → o.form = some (f, c) → Holds arena s one →
        Linear.Form.eval v f + c = 1 := by
      intro o f c ho hf hh
      cases o with
      | literal bb =>
        simp only [oneFacts] at ho
        split at ho
        · rename_i h1
          simp only [Operand.form, h1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
          obtain ⟨rfl, rfl⟩ := hf; simp [Linear.Form.eval]
        · cases ho
      | var p =>
        simp only [oneFacts, Option.some.injEq] at ho
        subst ho
        simp only [Operand.form, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        simp only [conj, Holds] at hh
        have k1 := holds_lin.mp hh.1
        have k2 := holds_lin.mp hh.2.1
        obtain ⟨pi, hpi⟩ := factAt_defined k1 (x := vt p) (by simp [Linear.Fact.vars])
        have z1 := k1.2
        have z2 := k2.2
        simp only [Linear.Fact.Holds, Linear.Form.eval, hpi, Option.getD_some] at z1 z2
        subst hv'; simp only [Linear.Form.eval, hpi, Option.getD_some]; omega
      | const _ _ => simp [oneFacts] at ho
    cases lengthLeft
    · simp only [Bool.false_eq_true, ite_false] at hx hone
      have := hxv hx hr
      have := h1 hone hl hon
      omega
    · simp only [ite_true] at hx hone
      have := hxv hx hl
      have := h1 hone hr hon
      omega
  change Sat arena s.afterEnv s.mark s.after g
  rw [sat_guarded hv hg]
  rcases add_boundary has hbs hsum.1 hsum.2.1 hsum.2.2 with hq | hq
  · right
    have hyv := result_term hy hq
    have hdef : ∀ t ∈ (fl ++ fr).map (·.1), (termAt s.afterEnv s.after.h t).isSome := by
      intro t ht
      rcases List.mem_append.mp (by simpa only [List.map_append] using ht) with ht | ht
      · exact hld t ht
      · exact hrd t ht
    have hfacts : Holds arena s (valueFacts y (fl ++ fr) (cl + cr)) := by
      subst hv'
      refine valueFacts_of hdef ?_
      rw [hyv, Linear.Form.eval_append]; congr 1; omega
    simp only [valueFacts, conj, Holds] at hfacts
    obtain ⟨hs0, hs1, hs2, -⟩ := hfacts
    refine (sat_and hv he).mpr ⟨(sat_atom he₀).mpr ?_, (sat_and hv he').mpr
      ⟨(sat_atom he₁).mpr (holds_lin.mp hs1), (sat_atom he₂).mpr (holds_lin.mp hs2)⟩⟩
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (show (termAt s.afterEnv s.after.h (vt y)).isSome from hs0)
    rw [Path.termAt_term] at hz
    obtain ⟨u, hu, hzu⟩ := Option.bind_eq_some_iff.mp hz
    exact ⟨u, hu, by rw [show kindValue _ .value u = intValue u from rfl] at hzu; rw [hzu]; rfl⟩
  · left
    rw [hq] at hy
    exact (sat_atom hpg).mpr hy

end Arithmetic

/-! ## The common consequence theorem -/

theorem stepValue_shiftVar (s : TwoState) (p : Phase) (x : Val) (v : StepVar) :
    stepValue (s.withEnv p (push x (s.env p))) (shiftVar p v) = stepValue s v := by
  cases p <;> cases v <;> rfl

theorem OperationPostF.holds_shift (s : TwoState) (x : Val) (q : OperationPost) :
    q.shift.Holds (s.withEnv .after (Verification.push x (s.env .after))) ↔ q.Holds s := by
  cases q with
  | arith op l r y =>
    simp only [OperationPostF.shift, OperationPostF.Holds, TwoState.withEnv, TwoState.env, Witness.value_shift]; rfl
  | stringLength x y => rfl
  | stringRead x' i y =>
    simp only [OperationPostF.shift, OperationPostF.Holds, TwoState.withEnv, TwoState.env, Witness.value_shift]; rfl
  | lengthsKept _ _ => rfl
  | boundedWrite _ _ _ => rfl
  | push _ _ _ => rfl
  | fact p l F =>
    cases p
    · rfl
    · simp only [OperationPostF.shift, OperationPostF.Holds, TwoState.withEnv, TwoState.env, TwoState.state]
      exact Iff.of_eq (congrArg (fun η => F.HoldsAt _ η _) (funext fun i => by
        simp only [Verification.push]; rfl))
  | freshSpine _ => rfl
  | freshObject _ => rfl
  | freshRegion _ => rfl
  | freshBuffer _ => rfl
  | elementsWhen _ _ _ _ => rfl
  | spineExtends _ => rfl
  | spineWithin _ => rfl
  | viewWrite _ _ _ _ => rfl
  | shallowCopy _ _ => rfl

theorem OperationPostF.holds_before (s : TwoState) (η : Env) {q : OperationPost} (hq : q.readsBefore = false) :
    q.Holds (s.withEnv .before η) ↔ q.Holds s := by
  cases q <;> first | rfl | simp [OperationPostF.readsBefore] at hq

/-- **A formula read one slot further holds where the formula holds at the
valuation without the eigenvariable.** -/
theorem holds_shiftFormula {arena : AssertionArena} {p : Phase} {n : Nat} {s : TwoState} {x : Val} :
    ∀ {F F' : Formula}, shiftFormula arena.nodes p n F F' = true →
      (Holds arena (s.withEnv p (push x (s.env p))) F' ↔ Holds arena s F)
  | .at q a, .at q' a', h => by
    simp only [shiftFormula, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    show Sat arena _ _ _ a' ↔ Sat arena _ _ _ a
    by_cases hq : q = p
    · subst hq
      simp only [ite_true] at h
      simpa only [TwoState.env_withEnv, TwoState.state_withEnv, TwoState.mark_withEnv] using sat_shift h x
    · simp only [hq, ite_false, beq_iff_eq] at h
      subst h
      have : (s.withEnv p (push x (s.env p))).env q = s.env q := by cases p <;> cases q <;> simp_all [TwoState.withEnv, TwoState.env]
      rw [this, TwoState.state_withEnv, TwoState.mark_withEnv]
  | .linear F, .linear F', h => by
    simp only [shiftFormula, beq_iff_eq] at h
    subst h
    simp only [Holds, factAt_rename]
    exact Iff.of_eq (congrArg (FactAt · F) (funext fun v => stepValue_shiftVar s p x v))
  | .defined v, .defined v', h => by
    simp only [shiftFormula, beq_iff_eq] at h
    subst h
    simp only [Holds, stepValue_shiftVar]
  | .transition Φ, .transition Φ', h => by
    simp only [shiftFormula] at h
    cases p
    · simp only [ite_true, beq_iff_eq] at h
      subst h
      exact EffectAction.rename_iff _
    · simp only [beq_iff_eq, reduceCtorEq, ite_false] at h
      subst h; exact Iff.rfl
  | .operation q, .operation q', h => by
    simp only [shiftFormula] at h
    cases p
    · simp only [reduceCtorEq, ite_false, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨hq, rfl⟩ := h
      exact OperationPostF.holds_before s _ hq
    · simp only [ite_true, beq_iff_eq] at h
      subst h; exact OperationPostF.holds_shift s x q
  | .transport θ, .transport θ', h => by
    simp only [shiftFormula, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at h
    obtain ⟨⟨⟨rfl, hb⟩, hst⟩, rfl⟩ := h
    show (Substitution.HoldsAt _ _ _ _) ↔ Substitution.HoldsAt _ _ _ _
    have key : Substitution.Holds ⟨θ.images.map Witness.shift, false, []⟩ (s.withEnv .after (push x (s.env .after))).beforeEnv
        (s.withEnv .after (push x (s.env .after))).afterEnv (s.withEnv .after (push x (s.env .after))).after.h ↔
        θ.Holds s.beforeEnv s.afterEnv s.after.h := by
      constructor
      · intro hθ i w hi
        rw [Substitution.image_of_unboxed hb] at hi
        have := hθ i w.shift (by rw [Substitution.image_of_unboxed rfl]; simp [hi])
        exact (Witness.value_shift w x s.afterEnv s.after.h).symm.trans this
      · intro hθ i w hi
        rw [Substitution.image_of_unboxed rfl] at hi
        simp only [Array.getElem?_map, Option.map_eq_some_iff] at hi
        obtain ⟨w0, hw0, rfl⟩ := hi
        show w0.shift.value (push x s.afterEnv) s.after.h = some (s.beforeEnv i)
        rw [Witness.value_shift]; exact hθ i w0 (by rw [Substitution.image_of_unboxed hb]; exact hw0)
    constructor
    · intro h; exact .of_holds hst (key.mp h.1)
    · intro h; exact .of_holds rfl (key.mpr h.1)
  | .and F G, .and F' G', h => by
    simp only [shiftFormula, Bool.and_eq_true] at h
    exact and_congr (holds_shiftFormula h.1) (holds_shiftFormula h.2)
  | .truth, .truth, _ => Iff.rfl
  | .falsity, .falsity, _ => Iff.rfl
  | .at _ _, .transition _, h | .at _ _, .operation _, h | .at _ _, .linear _, h | .at _ _, .defined _, h
  | .at _ _, .transport _, h | .at _ _, .and _ _, h | .at _ _, .truth, h | .at _ _, .falsity, h => by
    simp [shiftFormula] at h
  | .transition _, .at _ _, h | .transition _, .operation _, h | .transition _, .linear _, h
  | .transition _, .defined _, h | .transition _, .transport _, h | .transition _, .and _ _, h
  | .transition _, .truth, h | .transition _, .falsity, h => by simp [shiftFormula] at h
  | .operation _, .at _ _, h | .operation _, .transition _, h | .operation _, .linear _, h
  | .operation _, .defined _, h | .operation _, .transport _, h | .operation _, .and _ _, h
  | .operation _, .truth, h | .operation _, .falsity, h => by simp [shiftFormula] at h
  | .linear _, .at _ _, h | .linear _, .transition _, h | .linear _, .operation _, h
  | .linear _, .defined _, h | .linear _, .transport _, h | .linear _, .and _ _, h
  | .linear _, .truth, h | .linear _, .falsity, h => by simp [shiftFormula] at h
  | .defined _, .at _ _, h | .defined _, .transition _, h | .defined _, .operation _, h
  | .defined _, .linear _, h | .defined _, .transport _, h | .defined _, .and _ _, h
  | .defined _, .truth, h | .defined _, .falsity, h => by simp [shiftFormula] at h
  | .transport _, .at _ _, h | .transport _, .transition _, h | .transport _, .operation _, h
  | .transport _, .linear _, h | .transport _, .defined _, h | .transport _, .and _ _, h
  | .transport _, .truth, h | .transport _, .falsity, h => by simp [shiftFormula] at h
  | .and _ _, .at _ _, h | .and _ _, .transition _, h | .and _ _, .operation _, h
  | .and _ _, .linear _, h | .and _ _, .defined _, h | .and _ _, .transport _, h
  | .and _ _, .truth, h | .and _ _, .falsity, h => by simp [shiftFormula] at h
  | .truth, .at _ _, h | .truth, .transition _, h | .truth, .operation _, h | .truth, .linear _, h
  | .truth, .defined _, h | .truth, .transport _, h | .truth, .and _ _, h | .truth, .falsity, h => by
    simp [shiftFormula] at h
  | .falsity, .at _ _, h | .falsity, .transition _, h | .falsity, .operation _, h | .falsity, .linear _, h
  | .falsity, .defined _, h | .falsity, .transport _, h | .falsity, .and _ _, h | .falsity, .truth, h => by
    simp [shiftFormula] at h

private theorem mapM_length {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], l', h => by simp at h; subst h; rfl
  | a :: t, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, -, t', ht, rfl⟩ := h
    simp [mapM_length ht]

/-- `|x'| = old(|x|) + k` where the two lengths are `L` and `L + k`. -/
theorem lengthStep_of {arena : AssertionArena} {s : TwoState} {x x' : Nat} {k L : Int}
    (hb : stepValue s (lenB x) = some L) (ha : stepValue s (lenA x') = some (L + k)) :
    Holds arena s (lengthStep x x' k) := by
  simp only [lengthStep, conj, Holds]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩
  all_goals first
    | (simp [Linear.Fact.vars, ha, hb]; done)
    | (simp only [Linear.Fact.Holds, Linear.Form.eval, ha, hb, Option.getD_some]; omega)

/-- **The common consequence theorem** (I4, `Derivation.sound`): a checked
derivation's conclusion holds at every two-state where its premises hold. -/
theorem Derivation.sound {arena : AssertionArena} (hv : arena.Valid) {Γ : List Formula} {F : Formula}
    (d : Derivation arena Γ F) : ∀ s, (∀ p ∈ Γ, Holds arena s p) → Holds arena s F := by
  induction d with
  | assumption h => exact fun s hΓ => hΓ _ h
  | truth => exact fun _ _ => trivial
  | falseElim _ ih => exact fun s hΓ => (ih s hΓ).elim
  | andIntro _ _ ih₁ ih₂ => exact fun s hΓ => ⟨ih₁ s hΓ, ih₂ s hΓ⟩
  | andLeft _ ih => exact fun s hΓ => (ih s hΓ).1
  | andRight _ ih => exact fun s hΓ => (ih s hΓ).2
  | cut _ _ ih₁ ih₂ =>
    intro s hΓ
    exact ih₂ s fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ ih₁ s hΓ) (hΓ q)
  | atTruth hn => exact fun _ _ => sat_truth hn
  | atFalse hn _ ih => exact fun s hΓ => (sat_falsity hn (ih s hΓ)).elim
  | atAndIntro hn _ _ ih₁ ih₂ => exact fun s hΓ => (sat_and hv hn).mpr ⟨ih₁ s hΓ, ih₂ s hΓ⟩
  | atAndLeft hn _ ih => exact fun s hΓ => ((sat_and hv hn).mp (ih s hΓ)).1
  | atAndRight hn _ ih => exact fun s hΓ => ((sat_and hv hn).mp (ih s hΓ)).2
  | guardLeft hn _ ih => exact fun s hΓ => (sat_guarded hv hn).mpr (.inl (ih s hΓ))
  | guardRight hn _ ih => exact fun s hΓ => (sat_guarded hv hn).mpr (.inr (ih s hΓ))
  | guardCases hn _ _ _ ih ihg ihb =>
    intro s hΓ
    rcases (sat_guarded hv hn).mp (ih s hΓ) with h | h
    · exact ihg s fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ h) (hΓ q)
    · exact ihb s fun q hq => (List.mem_cons.mp hq).elim (fun e => e ▸ h) (hΓ q)
  | existsIntro w n hn hc he _ _ ihe ihc =>
    intro s hΓ
    obtain ⟨v, hw, hw'⟩ := (sat_atom he).mp (ihe s hΓ)
    exact (sat_exists hv hn).mpr ⟨v, (sat_instantiate hc (w := .path w) hw).mp (ihc s hΓ)⟩
  | existsIntroLiteral ℓ n hn hc _ ihc =>
    intro s hΓ
    exact (sat_exists hv hn).mpr ⟨ℓ, (sat_instantiate hc (w := .literal ℓ) rfl).mp (ihc s hΓ)⟩
  | @existsElim Γ Γ' p a b G G' n hn hΓ' hG _ _ ih ihe =>
    intro s hΓ
    obtain ⟨v, hb⟩ := (sat_exists hv hn).mp (ih s hΓ)
    have hb' : Holds arena (s.withEnv p (push v (s.env p))) (.at p b) := by
      show Sat arena _ _ _ b
      simpa only [TwoState.env_withEnv, TwoState.state_withEnv, TwoState.mark_withEnv] using hb
    refine (holds_shiftFormula (x := v) hG).mp (ihe (s.withEnv p (push v (s.env p))) fun q hq => ?_)
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hb'
    · obtain ⟨F, hF, hsh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hΓ' q hq)
      exact (holds_shiftFormula (x := v) hsh).mpr (hΓ F hF)
  | equalitySubst w w' n h₁ h₂ he _ _ ihe ih =>
    intro s hΓ
    obtain ⟨v, hw, hw'⟩ := (sat_atom he).mp (ihe s hΓ)
    exact (sat_instantiate h₂ (w := .path w') hw').mpr ((sat_instantiate h₁ (w := .path w) hw).mp (ih s hΓ))
  | oldLift hΓ' hF _ ih =>
    intro s hΓ
    refine (holds_swap hF).mp (ih s.swap fun q hq => ?_)
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hq
    exact (holds_swap (List.all_eq_true.mp hΓ' G hG)).mpr (hΓ G hG)
  | boxElim hn _ ih => exact fun s hΓ => (sat_box hv hn).mp (ih s hΓ) _ (EffectAction.refl _ _ _)
  | boxAndIntro hn hc hl hr _ _ ihl ihr =>
    intro s hΓ
    exact (sat_box hv hn).mpr fun s' ha =>
      (sat_and hv hc).mpr ⟨(sat_box hv hl).mp (ihl s hΓ) s' ha, (sat_box hv hr).mp (ihr s hΓ) s' ha⟩
  | boxAndLeft hn hc hl _ ih =>
    intro s hΓ
    exact (sat_box hv hl).mpr fun s' ha => ((sat_and hv hc).mp ((sat_box hv hn).mp (ih s hΓ) s' ha)).1
  | boxAndRight hn hc hr _ ih =>
    intro s hΓ
    exact (sat_box hv hr).mpr fun s' ha => ((sat_and hv hc).mp ((sat_box hv hn).mp (ih s hΓ) s' ha)).2
  | @boxMono Γ p a b x y Φ ha hb _ _ ihe ih =>
    intro s hΓ
    refine (sat_box hv hb).mpr fun s' act => ?_
    have hx := (sat_box hv ha).mp (ih s hΓ) s' act
    exact ihe ⟨s.env p, s.env p, s.mark, s', s'⟩ fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact hx
  | boxAnti ev hev ha hb _ _ ihK ih =>
    intro s hΓ
    exact (sat_box hv hb).mpr fun s' act =>
      (sat_box hv ha).mp (ih s hΓ) s' (ev.sound hev _ _ _ _ (ihK s hΓ) act)
  | boxGuard ha hbx hb hc _ ih =>
    intro s hΓ
    refine (sat_box hv hb).mpr fun s' act => (sat_guarded hv hc).mpr ?_
    rcases (sat_guarded hv ha).mp (ih s hΓ) with hg | hx
    · exact .inl (guard_invariant hv ha _ _ _ _ act.admissible hg)
    · exact .inr ((sat_box hv hbx).mp hx s' act)
  | boxIdem ev hev ha hb _ _ ihD ih =>
    intro s hΓ
    exact (sat_box hv hb).mpr fun s₁ a₁ => (sat_box hv ha).mpr fun s₂ a₂ =>
      (sat_box hv ha).mp (ih s hΓ) s₂ (ev.sound hv hev _ _ _ _ _ (ihD s hΓ) a₁ a₂).2
  | @tolerantFrame Γ p K A b g Φ S sev rev cev hs hr hc hb _ _ _ ihe ihK ihA =>
    intro s hΓ
    have hcond : ConditionOnActions arena K Φ (cev.ctx arena) := by
      intro η m s₁ s₂ hK a
      have hg : Sat arena η m s₁ g := ihe ⟨η, η, m, s₁, s₁⟩ fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq; exact hK
      exact cev.sound hc η m s₁ s₂ hg a
    exact (sat_box hv hb).mpr fun s' act =>
      tolerant_frame (q := rev.query arena K) (sev.sound hs) hr (fun _ _ _ hK => rev.query_sound hK) hcond
        _ _ _ (ihK s hΓ) (ihA s hΓ) s' act
  | transportRigid θ rigid hθ hr _ _ ihd ihr =>
    intro s hΓ
    obtain ⟨hb, hst⟩ := hθ
    have h0 := (ihd s hΓ).1
    have hholds : θ.Holds s.beforeEnv s.afterEnv s.after.h := by
      intro i w hi
      rw [Substitution.image_of_unboxed hb] at hi
      exact h0 i w (by rw [Substitution.image_of_unboxed (θ := { θ with stable := [] }) hb]; exact hi)
    have hrs := holds_conj.mp (ihr s hΓ)
    refine ⟨hholds, fun s' ha i w hi => ?_⟩
    obtain ⟨hw, hcase⟩ := Substitution.image_box hi
    have hval : w.value s.afterEnv s.after.h = some (s.beforeEnv i) :=
      hholds i w (by rw [Substitution.image_of_unboxed hb, hw])
    rcases hcase with hf | hs
    · rw [Witness.value_heap hf]; exact hval
    · rw [hst, List.contains_iff_mem] at hs
      obtain ⟨⟨i', r⟩, hir, rfl⟩ := List.mem_map.mp hs
      have hc := List.all_eq_true.mp hr _ hir
      simp only at hc
      split at hc
      · rename_i q q' hq hq'
        simp only [beq_iff_eq] at hc
        subst hc
        rw [hw] at hq'; cases hq'
        have hsr := hrs (.at .after r) (List.mem_map_of_mem hir)
        obtain ⟨v, hv'⟩ := rigidPathOf_sound hv hq hsr
        have h1 : q.read s.afterEnv s.after.h = some v := hv' s.after (Admissible.refl _)
        have h2 : q.read s.afterEnv s'.h = some v := hv' s' ha
        simp only [Witness.value] at hval ⊢
        rw [h1] at hval
        rw [h2, hval]
      · cases hc
  | @rigidSubst Γ p r a c bx bc π n Φ hr hc hbx hbc _ _ _ ihe ihr ihc =>
    intro s hΓ
    obtain ⟨v, hv'⟩ := rigidPathOf_sound hv hr (ihr s hΓ)
    have hπ : ∀ s', Admissible (s.state p) s' → π.read (s.env p) s'.h = some v := hv'
    have ha : Sat arena (push v (s.env p)) s.mark (s.state p) a :=
      (sat_instantiate hc (w := .path π) (hπ _ (Admissible.refl _))).mp (ihc s hΓ)
    have hbox : Sat arena (push v (s.env p)) s.mark (s.state p) bx :=
      ihe ⟨push v (s.env p), push v (s.env p), s.mark, s.state p, s.state p⟩ fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq; exact ha
    refine (sat_box hv hbc).mpr fun s' act => ?_
    have act' : EffectAction (Footprint.rename (· + 1) Φ) (push v (s.env p)) (s.state p) s' :=
      (EffectAction.rename_iff _).mpr act
    exact (sat_instantiate hc (w := .path π) (hπ s' act.admissible)).mpr ((sat_box hv hbx).mp hbox s' act')
  | @everyEmpty Γ p a d π n z body ha hd _ _ ihd ihn =>
    intro s hΓ
    obtain ⟨w, st, ls, k, hw, hst, hls, -, -, -⟩ := (sat_atom hd).mp (ihd s hΓ)
    have hn := (factAt_tag s p _).mp (ihn s hΓ)
    obtain ⟨nv, hnv⟩ := factAt_defined hn (x := n) (by simp [Linear.Fact.vars])
    have e1 := hn.2
    simp only [Linear.Fact.Holds, Linear.Form.eval, hnv, Option.getD_some] at e1
    exact (sat_atom ha).mpr ⟨w, st, ls, nv, hw, hst, hls, hnv, fun i hi => by omega⟩
  | @everyElim Γ p a π n k body G ha hG _ _ _ ih ihk ihlt =>
    intro s hΓ
    obtain ⟨w, st, ls, nv, hw, hst, hls, hnv, hall⟩ := (sat_atom ha).mp (ih s hΓ)
    have hk := (factAt_tag s p _).mp (ihk s hΓ)
    have hlt := (factAt_tag s p _).mp (ihlt s hΓ)
    obtain ⟨kv, hkv⟩ := factAt_defined hk (x := k) (by simp [Linear.Fact.vars])
    have e1 := hk.2
    have e2 := hlt.2
    simp only [Linear.Fact.Holds, Linear.Form.eval, hkv, hnv, Option.getD_some] at e1 e2
    have hi : ((kv.toNat : Nat) : Int) < nv := by omega
    obtain ⟨C, hC, hCG⟩ := List.mem_filterMap.mp hG
    cases C with
    | either _ _ => cases hCG
    | atom F =>
      have hF : F.mapVars (boundAt k) = some G := hCG
      have hFh := (hall kv.toNat hi).2 (.atom F) hC
      refine (factAt_tag s p G).mpr ((factAt_mapVars hF fun x _ y hy => ?_).mpr hFh)
      cases x with
      | index =>
        cases hy; rw [hkv]; simp only [scalarValue]; congr 1; omega
      | free t => cases hy; rfl
      | _ => cases hy
  | frame θ ha hc _ _ _ ih iht ihθ =>
    intro s hΓ
    have hb := (sat_box hv ha).mp (ih s hΓ) s.after (iht s hΓ)
    exact (sat_subst hc (ihθ s hΓ)).mpr hb
  | framePlus ev hev θ ha hc _ _ _ _ ihD ih iht ihθ =>
    intro s hΓ
    have ha' : Sat arena s.beforeEnv s.mark s.after _ := (sat_box hv ha).mpr fun s₂ a₂ =>
      (sat_box hv ha).mp (ih s hΓ) s₂ (ev.sound hv hev _ _ _ _ _ (ihD s hΓ) (iht s hΓ) a₂).2
    exact (sat_subst hc (ihθ s hΓ)).mpr ha'
  | @linear Γ G Fs defs steps hc _ _ ih ihd =>
    intro s hΓ
    have hFs := holds_conj.mp (ih s hΓ)
    have hds := holds_conj.mp (ihd s hΓ)
    have hall : ∀ F ∈ Fs, FactAt (stepValue s) F := fun F hF => hFs (.linear F) (List.mem_map_of_mem hF)
    simp only [linearCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem,
      Bool.or_eq_true] at hc
    obtain ⟨hcheck, hdef⟩ := hc
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases hdef x hx with hx' | ⟨F, hF, hxF⟩
      · exact hds (.defined x) (List.mem_map_of_mem hx')
      · exact (hall F hF).1 x hxF
    · split at hcheck
      · rename_i out hout
        exact Linear.check_sound (fun F hF => (hall F hF).2) hout G (List.contains_iff_mem.mp hcheck)
      · cases hcheck
  | definedOfLinear hv _ ih => exact fun s hΓ => (ih s hΓ).1 _ hv
  | @definedToAtom Γ p a t ha _ ih =>
    intro s hΓ
    have := ih s hΓ
    simp only [Holds, stepValue_tag] at this
    exact (sat_atom ha).mpr this
  | @atomToDefined Γ p a t ha _ ih =>
    intro s hΓ
    show (stepValue s (tagVar p t)).isSome
    rw [stepValue_tag]; exact (sat_atom ha).mp (ih s hΓ)
  | @safeIntToDefined Γ p a π ha _ ih =>
    intro s hΓ
    obtain ⟨v, hv', hi⟩ := (sat_atom ha).mp (ih s hΓ)
    show (stepValue s (tagVar p (π.term .value))).isSome
    rw [stepValue_tag, Path.termAt_term, hv']; exact hi
  | @definedToSafeInt Γ p a π ha _ ih =>
    intro s hΓ
    have := ih s hΓ
    simp only [Holds, stepValue_tag, Path.termAt_term] at this
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp this
    obtain ⟨v, hv', hi⟩ := Option.bind_eq_some_iff.mp hn
    exact (sat_atom ha).mpr ⟨v, hv', by rw [show kindValue _ .value v = intValue v from rfl] at hi; rw [hi]; rfl⟩
  | atomToLinear F ha _ ih => exact fun s hΓ => (factAt_tag s _ F).mpr ((sat_atom ha).mp (ih s hΓ))
  | linearToAtom F ha _ ih => exact fun s hΓ => (sat_atom ha).mpr ((factAt_tag s _ F).mp (ih s hΓ))
  | atomClash π v R hv' he hc _ _ ihe ihc =>
    intro s hΓ
    obtain ⟨u, hu, hv₁⟩ := (sat_atom he).mp (ihe s hΓ)
    obtain ⟨u', hu', hR⟩ := (sat_atom hc).mp (ihc s hΓ)
    simp only [Witness.value, Option.some.injEq] at hv₁
    rw [hu] at hu'; cases hu'; subst hv₁
    rw [hv'] at hR; cases hR
  | commute hc _ ih =>
    intro s hΓ
    obtain ⟨a, b, c, ha, hb, hy, hu⟩ := ih s hΓ
    exact ⟨b, a, c, hb, ha, hy, by rw [ArithmeticRules.binop_comm hc]; exact hu⟩
  | arith r hr ho l rt y P G hP hG _ _ _ ihop ihe ihp =>
    exact fun s hΓ => arith_sound hr ho hP hG (ihop s hΓ) (ihe s hΓ) (ihp s hΓ)
  | lengthSuccessor l r y sp lengthLeft x fl cl fr cr one hl hr hx hone hg hpg he he₀ he' he₁ he₂
      _ _ _ _ _ ihop ihl ihr ihlen ihone =>
    exact fun s hΓ => lengthSuccessor_sound hv hl hr hx hone hg hpg he he₀ he' he₁ he₂ (ihop s hΓ) (ihl s hΓ)
      (ihr s hΓ) (ihlen s hΓ) (ihone s hΓ)
  | @stringLength Γ p a t ht ha _ ih =>
    intro s hΓ
    have hd := (sat_atom ha).mp (ih s hΓ)
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hd
    have hn' := hn
    simp only [termAt, ht, Option.bind_eq_some_iff] at hn'
    obtain ⟨w, -, hw⟩ := hn'
    have hr := strLengthOf_range (v := w) hw
    have hv' : stepValue s (tagVar p t) = some n := by rw [stepValue_tag]; exact hn
    simp only [strRange, conj, Holds]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩
    all_goals first
      | (simp [Linear.Fact.vars, hv']; done)
      | (simp only [Linear.Fact.Holds, Linear.Form.eval, hv', Option.getD_some]; omega)
  | stringLengthRead x y _ ih =>
    intro s hΓ
    obtain ⟨str, hx, hmax, hy⟩ := ih s hΓ
    have hyv : stepValue s (av y) = some ((utf16Units str).length : Int) := by
      rw [av_eq, hy]; exact intValue_num (safeInt_nat hmax)
    have hxv : stepValue s (alen x) = some ((utf16Units str).length : Int) := by
      rw [alen_eq, hx]; simp [strLengthOf, hmax]
    simp only [lengthReadFacts, conj, Holds]
    refine ⟨(show (stepValue s (av y)).isSome by rw [hyv]; rfl), ⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩
    all_goals first
      | (simp [Linear.Fact.vars, hxv, hyv]; done)
      | (simp only [Linear.Fact.Holds, Linear.Form.eval, hxv, hyv, Option.getD_some]; omega)
  | stringRead x i y _ _ ihop ihi =>
    intro s hΓ
    obtain ⟨str, b, hx, hi, hy⟩ := ihop s hΓ
    have hfacts := ihi s hΓ
    simp only [stringIndexFacts, conj, Holds] at hfacts
    obtain ⟨h1, h2, h3, -⟩ := hfacts
    obtain ⟨k, hk⟩ := factAt_defined h1 (x := av i) (by simp [Linear.Fact.vars])
    obtain ⟨n, hn⟩ := factAt_defined h2 (x := alen x) (by simp [Linear.Fact.vars])
    obtain ⟨b', hb', hks⟩ := av_some hk
    simp only [Witness.value] at hi
    rw [hi] at hb'; cases hb'
    obtain ⟨str', hx', hmax, rfl⟩ := alen_some hn
    rw [hx] at hx'; cases hx'
    have e1 := h1.2
    have e2 := h2.2
    have e3 := h3.2
    simp only [Linear.Fact.Holds, Linear.Form.eval, hk, hn, Option.getD_some] at e1 e2 e3
    have hidx : indexOfBits b = some k.toNat := SafeIntegers.indexOfBits_safe hks (by omega) (by simp [maxArrayLength]; omega)
    have hlt : k.toNat < (utf16Units str).length := by omega
    obtain ⟨u, hu⟩ : ∃ u, (utf16Units str)[k.toNat]? = some u := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hcu : codeUnitAt str b = .str (unitString u) := by simp [codeUnitAt, hidx, hu]
    have hlen := ArithmeticRules.unitString_length u (ArithmeticRules.utf16Units_lt str u (List.mem_of_getElem? hu))
    have hyv : stepValue s (alen y) = some 1 := by
      rw [alen_eq, hy, hcu]; simp [strLengthOf, hlen, maxStringLength]
    simp only [unitFacts, conj, Holds]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩
    all_goals first
      | (simp [Linear.Fact.vars, hyv]; done)
      | (simp only [Linear.Fact.Holds, Linear.Form.eval, hyv, Option.getD_some]; omega)
  | stringConcat x z y _ _ _ ihop ihx ihz =>
    intro s hΓ
    obtain ⟨nx, hnx⟩ := factAt_defined (ihx s hΓ) (x := alen x) (by simp [Linear.Fact.vars])
    obtain ⟨nz, hnz⟩ := factAt_defined (ihz s hΓ) (x := alen z) (by simp [Linear.Fact.vars])
    obtain ⟨sx, hx, hmx, rfl⟩ := alen_some hnx
    obtain ⟨sz, hz, hmz, rfl⟩ := alen_some hnz
    obtain ⟨a, b, c, ha, hb, hy, hbin⟩ := ihop s hΓ
    simp only [Witness.value] at ha hb
    rw [hx] at ha; cases ha
    rw [hz] at hb; cases hb
    have hc : concatString sx sz = some c := by
      simp [binop, Arith.relational] at hbin; exact hbin.2
    unfold concatString at hc
    split at hc
    · cases hc
    · rename_i hover
      cases hc
      have hsum : (utf16Units sx).length + (utf16Units sz).length ≤ maxStringLength := by
        simpa [concatOver] using hover
      have hlen : (utf16Units (sx ++ sz)).length = (utf16Units sx).length + (utf16Units sz).length := by
        simp [utf16Units, String.toList_append]
      have hyv : stepValue s (alen y) = some (((utf16Units sx).length + (utf16Units sz).length : Nat) : Int) := by
        rw [alen_eq, hy]; simp [strLengthOf, hlen, hsum]
      simp only [concatFacts, conj, Holds]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, trivial⟩
      all_goals first
        | (simp [Linear.Fact.vars, hnx, hnz, hyv]; done)
        | (simp only [Linear.Fact.Holds, Linear.Form.eval, hnx, hnz, hyv, Option.getD_some]; omega)
  | writeIn x x' _ _ ihop ihl =>
    intro s hΓ
    obtain ⟨hc, hx'⟩ := ihop s hΓ
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (ihl s hΓ)
    have hn' : lengthOf s.before.h (s.beforeEnv x) = some n := hn
    obtain ⟨st, ls, hst, hls, rfl, hm⟩ := lengthOf_spine hn'
    obtain ⟨ls', hls', hlen⟩ := hc.2.1 rfl st ls hls
    refine lengthStep_of (L := ls.length) hn ?_
    show lengthOf s.after.h (s.afterEnv x') = _
    rw [hx', lengthOf_of_spine hst hls' (by omega), hlen]; simp
  | writeEnd x i x' _ _ ihop ihe =>
    intro s hΓ
    obtain ⟨⟨st, ls, ls', b, idx, hst, hls, hls', hb, hidx, hlt, hmx, hgrow⟩, hx'⟩ := ihop s hΓ
    have he := ihe s hΓ
    simp only [atEndFacts, conj, Holds] at he
    obtain ⟨h1, h2, h3, -⟩ := he
    obtain ⟨k, hk⟩ := factAt_defined h1 (x := .before (Term.value i)) (by simp [Linear.Fact.vars])
    obtain ⟨n, hn⟩ := factAt_defined h1 (x := lenB x) (by simp [Linear.Fact.vars])
    have e1 := h1.2
    have e2 := h2.2
    have e3 := h3.2
    simp only [Linear.Fact.Holds, Linear.Form.eval, hk, hn, Option.getD_some] at e1 e2 e3
    have hn' : lengthOf s.before.h (s.beforeEnv x) = some n := hn
    obtain ⟨st', ls0, hst', hls0, rfl, -⟩ := lengthOf_spine hn'
    rw [hst] at hst'; cases hst'
    rw [hls] at hls0; cases hls0
    have hk' : intValue (s.beforeEnv i) = some k := hk
    rw [hb] at hk'
    have hsafe := SafeIntegers.safeIntOfBits_sound hk'
    have hidx' := SafeIntegers.indexOfBits_safe hsafe (by omega) (by simp [maxArrayLength] at e3 ⊢; omega)
    rw [hidx] at hidx'; cases hidx'
    have hl' := hgrow (by omega)
    refine lengthStep_of (L := ls.length) hn ?_
    show lengthOf s.after.h (s.afterEnv x') = _
    rw [hx', lengthOf_of_spine hst hls' (by simp [maxArrayLength] at e3 ⊢; omega), hl']; simp
  | pushPost x x' args _ _ _ ihop ihl ihm =>
    intro s hΓ
    obtain ⟨vs, hvs, hval, happ, hx'⟩ := ihop s hΓ
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (ihl s hΓ)
    have hn' : lengthOf s.before.h (s.beforeEnv x) = some n := hn
    obtain ⟨st, ls, hst, hls, rfl, -⟩ := lengthOf_spine hn'
    obtain ⟨ls', hls', hlen, -⟩ := happ hval st ls hst hls
    have hm := (ihm s hΓ).2
    simp only [Linear.Fact.Holds, Linear.Form.eval, hn, Option.getD_some] at hm
    have hvl := mapM_length hvs
    refine lengthStep_of (L := ls.length) hn ?_
    show lengthOf s.after.h (s.afterEnv x') = _
    rw [hx', lengthOf_of_spine hst hls' (by simp [maxArrayLength] at hm ⊢; omega), hlen, hvl]; simp

/-! ## The validated boundary -/

/-- **The validated checker** (I4, the checker's boundary): a derivation
is returned only for a valid arena and premises and goal scoped at the given
runtime slots. -/
def checkScoped (arena : AssertionArena) (sc : Scope) (premises : List Formula) (goal : Formula)
    (raw : RawDerivation) : Except String (Derivation arena premises goal) := do
  let ⟨_⟩ ← req (arena.check = true) "the arena is not valid"
  let ⟨_⟩ ← req ((goal :: premises).all (FormulaF.scoped arena sc) = true) "a formula reads a slot outside its scope"
  checkDerivation arena premises goal raw

/-- **A checked derivation is semantically valid** (I4, the common
consequence theorem for `checkDerivation`). -/
theorem checkDerivation_sound {arena : AssertionArena} (hv : arena.Valid) {Γ : List Formula} {goal : Formula}
    {raw : RawDerivation} {d : Derivation arena Γ goal} (_ : checkDerivation arena Γ goal raw = .ok d) :
    ∀ s, (∀ p ∈ Γ, Holds arena s p) → Holds arena s goal :=
  d.sound hv

/-- **The checker's acceptance is the semantic conclusion**: what
`checkScoped` returns needs no further premise. -/
theorem checkScoped_sound {arena : AssertionArena} {sc : Scope} {Γ : List Formula} {goal : Formula}
    {raw : RawDerivation} {d : Derivation arena Γ goal} (hc : checkScoped arena sc Γ goal raw = .ok d) :
    ∀ s, (∀ p ∈ Γ, Holds arena s p) → Holds arena s goal := by
  unfold checkScoped req at hc
  by_cases hv : arena.check = true
  · exact d.sound (AssertionArena.check_valid hv)
  · simp [hv, bind, Except.bind] at hc

end Verification.Parity
