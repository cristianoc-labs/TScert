module

public import Verification.Types.EquationCongruence

@[expose] public section

/-! Substitution traverses finite application syntax, never recursive rows.
An existing bound name is atomic; an application's changed arguments determine
its new owned binders when its equation is unfolded. -/
namespace Verification.EquationGraphs
open PositiveGraphs PositiveRules PositiveNormalization

-- Use the same equality-backed lookup as the generic instantiation checker.
local instance : BEq (Label sig) := instBEqOfDecidableEq

mutual
/-- Replace parameter names, recursing through captured application arguments.
The supplied map is consulted only for parameters, never for applications. -/
def Tree.substitute (σ : Label sig → List (Label sig)) (t : Tree)
    (valid : t.scoped sig 0 0 = true) : List (Label sig) :=
  match t with
  | .app h ts =>
    let scope := Scope.ofRaw h ts (Bool.and_eq_true_iff.mp valid).1 (Bool.and_eq_true_iff.mp valid).2
    let args := Args.substitute σ ts (Bool.and_eq_true_iff.mp valid).2
    [(Scope.mk scope.head args.1 (by
      rw [args.2]
      exact (Args.labels_length ts _).symm.trans scope.arity)).label]
  | .bound h ts i => σ ⟨.bound h ts i, valid⟩
  | .var o i k => σ ⟨.var o i k, valid⟩
  | .meet ps =>
    -- Intersection distributes over each part's substituted union.
    (choices (Types.substituteParts σ ps (Bool.and_eq_true_iff.mp valid).1)).map Label.meetOf
  | .argument i => False.elim (by simp [Tree.scoped] at valid)
  | .local i => False.elim (by simp [Tree.scoped] at valid)

/-- Each part of a meet substituted to a union. -/
def Types.substituteParts (σ : Label sig → List (Label sig)) (ts : Types)
    (valid : ts.scoped sig 0 0 = true) : List (List (Label sig)) :=
  match ts with
  | .nil => []
  | .cons t ts => Tree.substitute σ t (Bool.and_eq_true_iff.mp valid).1 ::
    Types.substituteParts σ ts (Bool.and_eq_true_iff.mp valid).2

def Types.substitute (σ : Label sig → List (Label sig)) (ts : Types)
    (valid : ts.scoped sig 0 0 = true) : List (Label sig) :=
  match ts with
  | .nil => []
  | .cons t ts => Tree.substitute σ t (Bool.and_eq_true_iff.mp valid).1 ++
    Types.substitute σ ts (Bool.and_eq_true_iff.mp valid).2

def Args.substitute (σ : Label sig → List (Label sig)) (ts : Args)
    (valid : ts.scoped sig 0 0 = true) :
    { args : List (List (Label sig)) // args.length = ts.toList.length } :=
  match ts with
  | .nil => ⟨[], rfl⟩
  | .cons t ts =>
    let tail := Args.substitute σ ts (Bool.and_eq_true_iff.mp valid).2
    ⟨Types.substitute σ t (Bool.and_eq_true_iff.mp valid).1 :: tail.1,
      congrArg Nat.succ tail.2⟩
end

def Label.substitute (σ : Label sig → List (Label sig)) (l : Label sig) : List (Label sig) :=
  Tree.substitute σ l.1 l.2

mutual
/-- Whether each meet within a tree is its canonical form (`canonMeet`):
substituting every parameter by itself then returns the tree
(`Tree.substitute_self`). -/
def Tree.canonical : Tree → Bool
  | .app _ args => args.canonical
  | .meet ps => decide (canonMeet ps.toList = .meet ps) && ps.canonical
  | .bound .. | .var .. | .argument _ | .local _ => true
def Types.canonical : Types → Bool
  | .nil => true
  | .cons t ts => t.canonical && ts.canonical
def Args.canonical : Args → Bool
  | .nil => true
  | .cons ts args => ts.canonical && args.canonical
end

theorem choices_singletons (xs : List α) : choices (xs.map fun x => [x]) = [xs] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [choices, ih]

theorem Types.labels_toList (ts : Types) (valid : ts.scoped sig 0 0 = true) :
    (ts.labels valid).map Subtype.val = ts.toList := by
  have h := congrArg Types.toList (Types.labels_val ts valid)
  rwa [Types.toList_ofList] at h

mutual
theorem Tree.substitute_self (σ : Label sig → List (Label sig)) (hσ : ∀ l, σ l = [l]) :
    ∀ (t : Tree) (valid : t.scoped sig 0 0 = true), t.canonical = true →
      Tree.substitute σ t valid = [⟨t, valid⟩]
  | .app h ts, valid, hc => by
    have ha := Args.substitute_self σ hσ ts (Bool.and_eq_true_iff.mp valid).2 (by simpa [Tree.canonical] using hc)
    simp only [Tree.substitute, List.cons.injEq, and_true]
    apply Subtype.ext
    simp only [Scope.label, Scope.rawArgs, ha]
    exact congrArg (Tree.app h) (Scope.ofRaw_args h ts (Bool.and_eq_true_iff.mp valid).1
      (Bool.and_eq_true_iff.mp valid).2)
  | .bound h ts i, valid, _ => hσ _
  | .var o i k, valid, _ => hσ _
  | .meet ps, valid, hc => by
    simp only [Tree.canonical, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hp := Types.substituteParts_self σ hσ ps (Bool.and_eq_true_iff.mp valid).1 hc.2
    simp only [Tree.substitute, hp, choices_singletons, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    apply Subtype.ext
    simp only [Label.meetOf, Types.labels_toList, hc.1]
  | .argument i, valid, _ => by simp [Tree.scoped] at valid
  | .local i, valid, _ => by simp [Tree.scoped] at valid
theorem Types.substituteParts_self (σ : Label sig → List (Label sig)) (hσ : ∀ l, σ l = [l]) :
    ∀ (ts : Types) (valid : ts.scoped sig 0 0 = true), ts.canonical = true →
      Types.substituteParts σ ts valid = (ts.labels valid).map fun l => [l]
  | .nil, _, _ => rfl
  | .cons t ts, valid, hc => by
    simp only [Types.canonical, Bool.and_eq_true] at hc
    simp only [Types.substituteParts, Types.labels, List.map_cons,
      Tree.substitute_self σ hσ t _ hc.1, Types.substituteParts_self σ hσ ts _ hc.2]
theorem Types.substitute_self (σ : Label sig → List (Label sig)) (hσ : ∀ l, σ l = [l]) :
    ∀ (ts : Types) (valid : ts.scoped sig 0 0 = true), ts.canonical = true →
      Types.substitute σ ts valid = ts.labels valid
  | .nil, _, _ => rfl
  | .cons t ts, valid, hc => by
    simp only [Types.canonical, Bool.and_eq_true] at hc
    simp only [Types.substitute, Types.labels, Tree.substitute_self σ hσ t _ hc.1,
      Types.substitute_self σ hσ ts _ hc.2, List.singleton_append]
theorem Args.substitute_self (σ : Label sig → List (Label sig)) (hσ : ∀ l, σ l = [l]) :
    ∀ (args : Args) (valid : args.scoped sig 0 0 = true), args.canonical = true →
      (Args.substitute σ args valid).1 = args.labels valid
  | .nil, _, _ => rfl
  | .cons ts args, valid, hc => by
    simp only [Args.canonical, Bool.and_eq_true] at hc
    simp only [Args.substitute, Args.labels, Types.substitute_self σ hσ ts _ hc.1,
      Args.substitute_self σ hσ args _ hc.2]
end

/-- Substituting every parameter by itself returns a label whose meets are
canonical. -/
theorem Label.substitute_self (σ : Label sig → List (Label sig)) (hσ : ∀ l, σ l = [l])
    (l : Label sig) (hc : l.1.canonical = true) : l.substitute σ = [l] :=
  Tree.substitute_self σ hσ l.1 l.2 hc

/-- A semantic parameter map is enough to justify the complete structural
substitution, because application congruence covers every recursive equation. -/
def Equations.ParameterImages (equations : Equations)
    (η θ : MixedAssignment (Label equations.signature))
    (σ : Label equations.signature → List (Label equations.signature)) : Prop :=
  ∀ p, equations.graph.params p = true →
    mixedMeaning equations.graph η [p] = mixedMeaning equations.graph θ (σ p)

private theorem mixed_append (G : NormalGraph ι) (η : MixedAssignment ι)
    (S T : List ι) (n : Nat) (W : WorldT n) (x : ParameterSpace.mixed.Carrier) :
    mixedMeaning G η (S ++ T) n W x ↔
      mixedMeaning G η S n W x ∨ mixedMeaning G η T n W x := by
  rw [mixedMeaning_union G η (S ++ T), mixedMeaning_union G η S, mixedMeaning_union G η T]
  simp only [List.mem_append, or_and_right, exists_or]

mutual
theorem Tree.substitute_meaning (equations : Equations)
    (η θ : MixedAssignment (Label equations.signature)) (σ)
    (images : equations.ParameterImages η θ σ)
    (t : Tree) (valid : t.scoped equations.signature 0 0 = true) :
    mixedMeaning equations.graph η [⟨t, valid⟩] =
      mixedMeaning equations.graph θ (Tree.substitute σ t valid) := by
  cases t with
  | bound h ts i =>
    apply images
    simp [NormalGraph.params, Equations.graph, NormalGraph.ofRowMap, Equations.row, Equations.baseRow, Label.view]
  | var o i k =>
    apply images
    simp [NormalGraph.params, Equations.graph, NormalGraph.ofRowMap, Equations.row, Equations.baseRow, Label.view]
  | argument i => simp [Tree.scoped] at valid
  | «local» i => simp [Tree.scoped] at valid
  | app h ts =>
    let a := Scope.ofRaw h ts (Bool.and_eq_true_iff.mp valid).1 (Bool.and_eq_true_iff.mp valid).2
    let args := Args.substitute σ ts (Bool.and_eq_true_iff.mp valid).2
    let b : Scope equations.signature := ⟨a.head, args.1, by
      rw [args.2]
      exact (Args.labels_length ts _).symm.trans a.arity⟩
    have eqargs := Args.substitute_meaning equations η θ σ images ts (Bool.and_eq_true_iff.mp valid).2
    have he := equations.application_congr a b η θ rfl
      ((Args.labels_length ts _).trans args.2.symm) eqargs
    have source : a.label = (⟨.app h ts, valid⟩ : Label equations.signature) := by
      apply Subtype.ext
      simp only [a, Scope.label, Scope.ofRaw_args]
      rfl
    rw [source] at he
    exact he
  | meet ps =>
    have hp := Types.substituteParts_meaning equations η θ σ images ps (Bool.and_eq_true_iff.mp valid).1
    funext n W x
    apply propext
    cases x with
    | inr vs =>
      exact iff_of_false (equations.meet_noArguments η ps valid)
        (equations.distribute_noArguments θ _)
    | inl v =>
      rw [mixedMeaning_single_value, equations.meet_denote]
      change _ ↔ mixedValues _ θ _ n W v
      simp only [Tree.substitute]
      rw [equations.distribute_values]
      refine and_congr_right fun _ => ⟨fun h A hA => ?_, fun h q hq => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
        have hl : i < (ps.labels (Bool.and_eq_true_iff.mp valid).1).length := by omega
        have he := congrFun (congrFun (congrFun (hp.2 i hl hi) n) W) (.inl v)
        change _ = mixedValues _ θ _ n W v at he
        rw [← he, mixedMeaning_single_value]
        exact h _ (List.getElem_mem hl)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
        have hj : i < (Types.substituteParts σ ps (Bool.and_eq_true_iff.mp valid).1).length := by omega
        have he := congrFun (congrFun (congrFun (hp.2 i hi hj) n) W) (.inl v)
        change _ = mixedValues _ θ _ n W v at he
        rw [← mixedMeaning_single_value, he]
        exact h _ (List.getElem_mem hj)

theorem Types.substituteParts_meaning (equations : Equations)
    (η θ : MixedAssignment (Label equations.signature)) (σ)
    (images : equations.ParameterImages η θ σ)
    (ts : Types) (valid : ts.scoped equations.signature 0 0 = true) :
    (ts.labels valid).length = (Types.substituteParts σ ts valid).length ∧
    ∀ i (ha : i < (ts.labels valid).length) (hb : i < (Types.substituteParts σ ts valid).length),
      mixedMeaning equations.graph η [(ts.labels valid)[i]] =
        mixedMeaning equations.graph θ (Types.substituteParts σ ts valid)[i] := by
  cases ts with
  | nil => exact ⟨rfl, fun i hi _ => by simp [Types.labels] at hi⟩
  | cons t ts =>
    have hh := Tree.substitute_meaning equations η θ σ images t (Bool.and_eq_true_iff.mp valid).1
    have ht := Types.substituteParts_meaning equations η θ σ images ts (Bool.and_eq_true_iff.mp valid).2
    refine ⟨by simp only [Types.labels, Types.substituteParts, List.length_cons, ht.1], ?_⟩
    intro i hi hj
    cases i with
    | zero => exact hh
    | succ i =>
      exact ht.2 i
        (by simpa only [Types.labels, List.length_cons, Nat.succ_lt_succ_iff] using hi)
        (by simpa only [Types.substituteParts, List.length_cons, Nat.succ_lt_succ_iff] using hj)

theorem Types.substitute_meaning (equations : Equations)
    (η θ : MixedAssignment (Label equations.signature)) (σ)
    (images : equations.ParameterImages η θ σ)
    (ts : Types) (valid : ts.scoped equations.signature 0 0 = true) :
    mixedMeaning equations.graph η (ts.labels valid) =
      mixedMeaning equations.graph θ (Types.substitute σ ts valid) := by
  cases ts with
  | nil =>
    funext n W x
    apply propext
    cases x <;> simp [Types.labels, Types.substitute, mixedMeaning, mixedParameters, graphArguments, Tower.setSem]
  | cons t ts =>
    have hh := Tree.substitute_meaning equations η θ σ images t (Bool.and_eq_true_iff.mp valid).1
    have ht := Types.substitute_meaning equations η θ σ images ts (Bool.and_eq_true_iff.mp valid).2
    funext n W x
    apply propext
    change mixedMeaning equations.graph η ([⟨t, _⟩] ++ ts.labels _) n W x ↔ _
    rw [mixed_append, Types.substitute, mixed_append, hh, ht]

theorem Args.substitute_meaning (equations : Equations)
    (η θ : MixedAssignment (Label equations.signature)) (σ)
    (images : equations.ParameterImages η θ σ)
    (ts : Args) (valid : ts.scoped equations.signature 0 0 = true) :
    ∀ i (ha : i < (ts.labels valid).length) (hb : i < (Args.substitute σ ts valid).1.length),
      mixedMeaning equations.graph η (ts.labels valid)[i] =
        mixedMeaning equations.graph θ (Args.substitute σ ts valid).1[i] := by
  cases ts with
  | nil => intro i hi; simp [Args.labels] at hi
  | cons t ts =>
    intro i hi hj
    cases i with
    | zero => exact Types.substitute_meaning equations η θ σ images t (Bool.and_eq_true_iff.mp valid).1
    | succ i =>
      exact Args.substitute_meaning equations η θ σ images ts (Bool.and_eq_true_iff.mp valid).2 i
        (by simpa only [Args.labels, List.length_cons, Nat.succ_lt_succ_iff] using hi)
        (by simpa only [Args.substitute, List.length_cons, Nat.succ_lt_succ_iff] using hj)
end

/-- Substitution's semantic equation, for values and argument packs together. -/
theorem Label.substitute_meaning (equations : Equations)
    (η θ : MixedAssignment (Label equations.signature)) (σ)
    (images : equations.ParameterImages η θ σ) (l : Label equations.signature) :
    mixedMeaning equations.graph η [l] = mixedMeaning equations.graph θ (l.substitute σ) :=
  Tree.substitute_meaning equations η θ σ images l.1 l.2

/-- A context leaves unmapped parameters unchanged. A mapped parameter is
replaced simultaneously, without substituting again inside its replacement. -/
def parameterReplacement (κ : Ctx (Label sig)) (p : Label sig) : List (Label sig) :=
  (κ.lookup p).getD [p]

/-- The existing kind check justifies parameter replacement at both semantic
components. This does not infer a new contract for an argument pack. -/
theorem Equations.assignment_parameterImages (equations : Equations)
    (η : MixedAssignment (Label equations.signature)) (bs) (θs)
    (hlen : θs.length = bs.length) (kinds : instKinds equations.graph bs θs = true) :
    equations.ParameterImages
      (assign η bs (θs.map fun U => ⟨mixedMeaning equations.graph η U,
        mixedMeaning_valid equations.graph η U⟩)) η (parameterReplacement (bs.zip θs)) := by
  intro p hp
  obtain ⟨kind, hk⟩ : ∃ kind, equations.graph.parameterKinds p = some kind := by
    simpa [NormalGraph.params, Option.isSome_iff_exists] using hp
  have hr := mixed_assignment_substitution equations.graph η bs θs hlen kinds [p]
  cases lookup : (bs.zip θs).lookup p with
  | some U =>
    simpa only [parameterReplacement, lookup, Option.getD_some] using
      mixed_parameter_image equations.graph (bs.zip θs) _ η p kind U hk lookup hr
  | none =>
    rw [mixedMeaning_parameter _ _ _ _ hk]
    simp only [parameterReplacement, lookup, Option.getD_none]
    rw [mixedMeaning_parameter _ _ _ _ hk]
    have he := hr p (by simp)
    rw [lookup] at he
    change selectParameter (equations.graph.parameterKinds p) _ =
      selectParameter (equations.graph.parameterKinds p) _ at he
    simpa only [hk] using he

/-- A finite instantiation witness names only the images used at a call.
Every image is checked against structural substitution of complete equations;
no traversal frontier or omitted recursive row is trusted. -/
def substitutionTableOk (tbl : InstTable (Label sig)) : Bool :=
  tbl.all fun (l, κ, image) => decide (l.substitute (parameterReplacement κ) = image)

/-- Equation witnesses discharge the same semantic obligation as finite closed
tables. This theorem alone does not add a new source/CLI acceptance path. -/
theorem Equations.substitutionTable_instanceImages (equations : Equations)
    (η : MixedAssignment (Label equations.signature)) (bs) (θs)
    (tbl : InstTable (Label equations.signature))
    (hlen : θs.length = bs.length) (kinds : instKinds equations.graph bs θs = true)
    (checked : substitutionTableOk tbl = true) :
    InstanceImages equations.graph η bs θs tbl := by
  have images := equations.assignment_parameterImages η bs θs hlen kinds
  intro S S' hS
  funext n W x
  apply propext
  rw [mixedMeaning_union, mixedMeaning_union]
  apply tyImg_iff hS
  intro l hl T hT
  have entry := of_decide_eq_true (List.all_eq_true.mp checked _ (entryImg_mem hT))
  have he := Label.substitute_meaning equations _ η _ images l
  rw [entry] at he
  rw [he]
  exact mixedMeaning_union equations.graph η T n W x

end Verification.EquationGraphs
