module

public import Verification.Semantics.Footprints.StringPostconditions

public import Verification.Programs.HeapExpressionRules
public import Verification.Semantics.Framing.ApartSupport
public import Verification.Programs.ExpressionEffects
public import Verification.Semantics.Calculus.IndexNumbers
public import Verification.Semantics.Footprints.ArithmeticRules
public import Verification.Semantics.Footprints.StepRelations
public import Verification.Semantics.Framing.SurvivalSeparation

@[expose] public section

/-! # Writes at a checked index

The index facts (`HeapKnowledge.IndexAtom`) and the write they admit
(EXPRESSION-TYPING.md, "Writes at a checked index"). A guard
`(k & m) !== k || k > xs.length`, `m` a mask whose `ToInt32` is a natural
below `2^31`, states them in four steps: the conjunction is an index
(`index-mask`), strict equality with an index is one where it answers `true`
(`index-equal`), the read of a spine's length a read link names is that
array's length (`length-observed`), and a comparison of an index with that
length bounds it on the answer giving `k ≤ length` (`bound-compare`). Each is
a layer of `Checker.ordinary` adding ats to the output its base step's
check gives. The write `x.[] := x.[]⟦k ↦ v⟧` on a homogeneous writable array
is safe where `bound(x, k)` holds (`setElem-bounded`): it lands on a present
element or appends, and leaves no hole. -/
namespace Verification.IndexWrites
variable {ε : Verification.HeapKnowledge.EntryState}
open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower
open HeapObservations HeapKnowledge ProgramCertificates
open PositiveCertificates (InstanceImageCheck)

variable {ι : Type}

/-! ## The runs the facts are read from -/

/-- A thrown value reaches no value: any postcondition holds of it. -/
theorem throw_post {Ξ T : Fam} {Q Q' : Post} {v : Tm} (hv : isVal v = true) :
    ∀ {n W h}, SafePost Ξ T Q n W h (.throw v) → SafePost Ξ T Q' n W h (.throw v) := by
  intro n W h hs
  cases n with
  | zero => assumption
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval, -, -⟩ | hr) | ⟨U, h', t', -, -, step, -, -⟩
    · simp [isVal] at hval
    · exact .inl (.inr hr)
    · cases step with
      | throwC s => exact absurd s (value_no_step hv)

/-- An operator on two values gives, where it returns, the value `binop`
gives, in the heap it started in. -/
theorem arith_run {Ξ T : Fam} {Q : Post} {op : Arith} {a b : Tm} (ha : isVal a = true) (hb : isVal b = true) :
    ∀ {n W h}, SafePost Ξ T Q n W h (.arith op a b) →
      SafePost Ξ T (fun h' u => Q h' u ∧ h' = h ∧ binop op a b = some u) n W h (.arith op a b) := by
  intro n W h hs
  cases n with
  | zero => assumption
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval, -, -⟩ | ⟨u, hr, -⟩) | ⟨U, h', t', hx, hu, step, hh, hs⟩
    · simp [isVal] at hval
    · cases hr with
      | arithC1 hr => exact absurd (raises_not_val hr) (by simp [ha])
      | arithC2 _ hr => exact absurd (raises_not_val hr) (by simp [hb])
    · refine .inr ⟨U, h', t', hx, hu, step, hh, ?_⟩
      cases step with
      | arithC1 s => exact absurd s (value_no_step ha)
      | arithC2 _ s => exact absurd s (value_no_step hb)
      | arithV hv =>
        cases n with
        | zero => assumption
        | succ m =>
          obtain ⟨hrf, hs⟩ := hs
          refine ⟨hrf, ?_⟩
          rcases hs with (⟨hval, ht, hq⟩ | ⟨u, hr, -⟩) | ⟨U', h'', t'', -, -, step', -, -⟩
          · exact .inl (.inl ⟨hval, ht, hq, rfl, hv⟩)
          · exact absurd (raises_not_val hr) (by simp [(binop_values hv).2.2])
          · exact absurd step' (value_no_step (binop_values hv).2.2)
      | arithThrow _ => exact throw_post rfl hs

/-- A spine's length gives, where it returns, the number of its entries, in
the heap it started in. -/
theorem len_run {Ξ T : Fam} {Q : Post} {ls : List (Option Nat)} :
    ∀ {n W h}, SafePost Ξ T Q n W h (.lenOf (.arr ls)) →
      SafePost Ξ T (fun h' u => Q h' u ∧ h' = h ∧ u = .num (bitsOfNat ls.length)) n W h (.lenOf (.arr ls)) := by
  intro n W h hs
  cases n with
  | zero => assumption
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval, -, -⟩ | ⟨u, hr, -⟩) | ⟨U, h', t', hx, hu, step, hh, hs⟩
    · simp [isVal] at hval
    · cases hr with
      | lenC hr => exact absurd (raises_not_val hr) (by simp [isVal])
    · refine .inr ⟨U, h', t', hx, hu, step, hh, ?_⟩
      cases step with
      | lenC s => exact absurd s (value_no_step rfl)
      | lenV =>
        cases n with
        | zero => assumption
        | succ m =>
          obtain ⟨hrf, hs⟩ := hs
          refine ⟨hrf, ?_⟩
          rcases hs with (⟨hval, ht, hq⟩ | ⟨u, hr, -⟩) | ⟨U', h'', t'', -, -, step', -, -⟩
          · exact .inl (.inl ⟨hval, ht, hq, rfl, rfl⟩)
          · exact absurd (raises_not_val hr) (by simp [isVal])
          · exact absurd step' (value_no_step rfl)

/-- A finite execution to a value determines its final heap and value. -/
theorem steps_run {Ξ T : Fam} {Q : Post} {h t h' v steps}
    (run : Steps steps h t h' v) (hv : isVal v = true) :
    ∀ {n W}, SafePost Ξ T Q n W h t →
      SafePost Ξ T (fun heap u => Q heap u ∧ heap = h' ∧ u = v) n W h t := by
  induction run with
  | refl =>
    intro n W hs
    cases n with
    | zero => assumption
    | succ n =>
      obtain ⟨hrf, hs⟩ := hs
      refine ⟨hrf, ?_⟩
      rcases hs with (⟨hv', ht, hq⟩ | hr) | ⟨_, _, _, _, _, step, _, _⟩
      · exact .inl (.inl ⟨hv', ht, hq, rfl, rfl⟩)
      · exact absurd hr (val_not_thrown hv)
      · exact False.elim (value_no_step hv step)
  | next step run ih =>
    intro n W hs
    cases n with
    | zero => assumption
    | succ n =>
      obtain ⟨hrf, hs⟩ := hs
      refine ⟨hrf, ?_⟩
      rcases hs with (⟨hv', _, _⟩ | hr) | ⟨U, h2, t2, hx, hu, step', hh, hs⟩
      · exact False.elim (value_no_step hv' step)
      · exact absurd step hr.no_step
      · obtain ⟨rfl, rfl⟩ := Step_det step step'
        exact .inr ⟨U, _, _, hx, hu, step', hh, ih hv hs⟩

/-- Slot actuals of a fixed call; the context bounds establish values. -/
def appendSlots (n : Nat) : List Tm → Bool
  | [] => true
  | .var i :: ts => decide (i < n) && appendSlots n ts
  | _ => false

theorem appendSlots_values {n : Nat} {ρ : Env}
    (hv : ∀ i, i < n → isVal (ρ i) = true) {args : List Tm}
    (hs : appendSlots n args = true) :
    ∀ a ∈ instantiateArgs 0 ρ args, isVal a = true := by
  induction args with
  | nil => simp [instantiateArgs]
  | cons t args ih =>
    cases t <;> simp only [appendSlots, Bool.false_eq_true] at hs
    all_goals try contradiction
    case var i =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      intro a ha
      simp only [instantiateArgs, instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hv i hs.1
      · exact ih hs.2 a ha


/-- Array literals with value slots have exactly their number of elements. -/
def literalArrayAtoms (n : Nat) (t : Tm) : List IndexAtom :=
  match t with
  | .letE (.arrLit es) (.makeAt .absent [s, p] [.var 0, .var proto]) =>
    if s == arraySpineKey && p == CallArguments.protoField && decide (proto < n + 1) &&
        appendSlots n es && decide (es.length ≤ maxArrayLength) then
      [{ fact := .linear (.le [(.length 0, 1)] es.length) },
       { fact := .linear (.le [(.length 0, -1)] (-(es.length : Int))) }]
    else []
  | _ => []

theorem literalArrayAtoms_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {Ξ T : Fam} {Q : Post} {ρ n W h t k}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) (hh : HeapOk n W h) (hs : SafePost Ξ T Q n W h (instantiate 0 ρ t)) :
    SafePost Ξ T (fun h' u => Q h' u ∧ IndexHolds ε (literalArrayAtoms Γ.length t) (push u ρ) h' ∧
      (if (literalArrayAtoms Γ.length t).isEmpty then True else
        HeapSeparation.Holds (HeapSeparation.allocate k.separation Γ.length
          (HeapExpressionRules.contractFields G Γ)) (push u ρ) ∧
        IndexHolds ε (shiftIndices k.indices) (push u ρ) h'))
      n W h (instantiate 0 ρ t) := by
  unfold literalArrayAtoms
  split
  · rename_i es s p proto
    split
    · rename_i hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hproto⟩, hes⟩, hmax⟩ := hp
      let vs := es.map (instantiate 0 ρ)
      have hvs : ∀ v ∈ vs, isVal v = true := by
        simpa only [vs, instantiateArgs_eq_map] using appendSlots_values
          (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1) hes
      have hlen : vs.length = es.length := by simp [vs]
      let spine := Tm.arr (elemSlots h.length vs.length)
      let heap := h ++ vs
      have hspine : isVal spine = true := rfl
      have run : Steps 3 h (instantiate 0 ρ (.letE (.arrLit es)
          (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, .var proto])))
          (heap ++ [spine, (push spine ρ) proto] ++ [.nul])
          (.objAt (slots heap.length [arraySpineKey, CallArguments.protoField]) .absent (heap.length + 2)) := by
        simp only [instantiate, instantiateArgs_eq_map, List.map_cons, List.map_nil]
        apply Steps.next (Step.letC (Step.arrAlloc hvs (by omega)))
        apply Steps.next (Step.letV hspine)
        have hb := instantiate_beta ρ he.1 spine
          (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, .var proto]) 0
        simp only [instantiate, instantiateArgs_eq_map, List.map_cons, List.map_nil] at hb
        rw [hb]
        simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero]
        apply Steps.next (Step.makeFields ?_ rfl) Steps.refl
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hspine
        · cases proto with
          | zero => exact hspine
          | succ i => exact (meaning_value (he.2 i _ (List.getElem?_eq_getElem (by omega)))).1
      refine weaken (fun heap' u hq => ?_) (steps_run run rfl hs)
      obtain ⟨hq, rfl, rfl⟩ := hq
      refine ⟨hq, ?_, ?_⟩
      · have hl : termValue ε (push (.objAt (slots heap.length [arraySpineKey, CallArguments.protoField]) .absent (heap.length + 2)) ρ)
            (heap ++ [spine, (push spine ρ) proto] ++ [.nul]) (.length 0) = some (es.length : Int) := by
          simp [termValue_length, push, lengthOf, Footprints.spineOf, Footprints.fieldsOf, slots,
            spine, elemSlots, hlen, hmax, arraySpineKey, CallArguments.protoField]
        simp only [termValue_length, List.append_assoc, List.cons_append, List.nil_append] at hl
        intro a ha _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;>
          simp [IndexFact.HoldsAt, Linear.Fact.vars, Linear.Fact.Holds, Linear.Form.eval, termValuation, hl]
      · refine ⟨HeapSeparation.allocate_holds hk.2.2.2.1
          (HeapExpressionRules.fresh_apart_from he hh (by simp [heap])), ?_⟩
        -- The allocation's effect is empty: the tolerant frame at `all`.
        have hkx : Holds k ε ρ (heap ++ [spine, (push spine ρ) proto] ++ [.nul]) := by
          refine Footprints.knowledge_frame_empty hk (Footprints.Closed.holds_empty.mpr ?_)
          simp only [heap, List.append_assoc]; exact List.prefix_append _ _
        exact (shift_holds hkx).2.2.2.2.2
    · exact weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _, trivial⟩) hs
  · exact weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _, trivial⟩) hs

/-- A string's length gives, where it returns, its count of UTF-16 code
units, at most `maxStringLength`, in the heap it started in: a longer model
string throws (`Step.lenStrThrow`). -/
theorem len_str_run {Ξ T : Fam} {Q : Post} {str : String} :
    ∀ {n W h}, SafePost Ξ T Q n W h (.lenOf (.str str)) →
      SafePost Ξ T (fun h' u => Q h' u ∧ h' = h ∧ u = .num (bitsOfNat (utf16Units str).length) ∧
        (utf16Units str).length ≤ maxStringLength) n W h (.lenOf (.str str)) := by
  intro n W h hs
  cases n with
  | zero => assumption
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval, -, -⟩ | ⟨u, hr, -⟩) | ⟨U, h', t', hx, hu, step, hh, hs⟩
    · simp [isVal] at hval
    · cases hr with
      | lenC hr => exact absurd (raises_not_val hr) (by simp [isVal])
    · refine .inr ⟨U, h', t', hx, hu, step, hh, ?_⟩
      cases step with
      | lenC s => exact absurd s (value_no_step rfl)
      | lenStr hl =>
        cases n with
        | zero => assumption
        | succ m =>
          obtain ⟨hrf, hs⟩ := hs
          refine ⟨hrf, ?_⟩
          rcases hs with (⟨hval, ht, hq⟩ | ⟨u, hr, -⟩) | ⟨U', h'', t'', -, -, step', -, -⟩
          · exact .inl (.inl ⟨hval, ht, hq, rfl, rfl, hl⟩)
          · exact absurd (raises_not_val hr) (by simp [isVal])
          · exact absurd step' (value_no_step rfl)
      | lenStrThrow _ => exact throw_post rfl hs

/-! ## What the knowledge states of a slot -/

/-- Whether an unconditional at states that a slot of `a`'s class holds an index. -/
def indexed (k : Knowledge) (a : Nat) : Bool :=
  k.indices.any fun atom => atom.cond.isNone && match atom.fact with
    | .index i => (HeapLinks.aliases k.links a).contains i
    | _ => false

theorem indexed_sound {k : Knowledge} {a : Nat} {ρ h} (hc : indexed k a = true) (hk : Holds k ε ρ h) :
    ∃ b i, ρ a = .num b ∧ indexOfBits b = some i := by
  obtain ⟨atom, ha, hm⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
  obtain ⟨hnone, hf⟩ := hm
  have hat := hk.2.2.2.2.2 atom ha fun b hb => by rw [hnone] at hb; cases hb
  cases hfact : atom.fact with
  | index i =>
    rw [hfact] at hf hat
    simp only [List.contains_iff_mem] at hf
    rw [← HeapLinks.aliases_eq hk.2.2.1 hf]
    exact hat
  | length _ _ => rw [hfact] at hf; cases hf
  | bound _ _ _ => rw [hfact] at hf; cases hf
  | int _ => rw [hfact] at hf; cases hf
  | linear _ => rw [hfact] at hf; cases hf
  | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => rw [hfact] at hf; cases hf

/-- The arrays whose spine's length a slot of `n`'s class holds, by unconditional ats. -/
def lengthsOf (k : Knowledge) (n : Nat) : List Nat :=
  k.indices.filterMap fun atom => if atom.cond.isNone then
    match atom.fact with
    | .length x n' => if (HeapLinks.aliases k.links n).contains n' then some x else none
    | _ => none
  else none

theorem lengthsOf_sound {k : Knowledge} {n x : Nat} {ρ h} (hx : x ∈ lengthsOf k n) (hk : Holds k ε ρ h) :
    ∃ s ls, Footprints.spineOf (ρ x) = some s ∧ h[s]? = some (.arr ls) ∧ ρ n = .num (bitsOfNat ls.length) ∧
      ls.length ≤ maxArrayLength := by
  obtain ⟨atom, ha, hm⟩ := List.mem_filterMap.mp hx
  split at hm
  · rename_i hnone
    have hat := hk.2.2.2.2.2 atom ha fun b hb => by
      rw [Option.isNone_iff_eq_none.mp hnone] at hb; cases hb
    cases hfact : atom.fact with
    | length x' n' =>
      rw [hfact] at hm hat
      simp only at hm
      split at hm
      · rename_i hal
        cases hm
        simp only [List.contains_iff_mem] at hal
        rw [← HeapLinks.aliases_eq hk.2.2.1 hal]
        exact hat
      · cases hm
    | index _ => rw [hfact] at hm; cases hm
    | bound _ _ _ => rw [hfact] at hm; cases hm
    | int _ => rw [hfact] at hm; cases hm
    | linear _ => rw [hfact] at hm; cases hm
    | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => rw [hfact] at hm; cases hm
  · cases hm

/-- The arrays a slot of `s`'s class was read from as their spine: read links
at the spine field. -/
def spineReaders (k : Knowledge) (s : Nat) : List Nat :=
  k.links.filterMap fun g => if !g.alias && !g.optional && g.field == arraySpineKey &&
    (HeapLinks.aliases k.links s).contains g.value then some g.cell else none

theorem spineReaders_sound {k : Knowledge} {s x : Nat} {ρ h} (hx : x ∈ spineReaders k s) (hk : Holds k ε ρ h) :
    ∃ l, Footprints.spineOf (ρ x) = some l ∧ h[l]? = some (ρ s) := by
  obtain ⟨g, hg, hm⟩ := List.mem_filterMap.mp hx
  split at hm
  · rename_i hc
    cases hm
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨⟨⟨hal, hopt⟩, hfld⟩, hval⟩ := hc
    have hl := hk.2.2.1 g hg
    simp only [hal, hopt, Bool.false_eq_true, ite_false] at hl
    obtain ⟨flds, c, oid, l, hcell, hf, hl⟩ := hl
    refine ⟨l, ?_, ?_⟩
    · rw [hcell]; simp only [Footprints.spineOf, Footprints.fieldsOf]; rw [← hfld]; exact hf
    · rw [hl, HeapLinks.aliases_eq hk.2.2.1 hval]
  · cases hm

/-- Whether every value a slot may hold, by its type and the knowledge, is a
number whose `ToInt32` is a natural below `2^31`: one of finitely many such
number literals and nothing else. -/
def maskSlot [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) (m : Nat) : Bool :=
  match HeapExpressionRules.valuesAt G Γ k m with
  | some V => match V.num with
    | .these bs => ({ V with num := .none } == ValueSets.ValueSet.bot) &&
        bs.all fun b => decide (0 ≤ toInt32 b) && decide (toInt32 b < 2 ^ 31)
    | .allBut _ => false
  | none => false

theorem maskSlot_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {m : Nat} {ρ n W h}
    (hc : maskSlot G Γ k m = true) (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) :
    ∃ (b : UInt64) (M : Nat), ρ m = .num b ∧ toInt32 b = (M : Int) ∧ M < 2 ^ 31 := by
  unfold maskSlot at hc
  split at hc
  · rename_i V hV
    have hmem := HeapExpressionRules.valuesAt_sound hV he hk
    split at hc
    · rename_i bs hbs
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hbot, hall⟩ := hc
      cases hv : ρ m with
      | num b =>
        rw [hv] at hmem
        simp only [ValueSets.ValueSet.mem, hbs, ValueSets.Lit.mem, List.contains_iff_mem] at hmem
        obtain ⟨h0, h1⟩ := hall b hmem
        exact ⟨b, (toInt32 b).toNat, rfl, by omega, by omega⟩
      | _ =>
        all_goals
          rw [hv] at hmem
          have h1 := congrArg ValueSets.ValueSet.nul hbot
          have h2 := congrArg ValueSets.ValueSet.undef hbot
          have h3 := congrArg ValueSets.ValueSet.tru hbot
          have h4 := congrArg ValueSets.ValueSet.fls hbot
          have h5 := congrArg ValueSets.ValueSet.sym hbot
          have h6 := congrArg ValueSets.ValueSet.arr hbot
          have h7 := congrArg ValueSets.ValueSet.str hbot
          have h8 := congrArg ValueSets.ValueSet.big hbot
          have h9 := congrArg ValueSets.ValueSet.obj hbot
          simp only [ValueSets.ValueSet.bot] at h1 h2 h3 h4 h5 h6 h7 h8 h9
          simp [ValueSets.ValueSet.mem, h1, h2, h3, h4, h5, h6, h7, h8, h9, ValueSets.Lit.mem, ValueSets.Lit.none,
            ValueSets.Obj.mem] at hmem
    · cases hc
  · cases hc

/-- Whether a slot's type is a spine: one list contract. -/
def spineSlot (G : NormalGraph ι) (Γ : List (Ty ι)) (s : Nat) : Bool :=
  match Γ[s]? with
  | some S => match expand G S with
    | [.list _ []] => true
    | _ => false
  | none => false

theorem spineSlot_sound {G : NormalGraph ι} {Γ : List (Ty ι)} {s : Nat} {ρ n W}
    (hc : spineSlot G Γ s = true) (he : EnvOk G Γ ρ n W) : ∃ ls, ρ s = .arr ls ∧ ls.length ≤ maxArrayLength := by
  unfold spineSlot at hc
  split at hc
  · rename_i S hS
    split at hc
    · rename_i T hT
      obtain ⟨ls, hls, -, -, hmax, -⟩ := ((represents_raw (c := .list T []) hT n W (ρ s)) (he.2 s S hS)).1
      exact ⟨ls, hls, hmax⟩
    · cases hc
  · cases hc

/-- Whether slot `s` holds a string: its type answers the string test. -/
def stringSlot (G : NormalGraph ι) (Γ : List (Ty ι)) (s : Nat) : Bool :=
  match Γ[s]? with
  | some S => G.plainTy S && (expand G S).all fun c => tagClause .isStr c == some true
  | none => false

/-- Whether a clause holds safe integers alone: the clause `int`, or a
numeric literal or tag set each of whose numbers decodes as a safe integer
(the inclusions of a clause in `int`, `PositiveRules.CoversWith`). -/
def intClause {α : Type} : Clause α → Bool
  | .int => true
  | .numLit b => (SafeIntegers.safeIntOfBits b).isSome
  | .numIn S => S.all fun b => (SafeIntegers.safeIntOfBits b).isSome
  | _ => false

/-- What a slot's type states of its value as an integer: where the type is
plain and each of its clauses holds safe integers alone (`intClause`), that
the value is a safe integer (`some _`), and, where the type is one literal,
the integer it is (`some (some i)`). -/
def typeInt (G : NormalGraph ι) (Γ : List (Ty ι)) (a : Nat) : Option (Option Int) :=
  match Γ[a]? with
  | some S => if G.plainTy S then
      if (expand G S).all intClause then some (match expand G S with
        | [.numLit b] => SafeIntegers.safeIntOfBits b
        | _ => none) else none
    else none
  | none => none

theorem intClause_sound {G : NormalGraph ι} {c : Clause (List ι)} {n W v}
    (hc : intClause c = true) (hv : clauseSem G c n W v) :
    ∃ b, v = .num b ∧ (SafeIntegers.safeIntOfBits b).isSome := by
  replace hv := hv.1
  cases c <;> simp only [intClause, reduceCtorEq] at hc
  case numLit b => exact ⟨b, by simpa [semWithArgsWith] using hv, hc⟩
  case numIn S =>
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ S, v = .num b := by simpa [semWithArgsWith] using hv
    exact ⟨b, rfl, List.all_eq_true.mp hc b hb⟩
  case int =>
    obtain ⟨b, rfl, hb⟩ : ∃ b, v = .num b ∧ SafeIntegers.safeIntOfBits b ≠ none := by
      simpa [semWithArgsWith, PositiveNormalization.intT] using hv
    exact ⟨b, rfl, Option.isSome_iff_ne_none.mpr hb⟩

/-- **A slot's type states its value a safe integer**, and, at one literal,
that integer. -/
theorem typeInt_sound {G : NormalGraph ι} {Γ : List (Ty ι)} {a : Nat} {r : Option Int} {ρ n W}
    (hc : typeInt G Γ a = some r) (he : EnvOk G Γ ρ n W) :
    (intValue (ρ a)).isSome ∧ ∀ i, r = some i → ∃ b, ρ a = .num b ∧ SafeIntegers.SafeInt b i := by
  unfold typeInt at hc
  split at hc
  · rename_i S hS
    split at hc
    · rename_i hp
      split at hc
      · rename_i hall
        cases hc
        have hm := (expand_sem G S hp n W (ρ a)).mp (he.2 a S hS)
        obtain ⟨c, hcm, hsem⟩ := hm
        obtain ⟨b, hb, hi⟩ := intClause_sound (List.all_eq_true.mp hall c hcm) hsem
        refine ⟨by simp [hb, intValue, hi], fun i hr => ?_⟩
        split at hr
        · rename_i b' hx
          rw [hx] at hcm
          simp only [List.mem_singleton] at hcm
          subst hcm
          exact ⟨b', by simpa [clauseSem, rowSem, semWithArgsWith] using hsem.1, SafeIntegers.safeIntOfBits_sound hr⟩
        · cases hr
      · cases hc
    · cases hc
  · cases hc

/-- Whether a clause holds bounded-length string literals alone: a string literal
or tag set each of whose strings has UTF-16 length at most `maxStringLength`. -/
def strLitClause {α : Type} : Clause α → Bool
  | .strLit s => decide ((utf16Units s).length ≤ maxStringLength)
  | .strIn ss => ss.all fun s => decide ((utf16Units s).length ≤ maxStringLength)
  | _ => false

/-- Whether a string-literal clause excludes the empty string `""`. -/
def nonEmptyStrClause {α : Type} : Clause α → Bool
  | .strLit s => s != ""
  | .strIn ss => ss.all (· != "")
  | _ => false

/-- What a slot's type states of its string's UTF-16 length: where the type is
plain and each of its clauses holds bounded-length string literals alone
(`strLitClause`), its exact length at a single literal (`some (some L)`), or at
a union of non-empty literals that its length is at least `1` (`some none`). -/
@[nospecialize] def typeStrLen (G : NormalGraph ι) (Γ : List (Ty ι)) (a : Nat) : Option (Option Int) :=
  match Γ[a]? with
  | some S =>
    if G.plainTy S then
      let cs := expand G S
      if cs.all strLitClause then
        match cs with
        | [.strLit s] => some (some ((utf16Units s).length : Int))
        | _ => if cs.all nonEmptyStrClause then some none else none
      else none
    else none
  | none => none

theorem strLitClause_sound {G : NormalGraph ι} {c : Clause (List ι)} {n W v}
    (hc : strLitClause c = true) (hv : clauseSem G c n W v) :
    ∃ s, v = .str s ∧ (utf16Units s).length ≤ maxStringLength := by
  replace hv := hv.1
  cases c <;> simp only [strLitClause, reduceCtorEq] at hc
  case strLit s =>
    exact ⟨s, by simpa [semWithArgsWith] using hv, of_decide_eq_true hc⟩
  case strIn ss =>
    obtain ⟨s, hs, rfl⟩ : ∃ s ∈ ss, v = .str s := by simpa [semWithArgsWith] using hv
    exact ⟨s, rfl, of_decide_eq_true (List.all_eq_true.mp hc s hs)⟩

theorem nonEmptyStrClause_sound {G : NormalGraph ι} {c : Clause (List ι)} {n W s}
    (hc : nonEmptyStrClause c = true) (hv : clauseSem G c n W (.str s)) : s ≠ "" := by
  replace hv := hv.1
  cases c <;> simp only [nonEmptyStrClause, reduceCtorEq] at hc
  case strLit t =>
    have hst : s = t := by simpa [semWithArgsWith] using hv
    subst hst; exact bne_iff_ne.mp hc
  case strIn ss =>
    obtain ⟨t, ht, hst⟩ : ∃ t ∈ ss, Tm.str s = .str t := by simpa [semWithArgsWith] using hv
    cases hst; exact bne_iff_ne.mp (List.all_eq_true.mp hc s ht)

/-- **A slot's type states its string's UTF-16 length**: exact at a single
string literal, and at least `1` at a union of non-empty string literals. -/
theorem typeStrLen_sound {G : NormalGraph ι} {Γ : List (Ty ι)} {a : Nat} {r : Option Int} {ρ n W}
    (hc : typeStrLen G Γ a = some r) (he : EnvOk G Γ ρ n W) :
    ∃ s, ρ a = .str s ∧ (utf16Units s).length ≤ maxStringLength ∧
      match r with
      | some L => ((utf16Units s).length : Int) = L
      | none => 1 ≤ (utf16Units s).length := by
  unfold typeStrLen at hc
  split at hc
  · rename_i S hS
    split at hc
    · rename_i hp
      dsimp only at hc
      split at hc
      · rename_i hall
        have hm := (expand_sem G S hp n W (ρ a)).mp (he.2 a S hS)
        obtain ⟨c, hcm, hsem⟩ := hm
        obtain ⟨s, hs, hmax⟩ := strLitClause_sound (List.all_eq_true.mp hall c hcm) hsem
        split at hc
        · rename_i s0 hx
          cases hc
          rw [hx] at hcm
          simp only [List.mem_singleton] at hcm
          subst hcm
          have hseq : s = s0 := by
            have := hsem.1
            rw [hs] at this
            simpa [semWithArgsWith] using this
          subst hseq
          exact ⟨s, hs, hmax, rfl⟩
        · split at hc
          · rename_i hne
            cases hc
            have hne' := nonEmptyStrClause_sound (List.all_eq_true.mp hne c hcm) (hs ▸ hsem)
            exact ⟨s, hs, hmax, utf16Units_length_pos hne'⟩
          · cases hc
      · cases hc
    · cases hc
  · cases hc

theorem stringSlot_sound {G : NormalGraph ι} {Γ : List (Ty ι)} {s : Nat} {ρ n W}
    (hc : stringSlot G Γ s = true) (he : EnvOk G Γ ρ n W) : ∃ str, ρ s = .str str := by
  unfold stringSlot at hc
  split at hc
  · rename_i S hS
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
    have hstr := answers_sound (q := true) ⟨hc.1, hc.2⟩ (he.2 s S hS)
    cases hv : ρ s <;> simp [hv, tagHolds] at hstr
    exact ⟨_, rfl⟩
  · cases hc

/-! ## The atoms a step states -/

/-- The answer of `op` on which an index on the left (`left`) or on the right
is at most the other operand (`IndexNumbers.boundAnswer`). -/
def boundAnswerOf (op : Arith) (left : Bool) : Option Bool :=
  if IndexNumbers.boundAnswer op left true then some true
  else if IndexNumbers.boundAnswer op left false then some false else none

theorem boundAnswerOf_sound {op : Arith} {left q : Bool} (h : boundAnswerOf op left = some q) :
    IndexNumbers.boundAnswer op left q = true := by
  unfold boundAnswerOf at h
  split at h
  · cases h; assumption
  · split at h
    · cases h; assumption
    · cases h

/-- The index atoms a step on slots states of its result, slot `0`, every
other slot one higher: the length of a spine a read link names
(`length-observed`), an index from a conjunction with a mask (`index-mask`),
an index equal to one (`index-equal`, where the equality answers `true`),
and an index bounded by a length (`bound-compare`, on the answer giving it). -/
def stepAtoms [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Tm → List IndexAtom
  | .lenOf (.var s) =>
    if spineSlot G Γ s then (spineReaders k s).map fun x => ⟨.length (x + 1) 0, none, false⟩ else []
  | .arith op (.var a) (.var b) =>
    if a < Γ.length ∧ b < Γ.length then
      match op with
      | .bitAnd => if maskSlot G Γ k a || maskSlot G Γ k b then [⟨.index 0, none, false⟩] else []
      | .eq =>
        (if indexed k a then [⟨.index (b + 1), some 0, false⟩] else []) ++
        (if indexed k b then [⟨.index (a + 1), some 0, false⟩] else [])
      | op =>
        (match boundAnswerOf op true with
         | some q => if indexed k a then (lengthsOf k b).map fun x =>
             ⟨.bound (x + 1) (a + 1) (IndexNumbers.strictBoundAnswer op true q), some 0, !q⟩ else []
         | none => []) ++
        (match boundAnswerOf op false with
         | some q => if indexed k b then (lengthsOf k a).map fun x =>
             ⟨.bound (x + 1) (b + 1) (IndexNumbers.strictBoundAnswer op false q), some 0, !q⟩ else []
         | none => [])
    else []
  | _ => []

theorem binop_bitAnd {a b u : Tm} (h : binop .bitAnd a b = some u) :
    ∃ x y, a = .num x ∧ b = .num y ∧ u = .num (arithBits .bitAnd x y) := by
  unfold binop at h
  simp only [reduceCtorEq, ite_false, Arith.relational, Bool.false_eq_true] at h
  split at h <;> simp_all [bigintArith] <;> exact absurd h.1 (by decide)

theorem binop_relational {op : Arith} {x y : UInt64} {u : Tm} (hop : op.relational = true)
    (h : binop op (.num x) (.num y) = some u) : u = boolVal (relationHolds op (doubleOrder x y)) := by
  unfold binop at h
  have hne : op ≠ .eq := by rintro rfl; simp [Arith.relational] at hop
  have hnl : op ≠ .looseEq := by rintro rfl; simp [Arith.relational] at hop
  simp only [hne, hnl, ite_false, hop, ite_true, relationalValue, relNumeric, Option.bind_some,
    numericRelation, Option.some.injEq] at h
  exact h.symm

theorem truthy_boolVal {r q : Bool} (h : tagHolds .truthy (boolVal r) = q) : r = q := by
  cases r <;> cases q <;> simp_all [boolVal, tagHolds]

theorem stepAtoms_shape [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {t : Tm}
    (h : stepAtoms G Γ k t ≠ []) :
    (∃ s, t = .lenOf (.var s)) ∨ (∃ op a b, t = .arith op (.var a) (.var b)) := by
  unfold stepAtoms at h
  split at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩
  · exact absurd rfl h

theorem stepAtoms_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {t : Tm}
    {Ξ T : Fam} {Q : Post} {ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) (hs : SafePost Ξ T Q n W h (instantiate 0 ρ t)) :
    SafePost Ξ T (fun h' u => Q h' u ∧ IndexHolds ε (stepAtoms G Γ k t) (push u ρ) h') n W h
      (instantiate 0 ρ t) := by
  have hval : ∀ i, i < Γ.length → isVal (ρ i) = true := fun i hi =>
    (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1
  by_cases hnil : stepAtoms G Γ k t = []
  · rw [hnil]; exact weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _⟩) hs
  rcases stepAtoms_shape hnil with ⟨s, rfl⟩ | ⟨op, a, b, rfl⟩
  · -- `length-observed`
    simp only [stepAtoms]
    split
    · rename_i hst
      obtain ⟨ls, hls, hmax⟩ := spineSlot_sound hst he
      simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hls] at hs ⊢
      refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (len_run hs)
      obtain ⟨-, rfl, rfl⟩ := hq
      intro atom ha _
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨l, hl, hh⟩ := spineReaders_sound hx hk
      exact ⟨l, ls, hl, by rw [hh, hls], rfl, hmax⟩
    · exact weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _⟩) hs
  · simp only [stepAtoms]
    split
    · rename_i hab
      have ha := hval a hab.1
      have hb := hval b hab.2
      simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hs ⊢
      refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (arith_run ha hb hs)
      obtain ⟨-, rfl, hu⟩ := hq
      split
      · -- `index-mask`
        split
        · rename_i hm
          intro atom hat _
          simp only [List.mem_singleton] at hat
          subst hat
          obtain ⟨x, y, hx, hy, rfl⟩ := binop_bitAnd hu
          rcases Bool.or_eq_true_iff.mp hm with hm | hm
          · obtain ⟨b', M, hb', hM, hlt⟩ := maskSlot_sound hm he hk
            rw [hx] at hb'; cases hb'
            obtain ⟨r, hr⟩ := IndexNumbers.mask_bitAnd_index y hM hlt
            exact ⟨_, r, rfl, hr⟩
          · obtain ⟨b', M, hb', hM, hlt⟩ := maskSlot_sound hm he hk
            rw [hy] at hb'; cases hb'
            obtain ⟨r, hr⟩ := IndexNumbers.bitAnd_index x hM hlt
            exact ⟨_, r, rfl, hr⟩
        · exact indexHolds_nil _ _
      · -- `index-equal`
        intro atom hat hcond
        have hc := hcond 0
        simp only [binop, ite_true, Option.map_eq_some_iff] at hu
        obtain ⟨r, hr, rfl⟩ := hu
        rcases List.mem_append.mp hat with hat | hat
        · split at hat
          · rename_i hi
            simp only [List.mem_singleton] at hat
            subst hat
            have hr' : r = true := truthy_boolVal (hc rfl)
            subst hr'
            obtain ⟨x, i, hx, hix⟩ := indexed_sound hi hk
            rw [hx] at hr
            obtain ⟨y, hy, hiy⟩ := IndexNumbers.strictEquals_index hr hix
            exact ⟨y, i, by simpa [push] using hy, hiy⟩
          · cases hat
        · split at hat
          · rename_i hi
            simp only [List.mem_singleton] at hat
            subst hat
            have hr' : r = true := truthy_boolVal (hc rfl)
            subst hr'
            obtain ⟨x, i, hx, hix⟩ := indexed_sound hi hk
            rw [hx] at hr
            obtain ⟨y, hy, hiy⟩ := IndexNumbers.strictEquals_index_swap hr hix
            exact ⟨y, i, by simpa [push] using hy, hiy⟩
          · cases hat
      · -- `bound-compare`
        intro atom hat hcond
        have hc := hcond 0
        rcases List.mem_append.mp hat with hat | hat
        · split at hat
          · rename_i q hq
            split at hat
            · rename_i hi
              obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hat
              have hrel : op.relational = true := by
                have := boundAnswerOf_sound hq
                cases op <;> cases q <;> simp [IndexNumbers.boundAnswer, Arith.relational] at this ⊢
              obtain ⟨x, i, hx, hix⟩ := indexed_sound hi hk
              obtain ⟨s, ls, hs', hls, hb', -⟩ := lengthsOf_sound hx' hk
              rw [hx, hb'] at hu
              have hu' := binop_relational hrel hu
              have hcq := hc rfl
              simp only [push, hu', Bool.not_not] at hcq
              have hle : i + (if IndexNumbers.strictBoundAnswer op true q then 1 else 0) ≤ ls.length := by
                cases hst : IndexNumbers.strictBoundAnswer op true q
                · exact IndexNumbers.le_of_relation hix (boundAnswerOf_sound hq) (truthy_boolVal hcq)
                · exact IndexNumbers.lt_of_relation hix hst (truthy_boolVal hcq)
              exact ⟨s, ls, x, i, by simpa [push] using hs', hls, by simpa [push] using hx, hix, hle⟩
            · cases hat
          · cases hat
        · split at hat
          · rename_i q hq
            split at hat
            · rename_i hi
              obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hat
              have hrel : op.relational = true := by
                have := boundAnswerOf_sound hq
                cases op <;> cases q <;> simp [IndexNumbers.boundAnswer, Arith.relational] at this ⊢
              obtain ⟨x, i, hx, hix⟩ := indexed_sound hi hk
              obtain ⟨s, ls, hs', hls, hb', -⟩ := lengthsOf_sound hx' hk
              rw [hx, hb'] at hu
              have hu' := binop_relational hrel hu
              have hcq := hc rfl
              simp only [push, hu', Bool.not_not] at hcq
              have hle : i + (if IndexNumbers.strictBoundAnswer op false q then 1 else 0) ≤ ls.length := by
                cases hst : IndexNumbers.strictBoundAnswer op false q
                · exact IndexNumbers.le_of_relation_swap hix (boundAnswerOf_sound hq) (truthy_boolVal hcq)
                · exact IndexNumbers.lt_of_relation_swap hix hst (truthy_boolVal hcq)
              exact ⟨s, ls, x, i, by simpa [push] using hs', hls, by simpa [push] using hx, hix, hle⟩
            · cases hat
          · cases hat
    · exact weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _⟩) hs

/-! ## The linear atoms a step states

A step on safe integers states the integer facts of its result (ARITHMETIC.md,
"Linear facts"): a literal its value, a copy its equality with the copied
slot, a spine's length its range `0 ≤ n ≤ 2^32 - 1`, a comparison its
outcome on each answer, a string's length plus one its sum or `2^53`, and
an operation of an arithmetic rule (`ArithmeticRules.rules`: a sum, a
difference, a product by a constant and the bitwise rules) the rule's
conclusion where the knowledge entails its premises (`ruleAtoms`). An operand is a slot the knowledge states a safe
integer, or a literal that is one; its value is a linear form plus a constant. -/

/-- The largest safe integer, `2^53 - 1`. -/
def maxSafe : Int := 2 ^ 53 - 1

/-- A constant suggested by a singleton upper bound and checked in both
 directions. Lowering holds literal operands in slots before arithmetic. -/
def knownConstant (k : Knowledge) (a : Nat) : Option Int :=
  match k.indices.findSome? (fun atom => match atom.fact with
    | .linear (.le [(t, 1)] c) => if t == .value a then some c else none
    | _ => none) with
  | none => none
  | some c => if entailsKnown k.indices (valueFact (.le [(a, 1)] c)) &&
      entailsKnown k.indices (valueFact (.le [(a, -1)] (-c))) then some c else none

theorem knownConstant_sound {k : Knowledge} {a : Nat} {c : Int} {ρ h}
    (hc : knownConstant k a = some c) (hk : Holds k ε ρ h) : valuation ρ a = c := by
  simp only [knownConstant] at hc
  split at hc
  · cases hc
  · split at hc
    · rename_i hb
      simp only [Bool.and_eq_true] at hb
      cases hc
      have h1 := holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 hb.1)
      have h2 := holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 hb.2)
      simp only [Linear.Fact.Holds, Linear.Form.eval] at h1 h2
      omega
    · cases hc

/-- An operand's value as a linear form over the input slots plus a constant. -/
def operandForm (k : Knowledge) (constants : Bool) : Tm → Option (Linear.Form Nat × Int)
  | .var a => if intSlot k.indices a then
      match if constants then knownConstant k a else none with
      | some c => some ([], c)
      | none => some ([(a, 1)], 0)
    else none
  | .num b => (SafeIntegers.safeIntOfBits b).map fun i => ([], i)
  | _ => none

/-- Whether a term is a slot of the context or a literal number. -/
def operandIn (Γ : List (Ty ι)) : Tm → Bool
  | .var x => decide (x < Γ.length)
  | .num _ => true
  | _ => false

/-- A form over the input slots, read over the output slots, one higher. -/
def shiftForm (F : Linear.Form Nat) : Linear.Form Nat := F.map fun (x, c) => (x + 1, c)

/-- The atoms stating that the result, slot 0, is the value of `F + c` over the
input slots, a safe integer. -/
def valueAtoms (F : Linear.Form Nat) (c : Int) : List IndexAtom :=
  [⟨.int 0, none, false⟩, ⟨.linear (valueFact (.le ((0, 1) :: shiftForm (F.scale (-1))) c)), none, false⟩,
    ⟨.linear (valueFact (.le ((0, -1) :: shiftForm F) (-c))), none, false⟩]

/-- Whether a sum is a string's length plus one: one operand a slot the
knowledge states equal to a string's length, the other the constant `1`. -/
def stringLengthPlusOne (k : Knowledge) (fa : Linear.Form Nat) (ca : Int) (fb : Linear.Form Nat) (cb : Int) : Bool :=
  let lengths := k.indices.filterMap fun a => if a.cond.isNone then match a.fact with
    | .linear (.le [(.value y, 1), (.strLength s, -1)] 0) => some (y, s, true)
    | .linear (.le [(.strLength s, -1), (.value y, 1)] 0) => some (y, s, true)
    | .linear (.le [(.value y, -1), (.strLength s, 1)] 0) => some (y, s, false)
    | .linear (.le [(.strLength s, 1), (.value y, -1)] 0) => some (y, s, false)
    | _ => none else none
  let isLength := fun (x : Nat) => lengths.any fun (y, s, up) =>
    up && y == x && lengths.contains (y, s, false)
  let isOne := fun (f : Linear.Form Nat) (c : Int) => match f with
    | [] => c == 1
    | [(y, 1)] => c == 0 && knownConstant k y == some 1
    | _ => false
  match fa with
  | [(x, 1)] => ca == 0 && isLength x && isOne fb cb ||
      (match fb with | [(x', 1)] => cb == 0 && isLength x' && isOne fa ca | _ => false)
  | _ => match fb with | [(x, 1)] => cb == 0 && isLength x && isOne fa ca | _ => false

/-- The atoms of a sum of two nonnegative safe integers bounded by `2^53`:
each atom of the exact sum's (`valueAtoms`), or the result is the double
`2^53` (`IndexFact.pastSafe`, `SafeIntegers.add_two53`). -/
def pastSafeAtoms (F : Linear.Form Nat) (c : Int) : List IndexAtom :=
  (valueAtoms F c).map fun a => { a with fact := .either a.fact (.pastSafe 0) }

/-- The atoms of a comparison's two answers, on the result slot 0, of operands
whose difference is `D + c`: the fact each answer gives, conditional on it. -/
def compareAtoms (op : Arith) (D : Linear.Form Nat) (c : Int) : List IndexAtom :=
  let pos := shiftForm D
  let neg := shiftForm (D.scale (-1))
  -- (fact on `true`, fact on `false`)
  let facts : Option (Linear.Fact Nat × Linear.Fact Nat) := match op with
    | .lt => some (.le pos (-1 - c), .le neg c)
    | .le => some (.le pos (-c), .le neg (c - 1))
    | .gt => some (.le neg (c - 1), .le pos (-c))
    | .ge => some (.le neg c, .le pos (-1 - c))
    | _ => none
  match facts with
  | some (t, f) => [⟨.linear (valueFact t), some 0, false⟩, ⟨.linear (valueFact f), some 0, true⟩]
  | none => []

/-- The atoms of a strict equality's answers, on the result slot 0, of
operands whose difference is `D + c`: `D + c = 0`, as two facts, on `true`,
and `D + c ≠ 0` on `false`. -/
def equalAtoms (D : Linear.Form Nat) (c : Int) : List IndexAtom :=
  [⟨.linear (valueFact (.le (shiftForm D) (-c))), some 0, false⟩,
    ⟨.linear (valueFact (.le (shiftForm (D.scale (-1))) c)), some 0, false⟩,
    ⟨.linear (valueFact (.ne (shiftForm D) (-c))), some 0, true⟩]

/-- A copy of slot `a` restates the atoms conditional on `a` as conditional on
the copy, the result slot 0: the copy holds the same value. -/
def copiedAtoms (k : Knowledge) (a : Nat) : List IndexAtom :=
  (k.indices.filter (·.cond == some a)).filterMap fun atom =>
    (atom.fact.mapM (fun i => some (i + 1))).map fun F => { atom with fact := F, cond := some 0 }

theorem copiedAtoms_holds {k : Knowledge} {a : Nat} {ρ h} (hk : Holds k ε ρ h) :
    IndexHolds ε (copiedAtoms k a) (push (ρ a) ρ) h := by
  intro atom' hat hc
  obtain ⟨atom, hat0, hm⟩ := List.mem_filterMap.mp hat
  obtain ⟨hat0, hcond⟩ := List.mem_filter.mp hat0
  simp only [beq_iff_eq] at hcond
  obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hm
  have hsrc := hk.2.2.2.2.2 atom hat0 (fun b hb => by
    rw [hcond] at hb; cases hb
    simpa [push] using hc 0 rfl)
  exact (IndexFact.holdsAt_mapM hF (fun s _ t ht => by cases ht; rfl)).mpr hsrc

/-- A copy of slot `a` restates the sum rule's atoms on `a`
(`pastSafeAtoms`), unconditional disjunctions whose right side states `a` the
double `2^53`, on the copy, the result slot 0: the copy holds the same value. -/
def pastCopies (k : Knowledge) (a : Nat) : List IndexAtom :=
  k.indices.filterMap fun atom => match atom.cond, atom.fact with
    | none, .either _ (.pastSafe b) => if b == a then
        (atom.fact.mapM (fun i => some (if i == a then 0 else i + 1))).map fun F => { atom with fact := F }
      else none
    | _, _ => none

theorem pastCopies_holds {k : Knowledge} {a : Nat} {ρ h} (hk : Holds k ε ρ h) :
    IndexHolds ε (pastCopies k a) (push (ρ a) ρ) h := by
  intro atom' hat hc
  obtain ⟨atom, hat0, hm⟩ := List.mem_filterMap.mp hat
  split at hm
  · rename_i _ b hcn hf
    split at hm
    · obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hm
      have hsrc := hk.2.2.2.2.2 atom hat0 (fun c hcc => by rw [hcn] at hcc; cases hcc)
      refine (IndexFact.holdsAt_mapM hF (fun s _ t ht => ?_)).mpr hsrc
      cases ht
      by_cases hs : s = a
      · subst hs; simp [push]
      · simp [hs, push]
    · cases hm
  · cases hm

theorem indexHolds_cat {as bs : List IndexAtom} {ρ h}
    (ha : IndexHolds ε as ρ h) (hb : IndexHolds ε bs ρ h) : IndexHolds ε (as ++ bs) ρ h := fun a hm hc =>
  (List.mem_append.mp hm).elim (fun hm => ha a hm hc) (fun hm => hb a hm hc)

/-- The result's form of a rule at a step: the output slot `0` where the
result is a safe integer. -/
def resultSlot : ArithmeticRules.Domain → Option (Linear.Form Nat × Int)
  | .safeInteger => some ([(0, 1)], 0)
  | _ => none

/-- The atom of the result's domain: slot `0` a safe integer. -/
def resultAtoms : ArithmeticRules.Domain → List IndexAtom
  | .safeInteger => [⟨.int 0, none, false⟩]
  | _ => []

/-- **A rule's atoms at a step** (`ArithmeticRules`): the operands read as
`operandForm` reads them, known constants as constants, bound by the rule's
domains and constant; where the knowledge entails each premise at the
input slots, the result's domain and each conclusion at the output slots,
the result at slot `0` and an input slot `x` at `x + 1`. -/
def ruleAtoms (k : Knowledge) (r : ArithmeticRules.ArithRule) (a b : Tm) : List IndexAtom :=
  match r.bind (operandForm k true a) (operandForm k true b) with
  | some (σ, K) =>
    match ArithmeticRules.instantiateAll σ K r.premises,
        ArithmeticRules.instantiateAll ((σ.rename (· + 1)).withResult (resultSlot r.result)) K r.conclusion with
    | some ps, some cs =>
      if ps.all fun G => entailsKnown k.indices (valueFact G) then
        resultAtoms r.result ++ cs.map fun G => ⟨.linear (valueFact G), none, false⟩
      else []
    | _, _ => []
  | none => []

/-- The atoms of every rule of an operator at a step, at its operands in
order and, where the operator commutes (`Arith.commutes`), exchanged. -/
def ruleAtomsOf (k : Knowledge) (op : Arith) (a b : Tm) : List IndexAtom :=
  (ArithmeticRules.rules.filter fun r => decide (r.op = .binary op)).flatMap fun r =>
    ruleAtoms k r a b ++ (if op.commutes then ruleAtoms k r b a else [])

/-- String-only addition operands whose types establish string membership. -/
@[nospecialize] def concatOperands (G : NormalGraph ι) (Γ : List (Ty ι))
    (op : Arith) : Tm → Tm → Option (Nat × Nat)
  | .var a, .var b => if op == .add && stringSlot G Γ a && stringSlot G Γ b then some (a, b) else none
  | _, _ => none

/-- Exact UTF-16 length on normal return from string addition. -/
def concatAtoms (a b : Nat) : List IndexAtom :=
  [⟨.linear (.le [(.strLength 0, 1), (.strLength (a + 1), -1), (.strLength (b + 1), -1)] 0), none, false⟩,
   ⟨.linear (.le [(.strLength 0, -1), (.strLength (a + 1), 1), (.strLength (b + 1), 1)] 0), none, false⟩]

theorem concatOperands_sound {G : NormalGraph ι} {Γ : List (Ty ι)} {op a b x y}
    (hc : concatOperands G Γ op a b = some (x, y)) :
    op = .add ∧ a = .var x ∧ b = .var y ∧ stringSlot G Γ x = true ∧ stringSlot G Γ y = true := by
  cases a <;> cases b <;> simp only [concatOperands] at hc
  all_goals first | contradiction | skip
  split at hc
  · simp only [Bool.and_eq_true] at *
    cases hc
    rename_i h
    have hop : op = .add := by cases op <;> simp_all (config := { decide := true })
    exact ⟨hop, rfl, rfl, h.1.2, h.2⟩
  · contradiction

/-- The integrality (and, at a singleton literal type, exact integer value) and
string-literal length bounds each of the slots `slots` has by its type
(`typeInt`, `typeStrLen`). -/
def typeAtoms (G : NormalGraph ι) (Γ : List (Ty ι)) (slots : List Nat) : List IndexAtom :=
  slots.flatMap fun a =>
    (match typeInt G Γ a with
      | none => []
      | some none => [⟨.int a, none, false⟩]
      | some (some i) =>
        [⟨.int a, none, false⟩,
         ⟨.linear (.le [(.value a, 1)] i), none, false⟩,
         ⟨.linear (.le [(.value a, -1)] (-i)), none, false⟩]) ++
    (match typeStrLen G Γ a with
      | none => []
      | some none => [⟨.linear (.le [(.strLength a, -1)] (-1)), none, false⟩]
      | some (some L) =>
        [⟨.linear (.le [(.strLength a, 1)] L), none, false⟩,
         ⟨.linear (.le [(.strLength a, -1)] (-L)), none, false⟩])

theorem typeAtoms_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {slots : List Nat} {ρ n W h}
    (he : EnvOk G Γ ρ n W) : IndexHolds ε (typeAtoms G Γ slots) ρ h := by
  intro atom hat _
  obtain ⟨a, -, hm⟩ := List.mem_flatMap.mp hat
  rcases List.mem_append.mp hm with hm | hm
  · cases hr : typeInt G Γ a with
    | none => rw [hr] at hm; cases hm
    | some r =>
      rw [hr] at hm
      have hti := typeInt_sound hr he
      cases r with
      | none =>
        simp only [List.mem_singleton] at hm
        subst hm; exact hti.1
      | some i =>
        obtain ⟨b, hb, hsafe⟩ := hti.2 i rfl
        have hiv : intValue (ρ a) = some i := by rw [hb]; exact intValue_num hsafe
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact hti.1
        · refine ⟨fun t ht => ?_, ?_⟩
          · simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_singleton] at ht
            subst ht; simp [termValue_value, hiv]
          · show Linear.Form.eval _ _ ≤ _
            simp only [Linear.Form.eval, termValuation, termValue_value, hiv, Option.getD_some]; omega
        · refine ⟨fun t ht => ?_, ?_⟩
          · simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_singleton] at ht
            subst ht; simp [termValue_value, hiv]
          · show Linear.Form.eval _ _ ≤ _
            simp only [Linear.Form.eval, termValuation, termValue_value, hiv, Option.getD_some]; omega
  · cases hr : typeStrLen G Γ a with
    | none => rw [hr] at hm; cases hm
    | some r =>
      rw [hr] at hm
      obtain ⟨s, hs, hmax, hlen⟩ := typeStrLen_sound hr he
      have htv : termValue ε ρ h (.strLength a) = some ((utf16Units s).length : Int) := by
        simp [termValue_strLength, hs, strLengthOf, hmax]
      cases r with
      | none =>
        simp only [List.mem_singleton] at hm
        subst hm
        refine ⟨fun t ht => by simp [Linear.Fact.vars] at ht; subst ht; simp [htv], ?_⟩
        show Linear.Form.eval _ _ ≤ _
        simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega
      | some L =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · refine ⟨fun t ht => by simp [Linear.Fact.vars] at ht; subst ht; simp [htv], ?_⟩
          show Linear.Form.eval _ _ ≤ _
          simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega
        · refine ⟨fun t ht => by simp [Linear.Fact.vars] at ht; subst ht; simp [htv], ?_⟩
          show Linear.Form.eval _ _ ≤ _
          simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega

/-- The knowledge a step reads: the facts over the slots it reads, with
the integrality their types state (`typeAtoms`). -/
def typedKnowledge (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) (slots : List Nat) : Knowledge :=
  { k with indices := k.indices ++ typeAtoms G Γ slots }

theorem typedKnowledge_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {slots : List Nat} {ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) : Holds (typedKnowledge G Γ k slots) ε ρ h :=
  ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, indexHolds_cat hk.2.2.2.2.2 (typeAtoms_holds he)⟩

/-- Conditional string-length atoms of a string equality test on output slot
`a` (result at slot `0`): exact length on the equal branch, and `1 ≤ strLength`
on the unequal branch when comparing against `""`. -/
def strEqAtoms (a : Nat) (s : String) (neg : Bool) : List IndexAtom :=
  (if (utf16Units s).length ≤ maxStringLength then
    let L : Int := (utf16Units s).length
    [⟨.linear (.le [(.strLength a, 1)] L), some 0, neg⟩,
     ⟨.linear (.le [(.strLength a, -1)] (-L)), some 0, neg⟩]
  else []) ++
  (if s == "" then [⟨.linear (.le [(.strLength a, -1)] (-1)), some 0, !neg⟩] else [])

/-- The linear atoms a step on slots states of its result. -/
def linearAtoms (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Tm → List IndexAtom
  | .num b => match SafeIntegers.safeIntOfBits b with
    | some i => valueAtoms [] i
    | none => []
  | .var a =>
    (if a < Γ.length ∧ intSlot k.indices a = true then valueAtoms [(a, 1)] 0 else []) ++
      (match typeInt G Γ a with | some (some i) => valueAtoms [] i | _ => []) ++
      (if a < Γ.length then copiedAtoms k a ++ pastCopies k a else [])
  | .lenOf (.var s) =>
    if spineSlot G Γ s then
      [⟨.int 0, none, false⟩, ⟨.linear (valueFact (.le [(0, -1)] 0)), none, false⟩,
        ⟨.linear (valueFact (.le [(0, 1)] maxArrayLength)), none, false⟩]
    else if stringSlot G Γ s then
      [⟨.int 0, none, false⟩,
        ⟨.linear (.le [(.value 0, 1), (.strLength (s + 1), -1)] 0), none, false⟩,
        ⟨.linear (.le [(.value 0, -1), (.strLength (s + 1), 1)] 0), none, false⟩] ++
      (match HeapExpressionRules.valuesAt G Γ k s with
       | some R =>
         match R.singleStr with
         | some t =>
           let L : Int := (utf16Units t).length
           [⟨.linear (.le [(.value 0, 1)] L), none, false⟩,
            ⟨.linear (.le [(.value 0, -1)] (-L)), none, false⟩,
            ⟨.linear (.le [(.strLength (s + 1), 1)] L), none, false⟩,
            ⟨.linear (.le [(.strLength (s + 1), -1)] (-L)), none, false⟩]
         | none =>
           if !R.str.mem "" then
             [⟨.linear (.le [(.value 0, -1)] (-1)), none, false⟩,
              ⟨.linear (.le [(.strLength (s + 1), -1)] (-1)), none, false⟩]
           else []
       | none => [])
    else []
  | .arith op a b =>
    match concatOperands G Γ op a b with
    | some (x, y) => concatAtoms x y
    | none =>
      if operandIn Γ a && operandIn Γ b then
        (match operandForm k false a, operandForm k false b with
        | some (fa, ca), some (fb, cb) =>
          match op with
          | .add => if !(entailsKnown k.indices (valueFact (.le (fa ++ fb) (maxSafe - (ca + cb)))) &&
                entailsKnown k.indices (valueFact (.le ((fa ++ fb).scale (-1)) (maxSafe + (ca + cb))))) &&
                entailsKnown k.indices (valueFact (.le ((fa ++ fb).scale (-1)) (maxSafe + (ca + cb)))) &&
                entailsKnown k.indices (valueFact (.le (fa ++ fb) (maxSafe + 1 - (ca + cb)))) &&
                entailsKnown k.indices (valueFact (.le (fa.scale (-1)) ca)) &&
                entailsKnown k.indices (valueFact (.le (fb.scale (-1)) cb)) &&
                stringLengthPlusOne k fa ca fb cb then
                pastSafeAtoms (fa ++ fb) (ca + cb)
              else []
          | .lt | .le | .gt | .ge =>
            compareAtoms op (fa ++ fb.scale (-1)) (ca - cb) ++
            (match operandForm k true a, operandForm k true b with
             | some (fa', ca'), some (fb', cb') =>
               if fa' == fa && ca' == ca && fb' == fb && cb' == cb then []
               else compareAtoms op (fa' ++ fb'.scale (-1)) (ca' - cb')
             | _, _ => [])
          | .eq =>
            equalAtoms (fa ++ fb.scale (-1)) (ca - cb) ++
            (match operandForm k true a, operandForm k true b with
             | some (fa', ca'), some (fb', cb') =>
               if fa' == fa && ca' == ca && fb' == fb && cb' == cb then []
               else equalAtoms (fa' ++ fb'.scale (-1)) (ca' - cb')
             | _, _ => [])
          | _ => []
        | _, _ => []) ++ ruleAtomsOf k op a b
      else []
  | .ite (.test (.numEq b) (.var a)) .tru .fls =>
    if a < Γ.length && intSlot k.indices a then
      match SafeIntegers.safeIntOfBits b with
      | some i => equalAtoms [(a, 1)] (-i)
      | none => []
    else []
  | .ite (.test (.numEq b) (.var a)) .fls .tru =>
    if a < Γ.length && intSlot k.indices a then
      match SafeIntegers.safeIntOfBits b with
      | some i => (equalAtoms [(a, 1)] (-i)).map fun atom => { atom with negated := !atom.negated }
      | none => []
    else []
  | .ite (.test (.strEq s) (.var a)) .tru .fls =>
    if a < Γ.length && termDefined k.indices (.strLength a) then strEqAtoms (a + 1) s false else []
  | .ite (.test (.strEq s) (.var a)) .fls .tru =>
    if a < Γ.length && termDefined k.indices (.strLength a) then strEqAtoms (a + 1) s true else []
  | _ => []


theorem eval_shiftForm (F : Linear.Form Nat) (u : Val) (ρ : Env) :
    Linear.Form.eval (valuation (push u ρ)) (shiftForm F) = Linear.Form.eval (valuation ρ) F := by
  induction F with
  | nil => rfl
  | cons p t ih => obtain ⟨x, c⟩ := p; simp only [shiftForm, List.map_cons, Linear.Form.eval] at ih ⊢; rw [ih]; rfl

theorem shiftForm_vars (F : Linear.Form Nat) : (shiftForm F).map (·.1) = (F.map (·.1)).map (· + 1) := by
  simp [shiftForm, Function.comp_def]

theorem scale_vars (k : Int) (F : Linear.Form Nat) : (F.scale k).map (·.1) = F.map (·.1) := by
  simp [Linear.Form.scale, Function.comp_def]

/-- What an operand denotes: a value whose safe integer is `F + c` at the input slots. -/
theorem operandForm_sound {k : Knowledge} {constants : Bool} {t : Tm} {F : Linear.Form Nat} {c : Int} {ρ h}
    (ho : operandForm k constants t = some (F, c)) (hk : Holds k ε ρ h) :
    (∀ x ∈ F.map (·.1), (intValue (ρ x)).isSome) ∧
      ∃ b, instantiate 0 ρ t = .num b ∧ SafeIntegers.SafeInt b (Linear.Form.eval (valuation ρ) F + c) := by
  cases t with
  | var a =>
    simp only [operandForm] at ho
    split at ho
    · rename_i hi
      have hs := intSlot_sound hk.2.2.2.2.2 hi
      obtain ⟨i, hi'⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨b, hb, hsafe⟩ := intValue_safe hi'
      split at ho
      · rename_i c hc
        cases ho
        have hc' : knownConstant k a = some c := by
          cases constants <;> simp_all
        have he := knownConstant_sound hc' hk
        simp only [valuation, hi', Option.getD_some] at he
        exact ⟨by simp, b, by simp [instantiate, hb], by simpa only [Linear.Form.eval, Int.zero_add, ← he] using hsafe⟩
      · cases ho
        refine ⟨by simp [hs], b, by simp [instantiate, hb], ?_⟩
        simp only [Linear.Form.eval, valuation, hi', Option.getD_some]
        simpa using hsafe
    · cases ho
  | num b =>
    simp only [operandForm, Option.map_eq_some_iff, Prod.mk.injEq] at ho
    obtain ⟨i, hi, rfl, rfl⟩ := ho
    exact ⟨by simp, b, rfl, by simpa [Linear.Form.eval] using SafeIntegers.safeIntOfBits_sound hi⟩
  | _ => simp [operandForm] at ho

theorem valueAtoms_holds {F : Linear.Form Nat} {c : Int} {ρ h} {b : UInt64}
    (hF : ∀ x ∈ F.map (·.1), (intValue (ρ x)).isSome)
    (hb : SafeIntegers.SafeInt b (Linear.Form.eval (valuation ρ) F + c)) :
    IndexHolds ε (valueAtoms F c) (push (.num b) ρ) h := by
  have h0 : valuation (push (.num b) ρ) 0 = Linear.Form.eval (valuation ρ) F + c := by
    simp [valuation, push, intValue_num hb]
  have hi0 : (intValue (push (.num b) ρ 0)).isSome := by simp [push, intValue_num hb]
  have hvars : ∀ x ∈ (shiftForm F).map (·.1), (intValue (push (.num b) ρ x)).isSome := by
    rw [shiftForm_vars]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simpa [push] using hF y hy
  intro a ha _
  simp only [valueAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact hi0
  · refine IndexFact.holdsAt_valueFact.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [Linear.Fact.vars, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hi0
      · rw [shiftForm_vars, scale_vars, ← shiftForm_vars] at hx; exact hvars x hx
    · show Linear.Form.eval _ _ ≤ c
      simp only [Linear.Form.eval, eval_shiftForm, Linear.Form.eval_scale, h0]
      omega
  · refine IndexFact.holdsAt_valueFact.mpr ⟨?_, ?_⟩
    · intro x hx
      simp only [Linear.Fact.vars, List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hi0
      · exact hvars x hx
    · show Linear.Form.eval _ _ ≤ -c
      simp only [Linear.Form.eval, eval_shiftForm, h0]
      omega

/-- A value term runs to itself in the heap it started in. -/
theorem value_run {Ξ T : Fam} {Q : Post} {v : Tm} (hv : isVal v = true) :
    ∀ {n W h}, SafePost Ξ T Q n W h v → SafePost Ξ T (fun h' u => Q h' u ∧ h' = h ∧ u = v) n W h v := by
  intro n W h hs
  cases n with
  | zero => assumption
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval, ht, hq⟩ | hr) | ⟨U, h', t', -, -, step, -, -⟩
    · exact .inl (.inl ⟨hval, ht, hq, rfl, rfl⟩)
    · exact absurd hr (val_not_thrown hv)
    · exact absurd step (value_no_step hv)

/-- A tag test feeding a two-value conditional returns the selected branch value
in the heap it started in. -/
theorem testIte_run {Ξ T : Fam} {Q : Post} {tg : Tag} {v t e : Tm}
    (hv : isVal v = true) (ht : isVal t = true) (he : isVal e = true) :
    ∀ {n W h}, SafePost Ξ T Q n W h (.ite (.test tg v) t e) →
      SafePost Ξ T (fun h' u => Q h' u ∧ h' = h ∧ u = if tagHoldsIn h tg v then t else e)
        n W h (.ite (.test tg v) t e) := by
  intro n W h hs
  cases n with
  | zero => assumption
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval, -, -⟩ | ⟨u, hr, -⟩) | ⟨U, h', t', hx, hu, step, hh, hs⟩
    · simp [isVal] at hval
    · cases hr with
      | iteC hr => cases hr with
        | testC hr => exact absurd (raises_not_val hr) (by simp [hv])
    · refine .inr ⟨U, h', t', hx, hu, step, hh, ?_⟩
      cases step with
      | iteC s =>
        cases s with
        | testC s => exact absurd s (value_no_step hv)
        | testV _ =>
          cases hq : tagHoldsIn h tg v
          · simp only [hq] at hs ⊢
            cases n with
            | zero => assumption
            | succ m =>
              obtain ⟨hrf, hs⟩ := hs
              refine ⟨hrf, ?_⟩
              rcases hs with (⟨hval, -, -⟩ | ⟨u, hr, -⟩) | ⟨U', h'', t'', hx', hu', step', hh', hs'⟩
              · simp [isVal] at hval
              · cases hr with | iteC hr => exact absurd (raises_not_val hr) (by simp [isVal])
              · refine .inr ⟨U', h'', t'', hx', hu', step', hh', ?_⟩
                cases step' with
                | iteC s' => exact absurd s' (value_no_step (by rfl))
                | iteF => exact value_run he hs'
          · simp only [hq] at hs ⊢
            cases n with
            | zero => assumption
            | succ m =>
              obtain ⟨hrf, hs⟩ := hs
              refine ⟨hrf, ?_⟩
              rcases hs with (⟨hval, -, -⟩ | ⟨u, hr, -⟩) | ⟨U', h'', t'', hx', hu', step', hh', hs'⟩
              · simp [isVal] at hval
              · cases hr with | iteC hr => exact absurd (raises_not_val hr) (by simp [isVal])
              · refine .inr ⟨U', h'', t'', hx', hu', step', hh', ?_⟩
                cases step' with
                | iteC s' => exact absurd s' (value_no_step (by rfl))
                | iteT => exact value_run ht hs'

theorem spineSlot_bound {G : NormalGraph ι} {Γ : List (Ty ι)} {s : Nat} {ρ n W}
    (hc : spineSlot G Γ s = true) (he : EnvOk G Γ ρ n W) : ∃ ls, ρ s = .arr ls ∧ ls.length ≤ maxArrayLength :=
  spineSlot_sound hc he

theorem operandIn_value {Γ : List (Ty ι)} {t : Tm} {ρ : Env} (hval : ∀ i, i < Γ.length → isVal (ρ i) = true)
    (h : operandIn Γ t = true) : isVal (instantiate 0 ρ t) = true := by
  cases t <;> simp_all [operandIn, instantiate, isVal]

/-- What an answer of a comparison of two integers states of their difference. -/
def answerHolds : Arith → Bool → Int → Prop
  | .lt, true, d => d ≤ -1
  | .lt, false, d => -d ≤ 0
  | .le, true, d => d ≤ 0
  | .le, false, d => -d ≤ -1
  | .gt, true, d => -d ≤ -1
  | .gt, false, d => d ≤ 0
  | .ge, true, d => -d ≤ 0
  | .ge, false, d => d ≤ -1
  | _, _, _ => True

theorem answer_sound (op : Arith) (i j : Int) :
    answerHolds op (relationHolds op (some (compare i j))) (i - j) := by
  rcases Int.lt_trichotomy i j with hl | rfl | hl
  · rw [Int.compare_eq_lt.mpr hl]; cases op <;> simp [answerHolds, relationHolds] <;> omega
  · rw [Int.compare_eq_eq.mpr rfl]; cases op <;> simp [answerHolds, relationHolds]
  · rw [Int.compare_eq_gt.mpr hl]; cases op <;> simp [answerHolds, relationHolds] <;> omega

/-- The facts a comparison's answer gives, conditional on the answer. -/
theorem compareAtoms_holds {op : Arith} {D : Linear.Form Nat} {c : Int} {ρ h} {x y : UInt64} {i j : Int}
    (hD : ∀ z ∈ D.map (·.1), (intValue (ρ z)).isSome)
    (hdiff : Linear.Form.eval (valuation ρ) D + c = i - j)
    (hx : SafeIntegers.SafeInt x i) (hy : SafeIntegers.SafeInt y j) :
    IndexHolds ε (compareAtoms op D c) (push (boolVal (relationHolds op (doubleOrder x y))) ρ) h := by
  rw [SafeIntegers.doubleOrder_safe hx hy]
  generalize hr : relationHolds op (some (compare i j)) = r
  have hans : answerHolds op r (i - j) := hr ▸ answer_sound op i j
  have hvars : ∀ (F : Linear.Form Nat), F.map (·.1) = D.map (·.1) →
      ∀ z ∈ (shiftForm F).map (·.1), (intValue (push (boolVal r) ρ z)).isSome := by
    intro F hF z hz
    rw [shiftForm_vars, hF] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    simpa [push] using hD w hw
  have hpos := hvars D rfl
  have hneg := hvars (D.scale (-1)) (scale_vars _ _)
  have ep : Linear.Form.eval (valuation (push (boolVal r) ρ)) (shiftForm D) = i - j - c := by
    rw [eval_shiftForm]; omega
  have en : Linear.Form.eval (valuation (push (boolVal r) ρ)) (shiftForm (D.scale (-1))) = -(i - j - c) := by
    rw [eval_shiftForm, Linear.Form.eval_scale]; omega
  intro a ha hc
  have hq := hc 0
  have hb : ∀ q : Bool, tagHolds .truthy (push (boolVal r) ρ 0) = q → r = q := by
    intro q hq'; cases r <;> cases q <;> simp_all [push, boolVal, tagHolds]
  cases op <;> simp only [compareAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    first
    | (rcases ha with rfl | rfl
       · have := hb true (hq rfl); subst this
         exact IndexFact.holdsAt_valueFact.mpr ⟨fun z hz => by first | exact hpos z hz | exact hneg z hz, by
           show _ ≤ _; first | (rw [ep]; simp only [answerHolds] at hans; omega) | (rw [en]; simp only [answerHolds] at hans; omega)⟩
       · have := hb false (hq rfl); subst this
         exact IndexFact.holdsAt_valueFact.mpr ⟨fun z hz => by first | exact hpos z hz | exact hneg z hz, by
           show _ ≤ _; first | (rw [ep]; simp only [answerHolds] at hans; omega) | (rw [en]; simp only [answerHolds] at hans; omega)⟩)
    | exact absurd ha (by simp)

/-- A strict equality's answers of two safe integers give their difference
zero on `true` and nonzero on `false`. -/
theorem equalAtoms_holds {D : Linear.Form Nat} {c : Int} {ρ h} {x y : UInt64} {i j : Int}
    (hD : ∀ z ∈ D.map (·.1), (intValue (ρ z)).isSome)
    (hdiff : Linear.Form.eval (valuation ρ) D + c = i - j)
    (hx : SafeIntegers.SafeInt x i) (hy : SafeIntegers.SafeInt y j) :
    IndexHolds ε (equalAtoms D c) (push (boolVal (numberEqual x y)) ρ) h := by
  have hvars : ∀ (F : Linear.Form Nat), F.map (·.1) = D.map (·.1) →
      ∀ z ∈ (shiftForm F).map (·.1), (intValue (push (boolVal (numberEqual x y)) ρ z)).isSome := by
    intro F hF z hz
    rw [shiftForm_vars, hF] at hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    simpa [push] using hD w hw
  intro a ha hc
  have hq := hc 0
  simp only [equalAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · have htrue : numberEqual x y = true := by
      have := hq rfl
      cases hn : numberEqual x y <;> simp_all [push, boolVal, tagHolds]
    have hij := SafeIntegers.numberEqual_safe hx hy htrue
    refine IndexFact.holdsAt_valueFact.mpr ⟨hvars D rfl, ?_⟩
    show Linear.Form.eval _ _ ≤ _
    rw [eval_shiftForm]; omega
  · have htrue : numberEqual x y = true := by
      have := hq rfl
      cases hn : numberEqual x y <;> simp_all [push, boolVal, tagHolds]
    have hij := SafeIntegers.numberEqual_safe hx hy htrue
    refine IndexFact.holdsAt_valueFact.mpr ⟨hvars (D.scale (-1)) (scale_vars _ _), ?_⟩
    show Linear.Form.eval _ _ ≤ _
    rw [eval_shiftForm, Linear.Form.eval_scale]; omega
  · have hfalse : numberEqual x y = false := by
      have := hq rfl
      cases hn : numberEqual x y <;> simp_all [push, boolVal, tagHolds]
    have hij : i ≠ j := fun he => by
      subst he
      rw [SafeIntegers.numberEqual_of_safe hx hy] at hfalse
      cases hfalse
    refine IndexFact.holdsAt_valueFact.mpr ⟨hvars D rfl, ?_⟩
    show Linear.Form.eval _ _ ≠ _
    rw [eval_shiftForm]; omega

theorem binop_num_eq {x y : UInt64} {u : Tm} (h : binop .eq (.num x) (.num y) = some u) :
    u = boolVal (numberEqual x y) := by
  simp [binop, strictEquals, sameValue, isVal, isPrim] at h
  exact h.symm

theorem binop_num_relational {op : Arith} {x y : UInt64} {u : Tm} (hop : op.relational = true)
    (h : binop op (.num x) (.num y) = some u) : u = boolVal (relationHolds op (doubleOrder x y)) :=
  binop_relational hop h

theorem resultLinear_holds {F : Linear.Form Nat} {c a r : Int} {ρ h} {b : UInt64}
    (hF : ∀ x ∈ F.map (·.1), (intValue (ρ x)).isSome)
    (hb : SafeIntegers.SafeInt b r) (hle : a * r + Linear.Form.eval (valuation ρ) F ≤ c) :
    IndexFact.HoldsAt ε (.linear (valueFact (.le ((0, a) :: shiftForm F) c))) (push (.num b) ρ) h := by
  have h0 : intValue (push (.num b) ρ 0) = some r := intValue_num hb
  refine IndexFact.holdsAt_valueFact.mpr ⟨?_, ?_⟩
  · intro x hx
    simp only [Linear.Fact.vars, List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [h0]
    · rw [shiftForm_vars] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      simpa [push] using hF y hy
  · simpa [Linear.Fact.Holds, Linear.Form.eval, eval_shiftForm, valuation, h0] using hle

/-- **A rule's atoms hold of a step's result** (`ArithmeticRules.ArithRule.apply`):
the premises the knowledge entails hold at the input slots, so the rule's
conclusion holds at the output slots. -/
theorem ruleAtoms_holds {k : Knowledge} {r : ArithmeticRules.ArithRule} (hr : r ∈ ArithmeticRules.rules)
    {o : Arith} (ho : r.op = .binary o) {a b : Tm} {ρ h h'} {u : Tm} (hk : Holds k ε ρ h)
    (hu : binop o (instantiate 0 ρ a) (instantiate 0 ρ b) = some u) :
    IndexHolds ε (ruleAtoms k r a b) (push u ρ) h' := by
  unfold ruleAtoms
  split
  · rename_i σ K hbind
    split
    · rename_i ps cs hps hcs
      split
      · rename_i hall
        have hop : ∀ (t : Tm) F c, operandForm k true t = some (F, c) →
            ∃ x, instantiate 0 ρ t = .num x ∧ SafeIntegers.SafeInt x (Linear.Form.eval (valuation ρ) F + c) :=
          fun t F c ht => (operandForm_sound ht hk).2
        have hprem : ∀ F ∈ r.premises, ∃ G, F.instantiate σ K = some G ∧ G.Holds (valuation ρ) := by
          intro F hF
          obtain ⟨G, hG, he⟩ := ArithmeticRules.instantiateAll_mem hps F hF
          have hc := List.all_eq_true.mp hall G hG
          exact ⟨G, he, holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 hc)⟩
        obtain ⟨v, y, bits, hσ, rfl, hres, hconc⟩ := ArithmeticRules.ArithRule.apply hr ho hbind
          (fun _ F c hf => hop a F c hf) (fun _ F c hf => hop b F c hf) hu hprem
        -- Every input slot a form names holds a safe integer.
        have hdef : ∀ x f, σ x = some f → ∀ s ∈ f.1.map (·.1), (intValue (ρ s)).isSome := by
          intro x f hx s hs
          obtain ⟨hfl, hfr, hfy⟩ := ArithmeticRules.ArithRule.bind_forms hbind
          cases x
          · exact (operandForm_sound (hfl f hx).2 hk).1 s hs
          · exact (operandForm_sound (hfr f hx).2 hk).1 s hs
          all_goals (rw [hfy _ (by simp) (by simp)] at hx; cases hx)
        have hσ' : ((σ.rename (· + 1)).withResult (resultSlot r.result)).Denotes (valuation (push (.num bits) ρ))
            (ArithmeticRules.resultAt v y) := by
          refine ArithmeticRules.Instance.denotes_withResult (fun x _ F c hx => ?_) (fun F c hy => ?_)
          · simp only [ArithmeticRules.Instance.rename, Option.map_eq_some_iff, Prod.mk.injEq] at hx
            obtain ⟨⟨F₀, c₀⟩, hx0, rfl, rfl⟩ := hx
            rw [← hσ x F₀ c₀ hx0]
            exact congrArg (· + c₀) (eval_shiftForm F₀ (.num bits) ρ)
          · cases hd : r.result <;> rw [hd] at hy hres <;>
              first | (simp [resultSlot] at hy; done) | simp only [resultSlot, Option.some.injEq, Prod.mk.injEq] at hy
            obtain ⟨rfl, rfl⟩ := hy
            simp [Linear.Form.eval, valuation, push, intValue_num (show SafeIntegers.SafeInt bits y from hres)]
        intro atom hat _
        rcases List.mem_append.mp hat with hat | hat
        · cases hd : r.result <;> rw [hd] at hat hres <;>
            first | (simp [resultAtoms] at hat; done) | simp only [resultAtoms, List.mem_singleton] at hat
          subst hat
          simp [IndexFact.HoldsAt, push, intValue_num (show SafeIntegers.SafeInt bits y from hres)]
        · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hat
          obtain ⟨F, hF, he⟩ := ArithmeticRules.instantiateAll_mem' hcs G hG
          refine IndexFact.holdsAt_valueFact.mpr ⟨fun t ht => ?_, (ArithmeticRules.RuleFact.instantiate_holds hσ' he).mpr (hconc F hF)⟩
          obtain ⟨x, f, c, hx, ht⟩ := ArithmeticRules.RuleFact.instantiate_vars he t ht
          have hfy := (ArithmeticRules.ArithRule.bind_forms hbind).2.2
          cases x with
          | result =>
            cases hd : r.result <;> simp only [ArithmeticRules.Instance.withResult, hd] at hx <;>
              first | (simp [resultSlot] at hx; done) | simp only [resultSlot, Option.some.injEq, Prod.mk.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht
            subst ht
            rw [hd] at hres
            simp [push, intValue_num (show SafeIntegers.SafeInt bits y from hres)]
          | left | right =>
            simp only [ArithmeticRules.Instance.withResult, ArithmeticRules.Instance.rename, Option.map_eq_some_iff,
              Prod.mk.injEq] at hx
            obtain ⟨⟨F₀, c₀⟩, hx0, rfl, rfl⟩ := hx
            simp only [List.map_map, Function.comp_def, List.mem_map] at ht
            obtain ⟨⟨s, _⟩, hs, rfl⟩ := ht
            simpa [push] using hdef _ _ hx0 s (List.mem_map.mpr ⟨_, hs, rfl⟩)
          | third =>
            simp [ArithmeticRules.Instance.withResult, ArithmeticRules.Instance.rename,
              hfy .third (by simp) (by simp)] at hx
          | len z =>
            simp [ArithmeticRules.Instance.withResult, ArithmeticRules.Instance.rename,
              hfy (.len z) (by simp) (by simp)] at hx
      · exact indexHolds_nil _ _
    · exact indexHolds_nil _ _
  · exact indexHolds_nil _ _

/-- The atoms of every rule of the step's operator hold of its result. -/
theorem ruleAtomsOf_holds {k : Knowledge} {op : Arith} {a b : Tm} {ρ h h'} {u : Tm} (hk : Holds k ε ρ h)
    (hu : binop op (instantiate 0 ρ a) (instantiate 0 ρ b) = some u) :
    IndexHolds ε (ruleAtomsOf k op a b) (push u ρ) h' := by
  intro atom hat hc
  obtain ⟨r, hr, hat⟩ := List.mem_flatMap.mp hat
  obtain ⟨hr, hop⟩ := List.mem_filter.mp hr
  have hop' : r.op = .binary op := of_decide_eq_true hop
  rcases List.mem_append.mp hat with hat | hat
  · exact ruleAtoms_holds hr hop' hk hu atom hat hc
  · split at hat
    · rename_i hcomm
      rw [ArithmeticRules.binop_comm hcomm] at hu
      exact ruleAtoms_holds hr hop' hk hu atom hat hc
    · cases hat

/-- **The linear atoms a step states hold of its result.** -/
theorem linearAtoms_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {t : Tm}
    {Ξ T : Fam} {Q : Post} {ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) (hs : SafePost Ξ T Q n W h (instantiate 0 ρ t)) :
    SafePost Ξ T (fun h' u => Q h' u ∧ IndexHolds ε (linearAtoms G Γ k t) (push u ρ) h') n W h
      (instantiate 0 ρ t) := by
  have hval : ∀ i, i < Γ.length → isVal (ρ i) = true := fun i hi =>
    (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1
  have none_case : SafePost Ξ T (fun h' u => Q h' u ∧ IndexHolds ε [] (push u ρ) h') n W h (instantiate 0 ρ t) :=
    weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _⟩) hs
  cases t with
  | num b =>
    simp only [linearAtoms]
    split
    · rename_i i hi
      simp only [instantiate] at hs ⊢
      refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (value_run rfl hs)
      obtain ⟨-, -, rfl⟩ := hq
      exact valueAtoms_holds (by simp) (by simpa [Linear.Form.eval] using SafeIntegers.safeIntOfBits_sound hi)
    · exact none_case
  | var a =>
    simp only [linearAtoms]
    by_cases ha : a < Γ.length
    · simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, ha, true_and, ite_true] at hs ⊢
      refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (value_run (hval a ha) hs)
      obtain ⟨-, rfl, rfl⟩ := hq
      refine indexHolds_cat (indexHolds_cat ?_ ?_) (indexHolds_cat (copiedAtoms_holds hk) (pastCopies_holds hk))
      rotate_left
      · split
        · rename_i i hl
          obtain ⟨b, hb, hsafe⟩ := (typeInt_sound hl he).2 i rfl
          rw [hb]
          exact valueAtoms_holds (by simp) (by simpa [Linear.Form.eval] using hsafe)
        · exact indexHolds_nil _ _
      split
      · rename_i hi
        have hs' := intSlot_sound hk.2.2.2.2.2 hi
        obtain ⟨i, hi'⟩ := Option.isSome_iff_exists.mp hs'
        obtain ⟨b, hb, hsafe⟩ := intValue_safe hi'
        rw [hb]
        refine valueAtoms_holds (by simp [hs']) ?_
        simpa [Linear.Form.eval, valuation, hi'] using hsafe
      · exact indexHolds_nil _ _
    · have hl : typeInt G Γ a = none := by
        simp [typeInt, List.getElem?_eq_none (show Γ.length ≤ a by omega)]
      simp only [ha, false_and, ite_false, List.append_nil, hl]; exact none_case
  | lenOf a =>
    cases a with
    | var s =>
      simp only [linearAtoms]
      split
      · rename_i hst
        obtain ⟨ls, hls, hmax⟩ := spineSlot_bound hst he
        simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hls] at hs ⊢
        refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (len_run hs)
        obtain ⟨-, -, rfl⟩ := hq
        have hsafe : SafeIntegers.SafeInt (bitsOfNat ls.length) (ls.length : Int) :=
          ⟨by simp [maxArrayLength] at hmax ⊢; omega, .inl ⟨by omega, by simp⟩⟩
        have h0 : intValue (push (.num (bitsOfNat ls.length)) ρ 0) = some (ls.length : Int) := intValue_num hsafe
        have hv0 : valuation (push (.num (bitsOfNat ls.length)) ρ) 0 = ls.length := by simp [valuation, h0]
        intro atom hat _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hat
        rcases hat with rfl | rfl | rfl
        · show (intValue _).isSome; rw [h0]; rfl
        · refine IndexFact.holdsAt_valueFact.mpr ⟨by simp [Linear.Fact.vars, h0], ?_⟩
          show Linear.Form.eval _ _ ≤ _; simp [Linear.Form.eval, hv0]
        · refine IndexFact.holdsAt_valueFact.mpr ⟨by simp [Linear.Fact.vars, h0], ?_⟩
          show Linear.Form.eval _ _ ≤ _; simp [Linear.Form.eval, hv0]; simpa [maxArrayLength] using hmax
      · split
        · -- Str-Length
          rename_i hst
          obtain ⟨str, hstr⟩ := stringSlot_sound hst he
          simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hstr] at hs ⊢
          refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (len_str_run hs)
          obtain ⟨-, rfl, rfl, hmax⟩ := hq
          have hsafe : SafeIntegers.SafeInt (bitsOfNat (utf16Units str).length) ((utf16Units str).length : Int) :=
            ⟨by simp [maxStringLength] at hmax ⊢; omega, .inl ⟨by simp [maxStringLength] at hmax; omega, by simp⟩⟩
          have h0 : intValue (push (.num (bitsOfNat (utf16Units str).length)) ρ 0) =
              some ((utf16Units str).length : Int) := intValue_num hsafe
          have hl : termValue ε (push (.num (bitsOfNat (utf16Units str).length)) ρ) h' (.strLength (s + 1)) =
              some ((utf16Units str).length : Int) := by
            simp [push, hstr, strLengthOf, hmax]
          have hv0 : termValuation ε (push (.num (bitsOfNat (utf16Units str).length)) ρ) h' (.value 0) =
              (utf16Units str).length := by simp [termValuation, h0]
          have hv1 : termValuation ε (push (.num (bitsOfNat (utf16Units str).length)) ρ) h' (.strLength (s + 1)) =
              (utf16Units str).length := by simp only [termValuation, hl, Option.getD_some]
          refine indexHolds_cat ?_ ?_
          · intro atom hat _
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hat
            rcases hat with rfl | rfl | rfl
            · show (intValue _).isSome; rw [h0]; rfl
            all_goals
              refine ⟨fun t ht => ?_, ?_⟩
              · simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at ht
                rcases ht with rfl | rfl
                · rw [termValue_value, h0]; rfl
                · rw [hl]; rfl
              · show Linear.Form.eval _ _ ≤ _
                simp only [Linear.Form.eval, hv0, hv1]; omega
          · cases hvs : HeapExpressionRules.valuesAt G Γ k s with
            | none => dsimp only; exact indexHolds_nil _ _
            | some R =>
              dsimp only
              have hmem : R.mem (.str str) = true := hstr ▸ HeapExpressionRules.valuesAt_sound hvs he hk
              cases hsng : R.singleStr with
              | some t =>
                dsimp only
                have hstEq : str = t := ValueSets.ValueSet.singleStr_eq hsng hmem
                subst hstEq
                intro atom hat _
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hat
                rcases hat with rfl | rfl | rfl | rfl
                · refine ⟨fun u hu => by simp [Linear.Fact.vars] at hu; subst hu; rw [termValue_value, h0]; rfl, ?_⟩
                  show Linear.Form.eval _ _ ≤ _; simp only [Linear.Form.eval, hv0]; omega
                · refine ⟨fun u hu => by simp [Linear.Fact.vars] at hu; subst hu; rw [termValue_value, h0]; rfl, ?_⟩
                  show Linear.Form.eval _ _ ≤ _; simp only [Linear.Form.eval, hv0]; omega
                · refine ⟨fun u hu => by simp [Linear.Fact.vars] at hu; subst hu; rw [hl]; rfl, ?_⟩
                  show Linear.Form.eval _ _ ≤ _; simp only [Linear.Form.eval, hv1]; omega
                · refine ⟨fun u hu => by simp [Linear.Fact.vars] at hu; subst hu; rw [hl]; rfl, ?_⟩
                  show Linear.Form.eval _ _ ≤ _; simp only [Linear.Form.eval, hv1]; omega
              | none =>
                dsimp only
                split
                · rename_i hneEmpty
                  have hnotMem : R.str.mem "" = false := by
                    cases h : R.str.mem "" <;> simp_all
                  have hpos := utf16Units_length_pos (ValueSets.ValueSet.str_ne_empty_of_not_mem hnotMem hmem)
                  intro atom hat _
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hat
                  rcases hat with rfl | rfl
                  · refine ⟨fun u hu => by simp [Linear.Fact.vars] at hu; subst hu; rw [termValue_value, h0]; rfl, ?_⟩
                    show Linear.Form.eval _ _ ≤ _; simp only [Linear.Form.eval, hv0]; omega
                  · refine ⟨fun u hu => by simp [Linear.Fact.vars] at hu; subst hu; rw [hl]; rfl, ?_⟩
                    show Linear.Form.eval _ _ ≤ _; simp only [Linear.Form.eval, hv1]; omega
                · exact indexHolds_nil _ _
        · exact none_case
    | _ => simp only [linearAtoms]; exact none_case
  | arith op a b =>
    simp only [linearAtoms]
    split
    · rename_i x y hc
      obtain ⟨rfl, rfl, rfl, hx, hy⟩ := concatOperands_sound hc
      obtain ⟨s, hs0⟩ := stringSlot_sound hx he
      obtain ⟨t, ht0⟩ := stringSlot_sound hy he
      simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hs0, ht0] at hs ⊢
      refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (arith_run rfl rfl hs)
      obtain ⟨-, -, hu⟩ := hq
      have hu' : concatString s t = some u := by simpa (config := { decide := true }) [binop, Arith.relational] using hu
      have hlen : (utf16Units (s ++ t)).length = (utf16Units s).length + (utf16Units t).length := by
        simp [utf16Units, String.toList_append]
      have hmax : (utf16Units s).length + (utf16Units t).length ≤ maxStringLength := by
        unfold concatString concatOver at hu'
        split at hu'
        · contradiction
        · rename_i hn; simpa using hn
      obtain rfl := concatString_eq hu'
      have h0 : termValue ε (push (.str (s ++ t)) ρ) h' (.strLength 0) =
          some ((utf16Units s).length + (utf16Units t).length : Int) := by
        simp [push, strLengthOf, hlen, hmax]
      have hx' : termValue ε (push (.str (s ++ t)) ρ) h' (.strLength (x + 1)) =
          some ((utf16Units s).length : Int) := by
        simp [push, hs0, strLengthOf, show (utf16Units s).length ≤ maxStringLength by omega]
      have hy' : termValue ε (push (.str (s ++ t)) ρ) h' (.strLength (y + 1)) =
          some ((utf16Units t).length : Int) := by
        simp [push, ht0, strLengthOf, show (utf16Units t).length ≤ maxStringLength by omega]
      intro atom hat _
      simp only [concatAtoms, List.mem_cons, List.not_mem_nil, or_false] at hat
      rcases hat with rfl | rfl
      all_goals
        refine ⟨fun z hz => ?_, ?_⟩
        · simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl
          · rw [h0]; rfl
          · rw [hx']; rfl
          · rw [hy']; rfl
        · show Linear.Form.eval _ _ ≤ _
          simp only [Linear.Form.eval, termValuation, h0, hx', hy', Option.getD_some]; omega
    ·
      split
      · rename_i hin
        simp only [Bool.and_eq_true] at hin
        have ha := operandIn_value hval hin.1
        have hb := operandIn_value hval hin.2
        simp only [instantiate] at hs ⊢
        refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (arith_run ha hb hs)
        obtain ⟨-, -, hu⟩ := hq
        refine indexHolds_cat ?_ (ruleAtomsOf_holds hk hu)
        split
        · rename_i fa ca fb cb hfa hfb
          obtain ⟨hva, xa, hxa, hsa⟩ := operandForm_sound hfa hk
          obtain ⟨hvb, xb, hxb, hsb⟩ := operandForm_sound hfb hk
          rw [hxa, hxb] at hu
          have hlin := linearFacts_holds hk.2.2.2.2.2
          have hvars : ∀ (G' : Linear.Form Nat), G'.map (·.1) = (fa ++ fb).map (·.1) →
              ∀ x ∈ G'.map (·.1), (intValue (ρ x)).isSome := by
            intro G' hG x hx
            rw [hG, List.map_append] at hx
            rcases List.mem_append.mp hx with hx | hx
            · exact hva x hx
            · exact hvb x hx
          split
          · -- add
            rw [ArithmeticRules.binop_num rfl (by decide) (by decide) hu]
            split
            · rename_i hc
              obtain ⟨hc, -⟩ := Bool.and_eq_true_iff.mp hc
              obtain ⟨hc, -⟩ := Bool.and_eq_true_iff.mp hc
              obtain ⟨hc, -⟩ := Bool.and_eq_true_iff.mp hc
              obtain ⟨hc, hc3⟩ := Bool.and_eq_true_iff.mp hc
              obtain ⟨-, hc2⟩ := Bool.and_eq_true_iff.mp hc
              have hn1 := holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 hc2)
              have hn2 := holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 hc3)
              simp only [Linear.Fact.Holds, Linear.Form.eval_scale, Linear.Form.eval_append, maxSafe] at hn1 hn2
              intro a ha hcond
              obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
              by_cases hr : ((Linear.Form.eval (valuation ρ) fa + ca) + (Linear.Form.eval (valuation ρ) fb + cb)).natAbs < 2 ^ 53
              · refine .inl (valueAtoms_holds (hvars (fa ++ fb) rfl) ?_ a0 ha0 hcond)
                rw [Linear.Form.eval_append, show Linear.Form.eval (valuation ρ) fa + Linear.Form.eval (valuation ρ) fb + (ca + cb) =
                  (Linear.Form.eval (valuation ρ) fa + ca) + (Linear.Form.eval (valuation ρ) fb + cb) by omega]
                exact SafeIntegers.add_safe hsa hsb hr
              · exact .inr (by simp only [IndexFact.HoldsAt, push]; rw [SafeIntegers.add_two53 hsa hsb (by omega)])
            · exact indexHolds_nil _ _
          all_goals first
            | (refine indexHolds_cat ?_ ?_
               · rw [binop_num_eq hu]
                 exact equalAtoms_holds (hvars (fa ++ fb.scale (-1)) (by simp only [List.map_append, scale_vars]))
                   (i := Linear.Form.eval (valuation ρ) fa + ca) (j := Linear.Form.eval (valuation ρ) fb + cb)
                   (by rw [Linear.Form.eval_append, Linear.Form.eval_scale]; omega) hsa hsb
               · split
                 · rename_i fa' ca' fb' cb' hfa' hfb'
                   split
                   · exact indexHolds_nil _ _
                   · obtain ⟨hva', xa', hxa', hsa'⟩ := operandForm_sound hfa' hk
                     obtain ⟨hvb', xb', hxb', hsb'⟩ := operandForm_sound hfb' hk
                     rw [hxa] at hxa'; cases hxa'
                     rw [hxb] at hxb'; cases hxb'
                     rw [binop_num_eq hu]
                     refine equalAtoms_holds (fun x hx => ?_)
                       (i := Linear.Form.eval (valuation ρ) fa' + ca') (j := Linear.Form.eval (valuation ρ) fb' + cb')
                       (by rw [Linear.Form.eval_append, Linear.Form.eval_scale]; omega) hsa' hsb'
                     simp only [List.map_append, scale_vars, List.mem_append] at hx
                     exact hx.elim (hva' x) (hvb' x)
                 · exact indexHolds_nil _ _)
            | (rename_i hop
               refine indexHolds_cat ?_ ?_
               · rw [binop_num_relational (by first | rfl) hu]
                 exact compareAtoms_holds (hvars (fa ++ fb.scale (-1)) (by simp only [List.map_append, scale_vars]))
                   (i := Linear.Form.eval (valuation ρ) fa + ca) (j := Linear.Form.eval (valuation ρ) fb + cb)
                   (by rw [Linear.Form.eval_append, Linear.Form.eval_scale]; omega) hsa hsb
               · split
                 · rename_i fa' ca' fb' cb' hfa' hfb'
                   split
                   · exact indexHolds_nil _ _
                   · obtain ⟨hva', xa', hxa', hsa'⟩ := operandForm_sound hfa' hk
                     obtain ⟨hvb', xb', hxb', hsb'⟩ := operandForm_sound hfb' hk
                     rw [hxa] at hxa'; cases hxa'
                     rw [hxb] at hxb'; cases hxb'
                     rw [binop_num_relational (by first | rfl) hu]
                     refine compareAtoms_holds (fun x hx => ?_)
                       (i := Linear.Form.eval (valuation ρ) fa' + ca') (j := Linear.Form.eval (valuation ρ) fb' + cb')
                       (by rw [Linear.Form.eval_append, Linear.Form.eval_scale]; omega) hsa' hsb'
                     simp only [List.map_append, scale_vars, List.mem_append] at hx
                     exact hx.elim (hva' x) (hvb' x)
                 · exact indexHolds_nil _ _)
            | exact indexHolds_nil _ _
        · exact indexHolds_nil _ _
      · exact none_case
  | ite c t1 t2 =>
    cases c with
    | test tg arg =>
      cases tg with
      | numEq b =>
        cases arg with
        | var a =>
          cases t1 with
          | tru =>
            cases t2 with
            | fls =>
              simp only [linearAtoms]
              split
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                split
                · rename_i i hbi
                  have hia := intSlot_sound hk.2.2.2.2.2 hcond.2
                  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hia
                  obtain ⟨x, hx, hxj⟩ := intValue_safe hj
                  have hsi := SafeIntegers.safeIntOfBits_sound hbi
                  simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hx] at hs ⊢
                  refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (testIte_run (by rfl) (by rfl) (by rfl) hs)
                  obtain ⟨-, rfl, rfl⟩ := hq
                  have htag : (if tagHoldsIn h' (.numEq b) (.num x) then Tm.tru else .fls) = boolVal (numberEqual x b) := by
                    cases hne : numberEqual x b <;> simp [tagHoldsIn, tagHolds, hne, boolVal]
                  rw [htag]
                  exact equalAtoms_holds (by simp [hia])
                    (by simp [Linear.Form.eval, valuation, hj]; omega) hxj hsi
                · exact none_case
              · exact none_case
            | _ => simp only [linearAtoms]; exact none_case
          | fls =>
            cases t2 with
            | tru =>
              simp only [linearAtoms]
              split
              · rename_i hcond
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                split
                · rename_i i hbi
                  have hia := intSlot_sound hk.2.2.2.2.2 hcond.2
                  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hia
                  obtain ⟨x, hx, hxj⟩ := intValue_safe hj
                  have hsi := SafeIntegers.safeIntOfBits_sound hbi
                  simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hx] at hs ⊢
                  refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (testIte_run (by rfl) (by rfl) (by rfl) hs)
                  obtain ⟨-, rfl, rfl⟩ := hq
                  have hhold : IndexHolds ε (equalAtoms [(a, 1)] (-i)) (push (boolVal (numberEqual x b)) ρ) h' :=
                    equalAtoms_holds (by simp [hia]) (by simp [Linear.Form.eval, valuation, hj]; omega) hxj hsi
                  intro atom hat hc
                  obtain ⟨atom0, ha0, rfl⟩ := List.mem_map.mp hat
                  have hcond0 : ∀ c, atom0.cond = some c →
                      tagHolds .truthy (push (boolVal (numberEqual x b)) ρ c) = !atom0.negated := by
                    intro c hcc
                    have hc0 := hc c hcc
                    have hc_eq : c = 0 := by
                      simp only [equalAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha0
                      rcases ha0 with rfl | rfl | rfl <;> exact (Option.some.inj hcc).symm
                    subst hc_eq
                    simp only [push, Bool.not_not] at hc0 ⊢
                    cases hne : numberEqual x b <;>
                      cases hneg : atom0.negated <;>
                      simp [tagHoldsIn, tagHolds, hne, hneg, boolVal] at hc0 ⊢
                  have h0 := hhold atom0 ha0 hcond0
                  have hsame : IndexFact.HoldsAt ε atom0.fact (push (if tagHoldsIn h' (.numEq b) (.num x) then .fls else .tru) ρ) h' ↔
                      IndexFact.HoldsAt ε atom0.fact (push (boolVal (numberEqual x b)) ρ) h' := by
                    simp only [equalAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha0
                    rcases ha0 with rfl | rfl | rfl <;>
                      simp [valueFact, valueForm, shiftForm, Linear.Form.scale, Linear.Fact.vars, IndexFact.HoldsAt, Linear.Fact.Holds, Linear.Form.eval, termValuation, termValue, termAt, Term.value, push]
                  exact hsame.mpr h0
                · exact none_case
              · exact none_case
            | _ => simp only [linearAtoms]; exact none_case
          | _ => simp only [linearAtoms]; exact none_case
        | _ => simp only [linearAtoms]; exact none_case
      | strEq s =>
        cases arg with
        | var a =>
          have strEqCase : ∀ (neg : Bool) (b1 b2 : Tm),
              b1 = (if neg then .fls else .tru) → b2 = (if neg then .tru else .fls) →
              (a < Γ.length && termDefined k.indices (.strLength a)) = true →
              SafePost Ξ T Q n W h (instantiate 0 ρ (.ite (.test (.strEq s) (.var a)) b1 b2)) →
              SafePost Ξ T
                (fun h' u => Q h' u ∧ IndexHolds ε (strEqAtoms (a + 1) s neg) (push u ρ) h')
                n W h (instantiate 0 ρ (.ite (.test (.strEq s) (.var a)) b1 b2)) := by
            intro neg b1 b2 hb1 hb2 hcond hs'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hsome := termDefined_sound hk.2.2.2.2.2 hcond.2
            rw [termValue_strLength] at hsome
            obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hsome
            have hstr : ∃ str, ρ a = .str str ∧ (utf16Units str).length ≤ maxStringLength := by
              cases ha : ρ a with
              | str str =>
                rw [ha] at hm
                simp only [strLengthOf] at hm
                split at hm
                · exact ⟨str, rfl, by assumption⟩
                · cases hm
              | _ => rw [ha] at hm; simp [strLengthOf] at hm
            obtain ⟨str, hρa, hmax⟩ := hstr
            subst hb1; subst hb2
            have hb1v : isVal (if neg then Tm.fls else Tm.tru) = true := by cases neg <;> rfl
            have hb2v : isVal (if neg then Tm.tru else Tm.fls) = true := by cases neg <;> rfl
            have hinst1 : instantiate 0 ρ (if neg then Tm.fls else Tm.tru) = (if neg then Tm.fls else Tm.tru) := by
              cases neg <;> rfl
            have hinst2 : instantiate 0 ρ (if neg then Tm.tru else Tm.fls) = (if neg then Tm.tru else Tm.fls) := by
              cases neg <;> rfl
            simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hρa, hinst1, hinst2] at hs' ⊢
            refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (testIte_run (by rfl) hb1v hb2v hs')
            obtain ⟨-, rfl, rfl⟩ := hq
            have htv : termValue ε (push (if tagHoldsIn h' (.strEq s) (.str str) then
                (if neg then Tm.fls else Tm.tru) else (if neg then Tm.tru else Tm.fls)) ρ) h' (.strLength (a + 1)) =
                some ((utf16Units str).length : Int) := by
              simp [push, hρa, strLengthOf, hmax]
            refine indexHolds_cat ?_ ?_
            · split
              · rename_i hsmax
                intro atom hat hc
                have hc0 := hc 0
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hat
                rcases hat with rfl | rfl
                · have hce : s = str := by
                    have h0 := hc0 rfl
                    simp only [push] at h0
                    cases hst : (s == str) <;> cases neg <;> simp [tagHoldsIn, tagHolds, hst] at h0
                    · exact beq_iff_eq.mp hst
                    · exact beq_iff_eq.mp hst
                  subst hce
                  refine ⟨fun u hu => by simp [Linear.Fact.vars] at hu; subst hu; simp [htv], ?_⟩
                  show Linear.Form.eval _ _ ≤ _
                  simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega
                · have hce : s = str := by
                    have h0 := hc0 rfl
                    simp only [push] at h0
                    cases hst : (s == str) <;> cases neg <;> simp [tagHoldsIn, tagHolds, hst] at h0
                    · exact beq_iff_eq.mp hst
                    · exact beq_iff_eq.mp hst
                  subst hce
                  refine ⟨fun u hu => by simp [Linear.Fact.vars] at hu; subst hu; simp [htv], ?_⟩
                  show Linear.Form.eval _ _ ≤ _
                  simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega
              · exact indexHolds_nil _ _
            · split
              · rename_i hse
                have hseq : s = "" := beq_iff_eq.mp hse
                subst hseq
                intro atom hat hc
                simp only [List.mem_singleton] at hat
                subst hat
                have h0 := hc 0 rfl
                simp only [push] at h0
                have hne : str ≠ "" := by
                  cases hst : ("" == str) <;> cases neg <;> simp [tagHoldsIn, tagHolds, hst] at h0
                  · intro heq; subst heq; simp at hst
                  · intro heq; subst heq; simp at hst
                have hpos := utf16Units_length_pos hne
                refine ⟨fun u hu => by simp [Linear.Fact.vars] at hu; subst hu; simp [htv], ?_⟩
                show Linear.Form.eval _ _ ≤ _
                simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega
              · exact indexHolds_nil _ _
          cases t1 with
          | tru =>
            cases t2 with
            | fls =>
              simp only [linearAtoms]
              split
              · exact strEqCase false .tru .fls rfl rfl (by assumption) hs
              · exact none_case
            | _ => simp only [linearAtoms]; exact none_case
          | fls =>
            cases t2 with
            | tru =>
              simp only [linearAtoms]
              split
              · exact strEqCase true .fls .tru rfl rfl (by assumption) hs
              · exact none_case
            | _ => simp only [linearAtoms]; exact none_case
          | _ => simp only [linearAtoms]; exact none_case
        | _ => simp only [linearAtoms]; exact none_case
      | _ => simp only [linearAtoms]; exact none_case
    | _ => simp only [linearAtoms]; exact none_case
  | _ => simp only [linearAtoms]; exact none_case

/-! ## A comparison with a length

A strict comparison of a safe integer `k` with a slot `n` holding the length of
an array `x`'s spine states, on the answer giving `k < n`, the facts of `k`
alone that survive the length slot: `k ≤ 2^32 - 2`, and, where the knowledge
entails `0 ≤ k`, the strict `bound(x, k)`: `k` an index below the length. -/

/-- For a strict relational operator, whether the index is the left operand
and the answer on which it is below the other. -/
def strictAnswer : Arith → Option (Bool × Bool)
  | .lt => some (true, true)
  | .ge => some (true, false)
  | .gt => some (false, true)
  | .le => some (false, false)
  | _ => none

theorem strictAnswer_sound {op : Arith} {left q : Bool} (h : strictAnswer op = some (left, q)) (i L : Int) :
    relationHolds op (some (if left then compare i L else compare L i)) = q → i - L ≤ -1 := by
  intro hr
  have ha := answer_sound op (if left then i else L) (if left then L else i)
  cases op <;> simp only [strictAnswer, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hr ha <;>
    rw [hr] at ha <;> simp only [answerHolds] at ha <;> omega

/-- The atoms of `i < n` with `n` a length, conditional on the answer `q` of
the result slot 0. -/
def lengthPair (k : Knowledge) (i n : Nat) (q : Bool) : List IndexAtom :=
  match lengthsOf k n with
  | [] => []
  | xs => ⟨.linear (valueFact (.le [(i + 1, 1)] (maxArrayLength - 1))), some 0, !q⟩ ::
      (if entailsKnown k.indices (valueFact (.le [(i, -1)] 0)) then
        xs.map fun x => ⟨.bound (x + 1) (i + 1) true, some 0, !q⟩ else [])

def lengthAtoms (k : Knowledge) (Γ : List (Ty ι)) : Tm → List IndexAtom
  | .arith op (.var a) (.var b) =>
    if a < Γ.length ∧ b < Γ.length then
      match strictAnswer op with
      | some (true, q) => if intSlot k.indices a then lengthPair k a b q else []
      | some (false, q) => if intSlot k.indices b then lengthPair k b a q else []
      | none => []
    else []
  | _ => []

theorem lengthPair_holds {k : Knowledge} {i n : Nat} {q : Bool} {ρ h} {u : Val} {j : Int}
    (hk : Holds k ε ρ h) (hj : valuation ρ i = j)
    (below : ∀ (ls : List (Option Nat)), ρ n = .num (bitsOfNat ls.length) →
      ls.length ≤ maxArrayLength → tagHolds .truthy u = q → j - ls.length ≤ -1)
    (hb : ∃ bj, ρ i = .num bj ∧ SafeIntegers.SafeInt bj j) :
    IndexHolds ε (lengthPair k i n q) (push u ρ) h := by
  unfold lengthPair
  split
  · exact indexHolds_nil _ _
  · rename_i xs hxs
    obtain ⟨bj, hbj, hsafe⟩ := hb
    have hlin := linearFacts_holds hk.2.2.2.2.2
    have hm : ((maxArrayLength : Nat) : Int) = 4294967295 := rfl
    intro atom hat hc
    have hq' : atom.cond = some 0 → (atom.negated = !q) → tagHolds .truthy u = q := by
      intro h0 hneg
      have := hc 0 h0; simp only [push, hneg] at this; cases q <;> simpa using this
    rcases List.mem_cons.mp hat with rfl | hat
    · have hq := hq' rfl rfl
      -- `i ≤ 2^32 - 2`, from any length the other operand holds
      obtain ⟨x, hx⟩ : ∃ x, x ∈ lengthsOf k n := by
        cases hl : lengthsOf k n with
        | nil => exact absurd hl hxs
        | cons x _ => exact ⟨x, by simp⟩
      obtain ⟨_, ls, -, -, hn, hmax⟩ := lengthsOf_sound hx hk
      have hlt := below ls hn hmax hq
      have hi : intValue (push u ρ (i + 1)) = some j := by simp [push, hbj, intValue_num hsafe]
      refine IndexFact.holdsAt_valueFact.mpr ⟨by simp [Linear.Fact.vars, hi], ?_⟩
      show Linear.Form.eval _ _ ≤ _
      simp only [Linear.Form.eval, valuation, hi, Option.getD_some]
      simp [maxArrayLength] at hmax; omega
    · split at hat
      · rename_i h0
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hat
        have hq := hq' rfl rfl
        obtain ⟨s, ls, hs, hl, hn, hmax⟩ := lengthsOf_sound hx hk
        have hlt := below ls hn hmax hq
        have f0 : -j ≤ 0 := by
          have := holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 h0)
          simp only [Linear.Fact.Holds, Linear.Form.eval, hj] at this; omega
        exact ⟨s, ls, bj, j.toNat, by simpa [push] using hs, hl, by simpa [push] using hbj,
          SafeIntegers.indexOfBits_safe hsafe (by omega) (by simp [maxArrayLength] at hmax; omega), by simp; omega⟩
      · cases hat

theorem lengthAtoms_shape {k : Knowledge} {Γ : List (Ty ι)} {t : Tm} (h : lengthAtoms k Γ t ≠ []) :
    ∃ op a b, t = .arith op (.var a) (.var b) := by
  unfold lengthAtoms at h
  split at h
  · exact ⟨_, _, _, rfl⟩
  · exact absurd rfl h

theorem lengthAtoms_holds {k : Knowledge} {Γ : List (Ty ι)} {G : NormalGraph ι} {t : Tm}
    {Ξ T : Fam} {Q : Post} {ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) (hs : SafePost Ξ T Q n W h (instantiate 0 ρ t)) :
    SafePost Ξ T (fun h' u => Q h' u ∧ IndexHolds ε (lengthAtoms k Γ t) (push u ρ) h') n W h
      (instantiate 0 ρ t) := by
  have hval : ∀ i, i < Γ.length → isVal (ρ i) = true := fun i hi =>
    (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1
  by_cases hnil : lengthAtoms k Γ t = []
  · rw [hnil]; exact weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _⟩) hs
  obtain ⟨op, a, b, rfl⟩ := lengthAtoms_shape hnil
  simp only [lengthAtoms] at hnil ⊢
  split
  · rename_i hab
    simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hs ⊢
    refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (arith_run (hval a hab.1) (hval b hab.2) hs)
    obtain ⟨-, rfl, hu⟩ := hq
    have pick : ∀ i, intSlot k.indices i = true →
        ∃ j, valuation ρ i = j ∧ ∃ bj, ρ i = .num bj ∧ SafeIntegers.SafeInt bj j := by
      intro i hi
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (intSlot_sound hk.2.2.2.2.2 hi)
      obtain ⟨bj, hbj, hsafe⟩ := intValue_safe hj
      exact ⟨j, by simp [valuation, hj], bj, hbj, hsafe⟩
    have hrel : ∀ {l q'}, strictAnswer op = some (l, q') → op.relational = true := by
      intro l q' h; cases op <;> simp_all [strictAnswer, Arith.relational]
    split
    · rename_i q hsa
      split
      · rename_i hint
        obtain ⟨j, hj, bj, hbj, hsafe⟩ := pick a hint
        refine lengthPair_holds hk hj (fun ls hn hmax hq' => ?_) ⟨bj, hbj, hsafe⟩
        have hL : SafeIntegers.SafeInt (bitsOfNat ls.length) (ls.length : Int) :=
          ⟨by simp [maxArrayLength] at hmax ⊢; omega, .inl ⟨by omega, by simp⟩⟩
        rw [hbj, hn] at hu
        rw [binop_relational (hrel hsa) hu, SafeIntegers.doubleOrder_safe hsafe hL] at hq'
        exact strictAnswer_sound hsa j ls.length (by simpa using truthy_boolVal hq')
      · exact indexHolds_nil _ _
    · rename_i q hsa
      split
      · rename_i hint
        obtain ⟨j, hj, bj, hbj, hsafe⟩ := pick b hint
        refine lengthPair_holds hk hj (fun ls hn hmax hq' => ?_) ⟨bj, hbj, hsafe⟩
        have hL : SafeIntegers.SafeInt (bitsOfNat ls.length) (ls.length : Int) :=
          ⟨by simp [maxArrayLength] at hmax ⊢; omega, .inl ⟨by omega, by simp⟩⟩
        rw [hbj, hn] at hu
        rw [binop_relational (hrel hsa) hu, SafeIntegers.doubleOrder_safe hL hsafe] at hq'
        exact strictAnswer_sound hsa j ls.length (by simpa using truthy_boolVal hq')
      · exact indexHolds_nil _ _
    · exact indexHolds_nil _ _
  · exact weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _⟩) hs

/-! ## Bitwise mask facts on steps -/

/-- Collect every valid bitmask `m < 2^31` mentioned in a term's kind. -/
def kindMasks : Term.Kind → List Nat
  | .bitMask m => if m < 2 ^ 31 then [m] else []
  | _ => []

/-- Collect every valid bitmask mentioned in a bound variable. -/
def boundMasks : Bound → List Nat
  | .project k _ => kindMasks k
  | .parallel _ _ sh k _ => kindMasks k ++ sh.terms.flatMap fun p => kindMasks p.1.kind
  | .free t => kindMasks t.kind
  | _ => []

/-- Collect every valid bitmask mentioned in a body clause. -/
def bodyClauseMasks : BodyClause → List Nat
  | .clause c => c.vars.flatMap boundMasks
  | .guarded _ _ b => bodyClauseMasks b
  | .either a b => bodyClauseMasks a ++ bodyClauseMasks b

/-- Collect every valid bitmask mentioned in an index fact. -/
def factMasks : IndexFact → List Nat
  | .linear F => F.vars.flatMap fun t => kindMasks t.kind
  | .either a b => factMasks a ++ factMasks b
  | .guarded _ _ _ b => factMasks b
  | .every _ _ start stop body =>
    (start.terms ++ stop.terms).flatMap (fun t => kindMasks t.kind) ++ body.flatMap bodyClauseMasks
  | .atIndex _ _ idx _ body => idx.terms.flatMap (fun p => kindMasks p.1.kind) ++ body.vars.flatMap boundMasks
  | _ => []

/-- All distinct valid masks (`< 2^31`) mentioned across the atoms `as`. -/
def masksOf (as : List IndexAtom) : List Nat :=
  (as.flatMap fun a => factMasks a.fact).eraseDups

theorem masksOf_lt {as : List IndexAtom} {m : Nat} (hm : m ∈ masksOf as) : m < 2 ^ 31 := by
  have hk : ∀ k, m ∈ kindMasks k → m < 2 ^ 31 := fun k h => by
    cases k <;> simp [kindMasks] at h; omega
  have hb : ∀ b, m ∈ boundMasks b → m < 2 ^ 31 := fun b h => by
    cases b with
    | project k _ => exact hk k h
    | parallel _ _ sh k _ =>
      rcases List.mem_append.mp h with h | h
      · exact hk k h
      · obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp h; exact hk _ hp
    | free t => exact hk _ h
    | _ => simp [boundMasks] at h
  have hbc : ∀ B, m ∈ bodyClauseMasks B → m < 2 ^ 31 := by
    intro B
    induction B with
    | clause c =>
      intro h; obtain ⟨b, -, hbm⟩ := List.mem_flatMap.mp h; exact hb b hbm
    | guarded _ _ b ih => exact ih
    | either a b iha ihb =>
      intro h; rcases List.mem_append.mp h with h | h; exact iha h; exact ihb h
  have hf : ∀ F, m ∈ factMasks F → m < 2 ^ 31 := by
    intro F
    induction F with
    | linear G => intro h; obtain ⟨t, -, htm⟩ := List.mem_flatMap.mp h; exact hk _ htm
    | either a b iha ihb => intro h; rcases List.mem_append.mp h with h | h; exact iha h; exact ihb h
    | guarded _ _ _ b ih => exact ih
    | every _ _ start stop body =>
      intro h; rcases List.mem_append.mp h with h | h
      · obtain ⟨t, -, htm⟩ := List.mem_flatMap.mp h; exact hk _ htm
      · obtain ⟨B, -, hBm⟩ := List.mem_flatMap.mp h; exact hbc B hBm
    | atIndex _ _ idx _ body =>
      intro h; rcases List.mem_append.mp h with h | h
      · obtain ⟨p, -, hp⟩ := List.mem_flatMap.mp h; exact hk _ hp
      · obtain ⟨b, -, hbm⟩ := List.mem_flatMap.mp h; exact hb b hbm
    | _ => intro h; simp [factMasks] at h
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hm)
  exact hf a.fact ha

/-- Two linear atoms asserting `t1 = t2`. -/
def termEqAtoms (t1 t2 : Term) : List IndexAtom :=
  [⟨.linear (.le [(t1, 1), (t2, -1)] 0), none, false⟩,
   ⟨.linear (.le [(t1, -1), (t2, 1)] 0), none, false⟩]

/-- Two linear atoms asserting `t = c`. -/
def termConstAtoms (t : Term) (c : Int) : List IndexAtom :=
  [⟨.linear (.le [(t, 1)] c), none, false⟩,
   ⟨.linear (.le [(t, -1)] (-c)), none, false⟩]

theorem termEqAtoms_holds {t1 t2 : Term} {ρ : Env} {h : Heap} {z : Int}
    (h1 : termValue ε ρ h t1 = some z) (h2 : termValue ε ρ h t2 = some z) :
    IndexHolds ε (termEqAtoms t1 t2) ρ h := by
  intro atom hat _
  simp only [termEqAtoms, List.mem_cons, List.not_mem_nil, or_false] at hat
  rcases hat with rfl | rfl
  all_goals
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [h1]; rfl
      · rw [h2]; rfl
    · show Linear.Form.eval _ _ ≤ _
      simp only [Linear.Form.eval, termValuation, h1, h2, Option.getD_some]; omega

theorem termConstAtoms_holds {t : Term} {c : Int} {ρ : Env} {h : Heap}
    (ht : termValue ε ρ h t = some c) :
    IndexHolds ε (termConstAtoms t c) ρ h := by
  intro atom hat _
  simp only [termConstAtoms, List.mem_cons, List.not_mem_nil, or_false] at hat
  rcases hat with rfl | rfl
  all_goals
    refine ⟨fun t' ht' => ?_, ?_⟩
    · simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_singleton] at ht'
      subst ht'; rw [ht]; rfl
    · show Linear.Form.eval _ _ ≤ _
      simp only [Linear.Form.eval, termValuation, ht, Option.getD_some]; omega

/-- Constant integer value of a numeric literal or a slot known equal to a constant. -/
def operandConst (k : Knowledge) : Tm → Option Int
  | .num b => SafeIntegers.safeIntOfBits b
  | .var a => if intSlot k.indices a then knownConstant k a else none
  | _ => none

theorem operandConst_sound {k : Knowledge} {t : Tm} {c : Int} {ρ : Env} {h : Heap}
    (ho : operandConst k t = some c) (hk : Holds k ε ρ h) :
    ∃ b, instantiate 0 ρ t = .num b ∧ SafeIntegers.SafeInt b c := by
  cases t with
  | num b => exact ⟨b, rfl, SafeIntegers.safeIntOfBits_sound ho⟩
  | var a =>
    simp only [operandConst] at ho
    split at ho
    · rename_i hi
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (intSlot_sound hk.2.2.2.2.2 hi)
      obtain ⟨b, hb, hs⟩ := intValue_safe hz
      have hkc := knownConstant_sound ho hk
      simp only [valuation, hz, Option.getD_some] at hkc
      subst hkc
      exact ⟨b, by simp [instantiate, hb], hs⟩
    · cases ho
  | _ => cases ho

theorem binop_bitOr {a b u : Tm} (h : binop .bitOr a b = some u) :
    ∃ x y, a = .num x ∧ b = .num y ∧ u = .num (arithBits .bitOr x y) := by
  unfold binop at h
  simp only [reduceCtorEq, ite_false, Arith.relational, Bool.false_eq_true] at h
  split at h <;> simp_all [bigintArith] <;> exact absurd h.1 (by decide)

/-- Bitmask facts emitted on one side of `r = x & c` (where `x` is a slot and
the other operand denotes constant `c`): exact mask identity `r = bitMask(c, x)`,
idempotence `bitMask(c, r) = r`, and, for every active mask `M ∈ masks`, the
law `bitMask(M, x & c) = bitMask(M & c, x)`, stated as the constant `0` where
`M & c = 0`. -/
def bitAndSideAtoms (masks : List Nat) (x : Nat) (c : Int) : List IndexAtom :=
  (if 0 ≤ c && c < 2 ^ 31 && masks.contains c.toNat then
    let M := c.toNat
    termEqAtoms (.value 0) (.now (.bitMask M) (x + 1) []) ++
    termEqAtoms (.now (.bitMask M) 0 []) (.value 0)
  else []) ++
  (if -2 ^ 31 ≤ c && c < 2 ^ 31 then
    masks.flatMap fun (M : Nat) =>
      if intAnd c (M : Int) == 0 then
        termConstAtoms (.now (.bitMask M) 0 []) 0
      else
        termEqAtoms (.now (.bitMask M) 0 []) (.now (.bitMask (intAnd c (M : Int)).toNat) (x + 1) [])
  else [])

/-- Bitmask facts emitted on one side of `r = x | other`: for every active mask
`M ∈ masks`, when `other` has zero bits under `M` (as a constant or via `k`),
`bitMask(M, r) = bitMask(M, x)`; when `other` sets all bits of `M`,
`bitMask(M, r) = M`. -/
def bitOrSideAtoms (k : Knowledge) (masks : List Nat) (x : Nat) (other : Tm) : List IndexAtom :=
  masks.flatMap fun (M : Nat) =>
    match operandConst k other with
    | some c =>
      if -2 ^ 31 ≤ c && c < 2 ^ 31 then
        if intAnd c (M : Int) == 0 then
          termEqAtoms (.now (.bitMask M) 0 []) (.now (.bitMask M) (x + 1) [])
        else if intAnd c (M : Int) == (M : Int) then
          termConstAtoms (.now (.bitMask M) 0 []) (M : Int)
        else []
      else []
    | none =>
      match other with
      | .var y =>
        if entailsKnown k.indices (.le [(.now (.bitMask M) y [], 1)] 0) then
          termEqAtoms (.now (.bitMask M) 0 []) (.now (.bitMask M) (x + 1) [])
        else []
      | _ => []

/-- Bitwise range bound for `r = a | b`: when both operands are in `[0, 2^k - 1]`
(checked for byte `k = 8` and 16-bit `k = 16`), the result lies in `[0, 2^k - 1]`. -/
def bitOrBoundAtoms (k : Knowledge) (a b : Tm) : List IndexAtom :=
  match operandForm k false a, operandForm k false b with
  | some (fa, ca), some (fb, cb) =>
    if entailsKnown k.indices (valueFact (.le (fa.scale (-1)) ca)) &&
       entailsKnown k.indices (valueFact (.le (fb.scale (-1)) cb)) then
      ([8, 16] : List Nat).flatMap fun bits =>
        let hi : Int := 2 ^ bits - 1
        if entailsKnown k.indices (valueFact (.le fa (hi - ca))) &&
           entailsKnown k.indices (valueFact (.le fb (hi - cb))) then
          [⟨.int 0, none, false⟩,
           ⟨.linear (valueFact (.le [(0, -1)] 0)), none, false⟩,
           ⟨.linear (valueFact (.le [(0, 1)] hi)), none, false⟩]
        else []
    else []
  | _, _ => []

/-- Exact bitmask facts stated of a step's result (slot `0`, inputs shifted by 1). -/
def bitMaskAtoms (Γ : List (Ty ι)) (k : Knowledge) : Tm → List IndexAtom
  | .num b => match SafeIntegers.safeIntOfBits b with
    | some i =>
      if -2 ^ 31 ≤ i && i < 2 ^ 31 then
        (masksOf k.indices).flatMap fun m =>
          termConstAtoms (.now (.bitMask m) 0 []) (intAnd i (m : Int))
      else []
    | none => []
  | .var a =>
    if a < Γ.length then
      (masksOf k.indices).flatMap fun m =>
        if termDefined k.indices (.now (.bitMask m) a []) then
          termEqAtoms (.now (.bitMask m) 0 []) (.now (.bitMask m) (a + 1) [])
        else []
    else []
  | .arith .bitAnd a b =>
    if operandIn Γ a && operandIn Γ b then
      let masks := masksOf k.indices
      ⟨.int 0, none, false⟩ ::
      ((match a, operandConst k b with
       | .var x, some c => bitAndSideAtoms masks x c
       | _, _ => []) ++
      (match operandConst k a, b with
       | some c, .var y => bitAndSideAtoms masks y c
       | _, _ => []))
    else []
  | .arith .bitOr a b =>
    if operandIn Γ a && operandIn Γ b then
      let masks := masksOf k.indices
      ⟨.int 0, none, false⟩ ::
      (bitOrBoundAtoms k a b ++
      (match a with | .var x => bitOrSideAtoms k masks x b | _ => []) ++
      (match b with | .var y => bitOrSideAtoms k masks y a | _ => []))
    else []
  | _ => []

private theorem bitAndSideAtoms_holds {masks : List Nat} {x : Nat} {c : Int}
    {bx by_ : UInt64} {ρ : Env} {h : Heap}
    (hmasks : ∀ m ∈ masks, m < 2 ^ 31)
    (hx : ρ x = .num bx) (hc : SafeIntegers.SafeInt by_ c) :
    IndexHolds ε (bitAndSideAtoms masks x c) (push (.num (arithBits .bitAnd bx by_)) ρ) h := by
  have h1 := SafeIntegers.toInt32_range bx
  have h2 := SafeIntegers.toInt32_range by_
  have hr_and : -2 ^ 31 ≤ intAnd (toInt32 bx) (toInt32 by_) ∧ intAnd (toInt32 bx) (toInt32 by_) < 2 ^ 31 :=
    ArithmeticRules.intAnd_int32 h1 h2
  have hsafe_u : SafeIntegers.SafeInt (arithBits .bitAnd bx by_) (intAnd (toInt32 bx) (toInt32 by_)) := by
    simp only [arithBits]
    exact SafeIntegers.safeInt_int32Bits (by omega)
  have hto32_u : toInt32 (arithBits .bitAnd bx by_) = intAnd (toInt32 bx) (toInt32 by_) :=
    SafeIntegers.toInt32_small hsafe_u hr_and.1 hr_and.2
  unfold bitAndSideAtoms
  refine indexHolds_cat ?_ ?_
  · split
    · rename_i hcr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcr
      have hMlt : c.toNat < 2 ^ 31 := by omega
      have hMc : (c.toNat : Int) = c := by omega
      have hby : toInt32 by_ = (c.toNat : Int) := by
        rw [SafeIntegers.toInt32_small hc (by omega) hcr.1.2, hMc]
      have hval0 : termValue ε (push (.num (arithBits .bitAnd bx by_)) ρ) h (.value 0) =
          some (intAnd (toInt32 bx) (c.toNat : Int)) := by
        simp only [termValue_value, push, intValue_num hsafe_u, hby]
      have hbm_x : termValue ε (push (.num (arithBits .bitAnd bx by_)) ρ) h (.now (.bitMask c.toNat) (x + 1) []) =
          some (intAnd (toInt32 bx) (c.toNat : Int)) := by
        simp only [termValue_nil, push, hx, kindValue, bitMaskOf, hMlt, ite_true]
      have hbm_0 : termValue ε (push (.num (arithBits .bitAnd bx by_)) ρ) h (.now (.bitMask c.toNat) 0 []) =
          some (intAnd (toInt32 bx) (c.toNat : Int)) := by
        simp only [termValue_nil, push, kindValue, bitMaskOf, hMlt, ite_true, hto32_u, hby,
          IndexNumbers.intAnd_idem_mask]
      exact indexHolds_cat (termEqAtoms_holds hval0 hbm_x) (termEqAtoms_holds hbm_0 hval0)
    · exact indexHolds_nil _ _
  · split
    · rename_i hcr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcr
      have hby : toInt32 by_ = c := SafeIntegers.toInt32_small hc hcr.1 hcr.2
      intro atom hat hcd
      obtain ⟨M, hMmem, hma⟩ := List.mem_flatMap.mp hat
      have hMlt := hmasks M hMmem
      have hbm_0 : termValue ε (push (.num (arithBits .bitAnd bx by_)) ρ) h (.now (.bitMask M) 0 []) =
          some (intAnd (toInt32 bx) (intAnd c (M : Int))) := by
        simp only [termValue_nil, push, kindValue, bitMaskOf, hMlt, ite_true, hto32_u, hby,
          IndexNumbers.intAnd_assoc_mask]
      split at hma
      · rename_i hzero
        have hc0 : intAnd c (M : Int) = 0 := beq_iff_eq.mp hzero
        rw [hc0, IndexNumbers.intAnd_zero_right] at hbm_0
        exact termConstAtoms_holds hbm_0 atom hma hcd
      · have hr := IndexNumbers.intAnd_mask_range c M
        have hm' : (((intAnd c (M : Int)).toNat : Nat) : Int) = intAnd c (M : Int) := Int.toNat_of_nonneg hr.1
        have hm'lt : (intAnd c (M : Int)).toNat < 2 ^ 31 := by omega
        have hbm_x : termValue ε (push (.num (arithBits .bitAnd bx by_)) ρ) h
            (.now (.bitMask (intAnd c (M : Int)).toNat) (x + 1) []) =
            some (intAnd (toInt32 bx) (intAnd c (M : Int))) := by
          simp only [termValue_nil, push, hx, kindValue, bitMaskOf, hm'lt, ite_true, hm']
        exact termEqAtoms_holds hbm_0 hbm_x atom hma hcd
    · exact indexHolds_nil _ _

private theorem intOr_int32 {a b : Int} (h1 : -2 ^ 31 ≤ a ∧ a < 2 ^ 31) (h2 : -2 ^ 31 ≤ b ∧ b < 2 ^ 31) :
    -2 ^ 31 ≤ intOr a b ∧ intOr a b < 2 ^ 31 := by
  cases a with
  | ofNat x =>
    have hx : x < 2 ^ 31 := Int.ofNat_lt.mp h1.2
    cases b with
    | ofNat y =>
      have hy : y < 2 ^ 31 := Int.ofNat_lt.mp h2.2
      have := Nat.or_lt_two_pow hx hy
      simp only [intOr, Int.ofNat_eq_natCast]; omega
    | negSucc y =>
      have hy : y < 2 ^ 31 := by omega
      have : y ^^^ (x &&& y) < 2 ^ 31 :=
        Nat.xor_lt_two_pow hy (Nat.lt_of_le_of_lt Nat.and_le_right hy)
      simp only [intOr]; omega
  | negSucc x =>
    have hx : x < 2 ^ 31 := by omega
    cases b with
    | ofNat y =>
      have : x ^^^ (x &&& y) < 2 ^ 31 :=
        Nat.xor_lt_two_pow hx (Nat.lt_of_le_of_lt Nat.and_le_left hx)
      simp only [intOr]; omega
    | negSucc y =>
      have : x &&& y < 2 ^ 31 := Nat.lt_of_le_of_lt Nat.and_le_left hx
      simp only [intOr]; omega

private theorem bitOrSideAtoms_holds {k : Knowledge} {masks : List Nat} {x : Nat} {other : Tm}
    {bx by_ : UInt64} {ρ : Env} {h : Heap}
    (hk : Holds k ε ρ h) (hmasks : ∀ m ∈ masks, m < 2 ^ 31)
    (hx : ρ x = .num bx) (ho : instantiate 0 ρ other = .num by_) :
    IndexHolds ε (bitOrSideAtoms k masks x other) (push (.num (arithBits .bitOr bx by_)) ρ) h := by
  have hr_or := intOr_int32 (SafeIntegers.toInt32_range bx) (SafeIntegers.toInt32_range by_)
  have hsafe_u : SafeIntegers.SafeInt (arithBits .bitOr bx by_) (intOr (toInt32 bx) (toInt32 by_)) := by
    simp only [arithBits]
    exact SafeIntegers.safeInt_int32Bits (by omega)
  have hto32_u : toInt32 (arithBits .bitOr bx by_) = intOr (toInt32 bx) (toInt32 by_) :=
    SafeIntegers.toInt32_small hsafe_u hr_or.1 hr_or.2
  intro atom hat hcd
  simp only [bitOrSideAtoms] at hat
  obtain ⟨M, hMmem, hma⟩ := List.mem_flatMap.mp hat
  have hMlt := hmasks M hMmem
  have hbm_0 : termValue ε (push (.num (arithBits .bitOr bx by_)) ρ) h (.now (.bitMask M) 0 []) =
      some (intOr (intAnd (toInt32 bx) (M : Int)) (intAnd (toInt32 by_) (M : Int))) := by
    simp only [termValue_nil, push, kindValue, bitMaskOf, hMlt, ite_true, hto32_u,
      IndexNumbers.intAnd_intOr_mask]
  have hbm_x : termValue ε (push (.num (arithBits .bitOr bx by_)) ρ) h (.now (.bitMask M) (x + 1) []) =
      some (intAnd (toInt32 bx) (M : Int)) := by
    simp only [termValue_nil, push, hx, kindValue, bitMaskOf, hMlt, ite_true]
  cases hoc : operandConst k other with
  | some c =>
    simp only [hoc] at hma
    obtain ⟨bc, hbc, hsc⟩ := operandConst_sound hoc hk
    rw [ho] at hbc; cases hbc
    split at hma
    · rename_i hcr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcr
      have hby : toInt32 by_ = c := SafeIntegers.toInt32_small hsc hcr.1 hcr.2
      rw [hby] at hbm_0
      split at hma
      · rename_i hz
        rw [beq_iff_eq.mp hz, IndexNumbers.intOr_zero_right_nat (IndexNumbers.intAnd_mask_range _ M).1] at hbm_0
        exact termEqAtoms_holds hbm_0 hbm_x atom hma hcd
      · split at hma
        · rename_i hm
          rw [beq_iff_eq.mp hm, IndexNumbers.intOr_self_mask] at hbm_0
          exact termConstAtoms_holds hbm_0 atom hma hcd
        · cases hma
    · cases hma
  | none =>
    simp only [hoc] at hma
    cases other with
    | var y =>
      simp only at hma
      split at hma
      · rename_i hent
        have hρy : ρ y = .num by_ := by simpa [instantiate] using ho
        have hby_m : termValue ε ρ h (.now (.bitMask M) y []) = some (intAnd (toInt32 by_) (M : Int)) := by
          simp only [termValue_nil, hρy, kindValue, bitMaskOf, hMlt, ite_true]
        have hle := entailsKnown_sound hk.2.2.2.2.2 hent
        simp only [Linear.Fact.Holds, Linear.Form.eval, termValuation, hby_m, Option.getD_some] at hle
        have hge := (IndexNumbers.intAnd_mask_range (toInt32 by_) M).1
        have hzero : intAnd (toInt32 by_) (M : Int) = 0 := by omega
        rw [hzero, IndexNumbers.intOr_zero_right_nat (IndexNumbers.intAnd_mask_range _ M).1] at hbm_0
        exact termEqAtoms_holds hbm_0 hbm_x atom hma hcd
      · cases hma
    | _ => cases hma

private theorem bitOrBoundAtoms_holds {k : Knowledge} {a b : Tm} {bx by_ : UInt64} {ρ : Env} {h : Heap}
    (hk : Holds k ε ρ h) (ha : instantiate 0 ρ a = .num bx) (hb : instantiate 0 ρ b = .num by_) :
    IndexHolds ε (bitOrBoundAtoms k a b) (push (.num (arithBits .bitOr bx by_)) ρ) h := by
  unfold bitOrBoundAtoms
  cases hfa : operandForm k false a with
  | none => exact indexHolds_nil _ _
  | some pa =>
    obtain ⟨fa, ca⟩ := pa
    cases hfb : operandForm k false b with
    | none => exact indexHolds_nil _ _
    | some pb =>
      obtain ⟨fb, cb⟩ := pb
      simp only
      split
      · rename_i hge
        simp only [Bool.and_eq_true] at hge
        obtain ⟨_, bxa, hbxa, hsa⟩ := operandForm_sound hfa hk
        obtain ⟨_, byb, hbyb, hsb⟩ := operandForm_sound hfb hk
        rw [ha] at hbxa; cases hbxa
        rw [hb] at hbyb; cases hbyb
        have hge_a := holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 hge.1)
        have hge_b := holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 hge.2)
        simp only [Linear.Fact.Holds, Linear.Form.eval_scale] at hge_a hge_b
        intro atom hat _
        obtain ⟨bits, hbits, hma⟩ := List.mem_flatMap.mp hat
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbits
        split at hma
        · rename_i hhi
          simp only [Bool.and_eq_true] at hhi
          have hhi_a := holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 hhi.1)
          have hhi_b := holds_valueFact.mp (entailsKnown_sound hk.2.2.2.2.2 hhi.2)
          simp only [Linear.Fact.Holds] at hhi_a hhi_b
          have hpow : (2 : Int) ^ bits < 2 ^ 31 := by rcases hbits with rfl | rfl <;> decide
          have hax : toInt32 bx = Linear.Form.eval (valuation ρ) fa + ca :=
            SafeIntegers.toInt32_small hsa (by omega) (by omega)
          have hby : toInt32 by_ = Linear.Form.eval (valuation ρ) fb + cb :=
            SafeIntegers.toInt32_small hsb (by omega) (by omega)
          have hor := IndexNumbers.intOr_lt_two_pow (a := Linear.Form.eval (valuation ρ) fa + ca)
            (b := Linear.Form.eval (valuation ρ) fb + cb) (k := bits) (by omega) (by omega) (by omega) (by omega)
          have hsafe_u : SafeIntegers.SafeInt (arithBits .bitOr bx by_)
              (intOr (Linear.Form.eval (valuation ρ) fa + ca) (Linear.Form.eval (valuation ρ) fb + cb)) := by
            simp only [arithBits, hax, hby]
            exact SafeIntegers.safeInt_int32Bits (by omega)
          have h0 : intValue (push (.num (arithBits .bitOr bx by_)) ρ 0) =
              some (intOr (Linear.Form.eval (valuation ρ) fa + ca) (Linear.Form.eval (valuation ρ) fb + cb)) :=
            intValue_num hsafe_u
          have hv0 : valuation (push (.num (arithBits .bitOr bx by_)) ρ) 0 =
              intOr (Linear.Form.eval (valuation ρ) fa + ca) (Linear.Form.eval (valuation ρ) fb + cb) := by
            simp [valuation, h0]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hma
          rcases hma with rfl | rfl | rfl
          · show (intValue _).isSome; rw [h0]; rfl
          · refine IndexFact.holdsAt_valueFact.mpr ⟨by simp [Linear.Fact.vars, h0], ?_⟩
            show Linear.Form.eval _ _ ≤ _; simp only [Linear.Form.eval, hv0]; omega
          · refine IndexFact.holdsAt_valueFact.mpr ⟨by simp [Linear.Fact.vars, h0], ?_⟩
            show Linear.Form.eval _ _ ≤ _; simp only [Linear.Form.eval, hv0]; omega
        · cases hma
      · exact indexHolds_nil _ _

theorem bitMaskAtoms_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {t : Tm}
    {Ξ T : Fam} {Q : Post} {ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) (hs : SafePost Ξ T Q n W h (instantiate 0 ρ t)) :
    SafePost Ξ T (fun h' u => Q h' u ∧ IndexHolds ε (bitMaskAtoms Γ k t) (push u ρ) h') n W h
      (instantiate 0 ρ t) := by
  have hval : ∀ i, i < Γ.length → isVal (ρ i) = true := fun i hi =>
    (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1
  have none_case : SafePost Ξ T (fun h' u => Q h' u ∧ IndexHolds ε [] (push u ρ) h') n W h (instantiate 0 ρ t) :=
    weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _⟩) hs
  cases t with
  | num b =>
    simp only [bitMaskAtoms]
    cases hi : SafeIntegers.safeIntOfBits b with
    | none => exact none_case
    | some i =>
      simp only
      split
      · rename_i hir
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hir
        simp only [instantiate] at hs ⊢
        refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (value_run rfl hs)
        obtain ⟨-, rfl, rfl⟩ := hq
        have hto : toInt32 b = i := SafeIntegers.toInt32_small (SafeIntegers.safeIntOfBits_sound hi) hir.1 hir.2
        intro atom hat hcd
        obtain ⟨m, hm, hma⟩ := List.mem_flatMap.mp hat
        have hmlt := masksOf_lt hm
        have hbm : termValue ε (push (.num b) ρ) h' (.now (.bitMask m) 0 []) = some (intAnd i (m : Int)) := by
          simp only [termValue_nil, push, kindValue, bitMaskOf, hmlt, ite_true, hto]
        exact termConstAtoms_holds hbm atom hma hcd
      · exact none_case
  | var a =>
    simp only [bitMaskAtoms]
    split
    · rename_i ha
      simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hs ⊢
      refine weaken (fun h' u hq => ⟨hq.1, ?_⟩) (value_run (hval a ha) hs)
      obtain ⟨-, rfl, rfl⟩ := hq
      intro atom hat hcd
      obtain ⟨m, hm, hma⟩ := List.mem_flatMap.mp hat
      split at hma
      · rename_i hd
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (termDefined_sound hk.2.2.2.2.2 hd)
        have h0 : termValue ε (push (ρ a) ρ) h' (.now (.bitMask m) 0 []) = some z := hz
        have ha1 : termValue ε (push (ρ a) ρ) h' (.now (.bitMask m) (a + 1) []) = some z := hz
        exact termEqAtoms_holds h0 ha1 atom hma hcd
      · cases hma
    · exact none_case
  | arith op a b =>
    cases op with
    | bitAnd =>
      simp only [bitMaskAtoms]
      split
      · rename_i hin
        simp only [Bool.and_eq_true] at hin
        simp only [instantiate] at hs ⊢
        refine weaken (fun h' u hq => ⟨hq.1, ?_⟩)
          (arith_run (operandIn_value hval hin.1) (operandIn_value hval hin.2) hs)
        obtain ⟨-, rfl, hu⟩ := hq
        obtain ⟨bx, by_, hbx, hby, rfl⟩ := binop_bitAnd hu
        intro atom hma hcd
        rcases List.mem_cons.mp hma with rfl | hma
        · have hr := ArithmeticRules.intAnd_int32 (SafeIntegers.toInt32_range bx) (SafeIntegers.toInt32_range by_)
          have hsafe : SafeIntegers.SafeInt (arithBits .bitAnd bx by_) (intAnd (toInt32 bx) (toInt32 by_)) := by
            simp only [arithBits]; exact SafeIntegers.safeInt_int32Bits (by omega)
          simp [IndexFact.HoldsAt, push, intValue_num hsafe]
        · refine (indexHolds_cat ?_ ?_) atom hma hcd
          · cases a with
            | var x =>
              cases hoc : operandConst k b with
              | none => exact indexHolds_nil _ _
              | some c =>
                obtain ⟨bc, hbc, hsc⟩ := operandConst_sound hoc hk
                rw [hby] at hbc; cases hbc
                exact bitAndSideAtoms_holds (fun _ h => masksOf_lt h) (by simpa [instantiate] using hbx) hsc
            | _ => exact indexHolds_nil _ _
          · cases hoc : operandConst k a with
            | none => exact indexHolds_nil _ _
            | some c =>
              cases b with
              | var y =>
                obtain ⟨bc, hbc, hsc⟩ := operandConst_sound hoc hk
                rw [hbx] at hbc; cases hbc
                have hcomm : arithBits .bitAnd bx by_ = arithBits .bitAnd by_ bx := by
                  simp only [arithBits]
                  have hcb : intAnd (toInt32 bx) (toInt32 by_) = intAnd (toInt32 by_) (toInt32 bx) := by
                    cases toInt32 bx <;> cases toInt32 by_ <;>
                      simp [intAnd, Nat.and_comm, Nat.or_comm]
                  rw [hcb]
                rw [hcomm]
                exact bitAndSideAtoms_holds (fun _ h => masksOf_lt h) (by simpa [instantiate] using hby) hsc
              | _ => exact indexHolds_nil _ _
      · exact none_case
    | bitOr =>
      simp only [bitMaskAtoms]
      split
      · rename_i hin
        simp only [Bool.and_eq_true] at hin
        simp only [instantiate] at hs ⊢
        refine weaken (fun h' u hq => ⟨hq.1, ?_⟩)
          (arith_run (operandIn_value hval hin.1) (operandIn_value hval hin.2) hs)
        obtain ⟨-, rfl, hu⟩ := hq
        obtain ⟨bx, by_, hbx, hby, rfl⟩ := binop_bitOr hu
        intro atom hma hcd
        rcases List.mem_cons.mp hma with rfl | hma
        · have hr := intOr_int32 (SafeIntegers.toInt32_range bx) (SafeIntegers.toInt32_range by_)
          have hsafe : SafeIntegers.SafeInt (arithBits .bitOr bx by_) (intOr (toInt32 bx) (toInt32 by_)) := by
            simp only [arithBits]; exact SafeIntegers.safeInt_int32Bits (by omega)
          simp [IndexFact.HoldsAt, push, intValue_num hsafe]
        · refine (indexHolds_cat (indexHolds_cat (bitOrBoundAtoms_holds hk hbx hby) ?_) ?_) atom hma hcd
          · cases a with
            | var x =>
              exact bitOrSideAtoms_holds hk (fun _ h => masksOf_lt h) (by simpa [instantiate] using hbx) hby
            | _ => exact indexHolds_nil _ _
          · cases b with
            | var y =>
              have hcomm : arithBits .bitOr bx by_ = arithBits .bitOr by_ bx := by
                simp only [arithBits]
                have hcb : intOr (toInt32 bx) (toInt32 by_) = intOr (toInt32 by_) (toInt32 bx) := by
                  cases toInt32 bx <;> cases toInt32 by_ <;>
                    simp [intOr, Nat.and_comm, Nat.or_comm]
                rw [hcb]
              rw [hcomm]
              exact bitOrSideAtoms_holds hk (fun _ h => masksOf_lt h) (by simpa [instantiate] using hby) hbx
            | _ => exact indexHolds_nil _ _
      · exact none_case
    | _ => exact none_case
  | _ => exact none_case

/-! ## The write at a checked index -/

/-- **A write at an index at most the spine's length** (`setElem-bounded`),
carrying `PlainNew h.length U` (any newly allocated element cell has `owner = none`). -/
theorem boundedWrite_safe_plain [DecidableEq ι] {Ξ : Fam} {G : NormalGraph ι} {R S E : Ty ι}
    {fs : List (Stored (Ty ι))} {vs : List (PropKey × Ty ι)} {os : List (OptionalField (Ty ι))}
    {ms : List (MethodMembers.Sig (Ty ι))}
    {ks : List KeyBound} {st : List PropKey} {pr : ArrayPresence} {sr : StorageRole}
    (hr : Represents G R (.refs fs [] vs os ms ks st)) (hm : (arraySpineKey, sr, S) ∈ fs)
    (hS : Represents G S (.list ⟨[], [], some E, false, pr⟩ []))
    {obj vv : Tm} {s : Nat} {ls : List (Option Nat)} {b : UInt64} {i : Nat} {n : Nat} {W : WorldT n} {h : Heap}
    (hobj : meaning G R n W obj) (hs : Footprints.spineOf obj = some s) (hl : h[s]? = some (.arr ls))
    (hb : indexOfBits b = some i) (hi : i ≤ ls.length)
    (hv : meaning G E n W vv) (hw : WorldAdm W) (hh : HeapOk n W h) (hsrc : isSourceVal vv = true)
    (href : RefsOk W (.writeAt arraySpineKey obj (.setElem (.readAt arraySpineKey obj) (.num b) vv))) :
    Safe Ξ (fun j U v => nulT j U v ∧ PlainNew h.length U) n W h
      (.writeAt arraySpineKey obj (.setElem (.readAt arraySpineKey obj) (.num b) vv)) := by
  obtain ⟨flds, l, c, oid, rfl, hf, hlc, hag⟩ :=
    recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S, hm, rfl⟩) ((represents_raw hr n W _) hobj).1.1
  have hsl : s = l := by
    simp only [Footprints.spineOf, Footprints.fieldsOf] at hs
    rw [hf] at hs; cases hs; rfl
  subst hsl
  have hvval := (meaning_value hv).1
  have hC : CtxRefs (Tm.writeAt arraySpineKey (.objAt flds .absent oid)) := by ctx_refs
  cases n with
  | zero => exact href
  | succ p =>
    obtain ⟨w, hwv, hwc⟩ := hh.1.2 s c hlc
    rw [hl] at hwv; cases hwv
    have hspine : meaning G S p (trunc p (Nat.le_succ p) W) (.arr ls) := (hag p (by omega) _ _).mp (hwc p (by omega))
    have hv' : meaning G E p (trunc p (Nat.le_succ p) W) vv := (meaning_adm G E).down_le (p + 1) p (by omega) W vv hv
    have hpos : positionTy (⟨[], [], some E, false, pr⟩ : Tuple (Ty ι)) i = some E := by
      simp [positionTy]
    have hframe : RefsOk (trunc p (Nat.le_succ p) W) (.writeAt arraySpineKey (.objAt flds .absent oid) .undef) :=
      RefsOk_trunc _ (hC.frame (t := .setElem (.readAt arraySpineKey (.objAt flds .absent oid)) (.num b) vv) href)
    have hset : RefsOk (trunc p (Nat.le_succ p) W) (.setElem (.arr ls) (.num b) vv) := by
      have hvr : RefsOk W vv := fun r hr => href r (by simp [refs, hr])
      intro r hr
      simp only [refs, List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact read_value_refs hh hl r hr
      · simp at hr
      · exact RefsOk_trunc _ hvr r hr
    refine ⟨href, Or.inr ⟨trunc p (Nat.le_succ p) W, h, _, WExt_refl _, WorldAdm_trunc _ hw,
      .writeC2 rfl (.setC1 (.readField hf hl)), HeapOk_trunc p W h hh, ?_⟩⟩
    apply Safe_bind (.writeAt arraySpineKey (.objAt flds .absent oid)) (Step.writeC2 rfl) (Raises.writeC2 rfl) hC
      p _ h _ (WorldAdm_trunc _ hw) (HeapOk_trunc p W h hh) hframe
      (setElem_spine_safe_plain hS rfl hpos hb hi hspine (WorldAdm_trunc _ hw) (HeapOk_trunc p W h hh) hvval hv' hsrc hset)
    intro j hj U hx hu heap av hok hav ⟨ha', hpn⟩ hvr
    have hfin : RefsOk U (.writeAt arraySpineKey (.objAt flds .absent oid) av) :=
      hC.ok hvr (RefsOk_mono hx (RefsOk_trunc _ hframe))
    have hobjp : meaning G R p (trunc p (Nat.le_succ p) W) (.objAt flds .absent oid) :=
      (meaning_adm G R).down_le (p + 1) p (by omega) W _ hobj
    have hobj' : meaning G R j U (.objAt flds .absent oid) :=
      (meaning_adm G R).mono j _ U hx _ ((meaning_adm G R).down_le p j hj _ _ hobjp)
    obtain ⟨flds', l', c', oid', heq, hf', hl', hag'⟩ :=
      recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S, hm, rfl⟩) ((represents_raw hr j U _) hobj').1.1
    cases heq
    have hcat : ∀ r, roleAt U l' = some r → Cat r av := by
      intro r hr
      have hslot : RefOk U (.slot arraySpineKey l') := hfin _ (by
        simp only [refs, List.mem_append, objRefs, List.mem_cons, List.mem_map]
        exact .inl (.inr ⟨(arraySpineKey, l'), lookup_mem_pair hf', rfl⟩))
      simp only [RefOk, hr] at hslot
      obtain ⟨ls', rfl, -⟩ := ((represents_raw hS j U av) ha').1
      cases r with
      | mk b o =>
        cases b with
        | spine k =>
          cases k with
          | array => exact ⟨ls', rfl⟩
          | view fm N => simp [SlotRole] at hslot
        | _ => simp [SlotRole] at hslot
    have hwr := write_rule (Ξ := Ξ) (meaning_adm G S) j U heap l' av hav hu hok hf' hl' hag' ha' hcat hfin
    refine Safe.plainNew_lift hok hpn
      (Safe.plainNew_of_no_grow
        (P := fun t => t = .writeAt arraySpineKey (.objAt flds .absent oid) av ∨ isVal t = true)
        (fun h₀ t₀ h₁ t₁ _ _ hpt st => ?_) hu hok (.inl rfl) hwr)
    rcases hpt with rfl | hv₀
    · cases st with
      | writeC1 s => exact absurd s (value_no_step rfl)
      | writeC2 _ s => exact absurd s (value_no_step hav)
      | writeField _ _ _ => exact ⟨List.length_set, .inr rfl⟩
    · exact absurd st (value_no_step hv₀)

/-- **A write at an index at most the spine's length** (`setElem-bounded`).
The object `obj` is a record whose spine field, invariant, holds a
homogeneous writable spine; that spine, at its location now, has `ls`, and
`b` is an index `i ≤ |ls|`. The write reads the spine, lands on a present
element or appends (`setElem_spine_safe`), and writes the spine it yields,
which meets the field's contract, back. -/
theorem boundedWrite_safe [DecidableEq ι] {Ξ : Fam} {G : NormalGraph ι} {R S E : Ty ι}
    {fs : List (Stored (Ty ι))} {vs : List (PropKey × Ty ι)} {os : List (OptionalField (Ty ι))}
    {ms : List (MethodMembers.Sig (Ty ι))}
    {ks : List KeyBound} {st : List PropKey} {pr : ArrayPresence} {sr : StorageRole}
    (hr : Represents G R (.refs fs [] vs os ms ks st)) (hm : (arraySpineKey, sr, S) ∈ fs)
    (hS : Represents G S (.list ⟨[], [], some E, false, pr⟩ []))
    {obj vv : Tm} {s : Nat} {ls : List (Option Nat)} {b : UInt64} {i : Nat} {n : Nat} {W : WorldT n} {h : Heap}
    (hobj : meaning G R n W obj) (hs : Footprints.spineOf obj = some s) (hl : h[s]? = some (.arr ls))
    (hb : indexOfBits b = some i) (hi : i ≤ ls.length)
    (hv : meaning G E n W vv) (hw : WorldAdm W) (hh : HeapOk n W h) (hsrc : isSourceVal vv = true)
    (href : RefsOk W (.writeAt arraySpineKey obj (.setElem (.readAt arraySpineKey obj) (.num b) vv))) :
    Safe Ξ nulT n W h (.writeAt arraySpineKey obj (.setElem (.readAt arraySpineKey obj) (.num b) vv)) :=
  Safe_mono n (fun _ _ _ _ h => h.1) W h _
    (boundedWrite_safe_plain hr hm hS hobj hs hl hb hi hv hw hh hsrc href)

/-- The complete element-write execution consumes a postcondition for
both possible updates: an existing element cell followed by the spine
write, or a fresh cell followed by the spine write. -/
theorem elementWrite_post {Ξ T : Fam} {P : Heap → Prop}
    {h : Heap} {flds : List (PropKey × Nat)} {cd : CallCode} {oid target : Nat}
    {xs : List (Option Nat)} {b : UInt64} {value : Val} {n W}
    (hfield : flds.lookup arraySpineKey = some target)
    (hxs : h[target]? = some (.arr xs)) (hv : isVal value = true)
    (hpresent : ∀ cell, elemLoc xs b = some cell →
      P ((h.set cell value).set target (.arr xs)))
    (hfresh : ∀ i, indexOfBits b = some i → elemLoc xs b = none →
      P ((h ++ [value]).set target (.arr (placeAt xs i h.length))))
    (hs : Safe Ξ T n W h (.writeAt arraySpineKey (.objAt flds cd oid)
      (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value))) :
    SafePost Ξ T (fun h' _ => P h') n W h
      (.writeAt arraySpineKey (.objAt flds cd oid)
        (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value)) := by
  cases n with
  | zero => assumption
  | succ n1 =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hbad, _⟩ | hr) | ⟨U1, h1, t1, hx1, hu1, step1, hh1, hs1⟩
    · simp [isVal] at hbad
    · exact .inl (.inr hr)
    obtain ⟨u, hu, rfl, rfl⟩ := ExpressionEffects.elem_read_inv hfield step1
    rw [hxs] at hu; cases hu
    refine .inr ⟨U1, h, _, hx1, hu1, step1, hh1, ?_⟩
    cases n1 with
    | zero => assumption
    | succ n2 =>
      obtain ⟨hrf, hs1⟩ := hs1
      refine ⟨hrf, ?_⟩
      rcases hs1 with (⟨hbad, _⟩ | hr) | ⟨U2, h2, t2, hx2, hu2, step2, hh2, hs2⟩
      · simp [isVal] at hbad
      · exact .inl (.inr hr)
      obtain ⟨b', xs', hb, hls, hcase⟩ := ExpressionEffects.elem_set_inv rfl rfl rfl hv step2
      cases hb; cases hls
      rcases hcase with ⟨cell, hc, rfl, rfl⟩ | ⟨i, hi, hn, rfl, rfl⟩
      · exact .inr ⟨U2, _, _, hx2, hu2, step2, hh2,
          (ExpressionEffects.write_back_post hfield (hpresent cell hc) hs2).post⟩
      · exact .inr ⟨U2, _, _, hx2, hu2, step2, hh2,
          (ExpressionEffects.write_back_post hfield (hfresh i hi hn) hs2).post⟩

/-- Whether an unconditional atom bounds a slot of `i`'s class by the spine of
an array of `a`'s class, strictly where `strict`. -/
def boundAtom (k : Knowledge) (a i : Nat) (strict : Bool) : Bool :=
  k.indices.any fun atom => atom.cond.isNone && match atom.fact with
    | .bound x i' st => (HeapLinks.aliases k.links a).contains x && (HeapLinks.aliases k.links i).contains i' &&
        (st || !strict)
    | _ => false

theorem boundAtom_sound {k : Knowledge} {a i : Nat} {strict : Bool} {ρ h} (hc : boundAtom k a i strict = true)
    (hk : Holds k ε ρ h) :
    ∃ s ls b idx, Footprints.spineOf (ρ a) = some s ∧ h[s]? = some (.arr ls) ∧ ρ i = .num b ∧
      indexOfBits b = some idx ∧ idx + (if strict then 1 else 0) ≤ ls.length := by
  obtain ⟨atom, ha, hm⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
  obtain ⟨hnone, hf⟩ := hm
  have hat := hk.2.2.2.2.2 atom ha fun b hb => by rw [hnone] at hb; cases hb
  cases hfact : atom.fact with
  | bound x i' st =>
    rw [hfact] at hf hat
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hf
    obtain ⟨⟨hx, hi⟩, hst⟩ := hf
    rw [← HeapLinks.aliases_eq hk.2.2.1 hx, ← HeapLinks.aliases_eq hk.2.2.1 hi]
    obtain ⟨s, ls, b, idx, hs, hl, hb, hidx, hle⟩ := hat
    exact ⟨s, ls, b, idx, hs, hl, hb, hidx, by cases st <;> cases strict <;> simp_all <;> omega⟩
  | index _ => rw [hfact] at hf; cases hf
  | length _ _ => rw [hfact] at hf; cases hf
  | int _ => rw [hfact] at hf; cases hf
  | linear _ => rw [hfact] at hf; cases hf
  | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => rw [hfact] at hf; cases hf

/-- Whether the linear facts bound a slot `i` by the length of the spine of an
array of `a`'s class (`HeapKnowledge.lengthBound`). -/
def linearBound (k : Knowledge) (a i : Nat) (strict : Bool) : Bool :=
  lengthBound (HeapLinks.aliases k.links a) k.indices i strict

theorem linearBound_sound {k : Knowledge} {a i : Nat} {strict : Bool} {ρ h} (hc : linearBound k a i strict = true)
    (hk : Holds k ε ρ h) :
    ∃ s ls b idx, Footprints.spineOf (ρ a) = some s ∧ h[s]? = some (.arr ls) ∧ ρ i = .num b ∧
      indexOfBits b = some idx ∧ idx + (if strict then 1 else 0) ≤ ls.length :=
  lengthBound_sound (fun _ hy => HeapLinks.aliases_eq hk.2.2.1 hy) hc hk.2.2.2.2.2

/-- Whether a slot of `i`'s class holds an index at most the length of the
spine of an array of `a`'s class: a bound atom states it, or the linear facts do. -/
def bounded (k : Knowledge) (a i : Nat) (strict : Bool) : Bool := boundAtom k a i strict || linearBound k a i strict

theorem bounded_sound {k : Knowledge} {a i : Nat} {strict : Bool} {ρ h} (hc : bounded k a i strict = true)
    (hk : Holds k ε ρ h) :
    ∃ s ls b idx, Footprints.spineOf (ρ a) = some s ∧ h[s]? = some (.arr ls) ∧ ρ i = .num b ∧
      indexOfBits b = some idx ∧ idx + (if strict then 1 else 0) ≤ ls.length := by
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · exact boundAtom_sound hc hk
  · exact linearBound_sound hc hk

/-- The slots of a write at a run-time index: `x.[] := x.[]⟦k ↦ v⟧`. -/
def boundedSlots : Tm → Option (Nat × Nat × Nat)
  | .writeAt f (.var a) (.setElem (.readAt f' (.var a')) (.var i) (.var v)) =>
    if f = arraySpineKey ∧ f' = arraySpineKey ∧ a = a' then some (a, i, v) else none
  | _ => none

theorem boundedSlots_eq {t : Tm} {a i v : Nat} (h : boundedSlots t = some (a, i, v)) :
    t = .writeAt arraySpineKey (.var a) (.setElem (.readAt arraySpineKey (.var a)) (.var i) (.var v)) := by
  unfold boundedSlots at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      cases h; rfl
    · cases h
  · cases h

/-- The spine's element type of a homogeneous writable array type: its type a
record whose invariant spine field holds one list contract of no required
or optional position. -/
def writableElement (G : NormalGraph ι) (R : Ty ι) : Option (Ty ι) :=
  match expand G R with
  | [.refs fs [] _ _ _ _ _] => match (Stored.views fs).lookup arraySpineKey with
    | some S => match expand G S with
      | [.list ⟨[], [], some E, false, _⟩ []] => some E
      | _ => none
    | none => none
  | _ => none

theorem writableElement_sound {G : NormalGraph ι} {R E : Ty ι} (h : writableElement G R = some E) :
    ∃ fs vs os ms ks st sr S pr, Represents G R (.refs fs [] vs os ms ks st) ∧ (arraySpineKey, sr, S) ∈ fs ∧
      Represents G S (.list ⟨[], [], some E, false, pr⟩ []) := by
  unfold writableElement at h
  split at h
  · rename_i fs vs os ms ks st hR
    split at h
    · rename_i S hS
      split at h
      · rename_i pr hE
        cases h
        obtain ⟨sr, hm⟩ := Stored.mem_views.mp (PositiveRules.mem_of_lookup hS)
        exact ⟨fs, vs, os, ms, ks, st, sr, S, pr, hR, hm, hE⟩
      · cases h
    · cases h
  · cases h

/-- Whether the write of a step's evidence is admitted (`setElem-bounded`):
its term `x.[] := x.[]⟦k ↦ v⟧` at the evidence's slots, `x` a homogeneous
writable array whose element type the value's type is below by `sub` and is
an element's payload (`Payload`), the knowledge bounding `k` by `x`'s spine,
and its type `null`. -/
@[nospecialize] def boundedWriteCheck [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (j : Sequent ι) (k : Knowledge) (a i v : Nat) (sub : PositiveCertificates.SubtypeChoices ι) : Bool :=
  boundedSlots j.term == some (a, i, v) && decide (i < j.context.length) &&
    (match j.context[a]?, j.context[v]? with
     | some R, some V => match writableElement G R with
       | some E => PositiveCertificates.checkUsing G images V E sub && PositiveRules.tyIn G .source E
       | none => false
     | _, _ => false) &&
    bounded k a i false && (expand G j.type == [.nul])

theorem boundedWrite_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' u => Holds (HeapExpressionRules.ordinaryOutput k) ε (push u ρ) h') n W h (instantiate 0 ρ j.term) := by
  simp only [boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, -⟩, htypes⟩, hbd⟩, hnul⟩ := hc
  rw [boundedSlots_eq hslots] at href ⊢
  split at htypes
  · rename_i R V hR hV
    split at htypes
    · rename_i E hE
      obtain ⟨fs, vs, os, ms, ks, st, _, S, pr, hrep, hm, hS⟩ := writableElement_sound hE
      obtain ⟨s, ls, b, idx, hs, hl, hb, hidx, hle⟩ := bounded_sound hbd hk
      have hv : meaning G E n W (ρ v) := PositiveCertificates.acceptedUsing (Bool.and_eq_true _ _ |>.mp htypes).1 n W _ (he.2 v V hV)
      have hsafe := boundedWrite_safe (Ξ := excOf G) hrep hm hS (he.2 a R hR) hs hl hidx (by simpa using hle) hv hw hh
        (tyIn_sound (G.sorted G.env) (Bool.and_eq_true _ _ |>.mp htypes).2 hv).1
        (by simpa [instantiate, hb] using href)
      simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hb]
      apply HeapObservations.of_value_property (fun _ _ _ u _ => ?_)
      · exact Safe_mono n (fun m _ X u hu => (represents_back (c := .nul) hnul m X u) hu) W h _ hsafe
      · exact HeapExpressionRules.ordinaryOutput_holds hk u _
    · cases htypes
  · cases htypes

theorem boundedWrite_sound_plain [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    Safe (excOf G) (fun m U u => meaning G j.type m U u ∧ PlainNew h.length U) n W h (instantiate 0 ρ j.term) := by
  simp only [boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, -⟩, htypes⟩, hbd⟩, hnul⟩ := hc
  rw [boundedSlots_eq hslots] at href ⊢
  split at htypes
  · rename_i R V hR hV
    split at htypes
    · rename_i E hE
      obtain ⟨fs, vs, os, ms, ks, st, _, S, pr, hrep, hm, hS⟩ := writableElement_sound hE
      obtain ⟨s, ls, b, idx, hs, hl, hb, hidx, hle⟩ := bounded_sound hbd hk
      have hv : meaning G E n W (ρ v) := PositiveCertificates.acceptedUsing (Bool.and_eq_true _ _ |>.mp htypes).1 n W _ (he.2 v V hV)
      have hsafe := boundedWrite_safe_plain (Ξ := excOf G) hrep hm hS (he.2 a R hR) hs hl hidx (by simpa using hle) hv hw hh
        (tyIn_sound (G.sorted G.env) (Bool.and_eq_true _ _ |>.mp htypes).2 hv).1
        (by simpa [instantiate, hb] using href)
      simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hb]
      exact Safe_mono n (fun m _ X u ⟨hu, hpn⟩ => ⟨(represents_back (c := .nul) hnul m X u) hu, hpn⟩) W h _ hsafe
    · cases htypes
  · cases htypes

/-! ## A read at a checked index -/

/-- The element type at index `idx` (or at any index when `idx = none`, for a
homogeneous array) of a record whose spine field (invariant or readonly view)
holds one non-sparse list contract. -/
def readableElement (G : NormalGraph ι) (R : Ty ι) (idx : Option Nat) : Option (Ty ι) :=
  match expand G R with
  | [.refs fs [] vs _ _ _ _] =>
    let spine := match (Stored.views fs).lookup arraySpineKey with
      | some S => some S
      | none => vs.lookup arraySpineKey
    match spine with
    | some S => match expand G S with
      | [.list T []] =>
        if T.presence == .sparse then none
        else match idx with
          | some k => positionTy T k
          | none => if T.required.isEmpty && T.optional.isEmpty then T.rest else none
      | _ => none
    | none => none
  | _ => none

private theorem readableElement_spine {G : NormalGraph ι} {S E : Ty ι} {idx : Option Nat}
    (h : (match expand G S with
      | [.list T []] =>
        if T.presence == .sparse then none
        else match idx with
          | some k => positionTy T k
          | none => if T.required.isEmpty && T.optional.isEmpty then T.rest else none
      | _ => none) = some E) :
    ∃ T, Represents G S (.list T []) ∧ T.presence ≠ .sparse ∧
      (∀ k, idx = some k → positionTy T k = some E) ∧
      (idx = none → T.required = [] ∧ T.optional = [] ∧ T.rest = some E) := by
  cases hS : expand G S with
  | nil => simp [hS] at h
  | cons c cs =>
    cases cs with
    | cons _ _ => simp [hS] at h
    | nil =>
      cases c with
      | list T rest =>
        cases rest with
        | cons _ _ => simp [hS] at h
        | nil =>
          simp only [hS] at h
          by_cases hpr : T.presence = .sparse
          · simp [hpr] at h
          · simp only [beq_iff_eq, hpr, ite_false] at h
            cases idx with
            | some k =>
              exact ⟨T, hS, hpr, fun k' hk => (by cases hk; exact h), fun hn => (by cases hn)⟩
            | none =>
              by_cases hro : T.required.isEmpty && T.optional.isEmpty
              · simp only [hro, ite_true] at h
                simp only [Bool.and_eq_true, List.isEmpty_iff] at hro
                exact ⟨T, hS, hpr, fun _ hk => (by cases hk), fun _ => ⟨hro.1, hro.2, h⟩⟩
              · simp [hro] at h
      | _ => simp [hS] at h

theorem readableElement_sound {G : NormalGraph ι} {R E : Ty ι} {idx : Option Nat}
    (h : readableElement G R idx = some E) :
    ∃ fs vs os ms ks st S T, Represents G R (.refs fs [] vs os ms ks st) ∧
      ((∃ sr, (arraySpineKey, sr, S) ∈ fs) ∨ (arraySpineKey, S) ∈ vs) ∧
      Represents G S (.list T []) ∧ T.presence ≠ .sparse ∧
      (∀ k, idx = some k → positionTy T k = some E) ∧
      (idx = none → T.required = [] ∧ T.optional = [] ∧ T.rest = some E) := by
  unfold readableElement at h
  cases hR : expand G R with
  | nil => simp [hR] at h
  | cons c cs =>
    cases cs with
    | cons _ _ => simp [hR] at h
    | nil =>
      cases c with
      | refs fs rest vs os ms ks st =>
        cases rest with
        | cons _ _ => simp [hR] at h
        | nil =>
          simp only [hR] at h
          cases hlook : (Stored.views fs).lookup arraySpineKey with
          | some S =>
            simp only [hlook] at h
            obtain ⟨T, hS, hpr, hpos1, hpos2⟩ := readableElement_spine h
            obtain ⟨sr, hm⟩ := Stored.mem_views.mp (PositiveRules.mem_of_lookup hlook)
            exact ⟨fs, vs, os, ms, ks, st, S, T, hR, .inl ⟨sr, hm⟩, hS, hpr, hpos1, hpos2⟩
          | none =>
            simp only [hlook] at h
            cases hview : vs.lookup arraySpineKey with
            | some S =>
              simp only [hview] at h
              obtain ⟨T, hS, hpr, hpos1, hpos2⟩ := readableElement_spine h
              exact ⟨fs, vs, os, ms, ks, st, S, T, hR, .inr (PositiveRules.mem_of_lookup hview), hS, hpr, hpos1, hpos2⟩
            | none => simp [hview] at h
      | _ => simp [hR] at h

/-- A spine element read `x.[][k]` at a variable slot or numeric literal. -/
def boundedReadSlots : Tm → Option (Nat × Sum Nat UInt64)
  | .elemAt (.readAt f (.var a)) (.var i) => if f = arraySpineKey then some (a, .inl i) else none
  | .elemAt (.readAt f (.var a)) (.num b) => if f = arraySpineKey then some (a, .inr b) else none
  | _ => none

/-- **A read at an index strictly below a non-sparse spine's length.**
The object `obj` is a record whose spine field (invariant or readonly view)
holds a non-sparse list contract; at its location now the spine has `ls` and
`idx < ls.length`. Reading at `idx` lands on a present element meeting `E` or,
for a readable spine, a hole where `undefined` meets `E`. -/
theorem boundedRead_safe [DecidableEq ι] {Ξ : Fam} {G : NormalGraph ι} {R S E : Ty ι}
    {fs : List (Stored (Ty ι))} {vs : List (PropKey × Ty ι)} {os : List (OptionalField (Ty ι))}
    {ms : List (MethodMembers.Sig (Ty ι))} {ks : List KeyBound} {st : List PropKey}
    {T : Tuple (Ty ι)}
    (hr : Represents G R (.refs fs [] vs os ms ks st))
    (hm : (∃ sr, (arraySpineKey, sr, S) ∈ fs) ∨ (arraySpineKey, S) ∈ vs)
    (hS : Represents G S (.list T [])) (hpr : T.presence ≠ .sparse)
    {obj : Tm} {s : Nat} {ls : List (Option Nat)} {b : UInt64} {idx : Nat}
    {n : Nat} {W : WorldT n} {h : Heap}
    (hpos : positionTy T idx = some E)
    (hobj : meaning G R n W obj) (hs : Footprints.spineOf obj = some s) (hl : h[s]? = some (.arr ls))
    (hb : indexOfBits b = some idx) (hi : idx < ls.length)
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (.elemAt (.readAt arraySpineKey obj) (.num b))) :
    Safe Ξ (meaning G E) n W h (.elemAt (.readAt arraySpineKey obj) (.num b)) := by
  obtain ⟨flds, l, c, oid, rfl, hf, hlc, hag⟩ :
      ∃ (flds : List (PropKey × Nat)) (l : Nat) (c : Ctr n) (oid : Nat),
        obj = .objAt flds .absent oid ∧ flds.lookup arraySpineKey = some l ∧ lookup W l = some c ∧
        ∀ (j : Nat) (hj : j < n) (W' : WorldT j) (u : Val), c j hj W' u → meaning G S j W' u := by
    rcases hm with ⟨sr, hmem⟩ | hmem
    · obtain ⟨flds, l, c, oid, rfl, hf, hlc, hag⟩ :=
        recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S, hmem, rfl⟩) ((represents_raw hr n W _) hobj).1.1
      exact ⟨flds, l, c, oid, rfl, hf, hlc, fun j hj W' u hcu => (hag j hj W' u).mp hcu⟩
    · have hne : arraySpineKey ≠ lengthKey := by decide
      exact viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨S, hmem, rfl⟩) hne
        ((represents_raw hr n W _) hobj).2.1
  have hsl : s = l := by
    simp only [Footprints.spineOf, Footprints.fieldsOf] at hs
    rw [hf] at hs; cases hs; rfl
  subst hsl
  cases n with
  | zero => exact href
  | succ p =>
    obtain ⟨w, hwv, hwc⟩ := hh.1.2 s c hlc
    rw [hl] at hwv; cases hwv
    have hspine : meaning G S p (trunc p (Nat.le_succ p) W) (.arr ls) := hag p (by omega) _ _ (hwc p (by omega))
    obtain ⟨ls', hls_eq, hpres, -, -, -, hreq, hopt, hrest⟩ := ((represents_raw hS p (trunc p (Nat.le_succ p) W) (.arr ls)) hspine).1
    cases hls_eq
    have href' : RefsOk (trunc p (Nat.le_succ p) W) (.elemAt (.arr ls) (.num b)) := by
      intro r hr'
      simp only [refs, List.mem_append] at hr'
      rcases hr' with hr' | hr'
      · exact read_value_refs hh hl r hr'
      · simp at hr'
    apply pure_step hw hh href (.elemC1 (.readField hf hl))
    have hget : ls[idx]? = some ls[idx] := List.getElem?_eq_getElem hi
    cases ho : ls[idx] with
    | some loc =>
      rw [ho] at hget
      have hel : elemLoc ls b = some loc := by simp [elemLoc, hb, hget]
      have hcell : ∃ c' : Ctr p, lookup (trunc p (Nat.le_succ p) W) loc = some c' ∧
          ∀ (j : Nat) (hj : j < p) (W' : WorldT j) (u : Val), c' j hj W' u → meaning G E j W' u := by
        simp only [positionTy] at hpos
        simp only [tupleFams, List.length_map, List.getElem?_map] at hreq hopt hrest
        split at hpos
        · rename_i A hA
          cases hpos
          obtain ⟨l', c', hl', hwl', hag'⟩ := hreq idx (meaning G E) (by simp [hA])
          rw [hget] at hl'; cases hl'
          exact ⟨c', hwl', fun j hj W' u hcu => (hag' j hj W' u).1 hcu⟩
        · rename_i hnone
          split at hpos
          · rename_i A hA
            cases hpos
            have hk' : T.required.length + (idx - T.required.length) = idx := by
              have := List.getElem?_eq_none_iff.mp hnone; omega
            obtain ⟨c', hwl', hag'⟩ := hopt (idx - T.required.length) (meaning G E) loc (by simp [hA]) (by rwa [hk'])
            exact ⟨c', hwl', fun j hj W' u hcu => (hag' j hj W' u).1 hcu⟩
          · rename_i hnone2
            split at hpos
            · rename_i hge
              obtain ⟨E', c', hrestE, hwl', hag'⟩ := hrest.1 idx loc hge hget
              rw [hpos] at hrestE; cases hrestE
              exact ⟨c', hwl', fun j hj W' u hcu => (hag' j hj W' u).1 hcu⟩
            · cases hpos
      obtain ⟨c', hwl', hag'⟩ := hcell
      exact elem_read_rule (meaning_valOnly G E) p (trunc p (Nat.le_succ p) W) h loc
        (WorldAdm_trunc _ hw) (HeapOk_trunc _ W h hh) hel hwl' hag' href'
    | none =>
      rw [ho] at hget
      have hel : elemLoc ls b = none := by simp [elemLoc, hb, hget]
      cases p with
      | zero => exact href'
      | succ q =>
        have hsp := hpres q (by omega)
        have hposF : positionFam (tupleFams (meaning G) T) idx = some (meaning G E) := by
          rw [ProgramTyping.positionFam_tupleFams, hpos]; rfl
        have hundef : meaning G E q (trunc q (Nat.le_succ q) (trunc (q + 1) (Nat.le_succ (q + 1)) W)) .undef := by
          unfold SpinePresence at hsp
          cases htp : T.presence with
          | dense =>
            simp [tupleFams, htp] at hsp
            exact False.elim (hsp (List.mem_of_getElem? hget))
          | sparse => exact False.elim (hpr htp)
          | readable =>
            simp only [tupleFams, htp] at hsp
            exact hsp idx hget (meaning G E) hposF _
        exact pure_step (WorldAdm_trunc _ hw) (HeapOk_trunc _ W h hh) href' (.elemAbsent hel)
          (value_safe _ _ _ _ _ rfl hundef RefsOk_undef)

/-- Whether the linear facts establish `idx < len(y)` for some alias `y` of `a`. -/
def constLengthBound (k : Knowledge) (a idx : Nat) : Bool :=
  let K := knownOf k.indices
  (HeapLinks.aliases k.links a).any fun y =>
    termDefined k.indices (.length y) &&
      K.entails (.le [(.length y, -1)] (-((idx : Int) + 1)))

theorem constLengthBound_sound {k : Knowledge} {a idx : Nat} {ρ h}
    (hc : constLengthBound k a idx = true) (hk : Holds k ε ρ h) :
    ∃ s ls, Footprints.spineOf (ρ a) = some s ∧ h[s]? = some (.arr ls) ∧ idx < ls.length := by
  unfold constLengthBound at hc
  obtain ⟨y, hy, hm⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true] at hm
  obtain ⟨hd, e2⟩ := hm
  have f2 := Linear.Known.entails_sound (knownOf_holds hk.2.2.2.2.2) e2
  simp only [Linear.Fact.Holds, Linear.Form.eval] at f2
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (termDefined_sound hk.2.2.2.2.2 hd)
  obtain ⟨s, ls, hs, hl, rfl, -⟩ := lengthOf_spine hn
  have hvn : termValuation ε ρ h (.length y) = ls.length := by simp [termValuation, hn]
  rw [hvn] at f2
  exact ⟨s, ls, by rw [← HeapLinks.aliases_eq hk.2.2.1 hy]; exact hs, hl, by omega⟩

/-- Whether a bounded read step is admitted: its term `x.[][k]` at a variable
slot `i` (bounded strictly below `x`'s spine length) or numeric literal `b`
(whose decoded index is strictly below `x`'s spine length by linear facts),
`x` a non-sparse array/tuple whose element type at that position is below
`j.type` by `sub`. -/
@[nospecialize] def boundedReadCheck [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (j : Sequent ι) (k : Knowledge) (a i : Nat) (sub : PositiveCertificates.SubtypeChoices ι) : Bool :=
  match boundedReadSlots j.term, j.context[a]? with
  | some (a', .inl i'), some R =>
    a' == a && i' == i && j.context[i]?.isSome && bounded k a i true &&
      match readableElement G R none with
      | some E => PositiveCertificates.checkUsing G images E j.type sub
      | none => false
  | some (a', .inr b), some R =>
    a' == a &&
      match indexOfBits b with
      | some idx => constLengthBound k a idx &&
        match readableElement G R (some idx) with
        | some E => PositiveCertificates.checkUsing G images E j.type sub
        | none => false
      | none => false
  | _, _ => false

private theorem boundedRead_core [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedReadCheck G images j k a i sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    Safe (excOf G) (meaning G j.type) n W h (instantiate 0 ρ j.term) ∧
      Purity.inspectTerm (instantiate 0 ρ j.term) = true := by
  unfold boundedReadCheck at hc
  cases ht : j.term with
  | elemAt r idxTm =>
    cases r with
    | readAt f recv =>
      cases recv with
      | var a' =>
        cases idxTm with
        | var i' =>
          by_cases hf : f = arraySpineKey
          · subst hf
            simp only [ht, boundedReadSlots, ite_true] at hc
            cases hR : j.context[a]? with
            | none => simp [hR] at hc
            | some R =>
              simp only [hR, Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨⟨⟨⟨rfl, rfl⟩, -⟩, hbd⟩, hsub⟩ := hc
              cases hE : readableElement G R none with
              | none => simp [hE] at hsub
              | some E =>
                simp only [hE] at hsub
                obtain ⟨fs, vs, os, ms, ks, st, S, T, hrep, hm, hS, hpr, -, hnone⟩ :=
                  readableElement_sound hE
                obtain ⟨hreq, hopt, hrest⟩ := hnone rfl
                obtain ⟨s, ls, b, idx, hs, hl, hb_slot, hidx, hlt⟩ := bounded_sound hbd hk
                have hpos : positionTy T idx = some E := by simp [positionTy, hreq, hopt, hrest]
                have hterm : instantiate 0 ρ (.elemAt (.readAt arraySpineKey (.var a')) (.var i')) =
                    .elemAt (.readAt arraySpineKey (ρ a')) (.num b) := by
                  simp [instantiate, hb_slot]
                rw [ht] at href
                rw [hterm] at href ⊢
                have hsafe := boundedRead_safe (Ξ := excOf G) hrep hm hS hpr hpos
                  (he.2 a' R hR) hs hl hidx (by simp only [ite_true] at hlt; omega) hw hh href
                refine ⟨Safe_mono n (fun m _ U u hu => PositiveCertificates.acceptedUsing hsub m U u hu) W h _ hsafe, ?_⟩
                have hva : isVal (ρ a') = true := (meaning_value (he.2 a' R hR)).1
                have hia : Purity.inspectTerm (ρ a') = true := by
                  cases hv : ρ a' <;> simp [hv, isVal] at hva <;> simp [Purity.inspectTerm, isVal]
                simp [Purity.inspectTerm, hia, isVal]
          · simp [ht, boundedReadSlots, hf] at hc
        | num b =>
          by_cases hf : f = arraySpineKey
          · subst hf
            simp only [ht, boundedReadSlots, ite_true] at hc
            cases hR : j.context[a]? with
            | none => simp [hR] at hc
            | some R =>
              simp only [hR, Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨rfl, hrest'⟩ := hc
              cases hidx' : indexOfBits b with
              | none => simp [hidx'] at hrest'
              | some idx =>
                simp only [hidx', Bool.and_eq_true] at hrest'
                obtain ⟨hbd, hsub⟩ := hrest'
                cases hE : readableElement G R (some idx) with
                | none => simp [hE] at hsub
                | some E =>
                  simp only [hE] at hsub
                  obtain ⟨fs, vs, os, ms, ks, st, S, T, hrep, hm, hS, hpr, hposSome, -⟩ :=
                    readableElement_sound hE
                  have hpos := hposSome idx rfl
                  obtain ⟨s, ls, hs, hl, hlt⟩ := constLengthBound_sound hbd hk
                  have hterm : instantiate 0 ρ (.elemAt (.readAt arraySpineKey (.var a')) (.num b)) =
                      .elemAt (.readAt arraySpineKey (ρ a')) (.num b) := by
                    simp [instantiate]
                  rw [ht] at href
                  rw [hterm] at href ⊢
                  have hsafe := boundedRead_safe (Ξ := excOf G) hrep hm hS hpr hpos
                    (he.2 a' R hR) hs hl hidx' hlt hw hh href
                  refine ⟨Safe_mono n (fun m _ U u hu => PositiveCertificates.acceptedUsing hsub m U u hu) W h _ hsafe, ?_⟩
                  have hva : isVal (ρ a') = true := (meaning_value (he.2 a' R hR)).1
                  have hia : Purity.inspectTerm (ρ a') = true := by
                    cases hv : ρ a' <;> simp [hv, isVal] at hva <;> simp [Purity.inspectTerm, isVal]
                  simp [Purity.inspectTerm, hia, isVal]
          · simp [ht, boundedReadSlots, hf] at hc
        | _ => simp [ht, boundedReadSlots] at hc
      | _ => simp [ht, boundedReadSlots] at hc
    | _ => simp [ht, boundedReadSlots] at hc
  | _ => simp [ht, boundedReadSlots] at hc

theorem boundedRead_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedReadCheck G images j k a i sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' u => Holds (HeapKnowledge.shift k) ε (push u ρ) h') n W h (instantiate 0 ρ j.term) := by
  obtain ⟨hsafe, hinst⟩ := boundedRead_core hc he hk hw hh href
  exact HeapExpressionRules.inspect_frame hsafe hinst hw hh
    (fun _ _ hpre => HeapExpressionRules.knowledge_extend (HeapKnowledge.shift_holds hk) hpre)

theorem boundedRead_normal_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedReadCheck G images j k a i sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True) n W h (instantiate 0 ρ j.term) := by
  obtain ⟨hsafe, hinst⟩ := boundedRead_core hc he hk hw hh href
  exact HeapExpressionRules.inspection_keeps hsafe hinst hw hh

/-- The knowledge after a write below its spine's length: what the ordinary
output keeps, and every atom reading spines' lengths alone or locations
`stable` keeps (`ExpressionEffects.elem_var_write_length`, `stable-first`). -/
def lengthOutput (stable : Nat → String → Bool) (k : Knowledge) : Knowledge :=
  { HeapExpressionRules.ordinaryOutput k with
    indices := shiftIndices (keptIndices ⟨true, true, .length⟩ stable k.indices) }

/-- Whether a checked write keeps every spine's length: its index below the
spine's length, at a spine type every position of which holds source
values. -/
def keepsLengths [DecidableEq ι] (G : NormalGraph ι) (j : Sequent ι) (k : Knowledge) (a i : Nat) : Bool :=
  bounded k a i true && match j.context[a]? with
    | some R => ExpressionEffects.spineFieldEvery G (expand G R) arraySpineKey
    | none => false

theorem boundedLength_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) (hkeep : keepsLengths G j k a i = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' u => Holds (lengthOutput (HeapExpressionRules.stableFirst G j.context) k) ε (push u ρ) h') n W h
        (instantiate 0 ρ j.term) := by
  have hs := boundedWrite_sound hc he hk hw hh href
  simp only [boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, hil⟩, htypes⟩, -⟩, -⟩ := hc
  simp only [keepsLengths, Bool.and_eq_true] at hkeep
  obtain ⟨hbd, hst⟩ := hkeep
  split at hst
  case h_2 => cases hst
  rename_i R hR
  have hvl : v < j.context.length := by
    split at htypes
    · rename_i R' V hR' hV; exact (List.getElem?_eq_some_iff.mp hV).1
    · cases htypes
  obtain ⟨s, ls, b, idx, hs0, hl, hb, hidx, hle⟩ := bounded_sound hbd hk
  obtain ⟨flds, cd, oid, hoi⟩ : ∃ flds cd oid, ρ a = .objAt flds cd oid := by
    cases hra : ρ a
    case objAt => exact ⟨_, _, _, rfl⟩
    all_goals rw [hra] at hs0; simp [Footprints.spineOf, Footprints.fieldsOf] at hs0
  have hfl : flds.lookup arraySpineKey = some s := by
    simpa [Footprints.spineOf, Footprints.fieldsOf, hoi] using hs0
  rw [boundedSlots_eq hslots] at hs ⊢
  have hsafe : Safe (excOf G) (meaning G j.type) n W h
      (instantiate 0 ρ (.writeAt arraySpineKey (.var a) (.setElem (.readAt arraySpineKey (.var a)) (.var i) (.var v)))) :=
    HeapObservations.erase hs
  have hp := HeapExpressionRules.stableFirst_frame he hw hh
    (ExpressionEffects.elem_var_write_length hvl hil hR hst hoi hfl hl hb hidx (by simp at hle; omega)
      he hh hsafe).post
  refine weaken (fun h' u hq => ?_) hp
  have ho := HeapExpressionRules.ordinaryOutput_holds hk u h'
  exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1,
    shiftIndices_holds (keptIndices_holds hk.2.2.2.2.2 hq.1 hq.2)⟩

/-! ## Element regions (FOOTPRINTS.md, "Element regions")

A region fact `apart(x, y)` keeps the regions of two values apart: an array
object's spine cell and listed element cells, or a raw spine's cells. An
allocation states it of its result and every array of the context, whose
locations the heap already holds; an element write keeps it where the
written array's region is apart from each side, or is one side and the other
an array of the context; and an element write keeps a quantified fact whose
array, bound and free terms read locations apart from the written region. -/

/-- Whether slot `j`'s type is an array: one record clause whose spine field,
written or read only, holds one list contract. -/
def arraySlot (G : NormalGraph ι) (Γ : List (Ty ι)) (j : Nat) : Bool :=
  match Γ[j]? with
  | some R => match expand G R with
    | [.refs fs [] vs _ _ _ _] =>
      match ((Stored.views fs).lookup arraySpineKey).orElse fun _ => vs.lookup arraySpineKey with
      | some S => match expand G S with
        | [.list _ []] => true
        | _ => false
      | none => false
    | _ => false
  | none => false

/-- Every cell a spine under a tuple contract lists is a location of the world. -/
theorem listT_cells {T : TupleF} {k : Nat} {W : WorldT k} {ls : List (Option Nat)}
    (h : listT T k W (.arr ls)) : ∀ l, some l ∈ ls → ∃ c, lookup W l = some c :=
  listT_lookup h

/-- An array slot's region lies in the heap: its spine cell and every cell
its spine lists. -/
theorem arraySlot_region {G : NormalGraph ι} {Γ : List (Ty ι)} {j : Nat} {ρ n W h}
    (hc : arraySlot G Γ j = true) (he : EnvOk G Γ ρ (n + 1) W) (hh : HeapOk (n + 1) W h) :
    ∃ st ls, Footprints.spineOf (ρ j) = some st ∧ h[st]? = some (.arr ls) ∧ st < h.length ∧
      ElementsBelow h.length ls := by
  unfold arraySlot at hc
  split at hc
  case h_2 => cases hc
  rename_i R hR
  split at hc
  case h_2 => cases hc
  rename_i fs vs os ms ks st hexp
  split at hc
  case h_2 => cases hc
  rename_i S hS
  split at hc
  case h_2 => cases hc
  rename_i T hT
  have hr : Represents G R (.refs fs [] vs os ms ks st) := hexp
  have hsem := (represents_raw hr _ W _) (he.2 j R hR)
  -- The spine field's location, whose contract implies the spine's type.
  obtain ⟨flds, l, c, oid, hobj, hf, hlc, hag⟩ : ∃ (flds : List (PropKey × Nat)) (l : Nat) (c : Ctr (n + 1)) (oid : Nat),
      ρ j = .objAt flds .absent oid ∧ flds.lookup arraySpineKey = some l ∧ lookup W l = some c ∧
      ∀ (i : Nat) (hi : i < n + 1) (W' : WorldT i) (u : Val), c i hi W' u → meaning G S i W' u := by
    cases hfs : (Stored.views fs).lookup arraySpineKey with
    | some S' =>
      rw [hfs] at hS
      simp only [Option.orElse_some, Option.some.injEq] at hS
      subst hS
      obtain ⟨_, hm⟩ := Stored.mem_views.mp (PositiveRules.mem_of_lookup hfs)
      obtain ⟨flds, l, c, oid, hobj, hf, hlc, hag⟩ := recT_at
        (ReferenceConjunctions.mem_famsOf.mpr ⟨S', hm, rfl⟩) hsem.1.1
      exact ⟨flds, l, c, oid, hobj, hf, hlc, fun i hi W' u hu => (hag i hi W' u).mp hu⟩
    | none =>
      rw [hfs] at hS
      simp only [Option.orElse_none] at hS
      exact viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨S, PositiveRules.mem_of_lookup hS, rfl⟩)
        (by simp [arraySpineKey, lengthKey]) hsem.2.1
  obtain ⟨w, hwv, hwc⟩ := hh.1.2 l c hlc
  have hspine : meaning G S n (trunc n (Nat.le_succ n) W) w := hag n (by omega) _ _ (hwc n (by omega))
  have hlist := (represents_raw (show Represents G S (.list T []) from hT) _ _ _ hspine).1
  obtain ⟨ls, rfl, -⟩ := hlist
  refine ⟨l, ls, by simp [hobj, Footprints.spineOf, Footprints.fieldsOf, hf], hwv,
    (List.getElem?_eq_some_iff.mp hwv).1, fun l' hl' => ?_⟩
  obtain ⟨c', hc'⟩ := listT_cells ((represents_raw (show Represents G S (.list T []) from hT) _ _ _ hspine).1) l' hl'
  obtain ⟨c0, hc0, -⟩ := lookup_trunc_inv _ W l' c' hc'
  obtain ⟨u, hu, -⟩ := hh.1.2 l' c0 hc0
  exact (List.getElem?_eq_some_iff.mp hu).1

/-- Two postconditions of one term hold together: its execution is
deterministic. -/
theorem safePost_and {Ξ T : Fam} {Q R : Post} : ∀ {n W W' h t}, SafePost Ξ T Q n W h t →
    SafePost Ξ T R n W' h t → SafePost Ξ T (fun h' u => Q h' u ∧ R h' u) n W h t := by
  intro n; induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro W W' h t hq hr
    obtain ⟨hrf, hq⟩ := hq
    refine ⟨hrf, ?_⟩
    rcases hq with (⟨hv, ht, hq⟩ | hth) | ⟨U, h1, t1, hx, hu, st1, hh1, hq1⟩
    · rcases hr.2 with (⟨_, _, hr⟩ | hth') | ⟨_, _, _, _, _, st2, _, _⟩
      · exact .inl (.inl ⟨hv, ht, hq, hr⟩)
      · exact absurd hth' (val_not_thrown hv)
      · exact absurd st2 (value_no_step hv)
    · exact .inl (.inr hth)
    · rcases hr.2 with (⟨hv', _, _⟩ | hth') | ⟨U2, h2, t2, _, _, st2, _, hr2⟩
      · exact absurd st1 (value_no_step hv')
      · exact absurd st1 hth'.no_step
      · obtain ⟨rfl, rfl⟩ := Step_det st1 st2
        exact .inr ⟨U, h1, t1, hx, hu, st1, hh1, ih hq1 hr2⟩

/-- The slots of a literal's elements, where each is a slot. -/
def slotVars : List Tm → Option (List Nat)
  | [] => some []
  | .var i :: rest => (slotVars rest).map (i :: ·)
  | _ :: _ => none

theorem slotVars_eq {es : List Tm} {is : List Nat} (h : slotVars es = some is) : es = is.map Tm.var := by
  induction es generalizing is with
  | nil => simp only [slotVars, Option.some.injEq] at h; subst h; rfl
  | cons e rest ih =>
    cases e <;> simp only [slotVars, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨is', h', rfl⟩ := h
    simp [ih h']

/-- The context's array slots. -/
def arrayPartners (G : NormalGraph ι) (Γ : List (Ty ι)) : List Nat :=
  (List.range Γ.length).filter (arraySlot G Γ)

/-- A fresh result's region is apart from every array slot's, one push deeper. -/
def freshApart (G : NormalGraph ι) (Γ : List (Ty ι)) : List IndexAtom :=
  (arrayPartners G Γ).map fun j => { fact := .apart 0 [] (j + 1) [] }

/-- The array slots an unconditional atom keeps apart from the raw spine in slot 0. -/
def rawPartners (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : List Nat :=
  k.indices.filterMap fun a => if a.cond.isNone then match a.fact with
    | .apart x [] y [] =>
      if x == 0 && y != 0 && arraySlot G Γ y then some y
      else if y == 0 && x != 0 && arraySlot G Γ x then some x else none
    | _ => none
    else none

theorem rawPartners_sound {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {y : Nat} {ρ h}
    (hy : y ∈ rawPartners G Γ k) (hk : Holds k ε ρ h) :
    arraySlot G Γ y = true ∧ RegionsApart h (ρ 0) (ρ y) := by
  obtain ⟨a, ha, hm⟩ := List.mem_filterMap.mp hy
  split at hm
  case isFalse => cases hm
  rename_i hn
  have hat := hk.2.2.2.2.2 a ha fun b hb => by rw [Option.isNone_iff_eq_none.mp hn] at hb; cases hb
  split at hm
  case h_2 => cases hm
  rename_i x z hfa
  rw [hfa] at hat
  obtain ⟨u, w, hu, hw, hreg⟩ := hat
  simp only [readPath, Option.some.injEq] at hu hw
  subst hu; subst hw
  split at hm
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    cases hm
    obtain ⟨⟨rfl, -⟩, hs⟩ := hc
    exact ⟨hs, hreg⟩
  · split at hm
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      cases hm
      obtain ⟨⟨rfl, -⟩, hs⟩ := hc
      exact ⟨hs, regionsApart_symm hreg⟩
    · cases hm

/-- Empty-path slots `(s, [])` named in a spine separation, including under
guards, with `s < limit`: `readPath h (ρ s) []` is always defined (`some (ρ s)`). -/
def guardedSpineSlots (limit : Nat) : IndexFact → List (Nat × List String)
  | .spineApart s p o q =>
    (if p.isEmpty && s < limit then [(s, [])] else []) ++
    (if q.isEmpty && o < limit then [(o, [])] else [])
  | .guarded _ _ _ B => guardedSpineSlots limit B
  | _ => []

theorem guardedSpineSlots_empty {limit : Nat} :
    ∀ {F : IndexFact} {s p}, (s, p) ∈ guardedSpineSlots limit F → p = []
  | .spineApart _ _ _ _, _, _, hm => by
    simp only [guardedSpineSlots] at hm
    rcases List.mem_append.mp hm with h1 | h2
    · split at h1 <;> simp_all
    · split at h2 <;> simp_all
  | .guarded _ _ _ B, _, _, hm => guardedSpineSlots_empty (F := B) hm
  | .index _, _, _, hm | .length _ _, _, _, hm | .bound _ _ _, _, _, hm
  | .int _, _, _, hm | .pastSafe _, _, _, hm | .linear _, _, _, hm
  | .either _ _, _, _, hm | .element _ _ _, _, _, hm | .every _ _ _ _ _, _, _, hm
  | .atIndex _ _ _ _ _, _, _, hm | .apart _ _ _ _, _, _, hm | .same _ _, _, _, hm => by
    simp [guardedSpineSlots] at hm

/-- Array-length paths `(s, p)` unconditionally defined by `k.indices` with
`s < limit`, plus empty-path slots named in guarded spine separations. -/
def indexPaths (limit : Nat) (k : Knowledge) : List (Nat × List String) :=
  (k.indices.flatMap fun a =>
    if a.cond.isSome then []
    else match a.fact with
      | .linear F => F.vars.filterMap fun t =>
          if !t.atEntry && !t.path.isEmpty && t.kind == .length && t.slot < limit then some (t.slot, t.path) else none
      | .spineApart s p o q =>
          (if !p.isEmpty && s < limit then [(s, p)] else []) ++
          (if !q.isEmpty && o < limit then [(o, q)] else [])
      | .every s p _ _ _ => if !p.isEmpty && s < limit then [(s, p)] else []
      | .guarded _ _ _ B => guardedSpineSlots limit B
      | _ => []).eraseDups

/-- A fresh array at slot `0` has a spine apart from every existing path in
`indexPaths` and from every element spine stored in those paths. -/
def freshSpineApart (limit : Nat) (k : Knowledge) : List IndexAtom :=
  (indexPaths limit k).flatMap fun (s, p) =>
    [{ fact := .spineApart 0 [] (s + 1) p }, { fact := .elemSpineApart 0 [] (s + 1) p }]

/-- The region facts an allocation states (`region-alloc`): a literal's
spine, of slots, apart from every array slot; its combined object allocation
likewise; and an array object holding the raw spine in slot 0, apart from
every array slot the raw spine is known apart from. Both array object
allocations also separate their fresh spine from existing field paths named in
the state's index facts. -/
def regionAtoms (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Tm → List IndexAtom
  | .arrLit es => match slotVars es with
    | some is => if is.all (· < Γ.length) && decide (is.length ≤ maxArrayLength) then freshApart G Γ else []
    | none => []
  | .makeAt .absent [s, p] [.var 0, .var proto] =>
    if s == arraySpineKey && p == CallArguments.protoField && decide (proto < Γ.length) && spineSlot G Γ 0 then
      (rawPartners G Γ k).map (fun y => { fact := .apart 0 [] (y + 1) [] }) ++ freshSpineApart Γ.length k
    else []
  | .letE (.arrLit es) (.makeAt .absent [s, p] [.var 0, .var proto]) =>
    if s == arraySpineKey && p == CallArguments.protoField && decide (proto < Γ.length + 1) &&
        appendSlots Γ.length es && decide (es.length ≤ maxArrayLength) then
      freshApart G Γ ++ freshSpineApart Γ.length k
    else []
  | _ => []

/-- A region of locations at or past the heap's end is apart from an array
slot's. -/
theorem fresh_apart_slot {G : NormalGraph ι} {Γ : List (Ty ι)} {j : Nat} {ρ n W h} {u : Val} {vs : List Val}
    {s : Option Nat} {xs : List (Option Nat)}
    (hc : arraySlot G Γ j = true) (he : EnvOk G Γ ρ (n + 1) W) (hh : HeapOk (n + 1) W h)
    (hu : RegionOf (h ++ vs) u s xs) (habove : ∀ l, InRegion s xs l → h.length ≤ l) :
    RegionsApart (h ++ vs) u (ρ j) := by
  obtain ⟨st, ls, hst, hls, hlt, hbelow⟩ := arraySlot_region hc he hh
  refine ⟨s, xs, some st, ls, hu, .inr ⟨st, rfl, hst, ?_⟩, fun l hl m hm => ?_⟩
  · rw [List.getElem?_append_left hlt]; exact hls
  · have := habove l hl
    rcases hm with hm | hm
    · cases hm; omega
    · have := hbelow m hm; omega

theorem freshApart_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ n W h} {u : Val} {vs : List Val}
    {s : Option Nat} {xs : List (Option Nat)}
    (he : EnvOk G Γ ρ (n + 1) W) (hh : HeapOk (n + 1) W h)
    (hu : RegionOf (h ++ vs) u s xs) (habove : ∀ l, InRegion s xs l → h.length ≤ l) :
    IndexHolds ε (freshApart G Γ) (push u ρ) (h ++ vs) := by
  intro a ha _
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  have hc : arraySlot G Γ j = true := (List.mem_filter.mp hj).2
  exact ⟨u, ρ j, rfl, rfl, fresh_apart_slot hc he hh hu habove⟩

private theorem objRefs_slot_mem {fs : List (PropKey × Nat)} {oid : Nat} {k : PropKey} {l : Nat}
    (hlk : fs.lookup k = some l) : Ref.slot k l ∈ objRefs fs oid := by
  have hm := HeapKnowledge.lookup_mem' hlk
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(k, l), hm, rfl⟩)

private theorem refs_obj_slot_mem {fs : List (PropKey × Nat)} {cd : CallCode} {oid : Nat} {k : PropKey} {l : Nat}
    (hlk : fs.lookup k = some l) : Ref.slot k l ∈ refs (.objAt fs cd oid) := by
  have hm := objRefs_slot_mem (oid := oid) hlk
  cases cd <;> simp [refs, hm]

private theorem slotRole_some {key : PropKey} {o : Option Role} (h : SlotRole key o) : ∃ r, o = some r := by
  cases o with
  | none => cases h
  | some r => exact ⟨r, rfl⟩

theorem refsOk_readPath_extend {n : Nat} {W : WorldT n} {h : Heap} (hh : HeapOk n W h)
    (vs : List Val) : ∀ {p : List String} {v w : Val}, RefsOk W v → readPath (h ++ vs) v p = some w → RefsOk W w
  | [], _, _, hv, hr => by simp only [readPath, Option.some.injEq] at hr; exact hr ▸ hv
  | f :: q, v, w, hv, hr => by
    cases v with
    | objAt fs cd oid =>
      simp only [readPath] at hr
      cases hlk : fs.lookup (.str f) with
      | none => simp [hlk] at hr
      | some l =>
        simp only [hlk] at hr
        have hsr : SlotRole (.str f) (roleAt W l) := hv _ (refs_obj_slot_mem hlk)
        obtain ⟨r, hrw⟩ := slotRole_some hsr
        have hlt : l < h.length := by
          have := roleAt_lt hrw
          have hlen : h.length = (entries W).length := by simpa using hh.1.1
          omega
        rw [List.getElem?_append_left hlt] at hr
        obtain ⟨u, hu, hsh⟩ := hh.2 l r hrw
        simp only [hu] at hr
        exact refsOk_readPath_extend hh vs hsh.2 hr
    | _ => simp [readPath] at hr

theorem refsOk_spineOf_lt {n : Nat} {W : WorldT n} {h : Heap} (hh : HeapOk n W h)
    {v : Val} {l : Nat} (hv : RefsOk W v) (hs : Footprints.spineOf v = some l) : l < h.length := by
  cases v with
  | objAt fs cd oid =>
    simp only [Footprints.spineOf, Footprints.fieldsOf] at hs
    have hsr : SlotRole arraySpineKey (roleAt W l) := hv _ (refs_obj_slot_mem hs)
    obtain ⟨r, hrw⟩ := slotRole_some hsr
    have := roleAt_lt hrw
    have hlen : h.length = (entries W).length := by simpa using hh.1.1
    omega
  | _ => simp [Footprints.spineOf, Footprints.fieldsOf] at hs

/-- Every array spine of a well-referenced value holds an array in `h`, with its
spine location and every present element cell below `h.length` and every present
element cell at role `.elem`. -/
theorem refsOk_spine_region {n : Nat} {W : WorldT n} {h : Heap} (hh : HeapOk n W h)
    {v : Val} {st : Nat} (hv : RefsOk W v) (hs : Footprints.spineOf v = some st) :
    (∃ o, roleAt W st = some (.owned o (.spine .array))) ∧ st < h.length ∧
    ∃ ls, h[st]? = some (.arr ls) ∧ ∀ c, some c ∈ ls → (∃ oc, roleAt W c = some (.owned oc .elem)) ∧ c < h.length := by
  cases v with
  | objAt fs cd oid =>
    simp only [Footprints.spineOf, Footprints.fieldsOf] at hs
    have hsr : SlotRole arraySpineKey (roleAt W st) := hv _ (refs_obj_slot_mem hs)
    have hrw : ∃ o, roleAt W st = some (.owned o (.spine .array)) := by
      cases hro : roleAt W st with
      | none => rw [hro] at hsr; cases hsr
      | some r =>
        rw [hro] at hsr
        cases r with
        | mk b o =>
          cases b with
          | spine k => cases k with | array => exact ⟨o, rfl⟩ | view _ _ => simp [SlotRole] at hsr
          | field _ | cell _ => simp [SlotRole] at hsr
          | identity | elem => simp [SlotRole] at hsr
    obtain ⟨ost, hrw'⟩ := hrw
    obtain ⟨u, hu, hcat, hrefs⟩ := hh.2 st _ hrw'
    obtain ⟨ls, rfl⟩ := hcat
    refine ⟨⟨ost, hrw'⟩, (List.getElem?_eq_some_iff.mp hu).1, ls, hu, fun c hc => ?_⟩
    obtain ⟨oc, hrc⟩ := hrefs (.elem c) (by
      simp only [refs, spineRefs, List.mem_filterMap]
      exact ⟨some c, hc, rfl⟩)
    have hlt : c < h.length := by
      have := roleAt_lt hrc
      have hlen : h.length = (entries W).length := by simpa using hh.1.1
      omega
    exact ⟨⟨oc, hrc⟩, hlt⟩
  | _ => simp [Footprints.spineOf, Footprints.fieldsOf] at hs

theorem indexPaths_defined {limit : Nat} {k : Knowledge} {ρ h s p}
    (hm : (s, p) ∈ indexPaths limit k) (hk : Holds k ε ρ h) :
    ∃ w, readPath h (ρ s) p = some w := by
  have hm' := List.mem_eraseDups.mp hm
  obtain ⟨a, ha, hfa⟩ := List.mem_flatMap.mp hm'
  split at hfa
  · cases hfa
  · rename_i hnone
    have hnone' : a.cond = none := by cases hc : a.cond <;> simp_all
    have hF := hk.2.2.2.2.2 a ha fun b hb => by rw [hnone'] at hb; cases hb
    cases hof : a.fact with
    | linear F =>
      rw [hof] at hfa hF
      obtain ⟨t, ht, htm⟩ := List.mem_filterMap.mp hfa
      split at htm
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at htm
        obtain ⟨rfl, rfl⟩ := htm
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hF.1 t ht)
        rw [termValue_now hc.1.1.1] at hz
        obtain ⟨w, hw, -⟩ := Option.bind_eq_some_iff.mp hz
        exact ⟨w, hw⟩
      · cases htm
    | spineApart s1 p1 s2 p2 =>
      rw [hof] at hfa hF
      obtain ⟨u, w, hu, hw, -⟩ := hF
      rcases List.mem_append.mp hfa with h1 | h2
      · split at h1
        · simp only [List.mem_singleton, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1; exact ⟨u, hu⟩
        · cases h1
      · split at h2
        · simp only [List.mem_singleton, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2; exact ⟨w, hw⟩
        · cases h2
    | every s1 p1 _ _ _ =>
      simp only [hof] at hfa
      rw [hof] at hF
      obtain ⟨w, -, -, -, -, hw, -⟩ := hF
      split at hfa
      · simp only [List.mem_singleton, Prod.mk.injEq] at hfa
        obtain ⟨rfl, rfl⟩ := hfa; exact ⟨w, hw⟩
      · cases hfa
    | guarded _ _ _ B =>
      simp only [hof] at hfa
      have hp := guardedSpineSlots_empty hfa
      exact ⟨ρ s, by rw [hp]; rfl⟩
    | _ => simp only [hof] at hfa; cases hfa

/-- Every spine (array or view) of a well-referenced value holds valid element
cells in `h` below `h.length`, each containing a well-referenced value. -/
theorem refsOk_elements_elem_lt {n : Nat} {W : WorldT n} {h : Heap} (hh : HeapOk n W h)
    {v : Val} {st : Nat} (hv : RefsOk W v) (hel : elementsOf v = some st) :
    st < h.length ∧ ∃ ls, h[st]?.bind spineEntries = some ls ∧
      ∀ c, some c ∈ ls → ∃ e, c < h.length ∧ h[c]? = some e ∧ RefsOk W e := by
  cases v with
  | objAt fs cd oid =>
    simp only [elementsOf] at hel
    cases hl : fs.lookup arraySpineKey with
    | some st' =>
      rw [hl] at hel; cases hel
      have hsp : Footprints.spineOf (.objAt fs cd oid) = some st := by
        simp [Footprints.spineOf, Footprints.fieldsOf, hl]
      obtain ⟨_, hstLt, ls, hls, hcs⟩ := refsOk_spine_region hh hv hsp
      refine ⟨hstLt, ls, by simp [hls, spineEntries], fun c hc => ?_⟩
      obtain ⟨⟨oc, hrc⟩, hclt⟩ := hcs c hc
      obtain ⟨e, he, _, hrefs⟩ := hh.2 c _ hrc
      exact ⟨e, hclt, he, hrefs⟩
    | none =>
      rw [hl] at hel
      cases cd with
      | view st' fm m =>
        simp only [Option.some.injEq] at hel; subst hel
        have hmem : Ref.view st' fm m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view st' fm m) oid) := by
          simp [refs]
        obtain ⟨buf, ov, hrw⟩ := (hv (.view st' fm m (fs.lookup arraySpineKey).isNone) hmem).2
        obtain ⟨u, hu, ⟨cs, rfl, -⟩, hrefs⟩ := hh.2 st' _ hrw
        refine ⟨(List.getElem?_eq_some_iff.mp hu).1, cs.map some, by simp [hu, spineEntries], fun c hc => ?_⟩
        obtain ⟨c', hc', heq⟩ := List.mem_map.mp hc
        cases heq
        obtain ⟨oc, hrc⟩ := hrefs (.elem c) (by
          simp only [refs, List.mem_cons, List.mem_map]; exact .inr ⟨c, hc', rfl⟩)
        obtain ⟨e, he, _, hrefsE⟩ := hh.2 c _ hrc
        exact ⟨e, (List.getElem?_eq_some_iff.mp he).1, he, hrefsE⟩
      | _ => simp at hel
  | _ => simp [elementsOf] at hel

theorem freshSpineApart_holds {limit : Nat} {k : Knowledge} {ρ n W h} {u : Val} {vs : List Val} {lu : Nat}
    (hk : Holds k ε ρ h) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hsp : Footprints.spineOf u = some lu) (hge : h.length ≤ lu) :
    IndexHolds ε (freshSpineApart limit k) (push u ρ) (h ++ vs) := by
  intro a ha _
  obtain ⟨⟨s, p⟩, hmem, ha'⟩ := List.mem_flatMap.mp ha
  obtain ⟨w, hw⟩ := indexPaths_defined hmem hk
  have hw' : readPath (h ++ vs) (ρ s) p = some w := readPath_extend vs hw
  have hrb := refsOk_readPath_extend hh vs (hρ s) hw'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl
  · refine ⟨u, w, rfl, hw', fun s1 s2 hs1 hs2 => ?_⟩
    rw [hsp] at hs1; cases hs1
    have hlt := refsOk_spineOf_lt hh hrb hs2
    omega
  · refine ⟨u, w, rfl, hw', fun st hel => ?_⟩
    obtain ⟨hstLt, ls, hls, hcs⟩ := refsOk_elements_elem_lt hh hrb hel
    refine ⟨ls, spineEntries_extend vs hls, fun c hc => ?_⟩
    obtain ⟨e, hclt, he, heRef⟩ := hcs c hc
    refine ⟨e, by rw [List.getElem?_append_left hclt]; exact he, fun s1 se hs1 hse => ?_⟩
    rw [hsp] at hs1; cases hs1
    have hlt := refsOk_spineOf_lt hh heRef hse
    omega

theorem regionAtoms_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {Ξ T : Fam} {Q : Post}
    {ρ n W h t k}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hs : SafePost Ξ T Q n W h (instantiate 0 ρ t)) :
    SafePost Ξ T (fun h' u => Q h' u ∧ IndexHolds ε (regionAtoms G Γ k t) (push u ρ) h')
      n W h (instantiate 0 ρ t) := by
  cases n with
  | zero => assumption
  | succ n =>
  have hval : ∀ i, i < Γ.length → isVal (ρ i) = true :=
    fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1
  have none_holds : SafePost Ξ T (fun h' u => Q h' u ∧ IndexHolds ε [] (push u ρ) h') (n + 1) W h
      (instantiate 0 ρ t) := weaken (fun _ _ hq => ⟨hq, indexHolds_nil _ _⟩) hs
  unfold regionAtoms
  split
  · rename_i es
    split
    · rename_i is his
      split
      · rename_i hc
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hlt, hmax⟩ := hc
        have hes := slotVars_eq his
        subst hes
        have hinst : instantiate 0 ρ (.arrLit (is.map Tm.var)) = .arrLit (is.map ρ) := by
          simp only [instantiate, instantiateArgs_eq_map, List.map_map]
          congr 1
        rw [hinst] at hs ⊢
        have hv : ∀ v ∈ is.map ρ, isVal v = true := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
          exact hval i (hlt i hi)
        have run : Steps 1 h (.arrLit (is.map ρ)) (h ++ is.map ρ)
            (.arr (elemSlots h.length (is.map ρ).length)) :=
          .next (.arrAlloc hv (by simpa using hmax)) .refl
        refine weaken (fun heap u hq => ?_) (steps_run run rfl hs)
        obtain ⟨hq, rfl, rfl⟩ := hq
        refine ⟨hq, freshApart_holds he hh (.inl ⟨rfl, rfl⟩) fun l hl => ?_⟩
        rcases hl with hl | hl
        · cases hl
        · exact elemSlots_above _ _ l hl
      · exact none_holds
    · exact none_holds
  · rename_i s p proto
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨rfl, rfl⟩, hproto⟩, hspine⟩ := hc
      obtain ⟨cells, hcells, -⟩ := spineSlot_sound hspine he
      have hinst : instantiate 0 ρ (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, .var proto]) =
          .makeAt .absent [arraySpineKey, CallArguments.protoField] [ρ 0, ρ proto] := by
        simp [instantiate, instantiateArgs_eq_map]
      rw [hinst] at hs ⊢
      have run : Steps 1 h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [ρ 0, ρ proto])
          (h ++ [ρ 0, ρ proto] ++ [.nul])
          (.objAt (slots h.length [arraySpineKey, CallArguments.protoField]) .absent (h.length + 2)) :=
        .next (Step.makeFields (by
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact hval 0 (by
              cases hΓ : Γ with
              | nil => simp [spineSlot, hΓ] at hspine
              | cons _ _ => simp)
          · exact hval proto hproto) rfl) .refl
      refine weaken (fun heap u hq => ?_) (steps_run run rfl hs)
      obtain ⟨hq, rfl, rfl⟩ := hq
      refine ⟨hq, fun a ha hcond => ?_⟩
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hcy, hap⟩ := rawPartners_sound hy hk
        obtain ⟨st, ls, hst, hls, hlt, hbelow⟩ := arraySlot_region hcy he hh
        obtain ⟨sa, xs, sb, ys, hra, hrb, hsep⟩ := hap
        obtain ⟨e1, e2⟩ := regionOf_unique hra (.inl ⟨rfl, hcells⟩)
        obtain ⟨e3, e4⟩ := regionOf_unique hrb (.inr ⟨st, rfl, hst, hls⟩)
        rw [e1, e2, e3, e4] at hsep
        have hlen : (h ++ [ρ 0, ρ proto] ++ [Tm.nul])[h.length]? = some (.arr cells) := by
          simp [hcells]
        refine ⟨_, ρ y, rfl, rfl, some h.length, cells, some st, ls,
          .inr ⟨h.length, rfl, by simp [push, Footprints.spineOf, Footprints.fieldsOf, slots], hlen⟩,
          .inr ⟨st, rfl, hst, by rw [List.append_assoc, List.getElem?_append_left hlt]; exact hls⟩,
          fun l hl m hm => ?_⟩
        rcases hl with hl | hl
        · cases hl
          rcases hm with hm | hm
          · cases hm; omega
          · have := hbelow m hm; omega
        · exact hsep l (.inr hl) m hm
      · rw [List.append_assoc]
        exact freshSpineApart_holds (ε := ε)
          (u := .objAt (slots h.length [arraySpineKey, CallArguments.protoField]) .absent (h.length + 2))
          (lu := h.length) hk hh hρ
          (by simp [Footprints.spineOf, Footprints.fieldsOf, slots]) (Nat.le_refl _) a ha hcond
    · exact none_holds
  · rename_i es s p proto
    split
    · rename_i hp
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
      obtain ⟨⟨⟨⟨rfl, rfl⟩, hproto⟩, hes⟩, hmax⟩ := hp
      let vs := es.map (instantiate 0 ρ)
      have hvs : ∀ v ∈ vs, isVal v = true := by
        simpa only [vs, instantiateArgs_eq_map] using appendSlots_values
          (fun i hi => (meaning_value (he.2 i _ (List.getElem?_eq_getElem hi))).1) hes
      have hlen : vs.length = es.length := by simp [vs]
      let spine := Tm.arr (elemSlots h.length vs.length)
      let heap := h ++ vs
      have hspine : isVal spine = true := rfl
      have run : Steps 3 h (instantiate 0 ρ (.letE (.arrLit es)
          (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, .var proto])))
          (heap ++ [spine, (push spine ρ) proto] ++ [.nul])
          (.objAt (slots heap.length [arraySpineKey, CallArguments.protoField]) .absent (heap.length + 2)) := by
        simp only [instantiate, instantiateArgs_eq_map, List.map_cons, List.map_nil]
        apply Steps.next (Step.letC (Step.arrAlloc hvs (by omega)))
        apply Steps.next (Step.letV hspine)
        have hb := instantiate_beta ρ he.1 spine
          (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, .var proto]) 0
        simp only [instantiate, instantiateArgs_eq_map, List.map_cons, List.map_nil] at hb
        rw [hb]
        simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero]
        apply Steps.next (Step.makeFields ?_ rfl) Steps.refl
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact hspine
        · cases proto with
          | zero => exact hspine
          | succ i => exact (meaning_value (he.2 i _ (List.getElem?_eq_getElem (by omega)))).1
      refine weaken (fun heap' u hq => ?_) (steps_run run rfl hs)
      obtain ⟨hq, rfl, rfl⟩ := hq
      refine ⟨hq, ?_⟩
      have hr : RegionOf (h ++ (vs ++ [spine, (push spine ρ) proto] ++ [.nul]))
          (.objAt (slots heap.length [arraySpineKey, CallArguments.protoField]) .absent (heap.length + 2))
          (some heap.length) (elemSlots h.length vs.length) := by
        refine .inr ⟨heap.length, rfl, ?_, ?_⟩
        · simp [Footprints.spineOf, Footprints.fieldsOf, slots]
        · rw [show h ++ (vs ++ [spine, (push spine ρ) proto] ++ [.nul]) =
              heap ++ [spine, (push spine ρ) proto] ++ [.nul] by simp [heap, List.append_assoc]]
          simp [spine]
      have hf := freshApart_holds (ε := ε) he hh hr (fun l hl => by
        rcases hl with hl | hl
        · cases hl; simp [heap]
        · exact elemSlots_above _ _ l hl)
      have hsf := freshSpineApart_holds (ε := ε) (limit := Γ.length) (k := k)
        (u := .objAt (slots heap.length [arraySpineKey, CallArguments.protoField]) .absent (heap.length + 2))
        (vs := vs ++ [spine, (push spine ρ) proto] ++ [.nul]) (lu := heap.length) hk hh hρ
        (by simp [Footprints.spineOf, Footprints.fieldsOf, slots]) (by simp [heap])
      have hcomb : IndexHolds ε (freshApart G Γ ++ freshSpineApart Γ.length k)
          (push (.objAt (slots heap.length [arraySpineKey, CallArguments.protoField]) .absent (heap.length + 2)) ρ)
          (h ++ (vs ++ [spine, (push spine ρ) proto] ++ [.nul])) := fun a ha hcond => by
        rcases List.mem_append.mp ha with ha | ha
        · exact hf a ha hcond
        · exact hsf a ha hcond
      simpa only [heap, List.append_assoc] using hcomb
    · exact none_holds
  · exact none_holds

/-- **Whether slot `e`'s array is apart from `a`'s** by the one disjointness
check of the knowledge's evidence (`Footprints.knowledgeQuery`): the spine
location and the element cells of either against the spine location and the
element cells of the other. It states the separation alone; that both slots
hold arrays is the premise of its use (`apartFrom_sound`). -/
def apartFrom (k : Knowledge) (a e : Nat) : Bool :=
  let q := (Footprints.knowledgeQuery k).disjoint
  q (.field a arraySpineKey) (.field e arraySpineKey) && q (.field a arraySpineKey) (.cells e) &&
    q (.cells a) (.field e arraySpineKey) && q (.cells a) (.cells e)

/-- A spine's location is the spine field's location of the value holding it. -/
private theorem spine_mem {ρ : Env} {h : Heap} {x st : Nat} (hs : Footprints.spineOf (ρ x) = some st) :
    (Footprints.Region.field x arraySpineKey).mem ρ h st = true := by
  simpa [Footprints.Region.mem, Footprints.spineOf] using hs

/-- A cell a value's spine lists is in its cells region. -/
private theorem cells_mem {ρ : Env} {h : Heap} {x st l : Nat} {ls : List (Option Nat)}
    (hs : Footprints.spineOf (ρ x) = some st) (hls : h[st]? = some (.arr ls)) (hl : some l ∈ ls) :
    (Footprints.Region.cells x).mem ρ h l = true := by
  simp only [Footprints.Region.mem, Footprints.spineCells, List.contains_iff_mem, List.mem_append]
  left
  simpa [Footprints.entriesAt, Footprints.spineOf_lookup hs, hls, spineEntries] using hl

/-- **Apart arrays from the evidence**: where both slots hold arrays, each
spine at a location of the heap holding a spine, the separation the
knowledge's query states of their spines and cells is `RegionsApart`. -/
theorem apartFrom_sound {k : Knowledge} {a e : Nat} {ρ h} {n : Nat} {W : WorldT n} {sa st : Nat}
    {xs ys : List (Option Nat)} (hc : apartFrom k a e = true) (hk : Holds k ε ρ h) (hok : HeapOk n W h)
    (hρ : RootsOk W ρ) (hu : RegionOf h (ρ a) (some sa) xs) (hse : Footprints.spineOf (ρ e) = some st)
    (hys : h[st]? = some (.arr ys)) :
    RegionsApart h (ρ a) (ρ e) := by
  have hq := Footprints.knowledgeQuery_sound hk hok hρ
  simp only [apartFrom, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hss, hsc⟩, hcs⟩, hcc⟩ := hc
  obtain ⟨sa', hsa, hsa', hxs⟩ : ∃ s', some sa = some s' ∧ Footprints.spineOf (ρ a) = some s' ∧
      h[s']? = some (.arr xs) := by
    rcases hu with ⟨h1, -⟩ | h2
    · cases h1
    · exact h2
  cases hsa
  have hxb : ∀ l, some l ∈ xs → l < h.length := fun _ hl => (hok.spine_cells hxs hl).2
  have hyb : ∀ l, some l ∈ ys → l < h.length := fun _ hl => (hok.spine_cells hys hl).2
  refine ⟨some sa, xs, some st, ys, hu, .inr ⟨st, rfl, hse, hys⟩, fun l hl m hm heq => ?_⟩
  subst heq
  rcases hl with hl | hl <;> rcases hm with hm | hm
  · cases hl; cases hm
    exact hq _ _ _ (List.getElem?_eq_some_iff.mp hys).1 hss (spine_mem hsa') (spine_mem hse)
  · cases hl
    exact hq _ _ _ (hyb _ hm) hsc (spine_mem hsa') (cells_mem hse hys hm)
  · cases hm
    exact hq _ _ _ (hxb _ hl) hcs (cells_mem hsa' hxs hl) (spine_mem hse)
  · exact hq _ _ _ (hxb _ hl) hcc (cells_mem hsa' hxs hl) (cells_mem hse hys hm)

/-- **No pair is lost**: an unconditional region fact between an alias of `a`
and `e` makes the query answer each pair `apartFrom` asks. -/
theorem apartFrom_of_atom {k : Knowledge} {a e : Nat} {atom : IndexAtom} (hat : atom ∈ k.indices)
    (hn : atom.cond.isNone = true)
    (hf : (∃ x, atom.fact = .apart x [] e [] ∧ x ∈ HeapLinks.aliases k.links a) ∨
      (∃ y, atom.fact = .apart e [] y [] ∧ y ∈ HeapLinks.aliases k.links a)) :
    apartFrom k a e = true := by
  have hself : ∀ z, z ∈ HeapLinks.aliases k.links z := fun z => by simp [HeapLinks.aliases]
  have hin : ∀ x y, atom.fact = .apart x [] y [] →
      Footprints.SepFact.arrays (x, []) (y, []) ∈ (Footprints.knowledgeEvidence k).facts := by
    intro x y hxy
    have hsep : Footprints.SepFact.arrays (x, []) (y, []) ∈ Footprints.knowledgeSeps k := by
      simp only [Footprints.knowledgeSeps, List.mem_flatMap]
      exact ⟨atom, hat, by simp [hn, hxy, Footprints.factSeps]⟩
    simp [Footprints.knowledgeEvidence, hsep]
  have hby : ∀ (r s : Footprints.Region) x y p q, atom.fact = .apart x [] y [] →
      Footprints.arraySite r = some (p, []) → Footprints.arraySite s = some (q, []) →
      x ∈ HeapLinks.aliases k.links p → y ∈ HeapLinks.aliases k.links q →
      (Footprints.knowledgeQuery k).disjoint r s = true := by
    intro r s x y p q hxy hr hs hx hy
    exact Footprints.SepEvidence.query_fact _ (hin x y hxy) (by
      simp [Footprints.SepEvidence.byFact, hr, hs, Footprints.sameSite, Footprints.pathViews,
        Footprints.knowledgeEvidence, hx, hy])
  have hsa : Footprints.arraySite (.field a arraySpineKey) = some (a, []) := by simp [Footprints.arraySite]
  have hse : Footprints.arraySite (.field e arraySpineKey) = some (e, []) := by simp [Footprints.arraySite]
  have hca : Footprints.arraySite (.cells a) = some (a, []) := rfl
  have hce : Footprints.arraySite (.cells e) = some (e, []) := rfl
  simp only [apartFrom, Bool.and_eq_true]
  rcases hf with ⟨x, hxy, hx⟩ | ⟨y, hxy, hy⟩
  · exact ⟨⟨⟨hby _ _ _ _ _ _ hxy hsa hse hx (hself e), hby _ _ _ _ _ _ hxy hsa hce hx (hself e)⟩,
      hby _ _ _ _ _ _ hxy hca hse hx (hself e)⟩, hby _ _ _ _ _ _ hxy hca hce hx (hself e)⟩
  · simp only [Footprints.knowledgeQuery] at hby ⊢
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rw [Footprints.SepEvidence.query_symm] <;>
      exact hby _ _ _ _ _ _ hxy (by assumption) (by assumption) (hself e) hy

/-- Whether a term reads, through the heap, only locations apart from the
region of `a`'s class: an entry term, which reads the entry state; a slot's
value, a string's length, or the length of an array whose region the one
disjointness check keeps apart (`apartFrom`). -/
def termApart (k : Knowledge) (a : Nat) (t : Term) : Bool :=
  t.atEntry || t.path.isEmpty && match t.kind with
    | .value | .strLength | .bitMask _ => true
    | .length => apartFrom k a t.slot
    | .view => false

/-- The region facts a write at the spine of `a`'s array keeps
(`region-write`): a region fact one of whose sides is the written array and
the other an array slot apart from it, or both of whose sides are array slots
apart from it. Each separation is the one disjointness check's (`apartFrom`);
that a side is an array is its slot's type (`arraySlot`). The quantified facts
the write keeps are `overwriteAtoms`'s (`every-write`). -/
def writeAtoms (_G : NormalGraph ι) (_Γ : List (Ty ι)) (k : Knowledge) (a : Nat) : List IndexAtom :=
  let q := (Footprints.knowledgeQuery k).disjoint
  k.indices.filter fun atom => atom.cond.isNone && match atom.fact with
    | .apart x px y py =>
      px.all (· != "[]") && py.all (· != "[]") &&
      (readsPath k.links x px a ||
       readsPath k.links y py a ||
       (q (.field a arraySpineKey) (.path x px arraySpineKey) &&
        q (.field a arraySpineKey) (.path y py arraySpineKey)))
    | .elemSpineApart _ px y py =>
      px.all (· != "[]") && py.all (· != "[]") &&
      q (.field a arraySpineKey) (.path y py arraySpineKey) &&
      q (.cells a) (.pathCells y py)
    | .bufferApart _ px _ py =>
      px.all (· != "[]") && py.all (· != "[]")
    | .guarded _ [] _ (.apart x px y py) =>
      px.all (· != "[]") && py.all (· != "[]") &&
      (readsPath k.links x px a || readsPath k.links y py a)
    | _ => false

/-- What an element write at the spine cell `target`, which held `xs`,
leaves: `target` holds a spine listing old cells of `xs` and at most the one
fresh cell at the old heap's end; every other old location keeps its value,
but the written element cell, one of `xs`. -/
structure WriteHeap (h h' : Heap) (target : Nat) (xs : List (Option Nat)) (written : Option Nat) : Prop where
  spine : ∃ xs', h'[target]? = some (.arr xs') ∧ ∀ l, some l ∈ xs' → some l ∈ xs ∨ l = h.length
  kept : ∀ l, l < h.length → l ≠ target → written ≠ some l → h'[l]? = h[l]?
  cell : ∀ c, written = some c → some c ∈ xs

/-- A region apart from the written one keeps its locations' values. -/
theorem untouched {h h' : Heap} {target : Nat} {xs : List (Option Nat)} {written : Option Nat}
    {u v : Val} (hw : WriteHeap h h' target xs written)
    (hu : RegionOf h u (some target) xs) (ha : RegionsApart h u v) :
    ∃ se ys, RegionOf h v se ys ∧ RegionOf h' v se ys ∧
      ∀ l, InRegion (some target) xs l → ∀ m, InRegion se ys m → l ≠ m := by
  obtain ⟨sa, xs0, se, ys, hra, hre, hsep⟩ := ha
  obtain ⟨e1, e2⟩ := regionOf_unique hra hu
  rw [e1, e2] at hsep
  refine ⟨se, ys, hre, ?_, hsep⟩
  rcases hre with hre | ⟨st, rfl, hst, hys⟩
  · exact .inl hre
  · refine .inr ⟨st, rfl, hst, ?_⟩
    rw [hw.kept st (List.getElem?_eq_some_iff.mp hys).1
      (fun he => hsep target (.inl rfl) st (.inl rfl) he.symm)
      (fun he => hsep st (.inr (hw.cell st he)) st (.inl rfl) rfl)]
    exact hys

theorem writeAtoms_after [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {a : Nat}
    {ρ n W h h'} {target : Nat} {xs : List (Option Nat)} {written : Option Nat}
    (_he : EnvOk G Γ ρ (n + 1) W) (hk : Holds k ε ρ h) (hh : HeapOk (n + 1) W h) (hρ : RootsOk W ρ)
    (hu : RegionOf h (ρ a) (some target) xs) (hw : WriteHeap h h' target xs written) :
    IndexHolds ε (writeAtoms G Γ k a) ρ h' := by
  intro atom hm hcond
  obtain ⟨hmem, hsel⟩ := List.mem_filter.mp hm
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hsel
  obtain ⟨hnone, hsel⟩ := hsel
  have hat := hk.2.2.2.2.2 atom hmem fun b hb => by rw [hnone] at hb; cases hb
  obtain ⟨xs', hxs', hcells⟩ := hw.spine
  have hspA : Footprints.spineOf (ρ a) = some target ∧ h[target]? = some (.arr xs) := by
    rcases hu with ⟨he, -⟩ | ⟨st, he, hst, hxs0⟩
    · cases he
    · cases he; exact ⟨hst, hxs0⟩
  have ⟨hroleT, _, ls0, hls0, hroleC0⟩ := refsOk_spine_region hh (hρ a) hspA.1
  have hxsEq : ls0 = xs := by rw [hspA.2] at hls0; cases hls0; rfl
  have hroleC : ∀ c, some c ∈ xs → (∃ oc, roleAt W c = some (.owned oc .elem)) ∧ c < h.length := hxsEq ▸ hroleC0
  have hwritten : RegionOf h' (ρ a) (some target) xs' := .inr ⟨target, rfl, hspA.1, hxs'⟩
  have hpath : ∀ {p : List String} {v w : Val}, p.all (· != "[]") = true → RefsOk W v → readPath h v p = some w →
      readPath h' v p = some w ∧ RefsOk W w := by
    intro p
    induction p with
    | nil => intro v w _ hv hr; simp only [readPath, Option.some.injEq] at hr; exact ⟨by simpa [readPath], hr ▸ hv⟩
    | cons f q ih =>
      intro v w hp hv hr
      simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
      cases v with
      | objAt fs cd oid =>
        simp only [readPath] at hr ⊢
        cases hlk : fs.lookup (.str f) with
        | none => simp [hlk] at hr
        | some l =>
          simp only [hlk] at hr ⊢
          have hsr : SlotRole (.str f) (roleAt W l) := hv _ (refs_obj_slot_mem hlk)
          obtain ⟨r, hrw⟩ := slotRole_some hsr
          have hneElem : ∀ oc, roleAt W l ≠ some (.owned oc .elem) := by
            intro oc; rw [hrw] at hsr ⊢; cases r with | mk b _ => cases b <;> simp_all [SlotRole, Role.owned]
          have hneW : written ≠ some l := fun hwl => by
            obtain ⟨oc, hrc⟩ := (hroleC l (hw.cell l hwl)).1
            exact hneElem oc hrc
          have hneT : l ≠ target := fun hltEq => by
            subst hltEq
            obtain ⟨ot, hroleT'⟩ := hroleT
            rw [hroleT'] at hsr
            simp only [SlotRole, arraySpineKey, PropKey.str.injEq] at hsr
            exact hp.1 hsr
          cases hu0 : h[l]? with
          | none => simp [hu0] at hr
          | some u =>
            simp only [hu0] at hr
            have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hu0).1
            rw [hw.kept l hlt hneT hneW, hu0]
            obtain ⟨u', hu', hsh⟩ := hh.2 l r hrw
            rw [hu0] at hu'; cases hu'
            exact ih hp.2 hsh.2 hr
      | _ => simp [readPath] at hr
  have hbelow : ∀ {w : Val} {sb : Option Nat} {ys : List (Option Nat)},
      RefsOk W w → RegionOf h w sb ys → ∀ m, InRegion sb ys m → m < h.length := by
    intro w sb ys hvw hrw m hm
    rcases hrw with ⟨rfl, rfl⟩ | ⟨st, rfl, hst, hys⟩
    · simp only [InRegion, reduceCtorEq, false_or] at hm
      obtain ⟨oc, hrc⟩ := hvw (.elem m) (by
        simp only [refs, spineRefs, List.mem_filterMap]
        exact ⟨some m, hm, rfl⟩)
      have := roleAt_lt hrc
      have hlen : h.length = (entries W).length := by simpa using hh.1.1
      omega
    · obtain ⟨_, hstLt, ls1, hls1, hc1⟩ := refsOk_spine_region hh hvw hst
      rw [hys] at hls1; cases hls1
      rcases hm with hm | hm
      · cases hm; exact hstLt
      · exact (hc1 m hm).2
  have hside : ∀ x px y py, px.all (· != "[]") = true → py.all (· != "[]") = true →
      readsPath k.links x px a = true → PathRegionsApart h (ρ x) px (ρ y) py →
      PathRegionsApart h' (ρ x) px (ρ y) py := by
    intro x px y py hpx hpy hrx hreg
    obtain ⟨u, w, hux, hwy, hsep⟩ := hreg
    have hueq : u = ρ a := readsPath_eq hk.2.2.1 hrx hux
    subst hueq
    obtain ⟨hux', _⟩ := hpath hpx (hρ x) hux
    obtain ⟨hwy', hvw⟩ := hpath hpy (hρ y) hwy
    obtain ⟨se, ys, hre, hre', hdisj⟩ := untouched hw hu hsep
    refine ⟨ρ a, w, hux', hwy', some target, xs', se, ys, hwritten, hre', fun l hl m hm => ?_⟩
    rcases hl with hl | hl
    · exact hdisj l (.inl hl) m hm
    · rcases hcells l hl with hl | rfl
      · exact hdisj l (.inr hl) m hm
      · have := hbelow hvw hre m hm; omega
  have hkeptRegion : ∀ {x : Nat} {px : List String} {u : Val} {sx : Option Nat} {xs1 : List (Option Nat)},
      (Footprints.knowledgeQuery k).disjoint (.field a arraySpineKey) (.path x px arraySpineKey) = true →
      readPath h (ρ x) px = some u → RefsOk W u → RegionOf h u sx xs1 → RegionOf h' u sx xs1 := by
    intro x px u sx xs1 hq hux hvu hru
    rcases hru with hru | ⟨st, rfl, hst, hxs1⟩
    · exact .inl hru
    · have hneT : st ≠ target := by
        intro heq; subst heq
        exact Footprints.knowledgeQuery_sound hk hh hρ _ _ _ (List.getElem?_eq_some_iff.mp hxs1).1 hq
          (spine_mem hspA.1) (by simp only [Footprints.Region.mem, hux]; simpa using Footprints.spineOf_lookup hst)
      obtain ⟨⟨ost, hroleSt⟩, hstLt, _, _, _⟩ := refsOk_spine_region hh hvu hst
      have hneW : written ≠ some st := fun hwl => by
        obtain ⟨oc, h1⟩ := (hroleC st (hw.cell st hwl)).1
        rw [hroleSt] at h1; cases h1
      exact .inr ⟨st, rfl, hst, by rw [hw.kept st hstLt hneT hneW]; exact hxs1⟩
  cases hfact : atom.fact
  case apart x px y py =>
    rw [hfact] at hsel hat
    show PathRegionsApart h' (ρ x) px (ρ y) py
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hsel
    obtain ⟨⟨hpx, hpy⟩, hsel⟩ := hsel
    rcases hsel with (hx | hy) | ⟨hqx, hqy⟩
    · exact hside x px y py hpx hpy hx hat
    · exact (hside y py x px hpy hpx hy (PathRegionsApart.symm hat)).symm
    · obtain ⟨u, w, hux, hwy, sa, xs0, sb, ys0, hra, hrb, hsep⟩ := hat
      obtain ⟨hux', hvu⟩ := hpath hpx (hρ x) hux
      obtain ⟨hwy', hvw⟩ := hpath hpy (hρ y) hwy
      exact ⟨u, w, hux', hwy', sa, xs0, sb, ys0, hkeptRegion hqx hux hvu hra, hkeptRegion hqy hwy hvw hrb, hsep⟩
  case elemSpineApart x px y py =>
    rw [hfact] at hsel hat
    show PathElemSpinesApart h' (ρ x) px (ρ y) py
    simp only [Bool.and_eq_true] at hsel
    obtain ⟨⟨⟨hpx, hpy⟩, hqsp⟩, hqc⟩ := hsel
    obtain ⟨u, w, hux, hwy, hall⟩ := hat
    obtain ⟨hux', _⟩ := hpath hpx (hρ x) hux
    obtain ⟨hwy', hvw⟩ := hpath hpy (hρ y) hwy
    refine ⟨u, w, hux', hwy', fun st hel => ?_⟩
    obtain ⟨ls, hls, hcel⟩ := hall st hel
    obtain ⟨hstLt, ls0, hls0, hcs⟩ := refsOk_elements_elem_lt hh hvw hel
    rw [hls] at hls0; cases hls0
    have hneT : st ≠ target := by
      intro heq; subst heq
      cases hspw : Footprints.spineOf w with
      | some st' =>
        have hstEq : st' = st := by
          cases w with
          | objAt fs cd oid =>
            simp only [Footprints.spineOf, Footprints.fieldsOf] at hspw
            simp only [elementsOf, hspw, Option.some.injEq] at hel
            exact hel
          | _ => simp [Footprints.spineOf, Footprints.fieldsOf] at hspw
        subst hstEq
        exact Footprints.knowledgeQuery_sound hk hh hρ _ _ _ hstLt hqsp
          (spine_mem hspA.1) (by simp only [Footprints.Region.mem, hwy]; simpa using Footprints.spineOf_lookup hspw)
      | none =>
        have hview : ∃ fm m buf o, roleAt W st = some (.owned o (.spine (.view fm m buf))) := by
          cases w with
          | objAt fs cd oid =>
            simp only [Footprints.spineOf, Footprints.fieldsOf] at hspw
            simp only [elementsOf, hspw] at hel
            cases cd with
            | view st' fm m =>
              simp only [Option.some.injEq] at hel; subst hel
              obtain ⟨buf, ov, hov⟩ := (hvw (.view st' fm m (fs.lookup arraySpineKey).isNone) (by simp [refs])).2
              exact ⟨fm, m, buf, ov, hov⟩
            | _ => simp at hel
          | _ => simp [elementsOf] at hel
        obtain ⟨fm, m, buf, ov, hrv⟩ := hview
        obtain ⟨ot, hroleT'⟩ := hroleT
        rw [hroleT'] at hrv; cases hrv
    have hneW : written ≠ some st := fun hwl => by
      obtain ⟨oc, h1⟩ := (hroleC st (hw.cell st hwl)).1
      obtain ⟨v0, hv0, hve⟩ := Option.bind_eq_some_iff.mp hls
      obtain ⟨u0, hu0, hcat, _⟩ := hh.2 st _ h1
      rw [hv0] at hu0; cases hu0
      cases v0 <;> simp [spineEntries, Cat, isSourceVal, Role.owned] at hve hcat
    have hls' : h'[st]?.bind spineEntries = some ls := by
      rw [hw.kept st hstLt hneT hneW]; exact hls
    refine ⟨ls, hls', fun c hc => ?_⟩
    obtain ⟨e, he, hne⟩ := hcel c hc
    obtain ⟨e0, hclt, he0, _⟩ := hcs c hc
    rw [he] at he0; cases he0
    have hcNeT : c ≠ target := fun heq => by
      subst heq
      obtain ⟨ot, hroleT'⟩ := hroleT
      obtain ⟨u0, hu0, hcat, _⟩ := hh.2 c _ hroleT'
      rw [he] at hu0; cases hu0
      obtain ⟨ls1, rfl⟩ := hcat
      have hrc : ∃ oc, roleAt W c = some (.owned oc .elem) := by
        cases hspw : Footprints.spineOf w with
        | some st' =>
          have hstEq : st' = st := by
            cases w with
            | objAt fs cd oid =>
              simp only [Footprints.spineOf, Footprints.fieldsOf] at hspw
              simp only [elementsOf, hspw, Option.some.injEq] at hel
              exact hel
            | _ => simp [Footprints.spineOf, Footprints.fieldsOf] at hspw
          subst hstEq
          obtain ⟨_, _, ls2, hls2, hcs2⟩ := refsOk_spine_region hh hvw hspw
          rw [hls2] at hls; simp [spineEntries] at hls; subst hls
          exact (hcs2 c hc).1
        | none =>
          cases w with
          | objAt fs cd oid =>
            simp only [Footprints.spineOf, Footprints.fieldsOf] at hspw
            simp only [elementsOf, hspw] at hel
            cases cd with
            | view st' fm m =>
              simp only [Option.some.injEq] at hel; subst hel
              obtain ⟨buf, ov, hrw⟩ := (hvw (.view st' fm m (fs.lookup arraySpineKey).isNone) (by simp [refs])).2
              obtain ⟨u1, hu1, ⟨cs, rfl, -⟩, hrefs1⟩ := hh.2 st' _ hrw
              rw [hu1] at hls; simp [spineEntries] at hls; subst hls
              obtain ⟨c', hc', heq'⟩ := List.mem_map.mp hc; cases heq'
              exact hrefs1 (.elem c) (by simp only [refs, List.mem_cons, List.mem_map]; exact .inr ⟨c, hc', rfl⟩)
            | _ => simp at hel
          | _ => simp [elementsOf] at hel
      obtain ⟨oc, hrc⟩ := hrc
      rw [hroleT'] at hrc; cases hrc
    have hcNeW : written ≠ some c := fun hwl => by
      have hm1 : (Footprints.Region.cells a).mem ρ h c = true := cells_mem hspA.1 hspA.2 (hw.cell c hwl)
      have hm2 : (Footprints.Region.pathCells y py).mem ρ h c = true := by
        simp only [Footprints.Region.mem, hwy, List.contains_iff_mem]
        exact Footprints.elementsOf_entries_sub hel (by simp [Footprints.entriesAt, hls, hc])
      exact Footprints.knowledgeQuery_sound hk hh hρ _ _ _ hclt hqc hm1 hm2
    exact ⟨e, by rw [hw.kept c hclt hcNeT hcNeW]; exact he, hne⟩
  case bufferApart x px y py =>
    rw [hfact] at hsel hat
    show PathBuffersApart h' (ρ x) px (ρ y) py
    simp only [Bool.and_eq_true] at hsel
    obtain ⟨hpx, hpy⟩ := hsel
    obtain ⟨u, w, ba, bb, hux, hwy, hba, hbb, hne⟩ := hat
    obtain ⟨hux', hvu⟩ := hpath hpx (hρ x) hux
    obtain ⟨hwy', hvw⟩ := hpath hpy (hρ y) hwy
    have hvbKept : ∀ {v : Val} {bv : Nat}, RefsOk W v → viewBufferOf h v = some bv → viewBufferOf h' v = some bv := by
      intro v bv hrv hbv
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view st fm m =>
          simp only [viewBufferOf, descriptorSpine] at hbv ⊢
          cases hst : h[st]? with
          | none => rw [hst] at hbv; cases hbv
          | some sv =>
            rw [hst] at hbv
            obtain ⟨buf, ov, hrv'⟩ := (hrv (.view st fm m (fs.lookup arraySpineKey).isNone) (by simp [refs])).2
            have hneT : st ≠ target := fun heq => by
              subst heq; obtain ⟨ot, hrt⟩ := hroleT; rw [hrt] at hrv'; cases hrv'
            have hneW : written ≠ some st := fun hwl => by
              obtain ⟨oc, h1⟩ := (hroleC st (hw.cell st hwl)).1
              rw [hrv'] at h1; simp [Role.owned] at h1
            have hlt : st < h.length := (List.getElem?_eq_some_iff.mp hst).1
            rw [hw.kept st hlt hneT hneW, hst]; exact hbv
        | _ => simp [viewBufferOf, descriptorSpine] at hbv
      | _ => simp [viewBufferOf, descriptorSpine] at hbv
    exact ⟨u, w, ba, bb, hux', hwy', hvbKept hvu hba, hvbKept hvw hbb, hne⟩
  case guarded g p tag B =>
    rw [hfact] at hsel hat
    cases p with
    | cons _ _ => simp at hsel
    | nil =>
      cases B with
      | apart x px y py =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hsel
        obtain ⟨⟨hpx, hpy⟩, hsel⟩ := hsel
        obtain ⟨v, hv, hor⟩ := hat
        refine ⟨v, hv, hor.imp id fun hap => ?_⟩
        rcases hsel with hx | hy
        · exact hside x px y py hpx hpy hx hap
        · exact (hside y py x px hpy hpx hy (PathRegionsApart.symm hap)).symm
      | _ => simp at hsel
  all_goals (rw [hfact] at hsel; cases hsel)

/-- A write at the spine of `a`'s array keeps `writeAtoms` (`region-write`)
in each heap it returns in. -/
theorem writeAtoms_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {Ξ T : Fam} {k : Knowledge}
    {a : Nat} {ρ n W h} {flds : List (PropKey × Nat)} {cd : CallCode} {oid target : Nat}
    {xs : List (Option Nat)} {b : UInt64} {value : Val}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hobj : ρ a = .objAt flds cd oid) (hfield : flds.lookup arraySpineKey = some target)
    (hxs : h[target]? = some (.arr xs)) (hv : isVal value = true)
    (hs : Safe Ξ T n W h (.writeAt arraySpineKey (.objAt flds cd oid)
      (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value))) :
    SafePost Ξ T (fun h' _ => IndexHolds ε (writeAtoms G Γ k a) ρ h') n W h
      (.writeAt arraySpineKey (.objAt flds cd oid)
        (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value)) := by
  cases n with
  | zero => assumption
  | succ n =>
  have hu : RegionOf h (ρ a) (some target) xs :=
    .inr ⟨target, rfl, by simp [hobj, Footprints.spineOf, Footprints.fieldsOf, hfield], hxs⟩
  have htl : target < h.length := (List.getElem?_eq_some_iff.mp hxs).1
  apply elementWrite_post hfield hxs hv _ _ hs
  · intro cell hc
    have hm : some cell ∈ xs := by
      unfold elemLoc at hc
      cases hi : indexOfBits b with
      | none => simp [hi] at hc
      | some i =>
        simp only [hi, Option.bind_some] at hc
        cases hl : xs[i]? with
        | none => simp [hl] at hc
        | some o =>
          simp only [hl, Option.bind_some] at hc
          cases hc
          exact List.mem_of_getElem? hl
    refine writeAtoms_after (written := some cell) he hk hh hρ hu ⟨⟨xs, ?_, fun l hl => .inl hl⟩, fun l _ hl hc' => ?_, ?_⟩
    · rw [List.getElem?_set_self (by simpa using htl)]
    · have hne : cell ≠ l := fun he => hc' (by rw [he])
      rw [List.getElem?_set_ne (Ne.symm hl), List.getElem?_set_ne hne]
    · intro c hc'; cases hc'; exact hm
  · intro i _ _
    refine writeAtoms_after (written := none) he hk hh hρ hu
      ⟨⟨placeAt xs i h.length, ?_, fun l hl => ExpressionEffects.placeAt_mem hl⟩, fun l hlt hl _ => ?_, ?_⟩
    · rw [List.getElem?_set_self (by simp; omega)]
    · rw [List.getElem?_set_ne (Ne.symm hl), List.getElem?_append_left hlt]
    · intro c hc'; cases hc'

/-! ## The length after a write at the length (EXPRESSION-TYPING.md, "Writes at a checked index")

A write `x[k] = v` at `0 ≤ k ≤ |x|` leaves `|x| = max(|x|_before, k + 1)`
with the index `k` present: a present cell keeps the spine, and a fresh
cell is placed at `k` (`placeAt`). So `k < |x|` after it (`write-bound`), and
where `k = |x|` before it, every linear fact over `|x|` and terms the write
keeps holds with `|x|` one longer (`write-append`). -/

/-! ## An index's bits denote an integer -/

/-- **A double an index reads is a safe integer**: the bits `indexOfBits`
reads as `i` are `±0` or `bitsOfNat i`. -/
theorem index_safeInt {x : UInt64} {i : Nat} (h : indexOfBits x = some i) : SafeIntegers.SafeInt x i := by
  obtain ⟨hd, hi⟩ := IndexNumbers.indexOfBits_denotes h
  have hx := x.toNat_lt
  rcases hd with ⟨hz, rfl⟩ | ⟨hs, h1, h2, hv⟩
  · have h0 : (bitsOfNat 0).toNat = 0 := SafeIntegers.bitsOfNat_zero
    refine ⟨by decide, ?_⟩
    rcases hz with hz | hz
    · exact .inl ⟨by decide, by show x.toNat = (bitsOfNat 0).toNat; rw [hz, h0]⟩
    · exact .inr ⟨by decide, by show x.toNat = (bitsOfNat 0).toNat + 2 ^ 63; rw [hz, h0]⟩
  · have hpos := IndexNumbers.denotes_pos hv
    rcases IndexNumbers.denotes_bitsOfNat (L := i) (by omega) with ⟨-, h0⟩ | ⟨hs', h1', h2', hv'⟩
    · omega
    have hc := IndexNumbers.lex_scaled (m1 := x.toNat % 2 ^ 52 + 2 ^ 52) (m2 := (bitsOfNat i).toNat % 2 ^ 52 + 2 ^ 52)
      (E1 := x.toNat / 2 ^ 52 % 2 ^ 11) (E2 := (bitsOfNat i).toNat / 2 ^ 52 % 2 ^ 11) (by omega) (by omega) h1 h1'
    have hsc : IndexNumbers.scaled x = IndexNumbers.scaled (bitsOfNat i) := by rw [hv, hv']
    unfold IndexNumbers.scaled at hsc
    rw [hsc, Nat.compare_eq_eq.mpr rfl] at hc
    have hy := (bitsOfNat i).toNat_lt
    have key : ∀ o1 o2 : Ordering, o1.then o2 = .eq → o1 = .eq ∧ o2 = .eq := by decide
    obtain ⟨he1, he2⟩ := key _ _ hc
    have hE := Int.compare_eq_eq.mp he1
    have hm := Nat.compare_eq_eq.mp he2
    have d1 := Nat.div_add_mod x.toNat (2 ^ 52)
    have d2 := Nat.div_add_mod (bitsOfNat i).toNat (2 ^ 52)
    have heq : x.toNat = (bitsOfNat i).toNat := by omega
    refine ⟨by rw [Int.natAbs_natCast]; omega, .inl ⟨Int.natCast_nonneg _, by rw [Int.natAbs_natCast]; exact heq⟩⟩

open HeapKnowledge in
/-- The change of a term: the receiver's length grows by the actual count. -/
def appendDelta (i count : Nat) (t : Term) : Int :=
  if t == Term.length i then count else 0

open HeapKnowledge in
def appendFact (i count : Nat) : Linear.Fact Term → Linear.Fact Term
  | .le F d => .le F (d + Linear.Form.eval (appendDelta i count) F)
  | .ne F d => .ne F (d + Linear.Form.eval (appendDelta i count) F)

open HeapKnowledge in
/-- A linear fact translated by the exact change of its terms. -/
theorem append_fact_holds {i count : Nat} {ρ : Env} {h h' : Heap} {F : Linear.Fact Term}
    (terms : ∀ t ∈ F.vars, ∀ n, termValue ε ρ h t = some n →
      termValue ε ρ h' t = some (n + appendDelta i count t))
    (hF : (IndexFact.linear F).HoldsAt ε ρ h) :
    (IndexFact.linear (appendFact i count F)).HoldsAt ε ρ h' := by
  obtain ⟨hd, hF⟩ := hF
  have hd' : ∀ t ∈ F.vars, (termValue ε ρ h' t).isSome := by
    intro t ht
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hd t ht)
    simp [terms t ht n hn]
  have eval : ∀ G : Linear.Form Term, (∀ t ∈ G.map (·.1), t ∈ F.vars) →
      Linear.Form.eval (termValuation ε ρ h') G =
        Linear.Form.eval (termValuation ε ρ h) G + Linear.Form.eval (appendDelta i count) G := by
    intro G
    induction G with
    | nil => intro _; simp [Linear.Form.eval]
    | cons tc G ih =>
      obtain ⟨t,c⟩ := tc
      intro hm
      have ht := hm t (by simp)
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hd t ht)
      have hn' := terms t ht n hn
      have hi := ih (fun t ht => hm t (by simp [ht]))
      simp only [Linear.Form.eval, termValuation, hn, hn', Option.getD_some, Int.mul_add, hi]
      omega
  cases F with
  | le G d =>
    refine ⟨hd', ?_⟩
    have he := eval G (fun _ ht => ht)
    simp only [appendFact, Linear.Fact.Holds] at hF ⊢
    omega
  | ne G d =>
    refine ⟨hd', ?_⟩
    have he := eval G (fun _ ht => ht)
    simp only [appendFact, Linear.Fact.Holds] at hF ⊢
    omega


/-- **The spine after a write at an index at most its length**: the written
array's spine, at its location, lists a cell at the index, so the index is
below its length; where the index was at the length, the spine is one
longer. -/
theorem boundedWrite_spine [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' _ => ∃ s ls ls' b idx, Footprints.spineOf (ρ a) = some s ∧ h[s]? = some (.arr ls) ∧
        h'[s]? = some (.arr ls') ∧ ρ i = .num b ∧ indexOfBits b = some idx ∧ idx < ls'.length ∧
        ls'.length ≤ max ls.length (idx + 1) ∧ (ls.length ≤ idx → ls'.length = ls.length + 1))
      n W h (instantiate 0 ρ j.term) := by
  simp only [boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, -⟩, htypes⟩, hbd⟩, hnul⟩ := hc
  rw [boundedSlots_eq hslots] at href ⊢
  split at htypes
  · rename_i R V hR hV
    split at htypes
    · rename_i E hE
      obtain ⟨fs, vs, os, ms, ks, st, _, S, pr, hrep, hm, hS⟩ := writableElement_sound hE
      obtain ⟨s, ls, b, idx, hs, hl, hb, hidx, hle⟩ := bounded_sound hbd hk
      have hv : meaning G E n W (ρ v) := PositiveCertificates.acceptedUsing (Bool.and_eq_true _ _ |>.mp htypes).1 n W _ (he.2 v V hV)
      have hsafe := boundedWrite_safe (Ξ := excOf G) hrep hm hS (he.2 a R hR) hs hl hidx (by simpa using hle) hv hw hh
        (tyIn_sound (G.sorted G.env) (Bool.and_eq_true _ _ |>.mp htypes).2 hv).1
        (by simpa [instantiate, hb] using href)
      have hsafe' := Safe_mono n (fun m _ X u hu => (represents_back (c := .nul) hnul m X u) hu) W h _ hsafe
      obtain ⟨flds, cd, oid, hoi⟩ : ∃ flds cd oid, ρ a = .objAt flds cd oid := by
        cases hra : ρ a
        case objAt => exact ⟨_, _, _, rfl⟩
        all_goals rw [hra] at hs; simp [Footprints.spineOf, Footprints.fieldsOf] at hs
      have hfl : flds.lookup arraySpineKey = some s := by
        simpa [Footprints.spineOf, Footprints.fieldsOf, hoi] using hs
      have hval : isVal (ρ v) = true := (meaning_value hv).1
      have hslt : s < h.length := (List.getElem?_eq_some_iff.mp hl).1
      have hle' : idx ≤ ls.length := by simpa using hle
      simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hb]
      rw [hoi] at hsafe' ⊢
      refine elementWrite_post hfl hl hval (fun cell hcell => ?_) (fun i' hi' _ => ?_) hsafe'
      · have hlt : idx < ls.length := by
          simp only [elemLoc, hidx, Option.bind_some] at hcell
          cases hq : ls[idx]? with
          | none => simp [hq] at hcell
          | some o => exact (List.getElem?_eq_some_iff.mp hq).1
        refine ⟨s, ls, ls, b, idx, hoi ▸ hs, hl, ?_, rfl, hidx, hlt, by omega, fun h1 => absurd h1 (by omega)⟩
        rw [List.getElem?_set_self (by simpa using hslt)]
      · rw [hidx] at hi'; cases hi'
        refine ⟨s, ls, placeAt ls idx h.length, b, idx, hoi ▸ hs, hl, ?_, rfl, hidx, ?_, ?_, fun h1 => ?_⟩
        · rw [List.getElem?_set_self (by simp; omega)]
        · rw [placeAt_length]; omega
        · rw [placeAt_length]; omega
        · rw [placeAt_length]; omega
    · cases htypes
  · cases htypes

/-- The unconditional linear facts among atoms: the facts before a step a
composition reads (`HeapKnowledge.compose`). -/
def unconditionalLinear (as : List IndexAtom) : List (Linear.Fact Term) :=
  as.filterMap fun a => match a.cond, a.fact with
    | none, .linear F => some F
    | _, _ => none

theorem unconditionalLinear_holds {as : List IndexAtom} {ρ : Env} {h : Heap} (he : IndexHolds ε as ρ h) :
    ∀ F ∈ unconditionalLinear as, (IndexFact.linear F).HoldsAt ε ρ h := by
  intro F hF
  obtain ⟨a, ha, hm⟩ := List.mem_filterMap.mp hF
  split at hm
  · rename_i G hc hf
    cases hm
    have := he a ha (fun b hb => by rw [hc] at hb; cases hb)
    rwa [hf] at this
  · cases hm

/-- A term a change keeps, read after it at its own slot. -/
def keptOf (c : Changes) (first : Nat → String → Bool) (t : Term) : Option Term :=
  if t.keptBy c first then some t else none

theorem keptOf_sound {c : Changes} {first : Nat → String → Bool} {ρ : Env} {h h' : Heap}
    (hc : c.Holds h h') (hf : FirstKept first ρ h h') :
    ∀ t t' n, keptOf c first t = some t' → termValue ε ρ h t = some n → termValue ε ρ h' t' = some n := by
  intro t t' n ht hn
  unfold keptOf at ht
  split at ht
  · rename_i hk; cases ht; exact termValue_kept hc hf hk hn
  · cases ht

/-- A term a change grows (`Term.grownBy`), read after it at its own slot. -/
def grownOf (c : Changes) (first : Nat → String → Bool) (t : Term) : Option Term :=
  if t.grownBy c first then some t else none

theorem grownOf_sound {c : Changes} {first : Nat → String → Bool} {ρ : Env} {h h' : Heap}
    (hc : c.Holds h h') (hf : FirstKept first ρ h h') :
    ∀ t t' n, grownOf c first t = some t' → termValue ε ρ h t = some n →
      ∃ n', termValue ε ρ h' t' = some n' ∧ n ≤ n' := by
  intro t t' n ht hn
  unfold grownOf at ht
  split at ht
  · rename_i hg; cases ht; exact termValue_grown hc hf hg hn
  · cases ht

/-- **The exact growth of a spine's length**: the length of the slot `a`'s
array after the step is its length before it plus `count`, as two facts over
the before- and after-lengths; the length after defined. -/
def lengthGrowth (a count : Nat) : StepRelation :=
  { facts := [.le [(.before (Term.length a), 1), (.after (Term.length a), -1)] (-(count : Int)),
      .le [(.before (Term.length a), -1), (.after (Term.length a), 1)] count]
    defined := [Term.length a] }

/-- The growth relation holds of a step that leaves the array's spine one
`count` longer wherever it was defined. -/
theorem lengthGrowth_holds {a count : Nat} {ρ ρ' : Env} {h h' : Heap}
    (hg : ∀ n, termValue ε ρ h (Term.length a) = some n → termValue ε ρ' h' (Term.length a) = some (n + count)) :
    (lengthGrowth a count).Holds ε ρ h ρ' h' := by
  have hd : (termValue ε ρ h (Term.length a)).isSome → ∃ n, termValue ε ρ h (Term.length a) = some n ∧
      termValue ε ρ' h' (Term.length a) = some (n + count) := by
    intro hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨n, hn, hg n hn⟩
  refine ⟨fun F hF hdef => ?_, fun hall t ht => ?_, fun t ht => by simp [lengthGrowth] at ht⟩
  · obtain ⟨n, hn, hn'⟩ := hd (hdef _ (by
      simp only [lengthGrowth, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl <;> simp [Linear.Fact.vars]))
    simp only [lengthGrowth, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl <;>
      simp only [Linear.Fact.Holds, Linear.Form.eval, StepVar.value, termValuation, hn, hn', Option.getD_some] <;> omega
  · simp only [lengthGrowth, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst ht
    obtain ⟨n, -, hn'⟩ := hd (hall (.le [(.before (Term.length a), 1), (.after (Term.length a), -1)] (-(count : Int)))
      (by simp [lengthGrowth]) _ (by simp [Linear.Fact.vars]))
    simp [hn']

/-- **The facts a write at the length carries** (`write-append`, an instance
of the composition): the unconditional linear facts of the write's entry
over the written array's length, each term the write keeps read after it,
with the length one longer (`lengthGrowth a 1`) and each length it grows at
least what it was (`growth`). -/
def writeCarried (a : Nat) (first : Nat → String → Bool) (k : Knowledge) : List IndexAtom :=
  (compose (keptOf (Changes.ofClosed ⟨.any, .grow, .grow⟩) first) (unconditionalLinear k.indices)
    ((lengthGrowth a 1).join (growth (grownOf (Changes.ofClosed ⟨.any, .grow, .grow⟩) first)
      (unconditionalLinear k.indices)))).map
    fun F => { fact := .linear F }

/-- The slot guards `(s, tag)` appearing on unconditional guarded linear facts of `k`. -/
def guardedLinearGuards (k : Knowledge) : List (Nat × GuardTag) :=
  (k.indices.filterMap fun atom => match atom.cond, atom.fact with
    | none, .guarded s [] tag (.linear _) => some (s, tag)
    | _, _ => none).eraseDups

/-- The linear facts holding in `k` when slot guard `(s, tag)` does not hold:
all unconditional linear facts plus all linear facts guarded by `(s, tag)`. -/
def linearUnderGuard (s : Nat) (tag : GuardTag) (k : Knowledge) : List (Linear.Fact Term) :=
  unconditionalLinear k.indices ++ k.indices.filterMap fun atom => match atom.cond, atom.fact with
    | none, .guarded s' [] tag' (.linear F) => if s' == s && tag' == tag then some F else none
    | _, _ => none

/-- The guarded facts a write at the length carries (`write-append`, under a
slot guard `(s, tag)`): for each guard `(s, tag)` under which the entry facts
entail `a.length <= i`, compose `lengthGrowth a 1` with `linearUnderGuard s tag k`
and re-guard each resulting linear fact by `(s, tag)`. -/
def guardedWriteCarried (a i : Nat) (first : Nat → String → Bool) (k : Knowledge) : List IndexAtom :=
  let guards := guardedLinearGuards k
  if guards.isEmpty then [] else
  let uncond := unconditionalLinear k.indices
  let K0 := Linear.Known.build uncond []
  guards.flatMap fun (s, tag) =>
    let extra := k.indices.filterMap fun atom => match atom.cond, atom.fact with
      | none, .guarded s' [] tag' (.linear F) => if s' == s && tag' == tag then some F else none
      | _, _ => none
    let K := extra.foldl Linear.Known.add K0
    if K.entails (.le [(Term.length a, 1), (Term.value i, -1)] 0) then
      let fs := uncond ++ extra
      (compose (keptOf (Changes.ofClosed ⟨.any, .grow, .grow⟩) first) fs
        ((lengthGrowth a 1).join (growth (grownOf (Changes.ofClosed ⟨.any, .grow, .grow⟩) first) fs))).map
        fun F => { fact := .guarded s [] tag (.linear F) }
    else []

/-- The facts a write at a checked index states of its spine, at the entry's
slots (`write-bound`, `write-append`): the index below the length; and, where
the write grows the spines (`ExpressionEffects.elemWriteStep`) and the facts
(unconditional or under a slot guard) entail the index at least the length,
the facts `writeCarried` and `guardedWriteCarried` compose. -/
def atLengthAtoms [DecidableEq ι] (G : NormalGraph ι) (j : Sequent ι) (k : Knowledge) (a i : Nat) :
    List IndexAtom :=
  { fact := .bound a i true } ::
    ((if termDefined k.indices (Term.length a) then
        [{ fact := .linear (.le [(Term.value i, 1), (Term.length a, -1)] (-1)) }] else []) ++
    (if (ExpressionEffects.elemWriteStep G j.context j.term).isSome then
      (if entailsKnown k.indices (.le [(Term.length a, 1), (Term.value i, -1)] 0) then
         writeCarried a (HeapExpressionRules.stableFirst G j.context) k else []) ++
      guardedWriteCarried a i (HeapExpressionRules.stableFirst G j.context) k
    else []))

theorem atLengthAtoms_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' _ => IndexHolds ε (atLengthAtoms G j k a i) ρ h') n W h (instantiate 0 ρ j.term) := by
  have hst := boundedWrite_spine hc he hk hw hh href
  -- `write-bound`, and its linear fact where the entry's length is defined.
  have hbound : ∀ h', (∃ s ls ls' b idx, Footprints.spineOf (ρ a) = some s ∧ h[s]? = some (.arr ls) ∧
      h'[s]? = some (.arr ls') ∧ ρ i = .num b ∧ indexOfBits b = some idx ∧ idx < ls'.length ∧
      ls'.length ≤ max ls.length (idx + 1) ∧ (ls.length ≤ idx → ls'.length = ls.length + 1)) →
      IndexHolds ε ({ fact := .bound a i true } :: if termDefined k.indices (Term.length a) then
        [{ fact := .linear (.le [(Term.value i, 1), (Term.length a, -1)] (-1)) }] else []) ρ h' := by
    intro h' ⟨s, ls, ls', b, idx, hs, hl, hl', hb, hidx, hlt, hmx, _⟩ atom hm _
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨s, ls', b, idx, hs, hl', hb, hidx, by simp; omega⟩
    · split at hm
      · rename_i hdef
        simp only [List.mem_singleton] at hm
        subst hm
        obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp (termDefined_sound hk.2.2.2.2.2 hdef)
        simp only [termValue_length] at hn0
        obtain ⟨s0, ls0, hs0, hls0, -, hmax0⟩ := lengthOf_spine hn0
        rw [hs] at hs0; cases hs0
        rw [hl] at hls0; cases hls0
        have hmax : ls'.length ≤ maxArrayLength := by
          have := indexOfBits_lt hidx; omega
        have hlv := lengthOf_of_spine hs hl' hmax
        have hiv : intValue (ρ i) = some (idx : Int) := by
          rw [hb]; exact HeapKnowledge.intValue_num (index_safeInt hidx)
        refine ⟨fun t ht => ?_, ?_⟩
        · simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false] at ht
          rcases ht with rfl | rfl
          · simp [hiv]
          · simp [hlv]
        · simp only [Linear.Fact.Holds, Linear.Form.eval, termValuation, termValue_value, termValue_length,
            hiv, hlv, Option.getD_some]
          omega
      · cases hm
  -- `write-append`: the composition with the length one longer (unconditional and guarded).
  have happ : SafePost (excOf G) (meaning G j.type)
      (fun h' _ => IndexHolds ε (if (ExpressionEffects.elemWriteStep G j.context j.term).isSome then
        (if entailsKnown k.indices (.le [(Term.length a, 1), (Term.value i, -1)] 0) then
           writeCarried a (HeapExpressionRules.stableFirst G j.context) k else []) ++
        guardedWriteCarried a i (HeapExpressionRules.stableFirst G j.context) k else []) ρ h')
      n W h (instantiate 0 ρ j.term) := by
    by_cases hws : (ExpressionEffects.elemWriteStep G j.context j.term).isSome = true
    · rw [ite_eq_left hws]
      obtain ⟨wi, hwi⟩ := Option.isSome_iff_exists.mp hws
      have hgrow := HeapExpressionRules.stableFirst_frame he hw hh
        (ExpressionEffects.elemWriteStep_grow hwi he hh (HeapObservations.erase hst))
      refine weaken (fun h' _ hq => ?_) (safePost_and hst hgrow)
      obtain ⟨⟨s, ls, ls', b, idx, hs, hl, hl', hb, hidx, hlt, -, hgr⟩, hch, hfirst⟩ := hq
      have hiv : termValuation ε ρ h (Term.value i) = idx := by
        simp [termValuation, hb, HeapKnowledge.intValue_num (index_safeInt hidx)]
      have hR_of : (Linear.Fact.Holds (termValuation ε ρ h) (.le [(Term.length a, 1), (Term.value i, -1)] 0)) →
          (lengthGrowth a 1).Holds ε ρ h ρ h' := fun hge => lengthGrowth_holds fun m hm' => by
        simp only [termValue_length] at hm' ⊢
        obtain ⟨s0, ls0, hs0, hls0, rfl, -⟩ := lengthOf_spine hm'
        rw [hs] at hs0; cases hs0
        rw [hl] at hls0; cases hls0
        have hlv : termValuation ε ρ h (Term.length a) = ls.length := by
          simp [termValuation, hm']
        simp only [Linear.Fact.Holds, Linear.Form.eval, hlv, hiv] at hge
        have hlen := hgr (by omega)
        have hmax : ls'.length ≤ maxArrayLength := by
          have := indexOfBits_lt hidx; omega
        rw [lengthOf_of_spine hs hl' hmax, hlen]
        simp
      intro atom hm _
      rcases List.mem_append.mp hm with hm | hm
      · split at hm
        · rename_i hent
          have hR := hR_of (entailsKnown_sound hk.2.2.2.2.2 hent)
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
          exact compose_holds (unconditionalLinear_holds hk.2.2.2.2.2) (keptOf_sound hch hfirst)
            (StepRelation.join_holds hR (growth_holds (grownOf_sound hch hfirst))) F hF
        · cases hm
      · simp only [guardedWriteCarried] at hm
        split at hm
        · cases hm
        · obtain ⟨⟨gs, tag⟩, -, hm⟩ := List.mem_flatMap.mp hm
          dsimp only at hm
          split at hm
          · rename_i hent
            obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
            refine ⟨ρ gs, rfl, ?_⟩
            by_cases htg : tag.holds (ρ gs)
            · exact .inl htg
            · have hfs : ∀ G' ∈ linearUnderGuard gs tag k,
                  (∀ t ∈ G'.vars, (termValue ε ρ h t).isSome = true) ∧ Linear.Fact.Holds (termValuation ε ρ h) G' := by
                intro G' hG'
                rcases List.mem_append.mp hG' with hG' | hG'
                · exact unconditionalLinear_holds hk.2.2.2.2.2 G' hG'
                · obtain ⟨a', ha', hmap⟩ := List.mem_filterMap.mp hG'
                  cases hcd' : a'.cond with
                  | some _ => simp [hcd'] at hmap
                  | none =>
                    cases hft' : a'.fact with
                    | guarded s' p' tag' B' =>
                      cases p' with
                      | cons _ _ => simp [hcd', hft'] at hmap
                      | nil =>
                        cases B' with
                        | linear F' =>
                          simp only [hcd', hft', Bool.and_eq_true, beq_iff_eq] at hmap
                          split at hmap
                          · rename_i heq
                            cases hmap
                            obtain ⟨rfl, rfl⟩ := heq
                            have haH := hk.2.2.2.2.2 a' ha' (by simp [hcd'])
                            rw [hft'] at haH
                            obtain ⟨v', hv', hor'⟩ := haH
                            simp only [readGuard, Option.some.injEq] at hv'
                            subst hv'
                            exact hor'.resolve_left htg
                          · cases hmap
                        | _ => simp [hcd', hft'] at hmap
                    | _ => simp [hcd', hft'] at hmap
              have hK0 : (Linear.Known.build (unconditionalLinear k.indices) []).Holds (termValuation ε ρ h) :=
                Linear.Known.build_holds (fun G' hG' => (hfs G' (List.mem_append_left _ hG')).2) (by simp)
              have hK : ((k.indices.filterMap fun atom => match atom.cond, atom.fact with
                  | none, .guarded s' [] tag' (.linear F) => if s' == gs && tag' == tag then some F else none
                  | _, _ => none).foldl Linear.Known.add (Linear.Known.build (unconditionalLinear k.indices) [])).Holds
                  (termValuation ε ρ h) := by
                intro G' hG'
                rcases Linear.Known.mem_foldl_add hG' with h0 | h1
                · exact hK0 G' h0
                · exact (hfs G' (List.mem_append_right _ h1)).2
              have hR := hR_of (Linear.Known.entails_sound hK hent)
              exact .inr (compose_holds hfs (keptOf_sound hch hfirst)
                (StepRelation.join_holds hR (growth_holds (grownOf_sound hch hfirst))) F hF)
          · cases hm
    · rw [ite_eq_right hws]
      exact weaken (fun _ _ _ => indexHolds_nil _ _) hst
  refine weaken (fun h' _ hq => ?_) (safePost_and hst happ)
  have hb0 := hbound h' hq.1
  intro atom hm hcd
  unfold atLengthAtoms at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hb0 _ (List.mem_cons_self ..) hcd
  rcases List.mem_append.mp hm with hm | hm
  · exact hb0 _ (List.mem_cons_of_mem _ hm) hcd
  · exact hq.2 _ hm hcd

/-- The output of a write, with the facts it keeps one push deeper. -/
def addUniqueAtoms (base : List IndexAtom) : List IndexAtom → List IndexAtom
  | [] => base
  | a :: xs => addUniqueAtoms (if base.contains a then base else a :: base) xs

private theorem addUniqueAtoms_holds {ε ρ h} :
    ∀ {base xs : List IndexAtom}, IndexHolds ε base ρ h → IndexHolds ε xs ρ h →
      IndexHolds ε (addUniqueAtoms base xs) ρ h
  | _, [], hb, _ => hb
  | base, a :: xs, hb, hx => by
    unfold addUniqueAtoms
    have hxs : IndexHolds ε xs ρ h := fun b hm hc => hx b (List.mem_cons_of_mem a hm) hc
    split
    · exact addUniqueAtoms_holds hb hxs
    · refine addUniqueAtoms_holds (fun b hm hc => ?_) hxs
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hx b (List.mem_cons_self ..) hc
      · exact hb b hm hc

def withWritten (out : Knowledge) (kept : List IndexAtom) : Knowledge :=
  { out with indices := addUniqueAtoms out.indices (shiftIndices kept) }

theorem withWritten_sound {Ξ T : Fam} {out : Knowledge} {kept : List IndexAtom} {ρ n W h t}
    (hk : SafePost Ξ T (fun h' _ => IndexHolds ε kept ρ h') n W h t)
    (ho : SafePost Ξ T (fun h' u => Holds out ε (push u ρ) h') n W h t) :
    SafePost Ξ T (fun h' u => Holds (withWritten out kept) ε (push u ρ) h') n W h t :=
  weaken (fun _ u hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2.1,
    addUniqueAtoms_holds hq.1.2.2.2.2.2 (shiftIndices_holds (v := u) hq.2)⟩)
    (safePost_and ho hk)

/-- **An element write's change** (`weak-update`'s effect): at any index, it
sets the spine location to an array spine and at most one element location
to the written value, and leaves every other old location as it was; a
fresh element's location is past the heap. The spine location held a spine
and holds one. -/
theorem elementWrite_into {Ξ T : Fam} {h : Heap} {flds : List (PropKey × Nat)} {cd : CallCode}
    {oid target : Nat} {iv value : Tm} {R : ValueSets.ValueSet} {n W}
    (hfield : flds.lookup arraySpineKey = some target) (hiv : isVal iv = true) (hR : R.mem value = true)
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : Safe Ξ T n W h (.writeAt arraySpineKey (.objAt flds cd oid)
      (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) iv value))) :
    SafePost Ξ T (fun h' _ => HeapExpressionRules.IntoContents (fun _ => True) (some R) h h')
      n W h (.writeAt arraySpineKey (.objAt flds cd oid)
        (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) iv value)) := by
  have hv : isVal value = true := ValueSets.ValueSet.mem_isVal hR
  cases n with
  | zero => exact hs
  | succ n1 =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hbad, _⟩ | hr) | ⟨U1, h1, t1, hx1, hu1, step1, hh1, hs1⟩
    · simp [isVal] at hbad
    · exact .inl (.inr hr)
    obtain ⟨u, hu, rfl, rfl⟩ := ExpressionEffects.elem_read_inv hfield step1
    have huv : isVal u = true := HeapExpressionRules.heap_values hw hh target u hu
    have htlt : target < h.length := (List.getElem?_eq_some_iff.mp hu).1
    refine .inr ⟨U1, h, _, hx1, hu1, step1, hh1, ?_⟩
    cases n1 with
    | zero => exact hs1
    | succ n2 =>
      obtain ⟨hrf1, hs1⟩ := hs1
      refine ⟨hrf1, ?_⟩
      rcases hs1 with (⟨hbad, _⟩ | hr) | ⟨U2, h2, t2, hx2, hu2, step2, hh2, hs2⟩
      · simp [isVal] at hbad
      · exact .inl (.inr hr)
      obtain ⟨b', xs, -, rfl, hcase⟩ := ExpressionEffects.elem_set_inv rfl huv hiv hv step2
      rcases hcase with ⟨cell, -, rfl, rfl⟩ | ⟨i, -, -, rfl, rfl⟩
      · refine .inr ⟨U2, _, _, hx2, hu2, step2, hh2,
          (ExpressionEffects.write_back_post hfield ?_ hs2).post⟩
        intro l w hl
        by_cases hlt : l = target
        · subst hlt
          rw [hu] at hl; cases hl
          exact .inr (.inl ⟨xs, xs, rfl, by rw [List.getElem?_set_self (by simpa using htlt)]⟩)
        · rw [List.getElem?_set_ne (Ne.symm hlt)]
          by_cases hlc : l = cell
          · subst hlc
            have hl' : l < h.length := (List.getElem?_eq_some_iff.mp hl).1
            exact .inr (.inr ⟨trivial, value, by rw [List.getElem?_set_self hl'], fun R' hR' => by cases hR'; exact hR⟩)
          · rw [List.getElem?_set_ne (Ne.symm hlc)]; exact .inl hl
      · refine .inr ⟨U2, _, _, hx2, hu2, step2, hh2,
          (ExpressionEffects.write_back_post hfield ?_ hs2).post⟩
        intro l w hl
        have hl' : l < h.length := (List.getElem?_eq_some_iff.mp hl).1
        by_cases hlt : l = target
        · subst hlt
          rw [hu] at hl; cases hl
          exact .inr (.inl ⟨xs, _, rfl, by rw [List.getElem?_set_self (by simp; omega)]⟩)
        · rw [List.getElem?_set_ne (Ne.symm hlt), List.getElem?_append_left hl']; exact .inl hl

/-- The cell facts an element write of a value of `R` keeps
(`weak-update`): those whose contents hold every value of `R`
(`HeapExpressionRules.keptCells`, nothing known apart). -/
def writtenCells (k : Knowledge) (R : Option ValueSets.ValueSet) : HeapFacts.Facts :=
  HeapExpressionRules.keptCells (fun _ => false) R k.cells

/-- `out` with the cell facts `cs` added. -/
def withCells (out : Knowledge) (cs : HeapFacts.Facts) : Knowledge :=
  { out with cells := out.cells ++ cs }

theorem withCells_sound {Ξ T : Fam} {out : Knowledge} {cs : HeapFacts.Facts} {ρ n W h t}
    (hc : SafePost Ξ T (fun h' u => HeapFacts.Holds cs (push u ρ) h') n W h t)
    (ho : SafePost Ξ T (fun h' u => Holds out ε (push u ρ) h') n W h t) :
    SafePost Ξ T (fun h' u => Holds (withCells out cs) ε (push u ρ) h') n W h t :=
  weaken (fun _ _ hq => ⟨fun f hf => (List.mem_append.mp hf).elim (hq.1.1 f) (hq.2 f), hq.1.2⟩)
    (safePost_and ho hc)

/-- **An element write keeps `writtenCells`** at any index: of an object
holding a spine, of a value of `R`. -/
theorem writtenCells_sound {Ξ T : Fam} {k : Knowledge} {R : Option ValueSets.ValueSet} {ρ : Env}
    {h : Heap} {flds : List (PropKey × Nat)} {cd : CallCode} {oid target : Nat} {iv value : Tm} {n W}
    (hk : Holds k ε ρ h) (hfield : flds.lookup arraySpineKey = some target) (hiv : isVal iv = true)
    (hR : ∀ R', R = some R' → R'.mem value = true)
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : Safe Ξ T n W h (.writeAt arraySpineKey (.objAt flds cd oid)
      (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) iv value))) :
    SafePost Ξ T (fun h' u => HeapFacts.Holds (writtenCells k R) (push u ρ) h') n W h
      (.writeAt arraySpineKey (.objAt flds cd oid)
        (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) iv value)) := by
  cases hRc : R with
  | none =>
    exact weaken (fun _ _ _ => by simp [writtenCells, HeapExpressionRules.keptCells,
      HeapExpressionRules.cellKept, HeapFacts.Holds]) (HeapObservations.of_safe hs)
  | some R' =>
    exact weaken (fun h' u hq => HeapExpressionRules.keptCells_holds hk.1 hq (fun _ _ ha => by cases ha))
      (elementWrite_into hfield hiv (hR R' hRc) hw hh hs)

/-- **A write at a checked index keeps `writtenCells`** (`weak-update`). -/
theorem boundedCells_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' u => HeapFacts.Holds (writtenCells k (HeapExpressionRules.valuesAt G j.context k v)) (push u ρ) h')
      n W h (instantiate 0 ρ j.term) := by
  have hs := boundedWrite_sound hc he hk hw hh href
  have hcheck := hc
  simp only [boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hslots, -⟩, htypes⟩, hbd⟩, -⟩ := hcheck
  have hvl : v < j.context.length := by
    split at htypes
    · rename_i R' V hR' hV; exact (List.getElem?_eq_some_iff.mp hV).1
    · cases htypes
  obtain ⟨s, ls, b, idx, hst, hl, hb, -, -⟩ := bounded_sound hbd hk
  obtain ⟨flds, cd, oid, hoi⟩ : ∃ flds cd oid, ρ a = .objAt flds cd oid := by
    cases hra : ρ a
    case objAt => exact ⟨_, _, _, rfl⟩
    all_goals rw [hra] at hst; simp [Footprints.spineOf, Footprints.fieldsOf] at hst
  have hfl : flds.lookup arraySpineKey = some s := by
    simpa [Footprints.spineOf, Footprints.fieldsOf, hoi] using hst
  have hval : isVal (ρ v) = true := (meaning_value (he.2 v _ (List.getElem?_eq_getElem hvl))).1
  rw [boundedSlots_eq hslots] at hs ⊢
  simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hb, hoi] at hs ⊢
  exact writtenCells_sound hk hfl rfl (fun R' hR' => HeapExpressionRules.valuesAt_sound hR' he hk) hw hh
    (HeapObservations.erase hs)

/-- The slot an element write's value is read from. -/
def writeValue (t : Tm) : Option Nat :=
  match ExpressionEffects.elemVarWriteSlots t with
  | some (_, _, _, k) => some k
  | none => (ExpressionEffects.elemWriteSlots t).map fun (_, _, _, k) => k

/-- **An element write whose typing gives its change writes a spine field**:
its array slot holds an object with a spine, its index is a value, and it
writes the value of `writeValue`'s slot. -/
theorem writeStep_spine [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {t : Tm}
    {w : Nat × Footprints.Change} {ρ n W}
    (hc : ExpressionEffects.elemWriteStep G Γ t = some w) (he : EnvOk G Γ ρ n W) :
    ∃ flds cd oid fl iv v, ρ w.1 = .objAt flds cd oid ∧ flds.lookup arraySpineKey = some fl ∧ isVal iv = true ∧
      writeValue t = some v ∧ v < Γ.length ∧
      instantiate 0 ρ t = .writeAt arraySpineKey (.objAt flds cd oid)
        (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) iv (ρ v)) := by
  obtain ⟨i, s⟩ := w
  rcases ExpressionEffects.elemWriteStep_cases hc with ⟨j, k, Ref, rfl, hk, hj, hi, hsel, -⟩ |
    ⟨b, k, Ref, idx, present, rfl, hk, hi, -, hst, -⟩
  · obtain ⟨B, _, L, hmem, -, hbag⟩ := ExpressionEffects.spineFieldEvery_sound hsel (he.2 _ Ref hi)
    obtain ⟨flds, code, oid, hl0, _, hrec⟩ := hbag
    obtain ⟨flds1, fl, cfl, oid', hproj, hfd, -, -⟩ :=
      recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨L, hmem, rfl⟩) hrec
    cases hproj
    refine ⟨flds, code, oid, fl, ρ j, k, hl0, hfd,
      (meaning_value (he.2 j Γ[j] (List.getElem?_eq_getElem hj))).1,
      by simp [writeValue, ExpressionEffects.elemVarWriteSlots], hk, ?_⟩
    simp [instantiate, hl0]
  · obtain ⟨B, _, L, hmem, -, hbag⟩ := ExpressionEffects.spineField_sound hst (he.2 _ Ref hi)
    obtain ⟨flds, code, oid, hl0, _, hrec⟩ := hbag
    obtain ⟨flds1, fl, cfl, oid', hproj, hfd, -, -⟩ :=
      recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨L, hmem, rfl⟩) hrec
    cases hproj
    refine ⟨flds, code, oid, fl, .num b, k, hl0, hfd, rfl,
      by simp [writeValue, ExpressionEffects.elemVarWriteSlots, ExpressionEffects.elemWriteSlots], hk, ?_⟩
    simp [instantiate, hl0]

/-- The knowledge after a step that is an element write at any index: `out`,
and every atom the change `{value: any, spine: grow}` keeps, a linear fact
whose length terms have non-positive coefficients and whose other terms read
no location holding an object or a number, or locations a stable field holds
(`ExpressionEffects.elemWriteStep_grow`, `stable-first`); and the cell facts the
write's change respects (`writtenCells`, `weak-update`). -/
def growOutput [DecidableEq ι] (G : NormalGraph ι) (j : Sequent ι) (k out : Knowledge) : Knowledge :=
  if (ExpressionEffects.elemWriteStep G j.context j.term).isSome then
    withCells (withWritten out (keptIndices (Changes.ofClosed ⟨.any, .grow, .grow⟩) (HeapExpressionRules.stableFirst G j.context)
      k.indices))
      (match writeValue j.term with
        | some v => writtenCells k (HeapExpressionRules.valuesAt G j.context k v)
        | none => [])
  else out

theorem growOutput_sound [DecidableEq ι] {G : NormalGraph ι} {j : Sequent ι} {k out : Knowledge} {T : Fam}
    {ρ n W h} (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : SafePost (excOf G) T (fun h' u => Holds out ε (push u ρ) h') n W h (instantiate 0 ρ j.term)) :
    SafePost (excOf G) T (fun h' u => Holds (growOutput G j k out) ε (push u ρ) h') n W h
      (instantiate 0 ρ j.term) := by
  unfold growOutput
  split
  · rename_i hw'
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hw'
    refine withCells_sound ?_ (withWritten_sound ?_ hs)
    · obtain ⟨flds, cd, oid, fl, iv, v, -, hfd, hiv, hv, hvl, ht⟩ := writeStep_spine hi he
      rw [hv]
      simp only
      have hsafe := HeapObservations.erase hs
      rw [ht] at hsafe ⊢
      exact writtenCells_sound hk hfd hiv (fun R' hR' => HeapExpressionRules.valuesAt_sound hR' he hk) hw hh hsafe
    · exact weaken (fun _ _ hq => keptIndices_holds hk.2.2.2.2.2 hq.1 hq.2)
        (HeapExpressionRules.stableFirst_frame he hw hh
          (ExpressionEffects.elemWriteStep_grow hi he hh (HeapObservations.erase hs)))
  · exact hs

/-- The footprint of an element write at array slot `a`: `a`'s spine grows and
`a`'s element cells may change; every other location is untouched. -/
def writeFootprint (a : Nat) : Footprints.Footprint :=
  [(.field a arraySpineKey, .grow), (.cells a, .any)]

/-- The footprint of an in-bounds element write to a `Dense` array at slot `a`:
only `a`'s element cells may change; every spine and every other location is
untouched. -/
def denseWriteFootprint (a : Nat) : Footprints.Footprint :=
  [(.cells a, .any)]

/-- Whether a checked write at slot `a` and index `i` leaves `a`'s spine
untouched: `i < a.length` and `a` is a `Dense` array. -/
@[nospecialize] def keepsDenseSpine [DecidableEq ι] (G : NormalGraph ι) (j : Sequent ι)
    (k : Knowledge) (a i : Nat) : Bool :=
  bounded k a i true && match j.context[a]? with
    | some R => ExpressionEffects.spineFieldEveryDense G (expand G R) arraySpineKey
    | none => false

/-- The heap-reading index atoms of `k` kept by an element write at slot `a`
under the tolerant frame (`Footprints.IndexFact.keepsUnderCtxWith`), combining
knowledge separation with `typeSpineQuery` (including type-disjoint element
cells) and using `denseWriteFootprint` when `dense = true`. -/
@[nospecialize] def writeFrameAtoms [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (stable : Nat → String → Bool) (k : Knowledge) (a : Nat) (dense : Bool) : List IndexAtom :=
  let c : Footprints.ReadContext :=
    { (Footprints.ReadContext.ofFirst stable) with arrayPath := HeapExpressionRules.arrayPathOf G Γ }
  let Φ := if dense then denseWriteFootprint a else writeFootprint a
  let ctx := Footprints.KeepsUnderCtx.ofKnowledge k
  let typeQ := HeapExpressionRules.typeSpineQuery G Γ
  k.indices.filter fun atom => !atom.fact.envOnly &&
    atom.fact.keepsUnderCtxWith ctx typeQ c Φ []

/-- The read links of `k` kept by an element write at slot `a` under the
tolerant frame (`Footprints.FactKind.link`), shifted past the step's result. -/
@[nospecialize] def writeFrameLinks [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (stable : Nat → String → Bool) (k : Knowledge) (a : Nat) (dense : Bool) : HeapLinks.Links :=
  let q := (Footprints.knowledgeQuery k).or (HeapExpressionRules.typeSpineQuery G Γ)
  let c : Footprints.ReadContext :=
    { (Footprints.ReadContext.ofFirst stable) with arrayPath := HeapExpressionRules.arrayPathOf G Γ }
  let Φ := if dense then denseWriteFootprint a else writeFootprint a
  (k.links.filter fun g => !g.alias && Footprints.respects q
    ((Footprints.FactKind.link g).supportIn c) Φ).map
    fun g => { g with cell := g.cell + 1, value := g.value + 1 }

/-- `out` with the read links `ls` added. -/
def withLinks (out : Knowledge) (ls : HeapLinks.Links) : Knowledge :=
  { out with links := out.links ++ ls.filter (!out.links.contains ·) }

theorem withLinks_sound {Ξ T : Fam} {out : Knowledge} {ls : HeapLinks.Links} {ρ n W h t}
    (hl : SafePost Ξ T (fun h' u => HeapLinks.Holds ls (push u ρ) h') n W h t)
    (ho : SafePost Ξ T (fun h' u => Holds out ε (push u ρ) h') n W h t) :
    SafePost Ξ T (fun h' u => Holds (withLinks out ls) ε (push u ρ) h') n W h t :=
  weaken (fun _ _ hq => ⟨hq.1.1, hq.1.2.1, fun g hg =>
    (List.mem_append.mp hg).elim (hq.1.2.2.1 g) (fun hg => hq.2 g (List.mem_filter.mp hg).1),
    hq.1.2.2.2⟩) (safePost_and ho hl)

/-- An element write `.writeAt … (.setElem (.readAt …) …)` takes three small
steps before reaching a value, so any postcondition holds vacuously for `n < 4`. -/
private theorem elementWrite_budget4 {Ξ T : Fam} {Q : Post} {n : Nat} {W : WorldT n} {h : Heap}
    {flds : List (PropKey × Nat)} {cd : CallCode} {oid : Nat} {b : UInt64} {value : Val}
    (hn : n < 4) (hv : isVal value = true)
    (hs : Safe Ξ T n W h (.writeAt arraySpineKey (.objAt flds cd oid)
      (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value))) :
    SafePost Ξ T Q n W h (.writeAt arraySpineKey (.objAt flds cd oid)
      (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value)) := by
  cases n with
  | zero => exact hs
  | succ n1 =>
    obtain ⟨hrf1, h1⟩ := hs
    refine ⟨hrf1, ?_⟩
    rcases h1 with (⟨hval, -⟩ | hr) | ⟨U1, h', t1, hx1, hu1, st1, hh1, hs1⟩
    · simp [isVal] at hval
    · exact .inl (.inr hr)
    · refine .inr ⟨U1, h', t1, hx1, hu1, st1, hh1, ?_⟩
      cases st1 with
      | writeC1 s => exact absurd s (value_no_step rfl)
      | writeField hv' _ _ => simp [isVal] at hv'
      | writeC2 _ st1' =>
        cases st1' with
        | setC1 s =>
          cases s with
          | readC s' => exact absurd s' (value_no_step rfl)
          | readField _ | readProto _ _ _ | readMissing _ _ =>
            cases n1 with
            | zero => exact hs1
            | succ n2 =>
              obtain ⟨hrf2, h2⟩ := hs1
              refine ⟨hrf2, ?_⟩
              rcases h2 with (⟨hval, -⟩ | hr) | ⟨U2, h2', t2, hx2, hu2, st2, hh2, hs2⟩
              · simp [isVal] at hval
              · exact .inl (.inr hr)
              · refine .inr ⟨U2, h2', t2, hx2, hu2, st2, hh2, ?_⟩
                cases st2 with
                | writeC1 s => exact absurd s (value_no_step rfl)
                | writeField hv' _ _ => simp [isVal] at hv'
                | writeC2 _ _ =>
                  cases n2 with
                  | zero => exact hs2
                  | succ n3 =>
                    obtain ⟨hrf3, h3⟩ := hs2
                    refine ⟨hrf3, ?_⟩
                    rcases h3 with (⟨hval, -⟩ | hr) | ⟨U3, h3', t3, hx3, hu3, st3, hh3, hs3⟩
                    · simp [isVal] at hval
                    · exact .inl (.inr hr)
                    · refine .inr ⟨U3, h3', t3, hx3, hu3, st3, hh3, ?_⟩
                      cases n3 with
                      | zero => exact hs3
                      | succ _ => omega
        | setC2 _ s => exact absurd s (value_no_step rfl)
        | setC3 _ _ s => exact absurd s (value_no_step hv)

/-- An in-bounds element write on a `Dense` array at slot `a` satisfies
`Footprints.Post (denseWriteFootprint a)`. -/
private theorem denseElementWrite_footprint_post [DecidableEq ι] {Ξ T : Fam}
    {G : NormalGraph ι} {Γ : List (Ty ι)} {R : Ty ι} {a : Nat} {ρ : Env}
    {nw : Nat} {W : WorldT (nw + 4)} {h : Heap}
    {flds : List (PropKey × Nat)} {cd : CallCode} {oid target idx0 : Nat}
    {xs : List (Option Nat)} {b : UInt64} {value : Val}
    (ha : Γ[a]? = some R)
    (hdense : ExpressionEffects.spineFieldEveryDense G (expand G R) arraySpineKey = true)
    (he : EnvOk G Γ ρ (nw + 4) W) (hh : HeapOk (nw + 4) W h)
    (hobj : ρ a = .objAt flds cd oid) (hfield : flds.lookup arraySpineKey = some target)
    (hxs : h[target]? = some (.arr xs)) (hidx : indexOfBits b = some idx0) (hlt : idx0 < xs.length)
    (hv : isVal value = true)
    (hs : Safe Ξ T (nw + 4) W h (.writeAt arraySpineKey (.objAt flds cd oid)
      (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value))) :
    SafePost Ξ T (fun h' _ => Footprints.Post (denseWriteFootprint a) ρ h h') (nw + 4) W h
      (.writeAt arraySpineKey (.objAt flds cd oid)
        (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value)) := by
  have htl : target < h.length := (List.getElem?_eq_some_iff.mp hxs).1
  apply elementWrite_post hfield hxs hv _ _ hs
  · intro cell hc
    have hcm : some cell ∈ xs := by
      unfold elemLoc at hc
      rw [hidx] at hc
      simp only [Option.bind_some] at hc
      cases hl : xs[idx0]? with
      | none => simp [hl] at hc
      | some o =>
        simp only [hl, Option.bind_some] at hc
        cases hc
        exact List.mem_of_getElem? hl
    refine ⟨by simp, fun l v hv' => ?_⟩
    have hlt' : l < h.length := (List.getElem?_eq_some_iff.mp hv').1
    by_cases hltTarget : l = target
    · subst hltTarget
      rw [hxs] at hv'; cases hv'
      exact ⟨.arr xs, by rw [List.getElem?_set_self (by simpa using htl)], .inl rfl⟩
    · by_cases hlc : l = cell
      · subst hlc
        refine ⟨value, ?_, .inr ⟨(.cells a, .any), by simp [denseWriteFootprint], ?_, trivial⟩⟩
        · rw [List.getElem?_set_ne (Ne.symm hltTarget), List.getElem?_set_self hlt']
        · simp [Footprints.Region.mem, Footprints.spineCells, Footprints.fieldsOf, Footprints.entriesAt,
            spineEntries, hobj, hfield, hxs, hcm]
      · refine ⟨v, ?_, .inl rfl⟩
        rw [List.getElem?_set_ne (Ne.symm hltTarget), List.getElem?_set_ne (Ne.symm hlc)]
        exact hv'
  · intro i hi hnone
    rw [hidx] at hi; cases hi
    obtain ⟨B, _, L, hmem, hevery, hbag⟩ := ExpressionEffects.spineFieldEveryDense_sound hdense (he.2 a R ha)
    obtain ⟨flds0, code0, oid0, hl0, _, hrec⟩ := hbag
    obtain ⟨flds1, fl', cfl, oid', hproj, hfd, hlookup, hagree⟩ :=
      recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨L, hmem, rfl⟩) hrec
    cases hproj
    rw [hobj] at hl0; cases hl0
    rw [hfield] at hfd; cases hfd
    obtain ⟨u0, hu0, hcu⟩ := hh.1.2 target cfl hlookup
    rw [hxs] at hu0; cases hu0
    have hmL : meaning G L 1 (trunc 1 (by omega) W) (.arr xs) :=
      (hagree 1 (by omega) _ _).mp (hcu 1 (by omega))
    unfold ExpressionEffects.spineTyEveryDense at hevery
    split at hevery
    case h_2 => contradiction
    rename_i A ro hexp
    have hlist := (represents_raw (show Represents G L (.list ⟨[], [], some A, ro, .dense⟩ []) from hexp) 1 _ _ hmL).1
    obtain ⟨ls', heq, hpres, -⟩ := hlist
    cases heq
    have hnd : none ∉ xs := hpres 0 (by omega)
    have hget : xs[idx0]? = some (xs[idx0]'hlt) := List.getElem?_eq_getElem hlt
    cases hval : xs[idx0]'hlt with
    | none => exact False.elim (hnd (List.mem_of_getElem? (by rw [hget, hval])))
    | some l => simp [elemLoc, hidx, hget, hval] at hnone

/-- An element write on slot `a` satisfies `Footprints.Post (writeFootprint a)`. -/
theorem elementWrite_footprint_post {Ξ T : Fam} {a : Nat} {ρ : Env} {n W h}
    {flds : List (PropKey × Nat)} {cd : CallCode} {oid target : Nat}
    {xs : List (Option Nat)} {b : UInt64} {value : Val}
    (hobj : ρ a = .objAt flds cd oid) (hfield : flds.lookup arraySpineKey = some target)
    (hxs : h[target]? = some (.arr xs)) (hv : isVal value = true)
    (hs : Safe Ξ T n W h (.writeAt arraySpineKey (.objAt flds cd oid)
      (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value))) :
    SafePost Ξ T (fun h' _ => Footprints.Post (writeFootprint a) ρ h h') n W h
      (.writeAt arraySpineKey (.objAt flds cd oid)
        (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value)) := by
  have htl : target < h.length := (List.getElem?_eq_some_iff.mp hxs).1
  apply elementWrite_post hfield hxs hv _ _ hs
  · intro cell hc
    have hcm : some cell ∈ xs := by
      unfold elemLoc at hc
      cases hi : indexOfBits b with
      | none => simp [hi] at hc
      | some i =>
        simp only [hi, Option.bind_some] at hc
        cases hl : xs[i]? with
        | none => simp [hl] at hc
        | some o =>
          simp only [hl, Option.bind_some] at hc
          cases hc
          exact List.mem_of_getElem? hl
    refine ⟨by simp, fun l v hv' => ?_⟩
    have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv').1
    by_cases hlt' : l = target
    · subst hlt'
      rw [hxs] at hv'; cases hv'
      exact ⟨.arr xs, by rw [List.getElem?_set_self (by simpa using htl)], .inl rfl⟩
    · by_cases hlc : l = cell
      · subst hlc
        refine ⟨value, ?_, .inr ⟨(.cells a, .any), by simp [writeFootprint], ?_, trivial⟩⟩
        · rw [List.getElem?_set_ne (Ne.symm hlt'), List.getElem?_set_self hlt]
        · simp [Footprints.Region.mem, Footprints.spineCells, Footprints.fieldsOf, Footprints.entriesAt,
            spineEntries, hobj, hfield, hxs, hcm]
      · refine ⟨v, ?_, .inl rfl⟩
        rw [List.getElem?_set_ne (Ne.symm hlt'), List.getElem?_set_ne (Ne.symm hlc)]
        exact hv'
  · intro i hi _
    have hilt := indexOfBits_lt hi
    refine ⟨by simp, fun l v hv' => ?_⟩
    have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv').1
    by_cases hlt' : l = target
    · subst hlt'
      rw [hxs] at hv'; cases hv'
      refine ⟨.arr (placeAt xs i h.length), by rw [List.getElem?_set_self (by simp; omega)],
        .inr ⟨(.field a arraySpineKey, .grow), by simp [writeFootprint], ?_, ?_⟩⟩
      · simp [Footprints.Region.mem, Footprints.fieldsOf, hobj, hfield]
      · exact .inr (.inl ⟨xs, _, rfl, rfl, fun m hd => ExpressionEffects.placeAt_dense hd,
          fun x hx => (ExpressionEffects.placeAt_mem hx).imp id (fun e => by omega),
          ⟨by rw [placeAt_length]; omega, fun hmax => by rw [placeAt_length]; omega⟩⟩)
    · refine ⟨v, ?_, .inl rfl⟩
      rw [List.getElem?_set_ne (Ne.symm hlt'), List.getElem?_append_left hlt]
      exact hv'

/-- A checked write at array slot `a` keeps both `writeFrameAtoms` and
`writeFrameLinks` via the tolerant frame, using `denseWriteFootprint` when
`keepsDenseSpine` holds and combining knowledge separation with `typeSpineQuery`. -/
theorem boundedWriteFrame_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) (hρ : RootsOk W ρ) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' u =>
        IndexHolds ε (writeFrameAtoms G j.context (HeapExpressionRules.stableFirst G j.context) k a
          (keepsDenseSpine G j k a i)) ρ h' ∧
        HeapLinks.Holds (writeFrameLinks G j.context (HeapExpressionRules.stableFirst G j.context) k a
          (keepsDenseSpine G j k a i)) (push u ρ) h')
      n W h (instantiate 0 ρ j.term) := by
  have hs := boundedWrite_sound hc he hk hw hh href
  simp only [boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, -⟩, htypes⟩, hbd⟩, -⟩ := hc
  have hvl : v < j.context.length := by
    split at htypes
    · rename_i R' V hR' hV; exact (List.getElem?_eq_some_iff.mp hV).1
    · cases htypes
  obtain ⟨s, ls, b, idx, hs0, hl, hb, -, -⟩ := bounded_sound hbd hk
  obtain ⟨flds, cd, oid, hoi⟩ : ∃ flds cd oid, ρ a = .objAt flds cd oid := by
    cases hra : ρ a
    case objAt => exact ⟨_, _, _, rfl⟩
    all_goals rw [hra] at hs0; simp [Footprints.spineOf, Footprints.fieldsOf] at hs0
  have hfl : flds.lookup arraySpineKey = some s := by
    simpa [Footprints.spineOf, Footprints.fieldsOf, hoi] using hs0
  have hval : isVal (ρ v) = true := (meaning_value (he.2 v _ (List.getElem?_eq_getElem hvl))).1
  rw [boundedSlots_eq hslots] at hs ⊢
  have hsafe := HeapObservations.erase hs
  simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hoi, hb] at hsafe ⊢
  by_cases hn4 : n < 4
  · exact elementWrite_budget4 hn4 hval hsafe
  · obtain ⟨nw, rfl⟩ : ∃ nw, n = nw + 4 := ⟨n - 4, by omega⟩
    let dense := keepsDenseSpine G j k a i
    have hfp : SafePost (excOf G) (meaning G j.type)
        (fun h' _ => Footprints.Post (if dense then denseWriteFootprint a else writeFootprint a) ρ h h')
        (nw + 4) W h
        (.writeAt arraySpineKey (.objAt flds cd oid)
          (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) (ρ v))) := by
      cases hdn : dense with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact elementWrite_footprint_post hoi hfl hl hval hsafe
      | true =>
        simp only [↓reduceIte]
        have hdn' : keepsDenseSpine G j k a i = true := hdn
        simp only [keepsDenseSpine, Bool.and_eq_true] at hdn'
        obtain ⟨hbdStrict, hspDense⟩ := hdn'
        split at hspDense
        case h_2 => cases hspDense
        rename_i R hRa
        obtain ⟨s', ls', b', idx', hs0', hl', hb', hidx', hlt'⟩ := bounded_sound hbdStrict hk
        rw [hs0] at hs0'; cases hs0'
        rw [hl] at hl'; cases hl'
        rw [hb] at hb'; cases hb'
        exact denseElementWrite_footprint_post hRa hspDense he hh hoi hfl hl hidx' (by simp at hlt'; omega) hval hsafe
    have hpost := HeapExpressionRules.stableFirst_frame he hw hh hfp
    refine weaken (fun h' u hq => ?_) hpost
    obtain ⟨hp, hst⟩ := hq
    have htypeQ := HeapExpressionRules.typeSpineQuery_sound he hh hρ
    have hqsound := Footprints.SepQuery.or_sound (Footprints.knowledgeQuery_sound hk hh hρ) htypeQ
    have hctx : ({ (Footprints.ReadContext.ofFirst (HeapExpressionRules.stableFirst G j.context)) with
        arrayPath := HeapExpressionRules.arrayPathOf G j.context } : Footprints.ReadContext).Holds ρ h h' :=
      ⟨(Footprints.ReadContext.ofFirst_holds hst).1, HeapExpressionRules.arrayPathOf_sound he hh hρ,
        fun _ _ _ _ _ _ _ _ _ hs => nomatch hs⟩
    refine ⟨fun atom hm hcd => ?_, fun g hg => ?_⟩
    · obtain ⟨ha, hkeep⟩ := List.mem_filter.mp hm
      simp only [Bool.and_eq_true] at hkeep
      exact Footprints.IndexFact.keepsUnderCtxWith_sound hk hh hρ htypeQ hp hctx atom.fact [] (by simp)
        hkeep.2 (hk.2.2.2.2.2 atom ha hcd)
    · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      obtain ⟨hgm, hr⟩ := List.mem_filter.mp hg0
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
      have hF : (Footprints.FactKind.link g0).Holds ρ h := fun g' hg' => by
        rw [List.mem_singleton.mp hg']; exact hk.2.2.1 g0 hgm
      have hres := Footprints.frame_step (D := Footprints.heaps) (m := 0)
        (Footprints.FactKind.supportsIn
          { (Footprints.ReadContext.ofFirst (HeapExpressionRules.stableFirst G j.context)) with
            arrayPath := HeapExpressionRules.arrayPathOf G j.context } (.link g0))
        hr.2 hqsound hp trivial hctx hF g0 (List.mem_singleton_self _)
      simpa [push] using hres

theorem boundedRegions_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) (hρ : RootsOk W ρ) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' _ => IndexHolds ε (writeAtoms G j.context k a) ρ h') n W h (instantiate 0 ρ j.term) := by
  have hs := boundedWrite_sound hc he hk hw hh href
  simp only [boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, -⟩, htypes⟩, hbd⟩, -⟩ := hc
  have hvl : v < j.context.length := by
    split at htypes
    · rename_i R' V hR' hV; exact (List.getElem?_eq_some_iff.mp hV).1
    · cases htypes
  obtain ⟨s, ls, b, idx, hs0, hl, hb, -, -⟩ := bounded_sound hbd hk
  obtain ⟨flds, cd, oid, hoi⟩ : ∃ flds cd oid, ρ a = .objAt flds cd oid := by
    cases hra : ρ a
    case objAt => exact ⟨_, _, _, rfl⟩
    all_goals rw [hra] at hs0; simp [Footprints.spineOf, Footprints.fieldsOf] at hs0
  have hfl : flds.lookup arraySpineKey = some s := by
    simpa [Footprints.spineOf, Footprints.fieldsOf, hoi] using hs0
  have hval : isVal (ρ v) = true := (meaning_value (he.2 v _ (List.getElem?_eq_getElem hvl))).1
  rw [boundedSlots_eq hslots] at hs ⊢
  have hsafe := HeapObservations.erase hs
  simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hoi, hb] at hsafe ⊢
  exact writeAtoms_holds he hk hh hρ hoi hfl hl hval hsafe

/-- The effect of a call extending the array spine of its receiver, the
slot `r`: the note's Push, `{r.spine: extend}` (`CallEffects.receiverExtendFrame`
at the caller's slot). -/
def receiverExtendAt (r : Nat) : Footprints.Footprint :=
  [(.field r arraySpineKey, .extend)]

/-- The region facts a call growing its receiver's spine keeps
(`region-grow`), between two array slots: each whose support
(`apartGrowSupport`, or its mirror) the call's effect (`receiverExtendAt`)
respects under the knowledge's query, the note's Frame. -/
def grownRegions (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Tm → List IndexAtom
  | .invoke _ (.var r) args => match slotVars args with
    | some is => if is.all (· < Γ.length) then
        let q := Footprints.knowledgeQuery k
        let rExt := receiverExtendAt r
        k.indices.filter fun a => a.cond.isNone && match a.fact with
          | .apart x [] y [] => arraySlot G Γ x && arraySlot G Γ y &&
              (Footprints.respects q (apartGrowSupport x y) rExt ||
                Footprints.respects q (apartGrowSupport y x) rExt)
          | _ => false
      else []
    | none => []
  | _ => []

/-- A growth of the receiver's spine at the callee's positions is one at the
caller's slot holding the receiver. -/
theorem receiverExtendAt_post {env ρ : Env} {r : Nat} {h h' : Heap}
    (hp : Footprints.Post CallEffects.receiverExtendFrame env h h') (hr : env 0 = ρ r) :
    Footprints.Post (receiverExtendAt r) ρ h h' := by
  refine ⟨hp.1, fun l v hv => ?_⟩
  obtain ⟨v', hv', ha⟩ := hp.2 l v hv
  refine ⟨v', hv', ?_⟩
  rcases ha with h | ⟨e, he, hm, hh⟩
  · exact .inl h
  · simp only [CallEffects.receiverExtendFrame, List.mem_singleton] at he
    subst he
    exact .inr ⟨_, List.mem_singleton_self _, by simpa [Footprints.Region.mem, hr] using hm, hh⟩

/-- **The region facts a growing call keeps hold after it**: the tolerant
frame at each one's support (`apartGrow_supports` or its mirror), which the
call's effect `receiverExtendAt r` respects under the knowledge's query
(`frame_step`); the support's condition, the other array's region in the
heap, from the array slot's type (`arraySlot_region`). -/
theorem grownRegions_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {t : Tm} {ρ n W h h'}
    (he : EnvOk G Γ ρ (n + 1) W) (hh : HeapOk (n + 1) W h) (hk : Holds k ε ρ h) (hρ : RootsOk W ρ)
    (hg : CallEffects.ReceiverGrows (ExpressionEffects.receiverOf (instantiate 0 ρ t)) h h')
    (ha : CallEffects.ReceiverAppends (ExpressionEffects.receiverOf (instantiate 0 ρ t))
      (ExpressionEffects.actualsOf (instantiate 0 ρ t)) h h') :
    IndexHolds ε (grownRegions G Γ k t) ρ h' := by
  unfold grownRegions
  split
  case h_2 => exact indexHolds_nil _ _
  rename_i f r args
  split
  case h_2 => exact indexHolds_nil _ _
  rename_i is his
  split
  case isFalse => exact indexHolds_nil _ _
  rename_i hlt
  simp only [List.all_eq_true, decide_eq_true_eq] at hlt
  have hes := slotVars_eq his
  subst hes
  have hv : ∀ a ∈ ExpressionEffects.actualsOf (instantiate 0 ρ (.invoke f (.var r) (is.map Tm.var))),
      isVal a = true := by
    intro a hm
    simp only [ExpressionEffects.actualsOf, instantiate, instantiateArgs_eq_map, List.map_map,
      List.mem_map, Function.comp_apply] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero]
    exact (meaning_value (he.2 i _ (List.getElem?_eq_getElem (hlt i hi)))).1
  have hlen : h.length ≤ h'.length := by
    cases hl : h.length with
    | zero => exact Nat.zero_le _
    | succ m =>
      have hm : m < h.length := by omega
      rcases hg m h[m] (List.getElem?_eq_getElem hm) with hk' | ⟨-, -, ls', -, hk', -⟩ <;>
        exact (List.getElem?_eq_some_iff.mp hk').1
  have hp : Footprints.Post (receiverExtendAt r) ρ h h' :=
    receiverExtendAt_post (CallEffects.receiverExtendFrame_post (args := []) hlen hg hv ha)
      (by simp [CallEffects.callEnv, ExpressionEffects.receiverOf, instantiate])
  have hq := Footprints.knowledgeQuery_sound hk hh hρ
  intro a hm hcond
  obtain ⟨hmem, hsel⟩ := List.mem_filter.mp hm
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hsel
  obtain ⟨hnone, hsel⟩ := hsel
  have hat := hk.2.2.2.2.2 a hmem fun b hb => by rw [hnone] at hb; cases hb
  cases hfact : a.fact
  case apart x px y py =>
    cases px with
    | cons _ _ => rw [hfact] at hsel; simp at hsel
    | nil =>
      cases py with
      | cons _ _ => rw [hfact] at hsel; simp at hsel
      | nil =>
        rw [hfact] at hsel hat
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hsel
        obtain ⟨⟨hx, hy⟩, hr⟩ := hsel
        obtain ⟨u, w, hu, hw, hreg⟩ := hat
        simp only [readPath, Option.some.injEq] at hu hw
        subst hu; subst hw
        have below : ∀ z, arraySlot G Γ z = true → RegionBelow h (ρ z) := fun z hz => arraySlot_region hz he hh
        refine ⟨ρ x, ρ y, rfl, rfl, ?_⟩
        rcases hr with hr | hr
        · exact Footprints.frame_step (D := Footprints.heaps) (m := 0) (apartGrow_supports x y) hr hq hp trivial
            (below y hy) hreg
        · exact Footprints.frame_step (D := Footprints.heaps) (m := 0) (apartGrow_supports_mirror x y) hr hq hp trivial
            (below x hx) hreg
  all_goals (rw [hfact] at hsel; simp at hsel)

/-! ## Element writes and quantified invariants

An element write `a[i] = v` at a checked index (`0 ≤ i ≤ a.length`) on a
homogeneous writable array `a` changes `a`'s spine and the one element cell it
writes, and keeps every other location: every object-field read path, every
other array spine and, because `listT` gives `a` distinct element cells, every
other element `a[j]` (`j ≠ i`). It records `IndexFact.element v a i` and keeps
a quantified fact `IndexFact.every` whose reads the write leaves unchanged.
Where `i < a.length` is known the write keeps every spine's length, so the
fact may range over `a` itself or read a length anywhere, and its body is
checked at `i` (or its bound is at most `i`); otherwise the fact reads no
location of `a`'s region and no length the write can change. -/

/-- What an element write at index `idx` of the spine cell `target` of an
ordinary array (whose spine `ls` has distinct element cells) leaves in `h'`:
`target` holds `ls'`, which agrees with `ls` at every index `j ≠ idx` and leaves
each cell `ls[j]` untouched, `ls'[idx]` points to a cell holding `val`, and
every non-element old location other than `target` is kept. -/
structure ElementWriteHeap {n : Nat} (W : WorldT n) (h h' : Heap)
    (target : Nat) (ls ls' : List (Option Nat)) (idx : Nat) (val : Val) : Prop where
  targetRole : ∃ o, roleAt W target = some (.owned o (.spine .array))
  oldSpine : h[target]? = some (.arr ls)
  newSpine : h'[target]? = some (.arr ls')
  atIdx : ∃ l, ls'[idx]? = some (some l) ∧ h'[l]? = some val
  otherSlot : ∀ j, j ≠ idx → ls'[j]? = ls[j]?
  otherCell : ∀ j l, j ≠ idx → ls[j]? = some (some l) → h'[l]? = h[l]?
  keptOther : ∀ l, l < h.length → l ≠ target → (∀ o, roleAt W l ≠ some (.owned o .elem)) → h'[l]? = h[l]?
  writtenCell : ∀ l, l < h.length → l ≠ target → h'[l]? ≠ h[l]? → some l ∈ ls
  viewCellKept : ∀ st f N buf o wu ls2 l, roleAt W st = some (.owned o (.spine (.view f N buf))) →
    h[st]? = some wu → spineEntries wu = some ls2 → some l ∈ ls2 → (∀ b, val ≠ .num b) → h'[l]? = h[l]?

/-- An element write in bounds (`idx < ls.length`): it keeps the spine's length. -/
structure InBoundsWriteHeap {n : Nat} (W : WorldT n) (h h' : Heap)
    (target : Nat) (ls ls' : List (Option Nat)) (idx : Nat) (val : Val) : Prop
    extends ElementWriteHeap W h h' target ls ls' idx val where
  idxLt : idx < ls.length
  lenEq : ls'.length = ls.length

private theorem slotRole_ne_elem {key : PropKey} {o : Option Role} (h : SlotRole key o) :
    ∀ oc, o ≠ some (.owned oc .elem) := by
  intro oc
  cases o with
  | none => cases h
  | some r => cases r with | mk b _ => cases b <;> simp_all [SlotRole, Role.owned]

private theorem refsOk_of_heap {n : Nat} {W : WorldT n} {h : Heap} (hh : HeapOk n W h)
    {l : Nat} {r : Role} {u : Val} (hr : roleAt W l = some r) (hl : h[l]? = some u) : RefsOk W u := by
  obtain ⟨u', hu', hsh⟩ := hh.2 l r hr
  rw [hl] at hu'; cases hu'; exact hsh.2

private theorem ElementWriteHeap.readPath_kept {n : Nat} {W : WorldT n} {h h' : Heap}
    {target : Nat} {ls ls' : List (Option Nat)} {idx : Nat} {val : Val}
    (hw : ElementWriteHeap W h h' target ls ls' idx val) (hh : HeapOk n W h) :
    ∀ {p : List String} {v w : Val}, RefsOk W v → readPath h v p = some w → (∀ xs, w ≠ .arr xs) →
      readPath h' v p = some w ∧ RefsOk W w
  | [], _, _, hv, hr, _ => by simp only [readPath, Option.some.injEq] at hr; exact ⟨by simpa [readPath], hr ▸ hv⟩
  | f :: q, v, w, hv, hr, hna => by
    cases v with
    | objAt fs cd oid =>
      simp only [readPath] at hr ⊢
      cases hlk : fs.lookup (.str f) with
      | none => simp [hlk] at hr
      | some l =>
        simp only [hlk] at hr ⊢
        have hsr : SlotRole (.str f) (roleAt W l) := hv _ (refs_obj_slot_mem hlk)
        obtain ⟨r, hrw⟩ := slotRole_some hsr
        have hneElem : ∀ oc, roleAt W l ≠ some (.owned oc .elem) := slotRole_ne_elem hsr
        cases hu : h[l]? with
        | none => simp [hu] at hr
        | some u =>
          simp only [hu] at hr
          by_cases hltEq : l = target
          · subst hltEq
            rw [hw.oldSpine] at hu; cases hu
            cases q with
            | nil => simp only [readPath, Option.some.injEq] at hr; exact absurd hr.symm (hna ls)
            | cons _ _ => simp [readPath] at hr
          · have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hu).1
            rw [hw.keptOther l hlt hltEq hneElem, hu]
            exact hw.readPath_kept hh (refsOk_of_heap hh hrw hu) hr hna
    | _ => simp [readPath] at hr

private theorem ElementWriteHeap.readGuard_kept {n : Nat} {W : WorldT n} {h h' : Heap}
    {target : Nat} {ls ls' : List (Option Nat)} {idx : Nat} {val : Val}
    (hw : ElementWriteHeap W h h' target ls ls' idx val) (hh : HeapOk n W h) :
    ∀ {p : List String} {v w : Val}, RefsOk W v → readGuard h v p = some w →
      ∃ w', readGuard h' v p = some w' ∧ (w' = w ∨ (w = .arr ls ∧ w' = .arr ls'))
  | [], _, _, _, hr => ⟨_, hr, .inl rfl⟩
  | f :: q, v, w, hv, hr => by
    cases v with
    | objAt fs cd oid =>
      simp only [readGuard] at hr ⊢
      cases hlk : fs.lookup (.str f) with
      | none =>
        simp only [hlk] at hr ⊢
        split at hr
        · rename_i hp
          simp only [hp, ite_true]
          exact hw.readGuard_kept hh (fun _ hm => by simp [refs] at hm) hr
        · cases hr
      | some l =>
        simp only [hlk] at hr ⊢
        have hsr : SlotRole (.str f) (roleAt W l) := hv _ (refs_obj_slot_mem hlk)
        obtain ⟨r, hrw⟩ := slotRole_some hsr
        have hneElem : ∀ oc, roleAt W l ≠ some (.owned oc .elem) := slotRole_ne_elem hsr
        cases hu : h[l]? with
        | none => simp [hu] at hr
        | some u =>
          simp only [hu] at hr
          by_cases hltEq : l = target
          · subst hltEq
            rw [hw.oldSpine] at hu; cases hu
            cases q with
            | nil =>
              simp only [readGuard, Option.some.injEq] at hr; subst hr
              exact ⟨.arr ls', by rw [hw.newSpine]; rfl, .inr ⟨rfl, rfl⟩⟩
            | cons _ _ => simp [readGuard] at hr
          · have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hu).1
            rw [hw.keptOther l hlt hltEq hneElem, hu]
            exact hw.readGuard_kept hh (refsOk_of_heap hh hrw hu) hr
    | _ => simp [readGuard] at hr

private theorem guardTag_arr_iff {tag : GuardTag} {ls ls' : List (Option Nat)} {w w' : Val}
    (h : w' = w ∨ (w = .arr ls ∧ w' = .arr ls')) : tag.holds w ↔ tag.holds w' := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · cases tag <;> simp [GuardTag.holds]

private theorem kindValue_arr_none {h : Heap} {kd : Term.Kind} {xs : List (Option Nat)} :
    kindValue h kd (.arr xs) = none := by
  cases kd <;> simp [kindValue, intValue, strLengthOf, lengthOf, Footprints.spineOf,
    Footprints.fieldsOf, viewLengthOf, bitMaskOf]

/-- A value read of kind `kd` is kept, provided a length read of the written
spine finds its length kept. -/
private theorem ElementWriteHeap.kindValue_kept {n : Nat} {W : WorldT n} {h h' : Heap}
    {target : Nat} {ls ls' : List (Option Nat)} {idx : Nat} {val : Val}
    (hw : ElementWriteHeap W h h' target ls ls' idx val)
    {kd : Term.Kind} {w : Val} {z : Int} (hwr : RefsOk W w)
    (hlen : kd = .length → Footprints.spineOf w = some target → ls'.length = ls.length)
    (hk : kindValue h kd w = some z) :
    kindValue h' kd w = some z := by
  cases kd with
  | value | strLength | view | bitMask _ => exact hk
  | length =>
    obtain ⟨st, ys, hst, hys, rfl, hmax⟩ := lengthOf_spine hk
    by_cases hstEq : st = target
    · subst hstEq
      rw [hw.oldSpine] at hys; cases hys
      simp [kindValue, lengthOf, hst, hw.newSpine, hlen rfl hst, hmax]
    · have hstRole : ∃ o, roleAt W st = some (.owned o (.spine .array)) := by
        cases w with
        | objAt fs cd oid =>
          simp only [Footprints.spineOf, Footprints.fieldsOf] at hst
          have hsr : SlotRole arraySpineKey (roleAt W st) := hwr _ (refs_obj_slot_mem hst)
          cases hr : roleAt W st with
          | none => rw [hr] at hsr; cases hsr
          | some r =>
            rw [hr] at hsr
            cases r with
            | mk b o =>
              cases b with
              | spine k => cases k with | array => exact ⟨o, rfl⟩ | view _ _ => cases hsr
              | field _ => exact absurd rfl hsr.2
              | cell _ => exact absurd rfl hsr.2
              | elem => cases hsr
              | identity => cases hsr
        | _ => simp [Footprints.spineOf, Footprints.fieldsOf] at hst
      have hlt : st < h.length := (List.getElem?_eq_some_iff.mp hys).1
      have hneElem : ∀ oc, roleAt W st ≠ some (.owned oc .elem) := by
        intro oc; obtain ⟨o, hro⟩ := hstRole; rw [hro]; simp [Role.owned]
      simp only [kindValue, lengthOf, hst, hw.keptOther st hlt hstEq hneElem, hys, hmax, ite_true]

/-- A term is kept, provided a length read of the written spine finds its
length kept. -/
private theorem ElementWriteHeap.termValue_kept {n : Nat} {W : WorldT n} {h h' : Heap}
    {target : Nat} {ls ls' : List (Option Nat)} {idx : Nat} {val : Val}
    (hw : ElementWriteHeap W h h' target ls ls' idx val) (hh : HeapOk n W h)
    {ρ : Env} (hρ : RootsOk W ρ) {t : Term} {z : Int}
    (hlen : ∀ w, t.kind = .length → readPath h (ρ t.slot) t.path = some w →
      Footprints.spineOf w = some target → ls'.length = ls.length)
    (ht : termValue ε ρ h t = some z) : termValue ε ρ h' t = some z := by
  cases hae : t.atEntry with
  | true => exact termValue_entry_some hae ht
  | false =>
    rw [termValue_now hae] at ht ⊢
    obtain ⟨w, hrp, hkv⟩ := Option.bind_eq_some_iff.mp ht
    have hna : ∀ xs, w ≠ .arr xs := fun xs heq => by subst heq; rw [kindValue_arr_none] at hkv; cases hkv
    obtain ⟨hrp', hwr⟩ := hw.readPath_kept hh (hρ t.slot) hrp hna
    exact Option.bind_eq_some_iff.mpr ⟨w, hrp', hw.kindValue_kept hwr (fun hkd => hlen w hkd hrp) hkv⟩

private theorem InBoundsWriteHeap.termValue_kept {n : Nat} {W : WorldT n} {h h' : Heap}
    {target : Nat} {ls ls' : List (Option Nat)} {idx : Nat} {val : Val}
    (hw : InBoundsWriteHeap W h h' target ls ls' idx val) (hh : HeapOk n W h)
    {ρ : Env} (hρ : RootsOk W ρ) {t : Term} {z : Int}
    (ht : termValue ε ρ h t = some z) : termValue ε ρ h' t = some z :=
  hw.toElementWriteHeap.termValue_kept hh hρ (fun _ _ _ _ => hw.lenEq) ht

/-- A term `termApart` admits reads no length of the written spine, so any
element write keeps it. -/
private theorem ElementWriteHeap.termApart_kept {n : Nat} {W : WorldT n} {h h' : Heap}
    {target : Nat} {ls ls' : List (Option Nat)} {idx : Nat} {val : Val}
    (hw : ElementWriteHeap W h h' target ls ls' idx val) {k : Knowledge} {a : Nat} {ρ : Env}
    (hk : Holds k ε ρ h) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target) {t : Term} {z : Int}
    (hc : termApart k a t = true) (ht : termValue ε ρ h t = some z) : termValue ε ρ h' t = some z := by
  cases hae : t.atEntry
  case true => exact termValue_entry_some hae ht
  refine hw.termValue_kept hh hρ (fun w hkd hrp hsw => ?_) ht
  exfalso
  obtain ⟨kind, x, p, e⟩ := t
  simp only at hae
  subst hae
  simp only [termApart, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff] at hc
  obtain ⟨rfl, hc⟩ := hc
  simp only at hkd
  subst hkd
  simp only [readPath, Option.some.injEq] at hrp
  subst hrp
  simp only [apartFrom, Bool.and_eq_true] at hc
  have hlt : target < h.length := (List.getElem?_eq_some_iff.mp hw.oldSpine).1
  exact Footprints.knowledgeQuery_sound hk hh hρ _ _ target hlt hc.1.1.1 (spine_mem hsa) (spine_mem hsw)

/-- A read of kind other than a length through an element value is kept by
any element write. -/
private theorem ElementWriteHeap.valTerm_kept {n : Nat} {W : WorldT n} {h h' : Heap}
    {target : Nat} {ls ls' : List (Option Nat)} {idx : Nat} {val : Val}
    (hw : ElementWriteHeap W h h' target ls ls' idx val) (hh : HeapOk n W h)
    {u : Val} (hu : RefsOk W u) {kd : Term.Kind} {p : List String} {z : Int}
    (hkd : kd ≠ .length)
    (ht : termValue ε (fun _ => u) h (Term.now kd 0 p) = some z) :
    termValue ε (fun _ => u) h' (Term.now kd 0 p) = some z :=
  hw.termValue_kept hh (fun _ => hu) (fun _ h1 _ _ => absurd h1 hkd) ht

private theorem InBoundsWriteHeap.valTerm_kept {n : Nat} {W : WorldT n} {h h' : Heap}
    {target : Nat} {ls ls' : List (Option Nat)} {idx : Nat} {val : Val}
    (hw : InBoundsWriteHeap W h h' target ls ls' idx val) (hh : HeapOk n W h)
    {u : Val} (hu : RefsOk W u) {kd : Term.Kind} {p : List String} {z : Int}
    (ht : termValue ε (fun _ => u) h (Term.now kd 0 p) = some z) :
    termValue ε (fun _ => u) h' (Term.now kd 0 p) = some z :=
  hw.termValue_kept hh (fun _ => hu) ht

private theorem elementsOf_role {n : Nat} {W : WorldT n} {u : Val} {st : Nat}
    (hu : RefsOk W u) (he : elementsOf u = some st) :
    (Footprints.spineOf u = some st ∧ ∃ o, roleAt W st = some (.owned o (.spine .array))) ∨
    (∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf)))) := by
  cases u with
  | objAt fs cd oid =>
    simp only [elementsOf] at he
    cases hlk : fs.lookup arraySpineKey with
    | some st' =>
      rw [hlk] at he; cases he
      have hsr : SlotRole arraySpineKey (roleAt W st) := hu _ (refs_obj_slot_mem hlk)
      left
      refine ⟨by simp [Footprints.spineOf, Footprints.fieldsOf, hlk], ?_⟩
      cases hr : roleAt W st with
      | none => rw [hr] at hsr; cases hsr
      | some r =>
        rw [hr] at hsr
        cases r with
        | mk b o =>
          cases b with
          | spine k => cases k with | array => exact ⟨o, rfl⟩ | view _ _ _ => cases hsr
          | field _ => exact absurd rfl hsr.2
          | cell _ => exact absurd rfl hsr.2
          | elem => cases hsr
          | identity => cases hsr
    | none =>
      rw [hlk] at he
      cases cd with
      | view s' f N =>
        simp only [Option.some.injEq] at he; subst he
        have hv : RefOk W (.view s' f N (fs.lookup arraySpineKey).isNone) :=
          hu (.view s' f N (fs.lookup arraySpineKey).isNone) (by simp [refs])
        obtain ⟨buf, ov, hov⟩ := hv.2
        exact .inr ⟨f, N, buf, ov, hov⟩
      | absent | bound _ _ _ | graph _ _ _ _ _ _ _ _ => simp at he
  | _ => simp [elementsOf] at he

private theorem spineEntries_elem_role {n : Nat} {W : WorldT n} {h : Heap} (hh : HeapOk n W h)
    {u : Val} {ls2 : List (Option Nat)} {l : Nat}
    (hu : RefsOk W u) (hs : spineEntries u = some ls2) (hl : some l ∈ ls2) :
    (∃ o, roleAt W l = some (.owned o .elem)) ∧ l < h.length := by
  have hrole : ∃ o, roleAt W l = some (.owned o .elem) := by
    cases u with
    | arr xs =>
      simp only [spineEntries, Option.some.injEq] at hs; subst hs
      exact (RefsOk_arr_iff.mp hu) l hl
    | viewSpine fm b cs =>
      simp only [spineEntries, Option.some.injEq] at hs; subst hs
      obtain ⟨l', hl', heq⟩ := List.mem_map.mp hl
      cases heq
      exact hu (.elem l) (by simp [refs, hl'])
    | _ => simp [spineEntries] at hs
  obtain ⟨o, hro⟩ := hrole
  have hlt : l < h.length := by
    have := roleAt_lt hro
    have hlen : h.length = (entries W).length := by simpa using hh.1.1
    omega
  exact ⟨⟨o, hro⟩, hlt⟩

/-- Non-optional read path through `ls`: reading `p` from `s` succeeds and yields `x`. -/
def presentPath (ls : HeapLinks.Links) : Nat → List String → Nat → Bool
  | s, [], x => (HeapLinks.aliases ls x).contains s
  | s, f :: p, x => ls.any fun g =>
      !g.alias && !g.optional && g.field == .str f &&
        (HeapLinks.aliases ls g.cell).contains s && presentPath ls g.value p x

theorem presentPath_holds {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h) :
    ∀ {s x : Nat} {p : List String}, presentPath ls s p x = true → readPath h (ρ s) p = some (ρ x)
  | s, x, [], hp => by
    simp only [presentPath, List.contains_iff_mem] at hp
    simp only [readPath, HeapLinks.aliases_eq hl hp]
  | s, x, f :: p, hp => by
    obtain ⟨g, hg, hm⟩ := List.any_eq_true.mp hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem] at hm
    obtain ⟨⟨⟨⟨hal, hopt⟩, hfld⟩, hcell⟩, hrest⟩ := hm
    have hgl := hl g hg
    simp only [hal, hopt, Bool.false_eq_true, ite_false, hfld] at hgl
    obtain ⟨flds, c, oid, l, hobj, hlk, hval⟩ := hgl
    rw [HeapLinks.aliases_eq hl hcell, hobj]
    simp only [readPath, hlk, hval]
    exact presentPath_holds hl hrest

/-- How an array path `(s, p)` relates to the written array slot `a`. -/
inductive WriteRole where
  | written
  | apart
  deriving DecidableEq

/-- Classify an array path `(s, p)` as either aliasing the written array `a`
(`written`) or separated from `a`'s spine and element cells (`apart`), either by
separation evidence (`knowledgeQuery`) or because `(s, p)` is a typed-array view
and the written value is not a number (`isView`). -/
def classifyArrayPath (isView : Nat → List String → Bool) (k : Knowledge) (a s : Nat) (p : List String) :
    Option WriteRole :=
  if readsPath k.links s p a then some .written
  else if isView s p then some .apart
  else
    let q := (Footprints.knowledgeQuery k).disjoint
    if q (.cells a) (.pathCells s p) && q (.field a arraySpineKey) (.path s p arraySpineKey) then
      some .apart
    else none

private theorem classifyArrayPath_written {isView : Nat → List String → Bool} {k : Knowledge} {a s : Nat}
    {p : List String} (h : classifyArrayPath isView k a s p = some .written) :
    readsPath k.links s p a = true := by
  unfold classifyArrayPath at h
  dsimp only at h
  split at h
  · assumption
  · split at h
    · cases h
    · split at h <;> cases h

private theorem classifyArrayPath_apart {isView : Nat → List String → Bool} {k : Knowledge} {a s : Nat}
    {p : List String} (h : classifyArrayPath isView k a s p = some .apart) :
    ((Footprints.knowledgeQuery k).disjoint (.cells a) (.pathCells s p) = true ∧
      (Footprints.knowledgeQuery k).disjoint (.field a arraySpineKey) (.path s p arraySpineKey) = true) ∨
    isView s p = true := by
  unfold classifyArrayPath at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · rename_i hv; exact .inr hv
    · split at h
      · rename_i hd; exact .inl (Bool.and_eq_true_iff.mp hd)
      · cases h

private theorem ElementWriteHeap.apart_spine_kept {n : Nat} {W : WorldT n} {k : Knowledge}
    {ρ : Env} {h h' : Heap} {a target s : Nat} {p : List String} {ls ls' : List (Option Nat)}
    {idx : Nat} {val : Val}
    (hw : ElementWriteHeap W h h' target ls ls' idx val) (hk : Holds k ε ρ h) (hh : HeapOk n W h)
    (hρ : RootsOk W ρ) (hsa : Footprints.spineOf (ρ a) = some target)
    (hdisj : ((Footprints.knowledgeQuery k).disjoint (.cells a) (.pathCells s p) = true ∧
        (Footprints.knowledgeQuery k).disjoint (.field a arraySpineKey) (.path s p arraySpineKey) = true) ∨
      ((∀ b, val ≠ .num b) ∧ ∀ u st, readPath h (ρ s) p = some u → RefsOk W u → elementsOf u = some st →
        ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf)))))
    {u : Val} {st : Nat} {ls2 : List (Option Nat)}
    (hrp : readPath h (ρ s) p = some u) (he : elementsOf u = some st)
    (hls2 : h[st]?.bind spineEntries = some ls2) :
    h'[st]?.bind spineEntries = some ls2 ∧
    (∀ l, some l ∈ ls2 → h'[l]? = h[l]?) ∧
    (∀ l v, some l ∈ ls2 → h[l]? = some v → RefsOk W v) := by
  have hq := Footprints.knowledgeQuery_sound hk hh hρ
  have hna : ∀ xs, u ≠ .arr xs := fun xs heq => by subst heq; simp [elementsOf] at he
  obtain ⟨_, hu⟩ := hw.readPath_kept hh (hρ s) hrp hna
  obtain ⟨wu, hwu, hspu⟩ := Option.bind_eq_some_iff.mp hls2
  have hstlt : st < h.length := (List.getElem?_eq_some_iff.mp hwu).1
  obtain ⟨ot, htarg⟩ := hw.targetRole
  rcases hdisj with hdisj | ⟨hnonNum, hview⟩
  · have hstRole_ne : st ≠ target ∧ (∀ oc, roleAt W st ≠ some (.owned oc .elem)) ∧ ∃ r, roleAt W st = some r := by
      rcases elementsOf_role hu he with ⟨hsp, o, hsr⟩ | ⟨f, N, buf, o, hsr⟩
      · refine ⟨?_, fun oc => by rw [hsr]; simp [Role.owned], ⟨.owned o (.spine .array), hsr⟩⟩
        intro heq; subst heq
        have hm1 : (Footprints.Region.field a arraySpineKey).mem ρ h st = true := spine_mem hsa
        have hm2 : (Footprints.Region.path s p arraySpineKey).mem ρ h st = true := by
          simpa [Footprints.Region.mem, hrp, Footprints.spineOf] using hsp
        exact hq _ _ st hstlt hdisj.2 hm1 hm2
      · refine ⟨?_, ?_, ⟨.owned o (.spine (.view f N buf)), hsr⟩⟩
        · intro heq; rw [heq, htarg] at hsr; cases hsr
        · intro oc; rw [hsr]; simp [Role.owned]
    obtain ⟨hstNe, hstNeElem, r_st, hr_st⟩ := hstRole_ne
    have hst' : h'[st]? = some wu := by rw [hw.keptOther st hstlt hstNe hstNeElem]; exact hwu
    have hwuRef : RefsOk W wu := refsOk_of_heap hh hr_st hwu
    refine ⟨by rw [hst']; exact hspu, fun l hl => ?_, fun l v hl hv => ?_⟩
    · obtain ⟨⟨ol, hlRole⟩, hllt⟩ := spineEntries_elem_role hh hwuRef hspu hl
      have hlNe : l ≠ target := fun heq => by rw [heq, htarg] at hlRole; cases hlRole
      by_cases hdiff : h'[l]? = h[l]?
      · exact hdiff
      · have hin : some l ∈ ls := hw.writtenCell l hllt hlNe hdiff
        have hm1 : (Footprints.Region.cells a).mem ρ h l = true := cells_mem hsa hw.oldSpine hin
        have hm2 : (Footprints.Region.pathCells s p).mem ρ h l = true := by
          simp only [Footprints.Region.mem, hrp, List.contains_iff_mem]
          exact Footprints.elementsOf_entries_sub he (by simp [Footprints.entriesAt, hwu, hspu, hl])
        exact absurd (hq _ _ l hllt hdisj.1 hm1 hm2) False.elim
    · obtain ⟨⟨ol, hlRole⟩, _⟩ := spineEntries_elem_role hh hwuRef hspu hl
      exact refsOk_of_heap hh hlRole hv
  · obtain ⟨f, N, buf, o, hsr⟩ := hview u st hrp hu he
    have hstNe : st ≠ target := fun heq => by rw [heq, htarg] at hsr; cases hsr
    have hstNeElem : ∀ oc, roleAt W st ≠ some (.owned oc .elem) := fun oc => by rw [hsr]; simp [Role.owned]
    have hst' : h'[st]? = some wu := by rw [hw.keptOther st hstlt hstNe hstNeElem]; exact hwu
    have hwuRef : RefsOk W wu := refsOk_of_heap hh hsr hwu
    refine ⟨by rw [hst']; exact hspu, fun l hl => hw.viewCellKept st f N buf o wu ls2 l hsr hwu hspu hl hnonNum,
      fun l v hl hv => let ⟨⟨_, hr⟩, _⟩ := spineEntries_elem_role hh hwuRef hspu hl; refsOk_of_heap hh hr hv⟩

/-- Whether a body clause over a root array of role `rootRole` can be framed
at every index `j ≠ idx` of an element write on `a`: every parallel array is
either `a` itself (whose cells are distinct by `listT`) or apart from `a`; an
offset read (`.offset`) reads the root at another index, so the root is apart
from `a`; and, unless the write is known in bounds (`inBounds`), which keeps
every spine's length, a free term reads no length of `a`'s region
(`termApart`) and a read through an element is not a length. -/
def bodyClauseOtherOk (isView : Nat → List String → Bool) (k : Knowledge) (a : Nat)
    (rootRole : WriteRole) (inBounds : Bool) : BodyClause → Bool
  | .clause c => c.vars.all fun
    | .offset _ => rootRole == .apart
    | .free t => inBounds || termApart k a t
    | .project kd _ => inBounds || kd != .length
    | .parallel s' p' sh kd _ =>
      (match classifyArrayPath isView k a s' p' with
       | some .written => sh.isZero
       | some .apart => sh.terms.all fun p => inBounds || termApart k a p.1
       | none => false) && (inBounds || kd != .length)
    | _ => true
  | .guarded t _ b =>
    (match t with
     | .self _ => true
     | .parallel s' p' sh _ =>
       match classifyArrayPath isView k a s' p' with
       | some .written => sh.isZero
       | some .apart => sh.terms.all fun p => inBounds || termApart k a p.1
       | none => false) &&
    bodyClauseOtherOk isView k a rootRole inBounds b
  | .either A B => bodyClauseOtherOk isView k a rootRole inBounds A && bodyClauseOtherOk isView k a rootRole inBounds B

/-- Whether a single bound variable reads a `.written` array. -/
def boundReadsWritten (isView : Nat → List String → Bool) (k : Knowledge) (a : Nat) (rootRole : WriteRole) : Bound → Bool
  | .elem | .project _ _ | .offset _ => rootRole == .written
  | .parallel s' p' _ _ _ => classifyArrayPath isView k a s' p' == some .written
  | _ => false

/-- Whether a single guard target reads a `.written` array. -/
def targetReadsWritten (isView : Nat → List String → Bool) (k : Knowledge) (a : Nat) (rootRole : WriteRole) : ElemTarget → Bool
  | .self _ => rootRole == .written
  | .parallel s' p' _ _ => classifyArrayPath isView k a s' p' == some .written

/-- Whether a body clause references any array classified as `.written`. -/
def bodyClauseReadsWritten (isView : Nat → List String → Bool) (k : Knowledge) (a : Nat) (rootRole : WriteRole) : BodyClause → Bool
  | .clause c => c.vars.any (boundReadsWritten isView k a rootRole)
  | .guarded t _ b => targetReadsWritten isView k a rootRole t || bodyClauseReadsWritten isView k a rootRole b
  | .either A B => bodyClauseReadsWritten isView k a rootRole A || bodyClauseReadsWritten isView k a rootRole B

/-- Unwrap nested slot guards whose guard is among the assumed-false guards `gs`. -/
def unwrapGuarded (links : HeapLinks.Links) (gs : List (Nat × GuardTag)) : IndexFact → Option IndexFact
  | .guarded s [] tag B =>
    if gs.any fun (x, t) => t == tag && (HeapLinks.aliases links x).contains s then
      some ((unwrapGuarded links gs B).getD B)
    else none
  | _ => none

/-- The unconditional index atoms of `k` together with guarded facts released
by the assumed-false slot guards `gs`. -/
def atomsUnderGuards (k : Knowledge) (gs : List (Nat × GuardTag)) : List IndexAtom :=
  if gs.isEmpty then k.indices
  else k.indices ++ k.indices.filterMap fun a =>
    if a.cond.isNone then (unwrapGuarded k.links gs a.fact).map fun F => { fact := F } else none

private theorem unwrapGuarded_holds {links : HeapLinks.Links} {gs : List (Nat × GuardTag)} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds links ρ h) (hgs : ∀ g ∈ gs, ¬ g.2.holds (ρ g.1)) :
    ∀ {F G : IndexFact}, unwrapGuarded links gs F = some G → F.HoldsAt ε ρ h → G.HoldsAt ε ρ h
  | .guarded s [] tag B, G, hu, hF => by
    simp only [unwrapGuarded] at hu
    split at hu
    · rename_i hany
      cases hu
      obtain ⟨⟨x, t⟩, hmem, hm⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hm
      obtain ⟨rfl, hsal⟩ := hm
      obtain ⟨w, hw, hor⟩ := hF
      cases hw
      have hB : B.HoldsAt ε ρ h := hor.resolve_left (by rw [HeapLinks.aliases_eq hl hsal]; exact hgs (x, t) hmem)
      cases hrec : unwrapGuarded links gs B with
      | none => simpa [hrec] using hB
      | some G' =>
        simp only [Option.getD_some]
        exact unwrapGuarded_holds hl hgs hrec hB
    · cases hu
  | .guarded _ (_ :: _) _ _, _, hu, _ | .index _, _, hu, _ | .length _ _, _, hu, _
  | .bound _ _ _, _, hu, _ | .int _, _, hu, _ | .pastSafe _, _, hu, _ | .linear _, _, hu, _
  | .either _ _, _, hu, _ | .element _ _ _, _, hu, _ | .fieldRead _ _ _, _, hu, _
  | .every _ _ _ _ _, _, hu, _ | .atIndex _ _ _ _ _, _, hu, _ | .apart _ _ _ _, _, hu, _
  | .spineApart _ _ _ _, _, hu, _ | .elemSpineApart _ _ _ _, _, hu, _ | .bufferApart _ _ _ _, _, hu, _ | .same _ _, _, hu, _ => by simp [unwrapGuarded] at hu

private theorem atomsUnderGuards_holds {k : Knowledge} {gs : List (Nat × GuardTag)} {ρ : Env} {h : Heap}
    (hk : Holds k ε ρ h) (hgs : ∀ g ∈ gs, ¬ g.2.holds (ρ g.1)) :
    IndexHolds ε (atomsUnderGuards k gs) ρ h := by
  unfold atomsUnderGuards
  split
  · exact hk.2.2.2.2.2
  · intro a ha hcond
    rcases List.mem_append.mp ha with ha | ha
    · exact hk.2.2.2.2.2 a ha hcond
    · obtain ⟨b, hb, hbm⟩ := List.mem_filterMap.mp ha
      split at hbm
      · rename_i hnone
        obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hbm
        have hbH := hk.2.2.2.2.2 b hb (fun c hc => by rw [Option.isNone_iff_eq_none.mp hnone] at hc; cases hc)
        exact unwrapGuarded_holds hk.2.2.1 hgs hF hbH
      · cases hbm

/-- A checked read of a parallel array `(s', p')` via non-optional links at an
index equal to `i + sh`. -/
def parallelSlotPresent (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom)
    (s' : Nat) (p' : List String) (i : Nat) (sh : IndexShift := .zero) : Option Nat := do
  let idx := sh.addTerm (.value i)
  let a ← as.find? fun a => a.cond.isNone && match a.fact with
    | .element _ y j => presentPath ls s' p' y && shiftEqWith (· == .value i) K as j idx
    | _ => false
  match a.fact with
  | .element r' _ _ => some r'
  | _ => none

private theorem parallelSlotPresent_read {K : Linear.Known Term} {ls : HeapLinks.Links}
    {as : List IndexAtom} {s' i r' idx : Nat} {p' : List String} {sh : IndexShift} {ρ : Env} {h : Heap}
    (hK : K.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls ρ h) (ha : IndexHolds ε as ρ h)
    (hki : intValue (ρ i) = some (idx : Int)) (hm : parallelSlotPresent K ls as s' p' i sh = some r') :
    ∃ j a st ls2, sh.eval ε ρ h idx = some j ∧ readPath h (ρ s') p' = some a ∧ elementsOf a = some st ∧
      h[st]?.bind spineEntries = some ls2 ∧ j < ls2.length ∧
      (∀ l, ls2[j]? = some (some l) → h[l]? = some (ρ r')) ∧
      (ls2[j]? = some none → ρ r' = .undef) := by
  simp only [parallelSlotPresent, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
  obtain ⟨at_, hfind, hm⟩ := hm
  have hc := List.find?_some hfind
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  obtain ⟨hcond, hc⟩ := hc
  have he := ha at_ (List.mem_of_find?_eq_some hfind) (fun b hb => by rw [hcond] at hb; cases hb)
  cases hf : at_.fact <;> simp only [hf] at hm hc he <;> try { cases hm }
  rename_i r0 y jIdx
  simp only [Option.some.injEq] at hm; subst hm
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hpath, hjeq⟩ := hc
  obtain ⟨sto0, ls0, j0, hs0, hl0, hj0, hlt, hpres, hhole⟩ := he
  have hsh := shiftEqWith_eval hK ha (fun t ht => by rw [beq_iff_eq.mp ht]; simp [hki]) hjeq (i := 0)
  rw [hj0, IndexShift.eval_addTerm (by simpa using hki)] at hsh
  exact ⟨j0, ρ y, sto0, ls0, hsh.symm, presentPath_holds hl hpath, hs0, hl0, hlt, hpres, hhole⟩

private theorem termValue_undef_none {kd : Term.Kind} {ep : List String} {h : Heap} {ρ : Env} {r' : Nat}
    (hru : ρ r' = .undef) : termValue ε ρ h (Term.now kd r' ep) = none := by
  rw [termValue_now rfl]
  simp only [termAt, hru]
  cases ep with
  | nil =>
    cases kd <;> simp [readPath, kindValue, intValue, strLengthOf, lengthOf,
      Footprints.spineOf, Footprints.fieldsOf, viewLengthOf, bitMaskOf]
  | cons _ _ => simp [readPath]

/-- Instantiate a bound variable at the written index `i` (with written value `v`). -/
def boundAtWritten (isView : Nat → List String → Bool) (K : Linear.Known Term) (k : Knowledge) (a i v : Nat)
    (rootS : Nat) (rootP : List String) (rootRole : WriteRole) : Bound → Option Term
  | .index => some (.value i)
  | .elem => match rootRole with
    | .written => some (.value v)
    | .apart => (parallelSlot K k.links k.indices rootS rootP i).map .value
  | .offset _ => none
  | .project kd ep => match rootRole with
    | .written => some (Term.now kd v ep)
    | .apart => (parallelSlot K k.links k.indices rootS rootP i).map fun r' => Term.now kd r' ep
  | .parallel s' p' sh kd ep => match classifyArrayPath isView k a s' p' with
    | some .written => if sh.isZero && presentPath k.links s' p' a then some (Term.now kd v ep) else none
    | some .apart => (parallelSlotPresent K k.links k.indices s' p' i sh).map fun r' => Term.now kd r' ep
    | none => none
  | .free t => some t

def termDefinedOrIdx (as : List IndexAtom) (i : Nat) (t : Term) : Bool :=
  t == .value i || termDefined as t

def writtenLinearClause (isView : Nat → List String → Bool) (K : Linear.Known Term) (k : Knowledge)
    (as : List IndexAtom) (a i v : Nat) (rootS : Nat) (rootP : List String) (rootRole : WriteRole) :
    LinearClause Bound → Bool
  | .atom F => match F.mapVars (boundAtWritten isView K k a i v rootS rootP rootRole) with
    | some G => G.vars.all (termDefinedOrIdx as i) && entailsKnown as G
    | none => false
  | .either A B =>
    writtenLinearClause isView K k as a i v rootS rootP rootRole A ||
    writtenLinearClause isView K k as a i v rootS rootP rootRole B

/-- Check that a body clause holds at the written index `i` (with written value `v`)
after an in-bounds overwrite on `a`. `hasOld` tracks whether the pre-state body
clause is known to hold at this level (true until stepping inside a written guard). -/
def writtenBodyClause (isView : Nat → List String → Bool) (vals : Nat → Option ValueSets.ValueSet)
    (K : Linear.Known Term) (k : Knowledge) (a i v rootS : Nat) (rootP : List String) (rootRole : WriteRole)
    (hasOld : Bool) (gs : List (Nat × GuardTag)) : BodyClause → Bool
  | .clause c =>
    (hasOld && !bodyClauseReadsWritten isView k a rootRole (.clause c)) ||
    writtenLinearClause isView K k (atomsUnderGuards k gs) a i v rootS rootP rootRole c
  | .guarded target tag inner =>
    (hasOld && !bodyClauseReadsWritten isView k a rootRole (.guarded target tag inner)) ||
    match target with
    | .self ep =>
      match rootRole with
      | .written =>
        ep.isEmpty && (
          (match vals v with | some R => onlyTag R tag | none => false) ||
          writtenBodyClause isView vals K k a i v rootS rootP rootRole false ((v, tag) :: gs) inner)
      | .apart =>
        if hasOld then
          let gs' := match ep, parallelSlot K k.links k.indices rootS rootP i with
            | [], some r' => if tag.holdsUndef then gs else (r', tag) :: gs
            | _, _ => gs
          writtenBodyClause isView vals K k a i v rootS rootP rootRole true gs' inner
        else
          ep.isEmpty && match parallelSlot K k.links k.indices rootS rootP i with
          | some r' => match vals r' with
            | some R' => !R'.undef && (onlyTag R' tag ||
                writtenBodyClause isView vals K k a i v rootS rootP rootRole false ((r', tag) :: gs) inner)
            | none => false
          | none => false
    | .parallel s' p' sh ep =>
      match classifyArrayPath isView k a s' p' with
      | some .written =>
        sh.isZero && ep.isEmpty && presentPath k.links s' p' a && (
          (match vals v with | some R => onlyTag R tag | none => false) ||
          writtenBodyClause isView vals K k a i v rootS rootP rootRole false ((v, tag) :: gs) inner)
      | some .apart =>
        if hasOld then
          let gs' := match ep, parallelSlot K k.links k.indices s' p' i sh with
            | [], some r' => (r', tag) :: gs
            | _, _ => gs
          writtenBodyClause isView vals K k a i v rootS rootP rootRole true gs' inner
        else
          ep.isEmpty && (
            (sh.isZero && atIndexTag K k.links (k.indices ++ k.indices.flatMap (instantiateEveryAtK (Thunk.mk fun _ => K) k.links k.indices i)) s' p' i tag) ||
            match parallelSlotPresent K k.links k.indices s' p' i sh with
            | some r' => match vals r' with
              | some R' => !R'.undef && (onlyTag R' tag ||
                  writtenBodyClause isView vals K k a i v rootS rootP rootRole false ((r', tag) :: gs) inner)
              | none => false
            | none => false)
      | none => false
  | .either A B =>
    (hasOld && !bodyClauseReadsWritten isView k a rootRole (.either A B)) ||
    writtenBodyClause isView vals K k a i v rootS rootP rootRole false gs A ||
    writtenBodyClause isView vals K k a i v rootS rootP rootRole false gs B

/-- Compose two index shifts: evaluating `addShift a b` at `0` equals evaluating
`b` at `a.eval 0`. -/
def addShift (a b : IndexShift) : IndexShift :=
  ⟨a.terms ++ b.terms, a.offset + b.offset⟩

/-- Whether a body clause over an apart root is discharged at index `i` whenever
the written value `v` satisfies `tag`: every outer apart guard either fires or
passes its existing target, reaching a written-array guard on `tag` at shift `0`. -/
def bodyDischargedByTag (isView : Nat → List String → Bool) (k : Knowledge) (a : Nat) (rootRole : WriteRole) (tag : GuardTag) : BodyClause → Bool
  | .clause _ => false
  | .guarded target t inner =>
    match target with
    | .self _ => rootRole == .apart && bodyDischargedByTag isView k a rootRole tag inner
    | .parallel s' p' sh ep =>
      match classifyArrayPath isView k a s' p' with
      | some .written => sh.isZero && ep.isEmpty && presentPath k.links s' p' a && t == tag
      | some .apart => bodyDischargedByTag isView k a rootRole tag inner
      | none => false
  | .either A B => bodyDischargedByTag isView k a rootRole tag A && bodyDischargedByTag isView k a rootRole tag B

/-- Whether a source array read `(s1, p1, idx1, ep1)` in the pre-state matches a
target array read `(s2, p2, idx2, ep2)` in the post-state after an in-bounds
write `a[i] = v` where `v` was copied from `srcArr[srcSh]`. -/
def copyReadMatches (isView : Nat → List String → Bool) (K : Linear.Known Term) (k : Knowledge) (extraDef : Term → Bool)
    (a i srcArr : Nat) (srcSh : IndexShift)
    (s1 : Nat) (p1 : List String) (idx1 : IndexShift) (ep1 : List String)
    (s2 : Nat) (p2 : List String) (idx2 : IndexShift) (ep2 : List String) : Bool :=
  ep1 == ep2 && (
    (classifyArrayPath isView k a s1 p1 == some .apart &&
     classifyArrayPath isView k a s2 p2 == some .apart &&
     Footprints.sameSite k.links (Footprints.pathViews k.links s1 p1) (Footprints.pathViews k.links s2 p2) &&
     shiftEqWith extraDef K k.indices idx1 idx2) ||
    (presentPath k.links s1 p1 srcArr &&
     shiftEqWith extraDef K k.indices idx1 srcSh &&
     classifyArrayPath isView k a s2 p2 == some .written &&
     presentPath k.links s2 p2 a &&
     shiftEqWith extraDef K k.indices idx2 (.ofSlot i)))

/-- Whether `copyReadMatches` succeeds via the copied-element branch (so the
target cell `a[i]` is guaranteed present in `h'`). -/
def copyReadIsCopied (isView : Nat → List String → Bool) (K : Linear.Known Term) (k : Knowledge) (extraDef : Term → Bool)
    (a i srcArr : Nat) (srcSh : IndexShift)
    (s1 : Nat) (p1 : List String) (idx1 : IndexShift) (ep1 : List String)
    (s2 : Nat) (p2 : List String) (idx2 : IndexShift) (ep2 : List String) : Bool :=
  ep1 == ep2 &&
    presentPath k.links s1 p1 srcArr &&
    shiftEqWith extraDef K k.indices idx1 srcSh &&
    classifyArrayPath isView k a s2 p2 == some .written &&
    presentPath k.links s2 p2 a &&
    shiftEqWith extraDef K k.indices idx2 (.ofSlot i)

def targetSite (rootS : Nat) (rootP : List String) (qSh : IndexShift) :
    ElemTarget → Nat × List String × IndexShift × List String
  | .self ep => (rootS, rootP, qSh, ep)
  | .parallel s' p' sh ep => (s', p', addShift qSh sh, ep)

def copyMatchTarget (isView : Nat → List String → Bool) (K : Linear.Known Term) (k : Knowledge) (extraDef : Term → Bool)
    (a i srcArr : Nat) (srcSh : IndexShift)
    (srcS : Nat) (srcP : List String) (qSh : IndexShift)
    (rootS : Nat) (rootP : List String) (t1 t2 : ElemTarget) : Bool :=
  let (s1, p1, idx1, ep1) := targetSite srcS srcP qSh t1
  let (s2, p2, idx2, ep2) := targetSite rootS rootP (.ofSlot i) t2
  copyReadMatches isView K k extraDef a i srcArr srcSh s1 p1 idx1 ep1 s2 p2 idx2 ep2 &&
    (t2.ownElement || !t1.ownElement ||
      (ep2.isEmpty && copyReadIsCopied isView K k extraDef a i srcArr srcSh s1 p1 idx1 ep1 s2 p2 idx2 ep2))

def boundSite (rootS : Nat) (rootP : List String) (qSh : IndexShift) :
    Bound → Option (Nat × List String × IndexShift × Term.Kind × List String)
  | .elem => some (rootS, rootP, qSh, .value, [])
  | .project kd ep => some (rootS, rootP, qSh, kd, ep)
  | .parallel s' p' sh kd ep => some (s', p', addShift qSh sh, kd, ep)
  | _ => none

def copyMatchBound (isView : Nat → List String → Bool) (K : Linear.Known Term) (k : Knowledge) (extraDef : Term → Bool)
    (a i srcArr : Nat) (srcSh : IndexShift)
    (srcS : Nat) (srcP : List String) (qSh : IndexShift)
    (rootS : Nat) (rootP : List String) (b1 b2 : Bound) : Bool :=
  match b1, b2 with
  | .index, .index => shiftEqWith extraDef K k.indices qSh (.ofSlot i)
  | .free t1, .free t2 => t1 == t2
  | _, _ =>
    match boundSite srcS srcP qSh b1, boundSite rootS rootP (.ofSlot i) b2 with
    | some (s1, p1, idx1, kd1, ep1), some (s2, p2, idx2, kd2, ep2) =>
      kd1 == kd2 && copyReadMatches isView K k extraDef a i srcArr srcSh s1 p1 idx1 ep1 s2 p2 idx2 ep2
    | _, _ => false

def copyMatchLinear (isView : Nat → List String → Bool) (K : Linear.Known Term) (k : Knowledge) (extraDef : Term → Bool)
    (a i srcArr : Nat) (srcSh : IndexShift)
    (srcS : Nat) (srcP : List String) (qSh : IndexShift)
    (rootS : Nat) (rootP : List String) : LinearClause Bound → LinearClause Bound → Bool
  | .atom (.le f1 b1), .atom (.le f2 b2)
  | .atom (.ne f1 b1), .atom (.ne f2 b2) =>
    b1 == b2 && f1.length == f2.length &&
      (f1.zip f2).all fun ((b1, c1), (b2, c2)) =>
        c1 == c2 && copyMatchBound isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP b1 b2
  | .either A1 B1, .either A2 B2 =>
    copyMatchLinear isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP A1 A2 &&
    copyMatchLinear isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP B1 B2
  | _, _ => false

def copyMatchBody (isView : Nat → List String → Bool) (K : Linear.Known Term) (k : Knowledge) (extraDef : Term → Bool)
    (a i srcArr : Nat) (srcSh : IndexShift)
    (srcS : Nat) (srcP : List String) (qSh : IndexShift)
    (rootS : Nat) (rootP : List String) : BodyClause → BodyClause → Bool
  | .clause c1, .clause c2 =>
    copyMatchLinear isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP c1 c2
  | .guarded t1 tag1 b1, .guarded t2 tag2 b2 =>
    tag1 == tag2 &&
    copyMatchTarget isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP t1 t2 &&
    copyMatchBody isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP b1 b2
  | .either A1 B1, .either A2 B2 =>
    copyMatchBody isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP A1 A2 &&
    copyMatchBody isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP B1 B2
  | _, _ => false

/-- Unconditional element witnesses for `v` (bare or guarded by a tag on `v`)
recorded in `k.indices`. -/
def copyElemWitnesses (k : Knowledge) (v : Nat) : List (Option GuardTag × Nat × IndexShift) :=
  let vCls := HeapLinks.aliases k.links v
  k.indices.filterMap fun atom =>
    if atom.cond.isSome then none
    else match atom.fact with
      | .element v' srcArr srcSh => if vCls.contains v' then some (none, srcArr, srcSh) else none
      | .guarded g [] tag (.element v' srcArr srcSh) =>
        if vCls.contains g && vCls.contains v' then some (some tag, srcArr, srcSh) else none
      | _ => none

/-- Copy-transfer at an in-bounds overwrite `a[i] = v` on an apart root: when `v`
is non-`undefined` and copied from `srcArr[srcSh]` (or guarded by a tag that
discharges `B_tgt`), an existing quantified fact over `srcS.srcP` instantiated at
`qSh` (inside `[srcStart, srcStop)`) transfers `B_src` to `B_tgt` at `i`. -/
def copyTransferBody (isView : Nat → List String → Bool) (vals : Nat → Option ValueSets.ValueSet) (K : Linear.Known Term)
    (k : Knowledge) (a i v rootS : Nat) (rootP : List String) (rootRole : WriteRole)
    (B_tgt : BodyClause) : Bool :=
  rootRole == .apart &&
  (match vals v with | some R => !R.undef | none => false) &&
  (copyElemWitnesses k v).any fun (gtag, srcArr, srcSh) =>
    (match gtag with | none => true | some tag => bodyDischargedByTag isView k a rootRole tag B_tgt) &&
    let extraDef : Term → Bool := fun t => t == .value i || srcSh.terms.any (·.1 == t)
    k.indices.any fun atom =>
      atom.cond.isNone && match atom.fact with
        | .every srcS srcP srcStart srcStop srcBody =>
          [srcSh, .ofSlot i].any fun qSh =>
            K.entails (.le (srcStart.form ++ qSh.terms.map fun q => (q.1, -q.2)) (qSh.offset - srcStart.offset)) &&
            K.entails (.le (qSh.terms ++ srcStop.form.map fun q => (q.1, -q.2)) (srcStop.offset - qSh.offset - 1)) &&
            srcBody.any fun B_src =>
              copyMatchBody isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP B_src B_tgt
        | _ => false

/-- Quantified facts derived from `every s p start stop body` across a bounded write
`a[i] = v`:
- when `inBounds = true` and `body` is framed at other indices:
  - keeps `[start, stop)` unchanged if `stop ≤ i`, `i < start`, or each body clause holds of `v`
    at `i` (`writtenBodyClause`, or `copyTransferBody` when `v` was copied from a quantified array);
  - otherwise emits surviving disjoint sub-intervals `[start, i)` (when `i ≤ stop` and `start ≠ i`)
    and `[i + 1, stop)` (when `start ≤ i + 1`).
- when `inBounds = false`: keeps `[start, stop)` only when the array, bounds, and body are apart from `a`. -/
def everyOverwrittenList (isView : Nat → List String → Bool) (vals : Nat → Option ValueSets.ValueSet)
    (K : Linear.Known Term) (k : Knowledge) (a i v : Nat) (atom : IndexAtom) (inBounds : Bool) :
    List IndexAtom :=
  match atom.fact with
  | .every s p start stop body =>
    match classifyArrayPath isView k a s p with
    | none => []
    | some rootRole =>
      if !body.all (bodyClauseOtherOk isView k a rootRole inBounds) then []
      else if inBounds then
        let iB := IndexBound.ofTerm (.value i)
        if K.entails (stop.leFact iB) || K.entails (iB.leFact start 1) ||
            body.all (fun B => writtenBodyClause isView vals K k a i v s p rootRole true [] B ||
              copyTransferBody isView vals K k a i v s p rootRole B) then
          [atom]
        else
          (if start != iB && K.entails (iB.leFact stop) then
            [{ atom with fact := .every s p start iB body }] else []) ++
          (if K.entails (start.leFact iB (-1)) then
            [{ atom with fact := .every s p ⟨some (.value i), 1⟩ stop body }] else [])
      else
        if rootRole == .apart && start.base.all (termApart k a) && stop.base.all (termApart k a) &&
            !body.any (bodyClauseReadsWritten isView k a .apart) then
          [atom]
        else []
  | _ => []

/-- Index facts established or preserved by a checked `boundedWrite a i v`:
the written element identity `a[i] === v` (`IndexFact.element v a (.ofSlot i)`),
and every quantified fact `everyOverwrittenList` keeps or splits, with `i < a.length` known
where `bounded k a i true`. -/
@[nospecialize] def overwriteAtoms [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a i v : Nat) : List IndexAtom :=
  { fact := .element v a (.ofSlot i) } ::
    if !k.indices.any (fun atom => match atom.fact with | .every .. => true | _ => false) then []
    else
      let vals := HeapExpressionRules.valuesAt G Γ k
      let nonNum := HeapExpressionRules.nonNumberSlot G Γ v ||
        (match vals v with | some R => R.num == ValueSets.Lit.none | none => false)
      let isView := fun s p => nonNum && HeapExpressionRules.viewPathOf G Γ s p
      let K := knownOf k.indices
      let inBounds := bounded k a i true
      k.indices.flatMap fun atom => everyOverwrittenList isView vals K k a i v atom inBounds

/-- A term or a read through an element value that `bodyClauseOtherOk` admits
is kept by the write. -/
private theorem ElementWriteHeap.admitted_kept {n : Nat} {W : WorldT n} {k : Knowledge}
    {ρ : Env} {h h' : Heap} {a target idx : Nat} {ls ls' : List (Option Nat)}
    {val : Val} {inBounds : Bool}
    (hw : ElementWriteHeap W h h' target ls ls' idx val) (hk : Holds k ε ρ h)
    (hh : HeapOk n W h) (hρ : RootsOk W ρ) (hsa : Footprints.spineOf (ρ a) = some target)
    (hin : inBounds = true → ls'.length = ls.length) :
    (∀ {t : Term} {z : Int}, (inBounds || termApart k a t) = true →
      termValue ε ρ h t = some z → termValue ε ρ h' t = some z) ∧
    (∀ {u : Val} {kd : Term.Kind} {ep : List String} {z : Int}, (inBounds || kd != .length) = true →
      RefsOk W u → termValue ε (fun _ => u) h (Term.now kd 0 ep) = some z →
      termValue ε (fun _ => u) h' (Term.now kd 0 ep) = some z) := by
  refine ⟨fun {t z} hc hz => ?_, fun {u kd ep z} hc hu hz => ?_⟩
  · cases hib : inBounds
    · simp only [hib, Bool.false_or] at hc
      exact hw.termApart_kept hk hh hρ hsa hc hz
    · exact hw.termValue_kept hh hρ (fun _ _ _ _ => hin hib) hz
  · cases hib : inBounds
    · simp only [hib, Bool.false_or, bne_iff_ne, ne_eq] at hc
      exact hw.valTerm_kept hh hu hc hz
    · exact hw.termValue_kept hh (fun _ => hu) (fun _ _ _ _ => hin hib) hz

private theorem shift_eval_kept {ρ : Env} {h h' : Heap} {sh : IndexShift} {j m : Nat}
    (ht : ∀ p ∈ sh.terms, ∀ z, termValue ε ρ h p.1 = some z → termValue ε ρ h' p.1 = some z)
    (he : sh.eval ε ρ h j = some m) : sh.eval ε ρ h' j = some m := by
  have hdef : ∀ (ts : Linear.Form Term),
      (∀ p ∈ ts, ∀ z, termValue ε ρ h p.1 = some z → termValue ε ρ h' p.1 = some z) →
      (ts.all fun p => (termValue ε ρ h p.1).isSome) = true →
      (ts.all fun p => (termValue ε ρ h' p.1).isSome) = true ∧
      Linear.Form.eval (termValuation ε ρ h') ts = Linear.Form.eval (termValuation ε ρ h) ts := by
    intro ts
    induction ts with
    | nil => intro _ _; simp [Linear.Form.eval]
    | cons p ts ih =>
      intro hpt hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hall.1
      have hz' := hpt p List.mem_cons_self z hz
      obtain ⟨hd, hev⟩ := ih (fun q hq => hpt q (List.mem_cons_of_mem _ hq)) hall.2
      exact ⟨by simp [hz', hd], by simp [Linear.Form.eval, termValuation, hz, hz', hev]⟩
  simp only [IndexShift.eval] at he ⊢
  split at he
  · rename_i hall
    obtain ⟨hd, hev⟩ := hdef sh.terms ht hall
    simp only [hd, ↓reduceIte, hev]
    exact he
  · cases he

private theorem bodyClause_frame_idx {n : Nat} {W : WorldT n}
    {isView : Nat → List String → Bool} {k : Knowledge}
    {ρ : Env} {h h' : Heap} {a target idx j : Nat} {ls ls' ls_root ls_root' : List (Option Nat)}
    {val : Val} {rootRole : WriteRole} {inBounds : Bool}
    (hw : ElementWriteHeap W h h' target ls ls' idx val) (hk : Holds k ε ρ h)
    (hh : HeapOk n W h) (hρ : RootsOk W ρ) (hsa : Footprints.spineOf (ρ a) = some target)
    (hin : inBounds = true → ls'.length = ls.length)
    (hrootAll : rootRole = .apart → ls_root' = ls_root ∧ ∀ l, some l ∈ ls_root → h'[l]? = h[l]?)
    (hrootSlot : j ≠ idx ∨ rootRole = .apart → ls_root'[j]? = ls_root[j]?)
    (hrootCell : j ≠ idx ∨ rootRole = .apart → ∀ l, ls_root[j]? = some (some l) → h'[l]? = h[l]?)
    (hrootRef : ∀ l v, ls_root[j]? = some (some l) → h[l]? = some v → RefsOk W v)
    (hpar : ∀ m s' p' r', classifyArrayPath isView k a s' p' = some r' → m ≠ idx ∨ r' = .apart →
      ∀ u st ls2, readPath h (ρ s') p' = some u → elementsOf u = some st →
        h[st]?.bind spineEntries = some ls2 →
        ∃ ls2', readPath h' (ρ s') p' = some u ∧ h'[st]?.bind spineEntries = some ls2' ∧
          ls2'[m]? = ls2[m]? ∧ (∀ l, ls2[m]? = some (some l) → h'[l]? = h[l]?) ∧
          (∀ l v, ls2[m]? = some (some l) → h[l]? = some v → RefsOk W v)) :
    ∀ {B : BodyClause}, bodyClauseOtherOk isView k a rootRole inBounds B = true →
      (j ≠ idx ∨ bodyClauseReadsWritten isView k a rootRole B = false) →
      B.HoldsAt ε ρ h ls_root j → B.HoldsAt ε ρ h' ls_root' j
  | .clause c, hok, hnr, hB => by
    obtain ⟨htk, hvk⟩ := hw.admitted_kept hk hh hρ hsa hin
    simp only [BodyClause.HoldsAt] at hB ⊢
    refine LinearClause.holdsAt_extend (fun b hb z hz => ?_) hB
    have hbok := List.all_eq_true.mp hok b hb
    have hbnr : j ≠ idx ∨ boundReadsWritten isView k a rootRole b = false := hnr.imp id (fun h => by
      simp only [bodyClauseReadsWritten, List.any_eq_false] at h
      exact Bool.eq_false_iff.mpr (h b hb))
    cases b with
    | index => exact hz
    | offset d =>
      simp only [beq_iff_eq] at hbok
      obtain ⟨hrl, hcells⟩ := hrootAll hbok
      simp only [boundValue] at hz ⊢
      rw [hrl]
      exact elementInt_frame hz fun l v hl hv => by rw [hcells l (List.mem_of_getElem? hl)]; exact hv
    | free t => exact htk hbok hz
    | elem =>
      have hcond : j ≠ idx ∨ rootRole = .apart := hbnr.imp id (fun h => by simp [boundReadsWritten] at h; cases rootRole <;> simp_all)
      simp only [boundValue, elementInt] at hz ⊢
      rw [hrootSlot hcond]
      split at hz
      · rename_i l hl
        obtain ⟨u, hu, hi⟩ := Option.bind_eq_some_iff.mp hz
        rw [hrootCell hcond l hl, hu]; exact hi
      · cases hz
    | project kd ep =>
      have hcond : j ≠ idx ∨ rootRole = .apart := hbnr.imp id (fun h => by simp [boundReadsWritten] at h; cases rootRole <;> simp_all)
      simp only [boundValue] at hz ⊢
      rw [hrootSlot hcond]
      split at hz
      · rename_i l hl
        obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp hz
        rw [hrootCell hcond l hl, hu]
        exact hvk hbok (hrootRef l u hl hu) ht
      · cases hz
    | parallel s' p' sh kd ep =>
      simp only [Bool.and_eq_true] at hbok
      obtain ⟨hcls, hkd⟩ := hbok
      cases hr' : classifyArrayPath isView k a s' p' with
      | none => rw [hr'] at hcls; cases hcls
      | some r' =>
        rw [hr'] at hcls
        simp only [boundValue] at hz ⊢
        cases hsh : sh.eval ε ρ h j with
        | none => simp [hsh] at hz
        | some j' =>
          simp only [hsh] at hz
          have ⟨hsh', hcond⟩ : sh.eval ε ρ h' j = some j' ∧ (j' ≠ idx ∨ r' = .apart) := by
            cases r' with
            | written =>
              have hzr : sh = .zero := by
                cases sh with | mk ts off =>
                  simp only [IndexShift.isZero, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hcls
                  cases hcls.1; cases hcls.2; rfl
              subst hzr
              rw [IndexShift.eval_zero] at hsh; cases hsh
              have hne : j ≠ idx := hbnr.resolve_right (by simp [boundReadsWritten, hr'])
              exact ⟨IndexShift.eval_zero ε ρ h' j, .inl hne⟩
            | apart =>
              have hall := List.all_eq_true.mp hcls
              exact ⟨shift_eval_kept (fun p hp z hz0 => htk (hall p hp) hz0) hsh, .inr rfl⟩
          rw [hsh']
          cases hrp : readPath h (ρ s') p' with
          | none => simp [hrp] at hz
          | some u =>
            cases he : elementsOf u with
            | none => simp [hrp, he] at hz
            | some st =>
              cases hls2 : h[st]?.bind spineEntries with
              | none => simp [hrp, he, hls2] at hz
              | some ls2 =>
                simp only [hrp, he, hls2] at hz
                obtain ⟨ls2', hrp', hls2', hslot, hcell, href⟩ := hpar j' s' p' r' hr' hcond u st ls2 hrp he hls2
                simp only [hrp', he, hls2', hslot]
                split at hz
                · rename_i l hl
                  obtain ⟨u2, hu2, ht⟩ := Option.bind_eq_some_iff.mp hz
                  rw [hcell l hl, hu2]
                  exact hvk hkd (href l u2 hl hu2) ht
                · cases hz
  | .guarded target tag inner, hok, hnr, hB => by
    obtain ⟨htk, _⟩ := hw.admitted_kept hk hh hρ hsa hin
    simp only [bodyClauseOtherOk, Bool.and_eq_true] at hok
    obtain ⟨htok, hiok⟩ := hok
    have hnrT : j ≠ idx ∨ targetReadsWritten isView k a rootRole target = false :=
      hnr.imp id (fun h => by simp only [bodyClauseReadsWritten] at h; exact (Bool.or_eq_false_iff.mp h).1)
    have hnrI : j ≠ idx ∨ bodyClauseReadsWritten isView k a rootRole inner = false :=
      hnr.imp id (fun h => by simp only [bodyClauseReadsWritten] at h; exact (Bool.or_eq_false_iff.mp h).2)
    have hread' : ∀ w, target.read ε ρ h ls_root j = some w →
        ∃ w', target.read ε ρ h' ls_root' j = some w' ∧ (w' = w ∨ (w = .arr ls ∧ w' = .arr ls')) := by
      intro w hread
      cases target with
      | self ep =>
        have hcond : j ≠ idx ∨ rootRole = .apart := hnrT.imp id (fun h => by simp [targetReadsWritten] at h; cases rootRole <;> simp_all)
        simp only [ElemTarget.read] at hread ⊢
        rw [hrootSlot hcond]
        split at hread
        · rename_i l hl
          obtain ⟨u, hu, hrg⟩ := Option.bind_eq_some_iff.mp hread
          rw [hrootCell hcond l hl, hu]
          exact hw.readGuard_kept hh (hrootRef l u hl hu) hrg
        · cases hread
      | parallel s' p' sh ep =>
        dsimp only at htok
        cases hr' : classifyArrayPath isView k a s' p' with
        | none => rw [hr'] at htok; cases htok
        | some r' =>
          rw [hr'] at htok
          simp only [ElemTarget.read] at hread ⊢
          cases hsh : sh.eval ε ρ h j with
          | none => simp [hsh] at hread
          | some j' =>
            simp only [hsh] at hread
            have ⟨hsh', hcond⟩ : sh.eval ε ρ h' j = some j' ∧ (j' ≠ idx ∨ r' = .apart) := by
              cases r' with
              | written =>
                have hzr : sh = .zero := by
                  cases sh with | mk ts off =>
                    simp only [IndexShift.isZero, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at htok
                    cases htok.1; cases htok.2; rfl
                subst hzr
                rw [IndexShift.eval_zero] at hsh; cases hsh
                have hne : j ≠ idx := hnrT.resolve_right (by simp [targetReadsWritten, hr'])
                exact ⟨IndexShift.eval_zero ε ρ h' j, .inl hne⟩
              | apart =>
                have hall := List.all_eq_true.mp htok
                exact ⟨shift_eval_kept (fun p hp z hz0 => htk (hall p hp) hz0) hsh, .inr rfl⟩
            rw [hsh']
            cases hrp : readPath h (ρ s') p' with
            | none => simp [hrp] at hread
            | some u =>
              cases he : elementsOf u with
              | none => simp [hrp, he] at hread
              | some st =>
                cases hls2 : h[st]?.bind spineEntries with
                | none => simp [hrp, he, hls2] at hread
                | some ls2 =>
                  simp only [hrp, he, hls2] at hread
                  obtain ⟨ls2', hrp', hls2', hslot, hcell, href⟩ := hpar j' s' p' r' hr' hcond u st ls2 hrp he hls2
                  simp only [hrp', he, hls2', hslot]
                  split at hread
                  · rename_i l hl
                    obtain ⟨u2, hu2, hrg⟩ := Option.bind_eq_some_iff.mp hread
                    rw [hcell l hl, hu2]
                    exact hw.readGuard_kept hh (href l u2 hl hu2) hrg
                  · cases hread
    rcases hB with ⟨w, hread, hg⟩ | ⟨hp, hb⟩
    · obtain ⟨w', hw', hww⟩ := hread' w hread
      exact .inl ⟨w', hw', (guardTag_arr_iff hww).mp hg⟩
    · refine .inr ⟨fun hne => ?_,
        bodyClause_frame_idx hw hk hh hρ hsa hin hrootAll hrootSlot hrootCell hrootRef hpar hiok hnrI hb⟩
      obtain ⟨w, hread⟩ := hp hne
      obtain ⟨w', hw', _⟩ := hread' w hread
      exact ⟨w', hw'⟩
  | .either A B, hok, hnr, hB => by
    simp only [bodyClauseOtherOk, Bool.and_eq_true] at hok
    have hnrA : j ≠ idx ∨ bodyClauseReadsWritten isView k a rootRole A = false :=
      hnr.imp id (fun h => by simp only [bodyClauseReadsWritten] at h; exact (Bool.or_eq_false_iff.mp h).1)
    have hnrB : j ≠ idx ∨ bodyClauseReadsWritten isView k a rootRole B = false :=
      hnr.imp id (fun h => by simp only [bodyClauseReadsWritten] at h; exact (Bool.or_eq_false_iff.mp h).2)
    exact hB.imp
      (bodyClause_frame_idx hw hk hh hρ hsa hin hrootAll hrootSlot hrootCell hrootRef hpar hok.1 hnrA)
      (bodyClause_frame_idx hw hk hh hρ hsa hin hrootAll hrootSlot hrootCell hrootRef hpar hok.2 hnrB)

private theorem writtenLinearClause_holds {n : Nat} {W : WorldT n}
    {isView : Nat → List String → Bool} {K : Linear.Known Term}
    {k : Knowledge} {as : List IndexAtom} {ρ : Env} {h h' : Heap}
    {a i v rootS target idx : Nat} {rootP : List String} {rootRole : WriteRole}
    {ls ls' ls_root ls_root' : List (Option Nat)}
    (hw : InBoundsWriteHeap W h h' target ls ls' idx (ρ v))
    (hisView : ∀ s' p', isView s' p' = true → (∀ b, ρ v ≠ .num b) ∧
      ∀ u st, readPath h (ρ s') p' = some u → RefsOk W u → elementsOf u = some st →
        ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf))))
    (hK : K.Holds (termValuation ε ρ h)) (hk : Holds k ε ρ h) (has : IndexHolds ε as ρ h)
    (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hki : intValue (ρ i) = some (idx : Int))
    (hrootW : rootRole = .written → ls_root' = ls')
    (hrootA : rootRole = .apart → ∃ w st, readPath h (ρ rootS) rootP = some w ∧ elementsOf w = some st ∧
      h[st]?.bind spineEntries = some ls_root ∧ ls_root' = ls_root ∧
      (∀ l, some l ∈ ls_root → h'[l]? = h[l]?)) :
    ∀ {c : LinearClause Bound},
      writtenLinearClause isView K k as a i v rootS rootP rootRole c = true →
      c.HoldsAt (boundValue ε ρ h' ls_root' idx)
  | .either A B, hc => by
    rcases Bool.or_eq_true_iff.mp hc with hA | hB
    · exact .inl (writtenLinearClause_holds hw hisView hK hk has hh hρ hsa hki hrootW hrootA hA)
    · exact .inr (writtenLinearClause_holds hw hisView hK hk has hh hρ hsa hki hrootW hrootA hB)
  | .atom F, hc => by
    simp only [writtenLinearClause] at hc
    cases hG : F.mapVars (boundAtWritten isView K k a i v rootS rootP rootRole) with
    | none => simp [hG] at hc
    | some G =>
      rw [hG] at hc
      simp only [Bool.and_eq_true, List.all_eq_true] at hc
      obtain ⟨hdef, hent⟩ := hc
      have hGdef : ∀ t ∈ G.vars, (termValue ε ρ h t).isSome = true := by
        intro t ht
        rcases Bool.or_eq_true_iff.mp (hdef t ht) with heq | htd
        · rw [beq_iff_eq.mp heq]; simp [termValue_value, hki]
        · exact termDefined_sound has htd
      have hGholds : (IndexFact.linear G).HoldsAt ε ρ h := ⟨hGdef, entailsKnown_sound has hent⟩
      refine (factAt_mapVars hG (val := boundValue ε ρ h' ls_root' idx) (val' := termValue ε ρ h) ?_).mp hGholds
      intro b hb t hbt
      have htmem : t ∈ G.vars := Linear.Fact.mapVars_vars_fwd hG b hb |> fun ⟨y, hy, hfy⟩ => by
        rw [hbt] at hfy; cases hfy; exact hy
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hGdef t htmem)
      rw [hz]
      symm
      cases b with
      | index =>
        simp only [boundAtWritten, Option.some.injEq] at hbt; subst hbt
        simp only [termValue_value, hki, Option.some.injEq] at hz; subst hz
        rfl
      | offset _ => simp [boundAtWritten] at hbt
      | free t0 =>
        simp only [boundAtWritten, Option.some.injEq] at hbt; subst hbt
        exact hw.termValue_kept hh hρ hz
      | elem =>
        cases rootRole with
        | written =>
          simp only [boundAtWritten, Option.some.injEq] at hbt; subst hbt
          rw [hrootW rfl]
          obtain ⟨l, hl, hlv⟩ := hw.atIdx
          simp only [boundValue, elementInt, hl, hlv, Option.bind_some]
          simpa [termValue_value] using hz
        | apart =>
          simp only [boundAtWritten, Option.map_eq_some_iff] at hbt
          obtain ⟨r', hr', rfl⟩ := hbt
          obtain ⟨w, st, hrp, he, hlsr, hlsEq, hcells⟩ := hrootA rfl
          obtain ⟨j0, hj0, hread0⟩ := parallelSlot_read hK hk.2.2.1 hk.2.2.2.2.2 hki hr'
          rw [IndexShift.eval_zero] at hj0; cases hj0
          obtain ⟨hlt, hpres, hhole⟩ := hread0 hrp he hlsr
          rw [hlsEq]
          simp only [termValue_value] at hz
          cases hli : ls_root[idx]? with
          | none => simp at hli; omega
          | some o =>
            cases o with
            | none => rw [hhole hli] at hz; simp [intValue] at hz
            | some l =>
              simp only [boundValue, elementInt, hli, hcells l (List.mem_of_getElem? hli),
                hpres l hli, Option.bind_some, hz]
      | project kd ep =>
        cases rootRole with
        | written =>
          simp only [boundAtWritten, Option.some.injEq] at hbt; subst hbt
          rw [hrootW rfl]
          obtain ⟨l, hl, hlv⟩ := hw.atIdx
          have hz' := hw.termValue_kept hh hρ hz
          simp only [boundValue, hl, hlv, Option.bind_some]
          simpa [termValue, termAt, Bool.false_eq_true, ite_false] using hz'
        | apart =>
          simp only [boundAtWritten, Option.map_eq_some_iff] at hbt
          obtain ⟨r', hr', rfl⟩ := hbt
          obtain ⟨w, st, hrp, he, hlsr, hlsEq, hcells⟩ := hrootA rfl
          obtain ⟨j0, hj0, hread0⟩ := parallelSlot_read hK hk.2.2.1 hk.2.2.2.2.2 hki hr'
          rw [IndexShift.eval_zero] at hj0; cases hj0
          obtain ⟨hlt, hpres, hhole⟩ := hread0 hrp he hlsr
          rw [hlsEq]
          have hz' := hw.termValue_kept hh hρ hz
          cases hli : ls_root[idx]? with
          | none => simp at hli; omega
          | some o =>
            cases o with
            | none =>
              rw [termValue_undef_none (hhole hli)] at hz; cases hz
            | some l =>
              simp only [boundValue, hli, hcells l (List.mem_of_getElem? hli), hpres l hli, Option.bind_some]
              simpa [termValue, termAt, Bool.false_eq_true, ite_false] using hz'
      | parallel s' p' sh kd ep =>
        simp only [boundAtWritten] at hbt
        cases hcls : classifyArrayPath isView k a s' p' with
        | none => simp [hcls] at hbt
        | some rrole =>
          cases rrole with
          | written =>
            simp only [hcls] at hbt
            by_cases hpp : (sh.isZero && presentPath k.links s' p' a) = true
            · simp only [hpp, ite_true, Option.some.injEq] at hbt; subst hbt
              obtain ⟨hsz, hpp⟩ := Bool.and_eq_true_iff.mp hpp
              have hzr : sh = .zero := by
                cases sh with | mk ts off =>
                  simp only [IndexShift.isZero, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hsz
                  cases hsz.1; cases hsz.2; rfl
              subst hzr
              obtain ⟨l, hl, hlv⟩ := hw.atIdx
              have hrp := presentPath_holds hk.2.2.1 hpp
              have hna : ∀ xs, ρ a ≠ .arr xs := fun xs heq => by rw [heq] at hsa; simp [Footprints.spineOf, Footprints.fieldsOf] at hsa
              obtain ⟨hrp', _⟩ := hw.readPath_kept hh (hρ s') hrp hna
              have hz' := hw.termValue_kept hh hρ hz
              simp only [boundValue, IndexShift.eval_zero, hrp', elementsOf_spine hsa, hw.newSpine, Option.bind_some,
                spineEntries, hl, hlv]
              simpa [termValue, termAt, Bool.false_eq_true, ite_false] using hz'
            · simp [hpp] at hbt
          | apart =>
            simp only [hcls] at hbt
            obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp hbt
            obtain ⟨j', u2, st2, ls2, hsh, hrp, he, hls2, hlt, hpres, hhole⟩ :=
              parallelSlotPresent_read hK hk.2.2.1 hk.2.2.2.2.2 hki hr'
            have hdisj := (classifyArrayPath_apart hcls).imp id (hisView s' p')
            have hna : ∀ xs, u2 ≠ .arr xs := fun xs heq => by subst heq; simp [elementsOf] at he
            obtain ⟨hrp', _⟩ := hw.readPath_kept hh (hρ s') hrp hna
            obtain ⟨hls2', hcells2, _⟩ := hw.apart_spine_kept hk hh hρ hsa hdisj hrp he hls2
            have hz' := hw.termValue_kept hh hρ hz
            have hsh' : sh.eval ε ρ h' idx = some j' :=
              shift_eval_kept (fun _ _ _ hzv => hw.termValue_kept hh hρ hzv) hsh
            simp only [boundValue, hsh', hrp', he, hls2']
            cases hli : ls2[j']? with
            | none => simp at hli; omega
            | some o =>
              cases o with
              | none =>
                rw [termValue_undef_none (hhole hli)] at hz; cases hz
              | some l =>
                simp only [hcells2 l (List.mem_of_getElem? hli), hpres l hli, Option.bind_some]
                simpa [termValue, termAt, Bool.false_eq_true, ite_false] using hz'

private theorem writtenBodyClause_holds {n : Nat} {W : WorldT n}
    {isView : Nat → List String → Bool}
    {vals : Nat → Option ValueSets.ValueSet} {K : Linear.Known Term}
    {k : Knowledge} {ρ : Env} {h h' : Heap}
    {a i v rootS target idx : Nat} {rootP : List String} {rootRole : WriteRole}
    {ls ls' ls_root ls_root' : List (Option Nat)}
    (hw : InBoundsWriteHeap W h h' target ls ls' idx (ρ v))
    (hisView : ∀ s' p', isView s' p' = true → (∀ b, ρ v ≠ .num b) ∧
      ∀ u st, readPath h (ρ s') p' = some u → RefsOk W u → elementsOf u = some st →
        ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf))))
    (hvals : ∀ s R, vals s = some R → R.mem (ρ s) = true)
    (hK : K.Holds (termValuation ε ρ h)) (hk : Holds k ε ρ h)
    (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hki : intValue (ρ i) = some (idx : Int))
    (hrootW : rootRole = .written → ls_root' = ls')
    (hrootA : rootRole = .apart → ∃ w st, readPath h (ρ rootS) rootP = some w ∧ elementsOf w = some st ∧
      h[st]?.bind spineEntries = some ls_root ∧ ls_root' = ls_root ∧
      (∀ l, some l ∈ ls_root → h'[l]? = h[l]?) ∧
      (∀ l u, some l ∈ ls_root → h[l]? = some u → RefsOk W u))
    (hrootRef : ∀ l u, ls_root[idx]? = some (some l) → h[l]? = some u → RefsOk W u)
    (hpar : ∀ m s' p' r', classifyArrayPath isView k a s' p' = some r' → m ≠ idx ∨ r' = .apart →
      ∀ u st ls2, readPath h (ρ s') p' = some u → elementsOf u = some st →
        h[st]?.bind spineEntries = some ls2 →
        ∃ ls2', readPath h' (ρ s') p' = some u ∧ h'[st]?.bind spineEntries = some ls2' ∧
          ls2'[m]? = ls2[m]? ∧ (∀ l, ls2[m]? = some (some l) → h'[l]? = h[l]?) ∧
          (∀ l u2, ls2[m]? = some (some l) → h[l]? = some u2 → RefsOk W u2)) :
    ∀ {B : BodyClause} {hasOld : Bool} {gs : List (Nat × GuardTag)},
      bodyClauseOtherOk isView k a rootRole true B = true →
      (hasOld = true → B.HoldsAt ε ρ h ls_root idx) →
      (∀ g ∈ gs, ¬ g.2.holds (ρ g.1)) →
      writtenBodyClause isView vals K k a i v rootS rootP rootRole hasOld gs B = true →
      B.HoldsAt ε ρ h' ls_root' idx
  | .clause c, hasOld, gs, hok, hold, hgs, hc => by
    simp only [writtenBodyClause, Bool.or_eq_true] at hc
    rcases hc with hskip | hc
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hskip
      obtain ⟨hho, hnr⟩ := hskip
      refine bodyClause_frame_idx (rootRole := rootRole) hw.toElementWriteHeap hk hh hρ hsa (fun _ => hw.lenEq)
        (fun hr => let ⟨_, _, _, _, _, hlsEq, hcells, _⟩ := hrootA hr; ⟨hlsEq, hcells⟩) ?_ ?_ hrootRef hpar hok (.inr hnr) (hold hho)
      · intro hcond; obtain ⟨_, _, _, _, _, hlsEq, _, _⟩ := hrootA (hcond.resolve_left (fun h => h rfl)); rw [hlsEq]
      · intro hcond l hl; obtain ⟨_, _, _, _, _, _, hcells, _⟩ := hrootA (hcond.resolve_left (fun h => h rfl))
        exact hcells l (List.mem_of_getElem? hl)
    · exact writtenLinearClause_holds hw hisView hK hk (atomsUnderGuards_holds hk hgs) hh hρ hsa hki hrootW
        (fun hr => let ⟨w, st, h1, h2, h3, h4, h5, _⟩ := hrootA hr; ⟨w, st, h1, h2, h3, h4, h5⟩) hc
  | .guarded target tag inner, hasOld, gs, hok, hold, hgs, hc => by
    simp only [writtenBodyClause, Bool.or_eq_true] at hc
    rcases hc with hskip | hc
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hskip
      obtain ⟨hho, hnr⟩ := hskip
      refine bodyClause_frame_idx (rootRole := rootRole) hw.toElementWriteHeap hk hh hρ hsa (fun _ => hw.lenEq)
        (fun hr => let ⟨_, _, _, _, _, hlsEq, hcells, _⟩ := hrootA hr; ⟨hlsEq, hcells⟩) ?_ ?_ hrootRef hpar hok (.inr hnr) (hold hho)
      · intro hcond; obtain ⟨_, _, _, _, _, hlsEq, _, _⟩ := hrootA (hcond.resolve_left (fun h => h rfl)); rw [hlsEq]
      · intro hcond l hl; obtain ⟨_, _, _, _, _, _, hcells, _⟩ := hrootA (hcond.resolve_left (fun h => h rfl))
        exact hcells l (List.mem_of_getElem? hl)
    · simp only [bodyClauseOtherOk, Bool.and_eq_true] at hok
      obtain ⟨htok, hiok⟩ := hok
      cases target with
        | self ep =>
          cases rootRole with
          | written =>
            simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true] at hc
            obtain ⟨rfl, hc⟩ := hc
            have hlsEq : ls_root' = ls' := hrootW rfl
            subst hlsEq
            obtain ⟨l, hl, hlv⟩ := hw.atIdx
            have hread : (ElemTarget.self []).read ε ρ h' ls_root' idx = some (ρ v) := by
              simp [ElemTarget.read, hl, hlv, readGuard]
            rcases hc with htag | hrec
            · split at htag
              · rename_i R hR
                exact .inl ⟨ρ v, hread, (onlyTag_mem htag (hvals v R hR))⟩
              · cases htag
            · by_cases htg : tag.holds (ρ v)
              · exact .inl ⟨ρ v, hread, htg⟩
              · refine .inr ⟨fun _ => ⟨ρ v, hread⟩, writtenBodyClause_holds hw hisView hvals hK hk hh hρ hsa hki
                  hrootW hrootA hrootRef hpar hiok (fun h => by cases h)
                  (fun g hg => by
                    rcases List.mem_cons.mp hg with rfl | hg
                    · exact htg
                    · exact hgs g hg) hrec⟩
          | apart =>
            obtain ⟨w_r, st_r, hrp_r, he_r, hls_r, hlsEq, hcells_r, hrefs_r⟩ := hrootA rfl
            cases hasOld with
            | true =>
              simp only [ite_true] at hc
              have hread' : ∀ w, (ElemTarget.self ep).read ε ρ h ls_root idx = some w →
                  ∃ w', (ElemTarget.self ep).read ε ρ h' ls_root' idx = some w' ∧
                  (w' = w ∨ (w = .arr ls ∧ w' = .arr ls')) := by
                intro w hread
                rw [hlsEq]
                simp only [ElemTarget.read] at hread ⊢
                split at hread
                · rename_i l hl
                  obtain ⟨u, hu, hrg⟩ := Option.bind_eq_some_iff.mp hread
                  rw [hcells_r l (List.mem_of_getElem? hl), hu]
                  exact hw.readGuard_kept hh (hrefs_r l u (List.mem_of_getElem? hl) hu) hrg
                · cases hread
              by_cases hyes : ∃ w, (ElemTarget.self ep).read ε ρ h ls_root idx = some w ∧ tag.holds w
              · obtain ⟨w, hread, htg⟩ := hyes
                obtain ⟨w', hw', hww⟩ := hread' w hread
                exact .inl ⟨w', hw', (guardTag_arr_iff hww).mp htg⟩
              · have hno : ∀ w, (ElemTarget.self ep).read ε ρ h ls_root idx = some w → ¬ tag.holds w :=
                  fun w hr htg => hyes ⟨w, hr, htg⟩
                obtain ⟨hp, hb⟩ := (hold rfl).resolve_left (fun ⟨w, hr, htg⟩ => hno w hr htg)
                refine .inr ⟨fun hne => ?_, writtenBodyClause_holds hw hisView hvals hK hk hh hρ hsa hki
                  hrootW hrootA hrootRef hpar hiok (fun _ => hb) ?_ hc⟩
                · obtain ⟨w, hr⟩ := hp hne
                  obtain ⟨w', hw', _⟩ := hread' w hr
                  exact ⟨w', hw'⟩
                intro g hg
                split at hg
                · rename_i r' hps
                  split at hg
                  · exact hgs g hg
                  · rename_i hund
                    rcases List.mem_cons.mp hg with rfl | hg
                    · obtain ⟨j0, hj0, hread0⟩ := parallelSlot_read hK hk.2.2.1 hk.2.2.2.2.2 hki hps
                      rw [IndexShift.eval_zero] at hj0; cases hj0
                      obtain ⟨hlt, hpres, hhole⟩ := hread0 hrp_r he_r hls_r
                      cases hli : ls_root[idx]? with
                      | none => simp at hli; omega
                      | some o =>
                        cases o with
                        | none => rw [hhole hli]; exact GuardTag.not_holds_undef (by simpa using hund)
                        | some l =>
                          exact hno (ρ r') (by simp [ElemTarget.read, hli, hpres l hli, readGuard])
                    · exact hgs g hg
                · exact hgs g hg
            | false =>
              simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, List.isEmpty_iff] at hc
              obtain ⟨rfl, hc⟩ := hc
              cases hps : parallelSlot K k.links k.indices rootS rootP i with
              | none => simp [hps] at hc
              | some r' =>
                rw [hps] at hc
                dsimp only at hc
                cases hvr : vals r' with
                | none => simp [hvr] at hc
                | some R' =>
                  rw [hvr] at hc
                  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hc
                  obtain ⟨hnu, hc⟩ := hc
                  obtain ⟨j0, hj0, hread0⟩ := parallelSlot_read hK hk.2.2.1 hk.2.2.2.2.2 hki hps
                  rw [IndexShift.eval_zero] at hj0; cases hj0
                  obtain ⟨hlt, hpres, hhole⟩ := hread0 hrp_r he_r hls_r
                  have hneUndef : ρ r' ≠ .undef := by
                    intro hu
                    have hm := hvals r' R' hvr
                    rw [hu] at hm
                    simp [ValueSets.ValueSet.mem, hnu] at hm
                  have hread' : (ElemTarget.self []).read ε ρ h' ls_root' idx = some (ρ r') := by
                    rw [hlsEq]
                    cases hli : ls_root[idx]? with
                    | none => simp at hli; omega
                    | some o =>
                      cases o with
                      | none => exact absurd (hhole hli) hneUndef
                      | some l =>
                        simp [ElemTarget.read, hli, hcells_r l (List.mem_of_getElem? hli), hpres l hli, readGuard]
                  rcases hc with htag | hrec
                  · exact .inl ⟨ρ r', hread', (onlyTag_mem htag (hvals r' R' hvr))⟩
                  · by_cases htg : tag.holds (ρ r')
                    · exact .inl ⟨ρ r', hread', htg⟩
                    · refine .inr ⟨fun _ => ⟨ρ r', hread'⟩, writtenBodyClause_holds hw hisView hvals hK hk hh hρ hsa hki
                        hrootW hrootA hrootRef hpar hiok (fun h => by cases h)
                        (fun g hg => by
                          rcases List.mem_cons.mp hg with rfl | hg
                          · exact htg
                          · exact hgs g hg) hrec⟩
        | parallel s' p' sh ep =>
          cases hcls : classifyArrayPath isView k a s' p' with
          | none => simp [hcls] at hc
          | some rrole =>
            simp only [hcls] at hc
            cases rrole with
            | written =>
              simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true] at hc
              obtain ⟨⟨⟨hsz, rfl⟩, hpp⟩, hc⟩ := hc
              have hzr : sh = .zero := by
                cases sh with | mk ts off =>
                  simp only [IndexShift.isZero, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hsz
                  cases hsz.1; cases hsz.2; rfl
              subst hzr
              obtain ⟨l, hl, hlv⟩ := hw.atIdx
              have hrp := presentPath_holds hk.2.2.1 hpp
              have hna : ∀ xs, ρ a ≠ .arr xs := fun xs heq => by rw [heq] at hsa; simp [Footprints.spineOf, Footprints.fieldsOf] at hsa
              obtain ⟨hrp', _⟩ := hw.readPath_kept hh (hρ s') hrp hna
              have hread' : (ElemTarget.parallel s' p' .zero []).read ε ρ h' ls_root' idx = some (ρ v) := by
                simp [ElemTarget.read, IndexShift.eval_zero, hrp', elementsOf_spine hsa, hw.newSpine, spineEntries, hl, hlv, readGuard]
              rcases hc with htag | hrec
              · split at htag
                · rename_i R hR
                  exact .inl ⟨ρ v, hread', (onlyTag_mem htag (hvals v R hR))⟩
                · cases htag
              · by_cases htg : tag.holds (ρ v)
                · exact .inl ⟨ρ v, hread', htg⟩
                · refine .inr ⟨fun _ => ⟨ρ v, hread'⟩, writtenBodyClause_holds hw hisView hvals hK hk hh hρ hsa hki
                    hrootW hrootA hrootRef hpar hiok (fun h => by cases h)
                    (fun g hg => by
                      rcases List.mem_cons.mp hg with rfl | hg
                      · exact htg
                      · exact hgs g hg) hrec⟩
            | apart =>
              cases hasOld with
              | true =>
                simp only [ite_true] at hc
                obtain ⟨w, hread, hor⟩ : ∃ w, (ElemTarget.parallel s' p' sh ep).read ε ρ h ls_root idx = some w ∧
                    (tag.holds w ∨ inner.HoldsAt ε ρ h ls_root idx) := by
                  rcases hold rfl with ⟨w, hr, hg⟩ | ⟨hp, hb⟩
                  · exact ⟨w, hr, .inl hg⟩
                  · obtain ⟨w, hr⟩ := hp rfl
                    exact ⟨w, hr, .inr hb⟩
                have hread_info : (∃ w', (ElemTarget.parallel s' p' sh ep).read ε ρ h' ls_root' idx = some w' ∧
                      (w' = w ∨ (w = .arr ls ∧ w' = .arr ls'))) ∧
                    (ep = [] → ∀ r', parallelSlot K k.links k.indices s' p' i sh = some r' → w = ρ r') := by
                  simp only [ElemTarget.read] at hread ⊢
                  cases hsh : sh.eval ε ρ h idx with
                  | none => simp [hsh] at hread
                  | some j' =>
                    simp only [hsh] at hread
                    have hsh' : sh.eval ε ρ h' idx = some j' :=
                      shift_eval_kept (fun _ _ _ hzv => hw.termValue_kept hh hρ hzv) hsh
                    rw [hsh']
                    cases hrp : readPath h (ρ s') p' with
                    | none => simp [hrp] at hread
                    | some u =>
                      cases he : elementsOf u with
                      | none => simp [hrp, he] at hread
                      | some st =>
                        cases hls2 : h[st]?.bind spineEntries with
                        | none => simp [hrp, he, hls2] at hread
                        | some ls2 =>
                          simp only [hrp, he, hls2] at hread
                          obtain ⟨ls2', hrp', hls2', hslot, hcell, href⟩ :=
                            hpar j' s' p' .apart hcls (.inr rfl) u st ls2 hrp he hls2
                          simp only [hrp', he, hls2', hslot]
                          split at hread
                          · rename_i l hl
                            obtain ⟨u2, hu2, hrg⟩ := Option.bind_eq_some_iff.mp hread
                            refine ⟨by rw [hcell l hl, hu2]; exact hw.readGuard_kept hh (href l u2 hl hu2) hrg, ?_⟩
                            intro hep r' hps
                            subst hep
                            simp only [readGuard, Option.some.injEq] at hrg; subst hrg
                            obtain ⟨j0, hj0, hread0⟩ := parallelSlot_read hK hk.2.2.1 hk.2.2.2.2.2 hki hps
                            rw [hsh] at hj0; cases hj0
                            obtain ⟨_, hpres, _⟩ := hread0 hrp he hls2
                            exact Option.some.inj (hu2.symm.trans (hpres l hl))
                          · cases hread
                obtain ⟨⟨w', hw', hww⟩, hpsEq⟩ := hread_info
                by_cases htg : tag.holds w
                · exact .inl ⟨w', hw', ((guardTag_arr_iff hww).mp htg)⟩
                · refine .inr ⟨fun _ => ⟨w', hw'⟩, writtenBodyClause_holds hw hisView hvals hK hk hh hρ hsa hki
                    hrootW hrootA hrootRef hpar hiok (fun _ => hor.resolve_left htg) ?_ hc⟩
                  intro g hg
                  split at hg
                  · rename_i r' hps
                    rcases List.mem_cons.mp hg with rfl | hg
                    · rw [← hpsEq rfl r' hps]; exact htg
                    · exact hgs g hg
                  · exact hgs g hg
              | false =>
                simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true] at hc
                obtain ⟨rfl, hc⟩ := hc
                rcases hc with hatTag | hc
                · obtain ⟨hsz, hatTag⟩ := hatTag
                  have hsh0 := IndexShift.eq_zero_of_isZero hsz
                  subst hsh0
                  have hAs : IndexHolds ε (k.indices ++ k.indices.flatMap (instantiateEveryAtK (Thunk.mk fun _ => K) k.links k.indices i)) ρ h :=
                    indexHolds_cat hk.2.2.2.2.2 fun c hc0 hcd => by
                      obtain ⟨a0, ha0, hcm⟩ := List.mem_flatMap.mp hc0
                      exact instantiateEveryAtK_holds (K := Thunk.mk fun _ => K) hK hk.2.2.1 hk.2.2.2.2.2 ha0 c hcm hcd
                  obtain ⟨v0, hv0, htg0⟩ := atIndexTag_read (ls0 := ls_root) hK hk.2.2.1 hAs hki hatTag
                  simp only [ElemTarget.read, IndexShift.eval_zero] at hv0
                  cases hrp : readPath h (ρ s') p' with
                  | none => simp [hrp] at hv0
                  | some u2 =>
                    simp only [hrp] at hv0
                    cases he : elementsOf u2 with
                    | none => simp [he] at hv0
                    | some st2 =>
                      simp only [he] at hv0
                      cases hls2 : h[st2]?.bind spineEntries with
                      | none => simp [hls2] at hv0
                      | some ls2 =>
                        simp only [hls2] at hv0
                        obtain ⟨ls2', hrp', hls2', hslot, hcell, _⟩ :=
                          hpar idx s' p' .apart hcls (.inr rfl) u2 st2 ls2 hrp he hls2
                        split at hv0
                        · rename_i l hl
                          obtain ⟨w0, hw0, hrg⟩ := Option.bind_eq_some_iff.mp hv0
                          simp only [readGuard, Option.some.injEq] at hrg; subst hrg
                          exact .inl ⟨w0, by simp [ElemTarget.read, IndexShift.eval_zero, hrp', he, hls2', hslot, hl, hcell l hl, hw0, readGuard], htg0⟩
                        · cases hv0
                · cases hps : parallelSlotPresent K k.links k.indices s' p' i sh with
                  | none => simp [hps] at hc
                  | some r' =>
                    rw [hps] at hc
                    dsimp only at hc
                    cases hvr : vals r' with
                    | none => simp [hvr] at hc
                    | some R' =>
                      rw [hvr] at hc
                      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hc
                      obtain ⟨hnu, hc⟩ := hc
                      obtain ⟨j', u2, st2, ls2, hsh, hrp, he, hls2, hlt, hpres, hhole⟩ :=
                        parallelSlotPresent_read hK hk.2.2.1 hk.2.2.2.2.2 hki hps
                      obtain ⟨ls2', hrp', hls2', hslot, hcell, _⟩ :=
                        hpar j' s' p' .apart hcls (.inr rfl) u2 st2 ls2 hrp he hls2
                      have hneUndef : ρ r' ≠ .undef := by
                        intro hu
                        have hm := hvals r' R' hvr
                        rw [hu] at hm
                        simp [ValueSets.ValueSet.mem, hnu] at hm
                      have hsh' : sh.eval ε ρ h' idx = some j' :=
                        shift_eval_kept (fun _ _ _ hzv => hw.termValue_kept hh hρ hzv) hsh
                      have hread' : (ElemTarget.parallel s' p' sh []).read ε ρ h' ls_root' idx = some (ρ r') := by
                        simp only [ElemTarget.read, hsh', hrp', he, hls2', hslot]
                        cases hli : ls2[j']? with
                        | none => simp at hli; omega
                        | some o =>
                          cases o with
                          | none => exact absurd (hhole hli) hneUndef
                          | some l => simp [hcell l hli, hpres l hli, readGuard]
                      rcases hc with htag | hrec
                      · exact .inl ⟨ρ r', hread', (onlyTag_mem htag (hvals r' R' hvr))⟩
                      · by_cases htg : tag.holds (ρ r')
                        · exact .inl ⟨ρ r', hread', htg⟩
                        · refine .inr ⟨fun _ => ⟨ρ r', hread'⟩, writtenBodyClause_holds hw hisView hvals hK hk hh hρ hsa hki
                            hrootW hrootA hrootRef hpar hiok (fun h => by cases h)
                            (fun g hg => by
                              rcases List.mem_cons.mp hg with rfl | hg
                              · exact htg
                              · exact hgs g hg) hrec⟩

  | .either A B, hasOld, gs, hok, hold, hgs, hc => by
    simp only [bodyClauseOtherOk, Bool.and_eq_true] at hok
    simp only [writtenBodyClause, Bool.or_eq_true] at hc
    rcases hc with (hskip | hA) | hB
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hskip
      obtain ⟨hho, hnr⟩ := hskip
      refine bodyClause_frame_idx (rootRole := rootRole) (inBounds := true) hw.toElementWriteHeap hk hh hρ hsa (fun _ => hw.lenEq)
        (fun hr => let ⟨_, _, _, _, _, hlsEq, hcells, _⟩ := hrootA hr; ⟨hlsEq, hcells⟩) ?_ ?_ hrootRef hpar (by simp [bodyClauseOtherOk, hok.1, hok.2]) (.inr hnr) (hold hho)
      · intro hcond; obtain ⟨_, _, _, _, _, hlsEq, _, _⟩ := hrootA (hcond.resolve_left (fun h => h rfl)); rw [hlsEq]
      · intro hcond l hl; obtain ⟨_, _, _, _, _, _, hcells, _⟩ := hrootA (hcond.resolve_left (fun h => h rfl))
        exact hcells l (List.mem_of_getElem? hl)
    · exact .inl (writtenBodyClause_holds hw hisView hvals hK hk hh hρ hsa hki hrootW hrootA hrootRef hpar
        hok.1 (fun h => by cases h) hgs hA)
    · exact .inr (writtenBodyClause_holds hw hisView hvals hK hk hh hρ hsa hki hrootW hrootA hrootRef hpar
        hok.2 (fun h => by cases h) hgs hB)

private theorem eval_form_append_local {V : Type} (v : V → Int) (F G : Linear.Form V) :
    Linear.Form.eval v (F ++ G) = Linear.Form.eval v F + Linear.Form.eval v G := by
  induction F with
  | nil => simp [Linear.Form.eval]
  | cons p t ih => simp only [List.cons_append, Linear.Form.eval, ih]; omega

private theorem eval_form_neg_local {V : Type} (v : V → Int) (F : Linear.Form V) :
    Linear.Form.eval v (F.map fun p => (p.1, -p.2)) = -(Linear.Form.eval v F) := by
  induction F with
  | nil => simp [Linear.Form.eval]
  | cons p t ih =>
    simp only [List.map_cons, Linear.Form.eval, ih]
    have : -p.2 * v p.1 = -(p.2 * v p.1) := Int.neg_mul p.2 (v p.1)
    omega

private theorem addShift_eval {ρ : Env} {h : Heap} {a b : IndexShift} {q : Nat}
    (ha : a.eval ε ρ h 0 = some q) :
    (addShift a b).eval ε ρ h 0 = b.eval ε ρ h q := by
  simp only [IndexShift.eval] at ha
  split at ha
  · rename_i haDef
    split at ha
    · rename_i haPos
      simp only [Option.some.injEq] at ha
      have hq : (q : Int) = Linear.Form.eval (termValuation ε ρ h) a.terms + a.offset := by
        rw [← ha]; omega
      simp only [IndexShift.eval, addShift, List.all_append, haDef, Bool.true_and, eval_form_append_local]
      by_cases hbDef : (b.terms.all fun p => (termValue ε ρ h p.1).isSome) = true
      · simp only [hbDef, ↓reduceIte]
        have hsum : ((0 : Nat) : Int) + (Linear.Form.eval (termValuation ε ρ h) a.terms +
            Linear.Form.eval (termValuation ε ρ h) b.terms) + (a.offset + b.offset) =
            (q : Int) + Linear.Form.eval (termValuation ε ρ h) b.terms + b.offset := by omega
        rw [hsum]
      · simp only [hbDef, Bool.false_eq_true, ↓reduceIte]
    · cases ha
  · cases ha

private theorem bodyDischargedByTag_holds {n : Nat} {W : WorldT n}
    {isView : Nat → List String → Bool} {k : Knowledge} {ρ : Env} {h h' : Heap}
    {a v target idx : Nat} {ls ls' ls_root : List (Option Nat)}
    {tag : GuardTag}
    (hw : InBoundsWriteHeap W h h' target ls ls' idx (ρ v))
    (hk : Holds k ε ρ h) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hrootCells : ∀ l, some l ∈ ls_root → h'[l]? = h[l]?)
    (hrootRefs : ∀ l u, some l ∈ ls_root → h[l]? = some u → RefsOk W u)
    (hpar : ∀ (m : Nat) s' p' r', classifyArrayPath isView k a s' p' = some r' → r' = .apart →
      ∀ u st ls2, readPath h (ρ s') p' = some u → elementsOf u = some st →
        h[st]?.bind spineEntries = some ls2 →
        ∃ ls2', readPath h' (ρ s') p' = some u ∧ h'[st]?.bind spineEntries = some ls2' ∧
          ls2'[m]? = ls2[m]? ∧ (∀ l, ls2[m]? = some (some l) → h'[l]? = h[l]?) ∧
          (∀ l u2, ls2[m]? = some (some l) → h[l]? = some u2 → RefsOk W u2))
    (htag : tag.holds (ρ v)) :
    ∀ {B : BodyClause}, bodyDischargedByTag isView k a .apart tag B = true →
      B.HoldsAt ε ρ h ls_root idx → B.HoldsAt ε ρ h' ls_root idx
  | .clause _, hd, _ => by simp [bodyDischargedByTag] at hd
  | .guarded target t inner, hd, hold => by
    simp only [bodyDischargedByTag] at hd
    cases target with
    | self ep =>
      simp only [beq_self_eq_true, Bool.true_and] at hd
      have hread' : ∀ w, (ElemTarget.self ep).read ε ρ h ls_root idx = some w →
          ∃ w', (ElemTarget.self ep).read ε ρ h' ls_root idx = some w' ∧
            (w' = w ∨ (w = .arr ls ∧ w' = .arr ls')) := by
        intro w hread
        simp only [ElemTarget.read] at hread ⊢
        split at hread
        · rename_i l hl
          obtain ⟨u, hu, hrg⟩ := Option.bind_eq_some_iff.mp hread
          rw [hrootCells l (List.mem_of_getElem? hl), hu]
          exact hw.readGuard_kept hh (hrootRefs l u (List.mem_of_getElem? hl) hu) hrg
        · cases hread
      rcases hold with ⟨w, hr, hg⟩ | ⟨hp, hb⟩
      · obtain ⟨w', hw', hww⟩ := hread' w hr
        exact .inl ⟨w', hw', (guardTag_arr_iff hww).mp hg⟩
      · refine .inr ⟨fun hne => ?_, bodyDischargedByTag_holds hw hk hh hρ hsa hrootCells hrootRefs hpar htag hd hb⟩
        obtain ⟨w, hr⟩ := hp hne
        obtain ⟨w', hw', _⟩ := hread' w hr
        exact ⟨w', hw'⟩
    | parallel s' p' sh ep =>
      dsimp only at hd
      cases hcls : classifyArrayPath isView k a s' p' with
      | none => rw [hcls] at hd; cases hd
      | some rrole =>
        rw [hcls] at hd
        cases rrole with
        | written =>
          simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hd
          obtain ⟨⟨⟨hsz, rfl⟩, hpp⟩, rfl⟩ := hd
          have hzr : sh = .zero := by
            cases sh with | mk ts off =>
              simp only [IndexShift.isZero, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hsz
              cases hsz.1; cases hsz.2; rfl
          subst hzr
          obtain ⟨l, hl, hlv⟩ := hw.atIdx
          have hrp := presentPath_holds hk.2.2.1 hpp
          have hna : ∀ xs, ρ a ≠ .arr xs := fun xs heq => by rw [heq] at hsa; simp [Footprints.spineOf, Footprints.fieldsOf] at hsa
          obtain ⟨hrp', _⟩ := hw.readPath_kept hh (hρ s') hrp hna
          exact .inl ⟨ρ v, by simp [ElemTarget.read, IndexShift.eval_zero, hrp', elementsOf_spine hsa,
            hw.newSpine, spineEntries, hl, hlv, readGuard], htag⟩
        | apart =>
          have hread' : ∀ w, (ElemTarget.parallel s' p' sh ep).read ε ρ h ls_root idx = some w →
              ∃ w', (ElemTarget.parallel s' p' sh ep).read ε ρ h' ls_root idx = some w' ∧
                (w' = w ∨ (w = .arr ls ∧ w' = .arr ls')) := by
            intro w hread
            simp only [ElemTarget.read] at hread ⊢
            cases hsh : sh.eval ε ρ h idx with
            | none => simp [hsh] at hread
            | some j' =>
              simp only [hsh] at hread
              rw [shift_eval_kept (fun _ _ _ hzv => hw.termValue_kept hh hρ hzv) hsh]
              cases hrp : readPath h (ρ s') p' with
              | none => simp [hrp] at hread
              | some u =>
                cases he : elementsOf u with
                | none => simp [hrp, he] at hread
                | some st =>
                  cases hls2 : h[st]?.bind spineEntries with
                  | none => simp [hrp, he, hls2] at hread
                  | some ls2 =>
                    simp only [hrp, he, hls2] at hread
                    obtain ⟨ls2', hrp', hls2', hslot, hcell, href⟩ :=
                      hpar j' s' p' .apart hcls rfl u st ls2 hrp he hls2
                    simp only [hrp', he, hls2', hslot]
                    split at hread
                    · rename_i l hl
                      obtain ⟨u2, hu2, hrg⟩ := Option.bind_eq_some_iff.mp hread
                      rw [hcell l hl, hu2]
                      exact hw.readGuard_kept hh (href l u2 hl hu2) hrg
                    · cases hread
          rcases hold with ⟨w, hr, hg⟩ | ⟨hp, hb⟩
          · obtain ⟨w', hw', hww⟩ := hread' w hr
            exact .inl ⟨w', hw', (guardTag_arr_iff hww).mp hg⟩
          · refine .inr ⟨fun hne => ?_, bodyDischargedByTag_holds hw hk hh hρ hsa hrootCells hrootRefs hpar htag hd hb⟩
            obtain ⟨w, hr⟩ := hp hne
            obtain ⟨w', hw', _⟩ := hread' w hr
            exact ⟨w', hw'⟩
  | .either A B, hd, hold => by
    simp only [bodyDischargedByTag, Bool.and_eq_true] at hd
    exact hold.imp (bodyDischargedByTag_holds hw hk hh hρ hsa hrootCells hrootRefs hpar htag hd.1)
      (bodyDischargedByTag_holds hw hk hh hρ hsa hrootCells hrootRefs hpar htag hd.2)

private theorem copyTransferBody_holds {n : Nat} {W : WorldT n}
    {isView : Nat → List String → Bool} {vals : Nat → Option ValueSets.ValueSet} {K : Linear.Known Term}
    {k : Knowledge} {ρ : Env} {h h' : Heap}
    {a i v rootS target idx : Nat} {rootP : List String} {rootRole : WriteRole}
    {ls ls' ls_root : List (Option Nat)}
    (hw : InBoundsWriteHeap W h h' target ls ls' idx (ρ v))
    (hvals : ∀ s R, vals s = some R → R.mem (ρ s) = true)
    (hK : K.Holds (termValuation ε ρ h)) (hk : Holds k ε ρ h)
    (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hki : intValue (ρ i) = some (idx : Int))
    (hrootA : rootRole = .apart → ∃ w st, readPath h (ρ rootS) rootP = some w ∧ elementsOf w = some st ∧
      h[st]?.bind spineEntries = some ls_root ∧ h'[st]?.bind spineEntries = some ls_root ∧
      (∀ l, some l ∈ ls_root → h'[l]? = h[l]?) ∧
      (∀ l u, some l ∈ ls_root → h[l]? = some u → RefsOk W u))
    (hpar : ∀ (m : Nat) s' p' r', classifyArrayPath isView k a s' p' = some r' → r' = .apart →
      ∀ u st ls2, readPath h (ρ s') p' = some u → elementsOf u = some st →
        h[st]?.bind spineEntries = some ls2 →
        ∃ ls2', readPath h' (ρ s') p' = some u ∧ h'[st]?.bind spineEntries = some ls2' ∧
          ls2'[m]? = ls2[m]? ∧ (∀ l, ls2[m]? = some (some l) → h'[l]? = h[l]?) ∧
          (∀ l u2, ls2[m]? = some (some l) → h[l]? = some u2 → RefsOk W u2))
    {B_tgt : BodyClause}
    (hold : B_tgt.HoldsAt ε ρ h ls_root idx)
    (hct : copyTransferBody isView vals K k a i v rootS rootP rootRole B_tgt = true) :
    B_tgt.HoldsAt ε ρ h' ls_root idx := by
  unfold copyTransferBody at hct
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hct
  obtain ⟨⟨rfl, hvalV⟩, ⟨gtag, srcArr, srcSh⟩, hmemW, hdisch, atom, hatom, hcond, hev⟩ := hct
  obtain ⟨w_r, st_r, hrp_r, he_r, hls_r, hls_r', hcells_r, hrefs_r⟩ := hrootA rfl
  have hvNotUndef : ρ v ≠ .undef := by
    cases hR : vals v with
    | none => rw [hR] at hvalV; cases hvalV
    | some R =>
      rw [hR] at hvalV
      have hnu : R.undef = false := by simpa using hvalV
      intro hu
      have hm := hvals v R hR
      rw [hu] at hm
      simp [ValueSets.ValueSet.mem, hnu] at hm
  -- Extract the element witness from `copyElemWitnesses k v`.
  have hwit : (match gtag with | none => False | some tag => tag.holds (ρ v)) ∨
      (IndexFact.element v srcArr srcSh).HoldsAt ε ρ h := by
    simp only [copyElemWitnesses, List.mem_filterMap] at hmemW
    obtain ⟨wa, hwa, hfm⟩ := hmemW
    split at hfm
    · cases hfm
    rename_i hwnone
    have hwn : wa.cond = none := by cases hwc : wa.cond <;> simp_all
    have hwaH := hk.2.2.2.2.2 wa hwa (fun b hb => by rw [hwn] at hb; cases hb)
    cases hwf : wa.fact with
    | element v' sa ss =>
      rw [hwf] at hfm hwaH
      dsimp only at hfm
      split at hfm
      · rename_i hal
        simp only [Option.some.injEq, Prod.mk.injEq] at hfm
        obtain ⟨rfl, rfl, rfl⟩ := hfm
        have hveq : ρ v' = ρ v := HeapLinks.aliases_eq hk.2.2.1 (List.contains_iff_mem.mp hal)
        obtain ⟨st0, ls0, j0, he0, hls0, hj0, hlt0, hpres0, hhole0⟩ := hwaH
        exact .inr ⟨st0, ls0, j0, he0, hls0, hj0, hlt0, fun l hl => by rw [← hveq]; exact hpres0 l hl,
          fun hho => by rw [← hveq]; exact hhole0 hho⟩
      · cases hfm
    | guarded g gp tag inner =>
      rw [hwf] at hfm hwaH
      cases gp with
      | cons _ _ => simp at hfm
      | nil =>
        cases hinf : inner with
        | element v' sa ss =>
          rw [hinf] at hfm hwaH
          dsimp only at hfm
          split at hfm
          · rename_i hal
            simp only [Option.some.injEq, Prod.mk.injEq] at hfm
            obtain ⟨rfl, rfl, rfl⟩ := hfm
            obtain ⟨halg, halv⟩ := Bool.and_eq_true_iff.mp hal
            have hgeq : ρ g = ρ v := HeapLinks.aliases_eq hk.2.2.1 (List.contains_iff_mem.mp halg)
            have hveq : ρ v' = ρ v := HeapLinks.aliases_eq hk.2.2.1 (List.contains_iff_mem.mp halv)
            obtain ⟨w0, hw0, hor⟩ := hwaH
            simp only [readGuard, Option.some.injEq] at hw0; subst hw0
            rcases hor with htg | hel
            · exact .inl (hgeq ▸ htg)
            · obtain ⟨st0, ls0, j0, he0, hls0, hj0, hlt0, hpres0, hhole0⟩ := hel
              exact .inr ⟨st0, ls0, j0, he0, hls0, hj0, hlt0, fun l hl => by rw [← hveq]; exact hpres0 l hl,
                fun hho => by rw [← hveq]; exact hhole0 hho⟩
          · cases hfm
        | _ => rw [hinf] at hfm; simp at hfm
    | _ => rw [hwf] at hfm; simp at hfm
  rcases hwit with htg | hel
  · cases gtag with
    | none => exact htg.elim
    | some tag =>
      exact bodyDischargedByTag_holds hw hk hh hρ hsa hcells_r hrefs_r hpar htg hdisch hold
  · -- `hel : (IndexFact.element v srcArr srcSh).HoldsAt ε ρ h`
    obtain ⟨st_src, ls_src, j_src, he_src, hls_src, hj_src, hlt_src, hpres_src, hhole_src⟩ := hel
    have hsrcCell : ∃ l_src, ls_src[j_src]? = some (some l_src) ∧ h[l_src]? = some (ρ v) := by
      cases hlj : ls_src[j_src]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hlj) (by omega)
      | some o =>
        cases o with
        | none => exact absurd (hhole_src hlj) hvNotUndef
        | some l_src => exact ⟨l_src, rfl, hpres_src l_src hlj⟩
    have hex : ∀ t, (t == .value i || srcSh.terms.any (·.1 == t)) = true → (termValue ε ρ h t).isSome = true := by
      intro t ht
      rcases Bool.or_eq_true_iff.mp ht with hti | hts
      · rw [beq_iff_eq.mp hti]; simp [termValue_value, hki]
      · obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp hts
        rw [← beq_iff_eq.mp hpt]
        simp only [IndexShift.eval] at hj_src
        split at hj_src
        · rename_i hall; exact List.all_eq_true.mp hall p hp
        · cases hj_src
    have hcondN : atom.cond = none := by cases hac : atom.cond <;> simp_all
    have hatomH := hk.2.2.2.2.2 atom hatom (fun b hb => by rw [hcondN] at hb; cases hb)
    cases haf : atom.fact <;> simp only [haf] at hev hatomH <;> try cases hev
    rename_i srcS srcP srcStart srcStop srcBody
    obtain ⟨w_s, st_s, ls_s, m_s, n_s, hrp_s, he_s, hls_s, hstart_s, hstop_s, hall_s⟩ := hatomH
    simp only [List.any_eq_true, Bool.and_eq_true] at hev
    obtain ⟨qSh, hqMem, ⟨hqGe, hqLt⟩, B_src, hBsrc, hmatch⟩ := hev
    have hqEval : ∃ q : Nat, qSh.eval ε ρ h 0 = some q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hqMem
      rcases hqMem with rfl | rfl
      · exact ⟨j_src, hj_src⟩
      · exact ⟨idx, by simp [IndexShift.eval_ofSlot, hki]⟩
    obtain ⟨q, hq⟩ := hqEval
    have hqEq := IndexShift.eval_eq hq
    have hloF := IndexBound.eval_form hstart_s
    have hhiF := IndexBound.eval_form hstop_s
    have fGe := Linear.Known.entails_sound hK hqGe
    have fLt := Linear.Known.entails_sound hK hqLt
    simp only [Linear.Fact.Holds, eval_form_append_local, eval_form_neg_local] at fGe fLt
    have hqLo : m_s ≤ (q : Int) := by omega
    have hqBound : (q : Int) < n_s := by omega
    have hSrcHolds : B_src.HoldsAt ε ρ h ls_s q := hall_s q hqLo hqBound B_src hBsrc
    -- Core read-equivalence lemma for `copyReadMatches`:
    -- any read of `(s1, p1)` at `idx1` in `h` yields a value `u1` with `RefsOk W u1`
    -- such that `(s2, p2)` at `idx2` in `h'` yields the same `u1`!
    have hvalEq : ∀ {s1 p1 idx1 ep1 s2 p2 idx2 ep2},
        copyReadMatches isView K k (fun t => t == .value i || srcSh.terms.any (·.1 == t))
          a i srcArr srcSh s1 p1 idx1 ep1 s2 p2 idx2 ep2 = true →
        ep1 = ep2 ∧
        (∀ m1 a1 st1 ls1 l1 u1,
          idx1.eval ε ρ h 0 = some m1 →
          readPath h (ρ s1) p1 = some a1 → elementsOf a1 = some st1 →
          h[st1]?.bind spineEntries = some ls1 → ls1[m1]? = some (some l1) → h[l1]? = some u1 →
          ∃ m2 a2 st2 ls2 l2,
            idx2.eval ε ρ h' 0 = some m2 ∧
            readPath h' (ρ s2) p2 = some a2 ∧ elementsOf a2 = some st2 ∧
            h'[st2]?.bind spineEntries = some ls2 ∧ ls2[m2]? = some (some l2) ∧
            h'[l2]? = some u1 ∧ RefsOk W u1) := by
      intro s1 p1 idx1 ep1 s2 p2 idx2 ep2 hm
      simp only [copyReadMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, hsame | hcopy⟩ := hm
      · refine ⟨rfl, fun m1 a1 st1 ls1 l1 u1 hm1 hrp1 he1 hls1 hl1 hu1 => ?_⟩
        obtain ⟨⟨⟨hcls1, hcls2⟩, hsite⟩, heqIdx⟩ := hsame
        have hm2 : idx2.eval ε ρ h 0 = some m1 := by
          rw [← shiftEqWith_eval hK hk.2.2.2.2.2 hex heqIdx (i := 0)]; exact hm1
        have hm2' : idx2.eval ε ρ h' 0 = some m1 :=
          shift_eval_kept (fun _ _ _ hzv => hw.termValue_kept hh hρ hzv) hm2
        have hrp2 : readPath h (ρ s2) p2 = some a1 := by
          rw [← Footprints.sameSite_read hk.2.2.1 hsite]; exact hrp1
        obtain ⟨ls2', hrp2', hls2', hslot, hcell, href⟩ :=
          hpar m1 s2 p2 .apart hcls2 rfl a1 st1 ls1 hrp2 he1 hls1
        exact ⟨m1, a1, st1, ls2', l1, hm2', hrp2', he1, hls2', hslot.trans hl1,
          (hcell l1 hl1).trans hu1, href l1 u1 hl1 hu1⟩
      · refine ⟨rfl, fun m1 a1 st1 ls1 l1 u1 hm1 hrp1 he1 hls1 hl1 hu1 => ?_⟩
        obtain ⟨⟨⟨⟨hpp1, heq1⟩, hcls2⟩, hpp2⟩, heq2⟩ := hcopy
        have hsrcEq : a1 = ρ srcArr := by
          rw [presentPath_holds hk.2.2.1 hpp1] at hrp1; cases hrp1; rfl
        subst hsrcEq
        rw [he_src] at he1; cases he1
        rw [hls_src] at hls1; cases hls1
        have hm1_eq : m1 = j_src := by
          have := shiftEqWith_eval hK hk.2.2.2.2.2 hex heq1 (i := 0)
          rw [hm1, hj_src] at this; cases this; rfl
        subst hm1_eq
        have hu1_eq : u1 = ρ v := Option.some.inj (hu1.symm.trans (hpres_src l1 hl1))
        subst hu1_eq
        have hm2 : idx2.eval ε ρ h 0 = some idx := by
          rw [shiftEqWith_eval hK hk.2.2.2.2.2 hex heq2 (i := 0)]
          simp [IndexShift.eval_ofSlot, hki]
        have hm2' : idx2.eval ε ρ h' 0 = some idx :=
          shift_eval_kept (fun _ _ _ hzv => hw.termValue_kept hh hρ hzv) hm2
        have hrp2 := presentPath_holds hk.2.2.1 hpp2
        have hna : ∀ xs, ρ a ≠ .arr xs := fun xs heq => by rw [heq] at hsa; simp [Footprints.spineOf, Footprints.fieldsOf] at hsa
        obtain ⟨hrp2', _⟩ := hw.readPath_kept hh (hρ s2) hrp2 hna
        obtain ⟨l2, hl2, hlv2⟩ := hw.atIdx
        exact ⟨idx, ρ a, target, ls', l2, hm2', hrp2', elementsOf_spine hsa,
          by simp [hw.newSpine, spineEntries], hl2, hlv2, hρ v⟩
    -- Unify reading a target/bound on root vs parallel.
    have hreadSite_src : ∀ (s1 : Nat) (p1 : List String) (idx1 : IndexShift) (ep1 : List String)
        (s2 : Nat) (p2 : List String) (idx2 : IndexShift) (ep2 : List String),
        copyReadMatches isView K k (fun t => t == .value i || srcSh.terms.any (·.1 == t))
          a i srcArr srcSh s1 p1 idx1 ep1 s2 p2 idx2 ep2 = true →
        ∀ (kd : Term.Kind) (z : Int) (m1 : Nat) (a1 : Val) (st1 : Nat) (ls1 : List (Option Nat)) (l1 : Nat) (u1 : Val),
          idx1.eval ε ρ h 0 = some m1 →
          readPath h (ρ s1) p1 = some a1 → elementsOf a1 = some st1 →
          h[st1]?.bind spineEntries = some ls1 → ls1[m1]? = some (some l1) → h[l1]? = some u1 →
          termValue ε (fun _ => u1) h (Term.now kd 0 ep1) = some z →
          ∃ m2 a2 st2 ls2 l2 u2,
            idx2.eval ε ρ h' 0 = some m2 ∧
            readPath h' (ρ s2) p2 = some a2 ∧ elementsOf a2 = some st2 ∧
            h'[st2]?.bind spineEntries = some ls2 ∧ ls2[m2]? = some (some l2) ∧
            h'[l2]? = some u2 ∧ termValue ε (fun _ => u2) h' (Term.now kd 0 ep2) = some z := by
      intro s1 p1 idx1 ep1 s2 p2 idx2 ep2 hm kd z m1 a1 st1 ls1 l1 u1 hm1 hrp1 he1 hls1 hl1 hu1 htz
      obtain ⟨rfl, hstep⟩ := hvalEq hm
      obtain ⟨m2, a2, st2, ls2, l2, hm2', hrp2', he2, hls2', hl2, hu2, href1⟩ :=
        hstep m1 a1 st1 ls1 l1 u1 hm1 hrp1 he1 hls1 hl1 hu1
      exact ⟨m2, a2, st2, ls2, l2, u1, hm2', hrp2', he2, hls2', hl2, hu2,
        hw.termValue_kept hh (fun _ => href1) htz⟩
    have hcopiedPresent : ∀ {s1 p1 idx1 ep1 s2 p2 idx2 ep2},
        copyReadIsCopied isView K k (fun t => t == .value i || srcSh.terms.any (·.1 == t))
          a i srcArr srcSh s1 p1 idx1 ep1 s2 p2 idx2 ep2 = true →
        ep2 = [] →
        ∃ m2 a2 st2 ls2 l2,
          idx2.eval ε ρ h' 0 = some m2 ∧
          readPath h' (ρ s2) p2 = some a2 ∧ elementsOf a2 = some st2 ∧
          h'[st2]?.bind spineEntries = some ls2 ∧ ls2[m2]? = some (some l2) ∧
          h'[l2]? = some (ρ v) := by
      intro s1 p1 idx1 ep1 s2 p2 idx2 ep2 hc hep2
      simp only [copyReadIsCopied, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, hpp2⟩, heq2⟩ := hc
      have hm2 : idx2.eval ε ρ h 0 = some idx := by
        rw [shiftEqWith_eval hK hk.2.2.2.2.2 hex heq2 (i := 0)]
        simp [IndexShift.eval_ofSlot, hki]
      have hm2' : idx2.eval ε ρ h' 0 = some idx :=
        shift_eval_kept (fun _ _ _ hzv => hw.termValue_kept hh hρ hzv) hm2
      have hrp2 := presentPath_holds hk.2.2.1 hpp2
      have hna : ∀ xs, ρ a ≠ .arr xs := fun xs heq => by rw [heq] at hsa; simp [Footprints.spineOf, Footprints.fieldsOf] at hsa
      obtain ⟨hrp2', _⟩ := hw.readPath_kept hh (hρ s2) hrp2 hna
      obtain ⟨l2, hl2, hlv2⟩ := hw.atIdx
      exact ⟨idx, ρ a, target, ls', l2, hm2', hrp2', elementsOf_spine hsa,
        by simp [hw.newSpine, spineEntries], hl2, hlv2⟩
    have hidxOfSlot : (IndexShift.ofSlot i).eval ε ρ h' 0 = some idx := by
      simp [IndexShift.eval_ofSlot, hki]
    have hrootRead' : readPath h' (ρ rootS) rootP = some w_r :=
      (hw.readPath_kept hh (hρ rootS) hrp_r (fun xs heq => by subst heq; simp [elementsOf] at he_r)).1
    let extraDef : Term → Bool := fun t => t == .value i || srcSh.terms.any (·.1 == t)
    have htargetStep : ∀ (t1 t2 : ElemTarget),
        copyMatchTarget isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP t1 t2 = true →
        (∀ w1, t1.read ε ρ h ls_s q = some w1 →
          ∃ w2, t2.read ε ρ h' ls_root idx = some w2 ∧ (w2 = w1 ∨ (w1 = .arr ls ∧ w2 = .arr ls'))) ∧
        (t2.ownElement = false → (t1.ownElement = false → ∃ w1, t1.read ε ρ h ls_s q = some w1) →
          ∃ w2, t2.read ε ρ h' ls_root idx = some w2) := by
      intro t1 t2 hmt
      simp only [copyMatchTarget, Bool.and_eq_true] at hmt
      obtain ⟨hrm, hown⟩ := hmt
      have hfwd : ∀ w1, t1.read ε ρ h ls_s q = some w1 →
          ∃ w2, t2.read ε ρ h' ls_root idx = some w2 ∧ (w2 = w1 ∨ (w1 = .arr ls ∧ w2 = .arr ls')) := by
        intro w1 hw1
        have hsrcRead : ∃ m1 a1 st1 ls1 l1 u1,
            (targetSite srcS srcP qSh t1).2.2.1.eval ε ρ h 0 = some m1 ∧
            readPath h (ρ (targetSite srcS srcP qSh t1).1) (targetSite srcS srcP qSh t1).2.1 = some a1 ∧
            elementsOf a1 = some st1 ∧ h[st1]?.bind spineEntries = some ls1 ∧
            ls1[m1]? = some (some l1) ∧ h[l1]? = some u1 ∧
            readGuard h u1 (targetSite srcS srcP qSh t1).2.2.2 = some w1 := by
          cases t1 with
          | self ep1 =>
            simp only [ElemTarget.read] at hw1
            split at hw1
            · rename_i l1 hl1
              obtain ⟨u1, hu1, hrg1⟩ := Option.bind_eq_some_iff.mp hw1
              exact ⟨q, w_s, st_s, ls_s, l1, u1, hq, hrp_s, he_s, hls_s, hl1, hu1, hrg1⟩
            · cases hw1
          | parallel s1 p1 sh1 ep1 =>
            simp only [ElemTarget.read] at hw1
            cases hsh1 : sh1.eval ε ρ h q with
            | none => simp [hsh1] at hw1
            | some m1 =>
              simp only [hsh1] at hw1
              cases hrp1 : readPath h (ρ s1) p1 with
              | none => simp [hrp1] at hw1
              | some a1 =>
                simp only [hrp1] at hw1
                cases he1 : elementsOf a1 with
                | none => simp [he1] at hw1
                | some st1 =>
                  simp only [he1] at hw1
                  cases hls1 : h[st1]?.bind spineEntries with
                  | none => simp [hls1] at hw1
                  | some ls1 =>
                    simp only [hls1] at hw1
                    split at hw1
                    · rename_i l1 hl1
                      obtain ⟨u1, hu1, hrg1⟩ := Option.bind_eq_some_iff.mp hw1
                      exact ⟨m1, a1, st1, ls1, l1, u1, by simp only [targetSite]; rw [addShift_eval hq]; exact hsh1,
                        hrp1, he1, hls1, hl1, hu1, hrg1⟩
                    · cases hw1
        obtain ⟨m1, a1, st1, ls1, l1, u1, hm1, hrp1, he1, hls1, hl1, hu1, hrg1⟩ := hsrcRead
        obtain ⟨hepEq, hstep⟩ := hvalEq hrm
        obtain ⟨m2, a2, st2, ls2, l2, hm2', hrp2', he2, hls2', hl2, hu2, href1⟩ :=
          hstep m1 a1 st1 ls1 l1 u1 hm1 hrp1 he1 hls1 hl1 hu1
        obtain ⟨w2, hrg2, hww⟩ := hw.readGuard_kept hh href1 (hepEq ▸ hrg1)
        refine ⟨w2, ?_, hww⟩
        cases t2 with
        | self ep2 =>
          simp only [targetSite] at hm2' hrp2' hrg2
          rw [hidxOfSlot] at hm2'; cases hm2'
          rw [hrootRead'] at hrp2'; cases hrp2'
          rw [he_r] at he2; cases he2
          rw [hls_r'] at hls2'; cases hls2'
          simp [ElemTarget.read, hl2, hu2, hrg2]
        | parallel s2 p2 sh2 ep2 =>
          simp only [targetSite] at hm2' hrp2' hrg2
          rw [addShift_eval hidxOfSlot] at hm2'
          simp [ElemTarget.read, hm2', hrp2', he2, hls2', hl2, hu2, hrg2]
      refine ⟨hfwd, fun hne2 hpre1 => ?_⟩
      simp only [hne2, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hown
      rcases hown with hne1 | ⟨hep2, hcop⟩
      · obtain ⟨w1, hw1⟩ := hpre1 hne1
        obtain ⟨w2, hw2, _⟩ := hfwd w1 hw1
        exact ⟨w2, hw2⟩
      · have hep2' : (targetSite rootS rootP (.ofSlot i) t2).2.2.2 = [] := List.isEmpty_iff.mp hep2
        obtain ⟨m2, a2, st2, ls2, l2, hm2', hrp2', he2, hls2', hl2, hu2⟩ := hcopiedPresent hcop hep2'
        cases t2 with
        | self ep2 =>
          simp only [targetSite] at hep2'
          subst hep2'
          simp [ElemTarget.ownElement] at hne2
        | parallel s2 p2 sh2 ep2 =>
          simp only [targetSite] at hm2' hrp2' hep2'
          subst hep2'
          rw [addShift_eval hidxOfSlot] at hm2'
          exact ⟨ρ v, by simp [ElemTarget.read, hm2', hrp2', he2, hls2', hl2, hu2, readGuard]⟩
    have hboundStep : ∀ (b1 b2 : Bound) (z : Int),
        copyMatchBound isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP b1 b2 = true →
        boundValue ε ρ h ls_s q b1 = some z →
        boundValue ε ρ h' ls_root idx b2 = some z := by
      have hsrcSite : ∀ (b1 : Bound) {s1 p1 idx1 kd1 ep1 z},
          boundSite srcS srcP qSh b1 = some (s1, p1, idx1, kd1, ep1) →
          boundValue ε ρ h ls_s q b1 = some z →
          ∃ m1 a1 st1 ls1 l1 u1,
            idx1.eval ε ρ h 0 = some m1 ∧ readPath h (ρ s1) p1 = some a1 ∧ elementsOf a1 = some st1 ∧
            h[st1]?.bind spineEntries = some ls1 ∧ ls1[m1]? = some (some l1) ∧ h[l1]? = some u1 ∧
            termValue ε (fun _ => u1) h (Term.now kd1 0 ep1) = some z := by
        intro b1 s1 p1 idx1 kd1 ep1 z hs1 hz
        cases b1 with
        | elem =>
          simp only [boundSite, Option.some.injEq, Prod.mk.injEq] at hs1
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs1
          simp only [boundValue, elementInt] at hz
          split at hz
          · rename_i l1 hl1
            obtain ⟨u1, hu1, hi1⟩ := Option.bind_eq_some_iff.mp hz
            exact ⟨q, w_s, st_s, ls_s, l1, u1, hq, hrp_s, he_s, hls_s, hl1, hu1,
              by simp [termValue, termAt, readPath, kindValue, hi1]⟩
          · cases hz
        | project kd ep =>
          simp only [boundSite, Option.some.injEq, Prod.mk.injEq] at hs1
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs1
          simp only [boundValue] at hz
          split at hz
          · rename_i l1 hl1
            obtain ⟨u1, hu1, htz1⟩ := Option.bind_eq_some_iff.mp hz
            exact ⟨q, w_s, st_s, ls_s, l1, u1, hq, hrp_s, he_s, hls_s, hl1, hu1, htz1⟩
          · cases hz
        | parallel s0 p0 sh0 kd0 ep0 =>
          simp only [boundSite, Option.some.injEq, Prod.mk.injEq] at hs1
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs1
          simp only [boundValue] at hz
          cases hsh1 : sh0.eval ε ρ h q with
          | none => simp [hsh1] at hz
          | some m1 =>
            simp only [hsh1] at hz
            cases hrp1 : readPath h (ρ s0) p0 with
            | none => simp [hrp1] at hz
            | some a1 =>
              simp only [hrp1] at hz
              cases he1 : elementsOf a1 with
              | none => simp [he1] at hz
              | some st1 =>
                simp only [he1] at hz
                cases hls1 : h[st1]?.bind spineEntries with
                | none => simp [hls1] at hz
                | some ls1 =>
                  simp only [hls1] at hz
                  split at hz
                  · rename_i l1 hl1
                    obtain ⟨u1, hu1, htz1⟩ := Option.bind_eq_some_iff.mp hz
                    exact ⟨m1, a1, st1, ls1, l1, u1, by rw [addShift_eval hq]; exact hsh1,
                      rfl, he1, hls1, hl1, hu1, htz1⟩
                  · cases hz
        | _ => simp [boundSite] at hs1
      have htgtSite : ∀ (b2 : Bound) {s2 p2 idx2 kd2 ep2 z m2 a2 st2 ls2 l2 u2},
          boundSite rootS rootP (.ofSlot i) b2 = some (s2, p2, idx2, kd2, ep2) →
          idx2.eval ε ρ h' 0 = some m2 → readPath h' (ρ s2) p2 = some a2 → elementsOf a2 = some st2 →
          h'[st2]?.bind spineEntries = some ls2 → ls2[m2]? = some (some l2) → h'[l2]? = some u2 →
          termValue ε (fun _ => u2) h' (Term.now kd2 0 ep2) = some z →
          boundValue ε ρ h' ls_root idx b2 = some z := by
        intro b2 s2 p2 idx2 kd2 ep2 z m2 a2 st2 ls2 l2 u2 hs2 hm2' hrp2' he2 hls2' hl2 hu2 htz2
        cases b2 with
        | elem =>
          simp only [boundSite, Option.some.injEq, Prod.mk.injEq] at hs2
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs2
          rw [hidxOfSlot] at hm2'; cases hm2'
          rw [hrootRead'] at hrp2'; cases hrp2'
          rw [he_r] at he2; cases he2
          rw [hls_r'] at hls2'; cases hls2'
          simp only [boundValue, elementInt, hl2, hu2, Option.bind_some]
          simpa [Term.now, termValue, termAt, readPath, kindValue] using htz2
        | project kd ep =>
          simp only [boundSite, Option.some.injEq, Prod.mk.injEq] at hs2
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs2
          rw [hidxOfSlot] at hm2'; cases hm2'
          rw [hrootRead'] at hrp2'; cases hrp2'
          rw [he_r] at he2; cases he2
          rw [hls_r'] at hls2'; cases hls2'
          simp only [boundValue, hl2, hu2, Option.bind_some]
          exact htz2
        | parallel s0 p0 sh0 kd0 ep0 =>
          simp only [boundSite, Option.some.injEq, Prod.mk.injEq] at hs2
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs2
          rw [addShift_eval hidxOfSlot] at hm2'
          simp only [boundValue, hm2', hrp2', he2, hls2', hl2, hu2, Option.bind_some]
          exact htz2
        | _ => simp [boundSite] at hs2
      intro b1 b2 z hmb hz
      by_cases hidx1 : b1 = .index ∧ b2 = .index
      · obtain ⟨rfl, rfl⟩ := hidx1
        simp only [copyMatchBound] at hmb
        have hqi := shiftEqWith_eval hK hk.2.2.2.2.2 hex hmb (i := 0)
        rw [hq, show (IndexShift.ofSlot i).eval ε ρ h 0 = some idx from by simp [IndexShift.eval_ofSlot, hki]] at hqi
        cases hqi
        exact hz
      · by_cases hfree : ∃ t1 t2, b1 = .free t1 ∧ b2 = .free t2
        · obtain ⟨t1, t2, rfl, rfl⟩ := hfree
          simp only [copyMatchBound, beq_iff_eq] at hmb; subst hmb
          exact hw.termValue_kept hh hρ hz
        · have hmb' : ∃ s1 p1 idx1 kd1 ep1 s2 p2 idx2 kd2 ep2,
              boundSite srcS srcP qSh b1 = some (s1, p1, idx1, kd1, ep1) ∧
              boundSite rootS rootP (.ofSlot i) b2 = some (s2, p2, idx2, kd2, ep2) ∧
              kd1 = kd2 ∧ copyReadMatches isView K k extraDef a i srcArr srcSh s1 p1 idx1 ep1 s2 p2 idx2 ep2 = true := by
            have hnotMatch : copyMatchBound isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP b1 b2 =
                match boundSite srcS srcP qSh b1, boundSite rootS rootP (.ofSlot i) b2 with
                | some (s1, p1, idx1, kd1, ep1), some (s2, p2, idx2, kd2, ep2) =>
                  kd1 == kd2 && copyReadMatches isView K k extraDef a i srcArr srcSh s1 p1 idx1 ep1 s2 p2 idx2 ep2
                | _, _ => false := by
              cases b1 <;> cases b2 <;> try rfl
              · exact absurd ⟨rfl, rfl⟩ hidx1
              · exact absurd ⟨_, _, rfl, rfl⟩ hfree
            rw [hnotMatch] at hmb
            cases hs1 : boundSite srcS srcP qSh b1 with
            | none => rw [hs1] at hmb; cases hmb
            | some x1 =>
              rw [hs1] at hmb
              cases hs2 : boundSite rootS rootP (.ofSlot i) b2 with
              | none => rw [hs2] at hmb; cases hmb
              | some x2 =>
                rw [hs2] at hmb
                rcases x1 with ⟨s1, p1, idx1, kd1, ep1⟩
                rcases x2 with ⟨s2, p2, idx2, kd2, ep2⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hmb
                exact ⟨s1, p1, idx1, kd1, ep1, s2, p2, idx2, kd2, ep2, rfl, rfl, hmb.1, hmb.2⟩
          obtain ⟨s1, p1, idx1, kd1, ep1, s2, p2, idx2, kd2, ep2, hs1, hs2, rfl, hrm⟩ := hmb'
          obtain ⟨m1, a1, st1, ls1, l1, u1, hm1, hrp1, he1, hls1, hl1, hu1, htz1⟩ := hsrcSite b1 hs1 hz
          obtain ⟨m2, a2, st2, ls2, l2, u2, hm2', hrp2', he2, hls2', hl2, hu2, htz2⟩ :=
            hreadSite_src s1 p1 idx1 ep1 s2 p2 idx2 ep2 hrm kd1 z m1 a1 st1 ls1 l1 u1 hm1 hrp1 he1 hls1 hl1 hu1 htz1
          exact htgtSite b2 hs2 hm2' hrp2' he2 hls2' hl2 hu2 htz2
    have hformZip : ∀ (xs ys : Linear.Form Bound),
        xs.length = ys.length →
        ((xs.zip ys).all fun ((b1, c1), (b2, c2)) =>
          c1 == c2 && copyMatchBound isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP b1 b2) = true →
        (∀ b ∈ xs.map Prod.fst, (boundValue ε ρ h ls_s q b).isSome = true) →
        (∀ b ∈ ys.map Prod.fst, (boundValue ε ρ h' ls_root idx b).isSome = true) ∧
        Linear.Form.eval (fun b => (boundValue ε ρ h' ls_root idx b).getD 0) ys =
          Linear.Form.eval (fun b => (boundValue ε ρ h ls_s q b).getD 0) xs := by
      intro xs
      induction xs with
      | nil =>
        intro ys hlen _ _
        cases ys with
        | nil => exact ⟨(fun _ hm => by cases hm), rfl⟩
        | cons _ _ => simp at hlen
      | cons p1 xs ih =>
        intro ys hlen hall hdef1
        cases ys with
        | nil => simp at hlen
        | cons p2 ys =>
          rcases p1 with ⟨b1, k1⟩
          rcases p2 with ⟨b2, k2⟩
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
          obtain ⟨⟨rfl, hmb⟩, hrest⟩ := hall
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hdef1 b1 List.mem_cons_self)
          have hz' := hboundStep b1 b2 z hmb hz
          obtain ⟨hdef2, hev⟩ := ih ys (by simpa using hlen) hrest (fun b hb => hdef1 b (List.mem_cons_of_mem _ hb))
          refine ⟨fun b hb => ?_, ?_⟩
          · rcases List.mem_cons.mp hb with rfl | hb
            · simp [hz']
            · exact hdef2 b hb
          · simp only [Linear.Form.eval, hz, hz', Option.getD_some, hev]
    have hlinearStep : ∀ (c1 c2 : LinearClause Bound),
        copyMatchLinear isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP c1 c2 = true →
        c1.HoldsAt (boundValue ε ρ h ls_s q) →
        c2.HoldsAt (boundValue ε ρ h' ls_root idx) := by
      intro c1
      induction c1 with
      | atom F1 =>
        intro c2 hmc hF1
        cases c2 with
        | either _ _ => simp [copyMatchLinear] at hmc
        | atom F2 =>
          cases F1 <;> cases F2 <;> simp only [copyMatchLinear, Bool.and_eq_true, beq_iff_eq] at hmc
          · obtain ⟨⟨hbEq, hlenEq⟩, hallZip⟩ := hmc
            obtain ⟨hdef2, hev⟩ := hformZip _ _ hlenEq hallZip hF1.1
            exact ⟨hdef2, by simp only [Linear.Fact.Holds, hev, ← hbEq]; exact hF1.2⟩
          · exact False.elim (Bool.false_ne_true hmc)
          · exact False.elim (Bool.false_ne_true hmc)
          · obtain ⟨⟨hbEq, hlenEq⟩, hallZip⟩ := hmc
            obtain ⟨hdef2, hev⟩ := hformZip _ _ hlenEq hallZip hF1.1
            exact ⟨hdef2, by simp only [Linear.Fact.Holds, hev, ← hbEq]; exact hF1.2⟩
      | either A1 B1 ihA ihB =>
        intro c2 hmc hF1
        cases c2 with
        | atom _ => simp [copyMatchLinear] at hmc
        | either A2 B2 =>
          simp only [copyMatchLinear, Bool.and_eq_true] at hmc
          exact hF1.imp (ihA A2 hmc.1) (ihB B2 hmc.2)
    have hbodyStep : ∀ (B1 B2 : BodyClause),
        copyMatchBody isView K k extraDef a i srcArr srcSh srcS srcP qSh rootS rootP B1 B2 = true →
        B1.HoldsAt ε ρ h ls_s q → B2.HoldsAt ε ρ h' ls_root idx := by
      intro B1
      induction B1 with
      | clause c1 =>
        intro B2 hmb hB1
        cases B2 with
        | guarded _ _ _ | either _ _ => simp [copyMatchBody] at hmb
        | clause c2 => exact hlinearStep c1 c2 hmb hB1
      | either A1 B1' ihA ihB =>
        intro B2 hmb hB1
        cases B2 with
        | clause _ | guarded _ _ _ => simp [copyMatchBody] at hmb
        | either A2 B2' =>
          simp only [copyMatchBody, Bool.and_eq_true] at hmb
          exact hB1.imp (ihA A2 hmb.1) (ihB B2' hmb.2)
      | guarded t1 tag1 b1 ih =>
        intro B2 hmb hB1
        cases B2 with
        | clause _ | either _ _ => simp [copyMatchBody] at hmb
        | guarded t2 tag2 b2 =>
          simp only [copyMatchBody, Bool.and_eq_true, beq_iff_eq] at hmb
          obtain ⟨⟨rfl, hmt⟩, hmb'⟩ := hmb
          obtain ⟨hfwd, hpres2⟩ := htargetStep t1 t2 hmt
          rcases hB1 with ⟨w1, hw1, htg1⟩ | ⟨hp1, hb1⟩
          · obtain ⟨w2, hw2, hww⟩ := hfwd w1 hw1
            exact .inl ⟨w2, hw2, (guardTag_arr_iff hww).mp htg1⟩
          · exact .inr ⟨fun hne2 => hpres2 hne2 hp1, ih b2 hmb' hb1⟩
    exact hbodyStep B_src B_tgt hmatch hSrcHolds

private theorem everyOverwrittenList_cond {isView : Nat → List String → Bool}
    {vals : Nat → Option ValueSets.ValueSet} {K : Linear.Known Term}
    {k : Knowledge} {a i v : Nat} {atom out : IndexAtom} {inBounds : Bool}
    (hmem : out ∈ everyOverwrittenList isView vals K k a i v atom inBounds) :
    out.cond = atom.cond ∧ out.negated = atom.negated := by
  unfold everyOverwrittenList at hmem
  cases hfa : atom.fact <;> simp only [hfa] at hmem <;> try cases hmem
  rename_i s p start stop body
  cases hcls : classifyArrayPath isView k a s p with
  | none => simp [hcls] at hmem
  | some rootRole =>
    simp only [hcls] at hmem
    split at hmem
    · cases hmem
    split at hmem
    · split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨rfl, rfl⟩
      · rcases List.mem_append.mp hmem with hl | hr
        · split at hl
          · simp only [List.mem_singleton] at hl; subst hl; exact ⟨rfl, rfl⟩
          · cases hl
        · split at hr
          · simp only [List.mem_singleton] at hr; subst hr; exact ⟨rfl, rfl⟩
          · cases hr
    · split at hmem
      · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨rfl, rfl⟩
      · cases hmem

private theorem everyOverwrittenList_holds {n : Nat} {W : WorldT n}
    {isView : Nat → List String → Bool}
    {vals : Nat → Option ValueSets.ValueSet} {K : Linear.Known Term}
    {k : Knowledge} {ρ : Env} {h h' : Heap}
    {a i v target idx : Nat} {ls ls' : List (Option Nat)} {inBounds : Bool} {atom out : IndexAtom}
    (hw : ElementWriteHeap W h h' target ls ls' idx (ρ v))
    (hib : inBounds = true → InBoundsWriteHeap W h h' target ls ls' idx (ρ v))
    (hisView : ∀ s' p', isView s' p' = true → (∀ b, ρ v ≠ .num b) ∧
      ∀ u st, readPath h (ρ s') p' = some u → RefsOk W u → elementsOf u = some st →
        ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf))))
    (hvals : ∀ x R, vals x = some R → R.mem (ρ x) = true)
    (hK : K.Holds (termValuation ε ρ h)) (hk : Holds k ε ρ h)
    (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hki : intValue (ρ i) = some (idx : Int))
    (hmem : out ∈ everyOverwrittenList isView vals K k a i v atom inBounds)
    (hF : atom.fact.HoldsAt ε ρ h) :
    out.fact.HoldsAt ε ρ h' ∧ out.cond = atom.cond ∧ out.negated = atom.negated := by
  unfold everyOverwrittenList at hmem
  cases hfa : atom.fact <;> simp only [hfa] at hmem <;> try cases hmem
  rw [hfa] at hF
  rename_i s p start stop body
  cases hcls : classifyArrayPath isView k a s p with
  | none => simp [hcls] at hmem
  | some rootRole =>
    simp only [hcls] at hmem
    split at hmem
    · cases hmem
    rename_i hotherN
    have hother : ∀ B ∈ body, bodyClauseOtherOk isView k a rootRole inBounds B = true :=
      List.all_eq_true.mp (by simpa using hotherN)
    have hin : inBounds = true → ls'.length = ls.length := fun hb => (hib hb).lenEq
    obtain ⟨w, st, ls_root, m0, n0, hrp, he, hls_root, hstart, hstop, hall⟩ := hF
    have hnaW : ∀ xs, w ≠ .arr xs := fun xs heq => by subst heq; simp [elementsOf] at he
    obtain ⟨hrp', hwRef⟩ := hw.readPath_kept hh (hρ s) hrp hnaW
    have hboundKept : ∀ (bd : IndexBound) (z : Int), (inBounds = true ∨ bd.base.all (termApart k a) = true) →
        bd.eval ε ρ h = some z → bd.eval ε ρ h' = some z := by
      intro bd z hok hbd
      cases bd with
      | mk bs off =>
        cases bs with
        | none => exact hbd
        | some t =>
          simp only [IndexBound.eval, Option.map_eq_some_iff] at hbd ⊢
          obtain ⟨u, hu, rfl⟩ := hbd
          rcases hok with hb | hap
          · exact ⟨u, (hib hb).termValue_kept hh hρ hu, rfl⟩
          · simp only [Option.all_some] at hap
            exact ⟨u, hw.termApart_kept hk hh hρ hsa hap hu, rfl⟩
    have hiEval : (IndexBound.ofTerm (.value i)).eval ε ρ h = some (idx : Int) := by
      simp [IndexBound.ofTerm, IndexBound.eval, termValue_value, hki]
    have hiEval' : (IndexBound.ofTerm (.value i)).eval ε ρ h' = some (idx : Int) := by
      simp [IndexBound.ofTerm, IndexBound.eval, termValue_value, hki]
    have hiPlusEval' : ({ base := some (.value i), offset := 1 } : IndexBound).eval ε ρ h' = some ((idx : Int) + 1) := by
      simp [IndexBound.eval, termValue_value, hki]
    -- Helper: any classified parallel array path `(s', p')` frames cleanly.
    have hparAll : ∀ (j : Nat) (s' : Nat) (p' : List String) (r' : WriteRole),
        classifyArrayPath isView k a s' p' = some r' → j ≠ idx ∨ r' = .apart →
        ∀ u st2 ls2, readPath h (ρ s') p' = some u → elementsOf u = some st2 →
          h[st2]?.bind spineEntries = some ls2 →
          ∃ ls2', readPath h' (ρ s') p' = some u ∧ h'[st2]?.bind spineEntries = some ls2' ∧
            ls2'[j]? = ls2[j]? ∧ (∀ l, ls2[j]? = some (some l) → h'[l]? = h[l]?) ∧
            (∀ l u2, ls2[j]? = some (some l) → h[l]? = some u2 → RefsOk W u2) := by
      intro j s' p' r' hr' hcond u st2 ls2 hrp2 he2 hls2
      have hnaU : ∀ xs, u ≠ .arr xs := fun xs heq => by subst heq; simp [elementsOf] at he2
      obtain ⟨hrp2', huRef⟩ := hw.readPath_kept hh (hρ s') hrp2 hnaU
      cases r' with
      | written =>
        have hrpA := classifyArrayPath_written hr'
        have hne : j ≠ idx := hcond.resolve_right (by decide)
        have hua : u = ρ a := readsPath_eq hk.2.2.1 hrpA hrp2
        subst hua
        rw [elementsOf_spine hsa] at he2; cases he2
        rw [hw.oldSpine] at hls2
        simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls2; subst hls2
        refine ⟨ls', hrp2', by simp [hw.newSpine, spineEntries], hw.otherSlot j hne,
          fun l hl => hw.otherCell j l hne hl, fun l u2 hl hu2 => ?_⟩
        exact let ⟨⟨_, hr⟩, _⟩ := hh.spine_cells hw.oldSpine (List.mem_of_getElem? hl); refsOk_of_heap hh hr hu2
      | apart =>
        have hdisj := (classifyArrayPath_apart hr').imp id (hisView s' p')
        obtain ⟨hls2', hcells2, hrefs2⟩ := hw.apart_spine_kept hk hh hρ hsa hdisj hrp2 he2 hls2
        exact ⟨ls2, hrp2', hls2', rfl, fun l hl => hcells2 l (List.mem_of_getElem? hl),
          fun l u2 hl hu2 => hrefs2 l u2 (List.mem_of_getElem? hl) hu2⟩
    -- Obtain the post-write root spine and per-index framing for `j ≠ idx` (and `j = idx` when apart/unchanged).
    have hrootPost : ∃ ls_root', h'[st]?.bind spineEntries = some ls_root' ∧
        (∀ (j : Nat), m0 ≤ (j : Int) → (j : Int) < n0 → j ≠ idx → ∀ B ∈ body, B.HoldsAt ε ρ h' ls_root' j) ∧
        (inBounds = true → m0 ≤ (idx : Int) → (idx : Int) < n0 →
          body.all (fun B => writtenBodyClause isView vals K k a i v s p rootRole true [] B ||
            copyTransferBody isView vals K k a i v s p rootRole B) = true →
          ∀ B ∈ body, B.HoldsAt ε ρ h' ls_root' idx) ∧
        (rootRole = .apart → !body.any (bodyClauseReadsWritten isView k a .apart) = true →
          ∀ (j : Nat), m0 ≤ (j : Int) → (j : Int) < n0 → ∀ B ∈ body, B.HoldsAt ε ρ h' ls_root' j) := by
      cases rootRole with
      | written =>
        have hwa : w = ρ a := readsPath_eq hk.2.2.1 (classifyArrayPath_written hcls) hrp
        subst hwa
        rw [elementsOf_spine hsa] at he; cases he
        rw [hw.oldSpine] at hls_root
        simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls_root; subst hls_root
        refine ⟨ls', by simp [hw.newSpine, spineEntries], ?_, ?_, fun h _ => by cases h⟩
        · intro j hlo hj hne B hB
          exact bodyClause_frame_idx (rootRole := .written) hw hk hh hρ hsa hin (fun h => by cases h)
            (fun _ => hw.otherSlot j hne) (fun _ l hl => hw.otherCell j l hne hl)
            (fun l u hl hu => let ⟨⟨_, hr⟩, _⟩ := hh.spine_cells hw.oldSpine (List.mem_of_getElem? hl); refsOk_of_heap hh hr hu)
            hparAll (hother B hB) (.inl hne) (hall j hlo hj B hB)
        · intro hb hlo hi hbody B hB
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hbody B hB) with hwb | hct
          · exact writtenBodyClause_holds (hib hb) hisView hvals hK hk hh hρ hsa hki (fun _ => rfl) (fun h => by cases h)
              (fun l u hl hu => let ⟨⟨_, hr⟩, _⟩ := hh.spine_cells hw.oldSpine (List.mem_of_getElem? hl); refsOk_of_heap hh hr hu)
              hparAll (hb ▸ hother B hB) (fun _ => hall idx hlo hi B hB) (fun _ hm => by cases hm) hwb
          · simp [copyTransferBody] at hct
      | apart =>
        have hdisj := (classifyArrayPath_apart hcls).imp id (hisView s p)
        obtain ⟨hls_root', hcells_root, hrefs_root⟩ := hw.apart_spine_kept hk hh hρ hsa hdisj hrp he hls_root
        have hframe : ∀ (j : Nat), m0 ≤ (j : Int) → (j : Int) < n0 → ∀ B ∈ body,
            (j ≠ idx ∨ bodyClauseReadsWritten isView k a .apart B = false) → B.HoldsAt ε ρ h' ls_root j :=
          fun j hlo hj B hB hnr =>
            bodyClause_frame_idx (rootRole := .apart) hw hk hh hρ hsa hin (fun _ => ⟨rfl, hcells_root⟩)
              (fun _ => rfl) (fun _ l hl => hcells_root l (List.mem_of_getElem? hl))
              (fun l u hl hu => hrefs_root l u (List.mem_of_getElem? hl) hu)
              hparAll (hother B hB) hnr (hall j hlo hj B hB)
        refine ⟨ls_root, hls_root', fun j hlo hj hne B hB => hframe j hlo hj B hB (.inl hne), ?_, ?_⟩
        · intro hb hlo hi hbody B hB
          rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hbody B hB) with hwb | hct
          · exact writtenBodyClause_holds (hib hb) hisView hvals hK hk hh hρ hsa hki (fun h => by cases h)
              (fun _ => ⟨w, st, hrp, he, hls_root, rfl, hcells_root, hrefs_root⟩)
              (fun l u hl hu => hrefs_root l u (List.mem_of_getElem? hl) hu)
              hparAll (hb ▸ hother B hB) (fun _ => hall idx hlo hi B hB) (fun _ hm => by cases hm) hwb
          · exact copyTransferBody_holds (hib hb) hvals hK hk hh hρ hsa hki
              (fun _ => ⟨w, st, hrp, he, hls_root, hls_root', hcells_root, hrefs_root⟩)
              (fun m s' p' r' hr' ha => hparAll m s' p' r' hr' (.inr ha))
              (hall idx hlo hi B hB) hct
        · intro _ hnr j hlo hj B hB
          have hbf : bodyClauseReadsWritten isView k a .apart B = false := by
            cases hbr : bodyClauseReadsWritten isView k a .apart B with
            | false => rfl
            | true =>
              have : body.any (bodyClauseReadsWritten isView k a .apart) = true := List.any_eq_true.mpr ⟨B, hB, hbr⟩
              simp [this] at hnr
          exact hframe j hlo hj B hB (.inr hbf)
    obtain ⟨ls_root', hls_root', hotherIdx, hwrittenIdx, hapartAll⟩ := hrootPost
    cases hb : inBounds with
    | false =>
      simp only [hb, Bool.false_eq_true, ite_false] at hmem
      split at hmem
      · rename_i hap
        simp only [List.mem_singleton] at hmem; subst hmem
        simp only [Bool.and_eq_true, beq_iff_eq] at hap
        obtain ⟨⟨⟨hrap, hstAp⟩, hspAp⟩, hnr⟩ := hap
        rw [hfa]
        exact ⟨⟨w, st, ls_root', m0, n0, hrp', he, hls_root',
          hboundKept start m0 (.inr hstAp) hstart, hboundKept stop n0 (.inr hspAp) hstop,
          hapartAll hrap hnr⟩, rfl, rfl⟩
      · cases hmem
    | true =>
      simp only [hb, ite_true] at hmem
      have hstart' := hboundKept start m0 (.inl hb) hstart
      have hstop' := hboundKept stop n0 (.inl hb) hstop
      split at hmem
      · rename_i hkeep
        simp only [List.mem_singleton] at hmem; subst hmem
        rw [hfa]
        refine ⟨⟨w, st, ls_root', m0, n0, hrp', he, hls_root', hstart', hstop', fun j hlo hj B hB => ?_⟩, rfl, rfl⟩
        by_cases hji : j = idx
        · subst j
          simp only [Bool.or_eq_true] at hkeep
          rcases hkeep with (h1 | h2) | hbody
          · have := IndexBound.leFact_sound hstop hiEval (Linear.Known.entails_sound hK h1); omega
          · have := IndexBound.leFact_sound hiEval hstart (Linear.Known.entails_sound hK h2); omega
          · exact hwrittenIdx hb hlo hj hbody B hB
        · exact hotherIdx j hlo hj hji B hB
      · rcases List.mem_append.mp hmem with hleft | hright
        · split at hleft
          · rename_i hlc
            simp only [List.mem_singleton] at hleft; subst hleft
            obtain ⟨-, hent⟩ := Bool.and_eq_true_iff.mp hlc
            have hle := IndexBound.leFact_sound hiEval hstop (Linear.Known.entails_sound hK hent)
            exact ⟨⟨w, st, ls_root', m0, idx, hrp', he, hls_root', hstart', hiEval',
              fun j hlo hj B hB => hotherIdx j hlo (by omega) (by omega) B hB⟩, rfl, rfl⟩
          · cases hleft
        · split at hright
          · rename_i hrc
            simp only [List.mem_singleton] at hright; subst hright
            have hle := IndexBound.leFact_sound hstart hiEval (Linear.Known.entails_sound hK hrc)
            exact ⟨⟨w, st, ls_root', (idx : Int) + 1, n0, hrp', he, hls_root', hiPlusEval', hstop',
              fun j hlo hj B hB => hotherIdx j (by omega) hj (by omega) B hB⟩, rfl, rfl⟩
          · cases hright

/-- The complete element-write execution takes three steps before reaching a
value, so its postcondition is only evaluated when the step budget is at least
four (`n ≥ 4`). -/
theorem elementWrite_post4 {Ξ T : Fam} {P : Heap → Prop}
    {h : Heap} {flds : List (PropKey × Nat)} {cd : CallCode} {oid target : Nat}
    {xs : List (Option Nat)} {b : UInt64} {value : Val} {n W}
    (hfield : flds.lookup arraySpineKey = some target)
    (hxs : h[target]? = some (.arr xs)) (hv : isVal value = true)
    (hpresent : n ≥ 4 → ∀ cell, elemLoc xs b = some cell →
      P ((h.set cell value).set target (.arr xs)))
    (hfresh : n ≥ 4 → ∀ i, indexOfBits b = some i → elemLoc xs b = none →
      P ((h ++ [value]).set target (.arr (placeAt xs i h.length))))
    (hs : Safe Ξ T n W h (.writeAt arraySpineKey (.objAt flds cd oid)
      (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value))) :
    SafePost Ξ T (fun h' _ => P h') n W h
      (.writeAt arraySpineKey (.objAt flds cd oid)
        (.setElem (.readAt arraySpineKey (.objAt flds cd oid)) (.num b) value)) := by
  cases n with
  | zero => assumption
  | succ n1 =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hbad, _⟩ | hr) | ⟨U1, h1, t1, hx1, hu1, step1, hh1, hs1⟩
    · simp [isVal] at hbad
    · exact .inl (.inr hr)
    obtain ⟨u, hu, rfl, rfl⟩ := ExpressionEffects.elem_read_inv hfield step1
    rw [hxs] at hu; cases hu
    refine .inr ⟨U1, h, _, hx1, hu1, step1, hh1, ?_⟩
    cases n1 with
    | zero => assumption
    | succ n2 =>
      obtain ⟨hrf1, hs1⟩ := hs1
      refine ⟨hrf1, ?_⟩
      rcases hs1 with (⟨hbad, _⟩ | hr) | ⟨U2, h2, t2, hx2, hu2, step2, hh2, hs2⟩
      · simp [isVal] at hbad
      · exact .inl (.inr hr)
      obtain ⟨b', xs', hb, hls, hcase⟩ := ExpressionEffects.elem_set_inv rfl rfl rfl hv step2
      cases hb; cases hls
      rcases hcase with ⟨cell, hc, rfl, rfl⟩ | ⟨i, hi, hn, rfl, rfl⟩
      · refine .inr ⟨U2, _, _, hx2, hu2, step2, hh2, ?_⟩
        cases n2 with
        | zero => exact hs2
        | succ n3 =>
          obtain ⟨hrf2, hs2⟩ := hs2
          refine ⟨hrf2, ?_⟩
          rcases hs2 with (⟨hbad, _⟩ | hr) | ⟨U3, h3, t3, hx3, hu3, step3, hh3, hs3⟩
          · simp [isVal] at hbad
          · exact absurd hr (ExpressionEffects.write_values_not_thrown rfl rfl)
          obtain ⟨flds', c', oid', l3, ho, hl3, -, rfl, rfl⟩ := HeapExpressionRules.write_inv rfl rfl step3
          cases ho; rw [hfield] at hl3; cases hl3
          refine .inr ⟨U3, _, _, hx3, hu3, step3, hh3, ?_⟩
          cases n3 with
          | zero => exact hs3
          | succ n4 =>
            obtain ⟨hrf3, hs3⟩ := hs3
            refine ⟨hrf3, ?_⟩
            rcases hs3 with (⟨hv3, ht3⟩ | hr) | ⟨_, _, _, _, _, st', _, _⟩
            · exact .inl (.inl ⟨hv3, ht3, hpresent (by omega) cell hc⟩)
            · exact absurd hr (val_not_thrown rfl)
            · exact False.elim (value_no_step rfl st')
      · refine .inr ⟨U2, _, _, hx2, hu2, step2, hh2, ?_⟩
        cases n2 with
        | zero => exact hs2
        | succ n3 =>
          obtain ⟨hrf2, hs2⟩ := hs2
          refine ⟨hrf2, ?_⟩
          rcases hs2 with (⟨hbad, _⟩ | hr) | ⟨U3, h3, t3, hx3, hu3, step3, hh3, hs3⟩
          · simp [isVal] at hbad
          · exact absurd hr (ExpressionEffects.write_values_not_thrown rfl rfl)
          obtain ⟨flds', c', oid', l3, ho, hl3, -, rfl, rfl⟩ := HeapExpressionRules.write_inv rfl rfl step3
          cases ho; rw [hfield] at hl3; cases hl3
          refine .inr ⟨U3, _, _, hx3, hu3, step3, hh3, ?_⟩
          cases n3 with
          | zero => exact hs3
          | succ n4 =>
            obtain ⟨hrf3, hs3⟩ := hs3
            refine ⟨hrf3, ?_⟩
            rcases hs3 with (⟨hv3, ht3⟩ | hr) | ⟨_, _, _, _, _, st', _, _⟩
            · exact .inl (.inl ⟨hv3, ht3, hfresh (by omega) i hi hn⟩)
            · exact absurd hr (val_not_thrown rfl)
            · exact False.elim (value_no_step rfl st')

/-- A checked `boundedWrite a i v` establishes `IndexFact.element v a i` and,
when `i < a.length`, preserves every quantified fact accepted by `everyOverwritten`. -/
theorem boundedOverwrite_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) (hρ : RootsOk W ρ) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' _ => IndexHolds ε (overwriteAtoms G j.context k a i v) ρ h')
      n W h (instantiate 0 ρ j.term) := by
  have hcheck := hc
  simp only [boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hslots, -⟩, htypes⟩, hbd⟩, hnul⟩ := hc
  rw [boundedSlots_eq hslots] at href ⊢
  split at htypes
  · rename_i R V hR hV
    split at htypes
    · rename_i E hE
      obtain ⟨fs, vs, os, ms, ks, st, _, S, pr, hrep, hm, hS⟩ := writableElement_sound hE
      obtain ⟨s, ls, b, idx, hs, hl, hb, hidx, hle⟩ := bounded_sound hbd hk
      have hv : meaning G E n W (ρ v) := PositiveCertificates.acceptedUsing (Bool.and_eq_true _ _ |>.mp htypes).1 n W _ (he.2 v V hV)
      have hsafe := boundedWrite_safe (Ξ := excOf G) hrep hm hS (he.2 a R hR) hs hl hidx (by simpa using hle) hv hw hh
        (tyIn_sound (G.sorted G.env) (Bool.and_eq_true _ _ |>.mp htypes).2 hv).1
        (by simpa [instantiate, hb] using href)
      have hsafe' := Safe_mono n (fun m _ X u hu => (represents_back (c := .nul) hnul m X u) hu) W h _ hsafe
      cases n with
      | zero =>
        simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hb]
        exact hsafe'
      | succ p =>
        obtain ⟨flds, l, c, oid, hoi, hfl, hlc, hag⟩ :=
          recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S, hm, rfl⟩) ((represents_raw hrep _ W _) (he.2 a R hR)).1.1
        have hsl : s = l := by
          simp only [Footprints.spineOf, Footprints.fieldsOf, hoi] at hs
          rw [hfl] at hs; cases hs; rfl
        subst hsl
        obtain ⟨w, hwv, hwc⟩ := hh.1.2 s c hlc
        rw [hl] at hwv; cases hwv
        have hspine : meaning G S p (trunc p (Nat.le_succ p) W) (.arr ls) :=
          (hag p (by omega) _ _).mp (hwc p (by omega))
        have hlistT := ((represents_raw hS p _ (.arr ls)) hspine).1
        have hdist := listT_distinct hlistT
        have hsrole : ∃ o, roleAt W s = some (.owned o (.spine .array)) := by
          have hsr : SlotRole arraySpineKey (roleAt W s) := hρ a (.slot arraySpineKey s) (by rw [hoi]; exact refs_obj_slot_mem hfl)
          cases hr : roleAt W s with
          | none => rw [hr] at hsr; cases hsr
          | some r =>
            rw [hr] at hsr
            cases r with
            | mk b o =>
              cases b with
              | spine k => cases k with | array => exact ⟨o, rfl⟩ | view _ _ => cases hsr
              | field _ => exact absurd rfl hsr.2
              | cell _ => exact absurd rfl hsr.2
              | elem => cases hsr
              | identity => cases hsr
        obtain ⟨os, hsrole'⟩ := hsrole
        have hval : isVal (ρ v) = true := (meaning_value hv).1
        have hslt : s < h.length := (List.getElem?_eq_some_iff.mp hl).1
        have hle' : idx ≤ ls.length := by simpa using hle
        have hsafeInt : SafeIntegers.SafeInt b (idx : Int) := index_safeInt hidx
        have hki : intValue (ρ i) = some (idx : Int) := by rw [hb]; exact intValue_num hsafeInt
        have hvals : ∀ x R', HeapExpressionRules.valuesAt G j.context k x = some R' → R'.mem (ρ x) = true :=
          fun _ _ hR' => HeapExpressionRules.valuesAt_sound hR' he hk
        have hisView : ∀ s' p', ((HeapExpressionRules.nonNumberSlot G j.context v ||
            (match HeapExpressionRules.valuesAt G j.context k v with | some R => R.num == ValueSets.Lit.none | none => false)) &&
            HeapExpressionRules.viewPathOf G j.context s' p') = true →
            (∀ b0, ρ v ≠ .num b0) ∧
            ∀ u st2, readPath h (ρ s') p' = some u → RefsOk W u → elementsOf u = some st2 →
              ∃ f N buf o, roleAt W st2 = some (.owned o (.spine (.view f N buf))) := by
          intro s' p' hvp
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hvp
          obtain ⟨hnn, hvp⟩ := hvp
          refine ⟨fun b0 hvn => ?_, fun u st2 hrp hu hel => HeapExpressionRules.viewPathOf_sound he hh s' p' u st2 hvp hrp hu hel⟩
          rcases hnn with hty | hnn
          · exact HeapExpressionRules.nonNumberSlot_sound he hty b0 hvn
          · cases hvv : HeapExpressionRules.valuesAt G j.context k v with
            | none => rw [hvv] at hnn; cases hnn
            | some Rv =>
              rw [hvv] at hnn
              have hm := hvals v Rv hvv
              rw [hvn] at hm
              simp only [ValueSets.ValueSet.mem] at hm
              rw [beq_iff_eq.mp hnn] at hm
              simp [ValueSets.Lit.none, ValueSets.Lit.mem] at hm
        simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hb]
        rw [hoi] at hsafe' ⊢
        refine elementWrite_post4 hfl hl hval (fun hp4 cell hcell => ?_) (fun _ i' hi' hnone => ?_) hsafe'
        · -- Case 1: present cell `cell` at `ls[idx]`
          have hlsIdx : ls[idx]? = some (some cell) := by
            simp only [elemLoc, hidx, Option.bind_some] at hcell
            cases hq : ls[idx]? with
            | none => simp [hq] at hcell
            | some o => cases o with
              | none => simp [hq] at hcell
              | some l' => simp [hq] at hcell; subst hcell; rfl
          have hidxLt : idx < ls.length := (List.getElem?_eq_some_iff.mp hlsIdx).1
          obtain ⟨⟨ocell, hcellRole⟩, hcellLt⟩ := hh.spine_cells hl (List.mem_of_getElem? hlsIdx)
          have hct : cell ≠ s := fun heq => by rw [heq, hsrole'] at hcellRole; cases hcellRole
          have hsp' : ((h.set cell (ρ v)).set s (.arr ls))[s]? = some (.arr ls) :=
            List.getElem?_set_self (by simpa using hslt)
          have hcell' : ((h.set cell (ρ v)).set s (.arr ls))[cell]? = some (ρ v) := by
            rw [List.getElem?_set_ne (Ne.symm hct), List.getElem?_set_self hcellLt]
          have hib : InBoundsWriteHeap W h ((h.set cell (ρ v)).set s (.arr ls)) s ls ls idx (ρ v) :=
            { targetRole := ⟨os, hsrole'⟩
              oldSpine := hl
              newSpine := hsp'
              idxLt := hidxLt
              lenEq := rfl
              atIdx := ⟨cell, hlsIdx, hcell'⟩
              otherSlot := fun _ _ => rfl
              otherCell := fun m l hm hlm => by
                have hneC : l ≠ cell := fun heq => by
                  subst heq; exact hdist idx m l (Ne.symm hm) hlsIdx hlm
                obtain ⟨⟨ol, hlRole⟩, _⟩ := hh.spine_cells hl (List.mem_of_getElem? hlm)
                have hneS : l ≠ s := fun heq => by rw [heq, hsrole'] at hlRole; cases hlRole
                rw [List.getElem?_set_ne (Ne.symm hneS), List.getElem?_set_ne (Ne.symm hneC)]
              keptOther := fun l _ hneS hneElem => by
                have hneC : l ≠ cell := fun heq => hneElem ocell (heq ▸ hcellRole)
                rw [List.getElem?_set_ne (Ne.symm hneS), List.getElem?_set_ne (Ne.symm hneC)]
              writtenCell := fun l _ hneS hdiff => by
                by_cases hlc : l = cell
                · subst hlc; exact List.mem_of_getElem? hlsIdx
                · exfalso; apply hdiff
                  rw [List.getElem?_set_ne (Ne.symm hneS), List.getElem?_set_ne (Ne.symm hlc)]
              viewCellKept := fun st2 f2 N2 buf2 o2 wu ls2 l2 hsr2 hwu hspu hl2 hnonNum => by
                have hwuRef := refsOk_of_heap hh hsr2 hwu
                obtain ⟨⟨ol, hlRole⟩, _⟩ := spineEntries_elem_role hh hwuRef hspu hl2
                have hneS : l2 ≠ s := fun heq => by rw [heq, hsrole'] at hlRole; cases hlRole
                have hneC : l2 ≠ cell := by
                  intro heq; subst heq
                  obtain ⟨c_st, hlc_st, hcan⟩ := hw.view st2 f2 N2 buf2 o2 hsr2
                  obtain ⟨wu', hwu', hwc_st⟩ := hh.1.2 st2 c_st hlc_st
                  rw [hwu] at hwu'; cases hwu'
                  obtain ⟨cs, rfl, _, hvc⟩ := (hcan p (by omega) _ wu).mp (hwc_st p (by omega))
                  simp only [spineEntries, Option.some.injEq] at hspu; subst hspu
                  obtain ⟨c', hc', heqc⟩ := List.mem_map.mp hl2
                  cases heqc
                  obtain ⟨⟨_, d1, hd1, hiff1⟩, -⟩ := hvc l2 hc'
                  obtain ⟨ls', hlsEq, _, _, _, _, _, _, hrest, _⟩ := hlistT
                  cases hlsEq
                  obtain ⟨E', d2, hE'eq, hd2, hiff2⟩ := hrest idx l2 (by simp [tupleFams]) hlsIdx
                  simp only [tupleFams, Option.map_some, Option.some.injEq] at hE'eq; subst hE'eq
                  simp only [tupleFams, SlotContract] at hiff2
                  rw [hd1] at hd2; cases hd2
                  have hv0 : meaning G E 0 (trunc 0 (by omega) (trunc p (Nat.le_succ p) W)) (ρ v) := by
                    simpa [trunc_trunc] using (meaning_valueFam G E).1.down_le (p + 1) 0 (by omega) W (ρ v) hv
                  have hst0 : f2.Stored (ρ v) := (hiff1 0 (by omega) _ (ρ v)).mp ((hiff2 0 (by omega) _ (ρ v)).2 trivial hv0)
                  obtain ⟨b0, hb0, _⟩ := hst0
                  exact hnonNum b0 hb0
                rw [List.getElem?_set_ne (Ne.symm hneS), List.getElem?_set_ne (Ne.symm hneC)] }
          intro atom hatom hcond
          rcases List.mem_cons.mp hatom with rfl | hatom
          · refine ⟨s, ls, idx, elementsOf_spine hs, by simp [hsp', spineEntries],
              by simp [IndexShift.eval_ofSlot, hki], hidxLt, ?_, ?_⟩
            · intro l' hl'; rw [hlsIdx] at hl'; cases hl'; exact hcell'
            · intro hno; rw [hlsIdx] at hno; cases hno
          · split at hatom
            · cases hatom
            · obtain ⟨src, hmem, hsel⟩ := List.mem_flatMap.mp hatom
              have hcond' : ∀ c, src.cond = some c → tagHolds .truthy (ρ c) = !src.negated := by
                intro c hc
                have hceq := everyOverwrittenList_cond hsel
                rw [← hceq.1] at hc
                rw [← hceq.2]
                exact hcond c hc
              exact (everyOverwrittenList_holds hib.toElementWriteHeap (fun _ => hib) hisView hvals
                (knownOf_holds hk.2.2.2.2.2) hk hh hρ hs hki hsel (hk.2.2.2.2.2 src hmem hcond')).1
        · -- Case 2: hole or append (`elemLoc ls b = none`)
          rw [hidx] at hi'; cases hi'
          have hsp' : ((h ++ [ρ v]).set s (.arr (placeAt ls idx h.length)))[s]? = some (.arr (placeAt ls idx h.length)) :=
            List.getElem?_set_self (by simp; omega)
          have hlsIdx : (placeAt ls idx h.length)[idx]? = some (some h.length) := by
            rw [placeAt_getElem?]; simp
          have hcell' : ((h ++ [ρ v]).set s (.arr (placeAt ls idx h.length)))[h.length]? = some (ρ v) := by
            rw [List.getElem?_set_ne (by omega)]; simp
          intro atom hatom hcond
          rcases List.mem_cons.mp hatom with rfl | hatom
          · refine ⟨s, placeAt ls idx h.length, idx, elementsOf_spine hs, by simp [hsp', spineEntries],
              by simp [IndexShift.eval_ofSlot, hki], by rw [placeAt_length]; omega, ?_, ?_⟩
            · intro l' hl'; rw [hlsIdx] at hl'; cases hl'; exact hcell'
            · intro hno; rw [hlsIdx] at hno; cases hno
          · have hew : ElementWriteHeap W h ((h ++ [ρ v]).set s (.arr (placeAt ls idx h.length)))
                s ls (placeAt ls idx h.length) idx (ρ v) :=
              { targetRole := ⟨os, hsrole'⟩
                oldSpine := hl
                newSpine := hsp'
                atIdx := ⟨h.length, hlsIdx, hcell'⟩
                otherSlot := fun m hm => by
                  rw [placeAt_getElem?, ite_eq_right hm]
                  split
                  · rfl
                  · rename_i hge
                    rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
                otherCell := fun m l _ hlm => by
                  obtain ⟨⟨ol, hlRole⟩, hllt⟩ := hh.spine_cells hl (List.mem_of_getElem? hlm)
                  have hneS : l ≠ s := fun heq => by rw [heq, hsrole'] at hlRole; cases hlRole
                  rw [List.getElem?_set_ne (Ne.symm hneS), List.getElem?_append_left hllt]
                keptOther := fun l hllt hneS _ => by
                  rw [List.getElem?_set_ne (Ne.symm hneS), List.getElem?_append_left hllt]
                writtenCell := fun l hllt hneS hdiff => by
                  exfalso; apply hdiff
                  rw [List.getElem?_set_ne (Ne.symm hneS), List.getElem?_append_left hllt]
                viewCellKept := fun st2 f2 N2 _ o2 wu ls2 l2 hsr2 hwu hspu hl2 _ => by
                  have hwuRef := refsOk_of_heap hh hsr2 hwu
                  obtain ⟨⟨ol, hlRole⟩, hllt⟩ := spineEntries_elem_role hh hwuRef hspu hl2
                  have hneS : l2 ≠ s := fun heq => by rw [heq, hsrole'] at hlRole; cases hlRole
                  rw [List.getElem?_set_ne (Ne.symm hneS), List.getElem?_append_left hllt] }
            have hib : bounded k a i true = true → InBoundsWriteHeap W h
                ((h ++ [ρ v]).set s (.arr (placeAt ls idx h.length))) s ls (placeAt ls idx h.length) idx (ρ v) := by
              intro hstrict
              obtain ⟨s0, ls0, b0, idx0, hs0, hl0, hb0, hidx0, hlt0⟩ := bounded_sound hstrict hk
              rw [hs] at hs0; cases hs0
              rw [hl] at hl0; cases hl0
              rw [hb] at hb0; cases hb0
              rw [hidx] at hidx0; cases hidx0
              have hidxLt : idx < ls.length := by simp at hlt0; omega
              exact { hew with idxLt := hidxLt, lenEq := by rw [placeAt_length]; omega }
            split at hatom
            · cases hatom
            · obtain ⟨src, hmem, hsel⟩ := List.mem_flatMap.mp hatom
              have hcond' : ∀ c, src.cond = some c → tagHolds .truthy (ρ c) = !src.negated := by
                intro c hc
                have hceq := everyOverwrittenList_cond hsel
                rw [← hceq.1] at hc
                rw [← hceq.2]
                exact hcond c hc
              exact (everyOverwrittenList_holds hew hib hisView hvals (knownOf_holds hk.2.2.2.2.2) hk hh hρ hs hki hsel
                (hk.2.2.2.2.2 src hmem hcond')).1
    · cases htypes
  · cases htypes


/-! ## Quantified invariants across dense-append writes

A bounded write `a[i] = v` with `i = a.length` allocates one fresh cell at
`h.length` holding `v` and replaces only `a`'s spine cell `target` with
`placeAt xs xs.length h.length`, leaving every existing location `l ≠ target`
unchanged (`DenseAppendHeap`). Any non-array-spine location (fields, cells,
element cells, view spines) is untouched by role disjointness; any array spine
separated from `target` by `knowledgeQuery` or by the type-directed separation
of spines (`HeapExpressionRules.typesSpineApart`) is likewise untouched. On that transition:
- `element v a i` holds;
- facts reading only locations untouched by `target` survive;
- a quantified fact `every s [] stop body` over `a` (with `i ≤ stop`) keeps its
  prefix at `.value i`, and extends to `.length s` when `body` holds of `v` at `i`;
- a quantified fact `every s [] stop body` over an array `s` apart from `a`
  referencing `a` in parallel (with `i ≤ stop` and a non-`undefined` element
  binding `element r s i`) extends to `.length a` (and `.length s` where
  `s.length ≤ i + 1`) when `body` holds of `(r, v)` at `i`. -/

/-- The homogeneous element type of a writable or readonly array type. -/
abbrev arrayElemType := @HeapExpressionRules.arrayElemType

/-- An element stored in a homogeneous array of element type `E` satisfies
`meaning G E` two levels below the array's budget. -/
abbrev arrayElemType_sound := @HeapExpressionRules.arrayElemType_sound

abbrev arrayElemType_obj := @HeapExpressionRules.arrayElemType_obj

/-! ### Dense-append heap transition -/

/-- The heap transition of a dense append (`a[a.length] = v` or `a.push(v)`):
only the spine cell `target` changes (growing by one cell at `fresh` holding
`value`), and every other location below `h.length` is unchanged. -/
structure DenseAppendHeap (h h' : Heap) (target fresh : Nat) (xs : List (Option Nat)) (value : Val) : Prop where
  target_lt : target < h.length
  old_spine : h[target]? = some (.arr xs)
  new_spine : h'[target]? = some (.arr (placeAt xs xs.length fresh))
  fresh_val : h'[fresh]? = some value
  kept : ∀ l, l < h.length → l ≠ target → h'[l]? = h[l]?

theorem readPath_denseAppend {n : Nat} {W : WorldT n} {h h' : Heap} {target fresh : Nat}
    {xs : List (Option Nat)} {value : Val}
    (hda : DenseAppendHeap h h' target fresh xs value) (hh : HeapOk n W h)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array))) :
    ∀ {p : List String} {v w : Val}, p.all (· != "[]") = true → RefsOk W v → readPath h v p = some w → readPath h' v p = some w
  | [], _, _, _, _, hr => hr
  | f :: q, v, w, hp, hv, hr => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hp
    cases v with
    | objAt fs cd oid =>
      simp only [readPath] at hr ⊢
      cases hlk : fs.lookup (.str f) with
      | none => simp [hlk] at hr
      | some l =>
        simp only [hlk] at hr ⊢
        cases hu : h[l]? with
        | none => simp [hu] at hr
        | some u =>
          simp only [hu] at hr
          have hsr : SlotRole (.str f) (roleAt W l) := hv _ (refs_obj_slot_mem hlk)
          have hne : l ≠ target := by
            intro heq; subst heq; obtain ⟨ot, htarg'⟩ := htarg; rw [htarg'] at hsr
            simp [SlotRole, arraySpineKey] at hsr
            exact hp.1 hsr
          have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hu).1
          rw [hda.kept l hlt hne, hu]
          obtain ⟨r, hrw⟩ := slotRole_some hsr
          obtain ⟨u', hu', hsh⟩ := hh.2 l r hrw
          rw [hu] at hu'; cases hu'
          exact readPath_denseAppend hda hh htarg hp.2 hsh.2 hr
    | _ => simp [readPath] at hr

theorem readGuard_denseAppend {n : Nat} {W : WorldT n} {h h' : Heap} {target fresh : Nat}
    {xs : List (Option Nat)} {value : Val}
    (hda : DenseAppendHeap h h' target fresh xs value) (hh : HeapOk n W h)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array))) :
    ∀ {p : List String} {v w : Val}, p.all (· != "[]") = true → RefsOk W v → readGuard h v p = some w → readGuard h' v p = some w
  | [], _, _, _, _, hr => hr
  | f :: q, v, w, hp, hv, hr => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at hp
    cases v with
    | objAt fs cd oid =>
      simp only [readGuard] at hr ⊢
      cases hlk : fs.lookup (.str f) with
      | none =>
        simp only [hlk] at hr ⊢
        split at hr
        · rename_i hpr
          simp only [hpr, ite_true]
          exact readGuard_denseAppend hda hh htarg hp.2 (fun _ h => by simp [refs] at h) hr
        · cases hr
      | some l =>
        simp only [hlk] at hr ⊢
        cases hu : h[l]? with
        | none => simp [hu] at hr
        | some u =>
          simp only [hu] at hr
          have hsr : SlotRole (.str f) (roleAt W l) := hv _ (refs_obj_slot_mem hlk)
          have hne : l ≠ target := by
            intro heq; subst heq; obtain ⟨ot, htarg'⟩ := htarg; rw [htarg'] at hsr
            simp [SlotRole, arraySpineKey] at hsr
            exact hp.1 hsr
          have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hu).1
          rw [hda.kept l hlt hne, hu]
          obtain ⟨r, hrw⟩ := slotRole_some hsr
          obtain ⟨u', hu', hsh⟩ := hh.2 l r hrw
          rw [hu] at hu'; cases hu'
          exact readGuard_denseAppend hda hh htarg hp.2 hsh.2 hr
    | _ => simp [readGuard] at hr

theorem elemCell_denseAppend {n : Nat} {W : WorldT n} {h h' : Heap} {target fresh st l : Nat}
    {xs ls : List (Option Nat)} {value : Val}
    (hda : DenseAppendHeap h h' target fresh xs value) (hh : HeapOk n W h)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (hls : h[st]?.bind spineEntries = some ls) (hl : some l ∈ ls) :
    h'[l]? = h[l]? := by
  obtain ⟨⟨ol, hrole⟩, hlt⟩ := hh.entries_cells hls hl
  obtain ⟨ot, htarg'⟩ := htarg
  exact hda.kept l hlt (fun heq => by subst heq; rw [htarg'] at hrole; cases hrole)

theorem viewSpine_denseAppend {n : Nat} {W : WorldT n} {h h' : Heap} {target fresh st : Nat}
    {xs : List (Option Nat)} {value w : Val}
    (hda : DenseAppendHeap h h' target fresh xs value) (hh : HeapOk n W h)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (hw : RefsOk W w) (he : elementsOf w = some st) (hns : Footprints.spineOf w = none) :
    h'[st]? = h[st]? := by
  cases w with
  | objAt fs cd oid =>
    simp only [Footprints.spineOf, Footprints.fieldsOf] at hns
    simp only [elementsOf, hns] at he
    cases cd with
    | view s f m =>
      cases he
      have hmem : Ref.view st f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view st f m) oid) := by
        simp [refs]
      obtain ⟨buf, ov, hvr⟩ := (hw _ hmem).2
      obtain ⟨ot, htarg'⟩ := htarg
      have hne : st ≠ target := fun heq => by subst heq; rw [htarg'] at hvr; cases hvr
      have hlt : st < h.length := by
        have hstlt := roleAt_lt hvr
        have hl : h.length = (entries W).length := by simpa using hh.1.1
        omega
      exact hda.kept st hlt hne
    | _ => simp at he
  | _ => simp [elementsOf] at he

/-! ### Dense-append framing and `IndexFact.every` extension -/

/-- Whether the array spine of `(s, p)` is provably distinct from `a`'s spine
`target`, by separation evidence (`knowledgeQuery`) or by the types along the
two paths (`HeapExpressionRules.typesPathSpinesApart`, at a path of at most two
fields, the depth the step budget of a write covers). -/
@[nospecialize] def spineDisjointFromA [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a : Nat) (s : Nat) (p : List String) : Bool :=
  (Footprints.knowledgeQuery k).disjoint (.field a arraySpineKey) (.path s p arraySpineKey) ||
    (decide (p.length ≤ 2) && HeapExpressionRules.typesPathSpinesApart G Γ a [] s p)

/-- Whether every element of array slot `s` has an array spine apart from `a`'s
spine `target` by type (`HeapExpressionRules.typesSpineApart`). -/
@[nospecialize] def elemSpinesDisjointFromA [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (a s : Nat) : Bool :=
  match Γ[a]?, Γ[s]? with
  | some R_a, some R => match arrayElemType G R with
    | some E_s => HeapExpressionRules.typesSpineApart G R_a E_s
    | none => false
  | _, _ => false

/-- Whether a term's value is preserved by a dense append on `a` (which modifies
only `target`, an array spine). -/
@[nospecialize] def termKeptByDenseAppend [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a : Nat) (t : Term) : Bool :=
  t.atEntry || (t.path.all (· != "[]") && match t.kind with
    | .value | .strLength | .view | .bitMask _ => true
    | .length => spineDisjointFromA G Γ k a t.slot t.path)

/-- Whether a quantified body clause over array slot `s` is preserved at existing
indices (`j < xs.length` when `allowParallelA` holds) across a dense append on
`a`. -/
@[nospecialize] def bodyClauseKeptByDenseAppend [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a : Nat) (s : Nat) (allowParallelA : Bool) (B : BodyClause) : Bool :=
  let aCls := HeapLinks.aliases k.links a
  B.targets.all (fun
    | .self ep => ep.all (· != "[]")
    | .parallel s' p' sh ep => p'.all (· != "[]") && ep.all (· != "[]") &&
        sh.terms.all (fun p => termKeptByDenseAppend G Γ k a p.1) &&
        ((allowParallelA && p'.isEmpty && aCls.contains s' && sh.isZero) || spineDisjointFromA G Γ k a s' p')) &&
  B.vars.all (fun
    | .index | .elem | .offset _ => true
    | .free t => termKeptByDenseAppend G Γ k a t
    | .project k' ep => ep.all (· != "[]") && (k' != .length || (ep.isEmpty && elemSpinesDisjointFromA G Γ a s))
    | .parallel s' p' sh k' ep => p'.all (· != "[]") && ep.all (· != "[]") &&
        sh.terms.all (fun p => termKeptByDenseAppend G Γ k a p.1) &&
        ((allowParallelA && p'.isEmpty && aCls.contains s' && sh.isZero) || spineDisjointFromA G Γ k a s' p') &&
        (k' != .length || (p'.isEmpty && ep.isEmpty && elemSpinesDisjointFromA G Γ a s')))

/-- The guard tags that hold once `¬ tag.holds (ρ g)` is assumed: the complement
of `tag` on the empty path of every slot linked to `g`. -/
def guardFalseTags (k : Knowledge) (g : Nat) (tag : GuardTag) : Nat → List String → GuardTag → Bool :=
  let r := HeapLinks.rep (HeapLinks.classes k.links)
  fun s p t => p.isEmpty && t == tag.complement && r s == r g

/-- Assume `¬ tag.holds (ρ g)`: add, for each unconditional atom of `k`, the
fact `releaseFact` leaves once every guard `(s, [], tag)` over a slot linked
to `g` is released, at any depth of the fact's guards. -/
def assumeGuardFalse (k : Knowledge) (g : Nat) (tag : GuardTag) : Knowledge :=
  let gft := guardFalseTags k g tag
  let extra := k.indices.filterMap fun a => match a.cond with
    | none => (releaseFact gft (fun s p => (s, p)) a.fact).map
        fun F => ({ fact := F } : IndexAtom)
    | some _ => none
  if extra.isEmpty then k else { k with indices := k.indices ++ extra.filter (!k.indices.contains ·) }

private theorem GuardTag.complement_holds_of_not {t : GuardTag} {v : Val}
    (h : ¬ t.holds v) : t.complement.holds v := by
  cases t <;> simp_all [GuardTag.complement, GuardTag.holds]

private theorem assumeGuardFalse_holds {k : Knowledge} {g : Nat} {tag : GuardTag} {ρ : Env} {h : Heap}
    (hk : Holds k ε ρ h) (hng : ¬ tag.holds (ρ g)) : Holds (assumeGuardFalse k g tag) ε ρ h := by
  unfold assumeGuardFalse
  dsimp only
  split
  · exact hk
  · refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha hc => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hk.2.2.2.2.2 a ha hc
    · have ha' := (List.mem_filter.mp ha).1
      obtain ⟨b, hb, hbm⟩ := List.mem_filterMap.mp ha'
      have hrep := HeapLinks.rep_eq (HeapLinks.classes_one hk.2.2.1)
      cases hbc : b.cond with
      | some _ => simp [hbc] at hbm
      | none =>
        have hbf := hk.2.2.2.2.2 b hb (fun _ hc' => by rw [hbc] at hc'; cases hc')
        simp only [hbc] at hbm
        obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.mp hbm
        refine releaseFact_holds (ld := fun s p => (s, p)) (fun _ _ => rfl) ?_ hF hbf
        intro s p t ht
        simp only [guardFalseTags, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at ht
        obtain ⟨⟨rfl, rfl⟩, hreq⟩ := ht
        have hsg : ρ s = ρ g := by rw [← hrep s, hreq, hrep g]
        exact ⟨ρ s, rfl, hsg ▸ GuardTag.complement_holds_of_not hng⟩

/-- Peel leading empty-path slot guards from a fact. -/
def peelSlotGuards : IndexFact → List (Nat × GuardTag) × IndexFact
  | .guarded g [] tag B =>
    let (gs, core) := peelSlotGuards B
    ((g, tag) :: gs, core)
  | F => ([], F)

/-- Re-wrap a fact with leading empty-path slot guards. -/
def wrapSlotGuards (gs : List (Nat × GuardTag)) (F : IndexFact) : IndexFact :=
  gs.foldr (fun (g, tag) acc => .guarded g [] tag acc) F

private theorem peelSlotGuards_wrap :
    ∀ {F core : IndexFact} {gs : List (Nat × GuardTag)},
      peelSlotGuards F = (gs, core) → wrapSlotGuards gs core = F
  | .guarded g [] tag B, core, gs, h => by
    simp only [peelSlotGuards] at h
    cases hp : peelSlotGuards B with
    | mk gs' core' =>
      rw [hp] at h; cases h
      show IndexFact.guarded g [] tag (wrapSlotGuards gs' core') = .guarded g [] tag B
      rw [peelSlotGuards_wrap hp]
  | .guarded _ (_ :: _) _ _, _, _, h => by simp [peelSlotGuards] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .index _, _, _, h | .length _ _, _, _, h | .bound _ _ _, _, _, h | .int _, _, _, h
  | .pastSafe _, _, _, h | .linear _, _, _, h | .either _ _, _, _, h | .element _ _ _, _, _, h
  | .fieldRead _ _ _, _, _, h | .every _ _ _ _ _, _, _, h | .atIndex _ _ _ _ _, _, _, h
  | .apart _ _ _ _, _, _, h | .spineApart _ _ _ _, _, _, h | .elemSpineApart _ _ _ _, _, _, h | .bufferApart _ _ _ _, _, _, h | .same _ _, _, _, h => by
    simp [peelSlotGuards] at h; obtain ⟨rfl, rfl⟩ := h; rfl

private theorem wrapSlotGuards_elim {gs : List (Nat × GuardTag)} {F G : IndexFact}
    {k : Knowledge} {ρ : Env} {h h' : Heap}
    (hk : Holds k ε ρ h) (hF : (wrapSlotGuards gs F).HoldsAt ε ρ h)
    (hstep : Holds (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k) ε ρ h →
      (∀ p ∈ gs, ¬ p.2.holds (ρ p.1)) →
      F.HoldsAt ε ρ h → G.HoldsAt ε ρ h') :
    (wrapSlotGuards gs G).HoldsAt ε ρ h' := by
  induction gs generalizing k with
  | nil => exact hstep hk (fun _ h => by cases h) hF
  | cons p rest ih =>
    obtain ⟨g, tag⟩ := p
    obtain ⟨v, hv, hor⟩ := hF
    simp only [readGuard, Option.some.injEq] at hv; subst hv
    by_cases htg : tag.holds (ρ g)
    · exact ⟨ρ g, rfl, .inl htg⟩
    · refine ⟨ρ g, rfl, .inr ?_⟩
      exact ih (assumeGuardFalse_holds hk htg) (hor.resolve_left htg) fun hk' hrest hF' =>
        hstep hk' (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact htg
          · exact hrest q hq') hF'

/-- Whether an index fact is preserved across a dense append on `a`. -/
@[nospecialize] def factKeptByDenseAppend [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a : Nat) : IndexFact → Bool
  | .linear F => F.vars.all (termKeptByDenseAppend G Γ k a)
  | .guarded g [] tag B => factKeptByDenseAppend G Γ (assumeGuardFalse k g tag) a B
  | .guarded _ p _ B => p.all (· != "[]") && factKeptByDenseAppend G Γ k a B
  | .either A B => factKeptByDenseAppend G Γ k a A && factKeptByDenseAppend G Γ k a B
  | .element _ x idx =>
    ((HeapLinks.aliases k.links a).contains x || spineDisjointFromA G Γ k a x []) &&
    idx.terms.all (fun p => termKeptByDenseAppend G Γ k a p.1)
  | .every s [] start stop body =>
    spineDisjointFromA G Γ k a s [] &&
      start.base.all (termKeptByDenseAppend G Γ k a) &&
      stop.base.all (termKeptByDenseAppend G Γ k a) &&
      body.all (bodyClauseKeptByDenseAppend G Γ k a s false)
  | .atIndex s [] idx _ body =>
    spineDisjointFromA G Γ k a s [] && idx.terms.all (fun p => termKeptByDenseAppend G Γ k a p.1) &&
      bodyClauseKeptByDenseAppend G Γ k a s false (.clause body)
  | _ => false

/-- Guard tags from `guardTags k`, `valuesAt G Γ k`, and any assumed-false leading guards `gs`. -/
@[nospecialize] def denseTags [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge)
    (gs : List (Nat × GuardTag) := []) : Nat → List String → GuardTag → Bool :=
  let r := HeapLinks.rep (HeapLinks.classes k.links)
  fun s p t => guardTags k s p t ||
    (p.isEmpty && (gs.any (fun (g, tg) => tg.complement == t && r s == r g) ||
      match HeapExpressionRules.valuesAt G Γ k s with
      | some V => onlyTag V t
      | none => false))

/-- Whether slot `r` is known not to hold `undefined` (by `valuesAt`). -/
@[nospecialize] def slotNotUndef [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) (r : Nat) : Bool :=
  match HeapExpressionRules.valuesAt G Γ k r with
  | some V => onlyTag V .notUndef
  | none => false

/-- Resolve a parallel array `(s', p')` at the appended index `i`: either the
newly written value `v` when `s'` aliases `a` (and `parWritten = some v`), or a
non-`undefined` element binding `element r' s' i` on an array apart from `a`. -/
@[nospecialize] def resolveParallelAppend [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (a : Nat) (aCls : List Nat) (i : Nat)
    (parWritten : Option Nat) (s' : Nat) (p' : List String) : Option Nat :=
  if p'.isEmpty then
    match parWritten with
    | some v =>
      if aCls.contains s' then some v
      else match parallelSlot K k.links k.indices s' [] i with
        | some r' => if slotNotUndef G Γ k r' && spineDisjointFromA G Γ k a s' [] then some r' else none
        | none => none
    | none =>
      match parallelSlot K k.links k.indices s' [] i with
      | some r' => if slotNotUndef G Γ k r' && spineDisjointFromA G Γ k a s' [] then some r' else none
      | none => none
  else none

/-- Resolve a direct projection `kd` (at empty element path `[]`) of an array/view
`s'` apart from `a` at index `i` from `atIndex` equalities in `k.indices`,
checking that any resolved term survives the dense append on `a`. -/
@[nospecialize] def atIndexAppendVal [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (a s' i : Nat) (kd : Term.Kind) : Option (Term ⊕ Int) :=
  if spineDisjointFromA G Γ k a s' [] && (kd != .length || elemSpinesDisjointFromA G Γ a s') then
    match atIndexTermOrConst K k.links k.indices s' [] i kd with
    | some (.inl rhs) => if termKeptByDenseAppend G Γ k a rhs then some (.inl rhs) else none
    | some (.inr c) => some (.inr c)
    | none => none
  else none

/-- Instantiate a bound variable at the appended index `i`, using `selfSlot` (or
`atIndexAppendVal` on `selfS` when apart from `a`) for the quantified array's
element and `resolveParallelAppend` (or `atIndexAppendVal`) for parallel arrays. -/
@[nospecialize] def boundForAppend [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (a : Nat) (aCls : List Nat) (i selfS : Nat)
    (selfSlot : Option Nat) (parWritten : Option Nat) : Bound → Option (Term ⊕ Int)
  | .index => some (.inl (.value i))
  | .elem =>
    match selfSlot with
    | some r => some (.inl (.value r))
    | none => atIndexAppendVal K G Γ k a selfS i .value
  | .offset _ => none
  | .project kd ep =>
    match selfSlot with
    | some r => some (.inl (.now kd r ep))
    | none => if ep.isEmpty then atIndexAppendVal K G Γ k a selfS i kd else none
  | .parallel s' p' sh kd ep =>
    if !sh.isZero then none else
    match resolveParallelAppend K G Γ k a aCls i parWritten s' p' with
    | some r' => some (.inl (.now kd r' ep))
    | none => if p'.isEmpty && ep.isEmpty then atIndexAppendVal K G Γ k a s' i kd else none
  | .free t => some (.inl t)

/-- Instantiate a `BodyClause` at the appended index `i` into an `IndexFact`. -/
@[nospecialize] def bodyClauseForAppend [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (a : Nat) (aCls : List Nat) (i selfS : Nat)
    (selfSlot : Option Nat) (parWritten : Option Nat) : BodyClause → Option IndexFact
  | .clause c =>
    (c.mapVarsOrConst (boundForAppend K G Γ k a aCls i selfS selfSlot parWritten)).map LinearClause.toIndexFact
  | .guarded (.self ep) tag b =>
    if ep.isEmpty && spineDisjointFromA G Γ k a selfS [] && atIndexTag K k.links k.indices selfS [] i tag then
      some (.linear (.le [] 0))
    else match selfSlot with
      | some r => (bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten b).map (.guarded r ep tag)
      | none => if ep.isEmpty then bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten b else none
  | .guarded (.parallel s' p' sh ep) tag b =>
    if !sh.isZero then none
    else if ep.isEmpty && p'.isEmpty && spineDisjointFromA G Γ k a s' [] && atIndexTag K k.links k.indices s' [] i tag then
      some (.linear (.le [] 0))
    else do
      let r' ← resolveParallelAppend K G Γ k a aCls i parWritten s' p'
      let b' ← bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten b
      pure (.guarded r' ep tag b')
  | .either A B =>
    match bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten A,
          bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten B with
    | some A', some B' => some (.either A' B')
    | some A', none => some A'
    | none, some B' => some B'
    | none, none => none

/-- Translate a `Bound` variable from a clause over `a` (with `selfSlot` at `i`) into a `Bound`
variable over a single parallel array in class `s'Cls` at index `i`. -/
def boundForAtIndex (s'Cls : List Nat) (i selfSlot : Nat) : Bound → Option Bound
  | .index => some (.free (.value i))
  | .elem => some (.free (.value selfSlot))
  | .offset _ => none
  | .project kd ep => some (.free (.now kd selfSlot ep))
  | .parallel s'' [] sh kd ep =>
    if sh.isZero && s'Cls.contains s'' then some (if ep.isEmpty && kd == .value then .elem else .project kd ep)
    else none
  | .parallel _ (_ :: _) _ _ _ => none
  | .free t => some (.free t)

/-- Whether every arm of a linear body clause reads the array element (forcing a present cell). -/
def clauseReadsElem : LinearClause Bound → Bool
  | .atom F => F.vars.any fun | .elem | .project _ _ => true | _ => false
  | .either A B => clauseReadsElem A && clauseReadsElem B

/-- Express a body clause over `a` referencing a single parallel array `s'` apart from `a`
at index `i` as a guarded `atIndex` fact on `s'`, so both `element` witnesses and covering
interval `every` facts on `s'` can discharge it without an unconditional `element` read.

The guard's tag is one `undefined` does not meet (`holdsUndef = false`): an
`atIndex` guard is met at a hole when its tag holds of `undefined`, while a
body clause's guard needs a present cell, so only such a tag carries the
`atIndex` fact back to the body clause. The `atIndex` form guards the
element's own value and carries an unguarded linear body, so the parallel
guard reads `s'[i]` directly (empty element path, `s'` a slot) over a
linear clause. -/
@[nospecialize] def bodyClauseAsAtIndex [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a i selfSlot : Nat) : BodyClause → Option IndexFact
  | .guarded (.self ep) tag b =>
    (bodyClauseAsAtIndex G Γ k a i selfSlot b).map (.guarded selfSlot ep tag)
  | .guarded (.parallel s' [] sh []) tag (.clause c) =>
    if sh.isZero && !tag.holdsUndef && spineDisjointFromA G Γ k a s' [] then
      let s'Cls := HeapLinks.aliases k.links s'
      match c.mapVars (boundForAtIndex s'Cls i selfSlot) with
      | some c' => if clauseReadsElem c' then some (.atIndex s' [] (.ofSlot i) (some tag) c') else none
      | none => none
    else none
  | _ => none

/-- Whether every clause in `body` instantiates at the appended index `i`, is
entailed by `k` (via `indicesCheckWith`), and survives the dense append on `a`
(`factKeptByDenseAppend`). -/
@[nospecialize] def bodyHoldsAtAppend [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (gs : List (Nat × GuardTag)) (a : Nat) (aCls : List Nat)
    (i selfS : Nat) (selfSlot : Option Nat) (parWritten : Option Nat) (body : List BodyClause) : Bool :=
  let tags := denseTags G Γ k gs
  let M := HeapLinks.aliases k.links
  body.all fun B =>
    let direct := match bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten B with
      | some F =>
        indicesCheckWith tags M k.links k.indices [{ fact := F }] none &&
          factKeptByDenseAppend G Γ k a F
      | none => false
    direct || (parWritten.isNone && match selfSlot with
      | some r => (match bodyClauseAsAtIndex G Γ k a i r B with
        | some F =>
          indicesCheckWith tags M k.links k.indices [{ fact := F }] none &&
            factKeptByDenseAppend G Γ k a F
        | none => false)
      | none => false)

/-- Whether a quantified body references any array of `aCls` in parallel. -/
def bodyMentionsParallel (aCls : List Nat) (body : List BodyClause) : Bool :=
  body.any fun B =>
    B.targets.any (fun | .parallel s' [] _ _ => aCls.contains s' | _ => false) ||
    B.vars.any (fun | .parallel s' [] _ _ _ => aCls.contains s' | _ => false)

def knownAfterGuards (K : Linear.Known Term) (gs : List (Nat × GuardTag)) (k' : Knowledge) : Linear.Known Term :=
  if gs.isEmpty then K else knownOf k'.indices

/-- The slot of a present, non-`undefined` element `s[i]` known before the
append (`parallelSlot`, `slotNotUndef`). -/
@[nospecialize] def appendSelfSlot [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (s i : Nat) : Option Nat :=
  match parallelSlot K k.links k.indices s [] i with
  | some r => if slotNotUndef G Γ k r then some r else none
  | none => none

/-- Core index atoms produced and preserved by appending `v` at index `i` (where
`a.length = i`) to array `a`, shared by dense-append writes (`a[i] = v`) and
single-element `push` (`a.push(v)`):
1. `element v a i`;
2. `atIndex a i` with each tag every value of `v` meets (`onlyTag`);
3. facts of `k` untouched by `a`'s spine (`factKeptByDenseAppend`);
4. for each unconditional (optionally slot-guarded) `every s [] start stop body`
   with `start` kept and `i ≤ stop`:
   - when `s` aliases `a`, preserves the interval `[start, i)` and extends to
     `[start, s.length)` when `v` satisfies `body` at `i`;
   - when `s` is apart from `a` and `body` references `a` in parallel, extends
     to `[start, a.length)` (and `[start, s.length)` when `s.length ≤ i + 1`)
     when `body` holds at `i` with `a[i] = v` and `s[i]` the slot of a present
     `element r s i` (`selfSlot`) or read through `s`'s known facts at `i`. -/
@[nospecialize] def denseAppendAtomsCore [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a i v : Nat) : List IndexAtom :=
  let K := knownOf k.indices
  let aCls := HeapLinks.aliases k.links a
  let elemAtom : IndexAtom := { fact := .element v a (.ofSlot i) }
  let tagAtIndex : List IndexAtom :=
    match HeapExpressionRules.valuesAt G Γ k v with
    | some V =>
      ([GuardTag.null, .tru, .fls].filter (onlyTag V)).map fun tag =>
        { fact := .atIndex a [] (.ofSlot i) (some tag) (.atom (.le [] (-1))) }
    | none => []
  let keptAtoms := k.indices.filter fun atom => factKeptByDenseAppend G Γ k a atom.fact
  let iB := IndexBound.ofTerm (.value i)
  let everyAtoms := k.indices.flatMap fun atom =>
    if atom.cond.isSome then []
    else
      let (gs, core) := peelSlotGuards atom.fact
      match core with
      | .every s [] start stop body =>
        let k' := gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k
        let K' := knownAfterGuards K gs k'
        if !(start.defined k'.indices && stop.defined k'.indices &&
            start.base.all (termKeptByDenseAppend G Γ k' a) &&
            K'.entails (iB.leFact stop)) then []
        else if aCls.contains s then
          if body.all (bodyClauseKeptByDenseAppend G Γ k' a s true) then
            { fact := wrapSlotGuards gs (.every s [] start iB body) } ::
              (if bodyHoldsAtAppend K' G Γ k' gs a aCls i s (some v) none body then
                [{ fact := wrapSlotGuards gs (.every s [] start (.ofTerm (.length s)) body) }] else [])
          else []
        else if spineDisjointFromA G Γ k' a s [] && bodyMentionsParallel aCls body &&
            body.all (bodyClauseKeptByDenseAppend G Γ k' a s true) then
          if bodyHoldsAtAppend K' G Γ k' gs a aCls i s (appendSelfSlot K' G Γ k' s i) (some v) body then
            { fact := wrapSlotGuards gs (.every s [] start (.ofTerm (.length a)) body) } ::
              (if termDefined k'.indices (.length s) &&
                  K'.entails (.le [(.length s, 1), (.value i, -1)] 1) then
                [{ fact := wrapSlotGuards gs (.every s [] start (.ofTerm (.length s)) body) }] else [])
          else []
        else []
      | _ => []
  (elemAtom :: tagAtIndex ++ keptAtoms ++ everyAtoms).eraseDups

private theorem assumeGuardFalse_eq_of_len {k : Knowledge} {g : Nat} {tag : GuardTag}
    (h : (assumeGuardFalse k g tag).indices.length = k.indices.length) :
    assumeGuardFalse k g tag = k := by
  unfold assumeGuardFalse at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i he; simp [he]
  · rename_i he
    simp only [he]
    simp only [List.length_append] at h
    have hnil : (List.filter (fun x => !k.indices.contains x)
        (k.indices.filterMap fun a => match a.cond with
          | none => (releaseFact (guardFalseTags k g tag) (fun s p => (s, p)) a.fact).map
              fun F => ({ fact := F } : IndexAtom)
          | some _ => none)) = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil, List.append_nil]
    cases k; rfl

@[nospecialize] def spineDisjointFromAQ [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (q : Footprints.SepQuery) (a : Nat) (s : Nat) (p : List String) : Bool :=
  q.disjoint (.field a arraySpineKey) (.path s p arraySpineKey) ||
    (decide (p.length ≤ 2) && HeapExpressionRules.typesPathSpinesApart G Γ a [] s p)

@[nospecialize] def termKeptByDenseAppendQ [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (q : Footprints.SepQuery) (a : Nat) (t : Term) : Bool :=
  t.atEntry || (t.path.all (· != "[]") && match t.kind with
    | .value | .strLength | .view | .bitMask _ => true
    | .length => spineDisjointFromAQ G Γ q a t.slot t.path)

@[nospecialize] def bodyClauseKeptByDenseAppendQ [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (q : Footprints.SepQuery) (aCls : List Nat) (a s : Nat) (allowParallelA : Bool) (B : BodyClause) : Bool :=
  B.targets.all (fun
    | .self ep => ep.all (· != "[]")
    | .parallel s' p' sh ep => p'.all (· != "[]") && ep.all (· != "[]") &&
        sh.terms.all (fun p => termKeptByDenseAppendQ G Γ q a p.1) &&
        ((allowParallelA && p'.isEmpty && aCls.contains s' && sh.isZero) || spineDisjointFromAQ G Γ q a s' p')) &&
  B.vars.all (fun
    | .index | .elem | .offset _ => true
    | .free t => termKeptByDenseAppendQ G Γ q a t
    | .project k' ep => ep.all (· != "[]") && (k' != .length || (ep.isEmpty && elemSpinesDisjointFromA G Γ a s))
    | .parallel s' p' sh k' ep => p'.all (· != "[]") && ep.all (· != "[]") &&
        sh.terms.all (fun p => termKeptByDenseAppendQ G Γ q a p.1) &&
        ((allowParallelA && p'.isEmpty && aCls.contains s' && sh.isZero) || spineDisjointFromAQ G Γ q a s' p') &&
        (k' != .length || (p'.isEmpty && ep.isEmpty && elemSpinesDisjointFromA G Γ a s')))

@[nospecialize] def factKeptByDenseAppendQ [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (q : Footprints.SepQuery) (aCls : List Nat) (a : Nat) : IndexFact → Bool
  | .linear F => F.vars.all (termKeptByDenseAppendQ G Γ q a)
  | .guarded g [] tag B =>
    let k' := assumeGuardFalse k g tag
    let q' := if k'.indices.length == k.indices.length then q else Footprints.knowledgeQuery k'
    factKeptByDenseAppendQ G Γ k' q' aCls a B
  | .guarded _ p _ B => p.all (· != "[]") && factKeptByDenseAppendQ G Γ k q aCls a B
  | .either A B => factKeptByDenseAppendQ G Γ k q aCls a A && factKeptByDenseAppendQ G Γ k q aCls a B
  | .element _ x idx =>
    (aCls.contains x || spineDisjointFromAQ G Γ q a x []) &&
    idx.terms.all (fun p => termKeptByDenseAppendQ G Γ q a p.1)
  | .every s [] start stop body =>
    spineDisjointFromAQ G Γ q a s [] &&
      start.base.all (termKeptByDenseAppendQ G Γ q a) &&
      stop.base.all (termKeptByDenseAppendQ G Γ q a) &&
      body.all (bodyClauseKeptByDenseAppendQ G Γ q aCls a s false)
  | .atIndex s [] idx _ body =>
    spineDisjointFromAQ G Γ q a s [] && idx.terms.all (fun p => termKeptByDenseAppendQ G Γ q a p.1) &&
      bodyClauseKeptByDenseAppendQ G Γ q aCls a s false (.clause body)
  | _ => false

@[nospecialize] def resolveParallelAppendQ [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (q : Footprints.SepQuery) (a : Nat) (aCls : List Nat) (i : Nat)
    (parWritten : Option Nat) (s' : Nat) (p' : List String) : Option Nat :=
  if p'.isEmpty then
    match parWritten with
    | some v =>
      if aCls.contains s' then some v
      else match parallelSlot K k.links k.indices s' [] i with
        | some r' => if slotNotUndef G Γ k r' && spineDisjointFromAQ G Γ q a s' [] then some r' else none
        | none => none
    | none =>
      match parallelSlot K k.links k.indices s' [] i with
      | some r' => if slotNotUndef G Γ k r' && spineDisjointFromAQ G Γ q a s' [] then some r' else none
      | none => none
  else none

@[nospecialize] def atIndexAppendValQ [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (q : Footprints.SepQuery) (a s' i : Nat) (kd : Term.Kind) : Option (Term ⊕ Int) :=
  if spineDisjointFromAQ G Γ q a s' [] && (kd != .length || elemSpinesDisjointFromA G Γ a s') then
    match atIndexTermOrConst K k.links k.indices s' [] i kd with
    | some (.inl rhs) => if termKeptByDenseAppendQ G Γ q a rhs then some (.inl rhs) else none
    | some (.inr c) => some (.inr c)
    | none => none
  else none

@[nospecialize] def boundForAppendQ [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (q : Footprints.SepQuery) (a : Nat) (aCls : List Nat) (i selfS : Nat)
    (selfSlot : Option Nat) (parWritten : Option Nat) : Bound → Option (Term ⊕ Int)
  | .index => some (.inl (.value i))
  | .elem =>
    match selfSlot with
    | some r => some (.inl (.value r))
    | none => atIndexAppendValQ K G Γ k q a selfS i .value
  | .offset _ => none
  | .project kd ep =>
    match selfSlot with
    | some r => some (.inl (.now kd r ep))
    | none => if ep.isEmpty then atIndexAppendValQ K G Γ k q a selfS i kd else none
  | .parallel s' p' sh kd ep =>
    if !sh.isZero then none else
    match resolveParallelAppendQ K G Γ k q a aCls i parWritten s' p' with
    | some r' => some (.inl (.now kd r' ep))
    | none => if p'.isEmpty && ep.isEmpty then atIndexAppendValQ K G Γ k q a s' i kd else none
  | .free t => some (.inl t)

@[nospecialize] def bodyClauseForAppendQ [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (q : Footprints.SepQuery) (a : Nat) (aCls : List Nat) (i selfS : Nat)
    (selfSlot : Option Nat) (parWritten : Option Nat) : BodyClause → Option IndexFact
  | .clause c =>
    (c.mapVarsOrConst (boundForAppendQ K G Γ k q a aCls i selfS selfSlot parWritten)).map LinearClause.toIndexFact
  | .guarded (.self ep) tag b =>
    if ep.isEmpty && spineDisjointFromAQ G Γ q a selfS [] && atIndexTag K k.links k.indices selfS [] i tag then
      some (.linear (.le [] 0))
    else match selfSlot with
      | some r => (bodyClauseForAppendQ K G Γ k q a aCls i selfS selfSlot parWritten b).map (.guarded r ep tag)
      | none => if ep.isEmpty then bodyClauseForAppendQ K G Γ k q a aCls i selfS selfSlot parWritten b else none
  | .guarded (.parallel s' p' sh ep) tag b =>
    if !sh.isZero then none
    else if ep.isEmpty && p'.isEmpty && spineDisjointFromAQ G Γ q a s' [] && atIndexTag K k.links k.indices s' [] i tag then
      some (.linear (.le [] 0))
    else do
      let r' ← resolveParallelAppendQ K G Γ k q a aCls i parWritten s' p'
      let b' ← bodyClauseForAppendQ K G Γ k q a aCls i selfS selfSlot parWritten b
      pure (.guarded r' ep tag b')
  | .either A B =>
    match bodyClauseForAppendQ K G Γ k q a aCls i selfS selfSlot parWritten A,
          bodyClauseForAppendQ K G Γ k q a aCls i selfS selfSlot parWritten B with
    | some A', some B' => some (.either A' B')
    | some A', none => some A'
    | none, some B' => some B'
    | none, none => none

@[nospecialize] def bodyClauseAsAtIndexQ [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (q : Footprints.SepQuery) (a i selfSlot : Nat) : BodyClause → Option IndexFact
  | .guarded (.self ep) tag b =>
    (bodyClauseAsAtIndexQ G Γ k q a i selfSlot b).map (.guarded selfSlot ep tag)
  | .guarded (.parallel s' [] sh []) tag (.clause c) =>
    if sh.isZero && !tag.holdsUndef && spineDisjointFromAQ G Γ q a s' [] then
      let s'Cls := HeapLinks.aliases k.links s'
      match c.mapVars (boundForAtIndex s'Cls i selfSlot) with
      | some c' => if clauseReadsElem c' then some (.atIndex s' [] (.ofSlot i) (some tag) c') else none
      | none => none
    else none
  | _ => none

@[nospecialize] def bodyHoldsAtAppendQ [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (q : Footprints.SepQuery) (gs : List (Nat × GuardTag)) (a : Nat)
    (aCls : List Nat) (i selfS : Nat) (selfSlot : Option Nat) (parWritten : Option Nat) (body : List BodyClause) : Bool :=
  let tags := denseTags G Γ k gs
  let M := HeapLinks.aliases k.links
  body.all fun B =>
    let direct := match bodyClauseForAppendQ K G Γ k q a aCls i selfS selfSlot parWritten B with
      | some F =>
        indicesCheckWith tags M k.links k.indices [{ fact := F }] none &&
          factKeptByDenseAppendQ G Γ k q aCls a F
      | none => false
    direct || (parWritten.isNone && match selfSlot with
      | some r => (match bodyClauseAsAtIndexQ G Γ k q a i r B with
        | some F =>
          indicesCheckWith tags M k.links k.indices [{ fact := F }] none &&
            factKeptByDenseAppendQ G Γ k q aCls a F
        | none => false)
      | none => false)

@[nospecialize] def denseAppendAtomsCoreFast [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a i v : Nat) : List IndexAtom :=
  let K := knownOf k.indices
  let aCls := HeapLinks.aliases k.links a
  let q := Footprints.knowledgeQuery k
  let elemAtom : IndexAtom := { fact := .element v a (.ofSlot i) }
  let tagAtIndex : List IndexAtom :=
    match HeapExpressionRules.valuesAt G Γ k v with
    | some V =>
      ([GuardTag.null, .tru, .fls].filter (onlyTag V)).map fun tag =>
        { fact := .atIndex a [] (.ofSlot i) (some tag) (.atom (.le [] (-1))) }
    | none => []
  let keptAtoms := k.indices.filter fun atom => factKeptByDenseAppendQ G Γ k q aCls a atom.fact
  let iB := IndexBound.ofTerm (.value i)
  let everyAtoms := k.indices.flatMap fun atom =>
    if atom.cond.isSome then []
    else
      let (gs, core) := peelSlotGuards atom.fact
      match core with
      | .every s [] start stop body =>
        let k' := gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k
        let q' := if gs.isEmpty then q else Footprints.knowledgeQuery k'
        let K' := knownAfterGuards K gs k'
        if !(start.defined k'.indices && stop.defined k'.indices &&
            start.base.all (termKeptByDenseAppendQ G Γ q' a) &&
            K'.entails (iB.leFact stop)) then []
        else if aCls.contains s then
          if body.all (bodyClauseKeptByDenseAppendQ G Γ q' aCls a s true) then
            { fact := wrapSlotGuards gs (.every s [] start iB body) } ::
              (if bodyHoldsAtAppendQ K' G Γ k' q' gs a aCls i s (some v) none body then
                [{ fact := wrapSlotGuards gs (.every s [] start (.ofTerm (.length s)) body) }] else [])
          else []
        else if spineDisjointFromAQ G Γ q' a s [] && bodyMentionsParallel aCls body &&
            body.all (bodyClauseKeptByDenseAppendQ G Γ q' aCls a s true) then
          if bodyHoldsAtAppendQ K' G Γ k' q' gs a aCls i s (appendSelfSlot K' G Γ k' s i) (some v) body then
            { fact := wrapSlotGuards gs (.every s [] start (.ofTerm (.length a)) body) } ::
              (if termDefined k'.indices (.length s) &&
                  K'.entails (.le [(.length s, 1), (.value i, -1)] 1) then
                [{ fact := wrapSlotGuards gs (.every s [] start (.ofTerm (.length s)) body) }] else [])
          else []
        else []
      | _ => []
  (elemAtom :: tagAtIndex ++ keptAtoms ++ everyAtoms).eraseDups

private theorem assumeGuardFalse_links (k : Knowledge) (g : Nat) (tag : GuardTag) :
    (assumeGuardFalse k g tag).links = k.links := by
  unfold assumeGuardFalse; dsimp only; split <;> rfl

private theorem factKeptByDenseAppendQ_eq [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a : Nat) (F : IndexFact) :
    factKeptByDenseAppendQ G Γ k (Footprints.knowledgeQuery k) (HeapLinks.aliases k.links a) a F =
      factKeptByDenseAppend G Γ k a F := by
  induction F generalizing k with
  | linear _ => rfl
  | guarded g p tag B ih =>
    cases p with
    | nil =>
      unfold factKeptByDenseAppendQ factKeptByDenseAppend
      dsimp only
      have hlinks : (assumeGuardFalse k g tag).links = k.links := assumeGuardFalse_links k g tag
      split
      · rename_i hlen
        have heq := assumeGuardFalse_eq_of_len (beq_iff_eq.mp hlen)
        rw [heq]
        exact ih k
      · rw [← hlinks]
        exact ih (assumeGuardFalse k g tag)
    | cons _ _ =>
      unfold factKeptByDenseAppendQ factKeptByDenseAppend
      rw [ih k]
  | either A B ihA ihB =>
    unfold factKeptByDenseAppendQ factKeptByDenseAppend
    rw [ihA k, ihB k]
  | element _ _ _ => rfl
  | every s p _ _ _ => cases p <;> rfl
  | atIndex s p _ _ _ => cases p <;> rfl
  | _ => rfl

private theorem bodyClauseForAppendQ_eq [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (a : Nat) (aCls : List Nat) (i selfS : Nat)
    (selfSlot parWritten : Option Nat) (B : BodyClause) :
    bodyClauseForAppendQ K G Γ k (Footprints.knowledgeQuery k) a aCls i selfS selfSlot parWritten B =
      bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten B := by
  induction B with
  | clause _ => rfl
  | guarded tgt tag b ih =>
    cases tgt with
    | self ep =>
      unfold bodyClauseForAppendQ bodyClauseForAppend
      rw [ih]; rfl
    | parallel s' p' sh ep =>
      unfold bodyClauseForAppendQ bodyClauseForAppend
      rw [ih]; rfl
  | either A B ihA ihB =>
    unfold bodyClauseForAppendQ bodyClauseForAppend
    rw [ihA, ihB]

private theorem bodyClauseAsAtIndexQ_eq [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a i selfSlot : Nat) (B : BodyClause) :
    bodyClauseAsAtIndexQ G Γ k (Footprints.knowledgeQuery k) a i selfSlot B =
      bodyClauseAsAtIndex G Γ k a i selfSlot B := by
  induction B with
  | guarded tgt tag b ih =>
    cases tgt with
    | self _ =>
      unfold bodyClauseAsAtIndexQ bodyClauseAsAtIndex
      rw [ih]
    | parallel s' p' sh ep =>
      cases p' <;> cases ep <;> cases b <;> rfl
  | _ => rfl

private theorem bodyHoldsAtAppendQ_eq [DecidableEq ι] (K : Linear.Known Term) (G : NormalGraph ι)
    (Γ : List (Ty ι)) (k : Knowledge) (gs : List (Nat × GuardTag)) (a : Nat)
    (i selfS : Nat) (selfSlot parWritten : Option Nat) (body : List BodyClause) :
    bodyHoldsAtAppendQ K G Γ k (Footprints.knowledgeQuery k) gs a (HeapLinks.aliases k.links a) i selfS selfSlot parWritten body =
      bodyHoldsAtAppend K G Γ k gs a (HeapLinks.aliases k.links a) i selfS selfSlot parWritten body := by
  unfold bodyHoldsAtAppendQ bodyHoldsAtAppend
  refine congrArg (fun f => body.all f) (funext fun B => ?_)
  simp only [bodyClauseForAppendQ_eq, bodyClauseAsAtIndexQ_eq, factKeptByDenseAppendQ_eq]

@[csimp] theorem denseAppendAtomsCore_eq_fast : @denseAppendAtomsCore = @denseAppendAtomsCoreFast := by
  funext ι _ G Γ k a i v
  unfold denseAppendAtomsCore denseAppendAtomsCoreFast
  dsimp only
  congr 1; congr 1
  · congr 1; congr 1
    funext atom
    exact (factKeptByDenseAppendQ_eq G Γ k a atom.fact).symm
  · refine congrArg (fun f => k.indices.flatMap f) (funext fun atom => ?_)
    split
    · rfl
    · cases peelSlotGuards atom.fact with
      | mk gs core =>
        cases core with
        | every s p start stop body =>
          cases p with
          | cons _ _ => rfl
          | nil =>
            dsimp only
            have hl' : (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k).links = k.links := by
              induction gs generalizing k with
              | nil => rfl
              | cons p rest ih => exact (ih _).trans (assumeGuardFalse_links k p.1 p.2)
            have hq' : (if gs.isEmpty then Footprints.knowledgeQuery k
                else Footprints.knowledgeQuery (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k)) =
                Footprints.knowledgeQuery (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k) := by
              cases gs <;> rfl
            rw [hq']
            have hbc : bodyClauseKeptByDenseAppendQ G Γ
                (Footprints.knowledgeQuery (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k))
                (HeapLinks.aliases k.links a) a s true =
                bodyClauseKeptByDenseAppend G Γ
                (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k) a s true :=
              funext fun b => by unfold bodyClauseKeptByDenseAppendQ bodyClauseKeptByDenseAppend; rw [hl']; rfl
            have hbh1 := bodyHoldsAtAppendQ_eq (knownAfterGuards (knownOf k.indices) gs (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k))
              G Γ (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k) gs a i s (some v) none body
            have hbh2 := bodyHoldsAtAppendQ_eq (knownAfterGuards (knownOf k.indices) gs (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k))
              G Γ (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k) gs a i s
              (appendSelfSlot (knownAfterGuards (knownOf k.indices) gs (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k)) G Γ
                (gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k) s i) (some v) body
            rw [hl'] at hbh1 hbh2
            simp only [hbc, hbh1, hbh2]
            rfl
        | _ => rfl
/-- The index atoms a dense-append bounded write `a[i] = v` (with `a.length ≤ i`
entailed by `k`) produces and preserves (`denseAppendAtomsCore`). -/
@[nospecialize] def denseAppendAtoms [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (a i v : Nat) : List IndexAtom :=
  match Γ[a]? with
  | none => []
  | some R =>
    match writableElement G R with
    | none => []
    | some _ =>
      let K := knownOf k.indices
      let aCls := HeapLinks.aliases k.links a
      let iCls := HeapLinks.aliases k.links i
      if !(aCls.any fun a' => iCls.any fun i' => K.entails (.le [(.length a', 1), (.value i', -1)] 0)) then
        []
      else denseAppendAtomsCore G Γ k a i v

private theorem spineDisjointFromA_ne [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {a s target st m : Nat} {p : List String}
    {W : WorldT (m + 4)} {ρ : Env} {h : Heap} {w : Val}
    (he : EnvOk G Γ ρ (m + 4) W) (hk : Holds k ε ρ h) (hh : HeapOk (m + 4) W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hrp : readPath h (ρ s) p = some w) (hsw : Footprints.spineOf w = some st)
    (hdisj : spineDisjointFromA G Γ k a s p = true) : st ≠ target := by
  simp only [spineDisjointFromA, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdisj
  rcases hdisj with hq | ⟨hp, hty⟩
  · intro heq; subst heq
    have hlt := refsOk_spineOf_lt hh (Footprints.readPath_refs hh p (hρ s) hrp) hsw
    have hma : (Footprints.Region.field a arraySpineKey).mem ρ h st = true := by
      simpa [Footprints.Region.mem, Footprints.spineOf] using hsa
    have hms : (Footprints.Region.path s p arraySpineKey).mem ρ h st = true := by
      simp [Footprints.Region.mem, hrp]; simpa [Footprints.spineOf] using hsw
    exact Footprints.knowledgeQuery_sound hk hh hρ _ _ st hlt hq hma hms
  · exact Ne.symm (HeapExpressionRules.typesPathSpinesApart_sound (p := []) he hh hρ (by simp) (by omega) hty
      (by simp [readPath]) hrp hsa hsw)

private theorem elementsOf_denseAppend_eq [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {a s target fresh st m : Nat} {p : List String}
    {W : WorldT (m + 4)} {ρ : Env} {h h' : Heap} {xs : List (Option Nat)}
    {value w : Val}
    (hda : DenseAppendHeap h h' target fresh xs value)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (he : EnvOk G Γ ρ (m + 4) W) (hk : Holds k ε ρ h) (hh : HeapOk (m + 4) W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hrp : readPath h (ρ s) p = some w) (hel : elementsOf w = some st)
    (hdisj : spineDisjointFromA G Γ k a s p = true) : h'[st]? = h[st]? := by
  have hrefw := Footprints.readPath_refs hh p (hρ s) hrp
  cases hsp : Footprints.spineOf w with
  | none => exact viewSpine_denseAppend hda hh htarg hrefw hel hsp
  | some st' =>
    have heq : st' = st := by rw [elementsOf_spine hsp] at hel; cases hel; rfl
    rw [← heq]
    have hne := spineDisjointFromA_ne he hk hh hρ hsa hrp hsp hdisj
    exact hda.kept st' (refsOk_spineOf_lt hh hrefw hsp) hne

private theorem elemSpinesDisjointFromA_ne [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {a s target st j l lw m : Nat}
    {W : WorldT (m + 4)} {ρ : Env} {h : Heap} {ls : List (Option Nat)} {w : Val}
    (he : EnvOk G Γ ρ (m + 4) W) (hh : HeapOk (m + 4) W h) (hρa : RefsOk W (ρ a))
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hdisj : elemSpinesDisjointFromA G Γ a s = true)
    (hel : elementsOf (ρ s) = some st) (hls : h[st]?.bind spineEntries = some ls)
    (hl : ls[j]? = some (some l)) (hw : h[l]? = some w) (hsw : Footprints.spineOf w = some lw) :
    lw ≠ target := by
  unfold elemSpinesDisjointFromA at hdisj
  cases hRa : Γ[a]? with
  | none => simp [hRa] at hdisj
  | some R_a =>
  cases hRs : Γ[s]? with
  | none => simp [hRa, hRs] at hdisj
  | some R =>
    simp only [hRa, hRs] at hdisj
    cases hEs : arrayElemType G R with
    | none => simp [hEs] at hdisj
    | some E_s =>
      simp only [hEs] at hdisj
      -- Extract `Footprints.spineOf (ρ s) = some st` and `h[st]? = some (.arr ls)` from `arrayElemType`.
      have hsp_arr : Footprints.spineOf (ρ s) = some st ∧ h[st]? = some (.arr ls) := by
        cases hρs : ρ s with
        | objAt fs0 cd oid =>
          have hmem := he.2 s R hRs
          rw [hρs] at hmem hel
          obtain ⟨flds, l0, c, oid', S, ro, pr, hobj, hf, hlc, hag, hT⟩ := arrayElemType_obj hEs hmem
          cases hobj
          have hsp0 : Footprints.spineOf (.objAt fs0 .absent oid) = some l0 := by
            simp [Footprints.spineOf, Footprints.fieldsOf, hf]
          have heq : l0 = st := by rw [elementsOf_spine hsp0] at hel; cases hel; rfl
          subst heq
          obtain ⟨u, hu, huc⟩ := hh.1.2 l0 c hlc
          have hSsem := hag (m + 3) (by omega) _ _ (huc (m + 3) (by omega))
          obtain ⟨ls0, rfl, -⟩ := ((represents_raw (show Represents G S (.list ⟨[], [], some E_s, ro, pr⟩ []) from hT) _ _ _) hSsem).1
          rw [hu] at hls; simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls; subst hls
          exact ⟨hsp0, hu⟩
        | _ => rw [hρs] at hel; simp [elementsOf] at hel
      have hwm := arrayElemType_sound hEs (he.2 s R hRs) hh hsp_arr.1 hsp_arr.2 hl hw
      have hav : meaning G R_a (m + 4) (trunc (m + 4) (Nat.le_refl _) W) (ρ a) :=
        (meaning_adm G R_a).down_le (m + 4) (m + 4) (Nat.le_refl _) W _ (he.2 a R_a hRa)
      exact Ne.symm (HeapExpressionRules.typesSpineApart_sound (by omega) (Nat.le_refl _) (by omega) (by omega)
        hdisj hav hwm hρa (hh.refs_at hw) hsa hsw)

private theorem termKeptByDenseAppend_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {k : Knowledge} {a target fresh m : Nat}
    {W : WorldT (m + 4)} {ρ : Env} {h h' : Heap} {xs : List (Option Nat)}
    {value : Val} {t : Term} {z : Int}
    (hda : DenseAppendHeap h h' target fresh xs value)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (he : EnvOk G Γ ρ (m + 4) W) (hk : Holds k ε ρ h) (hh : HeapOk (m + 4) W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hkept : termKeptByDenseAppend G Γ k a t = true)
    (ht : termValue ε ρ h t = some z) : termValue ε ρ h' t = some z := by
  obtain ⟨kd, s, p, ent⟩ := t
  cases ent with
  | true => exact termValue_entry_some rfl ht
  | false =>
    simp only [termKeptByDenseAppend, Bool.false_or, Bool.and_eq_true] at hkept
    obtain ⟨hp, hkd⟩ := hkept
    rw [termValue_now rfl] at ht ⊢
    simp only [termAt, Option.bind_eq_some_iff] at ht ⊢
    obtain ⟨w, hrp, hkv⟩ := ht
    refine ⟨w, readPath_denseAppend hda hh htarg hp (hρ s) hrp, ?_⟩
    cases kd with
    | value | strLength | view | bitMask _ => exact hkv
    | length =>
      obtain ⟨st, ls, hsw, hls, rfl, hmax⟩ := lengthOf_spine hkv
      have hne := spineDisjointFromA_ne he hk hh hρ hsa hrp hsw hkd
      have hlt : st < h.length := (List.getElem?_eq_some_iff.mp hls).1
      exact lengthOf_of_spine hsw (by rw [hda.kept st hlt hne]; exact hls) hmax

private theorem bodyClauseKeptByDenseAppend_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {k : Knowledge} {a s st target fresh j m : Nat}
    {allowParallelA : Bool}
    {W : WorldT (m + 4)} {ρ : Env} {h h' : Heap} {xs ls ls' : List (Option Nat)}
    {value : Val} {B : BodyClause}
    (hda : DenseAppendHeap h h' target fresh xs value)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (he : EnvOk G Γ ρ (m + 4) W) (hk : Holds k ε ρ h) (hh : HeapOk (m + 4) W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hels : elementsOf (ρ s) = some st) (hls : h[st]?.bind spineEntries = some ls)
    (hls_sub : ∀ d l, ls[j + d]? = some (some l) → ls'[j + d]? = some (some l))
    (hpar : allowParallelA = true → j < xs.length)
    (hkept : bodyClauseKeptByDenseAppend G Γ k a s allowParallelA B = true)
    (hB : B.HoldsAt ε ρ h ls j) : B.HoldsAt ε ρ h' ls' j := by
  induction B with
  | guarded tgt tag b ih =>
    simp only [bodyClauseKeptByDenseAppend, BodyClause.targets, BodyClause.vars, List.all_cons,
      Bool.and_eq_true] at hkept
    obtain ⟨⟨htgt, hrestT⟩, hvars⟩ := hkept
    have hread : ∀ w, tgt.read ε ρ h ls j = some w → tgt.read ε ρ h' ls' j = some w := by
      intro w hw
      cases tgt with
      | self ep =>
        simp only [ElemTarget.read] at hw ⊢
        cases hl : ls[j]? with
        | none => simp [hl] at hw
        | some o =>
          cases o with
          | none => simp [hl] at hw
          | some l =>
            rw [hl] at hw
            have hl' : ls'[j]? = some (some l) := by simpa using hls_sub 0 l (by simpa using hl)
            rw [hl']
            obtain ⟨v, hv, hrg⟩ := Option.bind_eq_some_iff.mp hw
            have hcell := elemCell_denseAppend hda hh htarg hls (List.mem_of_getElem? hl)
            exact Option.bind_eq_some_iff.mpr ⟨v, by rw [hcell]; exact hv,
              readGuard_denseAppend hda hh htarg htgt (hh.refs_at hv) hrg⟩
      | parallel s' p' sh ep =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.contains_iff_mem] at htgt
        obtain ⟨⟨⟨hp', hep⟩, hshK⟩, hpar_a | hdisj⟩ := htgt
        · obtain ⟨⟨⟨hallow, rfl⟩, hal⟩, hsz⟩ := hpar_a
          have hzr : sh = .zero := by
            cases sh with | mk ts off =>
              simp only [IndexShift.isZero, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hsz
              cases hsz.1; cases hsz.2; rfl
          subst hzr
          simp only [ElemTarget.read, IndexShift.eval_zero, readPath] at hw ⊢
          have hseq : ρ s' = ρ a := HeapLinks.aliases_eq hk.2.2.1 hal
          simp only [hseq, elementsOf_spine hsa] at hw ⊢
          simp only [hda.old_spine, Option.bind_some, spineEntries] at hw
          simp only [hda.new_spine, Option.bind_some, spineEntries]
          have hjlt := hpar hallow
          cases hl : xs[j]? with
          | none => simp [hl] at hw
          | some o =>
            cases o with
            | none => simp [hl] at hw
            | some l =>
              simp only [hl] at hw
              have hl' : (placeAt xs xs.length fresh)[j]? = some (some l) := by
                rw [placeAt_getElem?]; simp only [Nat.ne_of_lt hjlt, hjlt, ite_false, ite_true, hl]
              simp only [hl']
              obtain ⟨v, hv, hrg⟩ := Option.bind_eq_some_iff.mp hw
              have hcell := elemCell_denseAppend hda hh htarg (by rw [hda.old_spine]; rfl) (List.mem_of_getElem? hl)
              exact Option.bind_eq_some_iff.mpr ⟨v, by rw [hcell]; exact hv,
                readGuard_denseAppend hda hh htarg hep (hh.refs_at hv) hrg⟩
        · simp only [ElemTarget.read] at hw ⊢
          cases hsh : sh.eval ε ρ h j with
          | none => simp [hsh] at hw
          | some j' =>
            simp only [hsh] at hw
            have hsh' : sh.eval ε ρ h' j = some j' :=
              shift_eval_kept (fun p hp z hz => termKeptByDenseAppend_holds hda htarg he hk hh hρ hsa
                (List.all_eq_true.mp hshK p hp) hz) hsh
            rw [hsh']
            cases hrp : readPath h (ρ s') p' with
            | none => simp [hrp] at hw
            | some a' =>
              simp only [hrp] at hw
              simp only [readPath_denseAppend hda hh htarg hp' (hρ s') hrp]
              cases hel' : elementsOf a' with
              | none => simp [hel'] at hw
              | some st' =>
                simp only [hel'] at hw ⊢
                cases hls' : h[st']?.bind spineEntries with
                | none => simp [hls'] at hw
                | some ls2 =>
                  simp only [hls'] at hw
                  have hst_eq := elementsOf_denseAppend_eq hda htarg he hk hh hρ hsa hrp hel' hdisj
                  simp only [hst_eq, hls']
                  cases hl : ls2[j']? with
                  | none => simp [hl] at hw
                  | some o =>
                    cases o with
                    | none => simp [hl] at hw
                    | some l =>
                      simp only [hl] at hw ⊢
                      obtain ⟨v, hv, hrg⟩ := Option.bind_eq_some_iff.mp hw
                      have hcell := elemCell_denseAppend hda hh htarg hls' (List.mem_of_getElem? hl)
                      exact Option.bind_eq_some_iff.mpr ⟨v, by rw [hcell]; exact hv,
                        readGuard_denseAppend hda hh htarg hep (hh.refs_at hv) hrg⟩
    have hb' := ih (by simp only [bodyClauseKeptByDenseAppend, hrestT, hvars, Bool.and_self])
    rcases hB with ⟨w, hw, htg⟩ | ⟨hp, hbh⟩
    · exact .inl ⟨w, hread w hw, htg⟩
    · refine .inr ⟨fun hne => ?_, hb' hbh⟩
      obtain ⟨w, hw⟩ := hp hne
      exact ⟨w, hread w hw⟩
  | clause c =>
    simp only [bodyClauseKeptByDenseAppend, BodyClause.targets, BodyClause.vars, List.all_nil,
      Bool.true_and, List.all_eq_true] at hkept
    refine LinearClause.holdsAt_extend (fun x hx z hz => ?_) hB
    have hxk := hkept x hx
    cases x with
    | index => exact hz
    | elem =>
      simp only [boundValue, elementInt] at hz ⊢
      cases hl : ls[j]? with
      | none => simp [hl] at hz
      | some o =>
        cases o with
        | none => simp [hl] at hz
        | some l =>
          simp only [hl] at hz
          have hl' : ls'[j]? = some (some l) := by simpa using hls_sub 0 l (by simpa using hl)
          simp only [hl', elemCell_denseAppend hda hh htarg hls (List.mem_of_getElem? hl)]
          exact hz
    | offset d =>
      simp only [boundValue, elementInt] at hz ⊢
      cases hl : ls[j + d]? with
      | none => simp [hl] at hz
      | some o =>
        cases o with
        | none => simp [hl] at hz
        | some l =>
          simp only [hl] at hz
          simp only [hls_sub d l hl, elemCell_denseAppend hda hh htarg hls (List.mem_of_getElem? hl)]
          exact hz
    | free t =>
      exact termKeptByDenseAppend_holds hda htarg he hk hh hρ hsa hxk hz
    | project kd ep =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.isEmpty_iff] at hxk
      obtain ⟨hep, hlen⟩ := hxk
      simp only [boundValue] at hz ⊢
      cases hl : ls[j]? with
      | none => simp [hl] at hz
      | some o =>
        cases o with
        | none => simp [hl] at hz
        | some l =>
          simp only [hl] at hz
          have hl' : ls'[j]? = some (some l) := by simpa using hls_sub 0 l (by simpa using hl)
          simp only [hl']
          obtain ⟨v, hv, htv⟩ := Option.bind_eq_some_iff.mp hz
          have hcell := elemCell_denseAppend hda hh htarg hls (List.mem_of_getElem? hl)
          refine Option.bind_eq_some_iff.mpr ⟨v, by rw [hcell]; exact hv, ?_⟩
          rw [termValue_now rfl] at htv ⊢
          simp only [termAt, Option.bind_eq_some_iff] at htv ⊢
          obtain ⟨w, hrp, hkv⟩ := htv
          refine ⟨w, readPath_denseAppend hda hh htarg hep (hh.refs_at hv) hrp, ?_⟩
          cases kd with
          | value | strLength | view | bitMask _ => exact hkv
          | length =>
            rcases hlen with hne | ⟨rfl, hed⟩
            · exact absurd rfl hne
            · simp only [readPath, Option.some.injEq] at hrp; subst hrp
              obtain ⟨st_w, ls_w, hsw, hlsw, rfl, hmax⟩ := lengthOf_spine hkv
              have hne := elemSpinesDisjointFromA_ne he hh (hρ a) hsa hed hels hls hl hv hsw
              exact lengthOf_of_spine hsw (by rw [hda.kept st_w (List.getElem?_eq_some_iff.mp hlsw).1 hne]; exact hlsw) hmax
    | parallel s' p' sh kd ep =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.isEmpty_iff, List.contains_iff_mem] at hxk
      obtain ⟨⟨⟨⟨hp', hep⟩, hshK⟩, hpar_a | hdisj⟩, hlen⟩ := hxk
      · obtain ⟨⟨⟨hallow, rfl⟩, hal⟩, hsz⟩ := hpar_a
        have hzr : sh = .zero := by
          cases sh with | mk ts off =>
            simp only [IndexShift.isZero, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hsz
            cases hsz.1; cases hsz.2; rfl
        subst hzr
        have hjlt := hpar hallow
        have hseq : ρ s' = ρ a := HeapLinks.aliases_eq hk.2.2.1 hal
        simp only [boundValue, IndexShift.eval_zero, readPath, hseq, elementsOf_spine hsa] at hz ⊢
        simp only [hda.old_spine, Option.bind_some, spineEntries] at hz
        simp only [hda.new_spine, Option.bind_some, spineEntries]
        cases hl : xs[j]? with
        | none => simp [hl] at hz
        | some o =>
          cases o with
          | none => simp [hl] at hz
          | some l =>
            simp only [hl] at hz
            have hl' : (placeAt xs xs.length fresh)[j]? = some (some l) := by
              rw [placeAt_getElem?]; simp only [Nat.ne_of_lt hjlt, hjlt, ite_false, ite_true, hl]
            simp only [hl']
            obtain ⟨v, hv, htv⟩ := Option.bind_eq_some_iff.mp hz
            have hcell := elemCell_denseAppend hda hh htarg (by rw [hda.old_spine]; rfl) (List.mem_of_getElem? hl)
            refine Option.bind_eq_some_iff.mpr ⟨v, by rw [hcell]; exact hv, ?_⟩
            rw [termValue_now rfl] at htv ⊢
            simp only [termAt, Option.bind_eq_some_iff] at htv ⊢
            obtain ⟨w, hrp, hkv⟩ := htv
            refine ⟨w, readPath_denseAppend hda hh htarg hep (hh.refs_at hv) hrp, ?_⟩
            cases kd with
            | value | strLength | view | bitMask _ => exact hkv
            | length =>
              rcases hlen with hne | ⟨⟨-, rfl⟩, hed⟩
              · exact absurd rfl hne
              · simp only [readPath, Option.some.injEq] at hrp; subst hrp
                obtain ⟨st_w, ls_w, hsw, hlsw, rfl, hmax⟩ := lengthOf_spine hkv
                have hels' : elementsOf (ρ s') = some target := by rw [hseq]; exact elementsOf_spine hsa
                have hne := elemSpinesDisjointFromA_ne he hh (hρ a) hsa hed hels' (by rw [hda.old_spine]; rfl) hl hv hsw
                exact lengthOf_of_spine hsw (by rw [hda.kept st_w (List.getElem?_eq_some_iff.mp hlsw).1 hne]; exact hlsw) hmax
      · simp only [boundValue] at hz ⊢
        cases hsh : sh.eval ε ρ h j with
        | none => simp [hsh] at hz
        | some j' =>
          simp only [hsh] at hz
          have hsh' : sh.eval ε ρ h' j = some j' :=
            shift_eval_kept (fun p hp z hz0 => termKeptByDenseAppend_holds hda htarg he hk hh hρ hsa
              (List.all_eq_true.mp hshK p hp) hz0) hsh
          rw [hsh']
          cases hrp : readPath h (ρ s') p' with
          | none => simp [hrp] at hz
          | some a' =>
            simp only [hrp] at hz
            simp only [readPath_denseAppend hda hh htarg hp' (hρ s') hrp]
            cases hel' : elementsOf a' with
            | none => simp [hel'] at hz
            | some st' =>
              simp only [hel'] at hz ⊢
              cases hls2 : h[st']?.bind spineEntries with
              | none => simp [hls2] at hz
              | some ls2 =>
                simp only [hls2] at hz
                have hst_eq := elementsOf_denseAppend_eq hda htarg he hk hh hρ hsa hrp hel' hdisj
                simp only [hst_eq, hls2]
                cases hl : ls2[j']? with
                | none => simp [hl] at hz
                | some o =>
                  cases o with
                  | none => simp [hl] at hz
                  | some l =>
                    simp only [hl] at hz ⊢
                    obtain ⟨v, hv, htv⟩ := Option.bind_eq_some_iff.mp hz
                    have hcell := elemCell_denseAppend hda hh htarg hls2 (List.mem_of_getElem? hl)
                    refine Option.bind_eq_some_iff.mpr ⟨v, by rw [hcell]; exact hv, ?_⟩
                    rw [termValue_now rfl] at htv ⊢
                    simp only [termAt, Option.bind_eq_some_iff] at htv ⊢
                    obtain ⟨w, hrpw, hkv⟩ := htv
                    refine ⟨w, readPath_denseAppend hda hh htarg hep (hh.refs_at hv) hrpw, ?_⟩
                    cases kd with
                    | value | strLength | view | bitMask _ => exact hkv
                    | length =>
                      rcases hlen with hne | ⟨⟨rfl, rfl⟩, hed⟩
                      · exact absurd rfl hne
                      · simp only [readPath, Option.some.injEq] at hrp hrpw; subst hrp; subst hrpw
                        obtain ⟨st_w, ls_w, hsw, hlsw, rfl, hmax⟩ := lengthOf_spine hkv
                        have hne := elemSpinesDisjointFromA_ne he hh (hρ a) hsa hed hel' hls2 hl hv hsw
                        exact lengthOf_of_spine hsw (by rw [hda.kept st_w (List.getElem?_eq_some_iff.mp hlsw).1 hne]; exact hlsw) hmax
  | either A B ihA ihB =>
    simp only [bodyClauseKeptByDenseAppend, BodyClause.targets, BodyClause.vars, List.all_append,
      Bool.and_eq_true] at hkept
    exact hB.imp
      (ihA (by simp only [bodyClauseKeptByDenseAppend, Bool.and_eq_true]; exact ⟨hkept.1.1, hkept.2.1⟩))
      (ihB (by simp only [bodyClauseKeptByDenseAppend, Bool.and_eq_true]; exact ⟨hkept.1.2, hkept.2.2⟩))

private theorem boundKeptByDenseAppend_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {k : Knowledge} {a target fresh m : Nat}
    {W : WorldT (m + 4)} {ρ : Env} {h h' : Heap} {xs : List (Option Nat)}
    {value : Val} {bd : IndexBound} {z : Int}
    (hda : DenseAppendHeap h h' target fresh xs value)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (he : EnvOk G Γ ρ (m + 4) W) (hk : Holds k ε ρ h) (hh : HeapOk (m + 4) W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hkept : bd.base.all (termKeptByDenseAppend G Γ k a) = true)
    (hbd : bd.eval ε ρ h = some z) : bd.eval ε ρ h' = some z := by
  cases bd with
  | mk bs off =>
    cases bs with
    | none => exact hbd
    | some t =>
      simp only [Option.all_some] at hkept
      simp only [IndexBound.eval, Option.map_eq_some_iff] at hbd ⊢
      obtain ⟨v, hv, rfl⟩ := hbd
      exact ⟨v, termKeptByDenseAppend_holds hda htarg he hk hh hρ hsa hkept hv, rfl⟩

private theorem factKeptByDenseAppend_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {a target fresh m : Nat}
    {W : WorldT (m + 4)} {ρ : Env} {h h' : Heap} {xs : List (Option Nat)}
    {value : Val}
    (hda : DenseAppendHeap h h' target fresh xs value)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (he : EnvOk G Γ ρ (m + 4) W) (hh : HeapOk (m + 4) W h) (hρ : RootsOk W ρ)
    (hsa : Footprints.spineOf (ρ a) = some target) :
    ∀ {F : IndexFact} {k : Knowledge}, Holds k ε ρ h → factKeptByDenseAppend G Γ k a F = true →
      F.HoldsAt ε ρ h → F.HoldsAt ε ρ h'
  | .linear L, k, hk, hkept, hF => by
    simp only [factKeptByDenseAppend, List.all_eq_true] at hkept
    refine LinearClause.holdsAt_extend (F := .atom L) (fun t ht z hz =>
      termKeptByDenseAppend_holds hda htarg he hk hh hρ hsa (hkept t ht) hz) hF
  | .guarded g [] tag B, k, hk, hkept, ⟨w, hw, hor⟩ => by
    simp only [factKeptByDenseAppend] at hkept
    simp only [readGuard, Option.some.injEq] at hw; subst hw
    by_cases htg : tag.holds (ρ g)
    · exact ⟨ρ g, rfl, .inl htg⟩
    · exact ⟨ρ g, rfl, .inr (factKeptByDenseAppend_holds hda htarg he hh hρ hsa
        (assumeGuardFalse_holds hk htg) hkept (hor.resolve_left htg))⟩
  | .guarded s (f :: p) tag B, k, hk, hkept, ⟨w, hw, hor⟩ => by
    simp only [factKeptByDenseAppend, Bool.and_eq_true] at hkept
    exact ⟨w, readGuard_denseAppend hda hh htarg hkept.1 (hρ s) hw,
      hor.imp id (factKeptByDenseAppend_holds hda htarg he hh hρ hsa hk hkept.2)⟩
  | .either A B, k, hk, hkept, hor => by
    simp only [factKeptByDenseAppend, Bool.and_eq_true] at hkept
    exact hor.imp (factKeptByDenseAppend_holds hda htarg he hh hρ hsa hk hkept.1)
      (factKeptByDenseAppend_holds hda htarg he hh hρ hsa hk hkept.2)
  | .element r x idxSh, k, hk, hkept, ⟨st, ls, idx, hel, hls, hidx, hlt, hpres, hhole⟩ => by
    simp only [factKeptByDenseAppend, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hkept
    obtain ⟨hkept, hshK⟩ := hkept
    have hidx' : idxSh.eval ε ρ h' 0 = some idx :=
      shift_eval_kept (fun p hp z hz0 => termKeptByDenseAppend_holds hda htarg he hk hh hρ hsa
        (List.all_eq_true.mp hshK p hp) hz0) hidx
    rcases hkept with hal | hdisj
    · have hxeq : ρ x = ρ a := HeapLinks.aliases_eq hk.2.2.1 hal
      rw [hxeq, elementsOf_spine hsa] at hel; cases hel
      rw [hda.old_spine] at hls; simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls; subst hls
      refine ⟨target, placeAt xs xs.length fresh, idx, by rw [hxeq]; exact elementsOf_spine hsa,
        by rw [hda.new_spine]; rfl, hidx', by rw [placeAt_length]; omega, fun l hl => ?_, fun hho => ?_⟩
      · rw [placeAt_getElem?] at hl; simp only [Nat.ne_of_lt hlt, hlt, ite_false, ite_true] at hl
        rw [elemCell_denseAppend hda hh htarg (by rw [hda.old_spine]; rfl) (List.mem_of_getElem? hl)]
        exact hpres l hl
      · rw [placeAt_getElem?] at hho; simp only [Nat.ne_of_lt hlt, hlt, ite_false, ite_true] at hho
        exact hhole hho
    · have hidx' : idxSh.eval ε ρ h' 0 = some idx :=
        shift_eval_kept (fun p hp z hz0 => termKeptByDenseAppend_holds hda htarg he hk hh hρ hsa
          (List.all_eq_true.mp hshK p hp) hz0) hidx
      have hst_eq := elementsOf_denseAppend_eq hda htarg he hk hh hρ hsa rfl hel hdisj
      refine ⟨st, ls, idx, hel, by rw [hst_eq]; exact hls, hidx', hlt, fun l hl => ?_, hhole⟩
      rw [elemCell_denseAppend hda hh htarg hls (List.mem_of_getElem? hl)]
      exact hpres l hl
  | .every s [] start stop body, k, hk, hkept, ⟨w, st, ls, m0, n0, hw, hel, hls, hstart, hstop, hall⟩ => by
    simp only [factKeptByDenseAppend, Bool.and_eq_true, List.all_eq_true] at hkept
    obtain ⟨⟨⟨hdisj, hst0K⟩, hst1K⟩, hbodyK⟩ := hkept
    simp only [readPath, Option.some.injEq] at hw; subst hw
    have hst_eq := elementsOf_denseAppend_eq hda htarg he hk hh hρ hsa rfl hel hdisj
    refine ⟨ρ s, st, ls, m0, n0, rfl, hel, by rw [hst_eq]; exact hls,
      boundKeptByDenseAppend_holds hda htarg he hk hh hρ hsa hst0K hstart,
      boundKeptByDenseAppend_holds hda htarg he hk hh hρ hsa hst1K hstop,
      fun j hlo hj B hB => ?_⟩
    exact bodyClauseKeptByDenseAppend_holds hda htarg he hk hh hρ hsa hel hls
      (fun _ _ h => h) (fun h => by cases h) (hbodyK B hB) (hall j hlo hj B hB)
  | .atIndex s [] idx guard body, k, hk, hkept, ⟨w, st, ls, i0, hw, hel, hls, hidx, hlt, hrest⟩ => by
    simp only [factKeptByDenseAppend, Bool.and_eq_true] at hkept
    obtain ⟨⟨hdisj, hidxK⟩, hbodyK⟩ := hkept
    simp only [readPath, Option.some.injEq] at hw; subst hw
    have hst_eq := elementsOf_denseAppend_eq hda htarg he hk hh hρ hsa rfl hel hdisj
    refine ⟨ρ s, st, ls, i0, rfl, hel, by rw [hst_eq]; exact hls,
      shift_eval_kept (fun p hp z hz0 => termKeptByDenseAppend_holds hda htarg he hk hh hρ hsa
        (List.all_eq_true.mp hidxK p hp) hz0) hidx, hlt, ?_⟩
    have hbodyH : body.HoldsAt (boundValue ε ρ h ls i0) → body.HoldsAt (boundValue ε ρ h' ls i0) :=
      bodyClauseKeptByDenseAppend_holds hda htarg he hk hh hρ hsa hel hls (fun _ _ h => h) (fun h => by cases h) hbodyK
    cases guard with
    | none => exact hbodyH hrest
    | some g =>
      rcases hrest with ⟨l, v, hl, hv, hgv⟩ | ⟨hl, hgu⟩ | hB
      · exact .inl ⟨l, v, hl, by rw [elemCell_denseAppend hda hh htarg hls (List.mem_of_getElem? hl)]; exact hv, hgv⟩
      · exact .inr (.inl ⟨hl, hgu⟩)
      · exact .inr (.inr (hbodyH hB))
  | .every _ (_ :: _) _ _ _, _, _, hkept, _ => by simp [factKeptByDenseAppend] at hkept
  | .atIndex _ (_ :: _) _ _ _, _, _, hkept, _ => by simp [factKeptByDenseAppend] at hkept
  | .index _, _, _, hkept, _ | .length _ _, _, _, hkept, _ | .bound _ _ _, _, _, hkept, _ | .int _, _, _, hkept, _
  | .pastSafe _, _, _, hkept, _ | .fieldRead _ _ _, _, _, hkept, _
  | .apart _ _ _ _, _, _, hkept, _ | .spineApart _ _ _ _, _, _, hkept, _ | .elemSpineApart _ _ _ _, _, _, hkept, _ | .bufferApart _ _ _ _, _, _, hkept, _
  | .same _ _, _, _, hkept, _ => by
    simp [factKeptByDenseAppend] at hkept

private theorem denseTags_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {gs : List (Nat × GuardTag)} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h)
    (hgs : ∀ p ∈ gs, ¬ p.2.holds (ρ p.1)) :
    ∀ s p t, denseTags G Γ k gs s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v := by
  intro s p t ht
  simp only [denseTags, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff] at ht
  rcases ht with hgt | ⟨rfl, hgm | hval⟩
  · exact guardTags_sound hk s p t hgt
  · obtain ⟨⟨g, tg⟩, hmem, hm⟩ := List.any_eq_true.mp hgm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨rfl, hreq⟩ := hm
    have hrep := HeapLinks.rep_eq (HeapLinks.classes_one hk.2.2.1)
    have hsg : ρ s = ρ g := by rw [← hrep s, hreq, hrep g]
    have hnot := hgs (g, tg) hmem
    refine ⟨ρ s, rfl, ?_⟩
    rw [hsg]
    revert hnot
    cases tg <;> cases ρ g <;> simp [GuardTag.complement, GuardTag.holds]
  · cases hV : HeapExpressionRules.valuesAt G Γ k s with
    | none => simp [hV] at hval
    | some V =>
      rw [hV] at hval
      exact ⟨ρ s, rfl, onlyTag_mem hval (HeapExpressionRules.valuesAt_sound hV he hk)⟩

private theorem clauseReadsElem_present {ε : EntryState} {ρ : Env} {h : Heap} {ls : List (Option Nat)} {i : Nat} :
    ∀ {c : LinearClause Bound}, clauseReadsElem c = true → c.HoldsAt (boundValue ε ρ h ls i) →
      ∃ l v, ls[i]? = some (some l) ∧ h[l]? = some v
  | .atom F, hre, hF => by
    simp only [clauseReadsElem, List.any_eq_true] at hre
    obtain ⟨b, hb, hbm⟩ := hre
    have hdef := hF.1 b hb
    cases b with
    | elem =>
      simp only [boundValue, elementInt] at hdef
      cases hli : ls[i]? with
      | none => simp [hli] at hdef
      | some o =>
        cases o with
        | none => simp [hli] at hdef
        | some l =>
          simp only [hli] at hdef
          obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hdef
          obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.mp hval
          exact ⟨l, v, rfl, hv⟩
    | project kd ep =>
      simp only [boundValue] at hdef
      cases hli : ls[i]? with
      | none => simp [hli] at hdef
      | some o =>
        cases o with
        | none => simp [hli] at hdef
        | some l =>
          simp only [hli] at hdef
          obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hdef
          obtain ⟨v, hv, -⟩ := Option.bind_eq_some_iff.mp hval
          exact ⟨l, v, rfl, hv⟩
    | _ => simp at hbm
  | .either A B, hre, hF => by
    simp only [clauseReadsElem, Bool.and_eq_true] at hre
    exact hF.elim (clauseReadsElem_present hre.1) (clauseReadsElem_present hre.2)

private theorem bodyClauseAsAtIndex_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {k : Knowledge} {a i selfSlot idx : Nat}
    {ρ : Env} {h h' : Heap} {ls_s : List (Option Nat)} {l_self : Nat}
    (hk : Holds k ε ρ h)
    (hidx : intValue (ρ i) = some (idx : Int))
    (hself_l : ls_s[idx]? = some (some l_self)) (hself_v : h'[l_self]? = some (ρ selfSlot)) :
    ∀ {B : BodyClause} {F : IndexFact},
      bodyClauseAsAtIndex G Γ k a i selfSlot B = some F →
      F.HoldsAt ε ρ h' → B.HoldsAt ε ρ h' ls_s idx
  | .guarded (.self ep) tag b, F, hinst, hF => by
    simp only [bodyClauseAsAtIndex, Option.map_eq_some_iff] at hinst
    obtain ⟨Fb, hFb, rfl⟩ := hinst
    obtain ⟨w, hrg, hor⟩ := hF
    exact hor.elim
      (fun htg => .inl ⟨w, by simp only [ElemTarget.read, hself_l, hself_v, Option.bind_some]; exact hrg, htg⟩)
      (fun hr => .inr ⟨fun _ => ⟨w, by simp only [ElemTarget.read, hself_l, hself_v, Option.bind_some]; exact hrg⟩,
        bodyClauseAsAtIndex_sound hk hidx hself_l hself_v hFb hr⟩)
  | .guarded (.parallel s' [] sh []) tag (.clause c), F, hinst, hF => by
    simp only [bodyClauseAsAtIndex] at hinst
    split at hinst
    case isFalse => cases hinst
    rename_i hcond
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨⟨hsz, htagPos⟩, -⟩ := hcond
    have hsh := IndexShift.eq_zero_of_isZero hsz
    subst hsh
    cases hmap : c.mapVars (boundForAtIndex (HeapLinks.aliases k.links s') i selfSlot) with
    | none => simp [hmap] at hinst
    | some c' =>
      simp only [hmap] at hinst
      split at hinst
      case isFalse => cases hinst
      rename_i hre
      simp only [Option.some.injEq] at hinst; subst hinst
      obtain ⟨w, st', ls', i0, hrp, hel', hls', hi0, hlt, hrest⟩ := hF
      simp only [readPath, Option.some.injEq] at hrp; subst hrp
      have hi0' := IndexShift.eval_ofSlot.mp hi0
      simp only [hidx, Option.some.injEq] at hi0'
      have hieq : i0 = idx := by omega
      subst hieq
      rcases hrest with ⟨l, u, hl, hu, htg⟩ | ⟨_, hgu⟩ | hc'
      · exact .inl ⟨u, by simp [ElemTarget.read, IndexShift.eval_zero, readPath, hel', hls', hl, hu, readGuard], htg⟩
      · exact absurd hgu (GuardTag.not_holds_undef (by simpa using htagPos))
      · obtain ⟨l, u, hl, hu⟩ := clauseReadsElem_present hre hc'
        refine .inr ⟨fun _ => ⟨u, by simp [ElemTarget.read, IndexShift.eval_zero, readPath, hel', hls', hl, hu, readGuard]⟩, ?_⟩
        refine (LinearClause.holdsAt_mapVars hmap fun x _ y hy => ?_).mp hc'
        cases x with
        | index =>
          simp only [boundForAtIndex, Option.some.injEq] at hy; subst hy
          simp only [boundValue, termValue_value, hidx]
        | elem =>
          simp only [boundForAtIndex, Option.some.injEq] at hy; subst hy
          simp only [boundValue, termValue_value, elementInt, hself_l, hself_v, Option.bind_some]
        | offset _ => simp [boundForAtIndex] at hy
        | project kd ep =>
          simp only [boundForAtIndex, Option.some.injEq] at hy; subst hy
          simp only [boundValue, hself_l, hself_v, Option.bind_some]
          rw [termValue_now rfl, termValue_now rfl]; rfl
        | parallel s'' p'' sh'' kd ep =>
          cases p'' with
          | cons _ _ => simp [boundForAtIndex] at hy
          | nil =>
            simp only [boundForAtIndex] at hy
            split at hy
            case isFalse => cases hy
            rename_i hmem
            obtain ⟨hsz'', hmem⟩ := Bool.and_eq_true_iff.mp hmem
            have hsh'' := IndexShift.eq_zero_of_isZero hsz''
            subst hsh''
            have hseq : ρ s'' = ρ s' := HeapLinks.aliases_eq hk.2.2.1 (List.contains_iff_mem.mp hmem)
            split at hy
            · rename_i hek
              simp only [Option.some.injEq] at hy; subst hy
              simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hek
              obtain ⟨rfl, rfl⟩ := hek
              simp only [boundValue, IndexShift.eval_zero, readPath, hseq, hel', hls', elementInt]
              cases ls'[i0]? with
              | none => rfl
              | some o => cases o with
                | none => rfl
                | some l' => cases hv' : h'[l']? with | none => simp [hv'] | some v' => simp only [hv', Option.bind_some]; exact (termValue_value (s := 0) (ρ := fun _ => v')).symm
            · simp only [Option.some.injEq] at hy; subst hy
              simp only [boundValue, IndexShift.eval_zero, readPath, hseq, hel', hls']
        | free t =>
          simp only [boundForAtIndex, Option.some.injEq] at hy; subst hy; rfl
  | .clause _, _, hinst, _ => by simp [bodyClauseAsAtIndex] at hinst
  | .guarded (.parallel _ (_ :: _) _ _) _ _, _, hinst, _ => by simp [bodyClauseAsAtIndex] at hinst
  | .guarded (.parallel _ [] _ (_ :: _)) _ _, _, hinst, _ => by simp [bodyClauseAsAtIndex] at hinst
  | .guarded (.parallel _ [] _ []) _ (.guarded ..), _, hinst, _ => by simp [bodyClauseAsAtIndex] at hinst

private theorem slotNotUndef_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {r : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) (hnu : slotNotUndef G Γ k r = true) :
    ρ r ≠ .undef := by
  unfold slotNotUndef at hnu
  cases hV : HeapExpressionRules.valuesAt G Γ k r with
  | none => simp [hV] at hnu
  | some V =>
    rw [hV] at hnu
    exact onlyTag_mem hnu (HeapExpressionRules.valuesAt_sound hV he hk)

private theorem atIndexAppendVal_sound [DecidableEq ι] {K : Linear.Known Term} {G : NormalGraph ι}
    {Γ : List (Ty ι)} {k : Knowledge} {a s' i idx target fresh m : Nat} {kd : Term.Kind}
    {res : Term ⊕ Int} {W : WorldT (m + 4)} {ρ : Env} {h h' : Heap} {xs : List (Option Nat)} {value : Val}
    (hda : DenseAppendHeap h h' target fresh xs value)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (he : EnvOk G Γ ρ (m + 4) W) (hk : Holds k ε ρ h) (hh : HeapOk (m + 4) W h) (hρ : RootsOk W ρ)
    (hK : K.Holds (termValuation ε ρ h))
    (hsa : Footprints.spineOf (ρ a) = some target)
    (hidx : intValue (ρ i) = some (idx : Int))
    (hres : atIndexAppendVal K G Γ k a s' i kd = some res)
    {st' : Nat} {ls' : List (Option Nat)}
    (hel' : elementsOf (ρ s') = some st') (hls' : h[st']?.bind spineEntries = some ls') :
    h'[st']?.bind spineEntries = some ls' ∧
    match res with
    | .inr c => boundValue ε ρ h' ls' idx (.project kd []) = some c
    | .inl rhs => ∃ z, termValue ε ρ h' rhs = some z ∧ boundValue ε ρ h' ls' idx (.project kd []) = some z := by
  unfold atIndexAppendVal at hres
  split at hres
  case isFalse => cases hres
  rename_i hcond
  obtain ⟨hdisj, hkd_len⟩ := Bool.and_eq_true_iff.mp hcond
  have hst_eq := elementsOf_denseAppend_eq hda htarg he hk hh hρ hsa rfl hel' hdisj
  have hkept_val : ∀ z, boundValue ε ρ h ls' idx (.project kd []) = some z →
      boundValue ε ρ h' ls' idx (.project kd []) = some z := by
    intro z hz
    have hbk : bodyClauseKeptByDenseAppend G Γ k a s' false (.clause (.atom (.le [(.project kd [], 1)] 0))) = true := by
      simp only [bodyClauseKeptByDenseAppend, BodyClause.targets, List.all_nil, Bool.true_and,
        BodyClause.vars, LinearClause.vars, Linear.Fact.vars, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, Bool.and_true, List.all_nil]
      simpa using hkd_len
    simp only [boundValue] at hz ⊢
    cases hl : ls'[idx]? with
    | none => simp [hl] at hz
    | some o =>
      cases o with
      | none => simp [hl] at hz
      | some l =>
        simp only [hl] at hz ⊢
        obtain ⟨u, hu, htu⟩ := Option.bind_eq_some_iff.mp hz
        have hcell := elemCell_denseAppend hda hh htarg hls' (List.mem_of_getElem? hl)
        refine Option.bind_eq_some_iff.mpr ⟨u, by rw [hcell]; exact hu, ?_⟩
        rw [termValue_now rfl] at htu ⊢
        simp only [termAt, readPath, Option.bind_some] at htu ⊢
        cases kd with
        | value | strLength | view | bitMask _ => exact htu
        | length =>
          simp only [bne_self_eq_false, Bool.false_or] at hkd_len
          obtain ⟨st_u, ls_u, hsu, hlsu, rfl, hmax⟩ := lengthOf_spine htu
          have hne := elemSpinesDisjointFromA_ne he hh (hρ a) hsa hkd_len hel' hls' hl hu hsu
          exact lengthOf_of_spine hsu (by rw [hda.kept st_u (List.getElem?_eq_some_iff.mp hlsu).1 hne]; exact hlsu) hmax
  cases hat : atIndexTermOrConst K k.links k.indices s' [] i kd with
  | none => simp only [hat] at hres; cases hres
  | some r0 =>
    simp only [hat] at hres
    have hread := atIndexTermOrConst_read hK hk.2.2.1 hk.2.2.2.2.2 rfl hel' hls' hidx hat
    cases r0 with
    | inr c =>
      cases hres
      exact ⟨by rw [hst_eq]; exact hls', hkept_val c hread⟩
    | inl rhs =>
      dsimp only at hres hread
      split at hres
      · rename_i hrhsK
        cases hres
        obtain ⟨z, hz, hzb⟩ := hread
        exact ⟨by rw [hst_eq]; exact hls', z, termKeptByDenseAppend_holds hda htarg he hk hh hρ hsa hrhsK hz,
          hkept_val z hzb⟩
      · cases hres

private theorem bodyClauseForAppend_sound [DecidableEq ι] {K : Linear.Known Term} {G : NormalGraph ι}
    {Γ : List (Ty ι)} {k : Knowledge} {a i selfS idx target fresh m : Nat}
    {aCls : List Nat} {selfSlot parWritten : Option Nat}
    {W : WorldT (m + 4)} {ρ : Env} {h h' : Heap} {xs ls_s ls_s_old : List (Option Nat)}
    {st_s : Nat} {value : Val}
    (hda : DenseAppendHeap h h' target fresh xs value)
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (he : EnvOk G Γ ρ (m + 4) W) (hk : Holds k ε ρ h) (hh : HeapOk (m + 4) W h) (hρ : RootsOk W ρ)
    (hK : K.Holds (termValuation ε ρ h))
    (hsa : Footprints.spineOf (ρ a) = some target)
    (haCls : ∀ x ∈ aCls, ρ x = ρ a)
    (hparW : ∀ v, parWritten = some v → ρ v = value)
    (hidx : intValue (ρ i) = some (idx : Int)) (hidx_len : idx = xs.length)
    (hself_hel : elementsOf (ρ selfS) = some st_s)
    (hself_old : h[st_s]?.bind spineEntries = some ls_s_old)
    (hself_disj : spineDisjointFromA G Γ k a selfS [] = true → ls_s = ls_s_old)
    (hself_slot : ∀ r, selfSlot = some r → ∃ l_self, ls_s[idx]? = some (some l_self) ∧ h'[l_self]? = some (ρ r)) :
    ∀ {B : BodyClause} {F : IndexFact},
      bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten B = some F →
      F.HoldsAt ε ρ h' → B.HoldsAt ε ρ h' ls_s idx := by
  have hres_par : ∀ s' p' r',
      resolveParallelAppend K G Γ k a aCls i parWritten s' p' = some r' →
      ∃ a' st' ls' l', readPath h' (ρ s') p' = some a' ∧ elementsOf a' = some st' ∧
        h'[st']?.bind spineEntries = some ls' ∧ ls'[idx]? = some (some l') ∧ h'[l']? = some (ρ r') := by
    intro s' p' r' hr
    unfold resolveParallelAppend at hr
    split at hr
    case isFalse => cases hr
    rename_i hp'
    simp only [List.isEmpty_iff] at hp'; subst hp'
    have hpar_slot : ∀ (hslot : parallelSlot K k.links k.indices s' [] i = some r')
        (hnu : slotNotUndef G Γ k r' = true) (hdisj : spineDisjointFromA G Γ k a s' [] = true),
        ∃ a' st' ls' l', readPath h' (ρ s') [] = some a' ∧ elementsOf a' = some st' ∧
          h'[st']?.bind spineEntries = some ls' ∧ ls'[idx]? = some (some l') ∧ h'[l']? = some (ρ r') := by
      intro hslot hnu hdisj
      simp only [parallelSlot, parallelSlotAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hslot
      obtain ⟨at_, hfind, hm⟩ := hslot
      have hc := List.find?_some hfind
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
      obtain ⟨hcond, hc⟩ := hc
      have hat := hk.2.2.2.2.2 at_ (List.mem_of_find?_eq_some hfind) (fun b hb => by rw [hcond] at hb; cases hb)
      cases hf : at_.fact <;> simp only [hf] at hm hc hat <;> try cases hm
      rename_i y jIdx
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hpath, hjk⟩ := hc
      obtain ⟨st', ls', j1, hst', hls', hj1, hlt, hpres, hhole⟩ := hat
      have hyeq : ρ s' = ρ y := readsPath_eq hk.2.2.1 hpath rfl
      have hsh := shiftEqWith_eval hK hk.2.2.2.2.2 (fun t ht => by rw [beq_iff_eq.mp ht]; simp [hidx]) hjk (i := 0)
      rw [hj1, IndexShift.eval_addTerm (by simpa using hidx), IndexShift.eval_zero] at hsh
      cases hsh
      have hst_eq := elementsOf_denseAppend_eq hda htarg he hk hh hρ hsa rfl (by rw [hyeq]; exact hst') hdisj
      cases hl : ls'[idx]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp hl) (by omega)
      | some o =>
        cases o with
        | none => exact absurd (hhole hl) (slotNotUndef_sound he hk hnu)
        | some l' =>
          have hcell := elemCell_denseAppend hda hh htarg hls' (List.mem_of_getElem? hl)
          exact ⟨ρ s', st', ls', l', rfl, by rw [hyeq]; exact hst', by rw [hst_eq]; exact hls', hl,
            by rw [hcell]; exact hpres l' hl⟩
    cases hpw : parWritten with
    | some v =>
      simp only [hpw] at hr
      split at hr
      · rename_i hmem
        simp only [Option.some.injEq] at hr; subst hr
        have hseq : ρ s' = ρ a := haCls s' (List.contains_iff_mem.mp hmem)
        refine ⟨ρ s', target, placeAt xs xs.length fresh, fresh, rfl, by rw [hseq]; exact elementsOf_spine hsa,
          by rw [hda.new_spine]; rfl, ?_, by rw [hda.fresh_val, hparW v hpw]⟩
        rw [hidx_len, placeAt_getElem?]; simp
      · cases hslot : parallelSlot K k.links k.indices s' [] i with
        | none => simp [hslot] at hr
        | some r0 =>
          simp only [hslot] at hr
          split at hr
          · rename_i hcond
            simp only [Option.some.injEq] at hr; subst hr
            obtain ⟨hnu, hdisj⟩ := Bool.and_eq_true_iff.mp hcond
            exact hpar_slot hslot hnu hdisj
          · cases hr
    | none =>
      simp only [hpw] at hr
      cases hslot : parallelSlot K k.links k.indices s' [] i with
      | none => simp [hslot] at hr
      | some r0 =>
        simp only [hslot] at hr
        split at hr
        · rename_i hcond
          simp only [Option.some.injEq] at hr; subst hr
          obtain ⟨hnu, hdisj⟩ := Bool.and_eq_true_iff.mp hcond
          exact hpar_slot hslot hnu hdisj
        · cases hr
  have hat_elem_eq : ∀ {ls0 : List (Option Nat)} {v : Int},
      boundValue ε ρ h' ls0 idx (.project .value []) = some v →
      boundValue ε ρ h' ls0 idx .elem = some v := by
    intro ls0 v hv
    simp only [boundValue, elementInt] at hv ⊢
    cases hl : ls0[idx]? with
    | none => simp [hl] at hv
    | some o =>
      cases o with
      | none => simp [hl] at hv
      | some l =>
        simp only [hl] at hv ⊢
        cases hu : h'[l]? with
        | none => simp [hu] at hv
        | some u => simpa [hu, termValue, termAt, readPath, kindValue] using hv
  have hpar_atIndex : ∀ {s' : Nat} {kd : Term.Kind} {res : Term ⊕ Int},
      atIndexAppendVal K G Γ k a s' i kd = some res →
      ∃ st' ls', elementsOf (ρ s') = some st' ∧ h[st']?.bind spineEntries = some ls' := by
    intro s' kd res hres
    unfold atIndexAppendVal at hres
    split at hres
    case isFalse => cases hres
    cases hat : atIndexTermOrConst K k.links k.indices s' [] i kd with
    | none => rw [hat] at hres; cases hres
    | some r0 =>
      obtain ⟨w0, st', ls', hwp, hel', hls'⟩ := atIndexTermOrConst_spine hk.2.2.1 hk.2.2.2.2.2 hat
      simp only [readPath, Option.some.injEq] at hwp; subst hwp
      exact ⟨st', ls', hel', hls'⟩
  intro B
  induction B with
  | clause c =>
    intro F hinst hF
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hinst
    have hc'H := LinearClause.toIndexFact_holds.mp hF
    refine (LinearClause.holdsAt_mapVarsOrConst hc' fun x _ => ?_).mp hc'H
    cases x with
    | index =>
      refine ⟨fun t ht => ?_, fun _ hv => by simp [boundForAppend] at hv⟩
      simp only [boundForAppend, Option.some.injEq, Sum.inl.injEq] at ht; subst ht
      simp only [termValue_value, hidx, boundValue]
    | elem =>
      cases hss : selfSlot with
      | some r =>
        obtain ⟨l_self, hl_self, hv_self⟩ := hself_slot r hss
        refine ⟨fun t ht => ?_, fun _ hv => by simp [boundForAppend] at hv⟩
        simp only [boundForAppend, Option.some.injEq, Sum.inl.injEq] at ht; subst ht
        simp only [termValue_value, boundValue, elementInt, hl_self, hv_self, Option.bind_some]
      | none =>
        refine ⟨fun t ht => ?_, fun v hv => ?_⟩
        · simp only [boundForAppend] at ht
          have hdisj_s : spineDisjointFromA G Γ k a selfS [] = true := by
            unfold atIndexAppendVal at ht; split at ht
            · exact (Bool.and_eq_true_iff.mp ‹_›).1
            · cases ht
          obtain ⟨_, z, hz, hzb⟩ := atIndexAppendVal_sound hda htarg he hk hh hρ hK hsa hidx ht hself_hel hself_old
          rw [hself_disj hdisj_s, hz, hat_elem_eq hzb]
        · simp only [boundForAppend] at hv
          have hdisj_s : spineDisjointFromA G Γ k a selfS [] = true := by
            unfold atIndexAppendVal at hv; split at hv
            · exact (Bool.and_eq_true_iff.mp ‹_›).1
            · cases hv
          obtain ⟨_, hzb⟩ := atIndexAppendVal_sound hda htarg he hk hh hρ hK hsa hidx hv hself_hel hself_old
          rw [hself_disj hdisj_s, hat_elem_eq hzb]
    | offset _ => exact ⟨fun _ ht => by simp [boundForAppend] at ht, fun _ hv => by simp [boundForAppend] at hv⟩
    | project kd ep =>
      cases hss : selfSlot with
      | some r =>
        obtain ⟨l_self, hl_self, hv_self⟩ := hself_slot r hss
        refine ⟨fun t ht => ?_, fun _ hv => by simp [boundForAppend] at hv⟩
        simp only [boundForAppend, Option.some.injEq, Sum.inl.injEq] at ht; subst ht
        simp only [boundValue, hl_self, hv_self, Option.bind_some]
        rw [termValue_now rfl, termValue_now rfl]; rfl
      | none =>
        cases ep with
        | cons _ _ => exact ⟨fun _ ht => by simp [boundForAppend] at ht, fun _ hv => by simp [boundForAppend] at hv⟩
        | nil =>
          refine ⟨fun t ht => ?_, fun v hv => ?_⟩
          · simp only [boundForAppend, List.isEmpty_nil, ite_true] at ht
            have hdisj_s : spineDisjointFromA G Γ k a selfS [] = true := by
              unfold atIndexAppendVal at ht; split at ht
              · exact (Bool.and_eq_true_iff.mp ‹_›).1
              · cases ht
            obtain ⟨_, z, hz, hzb⟩ := atIndexAppendVal_sound hda htarg he hk hh hρ hK hsa hidx ht hself_hel hself_old
            rw [hself_disj hdisj_s, hz, hzb]
          · simp only [boundForAppend, List.isEmpty_nil, ite_true] at hv
            have hdisj_s : spineDisjointFromA G Γ k a selfS [] = true := by
              unfold atIndexAppendVal at hv; split at hv
              · exact (Bool.and_eq_true_iff.mp ‹_›).1
              · cases hv
            obtain ⟨_, hzb⟩ := atIndexAppendVal_sound hda htarg he hk hh hρ hK hsa hidx hv hself_hel hself_old
            rw [hself_disj hdisj_s, hzb]
    | parallel s' p' sh kd ep =>
      cases hz : sh.isZero
      · exact ⟨fun _ ht => by simp [boundForAppend, hz] at ht, fun _ hv => by simp [boundForAppend, hz] at hv⟩
      have hsh := IndexShift.eq_zero_of_isZero hz
      subst hsh
      cases hres : resolveParallelAppend K G Γ k a aCls i parWritten s' p' with
      | some r' =>
        refine ⟨fun t ht => ?_, fun _ hv => by simp [boundForAppend, hres] at hv⟩
        simp only [boundForAppend, hres, IndexShift.isZero_zero, Bool.not_true, Bool.false_eq_true, ite_false,
          Option.some.injEq, Sum.inl.injEq] at ht; subst ht
        obtain ⟨a', st', ls', l', hrp, hel', hls', hl', hv'⟩ := hres_par s' p' r' hres
        simp only [boundValue, IndexShift.eval_zero, hrp, hel', hls', hl', hv', Option.bind_some]
        rw [termValue_now rfl, termValue_now rfl]; rfl
      | none =>
        cases p' with
        | cons _ _ => exact ⟨fun _ ht => by simp [boundForAppend, hres] at ht, fun _ hv => by simp [boundForAppend, hres] at hv⟩
        | nil =>
          cases ep with
          | cons _ _ => exact ⟨fun _ ht => by simp [boundForAppend, hres] at ht, fun _ hv => by simp [boundForAppend, hres] at hv⟩
          | nil =>
            refine ⟨fun t ht => ?_, fun v hv => ?_⟩
            · simp only [boundForAppend, hres, IndexShift.isZero_zero, Bool.not_true, Bool.false_eq_true, ite_false,
                List.isEmpty_nil, Bool.and_self, ite_true] at ht
              obtain ⟨st', ls', hel', hls'⟩ := hpar_atIndex ht
              obtain ⟨hls'', z, hz, hzb⟩ := atIndexAppendVal_sound hda htarg he hk hh hρ hK hsa hidx ht hel' hls'
              rw [hz]
              simp only [boundValue, IndexShift.eval_zero, readPath, hel', hls'']
              exact hzb.symm
            · simp only [boundForAppend, hres, IndexShift.isZero_zero, Bool.not_true, Bool.false_eq_true, ite_false,
                List.isEmpty_nil, Bool.and_self, ite_true] at hv
              obtain ⟨st', ls', hel', hls'⟩ := hpar_atIndex hv
              obtain ⟨hls'', hzb⟩ := atIndexAppendVal_sound hda htarg he hk hh hρ hK hsa hidx hv hel' hls'
              simp only [boundValue, IndexShift.eval_zero, readPath, hel', hls'']
              exact hzb
    | free t' =>
      refine ⟨fun t ht => ?_, fun _ hv => by simp [boundForAppend] at hv⟩
      simp only [boundForAppend, Option.some.injEq, Sum.inl.injEq] at ht; subst ht; rfl
  | guarded tgt tag b ih =>
    intro F hinst hF
    cases tgt with
    | self ep =>
      simp only [bodyClauseForAppend] at hinst
      split at hinst
      · rename_i hcond
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
        obtain ⟨⟨rfl, hdisj_s⟩, hat_tg⟩ := hcond
        obtain ⟨v_tg, hv_read, hv_tag⟩ := atIndexTag_read hK hk.2.2.1 hk.2.2.2.2.2 hidx hat_tg (ls0 := ls_s_old)
        simp only [ElemTarget.read, IndexShift.eval_zero, readPath, hself_hel, hself_old] at hv_read
        cases hl : ls_s_old[idx]? with
        | none => simp [hl] at hv_read
        | some o =>
          cases o with
          | none => simp [hl] at hv_read
          | some l =>
            simp only [hl] at hv_read
            obtain ⟨u, hu, hrg⟩ := Option.bind_eq_some_iff.mp hv_read
            simp only [readGuard, Option.some.injEq] at hrg; subst hrg
            have hcell := elemCell_denseAppend hda hh htarg hself_old (List.mem_of_getElem? hl)
            refine .inl ⟨u, ?_, hv_tag⟩
            simp only [ElemTarget.read, hself_disj hdisj_s, hl, hcell, hu, Option.bind_some, readGuard]
      · cases hss : selfSlot with
        | some r =>
          rw [hss] at hinst
          obtain ⟨Fb, hFb, rfl⟩ := Option.map_eq_some_iff.mp hinst
          rw [← hss] at hFb
          obtain ⟨l_self, hl_self, hv_self⟩ := hself_slot r hss
          obtain ⟨w, hrg, hor⟩ := hF
          exact hor.elim
            (fun htg => .inl ⟨w, by simp only [ElemTarget.read, hl_self, hv_self, Option.bind_some]; exact hrg, htg⟩)
            (fun hr => .inr ⟨fun _ => ⟨w, by simp only [ElemTarget.read, hl_self, hv_self, Option.bind_some]; exact hrg⟩, ih hFb hr⟩)
        | none =>
          rw [hss] at hinst
          cases ep with
          | cons _ _ => simp at hinst
          | nil =>
            simp only [List.isEmpty_nil, ite_true] at hinst
            rw [← hss] at hinst
            exact .inr ⟨fun h => (by cases h), ih hinst hF⟩
    | parallel s' p' sh ep =>
      simp only [bodyClauseForAppend] at hinst
      cases hz : sh.isZero
      · simp [hz] at hinst
      have hsh := IndexShift.eq_zero_of_isZero hz
      subst hsh
      simp only [IndexShift.isZero_zero, Bool.not_true, Bool.false_eq_true, ite_false] at hinst
      split at hinst
      · rename_i hcond
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
        obtain ⟨⟨⟨rfl, rfl⟩, hdisj'⟩, hat_tg⟩ := hcond
        obtain ⟨v_tg, hv_read, hv_tag⟩ := atIndexTag_read hK hk.2.2.1 hk.2.2.2.2.2 hidx hat_tg (ls0 := ls_s)
        simp only [ElemTarget.read, IndexShift.eval_zero, readPath] at hv_read
        cases hel' : elementsOf (ρ s') with
        | none => simp [hel'] at hv_read
        | some st' =>
          simp only [hel'] at hv_read
          cases hls' : h[st']?.bind spineEntries with
          | none => simp [hls'] at hv_read
          | some ls' =>
            simp only [hls'] at hv_read
            cases hl : ls'[idx]? with
            | none => simp [hl] at hv_read
            | some o =>
              cases o with
              | none => simp [hl] at hv_read
              | some l =>
                simp only [hl] at hv_read
                obtain ⟨u, hu, hrg⟩ := Option.bind_eq_some_iff.mp hv_read
                simp only [readGuard, Option.some.injEq] at hrg; subst hrg
                have hst_eq := elementsOf_denseAppend_eq hda htarg he hk hh hρ hsa rfl hel' hdisj'
                have hcell := elemCell_denseAppend hda hh htarg hls' (List.mem_of_getElem? hl)
                refine .inl ⟨u, ?_, hv_tag⟩
                simp only [ElemTarget.read, IndexShift.eval_zero, readPath, hel', hst_eq, hls', hl, hcell, hu, Option.bind_some, readGuard]
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hinst
        obtain ⟨r', hr', Fb, hFb, rfl⟩ := hinst
        obtain ⟨a', st', ls', l', hrp, hel', hls', hl', hv'⟩ := hres_par s' p' r' hr'
        obtain ⟨w, hrg, hor⟩ := hF
        exact hor.elim (fun htg => .inl ⟨w, by simp only [ElemTarget.read, IndexShift.eval_zero, hrp, hel', hls', hl', hv', Option.bind_some]; exact hrg, htg⟩)
          (fun hr => .inr ⟨fun _ => ⟨w, by simp only [ElemTarget.read, IndexShift.eval_zero, hrp, hel', hls', hl', hv', Option.bind_some]; exact hrg⟩, ih hFb hr⟩)
  | either A B ihA ihB =>
    intro F hinst hF
    simp only [bodyClauseForAppend] at hinst
    cases hA : bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten A <;>
    cases hB : bodyClauseForAppend K G Γ k a aCls i selfS selfSlot parWritten B <;>
    rw [hA, hB] at hinst <;> simp only [Option.some.injEq, reduceCtorEq] at hinst
    · subst hinst; exact .inr (ihB hB hF)
    · subst hinst; exact .inl (ihA hA hF)
    · subst hinst; exact hF.imp (ihA hA) (ihB hB)

/-- Soundness of `denseAppendAtomsCore` for any `DenseAppendHeap` transition
(shared by dense-append writes `a[i] = v` and single-element `a.push(v)`). -/
theorem denseAppendAtomsCore_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {k : Knowledge} {a i v target fresh m : Nat} {b : UInt64}
    {W : WorldT (m + 4)} {ρ : Env} {h h' : Heap} {ls : List (Option Nat)}
    (hda : DenseAppendHeap h h' target fresh ls (ρ v))
    (htarg : ∃ o, roleAt W target = some (.owned o (.spine .array)))
    (hmax' : (placeAt ls ls.length fresh).length ≤ maxArrayLength)
    (he : EnvOk G Γ ρ (m + 4) W) (hk : Holds k ε ρ h) (hh : HeapOk (m + 4) W h) (hρ : RootsOk W ρ)
    (hs0 : Footprints.spineOf (ρ a) = some target)
    (hb : ρ i = .num b) (hsi : SafeIntegers.SafeInt b (ls.length : Int)) :
    IndexHolds ε (denseAppendAtomsCore G Γ k a i v) ρ h' := by
  let K := knownOf k.indices
  let aCls := HeapLinks.aliases k.links a
  have hK : K.Holds (termValuation ε ρ h) := knownOf_holds hk.2.2.2.2.2
  have hidx_int : intValue (ρ i) = some (ls.length : Int) := by rw [hb]; exact intValue_num hsi
  intro atom hm hcond
  simp only [denseAppendAtomsCore] at hm
  have hm' := List.mem_eraseDups.mp hm
  rcases List.mem_cons.mp hm' with rfl | hm'
  · -- 1. `element v a (.ofSlot i)`
    refine ⟨target, placeAt ls ls.length fresh, ls.length, elementsOf_spine hs0,
      by rw [hda.new_spine]; rfl, IndexShift.eval_ofSlot.mpr hidx_int,
      by rw [placeAt_length]; omega, fun l hl' => ?_, fun hho => ?_⟩
    · rw [placeAt_getElem?] at hl'; simp only [ite_true, Option.some.injEq] at hl'; subst hl'
      exact hda.fresh_val
    · rw [placeAt_getElem?] at hho; simp at hho
  rcases List.mem_append.mp hm' with hm_tag_kept | hm_ev
  · rcases List.mem_append.mp hm_tag_kept with hm_tag | hm_kept
    · -- 2. `atIndex a i` with a tag every value of `v` meets
      cases hV : HeapExpressionRules.valuesAt G Γ k v with
      | none => rw [hV] at hm_tag; cases hm_tag
      | some V =>
        rw [hV] at hm_tag
        obtain ⟨tg, htg_mem, rfl⟩ := List.mem_map.mp hm_tag
        have htg_only := (List.mem_filter.mp htg_mem).2
        have htg_holds : tg.holds (ρ v) := onlyTag_mem htg_only (HeapExpressionRules.valuesAt_sound hV he hk)
        exact ⟨ρ a, target, placeAt ls ls.length fresh, ls.length, rfl, elementsOf_spine hs0,
          by rw [hda.new_spine]; rfl, IndexShift.eval_ofSlot.mpr hidx_int, by rw [placeAt_length]; omega,
          .inl ⟨fresh, ρ v, by rw [placeAt_getElem?]; simp, hda.fresh_val, htg_holds⟩⟩
    · -- 3. `factKeptByDenseAppend`
      obtain ⟨ha_mem, hfk⟩ := List.mem_filter.mp hm_kept
      exact factKeptByDenseAppend_holds hda htarg he hh hρ hs0 hk hfk
        (hk.2.2.2.2.2 atom ha_mem hcond)
  -- 4. `every` preservation and extension
  obtain ⟨src, hsrc_mem, hflat⟩ := List.mem_flatMap.mp hm_ev
  split at hflat
  · cases hflat
  rename_i hnone
  have hnone' : src.cond = none := by
    cases hsc : src.cond with
    | none => rfl
    | some _ => exact absurd (by simp [hsc]) hnone
  have hsrc_H := hk.2.2.2.2.2 src hsrc_mem (fun b hb => by rw [hnone'] at hb; cases hb)
  cases hpeel : peelSlotGuards src.fact with
  | mk gs core =>
  rw [hpeel] at hflat
  have hwrap : wrapSlotGuards gs core = src.fact := peelSlotGuards_wrap hpeel
  cases hsf : core <;> simp only [hsf] at hflat <;> try cases hflat
  rename_i s_ev p_ev start stop body
  cases p_ev with
  | cons _ _ => simp at hflat
  | nil =>
  subst hsf
  rw [← hwrap] at hsrc_H
  dsimp only at hflat
  let k' := gs.foldl (fun acc p => assumeGuardFalse acc p.1 p.2) k
  let K' := knownAfterGuards K gs k'
  split at hflat
  · cases hflat
  rename_i hcond_not
  have hcond_ok : (start.defined k'.indices && stop.defined k'.indices &&
      start.base.all (termKeptByDenseAppend G Γ k' a) &&
      K'.entails ((IndexBound.ofTerm (.value i)).leFact stop)) = true := by
    simpa only [k', K', K, Bool.not_eq_true', Bool.not_eq_false] using hcond_not
  obtain ⟨⟨⟨-, -⟩, hstart_kept⟩, hent_stop⟩ := by
    simpa only [Bool.and_eq_true] using hcond_ok
  have hbody_at : ∀ (hk' : Holds k' ε ρ h) (hgs : ∀ p ∈ gs, ¬ p.2.holds (ρ p.1))
      (hK' : K'.Holds (termValuation ε ρ h)) selfSlot parWritten,
      (∀ v0, parWritten = some v0 → ρ v0 = ρ v) →
      ∀ st0 ls0 ls_t, elementsOf (ρ s_ev) = some st0 → h[st0]?.bind spineEntries = some ls0 →
      (spineDisjointFromA G Γ k' a s_ev [] = true → ls_t = ls0) →
      (∀ r, selfSlot = some r → ∃ l_self, ls_t[ls.length]? = some (some l_self) ∧ h'[l_self]? = some (ρ r)) →
      bodyHoldsAtAppend K' G Γ k' gs a aCls i s_ev selfSlot parWritten body = true →
      ∀ B ∈ body, B.HoldsAt ε ρ h' ls_t ls.length := by
    intro hk' hgs hK' selfSlot parWritten hpw st0 ls0 ls_t hel0 hls0 hdisj_eq hslot hba B hB
    have hBc := List.all_eq_true.mp hba B hB
    simp only [Bool.or_eq_true] at hBc
    rcases hBc with hdir | hpar_ai
    · cases hinst : bodyClauseForAppend K' G Γ k' a aCls i s_ev selfSlot parWritten B with
      | none => simp [hinst] at hdir
      | some F =>
        simp only [hinst] at hdir
        obtain ⟨hchk, hfk⟩ := Bool.and_eq_true_iff.mp hdir
        have hF_h : F.HoldsAt ε ρ h := by
          have hres := indicesCheckWith_sound (denseTags_sound he hk' hgs)
            (fun _ _ hm => HeapLinks.aliases_eq hk'.2.2.1 hm) hk'.2.2.1 hchk hk'.2.2.2.2.2
            { fact := F } (List.mem_singleton_self _) (fun _ hc' => by cases hc')
          rwa [show PointClaims.mapEnv none ρ = ρ from by funext x; rfl] at hres
        have hF_h' := factKeptByDenseAppend_holds hda htarg he hh hρ hs0 hk' hfk hF_h
        exact bodyClauseForAppend_sound hda htarg he hk' hh hρ hK' hs0
          (fun x hx => HeapLinks.aliases_eq hk.2.2.1 hx) hpw hidx_int rfl
          hel0 hls0 hdisj_eq hslot hinst hF_h'
    · obtain ⟨-, hai⟩ := Bool.and_eq_true_iff.mp hpar_ai
      cases hss : selfSlot with
      | none => simp [hss] at hai
      | some r =>
        simp only [hss] at hai
        obtain ⟨l_self, hsl, hsv⟩ := hslot r hss
        cases hinst : bodyClauseAsAtIndex G Γ k' a i r B with
        | none => simp [hinst] at hai
        | some F =>
          simp only [hinst] at hai
          obtain ⟨hchk, hfk⟩ := Bool.and_eq_true_iff.mp hai
          have hF_h : F.HoldsAt ε ρ h := by
            have hres := indicesCheckWith_sound (denseTags_sound he hk' hgs)
              (fun _ _ hm => HeapLinks.aliases_eq hk'.2.2.1 hm) hk'.2.2.1 hchk hk'.2.2.2.2.2
              { fact := F } (List.mem_singleton_self _) (fun _ hc' => by cases hc')
            rwa [show PointClaims.mapEnv none ρ = ρ from by funext x; rfl] at hres
          have hF_h' := factKeptByDenseAppend_holds hda htarg he hh hρ hs0 hk' hfk hF_h
          exact bodyClauseAsAtIndex_sound hk' hidx_int hsl hsv hinst hF_h'
  have hK'_of : ∀ (hk' : Holds k' ε ρ h), K'.Holds (termValuation ε ρ h) := fun hk' => by
    dsimp only [K', knownAfterGuards]; split
    · exact hK
    · exact knownOf_holds hk'.2.2.2.2.2
  have hi_le_stop : ∀ (hk' : Holds k' ε ρ h) {n0 : Int},
      stop.eval ε ρ h = some n0 → (ls.length : Int) ≤ n0 := by
    intro hk' n0 hstop0
    have hent := Linear.Known.entails_sound (hK'_of hk') hent_stop
    have hiEval : (IndexBound.ofTerm (.value i)).eval ε ρ h = some (ls.length : Int) := by
      simp [IndexBound.ofTerm, IndexBound.eval, termValue_value, hidx_int]
    have hle_ev := IndexBound.leFact_sound hiEval hstop0 hent
    omega
  split at hflat
  · -- Case 1: `s_ev ∈ aCls` (single-array `every` on `a`)
    rename_i hsa_ev
    split at hflat
    case isFalse => cases hflat
    rename_i hbk
    simp only [List.all_eq_true] at hbk
    have hs_eq : ρ s_ev = ρ a := HeapLinks.aliases_eq hk.2.2.1 (List.contains_iff_mem.mp hsa_ev)
    rcases List.mem_cons.mp hflat with rfl | hflat
    · -- Interval `[start, i)`
      refine wrapSlotGuards_elim hk hsrc_H fun hk' _ hcore_H => ?_
      obtain ⟨w0, st0, ls0, m0, n0, hw0, hel0, hls0, hstart0, hstop0, hall0⟩ := hcore_H
      simp only [readPath, Option.some.injEq] at hw0; subst hw0
      rw [hs_eq, elementsOf_spine hs0] at hel0; cases hel0
      rw [hda.old_spine] at hls0
      simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls0; subst hls0
      have hi_le_n0 := hi_le_stop hk' hstop0
      have hstart' := boundKeptByDenseAppend_holds hda htarg he hk' hh hρ hs0 hstart_kept hstart0
      refine ⟨ρ s_ev, target, placeAt ls ls.length fresh, m0, ls.length, rfl,
        by rw [hs_eq]; exact elementsOf_spine hs0, by rw [hda.new_spine]; rfl,
        hstart', by simp [IndexBound.ofTerm, IndexBound.eval, termValue_value, hidx_int],
        fun j0 hlo hj0 B hB => ?_⟩
      exact bodyClauseKeptByDenseAppend_holds hda htarg he hk' hh hρ hs0
        (by rw [hs_eq]; exact elementsOf_spine hs0) (by rw [hda.old_spine]; rfl)
        (fun d l hl0 => by
          have hlt0 : j0 + d < ls.length := (List.getElem?_eq_some_iff.mp hl0).1
          rw [placeAt_getElem?]; simp only [Nat.ne_of_lt hlt0, hlt0, ite_false, ite_true, hl0])
        (fun _ => by omega) (hbk B hB) (hall0 j0 hlo (by omega) B hB)
    · -- Full extension to `[start, s_ev.length)`
      split at hflat
      case isFalse => cases hflat
      rename_i hba
      simp only [List.mem_singleton] at hflat; subst hflat
      refine wrapSlotGuards_elim hk hsrc_H fun hk' hgs hcore_H => ?_
      obtain ⟨w0, st0, ls0, m0, n0, hw0, hel0, hls0, hstart0, hstop0, hall0⟩ := hcore_H
      simp only [readPath, Option.some.injEq] at hw0; subst hw0
      have hel0' := hel0
      rw [hs_eq, elementsOf_spine hs0] at hel0'; cases hel0'
      have hls0' := hls0
      rw [hda.old_spine] at hls0'
      simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls0'; subst hls0'
      have hi_le_n0 := hi_le_stop hk' hstop0
      have hstart' := boundKeptByDenseAppend_holds hda htarg he hk' hh hρ hs0 hstart_kept hstart0
      refine ⟨ρ s_ev, target, placeAt ls ls.length fresh, m0, (placeAt ls ls.length fresh).length, rfl,
        by rw [hs_eq]; exact elementsOf_spine hs0, by rw [hda.new_spine]; rfl,
        hstart',
        by simp only [IndexBound.ofTerm, IndexBound.eval, termValue_length, hs_eq, Option.map_eq_some_iff]
           exact ⟨_, lengthOf_of_spine hs0 hda.new_spine hmax', by omega⟩,
        fun j0 hlo hj0 B hB => ?_⟩
      rw [placeAt_length] at hj0
      by_cases hjlt : j0 < ls.length
      · exact bodyClauseKeptByDenseAppend_holds hda htarg he hk' hh hρ hs0
          (by rw [hs_eq]; exact elementsOf_spine hs0) (by rw [hda.old_spine]; rfl)
          (fun d l hl0 => by
            have hlt0 : j0 + d < ls.length := (List.getElem?_eq_some_iff.mp hl0).1
            rw [placeAt_getElem?]; simp only [Nat.ne_of_lt hlt0, hlt0, ite_false, ite_true, hl0])
          (fun _ => hjlt) (hbk B hB) (hall0 j0 hlo (by omega) B hB)
      · have hjeq : j0 = ls.length := by omega
        subst hjeq
        have hnot_disj : spineDisjointFromA G Γ k' a s_ev [] = true → False := fun hdisj =>
          spineDisjointFromA_ne he hk' hh hρ hs0 rfl (by rw [hs_eq]; exact hs0) hdisj rfl
        exact hbody_at hk' hgs (hK'_of hk') (some v) none (fun _ h => by cases h) target ls
          (placeAt ls ls.length fresh) hel0 hls0
          (fun hdisj => absurd hdisj hnot_disj)
          (fun r hr => by cases hr; exact ⟨fresh, by rw [placeAt_getElem?]; simp, hda.fresh_val⟩)
          hba B hB
  · -- Case 2: `s_ev` apart from `a`, referencing `a` in parallel
    split at hflat
    case isFalse => cases hflat
    rename_i hpar_cond
    simp only [Bool.and_eq_true, List.all_eq_true] at hpar_cond
    obtain ⟨⟨hdisj_s, -⟩, hbk⟩ := hpar_cond
    split at hflat
    case isFalse => cases hflat
    rename_i hba
    have hcase2 : ∀ (hk' : Holds k' ε ρ h) (hgs : ∀ p ∈ gs, ¬ p.2.holds (ρ p.1))
        (hcore_H : (IndexFact.every s_ev [] start stop body).HoldsAt ε ρ h),
        ∃ st0 ls0 m0, elementsOf (ρ s_ev) = some st0 ∧
          h'[st0]?.bind spineEntries = some ls0 ∧
          start.eval ε ρ h' = some m0 ∧
          ∀ j0 : Nat, m0 ≤ (j0 : Int) → j0 < ls.length + 1 → ∀ B ∈ body, B.HoldsAt ε ρ h' ls0 j0 := by
      intro hk' hgs hcore_H
      obtain ⟨w0, st0, ls0, m0, n0, hw0, hel0, hls0, hstart0, hstop0, hall0⟩ := hcore_H
      simp only [readPath, Option.some.injEq] at hw0; subst hw0
      have hi_le_n0 := hi_le_stop hk' hstop0
      have hstart' := boundKeptByDenseAppend_holds hda htarg he hk' hh hρ hs0 hstart_kept hstart0
      have hst_eq := elementsOf_denseAppend_eq hda htarg he hk' hh hρ hs0 rfl hel0 hdisj_s
      have hslot_ok : ∀ r, appendSelfSlot K' G Γ k' s_ev i = some r →
          ∃ l_r, ls0[ls.length]? = some (some l_r) ∧ h'[l_r]? = some (ρ r) := by
        intro r hr
        simp only [appendSelfSlot] at hr
        cases hps : parallelSlot K' k'.links k'.indices s_ev [] i with
        | none => simp [hps] at hr
        | some r' =>
          simp only [hps] at hr
          split at hr
          · rename_i hnu
            simp only [Option.some.injEq] at hr; subst hr
            obtain ⟨hlt_s, hpres_s, hhole_s⟩ :=
              parallelSlot_read0 (hK'_of hk') hk'.2.2.1 hk'.2.2.2.2.2 hidx_int hps rfl hel0 hls0
            cases hl0 : ls0[ls.length]? with
            | none => exact absurd (List.getElem?_eq_none_iff.mp hl0) (by omega)
            | some o =>
              cases o with
              | none => exact absurd (hhole_s hl0) (slotNotUndef_sound he hk' hnu)
              | some l_r =>
                exact ⟨l_r, rfl, by
                  rw [elemCell_denseAppend hda hh htarg hls0 (List.mem_of_getElem? hl0)]
                  exact hpres_s l_r hl0⟩
          · cases hr
      refine ⟨st0, ls0, m0, hel0, by rw [hst_eq]; exact hls0, hstart', fun j0 hlo hj0 B hB => ?_⟩
      by_cases hjlt : j0 < ls.length
      · exact bodyClauseKeptByDenseAppend_holds hda htarg he hk' hh hρ hs0 hel0 hls0
          (fun _ _ h => h) (fun _ => hjlt) (hbk B hB) (hall0 j0 hlo (by omega) B hB)
      · have hjeq : j0 = ls.length := by omega
        subst hjeq
        exact hbody_at hk' hgs (hK'_of hk') _ (some v) (fun v0 hv0 => by cases hv0; rfl) st0 ls0 ls0
          hel0 hls0 (fun _ => rfl) hslot_ok hba B hB
    rcases List.mem_cons.mp hflat with rfl | hflat
    · -- Extension to `[start, a.length)`
      refine wrapSlotGuards_elim hk hsrc_H fun hk' hgs hcore_H => ?_
      obtain ⟨st0, ls0, m0, hel0, hls0', hstart', hstep_all⟩ := hcase2 hk' hgs hcore_H
      refine ⟨ρ s_ev, st0, ls0, m0, (placeAt ls ls.length fresh).length, rfl, hel0, hls0', hstart',
        by simp only [IndexBound.ofTerm, IndexBound.eval, termValue_length, Option.map_eq_some_iff]
           exact ⟨_, lengthOf_of_spine hs0 hda.new_spine hmax', by omega⟩,
        fun j0 hlo hj0 B hB => hstep_all j0 hlo (by rw [placeAt_length] at hj0; omega) B hB⟩
    · -- Extension to `[start, s_ev.length)` when `s_ev.length ≤ i + 1`
      split at hflat
      case isFalse => cases hflat
      rename_i hs_len_cond
      simp only [List.mem_singleton] at hflat; subst hflat
      refine wrapSlotGuards_elim hk hsrc_H fun hk' hgs hcore_H => ?_
      obtain ⟨st0, ls0, m0, hel0, hls0', hstart', hstep_all⟩ := hcase2 hk' hgs hcore_H
      obtain ⟨hdef_s, hent_s⟩ := Bool.and_eq_true_iff.mp hs_len_cond
      obtain ⟨ns, hns⟩ := Option.isSome_iff_exists.mp (termDefined_sound hk'.2.2.2.2.2 hdef_s)
      have hns' : termValue ε ρ h' (.length s_ev) = some ns :=
        termKeptByDenseAppend_holds hda htarg he hk' hh hρ hs0
          (by simp [termKeptByDenseAppend, Term.length, hdisj_s]) hns
      have hns_le : ns ≤ (ls.length : Int) + 1 := by
        have hl_s := Linear.Known.entails_sound (hK'_of hk') hent_s
        simp only [Linear.Fact.Holds, Linear.Form.eval, termValuation, hns, termValue_value,
          hidx_int, Option.getD_some] at hl_s
        omega
      refine ⟨ρ s_ev, st0, ls0, m0, ns, rfl, hel0, hls0', hstart',
        by simp only [IndexBound.ofTerm, IndexBound.eval, hns', Option.map_some, Int.add_zero],
        fun j0 hlo hj0 B hB => hstep_all j0 hlo (by omega) B hB⟩

theorem denseAppendAtoms_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {k : Knowledge} {a i v : Nat} {sub : PositiveCertificates.SubtypeChoices ι}
    (hc : boundedWriteCheck G images j k a i v sub = true) {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) (hρ : RootsOk W ρ) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' _ => IndexHolds ε (denseAppendAtoms G j.context k a i v) ρ h') n W h (instantiate 0 ρ j.term) := by
  have hsafe0 := boundedWrite_sound hc he hk hw hh href
  have hcheck := hc
  simp only [boundedWriteCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hslots, -⟩, htypes⟩, hbd⟩, -⟩ := hcheck
  cases hRa : j.context[a]? with
  | none =>
    exact weaken (fun _ _ _ => by simp [denseAppendAtoms, hRa, IndexHolds]) hsafe0
  | some R =>
    cases hEa : writableElement G R with
    | none =>
      exact weaken (fun _ _ _ => by simp [denseAppendAtoms, hRa, hEa, IndexHolds]) hsafe0
    | some E_a =>
      let K := knownOf k.indices
      let aCls := HeapLinks.aliases k.links a
      let iCls := HeapLinks.aliases k.links i
      by_cases hda_cond : (aCls.any fun a' => iCls.any fun i' =>
          K.entails (.le [(.length a', 1), (.value i', -1)] 0)) = true
      case neg =>
        have hnil : denseAppendAtoms G j.context k a i v = [] := by
          simp [denseAppendAtoms, hRa, hEa, K, aCls, iCls, hda_cond]
        rw [hnil]
        exact weaken (fun _ _ _ => indexHolds_nil _ _) hsafe0
      have hvl : v < j.context.length := by
        rw [hRa] at htypes
        split at htypes
        · rename_i V hV; exact (List.getElem?_eq_some_iff.mp hV).1
        · cases htypes
      obtain ⟨fs, vs, os, ms, ks, st_keys, sr, S_a, pr_a, hrep, hm_sp, hS_a⟩ := writableElement_sound hEa
      obtain ⟨s, ls, b, idx, hs0, hl, hb, hidx, hle⟩ := bounded_sound hbd hk
      have hle' : idx ≤ ls.length := by simpa using hle
      obtain ⟨flds, cd, oid, hoi⟩ : ∃ flds cd oid, ρ a = .objAt flds cd oid := by
        cases hra : ρ a
        case objAt => exact ⟨_, _, _, rfl⟩
        all_goals rw [hra] at hs0; simp [Footprints.spineOf, Footprints.fieldsOf] at hs0
      have hfl : flds.lookup arraySpineKey = some s := by
        simpa [Footprints.spineOf, Footprints.fieldsOf, hoi] using hs0
      have hval : isVal (ρ v) = true := (meaning_value (he.2 v _ (List.getElem?_eq_getElem hvl))).1
      have hK : K.Holds (termValuation ε ρ h) := knownOf_holds hk.2.2.2.2.2
      have hidx_int : intValue (ρ i) = some (idx : Int) := by
        rw [hb]; exact intValue_num (index_safeInt hidx)
      have hidx_eq_of : n ≥ 4 → idx = ls.length := fun hn4 => by
        obtain ⟨a', ha', hi'⟩ := List.any_eq_true.mp hda_cond
        obtain ⟨i', hi'm, hent⟩ := List.any_eq_true.mp hi'
        have haeq : ρ a' = ρ a := HeapLinks.aliases_eq hk.2.2.1 ha'
        have hieq : ρ i' = ρ i := HeapLinks.aliases_eq hk.2.2.1 hi'm
        have hlen_a : termValue ε ρ h (.length a') = some (ls.length : Int) := by
          simp only [termValue_length, haeq]
          refine lengthOf_of_spine hs0 hl ?_
          obtain ⟨flds1, l1, c1, oid1, h1, hf1, hlk1, hag1⟩ :=
            recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S_a, hm_sp, rfl⟩)
              ((represents_raw hrep n W _) (he.2 a R hRa)).1.1
          rw [hoi] at h1; cases h1; rw [hfl] at hf1; cases hf1
          obtain ⟨u1, hu1, huc1⟩ := hh.1.2 s c1 hlk1
          rw [hl] at hu1; cases hu1
          have hsp1 := (hag1 (n - 1) (by omega) _ _).mp (huc1 (n - 1) (by omega))
          obtain ⟨ls1, heq1, -, -, hmax1, -⟩ := ((represents_raw hS_a (n - 1) _ _) hsp1).1
          cases heq1; exact hmax1
        have hli := Linear.Known.entails_sound hK hent
        simp only [Linear.Fact.Holds, Linear.Form.eval, termValuation, hlen_a, termValue_value, hieq,
          hidx_int, Option.getD_some] at hli
        omega
      rw [boundedSlots_eq hslots] at hsafe0 ⊢
      have hsafe := HeapObservations.erase hsafe0
      simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero, hoi, hb] at hsafe ⊢
      refine elementWrite_post4 hfl hl hval (fun hn4 cell hcell => ?_) (fun hn4 i' hi' _ => ?_) hsafe
      · have hidx_eq := hidx_eq_of hn4
        simp only [elemLoc, hidx, hidx_eq, Option.bind_some, List.getElem?_eq_none (Nat.le_refl _)] at hcell
        cases hcell
      · rw [hidx] at hi'; cases hi'
        have hidx_eq := hidx_eq_of hn4
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have htl : s < h.length := (List.getElem?_eq_some_iff.mp hl).1
        let h' := (h ++ [ρ v]).set s (.arr (placeAt ls ls.length h.length))
        have hda : DenseAppendHeap h h' s h.length ls (ρ v) := by
          refine ⟨htl, hl, ?_, ?_, fun l hlt hne => ?_⟩
          · rw [List.getElem?_set_self (by simp; omega)]
          · rw [List.getElem?_set_ne (by omega), List.getElem?_append_right (Nat.le_refl _)]
            simp
          · rw [List.getElem?_set_ne (Ne.symm hne), List.getElem?_append_left hlt]
        have htarg : ∃ o, roleAt W s = some (.owned o (.spine .array)) := by
          have hsr : SlotRole arraySpineKey (roleAt W s) :=
            (hρ a) (.slot arraySpineKey s) (by rw [hoi]; exact refs_obj_slot_mem hfl)
          rcases hr : roleAt W s with _ | role
          · rw [hr] at hsr; cases hsr
          · rw [hr] at hsr
            cases role with
            | mk b o =>
              cases b with
              | spine f => cases f with | array => exact ⟨o, rfl⟩ | view => simp [SlotRole] at hsr
              | _ => simp [SlotRole] at hsr
        have hmax' : (placeAt ls ls.length h.length).length ≤ maxArrayLength := by
          have := indexOfBits_lt hidx; rw [placeAt_length]; omega
        rw [hidx_eq]
        change IndexHolds ε (denseAppendAtoms G j.context k a i v) ρ h'
        have heq_da : denseAppendAtoms G j.context k a i v = denseAppendAtomsCore G j.context k a i v := by
          simp [denseAppendAtoms, hRa, hEa, K, aCls, iCls, hda_cond]
        rw [heq_da]
        exact denseAppendAtomsCore_holds hda htarg hmax' he hk hh hρ hs0 hb (hidx_eq ▸ index_safeInt hidx)

end Verification.IndexWrites

namespace Verification.HeapExpressionRules
variable {ε : Verification.HeapKnowledge.EntryState}
open ProgramCertificates PositiveGraphs HeapObservations
open PositiveCertificates (InstanceImageCheck)

theorem indexHolds_append {as bs : List HeapKnowledge.IndexAtom} {ρ h}
    (ha : HeapKnowledge.IndexHolds ε as ρ h) (hb : HeapKnowledge.IndexHolds ε bs ρ h) :
    HeapKnowledge.IndexHolds ε (as ++ bs) ρ h := fun a hm hc =>
  (List.mem_append.mp hm).elim (fun hm => ha a hm hc) (fun hm => hb a hm hc)

/-- Literal allocation states its length and fresh locations and frames old index facts. -/
@[nospecialize] def Checker.emptyArrays [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    (base : Checker G images) : Checker G images where
  run := fun j k e codes sums => (base.run j k e codes sums).map fun out =>
    { out with indices := out.indices ++ IndexWrites.literalArrayAtoms j.context.length j.term ++
        (if (IndexWrites.literalArrayAtoms j.context.length j.term).isEmpty then [] else HeapKnowledge.shiftIndices k.indices) ++
        IndexWrites.regionAtoms G j.context k j.term
               separation := if (IndexWrites.literalArrayAtoms j.context.length j.term).isEmpty then out.separation
        else HeapSeparation.allocate k.separation j.context.length (contractFields G j.context) }
  select := fun j k e codes sums => (base.select j k e codes sums).map fun out =>
    { out with indices := out.indices ++ IndexWrites.literalArrayAtoms j.context.length j.term ++
        (if (IndexWrites.literalArrayAtoms j.context.length j.term).isEmpty then [] else HeapKnowledge.shiftIndices k.indices) ++
        IndexWrites.regionAtoms G j.context k j.term
               separation := if (IndexWrites.literalArrayAtoms j.context.length j.term).isEmpty then out.separation
        else HeapSeparation.allocate k.separation j.context.length (contractFields G j.context) }
  sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hρ
    simp only [CheckResult.map, Option.map_eq_some_iff] at hc
    obtain ⟨out0, hrun, rfl⟩ := hc
    have hs := base.sound hrun hcodes hsums he hk hw hh href hρ
    refine weaken (fun _ _ hr =>
      let hq := hr.1; ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, ?_,
      hq.1.2.2.2.2.1, indexHolds_append (indexHolds_append (indexHolds_append hq.1.2.2.2.2.2 hq.2.1) ?_) hr.2⟩)
      (IndexWrites.regionAtoms_holds he hk hh hρ (IndexWrites.literalArrayAtoms_holds he hk hh hs))
    · split
      · exact hr.1.1.2.2.2.1
      · have hp := hr.1.2.2
        simp only [*, Bool.false_eq_true, ite_false] at hp
        exact hp.1
    · split
      · exact HeapKnowledge.indexHolds_nil _ _
      · have hp := hr.1.2.2
        simp only [*, Bool.false_eq_true, ite_false] at hp
        exact hp.2
  normal := base.normal
  normal_sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hn
    simp only [CheckResult.map, Option.map_eq_some_iff] at hc
    obtain ⟨out0, hrun, -⟩ := hc
    exact base.normal_sound hrun hcodes hsums he hk hw hh href hn

/-- A checker whose steps on slots state the index atoms of their result
(`IndexWrites.stepAtoms`: `length-observed`, `index-mask`, `index-equal`,
`bound-compare`) beside what `base` gives; every step is otherwise `base`'s. -/
@[nospecialize] def Checker.indexing [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    (base : Checker G images) : Checker G images where
  run := fun j k e codes sums => (base.emptyArrays.run j k e codes sums).map fun out =>
    { out with indices := out.indices ++ (IndexWrites.stepAtoms G j.context k j.term ++
        IndexWrites.linearAtoms G j.context k j.term ++ IndexWrites.lengthAtoms k j.context j.term ++
        IndexWrites.bitMaskAtoms j.context k j.term) }
  select := fun j k e codes sums => (base.emptyArrays.select j k e codes sums).map fun out =>
    { out with indices := out.indices ++ (IndexWrites.stepAtoms G j.context k j.term ++
        IndexWrites.linearAtoms G j.context k j.term ++ IndexWrites.lengthAtoms k j.context j.term ++
        IndexWrites.bitMaskAtoms j.context k j.term) }
  sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hρ
    simp only [CheckResult.map, Option.map_eq_some_iff] at hc
    obtain ⟨out0, hrun, rfl⟩ := hc
    have hs := base.emptyArrays.sound hrun hcodes hsums he hk hw hh href hρ
    exact weaken (fun h' u hq => ⟨hq.1.1.1.1.1, hq.1.1.1.1.2.1, hq.1.1.1.1.2.2.1, hq.1.1.1.1.2.2.2.1, hq.1.1.1.1.2.2.2.2.1,
      indexHolds_append hq.1.1.1.1.2.2.2.2.2
        (indexHolds_append (indexHolds_append (indexHolds_append hq.1.1.1.2 hq.1.1.2) hq.1.2) hq.2)⟩)
      (IndexWrites.bitMaskAtoms_holds he hk
        (IndexWrites.lengthAtoms_holds he hk (IndexWrites.linearAtoms_holds he hk (IndexWrites.stepAtoms_holds he hk hs))))
  normal := base.emptyArrays.normal
  normal_sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hn
    simp only [CheckResult.map, Option.map_eq_some_iff] at hc
    obtain ⟨out0, hrun, -⟩ := hc
    exact base.emptyArrays.normal_sound hrun hcodes hsums he hk hw hh href hn

/-- A checker whose `boundedWrite` steps are writes at a checked index
(`IndexWrites.boundedWriteCheck`, `setElem-bounded`), keeping the cell facts
the written value and an array spine meet (`IndexWrites.writtenCells`,
`weak-update`), and whose element writes
at any index keep the atoms a growing change keeps (`IndexWrites.growOutput`);
every other step is `base`'s. -/
@[nospecialize] def Checker.boundedWrites [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    (base : Checker G images) : Checker G images where
  run := fun j k e codes sums => match e with
    | .boundedWrite a i v p =>
      if IndexWrites.boundedWriteCheck G images j k a i v p then
        let dense := IndexWrites.keepsDenseSpine G j k a i
        pure (IndexWrites.withLinks (IndexWrites.withCells (IndexWrites.withWritten (if IndexWrites.keepsLengths G j k a i then IndexWrites.lengthOutput (stableFirst G j.context) k
          else IndexWrites.growOutput G j k (ordinaryOutput k))
          (IndexWrites.writeAtoms G j.context k a ++ IndexWrites.writeFrameAtoms G j.context (stableFirst G j.context) k a dense ++
            IndexWrites.atLengthAtoms G j k a i ++ IndexWrites.overwriteAtoms G j.context k a i v ++
            IndexWrites.denseAppendAtoms G j.context k a i v))
          (IndexWrites.writtenCells k (valuesAt G j.context k v)))
          (IndexWrites.writeFrameLinks G j.context (stableFirst G j.context) k a dense))
      else failure
    | .boundedRead a i p =>
      if IndexWrites.boundedReadCheck G images j k a i p then
        pure (HeapKnowledge.shift k)
      else failure
    | _ => (base.run j k e codes sums).map (IndexWrites.growOutput G j k)
  select := fun j k e codes sums => match e with
    | .boundedWrite a i v p =>
      if IndexWrites.boundedWriteCheck G images j k a i v p then
        let dense := IndexWrites.keepsDenseSpine G j k a i
        pure (IndexWrites.withLinks (IndexWrites.withCells (IndexWrites.withWritten (if IndexWrites.keepsLengths G j k a i then IndexWrites.lengthOutput (stableFirst G j.context) k
          else IndexWrites.growOutput G j k (ordinaryOutput k))
          (IndexWrites.writeAtoms G j.context k a ++ IndexWrites.writeFrameAtoms G j.context (stableFirst G j.context) k a dense ++
            IndexWrites.atLengthAtoms G j k a i ++ IndexWrites.overwriteAtoms G j.context k a i v ++
            IndexWrites.denseAppendAtoms G j.context k a i v))
          (IndexWrites.writtenCells k (valuesAt G j.context k v)))
          (IndexWrites.writeFrameLinks G j.context (stableFirst G j.context) k a dense))
      else failure
    | .boundedRead a i p =>
      if IndexWrites.boundedReadCheck G images j k a i p then
        pure (HeapKnowledge.shift k)
      else failure
    | _ => (base.select j k e codes sums).map (IndexWrites.growOutput G j k)
  sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hρ
    split at hc
    · split at hc
      · rename_i hck
        cases hc
        have hfr := IndexWrites.boundedWriteFrame_sound hck he hk hw hh href hρ
        apply IndexWrites.withLinks_sound (weaken (fun _ _ hq => hq.2) hfr)
        apply IndexWrites.withCells_sound (IndexWrites.boundedCells_sound hck he hk hw hh href)
        apply IndexWrites.withWritten_sound
          (weaken (fun _ _ hq => indexHolds_append (indexHolds_append (indexHolds_append
              (indexHolds_append hq.1.1.1.1 hq.1.1.1.2) hq.1.1.2) hq.1.2) hq.2)
            (IndexWrites.safePost_and
              (IndexWrites.safePost_and
                (IndexWrites.safePost_and
                  (IndexWrites.safePost_and (IndexWrites.boundedRegions_sound hck he hk hw hh href hρ)
                    (weaken (fun _ _ hq => hq.1) hfr))
                  (IndexWrites.atLengthAtoms_sound hck he hk hw hh href))
                (IndexWrites.boundedOverwrite_sound hck he hk hw hh href hρ))
              (IndexWrites.denseAppendAtoms_sound hck he hk hw hh href hρ)))
        split
        · rename_i hkeep
          exact IndexWrites.boundedLength_sound hck hkeep he hk hw hh href
        · exact IndexWrites.growOutput_sound he hk hw hh (IndexWrites.boundedWrite_sound hck he hk hw hh href)
      · cases hc
    · split at hc
      · rename_i hck
        cases hc
        exact IndexWrites.boundedRead_sound hck he hk hw hh href
      · cases hc
    · simp only [CheckResult.map, Option.map_eq_some_iff] at hc
      obtain ⟨out0, hrun, rfl⟩ := hc
      exact IndexWrites.growOutput_sound he hk hw hh (base.sound hrun hcodes hsums he hk hw hh href hρ)
  normal := fun j k e codes sums => match e with
    | .boundedWrite .. => .top
    | .boundedRead .. => .empty
    | _ => base.normal j k e codes sums
  normal_sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hn
    cases e with
    | boundedWrite => exact absurd hn Footprints.Closed.top_ne_empty
    | boundedRead a i p =>
      dsimp only at hc
      split at hc
      · rename_i hck
        exact IndexWrites.boundedRead_normal_sound hck he hk hw hh href
      · cases hc
    | _ =>
      dsimp only at hc hn
      simp only [CheckResult.map, Option.map_eq_some_iff] at hc
      obtain ⟨out0, hrun, -⟩ := hc
      exact base.normal_sound hrun hcodes hsums he hk hw hh href hn

end Verification.HeapExpressionRules
