module

public import Verification.Programs.ArgumentPathTracking

@[expose] public section

/-! # Fresh array spines in a regional body

A step's spine region selecting a location allocated during the invocation
selects no location of its entry heap, so it rebases to none
(`Footprints.RebaseEvidence.fresh`). The regional graph tracks which slots
hold such a value, and which hold a cell whose contents are one:

- a **fresh value** (`FreshValue b v`): no spine itself, and its array spine,
  where it has one, at or above `b`, the entry heap's length
  (`Footprints.FreshIfSpine`). `null`, a number and an object of no spine
  field meet it; it reads no heap.
- a **fresh cell** (`CellFresh b h c`): the object `c` has the field a cell
  holds its contents in, and its location holds a fresh value at `h`. It is
  an invariant of the cell's contents, read at each heap.

A value is fresh where it is a slot copy of a fresh slot, a constant, an
allocation of an object with a spine field, a read of a fresh cell, or the
result of a call whose signature states a fresh result. A cell is fresh
where it is a copy of a fresh cell or an allocation holding a fresh value.
A step keeps every fresh cell where its frame respects the cells' support
`{values: keep}` (`CellsHold.frame`), or writes a fresh value. The facts are
GraphCode's slot facts (`edgesFresh`, `handlerFresh`) at these
properties. -/
namespace Verification.GraphCode.ArgumentRegionFresh
variable {ε : Verification.HeapKnowledge.EntryState}
open ControlFlow PointClaims ProgramTyping PositiveGraphs PositiveRules Footprints

/-- The field a cell holds its contents in. -/
def cellKey : PropKey := .str "value"

/-- A value of no spine whose array spine, where it has one, lies at or
above `b`. -/
def FreshValue (b : Nat) (v : Tm) : Prop := isArr v = false ∧ FreshIfSpine b v

theorem freshAt_value {b : Nat} {v : Tm} (h : FreshAt b v) : FreshValue b v := by
  refine ⟨?_, FreshAt.ifSpine h⟩
  obtain ⟨s, hs, -⟩ := h
  cases v <;> simp_all [spineOf, fieldsOf, isArr]

/-- A value of no field: a constant. -/
theorem freshValue_of_fields {b : Nat} {v : Tm} (ha : isArr v = false) (hf : fieldsOf v = []) :
    FreshValue b v :=
  ⟨ha, fun s hs => by simp [hf] at hs⟩

/-- An object whose cell field's location holds a fresh value at `h`. -/
def CellFresh (b : Nat) (h : Heap) (c : Tm) : Prop :=
  ∃ l v, (fieldsOf c).lookup cellKey = some l ∧ h[l]? = some v ∧ FreshValue b v

/-- The cells the slots `C` hold are fresh at `h`. -/
def CellsHold (C : List Nat) (b : Nat) (ρ : Env) (h : Heap) : Prop := ∀ i ∈ C, CellFresh b h (ρ i)

/-- The slot facts of a node: the values at `F` fresh, the cells at `C`. -/
structure FreshHold (F C : List Nat) (b : Nat) (ρ : Env) (h : Heap) : Prop where
  values : ∀ i ∈ F, FreshValue b (ρ i)
  cells : CellsHold C b ρ h

/-! ## Keeping cells -/

/-- **The support of fresh cells**: `{values: keep}`. The note's table of
supports (§5, Definition "Support") has no row for this fact; the support is
proved from the Definition directly (`cellsHold_supports`): a fresh cell's
location holds a value of no spine, a location of the class `values`. -/
def cellSupport : Footprint := [(.cls .values, .keep)]

/-- `{values: keep}` supports the fresh cells, at every valuation of its
regions. -/
theorem cellsHold_supports (C : List Nat) (b : Nat) (ρ : Env) :
    Supports (fun _ _ _ => True) (fun _ h => CellsHold C b ρ h) cellSupport := by
  refine Supports.intro fun σ h h' _ hc hs i hi => ?_
  obtain ⟨l, v, hl, hv, hf⟩ := hc i hi
  have hm : (Region.cls .values).mem σ h l = true := by
    have ha := hf.1
    simp only [Region.mem, hv, Selector.selects]
    cases v <;> simp_all [contentsCategory, Selector.has, isArr]
  obtain ⟨v', hv', hk⟩ := hs _ (List.mem_singleton_self _) l v hm hv
  simp only [Change.Holds] at hk
  exact ⟨l, v', hl, hv', hk ▸ hf⟩

/-- **A frame respecting `{values: keep}` under the query by bounds keeps
every fresh cell** (the note, §5, Theorem "Tolerant frame"; `frame_step`),
from a well-formed heap whose frame's valuation has valid roots. -/
theorem CellsHold.frame {Ψ : Footprint} {σ : Env} {C : List Nat} {b : Nat} {ρ : Env} {n : Nat}
    {W : WorldT n} {h h' : Heap} (hk : respects boundQuery cellSupport Ψ = true) (hok : HeapOk n W h)
    (hσ : RootsOk W σ) (hp : Post Ψ σ h h') (hc : CellsHold C b ρ h) : CellsHold C b ρ h' :=
  frame_step (D := heaps) (m := 0) (cellsHold_supports C b ρ) hk (boundQuery_sound hok hσ) hp trivial trivial hc

/-- Writing a fresh value anywhere keeps every fresh cell. -/
theorem CellFresh.set {b : Nat} {h : Heap} {c u : Tm} {l : Nat} (hu : FreshValue b u)
    (hc : CellFresh b h c) : CellFresh b (h.set l u) c := by
  obtain ⟨l', v, hl, hv, hf⟩ := hc
  by_cases he : l = l'
  · subst he
    have hlt := (List.getElem?_eq_some_iff.mp hv).1
    exact ⟨l, u, hl, by simp [hlt], hu⟩
  · exact ⟨l', v, hl, by rw [List.getElem?_set_ne he]; exact hv, hf⟩

/-! ## Runs of a node -/

/-- A property of each state a run passes through gives the run's
postconditions. -/
theorem safePostExc_invariant {Ξ T : Fam} {I : Heap → Tm → Prop} {Q : Heap → Tm → Prop}
    {R : Heap → Prop}
    (hstep : ∀ {h t h' t'}, I h t → Step h t h' t' → I h' t')
    (hval : ∀ {h v}, I h v → isVal v = true → Q h v)
    (hraise : ∀ {h t v}, I h t → Raises t v → R h) :
    ∀ {n W h t}, I h t → Safe Ξ T n W h t → HeapObservations.SafePostExc Ξ T Q R n W h t := by
  intro n
  induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro W h t hi hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, ht⟩ | hth) | ⟨U, h', t', hx, hu, st, hh, hs⟩
    · exact .inl (.inl ⟨hv, ht, hval hi hv⟩)
    · exact .inl (.inr ⟨hth, hraise hi hth.choose_spec.1⟩)
    · exact .inr ⟨U, h', t', hx, hu, st, hh, ih (hstep hi st) hs⟩

/-- A slot's value, unchanged heap. -/
theorem value_run {Ξ T : Fam} {Q : Heap → Tm → Prop} {R : Heap → Prop} {n W h v}
    (hv : isVal v = true) (hq : Q h v) (hs : Safe Ξ T n W h v) :
    HeapObservations.SafePostExc Ξ T Q R n W h v :=
  safePostExc_invariant (I := fun h' t => h' = h ∧ t = v)
    (fun ⟨_, ht⟩ st => by subst ht; exact absurd st (value_no_step hv))
    (fun ⟨hh, ht⟩ _ => by subst hh; subst ht; exact hq)
    (fun ⟨_, ht⟩ hr => by subst ht; rw [raises_not_val hr] at hv; cases hv) ⟨rfl, rfl⟩ hs

/-! ## Allocation -/

/-- A term allocating an object with a spine field, its initializers first
or a binding before it. -/
def AllocShape (t : Tm) : Prop :=
  (∃ c ns inits, t = .makeAt c ns inits ∧ arraySpineKey ∈ ns) ∨
    (∃ a c ns inits, t = .letE a (.makeAt c ns inits) ∧ arraySpineKey ∈ ns)

theorem lookup_slots_mem {k : PropKey} : ∀ {ns : List PropKey} {b : Nat}, k ∈ ns →
    ∃ l, (slots b ns).lookup k = some l ∧ b ≤ l
  | [], _, hk => by simp at hk
  | a :: ns, b, hk => by
    by_cases he : k = a
    · subst he; exact ⟨b, by simp [slots], Nat.le_refl _⟩
    · have hk' : k ∈ ns := by simpa [he] using hk
      obtain ⟨l, hl, hle⟩ := lookup_slots_mem (b := b + 1) hk'
      refine ⟨l, ?_, by omega⟩
      simp only [slots, List.lookup]
      have : (k == a) = false := by simpa using he
      rw [this]; exact hl

theorem subst_makeAt (j : Nat) (a : Tm) (c : CallCode) (ns : List PropKey) (xs : List Tm) :
    ∃ c' xs', subst j a (.makeAt c ns xs) = .makeAt c' ns xs' := by
  cases c <;> simp only [subst] <;> exact ⟨_, _, rfl⟩

/-- An allocation's step: it stays an allocation, or returns an object whose
spine field's location is past the heap it allocated in. -/
theorem alloc_step {b : Nat} {h h' : Heap} {t t' : Tm} (hb : b ≤ h.length) (hs : AllocShape t)
    (st : Step h t h' t') : b ≤ h'.length ∧ (AllocShape t' ∨ (isVal t' = true ∧ FreshAt b t')) := by
  refine ⟨Nat.le_trans hb (step_length_le st), ?_⟩
  rcases hs with ⟨c, ns, inits, rfl, hk⟩ | ⟨a, c, ns, inits, rfl, hk⟩
  · cases st with
    | makeArg _ _ _ => exact .inl (.inl ⟨_, _, _, rfl, hk⟩)
    | makeFields _ _ =>
      obtain ⟨l, hl, hle⟩ := lookup_slots_mem (b := h.length) hk
      exact .inr ⟨rfl, l, by simpa [spineOf, fieldsOf] using hl, Nat.le_trans hb hle⟩
  · cases st with
    | letC _ => exact .inl (.inr ⟨_, _, _, _, rfl, hk⟩)
    | letV _ =>
      obtain ⟨c', xs', he⟩ := subst_makeAt 0 a c ns inits
      exact .inl (.inl ⟨c', ns, xs', he, hk⟩)

theorem allocShape_not_val {t : Tm} (hs : AllocShape t) : isVal t = false := by
  rcases hs with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ <;> rfl

/-- **An allocation returns a fresh spine**: its spine field's location is
at least the heap's length where it started, so at least `b`. -/
theorem alloc_fresh {Ξ T : Fam} {n W h t} {b : Nat} (hb : b ≤ h.length) (hs : AllocShape t)
    (hsafe : Safe Ξ T n W h t) : HeapObservations.SafePostExc Ξ T (fun _ v => FreshAt b v) (fun _ => True) n W h t :=
  safePostExc_invariant
    (I := fun h t => b ≤ h.length ∧ (AllocShape t ∨ (isVal t = true ∧ FreshAt b t)))
    (fun ⟨hb, hi⟩ st => by
      rcases hi with hi | ⟨hv, _⟩
      · exact alloc_step hb hi st
      · exact absurd st (value_no_step hv))
    (fun ⟨_, hi⟩ hv => by
      rcases hi with hi | ⟨_, hf⟩
      · rw [allocShape_not_val hi] at hv; cases hv
      · exact hf)
    (fun _ _ => trivial) ⟨hb, .inl hs⟩ hsafe

/-- **A cell allocated holding a fresh value is fresh**: the object's cell
field, its first, is at the location the allocation gives the value. -/
theorem cellAlloc_fresh {Ξ T : Fam} {n W h} {b : Nat} {code : CallCode} {ns : List PropKey} {vs : List Tm}
    {i : Nat} (hnd : ns.Nodup) (hi : i < ns.length) (hk : ns[i] = cellKey) (hlen : ns.length = vs.length)
    (hvals : ∀ v ∈ vs, isVal v = true) (hf : ∀ v, vs[i]? = some v → FreshValue b v)
    (hsafe : Safe Ξ T n W h (.makeAt code ns vs)) :
    HeapObservations.SafePostExc Ξ T (fun h' v => CellFresh b h' v ∧ h.IsPrefix h') (fun _ => True)
      n W h (.makeAt code ns vs) := by
  cases n with
  | zero => assumption
  | succ n =>
    have st : Step h (.makeAt code ns vs) (h ++ vs ++ [.nul]) (.objAt (slots h.length ns) code (h.length + vs.length)) :=
      .makeFields hvals hlen
    obtain ⟨hrf, hsafe⟩ := hsafe
    refine ⟨hrf, ?_⟩
    rcases hsafe with (⟨hv, _⟩ | hth) | ⟨U, h', t', hx, hu, st', hh, hs⟩
    · simp [isVal] at hv
    · exact absurd st hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det st' st
      refine .inr ⟨U, _, _, hx, hu, st', hh, value_run rfl ⟨?_, ⟨vs ++ [.nul], by simp⟩⟩ hs⟩
      have hvi : i < vs.length := hlen ▸ hi
      refine ⟨h.length + i, vs[i], ?_, ?_, hf _ (List.getElem?_eq_getElem hvi)⟩
      · rw [← hk]; exact lookup_slots hnd hi
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
        simp [hvi]

/-! ## Reading and writing a cell -/

/-- **A fresh cell's read returns a fresh value**, at the same heap. -/
theorem cellRead_fresh {Ξ T : Fam} {n W h} {b : Nat} {c : Tm} (hc : CellFresh b h c)
    (hvals : ∀ (l : Nat) (v : Tm), h[l]? = some v → isVal v = true)
    (hsafe : Safe Ξ T n W h (.readAt cellKey c)) :
    HeapObservations.SafePostExc Ξ T (fun h' v => h' = h ∧ FreshValue b v) (fun h' => h' = h)
      n W h (.readAt cellKey c) := by
  obtain ⟨l, u, hl, hu, hf⟩ := hc
  obtain ⟨fs, code, oid, rfl⟩ : ∃ fs code oid, c = .objAt fs code oid := by
    cases c <;> simp [fieldsOf] at hl
    exact ⟨_, _, _, rfl⟩
  have hl' : fs.lookup cellKey = some l := by simpa [fieldsOf] using hl
  refine safePostExc_invariant
    (I := fun h' t => h' = h ∧ (t = .readAt cellKey (.objAt fs code oid) ∨ (isVal t = true ∧ FreshValue b t)))
    (fun ⟨hh, hi⟩ st => ?_) (fun ⟨hh, hi⟩ hv => ?_) (fun ⟨hh, _⟩ _ => hh) ⟨rfl, .inl rfl⟩ hsafe
  · subst hh
    rcases hi with rfl | ⟨hv, _⟩
    · cases st with
      | readC s => exact absurd s (value_no_step rfl)
      | readField hl₁ hv₁ =>
        rw [hl'] at hl₁; cases hl₁
        rw [hu] at hv₁; cases hv₁
        exact ⟨rfl, .inr ⟨hvals _ _ hu, hf⟩⟩
      | readProto hn _ _ => rw [hl'] at hn; cases hn
      | readMissing hn _ => rw [hl'] at hn; cases hn
    · exact absurd st (value_no_step hv)
  · rcases hi with rfl | ⟨_, hf'⟩
    · simp [isVal] at hv
    · exact ⟨hh, hf'⟩

/-- **A write of a fresh value keeps every fresh cell**: it changes one
location, to that value. -/
theorem freshWrite_cells {Ξ T : Fam} {n W h} {b : Nat} {f : PropKey} {a u : Tm} {C : List Nat} {ρ : Env}
    (ha : isVal a = true) (hu : isVal u = true) (hf : FreshValue b u) (hc : CellsHold C b ρ h)
    (hsafe : Safe Ξ T n W h (.writeAt f a u)) :
    HeapObservations.SafePostExc Ξ T (fun h' _ => CellsHold C b ρ h') (fun h' => CellsHold C b ρ h')
      n W h (.writeAt f a u) :=
  safePostExc_invariant (I := fun h' t => CellsHold C b ρ h' ∧ (t = .writeAt f a u ∨ isVal t = true))
    (fun ⟨hc, hi⟩ st => by
      rcases hi with rfl | hv
      · obtain ⟨-, -, -, l, -, -, -, rfl, rfl⟩ := HeapExpressionRules.write_inv ha hu st
        exact ⟨fun i hi => (hc i hi).set hf, .inr rfl⟩
      · exact absurd st (value_no_step hv))
    (fun ⟨hc, _⟩ _ => hc) (fun ⟨hc, _⟩ _ => hc) ⟨hc, .inl rfl⟩ hsafe

/-! ## Fresh fields

A **fresh field** (`FieldFresh b h v f`): the value field `f` of `v` holds at
`h`, where `v` has that field, has its spine, where it has one, at or above
`b`. A value with no field `f` meets it, `null` and `undefined` included.
It is established by an allocation whose field `f` is initialized by a
fresh value, and kept across a node where the slot's type states `f`
stable: the field's location then keeps its value in every heap a run
reaches, its throws included, and a spine's location is part of the
value. -/

/-- The spine field `f` of `v` holds at `h`, where it has one, lies at or
above `b`. -/
def FieldFresh (b : Nat) (h : Heap) (v : Tm) (f : String) : Prop :=
  ∀ u, HeapKnowledge.readPath h v [f] = some u → FreshIfSpine b u

/-- The pairs `Fs` of a slot and a field are fresh fields at `h`. -/
def FieldsHold (Fs : List (Nat × String)) (b : Nat) (ρ : Env) (h : Heap) : Prop :=
  ∀ p ∈ Fs, FieldFresh b h (ρ p.1) p.2

/-- A value with no field meets every fresh-field fact. -/
theorem fieldFresh_of_fields {b : Nat} {h : Heap} {v : Tm} {f : String} (hf : fieldsOf v = []) :
    FieldFresh b h v f := by
  intro u hu
  cases v <;> simp_all [HeapKnowledge.readPath, fieldsOf]

/-- A slot whose type admits `null` and `undefined` alone: its value has no
field. -/
def nullishSlot (G : NormalGraph ι) (Γ : List (Ty ι)) (s : Nat) : Bool :=
  match Γ[s]? with
  | some A => G.plainTy A && (expand G A).all (fun c => (c matches .nul) || (c matches .undef))
  | none => false

theorem nullishSlot_at {G : NormalGraph ι} {Γ : List (Ty ι)} {s : Nat} {ρ : Env} {n W}
    (hs : nullishSlot G Γ s = true) (he : EnvOk G Γ ρ n W) : ρ s = .nul ∨ ρ s = .undef := by
  unfold nullishSlot at hs
  split at hs
  · rename_i A hA
    simp only [Bool.and_eq_true, List.all_eq_true] at hs
    obtain ⟨c, hc, hsem, -⟩ := (expand_sem G A hs.1 n W (ρ s)).mp (he.2 s A hA)
    have hk := hs.2 c hc
    cases c <;> simp only [Bool.or_false, Bool.false_or, Bool.false_eq_true] at hk
    all_goals first
      | exact .inl hsem
      | exact .inr hsem
      | simp at hk
  · cases hs

/-- The pairs a node keeps: each slot's type states the field stable, or is
`null` or `undefined` (`stableFirst`), or admits `null` and `undefined`
alone (`nullishSlot`). -/
def fieldsKept (G : NormalGraph ι) (Γ : List (Ty ι)) (Fs : List (Nat × String)) : Bool :=
  Fs.all fun p => HeapExpressionRules.stableFirst G Γ p.1 p.2 || nullishSlot G Γ p.1

/-- **A node keeps every fresh field it keeps stable**, on normal return
and on a throw: a stable first field's location holds at each exit what it
held at the start (`stableFirst_frame_exc`, the tolerant frame at `⊤`), and
a nullish slot's value has no field. -/
theorem fieldsHold_frame {G : NormalGraph ι} {Γ : List (Ty ι)} {Fs : List (Nat × String)} {b : Nat}
    {ρ : Env} {Ξ T : Fam} {Q : HeapObservations.Post} {E : Heap → Prop} {n W h t}
    (hk : fieldsKept G Γ Fs = true) (he : EnvOk G Γ ρ n W) (hw : WorldAdm W) (hh : HeapOk n W h)
    (hF : FieldsHold Fs b ρ h) (hs : HeapObservations.SafePostExc Ξ T Q E n W h t) :
    HeapObservations.SafePostExc Ξ T (fun h' u => Q h' u ∧ FieldsHold Fs b ρ h')
      (fun h' => E h' ∧ FieldsHold Fs b ρ h') n W h t := by
  cases n with
  | zero => assumption
  | succ n =>
  -- A kept pair's field read at a later heap reads what the entry heap
  -- read, its stable value.
  have keep : ∀ h', HeapKnowledge.FirstKept (HeapExpressionRules.stableFirst G Γ) ρ h h' →
      FieldsHold Fs b ρ h' := by
    intro h' hkept p hp u hu
    have hsf := List.all_eq_true.mp hk p hp
    simp only [Bool.or_eq_true] at hsf
    rcases hsf with hsf | hnl
    rotate_left
    · rcases nullishSlot_at hnl he with h0 | h0 <;> (rw [h0] at hu; simp [HeapKnowledge.readPath] at hu)
    have hsf' := hsf
    unfold HeapExpressionRules.stableFirst at hsf
    split at hsf
    · rename_i A hA
      obtain hv0 | hv0 | ⟨flds, oid, hv0, hst⟩ :=
        HeapExpressionRules.stableFieldPresent_at hsf (he.2 p.1 A hA)
      · rw [hv0] at hu; simp [HeapKnowledge.readPath] at hu
      · rw [hv0] at hu; simp [HeapKnowledge.readPath] at hu
      rw [hv0] at hu
      simp only [HeapKnowledge.readPath] at hu
      split at hu
      · rename_i l hl
        obtain ⟨c, w, hlk, hcs⟩ := hst.present hl
        have h0 := hh.stable_value (Nat.zero_lt_succ n) hlk hcs
        have h1 := hkept p.1 p.2 flds .absent oid l w hsf' hv0 hl h0
        rw [h1] at hu
        simp only [Option.some.injEq] at hu
        subst hu
        apply hF p hp
        rw [hv0]
        simp [HeapKnowledge.readPath, hl, h0]
      · cases hu
    · cases hsf
  exact HeapObservations.SafePostExc.weaken (fun h' _ hq => ⟨hq.1, keep h' hq.2⟩)
    (fun h' hq => ⟨hq.1, keep h' hq.2⟩) (HeapExpressionRules.stableFirst_frame_exc he hw hh hs)

/-- **A record allocated with a fresh value in field `f` has a fresh field
`f`**: the field's location is the one the allocation gives that value, for
each field `P` names. -/
theorem fieldAlloc_fresh {Ξ T : Fam} {n W h} {b : Nat} {code : CallCode} {ns : List PropKey} {vs : List Tm}
    {P : String → Prop} (hnd : ns.Nodup) (hlen : ns.length = vs.length) (hvals : ∀ v ∈ vs, isVal v = true)
    (hP : ∀ f, P f → ∃ i, ∃ hi : i < ns.length, ns[i] = .str f ∧ ∀ v, vs[i]? = some v → FreshIfSpine b v)
    (hsafe : Safe Ξ T n W h (.makeAt code ns vs)) :
    HeapObservations.SafePostExc Ξ T (fun h' v => ∀ f, P f → FieldFresh b h' v f) (fun _ => True)
      n W h (.makeAt code ns vs) := by
  cases n with
  | zero => assumption
  | succ n =>
    have st : Step h (.makeAt code ns vs) (h ++ vs ++ [.nul]) (.objAt (slots h.length ns) code (h.length + vs.length)) :=
      .makeFields hvals hlen
    obtain ⟨hrf, hsafe⟩ := hsafe
    refine ⟨hrf, ?_⟩
    rcases hsafe with (⟨hv, _⟩ | hth) | ⟨U, h', t', hx, hu, st', hh, hs⟩
    · simp [isVal] at hv
    · exact absurd st hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det st' st
      refine .inr ⟨U, _, _, hx, hu, st', hh, value_run rfl ?_ hs⟩
      intro f hf
      obtain ⟨i, hi, hk, hfi⟩ := hP f hf
      have hvi : i < vs.length := hlen ▸ hi
      have hl : (slots h.length ns).lookup (.str f) = some (h.length + i) := by
        rw [← hk]; exact lookup_slots hnd hi
      have hat : (h ++ vs ++ [.nul])[h.length + i]? = some vs[i] := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
        simp [hvi]
      intro u hu
      simp only [HeapKnowledge.readPath, hl, hat, Option.some.injEq] at hu
      subst hu
      exact hfi _ (List.getElem?_eq_getElem hvi)

/-! ## A node's freshness obligation -/

/-- The fresh slot facts at each label: values, cells, and fields; and the
field names the fields' facts range over. -/
structure FreshTables where
  values : List (List Nat)
  cells : List (List Nat)
  fields : List (List (Nat × String)) := []
  names : List String := []

/-- A node's run keeps its fresh facts: from a context ordinary graph
checking established, with the values at `F` fresh and the cells at `C`
fresh against `b`, a bound at most the heap's length, its normal return
keeps every cell at `C` fresh, and returns a fresh value where `outF` and a
fresh cell where `outC`; where `thr`, a throw keeps every cell at `C`
fresh. -/
def FreshWithin [DecidableEq ι] (G : NormalGraph ι) (c : NodeEvidence ι) (t : Tm) (F C : List Nat)
    (outF outC thr : Bool) : Prop :=
  ∀ ε n W h ρ (b : Nat), b ≤ h.length → FreshHold F C b ρ h →
    EnvOk G (entry c) ρ n W → PromiseCalls.ImpliesOk G c.implies ρ n W →
    HeapKnowledge.Holds (entryFacts G c) ε ρ h → WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ t) → RootsOk W ρ →
    HeapObservations.SafePostExc (excOf G) (meaning G (result c))
      (fun h' v => (outF = true → FreshValue b v) ∧ (outC = true → CellFresh b h' v) ∧ CellsHold C b ρ h')
      (fun h' => thr = true → CellsHold C b ρ h') n W h (instantiate 0 ρ t)

end Verification.GraphCode.ArgumentRegionFresh
