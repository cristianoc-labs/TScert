module

public import Verification.Paper.TolerantFrames.Examples

@[expose] public section

/-! # Tolerant frames: the note's loop, one closed instance of graph safety

The loop `for (j = from; j < to; j++) out[j] = xs[j]` as a graph of six
nodes (`loopGraph`): the initialisation `j = from`, the guard `j < to`, the
read `xs[j]`, the element write `out[j] = v`, the increment `j + 1` and the
exit. `xs` and `out` are arrays of source values (`arrayF`): objects whose
array-spine field holds a spine under the tuple contract every position of
which, required or not, holds a source value (`spineF`); nothing relates
`xs` and `out`, so they may be one object. Every node is checked here from the
semantics alone, and `loop_safe` is `graph_safe` with no premise about the
graph: from every state where `0 ≤ from`, `to ≤ |xs|` and `xs`, `out` are
such arrays, the loop's run never gets stuck and returns `null`, raising
nothing. -/
namespace Verification.TolerantFrames
variable {ε : Verification.HeapKnowledge.EntryState}
open Verification Footprints HeapObservations ControlFlow PointClaims

/-! ## The world of the loop: arrays of source values -/

/-- The source values: every value but an array spine. -/
def srcF : Fam := fun _ _ v => isSourceVal v = true

theorem srcF_adm : Adm srcF := ⟨fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩

theorem srcF_valOnly : ValOnly srcF := fun _ _ v h => by
  cases v <;> simp_all [srcF, isSourceVal, isVal]

theorem srcF_not_arr {n : Nat} {W : WorldT n} {v : Val} (h : srcF n W v) : isArr v = false := by
  cases v <;> simp_all [srcF, isSourceVal, isArr]

/-- The tuple contract of a spine of source values: no required or optional
position, every position under the rest, holes allowed. -/
def anyTuple : TupleF := { required := [], optional := [], rest := some srcF, presence := .sparse }

/-- A spine every listed cell of which holds source values, its contract
exactly theirs. -/
def spineF : Fam := listT anyTuple

/-- An array of source values: an object whose array-spine field's location,
an array spine, has the spine contract `spineF`. -/
def arrayF : Fam := recT [(arraySpineKey, .arraySpine, spineF)]

/-- A listed cell of such a spine has the contract of the source values. -/
theorem spineF_cell {k : Nat} {W : WorldT k} {ls : List (Option Nat)} {i l : Nat}
    (h : spineF k W (.arr ls)) (hl : ls[i]? = some (some l)) :
    ∃ c : Ctr k, lookup W l = some c ∧ ∀ (j : Nat) (hj : j < k) (W' : WorldT j) (u : Val),
      c j hj W' u ↔ srcF j W' u := by
  obtain ⟨ls', he, -, -, -, -, -, -, hrest, -⟩ := h
  cases he
  obtain ⟨E, c, hE, hw, hag⟩ := hrest i l (by simp [anyTuple]) hl
  simp only [anyTuple, Option.some.injEq] at hE
  subst hE
  exact ⟨c, hw, fun j hj W' u => ⟨(hag j hj W' u).1, (hag j hj W' u).2 rfl⟩⟩

/-- **A spine of source values grown at any index** below the most elements a
spine holds, a fresh cell of the source values' contract listed there; holes
may open before it. -/
theorem spineF_grow {k : Nat} {W : WorldT k} {ls : List (Option Nat)} {i m : Nat}
    (h : spineF k W (.arr ls)) (hi : i < maxArrayLength) (hfresh : some m ∉ ls)
    (hm : lookup W m = some (res srcF)) :
    spineF k W (.arr (placeAt ls i m)) := by
  obtain ⟨ls', he, -, -, hmax, -, -, -, hrest, hdist⟩ := h
  cases he
  refine ⟨_, rfl, fun _ _ => by simp [SpinePresence, anyTuple], by simp [anyTuple],
    by rw [placeAt_length]; omega, fun hn => by simp [anyTuple] at hn, fun i A hA => by simp [anyTuple] at hA,
    fun i A l hA => by simp [anyTuple] at hA, ?_, placeAt_distinct hdist hfresh⟩
  intro i' l hi' hl
  rw [placeAt_getElem?] at hl
  split at hl
  · cases Option.some.inj (Option.some.inj hl)
    exact ⟨srcF, res srcF, rfl, hm, fun _ _ _ _ => SlotContract.refl _ _⟩
  · split at hl
    · exact hrest i' l hi' hl
    · split at hl <;> cases hl

/-- An array of source values exposes its spine field's location and the
spine contract it has. -/
theorem arrayF_at {k : Nat} {W : WorldT k} {v : Val} (h : arrayF k W v) :
    ∃ (flds : List (PropKey × Nat)) (fl : Nat) (c : Ctr k) (oid : Nat),
      v = .objAt flds .absent oid ∧ flds.lookup arraySpineKey = some fl ∧ lookup W fl = some c ∧
      ∀ (j : Nat) (hj : j < k) (W' : WorldT j) (u : Val), c j hj W' u ↔ spineF j W' u :=
  recT_at (List.mem_singleton_self _) h

/-! ## The assertions -/

/-- Slot `x` holds an array of source values, at the state's world. -/
def ArrAt (x : Nat) : Assertion := fun ρ _ s => arrayF s.n s.W (ρ x)

/-- Being such an array is a fact of the world: every admissible transition
keeps it. -/
theorem arrAt_invariant (x : Nat) : Invariant (ArrAt x) :=
  fun _ _ _ s' ⟨hle, hx⟩ h => (recT_adm _).transfer h s'.n hle s'.W hx

theorem arrAt_congr {x y : Nat} {ρ ρ' : Env} {m m' : Nat} {s : IndexedHeap} (he : ρ' x = ρ y)
    (h : ArrAt y ρ m s) : ArrAt x ρ' m' s := by
  unfold ArrAt at h ⊢
  rw [he]
  exact h

/-- The guard's fact: slot `j` holds an integer below the integer slot `t`
holds. It reads no heap. -/
def Below (j t : Nat) : Assertion := fun ρ _ _ =>
  ∃ a b, HeapKnowledge.intValue (ρ j) = some a ∧ HeapKnowledge.intValue (ρ t) = some b ∧ a < b

/-- Slot `x` holds a source value. It reads no heap. -/
def SrcAt (x : Nat) : Assertion := fun ρ _ _ => isSourceVal (ρ x) = true

/-- `y ≤ |x|` read at slots one higher, after a push. -/
theorem lowerBound_push {y x : Nat} {v : Tm} {ρ : Env} {m m' : Nat} {s : IndexedHeap}
    (h : LowerBound ε y x ρ m s) : LowerBound ε (y + 1) (x + 1) (push v ρ) m' s :=
  (HeapKnowledge.IndexFact.holdsAt_mapM (f := fun i => some (i + 1)) (F := lowerBoundFact y x) rfl
    (fun _ _ _ hg => by cases hg; rfl)).mpr h

/-- `y ≤ |x|` at another heap with the same contents. -/
theorem lowerBound_heap {y x : Nat} {ρ : Env} {m : Nat} {s s' : IndexedHeap} (hh : s'.h = s.h)
    (h : LowerBound ε y x ρ m s) : LowerBound ε y x ρ m s' := by
  unfold LowerBound at h ⊢
  rw [hh]
  exact h


/-! ## One step keeping the heap -/

/-- A step that keeps the heap, then the rest at the truncated world. -/
theorem pure_step {Ξ T : Fam} {Q : Post} {R : Heap → Prop} {n : Nat} {W : WorldT (n + 1)} {h : Heap} {t t' : Tm}
    (ha : WorldAdm W) (ho : HeapOk (n + 1) W h) (hr : RefsOk W t) (hst : Step h t h t')
    (hs : SafePostExc Ξ T Q R n (trunc n (Nat.le_succ n) W) h t') : SafePostExc Ξ T Q R (n + 1) W h t :=
  ⟨hr, .inr ⟨_, h, t', WExt_refl _, WorldAdm_trunc _ ha, hst, HeapOk_trunc n W h ho, hs⟩⟩

/-- A heap-keeping step keeps the term's references valid. -/
theorem pure_refs {n : Nat} {W : WorldT n} {h : Heap} {t t' : Tm} (ho : HeapOk n W h) (hst : Step h t h t')
    (hr : RefsOk W t) : RefsOk W t' :=
  Kinds.step_refs hst (by simpa using ho.1.1) ho.2 hr

/-- The spine an array of source values holds: at its spine field's location,
a spine under `spineF` at every level below the budget. -/
theorem arrayF_spine {n : Nat} {W : WorldT (n + 1)} {h : Heap} {v : Val} (ho : HeapOk (n + 1) W h)
    (hv : arrayF (n + 1) W v) :
    ∃ (flds : List (PropKey × Nat)) (fl : Nat) (c : Ctr (n + 1)) (oid : Nat) (ls : List (Option Nat)),
      v = .objAt flds .absent oid ∧ flds.lookup arraySpineKey = some fl ∧ lookup W fl = some c ∧
      (∀ (j : Nat) (hj : j < n + 1) (W' : WorldT j) (u : Val), c j hj W' u ↔ spineF j W' u) ∧
      h[fl]? = some (.arr ls) ∧
      ∀ (j : Nat) (hj : j < n + 1), spineF j (trunc j (Nat.le_of_lt hj) W) (.arr ls) := by
  obtain ⟨flds, fl, c, oid, rfl, hfd, hc, hag⟩ := arrayF_at hv
  obtain ⟨u, hu, hcu⟩ := ho.1.2 fl c hc
  obtain ⟨ls, rfl, -⟩ := (hag 0 (by omega) _ u).mp (hcu 0 (by omega))
  exact ⟨flds, fl, c, oid, ls, rfl, hfd, hc, hag, hu, fun j hj => (hag j hj _ _).mp (hcu j hj)⟩

/-- A listed cell of a spine of source values, at a positive budget, holds a
source value, and its contract is theirs. -/
theorem cell_src {k : Nat} {W : WorldT (k + 1)} {h : Heap} {ls : List (Option Nat)} {i l : Nat}
    (ho : HeapOk (k + 1) W h) (hs : spineF (k + 1) W (.arr ls)) (hl : ls[i]? = some (some l)) :
    ∃ (c : Ctr (k + 1)) (w : Val), lookup W l = some c ∧
      (∀ (j : Nat) (hj : j < k + 1) (W' : WorldT j) (u : Val), c j hj W' u ↔ srcF j W' u) ∧
      h[l]? = some w ∧ isSourceVal w = true := by
  obtain ⟨c, hc, hag⟩ := spineF_cell hs hl
  obtain ⟨w, hw, hcw⟩ := ho.1.2 l c hc
  exact ⟨c, w, hc, hag, hw, (hag 0 (by omega) _ w).mp (hcw 0 (by omega))⟩

theorem elemLoc_some {ls : List (Option Nat)} {b : UInt64} {l : Nat} (h : elemLoc ls b = some l) :
    ∃ k, indexOfBits b = some k ∧ ls[k]? = some (some l) := by
  simp only [elemLoc, Option.bind_eq_some_iff] at h
  obtain ⟨k, hk, o, ho, he⟩ := h
  cases o with
  | none => cases he
  | some l' => cases he; exact ⟨k, hk, ho⟩


/-! ## The element write `out[j] = v`

`out` in slot 4, `j` in slot 1, `v` in slot 0, as the pass lowers an element
write at a run-time index (`ExpressionEffects.elemVarWriteSlots`). Three steps:
the spine is read, the element written (a listed cell takes the value, or a
fresh cell is listed), the spine put back. -/

/-- The write's term. -/
def writeTerm : Tm :=
  .writeAt arraySpineKey (.var 4) (.setElem (.readAt arraySpineKey (.var 4)) (.var 1) (.var 0))

theorem writeTerm_inst (ρ : Env) : instantiate 0 ρ writeTerm =
    .writeAt arraySpineKey (ρ 4) (.setElem (.readAt arraySpineKey (ρ 4)) (ρ 1) (ρ 0)) := by
  simp [writeTerm, instantiate]

/-- **The element write's local judgment, from the semantics**: where slot 4
holds an array of source values, slot 0 a source value and slot 1 a valid
array index, the write takes three steps to `null`, raising nothing, within
`{values: any, spines: grow}` from its first heap. Nothing is assumed of the
array read in slot 3: it may be `out`. -/
theorem write_safe {Ξ T : Fam} (hT : ∀ n W, T n W .nul) {ρ : Env} {b : UInt64} {k : Nat}
    (hv : isSourceVal (ρ 0) = true) (hb : ρ 1 = .num b) (hidx : indexOfBits b = some k) :
    ∀ (n : Nat) (W : WorldT n) (h : Heap), WorldAdm W → HeapOk n W h → arrayF n W (ρ 4) →
      RefsOk W (instantiate 0 ρ writeTerm) →
      SafePostExc Ξ T (fun h' _ => growEffect.Holds h h' ∧ True) (fun h' => growEffect.Holds h h' ∧ True)
        n W h (instantiate 0 ρ writeTerm) := by
  intro n W h ha ho hout href
  rw [writeTerm_inst, hb] at href ⊢
  generalize hvv : ρ 0 = v at hv href ⊢
  have hval : isVal v = true := srcF_valOnly 0 (trunc 0 (Nat.zero_le _) W) v hv
  cases n with
  | zero => exact href
  | succ n1 =>
  obtain ⟨flds, fl, cfl, oid, ls, ho4, hfd, hcfl, hagf, hfl, hst⟩ := arrayF_spine ho hout
  rw [ho4] at hout href ⊢
  have hrfl : ∃ o, roleAt W fl = some (.owned o (.spine .array)) := by
    obtain ⟨r, hr, hp⟩ := recT_role (List.mem_singleton_self _) hout hfd
    cases r with
    | mk b o =>
      simp only [StorageRole.permits] at hp
      subst hp
      exact ⟨o, hr⟩
  obtain ⟨ofl, hrfl⟩ := hrfl
  have hvr : RefsOk W v := href.sub (fun r hr => by simp [refs, hr])
  have hls : RefsOk W (.arr ls) := ho.refs_at hfl
  have st1 : Step h (.writeAt arraySpineKey (.objAt flds .absent oid)
      (.setElem (.readAt arraySpineKey (.objAt flds .absent oid)) (.num b) v)) h
      (.writeAt arraySpineKey (.objAt flds .absent oid) (.setElem (.arr ls) (.num b) v)) :=
    .writeC2 rfl (.setC1 (.readField hfd hfl))
  have hr1 := pure_refs ho st1 href
  -- the spine is read
  refine pure_step ha ho href st1 ?_
  cases n1 with
  | zero => exact RefsOk_trunc _ hr1
  | succ n2 =>
  have ha1 := WorldAdm_trunc (Nat.le_succ (n2 + 1)) ha
  have ho1 := HeapOk_trunc (n2 + 1) W h ho
  have hst1 : spineF (n2 + 1) (trunc (n2 + 1) (Nat.le_succ _) W) (.arr ls) := hst (n2 + 1) (by omega)
  have hflt : fl < h.length := (List.getElem?_eq_some_iff.mp hfl).1
  have hobj : RefsOk W (.objAt flds .absent oid) := href.sub (fun r hr => by simp [refs] at hr ⊢; grind)
  cases hloc : elemLoc ls b with
  | some l =>
    -- a listed cell takes the value
    obtain ⟨i, -, hli⟩ := elemLoc_some hloc
    obtain ⟨c, w, hc, hagc, hw, hws⟩ := cell_src ho1 hst1 hli
    have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hw).1
    have hnarr : isArr w = false := srcF_not_arr (n := 0) (W := trunc 0 (Nat.zero_le _) W) hws
    obtain ⟨ol, hrl⟩ := (ho.spine_cells hfl (List.mem_of_getElem? hli)).1
    have ho2 : HeapOk n2 (trunc n2 (Nat.le_succ n2) (trunc (n2 + 1) (Nat.le_succ _) W)) (h.set l v) :=
      write_sound n2 _ h l _ (.owned ol .elem) v (HeapOk_trunc n2 _ h ho1) (lookup_trunc (Nat.le_succ n2) _ l c hc)
        (by simpa [Role.owned] using hrl) (fun j hj => (hagc j (by omega) _ v).mpr hv)
        ⟨hv, RefsOk_trunc _ (RefsOk_trunc _ hvr)⟩
    have hr2 : RefsOk W (.writeAt arraySpineKey (.objAt flds .absent oid) (.arr ls)) :=
      hr1.sub (fun r hr => by simp [refs] at hr ⊢; grind)
    refine ⟨RefsOk_trunc _ hr1, .inr ⟨_, h.set l v, _, WExt_refl _, WorldAdm_trunc _ ha1,
      .writeC2 rfl (.setPresent hval hloc hlt), ho2, ?_⟩⟩
    cases n2 with
    | zero => exact RefsOk_trunc _ (RefsOk_trunc _ hr2)
    | succ n3 =>
    -- the spine is put back, unchanged
    have hcfl2 := lookup_trunc (Nat.le_succ (n3 + 1)) _ fl _
      (lookup_trunc (Nat.le_succ (n3 + 2)) W fl cfl hcfl)
    have ho3 := write_sound n3 _ (h.set l v) fl _ (.owned ofl (.spine .array)) (.arr ls) (HeapOk_trunc n3 _ _ ho2)
      (lookup_trunc (Nat.le_succ n3) _ fl _ hcfl2) (by simpa using hrfl) (fun j hj => by
        show cfl j _ _ (.arr ls)
        simp only [trunc_trunc]
        exact (hagf j (by omega) _ _).mpr (hst j (by omega)))
      ⟨⟨ls, rfl⟩, RefsOk_trunc _ (RefsOk_trunc _ (RefsOk_trunc _ hls))⟩
    refine ⟨RefsOk_trunc _ (RefsOk_trunc _ hr2), .inr ⟨_, _, .nul, WExt_refl _, WorldAdm_trunc _ (WorldAdm_trunc _ ha1),
      .writeField rfl hfd (by simpa using hflt), ho3, SafePostExc.value rfl (hT _ _) ⟨?_, trivial⟩ RefsOk_nul⟩⟩
    exact Footprints.Closed.Holds.mono (by decide) (ExpressionEffects.elem_present_holds hfl hw hnarr)
  | none =>
    -- a fresh cell is listed
    have hcadm : ∀ e ∈ [((.elem : Role), (res srcF : Ctr n2))], CtrAdm e.2 := by
      intro e he
      simp only [List.mem_singleton] at he; subst he
      exact ⟨fun i _ U U' hx w hw => srcF_adm.mono i U U' hx w hw, fun i _ U w hw => srcF_valOnly i U w hw⟩
    let W1 := trunc n2 (Nat.le_succ n2) (trunc (n2 + 1) (Nat.le_succ _) W)
    have hlen : h.length = (entries W1).length := by
      have := ho.1.1; simp [W1] at this ⊢; omega
    let W2 := appendWs W1 [(.elem, res srcF)]
    have hx2 : WExt W1 W2 := WExt_appendWs _ _
    have hnewr : roleAt W2 h.length = some .elem := by
      have := roleAt_appendWs' W1 [((.elem : Role), (res srcF : Ctr n2))] (i := 0)
      rw [Nat.add_zero, ← hlen] at this
      simpa using this
    have ho2 : HeapOk n2 W2 (h ++ [v]) :=
      HeapOk_appendWs (HeapOk_trunc n2 _ h ho1) (WorldAdm_trunc _ ha1) hcadm rfl
        (fun i c u hc hu j hj => by
          rcases i with _ | i <;> simp at hc hu
          subst hc; subst hu; exact hv)
        (fun i r u hr hu => by
          rcases i with _ | i <;> simp at hr hu
          subst hr; subst hu
          exact ⟨hv, RefsOk_mono hx2 (RefsOk_trunc _ (RefsOk_trunc _ hvr))⟩)
    have ha2 : WorldAdm W2 := WorldAdm_appendWs_plain (WorldAdm_trunc _ ha1) hcadm (by simp)
    have hnew : lookup W2 h.length = some (res srcF) := by
      have := lookup_appendWs W1 [((.elem : Role), (res srcF : Ctr n2))] (i := 0) (by simp)
      simp only [toList_length, Nat.add_zero] at this
      rw [hlen]
      simpa using this
    have hls2 : RefsOk W2 (.arr (placeAt ls k h.length)) := by
      rw [RefsOk_arr_iff]
      intro l hl
      rcases Kinds.mem_placeAt hl with hl | rfl
      · obtain ⟨ol, hrl⟩ := (ho.spine_cells hfl hl).1
        exact ⟨ol, WExt_roleAt hx2 (by simpa [W1] using hrl)⟩
      · exact ⟨none, hnewr⟩
    have hobj2 : RefsOk W2 (.objAt flds .absent oid) := RefsOk_mono hx2 (RefsOk_trunc _ (RefsOk_trunc _ hobj))
    have hr2 : RefsOk W2 (.writeAt arraySpineKey (.objAt flds .absent oid) (.arr (placeAt ls k h.length))) :=
      fun r hr => by
        simp only [refs, List.mem_append] at hr
        rcases hr with hr | hr
        · exact hobj2 r (by simpa [refs] using hr)
        · exact hls2 r hr
    refine ⟨RefsOk_trunc _ hr1, .inr ⟨W2, h ++ [v], _, hx2, ha2, .writeC2 rfl (.setGrow hval hidx hloc), ho2, ?_⟩⟩
    cases n2 with
    | zero => exact hr2
    | succ n3 =>
    have hcfl2 := WExt_lookup hx2 (lookup_trunc (Nat.le_succ (n3 + 1)) _ fl _
      (lookup_trunc (Nat.le_succ (n3 + 2)) W fl cfl hcfl))
    have hrfl2 : roleAt W2 fl = some (.owned ofl (.spine .array)) := WExt_roleAt hx2 (by simpa [W1] using hrfl)
    have ho3 := write_sound n3 _ (h ++ [v]) fl _ (.owned ofl (.spine .array)) (.arr (placeAt ls k h.length))
      (HeapOk_trunc n3 _ _ ho2)
      (lookup_trunc (Nat.le_succ n3) _ fl _ hcfl2) (by simpa using hrfl2) (fun j hj => by
        show cfl j _ _ _
        refine (hagf j (by omega) _ _).mpr (spineF_grow ?_ (indexOfBits_lt hidx) (fun hm => by
          have := (ho.spine_cells hfl hm).2; omega) ?_)
        · refine (listT_adm anyTuple).mono j _ _ ?_ _ (hst j (by omega))
          rw [trunc_trunc]
          have := WExt_trunc (Nat.le_of_lt hj) (WExt_trunc (Nat.le_succ n3) hx2)
          simpa only [W1, trunc_trunc] using this
        · have := lookup_trunc (Nat.le_of_lt hj) _ _ _ (lookup_trunc (Nat.le_succ n3) W2 _ _ hnew)
          simp only [trunc_trunc] at this ⊢
          exact this)
      ⟨⟨_, rfl⟩, RefsOk_trunc _ hls2⟩
    refine ⟨hr2, .inr ⟨_, _, .nul, WExt_refl _, WorldAdm_trunc _ ha2,
      .writeField rfl hfd (by simp; omega), ho3, SafePostExc.value rfl (hT _ _) ⟨?_, trivial⟩ RefsOk_nul⟩⟩
    exact ExpressionEffects.elem_grow_holds hfl (indexOfBits_lt hidx)


/-! ## The guard `j < to` and the read `xs[j]` -/

/-- The guard's term: `j < to`, `j` in slot 0, `to` in slot 1. -/
def guardTerm : Tm := .arith .lt (.var 0) (.var 1)

/-- The read's term: `xs[j]`, `xs` in slot 2, `j` in slot 0. -/
def readTerm : Tm := .elemAt (.readAt arraySpineKey (.var 2)) (.var 0)

theorem num_of_intValue {v : Val} {a : Int} (h : HeapKnowledge.intValue v = some a) :
    ∃ x, v = .num x ∧ SafeIntegers.SafeInt x a := by
  obtain ⟨x, rfl, hx⟩ := HeapKnowledge.intValue_safe h
  exact ⟨x, rfl, hx⟩

/-- `<` on two doubles of safe integers is the integers' order. -/
theorem lt_binop {x y : UInt64} {a b : Int} (hx : SafeIntegers.SafeInt x a) (hy : SafeIntegers.SafeInt y b) :
    binop .lt (.num x) (.num y) = some (if a < b then .tru else .fls) := by
  simp only [binop, reduceCtorEq, ite_false, Arith.relational, ite_true, relationalValue, relNumeric,
    Option.bind_some, numericRelation, SafeIntegers.doubleOrder_safe hx hy, Option.some.injEq]
  by_cases h : a < b
  · rw [Int.compare_eq_lt.mpr h, ite_eq_left h]; rfl
  · rw [ite_eq_right h]
    rcases Int.lt_or_eq_of_le (Int.not_lt.mp h) with h' | rfl
    · rw [Int.compare_eq_gt.mpr h']; rfl
    · rw [Int.compare_eq_eq.mpr rfl]; rfl

/-- **The guard's local judgment**: two safe integers compare in one step to
a Boolean, keeping the heap; `true` means the first is below the second. -/
theorem guard_safe {Ξ : Fam} {ce : Footprints.Closed} {Qe : Heap → Prop} {ρ : Env} {s : IndexedHeap} {a b : Int}
    (ha : HeapKnowledge.intValue (ρ 0) = some a) (hb : HeapKnowledge.intValue (ρ 1) = some b) :
    SafePostExc Ξ boolT
      (fun h' v => Footprints.Closed.empty.Holds s.h h' ∧ (v = .tru → ∃ a b, HeapKnowledge.intValue (ρ 0) = some a ∧
        HeapKnowledge.intValue (ρ 1) = some b ∧ a < b))
      (fun h' => ce.Holds s.h h' ∧ Qe h') s.n s.W s.h (instantiate 0 ρ guardTerm) := by
  obtain ⟨x, hx, hsx⟩ := num_of_intValue ha
  obtain ⟨y, hy, hsy⟩ := num_of_intValue hb
  obtain ⟨n, W, h, pos, adm, ok⟩ := s
  cases n with
  | zero => exact absurd pos (Nat.lt_irrefl 0)
  | succ n =>
    have hinst : instantiate 0 ρ guardTerm = .arith .lt (.num x) (.num y) := by
      simp [guardTerm, instantiate, hx, hy]
    rw [hinst]
    refine pure_step adm ok (RefsOk_of_nil rfl) (.arithV (lt_binop hsx hsy)) (SafePostExc.value ?_ ?_
      ⟨Footprints.Closed.Holds.refl _ _, fun ht => ⟨a, b, ha, hb, ?_⟩⟩ (by split <;> exact RefsOk_of_nil rfl))
    · split <;> rfl
    · split
      · exact .inl rfl
      · exact .inr rfl
    · by_cases hab : a < b
      · exact hab
      · rw [ite_eq_right hab] at ht; cases ht

/-- **The read's local judgment**: where slot 2 holds an array of source
values and slot 0 a number, `xs[j]` takes two steps to a source value, keeping
the heap: a listed cell's value, or `undefined` at a hole or past the end. -/
theorem read_safe {Ξ : Fam} {ce : Footprints.Closed} {Qe : Heap → Prop} {ρ : Env} {x : UInt64}
    (hj : ρ 0 = .num x) :
    ∀ (n : Nat) (W : WorldT n) (h : Heap), WorldAdm W → HeapOk n W h → arrayF n W (ρ 2) →
      RefsOk W (instantiate 0 ρ readTerm) →
      SafePostExc Ξ srcF (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True) (fun h' => ce.Holds h h' ∧ Qe h')
        n W h (instantiate 0 ρ readTerm) := by
  intro n W h ha ho hxs href
  have hinst : instantiate 0 ρ readTerm = .elemAt (.readAt arraySpineKey (ρ 2)) (.num x) := by
    simp [readTerm, instantiate, hj]
  rw [hinst] at href ⊢
  cases n with
  | zero => exact href
  | succ n1 =>
  obtain ⟨flds, fl, cfl, oid, ls, ho2, hfd, -, -, hfl, hst⟩ := arrayF_spine ho hxs
  rw [ho2] at href ⊢
  have st1 : Step h (.elemAt (.readAt arraySpineKey (.objAt flds .absent oid)) (.num x)) h
      (.elemAt (.arr ls) (.num x)) := .elemC1 (.readField hfd hfl)
  have hr1 := pure_refs ho st1 href
  refine pure_step ha ho href st1 ?_
  cases n1 with
  | zero => exact RefsOk_trunc _ hr1
  | succ n2 =>
  have ho1 := HeapOk_trunc (n2 + 1) W h ho
  have ha1 := WorldAdm_trunc (Nat.le_succ (n2 + 1)) ha
  cases hloc : elemLoc ls x with
  | some l =>
    obtain ⟨i, -, hli⟩ := elemLoc_some hloc
    obtain ⟨-, w, -, -, hw, hws⟩ := cell_src ho1 (hst (n2 + 1) (by omega)) hli
    exact pure_step ha1 ho1 (RefsOk_trunc _ hr1) (.elemRead hloc hw)
      (SafePostExc.value (srcF_valOnly 0 (trunc 0 (Nat.zero_le _) W) w hws) hws ⟨Footprints.Closed.Holds.refl _ _, trivial⟩
        (RefsOk_trunc _ (ho1.refs_at hw)))
  | none =>
    exact pure_step ha1 ho1 (RefsOk_trunc _ hr1) (.elemAbsent hloc)
      (SafePostExc.value rfl rfl ⟨Footprints.Closed.Holds.refl _ _, trivial⟩ RefsOk_undef)


/-! ## The graph, its assertions and its nodes checked -/

/-- `y ≤ |x|` as integers: the integer slot `y` holds is at most the length of
the spine slot `x` holds. -/
theorem lowerBound_iff {y x : Nat} {ρ : Env} {m : Nat} {s : IndexedHeap} :
    LowerBound ε y x ρ m s ↔ ∃ a len, HeapKnowledge.intValue (ρ y) = some a ∧
      HeapKnowledge.lengthOf s.h (ρ x) = some len ∧ a ≤ len := by
  have e : LowerBound ε y x ρ m s ↔ PathLowerBound y x [] ρ m s := pathLowerBound_iff.symm
  rw [e]
  exact ⟨fun ⟨w, a, len, hw, ha, hl, hle⟩ => by cases hw; exact ⟨a, len, ha, hl, hle⟩,
    fun ⟨a, len, ha, hl, hle⟩ => ⟨ρ x, a, len, rfl, ha, hl, hle⟩⟩

/-- `y ≤ |x|` read at other slots holding the same values. -/
theorem lowerBound_env {y x y' x' : Nat} {ρ ρ' : Env} {m m' : Nat} {s : IndexedHeap}
    (hy : ρ' y' = ρ y) (hx : ρ' x' = ρ x) (h : LowerBound ε y x ρ m s) : LowerBound ε y' x' ρ' m' s := by
  rw [lowerBound_iff] at h ⊢
  rw [hy, hx]
  exact h

theorem nonNeg_congr {x y : Nat} {ρ ρ' : Env} {m m' : Nat} {s s' : IndexedHeap} (he : ρ' x = ρ y)
    (h : NonNeg y ρ m s) : NonNeg x ρ' m' s' := by
  unfold NonNeg at h ⊢
  rw [he]
  exact h

/-- The loop: the initialisation `j = from`, the guard `j < to`, the read
`v = xs[j]`, the write `out[j] = v`, the increment `j = j + 1` back to the
guard, and the exit returning `null`. The guard's environment is
`j, to, xs, out`; the body's `v, j, to, xs, out`. -/
def loopGraph : Program :=
  [⟨.var 0, .bind ⟨1, some [0, 2, 3, 4]⟩, none⟩,
   ⟨guardTerm, .branch ⟨2, none⟩ ⟨5, none⟩, none⟩,
   ⟨readTerm, .bind ⟨3, none⟩, none⟩,
   ⟨writeTerm, .effect ⟨4, none⟩, none⟩,
   ⟨incTerm, .bind ⟨1, some [0, 3, 4, 5]⟩, none⟩,
   ⟨.nul, .ret, none⟩]

/-- The head's facts at `j, to, xs, out`: `0 ≤ j`, `to ≤ |xs|`, and `xs`,
`out` arrays of source values. -/
def HeadAt (ε : HeapKnowledge.EntryState) : Assertion := fun ρ m s =>
  NonNeg 0 ρ m s ∧ LowerBound ε 1 2 ρ m s ∧ ArrAt 2 ρ m s ∧ ArrAt 3 ρ m s

/-- The body's facts at `v, j, to, xs, out`: the head's, one slot up, and the
guard's `j < to`. -/
def BodyAt (ε : HeapKnowledge.EntryState) : Assertion := fun ρ m s =>
  NonNeg 1 ρ m s ∧ LowerBound ε 2 3 ρ m s ∧ ArrAt 3 ρ m s ∧ ArrAt 4 ρ m s ∧ Below 1 2 ρ m s

/-- The node assertions. The entry's is the head's, at `from, to, xs, out`. -/
def loopPre (ε : HeapKnowledge.EntryState) : Nat → Assertion
  | 0 => HeadAt ε
  | 1 => HeadAt ε
  | 2 => fun ρ m s => HeadAt ε ρ m s ∧ Below 0 1 ρ m s
  | 3 => fun ρ m s => SrcAt 0 ρ m s ∧ BodyAt ε ρ m s
  | 4 => BodyAt ε
  | 5 => fun _ _ _ => True
  | _ => fun _ _ _ => False

/-- The head's facts survive every action of an effect within
`{values: any, spines: grow}`. -/
theorem headAt_action {c : Footprints.Closed} (hc : c.le growEffect = true) {ρ : Env} {m : Nat}
    {s₀ s : IndexedHeap} (ha : Action c.fp ρ s₀ s) (h : HeadAt ε ρ m s₀) : HeadAt ε ρ m s :=
  ⟨h.1, grow h.2.1 s (action_le_closed hc ha), arrAt_invariant 2 ρ m s₀ s ha.1 h.2.2.1,
    arrAt_invariant 3 ρ m s₀ s ha.1 h.2.2.2⟩

theorem bodyAt_action {c : Footprints.Closed} (hc : c.le growEffect = true) {ρ : Env} {m : Nat}
    {s₀ s : IndexedHeap} (ha : Action c.fp ρ s₀ s) (h : BodyAt ε ρ m s₀) : BodyAt ε ρ m s :=
  ⟨h.1, grow h.2.1 s (action_le_closed hc ha), arrAt_invariant 3 ρ m s₀ s ha.1 h.2.2.1,
    arrAt_invariant 4 ρ m s₀ s ha.1 h.2.2.2.1, h.2.2.2.2⟩

/-- The node assertions survive the administrative steps. -/
theorem loopPre_admin (m : Nat) : AdminClosed (loopPre ε) m := by
  have head : ∀ {ρ s s'}, Admissible s s' → s'.h = s.h → HeadAt ε ρ m s → HeadAt ε ρ m s' :=
    fun ha hh h => ⟨h.1, lowerBound_heap hh h.2.1, arrAt_invariant 2 _ m _ _ ha h.2.2.1,
      arrAt_invariant 3 _ m _ _ ha h.2.2.2⟩
  have body : ∀ {ρ s s'}, Admissible s s' → s'.h = s.h → BodyAt ε ρ m s → BodyAt ε ρ m s' :=
    fun ha hh h => ⟨h.1, lowerBound_heap hh h.2.1, arrAt_invariant 3 _ m _ _ ha h.2.2.1,
      arrAt_invariant 4 _ m _ _ ha h.2.2.2.1, h.2.2.2.2⟩
  intro l ρ s s' ha hh hp
  match l, hp with
  | 0, hp => exact head ha hh hp
  | 1, hp => exact head ha hh hp
  | 2, hp => exact ⟨head ha hh hp.1, hp.2⟩
  | 3, hp => exact ⟨hp.1, body ha hh hp.2⟩
  | 4, hp => exact body ha hh hp
  | 5, hp => exact hp

/-- The exception family of no value: no node raises. -/
theorem above_noFam {s : IndexedHeap} {e : Tm} (h : Above noFam s e) : False := by
  obtain ⟨_, _, h⟩ := h
  exact h

/-- **Every node of the loop is checked**, from the semantics: its local
judgment and its exit obligations, at every state its assertion holds. -/
theorem loop_checked (m : Nat) :
    NodesChecked loopGraph (loopPre ε) noFam nulT (fun _ => True) (fun _ => True) m := by
  intro l ρ s hp
  match l, hp with
  | 0, hp =>
    -- the initialisation `j = from`
    obtain ⟨a, ha, -⟩ := hp.1
    obtain ⟨x, hx, -⟩ := num_of_intValue ha
    refine ⟨_, rfl, fun hr _ => ?_⟩
    refine ⟨noFam, numT, .empty, .empty, fun _ v => v = ρ 0, fun _ => True, ?_, ?_⟩
    · show SafePostExc _ _ _ _ s.n s.W s.h (instantiate 0 ρ (.var 0))
      simp only [instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hr ⊢
      exact SafePostExc.value (by rw [hx]; rfl) ⟨x, hx⟩ ⟨Footprints.Closed.Holds.refl _ _, rfl⟩ hr
    refine ⟨fun _ _ _ _ _ _ _ _ => trivial, fun s' v ha _ _ hv => ?_, fun _ _ _ _ hab _ => (above_noFam hab).elim⟩
    subst hv
    have hh := headAt_action (by decide) ha hp
    exact ⟨nonNeg_congr (ρ := ρ) rfl hh.1, lowerBound_env (mapEnv_push_slot rfl) (mapEnv_push_slot rfl) hh.2.1,
      arrAt_congr (mapEnv_push_slot rfl) hh.2.2.1, arrAt_congr (mapEnv_push_slot rfl) hh.2.2.2⟩
  | 1, hp =>
    -- the guard `j < to`
    obtain ⟨a, ha, -⟩ := hp.1
    obtain ⟨b, len, hb, -, -⟩ := lowerBound_iff.mp hp.2.1
    refine ⟨_, rfl, fun _ _ => ?_⟩
    refine ⟨noFam, boolT, .empty, .empty, _, fun _ => True, guard_safe ha hb, ?_⟩
    refine ⟨fun _ _ _ _ _ hT _ _ => hT, fun s' v ha' _ ⟨_, _, hT⟩ hq => ?_,
      fun _ _ _ _ hab _ => (above_noFam hab).elim⟩
    rcases hT with rfl | rfl
    · exact .inl ⟨rfl, headAt_action (by decide) ha' hp, hq rfl⟩
    · exact .inr ⟨rfl, trivial⟩
  | 2, hp =>
    -- the read `v = xs[j]`
    obtain ⟨a, ha, -⟩ := hp.1.1
    obtain ⟨x, hx, -⟩ := num_of_intValue ha
    refine ⟨_, rfl, fun hr _ => ?_⟩
    refine ⟨noFam, srcF, .empty, .empty, _, fun _ => True,
      read_safe hx s.n s.W s.h s.adm s.ok hp.1.2.2.1 hr, ?_⟩
    refine ⟨fun _ _ _ _ _ _ _ _ => trivial, fun s' v ha' _ ⟨_, _, hT⟩ _ => ?_,
      fun _ _ _ _ hab _ => (above_noFam hab).elim⟩
    have hh := headAt_action (by decide) ha' hp.1
    show SrcAt 0 (push v ρ) m s' ∧ BodyAt ε (push v ρ) m s'
    exact ⟨hT, hh.1, lowerBound_push hh.2.1, arrAt_congr (ρ := ρ) rfl hh.2.2.1, arrAt_congr (ρ := ρ) rfl hh.2.2.2, hp.2⟩
  | 3, hp =>
    -- the write `out[j] = v`
    have hp3 : BodyAt ε ρ m s := hp.2
    obtain ⟨hv, ⟨a, ha, h0⟩, hlb, -, hout, ⟨a', b, ha', hb, hab⟩⟩ := hp
    rw [ha] at ha'; cases ha'
    obtain ⟨b', len, hb', hlen, hle⟩ := lowerBound_iff.mp hlb
    rw [hb] at hb'; cases hb'
    obtain ⟨st, ls, -, -, rfl, hmax⟩ := HeapKnowledge.lengthOf_spine hlen
    obtain ⟨x, hx, hsx⟩ := num_of_intValue ha
    have hidx := SafeIntegers.indexOfBits_safe hsx h0 (by omega)
    refine ⟨_, rfl, fun hr _ => ?_⟩
    refine ⟨noFam, nulT, growEffect, growEffect, fun _ _ => True, fun _ => True,
      write_safe (Ξ := noFam) (T := nulT) (fun _ _ => rfl) hv hx hidx s.n s.W s.h s.adm s.ok hout hr, ?_⟩
    refine ⟨fun _ _ _ _ _ _ _ _ => trivial, fun s' v ha' _ _ _ => ?_,
      fun _ _ _ _ hab _ => (above_noFam hab).elim⟩
    exact bodyAt_action (by decide) ha' hp3
  | 4, hp =>
    -- the increment `j = j + 1`, back to the guard
    have hp4 : BodyAt ε ρ m s := hp
    obtain ⟨⟨a, ha, h0⟩, -, -, -, ⟨a', b, ha', hb, hab⟩⟩ := hp
    rw [ha] at ha'; cases ha'
    refine ⟨_, rfl, fun _ _ => ?_⟩
    refine ⟨noFam, numT, .empty, .empty, _, fun _ => True,
      increment_judgment (fun _ _ b => ⟨b, rfl⟩) ha hb h0 hab, ?_⟩
    refine ⟨fun _ _ _ _ _ _ _ _ => trivial, fun s' v ha'' _ _ hq => ?_,
      fun _ _ _ _ hab _ => (above_noFam hab).elim⟩
    obtain ⟨a', ha', hv⟩ := hq
    rw [ha] at ha'; cases ha'
    have hb' := bodyAt_action (by decide) ha'' hp4
    show HeadAt ε (mapEnv (some [0, 3, 4, 5]) (push v ρ)) m s'
    refine ⟨⟨a + 1, by simpa [mapEnv, slot, push] using hv, by omega⟩,
      lowerBound_env (mapEnv_push_slot rfl) (mapEnv_push_slot rfl) hb'.2.1,
      arrAt_congr (mapEnv_push_slot rfl) hb'.2.2.1, arrAt_congr (mapEnv_push_slot rfl) hb'.2.2.2.1⟩
  | 5, _ =>
    -- the exit
    refine ⟨_, rfl, fun _ _ => ?_⟩
    refine ⟨noFam, nulT, .empty, .empty, fun _ _ => True, fun _ => True,
      SafePostExc.value rfl rfl ⟨Footprints.Closed.Holds.refl _ _, trivial⟩ RefsOk_nul, ?_⟩
    exact ⟨fun _ _ _ _ _ _ _ _ => trivial, fun _ v _ _ ⟨_, _, hT⟩ _ => ⟨hT, trivial⟩,
      fun _ _ _ _ hab _ => (above_noFam hab).elim⟩

/-- The loop's node expressions refer to no location. -/
theorem loopGraph_refs {n : Nat} {W : WorldT n} : ∀ node ∈ loopGraph, RefsOk W node.expression := by
  intro node hm
  simp only [loopGraph, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact RefsOk_of_nil (by simp [refs, guardTerm, readTerm, writeTerm, incTerm])

/-- **The note's loop is safe**, one closed instance of `graph_safe`: from
every state where `0 ≤ from`, `to ≤ |xs|` and `xs`, `out` are arrays of source
values, aliased or not, the loop never gets stuck, returns `null` and raises
nothing. -/
theorem loop_safe (m : Nat) {ρ : Env} {s : IndexedHeap} (hpre : HeadAt ε ρ m s) (hρ : ∀ i, RefsOk s.W (ρ i)) :
    SafeGraph noFam loopGraph nulT s.n s.W s.h (.at 0 ρ) :=
  graph_safe_at (pre := loopPre ε) (Qres := fun _ => True) (Rres := fun _ => True) (l := 0)
    (loop_checked (ε := ε) m) (loopPre_admin m) hpre loopGraph_refs hρ

/-- A run of the loop to its end, with budget left, returns `null`. -/
theorem loop_done (m : Nat) {ρ : Env} {s : IndexedHeap} (hpre : HeadAt ε ρ m s) (hρ : ∀ i, RefsOk s.W (ρ i))
    {k : Nat} {h' : Heap} {v : Tm}
    (hrun : Transitions loopGraph k s.h (.at 0 ρ) h' (.done v)) (hk : k < s.n) : v = .nul := by
  obtain ⟨_, -, -, -, -, hT, -⟩ := invocation_done (pre := loopPre ε) (Qres := fun _ => True)
    (Rres := fun _ => True) (l := 0) (loop_checked (ε := ε) m) (loopPre_admin m) hpre loopGraph_refs hρ hrun hk
  exact hT

/-- No run of the loop with budget left raises. -/
theorem loop_no_raise (m : Nat) {ρ : Env} {s : IndexedHeap} (hpre : HeadAt ε ρ m s) (hρ : ∀ i, RefsOk s.W (ρ i))
    {k : Nat} {h' : Heap}
    {e : Tm} (hrun : Transitions loopGraph k s.h (.at 0 ρ) h' (.raised e)) (hk : k < s.n) : False := by
  obtain ⟨_, -, -, -, -, hΞ, -⟩ := invocation_raised (pre := loopPre ε) (Qres := fun _ => True)
    (Rres := fun _ => True) (l := 0) (loop_checked (ε := ε) m) (loopPre_admin m) hpre loopGraph_refs hρ hrun hk
  exact hΞ


/-! ## An aliased entry state

The entry assertion is met where `xs` and `out` are one array: a world of
three locations, a spine listing one cell, that cell, and the array's
identity, at every positive budget. So `loop_safe` covers an aliased run, not
only a vacuous one. -/

/-- The contract of an identity location: `null`. -/
def idCtr {n : Nat} : Ctr n := fun _ _ _ u => u = .nul

/-- The world: location 0 a spine of source values, location 1 its cell,
location 2 the array's identity. -/
def aliasWorld (n : Nat) : WorldT n :=
  ofEntries [(.spine .array, res spineF), (.elem, res srcF), (.identity, idCtr)]

/-- The heap: the spine listing location 1, which holds `0`; the identity's `null`. -/
def aliasHeap : Heap := [.arr [some 1], .num (bitsOfNat 0), .nul]

/-- The one array, its spine field at location 0, its identity location 2. -/
def aliasArray : Val := .objAt [(arraySpineKey, 0)] .absent 2

/-- `from = 0`, `to = 1`, `xs` and `out` the same array. -/
def aliasEnv : Env
  | 0 => .num (bitsOfNat 0)
  | 1 => .num oneBits
  | 2 => aliasArray
  | 3 => aliasArray
  | _ => .undef

theorem spineF_valOnly : ValOnly spineF := fun _ _ _ h => by
  obtain ⟨ls, rfl, -⟩ := h
  rfl

theorem res_ctrAdm {k : Nat} {A : Fam} (hA : Adm A) (hV : ValOnly A) : CtrAdm (res A : Ctr k) :=
  ⟨fun i _ U U' hx w hw => hA.mono i U U' hx w hw, fun i _ U w hw => hV i U w hw⟩

theorem aliasWorld_lookup {n l : Nat} {c : Ctr n} (hl : lookup (aliasWorld n) l = some c) :
    (l = 0 ∧ c = res spineF) ∨ (l = 1 ∧ c = res srcF) ∨ (l = 2 ∧ c = idCtr) := by
  simp only [lookup, aliasWorld, toList, entries_ofEntries] at hl
  rcases l with _ | _ | _ | l <;> simp at hl
  · exact .inl ⟨rfl, hl.symm⟩
  · exact .inr (.inl ⟨rfl, hl.symm⟩)
  · exact .inr (.inr ⟨rfl, hl.symm⟩)

theorem aliasWorld_roleAt {n l : Nat} {r : Role} (hl : roleAt (aliasWorld n) l = some r) :
    (l = 0 ∧ r = .spine .array) ∨ (l = 1 ∧ r = .elem) ∨ (l = 2 ∧ r = .identity) := by
  simp only [roleAt, roles, aliasWorld, entries_ofEntries] at hl
  rcases l with _ | _ | _ | l <;> simp at hl
  · exact .inl ⟨rfl, hl.symm⟩
  · exact .inr (.inl ⟨rfl, hl.symm⟩)
  · exact .inr (.inr ⟨rfl, hl.symm⟩)

theorem aliasWorld_adm (n : Nat) : WorldAdm (aliasWorld n) := by
  refine ⟨fun l c hl => ?_, fun l f N buf o hr => ?_⟩
  · rcases aliasWorld_lookup hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact res_ctrAdm (listT_adm _) spineF_valOnly
    · exact res_ctrAdm srcF_adm srcF_valOnly
    · exact ⟨fun _ _ _ _ _ _ hv => hv, fun _ _ _ v hv => by simp only [idCtr] at hv; subst hv; rfl⟩
  · rcases aliasWorld_roleAt hr with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> simp [Role.spine, Role.elem, Role.identity] at h

theorem aliasSpine (n : Nat) : spineF n (aliasWorld n) (.arr [some 1]) := by
  refine ⟨_, rfl, fun _ _ => by simp [SpinePresence, anyTuple], by simp [anyTuple], by decide,
    fun hn => by simp [anyTuple] at hn, fun i A hA => by simp [anyTuple] at hA,
    fun i A l hA => by simp [anyTuple] at hA, ?_, fun i j l hij hi hj => by
      rcases i with _ | i <;> rcases j with _ | j <;> simp_all⟩
  intro i l _ hl
  rcases i with _ | i <;> simp at hl
  subst hl
  exact ⟨srcF, res srcF, rfl, by simp [lookup, aliasWorld, toList], fun _ _ _ _ => SlotContract.refl _ _⟩

theorem aliasArray_refs (n : Nat) : RefsOk (aliasWorld n) aliasArray := by
  intro r hr
  simp only [aliasArray, refs, objRefs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl
  · simp [RefOk, roleAt, roles, aliasWorld]
  · simp [RefOk, SlotRole, roleAt, roles, aliasWorld]

theorem aliasHeap_ok (n : Nat) : HeapOk n (aliasWorld n) aliasHeap := by
  refine ⟨⟨by simp [aliasHeap, aliasWorld, toList], fun l c hl => ?_⟩, fun l r hl => ?_⟩
  · rcases aliasWorld_lookup hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, rfl, fun j hj => ?_⟩
      have h := aliasSpine j
      have e : trunc j (Nat.le_of_lt hj) (aliasWorld n) = aliasWorld j := by
        simp only [trunc, aliasWorld, entries_ofEntries, List.map_cons, List.map_nil]
        rfl
      show spineF j _ _
      rw [e]
      exact h
    · exact ⟨_, rfl, fun _ _ => rfl⟩
    · exact ⟨_, rfl, fun _ _ => rfl⟩
  · rcases aliasWorld_roleAt hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, rfl, ⟨_, rfl⟩, ?_⟩
      rw [RefsOk_arr_iff]
      intro l hl
      simp only [List.mem_singleton, Option.some.injEq] at hl
      subst hl
      simp [roleAt, roles, aliasWorld]
    · exact ⟨_, rfl, rfl, RefsOk_of_nil rfl⟩
    · exact ⟨_, rfl, rfl, RefsOk_of_nil rfl⟩

/-- The aliased entry state at budget `n + 1`. -/
def aliasState (n : Nat) : IndexedHeap :=
  ⟨n + 1, aliasWorld (n + 1), aliasHeap, Nat.zero_lt_succ n, aliasWorld_adm _, aliasHeap_ok _⟩

theorem aliasArray_arrayF (n : Nat) : arrayF n (aliasWorld n) aliasArray := by
  refine ⟨[(arraySpineKey, 0)], 2, rfl, fun f s T hm l hl g hg => ?_, fun f s T hm => ?_⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, -⟩ := hm
    simp only [List.lookup] at hg
    split at hg
    · rename_i hb
      exact beq_iff_eq.mp hb
    · cases hg
  · simp only [List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨0, res spineF, by simp [List.lookup], by simp [lookup, aliasWorld, toList],
      ⟨.spine .array, by simp [roleAt, roles, aliasWorld], rfl⟩, fun _ _ _ _ => Iff.rfl⟩

/-- **The entry assertion holds with `xs` and `out` aliased.** -/
theorem alias_entry (m n : Nat) : HeadAt ε aliasEnv m (aliasState n) ∧ aliasEnv 2 = aliasEnv 3 := by
  have zero : SafeIntegers.SafeInt (bitsOfNat 0) 0 := ⟨by decide, .inl ⟨by decide, rfl⟩⟩
  refine ⟨⟨⟨0, HeapKnowledge.intValue_num zero, Int.le_refl _⟩, ?_, aliasArray_arrayF _, aliasArray_arrayF _⟩, rfl⟩
  refine lowerBound_iff.mpr ⟨1, 1, HeapKnowledge.intValue_num oneBits_safe, ?_, Int.le_refl _⟩
  exact HeapKnowledge.lengthOf_of_spine (s := 0) (ls := [some 1]) (by show List.lookup arraySpineKey [(arraySpineKey, 0)] = some 0; simp [List.lookup])
    rfl (by decide)

/-- The entry environment refers to valid locations. -/
theorem aliasEnv_refs (n : Nat) (i : Nat) : RefsOk (aliasWorld n) (aliasEnv i) := by
  match i with
  | 0 | 1 => exact RefsOk_of_nil rfl
  | 2 | 3 => exact aliasArray_refs n
  | _ + 4 => exact RefsOk_of_nil rfl

/-- The loop is safe from the aliased entry state. -/
theorem alias_loop_safe (m n : Nat) :
    SafeGraph noFam loopGraph nulT (n + 1) (aliasWorld (n + 1)) aliasHeap (.at 0 aliasEnv) :=
  loop_safe (ε := ⟨aliasEnv, aliasHeap⟩) (s := aliasState n) m (alias_entry m n).1 (aliasEnv_refs (n + 1))

end Verification.TolerantFrames
