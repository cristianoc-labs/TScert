module

public import Verification.Semantics.Safety.Rules

@[expose] public section

/-!
# Variadic calls

A variadic signature (`restsT`) says only which actual lists a caller may
write, so one value may also meet fixed signatures (`Safety`, call
contracts). What code collecting a rest promises is proved where graph code is
created (`ProgramTyping.restsT_of_graphRest`). Here: eliminating a variadic
signature, allocating a rest spine, and spreading actuals.
-/
namespace Verification.RestCalls

/-- A ready variadic call consumes one step, then meets the result contract. -/
theorem call_elim_rest {S : List (Fam × List Fam × ArgFam × Fam)} {s : Fam × List Fam × ArgFam × Fam}
    (hs : s ∈ S) (hR : Adm s.1) (hA : ∀ A ∈ s.2.1, Adm A) (hAv : ∀ A ∈ s.2.1, ValOnly A)
    (hE : Adm s.2.2.1)
    {n : Nat} {W : WorldT n} {f r : Tm} {args extra : List Tm} {heap : Heap}
    (hrv : isVal r = true) (hr : s.1 n W r)
    (hf : restsT Ξ S n W f) (ha : ArgsT s.2.1 n W args) (he : s.2.2.1 n W extra)
    (hev : CallArguments.Values extra)
    (hw : WorldAdm W) (hh : HeapOk n W heap) (href : RefsOk W (.invoke f r (args ++ extra))) :
    Safe Ξ s.2.2.2 n W heap (.invoke f r (args ++ extra)) := by
  apply ArgumentContracts.call_safe
    (P := ArgsRest s.2.1 s.2.2.1)
    (Adm.of_transfer (fun ha j hj U hx => ArgsRest_transfer hA hE ha j hj U hx)) hR
    ⟨hf.1, hf.2 s hs⟩ hr hrv ?_ (ArgsRest_of_exact_extra ha he) hw hh href
  intro a hm
  rcases List.mem_append.mp hm with hm | hm
  · exact ArgsT_values hAv ha a hm
  · exact hev a hm

/-- **Allocating a rest spine.** Actuals meeting a tuple contract at the
current level, as a fresh spine, meet it as a writable spine. The allocation
step, rather than tuple membership, consumes an approximation level. -/
theorem argument_alloc_safe {T : TupleF} (hT : ∀ i A, positionFam T i = some A → Adm A)
    (hTv : ∀ i A, positionFam T i = some A → ValOnly A)
    {n : Nat} {W : WorldT n} {h : Heap} {vs : List Tm}
    (hw : WorldAdm W) (hh : HeapOk n W h) (hΞ : ErrorsIn Ξ) (hp : ArgumentContracts.Fits T n W vs)
    (hvals : CallArguments.Values vs) (hsrc : ∀ v ∈ vs, isSourceVal v = true)
    (href : RefsOk W (.arrLit vs)) :
    Safe Ξ (listT { T with readonly := false }) n W h (.arrLit vs) := by
  obtain ⟨hreq, hbound, hel⟩ := hp
  have hsome : ∀ i, i < vs.length → ∃ A, positionFam T i = some A := by
    intro i hi
    apply Option.isSome_iff_exists.mp
    apply ArgumentContracts.positionFam_isSome
    cases hr : T.rest with
    | none => have := hbound hr; left; omega
    | some _ => right; rfl
  let As := (List.range vs.length).map fun i => (positionFam T i).getD (fun _ _ _ => False)
  have hlen : As.length = vs.length := by simp [As]
  have hAi : ∀ i (hi : i < As.length), positionFam T i = some (As[i]'hi) := by
    intro i hi
    obtain ⟨A, hA⟩ := hsome i (by simpa [hlen] using hi)
    simp [As, hA]
  have hres := arr_alloc_rule_below (Ξ := Ξ) (Q := listT { T with readonly := false }) (As := As)
    (by
      intro A hA
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
      exact hT i _ (hAi i hi))
    (by
      intro A hA
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
      exact hTv i _ (hAi i hi))
    n W h vs hlen hvals hw hh hΞ
    (by
      intro p hp j hj
      obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
      rw [List.getElem_zip] at hpi
      subst hpi
      have hiv : i < vs.length := by simp at hi; omega
      exact (hT i _ (hAi i _)).down_le n j (Nat.le_of_lt hj) W _
        (hel i _ _ (List.getElem?_eq_getElem hiv) (hAi i _)))
    hsrc href
    (by
      intro j hj U hx hl hmax
      have := listT_alloc (T := { T with readonly := false }) (As := As) (base := h.length)
        (by simp only [hlen]; exact hreq) (by simp only [hlen]; exact hmax) (by simp only [hlen]; exact hbound)
        (fun i A hA => by
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hA
          exact hAi i hi)
        hl
      rwa [hlen] at this)
  exact hres


/-! ## Spread actuals

A spread actual evaluates to a spine, and the call then reads the spine's
elements in its place, before any later actual runs. A spine family spreads
into `E` when every element it may hold reads at `E`: through its location's
contract one budget down, or as `undefined` at a hole. -/

/-- Reading the elements of a spine the heap satisfies yields members of `E`. -/
def Spreads (S E : Fam) : Prop :=
  ∀ n W (h : Heap) v, HeapOk n W h → S n W v →
    ∃ ls vs, v = .arr ls ∧ readElems h ls = some vs ∧
      ∀ e ∈ vs, ∀ (j : Nat) (hj : j < n), E j (trunc j (Nat.le_of_lt hj) W) e

/-- Every location a spine names has a contract implying `E`, and a hole is
allowed only where `E` admits `undefined`: then the elements read at `E`. -/
theorem readElems_ok {E : Fam} {n : Nat} {W : WorldT n} {h : Heap} (hh : HeapOk n W h) :
    ∀ ls : List (Option Nat),
      (∀ l, some l ∈ ls → ∃ c : Ctr n, lookup W l = some c ∧
        ∀ (j : Nat) (hj : j < n) (U : WorldT j) (u : Val), c j hj U u → E j U u) →
      (none ∈ ls → ∀ j, j < n → ∀ (U : WorldT j), E j U .undef) →
      ∃ vs, readElems h ls = some vs ∧
        ∀ e ∈ vs, ∀ (j : Nat) (hj : j < n), E j (trunc j (Nat.le_of_lt hj) W) e
  | [], _, _ => ⟨[], rfl, by simp⟩
  | none :: ls, hl, hn => by
    obtain ⟨vs, hr, he⟩ := readElems_ok hh ls (fun l hm => hl l (by simp [hm]))
      (fun hm => hn (by simp [hm]))
    refine ⟨.undef :: vs, by simp [readElems, hr], ?_⟩
    intro e hm j hj
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hn (by simp) j hj _
    · exact he e hm j hj
  | some l :: ls, hl, hn => by
    obtain ⟨vs, hr, he⟩ := readElems_ok hh ls (fun l hm => hl l (by simp [hm]))
      (fun hm => hn (by simp [hm]))
    obtain ⟨c, hc, hag⟩ := hl l (by simp)
    obtain ⟨v, hv, hmem⟩ := hh.1.2 l c hc
    refine ⟨v :: vs, by simp [readElems, hv, hr], ?_⟩
    intro e hm j hj
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hag j hj _ e (hmem j hj)
    · exact he e hm j hj

/-- A tuple contract spreads into `E` when every position's family implies
`E`, and `E` admits `undefined` if the spine may have a hole: at an optional
position or among the rest. -/
theorem listT_spreads {T : TupleF} {E : Fam}
    (hpos : ∀ i A, positionFam T i = some A → FamLe A E)
    (hhole : T.presence = .sparse → ∀ j (U : WorldT j), E j U .undef) :
    Spreads (listT T) E := by
  rintro n W h v hh ⟨ls, rfl, hd, hlen, -, hbound, hreq, hopt, hrest, -⟩
  have hsome : ∀ l, some l ∈ ls → ∃ c : Ctr n, lookup W l = some c ∧
      ∀ (j : Nat) (hj : j < n) (U : WorldT j) (u : Val), c j hj U u → E j U u := by
    intro l hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    by_cases h1 : i < T.required.length
    · obtain ⟨A, hA⟩ : ∃ A, T.required[i]? = some A := ⟨_, List.getElem?_eq_getElem h1⟩
      obtain ⟨l', c, hl', hc, hag⟩ := hreq i A hA
      rw [hi] at hl'; cases hl'
      refine ⟨c, hc, fun j hj U u hu => hpos i A (by simp [positionFam, hA]) j U u ((hag j hj U u).1 hu)⟩
    · by_cases h2 : i < T.required.length + T.optional.length
      · obtain ⟨A, hA⟩ : ∃ A, T.optional[i - T.required.length]? = some A :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨c, hc, hag⟩ := hopt (i - T.required.length) A l hA
          (by rw [show T.required.length + (i - T.required.length) = i by omega]; exact hi)
        refine ⟨c, hc, fun j hj U u hu => hpos i A ?_ j U u ((hag j hj U u).1 hu)⟩
        simp [positionFam, List.getElem?_eq_none (show T.required.length ≤ i by omega), hA]
      · obtain ⟨A, c, hA, hc, hag⟩ := hrest i l (by omega) hi
        refine ⟨c, hc, fun j hj U u hu => hpos i A ?_ j U u ((hag j hj U u).1 hu)⟩
        simp [positionFam, List.getElem?_eq_none (show T.required.length ≤ i by omega),
          List.getElem?_eq_none (show T.optional.length ≤ i - T.required.length by omega),
          show T.required.length + T.optional.length ≤ i by omega, hA]
  have hnone : none ∈ ls → ∀ j, j < n → ∀ (U : WorldT j), E j U .undef := by
    intro hm j hj U
    cases hT : T.presence with
    | dense => exact False.elim ((show none ∉ ls by simpa [SpinePresence, hT] using hd j hj) hm)
    | sparse => exact hhole hT j U
    | readable =>
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      have hs : (positionFam T i).isSome = true := by
        apply ArgumentContracts.positionFam_isSome
        cases hr : T.rest with
        | none => have := hbound hr; have := (List.getElem?_eq_some_iff.mp hi).1; left; omega
        | some _ => right; rfl
      obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp hs
      have ha := hd j hj
      simp only [SpinePresence, hT] at ha
      exact hpos i A hA j U .undef (ha i hi A hA U)
  obtain ⟨vs, hr, he⟩ := readElems_ok hh ls hsome hnone
  exact ⟨ls, vs, rfl, hr, he⟩

/-- A step of the actual after a completed prefix is a step of the call. -/
theorem call_lift {h h' : Heap} {f r t t' : Tm} {pre rest : List Tm}
    (hf : isVal f = true) (hr : isVal r = true) (hp : CallArguments.Values pre)
    (s : Step h t h' t') :
    Step h (.invoke f r (pre ++ t :: rest)) h' (.invoke f r (pre ++ t' :: rest)) :=
  (CallArguments.Prepare.args (r := r) (args := pre ++ t :: rest) hf hr
    (CallArguments.keep_prefix hp (.head s))).step

theorem call_raise {f r t v : Tm} {pre rest : List Tm}
    (hf : isVal f = true) (hr : isVal r = true) (hp : CallArguments.Values pre)
    (s : Raises t v) : Raises (.invoke f r (pre ++ t :: rest)) v :=
  .callArg hf hr (prefix_position hp).1 (prefix_position hp).2 s

/-- The term a part is written as: itself, or a spread of it. -/
def partTerm (p : Option Fam × Tm) : Tm :=
  match p.1 with
  | none => p.2
  | some _ => .spread p.2

/-- **A hole among a list context's entries** is a context whose references
are the hole's and the rest's. -/
theorem listCtx {C : List Tm → Tm}
    (hC : ∀ (args : List Tm) (r : Ref), r ∈ refs (C args) ↔ r ∈ refs (C []) ∨ ∃ a ∈ args, r ∈ refs a)
    (pre rest : List Tm) (f : Tm → Tm) (hf : ∀ t r, r ∈ refs (f t) ↔ r ∈ refs t)
    (h0 : refs (f .undef) = []) : CtxRefs (fun t => C (pre ++ f t :: rest)) := by
  intro t r
  simp only
  rw [hC (pre ++ f t :: rest) r, hC (pre ++ f .undef :: rest) r]
  constructor
  · rintro (h | ⟨b, hb, hr⟩)
    · exact .inr (.inl h)
    · simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact .inr (.inr ⟨b, by simp [hb], hr⟩)
      · exact .inl ((hf t r).mp hr)
      · exact .inr (.inr ⟨b, by simp [hb], hr⟩)
  · rintro (h | h | ⟨b, hb, hr⟩)
    · exact .inr ⟨f t, by simp, (hf t r).mpr h⟩
    · exact .inl h
    · simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact .inr ⟨b, by simp [hb], hr⟩
      · rw [h0] at hr; cases hr
      · exact .inr ⟨b, by simp [hb], hr⟩

/-- **Parts in a list context.** In a context `C` over a list of terms that
evaluates its entries left to right (`lift`, `raise`) and replaces a spread
of a ready spine by the spine's elements once every earlier entry is a value
(`spread`), as an argument list (`Step.callSpread`) and a spine literal
(`Step.arrSpread`) do: each part is a plain entry at `E` or a spread of a
spine in a family that spreads into `E`; they run left to right, each spread
read as soon as its spine is ready, and the continuation receives every
element and entry at `E`, the whole list's references valid. The context's
references are its frame's and its entries' (`hC`). -/
theorem parts_safe {E R : Fam} (hE : Adm E) (hEv : ValOnly E) (C : List Tm → Tm)
    (lift : ∀ {h h' : Heap} {t t' : Tm} {pre rest : List Tm}, CallArguments.Values pre →
      Step h t h' t' → Step h (C (pre ++ t :: rest)) h' (C (pre ++ t' :: rest)))
    (raise : ∀ {t v : Tm} {pre rest : List Tm}, CallArguments.Values pre →
      Raises t v → Raises (C (pre ++ t :: rest)) v)
    (spread : ∀ {h : Heap} {pre rest : List Tm} {ls : List (Option Nat)} {vs : List Tm},
      CallArguments.Values pre → readElems h ls = some vs →
      Step h (C (pre ++ .spread (.arr ls) :: rest)) h (C (pre ++ vs ++ rest)))
    (hC : ∀ (args : List Tm) (r : Ref), r ∈ refs (C args) ↔ r ∈ refs (C []) ∨ ∃ a ∈ args, r ∈ refs a) :
    ∀ (parts : List (Option Fam × Tm)) (n : Nat) (W : WorldT n) (heap : Heap) (pre : List Tm),
      (∀ p ∈ parts, ∀ S, p.1 = some S → Adm S ∧ Spreads S E) →
      WorldAdm W → HeapOk n W heap → CallArguments.Values pre →
      RefsOk W (C (pre ++ parts.map partTerm)) →
      (∀ p ∈ parts, ∀ j (hj : j ≤ n) U, WExt (trunc j hj W) U → WorldAdm U →
        ∀ heap, HeapOk j U heap → Safe Ξ (p.1.getD E) j U heap p.2) →
      (∀ j (hj : j ≤ n) U, WExt (trunc j hj W) U → WorldAdm U →
        ∀ heap extra, HeapOk j U heap → (∀ e ∈ extra, E j U e) →
          RefsOk U (C (pre ++ extra)) → Safe Ξ R j U heap (C (pre ++ extra))) →
      Safe Ξ R n W heap (C (pre ++ parts.map partTerm)) := by
  -- the frame and the prefix, valid where the whole list is
  have frame : ∀ {k} {W : WorldT k} {pre rest : List Tm}, RefsOk W (C (pre ++ rest)) →
      RefsOk W (C []) ∧ ∀ a ∈ pre, RefsOk W a := by
    intro k W pre rest h
    refine ⟨fun r hr => h r ((hC _ r).mpr (.inl hr)), fun a ha r hr => h r ((hC _ r).mpr (.inr ⟨a, by simp [ha], hr⟩))⟩
  have build : ∀ {k} {W : WorldT k} {args : List Tm}, RefsOk W (C []) → (∀ a ∈ args, RefsOk W a) →
      RefsOk W (C args) := by
    intro k W args h0 ha r hr
    rcases (hC _ r).mp hr with hr | ⟨a, hm, hr⟩
    · exact h0 r hr
    · exact ha a hm r hr
  have rest_ok : ∀ {k} {W : WorldT k} {pre rest : List Tm}, RefsOk W (C (pre ++ rest)) →
      ∀ a ∈ rest, RefsOk W a := by
    intro k W pre rest h a ha r hr
    exact h r ((hC _ r).mpr (.inr ⟨a, by simp [ha], hr⟩))
  intro parts
  induction parts with
  | nil =>
    intro n W heap pre _ hw hh _ hrf _ hk
    simpa using hk n (Nat.le_refl _) W (by rw [trunc_id]; exact WExt_refl _) hw heap [] hh (by simp)
      (by simpa using hrf)
  | cons q parts ih =>
    obtain ⟨o, a⟩ := q
    intro n W heap pre hS hw hh hp hrf ht hk
    have hfr := frame hrf
    have hrest := rest_ok (pre := pre) hrf
    have hctx : ∀ {k} {V : WorldT k} (hx : ∀ {r}, RefOk W r → RefOk V r) (t : Tm),
        (∀ r ∈ refs t, RefOk V r) → RefsOk V (C (pre ++ t :: parts.map partTerm)) := by
      intro k V hx t htr
      refine build (fun r hr => hx (hfr.1 r hr)) (fun b hb => ?_)
      rcases List.mem_append.mp hb with hb | hb
      · exact fun r hr => hx (hfr.2 b hb r hr)
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact htr
        · exact fun r hr => hx (hrest b (by simp [hb]) r hr)
    cases o with
    | none =>
      have ha := ht (none, a) (by simp) n (Nat.le_refl _) W (by rw [trunc_id]; exact WExt_refl _) hw heap hh
      apply Safe_bind (A := E) (fun t => C (pre ++ t :: parts.map partTerm))
        (fun s => lift hp s) (fun s => raise hp s)
        (listCtx hC pre _ id (fun _ _ => Iff.rfl) rfl)
        n W heap a hw hh (hctx (fun h => h) .undef (by simp [refs])) ha
      intro j hj U hx hu heap' v hh' hv hEv' hvr
      have hxW : ∀ {r}, RefOk W r → RefOk U r := fun h =>
        RefOk_mono hx (RefOk_trunc _ h)
      have hrest' := ih j U heap' (pre ++ [v])
        (fun p hm => hS p (by simp [hm])) hu hh'
        (by intro x hx'; rcases List.mem_append.mp hx' with hx' | hx'
            · exact hp x hx'
            · simp at hx'; subst hx'; exact hv)
        (by simpa using hctx hxW v hvr)
        (by
          intro p hm i hi V hy hV heap'' hh''
          apply ht p (by simp [hm]) i (by omega) V _ hV heap'' hh''
          apply WExt_trans _ hy
          simpa only [trunc_trunc] using WExt_trunc hi hx)
        (by
          intro i hi V hy hV heap'' extra hh'' he hre
          have hw' : WExt (trunc i (by omega) W) V := by
            apply WExt_trans _ hy
            simpa only [trunc_trunc] using WExt_trunc hi hx
          have := hk i (by omega) V hw' hV heap'' (v :: extra) hh'' (by
            intro e hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact hE.mono i _ V hy e (hE.down_le j i hi U e hEv')
            · exact he e hm) (by simpa using hre)
          simpa using this)
      simpa [partTerm] using hrest'
    | some S =>
      obtain ⟨hSa, hSs⟩ := hS (some S, a) (by simp) S rfl
      have hs := ht (some S, a) (by simp) n (Nat.le_refl _) W (by rw [trunc_id]; exact WExt_refl _) hw heap hh
      show Safe Ξ R n W heap (C (pre ++ .spread a :: parts.map partTerm))
      apply Safe_bind (A := S) (fun t => C (pre ++ .spread t :: parts.map partTerm))
        (fun s => lift hp (.spreadC s)) (fun s => raise hp (.spreadC s))
        (listCtx hC pre _ Tm.spread (fun _ _ => by simp [refs]) rfl)
        n W heap a hw hh (hctx (fun h => h) (.spread .undef) (by simp [refs])) hs
      intro j hj U hx hu heap' v hh' _ hv hvr
      obtain ⟨ls, vs, rfl, hr, he⟩ := hSs j U heap' _ hh' hv
      have hxW : ∀ {r}, RefOk W r → RefOk U r := fun h =>
        RefOk_mono hx (RefOk_trunc _ h)
      have hvsr : ∀ e ∈ vs, RefsOk U e := hh'.readElems_refs hr
      have hall : RefsOk U (C (pre ++ vs ++ parts.map partTerm)) := by
        refine build (fun r hr => hxW (hfr.1 r hr)) (fun b hb => ?_)
        simp only [List.mem_append] at hb
        rcases hb with (hb | hb) | hb
        · exact fun r hr => hxW (hfr.2 b hb r hr)
        · exact hvsr b hb
        · exact fun r hr => hxW (hrest b (by simp [hb]) r hr)
      have hsp : RefsOk U (C (pre ++ .spread (.arr ls) :: parts.map partTerm)) :=
        hctx hxW (.spread (.arr ls)) (fun r hr => hvr r (by simpa [refs] using hr))
      cases j with
      | zero => exact hsp
      | succ p =>
        have hvs : CallArguments.Values vs := fun e hm => hEv p _ e (he e hm p (by omega))
        refine ⟨hsp, Or.inr ⟨trunc p (Nat.le_succ p) U, heap', C (pre ++ vs ++ parts.map partTerm), WExt_refl _,
          WorldAdm_trunc _ hu, spread hp hr, HeapOk_trunc p U heap' hh', ?_⟩⟩
        have hUV : ∀ i (hi : i ≤ p) (X : WorldT i),
            WExt (trunc i hi (trunc p (Nat.le_succ p) U)) X → WExt (trunc i (by omega) W) X := by
          intro i hi X hy
          apply WExt_trans _ hy
          have := WExt_trunc (show i ≤ p + 1 by omega) hx
          simpa only [trunc_trunc] using this
        have hrest' := ih p _ heap' (pre ++ vs)
          (fun q hm => hS q (by simp [hm])) (WorldAdm_trunc _ hu) (HeapOk_trunc p U heap' hh')
          (by intro x hx'; rcases List.mem_append.mp hx' with hx' | hx'
              · exact hp x hx'
              · exact hvs x hx')
          (by simpa using RefsOk_trunc _ hall)
          (by
            intro q hm i hi X hy hX heap'' hh''
            exact ht q (by simp [hm]) i (by omega) X (hUV i hi X hy) hX heap'' hh'')
          (by
            intro i hi X hy hX heap'' extra hh'' hex hre
            have := hk i (by omega) X (hUV i hi X hy) hX heap'' (vs ++ extra) hh'' (by
              intro e hm
              rcases List.mem_append.mp hm with hm | hm
              · have h0 := he e hm p (by omega)
                exact hE.mono i _ X hy e (hE.down_le p i hi _ e h0)
              · exact hex e hm) (by simpa using hre)
            simpa using this)
        simpa using hrest'

/-- **Actuals after the fixed ones**: the parts in an argument list. -/
theorem spread_parts_safe {E R : Fam} (hE : Adm E) (hEv : ValOnly E) {f r : Tm}
    (hf : isVal f = true) (hrv : isVal r = true) :
    ∀ (parts : List (Option Fam × Tm)) (n : Nat) (W : WorldT n) (heap : Heap) (pre : List Tm),
      (∀ p ∈ parts, ∀ S, p.1 = some S → Adm S ∧ Spreads S E) →
      WorldAdm W → HeapOk n W heap → CallArguments.Values pre →
      RefsOk W (.invoke f r (pre ++ parts.map partTerm)) →
      (∀ p ∈ parts, ∀ j (hj : j ≤ n) U, WExt (trunc j hj W) U → WorldAdm U →
        ∀ heap, HeapOk j U heap → Safe Ξ (p.1.getD E) j U heap p.2) →
      (∀ j (hj : j ≤ n) U, WExt (trunc j hj W) U → WorldAdm U →
        ∀ heap extra, HeapOk j U heap → (∀ e ∈ extra, E j U e) →
          RefsOk U (.invoke f r (pre ++ extra)) → Safe Ξ R j U heap (.invoke f r (pre ++ extra))) →
      Safe Ξ R n W heap (.invoke f r (pre ++ parts.map partTerm)) :=
  parts_safe hE hEv (fun args => .invoke f r args) (fun hp s => call_lift hf hrv hp s)
    (fun hp s => call_raise hf hrv hp s) (fun hp hr => .callSpread hf hrv rfl hp hr)
    (fun args r => by
      simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap, List.flatMap_nil,
        List.append_nil])

/-- **The parts of a spine literal**, evaluated as actuals are. -/
theorem spine_parts_safe {E R : Fam} (hE : Adm E) (hEv : ValOnly E) :
    ∀ (parts : List (Option Fam × Tm)) (n : Nat) (W : WorldT n) (heap : Heap),
      (∀ p ∈ parts, ∀ S, p.1 = some S → Adm S ∧ Spreads S E) →
      WorldAdm W → HeapOk n W heap →
      RefsOk W (.arrLit (parts.map partTerm)) →
      (∀ p ∈ parts, ∀ j (hj : j ≤ n) U, WExt (trunc j hj W) U → WorldAdm U →
        ∀ heap, HeapOk j U heap → Safe Ξ (p.1.getD E) j U heap p.2) →
      (∀ j (hj : j ≤ n) U, WExt (trunc j hj W) U → WorldAdm U →
        ∀ heap extra, HeapOk j U heap → (∀ e ∈ extra, E j U e) →
          RefsOk U (.arrLit extra) → Safe Ξ R j U heap (.arrLit extra)) →
      Safe Ξ R n W heap (.arrLit (parts.map partTerm)) := by
  intro parts n W heap hS hw hh hrf ht hk
  have := parts_safe (R := R) hE hEv Tm.arrLit
    (fun hp s => CallArguments.Step.arrArgs (CallArguments.keep_prefix hp (.head s)))
    (fun hp s => .arrArg (prefix_position hp).1 (prefix_position hp).2 s)
    (fun hp hr => .arrSpread rfl hp hr)
    (fun args r => by simp [refs, refsArgs_eq])
    parts n W heap [] hS hw hh (by simp [CallArguments.Values]) (by simpa using hrf) ht
    (by simpa using hk)
  simpa using this

end Verification.RestCalls
