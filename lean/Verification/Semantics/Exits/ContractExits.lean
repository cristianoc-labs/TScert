module

public import Verification.Semantics.Exits.ExitSummaries
public import Verification.Semantics.Exits.ExitWorlds
public import Verification.Semantics.Exits.FormulaScopes
public import Verification.Semantics.Exits.ExitComposition
public import Verification.Semantics.Exits.ExitConjunction
public import Verification.Semantics.Exits.ExitRenaming
public import Verification.Semantics.Exits.ExitScopes

@[expose] public section

/-! # A signature's contract read per exit

The native-contract condition of a signature (`NativeContract`,
`NativeConstruct`) stated by its specification per completion
(`Exits.exitPostW`, the note's Call on both exits), and the operations on
signatures and readings of a call that the pass draws from it. -/
namespace Verification.CallEffects
open Verification Footprints Parity TolerantFrames HeapObservations

/-- **Safety from an entry at a world and heap, its postconditions changed
to ones agreeing with them at every admissible state the run reaches**
(`SafePostExcV.weaken_admissible` at the entry's indexed state). -/
theorem SafePostExcV.weaken_reached {Ξ T : Fam} {Q Q' : WPost} {R R' : WExcV} {j : Nat} {U : WorldT j} {heap : Heap}
    {t : Tm} (hu : WorldAdm U) (hh : HeapOk j U heap)
    (hq : ∀ (s s' : IndexedHeap) (v : Tm), s.n = j → s.W ≍ U → s.h = heap → Admissible s s' →
      Q s'.n s'.W s'.h v → Q' s'.n s'.W s'.h v)
    (hr : ∀ (s s' : IndexedHeap) (v : Tm), s.n = j → s.W ≍ U → s.h = heap → Admissible s s' →
      R s'.n s'.W s'.h v → R' s'.n s'.W s'.h v)
    (hs : SafePostExcV Ξ T Q R j U heap t) : SafePostExcV Ξ T Q' R' j U heap t := by
  cases j with
  | zero => exact hs
  | succ p =>
    let s : IndexedHeap := ⟨p + 1, U, heap, Nat.succ_pos _, hu, hh⟩
    exact SafePostExcV.weaken_admissible s (fun s' v hadm h => hq s s' v rfl HEq.rfl rfl hadm h)
      (fun s' v hadm h => hr s s' v rfl HEq.rfl rfl hadm h) hs

/-! ## A signature's exit guarantee (schema + optional `EffectSpec`) -/

/-- Whether a signature guarantees `ModuleOwnership.PreservesClosedPublic` on
normal return: non-polymorphic signatures certified (or audited for a native
contract) with `preservesPublic = true`, or an array `push` (`OperationPostF.push`). -/
def Effect.preservesClosedPublic (e : Effect) : Bool :=
  e.poly.isNone && (
    e.preservesPublic ||
    e.schema.normal.ensures.any fun
      | .operation (.push ..) => true
      | _ => false)

/-- A completion's guarantee of a signature `e`: its schema exit postcondition,
on normal return its optional closed `EffectSpec` at the entry world's world
predicates `WorldPreds.ofWorld s.W`, and, where `e.preservesClosedPublic`,
conditional preservation of closed public reachability (`PreservesClosedPublic`). -/
def Effect.exitPost (e : Effect) (c : Completion) (r : Tm) (args : List Tm) (s s' : IndexedHeap)
    (v : Tm) : Prop :=
  e.schema.exitPost c r args s s' v ∧
  (c = .normal → e.specHolds (WorldPreds.ofWorld s.W) r args s.h s'.h) ∧
  (c = .normal → e.preservesClosedPublic = true →
    ModuleOwnership.PreservesClosedPublic s.W s.h r args s'.W s'.h v) ∧
  (c = .normal → e.publicResult = true →
    ModuleOwnership.PublicValue s'.W s'.h v)

/-- The exit-world-independent (heap-only) part of `Effect.exitPost`: the schema
exit postcondition and optional closed `EffectSpec` (omitting `PreservesClosedPublic`,
which mentions the exit world `s'.W`). -/
def Effect.exitPostHeapOnly (e : Effect) (c : Completion) (r : Tm) (args : List Tm) (s s' : IndexedHeap)
    (v : Tm) : Prop :=
  e.schema.exitPost c r args s s' v ∧
  (c = .normal → e.specHolds (WorldPreds.ofWorld s.W) r args s.h s'.h)

/-- A signature's completion guarantee at worlds and heaps. -/
def Effect.exitPostW (e : Effect) (c : Completion) (r : Tm) (args : List Tm) {j : Nat} (U : WorldT j)
    (before : Heap) : ExitPostW :=
  fun k V after v => ∀ (hj : 0 < j) (hu : WorldAdm U) (hh : HeapOk j U before) (hk : 0 < k) (hv : WorldAdm V)
    (hh' : HeapOk k V after), e.exitPost c r args ⟨j, U, before, hj, hu, hh⟩ ⟨k, V, after, hk, hv, hh'⟩ v

/-- The exit-world-independent part of `Effect.exitPostW`. -/
def Effect.exitPostHeapOnlyW (e : Effect) (c : Completion) (r : Tm) (args : List Tm) {j : Nat} (U : WorldT j)
    (before : Heap) : ExitPostW :=
  fun k V after v => ∀ (hj : 0 < j) (hu : WorldAdm U) (hh : HeapOk j U before) (hk : 0 < k) (hv : WorldAdm V)
    (hh' : HeapOk k V after), e.exitPostHeapOnly c r args ⟨j, U, before, hj, hu, hh⟩ ⟨k, V, after, hk, hv, hh'⟩ v

theorem Effect.exitPostW_iff (e : Effect) (c : Completion) (r : Tm) (args : List Tm)
    (s s' : IndexedHeap) (v : Tm) :
    e.exitPostW c r args s.W s.h s'.n s'.W s'.h v ↔ e.exitPost c r args s s' v :=
  ⟨fun h => h s.pos s.adm s.ok s'.pos s'.adm s'.ok, fun h _ _ _ _ _ _ => h⟩

theorem Effect.exitPostHeapOnlyW_iff (e : Effect) (c : Completion) (r : Tm) (args : List Tm)
    (s s' : IndexedHeap) (v : Tm) :
    e.exitPostHeapOnlyW c r args s.W s.h s'.n s'.W s'.h v ↔ e.exitPostHeapOnly c r args s s' v :=
  ⟨fun h => h s.pos s.adm s.ok s'.pos s'.adm s'.ok, fun h _ _ _ _ _ _ => h⟩

theorem Effect.exitPostW_to_heapOnly {e : Effect} {c : Completion} {r : Tm} {args : List Tm}
    {j : Nat} {U : WorldT j} {before : Heap} {k : Nat} {V : WorldT k} {after : Heap} {v : Tm}
    (h : e.exitPostW c r args U before k V after v) :
    e.exitPostHeapOnlyW c r args U before k V after v :=
  fun hj hu hh hk hv hh' =>
    let hp := h hj hu hh hk hv hh'
    ⟨hp.1, hp.2.1⟩

theorem Effect.exitPostW_schema {e : Effect} {c : Completion} {r : Tm} {args : List Tm}
    {j : Nat} {U : WorldT j} {before : Heap} {k : Nat} {V : WorldT k} {after : Heap} {v : Tm}
    (h : e.exitPostW c r args U before k V after v) :
    e.schema.exitPostW c r args U before k V after v :=
  fun hj hu hh hk hv hh' => (h hj hu hh hk hv hh').1

theorem Effect.exitPostW_of_spec_none {e : Effect} (hsp : e.spec = none) (hpcp : e.preservesClosedPublic = false)
    (hpr : e.publicResult = false := by rfl)
    {c : Completion} {r : Tm} {args : List Tm} {j : Nat} {U : WorldT j} {before : Heap}
    {k : Nat} {V : WorldT k} {after : Heap} {v : Tm} (h : e.schema.exitPostW c r args U before k V after v) :
    e.exitPostW c r args U before k V after v :=
  fun hj hu hh hk hv hh' =>
    ⟨h hj hu hh hk hv hh',
     fun _ => Effect.specHolds_none hsp (WorldPreds.ofWorld U) r args before after,
     (fun _ hc => by rw [hpcp] at hc; cases hc),
     fun _ hr => by rw [hpr] at hr; cases hr⟩

theorem Effect.exitPostW_exceptional_iff (e : Effect) (r : Tm) (args : List Tm)
    {j : Nat} (U : WorldT j) (before : Heap) {k : Nat} (V : WorldT k) (after : Heap) (v : Tm) :
    e.exitPostW .exceptional r args U before k V after v ↔
      e.schema.exitPostW .exceptional r args U before k V after v :=
  ⟨Effect.exitPostW_schema, fun h hj hu hh hk hv hh' =>
    ⟨h hj hu hh hk hv hh', (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩⟩

theorem Effect.exitPostHeapOnlyW_independent {e : Effect} {c : Completion}
    (h : (e.schema.get c).exitHeapOnly = true) (r : Tm) (args : List Tm) (s : IndexedHeap) :
    IndependentFrom s (e.exitPostHeapOnlyW c r args s.W s.h) := by
  intro u v hu hv hn heq z
  rw [Effect.exitPostHeapOnlyW_iff, Effect.exitPostHeapOnlyW_iff]
  have hsch := Exits.independent h r args s u v hu hv hn heq z
  rw [Exits.exitPostW_iff, Exits.exitPostW_iff] at hsch
  exact and_congr hsch (by rw [heq])

def Effect.heapPost (e : Effect) (wp : WorldPreds) (c : Completion) (r : Tm) (args : List Tm)
    (before after : Heap) (v : Tm) : Prop :=
  ∃ s s' : IndexedHeap, s.h = before ∧ s'.h = after ∧
    (∀ l, l < before.length → isConfined s.W l = wp.modLoc l ∧ isFieldLoc s.W l = wp.fieldLoc l) ∧ e.exitPost c r args s s' v

def Effect.fromEntry (e : Effect) (c : Completion) (r : Tm) (args : List Tm)
    (P : IndexedHeap → Prop) : ExitPostW :=
  fun k V after v => ∃ s, P s ∧ e.exitPostW c r args s.W s.h k V after v

abbrev Effect.heldPost (e : Effect) (r : Tm) (args : List Tm) {n : Nat} (W : WorldT n) (h : Heap) : WPost :=
  e.fromEntry .normal r args (HeldEntry W h)

abbrev Effect.heldExc (e : Effect) (r : Tm) (args : List Tm) {n : Nat} (W : WorldT n) (h : Heap) : WExcV :=
  fun k V after v => e.fromEntry .exceptional r args (HeldEntry W h) k V after v ∨ after = h

def Effect.callExit (e : Effect) (c : Completion)
    (E : (n : Nat) → WorldT n → Heap → Tm → Tm → List Tm → Prop) {n : Nat} (W : WorldT n) (h : Heap)
    (t : Tm) : ExitPostW :=
  fun k V after v => ∃ (m : Nat) (U : WorldT (m + 1)) (h' : Heap) (f r : Tm) (vs : List Tm),
    EvalReached W h t U h' (.invoke f r vs) ∧ WorldAdm U ∧ HeapOk (m + 1) U h' ∧ 0 < m ∧
      E (m + 1) U h' f r vs ∧ e.exitPostW c r vs (trunc m (Nat.le_succ m) U) h' k V after v

theorem Effect.call_site_exits {Ξ T : Fam} {e : Effect} {R : WExcV}
    {E : (n : Nat) → WorldT n → Heap → Tm → Tm → List Tm → Prop}
    (hval : ∀ m U h f r vs, E m U h f r vs → isVal f = true ∧ isVal r = true ∧ CallArguments.Values vs)
    (hinvoke : ∀ m (U : WorldT (m + 1)) h f r vs, E (m + 1) U h f r vs →
      SafePostExcV Ξ T (e.exitPostW .normal r vs (trunc m (Nat.le_succ m) U) h)
        (e.exitPostW .exceptional r vs (trunc m (Nat.le_succ m) U) h) (m + 1) U h (.invoke f r vs)) :
    ∀ {n W h t}, WorldAdm W → HeapOk n W h → EvalCallSafe Ξ E R n W h t →
      SafePostExcV Ξ T (e.callExit .normal E W h t)
        (fun k V a v => R k V a v ∨ e.callExit .exceptional E W h t k V a v) n W h t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ he; exact he
  | succ n ih =>
    intro W h t hw hh he
    obtain ⟨hrf, he⟩ := he
    rcases he with (hinv | hraise) | hstep
    · obtain ⟨f, r, vs, rfl, hE⟩ := hinv
      obtain ⟨hf, hr, hv⟩ := hval _ _ _ _ _ _ hE
      obtain ⟨hnv, hnr⟩ := invoke_values_inert hf hr hv
      have hreach : EvalReached W h (.invoke f r vs) W h (.invoke f r vs) := ⟨WorldReach.refl W, 0, .refl⟩
      exact SafePostExcV.weaken_inert hnv hnr
        (fun hn _ _ _ _ hp => ⟨n, W, h, f, r, vs, hreach, hw, hh, hn, hE, hp⟩)
        (fun hn _ _ _ _ hp => .inr ⟨n, W, h, f, r, vs, hreach, hw, hh, hn, hE, hp⟩) (hinvoke n W h f r vs hE)
    · obtain ⟨v, hra, hsc, hξ, hR⟩ := hraise
      exact ⟨hrf, .inl (.inr ⟨v, hra, hsc, hξ, .inl hR⟩)⟩
    · obtain ⟨U, h', t', hx, hu, st, hh', he⟩ := hstep
      have hxU : WorldReach W U := ⟨Nat.le_succ n, hx⟩
      have back : ∀ c k V a v, e.callExit c E U h' t' k V a v → e.callExit c E W h t k V a v := by
        rintro c k V a v ⟨m, U', h'', f, r, vs, ⟨hreach, j, hsteps⟩, hrest⟩
        exact ⟨m, U', h'', f, r, vs, ⟨hxU.trans hreach, j + 1, .next st hsteps⟩, hrest⟩
      exact ⟨hrf, .inr ⟨U, h', t', hx, hu, st, hh', SafePostExcV.weaken (back .normal)
        (fun k V a v hp => hp.imp_right (back .exceptional k V a v)) (ih hu hh' he)⟩⟩

theorem Effect.callExit_held {e₁ e₂ : Effect} {c : Completion}
    {E : (n : Nat) → WorldT n → Heap → Tm → Tm → List Tm → Prop} {n : Nat} {W : WorldT n} {h : Heap} {t : Tm}
    {r' : Tm} {other : List Tm} (hE : ∀ m U h' f r vs, E m U h' f r vs → h' = h)
    (hxy : ∀ m U f r vs, E m U h f r vs → ∀ s s' v, e₁.exitPost c r vs s s' v → e₂.exitPost c r' other s s' v)
    {k : Nat} {V : WorldT k} {after : Heap} {v : Tm} (hp : e₁.callExit c E W h t k V after v) :
    e₂.fromEntry c r' other (HeldEntry W h) k V after v := by
  obtain ⟨m, U, h', f, r, vs, hreach, hu, hh, hm, hEm, hx⟩ := hp
  obtain rfl := hE _ _ _ _ _ _ hEm
  refine ⟨⟨m, trunc m (Nat.le_succ m) U, h', hm, WorldAdm_trunc _ hu, HeapOk_trunc m U h' hh⟩,
    ⟨rfl, hreach.1.trans ⟨Nat.le_succ m, WExt_refl _⟩⟩,
    fun h1 h2 h3 h4 h5 h6 => hxy _ _ _ _ _ hEm _ _ _ (hx h1 h2 h3 h4 h5 h6)⟩

theorem SafePostExcV.effect_fromEntry_of_exact {Ξ T : Fam} {e : Effect} {r : Tm} {vs : List Tm} {n : Nat}
    {W : WorldT (n + 1)} {h : Heap} {t : Tm} (hw : WorldAdm W) (hh : HeapOk (n + 1) W h)
    (hnv : isVal t = false) (hnr : ∀ u, ¬ Raises t u)
    (hs : SafePostExcV Ξ T (e.exitPostW .normal r vs (trunc n (Nat.le_succ n) W) h)
      (e.exitPostW .exceptional r vs (trunc n (Nat.le_succ n) W) h) (n + 1) W h t) :
    SafePostExcV Ξ T (e.fromEntry .normal r vs (HeldEntry W h))
      (e.fromEntry .exceptional r vs (HeldEntry W h)) (n + 1) W h t :=
  let s (hn : 0 < n) : IndexedHeap := ⟨n, trunc n (Nat.le_succ n) W, h, hn, WorldAdm_trunc _ hw, HeapOk_trunc n W h hh⟩
  have hs0 (hn : 0 < n) : HeldEntry W h (s hn) := ⟨rfl, Nat.le_succ _, WExt_refl _⟩
  SafePostExcV.weaken_inert hnv hnr (fun hn _ _ _ _ hp => ⟨s hn, hs0 hn, hp⟩) (fun hn _ _ _ _ hp => ⟨s hn, hs0 hn, hp⟩) hs

theorem SafePostExcV.effect_heldPosts {Ξ T : Fam} {e : Effect} {r : Tm} {args : List Tm} {n : Nat}
    {W : WorldT n} {h : Heap} {t : Tm} (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : SafePostExcV Ξ T (e.heldPost r args W h) (e.heldExc r args W h) n W h t) :
    SafePostExc Ξ T (e.heapPost (WorldPreds.ofWorld W) .normal r args h)
      (fun h' => (∃ v, e.heapPost (WorldPreds.ofWorld W) .exceptional r args h h' v) ∨ h' = h) n W h t := by
  cases n with
  | zero => exact hs
  | succ n =>
    have hwp : ∀ s : IndexedHeap, HeldEntry W h s → ∀ l, l < h.length →
        isConfined s.W l = isConfined W l ∧ isFieldLoc s.W l = isFieldLoc W l := by
      rintro s ⟨-, hle, hx⟩ l hlt
      have hlenW : (entries W).length = h.length := by
        have := hh.1.1; simp only [toList, List.length_map] at this; exact this.symm
      obtain ⟨r0, hr0⟩ := roleAt_some (show l < (entries W).length by omega)
      have hr1 : roleAt s.W l = some r0 := WExt_roleAt hx (by simpa [roleAt_trunc] using hr0)
      simp [isConfined, isFieldLoc, hr0, hr1]
    refine SafePostExcV.erase_reached ⟨n + 1, W, h, Nat.succ_pos _, hw, hh⟩ ?_ ?_ hs
    · rintro s' v - ⟨s, hheld, hp⟩
      exact ⟨s, s', hheld.1, rfl, hwp s hheld, hp s.pos s.adm s.ok s'.pos s'.adm s'.ok⟩
    · rintro s' v - (⟨s, hheld, hp⟩ | heq)
      · exact .inl ⟨v, s, s', hheld.1, rfl, hwp s hheld, hp s.pos s.adm s.ok s'.pos s'.adm s'.ok⟩
      · exact .inr heq

/-- **Invocation at a callable's exits** (the note's Call at the evaluated
actuals): a callee meeting the native-contract condition at an exit
specification, invoked at values meeting its input contract one step below,
is safe at the specification's exits from the invocation's entry: its world
truncated by the invocation's step, and its heap (`NativeContract.safe`). -/
theorem invoke_exits_exact {Ξ : Fam} {Acc : ArgFam} {Rc : Fam} {req : Tm → List Tm → Heap → Prop}
    {Rf : Tm → List Tm → Fam} {e : Effect} {n : Nat} {W : WorldT (n + 1)} {f : Val}
    (hc : NativeContract Ξ Acc Rc req Rf (fun r vs _ U h => e.exitPostW .normal r vs U h)
      (fun r vs _ U h => e.exitPostW .exceptional r vs U h) (n + 1) W f)
    (hw : WorldAdm W) {h : Heap} (hh : HeapOk (n + 1) W h) {r : Tm} (hrv : isVal r = true)
    (hr : Rc n (trunc n (Nat.le_succ n) W) r) {vs : List Tm} (hv : CallArguments.Values vs)
    (ha : Acc n (trunc n (Nat.le_succ n) W) vs) (hq : req r vs h) (href : RefsOk W (.invoke f r vs)) :
    SafePostExcV Ξ (Rf r vs) (e.exitPostW .normal r vs (trunc n (Nat.le_succ n) W) h)
      (e.exitPostW .exceptional r vs (trunc n (Nat.le_succ n) W) h) (n + 1) W h (.invoke f r vs) := by
  obtain ⟨hfr, hrr, har⟩ := RefsOk_invoke.mp href
  obtain ⟨result, hi, hs⟩ := hc n (Nat.lt_succ_self n) _ (WExt_refl _) (WorldAdm_trunc _ hw) h
    (HeapOk_trunc n W h hh) (RefsOk_trunc _ hfr) r hrv hr (RefsOk_trunc _ hrr) vs hv
    (fun a hm => RefsOk_trunc _ (har a hm)) ha hq
  exact ⟨href, .inr ⟨_, h, result, WExt_refl _, WorldAdm_trunc _ hw, hi.step h, HeapOk_trunc n W h hh, hs⟩⟩

/-- **Invocation at a callable's exits from a held entry**: the exact
entry (`invoke_exits_exact`) is held from the invocation's (`HeldEntry`;
`SafePostExcV.effect_fromEntry_of_exact`). -/
theorem invoke_exits {Ξ : Fam} {Acc : ArgFam} {Rc : Fam} {req : Tm → List Tm → Heap → Prop}
    {Rf : Tm → List Tm → Fam} {e : Effect} {n : Nat} {W : WorldT (n + 1)} {f : Val}
    (hc : NativeContract Ξ Acc Rc req Rf (fun r vs _ U h => e.exitPostW .normal r vs U h)
      (fun r vs _ U h => e.exitPostW .exceptional r vs U h) (n + 1) W f)
    (hw : WorldAdm W) {h : Heap} (hh : HeapOk (n + 1) W h) {r : Tm} (hrv : isVal r = true)
    (hr : Rc n (trunc n (Nat.le_succ n) W) r) {vs : List Tm} (hv : CallArguments.Values vs)
    (ha : Acc n (trunc n (Nat.le_succ n) W) vs) (hq : req r vs h) (href : RefsOk W (.invoke f r vs)) :
    SafePostExcV Ξ (Rf r vs) (e.fromEntry .normal r vs (HeldEntry W h))
      (e.fromEntry .exceptional r vs (HeldEntry W h)) (n + 1) W h (.invoke f r vs) := by
  obtain ⟨hfr, hrr, har⟩ := RefsOk_invoke.mp href
  obtain ⟨_, hi, -⟩ := hc n (Nat.lt_succ_self n) _ (WExt_refl _) (WorldAdm_trunc _ hw) h
    (HeapOk_trunc n W h hh) (RefsOk_trunc _ hfr) r hrv hr (RefsOk_trunc _ hrr) vs hv
    (fun a hm => RefsOk_trunc _ (har a hm)) ha hq
  obtain ⟨hnv, hnr⟩ := Step.inert (hi.step h)
  exact SafePostExcV.effect_fromEntry_of_exact hw hh hnv hnr (invoke_exits_exact hc hw hh hrv hr hv ha hq href)

/-- **The scope of a signature at code of arity `n`**: what it states of
the call's values at entry (`Effect.entryBelow`), its schema
(`Exits.belowRow`), and its closed `EffectSpec` (`Effect.specBelow`) are about
the receiver and the first `n` parameters, the ones code of arity `n` binds.
Whether a body establishes what the schema states is body certification's
decision (`ProgramTyping.codeObligations`). -/
def Effect.belowRow (n : Nat) (e : Effect) : Bool :=
  e.entryBelow n && e.schema.belowRow n && e.specBelow n && e.polyBelow n

theorem Effect.belowRow_entry {e : Effect} {n : Nat} (h : e.belowRow n = true) : e.entryBelow n = true := by
  simp only [Effect.belowRow, Bool.and_eq_true] at h; exact h.1.1.1

/-- **A signature scoped at arity `n` has a schema scoped there**. -/
theorem Effect.schema_belowRow {e : Effect} {n : Nat} (h : e.belowRow n = true) : e.schema.belowRow n = true := by
  simp only [Effect.belowRow, Bool.and_eq_true] at h; exact h.1.1.2

theorem Effect.belowRow_spec {e : Effect} {n : Nat} (h : e.belowRow n = true) : e.specBelow n = true := by
  simp only [Effect.belowRow, Bool.and_eq_true] at h; exact h.1.2

theorem Effect.belowRow_poly {e : Effect} {n : Nat} (h : e.belowRow n = true) : e.polyBelow n = true := by
  simp only [Effect.belowRow, Bool.and_eq_true] at h; exact h.2

/-- **A signature's summary at its code's arity reads its own positions**
(`Exits.belowRow`): at arity `n` the summary is the schema at the code's
instantiation, its frames reading call positions up to `n`, its
postconditions entry positions up to `n` and exit positions up to `n + 1`. -/
theorem Effect.summary_scoped {e : Effect} {n : Nat} (h : e.belowRow n = true) (c : Completion) :
    effectScoped (n + 1) ((e.summary n).get c).frame = true ∧
      ((e.summary n).get c).ensures.all (FormulaF.scoped AssertionArena.empty ⟨n + 1, n + 2⟩) = true := by
  have hb := Effect.schema_belowRow h
  simp only [Exits.belowRow, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨-, hslots⟩, hn⟩, hx⟩ := hb
  have hι : e.schema.callInstantiation n = arityInstantiation n := by
    simp only [Exits.callInstantiation, arityInstantiation, Nat.max_eq_left hslots]
  have hq : (e.schema.get c).belowRow n = true := by cases c <;> assumption
  simp only [ExitSchema.belowRow, Bool.and_eq_true] at hq
  rw [Effect.summary, Exits.atArity, Exits.get_map, hι]
  exact ⟨hq.1.1, by simpa only [ExitSchema.instantiate, List.all_map, Function.comp_def] using hq.2⟩

/-- **A postcondition fact of a signature scoped at arity `n`** reads the
result, the receiver and the first `n` parameters at exit and the receiver
and the first `n` parameters at entry (`Effect.summary_scoped`, the fact as
the normal exit's postcondition). -/
theorem Effect.belowRow_ensures {e : Effect} {n : Nat} (h : e.belowRow n = true) {F : HeapKnowledge.IndexFact}
    (hF : F ∈ e.schema.normal.facts) : (∀ s ∈ F.slots, s ≤ n + 1) ∧ ∀ s ∈ F.entrySlots, s ≤ n := by
  have hs := (Effect.summary_scoped h .normal).2
  have hm : (FormulaF.operation (.fact .after 0 F) : Formula) ∈ ((e.summary n).get .normal).ensures := by
    exact List.mem_map_of_mem (f := instantiateFormula (e.schema.callInstantiation n)) (ExitSchema.mem_facts.mp hF)
  have := List.all_eq_true.mp hs _ hm
  simp only [FormulaF.scoped, OperationPostF.scoped, Scope.count, Nat.add_zero, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at this
  exact ⟨fun s hs' => by have := of_decide_eq_true (this.1 s hs'); omega,
    fun s hs' => by have := this.2 s hs'; omega⟩

/-- **A guarantee about the receiver and the first `n` parameters holds at
every call extending the call of its first `m ≥ n` actuals**
(`Effect.belowRow`): its schema and optional `EffectSpec` are scoped there. -/
theorem Effect.exitPost_take {e : Effect} {n m : Nat} (hb : e.belowRow n = true) (hm : n ≤ m) {c : Completion}
    {r : Tm} {args : List Tm} {s s' : IndexedHeap} {v : Tm} (hp : e.exitPost c r (args.take m) s s' v) :
    e.exitPost c r args s s' v := by
  refine ⟨(Exits.exitPost_take (Effect.schema_belowRow hb) hm).mp hp.1, fun hc sp hsp => ?_, fun hc hpcp Cl hCl hr ha => ?_, hp.2.2.2⟩
  · have hsb : sp.belowRow n = true := by
      have := Effect.belowRow_spec hb
      simp [Effect.specBelow, hsp] at this
      exact this
    exact EffectSpec.holds_congr hsb (fun x hxn => (callEnv_take (by omega) r args).symm) (hp.2.1 hc sp hsp)
  · exact hp.2.2.1 hc hpcp Cl hCl hr (fun a ham => ha a (List.mem_of_mem_take ham))

/-- **Safety at a signature's exits at the first `m` actuals is safety at
its exits at every call extending them**, the signature about its receiver
and its first `n ≤ m` parameters (`Effect.exitPost_take`). -/
theorem Effect.safe_exits_take {Ξ T : Fam} {e : Effect} {n m : Nat} (hb : e.belowRow n = true) (hm : n ≤ m)
    {r : Tm} {args : List Tm} {j : Nat} {U : WorldT j} {heap : Heap} {t : Tm} (hu : WorldAdm U)
    (hh : HeapOk j U heap)
    (hs : SafePostExcV Ξ T (e.exitPostW .normal r (args.take m) U heap)
      (e.exitPostW .exceptional r (args.take m) U heap) j U heap t) :
    SafePostExcV Ξ T (e.exitPostW .normal r args U heap) (e.exitPostW .exceptional r args U heap)
      j U heap t := by
  refine SafePostExcV.weaken_reached hu hh ?_ ?_ hs <;>
    rintro s s' val rfl hW rfl - hp <;> cases eq_of_heq hW <;>
    exact (Effect.exitPostW_iff _ _ _ _ s s' val).mpr
      (Effect.exitPost_take hb hm ((Effect.exitPostW_iff _ _ _ _ s s' val).mp hp))

/-- Filter out closed-public-implying operation postconditions (`freshRegion`,
`freshObject`, `push`) when dropping saved receiver/arguments in `.bind`,
because the saved values are not constrained by the bound call's `ClosedPublic`. -/
def dropClosedPublicOps (q : ExitSchema) : ExitSchema :=
  { q with ensures := q.ensures.filter fun
      | .operation (.freshRegion _) | .operation (.freshObject _) | .operation (.push ..) => false
      | _ => true }

/-- **Binding `n` actuals** (the note, rule Call at a bound function, then
consequence): the bound signature's exits are the signature's weakened at
the bound call (`Exits.dropWeak`), with closed-public-implying ops and `spec`
dropped since saved arguments are outside the bound call's `ClosedPublic`. -/
def Effect.drop (n : Nat) (e : Effect) : Effect :=
  let x := e.exits.dropWeak n
  ⟨⟨dropClosedPublicOps x.normal, x.exceptional⟩, e.promise.map (TypePromise.drop n), e.requires, e.pre, none, none, false, false⟩

theorem Effect.drop_preservesClosedPublic (n : Nat) (e : Effect) :
    (e.drop n).preservesClosedPublic = false := by
  simp only [Effect.drop, Effect.preservesClosedPublic, Effect.schema, Option.isNone_none,
    Bool.true_and, Bool.false_or, List.any_eq_false]
  intro F hF
  simp only [dropClosedPublicOps, List.mem_filter] at hF
  cases F with
  | operation p => cases p <;> simp_all
  | _ => simp

private theorem canonical_dropClosedPublicOps (q : ExitSchema)
    (h : q.canonicalTransports = true) : (dropClosedPublicOps q).canonicalTransports = true := by
  simp only [ExitSchema.canonicalTransports, dropClosedPublicOps, List.all_eq_true, List.mem_filter] at h ⊢
  intro F ⟨hF, _⟩; exact h F hF

private theorem slots_dropClosedPublicOps (q : ExitSchema) :
    (dropClosedPublicOps q).slots ≤ q.slots := by
  simp only [ExitSchema.slots, dropClosedPublicOps]
  have hle : ∀ (xs : List FormulaSchema) (p : FormulaSchema → Bool) (acc : Nat),
      (xs.filter p).foldr (fun F m => max F.slots m) acc ≤ xs.foldr (fun F m => max F.slots m) acc := by
    intro xs p acc
    induction xs with
    | nil => exact Nat.le_refl _
    | cons a as ih =>
      simp only [List.filter_cons, List.foldr_cons]
      split
      · simp only [List.foldr_cons]; omega
      · omega
  exact hle q.ensures _ 0

/-- **Binding is consequence on both exits** (`Exits.exitPost_dropWeak`):
a signature's exits at the longer call, the saved receiver and actuals in
front, give the bound signature's exits at the bound call. -/
theorem Effect.drop_exits {e : Effect} {pre args : List Tm} {c : Completion} {r r₀ : Tm}
    {s s' : IndexedHeap} {v : Tm} (hr : RootsOk s.W (callEnv r₀ (pre ++ args)))
    (h : e.exitPost c r₀ (pre ++ args) s s' v) :
    (e.drop pre.length).exitPost c r args s s' v := by
  refine ⟨?_, (fun _ _ hsp => by simp [Effect.drop] at hsp),
    (fun _ hpcp => by rw [Effect.drop_preservesClosedPublic] at hpcp; cases hpcp),
    fun _ hpr => by simp [Effect.drop] at hpr⟩
  have hd := Exits.exitPost_dropWeak (r := r) rfl hr h.1
  let x := e.exits.dropWeak pre.length
  let y : Exits ExitSchema := ⟨dropClosedPublicOps x.normal, x.exceptional⟩
  have hcx : x.canonicalTransports = true := by
    simp only [x, Exits.canonicalTransports, Exits.dropWeak, Exits.map, canonical_dropWeak, Bool.and_self]
  have hcy : y.canonicalTransports = true := by
    simp only [Exits.canonicalTransports, Bool.and_eq_true] at hcx ⊢
    exact ⟨canonical_dropClosedPublicOps _ hcx.1, hcx.2⟩
  have hsl : y.slots ≤ x.slots := by
    simp only [Exits.slots, y]
    have := slots_dropClosedPublicOps x.normal; omega
  let N := max (args.length + 1) x.slots
  have hdN := (instantiate_completion hcx (c := c) (r := r) (v := v) (m := s.h.length) (s := s) (s' := s')
    (N := N) (Nat.le_refl _)).mpr hd
  show y.exitPost c r args s s' v
  unfold Exits.exitPost
  rw [← instantiate_completion hcy (N := N) (by omega)]
  cases c with
  | exceptional => exact hdN
  | normal =>
    obtain ⟨hfr, hens⟩ := hdN
    refine ⟨hfr, fun F hF => ?_⟩
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
    simp only [y, Exits.get, dropClosedPublicOps, List.mem_filter] at hG
    exact hens _ (List.mem_map_of_mem hG.1)

/-- **A bound signature's exits reference no arena node**: a substituted
postcondition never does (`renameFormula`). -/
theorem Effect.drop_arenaFree (n : Nat) (e : Effect) (c : Completion) : ((e.drop n).schema.get c).arenaFree = true := by
  have ha := Exits.dropWeak_arenaFree n e.exits c
  cases c with
  | exceptional => exact ha
  | normal =>
    simp only [Effect.drop, Effect.schema, Exits.get, ExitSchema.arenaFree, dropClosedPublicOps,
      List.all_eq_true, List.mem_filter] at ha ⊢
    intro F ⟨hF, _⟩
    exact ha F hF

theorem Effect.promised_drop {e : Effect} {pre args : List Tm} (h : e.keeps pre.length = true) :
    (e.drop pre.length).promised args = e.promised (pre ++ args) := by
  rcases e with ⟨x, _ | (p | p), rq, pr, sp, po⟩ <;>
    simp only [Effect.keeps, Effect.drop, Effect.promised, TypePromise.drop, TypePromise.param,
      Option.map, Bool.and_eq_true] at h ⊢
  all_goals
    have h' : pre.length ≤ p := of_decide_eq_true h.2
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h']

theorem Effect.result_drop (e : Effect) (n : Nat) (R : Fam) (a : Tm) :
    (e.drop n).result R a = e.result R a := by
  rcases e with ⟨x, _ | (_ | _), rq, pr, sp, po⟩ <;> rfl

/-! ## A call read at heaps -/

/-- **A call's normal completion read at heaps** (the note's Call, at the
evaluated actuals): the normal exit of the signature's schema (and optional
closed `EffectSpec`) at the receiver and the actuals followed by the `undefined`
of the positions a construction omits, the receiver then owning no spine, at
some indexed states with these heaps (`Effect.heapPost`). Each consequence a pass
decision reads is derived from the exit's frame, closed `EffectSpec`, or one of
its postconditions (`Effect.callPost_within`, `Effect.callPost_spec`,
`Effect.callPost_fresh`, `Effect.callPost_freshObject`,
`Effect.callPost_elements`, `Effect.callPost_ensures`,
`Effect.callPost_spineGrows`, `Effect.callPost_appends`,
`Effect.callPost_viewGrowth`, `Effect.callPost_exactWrite`). -/
def Effect.callPost (e : Effect) (wp : WorldPreds) (r : Tm) (args : List Tm) (before : Heap) : Post :=
  fun after v => ∃ pad : List Tm, (∀ a ∈ pad, a = .undef) ∧ (pad = [] ∨ Footprints.spineOf r = none) ∧
    e.heapPost wp .normal r (args ++ pad) before after v

/-- **The receiver's extension as a frame**: what a normal return of the
note's Push may change, `{x.spine: extend}`, within its `{x.spine: grow}`,
the receiver at position `0`, its spine the location of its `[]` slot
(`Effect.callPost_receiverExtendFrame`). -/
def receiverExtendFrame : Footprint := [(.field 0 arraySpineKey, .extend)]

/-- **A call's throw read at heaps**: the exceptional exit at the actuals
followed by the omitted positions' `undefined`, read at heaps, or a throw of
the call's evaluation, which leaves the heap. -/
def Effect.callExc (e : Effect) (r : Tm) (args : List Tm) (before : Heap) : Heap → Prop :=
  fun after => (∃ (pad : List Tm) (v : Tm) (wp : WorldPreds), (∀ a ∈ pad, a = .undef) ∧
    e.heapPost wp .exceptional r (args ++ pad) before after v) ∨ after = before

section CallPost
variable {e : Effect} {wp : WorldPreds} {r : Tm} {args : List Tm} {before after : Heap} {v : Tm}

/-- **Every postcondition of the normal exit holds**, instantiated at the
evaluated actuals followed by the omitted positions' `undefined`, at indexed
states with the call's heaps. -/
theorem Effect.callPost_holds (hp : e.callPost wp r args before after v) :
    ∃ pad : List Tm, (∀ a ∈ pad, a = .undef) ∧ (pad = [] ∨ Footprints.spineOf r = none) ∧
      ∃ s s' : IndexedHeap, s.h = before ∧ s'.h = after ∧ Admissible s s' ∧
        ∀ F ∈ e.schema.normal.ensures, Parity.Holds AssertionArena.empty
          (callState r (args ++ pad) v before.length s s')
          (instantiateFormula (e.schema.callInstantiation (args ++ pad).length) F) := by
  obtain ⟨pad, hpad, hrecv, s, s', rfl, rfl, -, hx, -⟩ := hp
  exact ⟨pad, hpad, hrecv, s, s', rfl, rfl, Exits.exitPost_admissible hx, Exits.exitPost_ensures hx⟩

/-- **The frame**: the call's heaps meet the normal exit's frame. -/
theorem Effect.callPost_within (hp : e.callPost wp r args before after v) : e.within r args before after := by
  obtain ⟨pad, hpad, -, s, s', rfl, rfl, -, hx, -⟩ := hp
  have hf := Exits.exitPost_frame hx
  change Post e.schema.normal.frame (callEnv r (args ++ pad)) s.h s'.h at hf
  rwa [callEnv_pad r args hpad] at hf

/-- **The optional closed `EffectSpec`**: where the signature carries `spec = some sp`,
the call's heaps meet `sp.Holds wp` at the call's positions. -/
theorem Effect.callPost_spec {sp : EffectSpec} (hsp : e.spec = some sp)
    (hp : e.callPost wp r args before after v) : sp.Holds wp (callEnv r args) before after := by
  obtain ⟨pad, hpad, -, s, s', rfl, rfl, hwp, -, hspec, -⟩ := hp
  have h := (EffectSpec.holds_wp_congr hwp).mp (hspec rfl sp hsp)
  rwa [callEnv_pad r args hpad] at h

/-- **A fresh result spine**, where the normal exit states one
(`ExitSchema.freshResult`). -/
theorem Effect.callPost_fresh (hf : e.schema.normal.freshResult = true) (hp : e.callPost wp r args before after v) :
    Footprints.FreshAt before.length v := by
  obtain ⟨pad, -, -, s, s', rfl, -, -, hH⟩ := Effect.callPost_holds hp
  exact hH (.operation (.freshSpine 0)) (by simpa [ExitSchema.freshResult] using hf)

/-- **A fresh result object**, where the normal exit states one
(`ExitSchema.freshObjectResult`). -/
theorem Effect.callPost_freshObject (hf : e.schema.normal.freshObjectResult = true)
    (hp : e.callPost wp r args before after v) : Footprints.FreshObjectAt before.length v := by
  obtain ⟨pad, -, -, s, s', rfl, -, -, hH⟩ := Effect.callPost_holds hp
  exact hH (.operation (.freshObject 0)) (by simpa [ExitSchema.freshObjectResult] using hf)

/-- **A fresh result array region** (spine and element cells), where the normal
exit states one (`ExitSchema.freshRegionResult`). -/
theorem Effect.callPost_freshRegion (hf : e.schema.normal.freshRegionResult = true)
    (hp : e.callPost wp r args before after v) : Footprints.FreshRegionAt before.length after v := by
  obtain ⟨pad, -, -, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  exact hH (.operation (.freshRegion 0)) (by simpa [ExitSchema.freshRegionResult] using hf)

/-- **A fresh result view buffer**, where the normal exit states one
(`ExitSchema.freshBufferResult`). -/
theorem Effect.callPost_freshBuffer (hf : e.schema.normal.freshBufferResult = true)
    (hp : e.callPost wp r args before after v) : Footprints.FreshBufferAt before.length after v := by
  obtain ⟨pad, -, -, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  exact hH (.operation (.freshBuffer 0)) (by simpa [ExitSchema.freshBufferResult] using hf)

/-- **The result equals the receiver**, where the normal exit states
`returnsReceiver` (e.g., `TypedArray.prototype.fill` and `copyWithin`). -/
theorem Effect.callPost_returnsReceiver (hr : e.schema.normal.returnsReceiver = true)
    (hp : e.callPost wp r args before after v) : v = r := by
  obtain ⟨pad, -, -, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  have h := hH (.transport ⟨1, [(0, .path ⟨0, []⟩)], false, []⟩)
    (by simpa [ExitSchema.returnsReceiver] using hr)
  have h0 : 0 < (e.schema.callInstantiation (args ++ pad).length).entrySlots := by
    have := (e.schema.callInstantiation (args ++ pad).length).containsActuals; omega
  have h0' : (List.range (e.schema.callInstantiation (args.length + pad.length)).entrySlots)[0]? = some 0 :=
    List.getElem?_range (by simpa using h0)
  have himg : (Parity.TransportSchema.instantiate ⟨1, [(0, .path ⟨0, []⟩)], false, []⟩
      (e.schema.callInstantiation (args ++ pad).length).entrySlots).image 0 = some (.path ⟨0, []⟩) := by
    simp [Parity.Substitution.image, Parity.TransportSchema.instantiate, h0']
  have hhold := h.1 0 (.path ⟨0, []⟩) himg
  simp only [Parity.Witness.value, Parity.Path.read, HeapKnowledge.readPath, callState,
    CallEffects.callEnv, ↓reduceIte, Option.some.injEq] at hhold
  exact hhold

/-- **A shallow copy of the receiver**, where the normal exit states one
(`ExitSchema.shallowCopyResult`). -/
theorem Effect.callPost_shallowCopy (hs : e.schema.normal.shallowCopyResult = true)
    (hp : e.callPost wp r args before after v) : ShallowCopy r v before after := by
  obtain ⟨pad, -, -, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  exact hH (.operation (.shallowCopy 0 0)) (by simpa [ExitSchema.shallowCopyResult] using hs)

/-- **Array spine locations stay within entry + fresh locations**
(`Arr.Within`), where the normal exit states `spineWithin x`. -/
theorem Effect.callPost_spineWithin {x : Nat}
    (hs : (.operation (.spineWithin x) : Parity.FormulaSchema) ∈ e.schema.normal.ensures)
    (hp : e.callPost wp r args before after v) :
    ∀ st ls, spineOf (callEnv r args x) = some st → before[st]? = some (.arr ls) →
      ∃ ls', after[st]? = some (.arr ls') ∧ ∀ l, some l ∈ ls' → some l ∈ ls ∨ before.length ≤ l := by
  obtain ⟨pad, hpad, -, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  have h := hH (.operation (.spineWithin x)) hs
  simpa [instantiateFormula, Parity.FormulaF.map, Parity.OperationPostF.map,
    Parity.Holds, Parity.OperationPostF.Holds, callState, callEnv_pad r args hpad] using h

/-- **The receiver's elements** where the result is `true`, for each
element predicate the normal exit states (`ExitSchema.elementsWhenTrue`). -/
theorem Effect.callPost_elements {R : ElemPred} (hR : R ∈ e.schema.normal.elementsWhenTrue) (hv : v = .tru)
    (hp : e.callPost wp r args before after v) : ElemsAt R r after := by
  obtain ⟨pad, -, -, s, s', -, rfl, -, hH⟩ := Effect.callPost_holds hp
  exact hH (.operation (.elementsWhen 0 .tru 1 R)) (ExitSchema.mem_elementsWhenTrue.mp hR) hv

/-- **Each index fact the normal exit states** (`ExitSchema.facts`), read at
the call's positions. -/
theorem Effect.callPost_ensures {F : HeapKnowledge.IndexFact} (hF : F ∈ e.schema.normal.facts)
    (hp : e.callPost wp r args before after v) :
    F.HoldsAt ⟨callEnv r args, before⟩ (ensuresEnv v r args) after := by
  obtain ⟨pad, hpad, -, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  have h := hH (.operation (.fact .after 0 F)) (ExitSchema.mem_facts.mp hF)
  have he : ensuresEnv v r (args ++ pad) = ensuresEnv v r args := by
    funext i; simp only [ensuresEnv, callEnv_pad r args hpad]
  change F.HoldsAt ⟨callEnv r (args ++ pad), s.h⟩ (ensuresEnv v r (args ++ pad)) s'.h at h
  rwa [he, callEnv_pad r args hpad] at h

/-- **The receiver's growth**, where the normal exit states the frame
`{receiver spine: any}` and the spine's extension (`receiverGrows_iff`). -/
theorem Effect.callPost_spineGrows
    (h1 : (.transition [(.field 0 arraySpineKey, .any)] : FormulaSchema) ∈ e.schema.normal.ensures)
    (h2 : (.operation (.spineExtends 0) : FormulaSchema) ∈ e.schema.normal.ensures)
    (hp : e.callPost wp r args before after v) : ReceiverGrows r before after := by
  obtain ⟨pad, -, -, s, s', rfl, rfl, hadm, hH⟩ := Effect.callPost_holds hp
  exact (receiverGrows_iff (args := args ++ pad) hadm).mp ⟨hH _ h1, hH _ h2⟩

/-- **The append of the actuals**, where the normal exit states the append
of the actuals from position `1` on (`receiverAppends_iff`). -/
theorem Effect.callPost_appends
    (ha : (.operation (.push 0 1 (.restFrom 1)) : FormulaSchema) ∈ e.schema.normal.ensures)
    (hp : e.callPost wp r args before after v) : ReceiverAppends r args before after := by
  obtain ⟨pad, -, hrecv, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  have hF := hH _ ha
  simp only [instantiateFormula, FormulaF.map, OperationPostF.map, Exits.callInstantiation, restFrom_one] at hF
  intro hv
  rcases hrecv with rfl | hr
  · simp only [List.append_nil] at hF
    exact (receiverAppends_iff (by simpa using hv)).mp hF hv
  · exact ReceiverAppends.of_no_spine hr hv

/-- **A growth that appends is within the receiver's extension frame**
(`receiverExtendFrame`, the note's Push): the spine `ReceiverGrows` lets
change extends the old one at its end, and the cells it lists past the old
length are the appended ones, each fresh (`ReceiverAppends`). -/
theorem receiverExtendFrame_post {r : Tm} {args vs : List Tm} {before after : Heap}
    (hlen : before.length ≤ after.length) (hg : ReceiverGrows r before after)
    (hvs : ∀ a ∈ vs, isVal a = true) (ha : ReceiverAppends r vs before after) :
    Post receiverExtendFrame (callEnv r args) before after := by
  refine ⟨hlen, fun l u hu => ?_⟩
  rcases hg l u hu with hk | ⟨hs, ls, ls', rfl, hl', hpre, hmax⟩
  · exact ⟨u, hk, .inl rfl⟩
  · obtain ⟨ls'', hl'', hn, hnew⟩ := ha hvs l ls hs hu
    rw [hl'] at hl''
    cases hl''
    obtain ⟨t, rfl⟩ := hpre
    refine ⟨.arr (ls ++ t), hl', .inr ⟨_, List.mem_singleton_self _, ?_, .inr (.inr ⟨ls, t, rfl, rfl,
      ?_, ⟨by simp, fun _ => hmax⟩⟩)⟩⟩
    · simp only [Region.mem, beq_iff_eq]
      simpa [callEnv, spineOf] using hs
    · intro l₀ hm
      obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm
      have hjv : j < vs.length := by simp at hn; omega
      obtain ⟨l₁, hl₁, -, hfresh⟩ := hnew j vs[j] (List.getElem?_eq_getElem hjv)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj,
        hjt] at hl₁
      cases hl₁
      exact hfresh

/-- **The receiver's extension frame follows from the growth's
postconditions**: where the normal exit states the frame `{receiver spine:
any}`, the spine's extension and the append of the actuals, a normal return
is within `receiverExtendFrame`. A contract stating this frame as its
normal frame states nothing its postconditions do not. -/
theorem Effect.callPost_receiverExtendFrame
    (h1 : (.transition [(.field 0 arraySpineKey, .any)] : FormulaSchema) ∈ e.schema.normal.ensures)
    (h2 : (.operation (.spineExtends 0) : FormulaSchema) ∈ e.schema.normal.ensures)
    (h3 : (.operation (.push 0 1 (.restFrom 1)) : FormulaSchema) ∈ e.schema.normal.ensures)
    (hp : e.callPost wp r args before after v) : Post receiverExtendFrame (callEnv r args) before after := by
  obtain ⟨pad, -, -, s, s', rfl, rfl, hadm, hH⟩ := Effect.callPost_holds hp
  have hg := (receiverGrows_iff (args := args ++ pad) hadm).mp ⟨hH _ h1, hH _ h2⟩
  have hF := hH _ h3
  simp only [instantiateFormula, FormulaF.map, OperationPostF.map, Exits.callInstantiation, restFrom_one,
    Parity.Holds, OperationPostF.Holds, callState] at hF
  obtain ⟨vs, -, hvs, ha, -⟩ := hF
  exact receiverExtendFrame_post hadm.length_le hg hvs ha

/-- **An element write's coarse change**, where the normal exit states the
views' growth `{all-views: grow}` (`Kinds.ViewWrite.frame_iff`,
`Kinds.ViewWrite.changes`). -/
theorem Effect.callPost_viewGrowth
    (hg : (.transition [(.cls .views, .grow)] : FormulaSchema) ∈ e.schema.normal.ensures)
    (hp : e.callPost wp r args before after v) : ElementWrite.spines.changes.Holds before after := by
  obtain ⟨pad, -, -, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  have hF := hH _ hg
  have hw : Kinds.ViewWrite s.W s.h s'.W s'.h :=
    (Kinds.ViewWrite.frame_iff s.ok (callEnv r (args ++ pad))).mpr ⟨hF.1, s'.ok, hF.2⟩
  exact hw.changes s.ok .spines

/-- **Every non-view location is preserved by `{all-views: grow}`**: a view
write modifies only view spines, leaving every ordinary array spine, element
cell, and object field untouched (`Kinds.ViewWrite.keep`). -/
theorem Effect.callPost_nonView_kept
    (hg : (.transition [(.cls .views, .grow)] : FormulaSchema) ∈ e.schema.normal.ensures)
    (hp : e.callPost wp r args before after v) :
    ∀ (l : Nat) (u : Val), before[l]? = some u → (∀ f b cs, u ≠ Tm.viewSpine f b cs) → after[l]? = some u := by
  obtain ⟨pad, -, -, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  have hF := hH _ hg
  have hw : Kinds.ViewWrite s.W s.h s'.W s'.h :=
    (Kinds.ViewWrite.frame_iff s.ok (callEnv r (args ++ pad))).mpr ⟨hF.1, s'.ok, hF.2⟩
  intro l u hu hnv
  have hlt : l < (entries s.W).length := by
    have h1 := (List.getElem?_eq_some_iff.mp hu).1
    have h2 : s.h.length = (entries s.W).length := by simpa using s.ok.1.1
    omega
  obtain ⟨r, hr⟩ : ∃ r, roleAt s.W l = some r := by
    unfold roleAt
    cases hget : (roles s.W)[l]? with
    | none =>
      have hlen : (roles s.W).length = (entries s.W).length := by simp [roles]
      exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
    | some r => exact ⟨r, rfl⟩
  have hkeq := hw.keep l r hr fun f N buf heq => by
    obtain ⟨u', hu', hsh⟩ := s.ok.2 l r hr
    rw [hu] at hu'; cases hu'
    have hcat := hsh.1
    simp only [Cat, heq] at hcat
    obtain ⟨cs, rfl, -⟩ := hcat
    exact hnv f buf cs rfl
  rw [hkeq, hu]

/-- **An exact element write**, where the normal exit states View-Write at
the element type's format and the facts of its precondition
(`exactPre_iff`). -/
theorem Effect.callPost_exactWrite {k : ElementKind}
    (hw : (.operation (.viewWrite 1 2 3 (some k.format)) : FormulaSchema) ∈ e.schema.normal.ensures)
    (hpre : ∀ F ∈ k.preFacts, (.operation (.fact .before 0 F) : FormulaSchema) ∈ e.schema.normal.ensures)
    (hp : e.callPost wp r args before after v) : ExactWrite k args before after ∧ ExactPre k args := by
  obtain ⟨pad, hpad, -, s, s', rfl, rfl, -, hH⟩ := Effect.callPost_holds hp
  have hx : ExactWrite k (args ++ pad) s.h s'.h := hH _ hw _ rfl
  have hq : ExactPre k (args ++ pad) := (exactPre_iff (r := r) k s.h).mp fun F hF => hH _ (hpre F hF)
  have hg : ∀ i, (args ++ pad).getD i .undef = args.getD i .undef := fun i => by
    simpa [callEnv] using congrFun (callEnv_pad .undef args hpad) (i + 1)
  simp only [ExactWrite, WriteAt, ExactPre, hg] at hx hq ⊢
  exact ⟨hx, hq⟩

/-- **The frame of a throw**: the exceptional exit's frame at the call's
positions; a throw of the evaluation leaves the heap. -/
theorem Effect.callExc_exitFrame (hp : e.callExc r args before after) :
    Post e.schema.exceptional.frame (callEnv r args) before after := by
  rcases hp with ⟨pad, v, -, hpad, s, s', rfl, rfl, -, hx, -⟩ | rfl
  · have hf := Exits.exitPost_frame hx
    rwa [callEnv_pad r args hpad] at hf
  · exact Footprints.Post.refl _ _ _

/-- **A throw meets the exceptional exit's frame of the summary**, at
every arity (`Effect.callExc_exitFrame`). -/
theorem Effect.callExc_frame (n : Nat) (hp : e.callExc r args before after) :
    Post (e.summary n).exceptional.frame (callEnv r args) before after :=
  Effect.callExc_exitFrame hp

/-- A call read at heaps from exits held from its entry: its normal and
exceptional exits at heaps (`SafePostExcV.effect_heldPosts`). -/
theorem Effect.heldPosts_call {Ξ T : Fam} {pad : List Tm} (hpad : ∀ a ∈ pad, a = .undef)
    (hrecv : pad = [] ∨ Footprints.spineOf r = none) {n : Nat} {W : WorldT n} {h : Heap} {t : Tm}
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : SafePostExcV Ξ T (e.heldPost r (args ++ pad) W h) (e.heldExc r (args ++ pad) W h) n W h t) :
    SafePostExc Ξ T (e.callPost (WorldPreds.ofWorld W) r args h) (e.callExc r args h) n W h t :=
  SafePostExc.weaken (fun _ _ hp => ⟨pad, hpad, hrecv, hp⟩)
    (fun _ hp => hp.imp (fun ⟨v, hv⟩ => ⟨pad, v, WorldPreds.ofWorld W, hpad, hv⟩) id) (SafePostExcV.effect_heldPosts hw hh hs)

end CallPost

/-! ### An exact write's range among a contract's preconditions

View-Write at a format (`viewWrite … (some f)`) is exact for the values its
element type takes; for any other value the host converts it. A contract
stating an exact write therefore states its value's and index's range
(`ElementKind.preFacts`) among its preconditions, which its callers
establish (`ElementKind.exactPre_of_requires`). This is a condition of a
contract's admission, checked where a document's effect is read
(`EffectJson`): the front end that writes the contract is unproved, and a
document can be forged. -/

/-- The formats of the exact view writes a formula states, its
conjunctions opened. -/
def exactWriteFormats : FormulaSchema → List ViewFormat
  | .operation (.viewWrite _ _ _ (some f)) => [f]
  | .and a b => exactWriteFormats a ++ exactWriteFormats b
  | _ => []

/-- **Every exact view write a contract states, at either exit and at any
conjunction depth, has its element type's range facts among the contract's
preconditions.** -/
def Effect.exactWritesRequired (e : Effect) : Bool :=
  (e.exits.normal.ensures ++ e.exits.exceptional.ensures).all fun F =>
    (exactWriteFormats F).all fun f => (ElementKind.ofFormat f).preFacts.all e.pre.contains

/-- **An admitted contract's exact write has its range among the
preconditions** (proved): at a call meeting the precondition, the facts an
exact write needs hold (`ElementKind.exactPre_of_requires`). -/
theorem Effect.exactWrite_pre {e : Effect} (h : e.exactWritesRequired = true) {x i v : Nat} {f : ViewFormat}
    (hw : (.operation (.viewWrite x i v (some f)) : FormulaSchema) ∈ e.schema.normal.ensures) :
    ∀ F ∈ (ElementKind.ofFormat f).preFacts, F ∈ e.pre := by
  intro F hF
  have hall := List.all_eq_true.mp h _ (List.mem_append_left _ hw)
  simp only [exactWriteFormats, List.all_cons, List.all_nil, Bool.and_true] at hall
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hall F hF)

end Verification.CallEffects
