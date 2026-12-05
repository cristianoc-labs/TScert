module

public import Verification.Programs.EffectSpecCheck
public import Verification.Programs.LocalConfinement

@[expose] public section

/-! # Bounded effect-polymorphic calls (`Bound`, `Anch`, `Meet`, `Inst`, `Join`)

Proved semantic bridges, executable checkers, and untrusted proposers for
effect-polymorphic callables (`CallEffects.PolyEffect`):
1. Exact equivalence of `CallEffects.NoPrivRef` / `ClosedOutRef` with
   `Confinement.NoPriv` / `ClosedOut`, lifting `Confinement.steps_confined_unreachable`
   directly to `CallEffects.Anchored`.
2. Inert type check (`isInertTy`, `isInertCbParam`) proving `NoPrivRef Priv v`
   unconditionally for primitive callback arguments, closing aliasing leaks
   when forwarding `E` with locally allocated objects (`outerForwardFresh`).
3. `EffectSpec.Same` preservation across `OwnStep` and `B.Holds`, and
   `InterleavedAt` composition / embedding theorems (`empty_holds`,
   `join_holds`, `closedOut_preserved`, `embed`).
4. Call-site `Inst` verification (`checkWithinBound`, `ClosureTable`,
   `CallInst`, `SelfPoly`, `Goal`) and untrusted proposers (`proposeClosureTable`,
   `proposeOwnSpec`, `proposePolyGoal`). -/
namespace Verification.PolyCalls

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode Confinement LocalConfinement ModuleOwnership
open Verification.TolerantFrames.Reach

/-! ## Section 1: `NoPrivRef` ↔ `Confinement.NoPriv` and `Anchored` from `Steps` -/

mutual
theorem tmVals_eq_vals (t : Tm) :
    CallEffects.tmVals t = vals allC Realm.all true true t := by
  cases t with
  | objAt fs cc i =>
    cases cc with
    | absent => rfl
    | view s f n => rfl
    | bound t r pre =>
      simp [CallEffects.tmVals, vals, tmVals_eq_vals t, tmVals_eq_vals r, tmValsArgs_eq_valsArgs pre]
    | graph ar E K st caps k rest comp =>
      simp [CallEffects.tmVals, vals, allC, tmValsArgs_eq_valsArgs E, tmValsArgs_eq_valsArgs caps]
  | makeAt cc ns xs =>
    cases cc with
    | absent => simp [CallEffects.tmVals, vals, tmValsArgs_eq_valsArgs xs]
    | view s f n => simp [CallEffects.tmVals, vals, tmValsArgs_eq_valsArgs xs]
    | bound t r pre =>
      simp [CallEffects.tmVals, vals, tmVals_eq_vals t, tmVals_eq_vals r,
        tmValsArgs_eq_valsArgs pre, tmValsArgs_eq_valsArgs xs]
    | graph ar E K st caps k rest comp =>
      simp [CallEffects.tmVals, vals, allC, tmValsArgs_eq_valsArgs E,
        tmValsArgs_eq_valsArgs caps, tmValsArgs_eq_valsArgs xs]
  | invoke f r args =>
    simp [CallEffects.tmVals, vals, tmVals_eq_vals f, tmVals_eq_vals r, tmValsArgs_eq_valsArgs args]
  | construct f args =>
    simp [CallEffects.tmVals, vals, tmVals_eq_vals f, tmValsArgs_eq_valsArgs args]
  | letE a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | readAt _ a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | indexAt a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | writeAt _ a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | test _ a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | ite c a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals c, tmVals_eq_vals a, tmVals_eq_vals b]
  | arith _ a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | arrLit xs => simp [CallEffects.tmVals, vals, tmValsArgs_eq_valsArgs xs]
  | elemAt a i => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals i]
  | setElem a i v => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals i, tmVals_eq_vals v]
  | lenOf a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | spread a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | throw a => simp [CallEffects.tmVals, vals, tmVals_eq_vals a]
  | merge _ a b => simp [CallEffects.tmVals, vals, tmVals_eq_vals a, tmVals_eq_vals b]
  | makeKey k a => simp [CallEffects.tmVals, vals, tmVals_eq_vals k, tmVals_eq_vals a]
  | goto E _ _ L d _ =>
    simp [CallEffects.tmVals, vals, Realm.flag, allC,
      tmValsArgs_eq_valsArgs E, tmValsArgs_eq_valsArgs L, tmVals_eq_vals d]
  | frame E _ t L d _ _ _ =>
    simp [CallEffects.tmVals, vals, Realm.flag, allC,
      tmValsArgs_eq_valsArgs E, tmValsArgs_eq_valsArgs L, tmVals_eq_vals d, tmVals_eq_vals t]
  | _ => rfl
termination_by structural t

theorem tmValsArgs_eq_valsArgs (xs : List Tm) :
    CallEffects.tmValsArgs xs = valsArgs allC Realm.all true true xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp [CallEffects.tmValsArgs, valsArgs, tmVals_eq_vals x, tmValsArgs_eq_valsArgs xs]
termination_by structural xs
end

theorem valDirectLoc_iff_next {v : Val} {l : Nat} :
    CallEffects.valDirectLoc v l ↔ ∃ a, next v a = some l := by
  constructor
  · rintro (⟨fs, c, i, k, rfl, hlk⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, hm⟩ | ⟨f, buf, cs, rfl, hm⟩)
    · exact ⟨.key k, by simpa [next, fieldsOf] using hlk⟩
    · exact ⟨.view, rfl⟩
    · obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp hm
      exact ⟨.cell idx, by simp [next, spineEntries, hi]⟩
    · obtain ⟨idx, hi⟩ := List.mem_iff_getElem?.mp hm
      exact ⟨.cell idx, by simp [next, spineEntries, hi]⟩
  · rintro ⟨a, ha⟩
    cases a with
    | key k =>
      cases v <;> simp [next, fieldsOf] at ha
      case objAt fs c i => exact .inl ⟨fs, c, i, k, rfl, ha⟩
    | view =>
      cases v <;> simp [next, HeapKnowledge.descriptorSpine] at ha
      case objAt fs cc i =>
        cases cc <;> simp at ha
        case view s f n => subst ha; exact .inr (.inl ⟨fs, f, n, i, rfl⟩)
    | cell idx =>
      cases v <;> simp [next, spineEntries] at ha
      case arr ls =>
        cases hg : ls[idx]? with
        | none => rw [hg] at ha; cases ha
        | some o =>
          rw [hg] at ha
          cases o with
          | none => cases ha
          | some l' =>
            simp at ha; subst ha
            exact .inr (.inr (.inl ⟨ls, rfl, List.mem_of_getElem? hg⟩))
      case viewSpine f buf cs =>
        cases hg : cs[idx]? with
        | none => rw [hg] at ha; cases ha
        | some l' =>
          simp [hg] at ha; subst ha
          exact .inr (.inr (.inr ⟨f, buf, cs, rfl, List.mem_of_getElem? hg⟩))
    | code _ => simp [next] at ha

mutual
theorem tmVals_trans (t : Tm) : ∀ {a b : Val}, a ∈ CallEffects.tmVals t →
    b ∈ CallEffects.tmVals a → b ∈ CallEffects.tmVals t := by
  cases t with
  | objAt fs cc i =>
    cases cc with
    | absent =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
    | view s f n =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
    | bound t r pre =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at ha ⊢
      rcases ha with rfl | ((ht | hr) | hp)
      · simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at hb; exact hb
      · exact .inr (.inl (.inl (tmVals_trans t ht hb)))
      · exact .inr (.inl (.inr (tmVals_trans r hr hb)))
      · exact .inr (.inr (tmValsArgs_trans pre hp hb))
    | graph ar E K st caps k rest comp =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at ha ⊢
      rcases ha with rfl | (hE | hC)
      · simp only [CallEffects.tmVals, List.mem_cons, List.mem_append] at hb; exact hb
      · exact .inr (.inl (tmValsArgs_trans E hE hb))
      · exact .inr (.inr (tmValsArgs_trans caps hC hb))
  | arr ls =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
  | viewSpine f buf cs =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_singleton] at ha; subst ha; exact hb
  | makeAt cc ns xs =>
    cases cc with
    | absent => intro a b ha hb; exact tmValsArgs_trans xs ha hb
    | view s f n =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_cons] at ha ⊢
      rcases ha with rfl | hx
      · simp only [CallEffects.tmVals, List.mem_singleton] at hb; exact .inl hb
      · exact .inr (tmValsArgs_trans xs hx hb)
    | bound t r pre =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
      rcases ha with ((ht | hr) | hp) | hx
      · exact .inl (.inl (.inl (tmVals_trans t ht hb)))
      · exact .inl (.inl (.inr (tmVals_trans r hr hb)))
      · exact .inl (.inr (tmValsArgs_trans pre hp hb))
      · exact .inr (tmValsArgs_trans xs hx hb)
    | graph _ E _ _ caps _ _ _ =>
      intro a b ha hb
      simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
      rcases ha with (hE | hC) | hx
      · exact .inl (.inl (tmValsArgs_trans E hE hb))
      · exact .inl (.inr (tmValsArgs_trans caps hC hb))
      · exact .inr (tmValsArgs_trans xs hx hb)
  | invoke f r args =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hf | hr) | hargs
    · exact .inl (.inl (tmVals_trans f hf hb))
    · exact .inl (.inr (tmVals_trans r hr hb))
    · exact .inr (tmValsArgs_trans args hargs hb)
  | construct f args =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with hf | hargs
    · exact .inl (tmVals_trans f hf hb)
    · exact .inr (tmValsArgs_trans args hargs hb)
  | letE x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | readAt _ x => intro a b ha hb; exact tmVals_trans x ha hb
  | indexAt x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | writeAt _ x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | test _ x => intro a b ha hb; exact tmVals_trans x ha hb
  | ite c x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hc | hx) | hy
    · exact .inl (.inl (tmVals_trans c hc hb))
    · exact .inl (.inr (tmVals_trans x hx hb))
    · exact .inr (tmVals_trans y hy hb)
  | arith _ x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | arrLit xs => intro a b ha hb; exact tmValsArgs_trans xs ha hb
  | elemAt x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | setElem x y z =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hx | hy) | hz
    · exact .inl (.inl (tmVals_trans x hx hb))
    · exact .inl (.inr (tmVals_trans y hy hb))
    · exact .inr (tmVals_trans z hz hb)
  | lenOf x => intro a b ha hb; exact tmVals_trans x ha hb
  | spread x => intro a b ha hb; exact tmVals_trans x ha hb
  | throw x => intro a b ha hb; exact tmVals_trans x ha hb
  | merge _ x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | makeKey x y =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmVals_trans y h hb)
  | goto E _ _ L d _ =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with (hE | hL) | hd
    · exact .inl (.inl (tmValsArgs_trans E hE hb))
    · exact .inl (.inr (tmValsArgs_trans L hL hb))
    · exact .inr (tmVals_trans d hd hb)
  | frame E _ x L d _ _ _ =>
    intro a b ha hb
    simp only [CallEffects.tmVals, List.mem_append] at ha ⊢
    rcases ha with ((hE | hL) | hd) | hx
    · exact .inl (.inl (.inl (tmValsArgs_trans E hE hb)))
    · exact .inl (.inl (.inr (tmValsArgs_trans L hL hb)))
    · exact .inl (.inr (tmVals_trans d hd hb))
    · exact .inr (tmVals_trans x hx hb)
  | _ => intro _ _ ha; simp [CallEffects.tmVals] at ha
termination_by structural t

theorem tmValsArgs_trans (xs : List Tm) : ∀ {a b : Val}, a ∈ CallEffects.tmValsArgs xs →
    b ∈ CallEffects.tmVals a → b ∈ CallEffects.tmValsArgs xs := by
  cases xs with
  | nil => intro _ _ ha; simp [CallEffects.tmValsArgs] at ha
  | cons x xs =>
    intro a b ha hb
    simp only [CallEffects.tmValsArgs, List.mem_append] at ha ⊢
    exact ha.imp (fun h => tmVals_trans x h hb) (fun h => tmValsArgs_trans xs h hb)
termination_by structural xs
end

private theorem mem_tmVals_of_codeVals {u x : Val} (h : x ∈ codeVals allC u) :
    x ∈ CallEffects.tmVals u := by
  rw [tmVals_eq_vals]
  cases u with
  | objAt fs cc i => rw [vals_objAt]; exact List.mem_cons_of_mem _ h
  | _ => simp [codeVals] at h

private theorem mem_tmVals_of_codeReach {u x : Val} (h : CodeReach allC u x) :
    x = u ∨ x ∈ CallEffects.tmVals u := by
  induction h with
  | refl => exact .inl rfl
  | @step v y w hxy _ ih =>
    right
    have hy : y ∈ CallEffects.tmVals v := mem_tmVals_of_codeVals hxy
    rcases ih with rfl | hwy
    · exact hy
    · exact tmVals_trans v hy hwy

private theorem codeReach_of_mem_tmVals {u x : Val} (hu : isVal u = true)
    (hx : x ∈ CallEffects.tmVals u) : CodeReach allC u x := by
  cases u with
  | objAt fs cc i =>
    rw [tmVals_eq_vals, vals_objAt] at hx
    rcases List.mem_cons.mp hx with rfl | hc
    · exact .refl _
    · exact .step hc (.refl _)
  | arr ls =>
    simp only [CallEffects.tmVals, List.mem_singleton] at hx
    subst hx; exact .refl _
  | viewSpine f buf cs =>
    simp only [CallEffects.tmVals, List.mem_singleton] at hx
    subst hx; exact .refl _
  | nul | undef | tru | fls | num _ | str _ | bigint _ | sym _ =>
    simp only [CallEffects.tmVals, List.not_mem_nil] at hx
  | _ => simp [isVal] at hu

theorem noPrivRef_iff_noPriv {Priv : Nat → Prop} {v : Val} (hv : isVal v = true) :
    CallEffects.NoPrivRef Priv v ↔ Confinement.NoPriv Priv v := by
  constructor
  · intro h l ⟨x, hcr, a, hnx⟩
    have hdl : CallEffects.valDirectLoc x l := valDirectLoc_iff_next.mpr ⟨a, hnx⟩
    rcases mem_tmVals_of_codeReach hcr with rfl | hm
    · have hxv : x ∈ CallEffects.tmVals x := by
        rcases hdl with ⟨fs, c, i, k, rfl, _⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, _⟩ | ⟨f, buf, cs, rfl, _⟩
        · cases c <;> simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
      exact h x hxv l hdl
    · exact h x hm l hdl
  · intro h x hx l hdl
    obtain ⟨a, hnx⟩ := valDirectLoc_iff_next.mp hdl
    exact h l ⟨x, codeReach_of_mem_tmVals hv hx, a, hnx⟩

theorem closedOutRef_iff_closedOut {h : Heap} (hh : HeapVals h) {Priv : Nat → Prop} :
    CallEffects.ClosedOutRef h Priv ↔ Confinement.ClosedOut h Priv := by
  constructor
  · intro hcl m hlt hnp v hv
    exact (noPrivRef_iff_noPriv (hh m v hv)).mp (hcl m hlt hnp v hv)
  · intro hcl m hlt hnp v hv
    exact (noPrivRef_iff_noPriv (hh m v hv)).mpr (hcl m hlt hnp v hv)

/-- **Any `Steps` run of a callback invocation is anchored against its closure,
receiver, and arguments** (proved from `Confinement.steps_confined_unreachable`). -/
theorem steps_anchored {k : Nat} {h h' : Heap} {cb r_cb : Val} {args_cb : List Val} {res u : Tm}
    (hh : HeapVals h)
    (hsteps : Steps k h res h' u)
    {Priv : Nat → Prop}
    (hnp_cb : CallEffects.NoPrivRef Priv cb)
    (hnp_r : CallEffects.NoPrivRef Priv r_cb)
    (hnp_args : ∀ a ∈ args_cb, CallEffects.NoPrivRef Priv a)
    (hbound : ∀ l, Priv l → l < h.length)
    (hclosed : CallEffects.ClosedOutRef h Priv)
    (hres_src : ∀ x ∈ vals allC Realm.empty true false res,
      x ∈ CallEffects.tmVals cb ∨ x ∈ CallEffects.tmVals r_cb ∨
      ∃ a ∈ args_cb, x ∈ CallEffects.tmVals a) :
    (∀ l, Priv l → h'[l]? = h[l]?) ∧ CallEffects.ClosedOutRef h' Priv := by
  have hcl : Confinement.ClosedOut h Priv := (closedOutRef_iff_closedOut hh).mp hclosed
  have hroots : ∀ x ∈ vals allC Realm.empty true false res, Confinement.NoPriv Priv x := by
    intro x hx l ⟨y, hcr, a, hnx⟩
    have hdl : CallEffects.valDirectLoc y l := valDirectLoc_iff_next.mpr ⟨a, hnx⟩
    have hy_in_x : y ∈ CallEffects.tmVals x := by
      rcases mem_tmVals_of_codeReach hcr with rfl | hm
      · rcases hdl with ⟨fs, c, i, k, rfl, _⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, _⟩ | ⟨f, buf, cs, rfl, _⟩
        · cases c <;> simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
      · exact hm
    rcases hres_src x hx with h1 | h2 | ⟨a', ha', h3⟩
    · exact hnp_cb y (tmVals_trans cb h1 hy_in_x) l hdl
    · exact hnp_r y (tmVals_trans r_cb h2 hy_in_x) l hdl
    · exact hnp_args a' ha' y (tmVals_trans a' h3 hy_in_x) l hdl
  have hh' : HeapVals h' := by
    clear hroots hres_src hclosed hbound hnp_args hnp_r hnp_cb hcl
    induction hsteps with
    | refl => exact hh
    | next hs _ ih => exact ih (Confinement.step_heapVals hs hh)
  obtain ⟨hsame, hcl', _⟩ := steps_confined_unreachable hh hsteps hbound hcl hroots
  exact ⟨hsame, (closedOutRef_iff_closedOut hh').mpr hcl'⟩

/-- Anchoring directly from `NoPrivRef Priv res` and `Steps k h res h' u`. -/
theorem steps_anchored_of_noPrivRef {k : Nat} {h h' : Heap} {res u : Tm}
    (hh : HeapVals h) (hsteps : Steps k h res h' u)
    {Priv : Nat → Prop} (hnp : CallEffects.NoPrivRef Priv res)
    (hbound : ∀ l, Priv l → l < h.length) (hclosed : CallEffects.ClosedOutRef h Priv) :
    (∀ l, Priv l → h'[l]? = h[l]?) ∧ CallEffects.ClosedOutRef h' Priv := by
  have hcl : Confinement.ClosedOut h Priv := (closedOutRef_iff_closedOut hh).mp hclosed
  have hroots : ∀ x ∈ vals allC Realm.empty true false res, Confinement.NoPriv Priv x := by
    intro x hx l ⟨y, hcr, a, hnx⟩
    have hdl : CallEffects.valDirectLoc y l := valDirectLoc_iff_next.mpr ⟨a, hnx⟩
    have hxin : x ∈ CallEffects.tmVals res := by
      rw [tmVals_eq_vals]
      exact vals_all allC res Realm.empty true false hx
    have hy_in_x : y ∈ CallEffects.tmVals x := by
      rcases mem_tmVals_of_codeReach hcr with rfl | hm
      · rcases hdl with ⟨fs, c, i, k, rfl, _⟩ | ⟨fs, f, n, i, rfl⟩ | ⟨ls, rfl, _⟩ | ⟨f, buf, cs, rfl, _⟩
        · cases c <;> simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
        · simp [CallEffects.tmVals]
      · exact hm
    exact hnp y (tmVals_trans res hxin hy_in_x) l hdl
  have hh' : HeapVals h' := by
    clear hroots hclosed hbound hnp hcl
    induction hsteps with
    | refl => exact hh
    | next hs _ ih => exact ih (Confinement.step_heapVals hs hh)
  obtain ⟨hsame, hcl', _⟩ := steps_confined_unreachable hh hsteps hbound hcl hroots
  exact ⟨hsame, (closedOutRef_iff_closedOut hh').mpr hcl'⟩

/-! ## Section 2: Inert types and unconditional `NoPrivRef` -/

/-- Whether a single normalized clause denotes only primitive (inert) values
carrying no heap references. -/
def isInertClause {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .bool | .boolLit _ | .num | .numLit _ | .undef | .str | .strLit _
  | .bigint | .symbol | .bigintLit _ | .symbolLit _ | .numIn _ | .strIn _ | .int => true
  | _ => false

/-- Whether `A` is a plain type whose every expanded clause is inert. -/
def isInertTy [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all isInertClause

private theorem noPrivRef_of_inert_tmVals {Priv : Nat → Prop} {v : Val}
    (h : CallEffects.tmVals v = []) : CallEffects.NoPrivRef Priv v := by
  intro x hx; rw [h] at hx; cases hx

private theorem semWithArgsWith_inert {Ξ : Fam} {X : List ι → Fam} {P : List ι → ArgFam}
    {cbSig : List ι → Fam → ArgFam → Fam → Prop} {c : PositiveNormalization.Clause (List ι)}
    (hi : isInertClause c = true) {n : Nat} {W : WorldT n} {v : Val}
    (hv : PositiveNormalization.semWithArgsWith Ξ X P cbSig c n W v) :
    CallEffects.tmVals v = [] := by
  cases c with
  | nul =>
    simp only [PositiveNormalization.semWithArgsWith, nulT] at hv; subst hv; rfl
  | undef =>
    simp only [PositiveNormalization.semWithArgsWith, undefT] at hv; subst hv; rfl
  | bool =>
    simp only [PositiveNormalization.semWithArgsWith, boolT] at hv
    rcases hv with rfl | rfl <;> rfl
  | boolLit b =>
    simp only [PositiveNormalization.semWithArgsWith] at hv
    cases b <;> subst hv <;> rfl
  | num =>
    obtain ⟨_, rfl⟩ := hv; rfl
  | numLit _ =>
    simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; rfl
  | int =>
    obtain ⟨_, rfl, _⟩ := hv; rfl
  | str =>
    obtain ⟨_, rfl⟩ := hv; rfl
  | strLit _ =>
    simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; rfl
  | bigint =>
    obtain ⟨_, rfl⟩ := hv; rfl
  | bigintLit _ =>
    simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; rfl
  | symbol =>
    obtain ⟨_, rfl⟩ := hv; rfl
  | symbolLit _ =>
    simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; rfl
  | numIn _ =>
    obtain ⟨_, _, rfl⟩ := hv; rfl
  | strIn _ =>
    obtain ⟨_, _, rfl⟩ := hv; rfl
  | _ => simp [isInertClause] at hi

/-- **Every value of an inert type satisfies `NoPrivRef Priv` for every `Priv`** (proved). -/
theorem isInertTy_noPrivRef [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι}
    (hi : isInertTy G A = true) {n : Nat} {W : WorldT n} {v : Val}
    (hv : meaning G A n W v) (Priv : Nat → Prop) :
    CallEffects.NoPrivRef Priv v := by
  simp only [isInertTy, Bool.and_eq_true] at hi
  obtain ⟨c, hc, hsem⟩ := (expand_sem G A hi.1 n W v).mp hv
  have hic : isInertClause c = true := List.all_eq_true.mp hi.2 c hc
  exact noPrivRef_of_inert_tmVals (semWithArgsWith_inert hic hsem.1)

private theorem semWithArgsWith_inert_notObjArr {Ξ : Fam} {X : List ι → Fam} {P : List ι → ArgFam}
    {cbSig : List ι → Fam → ArgFam → Fam → Prop} {c : PositiveNormalization.Clause (List ι)}
    (hi : isInertClause c = true) {n : Nat} {W : WorldT n} {v : Val}
    (hv : PositiveNormalization.semWithArgsWith Ξ X P cbSig c n W v) :
    Footprints.isObj v = false ∧ Footprints.isArr v = false := by
  cases c with
  | nul =>
    simp only [PositiveNormalization.semWithArgsWith, nulT] at hv; subst hv; exact ⟨rfl, rfl⟩
  | undef =>
    simp only [PositiveNormalization.semWithArgsWith, undefT] at hv; subst hv; exact ⟨rfl, rfl⟩
  | bool =>
    simp only [PositiveNormalization.semWithArgsWith, boolT] at hv
    rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩
  | boolLit b =>
    simp only [PositiveNormalization.semWithArgsWith] at hv
    cases b <;> subst hv <;> exact ⟨rfl, rfl⟩
  | num => obtain ⟨_, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | numLit _ => simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; exact ⟨rfl, rfl⟩
  | int => obtain ⟨_, rfl, _⟩ := hv; exact ⟨rfl, rfl⟩
  | str => obtain ⟨_, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | strLit _ => simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; exact ⟨rfl, rfl⟩
  | bigint => obtain ⟨_, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | bigintLit _ => simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; exact ⟨rfl, rfl⟩
  | symbol => obtain ⟨_, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | symbolLit _ => simp only [PositiveNormalization.semWithArgsWith] at hv; subst hv; exact ⟨rfl, rfl⟩
  | numIn _ => obtain ⟨_, _, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | strIn _ => obtain ⟨_, _, rfl⟩ := hv; exact ⟨rfl, rfl⟩
  | _ => simp [isInertClause] at hi

theorem isInertTy_notObjArr [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι}
    (hi : isInertTy G A = true) {n : Nat} {W : WorldT n} {v : Val}
    (hv : meaning G A n W v) :
    Footprints.isObj v = false ∧ Footprints.isArr v = false := by
  simp only [isInertTy, Bool.and_eq_true] at hi
  obtain ⟨c, hc, hsem⟩ := (expand_sem G A hi.1 n W v).mp hv
  exact semWithArgsWith_inert_notObjArr (List.all_eq_true.mp hi.2 c hc) hsem.1

/-- Whether every expanded clause of `A` is either inert (so not an object with
field `fk`) or a record/dict clause whose required field `fk` has an inert type. -/
def fieldIsInert [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) (fk : PropKey) : Bool :=
  G.plainTy A &&
  (expand G A).all fun cl =>
    isInertClause cl ||
    match cl with
    | .refs a _ _ _ _ _ _ | .dict a _ _ _ _ _ _ _ _ =>
        a.any fun (k, _, ty) => k == fk && isInertTy G ty
    | _ => false

theorem fieldIsInert_reassign [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (A : Ty ι) (fk : PropKey) :
    fieldIsInert (reassign G η) A fk = fieldIsInert G A fk := by
  have hi : isInertTy (reassign G η) = isInertTy G := by
    funext S; simp only [isInertTy, Parametricity.expand_reassign]; rfl
  simp only [fieldIsInert, Parametricity.expand_reassign, hi]; rfl

/-- Writing an inert value into an inert-typed required field at positive step
budget satisfies `Footprints.ScalarStep`. -/
theorem fieldIsInert_scalar [DecidableEq ι] {G : NormalGraph ι} {A B : Ty ι} {fk : PropKey}
    (hfi : fieldIsInert G A fk = true) (hiy : isInertTy G B = true)
    {n : Nat} (hn : 0 < n) {W : WorldT n} {h : Heap} (hok : HeapOk n W h)
    {fs : List (PropKey × Nat)} {cd : CallCode} {oid loc : Nat} {u v' : Val}
    (hx : meaning G A n W (.objAt fs cd oid))
    (hlk : fs.lookup fk = some loc) (hu : h[loc]? = some u)
    (hy : meaning G B n W v') :
    Footprints.ScalarStep u v' := by
  simp only [fieldIsInert, Bool.and_eq_true, List.all_eq_true] at hfi
  obtain ⟨hplA, hall⟩ := hfi
  obtain ⟨cl, hcl_mem, hsem⟩ := (expand_sem G A hplA n W (.objAt fs cd oid)).mp hx
  have hcl_ok := hall cl hcl_mem
  rcases Bool.or_eq_true_iff.mp hcl_ok with hin | hrec
  · have hno := (semWithArgsWith_inert_notObjArr hin hsem.1).1
    simp [Footprints.isObj] at hno
  · have extractRec : ∀ (a : List (Stored (List ι))),
        a.any (fun (k, _, ty) => k == fk && isInertTy G ty) = true →
        recT (ReferenceConjunctions.famsOf (meaning G) a) n W (.objAt fs cd oid) →
        Footprints.isObj u = false ∧ Footprints.isArr u = false := by
      intro a hany hrt
      obtain ⟨⟨k0, sr, ty⟩, hmem_a, hpred⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      obtain ⟨hk0, hity⟩ := hpred
      subst k0
      obtain ⟨flds, oid', heq_o, _, hfields⟩ := hrt
      cases heq_o
      have hmem_f : (fk, sr, meaning G ty) ∈ ReferenceConjunctions.famsOf (meaning G) a :=
        List.mem_map.mpr ⟨(fk, sr, ty), hmem_a, rfl⟩
      obtain ⟨l', c', hlk', hlu, _, hctr⟩ := hfields fk sr (meaning G ty) hmem_f
      rw [hlk] at hlk'; cases hlk'
      obtain ⟨u0, hu0, hmeet⟩ := hok.1.2 loc c' hlu
      rw [hu] at hu0; cases hu0
      have hty_u : meaning G ty 0 (trunc 0 (Nat.zero_le n) W) u :=
        (hctr 0 hn (trunc 0 (Nat.zero_le n) W) u).mp (hmeet 0 hn)
      exact isInertTy_notObjArr hity hty_u
    have hu_na : Footprints.isObj u = false ∧ Footprints.isArr u = false := by
      cases cl with
      | refs a _ _ _ _ _ _ => exact extractRec a hrec hsem.1.1.1
      | dict a _ _ _ _ _ _ _ _ => exact extractRec a hrec hsem.1.1.1
      | _ => cases hrec
    exact ⟨hu_na.1, hu_na.2, (isInertTy_notObjArr hiy hy).2⟩

/-- Whether an arrow's every parameter is an inert type (its receiver under
`cbSigOf` is already restricted to `undefT`). -/
def isInertArrow [DecidableEq ι] (G : NormalGraph ι) (a : CallEffects.Arrow (Ty ι)) : Bool :=
  a.arguments.all (isInertTy G)

/-- Whether a callback parameter type `S` admits only inert callback receivers
and arguments (allowing optional `| undefined | null`). -/
def isInertCbParam [DecidableEq ι] (G : NormalGraph ι) (S : Ty ι) : Bool :=
  S.all (fun i => G.plain i) &&
  (S.flatMap G.clauses).all fun c => match c with
    | .undef | .nul => true
    | .arrs [a] [] | .callable _ _ [a] [] _ => isInertArrow G a
    | _ => false

theorem isInertCbParam_sound [DecidableEq ι] {G : NormalGraph ι} {S : Ty ι}
    (hi : isInertCbParam G S = true) {rc : Fam} {acc : ArgFam} {res : Fam}
    (hcb : cbSigOf G (meaning G) S rc acc res) (Priv : Nat → Prop) :
    (∀ m V r_cb, rc m V r_cb → CallEffects.NoPrivRef Priv r_cb) ∧
    (∀ m V args_cb, acc m V args_cb → ∀ a ∈ args_cb, CallEffects.NoPrivRef Priv a) := by
  simp only [isInertCbParam, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨_, _, c, hc, a, hca, rfl, rfl, rfl⟩ := hcb
  have hci := hi.2 c hc
  have hia : isInertArrow G a = true := by
    rcases hca with rfl | ⟨p, r, m, rfl⟩ <;> simpa using hci
  simp only [isInertArrow, List.all_eq_true] at hia
  refine ⟨fun m V r_cb hr => by rw [hr.1]; exact noPrivRef_of_inert_tmVals rfl, fun m V args_cb ha a' ha' => ?_⟩
  obtain ⟨i, hi_idx⟩ := List.mem_iff_getElem?.mp ha'
  have hlt : i < args_cb.length := (List.getElem?_eq_some_iff.mp hi_idx).1
  have hle : args_cb.length ≤ a.arguments.length := by simpa using ha.1
  have hltA : i < a.arguments.length := Nat.lt_of_lt_of_le hlt hle
  have hAi : a.arguments[i]? = some a.arguments[i] := List.getElem?_eq_getElem hltA
  have hget : ((a.arguments.map (meaning G)).take args_cb.length)[i]? = some (meaning G a.arguments[i]) := by
    rw [List.getElem?_take_of_lt hlt, List.getElem?_map, hAi]; rfl
  have hm : meaning G a.arguments[i] m V a' := ArgsT_getElem? ha.2.1 hget hi_idx
  exact isInertTy_noPrivRef (hia a.arguments[i] (List.mem_of_getElem? hAi)) hm Priv

/-! ## Section 3: `EffectSpec.Same`, `OwnStep`, and `InterleavedAt` composition -/

/-- Whether an `EffectRegion`'s membership depends on no heap reads (`h` is ignored). -/
def regionReadsNoHeap : EffectRegion → Bool
  | .modState => true
  | .fields => false
  | .base (.field _ _) | .base (.fields _)
  | .base (.spine _ [])
  | .base (.path _ [] _) | .base (.pathFields _ []) => true
  | _ => false

theorem regionMem_of_noHeap {R : EffectRegion} (hnh : regionReadsNoHeap R = true)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h₀ h : Heap) (l : Nat) :
    R.mem modLoc ρ h l = R.mem modLoc ρ h₀ l := by
  cases R with
  | modState => rfl
  | fields => simp [regionReadsNoHeap] at hnh
  | reach _ _ => simp [regionReadsNoHeap] at hnh
  | base r =>
    cases r with
    | field _ _ | fields _ => rfl
    | spine x p =>
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath]
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | path x p k =>
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath]
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathFields x p =>
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath]
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | all | allFields | cls _ | cells _ | viewBuffer _ _ | pathCells _ _ | elemSpines _ _ =>
      simp [regionReadsNoHeap] at hnh

/-- Every `EffectSpec` with no heap-reading regions trivially satisfies `Same`
for every heap extension `h₀.length ≤ h.length`. -/
def specReadsNoHeap (sp : EffectSpec) : Bool :=
  sp.entries.all fun e => regionReadsNoHeap e.1

theorem effectSpec_same_of_noHeap {sp : EffectSpec} (hnh : specReadsNoHeap sp = true)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) {h₀ h : Heap} (hlen : h₀.length ≤ h.length) :
    sp.Same modLoc ρ h₀ h := by
  refine ⟨hlen, fun l _ => ?_⟩
  have hcov : sp.cov modLoc ρ h l = sp.cov modLoc ρ h₀ l := by
    simp only [EffectSpec.cov]
    congr 1
    apply List.filter_congr
    intro e he
    exact regionMem_of_noHeap (List.all_eq_true.mp hnh e he) modLoc ρ h₀ h l
  simp [EffectSpec.bnd, hcov]

theorem effectSpec_same_refl (sp : EffectSpec) (modLoc : CallEffects.WorldPreds) (ρ : Env) (h₀ : Heap) :
    sp.Same modLoc ρ h₀ h₀ :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

/-- `InterleavedAt` always grows the heap when every callback step grows the heap. -/
theorem InterleavedAt.length_le {own : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hI_len : ∀ k r args h₁ h₂, k < nVars → I k r args h₁ h₂ → h₁.length ≤ h₂.length)
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    h₀.length ≤ h.length := by
  induction hint with
  | refl => exact Nat.le_refl _
  | ownStep _ hown ih => exact Nat.le_trans ih hown.2.1
  | cbStep _ hk hI ih => exact Nat.le_trans ih (hI_len _ _ _ _ _ hk hI)

/-- Every location in `owned` of `InterleavedAt` lies in `[h₀.length, h.length)`. -/
theorem InterleavedAt.owned_bounds {own : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hI_len : ∀ k r args h₁ h₂, k < nVars → I k r args h₁ h₂ → h₁.length ≤ h₂.length)
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    ∀ l, owned l → h₀.length ≤ l ∧ l < h.length := by
  induction hint with
  | refl => intro l hl; exact False.elim hl
  | ownStep h1 hown ih =>
    intro l hl
    have hlen1 := InterleavedAt.length_le hI_len h1
    obtain ⟨_, hlen_step, _, _, _, hnew, _, _⟩ := hown
    rcases hnew l hl with ho | ⟨hge, hlt⟩
    · have ⟨h1a, h1b⟩ := ih l ho
      exact ⟨h1a, Nat.lt_of_lt_of_le h1b hlen_step⟩
    · exact ⟨Nat.le_trans hlen1 hge, hlt⟩
  | cbStep _ hk hI ih =>
    intro l hl
    have ⟨h1a, h1b⟩ := ih l hl
    exact ⟨h1a, Nat.lt_of_lt_of_le h1b (hI_len _ _ _ _ _ hk hI)⟩

/-- **Composition of `InterleavedAt` with an empty callback effect (`I k _ _ h₁ h₂ → h₂ = h₁`)**:
collapses directly to `own.Holds modLoc ρ h₀ h`. -/
theorem InterleavedAt.empty_holds {own : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hI_eq : ∀ k r args h₁ h₂, k < nVars → I k r args h₁ h₂ → h₂ = h₁)
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    own.Holds modLoc ρ h₀ h := by
  induction hint with
  | refl => exact EffectSpec.holds_refl own modLoc ρ h₀
  | ownStep _ hown ih =>
    refine ⟨Nat.le_trans ih.1 hown.2.1, fun l v hv₀ => ?_⟩
    have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv₀).1
    obtain ⟨v₁, hv₁, hch₁⟩ := ih.2 l v hv₀
    obtain ⟨v₂, hv₂, hch₂⟩ := hown.2.2.1 l v₁ hlt hv₁
    exact ⟨v₂, hv₂, Change.Holds.trans (Nat.le_refl _) hch₁ hch₂⟩
  | cbStep _ hk hI ih =>
    rw [hI_eq _ _ _ _ _ hk hI]
    exact ih

private theorem change_max_le_left (a b : Change) : a.le (a.max b) = true := by
  cases a <;> cases b <;> rfl

private theorem change_max_le_right (a b : Change) : b.le (a.max b) = true := by
  cases a <;> cases b <;> rfl

private theorem change_le_trans' {a b c : Change} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  simp only [Change.le, decide_eq_true_eq] at h1 h2 ⊢; omega

private theorem change_le_any (a : Change) : a.le .any = true := by
  cases a <;> rfl

private theorem le_maxChanges_of_mem' : ∀ {cs : List Change} {x : Change},
    x ∈ cs → x.le (CallEffects.maxChanges cs) = true := by
  intro cs
  induction cs with
  | nil => intro x hx; cases hx
  | cons d rest ih =>
    intro x hx
    simp only [CallEffects.maxChanges, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact change_max_le_left x (rest.foldr Change.max Change.keep)
    · exact change_le_trans' (ih hrest) (change_max_le_right d (rest.foldr Change.max Change.keep))

/-- Syntactic upper bound combining two `EffectSpec`s: preserves `keep` entries
when one or both sides have `dflt = .keep` by upgrading the `.keep`-default side's
non-`keep` entries to `.any` when the other side has non-`keep` default. -/
def combineSpecs (a b : EffectSpec) : EffectSpec :=
  if a.entries.isEmpty && a.dflt == .keep then b
  else if b.entries.isEmpty && b.dflt == .keep then a
  else if a.dflt == .keep && b.dflt == .keep then
    { entries := a.entries ++ b.entries, dflt := .keep }
  else if a.dflt == .keep then
    { entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
      dflt := b.dflt }
  else if b.dflt == .keep then
    { entries := a.entries ++ (b.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)),
      dflt := a.dflt }
  else
    { entries := [], dflt := .any }

private theorem upgradeNonKeep_bnd_ge_left (a b : EffectSpec) (ha : a.dflt = .keep)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (a.bnd modLoc ρ h l).le
      (({ entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
          dflt := b.dflt } : EffectSpec).bnd modLoc ρ h l) = true := by
  by_cases hka : a.bnd modLoc ρ h l = .keep
  · rw [hka]; simp [Change.le, Change.rank]
  · have hmem : ∃ p ∈ a.entries, p.1.mem modLoc ρ h l = true ∧ p.2 ≠ .keep := by
      unfold EffectSpec.bnd at hka
      cases hcs : a.cov modLoc ρ h l with
      | nil => rw [hcs, ha] at hka; exact (hka rfl).elim
      | cons c1 rest1 =>
        rw [hcs] at hka
        have hmx := CallEffects.maxChanges_mem_of_ne_nil (cs := c1 :: rest1) (by simp)
        have hc_in : maxChanges (c1 :: rest1) ∈ a.cov modLoc ρ h l := by rw [hcs]; exact hmx
        simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc_in
        obtain ⟨p, ⟨hp, hpm⟩, hpeq⟩ := hc_in
        exact ⟨p, hp, hpm, hpeq.symm ▸ hka⟩
    obtain ⟨⟨R, c⟩, hp, hpm, hne⟩ := hmem
    have hany_in : Change.any ∈
        ({ entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
           dflt := b.dflt } : EffectSpec).cov modLoc ρ h l := by
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter, List.mem_append, List.mem_filterMap]
      refine ⟨(R, .any), ⟨.inl ⟨(R, c), hp, ?_⟩, hpm⟩, rfl⟩
      have hbf : (c == .keep) = false := by cases c <;> simp_all
      simp [hbf]
    unfold EffectSpec.bnd
    cases hcs : ({ entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
                   dflt := b.dflt } : EffectSpec).cov modLoc ρ h l with
    | nil => rw [hcs] at hany_in; cases hany_in
    | cons d ds =>
      rw [hcs] at hany_in
      have hge := le_maxChanges_of_mem' hany_in
      have hmx_any : maxChanges (d :: ds) = .any := by
        cases hm : maxChanges (d :: ds) <;> simp [hm, Change.le, Change.rank] at hge ⊢
      dsimp only; rw [hmx_any]; exact change_le_any _

private theorem upgradeNonKeep_bnd_ge_right (a b : EffectSpec)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (b.bnd modLoc ρ h l).le
      (({ entries := (a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, .any)) ++ b.entries,
          dflt := b.dflt } : EffectSpec).bnd modLoc ρ h l) = true := by
  let aAny : List (EffectRegion × Change) :=
    a.entries.filterMap fun (R, c) => if c == .keep then none else some (R, Change.any)
  show (b.bnd modLoc ρ h l).le (({ entries := aAny ++ b.entries, dflt := b.dflt } : EffectSpec).bnd modLoc ρ h l) = true
  have ha_all_any : ∀ p ∈ aAny, p.2 = .any := by
    intro p hp
    simp only [aAny, List.mem_filterMap] at hp
    obtain ⟨⟨R, c⟩, _, hres⟩ := hp
    split at hres <;> cases hres; rfl
  unfold EffectSpec.bnd EffectSpec.cov
  rw [List.filter_append, List.map_append]
  cases h1 : (aAny.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd with
  | nil =>
    simp only [List.nil_append]
    cases (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd <;> exact Change.le_refl _
  | cons c1 rest1 =>
    have hc1_mem : c1 ∈ (aAny.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd := by rw [h1]; simp
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc1_mem
    have hp_any : p.2 = .any := ha_all_any p (List.mem_filter.mp hp).1
    rw [hp_any, List.cons_append]
    have hge : Change.any.le (maxChanges (.any :: (rest1 ++ (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd))) = true :=
      le_maxChanges_of_mem' List.mem_cons_self
    have hmx_any : maxChanges (.any :: (rest1 ++ (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd)) = .any := by
      cases hm : maxChanges (.any :: (rest1 ++ (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd)) <;>
        simp [hm, Change.le, Change.rank] at hge ⊢
    dsimp only; rw [hmx_any]; exact change_le_any _

private theorem effectSpec_bnd_comm_entries (xs ys : List (EffectRegion × Change)) (dflt : Change)
    (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (({ entries := xs ++ ys, dflt := dflt } : EffectSpec).bnd modLoc ρ h l) =
    (({ entries := ys ++ xs, dflt := dflt } : EffectSpec).bnd modLoc ρ h l) := by
  have hle : ∀ (u v : List (EffectRegion × Change)),
      (({ entries := u ++ v, dflt := dflt } : EffectSpec).bnd modLoc ρ h l).le
      (({ entries := v ++ u, dflt := dflt } : EffectSpec).bnd modLoc ρ h l) = true := by
    intro u v
    unfold EffectSpec.bnd EffectSpec.cov
    rw [List.filter_append, List.map_append, List.filter_append, List.map_append]
    generalize (u.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs1
    generalize (v.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs2
    cases h1 : cs1 ++ cs2 with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h1
      simp [Change.le_refl]
    | cons d ds =>
      cases h2 : cs2 ++ cs1 with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h2
        simp at h1
      | cons e es =>
        apply CallEffects.maxChanges_le_of_all
        intro x hx
        have hxin : x ∈ cs1 ++ cs2 := by rw [h1]; exact hx
        have hxin2 : x ∈ cs2 ++ cs1 := by
          rcases List.mem_append.mp hxin with h | h
          · exact List.mem_append_right _ h
          · exact List.mem_append_left _ h
        exact le_maxChanges_of_mem' (h2 ▸ hxin2)
  have h1 := hle xs ys
  have h2 := hle ys xs
  cases hA : ({ entries := xs ++ ys, dflt := dflt } : EffectSpec).bnd modLoc ρ h l <;>
    cases hB : ({ entries := ys ++ xs, dflt := dflt } : EffectSpec).bnd modLoc ρ h l <;>
    simp_all [Change.le, Change.rank]

theorem combineSpecs_bnd_ge_left (a b : EffectSpec) (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (a.bnd modLoc ρ h l).le ((combineSpecs a b).bnd modLoc ρ h l) = true := by
  unfold combineSpecs
  split
  · rename_i ha
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at ha
    simp [EffectSpec.bnd, EffectSpec.cov, ha.1, ha.2, Change.le, Change.rank]
  · split
    · exact Change.le_refl _
    · split
      · rename_i hd
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        unfold EffectSpec.bnd EffectSpec.cov
        rw [List.filter_append, List.map_append]
        generalize (a.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs1
        generalize (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs2
        cases cs1 with
        | nil =>
          rw [hd.1]
          cases cs2 <;> simp [Change.le, Change.rank]
        | cons c1 rest1 =>
          simp only [List.cons_append]
          cases cs2 with
          | nil => simp [Change.le_refl]
          | cons c2 rest2 =>
            apply CallEffects.maxChanges_le_of_all
            intro x hx
            exact le_maxChanges_of_mem' (List.mem_append_left _ hx)
      · split
        · rename_i ha
          exact upgradeNonKeep_bnd_ge_left a b (beq_iff_eq.mp ha) modLoc ρ h l
        · split
          · rw [effectSpec_bnd_comm_entries]
            exact upgradeNonKeep_bnd_ge_right b a modLoc ρ h l
          · simp [EffectSpec.bnd, EffectSpec.cov, change_le_any]

theorem combineSpecs_bnd_ge_right (a b : EffectSpec) (modLoc : CallEffects.WorldPreds) (ρ : Env) (h : Heap) (l : Nat) :
    (b.bnd modLoc ρ h l).le ((combineSpecs a b).bnd modLoc ρ h l) = true := by
  unfold combineSpecs
  split
  · exact Change.le_refl _
  · split
    · rename_i hb
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hb
      simp [EffectSpec.bnd, EffectSpec.cov, hb.1, hb.2, Change.le, Change.rank]
    · split
      · rename_i hd
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        unfold EffectSpec.bnd EffectSpec.cov
        rw [List.filter_append, List.map_append]
        generalize (a.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs1
        generalize (b.entries.filter (fun p => p.1.mem modLoc ρ h l)).map Prod.snd = cs2
        cases cs2 with
        | nil =>
          rw [hd.2]
          cases cs1 <;> simp [Change.le, Change.rank]
        | cons c2 rest2 =>
          cases cs1 with
          | nil => simp [Change.le_refl]
          | cons c1 rest1 =>
            simp only [List.cons_append]
            apply CallEffects.maxChanges_le_of_all
            intro x hx
            exact le_maxChanges_of_mem' (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      · split
        · exact upgradeNonKeep_bnd_ge_right a b modLoc ρ h l
        · split
          · rename_i hb
            rw [effectSpec_bnd_comm_entries]
            exact upgradeNonKeep_bnd_ge_left b a (beq_iff_eq.mp hb) modLoc ρ h l
          · simp [EffectSpec.bnd, EffectSpec.cov, change_le_any]

/-- **Composition of `InterleavedAt` when every callback step is bounded by a
spec `S` at `h₀`**: yields `(combineSpecs own S).Holds modLoc ρ h₀ h`. -/
theorem InterleavedAt.combine_holds {own S : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    (hI_S : ∀ k r args h₁ h₂, k < nVars → h₀.length ≤ h₁.length → I k r args h₁ h₂ →
      h₁.length ≤ h₂.length ∧
      ∀ l v, l < h₀.length → h₁[l]? = some v →
        ∃ v', h₂[l]? = some v' ∧ (S.bnd modLoc ρ h₀ l).Holds h₀.length v v')
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    (combineSpecs own S).Holds modLoc ρ h₀ h := by
  induction hint with
  | refl => exact EffectSpec.holds_refl _ modLoc ρ h₀
  | ownStep _ hown ih =>
    refine ⟨Nat.le_trans ih.1 hown.2.1, fun l v hv₀ => ?_⟩
    have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv₀).1
    obtain ⟨v₁, hv₁, hch₁⟩ := ih.2 l v hv₀
    obtain ⟨v₂, hv₂, hch₂⟩ := hown.2.2.1 l v₁ hlt hv₁
    have hch₂' := hch₂.mono (combineSpecs_bnd_ge_left own S modLoc ρ h₀ l)
    exact ⟨v₂, hv₂, Change.Holds.trans (Nat.le_refl _) hch₁ hch₂'⟩
  | cbStep _ hk hI ih =>
    obtain ⟨hlen, hstep⟩ := hI_S _ _ _ _ _ hk ih.1 hI
    refine ⟨Nat.le_trans ih.1 hlen, fun l v hv₀ => ?_⟩
    have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv₀).1
    obtain ⟨v₁, hv₁, hch₁⟩ := ih.2 l v hv₀
    obtain ⟨v₂, hv₂, hch₂⟩ := hstep l v₁ hlt hv₁
    have hch₂' := hch₂.mono (combineSpecs_bnd_ge_right own S modLoc ρ h₀ l)
    exact ⟨v₂, hv₂, Change.Holds.trans (Nat.le_refl _) hch₁ hch₂'⟩

/-- **A single `EffectSpec` step `S.Holds modLoc ρ h₁ h₂` with `S.Same modLoc ρ h₀ h₁`
and `h₀.length ≤ h₁.length` satisfies `S.bnd modLoc ρ h₀ l` at `h₀.length`**. -/
theorem effectSpec_step_at_entry {S : EffectSpec} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {h₀ h₁ h₂ : Heap} (hsame : S.Same modLoc ρ h₀ h₁) (hholds : S.Holds modLoc ρ h₁ h₂) :
    h₁.length ≤ h₂.length ∧
    ∀ l v, l < h₀.length → h₁[l]? = some v →
      ∃ v', h₂[l]? = some v' ∧ (S.bnd modLoc ρ h₀ l).Holds h₀.length v v' := by
  refine ⟨hholds.1, fun l v hlt hv₁ => ?_⟩
  obtain ⟨v', hv', hch⟩ := hholds.2 l v hv₁
  rw [hsame.2 l hlt] at hch
  exact ⟨v', hv', Change.Holds.trans hsame.1 (Change.Holds.refl _ _ _) hch⟩

/-- **Remapping slot indices in a `Footprints.Region`**, returning `none` if any
slot falls outside `f`. -/
def mapFootprintRegion (f : Nat → Option Nat) : Region → Option Region
  | .field x k => (f x).map (Region.field · k)
  | .fields x => (f x).map Region.fields
  | .cells x => (f x).map Region.cells
  | .viewBuffer x p => (f x).map (Region.viewBuffer · p)
  | .cls s => some (.cls s)
  | .allFields => some .allFields
  | .all => some .all
  | .path x p k => (f x).map (Region.path · p k)
  | .pathFields x p => (f x).map (Region.pathFields · p)
  | .pathCells x p => (f x).map (Region.pathCells · p)
  | .spine x p => (f x).map (Region.spine · p)
  | .elemSpines x p => (f x).map (Region.elemSpines · p)

def mapEffectRegion (f : Nat → Option Nat) : EffectRegion → Option EffectRegion
  | .base r => (mapFootprintRegion f r).map .base
  | .reach x acc => (f x).map (EffectRegion.reach · acc)
  | .modState => some .modState
  | .fields => some .fields

/-- Remap every entry of `sp` through `f`. Returns `none` if any entry cannot be
mapped (e.g. names an unmapped slot). -/
def mapEffectSpec (f : Nat → Option Nat) (sp : EffectSpec) : Option EffectSpec := do
  let entries ← sp.entries.mapM fun (r, c) => do
    let r' ← mapEffectRegion f r
    pure (r', c)
  pure { entries := entries, dflt := sp.dflt }

theorem mapFootprintRegion_mem {f : Nat → Option Nat} {r r' : Region}
    (hm : mapFootprintRegion f r = some r') {ρ₁ ρ₂ : Env}
    (hρ : ∀ x y, f x = some y → ρ₂ y = ρ₁ x) (h : Heap) (l : Nat) :
    r'.mem ρ₂ h l = r.mem ρ₁ h l := by
  cases r with
  | field x k =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | fields x =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | cells x =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | viewBuffer x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | cls s => cases hm; rfl
  | allFields => cases hm; rfl
  | all => cases hm; rfl
  | path x p k =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | pathFields x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | pathCells x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | spine x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]
  | elemSpines x p =>
    simp only [mapFootprintRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm; simp [Region.mem, hρ x y hy]

theorem mapEffectRegion_mem {f : Nat → Option Nat} {r r' : EffectRegion}
    (hm : mapEffectRegion f r = some r') {ρ₁ ρ₂ : Env}
    (hρ : ∀ x y, f x = some y → ρ₂ y = ρ₁ x) (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat) :
    r'.mem modLoc ρ₂ h l = r.mem modLoc ρ₁ h l := by
  cases r with
  | base b =>
    simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
    obtain ⟨b', hb', rfl⟩ := hm
    exact mapFootprintRegion_mem hb' hρ h l
  | reach x acc =>
    simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
    obtain ⟨y, hy, rfl⟩ := hm
    simp [EffectRegion.mem, CallEffects.reachMem, hρ x y hy]
  | modState => cases hm; rfl
  | fields => cases hm; rfl

theorem mapEffectSpec_bnd {f : Nat → Option Nat} {sp sp' : EffectSpec}
    (hm : mapEffectSpec f sp = some sp') {ρ₁ ρ₂ : Env}
    (hρ : ∀ x y, f x = some y → ρ₂ y = ρ₁ x) (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat) :
    sp'.bnd modLoc ρ₂ h l = sp.bnd modLoc ρ₁ h l := by
  unfold mapEffectSpec at hm
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
  obtain ⟨entries', hent, rfl⟩ := hm
  have hcov : ({ entries := entries', dflt := sp.dflt } : EffectSpec).cov modLoc ρ₂ h l =
      sp.cov modLoc ρ₁ h l := by
    simp only [EffectSpec.cov]
    have go : ∀ (es : List (EffectRegion × Change)) (es' : List (EffectRegion × Change)),
        es.mapM (fun (r, c) => (mapEffectRegion f r).bind fun r' => some (r', c)) = some es' →
        (es'.filter (fun p => p.1.mem modLoc ρ₂ h l)).map Prod.snd =
        (es.filter (fun p => p.1.mem modLoc ρ₁ h l)).map Prod.snd := by
      intro es
      induction es with
      | nil => intro es' h1; cases h1; rfl
      | cons e rest ih =>
        intro es' h1
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.pure_def, Option.some.injEq] at h1
        obtain ⟨⟨r', c'⟩, ⟨r'', hr'', heq⟩, rest', hrest, rfl⟩ := h1
        cases heq
        have hr_mem := mapEffectRegion_mem hr'' hρ modLoc h l
        simp only [List.filter_cons, hr_mem]
        split <;> simp [ih rest' hrest]
    exact go sp.entries entries' hent
  simp [EffectSpec.bnd, hcov]

/-! ## Section 4: `ClosureOrigin`, `ClosureTable`, `CallInst`, `SelfPoly`, and `Goal` -/

/-- Provenance of a closure object created by `.makeAt (.graph ...)` in a CFG. -/
structure ClosureOrigin where
  arity : Nat
  exprs : List Tm
  conts : List (ControlFlow.Continuation × Option ControlFlow.Target)
  start : Nat
  capSlots : List Nat
  kind : Invoke
  rest : Bool
  comp : ComponentTag
  deriving DecidableEq, Repr

/-- Per-node table mapping CFG slots to known inline closure origins. -/
structure ClosureTable where
  nodes : Array (List (Nat × ClosureOrigin)) := #[]
  deriving DecidableEq, Repr

def ClosureTable.at (t : ClosureTable) (l : Nat) : List (Nat × ClosureOrigin) :=
  t.nodes.getD l []

/-- One verified polymorphic call-site instantiation per effect variable. -/
inductive CallInstKind where
  /-- Callback omitted or proven `undefined`: `I _ _ h h' := h' = h`. -/
  | empty
  /-- Closed local effect `spec` (at caller CFG slots at the call node) checked
  against inline closure `polyCodeIdx` in `cbSlot`. -/
  | closed (spec : CallEffects.EffectSpec) (cbSlot : Nat) (polyCodeIdx : Nat)
  /-- Direct forwarding of enclosing HOF's effect variable `outerVar` (via
  callback param `cbLinkParam`), optionally discharging direct own-fields/spines
  of locally confined `freshOwnedSlots` via `Anchored` + inert callback params. -/
  | forwardVar (outerVar : Nat) (cbLinkParam : Nat) (freshOwnedSlots : List Nat := [])
  /-- Forwarding `Join<E_outerVar, extra>` through an inline wrapper closure
  `polyCodeIdx` in `cbSlot`. -/
  | joinInline (outerVar : Nat) (extra : CallEffects.EffectSpec) (cbSlot : Nat)
      (polyCodeIdx : Nat) (freshOwnedSlots : List Nat := [])
  deriving DecidableEq, Repr

/-- Verified instantiation record for one polymorphic `.invoke` node `node`. -/
structure CallInst where
  node : Nat
  insts : List CallInstKind
  resultSpec : CallEffects.EffectSpec
  pubSlots : List Nat := []
  width : Nat := 0
  deriving DecidableEq, Repr

/-- Per-node entry-link and module-owned provenance table:
- `links`: `(slot, entryPos)` pairs stating `ρ slot = entry entryPos`;
- `modOwned`: slots holding a `ConfinedOrFresh initial.length W₀` value;
- `maybeOwned`: `(slot, entryPos)` pairs stating either `ρ slot = entry entryPos`
  or every field location of `ρ slot` lies in `SelfPoly`'s `owned` set (e.g. a
  default-parameter merge `stats: Stats = { count: 0 }`). -/
structure EntryLinkNode where
  links : List (Nat × Nat) := []
  modOwned : List Nat := []
  maybeOwned : List (Nat × Nat) := []
  deriving DecidableEq, Repr, Inhabited

structure EntryLinkTable where
  nodes : Array EntryLinkNode := #[]
  deriving DecidableEq, Repr

def EntryLinkTable.at (t : EntryLinkTable) (l : Nat) : EntryLinkNode :=
  t.nodes.getD l {}

def EntryLinkNode.slotOf (n : EntryLinkNode) (entryPos : Nat) : Option Nat :=
  n.links.findSome? fun (s, e) => if e == entryPos then some s else none

/-- One bounded-callback call node inside a polymorphic HOF or `Join` wrapper. -/
structure CbCallNode where
  node : Nat
  cbVar : Nat
  cbSlot : Nat
  boundAtNode : CallEffects.EffectSpec
  pubSlots : List Nat := []
  deriving DecidableEq, Repr

/-- Specification for verifying a polymorphic HOF's or `Join` wrapper's own CFG
body (`Bound`, `Anch`, `Meet`, and `OwnStep`). -/
structure SelfPoly where
  pe : CallEffects.PolyEffect
  /-- `(effectVar, entrySlot)` pairs identifying the entry slot holding each
  callback parameter (or captured outer callback for a `Join` wrapper). -/
  cbEntrySlots : List (Nat × Nat) := []
  /-- Entry row position offset (`0` when entry frame starts with receiver at `0`,
  or `1` when receiverless so param `p` is at slot `p` instead of `p + 1`).
  Mapping row position `pos` to entry slot: `if receiverless then pos - 1 else pos`. -/
  receiverless : Bool := false
  links : EntryLinkTable := {}
  confined : EffectSpecCheck.ConfinedEntry := {}
  cbNodes : List CbCallNode := []
  /-- Per-node flag: `true` iff no bounded callback or forwarding poly call
  can have executed on any path from `start` to this node (so every location
  `h₀.length ≤ l < h.length` belongs to `owned₁`). -/
  beforeCb : Array Bool := #[]
  /-- Number of non-capture entry slots (receiver + formal params, or formal
  params alone when `receiverless = true`); slots `≥ nParams` are captures /
  `self` guaranteed `NoPrivRef` by any caller's `noLeak`. -/
  nParams : Nat := 0
  deriving DecidableEq, Repr

/-- Environment for evaluating a `@callbackRequires` precondition relative to an
arbitrary outer call environment `outerEnv` (`0` = outer receiver, `m + 1` = outer
argument `m`). Coincides with `CallEffects.callbackPreEnv` when `outerEnv = callEnv r args`. -/
def callbackPreEnvOf (arity : Nat) (outerEnv : Env) (r_cb : Tm) (args_cb : List Tm) : Env :=
  fun s =>
    if s == 0 then r_cb
    else if s ≤ arity then args_cb.getD (s - 1) .undef
    else outerEnv (s - arity)

theorem callbackPreEnvOf_callEnv (arity : Nat) (r : Tm) (args : List Tm) (r_cb : Tm) (args_cb : List Tm) :
    callbackPreEnvOf arity (CallEffects.callEnv r args) r_cb args_cb =
      CallEffects.callbackPreEnv arity args r_cb args_cb := by
  funext s
  unfold callbackPreEnvOf CallEffects.callbackPreEnv envOf
  have hlen : ∀ k (xs : List Tm), (CallArguments.parameters k xs).length = k := by
    intro k; induction k with
    | zero => intro xs; rfl
    | succ k ih => intro xs; cases xs <;> simp [CallArguments.parameters, ih]
  have hget : ∀ k (xs : List Tm) i, i < k → (CallArguments.parameters k xs)[i]? = some (xs.getD i .undef) := by
    intro k; induction k with
    | zero => intro _ _ hi; omega
    | succ k ih =>
      intro xs i hi
      cases xs with
      | nil =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [CallArguments.parameters, List.getElem?_cons_succ]
          exact ih [] i (by omega)
      | cons x xs =>
        cases i with
        | zero => rfl
        | succ i =>
          simp only [CallArguments.parameters, List.getElem?_cons_succ]
          exact ih xs i (by omega)
  cases s with
  | zero => rfl
  | succ s' =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, List.cons_append, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ]
    by_cases hle : s' + 1 ≤ arity
    · simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
      rw [List.getElem?_append_left (by rw [hlen]; omega), hget arity args_cb s' (by omega), Option.getD_some,
        List.getD_eq_getElem?_getD]
    · simp only [hle, ↓reduceIte]
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      simp only [CallEffects.callEnv, show s' + 1 - arity ≠ 0 by omega, ↓reduceIte, List.getD_eq_getElem?_getD]
      congr 2; omega

/-- What a callback parameter's optional `@callbackRequires` precondition states
against an outer call environment `outerEnv`. -/
def cbPreHoldsEnv (c : CallEffects.CallbackParamSpec) (outerEnv : Env)
    (r_cb : Tm) (args_cb : List Tm) (h : Heap) : Prop :=
  match c.callbackPre with
  | none => True
  | some (arity, facts) =>
      ∀ F ∈ facts,
        let ρ := callbackPreEnvOf arity outerEnv r_cb args_cb
        F.HoldsAt ⟨ρ, h⟩ ρ h

theorem cbPreHoldsEnv_callEnv (c : CallEffects.CallbackParamSpec) (r : Tm) (args : List Tm)
    (r_cb : Tm) (args_cb : List Tm) (h : Heap) :
    cbPreHoldsEnv c (CallEffects.callEnv r args) r_cb args_cb h ↔ c.PreHolds args r_cb args_cb h := by
  unfold cbPreHoldsEnv CallEffects.CallbackParamSpec.PreHolds
  cases c.callbackPre with
  | none => exact Iff.rfl
  | some p => simp only [callbackPreEnvOf_callEnv]

theorem cbPreHoldsEnv_of_env {c : CallEffects.CallbackParamSpec} {n : Nat}
    (hwf : c.preWf = true) (hb : c.preBelowRow n = true) {ρ₁ ρ₂ : Env}
    (heq : ∀ i, 1 ≤ i → i ≤ n → ρ₁ i = ρ₂ i) {r_cb : Tm} {args_cb : List Tm} {h : Heap} :
    cbPreHoldsEnv c ρ₁ r_cb args_cb h ↔ cbPreHoldsEnv c ρ₂ r_cb args_cb h := by
  unfold cbPreHoldsEnv
  cases hp : c.callbackPre with
  | none => exact Iff.rfl
  | some p =>
    rcases p with ⟨arity, facts⟩
    simp only [CallEffects.CallbackParamSpec.preWf, hp, Bool.and_eq_true, List.all_eq_true,
      List.isEmpty_iff] at hwf
    simp only [CallEffects.CallbackParamSpec.preBelowRow, hp, List.all_eq_true, decide_eq_true_eq] at hb
    refine forall_congr' fun F => imp_congr_right fun hF => ?_
    have hslot : ∀ s ∈ F.slots, callbackPreEnvOf arity ρ₁ r_cb args_cb s = callbackPreEnvOf arity ρ₂ r_cb args_cb s := by
      intro s hs
      have hle := hb F hF s hs
      unfold callbackPreEnvOf
      split
      · rfl
      · split
        · rfl
        · exact heq (s - arity) (by omega) (by omega)
    have hemp : F.entrySlots = [] := (hwf.2 F hF).1
    exact (HeapKnowledge.IndexFact.holdsAt_congr hslot).trans
      (HeapKnowledge.IndexFact.holdsAt_congr_entry rfl (fun s hs => by rw [hemp] at hs; cases hs))

/-- Entry environment typing generalized for `nonEscaping` callback slots `S`:
every non-scoped slot inhabits `meaning G T`, while every slot in `S` inhabits
`CallEffects.ScopedArg (meaning G T)`. Reduces to `EnvOk` when `S = []`. -/
def ScopedEnvOk {ι : Type} (G : NormalGraph ι) (S : List Nat) (Γ : List (Ty ι))
    (ρ : Env) (n : Nat) (W : WorldT n) : Prop :=
  (∀ x, Scoped 0 (ρ x)) ∧
  ∀ x T, Γ[x]? = some T →
    if S.contains x then CallEffects.ScopedArg (meaning G T) n W (ρ x)
    else meaning G T n W (ρ x)

theorem ScopedEnvOk.of_envOk {ι : Type} {G : NormalGraph ι} {S : List Nat} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} (h : EnvOk G Γ ρ n W) :
    ScopedEnvOk G S Γ ρ n W := by
  refine ⟨h.1, fun x T hx => ?_⟩
  split
  · exact Or.inl (h.2 x T hx)
  · exact h.2 x T hx

theorem ScopedEnvOk.to_envOk {ι : Type} {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} (h : ScopedEnvOk G [] Γ ρ n W) :
    EnvOk G Γ ρ n W :=
  ⟨h.1, fun x T hx => by simpa using h.2 x T hx⟩

theorem ScopedEnvOk.transfer {ι : Type} {G : NormalGraph ι} {S : List Nat} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} (h : ScopedEnvOk G S Γ ρ n W)
    {j : Nat} (hj : j ≤ n) {U : WorldT j} (hx : WExt (trunc j hj W) U) :
    ScopedEnvOk G S Γ ρ j U := by
  refine ⟨h.1, fun x T hT => ?_⟩
  have h1 := h.2 x T hT
  by_cases hsc : S.contains x = true
  · simp only [hsc, ↓reduceIte] at h1 ⊢
    exact (CallEffects.ScopedArg.adm (meaning_adm G T)).transfer h1 j hj U hx
  · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    exact (meaning_adm G T).transfer h1 j hj U hx

def SelfPoly.isBeforeCb (sp : SelfPoly) (l : Nat) : Bool :=
  sp.beforeCb.getD l false

/-- Entry slot indices holding `nonEscaping` callbacks in `sp`. -/
def SelfPoly.scopedEntrySlots (sp : SelfPoly) : List Nat :=
  (sp.cbEntrySlots.filter fun p =>
    sp.pe.callbacks.any fun c =>
      c.nonEscaping && c.effectVar == p.1 &&
      ((if sp.receiverless then c.param else c.param + 1) == p.2 || p.2 ≥ sp.nParams)).map (·.2)

/-- Callback preconditions in `sp` applicable to entry-callback pair `p = (effectVar, entrySlot)`. -/
def SelfPoly.cbPreHolds (sp : SelfPoly) (p : Nat × Nat) (outerEnv : Env)
    (r_c : Val) (args_c : List Val) (h : Heap) : Prop :=
  ∀ c ∈ sp.pe.callbacks, c.effectVar = p.1 →
    ((if sp.receiverless then c.param else c.param + 1) = p.2 ∨ sp.nParams ≤ p.2) →
    cbPreHoldsEnv c outerEnv r_c args_c h

/-- Whether entry slot `j` is an own-step capture slot: `sp.nParams ≤ j < nEntry`
and `j` is not a bounded callback slot in `sp.cbEntrySlots` (bounded callbacks
are invoked through `I_outer`, not leaked by `OwnStep`). -/
def isOwnCaptureSlot (sp : SelfPoly) (nEntry j : Nat) : Bool :=
  sp.nParams ≤ j && j < nEntry && !sp.cbEntrySlots.any (·.2 == j)

/-- Whether type `S` has at least one plain `.arrs` clause (so a diverging
callable `loopFnAt oid` inhabits `meaning G S`). -/
def hasArrsClause {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (S : Ty ι) : Bool :=
  S.any fun i => G.plain i && (G.clauses i).any fun
    | .arrs _ _ => true
    | _ => false

theorem hasArrsClause_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (S : Ty ι) :
    hasArrsClause (reassign G η) S = hasArrsClause G S := rfl

/-- Whether a node is a scoped inline closure allocation `.makeAt (.graph ... .call false _) ns xs`
with pure-nullish field initializers and callable result type (`hasArrsClause`). -/
def isScopedMake {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (c : PointClaim ι) (node : Node) : Bool :=
  match node.expression with
  | .makeAt (.graph _ _ _ _ _ .call false _) ns xs =>
      ns.length == xs.length && ns.all (· != CallArguments.arraySpineField) &&
      xs.all (fun x => x == .nul || x == .undef) &&
      ProgramCertificates.checkScope c.context.length node.expression &&
      hasArrsClause G c.type
  | _ => false

theorem isScopedMake_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (c : PointClaim ι) (node : Node) :
    isScopedMake (reassign G η) c node = isScopedMake G c node := rfl

/-- Per-node list of CFG slots currently holding scoped (`nonEscaping`)
callbacks or closures capturing them. -/
structure ScopedTable where
  slots : Array (List Nat) := #[]
  deriving DecidableEq, Repr

def ScopedTable.at (st : ScopedTable) (l : Nat) : List Nat :=
  st.slots.getD l []

/-- Top-level goal passed to `SinglePass.run` when verifying a polymorphic HOF
or a unit calling polymorphic HOFs. -/
structure Goal where
  selfPoly : Option SelfPoly := none
  callInsts : List CallInst := []
  closures : ClosureTable := {}
  /-- Per-node scoped-callback slots (`checkNonEscaping`). -/
  scopedSlots : ScopedTable := {}
  /-- Scoped inline closure allocation nodes `(l_mk, polyCodeIdx)`. -/
  scopedMkNodes : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Whether an `EffectSpec` modifies only direct `Priv`-owned regions (keeping
every location outside `Priv` unchanged, so `FrameSpec.outside width holders`
is sound at the call even when `pubSlots` is empty). -/
def specOnlyPrivOwned (owned ownedArr : List Nat) (sp : CallEffects.EffectSpec) : Bool :=
  sp.dflt == .keep &&
  sp.entries.all fun (R, ch) =>
    ch == .keep ||
    match R with
    | .base (.field x fk) | .base (.path x [] fk) =>
        if fk == arraySpineKey then ownedArr.contains x else owned.contains x
    | .base (.fields x) | .base (.pathFields x []) => owned.contains x
    | .base (.spine x []) | .base (.cells x) | .base (.pathCells x []) => ownedArr.contains x
    | _ => false

/-- Frame specifications (`FrameSpec.modSpec`, plus `FrameSpec.outside` when
`resultSpec` modifies only `Priv`-owned regions) contributed by `Goal` at each
bounded-callback node and each polymorphic call node, combined with
`LocalConfinement.Table.framed` via `FrameSpec.coversUnion` (rule Meet). -/
def Goal.framedAt (g : Goal) (conf : Option LocalConfinement.Table) (l : Nat) :
    List Confinement.FrameSpec :=
  let (owned, ownedArr, fresh, holders) := match conf with
    | some c => ((c.at l).owned, (c.at l).ownedArr, (c.at l).freshFields, (c.at l).holders)
    | none => ([], [], [], [])
  match g.callInsts.find? (·.node == l) with
  | some ci =>
      let base := [Confinement.FrameSpec.modSpec ci.resultSpec ci.pubSlots owned ownedArr fresh []]
      if specOnlyPrivOwned owned ownedArr ci.resultSpec then
        base ++ [Confinement.FrameSpec.outside ci.width holders]
      else base
  | none =>
      match g.selfPoly with
      | none => []
      | some sp =>
          match sp.cbNodes.find? (·.node == l) with
          | some cb => [Confinement.FrameSpec.modSpec cb.boundAtNode cb.pubSlots owned ownedArr fresh []]
          | none => []

def Goal.framed (g : Goal) (conf : Option LocalConfinement.Table) :
    List (Nat × List Confinement.FrameSpec) :=
  let cbLs := match g.selfPoly with
    | none => []
    | some sp => sp.cbNodes.map (·.node)
  let instLs := g.callInsts.map (·.node)
  (cbLs ++ instLs).eraseDups.filterMap fun l =>
    let ss := g.framedAt conf l
    if ss.isEmpty then none else some (l, ss)

/-- Extra checked `EffectSpec` supplied by `Goal` at a polymorphic call node
(used by `LocalConfinement` to keep `OldPublicAt` across calls whose `resultSpec`
modifies only local/confined storage, e.g. `callerTwoCalls`). -/
def Goal.extraCallSpecAt (g : Goal) (l : Nat) : Option CallEffects.EffectSpec :=
  (g.callInsts.find? (·.node == l)).map (·.resultSpec)

/-! ## Section 5: `EffectSpec.Same` preservation & `InterleavedAt` anchoring/embedding -/

/-- Whether an `EffectRegion` `R` is provably disjoint from a `.reach x acc`
region when `x` is public (`isPublic x = true`) and roles are preserved. -/
def regionDisjointFromReach (R : EffectRegion) (x : Nat) (acc : List CallEffects.AccPath)
    (isPublic : Nat → Bool) : Bool :=
  match R with
  | .modState => isPublic x
  | .fields => false
  | .base r => regionDisjointReach r acc
  | .reach _ _ => false

/-- Whether `sp` keeps every location in `.reach x acc` (`sp.bnd modLoc ρ h l = .keep`
for every `l ∈ reachMem acc ρ h x`). -/
def specKeepsReach (sp : EffectSpec) (x : Nat) (acc : List CallEffects.AccPath)
    (isPublic : Nat → Bool) : Bool :=
  let covered := sp.entries.any fun (R, c) =>
    c == .keep && match R with
      | .reach x' acc' => x' == x && acc' == acc
      | _ => false
  (covered || sp.dflt == .keep) &&
  sp.entries.all fun (R, c) =>
    c == .keep || regionDisjointFromReach R x acc isPublic

theorem specKeepsReach_sound {n : Nat} {W : WorldT n} {h : Heap} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {sp : EffectSpec} {x : Nat} {acc : List CallEffects.AccPath} {isPublic : Nat → Bool}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ) (hwf : AccPath.prefixClosed acc = true)
    (hpub_mod : ∀ y l, isPublic y = true → reachMem acc ρ h y l = true → modLoc.modLoc l = false)
    (hk : specKeepsReach sp x acc isPublic = true)
    {l : Nat} (hm : reachMem acc ρ h x l = true) :
    sp.bnd modLoc ρ h l = .keep := by
  simp only [specKeepsReach, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨hcov_or_dflt, hall⟩ := hk
  have hall_keep : ∀ c ∈ sp.cov modLoc ρ h l, c = .keep := by
    intro c hc
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
    rcases hall (R, c') hmem with rfl | hdisj
    · rfl
    · cases R with
      | modState =>
        simp only [regionDisjointFromReach] at hdisj
        simp only [EffectRegion.mem] at hRm
        rw [hpub_mod x l hdisj hm] at hRm; cases hRm
      | fields =>
        simp [regionDisjointFromReach] at hdisj
      | base r =>
        simp only [regionDisjointFromReach] at hdisj
        exact False.elim (regionDisjointReach_sound hok hρ hρ hwf hdisj hRm hm)
      | reach _ _ =>
        simp [regionDisjointFromReach] at hdisj
  have hmax : ∀ cs : List Change, (∀ c ∈ cs, c = .keep) → CallEffects.maxChanges cs = .keep := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons d rest ih =>
      intro h1
      have hd : d = .keep := h1 d (by simp)
      have hr : CallEffects.maxChanges rest = .keep := ih (fun c hc => h1 c (by simp [hc]))
      change Change.max d (CallEffects.maxChanges rest) = .keep
      rw [hd, hr]; rfl
  unfold EffectSpec.bnd
  cases hcs : sp.cov modLoc ρ h l with
  | nil =>
    rcases hcov_or_dflt with ⟨⟨R, c⟩, hmem, rfl, hR⟩ | hdflt
    · cases R with
      | reach x' acc' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hR
        obtain ⟨rfl, rfl⟩ := hR
        have hmem_cov : Change.keep ∈ sp.cov modLoc ρ h l := by
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter]
          exact ⟨(.reach x' acc', .keep), ⟨hmem, hm⟩, rfl⟩
        rw [hcs] at hmem_cov; cases hmem_cov
      | _ => cases hR
    · exact hdflt
  | cons c cs =>
    apply hmax (c :: cs)
    intro c' hc'
    rw [← hcs] at hc'
    exact hall_keep c' hc'

/-- Whether every heap-reading entry of `B` is a prefix-closed `.reach x acc`
kept by `sp`, so any transition satisfying `sp.Holds` preserves `B.Same`. -/
def specPreservesSame (sp B : EffectSpec) (isPublic : Nat → Bool) : Bool :=
  B.wf && B.entries.all fun (R, _) =>
    regionReadsNoHeap R ||
    match R with
    | .reach x acc => specKeepsReach sp x acc isPublic
    | _ => false

theorem specPreservesSame_sound {n : Nat} {W : WorldT n} {h₀ h₁ h₂ : Heap}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {sp B : EffectSpec} {isPublic : Nat → Bool}
    (hok₁ : HeapOk n W h₁) (hρ : RootsOk W ρ)
    (hpub_mod : ∀ y acc l, isPublic y = true → reachMem acc ρ h₁ y l = true → modLoc.modLoc l = false)
    (hps : specPreservesSame sp B isPublic = true)
    (hsame : B.Same modLoc ρ h₀ h₁)
    (hstep : sp.Holds modLoc ρ h₁ h₂) :
    B.Same modLoc ρ h₀ h₂ := by
  simp only [specPreservesSame, Bool.and_eq_true, List.all_eq_true] at hps
  obtain ⟨hwfB, hall⟩ := hps
  refine ⟨Nat.le_trans hsame.1 hstep.1, fun l hlt => ?_⟩
  rw [← hsame.2 l hlt]
  have hcov : B.cov modLoc ρ h₂ l = B.cov modLoc ρ h₁ l := by
    simp only [EffectSpec.cov]
    congr 1
    apply List.filter_congr
    intro ⟨R, c⟩ hmem
    have h1 := hall (R, c) hmem
    rcases Bool.or_eq_true_iff.mp h1 with hnh | hrc
    · exact regionMem_of_noHeap hnh modLoc ρ h₁ h₂ l
    · cases R with
      | reach x acc =>
        have hwf_acc : AccPath.prefixClosed acc = true := by
          have := List.all_eq_true.mp hwfB (.reach x acc, c) hmem
          simpa [EffectRegion.wf] using this
        have hkeep : ∀ m, reachMem acc ρ h₁ x m = true → h₂[m]? = h₁[m]? := by
          intro m hm
          have hltm : m < h₁.length := reachMem_lt_length hok₁ hρ hwf_acc hm
          obtain ⟨v, hv⟩ : ∃ v, h₁[m]? = some v := ⟨h₁[m], List.getElem?_eq_getElem hltm⟩
          have hbnd := specKeepsReach_sound hok₁ hρ hwf_acc (fun y l' hp hr => hpub_mod y acc l' hp hr) hrc hm
          obtain ⟨v', hv', hch⟩ := hstep.2 m v hv
          rw [hbnd] at hch
          simp only [Change.Holds] at hch
          rw [hv', hv, hch]
        exact reachMem_stable hwf_acc hkeep l
      | _ => simp at hrc
  simp [EffectSpec.bnd, hcov]

/-- **Preservation of `ClosedOutRef` across `InterleavedAt`**: when `Priv₀` lies
below `h₀.length`, covers every non-`@state` `h₀`-old location that `own` may
mutate, satisfies `noLeak Priv₀`, and is unreachable from every callback,
`ClosedOutRef h (Priv₀ ∨ owned)` is maintained at every step. -/
theorem InterleavedAt.closedOut_preserved {own : EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {h₀ h : Heap} {noLeak : (Nat → Prop) → Prop} {owned : Nat → Prop}
    {Priv₀ : Nat → Prop}
    (hPriv_lt : ∀ l, Priv₀ l → l < h₀.length)
    (hPriv_cov : ∀ l, l < h₀.length → ¬ Priv₀ l → modLoc.modLoc l = false → (own.bnd modLoc ρ h₀ l).le .scalar = true)
    (hnoLeak : noLeak Priv₀)
    (hclosed₀ : CallEffects.ClosedOutRef h₀ Priv₀)
    (hI_len : ∀ k r args h₁ h₂, k < nVars → I k r args h₁ h₂ → h₁.length ≤ h₂.length)
    (hI_anch : ∀ k r args h₁ h₂ (P : Nat → Prop),
      k < nVars → (∀ l, P l → l < h₁.length) → (∀ l, Priv₀ l → P l) →
      (∀ l, P l → Priv₀ l ∨ h₀.length ≤ l) →
      CallEffects.ClosedOutRef h₁ P → I k r args h₁ h₂ →
      (∀ l, P l → h₂[l]? = h₁[l]?) ∧ CallEffects.ClosedOutRef h₂ P)
    (hint : InterleavedAt own I nVars modLoc ρ h₀ noLeak owned h) :
    CallEffects.ClosedOutRef h (fun l => Priv₀ l ∨ owned l) := by
  induction hint with
  | refl =>
    intro m hlt hnp v hv
    have hnp0 : ¬ Priv₀ m := fun hp => hnp (.inl hp)
    intro x hx l hdl hp
    rcases hp with hp0 | hf
    · exact hclosed₀ m hlt hnp0 v hv x hx l hdl hp0
    · exact hf
  | @ownStep owned₁ owned₂ h₁ h₂ _ hown ih =>
    intro m hlt2 hnp2 v hv2 x hx l hdl hp2
    have ih' : CallEffects.ClosedOutRef h₁ (fun l => Priv₀ l ∨ owned₁ l ∨ False) := by
      intro a ha hnp u hu y hy b hdb hp
      exact ih a ha (fun h => hnp (h.elim .inl (fun ho => .inr (.inl ho)))) u hu y hy b hdb
        (hp.elim .inl (fun h => h.elim .inr False.elim))
    obtain ⟨_, _, _, _, _, _, _, hcl_own⟩ := hown
    have hcl2 := hcl_own Priv₀ (fun _ => False) hPriv_lt (fun _ h => False.elim h) hPriv_cov hnoLeak ih'
    have hnp' : ¬ (Priv₀ m ∨ owned₂ m ∨ False) := by
      intro h; rcases h with h | h | h
      · exact hnp2 (.inl h)
      · exact hnp2 (.inr h)
      · exact h
    have hp2' : Priv₀ l ∨ owned₂ l ∨ False := by
      rcases hp2 with h | h
      · exact .inl h
      · exact .inr (.inl h)
    exact hcl2 m hlt2 hnp' v hv2 x hx l hdl hp2'
  | @cbStep owned₁ k r_cb args_cb h₁ h₂ h1 hk hI ih =>
    have hbd := InterleavedAt.owned_bounds hI_len h1
    have hlen1 := InterleavedAt.length_le hI_len h1
    refine (hI_anch k r_cb args_cb h₁ h₂ (fun l => Priv₀ l ∨ owned₁ l) hk ?_ (fun _ hp => .inl hp) ?_ ih hI).2
    · intro l hp
      rcases hp with hp0 | ho1
      · exact Nat.lt_of_lt_of_le (hPriv_lt l hp0) hlen1
      · exact (hbd l ho1).2
    · intro l hp
      rcases hp with hp0 | ho1
      · exact .inl hp0
      · exact .inr (hbd l ho1).1

/-! ## Section 6: Proved checkers (`ClosureTable`, `checkWithinBound`, `PolyCodeEntry`) -/

/-- Semantic invariant of a `ClosureTable` at CFG node `l`: every `(s, orig)`
entry guarantees that `ρ s` is a closure object whose code is `orig.code`
capturing `orig.capSlots.map ρ`. -/
def ClosureAt (ct : ClosureTable) (l : Nat) (ρ : Env) : Prop :=
  ∀ s orig, (s, orig) ∈ ct.at l →
    ∃ fs oid, ρ s = .objAt fs (.graph orig.arity orig.exprs orig.conts orig.start
      (orig.capSlots.map ρ) orig.kind orig.rest orig.comp) oid

/-- Map a single `ClosureOrigin` across an edge mapping `m?` (with `pushed`
indicating whether the edge pushed a result at slot 0). -/
def mapClosureOrigin (m? : Option (List Nat)) (pushed : Bool) (orig : ClosureOrigin) :
    Option ClosureOrigin := do
  let caps' ← orig.capSlots.mapM fun c =>
    let src := if pushed then c + 1 else c
    match m? with
    | none => some src
    | some ms => ms.idxOf? src
  pure { orig with capSlots := caps' }

/-- Check that every `(s', orig')` required at target `t.label` is backed by a
matching entry at `l` (or by a newly created `.makeAt (.graph ...)` at slot 0
when `pushed = true`). -/
def checkClosureEdge (expr : Tm) (pre : List (Nat × ClosureOrigin))
    (t : Target) (pushed : Bool) (post : List (Nat × ClosureOrigin)) : Bool :=
  let created? : Option ClosureOrigin := match expr with
    | .makeAt (.graph ar E K st caps k rest comp) _ _ =>
        match caps.mapM (fun c => match c with | .var i => some i | _ => none) with
        | some cs => some ⟨ar, E, K, st, cs, k, rest, comp⟩
        | none => none
    | _ => none
  let srcOf (s' : Nat) : Nat := slot t.mapping s'
  post.all fun (s', orig') =>
    let src := srcOf s'
    if pushed && src == 0 then
      match created? with
      | some orig =>
        orig.arity == orig'.arity && orig.exprs == orig'.exprs && orig.conts == orig'.conts &&
        orig.start == orig'.start && orig.kind == orig'.kind && orig.rest == orig'.rest &&
        orig.comp == orig'.comp &&
        orig.capSlots.length == orig'.capSlots.length &&
        (orig.capSlots.zip orig'.capSlots).all fun (c, c') =>
          let targetSrc := if pushed then c + 1 else c
          srcOf c' == targetSrc
      | none => false
    else
      let oldSlot := if pushed then src - 1 else src
      pre.any fun (s, orig) =>
        s == oldSlot &&
        orig.arity == orig'.arity && orig.exprs == orig'.exprs && orig.conts == orig'.conts &&
        orig.start == orig'.start && orig.kind == orig'.kind && orig.rest == orig'.rest &&
        orig.comp == orig'.comp &&
        orig.capSlots.length == orig'.capSlots.length &&
        (orig.capSlots.zip orig'.capSlots).all fun (c, c') =>
          let targetSrc := if pushed then c + 1 else c
          srcOf c' == targetSrc

/-- Check `ClosureTable` at start node (must be empty) and every visited node. -/
def checkClosureStart (ct : ClosureTable) (start : Nat) : Bool :=
  (ct.at start).isEmpty

def checkClosureNode (ct : ClosureTable) (l : Nat) (node : Node) : Bool :=
  let pre := ct.at l
  (LocalConfinement.normalExits node).all (fun (t, pushed) =>
    checkClosureEdge node.expression pre t pushed (ct.at t.label)) &&
  match node.handler with
  | none => true
  | some h => (ct.at h.label).isEmpty

theorem closureAt_of_start {ct : ClosureTable} {start : Nat} {ρ : Env}
    (h : checkClosureStart ct start = true) : ClosureAt ct start ρ := by
  intro s orig hm
  simp only [checkClosureStart, List.isEmpty_iff] at h
  rw [h] at hm; cases hm

private theorem zip_map_eq_of_srcOf {cs cs' : List Nat} {m? : Option (List Nat)}
    {pushed : Bool} {v : Val} {ρ : Env}
    (hlen : cs.length = cs'.length)
    (hall : ∀ p ∈ cs.zip cs',
      slot m? p.2 = (if pushed then p.1 + 1 else p.1)) :
    cs'.map (mapEnv m? (if pushed then push v ρ else ρ)) = cs.map ρ := by
  induction cs generalizing cs' with
  | nil =>
    cases cs' with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons c rest ih =>
    cases cs' with
    | nil => simp at hlen
    | cons c' rest' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hhd := hall (c, c') (by simp)
      have htl := ih hlen (fun p hp => hall p (by simp [hp]))
      simp only [List.map_cons, htl]
      congr 1
      change (if pushed then push v ρ else ρ) (slot m? c') = ρ c
      rw [hhd]
      cases pushed <;> simp [push]

private theorem makeAt_graph_eval {k : Nat} {h h' : Heap} {ar st : Nat} {E : List Tm}
    {K : List (ControlFlow.Continuation × Option ControlFlow.Target)}
    {caps : List Tm} {kind : Invoke} {rest : Bool} {comp : ComponentTag}
    {ns : List PropKey} {inits : List Tm} {v : Val}
    (hv : isVal v = true)
    (hsteps : Steps k h (.makeAt (.graph ar E K st caps kind rest comp) ns inits) h' v) :
    ∃ fs oid, v = .objAt fs (.graph ar E K st caps kind rest comp) oid := by
  induction k generalizing h inits with
  | zero =>
    cases hsteps; simp [isVal] at hv
  | succ k' ih =>
    cases hsteps with
    | next hs hrest =>
      cases hs with
      | makeArg _ _ _ => exact ih hrest
      | makeFields _ _ =>
        cases hrest with
        | refl => exact ⟨_, _, rfl⟩
        | next hs2 _ => exact False.elim (value_no_step (by simp [isVal]) hs2)

theorem checkClosureNode_sound_normal {ct : ClosureTable} {l : Nat} {node : Node}
    {ρ : Env} {h h' : Heap} {k : Nat} {v : Val}
    (hchk : checkClosureNode ct l node = true)
    (hat : ClosureAt ct l ρ)
    (hval : isVal v = true)
    (hsteps : Steps k h (instantiate 0 ρ node.expression) h' v) :
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      ClosureAt ct t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) := by
  simp only [checkClosureNode, Bool.and_eq_true, List.all_eq_true] at hchk
  intro t pushed hmem s' orig' hs'
  have hedge := List.all_eq_true.mp (hchk.1 (t, pushed) hmem) (s', orig') hs'
  dsimp only [checkClosureEdge] at hedge
  split at hedge
  · rename_i hpush0
    simp only [Bool.and_eq_true, beq_iff_eq] at hpush0
    obtain ⟨rfl, hsrc0⟩ := hpush0
    cases hexpr : node.expression with
    | makeAt cc ns inits =>
      rw [hexpr] at hedge
      cases cc with
      | graph ar E K st caps kind rest comp =>
        dsimp only at hedge
        split at hedge
        · rename_i orig horig
          split at horig
          · rename_i cs hcs
            simp only [Option.some.injEq] at horig
            subst horig
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hedge
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, he⟩, hk⟩, hst⟩, hkd⟩, hrst⟩, hcp⟩, hlen⟩, hzip⟩ := hedge
            have hcaps_eq : caps.map (instantiate 0 ρ) = cs.map ρ := by
              clear hexpr hsteps hlen hzip
              induction caps generalizing cs with
              | nil => cases hcs; rfl
              | cons c ct ih =>
                simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.pure_def, Option.some.injEq] at hcs
                obtain ⟨i, hi, rest', hrest', rfl⟩ := hcs
                cases c with
                | var j =>
                  simp at hi; subst hi
                  simp [instantiate, ih rest' hrest']
                | _ => cases hi
            rw [hexpr] at hsteps
            simp only [instantiate, instantiateArgs_eq_map, hcaps_eq] at hsteps
            obtain ⟨fs, oid, hv_eq⟩ := makeAt_graph_eval hval hsteps
            refine ⟨fs, oid, ?_⟩
            change (if true = true then push v ρ else ρ) (slot t.mapping s') = _
            have hcap_map := zip_map_eq_of_srcOf (m? := t.mapping) (pushed := true) (v := v) (ρ := ρ) hlen hzip
            simp only [↓reduceIte] at hcap_map
            rw [hsrc0]
            simp only [↓reduceIte, push]
            rw [hcap_map, hv_eq, ha, he, hk, hst, hkd, hrst, hcp]
          · cases horig
        · cases hedge
      | _ => simp at hedge
    | _ => rw [hexpr] at hedge; simp at hedge
  · rename_i hnot0
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hedge
    obtain ⟨⟨s, orig⟩, hmem_pre, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_eq, ha⟩, he⟩, hk⟩, hst⟩, hkd⟩, hrst⟩, hcp⟩, hlen⟩, hzip⟩⟩ := hedge
    obtain ⟨fs, oid, hρs⟩ := hat s orig hmem_pre
    refine ⟨fs, oid, ?_⟩
    change (if pushed = true then push v ρ else ρ) (slot t.mapping s') = _
    have hcap_map := zip_map_eq_of_srcOf (m? := t.mapping) (pushed := pushed) (v := v) (ρ := ρ) hlen hzip
    rw [hcap_map, ← ha, ← he, ← hk, ← hst, ← hkd, ← hrst, ← hcp]
    cases pushed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs_eq ⊢
      rw [← hs_eq, hρs]
    | true =>
      simp only [↓reduceIte] at hs_eq ⊢
      have hne0 : slot t.mapping s' ≠ 0 := by
        intro h0; exact hnot0 (by simp [h0])
      cases hidx : slot t.mapping s' with
      | zero => exact absurd hidx hne0
      | succ k =>
        rw [hidx] at hs_eq
        simp only [Nat.add_sub_cancel] at hs_eq
        simp [push, ← hs_eq, hρs]

theorem checkClosureNode_sound_handler {ct : ClosureTable} {l : Nat} {node : Node}
    {h : Target} {ρ' : Env}
    (hchk : checkClosureNode ct l node = true)
    (hh : node.handler = some h) :
    ClosureAt ct h.label ρ' := by
  simp only [checkClosureNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  intro s orig hm
  rw [hchk.2] at hm; cases hm

/-! ## Section 7: `SafePostExcV` combinators, `invoke_noPrivRef`, `HeapScoped`, `InterleavedAt.embed` -/

/-- Intersect a `SafePostExcV` derivation with a world-independent heap postcondition
from another `SafePostExcV` on the exact same term and starting heap (via `Step.det`). -/
theorem safePostExcV_and_heap_post {Ξ T : Fam} {Q : WPost} {R : WExcV}
    {P : Heap → Val → Prop} :
    ∀ {n : Nat} {W₁ W₂ : WorldT n} {h : Heap} {t : Tm},
      SafePostExcV Ξ T Q R n W₁ h t →
      SafePostExcV (fun _ _ _ => True) (fun _ _ _ => True) (fun _ _ h' v => P h' v)
        (fun _ _ _ _ => True) n W₂ h t →
      SafePostExcV Ξ T (fun k V h' v => Q k V h' v ∧ P h' v) R n W₁ h t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h1 _; exact h1
  | succ n ih =>
    intro W₁ W₂ h t h1 h2
    obtain ⟨hrf1, h1⟩ := h1
    obtain ⟨_, h2⟩ := h2
    refine ⟨hrf1, ?_⟩
    rcases h1 with (⟨hv, hT, hQ⟩ | ⟨v, hra, hsc, hx, hR⟩) | ⟨U₁, h', t', hx1, hu1, step1, hh1, hs1⟩
    · rcases h2 with (⟨_, _, hP⟩ | ⟨v2, hra2, _, _, _⟩) | ⟨_, _, _, _, _, step2, _, _⟩
      · exact .inl (.inl ⟨hv, hT, hQ, hP⟩)
      · exact False.elim (by rw [raises_not_val hra2] at hv; cases hv)
      · exact False.elim (value_no_step hv step2)
    · exact .inl (.inr ⟨v, hra, hsc, hx, hR⟩)
    · rcases h2 with (⟨hv2, _, _⟩ | ⟨v2, hra2, _, _, _⟩) | ⟨U₂, h2', t2', _, _, step2, _, hs2⟩
      · exact False.elim (value_no_step hv2 step1)
      · exact False.elim (raises_no_step hra2 step1)
      · obtain ⟨rfl, rfl⟩ := Step_det step1 step2
        exact .inr ⟨U₁, h', t', hx1, hu1, step1, hh1, ih hs1 hs2⟩

/-- Record the witnessing `Steps` sequence on normal termination of `SafePostExcV`. -/
theorem safePostExcV_with_steps {Ξ T : Fam} {Q : WPost} {R : WExcV} :
    ∀ {n : Nat} {W : WorldT n} {h : Heap} {t : Tm},
      SafePostExcV Ξ T Q R n W h t →
      SafePostExcV Ξ T (fun k V h' v => Q k V h' v ∧ ∃ steps, isVal v = true ∧ Steps steps h t h' v) R n W h t := by
  intro n
  induction n with
  | zero => intro _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, hT, hQ⟩ | ⟨v, hra, hsc, hx, hR⟩) | ⟨U, h', t', hx, hu, step, hh, hs'⟩
    · exact .inl (.inl ⟨hv, hT, hQ, 0, hv, .refl⟩)
    · exact .inl (.inr ⟨v, hra, hsc, hx, hR⟩)
    · refine .inr ⟨U, h', t', hx, hu, step, hh, SafePostExcV.weaken ?_ (fun _ _ _ _ h => h) (ih hs')⟩
      intro _ _ h'' v ⟨hQ, steps, hv, hst⟩
      exact ⟨hQ, steps + 1, hv, .next step hst⟩

private theorem tmValsArgs_mem_iff {xs : List Tm} {v : Val} :
    v ∈ CallEffects.tmValsArgs xs ↔ ∃ x ∈ xs, v ∈ CallEffects.tmVals x := by
  induction xs with
  | nil => simp [CallEffects.tmValsArgs]
  | cons a rest ih =>
    simp only [CallEffects.tmValsArgs, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨x, hx, hv⟩)
      · exact ⟨a, .inl rfl, h⟩
      · exact ⟨x, .inr hx, hv⟩
    · rintro ⟨x, rfl | hx, hv⟩
      · exact .inl hv
      · exact .inr ⟨x, hx, hv⟩

private theorem tmVals_parameters {n : Nat} {args : List Tm} {x : Val}
    (hx : x ∈ CallEffects.tmValsArgs (CallArguments.parameters n args)) :
    x ∈ CallEffects.tmValsArgs args := by
  induction n generalizing args with
  | zero => simp [CallArguments.parameters, CallEffects.tmValsArgs] at hx
  | succ n ih =>
    cases args with
    | nil =>
      simp only [CallArguments.parameters, CallEffects.tmValsArgs, CallEffects.tmVals, List.nil_append] at hx
      exact ih hx
    | cons a rest =>
      simp only [CallArguments.parameters, CallEffects.tmValsArgs, List.mem_append] at hx ⊢
      rcases hx with h1 | h2
      · exact .inl h1
      · exact .inr (ih h2)

/-- **Every `CallArguments.Invoke` preserves `NoPrivRef`**: if `cb`, `r`, and
every actual argument hold no reference into `Priv`, then the invoked term `res`
holds no reference into `Priv`. -/
theorem invoke_noPrivRef {Priv : Nat → Prop} {cb r : Val} {args : List Val} {res : Tm}
    (hi : CallArguments.Invoke ⟨cb, r, args⟩ res)
    (hcb : CallEffects.NoPrivRef Priv cb)
    (hr : CallEffects.NoPrivRef Priv r)
    (hargs : ∀ a ∈ args, CallEffects.NoPrivRef Priv a) :
    CallEffects.NoPrivRef Priv res := by
  cases hi with
  | @bound fs target r₀ pre oid _ _ =>
    intro x hx l hdl
    simp only [CallEffects.tmVals, List.mem_append] at hx
    rcases hx with (ht | hr0) | hpa
    · exact hcb x (by simp [CallEffects.tmVals, ht]) l hdl
    · exact hcb x (by simp [CallEffects.tmVals, hr0]) l hdl
    · rw [tmValsArgs_mem_iff] at hpa
      obtain ⟨a, ha, hxa⟩ := hpa
      rcases List.mem_append.mp ha with hp | hag
      · exact hcb x (by simp [CallEffects.tmVals, tmValsArgs_mem_iff]; right; right; right; exact ⟨a, hp, hxa⟩) l hdl
      · exact hargs a hag x hxa l hdl
  | @graph r args fs ar E K st caps kind rest comp oid _ _ _ =>
    intro x hx l hdl
    have hE : ∀ y ∈ CallEffects.tmValsArgs E, ∀ m, CallEffects.valDirectLoc y m → ¬ Priv m :=
      fun y hy => hcb y (by simp [CallEffects.tmVals, hy])
    have hcaps : ∀ y ∈ CallEffects.tmValsArgs caps, ∀ m, CallEffects.valDirectLoc y m → ¬ Priv m :=
      fun y hy => hcb y (by simp [CallEffects.tmVals, hy])
    have hargsAll : ∀ y ∈ CallEffects.tmValsArgs args, ∀ m, CallEffects.valDirectLoc y m → ¬ Priv m := by
      intro y hy
      obtain ⟨a, ha, hya⟩ := tmValsArgs_mem_iff.mp hy
      exact hargs a ha y hya
    unfold CallArguments.graphEntry at hx
    cases rest with
    | false =>
      simp only [CallEffects.tmVals, List.append_nil, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact hE x h1 l hdl
      · rw [tmValsArgs_mem_iff] at h2
        obtain ⟨a, ha, hxa⟩ := h2
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hr x hxa l hdl
        · rcases List.mem_append.mp ha with hp | hcs
          · exact hargsAll x (tmVals_parameters (tmValsArgs_mem_iff.mpr ⟨a, hp, hxa⟩)) l hdl
          · rcases List.mem_append.mp hcs with hc | hself
            · exact hcaps x (tmValsArgs_mem_iff.mpr ⟨a, hc, hxa⟩) l hdl
            · simp only [List.mem_singleton] at hself; subst hself; exact hcb x hxa l hdl
    | true =>
      simp only [CallEffects.tmVals, List.append_nil, List.mem_append] at hx
      rcases hx with h1 | (h2 | h3)
      · have hdrop : ∀ y ∈ CallEffects.tmValsArgs (args.drop ar), y ∈ CallEffects.tmValsArgs args := by
          intro y hy
          obtain ⟨a, ha, hya⟩ := tmValsArgs_mem_iff.mp hy
          exact tmValsArgs_mem_iff.mpr ⟨a, List.mem_of_mem_drop ha, hya⟩
        exact hargsAll x (hdrop x h1) l hdl
      · exact hE x h2 l hdl
      · rw [tmValsArgs_mem_iff] at h3
        obtain ⟨a, ha, hxa⟩ := h3
        rcases List.mem_cons.mp ha with rfl | ha
        · simp [CallEffects.tmVals] at hxa
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact hr x hxa l hdl
          · rcases List.mem_append.mp ha with hp | hcs
            · exact hargsAll x (tmVals_parameters (tmValsArgs_mem_iff.mpr ⟨a, hp, hxa⟩)) l hdl
            · rcases List.mem_append.mp hcs with hc | hself
              · exact hcaps x (tmValsArgs_mem_iff.mpr ⟨a, hc, hxa⟩) l hdl
              · simp only [List.mem_singleton] at hself; subst hself; exact hcb x hxa l hdl

/-- Every `HeapOk` heap is `HeapScoped`: every stored value references only
locations `< h.length`. -/
theorem heapScoped_of_heapOk {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h) :
    CallEffects.HeapScoped h := by
  intro m _ v hv x hx l hdl
  have hrf : RefsOk W v := hok.refs_at hv
  have hmem_vals : x ∈ TolerantFrames.Reach.vals TolerantFrames.Reach.allC TolerantFrames.Reach.Realm.all true true v := by
    rw [← tmVals_eq_vals]; exact hx
  have hrfx : TolerantFrames.Reach.RefsOkN W x :=
    TolerantFrames.Reach.vals_refsOkN (TolerantFrames.Reach.RefsOk.refsOkN hrf) hmem_vals
  have hlen : (roles W).length = h.length := by
    have := hok.1.1; simp [roles, toList] at this ⊢; omega
  have lt_of_role : ∀ {r}, roleAt W l = some r → l < h.length := by
    intro r hr
    rw [← hlen]
    exact (List.getElem?_eq_some_iff.mp hr).1
  rcases hdl with ⟨fs, c, i, k, rfl, hlk⟩ | ⟨fs, f, len, i, rfl⟩ | ⟨ls, rfl, hmem⟩ | ⟨f, buf, cs, rfl, hmem⟩
  · have hsr := hrfx (.slot k l) (TolerantFrames.Reach.slot_mem_refs (c := c) (i := i) (lookup_mem_pair hlk)) (by simp)
    simp only [RefOk] at hsr
    cases hr : roleAt W l with
    | none => rw [hr] at hsr; exact hsr.elim
    | some r => exact lt_of_role hr
  · have hsr := hrfx (.view l f len (fs.lookup arraySpineKey).isNone) (by simp [refs]) (by simp)
    simp only [RefOk] at hsr
    cases hrl : roleAt W l with
    | none => rw [hrl] at hsr; obtain ⟨_, _, hc⟩ := hsr.2; cases hc
    | some r => exact lt_of_role hrl
  · have hsr := hrfx (.elem l) (by simp [refs, spineRefs, hmem]) (by simp)
    simp only [RefOk] at hsr
    cases hrl : roleAt W l with
    | none => rw [hrl] at hsr; obtain ⟨_, hc⟩ := hsr; cases hc
    | some r => exact lt_of_role hrl
  · have hsr := hrfx (.elem l) (by simp [refs, hmem]) (by simp)
    simp only [RefOk] at hsr
    cases hrl : roleAt W l with
    | none => rw [hrl] at hsr; obtain ⟨_, hc⟩ := hsr; cases hc
    | some r => exact lt_of_role hrl

/-- **Embedding a nested `InterleavedAt` run into an enclosing `InterleavedAt`**. -/
theorem InterleavedAt.embed
    {own₁ own₂ : EffectSpec}
    {I₁ I₂ : Nat → Val → List Val → Heap → Heap → Prop}
    {n₁ n₂ : Nat} {modLoc₁ modLoc₂ : CallEffects.WorldPreds} {ρ₁ ρ₂ : Env}
    {h₀ h₁ h₂ : Heap} {noLeak₁ noLeak₂ : (Nat → Prop) → Prop} {owned₁ owned₂ : Nat → Prop}
    (hstart : InterleavedAt own₁ I₁ n₁ modLoc₁ ρ₁ h₀ noLeak₁ owned₁ h₁)
    (howned₁_lt : ∀ l, owned₁ l → l < h₁.length)
    (hlen01 : h₀.length ≤ h₁.length)
    (hI₂_len : ∀ k r args h_a h_b, k < n₂ → I₂ k r args h_a h_b → h_a.length ≤ h_b.length)
    (hown_le : ∀ l, l < h₀.length →
      (own₂.bnd modLoc₂ ρ₂ h₁ l).le (own₁.bnd modLoc₁ ρ₁ h₀ l) = true)
    (hown_keep : own₁.dflt = .keep → own₁.hasModState = false →
      own₂.dflt = .keep ∧ own₂.hasModState = false ∧
      ∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
        own₂.bnd modLoc₂ ρ₂ h₁ l = .keep)
    (hnoLeak_emb : ∀ (Priv Extra : Nat → Prop),
      (∀ l, Priv l → l < h₀.length) →
      (∀ l, Extra l → h₀.length ≤ l) →
      (∀ l, l < h₀.length → ¬ Priv l → modLoc₁.modLoc l = false → (own₁.bnd modLoc₁ ρ₁ h₀ l).le .scalar = true) →
      noLeak₁ Priv →
      (own₂.dflt = .keep ∧ own₂.hasModState = false ∧
        ∀ l, l < h₁.length → ¬ Priv l → ¬ owned₁ l → own₂.bnd modLoc₂ ρ₂ h₁ l = .keep) ∨
      (noLeak₂ (fun l => Priv l ∨ ((owned₁ l ∨ Extra l) ∧ l < h₁.length)) ∧
        ∀ l, l < h₁.length → ¬ (Priv l ∨ ((owned₁ l ∨ Extra l) ∧ l < h₁.length)) → modLoc₂.modLoc l = false →
          (own₂.bnd modLoc₂ ρ₂ h₁ l).le .scalar = true))
    (hcb_step : ∀ owned_cur k r args h_a h_b,
      k < n₂ →
      InterleavedAt own₁ I₁ n₁ modLoc₁ ρ₁ h₀ noLeak₁ owned_cur h_a →
      (∀ l, owned_cur l → l < h_a.length) →
      (∀ l, owned₁ l → owned_cur l) →
      (∀ l, l < h₁.length → owned_cur l → owned₁ l) →
      I₂ k r args h_a h_b →
      ∃ owned_next,
        (∀ l, owned_next l → l < h_b.length) ∧
        (∀ l, owned_cur l → owned_next l) ∧
        (∀ l, l < h₁.length → owned_next l → owned_cur l) ∧
        InterleavedAt own₁ I₁ n₁ modLoc₁ ρ₁ h₀ noLeak₁ owned_next h_b)
    (hrun : InterleavedAt own₂ I₂ n₂ modLoc₂ ρ₂ h₁ noLeak₂ owned₂ h₂) :
    ∃ owned_end,
      (∀ l, owned_end l → l < h₂.length) ∧
      (∀ l, owned₁ l ∨ owned₂ l → owned_end l) ∧
      (∀ l, l < h₁.length → owned_end l → owned₁ l) ∧
      InterleavedAt own₁ I₁ n₁ modLoc₁ ρ₁ h₀ noLeak₁ owned_end h₂ := by
  induction hrun with
  | refl =>
    exact ⟨owned₁, howned₁_lt, fun l h => h.elim id False.elim, fun _ _ ho => ho, hstart⟩
  | @ownStep owned₂_m owned₂_n h_a h_b h12 hown2 ih =>
    obtain ⟨owned_mid, hlt_mid, hsub_mid, hold_mid, hint_mid⟩ := ih
    obtain ⟨hsc2, hlen2, hmod2, hkeep2, hmono2, hnew2, hdef2, hcl2⟩ := hown2
    have hlen1a := InterleavedAt.length_le hI₂_len h12
    let owned_next : Nat → Prop := fun l => owned_mid l ∨ (owned₂_n l ∧ h_a.length ≤ l ∧ l < h_b.length)
    have hown1 : own₁.OwnStep modLoc₁ ρ₁ h₀ owned_mid owned_next h_a h_b noLeak₁ := by
      refine ⟨hsc2, hlen2, ?_, ?_, fun _ => .inl, fun _ h => h.elim .inl (fun ⟨_, hr⟩ => .inr hr), ?_, ?_⟩
      · intro l v hlt0 hva
        obtain ⟨v', hvb, hch2⟩ := hmod2 l v (Nat.lt_of_lt_of_le hlt0 hlen01) hva
        have hch1 := hch2.mono (hown_le l hlt0)
        exact ⟨v', hvb, Change.Holds.trans hlen01 (Change.Holds.refl _ _ _) hch1⟩
      · intro l hlta hk0 hd1 hm1 hno_mid
        obtain ⟨hd2, hm2, hk2⟩ := hown_keep hd1 hm1
        have hno1 : ¬ owned₁ l := fun ho => hno_mid (hsub_mid l (.inl ho))
        have hno2 : ¬ owned₂_m l := fun ho => hno_mid (hsub_mid l (.inr ho))
        apply hkeep2 l hlta _ hd2 hm2 hno2
        intro hlt1
        if hlt0 : l < h₀.length then
          have hle := hown_le l hlt0
          rw [hk0 hlt0] at hle
          cases h2b : own₂.bnd modLoc₂ ρ₂ h₁ l <;> simp [h2b, Change.le, Change.rank] at hle ⊢
        else
          exact hk2 l (Nat.le_of_not_lt hlt0) hlt1 hno1
      · intro hd1 hm1 l hge hlt
        obtain ⟨hd2, hm2, _⟩ := hown_keep hd1 hm1
        exact .inr ⟨hdef2 hd2 hm2 l hge hlt, hge, hlt⟩
      · intro Priv Extra hPlt hEge hPcov hnl1 hcl_a
        rcases hnoLeak_emb Priv Extra hPlt (fun l he => (hEge l he).1) hPcov hnl1 with ⟨hd2, hm2, hall_keep⟩ | ⟨hnl2, hcov2⟩
        · intro m hltb hnpb v hvb
          have hma : m < h_a.length :=
            if h : m < h_a.length then h
            else False.elim (hnpb (.inr (.inl (.inr ⟨hdef2 hd2 hm2 m (Nat.le_of_not_lt h) hltb, Nat.le_of_not_lt h, hltb⟩))))
          have hnpP : ¬ Priv m := fun hp => hnpb (.inl hp)
          have hnpM : ¬ owned_mid m := fun hm => hnpb (.inr (.inl (.inl hm)))
          have hnpE : ¬ Extra m := fun he => hnpb (.inr (.inr he))
          have hno1 : ¬ owned₁ m := fun ho => hnpM (hsub_mid m (.inl ho))
          have hno2 : ¬ owned₂_m m := fun ho => hnpM (hsub_mid m (.inr ho))
          have hkeep_m : h_b[m]? = h_a[m]? :=
            hkeep2 m hma (fun hlt1 => hall_keep m hlt1 hnpP hno1) hd2 hm2 hno2
          rw [hkeep_m] at hvb
          intro x hx l hdl hpl
          rcases hpl with hp | (hm | ⟨_, hgea, _⟩) | he
          · exact hcl_a m hma (fun h => h.elim hnpP (fun h' => h'.elim hnpM hnpE)) v hvb x hx l hdl (.inl hp)
          · exact hcl_a m hma (fun h => h.elim hnpP (fun h' => h'.elim hnpM hnpE)) v hvb x hx l hdl (.inr (.inl hm))
          · have hltl := hsc2 m hma v hvb x hx l hdl
            omega
          · exact hcl_a m hma (fun h => h.elim hnpP (fun h' => h'.elim hnpM hnpE)) v hvb x hx l hdl (.inr (.inr he))
        · let Priv' : Nat → Prop := fun l => Priv l ∨ ((owned₁ l ∨ Extra l) ∧ l < h₁.length)
          let Extra' : Nat → Prop := fun l => (owned_mid l ∨ Extra l) ∧ h₁.length ≤ l
          have hPlt' : ∀ l, Priv' l → l < h₁.length := fun l hp =>
            hp.elim (fun h => Nat.lt_of_lt_of_le (hPlt l h) hlen01) (fun h => h.2)
          have hEge' : ∀ l, Extra' l → h₁.length ≤ l ∧ l < h_a.length := fun l ⟨hmo, hge⟩ =>
            ⟨hge, hmo.elim (hlt_mid l) (fun he => (hEge l he).2)⟩
          have hiff : ∀ l, (Priv' l ∨ owned₂_m l ∨ Extra' l) ↔ (Priv l ∨ owned_mid l ∨ Extra l) := by
            intro l
            constructor
            · rintro (hp | ho2 | ⟨hmo, _⟩)
              · rcases hp with hp | ⟨ho1 | he, _⟩
                · exact .inl hp
                · exact .inr (.inl (hsub_mid l (.inl ho1)))
                · exact .inr (.inr he)
              · exact .inr (.inl (hsub_mid l (.inr ho2)))
              · exact hmo.elim (fun hm => .inr (.inl hm)) (fun he => .inr (.inr he))
            · rintro (hp | hm | he)
              · exact .inl (.inl hp)
              · by_cases hlt1 : l < h₁.length
                · exact .inl (.inr ⟨.inl (hold_mid l hlt1 hm), hlt1⟩)
                · exact .inr (.inr ⟨.inl hm, Nat.le_of_not_lt hlt1⟩)
              · by_cases hlt1 : l < h₁.length
                · exact .inl (.inr ⟨.inr he, hlt1⟩)
                · exact .inr (.inr ⟨.inr he, Nat.le_of_not_lt hlt1⟩)
          have hcl_a' : CallEffects.ClosedOutRef h_a (fun l => Priv' l ∨ owned₂_m l ∨ Extra' l) := by
            intro a ha hnp u hu y hy b hdb hp
            exact hcl_a a ha (fun h => hnp ((hiff a).mpr h)) u hu y hy b hdb ((hiff b).mp hp)
          have hcl_b' := hcl2 Priv' Extra' hPlt' hEge' hcov2 hnl2 hcl_a'
          have hiff2 : ∀ l, (Priv' l ∨ owned₂_n l ∨ Extra' l) ↔ (Priv l ∨ owned_next l ∨ Extra l) := by
            intro l
            constructor
            · rintro (hp | ho2n | he)
              · rcases (hiff l).mp (.inl hp) with a | a | a
                · exact .inl a
                · exact .inr (.inl (.inl a))
                · exact .inr (.inr a)
              · rcases hnew2 l ho2n with ho2m | hnew
                · exact .inr (.inl (.inl (hsub_mid l (.inr ho2m))))
                · exact .inr (.inl (.inr ⟨ho2n, hnew⟩))
              · rcases (hiff l).mp (.inr (.inr he)) with a | a | a
                · exact .inl a
                · exact .inr (.inl (.inl a))
                · exact .inr (.inr a)
            · rintro (hp | (hm | ⟨ho2n, _⟩) | he)
              · rcases (hiff l).mpr (.inl hp) with a | a | a
                · exact .inl a
                · exact .inr (.inl (hmono2 l a))
                · exact .inr (.inr a)
              · rcases (hiff l).mpr (.inr (.inl hm)) with a | a | a
                · exact .inl a
                · exact .inr (.inl (hmono2 l a))
                · exact .inr (.inr a)
              · exact .inr (.inl ho2n)
              · rcases (hiff l).mpr (.inr (.inr he)) with a | a | a
                · exact .inl a
                · exact .inr (.inl (hmono2 l a))
                · exact .inr (.inr a)
          intro m hltb hnpb v hvb x hx l hdl hpl
          exact hcl_b' m hltb (fun h => hnpb ((hiff2 m).mp h)) v hvb x hx l hdl ((hiff2 l).mpr hpl)
    refine ⟨owned_next, ?_, ?_, ?_, .ownStep hint_mid hown1⟩
    · intro l hl
      rcases hl with hm | ⟨_, _, hltb⟩
      · exact Nat.lt_of_lt_of_le (hlt_mid l hm) hlen2
      · exact hltb
    · intro l hl
      rcases hl with ho1 | ho2n
      · exact .inl (hsub_mid l (.inl ho1))
      · rcases hnew2 l ho2n with ho2m | hnew
        · exact .inl (hsub_mid l (.inr ho2m))
        · exact .inr ⟨ho2n, hnew⟩
    · intro l hlt1 hl
      rcases hl with hm | ⟨_, hgea, _⟩
      · exact hold_mid l hlt1 hm
      · omega
  | @cbStep owned₂_m k r args h_a h_b h12 hk hI2 ih =>
    obtain ⟨owned_mid, hlt_mid, hsub_mid, hold_mid, hint_mid⟩ := ih
    obtain ⟨owned_next, hlt_next, hsub_next, hold_next, hint_next⟩ :=
      hcb_step owned_mid k r args h_a h_b hk hint_mid hlt_mid (fun l h => hsub_mid l (.inl h)) hold_mid hI2
    exact ⟨owned_next, hlt_next, fun l h => hsub_next l (hsub_mid l h), fun l hlt1 hn => hold_mid l hlt1 (hold_next l hlt1 hn), hint_next⟩

/-! ## Section 8: Generalized `EffectSpec.coversWith`, `regionDisjointAt`, and bound checks -/

/-- Sufficient check that `s₁` entails `s₂` given any sound region-disjointness
oracle `disj`. -/
def coversWith (disj : EffectRegion → EffectRegion → Bool) (s₁ s₂ : EffectSpec) : Bool :=
  s₁ == s₂ ||
  (s₁.entries.all (fun (r₁, c₁) =>
    c₁ == .keep ||
    s₂.entries.any (fun (r₂, c₂) => r₁.sub r₂ && c₁.le c₂) ||
    (c₁.le s₂.dflt && s₂.entries.all fun (r₂, c₂) => c₁.le c₂ || disj r₁ r₂)) &&
   s₁.dflt.le s₂.dflt &&
   s₂.entries.all fun (r₂, c₂) =>
     s₁.dflt.le c₂ || s₁.entries.any fun (r₁, _) => r₂.sub r₁)

theorem coversWith_sound {n : Nat} {W : WorldT n} {h : Heap} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {disj : EffectRegion → EffectRegion → Bool} {s₁ s₂ : EffectSpec}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ)
    (hdisj : ∀ r₁ r₂ l, l < h.length → disj r₁ r₂ = true → r₁.mem modLoc ρ h l = true → r₂.mem modLoc ρ h l = false)
    (hc : coversWith disj s₁ s₂ = true) (l : Nat) (hlt : l < h.length) :
    (s₁.bnd modLoc ρ h l).le (s₂.bnd modLoc ρ h l) = true := by
  have hcls := Footprints.intrinsicClasses_ok hok hρ
  simp only [coversWith, Bool.or_eq_true, beq_iff_eq] at hc
  rcases hc with rfl | hc
  · exact Change.le_refl _
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨h1, hdflt⟩, h2⟩ := hc
  unfold EffectSpec.bnd
  cases hcov1 : s₁.cov modLoc ρ h l with
  | nil =>
    cases hcov2 : s₂.cov modLoc ρ h l with
    | nil => exact hdflt
    | cons c₂ cs₂ =>
      have hc2_mem : c₂ ∈ s₂.cov modLoc ρ h l := by rw [hcov2]; simp
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc2_mem
      obtain ⟨⟨r₂, c₂'⟩, ⟨hmem2, hr2m⟩, rfl⟩ := hc2_mem
      have h2' := h2 (r₂, c₂') hmem2
      simp only [Bool.or_eq_true, List.any_eq_true] at h2'
      rcases h2' with hle | ⟨⟨r₁, c₁⟩, hmem1, hsub⟩
      · exact change_le_trans' hle (le_maxChanges_of_mem' (by simp))
      · have hr1m : r₁.mem modLoc ρ h l = true := EffectRegion.sub_sound hcls hsub hlt hr2m
        have hc1_mem : c₁ ∈ s₁.cov modLoc ρ h l :=
          List.mem_map.mpr ⟨(r₁, c₁), List.mem_filter.mpr ⟨hmem1, hr1m⟩, rfl⟩
        rw [hcov1] at hc1_mem; cases hc1_mem
  | cons c₁ cs₁ =>
    apply CallEffects.maxChanges_le_of_all
    intro c hc_mem
    rw [← hcov1] at hc_mem
    simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc_mem
    obtain ⟨⟨r₁, c₁'⟩, ⟨hmem1, hr1m⟩, rfl⟩ := hc_mem
    have h1' := h1 (r₁, c₁') hmem1
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      List.all_eq_true] at h1'
    rcases h1' with (rfl | ⟨⟨r₂, c₂⟩, hmem2, hsub, hle⟩) | ⟨hd, hall2⟩
    · cases s₂.cov modLoc ρ h l <;> simp [Change.le, Change.rank]
    · have hr2m : r₂.mem modLoc ρ h l = true := EffectRegion.sub_sound hcls hsub hlt hr1m
      have hc2_mem : c₂ ∈ s₂.cov modLoc ρ h l :=
        List.mem_map.mpr ⟨(r₂, c₂), List.mem_filter.mpr ⟨hmem2, hr2m⟩, rfl⟩
      cases hcov2 : s₂.cov modLoc ρ h l with
      | nil => rw [hcov2] at hc2_mem; cases hc2_mem
      | cons d ds =>
        rw [hcov2] at hc2_mem
        exact change_le_trans' hle (le_maxChanges_of_mem' hc2_mem)
    · cases hcov2 : s₂.cov modLoc ρ h l with
      | nil => exact hd
      | cons d ds =>
        have hd_mem : d ∈ s₂.cov modLoc ρ h l := by rw [hcov2]; simp
        simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hd_mem
        obtain ⟨⟨r₂, c₂⟩, ⟨hmem2, hr2m⟩, rfl⟩ := hd_mem
        rcases hall2 (r₂, c₂) hmem2 with hle | hdj
        · exact change_le_trans' hle (le_maxChanges_of_mem' (by simp))
        · have hf := hdisj r₁ r₂ l hlt hdj hr1m
          rw [hf] at hr2m; cases hr2m

/-- Whether `R` is a direct own-location region of an `owned`/`ownedArr`/`freshFields` slot. -/
def isLocalEffectRegion (owned ownedArr freshF : List Nat) : EffectRegion → Bool
  | .base r => Confinement.localRegion owned ownedArr freshF r
  | _ => false

/-- Whether `R` is a direct `Priv`-owned region (strictly inside `ConfinedAt`'s `Priv`). -/
def isPrivOwnedRegion (owned ownedArr : List Nat) : EffectRegion → Bool
  | .base (.field x fk) | .base (.path x [] fk) =>
      if fk == arraySpineKey then ownedArr.contains x else owned.contains x
  | .base (.fields x) | .base (.pathFields x []) => owned.contains x
  | .base (.spine x []) | .base (.cells x) | .base (.pathCells x []) => ownedArr.contains x
  | _ => false

/-- Root slot of an `EffectRegion` when all its locations are reachable from that slot. -/
def effectRegionRoot : EffectRegion → Option Nat
  | .base r => Confinement.regionRootOf r
  | .reach x _ => some x
  | .modState => none
  | .fields => none

/-- Sound region-disjointness oracle at a CFG node with `LocalConfinement` state
`(width, owned, ownedArr, freshF, holders, pub)`. -/
def regionDisjointAt (width : Nat) (owned ownedArr freshF holders pub : List Nat)
    (R₁ R₂ : EffectRegion) : Bool :=
  let isPub (R : EffectRegion) : Bool :=
    match effectRegionRoot R with | some x => pub.contains x | none => false
  let isNonHolder : EffectRegion → Bool
    | .base r => Confinement.outsideRegion width holders r
    | .reach x _ => x < width && !holders.contains x
    | .modState => false
    | .fields => false
  (R₁.wf && R₂.wf && R₁.disjoint R₂) ||
  (isLocalEffectRegion owned ownedArr freshF R₁ && isPub R₂) ||
  (isLocalEffectRegion owned ownedArr freshF R₂ && isPub R₁) ||
  (isPrivOwnedRegion owned ownedArr R₁ && isNonHolder R₂) ||
  (isPrivOwnedRegion owned ownedArr R₂ && isNonHolder R₁) ||
  (R₁ == .modState && isPub R₂) ||
  (R₂ == .modState && isPub R₁)

private theorem noPriv_stepVal {h : Heap} {Priv : Nat → Prop} (hcl : Confinement.ClosedOut h Priv)
    {s : String} {v w : Val} (hv : Confinement.NoPriv Priv v) (hw : w ∈ CallEffects.stepVal h s v) :
    Confinement.NoPriv Priv w := by
  unfold CallEffects.stepVal at hw
  split at hw
  · obtain ⟨opt, hopt, hval⟩ := List.mem_filterMap.mp hw
    cases opt with
    | none => cases hval
    | some loc =>
      simp only [Option.bind_some] at hval
      have hnp_loc : ¬ Priv loc :=
        Confinement.outsideRegion_not_priv (ρ := fun _ => v) (width := 1) (holders := [])
          hcl (fun _ _ _ => hv) (r := .cells 0) (by simp [Confinement.outsideRegion])
          (by simp [Region.mem, hopt])
      have hlt_loc : loc < h.length := (List.getElem?_eq_some_iff.mp hval).1
      exact hcl loc hlt_loc hnp_loc w hval
  · cases hlk : (Footprints.fieldsOf v).lookup (.str s) with
    | none => rw [hlk] at hw; cases hw
    | some loc =>
      rw [hlk] at hw
      dsimp only at hw
      cases hv' : h[loc]? with
      | none => rw [hv'] at hw; cases hw
      | some u =>
        rw [hv'] at hw
        simp only [List.mem_singleton] at hw; subst hw
        have hnp_loc : ¬ Priv loc := hv.of_next (a := .key (.str s)) hlk
        have hlt_loc : loc < h.length := (List.getElem?_eq_some_iff.mp hv').1
        exact hcl loc hlt_loc hnp_loc w hv'

private theorem noPriv_reachVals {h : Heap} {Priv : Nat → Prop} (hcl : Confinement.ClosedOut h Priv) :
    ∀ (p : List String) {v u : Val}, Confinement.NoPriv Priv v → u ∈ CallEffects.reachVals h v p →
      Confinement.NoPriv Priv u
  | [], _, _, hv, hu => by
      simp only [CallEffects.reachVals, List.foldl_nil, List.mem_singleton] at hu
      subst hu; exact hv
  | s :: rest, v, u, hv, hu => by
    have ⟨w, hw, hu'⟩ := (CallEffects.reachVals_append h v [s] rest u).mp hu
    have hw' : w ∈ CallEffects.stepVal h s v := by simpa [CallEffects.reachVals] using hw
    exact noPriv_reachVals hcl rest (noPriv_stepVal hcl hv hw') hu'

theorem noPriv_reachMem {h : Heap} {Priv : Nat → Prop} (hcl : Confinement.ClosedOut h Priv)
    {ρ : Env} {x : Nat} {acc : List CallEffects.AccPath} {l : Nat}
    (hx : Confinement.NoPriv Priv (ρ x)) (hm : CallEffects.reachMem acc ρ h x l = true) :
    ¬ Priv l := by
  simp only [CallEffects.reachMem, List.any_eq_true, List.contains_iff_mem] at hm
  obtain ⟨e, -, v, hvMem, hloc⟩ := hm
  have hdv : Confinement.NoPriv Priv v := noPriv_reachVals hcl e.path hx hvMem
  unfold CallEffects.accEntryLocs at hloc
  rcases List.mem_append.mp hloc with hf | ha
  · obtain ⟨f, -, hlk⟩ := List.mem_filterMap.mp hf
    exact hdv.of_next (a := .key (.str f)) hlk
  · split at ha
    · simp only [List.mem_append, Option.mem_toList, List.mem_filterMap, id_eq] at ha
      rcases ha with (hlk | hds) | ⟨o, ho, rfl⟩
      · exact hdv.of_next (a := .key arraySpineKey) hlk
      · exact hdv.of_next (a := .view) hds
      · exact Confinement.outsideRegion_not_priv (ρ := fun _ => v) (width := 1) (holders := [])
          hcl (fun _ _ _ => hdv) (r := .cells 0) (by simp [Confinement.outsideRegion])
          (by simp [Region.mem, ho])
    · cases ha

theorem privOwnedRegion_mem_priv {h : Heap} {ρ : Env} {owned ownedArr : List Nat}
    {Priv : Nat → Prop}
    (hof : Confinement.OwnedFields ρ owned Priv)
    (hoa : Confinement.OwnedArrays h ρ ownedArr Priv)
    {R : EffectRegion} (hp : isPrivOwnedRegion owned ownedArr R = true)
    {l : Nat} (hm : R.mem modLoc ρ h l = true) : Priv l := by
  cases R with
  | base r =>
    cases r with
    | field x fk =>
      simp only [isPrivOwnedRegion] at hp
      simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hm
      split at hp
      · rename_i heq
        have hfk : fk = arraySpineKey := by simpa using heq
        subst hfk
        have hx := List.contains_iff_mem.mp hp
        have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
          cases hρx : ρ x with
          | objAt fs c oid => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm; simp [HeapKnowledge.elementsOf, hm]
          | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
        exact (hoa x hx).1 l hel
      · rename_i hne
        have hne' : fk ≠ arraySpineKey := fun h => hne (by simp [h])
        exact hof x (List.contains_iff_mem.mp hp) l (by
          simp only [Footprints.fieldLocs, List.mem_map, List.mem_filter]
          exact ⟨(fk, l), ⟨lookup_mem_pair hm, by simp [hne']⟩, rfl⟩)
    | fields x =>
      simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
      simp only [EffectRegion.mem, Region.mem, List.elem_iff] at hm
      exact hof x hp l hm
    | spine x p =>
      cases p with
      | nil =>
        simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        exact (hoa x hp).1 l hm
      | cons _ _ => simp [isPrivOwnedRegion] at hp
    | cells x =>
      simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
      simp only [EffectRegion.mem, Region.mem, List.contains_iff_mem] at hm
      exact (hoa x hp).2 l hm
    | path x p fk =>
      cases p with
      | nil =>
        simp only [isPrivOwnedRegion] at hp
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        split at hp
        · rename_i heq
          have hfk : fk = arraySpineKey := by simpa using heq
          subst hfk
          have hx := List.contains_iff_mem.mp hp
          have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
            cases hρx : ρ x with
            | objAt fs c oid => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm; simp [HeapKnowledge.elementsOf, hm]
            | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
          exact (hoa x hx).1 l hel
        · rename_i hne
          have hne' : fk ≠ arraySpineKey := fun h => hne (by simp [h])
          exact hof x (List.contains_iff_mem.mp hp) l (by
            simp only [Footprints.fieldLocs, List.mem_map, List.mem_filter]
            exact ⟨(fk, l), ⟨lookup_mem_pair hm, by simp [hne']⟩, rfl⟩)
      | cons _ _ => simp [isPrivOwnedRegion] at hp
    | pathFields x p =>
      cases p with
      | nil =>
        simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, List.elem_iff] at hm
        exact hof x hp l hm
      | cons _ _ => simp [isPrivOwnedRegion] at hp
    | pathCells x p =>
      cases p with
      | nil =>
        simp only [isPrivOwnedRegion, List.contains_iff_mem] at hp
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
        exact (hoa x hp).2 l hm
      | cons _ _ => simp [isPrivOwnedRegion] at hp
    | _ => simp [isPrivOwnedRegion] at hp
  | _ => simp [isPrivOwnedRegion] at hp

theorem regionDisjointAt_sound {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {h₀ h : Heap}
    {ρ : Env} {conf : LocalConfinement.Table} {width : Nat → Nat} {node : Nat}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ)
    (hroles : ∀ m, m < h₀.length → roleAt W m = roleAt W₀ m)
    (hconf : LocalConfinement.ConfinedAt conf width node ρ h₀.length h)
    (hold : LocalConfinement.OldPublicAt conf node ρ W₀ h₀ h)
    {R₁ R₂ : EffectRegion}
    (hdj : regionDisjointAt (width node) (conf.at node).owned (conf.at node).ownedArr
      (conf.at node).freshFields (conf.at node).holders (conf.at node).publicSlots R₁ R₂ = true)
    {l : Nat} (hlt : l < h.length) (hm₁ : R₁.mem (CallEffects.WorldPreds.ofWorld W) ρ h l = true) :
    R₂.mem (CallEffects.WorldPreds.ofWorld W) ρ h l = false := by
  obtain ⟨Priv, hbd, hcl, hof, hoa, -, hhl⟩ := hconf
  have hpub_mem : ∀ R l', (match effectRegionRoot R with | some x => (conf.at node).publicSlots.contains x | none => false) = true →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h l' = true → ModuleOwnership.OldPublic W₀ h₀ l' := by
    intro R l' hp hRm
    cases hrt : effectRegionRoot R with
    | none => rw [hrt] at hp; cases hp
    | some x =>
      rw [hrt] at hp
      have hx_mem : x ∈ (conf.at node).publicSlots := List.contains_iff_mem.mp hp
      have hne : (conf.at node).publicSlots ≠ [] := fun he => by rw [he] at hx_mem; cases hx_mem
      obtain ⟨hocl, hox⟩ := hold.1 hne
      cases R with
      | base r =>
        exact ModuleOwnership.oldPublic_region_mem hocl (hox x hx_mem) r hrt hRm
      | reach y acc =>
        simp only [effectRegionRoot, Option.some.injEq] at hrt; subst hrt
        exact ModuleOwnership.oldPublic_reachMem hocl (hox y hx_mem) hRm
      | modState | fields => cases hrt
  have hlocal_ge : ∀ R l', isLocalEffectRegion (conf.at node).owned (conf.at node).ownedArr
      (conf.at node).freshFields R = true → R.mem (CallEffects.WorldPreds.ofWorld W) ρ h l' = true → h₀.length ≤ l' := by
    intro R l' hl hRm
    cases R with
    | base r => exact LocalConfinement.localRegion_mem_ge (fun l h => (hbd l h).1) hof hoa hold.2 (by simpa [isLocalEffectRegion] using hl) hRm
    | _ => cases hl
  have hnonh_not_priv : ∀ (R : EffectRegion) (l' : Nat),
      (match R with
        | .base r => Confinement.outsideRegion (width node) (conf.at node).holders r
        | .reach x _ => x < width node && !(conf.at node).holders.contains x
        | .modState => false
        | .fields => false) = true →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h l' = true → ¬ Priv l' := by
    intro R l' hnh hRm
    cases R with
    | base r =>
      exact Confinement.outsideRegion_not_priv hcl hhl hnh hRm
    | reach x acc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnh
      have hnot_h : x ∉ (conf.at node).holders := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at hnh; cases hnh.2
      exact noPriv_reachMem hcl (hhl x hnh.1 hnot_h) hRm
    | modState | fields => cases hnh
  cases hm₂ : R₂.mem (CallEffects.WorldPreds.ofWorld W) ρ h l with
  | false => rfl
  | true =>
    exfalso
    simp only [regionDisjointAt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdj
    rcases hdj with (((((⟨⟨hwf1, hwf2⟩, h0⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨rfl, h2⟩) | ⟨rfl, h2⟩
    · exact EffectRegion.disjoint_sound hok hρ hρ (CallEffects.WorldPreds.fieldOk_ofWorld W) hwf1 hwf2 h0 hlt hm₁ hm₂
    · have := hlocal_ge R₁ l h1 hm₁; have := (hpub_mem R₂ l h2 hm₂).1; omega
    · have := hlocal_ge R₂ l h1 hm₂; have := (hpub_mem R₁ l h2 hm₁).1; omega
    · exact hnonh_not_priv R₂ l h2 hm₂ (privOwnedRegion_mem_priv hof hoa h1 hm₁)
    · exact hnonh_not_priv R₁ l h2 hm₁ (privOwnedRegion_mem_priv hof hoa h1 hm₂)
    · have := ModuleOwnership.oldPublic_not_isConfined hroles (hpub_mem R₂ l h2 hm₂)
      simp only [EffectRegion.mem, CallEffects.WorldPreds.ofWorld] at hm₁; rw [this] at hm₁; cases hm₁
    · have := ModuleOwnership.oldPublic_not_isConfined hroles (hpub_mem R₁ l h2 hm₁)
      simp only [EffectRegion.mem, CallEffects.WorldPreds.ofWorld] at hm₂; rw [this] at hm₂; cases hm₂

/-- Drop `Priv`-owned heap-free `.keep` entries from `sp`; when an inline
callback is anchored (`cbSlot ∉ holders`, inert params), `AnchStep` preserves
every `Priv` location directly so `extra` only needs to be within the remaining
bound. -/
def stripPrivKeep (nc : LocalConfinement.NodeConf) (sp : CallEffects.EffectSpec) :
    CallEffects.EffectSpec :=
  { sp with entries := sp.entries.filter fun (R, ch) =>
      !(ch == .keep && regionReadsNoHeap R && isPrivOwnedRegion nc.owned nc.ownedArr R) }

/-- Check that `sub` is within `sup` at a CFG node with `LocalConfinement` state. -/
def checkWithinBound (width : Nat) (nc : LocalConfinement.NodeConf) (sub sup : EffectSpec) : Bool :=
  coversWith (regionDisjointAt width nc.owned nc.ownedArr nc.freshFields nc.holders nc.publicSlots) sub sup

theorem checkWithinBound_sound {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {h₀ h : Heap}
    {ρ : Env} {conf : LocalConfinement.Table} {width : Nat → Nat} {node : Nat}
    {sub sup : EffectSpec}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ)
    (hroles : ∀ m, m < h₀.length → roleAt W m = roleAt W₀ m)
    (hconf : LocalConfinement.ConfinedAt conf width node ρ h₀.length h)
    (hold : LocalConfinement.OldPublicAt conf node ρ W₀ h₀ h)
    (hchk : checkWithinBound (width node) (conf.at node) sub sup = true)
    (l : Nat) (hlt : l < h.length) :
    (sub.bnd (CallEffects.WorldPreds.ofWorld W) ρ h l).le (sup.bnd (CallEffects.WorldPreds.ofWorld W) ρ h l) = true :=
  coversWith_sound hok hρ (fun _ _ _ hlt' hdj hm => regionDisjointAt_sound hok hρ hroles hconf hold hdj hlt' hm) hchk l hlt

/-- Direct own-location `.keep` entries contributed by `freshOwnedSlots` under
`Anchored` + inert callback parameters. -/
def freshKeepEntries (owned ownedArr : List Nat) (freshOwnedSlots : List Nat) :
    List (EffectRegion × Change) :=
  freshOwnedSlots.flatMap fun s =>
    (if owned.contains s then [(.base (.fields s), .keep)] else []) ++
    (if ownedArr.contains s then [(.base (.spine s []), .keep), (.base (.cells s), .keep)] else [])

/-- Whether every access-path node in `acc_in` shifted by prefix `pfx` is covered
by an entry in `acc_out` (same path, superset of keys, array flag implied). -/
def accSubsetAt (pfx : List String) (acc_in acc_out : List CallEffects.AccPath) : Bool :=
  acc_in.all fun e =>
    acc_out.any fun e' =>
      e'.path == pfx ++ e.path &&
      e.keys.all (fun k => e'.keys.contains k) &&
      (!e.array || e'.array)

/-- Top-down search along proved `HeapLinks` (alias links and field-read links)
showing that `reach s_in acc_in` is a sub-reach of `reach s_out acc_out` (walking
from `curSlot` at `curPath`, initialized at `s_out`, `[]`). Every traversed field
read must be declared at `curPath` in `acc_out`, so keeping `reach s_out acc_out`
keeps every field link along the chain intact at every intermediate heap. -/
def subReachFrom (links : HeapLinks.Links) (acc_out : List CallEffects.AccPath)
    (s_in : Nat) (acc_in : List CallEffects.AccPath) : Nat → Nat → List String → Bool
  | 0, _, _ => false
  | fuel + 1, curSlot, curPath =>
    (curSlot == s_in && accSubsetAt curPath acc_in acc_out) ||
    links.any fun lk =>
      if lk.alias then
        (lk.cell == curSlot && subReachFrom links acc_out s_in acc_in fuel lk.value curPath) ||
        (lk.value == curSlot && subReachFrom links acc_out s_in acc_in fuel lk.cell curPath)
      else if !lk.optional && lk.cell == curSlot then
        match lk.field with
        | .str f =>
          f != "[*]" &&
          (acc_out.any fun e => e.path == curPath && e.keys.contains f) &&
          subReachFrom links acc_out s_in acc_in fuel lk.value (curPath ++ [f])
        | .sym _ => false
      else false

private theorem reachVals_append (h : Heap) (v : Val) (p q : List String) :
    CallEffects.reachVals h v (p ++ q) =
      (CallEffects.reachVals h v p).flatMap fun u => CallEffects.reachVals h u q := by
  unfold CallEffects.reachVals
  rw [List.foldl_append]
  have go : ∀ (q : List String) (vs : List Val),
      q.foldl (fun ws step => ws.flatMap (CallEffects.stepVal h step)) vs =
      vs.flatMap fun u => q.foldl (fun ws step => ws.flatMap (CallEffects.stepVal h step)) [u] := by
    intro q
    induction q with
    | nil => intro vs; simp
    | cons step rest ih =>
      intro vs
      simp only [List.foldl_cons]
      rw [ih (vs.flatMap (CallEffects.stepVal h step))]
      have h1 : ∀ u, rest.foldl (fun ws s => ws.flatMap (CallEffects.stepVal h s))
          ([u].flatMap (CallEffects.stepVal h step)) =
          (CallEffects.stepVal h step u).flatMap fun w =>
            rest.foldl (fun ws s => ws.flatMap (CallEffects.stepVal h s)) [w] := by
        intro u; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact ih _
      rw [List.flatMap_assoc]
      congr 1; funext u; exact (h1 u).symm
  exact go q (p.foldl (fun vs step => vs.flatMap (CallEffects.stepVal h step)) [v])

private theorem accEntryLocs_sub {h : Heap} {e e' : CallEffects.AccPath} {u : Val} {m : Nat}
    (hkeys : e.keys.all (fun k => e'.keys.contains k) = true)
    (harr : (!e.array || e'.array) = true)
    (hm : m ∈ CallEffects.accEntryLocs h e u) :
    m ∈ CallEffects.accEntryLocs h e' u := by
  simp only [CallEffects.accEntryLocs, List.mem_append, List.mem_filterMap] at hm ⊢
  rcases hm with ⟨k, hk, hlk⟩ | ha
  · left
    exact ⟨k, List.contains_iff_mem.mp (List.all_eq_true.mp hkeys k hk), hlk⟩
  · right
    cases he : e.array with
    | false => simp [he] at ha
    | true =>
      rw [he] at harr ha
      have he' : e'.array = true := by simpa using harr
      simpa [he'] using ha

theorem subReachFrom_sound {links : HeapLinks.Links} {acc_out acc_in : List CallEffects.AccPath}
    {s_out s_in : Nat} {ρ : Env} {h_s h₁ : Heap}
    (hlinks : HeapLinks.Holds links ρ h_s)
    (hkeep : ∀ lf, CallEffects.reachMem acc_out ρ h_s s_out lf = true → h₁[lf]? = h_s[lf]?) :
    ∀ fuel curSlot curPath,
      ρ curSlot ∈ CallEffects.reachVals h_s (ρ s_out) curPath →
      ρ curSlot ∈ CallEffects.reachVals h₁ (ρ s_out) curPath →
      subReachFrom links acc_out s_in acc_in fuel curSlot curPath = true →
      ∀ m, CallEffects.reachMem acc_in ρ h₁ s_in m = true →
        CallEffects.reachMem acc_out ρ h₁ s_out m = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [subReachFrom] at h
  | succ fuel ih =>
    intro curSlot curPath hmem_s hmem_1 hsub m hm_in
    simp only [subReachFrom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hsub
    rcases hsub with ⟨rfl, hacc⟩ | ⟨lk, hlk_mem, hstep⟩
    · simp only [CallEffects.reachMem, List.any_eq_true, List.contains_iff_mem] at hm_in ⊢
      obtain ⟨e, he_mem, u, hu_mem, hm_loc⟩ := hm_in
      have h1 := List.all_eq_true.mp hacc e he_mem
      obtain ⟨e', he'_mem, hcond⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hpath, hkeys⟩, harr⟩ := hcond
      refine ⟨e', he'_mem, u, ?_, accEntryLocs_sub hkeys harr hm_loc⟩
      rw [hpath, reachVals_append]
      exact List.mem_flatMap.mpr ⟨ρ curSlot, hmem_1, hu_mem⟩
    · have hlk := hlinks lk hlk_mem
      cases hal : lk.alias with
      | true =>
        rw [hal] at hstep
        simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hstep
        simp only [hal, ↓reduceIte] at hlk
        rcases hstep with ⟨rfl, hrec⟩ | ⟨rfl, hrec⟩
        · exact ih lk.value curPath (hlk ▸ hmem_s) (hlk ▸ hmem_1) hrec m hm_in
        · exact ih lk.cell curPath (hlk.symm ▸ hmem_s) (hlk.symm ▸ hmem_1) hrec m hm_in
      | false =>
        rw [hal] at hstep
        simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        split at hstep
        · rename_i hcf
          simp only [Bool.not_eq_true'] at hcf
          obtain ⟨hnotopt, rfl⟩ := hcf
          cases hfld : lk.field with
          | sym _ => rw [hfld] at hstep; cases hstep
          | str f =>
            rw [hfld] at hstep
            simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at hstep
            obtain ⟨⟨hne_star, ⟨e, he_mem, he_path, hf_in⟩⟩, hrec⟩ := hstep
            simp only [hal, Bool.false_eq_true, ↓reduceIte, hnotopt, hfld] at hlk
            obtain ⟨flds, cc, oid, lf, hobj, hlf_lk, hlf_val⟩ := hlk
            have hlf_fields : (Footprints.fieldsOf (ρ lk.cell)).lookup (.str f) = some lf := by
              simpa [hobj, Footprints.fieldsOf] using hlf_lk
            have hlf_reach : CallEffects.reachMem acc_out ρ h_s s_out lf = true := by
              simp only [CallEffects.reachMem, List.any_eq_true, List.contains_iff_mem]
              refine ⟨e, he_mem, ρ lk.cell, he_path ▸ hmem_s, ?_⟩
              simp only [CallEffects.accEntryLocs, List.mem_append, List.mem_filterMap]
              exact .inl ⟨f, hf_in, hlf_fields⟩
            have hlf_eq : h₁[lf]? = some (ρ lk.value) := (hkeep lf hlf_reach).trans hlf_val
            have hstep_s : ρ lk.value ∈ CallEffects.stepVal h_s f (ρ lk.cell) := by
              simp [CallEffects.stepVal, hne_star, hlf_fields, hlf_val]
            have hstep_1 : ρ lk.value ∈ CallEffects.stepVal h₁ f (ρ lk.cell) := by
              simp [CallEffects.stepVal, hne_star, hlf_fields, hlf_eq]
            have hmem_s' : ρ lk.value ∈ CallEffects.reachVals h_s (ρ s_out) (curPath ++ [f]) := by
              rw [reachVals_append]
              exact List.mem_flatMap.mpr ⟨ρ lk.cell, hmem_s, by simp [CallEffects.reachVals, hstep_s]⟩
            have hmem_1' : ρ lk.value ∈ CallEffects.reachVals h₁ (ρ s_out) (curPath ++ [f]) := by
              rw [reachVals_append]
              exact List.mem_flatMap.mpr ⟨ρ lk.cell, hmem_1, by simp [CallEffects.reachVals, hstep_1]⟩
            exact ih lk.value (curPath ++ [f]) hmem_s' hmem_1' hrec m hm_in
        · cases hstep

/-- Check that every entry of `B_outer` (augmented with `freshOwnedSlots` kept
by `Anchored` and sub-reach chains in `links`) is within `B_inner` (`B_outer.bnd ≤ B_inner.bnd`). -/
def checkForwardBound {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (cbParamTy : Ty ι) (cbSlot : Nat)
    (width : Nat) (nc : LocalConfinement.NodeConf)
    (freshOwnedSlots : List Nat) (B_outer B_inner : EffectSpec)
    (links : HeapLinks.Links := []) : Bool :=
  let freshOk := freshOwnedSlots.isEmpty ||
    (isInertCbParam G cbParamTy && cbSlot < width && !nc.holders.contains cbSlot &&
     freshOwnedSlots.all fun s => nc.owned.contains s || nc.ownedArr.contains s)
  -- No `.modState` / `.fields` divergence above `h₀.length`:
  let noModDiv :=
    !B_outer.entries.any (fun (R, _) => R == .modState || R == .fields) &&
    !B_inner.entries.any (fun (R, _) => R == .modState || R == .fields)
  -- For `¬ Priv l`, `B_outer.bnd ≤ B_inner.bnd` at ANY heap `h_a` keeping `B_outer`'s reach entries:
  let bndOk :=
    B_inner == B_outer ||
    (B_outer.dflt == .any && B_inner.dflt == .any &&
     B_outer.entries.all (fun (_, c) => c == .keep) &&
     B_inner.entries.all (fun (R, c) =>
       c == .keep &&
       (B_outer.entries.contains (R, .keep) ||
        (!freshOwnedSlots.isEmpty && regionReadsNoHeap R && isPrivOwnedRegion nc.owned nc.ownedArr R) ||
        match R with
        | .reach s_in acc_in =>
          B_outer.entries.any fun (R_out, c_out) =>
            c_out == .keep && match R_out with
              | .reach s_out acc_out => subReachFrom links acc_out s_in acc_in 4 s_out []
              | _ => false
        | _ => false)))
  freshOk && noModDiv && bndOk

/-- Whether slot `x` is entry-linked to an entry-public slot (a slot `< nEntry`
not in `modHolders`), so `DirectOldPublic W₀ h₀ (ρ x)` holds at every node. -/
def isEntryPublicSlot (modHolders : Option (List Nat)) (nEntry : Nat)
    (links : List (Nat × Nat)) (x : Nat) : Bool :=
  match modHolders with
  | some mh => links.any fun (s, origPos) => s == x && origPos < nEntry && !mh.contains origPos
  | none => false

/-- A heap-independent region rooted at a `DirectOldPublic W₀ h₀` slot selects
only `OldPublic W₀ h₀` locations, regardless of heap mutations after entry. -/
theorem directOldPublic_noHeap_mem {k₀ : Nat} {W₀ : WorldT k₀} {h₀ h : Heap}
    {modLoc : CallEffects.WorldPreds} {ρ : Env} {R : EffectRegion} {x l : Nat}
    (hnh : regionReadsNoHeap R = true)
    (hrt : effectRegionRoot R = some x)
    (hpub : ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x))
    (hm : R.mem modLoc ρ h l = true) :
    ModuleOwnership.OldPublic W₀ h₀ l := by
  cases R with
  | modState | fields => cases hrt
  | reach _ _ => simp [regionReadsNoHeap] at hnh
  | base r =>
    cases r with
    | field y fk =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hm
      cases hlk : (Footprints.fieldsOf (ρ y)).lookup fk with
      | none => rw [hlk] at hm; cases hm
      | some l' =>
        rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
        exact hpub.1 fk l' (lookup_mem_pair hlk)
    | fields y =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      simp only [EffectRegion.mem, Region.mem, List.elem_iff, Footprints.fieldLocs,
        List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, l'⟩, ⟨hfl, _⟩, rfl⟩ := hm
      exact hpub.1 fk l' hfl
    | spine y p =>
      cases p with
      | nil =>
        simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        cases hρy : ρ y with
        | objAt fs c oid =>
          rw [hρy] at hm
          simp only [HeapKnowledge.elementsOf] at hm
          cases hlk : fs.lookup arraySpineKey with
          | some s =>
            rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
            exact hpub.1 arraySpineKey s (by rw [hρy]; exact lookup_mem_pair hlk)
          | none =>
            rw [hlk] at hm
            cases c with
            | view s fmt len =>
              simp only [Option.some.injEq] at hm; subst hm
              exact hpub.2.1 s (by simp [hρy, HeapKnowledge.descriptorSpine])
            | _ => cases hm
        | _ => rw [hρy] at hm; simp [HeapKnowledge.elementsOf] at hm
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | path y p fk =>
      cases p with
      | nil =>
        simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
        cases hlk : (Footprints.fieldsOf (ρ y)).lookup fk with
        | none => rw [hlk] at hm; cases hm
        | some l' =>
          rw [hlk] at hm; simp only [Option.some.injEq] at hm; subst hm
          exact hpub.1 fk l' (lookup_mem_pair hlk)
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathFields y p =>
      cases p with
      | nil =>
        simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
        simp only [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, List.elem_iff,
          Footprints.fieldLocs, List.mem_map, List.mem_filter] at hm
        obtain ⟨⟨fk, l'⟩, ⟨hfl, _⟩, rfl⟩ := hm
        exact hpub.1 fk l' hfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | _ => simp [regionReadsNoHeap] at hnh

/-- Check that a callee's `own_inner` (at caller slots) embeds into `own_outer`
(at caller slots) for `InterleavedAt.embed`. Entries satisfying `maybeOwn` are
direct field regions rooted at a `maybeOwned` slot `(s, e)` whose entry-param
branch is covered by `sp.pe.own` and whose fresh-object branch lies in `owned₁`. -/
def checkOwnEmbed (width : Nat) (nc : LocalConfinement.NodeConf)
    (noCbYet : Bool) (own_inner own_outer : EffectSpec)
    (entryPub : Nat → Bool := fun _ => false)
    (maybeOwn : EffectRegion → Change → Bool := fun _ _ => false) : Bool :=
  -- Strip direct `Priv`-owned and `maybeOwn`-covered entries of `own_inner`.
  let filtered : EffectSpec :=
    { entries := own_inner.entries.filter fun (R, c) =>
        c != .keep && !isPrivOwnedRegion nc.owned nc.ownedArr R && !maybeOwn R c
      dflt := own_inner.dflt }
  checkWithinBound width nc filtered own_outer &&
  (own_outer.dflt != .keep || own_outer.hasModState || !own_inner.hasModState) &&
  -- Obligation `hown_keep`: for `h₀.length ≤ l < h₁.length` with `¬ owned₁ l`
  -- (and either `!own_outer.hasModState` or `isConfined W l = false`), `own_inner.bnd = .keep`.
  ((noCbYet && own_outer.dflt == .keep && !own_outer.hasModState) ||
   (own_inner.dflt == .keep &&
    own_inner.entries.all fun (R, c) =>
      c == .keep ||
      (R == .modState && own_outer.hasModState) ||
      isPrivOwnedRegion nc.owned nc.ownedArr R ||
      maybeOwn R c ||
      match effectRegionRoot R with
      | some x => nc.publicSlots.contains x || (regionReadsNoHeap R && entryPub x)
      | none => false))

/-! ## Section 9: `EntryLinkTable`, `PolyCodeEntry`, `checkForwardBound_sound`, `checkOwnEmbed_sound`, and node checkers -/

/-- Semantic invariant of `EntryLinkTable` at `(l, ρ)`:
1. Every `(s, e) ∈ links` satisfies `ρ s = entry e`.
2. Every `s ∈ modOwned` satisfies `ConfinedOrFresh h₀.length W₀ (ρ s)`.
3. Every `(s, e) ∈ maybeOwned` satisfies `ρ s = entry e` or every non-spine field
   location of `ρ s` lies in `owned`. -/
def LinksAt {k₀ : Nat} (W₀ : WorldT k₀) (h₀ : Heap) (entry : Env)
    (tbl : EntryLinkTable) (l : Nat) (ρ : Env)
    (owned : Nat → Prop := fun _ => False) : Prop :=
  (∀ s e, (s, e) ∈ (tbl.at l).links → ρ s = entry e) ∧
  (∀ s, s ∈ (tbl.at l).modOwned → ModuleOwnership.ConfinedOrFresh h₀.length W₀ (ρ s)) ∧
  (∀ s e, (s, e) ∈ (tbl.at l).maybeOwned →
    ρ s = entry e ∨ ∀ loc ∈ Footprints.fieldLocs (ρ s), owned loc)

theorem LinksAt.mono_owned {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {l : Nat} {ρ : Env} {owned₁ owned₂ : Nat → Prop}
    (hsub : ∀ loc, owned₁ loc → owned₂ loc) (h : LinksAt W₀ h₀ entry tbl l ρ owned₁) :
    LinksAt W₀ h₀ entry tbl l ρ owned₂ :=
  ⟨h.1, h.2.1, fun s e hm => (h.2.2 s e hm).imp_right fun hf loc hfl => hsub loc (hf loc hfl)⟩

def checkEntryLinksStart (tbl : EntryLinkTable) (start : Nat) (ce : EffectSpecCheck.ConfinedEntry) : Bool :=
  let st := tbl.at start
  st.links.all (fun (s, e) => s == e) &&
  st.modOwned.all ce.modOwned.contains &&
  st.maybeOwned.all (fun (s, e) => s == e)

def checkEntryLinksEdge (width : Nat) (expr : Tm) (preOwned : List Nat) (pre : EntryLinkNode)
    (t : Target) (pushed : Bool) (post : EntryLinkNode) (retAlias : Option Nat := none) : Bool :=
  let srcOf (s' : Nat) : Nat := slot t.mapping s'
  let linksOk := post.links.all fun (s', e) =>
    let src := srcOf s'
    if pushed && src == 0 then
      (match expr with
       | .var i => i < width && pre.links.contains (i, e)
       | _ => false) ||
      (match retAlias with
       | some a => pre.links.contains (a, e)
       | none => false)
    else
      let oldSlot := if pushed then src - 1 else src
      pre.links.contains (oldSlot, e)
  let modOk := post.modOwned.all fun s' =>
    let src := srcOf s'
    if pushed && src == 0 then
      (match expr with
       | .var i => i < width && pre.modOwned.contains i
       | _ => false) ||
      (match retAlias with
       | some a => pre.modOwned.contains a
       | none => false)
    else
      let oldSlot := if pushed then src - 1 else src
      pre.modOwned.contains oldSlot
  let freshObj := Purity.inspectTerm expr && ProgramCertificates.checkScope width expr && LocalConfinement.isFreshObjectTerm expr
  let maybeOk := post.maybeOwned.all fun (s', e) =>
    let src := srcOf s'
    if pushed && src == 0 then
      freshObj ||
      (match expr with
       | .var i => i < width && (pre.links.contains (i, e) || pre.maybeOwned.contains (i, e) || preOwned.contains i)
       | _ => false) ||
      (match retAlias with
       | some a => pre.links.contains (a, e) || pre.maybeOwned.contains (a, e) || preOwned.contains a
       | none => false)
    else
      let oldSlot := if pushed then src - 1 else src
      pre.links.contains (oldSlot, e) || pre.maybeOwned.contains (oldSlot, e) || preOwned.contains oldSlot
  linksOk && modOk && maybeOk

def checkEntryLinksNode (tbl : EntryLinkTable) (width l : Nat) (node : Node)
    (retAlias : Option Nat := none) (preOwned : List Nat := []) : Bool :=
  let pre := tbl.at l
  (LocalConfinement.normalExits node).all (fun (t, pushed) =>
    checkEntryLinksEdge width node.expression preOwned pre t pushed (tbl.at t.label) retAlias) &&
  match node.handler with
  | none => true
  | some h => (tbl.at h.label).links.isEmpty && (tbl.at h.label).modOwned.isEmpty &&
      (tbl.at h.label).maybeOwned.isEmpty

theorem linksAt_of_start {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {start : Nat} {ce : EffectSpecCheck.ConfinedEntry}
    {owned : Nat → Prop}
    (hce : ce.Holds h₀ W₀ entry)
    (hchk : checkEntryLinksStart tbl start ce = true) :
    LinksAt W₀ h₀ entry tbl start entry owned := by
  simp only [checkEntryLinksStart, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hchk
  refine ⟨fun s e hm => by have hse : s = e := hchk.1.1 (s, e) hm; rw [hse],
    fun s hm => hce.1 s (hchk.1.2 s hm),
    fun s e hm => .inl (by have hse : s = e := hchk.2 (s, e) hm; rw [hse])⟩

private theorem var_eval_eq {k : Nat} {h h' : Heap} {v u : Val}
    (hv : isVal v = true) (hsteps : Steps k h v h' u) : u = v := by
  cases hsteps with
  | refl => rfl
  | next hs _ => exact False.elim (value_no_step hv hs)

theorem checkEntryLinksNode_sound_normal {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {width l : Nat} {node : Node} {retAlias : Option Nat}
    {preOwned : List Nat} {owned owned' : Nat → Prop}
    {ρ : Env} {h h' : Heap} {k : Nat} {v : Val}
    (hchk : checkEntryLinksNode tbl width l node retAlias preOwned = true)
    (hat : LinksAt W₀ h₀ entry tbl l ρ owned)
    (hρ_val : ∀ i, i < width → isVal (ρ i) = true)
    (hsteps : Steps k h (instantiate 0 ρ node.expression) h' v)
    (hval_v : isVal v = true)
    (hret : ∀ a, retAlias = some a → v = ρ a)
    (hmono : ∀ loc, owned loc → owned' loc)
    (hpreOwn : ∀ i ∈ preOwned, ∀ loc ∈ Footprints.fieldLocs (ρ i), owned loc)
    (hfresh : Purity.inspectTerm node.expression = true →
      ProgramCertificates.checkScope width node.expression = true →
      LocalConfinement.isFreshObjectTerm node.expression = true →
      ∀ loc, h.length ≤ loc → loc < h'.length → owned' loc) :
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      LinksAt W₀ h₀ entry tbl t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) owned' := by
  simp only [checkEntryLinksNode, Bool.and_eq_true, List.all_eq_true] at hchk
  intro t pushed hmem
  have hedge := hchk.1 (t, pushed) hmem
  simp only [checkEntryLinksEdge, Bool.and_eq_true, List.all_eq_true] at hedge
  have hslot_maybe : ∀ x e,
      ((tbl.at l).links.contains (x, e) || (tbl.at l).maybeOwned.contains (x, e) || preOwned.contains x) = true →
      ρ x = entry e ∨ ∀ loc ∈ Footprints.fieldLocs (ρ x), owned' loc := by
    intro x e h1
    simp only [Bool.or_eq_true, List.contains_iff_mem] at h1
    rcases h1 with (hl | hm) | ho
    · exact .inl (hat.1 x e hl)
    · exact (hat.2.2 x e hm).imp_right fun hf loc hfl => hmono loc (hf loc hfl)
    · exact .inr fun loc hfl => hmono loc (hpreOwn x ho loc hfl)
  refine ⟨fun s' e hs' => ?_, fun s' hs' => ?_, fun s' e hs' => ?_⟩
  · have h1 := hedge.1.1 (s', e) hs'
    dsimp only at h1
    split at h1
    · rename_i hpush0
      simp only [beq_iff_eq] at hpush0
      obtain ⟨rfl, hsrc0⟩ := hpush0
      rcases Bool.or_eq_true_iff.mp h1 with hvar | hra
      · cases hexpr : node.expression with
        | var i =>
          rw [hexpr] at hvar hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hvar
          simp only [instantiate] at hsteps
          have hv_eq : v = ρ i := var_eval_eq (hρ_val i hvar.1) hsteps
          change (if true = true then push v ρ else ρ) (slot t.mapping s') = entry e
          rw [hsrc0]; simp only [↓reduceIte, push, hv_eq]
          exact hat.1 i e hvar.2
        | _ => rw [hexpr] at hvar; cases hvar
      · cases hr : retAlias with
        | none => rw [hr] at hra; cases hra
        | some a =>
          rw [hr] at hra
          have hv_eq := hret a hr
          change (if true = true then push v ρ else ρ) (slot t.mapping s') = entry e
          rw [hsrc0]; simp only [↓reduceIte, push, hv_eq]
          exact hat.1 a e (List.contains_iff_mem.mp hra)
    · rename_i hnot0
      simp only [List.contains_iff_mem] at h1
      change (if pushed = true then push v ρ else ρ) (slot t.mapping s') = entry e
      cases pushed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact hat.1 _ e h1
      | true =>
        simp only [↓reduceIte] at h1 ⊢
        have hne0 : slot t.mapping s' ≠ 0 := fun h0 => hnot0 (by simp [h0])
        cases hidx : slot t.mapping s' with
        | zero => exact absurd hidx hne0
        | succ m =>
          rw [hidx] at h1; simp only [Nat.add_sub_cancel] at h1
          exact hat.1 m e h1
  · have h1 := hedge.1.2 s' hs'
    split at h1
    · rename_i hpush0
      simp only [beq_iff_eq] at hpush0
      obtain ⟨rfl, hsrc0⟩ := hpush0
      rcases Bool.or_eq_true_iff.mp h1 with hvar | hra
      · cases hexpr : node.expression with
        | var i =>
          rw [hexpr] at hvar hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hvar
          simp only [instantiate] at hsteps
          have hv_eq : v = ρ i := var_eval_eq (hρ_val i hvar.1) hsteps
          change ModuleOwnership.ConfinedOrFresh h₀.length W₀ ((if true = true then push v ρ else ρ) (slot t.mapping s'))
          rw [hsrc0]; simp only [↓reduceIte, push, hv_eq]
          exact hat.2.1 i hvar.2
        | _ => rw [hexpr] at hvar; cases hvar
      · cases hr : retAlias with
        | none => rw [hr] at hra; cases hra
        | some a =>
          rw [hr] at hra
          have hv_eq := hret a hr
          change ModuleOwnership.ConfinedOrFresh h₀.length W₀ ((if true = true then push v ρ else ρ) (slot t.mapping s'))
          rw [hsrc0]; simp only [↓reduceIte, push, hv_eq]
          exact hat.2.1 a (List.contains_iff_mem.mp hra)
    · rename_i hnot0
      simp only [List.contains_iff_mem] at h1
      change ModuleOwnership.ConfinedOrFresh h₀.length W₀ ((if pushed = true then push v ρ else ρ) (slot t.mapping s'))
      cases pushed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact hat.2.1 _ h1
      | true =>
        simp only [↓reduceIte] at h1 ⊢
        have hne0 : slot t.mapping s' ≠ 0 := fun h0 => hnot0 (by simp [h0])
        cases hidx : slot t.mapping s' with
        | zero => exact absurd hidx hne0
        | succ m =>
          rw [hidx] at h1; simp only [Nat.add_sub_cancel] at h1
          exact hat.2.1 m h1
  · have h1 := hedge.2 (s', e) hs'
    dsimp only at h1
    split at h1
    · rename_i hpush0
      simp only [beq_iff_eq] at hpush0
      obtain ⟨rfl, hsrc0⟩ := hpush0
      simp only [Bool.or_eq_true] at h1
      change (if true = true then push v ρ else ρ) (slot t.mapping s') = entry e ∨
        ∀ loc ∈ Footprints.fieldLocs ((if true = true then push v ρ else ρ) (slot t.mapping s')), owned' loc
      rw [hsrc0]; simp only [↓reduceIte, push]
      rcases h1 with (hfo | hvar) | hra
      · simp only [Bool.and_eq_true] at hfo
        refine .inr fun loc hfl => ?_
        have hbd : h.length ≤ loc ∧ loc < h'.length := by
          cases hex : node.expression with
          | makeAt cc ns args =>
            rw [hex] at hfo hsteps
            cases cc <;> try simp [LocalConfinement.isFreshObjectTerm] at hfo
            simp only [instantiate] at hsteps
            exact Confinement.steps_makeAt_fresh hsteps hval_v loc hfl
          | merge d a b =>
            rw [hex] at hfo hsteps
            simp only [instantiate] at hsteps
            exact Confinement.steps_merge_fresh hsteps hval_v loc hfl
          | makeKey a b =>
            rw [hex] at hfo hsteps
            simp only [instantiate] at hsteps
            exact Confinement.steps_makeKey_fresh hsteps hval_v loc hfl
          | _ => rw [hex] at hfo; simp [LocalConfinement.isFreshObjectTerm] at hfo
        exact hfresh hfo.1.1 hfo.1.2 hfo.2 loc hbd.1 hbd.2
      · cases hexpr : node.expression with
        | var i =>
          rw [hexpr] at hvar hsteps
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hvar
          simp only [instantiate] at hsteps
          have hv_eq : v = ρ i := var_eval_eq (hρ_val i hvar.1) hsteps
          rw [hv_eq]; exact hslot_maybe i e hvar.2
        | _ => rw [hexpr] at hvar; cases hvar
      · cases hr : retAlias with
        | none => rw [hr] at hra; cases hra
        | some a =>
          rw [hr] at hra
          rw [hret a hr]; exact hslot_maybe a e hra
    · rename_i hnot0
      change (if pushed = true then push v ρ else ρ) (slot t.mapping s') = entry e ∨
        ∀ loc ∈ Footprints.fieldLocs ((if pushed = true then push v ρ else ρ) (slot t.mapping s')), owned' loc
      cases pushed with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        exact hslot_maybe _ e h1
      | true =>
        simp only [↓reduceIte] at h1 ⊢
        have hne0 : slot t.mapping s' ≠ 0 := fun h0 => hnot0 (by simp [h0])
        cases hidx : slot t.mapping s' with
        | zero => exact absurd hidx hne0
        | succ m =>
          rw [hidx] at h1; simp only [Nat.add_sub_cancel] at h1
          exact hslot_maybe m e h1

theorem checkEntryLinksNode_sound_handler {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {width l : Nat} {node : Node} {retAlias : Option Nat}
    {preOwned : List Nat} {owned' : Nat → Prop} {h : Target} {ρ' : Env}
    (hchk : checkEntryLinksNode tbl width l node retAlias preOwned = true) (hh : node.handler = some h) :
    LinksAt W₀ h₀ entry tbl h.label ρ' owned' := by
  simp only [checkEntryLinksNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  refine ⟨fun s e hm => ?_, fun s hm => ?_, fun s e hm => ?_⟩
  · rw [hchk.2.1.1] at hm; cases hm
  · rw [hchk.2.1.2] at hm; cases hm
  · rw [hchk.2.2] at hm; cases hm

/-- Whether every clause of `T` in `G` is `.undef` or `.nul` (so any value of
type `T` is `undefined` or `null`, justifying `CallInstKind.empty`). -/
def isUndefOrNulTy {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (T : Ty ι) : Bool :=
  (PositiveRules.expand G T).all fun cl =>
    match cl with
    | .undef | .nul => true
    | _ => false

theorem isUndefOrNulTy_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (T : Ty ι) : isUndefOrNulTy (reassign G η) T = isUndefOrNulTy G T := by
  simp only [isUndefOrNulTy, Parametricity.expand_reassign]

theorem isUndefOrNulTy_sound {ι : Type} [DecidableEq ι] {G : NormalGraph ι} {T : Ty ι}
    {k : Nat} {W : WorldT k} {v : Val}
    (hplain : G.plainTy T = true)
    (h : isUndefOrNulTy G T = true) (hv : meaning G T k W v) : v = .undef ∨ v = .nul := by
  have hv' : ∃ c ∈ PositiveRules.expand G T, clauseSem G c k W v := by
    simpa [meaning, Tower.setSem] using (PositiveRules.expand_sem G T hplain k W v).mp hv
  obtain ⟨c, hc, hcm⟩ := hv'
  have h1 := List.all_eq_true.mp h c hc
  cases c with
  | undef => exact .inl (by simpa [clauseSem, rowSem, PositiveNormalization.semWithArgsWith, undefT] using hcm.1)
  | nul => exact .inr (by simpa [clauseSem, rowSem, PositiveNormalization.semWithArgsWith, nulT] using hcm.1)
  | _ => simp at h1

/-- Verified inline closure kind for polymorphic call instantiation. -/
inductive PolyCodeKind where
  /-- Closed inline callback verified with `EffectSpec` `codeSpec` over its
  entry frame `[recv, p_0, ..., p_{ar-1}, cap_0, ..., cap_{m-1}]`. -/
  | closed (codeSpec : CallEffects.EffectSpec)
  /-- Inline forwarding or `Join<E, extra>` wrapper closure verified with
  `own = extra`, calling its captured outer callback at capture index
  `capCbIdx` (frame slot `1 + arity + capCbIdx`) under bound `codeBound`.
  When `capNonEscaping = true`, the captured outer callback may itself be a
  `nonEscaping` scoped callback (`ScopedArg`). -/
  | wrapper (extra : CallEffects.EffectSpec) (capCbIdx : Nat) (codeBound : CallEffects.EffectSpec)
      (capNonEscaping : Bool := false)
  deriving DecidableEq, Repr

/-- One verified inline closure entry accompanying `CodeEntry` for polymorphic
call sites. `entryFacts` holds any scoped entry facts (`Callback-Inv` /
`Callback-Pre`) verified at the closure's call site rather than globally. -/
structure PolyCodeEntry (ι : Type) where
  entry : CodeEntry ι
  kind : PolyCodeKind
  entryFacts : List HeapKnowledge.IndexAtom := []
  deriving DecidableEq

/-- Semantic soundness of a list of verified inline `PolyCodeEntry`s:
- `.closed codeSpec`: executing the closure body terminates safely within
  `codeSpec.Holds` relative to the closure's entry frame, returning a value of
  `e.row.result` (and throwing within `excOf`).
- `.wrapper extra capCbIdx codeBound`: executing the closure body given any
  anchored, `codeBound`-bounded outer callback effect `I_cb` for capture
  `capCbIdx` terminates safely within `Interleaved extra (fun _ => I_cb) 1`,
  returning a value of `e.row.result` (and throwing within `excOf`). -/
def PolyCodesSound {ι : Type} (G : NormalGraph ι) (pcs : List (PolyCodeEntry ι)) : Prop :=
  ∀ pce ∈ pcs,
    let e := pce.entry
    e.spine = none ∧
    match pce.kind with
    | .closed codeSpec =>
        ∀ (η : MixedAssignment ι) (m : Nat) (V : WorldT m) (h : Heap)
          (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag),
          WorldAdm V → HeapOk m V h →
          isVal r_cb = true → CallArguments.Values args_cb →
          (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
          RefsOk V (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb) →
          meaning (reassign G η) e.row.receiver m V r_cb →
          ArgsShort (e.row.arguments.map (meaning (reassign G η))) m V (args_cb.take e.row.arguments.length) →
          caps.length = e.captures.length →
          (∀ i (hi : i < caps.length), meaning (reassign G η) (e.captures.getD i []) m V caps[i]) →
          (let ρ := envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul
           HeapKnowledge.IndexHolds ⟨ρ, h⟩ pce.entryFacts ρ h) →
          SafePostExcV (excOf (reassign G η)) (meaning (reassign G η) e.row.result)
            (fun _ _ h' _ => codeSpec.Holds (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h')
            (fun _ _ _ _ => True) m V h
            (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb)
    | .wrapper extra capCbIdx codeBound capNonEscaping =>
        ∀ (η : MixedAssignment ι) (m : Nat) (V : WorldT m) (h : Heap)
          (r_cb : Val) (args_cb caps : List Val) (self : Val) (comp : ComponentTag)
          (cbSig_cap : Fam × ArgFam × Fam)
          (I_cb : Val → List Val → Heap → Heap → Prop),
          WorldAdm V → HeapOk m V h →
          isVal r_cb = true → CallArguments.Values args_cb →
          (∀ c ∈ caps, isVal c = true) → isVal self = true → Scoped 0 self →
          RefsOk V (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb) →
          meaning (reassign G η) e.row.receiver m V r_cb →
          ArgsShort (e.row.arguments.map (meaning (reassign G η))) m V (args_cb.take e.row.arguments.length) →
          caps.length = e.captures.length →
          (∀ i (hi : i < caps.length),
            if capNonEscaping && i == capCbIdx then
              CallEffects.ScopedArg (meaning (reassign G η) (e.captures.getD i [])) m V caps[i]
            else
              meaning (reassign G η) (e.captures.getD i []) m V caps[i]) →
          (let ρ := envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul
           HeapKnowledge.IndexHolds ⟨ρ, h⟩ pce.entryFacts ρ h) →
          cbSigOf (reassign G η) (meaning (reassign G η)) (e.captures.getD capCbIdx []) cbSig_cap.1 cbSig_cap.2.1 cbSig_cap.2.2 →
          CallEffects.Anchored I_cb (caps.getD capCbIdx .nul) →
          (∀ r_c args_c h₁ h₂,
            CallEffects.Interleaved extra (fun _ => I_cb) 1 (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁
              (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]) →
            codeBound.Same (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁ →
            I_cb r_c args_c h₁ h₂ →
            codeBound.Holds (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h₁ h₂) →
          (let cb := caps.getD capCbIdx .nul
           cb ≠ .undef → cb ≠ .nul →
           ∀ (m' : Nat) (hm' : m' < m) (V' : WorldT m'), WExt (trunc m' (Nat.le_of_lt hm') V) V' →
             WorldAdm V' → ∀ (h₁ : Heap), HeapOk m' V' h₁ → RefsOk V' cb →
               CallEffects.Interleaved extra (fun _ => I_cb) 1 (CallEffects.WorldPreds.ofWorld V)
                 (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁
                 (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]) →
               codeBound.Same (CallEffects.WorldPreds.ofWorld V)
                 (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h₁ →
               ∀ r_c, isVal r_c = true → cbSig_cap.1 m' V' r_c → RefsOk V' r_c →
               ∀ args_c, CallArguments.Values args_c → (∀ a ∈ args_c, RefsOk V' a) →
                 cbSig_cap.2.1 m' V' args_c →
                 ∃ res_c, CallArguments.Invoke ⟨cb, r_c, args_c⟩ res_c ∧
                   SafePostExcV (excOf (reassign G η)) cbSig_cap.2.2
                     (fun _ _ h₂ _ => I_cb r_c args_c h₁ h₂)
                     (fun _ _ _ _ => True) m' V' h₁ res_c) →
          SafePostExcV (excOf (reassign G η)) (meaning (reassign G η) e.row.result)
            (fun _ _ h' _ => CallEffects.Interleaved extra (fun _ => I_cb) 1 (CallEffects.WorldPreds.ofWorld V)
              (envOf (r_cb :: CallArguments.parameters e.arity args_cb ++ (caps ++ [self])) .nul) h h'
              (fun P => ∀ (i : Nat) (_ : i < caps.length), i ≠ capCbIdx → CallEffects.NoPrivRef P caps[i]))
            (fun _ _ _ _ => True) m V h
            (CallArguments.graphEntry e.arity e.exprs e.conts e.start caps self false comp r_cb args_cb)

private theorem bnd_eq_keep_iff_of_all_keep {sp : EffectSpec} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {h : Heap} {l : Nat}
    (hdflt : sp.dflt = .any) (hall : ∀ p ∈ sp.entries, p.2 = .keep) :
    sp.bnd modLoc ρ h l = .keep ↔ ∃ R, (R, .keep) ∈ sp.entries ∧ R.mem modLoc ρ h l = true := by
  have hmax_keep : ∀ cs : List Change, cs ≠ [] → (∀ c ∈ cs, c = .keep) → CallEffects.maxChanges cs = .keep := by
    intro cs hne hallc
    cases cs with
    | nil => exact absurd rfl hne
    | cons d rest =>
      clear hne
      induction rest generalizing d with
      | nil =>
        have hd := hallc d (by simp)
        change Change.max d .keep = .keep; rw [hd]; rfl
      | cons d2 rs ih =>
        have hd := hallc d (by simp)
        have hrest := ih d2 (fun c hc => hallc c (by simp [hc]))
        change Change.max d (CallEffects.maxChanges (d2 :: rs)) = .keep
        rw [hd, hrest]; rfl
  unfold EffectSpec.bnd
  cases hcov : sp.cov modLoc ρ h l with
  | nil =>
    rw [hdflt]
    constructor
    · intro h1; cases h1
    · rintro ⟨R, hmem, hRm⟩
      have hc : Change.keep ∈ sp.cov modLoc ρ h l :=
        List.mem_map.mpr ⟨(R, .keep), List.mem_filter.mpr ⟨hmem, hRm⟩, rfl⟩
      rw [hcov] at hc; cases hc
  | cons c cs =>
    dsimp only
    have hallc : ∀ x ∈ c :: cs, x = .keep := by
      intro x hx
      rw [← hcov] at hx
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hx
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
      exact hall p hp
    have hmk := hmax_keep (c :: cs) (by simp) hallc
    rw [hmk]
    constructor
    · intro _
      have hc : c ∈ sp.cov modLoc ρ h l := by rw [hcov]; simp
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
      obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
      have hck : c' = .keep := hall (R, c') hmem
      subst hck
      exact ⟨R, hmem, hRm⟩
    · intro _; rfl

private theorem bnd_eq_keep_or_any_of_all_keep {sp : EffectSpec} {modLoc : CallEffects.WorldPreds} {ρ : Env}
    {h : Heap} {l : Nat}
    (hdflt : sp.dflt = .any) (hall : ∀ p ∈ sp.entries, p.2 = .keep) :
    sp.bnd modLoc ρ h l = .keep ∨ sp.bnd modLoc ρ h l = .any := by
  unfold EffectSpec.bnd
  cases hcov : sp.cov modLoc ρ h l with
  | nil => exact .inr hdflt
  | cons c cs =>
    left
    dsimp only
    have hallc : ∀ x ∈ c :: cs, x = .keep := by
      intro x hx
      rw [← hcov] at hx
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hx
      obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
      exact hall p hp
    clear hcov
    induction cs generalizing c with
    | nil =>
      have hc := hallc c (by simp)
      change Change.max c .keep = .keep; rw [hc]; rfl
    | cons d rs ih =>
      have hc := hallc c (by simp)
      have hrest := ih d (fun x hx => hallc x (by simp [hx]))
      change Change.max c (CallEffects.maxChanges (d :: rs)) = .keep
      rw [hc, hrest]; rfl

/-- Soundness of `checkOwnEmbed`: proves both `hown_le` (for `l < h₀.length`)
and `hown_keep` (for `h₀.length ≤ l < h₁.length` with `¬ owned₁ l`) for
`InterleavedAt.embed`. -/
theorem checkOwnEmbed_sound {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {h₀ h₁ : Heap}
    {ρ : Env} {conf : LocalConfinement.Table} {width : Nat → Nat} {node : Nat}
    {noCbYet : Bool} {own_inner own_outer : EffectSpec} {Priv owned₁ : Nat → Prop}
    {entryPub : Nat → Bool}
    {maybeOwn : EffectRegion → Change → Bool}
    {outerBnd : Nat → Change}
    (hok : HeapOk n W h₁) (hρ : RootsOk W ρ)
    (hlen01 : h₀.length ≤ h₁.length)
    (hroles : ∀ m, m < h₀.length → roleAt W m = roleAt W₀ m)
    (hconf : LocalConfinement.ConfinedWith conf width node ρ h₀.length h₁ Priv)
    (hpriv_sub : ∀ l, Priv l → owned₁ l)
    (hold : LocalConfinement.OldPublicAt conf node ρ W₀ h₀ h₁)
    (hnoCb : noCbYet = true → own_outer.dflt = .keep → own_outer.hasModState = false →
      ∀ l, h₀.length ≤ l → l < h₁.length → owned₁ l)
    (hsame_out : own_outer.Same (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ h₁)
    (hchk : checkOwnEmbed (width node) (conf.at node) noCbYet own_inner own_outer entryPub maybeOwn = true)
    (hentryPub : ∀ x, entryPub x = true → ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x) := by intro _ h; cases h)
    (houterLe : ∀ l, l < h₀.length → (own_outer.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ l).le (outerBnd l) = true)
    (hmaybeLe : ∀ R c, maybeOwn R c = true → ∀ l, l < h₀.length →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = true → c.le (outerBnd l) = true := by intro _ _ h; cases h)
    (hmaybeGe : ∀ R c, maybeOwn R c = true → ∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = false := by intro _ _ h; cases h) :
    (∀ l, l < h₀.length →
      (own_inner.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l).le (outerBnd l) = true) ∧
    (∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
      (own_outer.hasModState = false ∨ isConfined W l = false) →
      own_inner.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = .keep) ∧
    (own_outer.dflt = .keep → own_outer.hasModState = false →
      own_inner.dflt = .keep ∧ own_inner.hasModState = false) := by
  simp only [checkOwnEmbed, Bool.and_eq_true, Bool.or_eq_true] at hchk
  obtain ⟨⟨hcov, hms_chk⟩, hkeep_chk⟩ := hchk
  obtain ⟨hbd, hcl, hof, hoa, hsp, hhl⟩ := hconf
  have hconf' : LocalConfinement.ConfinedAt conf width node ρ h₀.length h₁ :=
    ⟨Priv, hbd, hcl, hof, hoa, hsp, hhl⟩
  let filtered : EffectSpec :=
    { entries := own_inner.entries.filter fun (R, c) =>
        c != .keep && !isPrivOwnedRegion (conf.at node).owned (conf.at node).ownedArr R && !maybeOwn R c
      dflt := own_inner.dflt }
  constructor
  · intro l hlt0
    have hlt1 : l < h₁.length := Nat.lt_of_lt_of_le hlt0 hlen01
    have hle_filt := checkWithinBound_sound hok hρ hroles hconf' hold hcov l hlt1
    have hout_eq : own_outer.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = own_outer.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ l := by
      rw [← hsame_out.2 l hlt0]
      have hcov_eq : own_outer.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = own_outer.cov (CallEffects.WorldPreds.ofWorld W₀) ρ h₁ l := by
        simp only [EffectSpec.cov]
        congr 1
        apply List.filter_congr
        intro ⟨R, c⟩ _
        cases R with
        | modState => simp [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, isConfined, hroles l hlt0]
        | fields => simp [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, isFieldLoc, hroles l hlt0]
        | base _ => rfl
        | reach _ _ => rfl
      simp [EffectSpec.bnd, hcov_eq]
    have hfilt_le_outer : (filtered.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l).le (outerBnd l) = true :=
      change_le_trans' hle_filt (hout_eq ▸ houterLe l hlt0)
    unfold EffectSpec.bnd
    cases hc_in : own_inner.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l with
    | nil =>
      have hc_f : filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = [] := by
        cases hf : filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l with
        | nil => rfl
        | cons d ds =>
          have hd : d ∈ filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l := by rw [hf]; simp
          simp only [EffectSpec.cov, List.mem_map, List.mem_filter, filtered] at hd
          obtain ⟨⟨R, c⟩, ⟨⟨hmem, _⟩, hRm⟩, rfl⟩ := hd
          have hin : c ∈ own_inner.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l :=
            List.mem_map.mpr ⟨(R, c), List.mem_filter.mpr ⟨hmem, hRm⟩, rfl⟩
          rw [hc_in] at hin; cases hin
      simpa [EffectSpec.bnd, hc_f] using hfilt_le_outer
    | cons c cs =>
      apply CallEffects.maxChanges_le_of_all
      intro d hd
      rw [← hc_in] at hd
      simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hd
      obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hd
      by_cases hck : c' = .keep
      · subst hck; cases outerBnd l <;> rfl
      · by_cases hmb : maybeOwn R c' = true
        · exact hmaybeLe R c' hmb l hlt0 hRm
        · have hnot_priv : isPrivOwnedRegion (conf.at node).owned (conf.at node).ownedArr R = false := by
            cases hp : isPrivOwnedRegion (conf.at node).owned (conf.at node).ownedArr R with
            | false => rfl
            | true =>
              have hpl := privOwnedRegion_mem_priv hof hoa hp hRm
              have := (hbd l hpl).1; omega
          have hnot_mb : maybeOwn R c' = false := by
            cases hm' : maybeOwn R c' <;> simp_all
          have hmem_f : (R, c') ∈ filtered.entries := by
            simp only [filtered, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
            exact ⟨hmem, ⟨hck, hnot_priv⟩, hnot_mb⟩
          have hc_f : c' ∈ filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l :=
            List.mem_map.mpr ⟨(R, c'), List.mem_filter.mpr ⟨hmem_f, hRm⟩, rfl⟩
          have hc_le_f : c'.le (filtered.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l) = true := by
            unfold EffectSpec.bnd
            cases hf : filtered.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l with
            | nil => rw [hf] at hc_f; cases hc_f
            | cons x xs => rw [hf] at hc_f; exact le_maxChanges_of_mem' hc_f
          exact change_le_trans' hc_le_f hfilt_le_outer
  refine ⟨?_, ?_⟩
  · intro l hge hlt1 hno hmod_or
    rcases hkeep_chk with hnc | hkp
    · simp only [beq_iff_eq, Bool.not_eq_true'] at hnc
      exact False.elim (hno (hnoCb hnc.1.1 hnc.1.2 hnc.2 l hge hlt1))
    · simp only [beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hkp
      obtain ⟨hdflt, hall⟩ := hkp
      have hall_k : ∀ c ∈ own_inner.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l, c = .keep := by
        intro c hc
        simp only [EffectSpec.cov, List.mem_map, List.mem_filter] at hc
        obtain ⟨⟨R, c'⟩, ⟨hmem, hRm⟩, rfl⟩ := hc
        rcases hall (R, c') hmem with (((rfl | ⟨rfl, hms⟩) | hp) | hmb) | hpub
        · rfl
        · rcases hmod_or with hno_m | hnc
          · rw [hno_m] at hms; cases hms
          · simp only [EffectRegion.mem, CallEffects.WorldPreds.ofWorld, hnc] at hRm; cases hRm
        · exact False.elim (hno (hpriv_sub l (privOwnedRegion_mem_priv hof hoa hp hRm)))
        · rw [hmaybeGe R c' hmb l hge hlt1 hno] at hRm; cases hRm
        · cases hrt : effectRegionRoot R with
          | none => rw [hrt] at hpub; cases hpub
          | some x =>
            rw [hrt] at hpub
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hpub
            rcases hpub with hpub_slot | ⟨hRnh, hep⟩
            · have hx_mem : x ∈ (conf.at node).publicSlots := List.contains_iff_mem.mp hpub_slot
              have hne : (conf.at node).publicSlots ≠ [] := fun he => by rw [he] at hx_mem; cases hx_mem
              obtain ⟨hocl, hox⟩ := hold.1 hne
              have hop : ModuleOwnership.OldPublic W₀ h₀ l := by
                cases R with
                | base r => exact ModuleOwnership.oldPublic_region_mem hocl (hox x hx_mem) r hrt hRm
                | reach y acc =>
                  simp only [effectRegionRoot, Option.some.injEq] at hrt; subst hrt
                  exact ModuleOwnership.oldPublic_reachMem hocl (hox y hx_mem) hRm
                | modState | fields => cases hrt
              have := hop.1; omega
            · have hop := directOldPublic_noHeap_mem hRnh hrt (hentryPub x hep) hRm
              have := hop.1; omega
      unfold EffectSpec.bnd
      cases hcs : own_inner.cov (CallEffects.WorldPreds.ofWorld W) ρ h₁ l with
      | nil => exact hdflt
      | cons c cs =>
        dsimp only
        have h1 : ∀ x ∈ c :: cs, x = .keep := fun x hx => hall_k x (by rw [hcs]; exact hx)
        clear hcs hall_k
        induction cs generalizing c with
        | nil =>
          change Change.max c .keep = .keep; rw [h1 c (by simp)]; rfl
        | cons d rs ih =>
          change Change.max c (CallEffects.maxChanges (d :: rs)) = .keep
          rw [h1 c (by simp), ih d (fun x hx => h1 x (by simp [hx]))]; rfl
  · intro hd_out hms_out
    have hms_in : own_inner.hasModState = false := by
      rcases hms_chk with (hd | hm) | hni
      · simp [hd_out] at hd
      · rw [hms_out] at hm; cases hm
      · simpa using hni
    have hd_in : own_inner.dflt = .keep := by
      simp only [checkWithinBound, coversWith, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hcov
      rcases hcov with hfeq | ⟨⟨_, hd_le⟩, _⟩
      · have : filtered.dflt = own_outer.dflt := congrArg EffectSpec.dflt hfeq
        simpa [filtered, hd_out] using this
      · rw [hd_out] at hd_le
        cases hd : own_inner.dflt <;> simp [hd, Change.le, Change.rank] at hd_le ⊢
    exact ⟨hd_in, hms_in⟩

/-- Map any entry-linked slot `s` to its canonical slot in `ln` (matching
`selfNodeSlot`), leaving all other slots unchanged. -/
def canonEntrySlot (ln : EntryLinkNode) (s : Nat) : Nat :=
  match ln.links.find? (·.1 == s) with
  | some (_, origPos) => (ln.slotOf origPos).getD s
  | none => s

/-- Total slot renaming on a concrete `Footprints.Region`. -/
def canonBaseRegion (f : Nat → Nat) : Footprints.Region → Footprints.Region
  | .field x k => .field (f x) k
  | .fields x => .fields (f x)
  | .cells x => .cells (f x)
  | .viewBuffer x p => .viewBuffer (f x) p
  | .path x p k => .path (f x) p k
  | .pathFields x p => .pathFields (f x) p
  | .pathCells x p => .pathCells (f x) p
  | .spine x p => .spine (f x) p
  | .elemSpines x p => .elemSpines (f x) p
  | .cls c => .cls c
  | .all => .all
  | .allFields => .allFields

/-- Total slot renaming on an `EffectRegion`. -/
def canonEffectRegion (f : Nat → Nat) : EffectRegion → EffectRegion
  | .base r => .base (canonBaseRegion f r)
  | .reach x acc => .reach (f x) acc
  | .modState => .modState
  | .fields => .fields

/-- Canonicalize entry-linked slot roots in `sp` to the slots picked by `selfNodeSlot`. -/
def canonEffectSpec (ln : EntryLinkNode) (sp : EffectSpec) : EffectSpec :=
  { entries := sp.entries.map fun (R, c) => (canonEffectRegion (canonEntrySlot ln) R, c)
    dflt := sp.dflt }

theorem canonEntrySlot_env {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {entry : Env}
    {tbl : EntryLinkTable} {l : Nat} {ρ : Env} {owned : Nat → Prop}
    (hlk : LinksAt W₀ h₀ entry tbl l ρ owned) (s : Nat) :
    ρ (canonEntrySlot (tbl.at l) s) = ρ s := by
  unfold canonEntrySlot
  cases hf : (tbl.at l).links.find? (·.1 == s) with
  | none => rfl
  | some p =>
    obtain ⟨s', origPos⟩ := p
    have hmem := List.mem_of_find?_eq_some hf
    have hs' : s' = s := by simpa using List.find?_some hf
    subst hs'
    cases hso : (tbl.at l).slotOf origPos with
    | none => simp [hso]
    | some c =>
      simp only [hso, Option.getD_some]
      have hc_mem : (c, origPos) ∈ (tbl.at l).links := by
        unfold EntryLinkNode.slotOf at hso
        obtain ⟨⟨s₂, e₂⟩, hmem₂, hfeq⟩ := List.exists_of_findSome?_eq_some hso
        by_cases he : e₂ == origPos
        · simp only [he, ↓reduceIte, Option.some.injEq] at hfeq
          have he2 : e₂ = origPos := beq_iff_eq.mp he
          rw [← hfeq, ← he2]; exact hmem₂
        · simp [he] at hfeq
      rw [hlk.1 c origPos hc_mem, hlk.1 s' origPos hmem]

private theorem canonEffectRegion_mem_eq {f : Nat → Nat} {ρ : Env}
    (hf : ∀ s, ρ (f s) = ρ s) (R : EffectRegion) (wp : CallEffects.WorldPreds) (h : Heap) (loc : Nat) :
    (canonEffectRegion f R).mem wp ρ h loc = R.mem wp ρ h loc := by
  cases R with
  | modState | fields => rfl
  | reach x acc => simp [canonEffectRegion, EffectRegion.mem, CallEffects.reachMem, hf]
  | base r =>
    cases r <;> simp [canonEffectRegion, canonBaseRegion, EffectRegion.mem, Footprints.Region.mem, hf]

theorem canonEffectSpec_bnd_eq {k₀ : Nat} {W₀ : WorldT k₀} {h₀ h : Heap} {entry : Env}
    {tbl : EntryLinkTable} {l : Nat} {ρ : Env} {owned : Nat → Prop}
    (hlk : LinksAt W₀ h₀ entry tbl l ρ owned) (sp : EffectSpec) (wp : CallEffects.WorldPreds) (loc : Nat) :
    (canonEffectSpec (tbl.at l) sp).bnd wp ρ h loc = sp.bnd wp ρ h loc := by
  have hcov : (canonEffectSpec (tbl.at l) sp).cov wp ρ h loc = sp.cov wp ρ h loc := by
    unfold EffectSpec.cov canonEffectSpec
    dsimp only
    induction sp.entries with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨R, c⟩ := e
      simp only [List.map_cons, List.filter_cons,
        canonEffectRegion_mem_eq (canonEntrySlot_env hlk) R wp h loc]
      split <;> simp [ih]
  unfold EffectSpec.bnd
  rw [hcov]
  rfl

theorem canonEffectSpec_hasModState (ln : EntryLinkNode) (sp : EffectSpec) :
    (canonEffectSpec ln sp).hasModState = sp.hasModState := by
  unfold EffectSpec.hasModState canonEffectSpec
  dsimp only
  induction sp.entries with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨R, c⟩ := e
    simp only [List.map_cons, List.any_cons, ih]
    cases R <;> rfl

/-- Soundness of `checkOwnEmbed` allowing entry-linked canonicalization of
`own_inner` (`checkOwnEmbed ... own_inner ... || checkOwnEmbed ... (canonEffectSpec ln own_inner) ...`). -/
theorem checkOwnEmbed_canon_sound {n k₀ : Nat} {W : WorldT n} {W₀ : WorldT k₀} {h₀ h₁ : Heap}
    {entry ρ : Env} {tbl : EntryLinkTable} {conf : LocalConfinement.Table}
    {width : Nat → Nat} {node : Nat}
    {noCbYet : Bool} {own_inner own_outer : EffectSpec} {Priv owned₁ : Nat → Prop}
    {entryPub : Nat → Bool}
    {maybeOwn : EffectRegion → Change → Bool}
    {outerBnd : Nat → Change}
    (hok : HeapOk n W h₁) (hρ : RootsOk W ρ)
    (hlen01 : h₀.length ≤ h₁.length)
    (hroles : ∀ m, m < h₀.length → roleAt W m = roleAt W₀ m)
    (hconf : LocalConfinement.ConfinedWith conf width node ρ h₀.length h₁ Priv)
    (hpriv_sub : ∀ l, Priv l → owned₁ l)
    (hold : LocalConfinement.OldPublicAt conf node ρ W₀ h₀ h₁)
    (hlk : LinksAt W₀ h₀ entry tbl node ρ owned₁)
    (hnoCb : noCbYet = true → own_outer.dflt = .keep → own_outer.hasModState = false →
      ∀ l, h₀.length ≤ l → l < h₁.length → owned₁ l)
    (hsame_out : own_outer.Same (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ h₁)
    (hchk : (checkOwnEmbed (width node) (conf.at node) noCbYet own_inner own_outer entryPub maybeOwn ||
             checkOwnEmbed (width node) (conf.at node) noCbYet (canonEffectSpec (tbl.at node) own_inner) own_outer entryPub maybeOwn) = true)
    (hentryPub : ∀ x, entryPub x = true → ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x) := by intro _ h; cases h)
    (houterLe : ∀ l, l < h₀.length → (own_outer.bnd (CallEffects.WorldPreds.ofWorld W₀) ρ h₀ l).le (outerBnd l) = true)
    (hmaybeLe : ∀ R c, maybeOwn R c = true → ∀ l, l < h₀.length →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = true → c.le (outerBnd l) = true := by intro _ _ h; cases h)
    (hmaybeGe : ∀ R c, maybeOwn R c = true → ∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
      R.mem (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = false := by intro _ _ h; cases h) :
    (∀ l, l < h₀.length →
      (own_inner.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l).le (outerBnd l) = true) ∧
    (∀ l, h₀.length ≤ l → l < h₁.length → ¬ owned₁ l →
      (own_outer.hasModState = false ∨ isConfined W l = false) →
      own_inner.bnd (CallEffects.WorldPreds.ofWorld W) ρ h₁ l = .keep) ∧
    (own_outer.dflt = .keep → own_outer.hasModState = false →
      own_inner.dflt = .keep ∧ own_inner.hasModState = false) := by
  rcases Bool.or_eq_true_iff.mp hchk with h1 | h2
  · exact checkOwnEmbed_sound hok hρ hlen01 hroles hconf hpriv_sub hold hnoCb hsame_out h1 hentryPub houterLe hmaybeLe hmaybeGe
  · obtain ⟨ha, hb, hc⟩ := checkOwnEmbed_sound hok hρ hlen01 hroles hconf hpriv_sub hold hnoCb hsame_out h2 hentryPub houterLe hmaybeLe hmaybeGe
    refine ⟨fun l hlt => ?_, fun l hge hlt hno hmo => ?_, fun hd hm => ?_⟩
    · rw [← canonEffectSpec_bnd_eq hlk own_inner]; exact ha l hlt
    · rw [← canonEffectSpec_bnd_eq hlk own_inner]; exact hb l hge hlt hno hmo
    · have h3 := hc hd hm
      rw [canonEffectSpec_hasModState] at h3
      exact h3

/-! ## Section 9b: `extractCbArrowUnique`, `polyApp`/`polyTree`, and Goal node checkers -/

/-- Extract the unique `(receiver, arguments, result)` contract of a callback
parameter type `S` in `G` (returning `some (rc, args, res)` iff `S` is plain,
every clause of `S` is `undefined`, `null`, or a single-row callable with
receiver `rc`, arguments `args`, and result `res`, and at least one callable
clause exists). -/
def extractCbArrowUnique {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (S : Ty ι) :
    Option (Ty ι × List (Ty ι) × Ty ι) :=
  if !(S.all fun i => G.plain i) then none
  else
    let cls := S.flatMap G.clauses
    let arrowOf : PositiveNormalization.Clause (Ty ι) → Option (CallEffects.Arrow (Ty ι))
      | .arrs [a] [] => some a
      | .callable _ _ [a] [] _ => some a
      | _ => none
    let okClauses := cls.all fun c =>
      match c with
      | .undef | .nul => true
      | _ => (arrowOf c).isSome
    if !okClauses then none
    else
      match cls.findSome? arrowOf with
      | none => none
      | some a0 =>
        if cls.all fun c =>
            match arrowOf c with
            | none => true
            | some a => a.receiver == a0.receiver && a.arguments == a0.arguments && a.result == a0.result
        then some (a0.receiver, a0.arguments, a0.result)
        else none

theorem extractCbArrowUnique_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (S : Ty ι) :
    extractCbArrowUnique (reassign G η) S = extractCbArrowUnique G S := by
  rfl

theorem extractCbArrowUnique_exists {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {S rc res : Ty ι} {args : List (Ty ι)} {X : Ty ι → Fam}
    (h : extractCbArrowUnique G S = some (rc, args, res)) :
    cbSigOf G X S (interT undefT (X rc)) (ArgsShort (args.map X)) (X res) := by
  unfold extractCbArrowUnique at h
  split at h
  · cases h
  · rename_i hplain
    have hplain' : (S.all fun i => G.plain i) = true := by
      cases hp : (S.all fun i => G.plain i) with
      | true => rfl
      | false => rw [hp] at hplain; exact absurd rfl hplain
    dsimp only at h
    split at h
    · cases h
    · rename_i hok
      have hok' := List.all_eq_true.mp (by
        cases ho : ((S.flatMap G.clauses).all _) with
        | true => rfl
        | false => rw [ho] at hok; exact absurd rfl hok)
      split at h
      · cases h
      · rename_i a0 ha0
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨hplain', fun c hc => ?_, ?_⟩
          · have h1 := hok' c hc
            cases c with
            | undef => exact .inl rfl
            | nul => exact .inr (.inl rfl)
            | arrs L rest =>
              cases L with
              | nil => simp at h1
              | cons a L' =>
                cases L' with
                | nil =>
                  cases rest with
                  | nil => exact .inr (.inr ⟨a, .inl rfl⟩)
                  | cons _ _ => simp at h1
                | cons _ _ => simp at h1
            | callable p r L rest m =>
              cases L with
              | nil => simp at h1
              | cons a L' =>
                cases L' with
                | nil =>
                  cases rest with
                  | nil => exact .inr (.inr ⟨a, .inr ⟨p, r, m, rfl⟩⟩)
                  | cons _ _ => simp at h1
                | cons _ _ => simp at h1
            | _ => simp at h1
          · obtain ⟨c, hc, hfc⟩ := List.exists_of_findSome?_eq_some ha0
            refine ⟨c, hc, a0, ?_, rfl, rfl, rfl⟩
            cases c with
            | arrs L rest =>
              cases L with
              | nil => simp at hfc
              | cons a L' =>
                cases L' with
                | nil =>
                  cases rest with
                  | nil => simp at hfc; subst hfc; exact .inl rfl
                  | cons _ _ => simp at hfc
                | cons _ _ => simp at hfc
            | callable p r L rest m =>
              cases L with
              | nil => simp at hfc
              | cons a L' =>
                cases L' with
                | nil =>
                  cases rest with
                  | nil => simp at hfc; subst hfc; exact .inr ⟨p, r, m, rfl⟩
                  | cons _ _ => simp at hfc
                | cons _ _ => simp at hfc
            | _ => simp at hfc
        · cases h

theorem extractCbArrowUnique_unique {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {S rc res : Ty ι} {args : List (Ty ι)} {X : Ty ι → Fam} {rc' res' : Fam} {acc' : ArgFam}
    (h : extractCbArrowUnique G S = some (rc, args, res))
    (hsig : cbSigOf G X S rc' acc' res') :
    rc' = interT undefT (X rc) ∧ acc' = ArgsShort (args.map X) ∧ res' = X res := by
  obtain ⟨_, _, c, hc, a, hca, rfl, rfl, rfl⟩ := hsig
  unfold extractCbArrowUnique at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i a0 _
        split at h
        · rename_i hall
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have h1 := List.all_eq_true.mp hall c hc
          rcases hca with rfl | ⟨p, r, m, rfl⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at h1
            rw [h1.1.1, h1.1.2, h1.2]; exact ⟨rfl, rfl, rfl⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at h1
            rw [h1.1.1, h1.1.2, h1.2]; exact ⟨rfl, rfl, rfl⟩
        · cases h

/-- Polymorphic `.app` derivation check (`allowPoly := true`, `allowRequires := true`),
mirroring `PromiseCalls.requiresApp`. -/
@[nospecialize] def polyApp {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (k : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ProgramCertificates.Evidence ι → Bool
  | .node j (.app eff) ps =>
    eff.poly.isSome &&
    (ps.all fun p => ExpressionEffects.valueTerm (ProgramCertificates.claim p).term &&
      checkScope (ProgramCertificates.claim p).context.length (ProgramCertificates.claim p).term) &&
    decide (ProgramCertificates.LocalUsing G images j (.app eff)
      (ps.map ProgramCertificates.claim) codes (sums := sums)
      (allowRequires := true) (allowPoly := true)) &&
    ps.attach.all (fun p => ProgramCertificates.checkTreeUsing G images p.val codes sums) &&
    ((eff.requires.isNone && eff.pre.isEmpty) ||
      PromiseCalls.preconditionHolds (HeapKnowledge.unguardedByTypes G j.context k) eff j.term)
  | _ => false

/-- Polymorphic `.app` derivation, optionally wrapped in `.sub`. -/
@[nospecialize] def polyTree {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (k : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    ProgramCertificates.Evidence ι → Bool
  | .node j (.sub c) [p] =>
    decide (ProgramCertificates.LocalUsing G images j (.sub c) [ProgramCertificates.claim p] codes (sums := sums)) &&
      polyApp G images k codes sums p
  | p => polyApp G images k codes sums p

theorem polyApp_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (k : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (p : ProgramCertificates.Evidence ι) :
    polyApp (reassign G η) (images.reassign η) k codes sums p =
      polyApp G images k codes sums p := by
  cases p with
  | node j r ps =>
    cases r with
    | app eff =>
      unfold polyApp
      have hl := Parametricity.LocalRequires_reassign (G := G) (η := η) (images := images)
        j (.app eff) (ps.map ProgramCertificates.claim) codes sums true true
      have hp : ps.attach.all (fun x => ProgramCertificates.checkTreeUsing (reassign G η) (images.reassign η) x.val codes sums) =
          ps.attach.all (fun x => ProgramCertificates.checkTreeUsing G images x.val codes sums) := by
        congr 1; funext x; exact Parametricity.checkTree_reassign (G := G) (η := η) (images := images) x.val codes sums
      have hu := Parametricity.unguardedByTypes_reassign (G := G) (η := η) j.context k
      simp only [hl, hp, hu]
    | _ => rfl

theorem polyTree_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (images : InstanceImageCheck G) (k : HeapKnowledge.Knowledge)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι))
    (p : ProgramCertificates.Evidence ι) :
    polyTree (reassign G η) (images.reassign η) k codes sums p =
      polyTree G images k codes sums p := by
  cases p with
  | node j r ps =>
    cases r with
    | sub c =>
      cases ps with
      | cons q rest =>
        cases rest with
        | nil =>
          simp only [polyTree, polyApp_reassign]
          have hl := Parametricity.Local_reassign (G := G) (η := η) (images := images)
            j (.sub c) [ProgramCertificates.claim q] codes sums
          simp only [hl]
        | cons _ _ => simp only [polyTree]; exact polyApp_reassign G η images k codes sums _
      | nil => simp only [polyTree]; exact polyApp_reassign G η images k codes sums _
    | _ => simp only [polyTree]; exact polyApp_reassign G η images k codes sums _

/-- Output knowledge of a polymorphic call step checked via `polyTree`:
`ordinaryOutput k` extended with the selected signature's declared `@ensures`
facts (`PromiseCalls.ensuresAtoms`), guaranteed on normal exit by `PolyPromiseWith`. -/
def polyStepOutput {ι : Type} (t : Tm) (k : HeapKnowledge.Knowledge)
    (p : ProgramCertificates.Evidence ι) : HeapKnowledge.Knowledge :=
  let base := HeapExpressionRules.ordinaryOutput k
  match ExpressionEffects.selectedEffect p with
  | some eff =>
    if eff.schema.normal.facts.isEmpty then base
    else HeapKnowledge.dischargeGuards { base with indices := base.indices ++ PromiseCalls.ensuresAtoms eff t }
  | none => base

/-- Extract the `(receiver, arguments, result)` types from an `.app` derivation
(peeling optional `.sub` wrappers). -/
def cbDerivSig {ι : Type} : ProgramCertificates.Evidence ι → Option (Ty ι × List (Ty ι) × Ty ι)
  | .node _ (.sub _) [p] => cbDerivSig p
  | .node j (.app _) (_ :: jr :: jas) =>
      some ((ProgramCertificates.claim jr).type, jas.map (fun p => (ProgramCertificates.claim p).type), j.type)
  | _ => none

/-- Whether an inline closure's row `(receiver, arguments, result)` matches a
callback signature `(rc, args, res)` in `G`: exact receiver, arguments a prefix
of `args` (JS callbacks may omit trailing parameters), and result semantically
contained in `res` (equal, label-subset, or plain clause subsumption including
`.top` and `sourceClause → .source`, e.g. `undefined ≤ void`). -/
@[nospecialize] def cbRowMatches {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (e : CodeEntry ι)
    (sig : Ty ι × List (Ty ι) × Ty ι) : Bool :=
  e.row.receiver == sig.1 &&
  e.row.arguments.length ≤ sig.2.1.length &&
  e.row.arguments == sig.2.1.take e.row.arguments.length &&
  (e.row.result == sig.2.2 ||
   e.row.result.all (fun l => sig.2.2.contains l) ||
   (e.row.result.all (fun l => G.plain l) && sig.2.2.all (fun l => G.plain l) &&
     (e.row.result.flatMap G.clauses).all fun cl =>
       (sig.2.2.flatMap G.clauses).contains cl ||
       (sig.2.2.flatMap G.clauses).contains .top ||
       (PositiveNormalization.sourceClause cl && (sig.2.2.flatMap G.clauses).contains .source)))

theorem cbRowMatches_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι)
    (e : CodeEntry ι) (sig : Ty ι × List (Ty ι) × Ty ι) :
    cbRowMatches (reassign G η) e sig = cbRowMatches G e sig := rfl

private theorem argsT_take {As : List Fam} {k : Nat} {W : WorldT k} {args : List Tm}
    (h : ArgsT As k W args) : ∀ m, ArgsT (As.take m) k W (args.take m) := by
  induction As generalizing args with
  | nil =>
    cases args with
    | nil => intro _; simp [ArgsT]
    | cons _ _ => exact h.elim
  | cons A rest ih =>
    cases args with
    | nil => exact h.elim
    | cons a tl =>
      intro m
      cases m with
      | zero => trivial
      | succ m' => exact ⟨h.1, ih h.2 m'⟩

private theorem argsShort_take {Ps : List Fam} {k : Nat} {W : WorldT k} {args : List Tm} {m : Nat}
    (hm : m ≤ Ps.length) (h : ArgsShort Ps k W args) :
    ArgsShort (Ps.take m) k W (args.take m) := by
  obtain ⟨hlen, hT, hdrop⟩ := h
  refine ⟨by simp; omega, ?_, ?_⟩
  · have h1 := argsT_take hT m
    have htake : (Ps.take m).take (args.take m).length = (Ps.take args.length).take m := by
      simp [List.take_take, Nat.min_comm]
    rw [htake]
    exact h1
  · intro A hA
    have hmem : A ∈ Ps.drop args.length := by
      by_cases hle : args.length ≤ m
      · have hmin : (args.take m).length = args.length := by simp; omega
        rw [hmin] at hA
        have : (Ps.take m).drop args.length = (Ps.drop args.length).take (m - args.length) := List.drop_take
        rw [this] at hA
        exact List.mem_of_mem_take hA
      · have hmin : (args.take m).length = m := by simp; omega
        rw [hmin, List.drop_eq_nil_of_le (by simp; omega)] at hA
        cases hA
    exact hdrop A hmem

theorem cbRowMatches_result {ι : Type} [DecidableEq ι] {G : NormalGraph ι} {e : CodeEntry ι}
    {rc res : Ty ι} {args : List (Ty ι)}
    (h : cbRowMatches G e (rc, args, res) = true) :
    e.row.receiver = rc ∧
    (∀ n W xs, ArgsShort (args.map (meaning G)) n W xs →
      ArgsShort (e.row.arguments.map (meaning G)) n W (xs.take e.row.arguments.length)) ∧
    ∀ n W u, meaning G e.row.result n W u → meaning G res n W u := by
  simp only [cbRowMatches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hrc, hlen⟩, hpref⟩, hres⟩ := h
  refine ⟨hrc, fun n W xs hxs => ?_, fun n W u hu => ?_⟩
  · have hmap : e.row.arguments.map (meaning G) = (args.map (meaning G)).take e.row.arguments.length := by
      simpa [List.map_take] using congrArg (List.map (meaning G)) hpref
    rw [hmap]
    exact argsShort_take (by simpa using hlen) hxs
  · rcases hres with (heq | hsub) | ⟨⟨hplA, _⟩, hcl⟩
    · rwa [heq] at hu
    · obtain ⟨l, hl, hlu⟩ := hu
      exact ⟨l, hsub l hl, hlu⟩
    · rcases PositiveRules.mixed_cases (η := G.env) hu with ⟨c, hc, hcu⟩ | ⟨i, hi, hnp, _⟩
      · have hc_mem : c ∈ e.row.result.flatMap G.clauses := hc
        rcases hcl c hc_mem with (hin | htop) | ⟨hsc, hsrc⟩
        · exact PositiveRules.expand_sem_mpr ⟨c, hin, hcu⟩
        · exact PositiveRules.expand_sem_mpr
            ⟨.top, htop, ⟨(meaning_value hu), PositiveGraphs.builtinInvariant_of_withoutInvariant rfl _ _ _⟩⟩
        · have hval := PositiveNormalization.clauseIn_sound (q := .source)
            (by simpa [PositiveNormalization.clauseIn] using hsc) hcu.1
          have hinv : PositiveGraphs.builtinInvariant G (builtinValues G) .source n W u := by
            cases hci : c.carriesInvariant with
            | true =>
              have hbi := hcu.2
              unfold PositiveGraphs.builtinInvariant at hbi ⊢
              rw [hci] at hbi
              cases hgb : G.builtins <;>
                (simp only [hgb, PositiveNormalization.Clause.carriesInvariant, ↓reduceIte] at hbi ⊢; exact hbi)
            | false =>
              have hnt : c ≠ .top := by rintro rfl; simp [PositiveNormalization.sourceClause] at hsc
              exact PositiveGraphs.builtinInvariant_of_not_plain
                (PositiveNormalization.semWithArgs_not_plain hnt hci hcu.1)
          exact PositiveRules.expand_sem_mpr ⟨.source, hsrc, ⟨hval, hinv⟩⟩
      · exact absurd (hplA i hi) (by simp [hnp])

/-- Extract the callee's parameter types `(jas.map Sequent.type)` from a `polyTree`
derivation (peeling one `.sub` if present). -/
def polyDerivParamTys {ι : Type} : ProgramCertificates.Evidence ι → Option (List (Ty ι))
  | .node _ (.sub _) [p] => polyDerivParamTys p
  | .node _ (.app _) (_ :: _ :: jas) => some (jas.map fun p => (ProgramCertificates.claim p).type)
  | _ => none

/-- Extract the argument slot mapping `calleeRowPos ↦ callerSlot` for an `.invoke`
expression: position `0` is the receiver slot (if `.var`), position `i + 1` is
`args[i]` (if `.var`). -/
def callArgSlotOf (expr : Tm) (pos : Nat) : Option Nat :=
  match expr with
  | .invoke _ recv args =>
    match pos with
    | 0 => match recv with | .var s => some s | _ => none
    | i + 1 => match args[i]? with | some (.var s) => some s | _ => none
  | _ => none

/-- Whether a call argument term at position `pos` is guaranteed to evaluate to
`null` or `undefined` (omitted, literal `.nul`/`.undef`, or a variable whose
plain type contains only `null`/`undefined`). -/
def callArgIsEmpty {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι))
    (expr : Tm) (pos : Nat) : Bool :=
  let checkTm : Tm → Bool
    | .nul | .undef => true
    | .var s =>
      let T := ctx.getD s []
      s < ctx.length && (T.all fun i => G.plain i) && isUndefOrNulTy G T
    | _ => false
  match expr with
  | .invoke _ recv args =>
    match pos with
    | 0 => checkTm recv
    | i + 1 => match args[i]? with | none => true | some t => checkTm t
  | _ => false

theorem callArgIsEmpty_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (ctx : List (Ty ι)) (expr : Tm) (pos : Nat) :
    callArgIsEmpty (reassign G η) ctx expr pos = callArgIsEmpty G ctx expr pos := by
  have hplain : ∀ i, (reassign G η).plain i = G.plain i := fun _ => rfl
  unfold callArgIsEmpty
  cases expr with
  | invoke _ recv args =>
    cases pos with
    | zero => cases recv <;> simp [isUndefOrNulTy_reassign, hplain]
    | succ i =>
      cases args[i]? with
      | none => rfl
      | some t => cases t <;> simp [isUndefOrNulTy_reassign, hplain]
  | _ => rfl

/-- Remap every entry of `sp` through `f`, dropping any entry rooted at a
position `pos` with `isEmpty pos = true` (e.g., an omitted or `null`/`undefined`
call argument whose fields, spine, cells, and reach are empty). -/
def mapEffectSpecWithEmpty (f : Nat → Option Nat) (isEmpty : Nat → Bool)
    (sp : EffectSpec) : Option EffectSpec := do
  let entries ← sp.entries.foldrM (fun (r, c) acc =>
    match effectRegionRoot r with
    | some pos =>
      if isEmpty pos then some acc
      else (mapEffectRegion f r).map fun r' => (r', c) :: acc
    | none => (mapEffectRegion f r).map fun r' => (r', c) :: acc) []
  pure { entries := entries, dflt := sp.dflt }

theorem mapEffectSpecWithEmpty_bnd {f : Nat → Option Nat} {isEmpty : Nat → Bool}
    {sp sp' : EffectSpec}
    (hm : mapEffectSpecWithEmpty f isEmpty sp = some sp') {ρ₁ ρ₂ : Env}
    (hρ : ∀ x y, f x = some y → ρ₂ y = ρ₁ x) (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat)
    (hempty : ∀ x, isEmpty x = true → ∀ r, effectRegionRoot r = some x → r.mem modLoc ρ₁ h l = false) :
    sp'.bnd modLoc ρ₂ h l = sp.bnd modLoc ρ₁ h l := by
  unfold mapEffectSpecWithEmpty at hm
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
  obtain ⟨entries', hent, rfl⟩ := hm
  have hcov : ({ entries := entries', dflt := sp.dflt } : EffectSpec).cov modLoc ρ₂ h l =
      sp.cov modLoc ρ₁ h l := by
    simp only [EffectSpec.cov]
    have go : ∀ (es : List (EffectRegion × Change)) (es' : List (EffectRegion × Change)),
        es.foldrM (fun (r, c) acc =>
          match effectRegionRoot r with
          | some pos =>
            if isEmpty pos then some acc
            else (mapEffectRegion f r).map fun r' => (r', c) :: acc
          | none => (mapEffectRegion f r).map fun r' => (r', c) :: acc) [] = some es' →
        (es'.filter (fun p => p.1.mem modLoc ρ₂ h l)).map Prod.snd =
        (es.filter (fun p => p.1.mem modLoc ρ₁ h l)).map Prod.snd := by
      intro es
      induction es with
      | nil => intro es' h1; cases h1; rfl
      | cons e rest ih =>
        intro es' h1
        obtain ⟨r, c⟩ := e
        simp only [List.foldrM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
        obtain ⟨acc, hacc, hstep⟩ := h1
        cases hrt : effectRegionRoot r with
        | some pos =>
          rw [hrt] at hstep; dsimp only at hstep
          cases he : isEmpty pos with
          | true =>
            rw [he] at hstep
            simp only [↓reduceIte, Option.some.injEq] at hstep
            subst hstep
            have hfalse := hempty pos he r hrt
            simp only [List.filter_cons, hfalse]
            exact ih acc hacc
          | false =>
            rw [he] at hstep
            simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hstep
            obtain ⟨r', hr', rfl⟩ := hstep
            have hr_mem := mapEffectRegion_mem hr' hρ modLoc h l
            simp only [List.filter_cons, hr_mem]
            split <;> simp [ih acc hacc]
        | none =>
          rw [hrt] at hstep; dsimp only at hstep
          simp only [Option.map_eq_some_iff] at hstep
          obtain ⟨r', hr', rfl⟩ := hstep
          have hr_mem := mapEffectRegion_mem hr' hρ modLoc h l
          simp only [List.filter_cons, hr_mem]
          split <;> simp [ih acc hacc]
    exact go sp.entries entries' hent
  simp [EffectSpec.bnd, hcov]

theorem mapEffectSpecWithEmpty_dflt_hasModState_iff {f : Nat → Option Nat} {isEmpty : Nat → Bool}
    {sp sp' : EffectSpec} (hm : mapEffectSpecWithEmpty f isEmpty sp = some sp') :
    sp'.dflt = sp.dflt ∧ sp'.hasModState = sp.hasModState := by
  unfold mapEffectSpecWithEmpty at hm
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
  obtain ⟨entries', hent, rfl⟩ := hm
  refine ⟨rfl, ?_⟩
  simp only [EffectSpec.hasModState]
  have go : ∀ (es : List (EffectRegion × Change)) (es' : List (EffectRegion × Change)),
      es.foldrM (fun (r, c) acc =>
        match effectRegionRoot r with
        | some pos =>
          if isEmpty pos then some acc
          else (mapEffectRegion f r).map fun r' => (r', c) :: acc
        | none => (mapEffectRegion f r).map fun r' => (r', c) :: acc) [] = some es' →
      es'.any (fun (R, c) => R == .modState && c != .keep) =
      es.any (fun (R, c) => R == .modState && c != .keep) := by
    intro es
    induction es with
    | nil => intro es' h1; cases h1; rfl
    | cons e rest ih =>
      intro es' h1
      obtain ⟨r, c⟩ := e
      simp only [List.foldrM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
      obtain ⟨acc, hacc, hstep⟩ := h1
      cases hrt : effectRegionRoot r with
      | some pos =>
        rw [hrt] at hstep; dsimp only at hstep
        have hnotMod : (r == .modState) = false := by
          cases r <;> simp [effectRegionRoot] at hrt ⊢
        cases he : isEmpty pos with
        | true =>
          rw [he] at hstep
          simp only [↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          simp only [List.any_cons, hnotMod, Bool.false_and, Bool.false_or]
          exact ih acc hacc
        | false =>
          rw [he] at hstep
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hstep
          obtain ⟨r', hr', rfl⟩ := hstep
          have hnotMod' : (r' == .modState) = false := by
            cases r with
            | modState | fields => simp [effectRegionRoot] at hrt
            | base b =>
              simp only [mapEffectRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
            | reach _ _ =>
              simp only [mapEffectRegion, Option.map_eq_some_iff] at hr'
              obtain ⟨_, _, rfl⟩ := hr'; rfl
          simp only [List.any_cons, hnotMod, hnotMod', Bool.false_and, Bool.false_or]
          exact ih acc hacc
      | none =>
        rw [hrt] at hstep; dsimp only at hstep
        simp only [Option.map_eq_some_iff] at hstep
        obtain ⟨r', hr', rfl⟩ := hstep
        have hmodEq : (r' == .modState) = (r == .modState) := by
          cases r with
          | modState => cases hr'; rfl
          | fields => cases hr'; rfl
          | base b =>
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hr'
            obtain ⟨_, _, rfl⟩ := hr'; rfl
          | reach _ _ => simp [effectRegionRoot] at hrt
        simp only [List.any_cons, hmodEq, ih acc hacc]
  exact go sp.entries entries' hent

/-- Map a callee's `EffectSpec` to caller slots at an `.invoke` node, dropping
any entry rooted at an omitted or `null`/`undefined` actual argument. -/
def mapCallEffectSpec {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι))
    (expr : Tm) (sp : EffectSpec) : Option EffectSpec :=
  mapEffectSpecWithEmpty (callArgSlotOf expr) (callArgIsEmpty G ctx expr) sp

theorem mapCallEffectSpec_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (ctx : List (Ty ι)) (expr : Tm) (sp : EffectSpec) :
    mapCallEffectSpec (reassign G η) ctx expr sp = mapCallEffectSpec G ctx expr sp := by
  unfold mapCallEffectSpec
  have h : callArgIsEmpty (reassign G η) ctx expr = callArgIsEmpty G ctx expr := by
    funext pos; exact callArgIsEmpty_reassign G η ctx expr pos
  rw [h]

theorem rootedRegion_mem_false_of_nullish {ρ : Env} {pos : Nat} {r : EffectRegion}
    (hrt : effectRegionRoot r = some pos) (hnull : ρ pos = .undef ∨ ρ pos = .nul)
    (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat) :
    r.mem modLoc ρ h l = false := by
  have hread_cons : ∀ hd tl, HeapKnowledge.readPath h (ρ pos) (hd :: tl) = none := by
    intro hd tl; rcases hnull with h0 | h0 <;> simp [HeapKnowledge.readPath, h0]
  have hsc_nil : Footprints.spineCells h (ρ pos) = [] := by
    rcases hnull with h0 | h0 <;>
      simp [Footprints.spineCells, Footprints.entriesAt, Footprints.fieldsOf, HeapKnowledge.descriptorSpine, h0]
  cases r with
  | modState | fields => simp [effectRegionRoot] at hrt
  | reach x acc =>
    simp only [effectRegionRoot, Option.some.injEq] at hrt; subst hrt
    simp only [EffectRegion.mem, CallEffects.reachMem, List.any_eq_false]
    intro e _
    have hrv : ∀ p u, u ∈ CallEffects.reachVals h (ρ x) p → u = .undef ∨ u = .nul := by
      intro p
      cases p with
      | nil => intro u hu; simp [CallEffects.reachVals] at hu; subst hu; exact hnull
      | cons step rest =>
        intro u hu
        simp only [CallEffects.reachVals, List.foldl_cons] at hu
        have hstep_nil : CallEffects.stepVal h step (ρ x) = [] := by
          unfold CallEffects.stepVal
          split
          · simp [hsc_nil]
          · rcases hnull with h0 | h0 <;> simp [Footprints.fieldsOf, h0]
        have hfold_nil : ∀ (ps : List String), ps.foldl (fun vs s => vs.flatMap (CallEffects.stepVal h s)) [] = [] := by
          intro ps; induction ps with | nil => rfl | cons _ _ ih' => simpa using ih'
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hstep_nil, hfold_nil] at hu
        cases hu
    intro h1
    obtain ⟨u, hu, hcu⟩ := List.any_eq_true.mp h1
    have hlocs_nil : CallEffects.accEntryLocs h e u = [] := by
      rcases hrv e.path u hu with rfl | rfl <;>
        simp [CallEffects.accEntryLocs, Footprints.fieldsOf, Footprints.spineCells,
          Footprints.entriesAt, HeapKnowledge.descriptorSpine]
    simp [hlocs_nil] at hcu
  | base b =>
    cases b with
    | field x k =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      rcases hnull with h0 | h0 <;> simp [EffectRegion.mem, Region.mem, Footprints.fieldsOf, h0]
    | fields x =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      rcases hnull with h0 | h0 <;> simp [EffectRegion.mem, Region.mem, Footprints.fieldLocs, Footprints.fieldsOf, h0]
    | cells x =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      simp [EffectRegion.mem, Region.mem, hsc_nil]
    | path x p k =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil =>
        rcases hnull with h0 | h0 <;> simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, Footprints.fieldsOf, h0]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | pathFields x p =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil =>
        rcases hnull with h0 | h0 <;>
          simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, Footprints.fieldLocs, Footprints.fieldsOf, h0]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | pathCells x p =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, hsc_nil]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | spine x p =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil =>
        rcases hnull with h0 | h0 <;>
          simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, HeapKnowledge.elementsOf, h0]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | elemSpines x p =>
      simp only [effectRegionRoot, Confinement.regionRootOf, Option.some.injEq] at hrt; subst hrt
      cases p with
      | nil => simp [EffectRegion.mem, Region.mem, HeapKnowledge.readPath, hsc_nil]
      | cons hd tl => simp [EffectRegion.mem, Region.mem, hread_cons hd tl]
    | viewBuffer _ _ | cls _ | allFields | all => simp [effectRegionRoot, Confinement.regionRootOf] at hrt

theorem callArgIsEmpty_mem_false {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {ctx : List (Ty ι)} {fn recv : Tm} {argTms : List Tm} {n : Nat} {W : WorldT n}
    {ρ : Env} (he : ProgramTyping.EnvOk G ctx ρ n W)
    {pos : Nat} (hempty : callArgIsEmpty G ctx (.invoke fn recv argTms) pos = true)
    {r : EffectRegion} (hrt : effectRegionRoot r = some pos)
    (modLoc : CallEffects.WorldPreds) (h : Heap) (l : Nat) :
    r.mem modLoc (CallEffects.callEnv (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ))) h l = false := by
  have hcheck : ∀ t, (match t with
      | .nul | .undef => true
      | .var s =>
        let T := ctx.getD s []
        s < ctx.length && (T.all fun i => G.plain i) && isUndefOrNulTy G T
      | _ => false) = true →
      instantiate 0 ρ t = .undef ∨ instantiate 0 ρ t = .nul := by
    intro t ht
    cases t with
    | nul => exact .inr rfl
    | undef => exact .inl rfl
    | var s =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨hs, hpl⟩, hnu⟩ := ht
      have hty := he.2 s _ (List.getElem?_eq_getElem hs)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some] at hpl hnu
      exact isUndefOrNulTy_sound hpl hnu hty
    | _ => simp at ht
  have hnull : CallEffects.callEnv (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) pos = .undef ∨
      CallEffects.callEnv (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) pos = .nul := by
    cases pos with
    | zero =>
      simp only [callArgIsEmpty] at hempty
      simpa [CallEffects.callEnv] using hcheck recv hempty
    | succ i =>
      simp only [callArgIsEmpty] at hempty
      cases hget : argTms[i]? with
      | none =>
        simp [CallEffects.callEnv, List.getD_eq_getElem?_getD, hget]
      | some t =>
        rw [hget] at hempty
        have hgetm : (argTms.map (instantiate 0 ρ))[i]? = some (instantiate 0 ρ t) := by
          simp [hget]
        simpa [CallEffects.callEnv, List.getD_eq_getElem?_getD, hgetm] using hcheck t hempty
  exact rootedRegion_mem_false_of_nullish hrt hnull modLoc h l

/-- Map a `SelfPoly` row position `pos` (`0` = receiver, `i + 1` = param `i`) to
an entry slot index (shifting by `- 1` when `receiverless = true`). -/
def selfEntryPos (receiverless : Bool) (pos : Nat) : Option Nat :=
  if receiverless then
    match pos with
    | 0 => none
    | i + 1 => some i
  else some pos

/-- Map a `SelfPoly` row position `pos` to a current CFG slot at node `l` using
`sp.links`. -/
def selfNodeSlot (sp : SelfPoly) (l : Nat) (pos : Nat) : Option Nat :=
  (selfEntryPos sp.receiverless pos).bind (sp.links.at l).slotOf

/-- Map `sp.pe.own` to current CFG slots at node `l`, dropping any entry whose
root is not in `sp.links` (a sound under-approximation of `sp.pe.own` that
preserves `dflt` and `hasModState`). -/
def mapSelfOwnSub (sp : SelfPoly) (l : Nat) : EffectSpec :=
  { entries := sp.pe.own.entries.filterMap fun (R, c) =>
      (mapEffectRegion (selfNodeSlot sp l) R).map fun R' => (R', c)
    dflt := sp.pe.own.dflt }

theorem mapSelfOwnSub_dflt_hasModState (sp : SelfPoly) (l : Nat) :
    (mapSelfOwnSub sp l).dflt = sp.pe.own.dflt ∧
    (mapSelfOwnSub sp l).hasModState = sp.pe.own.hasModState := by
  refine ⟨rfl, ?_⟩
  simp only [mapSelfOwnSub, EffectSpec.hasModState]
  have go : ∀ (es : List (EffectRegion × Change)),
      (es.filterMap fun (R, c) => (mapEffectRegion (selfNodeSlot sp l) R).map fun R' => (R', c)).any
        (fun (R, c) => R == .modState && c != .keep) =
      es.any (fun (R, c) => R == .modState && c != .keep) := by
    intro es
    induction es with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨R, c⟩ := e
      cases R with
      | modState =>
        simp only [List.filterMap_cons, List.any_cons]
        exact congrArg (fun b => (EffectRegion.modState == .modState && c != .keep) || b) ih
      | fields =>
        simp only [List.filterMap_cons, List.any_cons, mapEffectRegion]
        exact congrArg (fun b => (EffectRegion.fields == .modState && c != .keep) || b) ih
      | base r =>
        simp only [List.filterMap_cons, List.any_cons]
        cases hm : mapEffectRegion (selfNodeSlot sp l) (.base r) with
        | none => simp [ih]
        | some R' =>
          have hnm : (R' == .modState) = false := by
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
            obtain ⟨_, _, rfl⟩ := hm; rfl
          simp [hnm, ih]
      | reach x acc =>
        simp only [List.filterMap_cons, List.any_cons]
        cases hm : mapEffectRegion (selfNodeSlot sp l) (.reach x acc) with
        | none => simp [ih]
        | some R' =>
          have hnm : (R' == .modState) = false := by
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
            obtain ⟨_, _, rfl⟩ := hm; rfl
          simp [hnm, ih]
  exact go sp.pe.own.entries

private theorem mapEffectRegion_readsNoHeap {f : Nat → Option Nat} {R R' : EffectRegion}
    (hnh : regionReadsNoHeap R = true) (hm : mapEffectRegion f R = some R') :
    regionReadsNoHeap R' = true := by
  cases R with
  | modState => cases hm; rfl
  | fields => simp [regionReadsNoHeap] at hnh
  | reach _ _ => simp [regionReadsNoHeap] at hnh
  | base r =>
    simp only [mapEffectRegion, Option.map_eq_some_iff] at hm
    obtain ⟨r', hmr', rfl⟩ := hm
    cases r with
    | field x k =>
      simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
      obtain ⟨_, _, rfl⟩ := hmr'; rfl
    | fields x =>
      simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
      obtain ⟨_, _, rfl⟩ := hmr'; rfl
    | spine x p =>
      cases p with
      | nil =>
        simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
        obtain ⟨_, _, rfl⟩ := hmr'; rfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | path x p fk =>
      cases p with
      | nil =>
        simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
        obtain ⟨_, _, rfl⟩ := hmr'; rfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | pathFields x p =>
      cases p with
      | nil =>
        simp only [mapFootprintRegion, Option.map_eq_some_iff] at hmr'
        obtain ⟨_, _, rfl⟩ := hmr'; rfl
      | cons _ _ => simp [regionReadsNoHeap] at hnh
    | cls _ | all | allFields | cells _ | viewBuffer _ _ | pathCells _ _ | elemSpines _ _ => simp [regionReadsNoHeap] at hnh

theorem mapSelfOwnSub_readsNoHeap {sp : SelfPoly} {l : Nat}
    (hnh : specReadsNoHeap sp.pe.own = true) :
    specReadsNoHeap (mapSelfOwnSub sp l) = true := by
  simp only [specReadsNoHeap, mapSelfOwnSub, List.all_eq_true, List.mem_filterMap] at hnh ⊢
  rintro ⟨R', c⟩ ⟨⟨R, c'⟩, hmem, hm⟩
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨R'', hmr, rfl, rfl⟩ := hm
  exact mapEffectRegion_readsNoHeap (hnh (R, c') hmem) hmr

/-- Map `sp.pe.own` to current CFG slots at node `l`: exact `mapEffectSpec` when
every root is in `sp.links`, or the sound sub-spec `mapSelfOwnSub` (dropping
unmapped roots) when `sp.pe.own.dflt == .keep`. -/
def mapSelfOwn (sp : SelfPoly) (l : Nat) : Option EffectSpec :=
  match mapEffectSpec (selfNodeSlot sp l) sp.pe.own with
  | some s => some s
  | none => if sp.pe.own.dflt == .keep then some (mapSelfOwnSub sp l) else none

theorem mapSelfOwn_dflt_hasModState {sp : SelfPoly} {l : Nat} {s : EffectSpec}
    (h : mapSelfOwn sp l = some s) :
    s.dflt = sp.pe.own.dflt ∧ s.hasModState = sp.pe.own.hasModState := by
  unfold mapSelfOwn at h
  cases hm : mapEffectSpec (selfNodeSlot sp l) sp.pe.own with
  | some s' =>
    rw [hm] at h; cases h
    unfold mapEffectSpec at hm
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
    obtain ⟨es', hes', rfl⟩ := hm
    refine ⟨rfl, ?_⟩
    simp only [EffectSpec.hasModState]
    have go : ∀ (es es' : List (EffectRegion × Change)),
        es.mapM (fun (r, c) => (mapEffectRegion (selfNodeSlot sp l) r).bind fun r' => some (r', c)) = some es' →
        es'.any (fun (R, c) => R == .modState && c != .keep) =
        es.any (fun (R, c) => R == .modState && c != .keep) := by
      intro es
      induction es with
      | nil => intro es' h1; simp at h1; subst h1; rfl
      | cons e rest ih =>
        intro es' h1
        obtain ⟨r, c⟩ := e
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h1
        obtain ⟨⟨r', c'⟩, ⟨r'', hr'', hrc⟩, tl', htl', rfl⟩ := h1
        cases hrc
        have hm_eq : (r' == .modState) = (r == .modState) := by
          cases r with
          | modState => cases hr''; rfl
          | fields => cases hr''; rfl
          | base b =>
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hr''
            obtain ⟨_, _, rfl⟩ := hr''; rfl
          | reach _ _ =>
            simp only [mapEffectRegion, Option.map_eq_some_iff] at hr''
            obtain ⟨_, _, rfl⟩ := hr''; rfl
        simp only [List.any_cons, hm_eq, ih tl' htl']
    exact go sp.pe.own.entries es' hes'
  | none =>
    rw [hm] at h
    cases hd : sp.pe.own.dflt == .keep with
    | false => rw [hd] at h; cases h
    | true => rw [hd] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact mapSelfOwnSub_dflt_hasModState sp l

theorem mapSelfOwn_readsNoHeap {sp : SelfPoly} {l : Nat} {s : EffectSpec}
    (hnh : specReadsNoHeap sp.pe.own = true) (h : mapSelfOwn sp l = some s) :
    specReadsNoHeap s = true := by
  unfold mapSelfOwn at h
  cases hm : mapEffectSpec (selfNodeSlot sp l) sp.pe.own with
  | some s' =>
    rw [hm] at h; cases h
    unfold mapEffectSpec at hm
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hm
    obtain ⟨es', hes', rfl⟩ := hm
    simp only [specReadsNoHeap, List.all_eq_true] at hnh ⊢
    have go : ∀ (es es' : List (EffectRegion × Change)),
        (∀ x ∈ es, regionReadsNoHeap x.1 = true) →
        es.mapM (fun (r, c) => (mapEffectRegion (selfNodeSlot sp l) r).bind fun r' => some (r', c)) = some es' →
        ∀ x ∈ es', regionReadsNoHeap x.1 = true := by
      intro es
      induction es with
      | nil => intro es' _ h1; simp at h1; subst h1; intro _ hx; cases hx
      | cons e rest ih =>
        intro es' hall h1
        obtain ⟨r, c⟩ := e
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h1
        obtain ⟨⟨r', c'⟩, ⟨r'', hr'', hrc⟩, tl', htl', rfl⟩ := h1
        cases hrc
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact mapEffectRegion_readsNoHeap (hall (r, c) (List.mem_cons_self ..)) hr''
        · exact ih tl' (fun y hy => hall y (List.mem_cons_of_mem _ hy)) htl' x htl
    exact go sp.pe.own.entries es' hnh hes'
  | none =>
    rw [hm] at h
    cases hd : sp.pe.own.dflt == .keep with
    | false => rw [hd] at h; cases h
    | true => rw [hd] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact mapSelfOwnSub_readsNoHeap hnh

private theorem maxChanges_le_of_subset {xs ys : List Change} (hne : xs ≠ [])
    (hsub : ∀ c ∈ xs, c ∈ ys) :
    (CallEffects.maxChanges xs).le (CallEffects.maxChanges ys) = true := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a as =>
    apply CallEffects.maxChanges_le_of_all
    intro c hc
    cases ys with
    | nil => cases hsub c hc
    | cons b bs => exact le_maxChanges_of_mem' (hsub c hc)

theorem mapSelfOwn_bnd_le {sp : SelfPoly} {l : Nat} {s : EffectSpec} {ρ env₀ : Env}
    (h : mapSelfOwn sp l = some s)
    (hρ : ∀ pos x, selfNodeSlot sp l pos = some x → ρ x = env₀ pos)
    (modLoc : CallEffects.WorldPreds) (hheap : Heap) (loc : Nat) :
    (s.bnd modLoc ρ hheap loc).le (sp.pe.own.bnd modLoc env₀ hheap loc) = true := by
  unfold mapSelfOwn at h
  cases hm : mapEffectSpec (selfNodeSlot sp l) sp.pe.own with
  | some s' =>
    rw [hm] at h; cases h
    rw [mapEffectSpec_bnd hm hρ]
    exact Change.le_refl _
  | none =>
    rw [hm] at h
    cases hd : sp.pe.own.dflt == .keep with
    | false => rw [hd] at h; cases h
    | true =>
      rw [hd] at h; simp only [↓reduceIte, Option.some.injEq] at h; subst h
      have hd_eq : sp.pe.own.dflt = .keep := beq_iff_eq.mp hd
      have hsub : ∀ c ∈ (mapSelfOwnSub sp l).cov modLoc ρ hheap loc, c ∈ sp.pe.own.cov modLoc env₀ hheap loc := by
        intro c hc
        simp only [EffectSpec.cov, mapSelfOwnSub, List.mem_map, List.mem_filter, List.mem_filterMap] at hc ⊢
        obtain ⟨⟨R', c'⟩, ⟨⟨⟨R, c''⟩, hmem, hm'⟩, hRm'⟩, rfl⟩ := hc
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm'
        obtain ⟨R'', hmr, rfl, rfl⟩ := hm'
        have hRm : R.mem modLoc env₀ hheap loc = true := by
          rwa [← mapEffectRegion_mem hmr hρ modLoc hheap loc]
        exact ⟨(R, c''), ⟨hmem, hRm⟩, rfl⟩
      unfold EffectSpec.bnd
      cases hcov1 : (mapSelfOwnSub sp l).cov modLoc ρ hheap loc with
      | nil =>
        have hd_sub : (mapSelfOwnSub sp l).dflt = .keep := hd_eq
        simp only [hd_sub]
        cases sp.pe.own.cov modLoc env₀ hheap loc with
        | nil => cases sp.pe.own.dflt <;> rfl
        | cons b bs => cases CallEffects.maxChanges (b :: bs) <;> rfl
      | cons a as =>
        cases hcov2 : sp.pe.own.cov modLoc env₀ hheap loc with
        | nil =>
          have hmem := hsub a (by rw [hcov1]; exact List.mem_cons_self ..)
          rw [hcov2] at hmem; cases hmem
        | cons b bs =>
          exact maxChanges_le_of_subset (List.cons_ne_nil a as)
            (fun c hc => by have := hsub c (by rw [hcov1]; exact hc); rwa [hcov2] at this)

/-- Whether a direct field region `(R, c)` rooted at a `maybeOwned` slot `(s, e)`
is covered by `sp.pe.own` on the entry-parameter branch (`ρ s = env₀ e`, with `e`
entry-public so `< h₀.length`) and by `hst.owned` on the fresh-object branch. -/
def isMaybeOwnedCovered (sp : SelfPoly) (l nEntry : Nat) (modHolders : Option (List Nat))
    (R : EffectRegion) (c : Change) : Bool :=
  match modHolders with
  | none => false
  | some mh =>
    match R with
    | .base (.field s fk) =>
      fk != arraySpineKey &&
      (sp.links.at l).maybeOwned.any fun (s', e) =>
        s' == s && e < nEntry && !mh.contains e &&
        sp.pe.own.entries.any fun (R', c') =>
          c.le c' &&
          match R' with
          | .base (.field p fk') => selfEntryPos sp.receiverless p == some e && fk' == fk
          | .base (.fields p) => selfEntryPos sp.receiverless p == some e
          | _ => false
    | .base (.fields s) =>
      (sp.links.at l).maybeOwned.any fun (s', e) =>
        s' == s && e < nEntry && !mh.contains e &&
        sp.pe.own.entries.any fun (R', c') =>
          c.le c' &&
          match R' with
          | .base (.fields p) => selfEntryPos sp.receiverless p == some e
          | _ => false
    | _ => false

theorem isMaybeOwnedCovered_sound {k₀ : Nat} {W₀ : WorldT k₀} {h₀ h₁ : Heap}
    {sp : SelfPoly} {l nEntry : Nat} {modHolders : Option (List Nat)}
    {L : List Tm} {d : Tm} {ρ : Env} {owned : Nat → Prop} {modLoc : CallEffects.WorldPreds}
    (hln : LinksAt W₀ h₀ (envOf L d) sp.links l ρ owned)
    (hownGe : ∀ loc, owned loc → h₀.length ≤ loc)
    (hdirect : ∀ mh, modHolders = some mh → ∀ e, e < nEntry → e ∉ mh →
      ModuleOwnership.DirectOldPublic W₀ h₀ (envOf L d e))
    {R : EffectRegion} {c : Change}
    (hcov : isMaybeOwnedCovered sp l nEntry modHolders R c = true) :
    (∀ loc, loc < h₀.length → R.mem modLoc ρ h₁ loc = true →
      c.le (sp.pe.own.bnd (CallEffects.WorldPreds.ofWorld W₀) (if sp.receiverless then fun pos => match pos with | 0 => .undef | i + 1 => envOf L d i else envOf L d) h₀ loc) = true) ∧
    (∀ loc, h₀.length ≤ loc → ¬ owned loc → R.mem modLoc ρ h₁ loc = false) := by
  let env₀ : Env := if sp.receiverless then fun pos => match pos with | 0 => .undef | i + 1 => envOf L d i else envOf L d
  have henv_pos : ∀ p e, selfEntryPos sp.receiverless p = some e → env₀ p = envOf L d e := by
    intro p e hp
    unfold selfEntryPos at hp; dsimp only [env₀]
    cases hr : sp.receiverless <;> simp only [hr, ↓reduceIte, Bool.false_eq_true] at hp ⊢
    · cases hp; rfl
    · cases p with
      | zero => cases hp
      | succ i => cases hp; rfl
  unfold isMaybeOwnedCovered at hcov
  cases hmh : modHolders with
  | none => rw [hmh] at hcov; cases hcov
  | some mh =>
    rw [hmh] at hcov
    cases R with
    | modState | fields | reach _ _ => cases hcov
    | base r =>
      cases r with
      | field s fk =>
        simp only [Bool.and_eq_true, bne_iff_ne] at hcov
        obtain ⟨hfk_ne, hany⟩ := hcov
        obtain ⟨⟨s', e⟩, hmem_mo, hcond⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        obtain ⟨⟨⟨hs_eq, he_lt⟩, he_nm⟩, hany_own⟩ := hcond
        subst hs_eq
        have he_nm' : e ∉ mh := fun hm => by rw [List.contains_iff_mem.mpr hm] at he_nm; cases he_nm
        obtain ⟨⟨R', c'⟩, hmem_own, hmatch⟩ := List.any_eq_true.mp hany_own
        simp only [Bool.and_eq_true] at hmatch
        obtain ⟨hle_c, hR'⟩ := hmatch
        have hdisj := hln.2.2 s' e hmem_mo
        constructor
        · intro loc hlt0 hRm
          simp only [EffectRegion.mem, Region.mem, beq_iff_eq] at hRm
          have hfl : loc ∈ Footprints.fieldLocs (ρ s') := by
            cases hlk : (Footprints.fieldsOf (ρ s')).lookup fk with
            | none => rw [hlk] at hRm; cases hRm
            | some l' =>
              rw [hlk] at hRm; simp only [Option.some.injEq] at hRm; subst l'
              have hpair : (fk, loc) ∈ Footprints.fieldsOf (ρ s') := lookup_mem_pair hlk
              exact List.mem_map.mpr ⟨(fk, loc), List.mem_filter.mpr ⟨hpair, by simp [hfk_ne]⟩, rfl⟩
          have hρs : ρ s' = envOf L d e := hdisj.resolve_right fun hown => by
            have := hownGe loc (hown loc hfl); omega
          have hR'm : R'.mem (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc = true := by
            cases R' with
            | modState | fields | reach _ _ => cases hR'
            | base r' =>
              cases r' with
              | field p fk' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hR'
                obtain ⟨hp, rfl⟩ := hR'
                simp only [EffectRegion.mem, Region.mem, beq_iff_eq, henv_pos p e hp, ← hρs]
                exact hRm
              | fields p =>
                simp only [beq_iff_eq] at hR'
                simp only [EffectRegion.mem, Region.mem, List.elem_iff, henv_pos p e hR', ← hρs]
                exact hfl
              | _ => cases hR'
          have hc'_in : c' ∈ sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc :=
            List.mem_map.mpr ⟨(R', c'), List.mem_filter.mpr ⟨hmem_own, hR'm⟩, rfl⟩
          unfold EffectSpec.bnd
          cases hcv : sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc with
          | nil => rw [hcv] at hc'_in; cases hc'_in
          | cons d0 ds =>
            rw [hcv] at hc'_in
            exact change_le_trans' hle_c (le_maxChanges_of_mem' hc'_in)
        · intro loc hge hno
          cases hRm : (EffectRegion.base (.field s' fk)).mem modLoc ρ h₁ loc with
          | false => rfl
          | true =>
            have hRm' : (Footprints.fieldsOf (ρ s')).lookup fk = some loc := by
              simpa [EffectRegion.mem, Region.mem] using hRm
            have hfl : loc ∈ Footprints.fieldLocs (ρ s') :=
              List.mem_map.mpr ⟨(fk, loc), List.mem_filter.mpr ⟨lookup_mem_pair hRm', by simp [hfk_ne]⟩, rfl⟩
            have hρs : ρ s' = envOf L d e := hdisj.resolve_right fun hown => hno (hown loc hfl)
            have hop := directOldPublic_noHeap_mem (R := .base (.field s' fk)) rfl rfl
              (hρs ▸ hdirect mh hmh e he_lt he_nm') hRm
            have := hop.1; omega
      | fields s =>
        obtain ⟨⟨s', e⟩, hmem_mo, hcond⟩ := List.any_eq_true.mp hcov
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        obtain ⟨⟨⟨hs_eq, he_lt⟩, he_nm⟩, hany_own⟩ := hcond
        subst hs_eq
        have he_nm' : e ∉ mh := fun hm => by rw [List.contains_iff_mem.mpr hm] at he_nm; cases he_nm
        obtain ⟨⟨R', c'⟩, hmem_own, hmatch⟩ := List.any_eq_true.mp hany_own
        simp only [Bool.and_eq_true] at hmatch
        obtain ⟨hle_c, hR'⟩ := hmatch
        have hdisj := hln.2.2 s' e hmem_mo
        constructor
        · intro loc hlt0 hRm
          simp only [EffectRegion.mem, Region.mem, List.elem_iff] at hRm
          have hρs : ρ s' = envOf L d e := hdisj.resolve_right fun hown => by
            have := hownGe loc (hown loc hRm); omega
          have hR'm : R'.mem (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc = true := by
            cases R' with
            | modState | fields | reach _ _ => cases hR'
            | base r' =>
              cases r' with
              | fields p =>
                simp only [beq_iff_eq] at hR'
                simp only [EffectRegion.mem, Region.mem, List.elem_iff, henv_pos p e hR', ← hρs]
                exact hRm
              | _ => cases hR'
          have hc'_in : c' ∈ sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc :=
            List.mem_map.mpr ⟨(R', c'), List.mem_filter.mpr ⟨hmem_own, hR'm⟩, rfl⟩
          unfold EffectSpec.bnd
          cases hcv : sp.pe.own.cov (CallEffects.WorldPreds.ofWorld W₀) env₀ h₀ loc with
          | nil => rw [hcv] at hc'_in; cases hc'_in
          | cons d0 ds =>
            rw [hcv] at hc'_in
            exact change_le_trans' hle_c (le_maxChanges_of_mem' hc'_in)
        · intro loc hge hno
          cases hRm : (EffectRegion.base (.fields s')).mem modLoc ρ h₁ loc with
          | false => rfl
          | true =>
            have hfl : loc ∈ Footprints.fieldLocs (ρ s') := by
              simpa [EffectRegion.mem, Region.mem] using hRm
            have hρs : ρ s' = envOf L d e := hdisj.resolve_right fun hown => hno (hown loc hfl)
            have hop := directOldPublic_noHeap_mem (R := .base (.fields s')) rfl rfl
              (hρs ▸ hdirect mh hmh e he_lt he_nm') hRm
            have := hop.1; omega
      | _ => cases hcov

/-- Widen every non-`.keep`, non-priv-owned entry of `sp` to `.any` so embedding
into an enclosing `ownOuter` guarantees `ownOuter.bnd = .any` (contradicting
`(ownOuter.bnd ...).le .scalar = true` in `OwnStep`'s `hPcov`). -/
def widenPublicNonKeep (nc : LocalConfinement.NodeConf) (sp : CallEffects.EffectSpec) :
    CallEffects.EffectSpec :=
  { entries := sp.entries.map fun (R, c) =>
      (R, if c == .keep || isPrivOwnedRegion nc.owned nc.ownedArr R then c else .any),
    dflt := sp.dflt }

/-- Whether every non-`.keep` entry of `sp` is either `Priv`-owned (`owned`/`ownedArr`),
rooted at a `publicSlots` slot, or a heap-independent region rooted at an entry-public
slot (so any location outside `Priv ∨ owned ∨ Extra` has `sp.bnd = .keep` under `hPcov`,
guaranteeing `ClosedOutRef` without `noLeak`). -/
def specOnlyPublicOrPriv (nc : LocalConfinement.NodeConf) (sp : CallEffects.EffectSpec)
    (entryPub : Nat → Bool := fun _ => false) : Bool :=
  sp.dflt == .keep &&
  sp.entries.all fun (R, c) =>
    c == .keep || isPrivOwnedRegion nc.owned nc.ownedArr R ||
    match effectRegionRoot R with
    | some x => nc.publicSlots.contains x || (regionReadsNoHeap R && entryPub x)
    | none => false

/-- Check one effect-variable instantiation `(k, ik)` of a `CallInst` (Rule **Inst**). -/
def checkCallInstVar {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (inputs : List (Ty ι)) (polyCodes : List (PolyCodeEntry ι)) (g : Goal)
    (nc : LocalConfinement.NodeConf) (node : Node) (fnSlot : Nat) (argTms : List Tm)
    (c : PointClaim ι) (ciNode : Nat) (calleePe : CallEffects.PolyEffect)
    (ownAtCaller : CallEffects.EffectSpec)
    (paramTys : List (Ty ι)) (noCbYet : Bool) (nonScopedLinks : HeapLinks.Links)
    (k : Nat) (ik : CallInstKind) :
    Option CallEffects.EffectSpec := do
  let width := c.context.length
  let B_k ← calleePe.bounds[k]?
  let B_atCaller ← mapEffectSpec (callArgSlotOf node.expression) B_k
  let cbsForK := calleePe.callbacks.filter (·.effectVar == k)
  let ownNoPrivLeak :=
    ownAtCaller.dflt == .keep &&
    ownAtCaller.entries.all fun (R, ch) =>
      ch.le .scalar || R == .modState || isPrivOwnedRegion nc.owned nc.ownedArr R
  match ik with
  | .empty =>
    let ok := cbsForK.all fun cb =>
      (extractCbArrowUnique G (paramTys.getD cb.param [])).isSome &&
      match argTms[cb.param]? with
      | none => true
      | some .undef => true
      | some .nul => true
      | some (.var s) =>
        let T := c.context.getD s []
        s < width && (T.all fun i => G.plain i) && isUndefOrNulTy G T
      | some _ => false
    if ok then some ⟨[], .keep⟩ else none
  | .closed spec cbSlot polyCodeIdx =>
    let pce ← polyCodes[polyCodeIdx]?
    let .closed codeSpec := pce.kind | none
    let e := pce.entry
    if e.spine.isSome then none
    let (_, orig) ← (g.closures.at ciNode).find? (·.1 == cbSlot)
    let origOk :=
      orig.arity == e.arity && orig.exprs == e.exprs && orig.conts == e.conts &&
      orig.start == e.start && orig.kind == .call && orig.rest == false &&
      orig.capSlots.length == e.captures.length &&
      (orig.capSlots.zip e.captures).all fun (cs, capTy) =>
        cs < width && c.context.getD cs [] == capTy
    let cbsOk := cbsForK.all fun cb =>
      argTms[cb.param]? == some (.var cbSlot) &&
      match extractCbArrowUnique G (paramTys.getD cb.param []) with
      | some sig => cbRowMatches G e sig
      | none => false
    let mapCap : Nat → Option Nat := fun s =>
      if s ≥ 1 + e.arity then orig.capSlots[s - (1 + e.arity)]? else none
    let specOk :=
      mapEffectSpec mapCap codeSpec == some spec &&
      specReadsNoHeap spec && spec.dflt == .keep &&
      checkWithinBound width nc spec B_atCaller
    let embedOk := match g.selfPoly with
      | none => true
      | some sp =>
        match mapSelfOwn sp ciNode with
        | none => false
        | some ownOuter =>
          checkOwnEmbed width nc noCbYet spec ownOuter &&
          (!sp.pe.ownConfined ||
            (specOnlyPublicOrPriv nc spec && checkOwnEmbed width nc noCbYet (widenPublicNonKeep nc spec) ownOuter))
    if origOk && cbsOk && specOk && embedOk then some spec else none
  | .forwardVar outerVar cbLinkParam freshOwnedSlots =>
    let sp ← g.selfPoly
    let B_outer ← sp.pe.bounds[outerVar]?
    let B_outerAt ← mapEffectSpec (selfNodeSlot sp ciNode) B_outer
    let outerEntrySlot ← (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2)
    let outerCbTy := inputs.getD outerEntrySlot []
    let outerArrow ← extractCbArrowUnique G outerCbTy
    let freshExtraOk := freshOwnedSlots.isEmpty ||
      (calleePe.ownConfined && fnSlot < width && !nc.holders.contains fnSlot && ownNoPrivLeak)
    let cbsOk := freshExtraOk && cbsForK.all fun cb =>
      match argTms[cb.param]? with
      | some (.var s) =>
        s == cbLinkParam &&
        (sp.links.at ciNode).links.contains (s, outerEntrySlot) &&
        extractCbArrowUnique G (paramTys.getD cb.param []) == some outerArrow &&
        checkForwardBound G (paramTys.getD cb.param []) s width nc freshOwnedSlots B_outerAt B_atCaller nonScopedLinks
      | _ => false
    if cbsOk then some B_outerAt else none
  | .joinInline outerVar extra cbSlot polyCodeIdx freshOwnedSlots =>
    let sp ← g.selfPoly
    let B_outer ← sp.pe.bounds[outerVar]?
    let B_outerAt ← mapEffectSpec (selfNodeSlot sp ciNode) B_outer
    let outerEntrySlot ← (sp.cbEntrySlots.find? (·.1 == outerVar)).map (·.2)
    let outerCbTy := inputs.getD outerEntrySlot []
    let outerArrow ← extractCbArrowUnique G outerCbTy
    let pce ← polyCodes[polyCodeIdx]?
    let .wrapper codeExtra capCbIdx codeBound capNonEscaping := pce.kind | none
    let e := pce.entry
    if e.spine.isSome then none
    let (_, orig) ← (g.closures.at ciNode).find? (·.1 == cbSlot)
    let outerCbSlot ← orig.capSlots[capCbIdx]?
    let origOk :=
      orig.arity == e.arity && orig.exprs == e.exprs && orig.conts == e.conts &&
      orig.start == e.start && orig.kind == .call && orig.rest == false &&
      orig.capSlots.length == e.captures.length &&
      (!((g.scopedSlots.at ciNode).contains outerCbSlot) || capNonEscaping) &&
      (orig.capSlots.zip e.captures).all (fun (cs, capTy) =>
        cs < width && c.context.getD cs [] == capTy) &&
      (sp.links.at ciNode).links.contains (outerCbSlot, outerEntrySlot) &&
      extractCbArrowUnique G (e.captures.getD capCbIdx []) == some outerArrow
    let mapCap : Nat → Option Nat := fun s =>
      if s ≥ 1 + e.arity then orig.capSlots[s - (1 + e.arity)]? else none
    let B_forExtra := if freshOwnedSlots.isEmpty then B_atCaller else stripPrivKeep nc B_atCaller
    let specsOk :=
      mapEffectSpec mapCap codeExtra == some extra &&
      ((codeBound == ⟨[], .any⟩ && B_atCaller.wf &&
        B_atCaller.entries.all fun (R, c) =>
          c == .keep && (regionReadsNoHeap R || match R with
            | .reach x _ => freshOwnedSlots.isEmpty || (x < width && !nc.holders.contains x)
            | _ => false)) ||
       mapEffectSpec mapCap codeBound == some B_outerAt) &&
      specReadsNoHeap extra && extra.dflt == .keep &&
      checkWithinBound width nc extra B_forExtra
    let embedOk :=
      match mapSelfOwn sp ciNode with
      | none => false
      | some ownOuter =>
        checkOwnEmbed width nc noCbYet extra ownOuter &&
        (!sp.pe.ownConfined ||
          (specOnlyPublicOrPriv nc extra && checkOwnEmbed width nc noCbYet (widenPublicNonKeep nc extra) ownOuter) ||
          (orig.capSlots.zipIdx.all fun (cs, ci_idx) =>
            ci_idx == capCbIdx || isInertTy G (c.context.getD cs []) ||
            (sp.links.at ciNode).links.any fun (s, op) => s == cs && isOwnCaptureSlot sp inputs.length op))
    let freshExtraOk := freshOwnedSlots.isEmpty ||
      (calleePe.ownConfined && fnSlot < width && !nc.holders.contains fnSlot && ownNoPrivLeak &&
       cbSlot < width && !nc.holders.contains cbSlot &&
       extra.entries.all fun (R, ch) => ch == .keep || R == .modState || isPrivOwnedRegion nc.owned nc.ownedArr R)
    let cbsOk := freshExtraOk && cbsForK.all fun cb =>
      argTms[cb.param]? == some (.var cbSlot) &&
      (match extractCbArrowUnique G (paramTys.getD cb.param []) with
       | some sig => cbRowMatches G e sig
       | none => false) &&
      (freshOwnedSlots.isEmpty || isInertCbParam G (paramTys.getD cb.param [])) &&
      checkForwardBound G outerCbTy outerCbSlot width nc freshOwnedSlots B_outerAt B_atCaller nonScopedLinks
    if origOk && specsOk && embedOk && cbsOk then
      some (combineSpecs extra B_outerAt)
    else none

/-- Guard ensuring that when a callback instantiation uses `.modState` (`hasModState`),
every location `m ≥ s.h.length` allocated after the call entry has `B_at.bnd = .any`
at every intermediate heap `h₁` preserved by `totalSpec`: every entry of `B_at` is
either non-`.modState` heap-free (so `< s.h.length`), `.any`, or a `.reach x acc`
kept unchanged by `totalSpec` (so `reachMem` at `h₁` equals `reachMem` at `s.h`, `< s.h.length`). -/
def modStateBoundGuard (totalSpec : CallEffects.EffectSpec) (nc : LocalConfinement.NodeConf)
    (B_at : CallEffects.EffectSpec) (links : HeapLinks.Links := []) : Bool :=
  let kept := Confinement.specKeptReaches totalSpec nc.publicSlots.contains nc.owned nc.ownedArr nc.freshFields
  B_at.dflt == .any && B_at.wf &&
  B_at.entries.all fun (R, c) =>
    R != .modState &&
    (regionReadsNoHeap R || c == .any ||
     match R with
     | .reach x acc =>
       kept.any (fun (y, accY) => (y == x && accY == acc) || subReachFrom links accY x acc 4 y []) ||
       (totalSpec.dflt == .keep && totalSpec.entries.all fun (R', c') =>
         c' == .keep || R'.disjoint (.reach x acc) ||
         (R' == .modState && nc.publicSlots.contains x) ||
         match R' with
         | .base r' => Confinement.localRegion nc.owned nc.ownedArr nc.freshFields r' && nc.publicSlots.contains x
         | _ => false)
     | _ => false)

/-- Check one `CallInst` at CFG node `ci.node` (`node.expression` is a
polymorphic `.invoke`). Returns `true` iff every effect-variable instantiation
satisfies Rule **Inst** (and embeds into enclosing `selfPoly` if present),
every callback matches `polyCodes` / `ClosureTable` / outer `cbEntrySlots`,
and `ci.resultSpec` covers the combined effect at caller slots. -/
def checkCallInst {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (ci : CallInst) : Bool :=
  match deriv, node.expression with
  | some d, .invoke (.var fnSlot) _ argTms =>
    let nc := conf.at ci.node
    let width := c.context.length
    let derivOk :=
      (ProgramCertificates.claim d).term == node.expression &&
      (ProgramCertificates.claim d).type == c.type &&
      PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
      polyTree G images stepK codes sums d
    if !derivOk then false
    else
      match ExpressionEffects.selectedEffect d, polyDerivParamTys d with
      | some eff, some paramTys =>
        match eff.poly with
        | none => false
        | some calleePe =>
          if ci.insts.length != calleePe.bounds.length then false
          else if ci.width != width then false
          else if !calleePe.callbacks.all (fun cb => cb.effectVar < calleePe.bounds.length) then false
          else if !ci.pubSlots.all nc.publicSlots.contains then false
          else
            match mapCallEffectSpec G c.context node.expression calleePe.own with
            | none => false
            | some ownAtCaller =>
              let noCbYet : Bool := match g.selfPoly with
                | none => true
                | some sp => sp.isBeforeCb ci.node
              let ownEmbedOk : Bool := match g.selfPoly with
                | none => true
                | some sp =>
                  match mapSelfOwn sp ci.node with
                  | none => false
                  | some ownOuter =>
                    let maybeOwn := isMaybeOwnedCovered sp ci.node inputs.length conf.modHolders
                    let ownWidened := widenPublicNonKeep nc ownAtCaller
                    (checkOwnEmbed width nc noCbYet ownAtCaller ownOuter (maybeOwn := maybeOwn) ||
                     checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at ci.node) ownAtCaller) ownOuter (maybeOwn := maybeOwn)) &&
                    (!sp.pe.ownConfined ||
                     (specOnlyPublicOrPriv nc ownAtCaller &&
                       (checkOwnEmbed width nc noCbYet ownWidened ownOuter (maybeOwn := maybeOwn) ||
                        checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at ci.node) ownWidened) ownOuter (maybeOwn := maybeOwn))) ||
                     (calleePe.ownConfined &&
                      (sp.links.at ci.node).links.any fun (s, op) =>
                        s == fnSlot && isOwnCaptureSlot sp inputs.length op))
              if !ownEmbedOk then false
              else
                let nonScopedLinks : HeapLinks.Links :=
                  stepK.links.filter fun lk =>
                    !(g.scopedSlots.at ci.node).contains lk.cell &&
                    !(g.scopedSlots.at ci.node).contains lk.value
                match ci.insts.zipIdx.mapM (fun (ik, k) =>
                    checkCallInstVar G inputs polyCodes g nc node fnSlot argTms c ci.node calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik) with
                | none => false
                | some varSpecs =>
                  let anyFresh : Bool := ci.insts.any fun
                    | .forwardVar _ _ fr | .joinInline _ _ _ _ fr => !fr.isEmpty
                    | _ => false
                  let freshAnchAll : Bool := !anyFresh ||
                    ci.insts.zipIdx.all fun (ik, k) =>
                      let cbsK := calleePe.callbacks.filter (·.effectVar == k)
                      cbsK.isEmpty ||
                      (cbsK.all (fun cb => isInertCbParam G (paramTys.getD cb.param [])) &&
                       match ik with
                       | .empty => true
                       | .closed _ cbSlot _ | .joinInline _ _ cbSlot _ _ =>
                           cbSlot < width && !nc.holders.contains cbSlot
                       | .forwardVar _ cbLinkParam _ =>
                           cbLinkParam < width && !nc.holders.contains cbLinkParam)
                  let totalSpec := varSpecs.foldl combineSpecs ownAtCaller
                  let modGuardOk : Bool := ci.insts.zipIdx.all fun (ik, k) =>
                    let needsMod : Bool := match ik with
                      | .closed spec _ _ => spec.hasModState
                      | .joinInline _ extra _ _ _ => extra.hasModState
                      | _ => false
                    !needsMod || match calleePe.bounds[k]?.bind (mapEffectSpec (callArgSlotOf node.expression)) with
                      | some B_at => modStateBoundGuard totalSpec nc B_at nonScopedLinks
                      | none => false
                  let ensNonScoped : Bool :=
                    (PromiseCalls.ensuresAtoms eff node.expression).all fun a =>
                      a.fact.slots.all fun s => s == 0 || !(g.scopedSlots.at ci.node).contains (s - 1)
                  !LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv nc &&
                  ensNonScoped && freshAnchAll && modGuardOk &&
                  ci.resultSpec == totalSpec && ci.resultSpec.wf &&
                  -- If inside `SelfPoly`, preserve `B_outer.Same` across the call
                  (match g.selfPoly with
                   | none => true
                   | some sp =>
                     sp.pe.bounds.all fun B_j =>
                       specReadsNoHeap B_j ||
                       match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
                       | none => false
                       | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => nc.publicSlots.contains x))
      | _, _ => false
  | _, _ => false

/-- Check one bounded-callback call node `cb` inside `SelfPoly` (`Rule Bound` + `Rule Anch`). -/
def checkCbNode {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (sp : SelfPoly) (conf : LocalConfinement.Table)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (cb : CbCallNode) : Bool :=
  match deriv, node.expression with
  | some d, .invoke (.var fnSlot) recv argTms =>
    let nc := conf.at cb.node
    fnSlot == cb.cbSlot &&
    recv == .undef &&
    !LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv nc &&
    ProgramCertificates.checkScope c.context.length node.expression &&
    ExpressionEffects.valueTerm recv && argTms.all ExpressionEffects.valueTerm &&
    cb.pubSlots.all nc.publicSlots.contains &&
    (ProgramCertificates.claim d).term == node.expression &&
    PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
    (ProgramCertificates.checkTreeUsing G images d codes sums ||
      PromiseCalls.requiresTree G images stepK codes sums d) &&
    match sp.cbEntrySlots.find? (·.1 == cb.cbVar), sp.pe.bounds[cb.cbVar]? with
    | some (_, entrySlot), some B_entry =>
      (sp.links.at cb.node).links.contains (cb.cbSlot, entrySlot) &&
      mapEffectSpec (selfNodeSlot sp cb.node) B_entry == some cb.boundAtNode &&
      cb.boundAtNode.wf &&
      (match extractCbArrowUnique G (inputs.getD entrySlot []), extractCbArrowUnique G (c.context.getD cb.cbSlot []) with
       | some a1, some a2 => a1 == a2 && cbDerivSig d == some a1
       | _, _ => false) &&
      -- `B_j.Same` preserved for all `B_j ∈ sp.pe.bounds`
      sp.pe.bounds.all fun B_j =>
        specReadsNoHeap B_j ||
        match mapEffectSpec (selfNodeSlot sp cb.node) B_j with
        | none => false
        | some B_jAt => specPreservesSame cb.boundAtNode B_jAt (fun x => nc.publicSlots.contains x)
    | _, _ => false
  | _, _ => false

/-- Check that every operand of an `.invoke` is either inert, a primitive
literal, or entry-linked to an own-step capture slot (`isOwnCaptureSlot`) so
caller `noLeak` gives `NoPrivRef` on the entire instantiated call term. -/
def invokeNoLeak {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (ctx : List (Ty ι))
    (links : List (Nat × Nat)) (sp : SelfPoly) (nEntry : Nat) : Tm → Bool
  | .invoke fn recv args =>
    let opOk : Tm → Bool
      | .var s =>
          isInertTy G (ctx.getD s []) ||
          links.any fun (s', origPos) => s' == s && isOwnCaptureSlot sp nEntry origPos
      | .undef | .nul | .tru | .fls | .num _ | .str _ => true
      | _ => false
    opOk fn && opOk recv && args.all opOk
  | _ => false

theorem invokeNoLeak_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (ctx : List (Ty ι)) (links : List (Nat × Nat))
    (sp : SelfPoly) (nEntry : Nat) (t : Tm) :
    invokeNoLeak (reassign G η) ctx links sp nEntry t =
      invokeNoLeak G ctx links sp nEntry t := by
  have hi : isInertTy (reassign G η) = isInertTy G := by
    funext S; simp only [isInertTy, Parametricity.expand_reassign]; rfl
  simp only [invokeNoLeak, hi]

/-- Check one non-callback, non-poly-call own-step node inside `SelfPoly`. -/
def checkOwnStep {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (nEntry : Nat) (sp : SelfPoly) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  let nc := conf.at l
  let width := c.context.length
  let noCbYet := sp.isBeforeCb l
  let keepsBounds := fun (stepSpec : CallEffects.EffectSpec) =>
    sp.pe.bounds.all fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt => specPreservesSame stepSpec B_jAt (fun x => nc.publicSlots.contains x)
  -- Pure / allocating steps extend the heap by a prefix; every region except the
  -- global-heap-scanning `.allFields` (`isSpineCell`) is prefix-invariant.
  if Purity.inspectTerm node.expression && checkScope width node.expression then
    sp.pe.bounds.all fun B_j => B_j.entries.all fun (R, _) => R != .base .allFields
  else if LocalConfinement.isConfArrElemWrite width nc node.expression then
    -- Modifies only a locally confined `ownedArr` spine/cell (disjoint from all non-holder `B_j` roots).
    sp.pe.bounds.all fun B_j =>
      specReadsNoHeap B_j ||
      match mapEffectSpec (selfNodeSlot sp l) B_j with
      | none => false
      | some B_jAt =>
        B_jAt.entries.all fun (R, _) =>
          regionReadsNoHeap R ||
          match R with
          | .reach y _ => y < width && !nc.holders.contains y
          | _ => false
  else
    match node.expression with
    | .writeAt f (.var x) (.var y) =>
      if x < width && y < width then
        -- Case 2a: write to locally confined `owned` object
        if f != arraySpineKey && nc.owned.contains x &&
            (sp.pe.bounds.all fun B_j =>
              specReadsNoHeap B_j ||
              match mapEffectSpec (selfNodeSlot sp l) B_j with
              | none => false
              | some B_jAt =>
                B_jAt.entries.all fun (R, _) =>
                  regionReadsNoHeap R ||
                  match R with
                  | .reach z _ => z < width && !nc.holders.contains z
                  | _ => false) then
          true
        -- Case 2b: direct write to an entry-linked param field covered by `sp.pe.own`
        else if (sp.links.at l).links.any (fun (s, origPos) =>
            s == x &&
            sp.pe.own.entries.any (fun (R, ch) =>
              ((ch == .any && (!sp.pe.ownConfined || isInertTy G (c.context.getD y []) || nc.publicSlots.contains x)) ||
               (ch == .scalar && fieldIsInert G (c.context.getD x []) f && isInertTy G (c.context.getD y []))) &&
              match R with
              | .base (.field p fk) => selfEntryPos sp.receiverless p == some origPos && fk == f
              | _ => false)) &&
            keepsBounds ⟨[(.base (.field x f), .any)], .keep⟩ then
          true
        -- Case 2c: direct write to a module-confined `modOwned` object covered by `@state: any`
        else if (sp.links.at l).modOwned.contains x && noCbYet &&
            (!sp.pe.ownConfined || isInertTy G (c.context.getD y [])) &&
            sp.pe.own.entries.any (fun (R, ch) => ch == .any && R == .modState) &&
            keepsBounds CallEffects.EffectSpec.modStateOnly then
          true
        -- Case 2d: direct write to a `maybeOwned` defaulted-param field covered by `sp.pe.own`
        else if f != arraySpineKey &&
            (sp.links.at l).maybeOwned.any (fun (s, origPos) =>
              s == x &&
              sp.pe.own.entries.any (fun (R, ch) =>
                ((ch == .any && (!sp.pe.ownConfined || isInertTy G (c.context.getD y []))) ||
                 (ch == .scalar && fieldIsInert G (c.context.getD x []) f && isInertTy G (c.context.getD y []))) &&
                match R with
                | .base (.field p fk) => selfEntryPos sp.receiverless p == some origPos && fk == f
                | _ => false)) &&
            keepsBounds ⟨[(.base (.field x f), .any)], .keep⟩ then
          true
        else false
      else false
    | _ =>
      if LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv nc &&
          (sp.pe.bounds.all fun B_j =>
            specReadsNoHeap B_j ||
            match mapEffectSpec (selfNodeSlot sp l) B_j with
            | none => false
            | some B_jAt =>
              B_jAt.entries.all fun (R, _) =>
                regionReadsNoHeap R ||
                match R with
                | .reach z _ => z < width && !nc.holders.contains z
                | _ => false) then
        true
      else
        match LocalConfinement.modCallSpec G images codes sums c node stepK deriv,
              mapSelfOwn sp l with
        | some callSpec, some ownAtNode =>
          let entryPub := isEntryPublicSlot conf.modHolders nEntry (sp.links.at l).links
          let maybeOwn := isMaybeOwnedCovered sp l nEntry conf.modHolders
          let callWidened := widenPublicNonKeep nc callSpec
          (checkOwnEmbed width nc noCbYet callSpec ownAtNode entryPub maybeOwn ||
           checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at l) callSpec) ownAtNode entryPub maybeOwn) &&
          (!sp.pe.ownConfined ||
           (specOnlyPublicOrPriv nc callSpec entryPub &&
             (checkOwnEmbed width nc noCbYet callWidened ownAtNode entryPub maybeOwn ||
              checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at l) callWidened) ownAtNode entryPub maybeOwn)) ||
           ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
            invokeNoLeak G c.context (sp.links.at l).links sp nEntry node.expression)) &&
          keepsBounds callSpec
        | _, _ => false

/-- Check that `sp.beforeCb` is a sound under-approximation of "no bounded
callback or forwarding polymorphic call has run yet" at node `l`. -/
def checkBeforeCbNode (g : Goal) (sp : SelfPoly) (l : Nat) (node : Node) : Bool :=
  let mayRunCb :=
    sp.cbNodes.any (·.node == l) ||
    g.callInsts.any (fun ci => ci.node == l && ci.insts.any fun
      | .forwardVar .. | .joinInline .. => true
      | .empty | .closed .. => false)
  let outVal := sp.isBeforeCb l && !mayRunCb
  let normalOk := (LocalConfinement.normalExits node).all fun (t, _) =>
    !sp.isBeforeCb t.label || outVal
  let handOk := node.handler.isNone
  normalOk && handOk

/-- Check `Goal` at start label `start`. -/
def checkGoalStart (g : Goal) (start : Nat) : Bool :=
  checkClosureStart g.closures start &&
  match g.selfPoly with
  | none => true
  | some sp =>
    sp.pe.own.wf &&
    specReadsNoHeap sp.pe.own &&
    sp.pe.bounds.all (·.wf) &&
    sp.pe.callbacks.all (·.preWf) &&
    checkEntryLinksStart sp.links start sp.confined

/-- Check `Goal` at one visited CFG node `l`. -/
def checkGoalNode {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  let retAliasAt : Option Nat :=
    if LocalConfinement.freeSlotsNotIn c.context.length 0 (g.scopedSlots.at l) node.expression then
      LocalConfinement.callRetAliasSlot G images codes sums c node stepK deriv
    else none
  checkClosureNode g.closures l node &&
  (match g.selfPoly with
   | none => true
   | some sp => checkEntryLinksNode sp.links c.context.length l node retAliasAt (conf.at l).owned && checkBeforeCbNode g sp l node) &&
  -- Every polymorphic call node must appear in `g.callInsts` and pass `checkCallInst`.
  let isPolyCall : Bool := match deriv with
    | some d => match ExpressionEffects.selectedEffect d with
      | some eff => eff.poly.isSome
      | none => false
    | none => false
  let instAt := g.callInsts.find? (·.node == l)
  let instOk : Bool := match instAt with
    | some ci => checkCallInst G images codes sums inputs polyCodes g conf node c stepK deriv ci
    | none => !isPolyCall
  let selfOk : Bool := match g.selfPoly with
    | none => true
    | some sp =>
      match instAt with
      | some _ => true -- already checked ownEmbed & B.Same inside `checkCallInst`
      | none =>
        match sp.cbNodes.find? (·.node == l) with
        | some cb => checkCbNode G images codes sums inputs sp conf node c stepK deriv cb
        | none => checkOwnStep G images codes sums inputs.length sp conf l node c stepK deriv
  instOk && selfOk

theorem isInertCbParam_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (T : Ty ι) :
    isInertCbParam (reassign G η) T = isInertCbParam G T := by
  have h1 : isInertTy (reassign G η) = isInertTy G := by
    funext S
    simp only [isInertTy, Parametricity.expand_reassign]
    rfl
  have h2 : (reassign G η).plain = G.plain := rfl
  have h3 : (reassign G η).clauses = G.clauses := rfl
  simp only [isInertCbParam, isInertArrow, h1, h2, h3]

theorem checkForwardBound_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (cbParamTy : Ty ι) (cbSlot width : Nat)
    (nc : LocalConfinement.NodeConf) (freshOwnedSlots : List Nat) (B_outer B_inner : EffectSpec)
    (links : HeapLinks.Links := []) :
    checkForwardBound (reassign G η) cbParamTy cbSlot width nc freshOwnedSlots B_outer B_inner links =
      checkForwardBound G cbParamTy cbSlot width nc freshOwnedSlots B_outer B_inner links := by
  simp only [checkForwardBound, isInertCbParam_reassign]

theorem checkCallInstVar_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (inputs : List (Ty ι)) (polyCodes : List (PolyCodeEntry ι))
    (g : Goal) (nc : LocalConfinement.NodeConf) (node : Node) (fnSlot : Nat) (argTms : List Tm)
    (c : PointClaim ι) (ciNode : Nat) (calleePe : CallEffects.PolyEffect)
    (ownAtCaller : CallEffects.EffectSpec)
    (paramTys : List (Ty ι)) (noCbYet : Bool) (nonScopedLinks : HeapLinks.Links)
    (k : Nat) (ik : CallInstKind) :
    checkCallInstVar (reassign G η) inputs polyCodes g nc node fnSlot argTms c ciNode calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik =
      checkCallInstVar G inputs polyCodes g nc node fnSlot argTms c ciNode calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik := by
  have hplain : ∀ i, (reassign G η).plain i = G.plain i := fun _ => rfl
  have hi : ∀ S, isInertTy (reassign G η) S = isInertTy G S := fun S => by
    simp only [isInertTy, Parametricity.expand_reassign]; rfl
  unfold checkCallInstVar
  cases ik <;> simp only [isUndefOrNulTy_reassign, extractCbArrowUnique_reassign,
    cbRowMatches_reassign, checkForwardBound_reassign, isInertCbParam_reassign, hplain, hi]

theorem checkCallInst_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (ci : CallInst) :
    checkCallInst (reassign G η) (images.reassign η) codes sums inputs polyCodes g conf node c stepK deriv ci =
      checkCallInst G images codes sums inputs polyCodes g conf node c stepK deriv ci := by
  cases deriv with
  | none => rfl
  | some d =>
    cases node with
    | mk expr cont hand =>
      cases expr with
      | invoke fn recv argTms =>
        cases fn with
        | var fnSlot =>
          simp only [checkCallInst, Parametricity.intRefines_reassign, polyTree_reassign,
            mapCallEffectSpec_reassign, checkCallInstVar_reassign, isInertCbParam_reassign,
            LocalConfinement.confinedCallNormal_reassign]
        | _ => rfl
      | _ => rfl

theorem checkCbNode_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (sp : SelfPoly) (conf : LocalConfinement.Table)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (cb : CbCallNode) :
    checkCbNode (reassign G η) (images.reassign η) codes sums inputs sp conf node c stepK deriv cb =
      checkCbNode G images codes sums inputs sp conf node c stepK deriv cb := by
  cases deriv with
  | none => rfl
  | some d =>
    cases node with
    | mk expr cont hand =>
      cases expr with
      | invoke fn recv argTms =>
        cases fn with
        | var fnSlot =>
          simp only [checkCbNode, Parametricity.intRefines_reassign, Parametricity.checkTree_reassign,
            Parametricity.requiresTree_reassign, extractCbArrowUnique_reassign,
            LocalConfinement.confinedCallNormal_reassign]
        | _ => rfl
      | _ => rfl

theorem checkOwnStep_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (nEntry : Nat) (sp : SelfPoly) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    checkOwnStep (reassign G η) (images.reassign η) codes sums nEntry sp conf l node c stepK deriv =
      checkOwnStep G images codes sums nEntry sp conf l node c stepK deriv := by
  have hi : ∀ S, isInertTy (reassign G η) S = isInertTy G S := fun S => by
    simp only [isInertTy, Parametricity.expand_reassign]; rfl
  unfold checkOwnStep
  simp only [LocalConfinement.confinedCallNormal_reassign, LocalConfinement.modCallSpec_reassign,
    invokeNoLeak_reassign, fieldIsInert_reassign, hi]

theorem checkGoalNode_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    checkGoalNode (reassign G η) (images.reassign η) codes sums inputs polyCodes g conf l node c stepK deriv =
      checkGoalNode G images codes sums inputs polyCodes g conf l node c stepK deriv := by
  unfold checkGoalNode
  simp only [LocalConfinement.callRetAliasSlot_reassign, checkCallInst_reassign, checkCbNode_reassign, checkOwnStep_reassign]

/-! ## Section 10: Untrusted proposers (`proposeClosureTable`, `proposeEntryLinks`, `proposeOwnSpec`, `proposePolyGoal`) -/

def invertMapping (m? : Option (List Nat)) (dstWidth : Nat) (src : Nat) : List Nat :=
  match m? with
  | none => if src < dstWidth then [src] else []
  | some _ => (List.range dstWidth).filter fun s' => slot m? s' == src

/-- Untrusted fixed-point proposer for `ClosureTable`. -/
def proposeClosureTable {ι : Type} (P : Program) (claims : List (PointClaim ι))
    (start : Nat) : ClosureTable := Id.run do
  let n := P.length
  let nodes := P.toArray
  let cls := claims.toArray
  let widthAt (l : Nat) : Nat := ((cls[l]?).map (·.context.length)).getD 0
  let mut reached : Array Bool := Array.replicate n false
  let mut dirty : Array Bool := Array.replicate n false
  let mut tbl : Array (List (Nat × ClosureOrigin)) := Array.replicate n []
  if start < n then
    reached := reached.set! start true
    dirty := dirty.set! start true
  let exitsArr : Array (List (Target × Bool)) := nodes.map LocalConfinement.normalExits
  let mapOut (expr : Tm) (pre : List (Nat × ClosureOrigin)) (t : Target) (pushed : Bool)
      (dstW : Nat) : List (Nat × ClosureOrigin) := Id.run do
    let mapCaps (caps : List Nat) : Option (List Nat) :=
      caps.mapM fun c =>
        let targetSrc := if pushed then c + 1 else c
        (invertMapping t.mapping dstW targetSrc).head?
    let mut out : List (Nat × ClosureOrigin) := []
    if pushed then
      match expr with
      | .makeAt (.graph ar E K st caps k rest comp) _ _ =>
        if let some cs := caps.mapM (fun c => match c with | .var i => some i | _ => none) then
          if let some cs' := mapCaps cs then
            let orig' : ClosureOrigin := ⟨ar, E, K, st, cs', k, rest, comp⟩
            for s' in invertMapping t.mapping dstW 0 do
              out := (s', orig') :: out
      | _ => pure ()
    for (s, orig) in pre do
      let targetSrc := if pushed then s + 1 else s
      if let some cs' := mapCaps orig.capSlots then
        let orig' : ClosureOrigin := { orig with capSlots := cs' }
        for s' in invertMapping t.mapping dstW targetSrc do
          if !out.contains (s', orig') then
            out := (s', orig') :: out
    return out.reverse
  let maxIters := n * 4 + 8
  for _ in List.range maxIters do
    let mut changed := false
    for l in List.range n do
      if reached.getD l false && dirty.getD l false then
        dirty := dirty.set! l false
        let some node := nodes[l]? | continue
        let pre := tbl.getD l []
        for (t, pushed) in exitsArr.getD l [] do
          if t.label < n then
            let cand := mapOut node.expression pre t pushed (widthAt t.label)
            if !reached.getD t.label false then
              reached := reached.set! t.label true
              tbl := tbl.set! t.label cand
              dirty := dirty.set! t.label true
              changed := true
            else
              let old := tbl.getD t.label []
              let inter := old.filter cand.contains
              if inter.length != old.length then
                tbl := tbl.set! t.label inter
                dirty := dirty.set! t.label true
                changed := true
        if let some h := node.handler then
          if h.label < n then
            if !reached.getD h.label false then
              reached := reached.set! h.label true
              tbl := tbl.set! h.label []
              dirty := dirty.set! h.label true
              changed := true
            else if !(tbl.getD h.label []).isEmpty then
              tbl := tbl.set! h.label []
              dirty := dirty.set! h.label true
              changed := true
    if !changed then break
  return ⟨tbl⟩

/-- Untrusted fixed-point proposer for `EntryLinkTable`. -/
def proposeEntryLinks {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (ce : EffectSpecCheck.ConfinedEntry := {})
    (conf : LocalConfinement.Table := ⟨#[], [], [], [], none, [], [], none, [], []⟩) : EntryLinkTable := Id.run do
  let n := P.length
  let nodes := P.toArray
  let cls := claims.toArray
  let widthAt (l : Nat) : Nat := ((cls[l]?).map (·.context.length)).getD 0
  let sw := if start < n then widthAt start else 0
  let exitsArr : Array (List (Target × Bool)) := nodes.map LocalConfinement.normalExits
  let retAliasArr : Array (Option Nat) := (List.range n).toArray.map fun l =>
    match nodes[l]?, cls[l]? with
    | some node, some c => LocalConfinement.callLikelyRetAliasSlot G c node
    | _, _ => none
  let ownedArr : Array (List Nat) := (List.range n).toArray.map fun l =>
    let nc := conf.at l
    nc.owned.filter nc.holders.contains
  let mut reached : Array Bool := Array.replicate n false
  let mut dirty : Array Bool := Array.replicate n false
  let mut tbl : Array EntryLinkNode := Array.replicate n {}
  if start < n then
    reached := reached.set! start true
    dirty := dirty.set! start true
    let idPairs := (List.range sw).map fun i => (i, i)
    tbl := tbl.set! start {
      links := idPairs
      modOwned := ce.modOwned
      maybeOwned := idPairs
    }
  let mapOut (srcW : Nat) (expr : Tm) (retAlias : Option Nat) (preOwned : List Nat) (pre : EntryLinkNode)
      (t : Target) (pushed : Bool) (dstW : Nat) : EntryLinkNode := Id.run do
    let mut links' : List (Nat × Nat) := []
    let mut mod' : List Nat := []
    let mut maybe' : List (Nat × Nat) := []
    let freshObj := Purity.inspectTerm expr && ProgramCertificates.checkScope srcW expr && LocalConfinement.isFreshObjectTerm expr
    for s' in List.range dstW do
      let src := slot t.mapping s'
      if pushed && src == 0 then
        if freshObj then
          for e in List.range sw do
            if !maybe'.contains (s', e) then maybe' := (s', e) :: maybe'
        let srcSlot? : Option Nat := match expr with
          | .var i => some i
          | _ => retAlias
        if let some i := srcSlot? then
          for (s, e) in pre.links do
            if s == i && !links'.contains (s', e) then links' := (s', e) :: links'
          if pre.modOwned.contains i && !mod'.contains s' then mod' := s' :: mod'
          if preOwned.contains i then
            for e in List.range sw do
              if !maybe'.contains (s', e) then maybe' := (s', e) :: maybe'
          else
            for (s, e) in pre.maybeOwned do
              if s == i && !maybe'.contains (s', e) then maybe' := (s', e) :: maybe'
      else
        let oldSlot := if pushed then src - 1 else src
        for (s, e) in pre.links do
          if s == oldSlot && !links'.contains (s', e) then links' := (s', e) :: links'
        if pre.modOwned.contains oldSlot && !mod'.contains s' then mod' := s' :: mod'
        if preOwned.contains oldSlot then
          for e in List.range sw do
            if !maybe'.contains (s', e) then maybe' := (s', e) :: maybe'
        else
          for (s, e) in pre.maybeOwned do
            if s == oldSlot && !maybe'.contains (s', e) then maybe' := (s', e) :: maybe'
    return ⟨links'.reverse, mod'.reverse, maybe'.reverse⟩
  let maxIters := n * 4 + 8
  for _ in List.range maxIters do
    let mut changed := false
    for l in List.range n do
      if reached.getD l false && dirty.getD l false then
        dirty := dirty.set! l false
        let some node := nodes[l]? | continue
        let pre := tbl.getD l {}
        let preOwned := ownedArr.getD l []
        let retAlias := retAliasArr.getD l none
        for (t, pushed) in exitsArr.getD l [] do
          if t.label < n then
            let cand := mapOut (widthAt l) node.expression retAlias preOwned pre t pushed (widthAt t.label)
            if !reached.getD t.label false then
              reached := reached.set! t.label true
              tbl := tbl.set! t.label cand
              dirty := dirty.set! t.label true
              changed := true
            else
              let old := tbl.getD t.label {}
              let interL := old.links.filter cand.links.contains
              let interM := old.modOwned.filter cand.modOwned.contains
              let interMO := old.maybeOwned.filter cand.maybeOwned.contains
              if interL.length != old.links.length || interM.length != old.modOwned.length ||
                  interMO.length != old.maybeOwned.length then
                tbl := tbl.set! t.label ⟨interL, interM, interMO⟩
                dirty := dirty.set! t.label true
                changed := true
        if let some h := node.handler then
          if h.label < n then
            if !reached.getD h.label false then
              reached := reached.set! h.label true
              tbl := tbl.set! h.label {}
              dirty := dirty.set! h.label true
              changed := true
            else
              let old := tbl.getD h.label {}
              if !old.links.isEmpty || !old.modOwned.isEmpty || !old.maybeOwned.isEmpty then
                tbl := tbl.set! h.label {}
                dirty := dirty.set! h.label true
                changed := true
    if !changed then break
  return ⟨tbl⟩

/-- Extract the polymorphic arrow signature (if unique/present) at an `.invoke (.var f) _ args` node. -/
def polyCallSignatureAt {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (c : PointClaim ι) (expr : Tm) : Option (CallEffects.Arrow (Ty ι) × CallEffects.PolyEffect) :=
  match expr with
  | .invoke (.var f) _ args =>
    match c.context[f]? with
    | some F =>
      (PositiveRules.expand G F).findSome? fun cl =>
        let pick := fun (L : List (CallEffects.Arrow (Ty ι))) =>
          L.findSome? fun a =>
            match a.effect.poly with
            | some pe => if args.length ≤ a.arguments.length then some (a, pe) else none
            | none => none
        match cl with
        | .arrs L _ => pick L
        | .callable _ _ L _ _ => pick L
        | _ => none
    | none => none
  | _ => none

/-- Non-semantic diagnostic explaining why `checkGoalNode` refused at node `l`. -/
def diagnoseGoalNode {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (inputs : List (Ty ι))
    (polyCodes : List (PolyCodeEntry ι)) (g : Goal) (conf : LocalConfinement.Table)
    (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : String :=
  let retAliasAt : Option Nat :=
    if LocalConfinement.freeSlotsNotIn c.context.length 0 (g.scopedSlots.at l) node.expression then
      LocalConfinement.callRetAliasSlot G images codes sums c node stepK deriv
    else none
  if !checkClosureNode g.closures l node then s!"poly effect at node {l}: closure table"
  else if !(match g.selfPoly with | none => true | some sp => checkEntryLinksNode sp.links c.context.length l node retAliasAt (conf.at l).owned) then
    s!"poly effect at node {l}: entry links"
  else if !(match g.selfPoly with | none => true | some sp => checkBeforeCbNode g sp l node) then
    s!"poly effect at node {l}: beforeCb"
  else
    let instAt := g.callInsts.find? (·.node == l)
    match instAt with
    | none =>
      let isPolyCall : Bool := match deriv with
        | some d => match ExpressionEffects.selectedEffect d with
          | some eff => eff.poly.isSome
          | none => false
        | none => false
      if isPolyCall then s!"poly effect at node {l}: missing callInst (polyCodes={polyCodes.length})"
      else
        match g.selfPoly with
        | none => s!"poly effect at node {l}: selfPoly step (no sp)"
        | some sp =>
          match sp.cbNodes.find? (·.node == l) with
          | some _ => s!"poly effect at node {l}: cbNode"
          | none =>
            let nc := conf.at l
            let width := c.context.length
            let noCbYet := sp.isBeforeCb l
            let mc := LocalConfinement.modCallSpec G images codes sums c node stepK deriv
            let mo := mapSelfOwn sp l
            match mc, mo with
            | none, _ => s!"poly effect at node {l}: selfPoly step (no modCallSpec)"
            | _, none => s!"poly effect at node {l}: selfPoly step (no mapSelfOwn)"
            | some callSpec, some ownAtNode =>
              let entryPub := isEntryPublicSlot conf.modHolders inputs.length (sp.links.at l).links
              let maybeOwn := isMaybeOwnedCovered sp l inputs.length conf.modHolders
              let emb := checkOwnEmbed width nc noCbYet callSpec ownAtNode entryPub maybeOwn ||
                checkOwnEmbed width nc noCbYet (canonEffectSpec (sp.links.at l) callSpec) ownAtNode entryPub maybeOwn
              let oc := !sp.pe.ownConfined ||
                specOnlyPublicOrPriv nc callSpec entryPub ||
                ((ownAtNode.hasModState || ownAtNode.dflt != .keep) &&
                 invokeNoLeak G c.context (sp.links.at l).links sp inputs.length node.expression)
              let kb := sp.pe.bounds.all fun B_j =>
                specReadsNoHeap B_j ||
                match mapEffectSpec (selfNodeSlot sp l) B_j with
                | none => false
                | some B_jAt => specPreservesSame callSpec B_jAt (fun x => nc.publicSlots.contains x)
              s!"poly effect at node {l}: selfPoly step (emb={emb} oc={oc} kb={kb} noCb={noCbYet} ownConf={sp.pe.ownConfined} call={repr callSpec} own={repr ownAtNode})"
    | some ci =>
      if checkCallInst G images codes sums inputs polyCodes g conf node c stepK deriv ci then
        s!"poly effect at node {l}: selfPoly"
      else
        match deriv, node.expression with
        | some d, .invoke (.var fnSlot) _ argTms =>
          let nc := conf.at ci.node
          let width := c.context.length
          let derivOk :=
            (ProgramCertificates.claim d).term == node.expression &&
            (ProgramCertificates.claim d).type == c.type &&
            PromiseCalls.intRefines G c.context (ProgramCertificates.claim d).context stepK.indices &&
            polyTree G images stepK codes sums d
          if !derivOk then s!"poly effect at node {l}: derivOk"
          else match ExpressionEffects.selectedEffect d, polyDerivParamTys d with
          | some eff, some paramTys =>
            match eff.poly with
            | none => s!"poly effect at node {l}: no callee poly"
            | some calleePe =>
              match mapCallEffectSpec G c.context node.expression calleePe.own with
              | none => s!"poly effect at node {l}: map own"
              | some ownAtCaller =>
                let noCbYet : Bool := match g.selfPoly with | none => true | some sp => sp.isBeforeCb ci.node
                let nonScopedLinks : HeapLinks.Links :=
                  stepK.links.filter fun lk =>
                    !(g.scopedSlots.at ci.node).contains lk.cell &&
                    !(g.scopedSlots.at ci.node).contains lk.value
                let badVar := ci.insts.zipIdx.findSome? fun (ik, k) =>
                  match checkCallInstVar G inputs polyCodes g nc node fnSlot argTms c ci.node calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik with
                  | some _ => none
                  | none =>
                    let detail := match ik with
                      | .empty => "empty"
                      | .closed spec cbSlot pIdx =>
                        match polyCodes[pIdx]? with
                        | none => "closed:no-pce"
                        | some pce =>
                          match pce.kind with
                          | .closed codeSpec =>
                            let e := pce.entry
                            match (g.closures.at ci.node).find? (fun (p : Nat × ClosureOrigin) => p.1 == cbSlot) with
                            | none => "closed:no-orig"
                            | some (_, orig) =>
                              let origOk := orig.arity == e.arity && orig.exprs == e.exprs && orig.conts == e.conts &&
                                orig.start == e.start && orig.kind == Invoke.call && orig.rest == false &&
                                orig.capSlots.length == e.captures.length &&
                                (orig.capSlots.zip e.captures).all fun (cs, capTy) => cs < width && c.context.getD cs [] == capTy
                              let cbsForK := calleePe.callbacks.filter (fun (cb : CallEffects.CallbackParamSpec) => cb.effectVar == k)
                              let cbsOk := cbsForK.all fun cb =>
                                argTms[cb.param]? == some (Tm.var cbSlot) &&
                                match extractCbArrowUnique G (paramTys.getD cb.param []) with
                                | some sig => cbRowMatches G e sig
                                | none => false
                              let B_at := (calleePe.bounds[k]?).bind (mapEffectSpec (callArgSlotOf node.expression))
                              let mapCap : Nat → Option Nat := fun s =>
                                if s ≥ 1 + e.arity then orig.capSlots[s - (1 + e.arity)]? else none
                              let mapOk := mapEffectSpec mapCap codeSpec == some spec
                              let withinOk := match B_at with | some B => checkWithinBound width nc spec B | none => false
                              s!"closed(orig={origOk},cbs={cbsOk},map={mapOk},within={withinOk},owned={nc.owned},ownedArr={nc.ownedArr},pub={nc.publicSlots},hold={nc.holders})"
                          | _ => "closed:wrong-kind"
                      | .forwardVar .. => "forwardVar"
                      | .joinInline outerVar extra cbSlot pIdx fr =>
                        match g.selfPoly with
                        | none => "joinInline:no-sp"
                        | some sp =>
                          match sp.pe.bounds[outerVar]?.bind (mapEffectSpec (selfNodeSlot sp ci.node)),
                                (sp.cbEntrySlots.find? (fun (p : Nat × Nat) => p.1 == outerVar)).map (fun (p : Nat × Nat) => p.2),
                                polyCodes[pIdx]? with
                          | some B_outerAt, some outerEntrySlot, some pce =>
                            match pce.kind, (g.closures.at ci.node).find? (fun (p : Nat × ClosureOrigin) => p.1 == cbSlot) with
                            | .wrapper _ capCbIdx _ _, some (_, orig) =>
                              let e := pce.entry
                              let outerCbTy := inputs.getD outerEntrySlot []
                              let outerArrow := extractCbArrowUnique G outerCbTy
                              let outerCbSlot := orig.capSlots.getD capCbIdx 0
                              let origOk := orig.arity == e.arity && orig.exprs == e.exprs && orig.conts == e.conts &&
                                orig.start == e.start && orig.kind == Invoke.call && orig.rest == false &&
                                orig.capSlots.length == e.captures.length &&
                                (orig.capSlots.zip e.captures).all (fun (cs, capTy) => cs < width && c.context.getD cs [] == capTy) &&
                                (sp.links.at ci.node).links.contains (outerCbSlot, outerEntrySlot) &&
                                extractCbArrowUnique G (e.captures.getD capCbIdx []) == outerArrow
                              let B_at := (calleePe.bounds[k]?).bind (mapEffectSpec (callArgSlotOf node.expression))
                              let withinOk := match B_at with
                                | some B => checkWithinBound width nc extra (if fr.isEmpty then B else stripPrivKeep nc B)
                                | none => false
                              let ownOuter := mapSelfOwn sp ci.node
                              let ownEmb := match ownOuter with | some oo => checkOwnEmbed width nc noCbYet extra oo | none => false
                              let nlOk := !sp.pe.ownConfined || specOnlyPublicOrPriv nc extra || (orig.capSlots.zipIdx.all fun (cs, ci_idx) =>
                                ci_idx == capCbIdx || isInertTy G (c.context.getD cs []) ||
                                (sp.links.at ci.node).links.any fun (s, op) => s == cs && isOwnCaptureSlot sp inputs.length op)
                              let cbsForK := calleePe.callbacks.filter (fun (cb : CallEffects.CallbackParamSpec) => cb.effectVar == k)
                              let cbsOk := cbsForK.all fun cb =>
                                argTms[cb.param]? == some (Tm.var cbSlot) &&
                                (match extractCbArrowUnique G (paramTys.getD cb.param []) with
                                 | some sig => cbRowMatches G e sig
                                 | none => false) &&
                                (match B_at with | some B => checkForwardBound G outerCbTy outerCbSlot width nc fr B_outerAt B nonScopedLinks | none => false)
                              s!"joinInline(orig={origOk},within={withinOk},ownEmb={ownEmb},nl={nlOk},cbs={cbsOk},fr={fr.length},own={repr sp.pe.own})"
                            | _, _ => "joinInline:no-wrapper-or-orig"
                          | _, _, _ => s!"joinInline:missing(pIdx={pIdx},pces={polyCodes.length})"
                    some s!"var {k} ({detail})"
                match badVar with
                | some s => s!"poly effect at node {l}: {s}"
                | none =>
                  let varSpecs := ci.insts.zipIdx.filterMap fun (ik, k) =>
                    checkCallInstVar G inputs polyCodes g nc node fnSlot argTms c ci.node calleePe ownAtCaller paramTys noCbYet nonScopedLinks k ik
                  let totalSpec := varSpecs.foldl combineSpecs ownAtCaller
                  let notConf := !LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv nc
                  let anyFresh : Bool := ci.insts.any fun
                    | .forwardVar _ _ fr | .joinInline _ _ _ _ fr => !fr.isEmpty
                    | _ => false
                  let freshAnchAll : Bool := !anyFresh ||
                    ci.insts.zipIdx.all fun (ik, k) =>
                      let cbsK := calleePe.callbacks.filter (·.effectVar == k)
                      cbsK.isEmpty ||
                      (cbsK.all (fun cb => isInertCbParam G (paramTys.getD cb.param [])) &&
                       match ik with
                       | .empty => true
                       | .closed _ cbSlot _ | .joinInline _ _ cbSlot _ _ => cbSlot < width && !nc.holders.contains cbSlot
                       | .forwardVar _ cbLinkParam _ => cbLinkParam < width && !nc.holders.contains cbLinkParam)
                  let modGuardOk : Bool := ci.insts.zipIdx.all fun (ik, k) =>
                    let needsMod : Bool := match ik with
                      | .closed spec _ _ => spec.hasModState
                      | .joinInline _ extra _ _ _ => extra.hasModState
                      | _ => false
                    !needsMod || match calleePe.bounds[k]?.bind (mapEffectSpec (callArgSlotOf node.expression)) with
                      | some B_at => modStateBoundGuard totalSpec nc B_at nonScopedLinks
                      | none => false
                  let resEq := ci.resultSpec == totalSpec && ci.resultSpec.wf
                  let sameOk : Bool := match g.selfPoly with
                    | none => true
                    | some sp => sp.pe.bounds.all fun B_j =>
                        specReadsNoHeap B_j ||
                        match mapEffectSpec (selfNodeSlot sp ci.node) B_j with
                        | none => false
                        | some B_jAt => specPreservesSame totalSpec B_jAt (fun x => nc.publicSlots.contains x)
                  s!"poly effect at node {l}: callInst post(notConf={notConf},fresh={freshAnchAll},mod={modGuardOk},resEq={resEq},same={sameOk})"
          | _, _ => s!"poly effect at node {l}: no sig"
        | _, _ => s!"poly effect at node {l}: non-invoke"

/-- Untrusted proposer for a polymorphic HOF's own effect `pe.own`, scanning
every non-callback node of `(P, claims)`. -/
def proposeOwnSpec {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (P : Program)
    (claims : List (PointClaim ι)) (start : Nat) (pe : CallEffects.PolyEffect)
    (receiverless : Bool) (ce : EffectSpecCheck.ConfinedEntry := {})
    (conf : LocalConfinement.Table := ⟨#[], [], [], [], none, [], [], none, [], []⟩)
    (extraSpecs : List (Nat × List CallEffects.EffectSpec) := []) : CallEffects.EffectSpec := Id.run do
  let links := proposeEntryLinks G P claims start ce conf
  let cbEntrySlots : List Nat := pe.callbacks.map fun c =>
    if receiverless then c.param else c.param + 1
  let mut entries : List (EffectRegion × Change) := []
  let addEntry (e : EffectRegion × Change) (acc : List (EffectRegion × Change)) :
      List (EffectRegion × Change) :=
    if acc.any (·.1 == e.1) then
      acc.map fun (R, c) => if R == e.1 then (R, c.max e.2) else (R, c)
    else acc ++ [e]
  let entryPosOf (ln : EntryLinkNode) (s : Nat) : Option Nat :=
    match (ln.links.find? (·.1 == s)).map (·.2) with
    | some e => some e
    | none =>
      let ms := ln.maybeOwned.filter (·.1 == s)
      if ms.length == 1 then ms.head?.map (·.2) else none
  for (node, l) in P.zipIdx do
    let some c := claims[l]? | continue
    let nc := conf.at l
    let width := c.context.length
    let ln := links.at l
    -- Skip bounded-callback call nodes
    let isCbNode : Bool := match node.expression with
      | .invoke (.var fnSlot) _ _ =>
        cbEntrySlots.any fun es => ln.links.contains (fnSlot, es)
      | _ => false
    if isCbNode then continue
    if Purity.inspectTerm node.expression && checkScope width node.expression then continue
    if LocalConfinement.isConfArrElemWrite width nc node.expression then continue
    -- Polymorphic nested call: add non-priv entries of callee's `own` and explicit closed/join effect args
    if let some (_, calleePe) := polyCallSignatureAt G c node.expression then
      let addSpecEntries (sp : CallEffects.EffectSpec) (acc : List (EffectRegion × Change)) :
          List (EffectRegion × Change) := Id.run do
        let mut out := acc
        for (R, ch) in sp.entries do
          if ch == .keep || isPrivOwnedRegion nc.owned nc.ownedArr R then continue
          match R with
          | .modState => out := addEntry (.modState, .any) out
          | .base (.field s fk) | .base (.path s [] fk) =>
            if let some origPos := entryPosOf ln s then
              let rowPos := if receiverless then origPos + 1 else origPos
              out := addEntry (.base (.field rowPos fk), ch) out
          | _ => pure ()
        return out
      if let some ownAt := mapCallEffectSpec G c.context node.expression calleePe.own then
        entries := addSpecEntries ownAt entries
      if let some (_, specsForL) := extraSpecs.find? (·.1 == l) then
        for sp in specsForL do
          entries := addSpecEntries sp entries
      continue
    match node.expression with
    | .writeAt f (.var x) (.var y) =>
      if f != arraySpineKey && nc.owned.contains x then continue
      if let some origPos := entryPosOf ln x then
        let rowPos := if receiverless then origPos + 1 else origPos
        let ch : Change :=
          if fieldIsInert G (c.context.getD x []) f && isInertTy G (c.context.getD y []) then .scalar else .any
        entries := addEntry (.base (.field rowPos f), ch) entries
      else if ln.modOwned.contains x then
        entries := addEntry (.modState, .any) entries
    | _ =>
      if LocalConfinement.callLikelyConfined G c node nc then continue
      let callSp? := (LocalConfinement.callEffectsOfNode G c node).findSome? fun eff =>
        match PromiseCalls.callerSpec eff node.expression with
        | some sp => some sp
        | none =>
          if eff.poly.isNone then
            let fr := PromiseCalls.callerFrame eff node.expression
            if fr.any (fun (r, ch) => ch != .keep && match r with | .field .. | .path _ [] _ => true | _ => false) then
              some (CallEffects.EffectSpec.ofFootprint fr)
            else none
          else none
      if let some sp := callSp? then
        for (R, ch) in sp.entries do
          if ch == .keep || isPrivOwnedRegion nc.owned nc.ownedArr R then continue
          match R with
          | .modState => entries := addEntry (.modState, .any) entries
          | .base (.field s fk) | .base (.path s [] fk) =>
            if let some origPos := entryPosOf ln s then
              let rowPos := if receiverless then origPos + 1 else origPos
              entries := addEntry (.base (.field rowPos fk), .any) entries
          | _ => pure ()
  return { entries := entries, dflt := .keep }

/-- Untrusted proposer deciding `pe.ownConfined`: `true` when every own step,
nested polymorphic call, and inline `Join` wrapper closure in `P` satisfies the
`ownConfined = true` no-leak checks; `false` otherwise. -/
def proposeOwnConfined {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (P : Program)
    (claims : List (PointClaim ι)) (start : Nat) (pe : CallEffects.PolyEffect)
    (receiverless : Bool) (nParams : Nat) (nEntry : Nat)
    (ce : EffectSpecCheck.ConfinedEntry := {})
    (conf : LocalConfinement.Table := ⟨#[], [], [], [], none, [], [], none, [], []⟩)
    (extraSpecs : List (Nat × List CallEffects.EffectSpec) := []) : Bool := Id.run do
  if !pe.own.hasModState && pe.own.dflt == .keep then
    return true
  let links := proposeEntryLinks G P claims start ce conf
  let closures := proposeClosureTable P claims start
  let cbEntrySlots : List (Nat × Nat) := pe.callbacks.map fun c =>
    (c.effectVar, if receiverless then c.param else c.param + 1)
  let sp0 : SelfPoly := {
    pe := pe
    cbEntrySlots := cbEntrySlots
    receiverless := receiverless
    links := links
    confined := ce
    nParams := nParams
  }
  for (node, l) in P.zipIdx do
    let some c := claims[l]? | continue
    let nc := conf.at l
    let width := c.context.length
    let ln := links.at l
    if let .invoke (.var fnSlot) _ _ := node.expression then
      if cbEntrySlots.any (fun (_, es) => ln.links.contains (fnSlot, es)) then continue
    if Purity.inspectTerm node.expression && checkScope width node.expression then continue
    if LocalConfinement.isConfArrElemWrite width nc node.expression then continue
    if let some (_, calleePe) := polyCallSignatureAt G c node.expression then
      if let .invoke (.var fnSlot) _ argTms := node.expression then
        if let some ownAt := mapCallEffectSpec G c.context node.expression calleePe.own then
          let fnOwnOk := specOnlyPublicOrPriv nc ownAt ||
            (calleePe.ownConfined && ln.links.any fun (s, op) => s == fnSlot && isOwnCaptureSlot sp0 nEntry op)
          if !fnOwnOk then return false
        -- Check any inline wrapper closure passed to a callback with non-public/priv extra
        if let some (_, specsForL) := extraSpecs.find? (·.1 == l) then
          if specsForL.any (fun sp => !specOnlyPublicOrPriv nc sp) then
            for cb in calleePe.callbacks do
              if let some (.var cbSlot) := argTms[cb.param]? then
                if let some (_, orig) := (closures.at l).find? (·.1 == cbSlot) then
                  let capsOk := orig.capSlots.all fun cs =>
                    cbEntrySlots.any (fun (_, es) => ln.links.contains (cs, es)) ||
                    isInertTy G (c.context.getD cs []) ||
                    ln.links.any fun (s, op) => s == cs && isOwnCaptureSlot sp0 nEntry op
                  if !capsOk then return false
      continue
    match node.expression with
    | .writeAt f (.var x) (.var y) =>
      if f != arraySpineKey && nc.owned.contains x then continue
      if ln.links.any (·.1 == x) then
        if !isInertTy G (c.context.getD y []) && !nc.publicSlots.contains x then return false
      else if ln.modOwned.contains x then
        if !isInertTy G (c.context.getD y []) then return false
    | _ =>
      if LocalConfinement.callLikelyConfined G c node nc then continue
      if let some sp := LocalConfinement.callLikelyModSpec G c node then
        let entryPub := isEntryPublicSlot conf.modHolders nEntry ln.links
        if !specOnlyPublicOrPriv nc sp entryPub && !invokeNoLeak G c.context ln.links sp0 nEntry node.expression then
          return false
  return true

/-- Untrusted proposer for a `PolyCalls.Goal` and its matching `LocalConfinement.Table`.
Returns `(goal, confTable)`. -/
def proposePolyGoal {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (P : Program)
    (claims : List (PointClaim ι)) (start : Nat)
    (selfPe? : Option CallEffects.PolyEffect)
    (receiverless : Bool)
    (ce : EffectSpecCheck.ConfinedEntry := {})
    (publicEntry : Option (List Nat) := none)
    (polyCodes : List (PolyCodeEntry ι) := [])
    (explicitCbEntrySlots? : Option (List (Nat × Nat)) := none)
    (nParams : Nat := 0) :
    Goal × LocalConfinement.Table := Id.run do
  let closures := proposeClosureTable P claims start
  -- Pass 1: initial confinement table (to inspect owned/ownedArr/holders at each call)
  let conf0 := LocalConfinement.propose G P claims start publicEntry (forcePublic := true) (enableDirectPublic := true)
  let buildGoal (conf : LocalConfinement.Table) : Goal := Id.run do
    let links := proposeEntryLinks G P claims start ce conf
    let selfPoly? : Option SelfPoly := selfPe?.map fun pe => Id.run do
      let cbEntrySlots : List (Nat × Nat) := match explicitCbEntrySlots? with
        | some cs => cs
        | none => pe.callbacks.map fun c =>
            (c.effectVar, if receiverless then c.param else c.param + 1)
      let sp0 : SelfPoly := {
        pe := pe
        cbEntrySlots := cbEntrySlots
        receiverless := receiverless
        links := links
        confined := ce
        cbNodes := []
        nParams := nParams
      }
      let mut cbNodes : List CbCallNode := []
      for (node, l) in P.zipIdx do
        match node.expression with
        | .invoke (.var fnSlot) _ _ =>
          let ln := links.at l
          if let some (cbVar, _) := cbEntrySlots.find? (fun (_, es) => ln.links.contains (fnSlot, es)) then
            if let some B_entry := pe.bounds[cbVar]? then
              if let some bndAt := mapEffectSpec (selfNodeSlot sp0 l) B_entry then
                cbNodes := cbNodes ++ [{
                  node := l
                  cbVar := cbVar
                  cbSlot := fnSlot
                  boundAtNode := bndAt
                  pubSlots := (conf.at l).publicSlots
                }]
        | _ => pure ()
      return { sp0 with cbNodes := cbNodes }
    let mut callInsts : List CallInst := []
    for (node, l) in P.zipIdx do
      let some c := claims[l]? | continue
      let some (arrow, calleePe) := polyCallSignatureAt G c node.expression | continue
      let .invoke (.var _) _ argTms := node.expression | continue
      let some ownAtCaller := mapCallEffectSpec G c.context node.expression calleePe.own | continue
      let nc := conf.at l
      let freshArgSlots : List Nat := argTms.filterMap fun a =>
        match a with
        | .var s => if nc.owned.contains s || nc.ownedArr.contains s then some s else none
        | _ => none
      let mut insts : List CallInstKind := []
      let mut varSpecs : List CallEffects.EffectSpec := []
      let mut allOk := true
      for k in List.range calleePe.bounds.length do
        let cbsForK := calleePe.callbacks.filter (·.effectVar == k)
        let firstCb? := cbsForK.head?
        match firstCb? with
        | none =>
          insts := insts ++ [.empty]
          varSpecs := varSpecs ++ [⟨[], .keep⟩]
        | some cb =>
          let argTm? := argTms[cb.param]?
          let isEmpty : Bool := match argTm? with
            | none | some .undef | some .nul => true
            | some (.var s) =>
              let T := c.context.getD s []
              (T.all fun i => G.plain i) && isUndefOrNulTy G T
            | _ => false
          if isEmpty then
            insts := insts ++ [.empty]
            varSpecs := varSpecs ++ [⟨[], .keep⟩]
          else
            match argTm? with
            | some (.var cbSlot) =>
              -- Check inline closure first (closed or Join wrapper)
              match (closures.at l).find? (·.1 == cbSlot) with
              | some (_, orig) =>
                let foundIdx? := polyCodes.zipIdx.findSome? fun (pce, idx) =>
                  let e := pce.entry
                  if e.spine.isNone && orig.arity == e.arity && orig.exprs == e.exprs &&
                     orig.conts == e.conts && orig.start == e.start && orig.kind == .call && !orig.rest &&
                     orig.capSlots.length == e.captures.length then
                    some (pce, idx)
                  else none
                match foundIdx? with
                | some (pce, idx) =>
                  let e := pce.entry
                  let mapCap (s : Nat) : Option Nat :=
                    if s ≥ 1 + e.arity then orig.capSlots[s - (1 + e.arity)]? else none
                  match pce.kind with
                  | .closed codeSpec =>
                    match mapEffectSpec mapCap codeSpec with
                    | some spec =>
                      insts := insts ++ [.closed spec cbSlot idx]
                      varSpecs := varSpecs ++ [spec]
                    | none => allOk := false
                  | .wrapper codeExtra capCbIdx _ _ =>
                    match selfPoly?, orig.capSlots[capCbIdx]?, mapEffectSpec mapCap codeExtra with
                    | some sp, some outerCbSlot, some extra =>
                      let ln := sp.links.at l
                      match sp.cbEntrySlots.find? (fun (_, es) => ln.links.contains (outerCbSlot, es)) with
                      | some (outerVar, _) =>
                        match sp.pe.bounds[outerVar]?.bind (mapEffectSpec (selfNodeSlot sp l)) with
                        | some bOutAt =>
                          let bAtK := calleePe.bounds[k]?.bind (mapEffectSpec (callArgSlotOf node.expression))
                          let needFresh := match bAtK with
                            | some B => freshArgSlots.filter fun s =>
                                B.entries.any fun (R, ch) => ch == .keep && effectRegionRoot R == some s
                            | none => []
                          let fSlots := if isInertCbParam G (arrow.arguments.getD cb.param []) &&
                              !nc.holders.contains outerCbSlot then needFresh else []
                          insts := insts ++ [.joinInline outerVar extra cbSlot idx fSlots]
                          varSpecs := varSpecs ++ [combineSpecs extra bOutAt]
                        | none => allOk := false
                      | none => allOk := false
                    | _, _, _ => allOk := false
                | none => allOk := false
              | none =>
                -- Direct forwarding of enclosing HOF's callback parameter
                match selfPoly? with
                | some sp =>
                  let ln := sp.links.at l
                  match sp.cbEntrySlots.find? (fun (_, es) => ln.links.contains (cbSlot, es)) with
                  | some (outerVar, _) =>
                    match sp.pe.bounds[outerVar]?.bind (mapEffectSpec (selfNodeSlot sp l)) with
                    | some bOutAt =>
                      let bAtK := calleePe.bounds[k]?.bind (mapEffectSpec (callArgSlotOf node.expression))
                      let needFresh := match bAtK with
                        | some B => freshArgSlots.filter fun s =>
                            B.entries.any fun (R, ch) => ch == .keep && effectRegionRoot R == some s
                        | none => []
                      let fSlots := if isInertCbParam G (arrow.arguments.getD cb.param []) &&
                          !nc.holders.contains cbSlot then needFresh else []
                      insts := insts ++ [.forwardVar outerVar cbSlot fSlots]
                      varSpecs := varSpecs ++ [bOutAt]
                    | none => allOk := false
                  | none => allOk := false
                | none => allOk := false
            | _ => allOk := false
      if allOk then
        let totalSpec := varSpecs.foldl combineSpecs ownAtCaller
        callInsts := callInsts ++ [{
          node := l
          insts := insts
          resultSpec := totalSpec
          pubSlots := nc.publicSlots
          width := c.context.length
        }]
    let selfPolyFinal? := selfPoly?.map fun sp => Id.run do
      -- Fixed-point computation of `beforeCb`: start = true, join = &&, handler = false,
      -- cleared after any cbNode or forwarding/joinInline callInst.
      let mut arr : Array Bool := Array.replicate P.length true
      let mut changed := true
      for _ in [0 : P.length + 2] do
        if !changed then break
        changed := false
        for l in [0 : P.length] do
          if let some node := P[l]? then
            let mayRunCb :=
              sp.cbNodes.any (·.node == l) ||
              callInsts.any (fun ci => ci.node == l && ci.insts.any fun
                | .forwardVar .. | .joinInline .. => true
                | .empty | .closed .. => false)
            let outVal := arr.getD l false && !mayRunCb
            for (t, _) in LocalConfinement.normalExits node do
              if t.label < arr.size && arr.getD t.label false && !outVal then
                arr := arr.set! t.label false
                changed := true
            if let some h := node.handler then
              if h.label < arr.size && arr.getD h.label false then
                arr := arr.set! h.label false
                changed := true
      return { sp with beforeCb := arr }
    return { selfPoly := selfPolyFinal?, callInsts := callInsts, closures := closures }
  let g0 := buildGoal conf0
  -- Pass 2: re-run confinement with `g0.extraCallSpecAt` so `publicSlots` (and `owned`/`ownedArr`
  -- when `selfPoly = none`) survive poly calls whose `resultSpec` touches only local/confined storage.
  let conf1 := LocalConfinement.propose G P claims start publicEntry
    (extraCallSpec := g0.extraCallSpecAt) (forcePublic := true) (extraConf := g0.selfPoly.isNone) (enableDirectPublic := true)
  let g1 := buildGoal conf1
  return (g1, conf1)

end Verification.PolyCalls

