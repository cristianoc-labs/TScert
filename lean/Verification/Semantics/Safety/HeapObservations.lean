module

public import Verification.Semantics.Safety.Rules

@[expose] public section

/-! Current-content assertions over the existing heap semantics. These are not
value types or ownership permissions. `SafePost` strengthens the existing safety
predicate with a heap-dependent postcondition; it uses exactly the same steps,
world extensions and heap invariant. This module establishes semantic rules,
not an extension of the source checker or its certificate format. -/
namespace Verification.HeapObservations
open Verification

abbrev Post := Heap → Val → Prop

def Observes (h : Heap) (l : Nat) (v : Val) : Prop := h[l]? = some v

def exact (v : Val) : Fam := fun _ _ u => u = v

/-- A postcondition of a normal exit that reads the exit world as well: the
budget left, the world the safety derivation reached there, the heap and the
result. -/
abbrev WPost := (k : Nat) → WorldT k → Heap → Val → Prop

/-- **The lifting** of a heap-only postcondition: it ignores the budget and
the world. Every postcondition of the heap and the result is world-indexed
through it. -/
abbrev WPost.lift (Q : Post) : WPost := fun _ _ h v => Q h v

/-- At every budget the running term's references are valid, as in `Safe`.
At budget zero there is no observation. At positive
budget, termination establishes both the value type and a fact about the
exit: the world reached there, its heap and the value. A throw, as in
`Safe`, is an outcome with no postcondition: the facts `Q` describe the heap
a value is produced in, and a thrown value is not one. Divergence remains
permitted; this is safety with partial correctness. -/
def SafePostW (Ξ : Fam) (T : Fam) (Q : WPost) : (n : Nat) → WorldT n → Heap → Tm → Prop
  | 0, W, _, t => RefsOk W t
  | n + 1, W, h, t => RefsOk W t ∧
      (((isVal t = true ∧ T (n + 1) W t ∧ Q (n + 1) W h t) ∨ Thrown Ξ (n + 1) W t) ∨
      (∃ (U : WorldT n) (h' : Heap) (t' : Tm),
        WExt (trunc n (Nat.le_succ n) W) U ∧ WorldAdm U ∧ Step h t h' t' ∧
          HeapOk n U h' ∧ SafePostW Ξ T Q n U h' t'))

theorem SafePostW.refs {T : Fam} {Q : WPost} : ∀ {n W h t}, SafePostW Ξ T Q n W h t → RefsOk W t
  | 0, _, _, _, h => h
  | _ + 1, _, _, _, h => h.1

/-- `SafePostW` at a heap-only postcondition, lifted. -/
abbrev SafePost (Ξ : Fam) (T : Fam) (Q : Post) : (n : Nat) → WorldT n → Heap → Tm → Prop :=
  SafePostW Ξ T (WPost.lift Q)

theorem SafePostW.erase {T} {Q : WPost} : ∀ {n W h t}, SafePostW Ξ T Q n W h t → Safe Ξ T n W h t := by
  intro n; induction n with
  | zero => intro _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv,ht,_⟩ | hr) | ⟨U,h',t',hx,hu,step,hh,hs⟩
    · exact Or.inl (Or.inl ⟨hv,ht⟩)
    · exact Or.inl (Or.inr hr)
    · exact Or.inr ⟨U,h',t',hx,hu,step,hh,ih hs⟩

theorem erase {T Q} {n W h t} (hs : SafePost Ξ T Q n W h t) : Safe Ξ T n W h t := SafePostW.erase hs

/-- A safe term meets the postcondition that holds of every heap. -/
theorem of_safe {T} : ∀ {n W h t}, Safe Ξ T n W h t → SafePost Ξ T (fun _ _ => True) n W h t := by
  intro n; induction n with
  | zero => intro _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv,ht⟩ | hr) | ⟨U,h',t',hx,hu,step,hh,hs⟩
    · exact Or.inl (Or.inl ⟨hv,ht,trivial⟩)
    · exact Or.inl (Or.inr hr)
    · exact Or.inr ⟨U,h',t',hx,hu,step,hh,ih hs⟩

/-- Overload combination compares two executions of the same term. The
worlds may differ, but determinism makes the final heap and value the same.
Both executions' postconditions survive in the first result world; the
postconditions concern the shared heap, not either world's interpretation.
Result compatibility alone cannot manufacture a postcondition. -/
theorem cross_upto {B C D : Fam} {Q R : Post} : ∀ (n : Nat), CrossCompatUpTo n B C D →
    ∀ (W W' : WorldT n) (h : Heap) (t : Tm), HeapOk n W h → HeapOk n W' h →
      SafePost Ξ B Q n W h t → SafePost Ξ C R n W' h t →
        SafePost Ξ D (fun heap value => Q heap value ∧ R heap value) n W h t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ hs _; exact hs
  | succ p ih =>
    intro hc W W' h t hok hok'
    rintro ⟨hrf, hs1⟩ ⟨-, hs2⟩
    refine ⟨hrf, ?_⟩
    rcases hs1 with (⟨hv1, hBv, hQ⟩ | hr1) | ⟨Z, h1, t1, hz, huz, hst1, hok1, hcont1⟩ <;>
    rcases hs2 with (⟨hv2, hCv, hR⟩ | hr2) | ⟨Z', h2, t2, -, -, hst2, hok2, hcont2⟩
    · exact .inl (.inl ⟨hv1, hc (p + 1) (Nat.le_refl _) W W' h hok hok' t hBv hCv, hQ, hR⟩)
    · rw [hr2.not_val] at hv1; contradiction
    · exact absurd hst2 (value_no_step hv1)
    · rw [hr1.not_val] at hv2; contradiction
    · exact .inl (.inr hr1)
    · exact absurd hst2 hr1.no_step
    · exact absurd hst1 (value_no_step hv2)
    · exact absurd hst1 hr2.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det hst1 hst2
      exact .inr ⟨Z, h1, t1, hz, huz, hst1, hok1,
        ih (fun j hj => hc j (by omega)) Z Z' h1 t1 hok1 hok2 hcont1 hcont2⟩

/-- Finite closure of the existing step relation, with its step count. This
introduces no new reduction rules. -/
inductive Steps : Nat → Heap → Tm → Heap → Tm → Prop where
  | refl : Steps 0 h t h t
  | next : Step h t h' t' → Steps k h' t' h'' t'' → Steps (k+1) h t h'' t''

/-- Add a postcondition entailed by the final value's type. This preserves the
same operational behavior and does not assume that the initial heap survives. -/
theorem of_value_property {T Q} (hq : ∀ n W h v, T n W v → Q h v) :
    ∀ {n W h t}, Safe Ξ T n W h t → SafePost Ξ T Q n W h t := by
  intro n; induction n with
  | zero => intro _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv,ht⟩ | hr) | ⟨U,h',t',hx,hu,step,hh,hs⟩
    · exact Or.inl (Or.inl ⟨hv,ht,hq _ _ _ _ ht⟩)
    · exact Or.inl (Or.inr hr)
    · exact Or.inr ⟨U,h',t',hx,hu,step,hh,ih hs⟩

/-- Consequence at the budgets an execution can reach. This bounded form is
what recursive call contracts need: their operands agree only below the
caller's current approximation level. -/
theorem SafePostW.consequence_below' {Ξ Ξ' T U : Fam} {Q R : WPost} : ∀ {n},
    (∀ j, j ≤ n → ∀ W v, Ξ j W v → Ξ' j W v) →
    (∀ j, j ≤ n → ∀ W v, T j W v → U j W v) →
    (∀ j, j ≤ n → ∀ W h v, Q j W h v → R j W h v) →
    ∀ {W h t}, SafePostW Ξ T Q n W h t → SafePostW Ξ' U R n W h t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ hs; exact hs
  | succ n ih =>
    intro hexc hsub hpost W h t hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, ht, hq⟩ | hth) | ⟨U, h', t', hx, hu, step, hh, hs⟩
    · exact .inl (.inl ⟨hv, hsub _ (Nat.le_refl _) _ _ ht, hpost _ (Nat.le_refl _) _ _ _ hq⟩)
    · exact .inl (.inr (hth.mono (hexc _ (Nat.le_refl _) _)))
    · exact .inr ⟨U, h', t', hx, hu, step, hh,
        ih (fun j hj => hexc j (by omega)) (fun j hj => hsub j (by omega)) (fun j hj => hpost j (by omega)) hs⟩

theorem consequence_below' {Ξ Ξ' T U : Fam} {Q R : Post} {n}
    (hexc : ∀ j, j ≤ n → ∀ W v, Ξ j W v → Ξ' j W v)
    (hsub : ∀ j, j ≤ n → ∀ W v, T j W v → U j W v)
    (hpost : ∀ h v, Q h v → R h v) {W h t} (hs : SafePost Ξ T Q n W h t) : SafePost Ξ' U R n W h t :=
  SafePostW.consequence_below' hexc hsub (fun _ _ _ h v hq => hpost h v hq) hs

theorem consequence_below {Ξ T U : Fam} {Q R : Post} {n}
    (hsub : ∀ j, j ≤ n → ∀ W v, T j W v → U j W v)
    (hpost : ∀ h v, Q h v → R h v) {W h t} (hs : SafePost Ξ T Q n W h t) : SafePost Ξ U R n W h t :=
  consequence_below' (fun _ _ _ _ h => h) hsub hpost hs

theorem consequence {T U : Fam} {Q R : Post}
    (hsub : ∀ n W v, T n W v → U n W v) (hr : ∀ h v, Q h v → R h v) :
    ∀ {n W h t}, SafePost Ξ T Q n W h t → SafePost Ξ U R n W h t := by
  intro n W h t hs
  exact consequence_below (fun j _ => hsub j) hr hs

theorem weaken {T Q R} (hr : ∀ h v, Q h v → R h v)
    {n W h t} (hs : SafePost Ξ T Q n W h t) : SafePost Ξ T R n W h t :=
  consequence (fun _ _ _ ht => ht) hr hs

theorem value {T Q n W h v} (hv : isVal v = true) (ht : T n W v) (hq : Q h v) (hr : RefsOk W v) :
    SafePost Ξ T Q n W h v := by
  cases n with
  | zero => exact hr
  | succ n => exact ⟨hr, Or.inl (Or.inl ⟨hv,ht,hq⟩)⟩

theorem refine_value {T Q n W h v} (hv : isVal v = true) (hq : Q h v)
    (hs : Safe Ξ T n W h v) : SafePost Ξ T Q n W h v := by
  cases n with
  | zero => exact hs
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨_,ht⟩ | hr) | ⟨_,_,_,_,_,step,_,_⟩
    · exact Or.inl (Or.inl ⟨hv,ht,hq⟩)
    · exact absurd hr (val_not_thrown hv)
    · exact False.elim (value_no_step hv step)

/-- Enrich an existing one-step safety rule with its actual post-state, using
operational determinism. This reuses storage preservation rather than reproving it. -/
theorem one_step {T Q n W h t h' v} (ht : isVal t = false) (hv : isVal v = true)
    (step : Step h t h' v) (hq : Q h' v) (hs : Safe Ξ T n W h t) :
    SafePost Ξ T Q n W h t := by
  cases n with
  | zero => exact hs
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval,_⟩ | hr) | ⟨U,h'',t'',hx,hu,step',hh,hs'⟩
    · simp [ht] at hval
    · exact absurd step hr.no_step
    · obtain ⟨rfl,rfl⟩ := Step_det step step'
      exact Or.inr ⟨U,h',v,hx,hu,step',hh,refine_value hv hq hs'⟩

/-- A term stepping to a throw of a value reaches no value: any postcondition
holds of its run. -/
theorem one_step_throw {T Q n W h t h' v} (ht : isVal t = false) (hv : isVal v = true)
    (step : Step h t h' (.throw v)) (hs : Safe Ξ T n W h t) :
    SafePost Ξ T Q n W h t := by
  cases n with
  | zero => exact hs
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval,_⟩ | hr) | ⟨U,h'',t'',hx,hu,step',hh,hs'⟩
    · simp [ht] at hval
    · exact absurd step hr.no_step
    · obtain ⟨rfl,rfl⟩ := Step_det step step'
      refine Or.inr ⟨U,h',_,hx,hu,step',hh,?_⟩
      cases n with
      | zero => exact hs'
      | succ m =>
        obtain ⟨hrf', hs'⟩ := hs'
        refine ⟨hrf', ?_⟩
        rcases hs' with (⟨hval', _⟩ | hr') | ⟨_, _, _, _, _, step'', _, _⟩
        · simp [isVal] at hval'
        · exact .inl (.inr hr')
        · cases step'' with
          | throwC s => exact absurd s (value_no_step hv)

theorem write_new {h : Heap} {l v} (hlt : l < h.length) : Observes (h.set l v) l v := by
  simp [Observes,hlt]

/-- One object takes as many locations as it has fields; an observation of an
older one survives all of them. -/
theorem alloc_frames {h l u} (vs : List Val) (ho : Observes h l u) :
    Observes (h ++ vs) l u := by
  have hlt := (List.getElem?_eq_some_iff.mp ho).1
  simpa [Observes, List.getElem?_append_left hlt] using ho

end Verification.HeapObservations
