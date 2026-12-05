module

public import Verification.Semantics.Reach.Runs
public import Verification.Semantics.Footprints.Footprints
public import Verification.Semantics.Facts.HeapKnowledge
public import Verification.Semantics.Exits.EffectSpec
public import Verification.Semantics.Framing.Survival
public import Verification.Semantics.Framing.SeparationEvidence
public import Verification.Semantics.Safety.HeapObservations

@[expose] public section

/-! # Local-object confinement and no-forge framing

A location set `Priv` is **confined** (`ClosedOut h Priv`) when every allocated
location outside `Priv` holds a value whose direct location steps (`Reach.Leaves`)
stay outside `Priv`. By induction on path length (`ClosedOut.not_reaches`), no
value whose own `Leaves` stay outside `Priv` (`NoPriv Priv v`) can reach any
location in `Priv` through `h`.

For any multi-step evaluation `Steps k h t h' t'` whose roots in `t` all satisfy
`NoPriv Priv` (and where every location of `Priv` is allocated in `h`), the
calculus's no-forge lemmas (`Reach.step_reach`, `Reach.step_noForge`,
`Reach.step_writes`) establish (`steps_confined_unreachable`):
1. every location of `Priv` keeps its exact contents (`h'[loc]? = h[loc]?`);
2. `ClosedOut h' Priv` holds after the evaluation;
3. every root of `t'` (in particular, a returned value or thrown error) satisfies
   `NoPriv Priv`.

For a transition from `h` to `h'` that leaves every allocated location outside
`Priv` unchanged (`∀ m < h.length, ¬ Priv m → h'[m]? = h[m]?`, such as a
heap-preserving step or a call whose checked footprint modifies only `Priv`),
extending `Priv` with the newly allocated interval `[h.length, h'.length)` keeps
`ClosedOut` (`closedOut_of_keep_outside`). -/
namespace Verification.Confinement

open Verification Footprints HeapObservations
open Verification.TolerantFrames.Reach

/-- A value has no direct outgoing reference (nor closure-captured reference)
into `Priv`. -/
def NoPriv (Priv : Nat → Prop) (v : Val) : Prop :=
  ∀ l, Leaves allC v l → ¬ Priv l

/-- Every allocated location outside `Priv` holds a value with `NoPriv Priv`. -/
def ClosedOut (h : Heap) (Priv : Nat → Prop) : Prop :=
  ∀ m, m < h.length → ¬ Priv m → ∀ v, h[m]? = some v → NoPriv Priv v

theorem ClosedOut.empty (h : Heap) : ClosedOut h (fun _ => False) :=
  fun _ _ _ _ _ _ _ hf => hf

theorem NoPriv.of_inert {Priv : Nat → Prop} {v : Val} (hi : Inert allC v) : NoPriv Priv v := by
  intro l ⟨x, hcr, a, hn⟩
  cases hcr with
  | refl => rw [hi.1 a] at hn; cases hn
  | step hx _ => rw [hi.2] at hx; cases hx

theorem NoPriv.of_lt {Priv : Nat → Prop} {m : Nat} {v : Val}
    (hge : ∀ l, Priv l → m ≤ l) (hlt : ∀ l, Leaves allC v l → l < m) : NoPriv Priv v :=
  fun l hl hp => Nat.not_lt.mpr (hge l hp) (hlt l hl)

theorem NoPriv.of_code {Priv : Nat → Prop} {v x : Val} (hv : NoPriv Priv v) (hx : x ∈ codeVals allC v) :
    NoPriv Priv x :=
  fun l hl => hv l (Leaves.code hx hl)

theorem NoPriv.of_codeReach {Priv : Nat → Prop} {v x : Val} (hv : NoPriv Priv v) (hcr : CodeReach allC v x) :
    NoPriv Priv x := by
  induction hcr with
  | refl => exact hv
  | step hx _ ih => exact ih (hv.of_code hx)

theorem NoPriv.of_next {Priv : Nat → Prop} {v : Val} {a : Label} {l : Nat}
    (hv : NoPriv Priv v) (hn : next v a = some l) : ¬ Priv l :=
  hv l ⟨v, .refl v, a, hn⟩

/-- No value satisfying `NoPriv Priv` can reach `Priv` through a `ClosedOut` heap. -/
theorem ClosedOut.not_follows {h : Heap} {Priv : Nat → Prop} (hc : ClosedOut h Priv) :
    ∀ {π : List Label} {v : Val} {l : Nat}, NoPriv Priv v → Follows allC h v π l → ¬ Priv l
  | [], _, _, _, hf => False.elim hf
  | [a], v, l, hv, hf => hv.of_next hf
  | a :: b :: π, v, l, hv, hf => by
    obtain ⟨v₀, hsucc, hrest⟩ := hf
    rcases hsucc with ⟨l₀, hn, hl₀⟩ | ⟨i, -, hi⟩
    · have hnp : ¬ Priv l₀ := hv.of_next hn
      have hlt : l₀ < h.length := (List.getElem?_eq_some_iff.mp hl₀).1
      exact hc.not_follows (hc l₀ hlt hnp v₀ hl₀) hrest
    · exact hc.not_follows (hv.of_code (List.mem_of_getElem? hi)) hrest

theorem ClosedOut.not_reaches {h : Heap} {Priv : Nat → Prop} (hc : ClosedOut h Priv)
    {v : Val} {l : Nat} (hv : NoPriv Priv v) (hr : Reaches allC h v l) : ¬ Priv l :=
  let ⟨_, hf⟩ := hr
  hc.not_follows hv hf

theorem ClosedOut.not_reachesFrom {h : Heap} {Priv : Nat → Prop} (hc : ClosedOut h Priv)
    {R : List Val} {l : Nat} (hR : ∀ v ∈ R, NoPriv Priv v) (hr : ReachesFrom allC h R l) : ¬ Priv l :=
  let ⟨v, hv, hreach⟩ := hr
  hc.not_reaches (hR v hv) hreach

/-! ## Heap value invariant across `Step` -/

/-- Every location in a heap holds a value. -/
def HeapVals (h : Heap) : Prop :=
  ∀ (l : Nat) (v : Val), h[l]? = some v → isVal v = true

theorem heapVals_of_indexed (s : TolerantFrames.IndexedHeap) : HeapVals s.h :=
  fun _ _ hv => heap_isVal hv

private theorem heapVals_append {h xs : Heap} (hh : HeapVals h) (hxs : ∀ v ∈ xs, isVal v = true) :
    HeapVals (h ++ xs) := by
  intro l v hv
  by_cases hl : l < h.length
  · rw [List.getElem?_append_left hl] at hv
    exact hh l v hv
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hl)] at hv
    exact hxs v (List.mem_of_getElem? hv)

private theorem heapVals_set {h : Heap} {l : Nat} {x : Val} (hh : HeapVals h) (hx : isVal x = true) :
    HeapVals (h.set l x) := by
  intro m v hv
  by_cases hm : m = l
  · subst hm
    rw [List.getElem?_set_self'] at hv
    cases hm' : h[m]? with
    | none => rw [hm'] at hv; cases hv
    | some _ => rw [hm'] at hv; simp at hv; subst hv; exact hx
  · rw [List.getElem?_set_ne (Ne.symm hm)] at hv
    exact hh m v hv

/-- A calculus step preserves `HeapVals`. -/
theorem step_heapVals {h h' : Heap} {t t' : Tm} (hs : Step h t h' t') (hh : HeapVals h) : HeapVals h' := by
  induction hs
  case makeFields hv _ =>
    exact heapVals_append (heapVals_append hh hv) (by intro v hv; simp at hv; subst hv; rfl)
  case writeField hv _ _ => exact heapVals_set hh hv
  case arrAlloc hv _ => exact heapVals_append hh hv
  case arrAllocThrow _ _ => exact heapVals_append hh (by intro v hv; simp at hv; subst hv; rfl)
  case setPresent hv _ _ => exact heapVals_set hh hv
  case setGrow hv _ _ => exact heapVals_append hh (by intro v hv; simp at hv; subst hv; exact hv)
  case lenStrThrow _ => exact heapVals_append hh (by intro v hv; simp at hv; subst hv; rfl)
  case arithThrow _ => exact heapVals_append hh (by intro v hv; simp at hv; subst hv; rfl)
  all_goals first | exact hh | (rename_i ih; exact ih hh)

theorem steps_heapVals {k : Nat} {h h' : Heap} {t t' : Tm} (hst : Steps k h t h' t') (hh : HeapVals h) :
    HeapVals h' := by
  induction hst with
  | refl => exact hh
  | next hs _ ih => exact ih (step_heapVals hs hh)

/-! ## Unreachable evaluation preserves `Priv` and `ClosedOut` -/

/-- One calculus step from a term whose roots satisfy `NoPriv Priv` leaves
every allocated location of `Priv` unchanged, keeps `ClosedOut`, and leaves
every root of the resulting term satisfying `NoPriv Priv`. -/
theorem step_confined_unreachable {h h' : Heap} {t t' : Tm} {Priv : Nat → Prop}
    (hh : HeapVals h) (hs : Step h t h' t')
    (hbound : ∀ loc, Priv loc → loc < h.length)
    (hclosed : ClosedOut h Priv)
    (hroots : ∀ x ∈ vals allC .empty true false t, NoPriv Priv x) :
    (∀ loc, Priv loc → h'[loc]? = h[loc]?) ∧
    ClosedOut h' Priv ∧
    (∀ x ∈ vals allC .empty true false t', NoPriv Priv x) := by
  have hrl : ∀ tag, Realm.empty.tags tag = true → allC tag = false := fun _ h => by simp at h
  have hc : allC (activeTag .empty none false t) = false := rfl
  have hsame : ∀ loc, Priv loc → h'[loc]? = h[loc]? := by
    intro loc hp
    have hlt := hbound loc hp
    obtain ⟨v, hv⟩ : ∃ v, h[loc]? = some v := ⟨h[loc], List.getElem?_eq_getElem hlt⟩
    by_cases heq : h'[loc]? = some v
    · rw [heq, hv]
    · obtain ⟨u, hu, a, hn⟩ := step_reach (ofC := allC) (rl := .empty) hs none false hc hv heq
      exact absurd hp ((hroots u (by simpa [allC] using hu)).of_next hn)
  have hclosed' : ClosedOut h' Priv := by
    intro m _ hnp u hu
    by_cases hkeep : ∃ w, h[m]? = some w ∧ h'[m]? = some w
    · obtain ⟨w, hw, hw'⟩ := hkeep
      rw [hu] at hw'; cases hw'
      exact hclosed m (List.getElem?_eq_some_iff.mp hw).1 hnp u hw
    · by_cases hi : Inert allC u
      · exact NoPriv.of_inert hi
      · exact hroots u (by simpa [allC] using step_writes (ofC := allC) (rl := .empty) hs none false hc hkeep hu hi)
  have hroots' : ∀ x ∈ vals allC .empty true false t', NoPriv Priv x := by
    intro x hx l hl
    have hrf : ReachesFrom allC h' (vals allC .empty (!allC none) false t') l :=
      ⟨x, by simpa [allC] using hx, hl.reaches⟩
    rcases step_noForge (ofC := allC) (rl := .empty) (nk := false) hrl hh hs none hc l hrf with hpre | hnew
    · exact hclosed.not_reachesFrom (fun v hv => hroots v (by simpa [allC] using hv)) hpre
    · exact fun hp => Nat.not_lt.mpr hnew (hbound l hp)
  exact ⟨hsame, hclosed', hroots'⟩

/-- Multi-step version of `step_confined_unreachable`. -/
theorem steps_confined_unreachable {k : Nat} {h h' : Heap} {t t' : Tm} {Priv : Nat → Prop}
    (hh : HeapVals h) (hst : Steps k h t h' t')
    (hbound : ∀ loc, Priv loc → loc < h.length)
    (hclosed : ClosedOut h Priv)
    (hroots : ∀ x ∈ vals allC .empty true false t, NoPriv Priv x) :
    (∀ loc, Priv loc → h'[loc]? = h[loc]?) ∧
    ClosedOut h' Priv ∧
    (∀ x ∈ vals allC .empty true false t', NoPriv Priv x) := by
  induction hst with
  | refl => exact ⟨fun _ _ => rfl, hclosed, hroots⟩
  | @next j h₀ h₁ h₂ t₀ t₁ t₂ hs hrest ih =>
    obtain ⟨hsame₁, hcl₁, hr₁⟩ := step_confined_unreachable hh hs hbound hclosed hroots
    have hlen₁ := Footprints.step_length_le hs
    have hbound₁ : ∀ loc, Priv loc → loc < h₁.length := fun loc hp => Nat.lt_of_lt_of_le (hbound loc hp) hlen₁
    obtain ⟨hsame₂, hcl₂, hr₂⟩ := ih (step_heapVals hs hh) hbound₁ hcl₁ hr₁
    exact ⟨fun loc hp => (hsame₂ loc hp).trans (hsame₁ loc hp), hcl₂, hr₂⟩

theorem noPriv_of_val {Priv : Nat → Prop} {v : Tm}
    (hroots : ∀ x ∈ vals allC .empty true false v, NoPriv Priv x) : NoPriv Priv v := by
  by_cases hi : Inert allC v
  · exact NoPriv.of_inert hi
  · exact hroots v (mem_vals_self hi)

theorem noPriv_of_raises {Priv : Nat → Prop} {t e : Tm}
    (hr : Raises t e) (hroots : ∀ x ∈ vals allC .empty true false t, NoPriv Priv x) : NoPriv Priv e :=
  noPriv_of_val fun x hx => hroots x (raises_vals hr hx)

/-! ## Confined-effect and heap-preserving transitions -/

private theorem leaves_lt_of_refsOkN {n : Nat} {W : WorldT n} {h : Heap}
    (hlenW : (entries W).length = h.length) {u : Val} (huok : RefsOkN W u) {l : Nat} (hl : Leaves allC u l) :
    l < h.length := by
  obtain ⟨x, hcr, a, hnx⟩ := hl
  have hx : RefsOkN W x := CodeReach.refsOkN hcr huok
  have lt_role : ∀ {l₀ r}, roleAt W l₀ = some r → l₀ < h.length := fun hr => by
    have := roleAt_lt hr; omega
  cases a with
  | code => cases hnx
  | key k =>
    simp only [next] at hnx
    cases x
    case objAt fs c oid =>
      simp only [fieldsOf] at hnx
      have hsr : SlotRole k (roleAt W l) :=
        hx _ (TolerantFrames.Reach.slot_mem_refs (c := c) (i := oid) (lookup_mem_pair hnx)) (by simp)
      cases hr : roleAt W l with
      | none => rw [hr] at hsr; exact hsr.elim
      | some r => exact lt_role hr
    all_goals simp [fieldsOf] at hnx
  | view =>
    simp only [next] at hnx
    cases x
    case objAt fs c oid =>
      cases c
      case view s' f len =>
        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hnx
        subst hnx
        have hsr := hx _ (by simp [refs] : Ref.view s' f len (fs.lookup arraySpineKey).isNone ∈
          refs (.objAt fs (.view s' f len) oid)) (by simp)
        obtain ⟨buf, _, hr⟩ := hsr.2
        exact lt_role hr
      all_goals simp [HeapKnowledge.descriptorSpine] at hnx
    all_goals simp [HeapKnowledge.descriptorSpine] at hnx
  | cell i =>
    simp only [next] at hnx
    cases x
    case arr ls =>
      simp only [spineEntries] at hnx
      cases hi : ls[i]? with
      | none => rw [hi] at hnx; cases hnx
      | some o =>
        rw [hi] at hnx; simp only [Option.join_some] at hnx
        cases o with
        | none => cases hnx
        | some m₀ =>
          cases hnx
          have hm₀ : some l ∈ ls := List.mem_of_getElem? hi
          have hr : Ref.elem l ∈ refs (.arr ls) := by
            simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some l, hm₀, rfl⟩
          obtain ⟨_, hrl⟩ := hx _ hr (by simp)
          exact lt_role hrl
    case viewSpine f b cs =>
      simp only [spineEntries] at hnx
      cases hi : (cs.map some)[i]? with
      | none => rw [hi] at hnx; cases hnx
      | some o =>
        rw [hi] at hnx; simp only [Option.join_some] at hnx
        cases o with
        | none => cases hnx
        | some m₀ =>
          cases hnx
          have hm₀ : l ∈ cs := by simpa using List.mem_of_getElem? hi
          have hr : Ref.elem l ∈ refs (.viewSpine f b cs) := by
            simp only [refs, List.mem_cons, List.mem_map]; exact .inr ⟨l, hm₀, rfl⟩
          obtain ⟨_, hrl⟩ := hx _ hr (by simp)
          exact lt_role hrl
    all_goals simp [spineEntries] at hnx

/-- Extending `Priv` with the newly allocated locations `[h.length, h'.length)`
preserves `ClosedOut` whenever every allocated location outside `Priv` kept its
contents from `h` to `h'` and `h` was well-formed (`HeapOk`). -/
theorem closedOut_of_keep_outside {n : Nat} {W : WorldT n} {h h' : Heap} {Priv : Nat → Prop}
    (hok : HeapOk n W h) (hclosed : ClosedOut h Priv)
    (hkeep : ∀ m, m < h.length → ¬ Priv m → h'[m]? = h[m]?) :
    ClosedOut h' (fun loc => Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length)) := by
  intro m hm hnot v hv l hl hp'
  have hmlt : m < h.length := Decidable.byContradiction fun hge => hnot (.inr ⟨Nat.le_of_not_lt hge, hm⟩)
  have hnp : ¬ Priv m := fun hp => hnot (.inl hp)
  have hv0 : h[m]? = some v := by rw [← hkeep m hmlt hnp]; exact hv
  rcases hp' with hp | ⟨hge, _⟩
  · exact hclosed m hmlt hnp v hv0 l hl hp
  · have hlenW : (entries W).length = h.length := by
      have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
    have hval : RefsOk W v := by
      obtain ⟨r, hr⟩ := roleAt_some (W := W) (l := m) (by omega)
      obtain ⟨u, hu, -, hokv⟩ := hok.2 m r hr
      rw [hv0] at hu; cases hu; exact hokv
    have hlt := leaves_lt_of_refsOkN hlenW (RefsOk.refsOkN hval) hl
    omega

/-! ## Owned regions and footprint subsumption -/

/-- Every non-spine field location of each slot in `owned` lies in `Priv`. -/
def OwnedFields (ρ : Env) (owned : List Nat) (Priv : Nat → Prop) : Prop :=
  ∀ x ∈ owned, ∀ loc ∈ fieldLocs (ρ x), Priv loc

/-- Every spine location and element cell of each slot in `ownedArr` lies in `Priv`. -/
def OwnedArrays (h : Heap) (ρ : Env) (ownedArr : List Nat) (Priv : Nat → Prop) : Prop :=
  ∀ x ∈ ownedArr,
    (∀ loc, HeapKnowledge.elementsOf (ρ x) = some loc → Priv loc) ∧
    (∀ loc, some loc ∈ spineCells h (ρ x) → Priv loc)

/-- Every slot in `ownedSpines` holds a `.arr` spine whose element cells lie in `Priv`. -/
def OwnedSpines (ρ : Env) (ownedSpines : List Nat) (Priv : Nat → Prop) : Prop :=
  ∀ x ∈ ownedSpines, ∃ ls, ρ x = .arr ls ∧ ∀ loc, some loc ∈ ls → Priv loc

/-- Every slot outside `holders` holds a value with `NoPriv Priv`. -/
def HoldersCover (ρ : Env) (holders : List Nat) (Priv : Nat → Prop) : Prop :=
  ∀ y, y ∉ holders → NoPriv Priv (ρ y)

/-- The `.keep` footprint covering every field of `owned` and every spine/cell of `ownedArr`. -/
def confinedFootprint (owned ownedArr : List Nat) : Footprint :=
  owned.map (fun x => (.fields x, .keep)) ++
    ownedArr.flatMap (fun x => [(.spine x [], .keep), (.cells x, .keep)])

/-- When every location of `Priv` keeps its contents from `h` to `h'`, the
`confinedFootprint` of owned slots is `Supported`. -/
theorem confinedFootprint_supported {h h' : Heap} {ρ : Env} {owned ownedArr : List Nat} {Priv : Nat → Prop}
    (hof : OwnedFields ρ owned Priv) (hoa : OwnedArrays h ρ ownedArr Priv)
    (hsame : ∀ loc, Priv loc → h'[loc]? = h[loc]?) :
    Supported (confinedFootprint owned ownedArr) ρ h h' := by
  intro e he loc v hmem hv
  simp only [confinedFootprint, List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, he⟩
  · simp only [Region.mem, List.contains_iff_mem] at hmem
    have hp := hof x hx loc hmem
    exact ⟨v, (hsame loc hp).trans hv, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hmem
      have hp := (hoa x hx).1 loc hmem
      exact ⟨v, (hsame loc hp).trans hv, rfl⟩
    · simp only [Region.mem, List.contains_iff_mem] at hmem
      have hp := (hoa x hx).2 loc hmem
      exact ⟨v, (hsame loc hp).trans hv, rfl⟩

/-- Pure syntactic region inclusion into an owned `.keep` region. -/
def regionSub : Region → Region → Bool
  | .field x k, .fields y => x == y && k != arraySpineKey
  | .path x [] k, .fields y => x == y && k != arraySpineKey
  | .fields x, .fields y => x == y
  | .pathFields x [], .fields y => x == y
  | .field x k, .spine y [] => x == y && k == arraySpineKey
  | .path x [] k, .spine y [] => x == y && k == arraySpineKey
  | .spine x [], .spine y [] => x == y
  | .cells x, .cells y => x == y
  | .pathCells x [], .cells y => x == y
  | r, R => r == R

theorem regionSub_mem {ρ : Env} {h : Heap} {r R : Region} {loc : Nat}
    (hsub : regionSub r R = true) (hm : r.mem ρ h loc = true) : R.mem ρ h loc = true := by
  cases r with
  | field x k =>
    cases R with
    | fields y =>
      simp only [regionSub, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hsub
      rcases hsub with ⟨rfl, hne⟩
      simp only [Region.mem, beq_iff_eq] at hm
      simp only [Region.mem, List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter, bne_iff_ne]
      exact ⟨(k, loc), ⟨lookup_mem_pair hm, hne⟩, rfl⟩
    | spine y p =>
      cases p with
      | nil =>
        simp only [regionSub, Bool.and_eq_true, beq_iff_eq] at hsub
        rcases hsub with ⟨rfl, rfl⟩
        simp only [Region.mem, beq_iff_eq] at hm
        simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq]
        cases hv : ρ x
        case objAt fs cc oid =>
          rw [hv] at hm; simp only [fieldsOf] at hm; simp [HeapKnowledge.elementsOf, hm]
        all_goals (rw [hv] at hm; simp [fieldsOf] at hm)
      | cons _ _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
    | field y k' =>
      simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
    | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | path x p k =>
    cases p with
    | nil =>
      rw [Region.mem_path_nil] at hm
      cases R with
      | fields y =>
        simp only [regionSub, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hsub
        rcases hsub with ⟨rfl, hne⟩
        simp only [Region.mem, beq_iff_eq] at hm
        simp only [Region.mem, List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter, bne_iff_ne]
        exact ⟨(k, loc), ⟨lookup_mem_pair hm, hne⟩, rfl⟩
      | spine y p' =>
        cases p' with
        | nil =>
          simp only [regionSub, Bool.and_eq_true, beq_iff_eq] at hsub
          rcases hsub with ⟨rfl, rfl⟩
          simp only [Region.mem, beq_iff_eq] at hm
          simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq]
          cases hv : ρ x
          case objAt fs cc oid =>
            rw [hv] at hm; simp only [fieldsOf] at hm; simp [HeapKnowledge.elementsOf, hm]
          all_goals (rw [hv] at hm; simp [fieldsOf] at hm)
        | cons _ _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
      | path y p' k' =>
        simp only [regionSub, beq_iff_eq] at hsub; cases hsub
        simpa [Region.mem_path_nil] using hm
      | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
    | cons _ _ =>
      cases R with
      | path y p' k' => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
      | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | fields x =>
    cases R with
    | fields y => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
    | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | pathFields x p =>
    cases p with
    | nil =>
      rw [Region.mem_pathFields_nil] at hm
      cases R with
      | fields y => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
      | pathFields y p' =>
        simp only [regionSub, beq_iff_eq] at hsub; cases hsub
        simpa [Region.mem_pathFields_nil] using hm
      | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
    | cons _ _ =>
      cases R with
      | pathFields y p' => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
      | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | spine x p =>
    cases p with
    | nil =>
      cases R with
      | spine y p' =>
        cases p' with
        | nil => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
        | cons _ _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
      | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
    | cons _ _ =>
      cases R with
      | spine y p' => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
      | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | cells x =>
    cases R with
    | cells y => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
    | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | pathCells x p =>
    cases p with
    | nil =>
      rw [Region.mem_pathCells_nil] at hm
      cases R with
      | cells y => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
      | pathCells y p' =>
        simp only [regionSub, beq_iff_eq] at hsub; cases hsub
        simpa [Region.mem_pathCells_nil] using hm
      | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
    | cons _ _ =>
      cases R with
      | pathCells y p' => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
      | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | cls c =>
    cases R with
    | cls c' => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
    | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | elemSpines x p =>
    cases R with
    | elemSpines y p' => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
    | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | viewBuffer x p =>
    cases R with
    | viewBuffer y p' => simp only [regionSub, beq_iff_eq] at hsub; cases hsub; exact hm
    | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | allFields =>
    cases R with
    | allFields => exact hm
    | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub
  | all =>
    cases R with
    | all => exact hm
    | _ => simp only [regionSub, beq_iff_eq] at hsub; cases hsub

/-- An entry `(r, δ)` of a fact's support is covered by a kept footprint `S`
when `S` contains `(r, δ)` directly or keeps a region containing `r`. -/
def entryCoveredBy (S : Footprint) (e : Region × Change) : Bool :=
  S.contains e || S.any fun p => p.2 == .keep && regionSub e.1 p.1

theorem entryCoveredBy_supported {S T : Footprint} {ρ : Env} {h h' : Heap}
    (hS : Supported S ρ h h') (hcov : T.all (entryCoveredBy S) = true) :
    Supported T ρ h h' := by
  intro e he loc v hmem hv
  have h1 := List.all_eq_true.mp hcov e he
  simp only [entryCoveredBy, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with hmemS | ⟨⟨R, γ⟩, hR, hγ, hsub⟩
  · exact hS e hmemS loc v hmem hv
  · subst hγ
    obtain ⟨v', hv', hkeep⟩ := hS (R, .keep) hR loc v (regionSub_mem hsub hmem) hv
    simp only [Change.Holds] at hkeep
    rw [hkeep] at hv'
    exact ⟨v, hv', Change.Holds.refl e.2 h.length v⟩

/-! ## Outside-of-`Priv` regions, closed-spec framing, and frame specs -/

/-- Root slot of a concrete `Footprints.Region`, when the region is anchored at
one environment slot. -/
def regionRootOf : Region → Option Nat
  | .field x _ | .fields x | .cells x
  | .path x _ _ | .pathFields x _ | .pathCells x _
  | .spine x _ | .elemSpines x _ => some x
  | .viewBuffer _ _ | .cls _ | .allFields | .all => none

/-- Whether concrete region `r` selects only locations belonging to locally
confined slots (`owned` for own fields, `ownedArr` for array spines and element
cells) or freshly allocated objects (`freshFields`, whose every own field
location including `arraySpineKey` lies at or above `h₀.length`). -/
def localRegion (owned ownedArr : List Nat) (freshFields : List Nat := []) : Region → Bool
  | .field x k | .path x [] k => freshFields.contains x || (if k == arraySpineKey then ownedArr.contains x else owned.contains x)
  | .fields x | .pathFields x [] => freshFields.contains x || owned.contains x
  | .cells x | .pathCells x [] => ownedArr.contains x
  | .spine x [] => ownedArr.contains x
  | _ => false

/-- Reach entries `(x, acc)` of `sp` whose change is `keep` and which are
disjoint from every non-`keep` entry of `sp` (including `.modState` when
`publicSlot x = true` and local-confined/fresh `.base r'` when `publicSlot x = true`),
so `sp.bnd` is `keep` on every location in `reach x acc`. -/
def specKeptReaches (sp : CallEffects.EffectSpec)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) : List (Nat × List CallEffects.AccPath) :=
  sp.entries.filterMap fun (R, c) =>
    match R with
    | .reach x acc =>
      if c == .keep && sp.entries.all fun (R', c') =>
          c' == .keep || R'.disjoint (.reach x acc) ||
          (R' == .modState && publicSlot x) ||
          (match R' with | .base r' => localRegion localOwned localOwnedArr localFresh r' && publicSlot x | _ => false) then
        some (x, acc)
      else none
    | .base _ | .modState | .fields => none

private theorem maxChanges_eq_keep {cs : List Change} (h : ∀ c ∈ cs, c = .keep) :
    CallEffects.maxChanges cs = .keep := by
  induction cs with
  | nil => rfl
  | cons c t ih =>
    have hc : c = .keep := h c List.mem_cons_self
    have ht : CallEffects.maxChanges t = .keep := ih fun x hx => h x (List.mem_cons_of_mem c hx)
    simp only [CallEffects.maxChanges, List.foldr_cons] at ht ⊢
    rw [hc, ht]; rfl

/-- Whether extending access path `a` by step `f` stays on a path declared by `acc`. -/
def accStepAllowed (acc : List CallEffects.AccPath) (a : List String) (f : String) : Bool :=
  acc.any fun e =>
    (e.path == a && (if f == "[*]" then e.array else e.keys.contains f)) ||
    (e.path.take a.length == a && e.path[a.length]? == some f)

/-- One expansion step of caller reach-pairs along `k.links` (aliases and
field reads, required or optional) and `k.indices` (`same`, `fieldRead`,
null/undefined-guarded `fieldRead`, non-`undefined` `element`). -/
def reachPairStep (k : HeapKnowledge.Knowledge)
    (pairs : List (Nat × List CallEffects.AccPath × List String)) :
    List (Nat × List CallEffects.AccPath × List String) :=
  let gtags := HeapKnowledge.guardTags k
  let fromLinks := pairs.flatMap fun (s, acc, a) =>
    k.links.filterMap fun g =>
      if g.alias && g.cell == s then some (g.value, acc, a)
      else if g.alias && g.value == s then some (g.cell, acc, a)
      else if !g.alias && g.cell == s then
        match g.field with
        | .str f => if f != "[*]" && accStepAllowed acc a f then some (g.value, acc, a ++ [f]) else none
        | .sym _ => none
      else none
  let fromIndices := pairs.flatMap fun (s, acc, a) =>
    k.indices.filterMap fun atom =>
      if atom.cond.isSome then none
      else match atom.fact with
      | .same x y =>
        if x == s then some (y, acc, a)
        else if y == s then some (x, acc, a)
        else none
      | .fieldRead v o f =>
        if o == s && f != "[*]" && accStepAllowed acc a f then some (v, acc, a ++ [f]) else none
      | .guarded v [] t (.fieldRead v' o f) =>
        if v == v' && (t == .null || t == .undef) && o == s && f != "[*]" && accStepAllowed acc a f then
          some (v, acc, a ++ [f])
        else none
      | .element v arr _ =>
        if arr == s && gtags v [] .notUndef && accStepAllowed acc a "[*]" then some (v, acc, a ++ ["[*]"]) else none
      | _ => none
  (pairs ++ fromLinks ++ fromIndices).eraseDups

/-- Iterate `reachPairStep` for up to `fuel` rounds, stopping at a fixed point. -/
def reachPairsLoop (k : HeapKnowledge.Knowledge) :
    Nat → List (Nat × List CallEffects.AccPath × List String) →
    List (Nat × List CallEffects.AccPath × List String)
  | 0, pairs => pairs
  | fuel + 1, pairs =>
    let next := reachPairStep k pairs
    if next.length == pairs.length then pairs else reachPairsLoop k fuel next

/-- All caller `(slot, acc, path)` triples reachable from `roots` through
`k.links` and `k.indices` (up to 6 steps of aliasing / field-read / element
destructuring). -/
def knowledgeReachPairs (roots : List (Nat × List CallEffects.AccPath)) (k : HeapKnowledge.Knowledge) :
    List (Nat × List CallEffects.AccPath × List String) :=
  if roots.isEmpty then []
  else reachPairsLoop k 6 (roots.map fun (x, acc) => (x, acc, []))

private theorem reachPairStep_sound {ε : HeapKnowledge.EntryState}
    {roots : List (Nat × List CallEffects.AccPath)}
    {k : HeapKnowledge.Knowledge} {pairs : List (Nat × List CallEffects.AccPath × List String)}
    {ρ : Env} {h : Heap} (hk : HeapKnowledge.Holds k ε ρ h)
    (hp : ∀ s acc a, (s, acc, a) ∈ pairs →
      ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a) :
    ∀ s acc a, (s, acc, a) ∈ reachPairStep k pairs →
      ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a := by
  intro s acc a hm
  unfold reachPairStep at hm
  have hm' := List.mem_eraseDups.mp hm
  simp only [List.mem_append] at hm'
  rcases hm' with (hm' | hm') | hm'
  · exact hp s acc a hm'
  · obtain ⟨⟨s0, acc0, a0⟩, hp0, hl⟩ := List.mem_flatMap.mp hm'
    obtain ⟨g, hg, hres⟩ := List.mem_filterMap.mp hl
    have hp_s0 := hp s0 acc0 a0 hp0
    have hlink := hk.2.2.1 g hg
    dsimp only at hres
    split at hres
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl, rfl⟩ := hres
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hal, rfl⟩ := hc
      simp only [hal, ite_true] at hlink
      exact hlink ▸ hp_s0
    · split at hres
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hres
        obtain ⟨rfl, rfl, rfl⟩ := hres
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hal, rfl⟩ := hc
        simp only [hal, ite_true] at hlink
        exact hlink.symm ▸ hp_s0
      · split at hres
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          obtain ⟨hnal, rfl⟩ := hc
          cases hgf : g.field with
          | sym _ => rw [hgf] at hres; cases hres
          | str f =>
            rw [hgf] at hres
            dsimp only at hres
            split at hres
            · rename_i hne
              simp only [Option.some.injEq, Prod.mk.injEq] at hres
              obtain ⟨rfl, rfl, rfl⟩ := hres
              simp only [Bool.and_eq_true, bne_iff_ne] at hne
              have hne' : (f == "[*]") = false := beq_false_of_ne hne.1
              simp only [hnal, Bool.false_eq_true, ite_false, hgf] at hlink
              by_cases hopt : g.optional = true
              · simp only [hopt, ite_true] at hlink
                obtain ⟨flds, cd, oid, hobj, hrg⟩ := hlink
                simp only [HeapFacts.ReadGave] at hrg
                cases hlk : flds.lookup (.str f) with
                | some l =>
                  rw [hlk] at hrg
                  rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
                  · rw [hnul] at hobj; cases hobj
                  · rw [hundef] at hobj; cases hobj
                  · right; right
                    refine ⟨root, hroot, (CallEffects.reachVals_snoc h (ρ root) a0 f (ρ g.value)).mpr ⟨ρ g.cell, hrv, ?_⟩⟩
                    simp [CallEffects.stepVal, hne', hobj, Footprints.fieldsOf, hlk, hrg]
                | none =>
                  rw [hlk] at hrg
                  exact .inr (.inl hrg.2)
              · simp only [hopt] at hlink
                obtain ⟨flds, cd, oid, l, hobj, hlk, hval⟩ := hlink
                rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
                · rw [hnul] at hobj; cases hobj
                · rw [hundef] at hobj; cases hobj
                · right; right
                  refine ⟨root, hroot, (CallEffects.reachVals_snoc h (ρ root) a0 f (ρ g.value)).mpr ⟨ρ g.cell, hrv, ?_⟩⟩
                  simp [CallEffects.stepVal, hne', hobj, Footprints.fieldsOf, hlk, hval]
            · cases hres
        · cases hres
  · obtain ⟨⟨s0, acc0, a0⟩, hp0, hi⟩ := List.mem_flatMap.mp hm'
    obtain ⟨atom, ha, hres⟩ := List.mem_filterMap.mp hi
    have hp_s0 := hp s0 acc0 a0 hp0
    dsimp only at hres
    split at hres
    · cases hres
    · rename_i hnone
      have hcnone : atom.cond = none := by
        cases hc : atom.cond with
        | none => rfl
        | some _ => simp [hc] at hnone
      have hfact := hk.2.2.2.2.2 atom ha (fun b hb => by rw [hcnone] at hb; cases hb)
      cases hfa : atom.fact with
      | same x y =>
        rw [hfa] at hres hfact
        dsimp only at hres
        simp only [HeapKnowledge.IndexFact.HoldsAt] at hfact
        split at hres
        · rename_i hx
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          obtain ⟨rfl, rfl, rfl⟩ := hres
          have hx' : x = s0 := by simpa using hx
          subst hx'
          exact hfact ▸ hp_s0
        · split at hres
          · rename_i hy
            simp only [Option.some.injEq, Prod.mk.injEq] at hres
            obtain ⟨rfl, rfl, rfl⟩ := hres
            have hy' : y = s0 := by simpa using hy
            subst hy'
            exact hfact.symm ▸ hp_s0
          · cases hres
      | fieldRead v o f =>
        rw [hfa] at hres hfact
        dsimp only at hres
        split at hres
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          obtain ⟨rfl, rfl, rfl⟩ := hres
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
          obtain ⟨⟨rfl, hne⟩, _⟩ := hc
          simp only [HeapKnowledge.IndexFact.HoldsAt] at hfact
          rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
          · rw [hnul] at hfact; simp [HeapKnowledge.readPath] at hfact
          · rw [hundef] at hfact; simp [HeapKnowledge.readPath] at hfact
          · right; right
            exact ⟨root, hroot, (CallEffects.reachVals_append h (ρ root) a0 [f] (ρ v)).mpr
              ⟨ρ o, hrv, CallEffects.readPath_mem_reachVals h (by simp [hne.symm]) hfact⟩⟩
        · cases hres
      | guarded v gp gt B =>
        cases gp with
        | cons _ _ => rw [hfa] at hres; simp at hres
        | nil =>
          cases B with
          | fieldRead v' o f =>
            rw [hfa] at hres hfact
            dsimp only at hres
            split at hres
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hres
              obtain ⟨rfl, rfl, rfl⟩ := hres
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hc
              obtain ⟨⟨⟨⟨rfl, htag⟩, rfl⟩, hne⟩, _⟩ := hc
              simp only [HeapKnowledge.IndexFact.HoldsAt, HeapKnowledge.readGuard,
                Option.some.injEq, exists_eq_left'] at hfact
              rcases hfact with hgh | hfr
              · rcases htag with rfl | rfl
                · exact .inl hgh
                · exact .inr (.inl hgh)
              · rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
                · rw [hnul] at hfr; simp [HeapKnowledge.readPath] at hfr
                · rw [hundef] at hfr; simp [HeapKnowledge.readPath] at hfr
                · right; right
                  exact ⟨root, hroot, (CallEffects.reachVals_append h (ρ root) a0 [f] (ρ v)).mpr
                    ⟨ρ o, hrv, CallEffects.readPath_mem_reachVals h (by simp [hne.symm]) hfr⟩⟩
            · cases hres
          | _ => rw [hfa] at hres; simp at hres
      | element v arr idx =>
        rw [hfa] at hres hfact
        dsimp only at hres
        split at hres
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hres
          obtain ⟨rfl, rfl, rfl⟩ := hres
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨rfl, hnu⟩, _⟩ := hc
          have hnotu : ρ v ≠ .undef := by
            have htag := HeapKnowledge.guardTags_sound hk v [] .notUndef hnu
            simpa [HeapKnowledge.GuardTag.holds, HeapKnowledge.readGuard] using htag
          simp only [HeapKnowledge.IndexFact.HoldsAt] at hfact
          obtain ⟨st, ls, idx', hsp, hls, _, hlt, hsome, hnone'⟩ := hfact
          rcases hp_s0 with hnul | hundef | ⟨root, hroot, hrv⟩
          · rw [hnul] at hsp; simp [HeapKnowledge.elementsOf] at hsp
          · rw [hundef] at hsp; simp [HeapKnowledge.elementsOf] at hsp
          · cases hl : ls[idx']? with
            | none => exact absurd (List.getElem?_eq_none_iff.mp hl) (by omega)
            | some o =>
              cases o with
              | none => exact absurd (hnone' hl) hnotu
              | some l =>
                have hv := hsome l hl
                right; right
                refine ⟨root, hroot, (CallEffects.reachVals_snoc h (ρ root) a0 "[*]" (ρ v)).mpr ⟨ρ arr, hrv, ?_⟩⟩
                simp only [CallEffects.stepVal, beq_self_eq_true, ite_true, List.mem_filterMap]
                refine ⟨some l, ?_, by simpa using hv⟩
                exact Footprints.elementsOf_entries_sub hsp (by simp [Footprints.entriesAt, hls, List.mem_of_getElem? hl])
        · cases hres
      | _ => rw [hfa] at hres; simp at hres

theorem knowledgeReachPairs_sound {ε : HeapKnowledge.EntryState}
    {roots : List (Nat × List CallEffects.AccPath)}
    {k : HeapKnowledge.Knowledge} {ρ : Env} {h : Heap} (hk : HeapKnowledge.Holds k ε ρ h) :
    ∀ s acc a, (s, acc, a) ∈ knowledgeReachPairs roots k →
      ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a := by
  have hloop : ∀ fuel pairs,
      (∀ s acc a, (s, acc, a) ∈ pairs →
        ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a) →
      ∀ s acc a, (s, acc, a) ∈ reachPairsLoop k fuel pairs →
        ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, (root, acc) ∈ roots ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a := by
    intro fuel
    induction fuel with
    | zero => intro pairs hp; exact hp
    | succ fuel ih =>
      intro pairs hp s acc a hm
      simp only [reachPairsLoop] at hm
      split at hm
      · exact hp s acc a hm
      · exact ih _ (reachPairStep_sound hk hp) s acc a hm
  intro s acc a hm
  unfold knowledgeReachPairs at hm
  split at hm
  · cases hm
  · apply hloop 6 (roots.map fun (x, acc) => (x, acc, [])) _ s acc a hm
    intro s' acc' a' hm'
    simp only [List.mem_map] at hm'
    obtain ⟨⟨x, acc''⟩, hx, heq⟩ := hm'
    cases heq
    exact .inr (.inr ⟨x, hx, by simp [CallEffects.reachVals]⟩)

private theorem inReachPairs_mem_orNull {ρ : Env} {h : Heap}
    {pairs : List (Nat × List CallEffects.AccPath × List String)}
    {P : Nat → List CallEffects.AccPath → Prop}
    (hpairs : ∀ s acc a, (s, acc, a) ∈ pairs →
      ρ s = .nul ∨ ρ s = .undef ∨ ∃ root, P root acc ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a)
    {r : Region} (hir : CallEffects.inReachPairs pairs r = true) {l : Nat} (hm : r.mem ρ h l = true) :
    ∃ root acc, P root acc ∧ CallEffects.reachMem acc ρ h root l = true := by
  let nonNullPairs := pairs.filter fun p => !(ρ p.1 == .nul || ρ p.1 == .undef)
  have hnn : ∀ s acc a, (s, acc, a) ∈ nonNullPairs →
      ∃ root, P root acc ∧ ρ s ∈ CallEffects.reachVals h (ρ root) a := by
    intro s acc a hmem
    obtain ⟨hm1, hm2⟩ := List.mem_filter.mp hmem
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm2
    rcases hpairs s acc a hm1 with h1 | h2 | h3
    · exact absurd h1 hm2.1
    · exact absurd h2 hm2.2
    · exact h3
  have hroot_nn : ∀ s, (ρ s = .nul ∨ ρ s = .undef) →
      (match r with
       | .field x _ | .path x _ _ | .spine x _ | .cells x | .pathCells x _ | .elemSpines x _ => x = s
       | _ => False) → False := by
    intro s hnu hxeq
    have hread_empty : ∀ p v, HeapKnowledge.readPath h (ρ s) p = some v → (p = [] ∧ v = ρ s) := by
      intro p v hrp
      cases p with
      | nil => simp [HeapKnowledge.readPath] at hrp; exact ⟨rfl, hrp.symm⟩
      | cons f rest =>
        rcases hnu with h1 | h1 <;> simp [HeapKnowledge.readPath, h1] at hrp
    cases r with
    | field x k =>
      subst hxeq
      rcases hnu with h1 | h1 <;> simp [Region.mem, fieldsOf, h1] at hm
    | path x p k =>
      subst hxeq
      simp only [Region.mem] at hm
      cases hrp : HeapKnowledge.readPath h (ρ x) p with
      | none => rw [hrp] at hm; cases hm
      | some v =>
        obtain ⟨_, rfl⟩ := hread_empty p v hrp
        rw [hrp] at hm
        rcases hnu with h1 | h1 <;> simp [fieldsOf, h1] at hm
    | spine x p =>
      subst hxeq
      simp only [Region.mem] at hm
      cases hrp : HeapKnowledge.readPath h (ρ x) p with
      | none => rw [hrp] at hm; cases hm
      | some v =>
        obtain ⟨_, rfl⟩ := hread_empty p v hrp
        rw [hrp] at hm
        rcases hnu with h1 | h1 <;> simp [HeapKnowledge.elementsOf, h1] at hm
    | cells x =>
      subst hxeq
      rcases hnu with h1 | h1 <;> simp [Region.mem, spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt, h1] at hm
    | pathCells x p =>
      subst hxeq
      simp only [Region.mem] at hm
      cases hrp : HeapKnowledge.readPath h (ρ x) p with
      | none => rw [hrp] at hm; cases hm
      | some v =>
        obtain ⟨_, rfl⟩ := hread_empty p v hrp
        rw [hrp] at hm
        rcases hnu with h1 | h1 <;> simp [spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt, h1] at hm
    | elemSpines x p =>
      subst hxeq
      simp only [Region.mem] at hm
      cases hrp : HeapKnowledge.readPath h (ρ x) p with
      | none => rw [hrp] at hm; cases hm
      | some v =>
        obtain ⟨_, rfl⟩ := hread_empty p v hrp
        rw [hrp] at hm
        rcases hnu with h1 | h1 <;> simp [spineCells, fieldsOf, HeapKnowledge.descriptorSpine, entriesAt, h1] at hm
    | _ => exact hxeq
  have hir' : CallEffects.inReachPairs nonNullPairs r = true := by
    cases r with
    | fields _ | pathFields _ _ | viewBuffer _ _ | cls _ | all | allFields =>
      simp [CallEffects.inReachPairs] at hir
    | field x k =>
      simp only [CallEffects.inReachPairs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨(s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | path x p k =>
      simp only [CallEffects.inReachPairs, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨hne, (s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | spine x p =>
      simp only [CallEffects.inReachPairs, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨hne, (s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | cells x =>
      simp only [CallEffects.inReachPairs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨(s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | pathCells x p =>
      simp only [CallEffects.inReachPairs, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨hne, (s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
    | elemSpines x p =>
      simp only [CallEffects.inReachPairs, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hir ⊢
      obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
      refine ⟨hne, (s, acc, a), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl, hd⟩
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun h1 => hroot_nn s (.inl h1) rfl, fun h2 => hroot_nn s (.inr h2) rfl⟩
  exact CallEffects.inReachPairs_mem hnn hir' hm

/-- Whether concrete region `r` reads only direct fields/spines of a slot/path
`(x, p)` in `directPub` (whose value at `s.h` is `DirectOldPublic W₀ h₀`, so
every location `r` selects is `OldPublic W₀ h₀` — disjoint from `.modState` and
every `localRegion`, even when `OldPublicClosed` no longer holds). -/
def directPublicRegion (directPub : List (Nat × List String)) : Region → Bool
  | .field x _ | .fields x => directPub.contains (x, [])
  | .path x p _ | .pathFields x p | .spine x p => directPub.contains (x, p)
  | _ => false

/-- Whether `sp` bounds every location in concrete region `r` within change `δ`,
either because `r` lies inside a kept reach region (`inReachPairs`, where `.keep ≤ δ`),
or because every entry of `sp` exceeding `δ` is disjoint from `r` (including `.modState`
and local-confined `.base r'` when `r` is rooted at a slot with `publicSlot x = true`
or selected by `directPublicRegion directPub`, and `.base r'` separated from `r` by `q`)
and either `sp.dflt ≤ δ` or some entry of `sp` within `δ` covers `r`. -/
def specBoundsRegion (sp : CallEffects.EffectSpec)
    (pairs : List (Nat × List CallEffects.AccPath × List String)) (r : Region) (δ : Change)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := []) : Bool :=
  let pubReg := (regionRootOf r).any publicSlot || directPublicRegion directPub r
  let ncReg := (regionRootOf r).any (fun x => noConfined.contains x)
  CallEffects.inReachPairs pairs r ||
  ((sp.entries.all fun (R', c') =>
      c'.le δ || R'.disjointBase r ||
      (R' == .modState && (pubReg || ncReg)) ||
      (match R' with
       | .base r' =>
         (localRegion localOwned localOwnedArr localFresh r' && pubReg) ||
         q.disjoint r r'
       | _ => false)) &&
    (sp.dflt.le δ || sp.entries.any fun (R, c) => c.le δ && (CallEffects.EffectRegion.base r).sub R))

/-- Whether `sp` keeps every location in concrete region `r` unchanged. -/
def specKeepsRegion (sp : CallEffects.EffectSpec)
    (pairs : List (Nat × List CallEffects.AccPath × List String)) (r : Region)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := []) : Bool :=
  specBoundsRegion sp pairs r .keep publicSlot localOwned localOwnedArr localFresh q directPub noConfined

/-- The root slot of any slot-rooted concrete `Region` (including `.viewBuffer`). -/
def regionSlotOf : Region → Option Nat
  | .field x _ | .fields x | .cells x
  | .path x _ _ | .pathFields x _ | .pathCells x _
  | .spine x _ | .elemSpines x _ | .viewBuffer x _ => some x
  | .cls _ | .allFields | .all => none

/-- Replace the root slot of a slot-rooted concrete `Region` with `y`. -/
def regionWithRoot (r : Region) (y : Nat) : Region :=
  match r with
  | .field _ k => .field y k
  | .fields _ => .fields y
  | .cells _ => .cells y
  | .path _ p k => .path y p k
  | .pathFields _ p => .pathFields y p
  | .pathCells _ p => .pathCells y p
  | .spine _ p => .spine y p
  | .elemSpines _ p => .elemSpines y p
  | .viewBuffer _ p => .viewBuffer y p
  | .cls s => .cls s
  | .allFields => .allFields
  | .all => .all

theorem regionWithRoot_mem {r : Region} {x y : Nat} {ρ : Env} {h : Heap} {l : Nat}
    (hr : regionSlotOf r = some x) (heq : ρ y = ρ x) :
    (regionWithRoot r y).mem ρ h l = r.mem ρ h l := by
  cases r <;> simp only [regionSlotOf, Option.some.injEq] at hr <;> subst_vars <;>
    simp [regionWithRoot, Region.mem, heq]

/-- Direct slot aliases of `x` recorded in `k.links` (`alias = true`). -/
def knowledgeAliases (k : HeapKnowledge.Knowledge) (x : Nat) : List Nat :=
  (k.links.filterMap fun g =>
    if g.alias && g.cell == x then some g.value
    else if g.alias && g.value == x then some g.cell
    else none).eraseDups

theorem knowledgeAliases_sound {ε : HeapKnowledge.EntryState} {k : HeapKnowledge.Knowledge}
    {ρ : Env} {h : Heap} (hk : HeapKnowledge.Holds k ε ρ h) {x y : Nat}
    (hy : y ∈ knowledgeAliases k x) : ρ y = ρ x := by
  unfold knowledgeAliases at hy
  have hm := List.mem_eraseDups.mp hy
  obtain ⟨g, hg, hres⟩ := List.mem_filterMap.mp hm
  have hlink := hk.2.2.1 g hg
  split at hres
  · rename_i hc
    simp only [Option.some.injEq] at hres; subst hres
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hal, rfl⟩ := hc
    simp only [hal, ite_true] at hlink
    exact hlink.symm
  · split at hres
    · rename_i hc
      simp only [Option.some.injEq] at hres; subst hres
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hal, rfl⟩ := hc
      simp only [hal, ite_true] at hlink
      exact hlink
    · cases hres

/-- Check one `(r, δ)` entry against `sp` using precomputed `pairs` and `k.links` aliases. -/
def specBoundsEntry (sp : CallEffects.EffectSpec)
    (pairs : List (Nat × List CallEffects.AccPath × List String)) (k : HeapKnowledge.Knowledge)
    (r : Region) (δ : Change)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := []) : Bool :=
  specBoundsRegion sp pairs r δ publicSlot localOwned localOwnedArr localFresh q directPub noConfined ||
  match regionSlotOf r with
  | some x =>
    (knowledgeAliases k x).any fun y =>
      specBoundsRegion sp pairs (regionWithRoot r y) δ publicSlot localOwned localOwnedArr localFresh q directPub noConfined
  | none => false

def specKeepsFootprintWithPairs (sp : CallEffects.EffectSpec)
    (pairs : List (Nat × List CallEffects.AccPath × List String))
    (k : HeapKnowledge.Knowledge) (S : Footprint)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := []) : Bool :=
  S.all fun (r, δ) =>
    specBoundsEntry sp pairs k r δ publicSlot localOwned localOwnedArr localFresh q directPub noConfined

/-- Whether `sp` bounds every entry `(r, δ)` of support `S` within `δ`
(checking `r` as well as any slot-alias restatement of `r`'s root in `k`). -/
def specKeepsFootprint (sp : CallEffects.EffectSpec) (k : HeapKnowledge.Knowledge) (S : Footprint)
    (publicSlot : Nat → Bool := fun _ => false)
    (localOwned : List Nat := []) (localOwnedArr : List Nat := [])
    (localFresh : List Nat := []) (q : SepQuery := .empty)
    (directPub : List (Nat × List String) := [])
    (noConfined : List Nat := []) : Bool :=
  let pairs := knowledgeReachPairs (specKeptReaches sp publicSlot localOwned localOwnedArr localFresh) k
  specKeepsFootprintWithPairs sp pairs k S publicSlot localOwned localOwnedArr localFresh q directPub noConfined

theorem specKeptReaches_bnd_gen {sp : CallEffects.EffectSpec} {wp : CallEffects.WorldPreds}
    {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {x : Nat} {acc : List CallEffects.AccPath}
    (hwf : sp.wf = true) (hm : (x, acc) ∈ specKeptReaches sp publicSlot localOwned localOwnedArr localFresh)
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h : Heap}
    (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc : ∀ x acc r' l, publicSlot x = true → localRegion localOwned localOwnedArr localFresh r' = true →
      l < h.length → CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    {l : Nat} (hlt : l < h.length) (hl : CallEffects.reachMem acc ρ h x l = true) :
    sp.bnd wp ρ h l = .keep := by
  simp only [specKeptReaches, List.mem_filterMap] at hm
  obtain ⟨⟨R, c⟩, hmem, hres⟩ := hm
  cases R with
  | base _ | modState | fields => simp at hres
  | reach x' acc' =>
    simp only at hres
    split at hres
    · rename_i hcond
      cases hres
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hcond
      obtain ⟨rfl, hdisj⟩ := hcond
      have hwfR : (CallEffects.EffectRegion.reach x acc).wf = true := List.all_eq_true.mp hwf _ hmem
      have hcovMem : Change.keep ∈ sp.cov wp ρ h l :=
        List.mem_map.mpr ⟨(.reach x acc, .keep), List.mem_filter.mpr ⟨hmem, hl⟩, rfl⟩
      have hallKeep : ∀ c' ∈ sp.cov wp ρ h l, c' = .keep := by
        intro c' hc'
        obtain ⟨⟨R', c''⟩, he', rfl⟩ := List.mem_map.mp hc'
        obtain ⟨heS, hm'⟩ := List.mem_filter.mp he'
        rcases hdisj (R', c'') heS with ((hk | hd) | ⟨rfl, hpx⟩) | hloc
        · exact hk
        · exact False.elim (CallEffects.EffectRegion.disjoint_sound hok hρ hρ hwp
            (List.all_eq_true.mp hwf (R', c'') heS) hwfR hd hlt hm' hl)
        · simp only [CallEffects.EffectRegion.mem, hdisj_mod x acc l hpx hlt hl] at hm'
          cases hm'
        · cases R' with
          | base r' =>
            simp only [Bool.and_eq_true] at hloc
            have hfalse := hdisj_loc x acc r' l hloc.2 hloc.1 hlt hl
            simp only [CallEffects.EffectRegion.mem, hfalse] at hm'
            cases hm'
          | reach _ _ | modState | fields => simp at hloc
      unfold CallEffects.EffectSpec.bnd
      cases hcs : sp.cov wp ρ h l with
      | nil => rw [hcs] at hcovMem; cases hcovMem
      | cons c1 cs1 =>
        dsimp only
        have hmax : CallEffects.maxChanges (c1 :: cs1) ∈ sp.cov wp ρ h l := by
          rw [hcs]; exact CallEffects.maxChanges_mem_of_ne_nil (by simp)
        exact hallKeep _ hmax
    · cases hres

theorem specBoundsRegion_bnd_gen {ε : HeapKnowledge.EntryState} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds} {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {q : SepQuery} {directPub : List (Nat × List String)} {noConfined : List Nat}
    {k : HeapKnowledge.Knowledge} {r : Region} {δ : Change}
    (hwf : sp.wf = true)
    (hk_reg : specBoundsRegion sp (knowledgeReachPairs (specKeptReaches sp publicSlot localOwned localOwnedArr localFresh) k)
      r δ publicSlot localOwned localOwnedArr localFresh q directPub noConfined = true)
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h : Heap}
    (hk : HeapKnowledge.Holds k ε ρ h) (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod_reg : ∀ x r l, publicSlot x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_reach : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_reg : ∀ x r r' l, publicSlot x = true → regionRootOf r = some x →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_loc_reach : ∀ x acc r' l, publicSlot x = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    (hq : q.Sound ρ h)
    (hdisj_mod_dreg : ∀ r l, directPublicRegion directPub r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_loc_dreg : ∀ r r' l, directPublicRegion directPub r = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_mod_nc : ∀ x r l, noConfined.contains x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    {l : Nat} (hl : l < h.length) (hm : r.mem ρ h l = true) :
    (sp.bnd wp ρ h l).le δ = true := by
  simp only [specBoundsRegion, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at hk_reg
  have hcov_le :
      (∀ x ∈ sp.entries, ((x.2.le δ = true ∨ x.1.disjointBase r = true) ∨
        (x.1 = .modState ∧ (((regionRootOf r).any publicSlot = true ∨ directPublicRegion directPub r = true) ∨
          (regionRootOf r).any (fun x => noConfined.contains x) = true))) ∨
        (match x.1 with
         | .base r' =>
           (localRegion localOwned localOwnedArr localFresh r' && ((regionRootOf r).any publicSlot || directPublicRegion directPub r)) ||
           q.disjoint r r'
         | _ => false) = true) →
      ∀ c' ∈ sp.cov wp ρ h l, c'.le δ = true := by
    intro hdisj c' hc'
    simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc'
    obtain ⟨⟨R', c''⟩, ⟨hmem', hrm'⟩, rfl⟩ := hc'
    rcases hdisj (R', c'') hmem' with ((hk' | hd') | ⟨rfl, hroot⟩) | hloc
    · exact hk'
    · have hwf' : R'.wf = true := List.all_eq_true.mp hwf (R', c'') hmem'
      exact False.elim (CallEffects.EffectRegion.disjointBase_sound hok hρ hρ hwp hwf' hd' hl hm hrm')
    · rcases hroot with (hroot | hdpub) | hnc
      · cases hr0 : regionRootOf r with
        | none => rw [hr0] at hroot; cases hroot
        | some x =>
          rw [hr0] at hroot
          simp only [CallEffects.EffectRegion.mem, hdisj_mod_reg x r l hroot hr0 hl hm] at hrm'
          cases hrm'
      · simp only [CallEffects.EffectRegion.mem, hdisj_mod_dreg r l hdpub hl hm] at hrm'
        cases hrm'
      · cases hr0 : regionRootOf r with
        | none => rw [hr0] at hnc; cases hnc
        | some x =>
          rw [hr0] at hnc
          simp only [CallEffects.EffectRegion.mem, hdisj_mod_nc x r l hnc hr0 hl hm] at hrm'
          cases hrm'
    · cases R' with
      | base r' =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hloc
        rcases hloc with ⟨hlocReg, hpub | hdpub⟩ | hdis
        · cases hr0 : regionRootOf r with
          | none => rw [hr0] at hpub; cases hpub
          | some x =>
            rw [hr0] at hpub
            have hfalse := hdisj_loc_reg x r r' l hpub hr0 hlocReg hl hm
            simp only [CallEffects.EffectRegion.mem, hfalse] at hrm'
            cases hrm'
        · have hfalse := hdisj_loc_dreg r r' l hdpub hlocReg hl hm
          simp only [CallEffects.EffectRegion.mem, hfalse] at hrm'
          cases hrm'
        · exact False.elim (hq r r' l hl hdis hm hrm')
      | reach _ _ | modState | fields => simp at hloc
  rcases hk_reg with hir | ⟨hdisj, hdflt | ⟨⟨R, c⟩, hmem, hcle, hsub⟩⟩
  · obtain ⟨root, acc, hroot, hrm⟩ :=
      inReachPairs_mem_orNull (knowledgeReachPairs_sound hk) hir hm
    rw [specKeptReaches_bnd_gen hwf hroot hok hρ hwp hdisj_mod_reach hdisj_loc_reach hl hrm]
    simp [Change.le, Change.rank]
  · unfold CallEffects.EffectSpec.bnd
    cases hcov : sp.cov wp ρ h l with
    | nil => exact hdflt
    | cons c cs =>
      apply CallEffects.maxChanges_le_of_all
      intro c' hc'
      rw [← hcov] at hc'
      exact hcov_le hdisj c' hc'
  · have hRm : R.mem wp ρ h l = true :=
      CallEffects.EffectRegion.sub_sound (Footprints.intrinsicClasses_ok hok hρ) hsub hl hm
    have hcov_mem : c ∈ sp.cov wp ρ h l := by
      simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter]
      exact ⟨(R, c), ⟨hmem, hRm⟩, rfl⟩
    unfold CallEffects.EffectSpec.bnd
    cases hcov : sp.cov wp ρ h l with
    | nil => rw [hcov] at hcov_mem; cases hcov_mem
    | cons c1 cs1 =>
      apply CallEffects.maxChanges_le_of_all
      intro c' hc'
      rw [← hcov] at hc'
      exact hcov_le hdisj c' hc'

theorem specKeepsRegion_bnd_gen {ε : HeapKnowledge.EntryState} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds} {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {q : SepQuery} {directPub : List (Nat × List String)} {noConfined : List Nat}
    {k : HeapKnowledge.Knowledge} {r : Region}
    (hwf : sp.wf = true)
    (hk_reg : specKeepsRegion sp (knowledgeReachPairs (specKeptReaches sp publicSlot localOwned localOwnedArr localFresh) k)
      r publicSlot localOwned localOwnedArr localFresh q directPub noConfined = true)
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h : Heap}
    (hk : HeapKnowledge.Holds k ε ρ h) (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod_reg : ∀ x r l, publicSlot x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_reach : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_reg : ∀ x r r' l, publicSlot x = true → regionRootOf r = some x →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_loc_reach : ∀ x acc r' l, publicSlot x = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    (hq : q.Sound ρ h)
    (hdisj_mod_dreg : ∀ r l, directPublicRegion directPub r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_loc_dreg : ∀ r r' l, directPublicRegion directPub r = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_mod_nc : ∀ x r l, noConfined.contains x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    {l : Nat} (hl : l < h.length) (hm : r.mem ρ h l = true) :
    sp.bnd wp ρ h l = .keep := by
  have hle := specBoundsRegion_bnd_gen hwf hk_reg hk hok hρ hwp
    hdisj_mod_reg hdisj_mod_reach hdisj_loc_reg hdisj_loc_reach hq hdisj_mod_dreg hdisj_loc_dreg hdisj_mod_nc hl hm
  cases hb : sp.bnd wp ρ h l <;> simp [hb, Change.le, Change.rank] at hle ⊢

theorem specKeepsFootprint_supported_gen_direct {ε : HeapKnowledge.EntryState} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds} {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {q : SepQuery} {directPub : List (Nat × List String)} {noConfined : List Nat}
    {k : HeapKnowledge.Knowledge} {S : Footprint}
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h h' : Heap}
    (hwf : sp.wf = true)
    (hs : specKeepsFootprint sp k S publicSlot localOwned localOwnedArr localFresh q directPub noConfined = true)
    (hsp : sp.Holds wp ρ h h')
    (hk : HeapKnowledge.Holds k ε ρ h) (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod_reg : ∀ x r l, publicSlot x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_reach : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_reg : ∀ x r r' l, publicSlot x = true → regionRootOf r = some x →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_loc_reach : ∀ x acc r' l, publicSlot x = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    (hq : q.Sound ρ h)
    (hdisj_mod_dreg : ∀ r l, directPublicRegion directPub r = true → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_loc_dreg : ∀ r r' l, directPublicRegion directPub r = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_mod_nc : ∀ x r l, noConfined.contains x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false) :
    Footprints.Supported S ρ h h' := by
  intro ⟨r, δ⟩ he l v hm hv
  have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
  have hr := List.all_eq_true.mp hs (r, δ) he
  simp only [specBoundsEntry, Bool.or_eq_true] at hr
  have hbnd : (sp.bnd wp ρ h l).le δ = true := by
    rcases hr with hr | hal
    · exact specBoundsRegion_bnd_gen hwf hr hk hok hρ hwp hdisj_mod_reg hdisj_mod_reach hdisj_loc_reg hdisj_loc_reach hq hdisj_mod_dreg hdisj_loc_dreg hdisj_mod_nc hlt hm
    · cases hslot : regionSlotOf r with
      | none => rw [hslot] at hal; cases hal
      | some x =>
        rw [hslot] at hal
        obtain ⟨y, hy, hby⟩ := List.any_eq_true.mp hal
        have heq := knowledgeAliases_sound hk hy
        have hm' : (regionWithRoot r y).mem ρ h l = true := by
          rw [regionWithRoot_mem hslot heq]; exact hm
        exact specBoundsRegion_bnd_gen hwf hby hk hok hρ hwp hdisj_mod_reg hdisj_mod_reach hdisj_loc_reg hdisj_loc_reach hq hdisj_mod_dreg hdisj_loc_dreg hdisj_mod_nc hlt hm'
  obtain ⟨v', hv', hch⟩ := hsp.2 l v hv
  exact ⟨v', hv', hch.mono hbnd⟩

theorem specKeepsFootprint_supported_gen {ε : HeapKnowledge.EntryState} {sp : CallEffects.EffectSpec}
    {wp : CallEffects.WorldPreds} {publicSlot : Nat → Bool} {localOwned localOwnedArr localFresh : List Nat}
    {q : SepQuery} {k : HeapKnowledge.Knowledge} {S : Footprint}
    {ρ : Env} {nw : Nat} {W : WorldT nw} {h h' : Heap}
    (hwf : sp.wf = true)
    (hs : specKeepsFootprint sp k S publicSlot localOwned localOwnedArr localFresh q = true)
    (hsp : sp.Holds wp ρ h h')
    (hk : HeapKnowledge.Holds k ε ρ h) (hok : HeapOk nw W h) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    (hdisj_mod_reg : ∀ x r l, publicSlot x = true → regionRootOf r = some x → l < h.length →
      r.mem ρ h l = true → wp.modLoc l = false)
    (hdisj_mod_reach : ∀ x acc l, publicSlot x = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → wp.modLoc l = false)
    (hdisj_loc_reg : ∀ x r r' l, publicSlot x = true → regionRootOf r = some x →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      r.mem ρ h l = true → r'.mem ρ h l = false)
    (hdisj_loc_reach : ∀ x acc r' l, publicSlot x = true →
      localRegion localOwned localOwnedArr localFresh r' = true → l < h.length →
      CallEffects.reachMem acc ρ h x l = true → r'.mem ρ h l = false)
    (hq : q.Sound ρ h) :
    Footprints.Supported S ρ h h' :=
  specKeepsFootprint_supported_gen_direct hwf hs hsp hk hok hρ hwp
    hdisj_mod_reg hdisj_mod_reach hdisj_loc_reg hdisj_loc_reach hq
    (fun r _ h => by cases r <;> simp [directPublicRegion] at h)
    (fun r _ _ h => by cases r <;> simp [directPublicRegion] at h)
    (fun _ _ _ h => by simp at h)

/-- Whether region `r` is rooted at a slot `< width` outside `holders`, so
under `ClosedOut` and `HoldersCoverB` every location it selects lies outside `Priv`. -/
def outsideRegion (width : Nat) (holders : List Nat) : Region → Bool
  | .field x _ | .path x _ _ | .spine x _ | .cells x | .pathCells x _ | .elemSpines x _ =>
      x < width && !holders.contains x
  | .fields _ | .pathFields _ _ | .cls _ | .allFields | .all | .viewBuffer _ _ => false

/-- A frame support specification kept at a framed node: either an explicit
`.keep` footprint (e.g. `confinedFootprint` of owned slots), every region
rooted at a slot `< width` outside `holders`, or a closed `EffectSpec` with
public (non-confined, entry-old) slots, locally confined slots, direct-public
paths, and dynamically closed-public (`noConfined`) slots. -/
inductive FrameSpec where
  | footprint (S : Footprint)
  | outside (width : Nat) (holders : List Nat)
  | modSpec (sp : CallEffects.EffectSpec) (pub : List Nat)
      (localOwned : List Nat := []) (localOwnedArr : List Nat := []) (localFresh : List Nat := [])
      (directPub : List (Nat × List String) := [])
      (noConfined : List Nat := [])
  deriving DecidableEq, Repr

/-- Whether a frame specification covers every entry of a fact's support `T`
given the step's entry knowledge `k` and separation query `q`. -/
def FrameSpec.coversIn (k : HeapKnowledge.Knowledge) (q : SepQuery := .empty) : FrameSpec → Footprint → Bool
  | .footprint S, T => T.all (entryCoveredBy S)
  | .outside width holders, T => T.all (fun e => outsideRegion width holders e.1)
  | .modSpec sp pub owned ownedArr fresh dpub nc, T =>
      specKeepsFootprint sp k T (fun x => pub.contains x) owned ownedArr fresh q dpub nc

/-- Semantic validity of a frame specification from `h` to `h'` at `ρ` under
knowledge `k`. -/
def FrameSpec.SupportedIn (k : HeapKnowledge.Knowledge) (ρ : Env) (h h' : Heap) : FrameSpec → Prop
  | .footprint S => Footprints.Supported S ρ h h'
  | .outside width holders =>
      ∀ T, T.all (fun e => outsideRegion width holders e.1) = true → Footprints.Supported T ρ h h'
  | .modSpec sp pub owned ownedArr fresh dpub nc =>
      ∀ (q : SepQuery), q.Sound ρ h →
        ∀ T, specKeepsFootprint sp k T (fun x => pub.contains x) owned ownedArr fresh q dpub nc = true →
          Footprints.Supported T ρ h h'

/-- Knowledge-independent validity of a frame specification from `h` to `h'` at `ρ`. -/
def FrameSpec.Supported (ρ : Env) (h h' : Heap) (spec : FrameSpec) : Prop :=
  ∀ k, spec.SupportedIn k ρ h h'

theorem FrameSpec.coversIn_supported {spec : FrameSpec} {k : HeapKnowledge.Knowledge} {q : SepQuery}
    {T : Footprint} {ρ : Env} {h h' : Heap}
    (hS : spec.SupportedIn k ρ h h') (hc : spec.coversIn k q T = true)
    (hq : q.Sound ρ h) : Footprints.Supported T ρ h h' := by
  cases spec with
  | footprint S => exact entryCoveredBy_supported hS hc
  | outside width holders => exact hS T hc
  | modSpec sp pub owned ownedArr fresh dpub nc => exact hS q hq T hc

/-- Whether a single frame specification covers one support entry `(r, δ)` given `k` and `q`. -/
def FrameSpec.coversEntryIn (k : HeapKnowledge.Knowledge) (e : Region × Change) (q : SepQuery := .empty) : FrameSpec → Bool
  | .footprint S => entryCoveredBy S e
  | .outside width holders => outsideRegion width holders e.1
  | .modSpec sp pub owned ownedArr fresh dpub nc =>
      specKeepsFootprint sp k [e] (fun x => pub.contains x) owned ownedArr fresh q dpub nc

/-- **Rule Meet**: a list of frame specifications covers a footprint `T` when
each entry `(r, δ) ∈ T` is covered by at least one spec in `Ss` (so e.g.
`c.i < xs.length` can keep `c.i` via local confinement and `xs.length` via a
callback effect bound). -/
def FrameSpec.coversUnion (Ss : List FrameSpec) (k : HeapKnowledge.Knowledge) (T : Footprint)
    (q : SepQuery := .empty) : Bool :=
  T.all fun e => Ss.any fun S => S.coversEntryIn k e q

/-- Precompile `Ss` against `k` once (computing `knowledgeReachPairs` once per
`.modSpec` entry) for checking many footprints against the same `(Ss, k)`. -/
def FrameSpec.compileFor (Ss : List FrameSpec) (k : HeapKnowledge.Knowledge)
    (q : SepQuery := .empty) : Footprint → Bool :=
  let compiled := Ss.map fun S =>
    match S with
    | .modSpec sp pub owned ownedArr fresh _ _ =>
      (S, knowledgeReachPairs (specKeptReaches sp (fun x => pub.contains x) owned ownedArr fresh) k)
    | _ => (S, [])
  fun T => T.all fun e => compiled.any fun (S, pairs) =>
    match S with
    | .footprint F => entryCoveredBy F e
    | .outside width holders => outsideRegion width holders e.1
    | .modSpec sp pub owned ownedArr fresh dpub nc =>
      specBoundsEntry sp pairs k e.1 e.2 (fun x => pub.contains x) owned ownedArr fresh q dpub nc

theorem FrameSpec.compileFor_eq (Ss : List FrameSpec) (k : HeapKnowledge.Knowledge)
    (q : SepQuery := .empty) (T : Footprint) :
    FrameSpec.compileFor Ss k q T = FrameSpec.coversUnion Ss k T q := by
  simp only [FrameSpec.compileFor, FrameSpec.coversUnion, List.any_map]
  congr 1; funext e; congr 1; funext S
  cases S with
  | footprint F => rfl
  | outside width holders => rfl
  | modSpec sp pub owned ownedArr fresh dpub nc =>
    simp [FrameSpec.coversEntryIn, specKeepsFootprint, specKeepsFootprintWithPairs, Function.comp]

theorem FrameSpec.coversEntryIn_supported {spec : FrameSpec} {k : HeapKnowledge.Knowledge} {q : SepQuery}
    {e : Region × Change} {ρ : Env} {h h' : Heap}
    (hS : spec.SupportedIn k ρ h h') (hc : spec.coversEntryIn k e q = true)
    (hq : q.Sound ρ h) :
    Footprints.Supported [e] ρ h h' := by
  cases spec with
  | footprint S => exact entryCoveredBy_supported hS (by simpa [FrameSpec.coversEntryIn] using hc)
  | outside width holders => exact hS [e] (by simpa [FrameSpec.coversEntryIn] using hc)
  | modSpec sp pub owned ownedArr fresh dpub nc => exact hS q hq [e] hc

theorem FrameSpec.coversUnion_supported {Ss : List FrameSpec} {k : HeapKnowledge.Knowledge} {q : SepQuery}
    {T : Footprint} {ρ : Env} {h h' : Heap}
    (hS : ∀ S ∈ Ss, S.SupportedIn k ρ h h') (hc : FrameSpec.coversUnion Ss k T q = true)
    (hq : q.Sound ρ h) :
    Footprints.Supported T ρ h h' := by
  intro e he l v hm hv
  obtain ⟨S, hSm, hce⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc e he)
  exact FrameSpec.coversEntryIn_supported (hS S hSm) hce hq e (List.mem_singleton_self _) l v hm hv

private theorem noPriv_lookup {Priv : Nat → Prop} {u : Val} {k : PropKey} {loc : Nat}
    (hu : NoPriv Priv u) (hl : (fieldsOf u).lookup k = some loc) : ¬ Priv loc :=
  hu.of_next (a := .key k) hl

private theorem noPriv_elementsOf {Priv : Nat → Prop} {u : Val} {loc : Nat}
    (hu : NoPriv Priv u) (he : HeapKnowledge.elementsOf u = some loc) : ¬ Priv loc := by
  cases u with
  | objAt fs c oid =>
    simp only [HeapKnowledge.elementsOf] at he
    cases hl : fs.lookup arraySpineKey with
    | some l =>
      rw [hl] at he; cases he
      exact hu.of_next (a := .key arraySpineKey) hl
    | none =>
      rw [hl] at he
      cases c <;> simp at he
      subst he
      exact hu.of_next (a := .view) rfl
  | _ => simp [HeapKnowledge.elementsOf] at he

private theorem noPriv_readPath {h : Heap} {Priv : Nat → Prop} (hcl : ClosedOut h Priv) :
    ∀ {p : List String} {u w : Val}, NoPriv Priv u → HeapKnowledge.readPath h u p = some w → NoPriv Priv w
  | [], _, _, hu, hr => by simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; subst hr; exact hu
  | f :: q, u, w, hu, hr => by
    cases u with
    | objAt fs c oid =>
      simp only [HeapKnowledge.readPath] at hr
      cases hl : fs.lookup (.str f) with
      | none => rw [hl] at hr; cases hr
      | some l =>
        simp only [hl] at hr
        cases hv : h[l]? with
        | none => simp only [hv] at hr; cases hr
        | some v =>
          simp only [hv] at hr
          have hnp : ¬ Priv l := hu.of_next (a := .key (.str f)) hl
          have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
          exact noPriv_readPath hcl (hcl l hlt hnp v hv) hr
    | _ => simp [HeapKnowledge.readPath] at hr

private theorem noPriv_entriesAt {h : Heap} {Priv : Nat → Prop} (hcl : ClosedOut h Priv)
    {sp loc : Nat} (hnp : ¬ Priv sp) (hm : some loc ∈ entriesAt h (some sp)) : ¬ Priv loc := by
  simp only [entriesAt] at hm
  cases hu : h[sp]? with
  | none => rw [hu] at hm; cases hm
  | some u =>
    rw [hu] at hm
    cases hse : spineEntries u with
    | none => simp only [Option.bind_some, hse, Option.getD_none, List.not_mem_nil] at hm
    | some ls =>
      simp only [Option.bind_some, hse, Option.getD_some] at hm
      obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.mp hm
      have hlt : sp < h.length := (List.getElem?_eq_some_iff.mp hu).1
      have hnu : NoPriv Priv u := hcl sp hlt hnp u hu
      exact hnu.of_next (a := .cell i) (by simp [next, hse, List.getElem?_eq_getElem hi, hgi])

private theorem noPriv_spineCells {h : Heap} {Priv : Nat → Prop} (hcl : ClosedOut h Priv)
    {u : Val} {loc : Nat} (hu : NoPriv Priv u) (hm : some loc ∈ spineCells h u) : ¬ Priv loc := by
  simp only [spineCells, List.mem_append] at hm
  rcases hm with hm | hm
  · cases hl : (fieldsOf u).lookup arraySpineKey with
    | none => rw [hl] at hm; simp [entriesAt] at hm
    | some sp =>
      rw [hl] at hm
      exact noPriv_entriesAt hcl (noPriv_lookup hu hl) hm
  · cases hd : HeapKnowledge.descriptorSpine u with
    | none => rw [hd] at hm; simp [entriesAt] at hm
    | some sp =>
      rw [hd] at hm
      exact noPriv_entriesAt hcl (hu.of_next (a := .view) hd) hm

/-- Under `ClosedOut` and bounded `HoldersCover`, every location selected by an
`outsideRegion` lies outside `Priv`. -/
theorem outsideRegion_not_priv {h : Heap} {ρ : Env} {width : Nat} {holders : List Nat} {Priv : Nat → Prop}
    (hcl : ClosedOut h Priv) (hhl : ∀ y, y < width → y ∉ holders → NoPriv Priv (ρ y))
    {r : Region} (hout : outsideRegion width holders r = true) {loc : Nat} (hm : r.mem ρ h loc = true) :
    ¬ Priv loc := by
  have rootNoPriv : ∀ x, (x < width && !holders.contains x) = true → NoPriv Priv (ρ x) := fun x hx => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx
    exact hhl x hx.1 (fun hm' => by rw [List.contains_iff_mem.mpr hm'] at hx; cases hx.2)
  cases r with
  | field x k =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem, beq_iff_eq] at hm
    exact noPriv_lookup hnp hm
  | path x p k =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hr] at hm; cases hm
    | some w =>
      rw [hr] at hm
      simp only [beq_iff_eq] at hm
      exact noPriv_lookup (noPriv_readPath hcl hnp hr) hm
  | spine x p =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hr] at hm; cases hm
    | some w =>
      rw [hr] at hm
      simp only [beq_iff_eq] at hm
      exact noPriv_elementsOf (noPriv_readPath hcl hnp hr) hm
  | cells x =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem, List.contains_iff_mem] at hm
    exact noPriv_spineCells hcl hnp hm
  | pathCells x p =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hr] at hm; cases hm
    | some w =>
      rw [hr] at hm
      simp only [List.contains_iff_mem] at hm
      exact noPriv_spineCells hcl (noPriv_readPath hcl hnp hr) hm
  | elemSpines x p =>
    have hnp := rootNoPriv x hout
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ x) p with
    | none => rw [hr] at hm; cases hm
    | some w =>
      rw [hr] at hm
      have hnw : NoPriv Priv w := noPriv_readPath hcl hnp hr
      obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hm
      cases c with
      | none => simp at hce
      | some cl =>
        have hnpc : ¬ Priv cl := noPriv_spineCells hcl hnw hc
        simp only at hce
        cases he : h[cl]? with
        | none => rw [he] at hce; cases hce
        | some e =>
          rw [he] at hce
          simp only [beq_iff_eq] at hce
          have hlt : cl < h.length := (List.getElem?_eq_some_iff.mp he).1
          exact noPriv_lookup (hcl cl hlt hnpc e he) hce
  | fields _ | pathFields _ _ | cls _ | allFields | all | viewBuffer _ _ => simp [outsideRegion] at hout

/-- When every allocated location outside `Priv` keeps its contents from `h` to `h'`,
`FrameSpec.outside width holders` is `Supported`. -/
theorem outside_supported {h h' : Heap} {ρ : Env} {width : Nat} {holders : List Nat} {Priv : Nat → Prop}
    (hcl : ClosedOut h Priv) (hhl : ∀ y, y < width → y ∉ holders → NoPriv Priv (ρ y))
    (hkeep : ∀ loc, loc < h.length → ¬ Priv loc → h'[loc]? = h[loc]?) :
    (FrameSpec.outside width holders).Supported ρ h h' := by
  intro _ T hT e he loc v hmem hv
  have hout := List.all_eq_true.mp hT e he
  have hnp := outsideRegion_not_priv hcl hhl hout hmem
  have hlt : loc < h.length := (List.getElem?_eq_some_iff.mp hv).1
  exact ⟨v, (hkeep loc hlt hnp).trans hv, Change.Holds.refl e.2 h.length v⟩

/-! ## References in source terms below the entry mark -/

/-- Every location reference (other than identities) in a term lies below `m`. -/
def TmRefsBelow (m : Nat) (t : Tm) : Prop :=
  ∀ u ∈ vals allC .all true true t, ∀ l, Leaves allC u l → l < m

/-- A term valid at a world `W` of a well-formed heap `h₀` has `TmRefsBelow h₀.length`. -/
theorem refsOk_tmRefsBelow {n : Nat} {W : WorldT n} {h₀ : Heap} {t : Tm}
    (hok : HeapOk n W h₀) (href : RefsOk W t) : TmRefsBelow h₀.length t := by
  intro u hu l hl
  have hlenW : (entries W).length = h₀.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  exact leaves_lt_of_refsOkN hlenW (vals_refsOkN (RefsOk.refsOkN href) hu) hl

/-- Every free slot of `t` at depth `d` satisfies `p`. -/
def FreeSlotsOk (d : Nat) (p : Nat → Prop) : Tm → Prop
  | .var i => d ≤ i → p (i - d)
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => True
  | .objAt _ .absent _ => True
  | .makeAt .absent _ args => ∀ a ∈ args, FreeSlotsOk d p a
  | .objAt _ (.bound t r pre) _ => FreeSlotsOk d p t ∧ FreeSlotsOk d p r ∧ ∀ a ∈ pre, FreeSlotsOk d p a
  | .makeAt (.bound t r pre) _ args =>
      FreeSlotsOk d p t ∧ FreeSlotsOk d p r ∧ (∀ a ∈ pre, FreeSlotsOk d p a) ∧ (∀ a ∈ args, FreeSlotsOk d p a)
  | .objAt _ (.graph _ _ _ _ caps _ _ _) _ => ∀ a ∈ caps, FreeSlotsOk d p a
  | .makeAt (.graph _ _ _ _ caps _ _ _) _ args =>
      (∀ a ∈ caps, FreeSlotsOk d p a) ∧ (∀ a ∈ args, FreeSlotsOk d p a)
  | .letE a b => FreeSlotsOk d p a ∧ FreeSlotsOk (d + 1) p b
  | .invoke f r args => FreeSlotsOk d p f ∧ FreeSlotsOk d p r ∧ ∀ a ∈ args, FreeSlotsOk d p a
  | .construct f args => FreeSlotsOk d p f ∧ ∀ a ∈ args, FreeSlotsOk d p a
  | .writeAt _ a b | .arith _ a b | .elemAt a b | .indexAt a b | .merge _ a b | .makeKey a b =>
      FreeSlotsOk d p a ∧ FreeSlotsOk d p b
  | .readAt _ a | .test _ a | .lenOf a | .spread a | .throw a => FreeSlotsOk d p a
  | .setElem a b c => FreeSlotsOk d p a ∧ FreeSlotsOk d p b ∧ FreeSlotsOk d p c
  | .arrLit args => ∀ a ∈ args, FreeSlotsOk d p a
  | .ite c a b => FreeSlotsOk d p c ∧ FreeSlotsOk d p a ∧ FreeSlotsOk d p b
  | _ => False

/-- `NoPriv` for an object whose own field locations stay outside `Priv` and
whose code's values all satisfy `NoPriv`. -/
private theorem noPriv_objAt {Priv : Nat → Prop} {fs : List (PropKey × Nat)} {cc : CallCode} {oid : Nat}
    (hnext : ∀ a l, next (.objAt fs cc oid) a = some l → ¬ Priv l)
    (hcode : ∀ x ∈ codeVals allC (.objAt fs cc oid), NoPriv Priv x) :
    NoPriv Priv (.objAt fs cc oid) := by
  intro l ⟨y, hcr, a, hn⟩
  cases hcr with
  | refl => exact hnext a l hn
  | step hx hcr' => exact (hcode _ hx).of_codeReach hcr' l ⟨y, .refl y, a, hn⟩

/-- Instantiating a term whose own constants stay below `m` (`TmRefsBelow m`)
and whose free slots all hold `NoPriv Priv` values produces a term whose every
root in `vals allC .all true true` satisfies `NoPriv Priv`. -/
theorem instantiate_noPriv {Priv : Nat → Prop} {m : Nat} {ρ : Env}
    (hge : ∀ l, Priv l → m ≤ l) :
    ∀ (t : Tm) (d : Nat), TmRefsBelow m t →
      FreeSlotsOk d (fun i => isVal (ρ i) = true ∧ NoPriv Priv (ρ i)) t →
      ∀ x ∈ vals allC .all true true (instantiate d ρ t), NoPriv Priv x := by
  intro t
  induction t using Tm.induct
  case var i =>
    intro d _ hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate] at hx
    split at hx
    · simp [vals] at hx
    · rename_i hlt
      obtain ⟨hv, hno⟩ := hf (Nat.le_of_not_lt hlt)
      exact hno.of_codeReach (vals_codeReach hv hx)
  case objAbsent fs oid =>
    intro d hlt _ x hx
    simp only [instantiate] at hx
    exact NoPriv.of_lt hge (hlt x hx)
  case objBound fs oid t r pre iht ihr ihp =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    have hself : NoPriv Priv (.objAt fs (.bound t r pre) oid) :=
      NoPriv.of_lt hge (hlt _ (by rw [vals_objAt]; exact List.mem_cons_self))
    have hpart : ∀ y ∈ codeVals allC (.objAt fs (.bound t r pre) oid), ∀ l, Leaves allC y l → l < m :=
      fun y hy => hlt y (by rw [vals_objAt]; exact List.mem_cons_of_mem _ hy)
    simp only [codeVals, List.mem_append, valsArgs_eq, List.mem_flatMap] at hpart
    have hcode : ∀ y ∈ codeVals allC (.objAt fs (.bound (instantiate d ρ t) (instantiate d ρ r)
        (instantiateArgs d ρ pre)) oid), NoPriv Priv y := by
      intro y hy
      simp only [codeVals, List.mem_append, valsArgs_eq, List.mem_flatMap, instantiateArgs_eq_map,
        List.mem_map] at hy
      rcases hy with (hy | hy) | ⟨_, ⟨p, hp, rfl⟩, hy⟩
      · exact iht d (fun z hz => hpart z (.inl (.inl hz))) hf.1 y hy
      · exact ihr d (fun z hz => hpart z (.inl (.inr hz))) hf.2.1 y hy
      · exact ihp p hp d (fun z hz => hpart z (.inr ⟨p, hp, hz⟩)) (hf.2.2 p hp) y hy
    simp only [instantiate] at hx
    rw [vals_objAt] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine noPriv_objAt (fun a l hn => ?_) hcode
      rw [objAt_next_eq rfl] at hn
      exact hself.of_next hn
    · exact hcode x hx
  case objGraph fs oid n E K st caps k r comp ihE ihc =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    have hself : NoPriv Priv (.objAt fs (.graph n E K st caps k r comp) oid) :=
      NoPriv.of_lt hge (hlt _ (by rw [vals_objAt]; exact List.mem_cons_self))
    have hpart : ∀ y ∈ codeVals allC (.objAt fs (.graph n E K st caps k r comp) oid), ∀ l, Leaves allC y l → l < m :=
      fun y hy => hlt y (by rw [vals_objAt]; exact List.mem_cons_of_mem _ hy)
    simp only [codeVals, allC, Bool.false_eq_true, ↓reduceIte, List.mem_append, valsArgs_eq,
      List.mem_flatMap] at hpart
    have hcode : ∀ y ∈ codeVals allC (.objAt fs (.graph n E K st (instantiateArgs d ρ caps) k r comp) oid),
        NoPriv Priv y := by
      intro y hy
      simp only [codeVals, allC, Bool.false_eq_true, ↓reduceIte, List.mem_append, valsArgs_eq,
        List.mem_flatMap, instantiateArgs_eq_map, List.mem_map] at hy
      rcases hy with ⟨e, he, hy⟩ | ⟨_, ⟨p, hp, rfl⟩, hy⟩
      · exact NoPriv.of_lt hge (hpart y (.inl ⟨e, he, hy⟩))
      · exact ihc p hp d (fun z hz => hpart z (.inr ⟨p, hp, hz⟩)) (hf p hp) y hy
    simp only [instantiate] at hx
    rw [vals_objAt] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine noPriv_objAt (fun a l hn => ?_) hcode
      rw [objAt_next_eq rfl] at hn
      exact hself.of_next hn
    · exact hcode x hx
  case alloc ns args iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, valsArgs_eq, instantiateArgs_eq_map, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, ⟨a, ha, rfl⟩, hx⟩ := hx
    exact iha a ha d (fun z hz => hlt z (by simp only [vals, valsArgs_eq, List.mem_flatMap]; exact ⟨a, ha, hz⟩))
      (hf a ha) x hx
  case makeBound t r pre ns args iht ihr ihp iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append, valsArgs_eq, instantiateArgs_eq_map, List.mem_flatMap,
      List.mem_map] at hx
    have hlt' : ∀ z, (z ∈ vals allC .all true true t ∨ z ∈ vals allC .all true true r ∨
        (∃ p ∈ pre, z ∈ vals allC .all true true p) ∨ (∃ a ∈ args, z ∈ vals allC .all true true a)) →
        ∀ l, Leaves allC z l → l < m := by
      intro z hz; exact hlt z (by
        simp only [vals, List.mem_append, valsArgs_eq, List.mem_flatMap]
        rcases hz with h | h | h | h
        · exact .inl (.inl (.inl h))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
        · exact .inr h)
    rcases hx with ((hx | hx) | ⟨_, ⟨p, hp, rfl⟩, hx⟩) | ⟨_, ⟨a, ha, rfl⟩, hx⟩
    · exact iht d (fun z hz => hlt' z (.inl hz)) hf.1 x hx
    · exact ihr d (fun z hz => hlt' z (.inr (.inl hz))) hf.2.1 x hx
    · exact ihp p hp d (fun z hz => hlt' z (.inr (.inr (.inl ⟨p, hp, hz⟩)))) (hf.2.2.1 p hp) x hx
    · exact iha a ha d (fun z hz => hlt' z (.inr (.inr (.inr ⟨a, ha, hz⟩)))) (hf.2.2.2 a ha) x hx
  case makeGraph n E K st caps k r comp ns args ihE ihc iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, allC, Bool.not_false, Bool.and_self, ↓reduceIte, List.mem_append, valsArgs_eq,
      instantiateArgs_eq_map, List.mem_flatMap, List.mem_map] at hx
    have hlt' : ∀ z, ((∃ e ∈ E, z ∈ vals allC .all true true e) ∨
        (∃ p ∈ caps, z ∈ vals allC .all true true p) ∨ (∃ a ∈ args, z ∈ vals allC .all true true a)) →
        ∀ l, Leaves allC z l → l < m := by
      intro z hz; exact hlt z (by
        simp only [vals, allC, Bool.not_false, Bool.and_self, ↓reduceIte, List.mem_append, valsArgs_eq, List.mem_flatMap]
        rcases hz with h | h | h
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h)
    rcases hx with (⟨e, he, hx⟩ | ⟨_, ⟨p, hp, rfl⟩, hx⟩) | ⟨_, ⟨a, ha, rfl⟩, hx⟩
    · exact NoPriv.of_lt hge (hlt' x (.inl ⟨e, he, hx⟩))
    · exact ihc p hp d (fun z hz => hlt' z (.inr (.inl ⟨p, hp, hz⟩))) (hf.1 p hp) x hx
    · exact iha a ha d (fun z hz => hlt' z (.inr (.inr ⟨a, ha, hz⟩))) (hf.2 a ha) x hx
  case letE a b iha ihb =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact ihb (d + 1) (fun z hz => hlt z (by simp [vals, hz])) hf.2 x hx
  case invoke f r args ihf ihr iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append, valsArgs_eq, instantiateArgs_eq_map, List.mem_flatMap,
      List.mem_map] at hx
    rcases hx with (hx | hx) | ⟨_, ⟨a, ha, rfl⟩, hx⟩
    · exact ihf d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact ihr d (fun z hz => hlt z (by simp [vals, hz])) hf.2.1 x hx
    · exact iha a ha d (fun z hz => hlt z (by
        simp only [vals, List.mem_append, valsArgs_eq, List.mem_flatMap]; exact .inr ⟨a, ha, hz⟩))
        (hf.2.2 a ha) x hx
  case construct f args ihf iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append, valsArgs_eq, instantiateArgs_eq_map, List.mem_flatMap,
      List.mem_map] at hx
    rcases hx with hx | ⟨_, ⟨a, ha, rfl⟩, hx⟩
    · exact ihf d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact iha a ha d (fun z hz => hlt z (by
        simp only [vals, List.mem_append, valsArgs_eq, List.mem_flatMap]; exact .inr ⟨a, ha, hz⟩))
        (hf.2 a ha) x hx
  case arrLit args iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, valsArgs_eq, instantiateArgs_eq_map, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨_, ⟨a, ha, rfl⟩, hx⟩ := hx
    exact iha a ha d (fun z hz => hlt z (by simp only [vals, valsArgs_eq, List.mem_flatMap]; exact ⟨a, ha, hz⟩))
      (hf a ha) x hx
  case setElem a b c iha ihb ihc =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact ihb d (fun z hz => hlt z (by simp [vals, hz])) hf.2.1 x hx
    · exact ihc d (fun z hz => hlt z (by simp [vals, hz])) hf.2.2 x hx
  case ite c a b ihc iha ihb =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact ihc d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf.2.1 x hx
    · exact ihb d (fun z hz => hlt z (by simp [vals, hz])) hf.2.2 x hx
  case write f a b iha ihb =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact ihb d (fun z hz => hlt z (by simp [vals, hz])) hf.2 x hx
  case arith op a b iha ihb =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact ihb d (fun z hz => hlt z (by simp [vals, hz])) hf.2 x hx
  case elemAt a b iha ihb =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact ihb d (fun z hz => hlt z (by simp [vals, hz])) hf.2 x hx
  case index a b iha ihb =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact ihb d (fun z hz => hlt z (by simp [vals, hz])) hf.2 x hx
  case merge dr a b iha ihb =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact ihb d (fun z hz => hlt z (by simp [vals, hz])) hf.2 x hx
  case makeKey a b iha ihb =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals, List.mem_append] at hx
    rcases hx with hx | hx
    · exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf.1 x hx
    · exact ihb d (fun z hz => hlt z (by simp [vals, hz])) hf.2 x hx
  case read f a iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals] at hx
    exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf x hx
  case test k a iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals] at hx
    exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf x hx
  case lenOf a iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals] at hx
    exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf x hx
  case spread a iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals] at hx
    exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf x hx
  case throw a iha =>
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
    simp only [instantiate, vals] at hx
    exact iha d (fun z hz => hlt z (by simp [vals, hz])) hf x hx
  all_goals
    intro d hlt hf x hx
    simp only [FreeSlotsOk] at hf
  all_goals simp [instantiate, vals] at hx

/-- Restrict `instantiate_noPriv` from `.all true true` to `.empty true false`. -/
theorem instantiate_noPriv_empty {Priv : Nat → Prop} {m : Nat} {ρ : Env}
    (hge : ∀ l, Priv l → m ≤ l)
    {t : Tm} (hlt : TmRefsBelow m t)
    (hf : FreeSlotsOk 0 (fun i => isVal (ρ i) = true ∧ NoPriv Priv (ρ i)) t) :
    ∀ x ∈ vals allC .empty true false (instantiate 0 ρ t), NoPriv Priv x :=
  fun x hx => instantiate_noPriv hge t 0 hlt hf x (vals_all allC _ .empty true false hx)

/-! ## Fresh allocation and field-write lemmas -/

private theorem slots_snd_bounds : ∀ (base : Nat) (ns : List PropKey) (p : PropKey × Nat),
    p ∈ slots base ns → base ≤ p.2 ∧ p.2 < base + ns.length
  | _, [], _, h => by simp [slots] at h
  | base, _ :: ns, p, h => by
    simp only [slots, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨Nat.le_refl _, by simp⟩
    · have ⟨h1, h2⟩ := slots_snd_bounds (base + 1) ns p h
      exact ⟨by omega, by simp; omega⟩

/-- Evaluating `.makeAt .absent ns args` to a value allocates every field
location of the result in `[h.length, h'.length)`. -/
theorem steps_makeAt_fresh_all : ∀ {k : Nat} {h h' : Heap} {ns : List PropKey} {args : List Tm} {v : Val},
    Steps k h (.makeAt .absent ns args) h' v → isVal v = true →
    ∀ fk loc, (fk, loc) ∈ fieldsOf v → h.length ≤ loc ∧ loc < h'.length := by
  intro k
  induction k with
  | zero =>
    intro h h' ns args v hst hv
    cases hst; simp [isVal] at hv
  | succ k ih =>
    intro h h' ns args v hst hv
    cases hst with
    | next hs hrest =>
      have hlen := Footprints.step_length_le hs
      cases hs with
      | makeArg _ _ hs' =>
        intro fk loc hloc
        have ⟨h1, h2⟩ := ih hrest hv fk loc hloc
        exact ⟨Nat.le_trans hlen h1, h2⟩
      | makeFields _ hne =>
        have hv0 : isVal (.objAt (slots h.length ns) .absent (h.length + args.length)) = true := rfl
        cases hrest with
        | refl =>
          intro fk loc hloc
          simp only [fieldsOf] at hloc
          have ⟨h1, h2⟩ := slots_snd_bounds h.length ns (fk, loc) hloc
          exact ⟨h1, by simp; omega⟩
        | next hs2 _ => exact absurd hs2 (value_no_step hv0)

theorem steps_makeAt_fresh : ∀ {k : Nat} {h h' : Heap} {ns : List PropKey} {args : List Tm} {v : Val},
    Steps k h (.makeAt .absent ns args) h' v → isVal v = true →
    ∀ loc ∈ fieldLocs v, h.length ≤ loc ∧ loc < h'.length := by
  intro k h h' ns args v hst hv loc hloc
  simp only [fieldLocs, List.mem_map, List.mem_filter] at hloc
  obtain ⟨⟨fk, l⟩, ⟨hm, _⟩, rfl⟩ := hloc
  exact steps_makeAt_fresh_all hst hv fk l hm

/-- Evaluating `.arrLit args` to a value produces `.arr ls` whose every cell
location lies in `[h.length, h'.length)`. -/
theorem steps_arrLit_fresh : ∀ {k : Nat} {h h' : Heap} {args : List Tm} {v : Val},
    Steps k h (.arrLit args) h' v → isVal v = true →
    ∃ ls, v = .arr ls ∧ ∀ loc, some loc ∈ ls → h.length ≤ loc ∧ loc < h'.length := by
  intro k
  induction k with
  | zero =>
    intro h h' args v hst hv
    cases hst; simp [isVal] at hv
  | succ k ih =>
    intro h h' args v hst hv
    cases hst with
    | next hs hrest =>
      have hlen := Footprints.step_length_le hs
      cases hs with
      | arrArg _ _ hs' =>
        obtain ⟨ls, rfl, hls⟩ := ih hrest hv
        exact ⟨ls, rfl, fun loc hl => ⟨Nat.le_trans hlen (hls loc hl).1, (hls loc hl).2⟩⟩
      | arrSpread _ _ _ =>
        obtain ⟨ls, rfl, hls⟩ := ih hrest hv
        exact ⟨ls, rfl, fun loc hl => ⟨Nat.le_trans hlen (hls loc hl).1, (hls loc hl).2⟩⟩
      | arrAlloc _ _ =>
        cases hrest with
        | refl =>
          refine ⟨elemSlots h.length args.length, rfl, fun loc hl => ?_⟩
          simp only [elemSlots, List.mem_map, Option.some.injEq, List.mem_range] at hl
          obtain ⟨j, hj, rfl⟩ := hl
          exact ⟨by omega, by simp; omega⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal (.arr _) = true))
      | arrAllocThrow _ _ =>
        cases hrest with
        | refl => simp [isVal] at hv
        | next hs2 _ => exact absurd hs2 (raises_no_step (Raises.throwV (by rfl) (by rfl)))

/-- Evaluating `.makeAt .absent [arraySpineKey, protoField] [sval, pval]` where
`sval = .arr ls` and `pval` is a value allocates the object fields in
`[h.length, h'.length)`, sets `elementsOf v = some h.length`, and gives
`spineCells h' v = ls`. -/
theorem steps_makeArrObj_fresh {k : Nat} {h h' : Heap} {ls : List (Option Nat)} {pval : Tm} {v : Val}
    (hpval : isVal pval = true) (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, pval]) h' v) :
    (∀ loc ∈ fieldLocs v, h.length ≤ loc ∧ loc < h'.length) ∧
    (∀ loc, HeapKnowledge.elementsOf v = some loc → h.length ≤ loc ∧ loc < h'.length) ∧
    (∀ loc, some loc ∈ spineCells h' v → some loc ∈ ls) := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
      cases idx with
      | zero =>
        simp at ha; subst ha
        exact absurd hs' (value_no_step (by rfl : isVal (.arr ls) = true))
      | succ j =>
        cases j with
        | zero =>
          simp at ha; subst ha
          exact absurd hs' (value_no_step hpval)
        | succ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length [arraySpineKey, CallArguments.protoField]) .absent (h.length + 2)) = true := rfl
      cases hrest with
      | refl =>
        refine ⟨?_, ?_, ?_⟩
        · intro loc hloc
          simp only [fieldLocs, fieldsOf, slots, List.mem_map, List.mem_filter] at hloc
          obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hloc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨Nat.le_refl _, by simp⟩
          · exact ⟨by omega, by simp⟩
        · intro loc hloc
          simp only [HeapKnowledge.elementsOf, slots, List.lookup, beq_self_eq_true, Option.some.injEq] at hloc
          subst hloc
          exact ⟨Nat.le_refl _, by simp⟩
        · intro loc hloc
          simp only [spineCells, fieldsOf, slots, List.lookup, beq_self_eq_true,
            HeapKnowledge.descriptorSpine, entriesAt, List.append_nil] at hloc
          have hget : (h ++ [.arr ls, pval] ++ [.nul])[h.length]? = some (.arr ls) := by
            rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
            simp
          rw [hget] at hloc
          simpa [spineEntries] using hloc
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Evaluating `.merge d a b` to a value allocates every field location of `v`
in `[h.length, h'.length)`. -/
theorem steps_merge_fresh : ∀ {k : Nat} {h h' : Heap} {d : List PropKey} {a b : Tm} {v : Val},
    Steps k h (.merge d a b) h' v → isVal v = true →
    ∀ loc ∈ fieldLocs v, h.length ≤ loc ∧ loc < h'.length := by
  intro k
  induction k with
  | zero =>
    intro h h' d a b v hst hv
    cases hst; simp [isVal] at hv
  | succ k ih =>
    intro h h' d a b v hst hv
    cases hst with
    | next hs hrest =>
      have hlen := Footprints.step_length_le hs
      cases hs with
      | mergeC1 _ =>
        intro loc hloc
        have ⟨h1, h2⟩ := ih hrest hv loc hloc
        exact ⟨Nat.le_trans hlen h1, h2⟩
      | mergeC2 _ _ =>
        intro loc hloc
        have ⟨h1, h2⟩ := ih hrest hv loc hloc
        exact ⟨Nat.le_trans hlen h1, h2⟩
      | mergeV _ _ _ =>
        intro loc hloc
        have ⟨h1, h2⟩ := steps_makeAt_fresh hrest hv loc hloc
        exact ⟨Nat.le_trans hlen h1, h2⟩

/-- Evaluating `.makeKey a b` to a value allocates every field location of `v`
in `[h.length, h'.length)`. -/
theorem steps_makeKey_fresh : ∀ {k : Nat} {h h' : Heap} {a b : Tm} {v : Val},
    Steps k h (.makeKey a b) h' v → isVal v = true →
    ∀ loc ∈ fieldLocs v, h.length ≤ loc ∧ loc < h'.length := by
  intro k
  induction k with
  | zero =>
    intro h h' a b v hst hv
    cases hst; simp [isVal] at hv
  | succ k ih =>
    intro h h' a b v hst hv
    cases hst with
    | next hs hrest =>
      have hlen := Footprints.step_length_le hs
      cases hs with
      | makeKeyC1 _ =>
        intro loc hloc
        have ⟨h1, h2⟩ := ih hrest hv loc hloc
        exact ⟨Nat.le_trans hlen h1, h2⟩
      | makeKeyC2 _ _ =>
        intro loc hloc
        have ⟨h1, h2⟩ := ih hrest hv loc hloc
        exact ⟨Nat.le_trans hlen h1, h2⟩
      | makeKeyV _ _ =>
        intro loc hloc
        have ⟨h1, h2⟩ := steps_makeAt_fresh hrest hv loc hloc
        exact ⟨Nat.le_trans hlen h1, h2⟩

/-- Evaluating `.writeAt f lhs rhs` where `lhs` and `rhs` are values: if
`f ≠ arraySpineKey` and either `NoPriv Priv rhs` or `∀ loc ∈ fieldLocs lhs, Priv loc`,
then `h'.length = h.length`, `ClosedOut h' Priv` holds, and every valid object's
`spineCells` is unchanged (`SlotRole` separates non-spine keys from spines). -/
theorem steps_writeAt_val_confined {n k : Nat} {W : WorldT n} {h h' : Heap} {f : PropKey} {lhs rhs v : Val}
    {Priv : Nat → Prop} (hlhs : isVal lhs = true) (hrhs : isVal rhs = true) (hv : isVal v = true)
    (hf : f ≠ arraySpineKey) (hrefL : RefsOk W lhs)
    (hclosed : ClosedOut h Priv)
    (hcond : NoPriv Priv rhs ∨ ∀ loc ∈ fieldLocs lhs, Priv loc)
    (hst : Steps k h (.writeAt f lhs rhs) h' v) :
    h'.length = h.length ∧
    ClosedOut h' Priv ∧
    (∀ loc, (∀ x_loc ∈ fieldLocs lhs, loc ≠ x_loc) → h'[loc]? = h[loc]?) ∧
    (∀ obj, RefsOk W obj → spineCells h' obj = spineCells h obj) := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | writeC1 hs' => exact absurd hs' (value_no_step hlhs)
    | writeC2 _ hs' => exact absurd hs' (value_no_step hrhs)
    | @writeField oid _ fs cc loc _ _ _ hlu hlt =>
      cases hrest with
      | refl =>
        have hloc_fld : loc ∈ fieldLocs (.objAt fs cc oid) := by
          simp only [fieldLocs, fieldsOf, List.mem_map, List.mem_filter, bne_iff_ne]
          exact ⟨(f, loc), ⟨lookup_mem_pair hlu, hf⟩, rfl⟩
        have hloc_role : SlotRole f (roleAt W loc) :=
          hrefL _ (TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) (lookup_mem_pair hlu))
        have hne_spine : ∀ {s : Nat} {sf o}, roleAt W s = some (.owned o (.spine sf)) → s ≠ loc := by
          intro s sf o hrs heq
          subst heq
          rw [hrs] at hloc_role
          cases sf <;> simp only [SlotRole, Role.owned] at hloc_role
          exact hf hloc_role
        refine ⟨by simp, ?_, ?_, ?_⟩
        · intro m hm hnp u hu
          by_cases hml : m = loc
          · subst hml
            rw [List.getElem?_set_self'] at hu
            cases hh : h[m]? with
            | none => rw [hh] at hu; cases hu
            | some _ =>
              rw [hh] at hu; simp at hu; subst hu
              rcases hcond with hno | hown
              · exact hno
              · exact absurd (hown m hloc_fld) hnp
          · rw [List.getElem?_set_ne (Ne.symm hml)] at hu
            exact hclosed m (by simp at hm; omega) hnp u hu
        · intro m hm
          exact List.getElem?_set_ne (Ne.symm (hm loc hloc_fld))
        · intro obj hobj
          unfold spineCells
          congr 1
          · cases ho : (fieldsOf obj).lookup arraySpineKey with
            | none => rfl
            | some s =>
              have hs_ne : s ≠ loc := by
                cases obj with
                | objAt fs' cc' oid' =>
                  simp only [fieldsOf] at ho
                  have hsr : SlotRole arraySpineKey (roleAt W s) :=
                    hobj _ (TolerantFrames.Reach.slot_mem_refs (c := cc') (i := oid') (lookup_mem_pair ho))
                  cases hrole : roleAt W s with
                  | none => rw [hrole] at hsr; exact hsr.elim
                  | some r =>
                    cases r with
                    | mk b o =>
                      cases b with
                      | spine sf => exact hne_spine hrole
                      | field _ => rw [hrole] at hsr; exact (hsr.2 rfl).elim
                      | cell _ => rw [hrole] at hsr; exact (hsr.2 rfl).elim
                      | elem | identity => rw [hrole] at hsr; exact hsr.elim
                | _ => simp [fieldsOf] at ho
              simp [entriesAt, List.getElem?_set_ne (Ne.symm hs_ne)]
          · cases hd : HeapKnowledge.descriptorSpine obj with
            | none => rfl
            | some s =>
              have hs_ne : s ≠ loc := by
                cases obj with
                | objAt fs' cc' oid' =>
                  cases cc' with
                  | view s' fmt len =>
                    simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd
                    subst hd
                    have hsr := hobj _ (by simp [refs] :
                      Ref.view s' fmt len (fs'.lookup arraySpineKey).isNone ∈ refs (.objAt fs' (.view s' fmt len) oid'))
                    obtain ⟨buf, ov, hov⟩ := hsr.2
                    exact hne_spine hov
                  | _ => simp [HeapKnowledge.descriptorSpine] at hd
                | _ => simp [HeapKnowledge.descriptorSpine] at hd
              simp [entriesAt, List.getElem?_set_ne (Ne.symm hs_ne)]
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))


/-- Splitting a `Steps` run of `.letE a b` that ends at a value into the run of
`a` to a value `u` and the run of `subst 0 u b` to `v`. -/
private theorem steps_letE_split {k : Nat} {h h' : Heap} {a b v : Tm}
    (hv : isVal v = true) (hst : Steps k h (.letE a b) h' v) :
    ∃ k₁ k₂ h₁ u, isVal u = true ∧ Steps k₁ h a h₁ u ∧ Steps k₂ h₁ (subst 0 u b) h' v := by
  induction k generalizing h a with
  | zero =>
    cases hst
    simp [isVal] at hv
  | succ k ih =>
    cases hst with
    | next hs hr =>
      cases hs with
      | letC hs₁ =>
        obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := ih hr
        exact ⟨k₁ + 1, k₂, h₁, u, hu, .next hs₁ h1, h2⟩
      | letV hu =>
        exact ⟨0, k, h, a, hu, .refl, hr⟩

/-- Evaluating `.letE (.arrLit args) (.makeAt .absent [arraySpineKey, proto] [.var 0, pval])`
allocates the spine, its cells, and the wrapper object's own fields all at or
above `h.length`. -/
theorem steps_letArrObj_fresh_all {k : Nat} {h h' : Heap} {args : List Tm} {pval : Tm} {v : Val}
    (hv : isVal v = true)
    (hst : Steps k h (.letE (.arrLit args)
      (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, pval])) h' v) :
    ∀ fk loc, (fk, loc) ∈ fieldsOf v → h.length ≤ loc ∧ loc < h'.length := by
  obtain ⟨k₁, k₂, h₁, u, _, h1, h2⟩ := steps_letE_split hv hst
  have hlen1 : h.length ≤ h₁.length := by
    have key : ∀ {j a b t₁ t₂}, Steps j a t₁ b t₂ → a.length ≤ b.length := by
      intro j a b t₁ t₂ hr
      induction hr with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key h1
  simp only [subst, substArgs] at h2
  intro fk loc hm
  have ⟨hlo, hhi⟩ := steps_makeAt_fresh_all h2 hv fk loc hm
  exact ⟨Nat.le_trans hlen1 hlo, hhi⟩

theorem steps_letArrObj_fresh {k : Nat} {h h' : Heap} {args : List Tm} {pval : Tm} {v : Val}
    (hpval : isVal pval = true) (hscp : Scoped 0 pval) (hv : isVal v = true)
    (hst : Steps k h (.letE (.arrLit args)
      (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, pval])) h' v) :
    (∀ loc ∈ fieldLocs v, h.length ≤ loc ∧ loc < h'.length) ∧
    (∀ loc, HeapKnowledge.elementsOf v = some loc → h.length ≤ loc ∧ loc < h'.length) ∧
    (∀ loc, some loc ∈ spineCells h' v → h.length ≤ loc ∧ loc < h'.length) := by
  obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split hv hst
  obtain ⟨ls, rfl, hls⟩ := steps_arrLit_fresh h1 hu
  have hlen1 : h.length ≤ h₁.length := by
    have key : ∀ {j a b t₁ t₂}, Steps j a t₁ b t₂ → a.length ≤ b.length := by
      intro j a b t₁ t₂ hr
      induction hr with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key h1
  have hlen2 : h₁.length ≤ h'.length := by
    have key : ∀ {j a b t₁ t₂}, Steps j a t₁ b t₂ → a.length ≤ b.length := by
      intro j a b t₁ t₂ hr
      induction hr with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key h2
  simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
    subst_above hscp (Nat.zero_le 0)] at h2
  obtain ⟨hff, hfe, hfc⟩ := steps_makeArrObj_fresh hpval hv h2
  refine ⟨fun loc hl => ⟨Nat.le_trans hlen1 (hff loc hl).1, (hff loc hl).2⟩,
    fun loc hl => ⟨Nat.le_trans hlen1 (hfe loc hl).1, (hfe loc hl).2⟩,
    fun loc hl => ?_⟩
  have hmem := hfc loc hl
  exact ⟨(hls loc hmem).1, Nat.lt_of_lt_of_le (hls loc hmem).2 hlen2⟩

end Verification.Confinement
