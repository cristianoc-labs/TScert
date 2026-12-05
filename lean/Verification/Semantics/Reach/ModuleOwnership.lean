module

public import Verification.Semantics.Reach.Confinement
public import Verification.Semantics.Footprints.Footprints
public import Verification.Semantics.Exits.EffectSpec

@[expose] public section

/-! # World-tagged module ownership and calculus confinement theorems

Locations carry a fixed ownership tag `Role.owner : ComponentTag` (`none` for
public locations, `some o` for locations confined to module `o`).

- `DirectNoConfined W v`: every direct heap reference of `v` (its own fields,
  its typed-array descriptor spine, and its spine entries — excluding closure
  captures `codeVals`) is allocated in `W` with `owner = none`.
- `OwnConfined o W v`: every direct heap reference of `v` is allocated in `W`
  with `owner = some o`.
- `OwnConfinedArr o W h v`: `OwnConfined o W v` and every element cell listed
  by `v`'s spines in `h` is allocated in `W` with `owner = some o`.
- `ConfinedClosed W h`: every allocated public location (`isConfined W m = false`)
  in `h` holds a value satisfying `DirectNoConfined W`.
- `PreservesConfined U h r args V h' ret`: conditional confinement preservation
  across a call (`ConfinedClosed U h → DirectNoConfined U r → (∀ a ∈ args, DirectNoConfined U a) → ConfinedClosed V h' ∧ DirectNoConfined V ret`).

Both `DirectNoConfined` and `OwnConfined o` are unconditionally monotone under
`WExt` and invariant under `trunc`, hence admissible as world contracts
(`CtrAdm`). From `ConfinedClosed W h`, every root-anchored `Footprints.Region`
and every data-reach path (`AccPath` / `DataReaches`) rooted at a
`DirectNoConfined` value is strictly disjoint from `isConfined W` and from
every `ownedBy (some o) W` (`confined_region_disjoint`, `confined_reach_disjoint`).
World extensions preserve ownership of existing locations (`ownedBy_freshGrowth`),
yielding the calculus counterparts of `Model.lean`'s `Anchored` and `ConfinedRule`
(`confined_anchored`, `confined_rule`). -/
namespace Verification.ModuleOwnership

open Verification Footprints Confinement
open Verification.TolerantFrames.Reach

/-! ## Ownership predicates on values and heaps -/

/-- Every direct heap reference of `v` (own fields, typed-array descriptor
spine, and spine entries — excluding closure captures `codeVals`) is allocated
in `W` with `owner = none`. -/
def DirectNoConfined {k : Nat} (W : WorldT k) (v : Val) : Prop :=
  (∀ key l, (key, l) ∈ fieldsOf v → ∃ r, roleAt W l = some r ∧ r.owner = none) ∧
  (∀ s, HeapKnowledge.descriptorSpine v = some s → ∃ r, roleAt W s = some r ∧ r.owner = none) ∧
  (∀ ls l, spineEntries v = some ls → some l ∈ ls → ∃ r, roleAt W l = some r ∧ r.owner = none)

/-- Every direct heap reference of `v` is allocated in `W` with `owner = some o`. -/
def OwnConfined {k : Nat} (o : Nat) (W : WorldT k) (v : Val) : Prop :=
  (∀ key l, (key, l) ∈ fieldsOf v → ∃ r, roleAt W l = some r ∧ r.owner = some o) ∧
  (∀ s, HeapKnowledge.descriptorSpine v = some s → ∃ r, roleAt W s = some r ∧ r.owner = some o) ∧
  (∀ ls l, spineEntries v = some ls → some l ∈ ls → ∃ r, roleAt W l = some r ∧ r.owner = some o)

/-- A confined array or typed array: `OwnConfined o W v`, and every element
cell listed by `v`'s spines in `h` is allocated in `W` with `owner = some o`. -/
def OwnConfinedArr {k : Nat} (o : Nat) (W : WorldT k) (h : Heap) (v : Val) : Prop :=
  OwnConfined o W v ∧
  ∀ l, some l ∈ spineCells h v → ∃ r, roleAt W l = some r ∧ r.owner = some o

/-- Boundary closure of module-confined locations in `W`: every allocated
public location (`isConfined W m = false`) holds a `DirectNoConfined W` value. -/
def ConfinedClosed {k : Nat} (W : WorldT k) (h : Heap) : Prop :=
  ∀ m, m < h.length → isConfined W m = false → ∀ v, h[m]? = some v → DirectNoConfined W v

/-- Conditional confinement preservation across a call from `(U, h)` with
receiver `r` and actuals `args` to exit `(V, h')` with value `ret`. -/
def PreservesConfined {j m : Nat} (U : WorldT j) (h : Heap) (r : Tm) (args : List Tm)
    (V : WorldT m) (h' : Heap) (ret : Val) : Prop :=
  ConfinedClosed U h → DirectNoConfined U r → (∀ a ∈ args, DirectNoConfined U a) →
    ConfinedClosed V h' ∧ DirectNoConfined V ret

/-! ## Monotonicity, truncation, and contract admissibility -/

theorem DirectNoConfined.mono {k : Nat} {W W' : WorldT k} (hx : WExt W W') {v : Val}
    (hv : DirectNoConfined W v) : DirectNoConfined W' v :=
  ⟨fun key l h => let ⟨r, hr, ho⟩ := hv.1 key l h; ⟨r, WExt_roleAt hx hr, ho⟩,
   fun s h => let ⟨r, hr, ho⟩ := hv.2.1 s h; ⟨r, WExt_roleAt hx hr, ho⟩,
   fun ls l hse hm => let ⟨r, hr, ho⟩ := hv.2.2 ls l hse hm; ⟨r, WExt_roleAt hx hr, ho⟩⟩

theorem DirectNoConfined.trunc {k m : Nat} (hle : m ≤ k) {W : WorldT k} {v : Val} :
    DirectNoConfined (Verification.trunc m hle W) v ↔ DirectNoConfined W v := by
  simp only [DirectNoConfined, roleAt_trunc]

theorem DirectNoConfined.of_inert {k : Nat} {W : WorldT k} {v : Val} (hi : Inert allC v) :
    DirectNoConfined W v := by
  refine ⟨fun key l h => ?_, fun s h => ?_, fun ls l hse hm => ?_⟩
  · cases v <;> simp [fieldsOf] at h
    rename_i fs c oid
    cases fs with
    | nil => cases h
    | cons p ps =>
      have hhead := hi.1 (.key p.1)
      simp [next, fieldsOf, List.lookup] at hhead
  · have h0 := hi.1 .view
    simp only [next] at h0
    rw [h] at h0; cases h0
  · obtain ⟨i, hi'⟩ := List.getElem?_of_mem hm
    have h0 := hi.1 (.cell i)
    simp only [next, hse, hi'] at h0
    cases h0

theorem DirectNoConfined.of_undef {k : Nat} {W : WorldT k} : DirectNoConfined W .undef :=
  ⟨fun _ _ h => by simp [fieldsOf] at h,
   fun _ h => by simp [HeapKnowledge.descriptorSpine] at h,
   fun _ _ h => by simp [spineEntries] at h⟩

theorem DirectNoConfined.of_nul {k : Nat} {W : WorldT k} : DirectNoConfined W .nul :=
  ⟨fun _ _ h => by simp [fieldsOf] at h,
   fun _ h => by simp [HeapKnowledge.descriptorSpine] at h,
   fun _ _ h => by simp [spineEntries] at h⟩

theorem DirectNoConfined.of_next {k : Nat} {W : WorldT k} {v : Val} (hv : DirectNoConfined W v)
    {a : Label} {l : Nat} (hn : next v a = some l) :
    ∃ r, roleAt W l = some r ∧ r.owner = none := by
  cases a with
  | code => cases hn
  | key key =>
    simp only [next] at hn
    exact hv.1 key l (lookup_mem_pair hn)
  | view =>
    simp only [next] at hn
    exact hv.2.1 l hn
  | cell i =>
    simp only [next] at hn
    cases hse : spineEntries v with
    | none => rw [hse] at hn; cases hn
    | some ls =>
      simp only [hse] at hn
      cases hi : ls[i]? with
      | none => rw [hi] at hn; cases hn
      | some o =>
        simp only [hi, Option.join_some] at hn
        cases o with
        | none => cases hn
        | some l' =>
          cases hn
          exact hv.2.2 ls l hse (List.mem_of_getElem? hi)

theorem DirectNoConfined.not_isConfined {k : Nat} {W : WorldT k} {v : Val}
    (hv : DirectNoConfined W v) {a : Label} {l : Nat} (hn : next v a = some l) :
    isConfined W l = false := by
  obtain ⟨r, hr, ho⟩ := hv.of_next hn
  simp [isConfined, hr, ho]

theorem OwnConfined.mono {k : Nat} {o : Nat} {W W' : WorldT k} (hx : WExt W W') {v : Val}
    (hv : OwnConfined o W v) : OwnConfined o W' v :=
  ⟨fun key l h => let ⟨r, hr, ho⟩ := hv.1 key l h; ⟨r, WExt_roleAt hx hr, ho⟩,
   fun s h => let ⟨r, hr, ho⟩ := hv.2.1 s h; ⟨r, WExt_roleAt hx hr, ho⟩,
   fun ls l hse hm => let ⟨r, hr, ho⟩ := hv.2.2 ls l hse hm; ⟨r, WExt_roleAt hx hr, ho⟩⟩

theorem OwnConfined.trunc {k m : Nat} (hle : m ≤ k) {o : Nat} {W : WorldT k} {v : Val} :
    OwnConfined o (Verification.trunc m hle W) v ↔ OwnConfined o W v := by
  simp only [OwnConfined, roleAt_trunc]

theorem OwnConfined.of_undef {k : Nat} {o : Nat} {W : WorldT k} : OwnConfined o W .undef :=
  ⟨fun _ _ h => by simp [fieldsOf] at h,
   fun _ h => by simp [HeapKnowledge.descriptorSpine] at h,
   fun _ _ h => by simp [spineEntries] at h⟩

theorem OwnConfined.of_nul {k : Nat} {o : Nat} {W : WorldT k} : OwnConfined o W .nul :=
  ⟨fun _ _ h => by simp [fieldsOf] at h,
   fun _ h => by simp [HeapKnowledge.descriptorSpine] at h,
   fun _ _ h => by simp [spineEntries] at h⟩

/-- `DirectNoConfined` as a world-indexed value family is admissible (`Adm`). -/
theorem DirectNoConfined_adm : Adm (fun _ W v => DirectNoConfined W v) where
  down n _ _ h := (DirectNoConfined.trunc (Nat.le_succ n)).mpr h
  mono _ _ _ hx _ h := h.mono hx

/-- `OwnConfined o` as a world-indexed value family is admissible (`Adm`). -/
theorem OwnConfined_adm (o : Nat) : Adm (fun _ W v => OwnConfined o W v) where
  down n _ _ h := (OwnConfined.trunc (Nat.le_succ n)).mpr h
  mono _ _ _ hx _ h := h.mono hx

/-- `DirectNoConfined` intersected with any admissible value-only contract is `CtrAdm`. -/
theorem DirectNoConfined_ctrAdm {k : Nat} {c : Ctr k} (hc : CtrAdm c) :
    CtrAdm (fun i hi W v => c i hi W v ∧ DirectNoConfined W v) :=
  ⟨fun i hi W W' hx v ⟨h1, h2⟩ => ⟨hc.1 i hi W W' hx v h1, h2.mono hx⟩,
   fun i hi W v ⟨h1, _⟩ => hc.2 i hi W v h1⟩

/-- `OwnConfined o` intersected with any admissible value-only contract is `CtrAdm`. -/
theorem OwnConfined_ctrAdm {k : Nat} (o : Nat) {c : Ctr k} (hc : CtrAdm c) :
    CtrAdm (fun i hi W v => c i hi W v ∧ OwnConfined o W v) :=
  ⟨fun i hi W W' hx v ⟨h1, h2⟩ => ⟨hc.1 i hi W W' hx v h1, h2.mono hx⟩,
   fun i hi W v ⟨h1, _⟩ => hc.2 i hi W v h1⟩

/-! ## Data reachability and declared-reach paths (`AccPath`) -/

/-- One declared-reach access step: a named property or any element cell of an
array/typed-array spine. -/
inductive AccStep where
  | field (k : PropKey)
  | elems
  deriving Repr, DecidableEq, BEq, Hashable

/-- A declared-reach path from a root value (`Acc(T)`). -/
abbrev AccPath := List AccStep

/-- Locations directly selected by one `AccStep` from value `v` in heap `h`. -/
def AccStep.locs (h : Heap) (v : Val) : AccStep → List Nat
  | .field k => match (fieldsOf v).lookup k with | some l => [l] | none => []
  | .elems =>
    (match HeapKnowledge.elementsOf v with | some s => [s] | none => []) ++
    (spineCells h v).filterMap id

/-- Whether location `l` is reached by following path `p` from value `v` in `h`:
the final step selects `l`, and each preceding step dereferences `h[l₀]` to
continue. -/
def AccPath.reaches (h : Heap) : Val → AccPath → Nat → Prop
  | _, [], _ => False
  | v, [st], l => l ∈ st.locs h v
  | v, st :: st' :: rest, l =>
    ∃ l₀ u, l₀ ∈ st.locs h v ∧ h[l₀]? = some u ∧ AccPath.reaches h u (st' :: rest) l

/-- Whether any path in `ps` reaches `l` from `v` in `h`. -/
def AccPath.reachesAny (h : Heap) (v : Val) (ps : List AccPath) (l : Nat) : Prop :=
  ∃ p ∈ ps, AccPath.reaches h v p l

/-- Pure heap-data path following (no `codeVals` transitions). -/
def DataFollows (h : Heap) : Val → List Label → Nat → Prop
  | _, [], _ => False
  | v, [a], l => next v a = some l
  | v, a :: b :: π, l => ∃ l₀ u, next v a = some l₀ ∧ h[l₀]? = some u ∧ DataFollows h u (b :: π) l

/-- Pure heap-data reachability from `v` to location `l` through `h`. -/
def DataReaches (h : Heap) (v : Val) (l : Nat) : Prop :=
  ∃ π, DataFollows h v π l

/-! ## Disjointness of confined module locations from external roots -/

theorem ConfinedClosed.readPath_direct {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) :
    ∀ {p : List String} {v v' : Val}, DirectNoConfined W v →
      HeapKnowledge.readPath h v p = some v' → DirectNoConfined W v'
  | [], _, _, hv, hr => by simp [HeapKnowledge.readPath] at hr; subst hr; exact hv
  | f :: p, v, v', hv, hr => by
    cases v with
    | objAt fs c oid =>
      simp only [HeapKnowledge.readPath] at hr
      cases hlk : fs.lookup (.str f) with
      | none => simp only [hlk] at hr; cases hr
      | some l =>
        simp only [hlk] at hr
        cases hu : h[l]? with
        | none => simp only [hu] at hr; cases hr
        | some u =>
          simp only [hu] at hr
          have hnc : isConfined W l = false :=
            hv.not_isConfined (a := .key (.str f)) (by simpa [next, fieldsOf] using hlk)
          have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hu).1
          exact hc.readPath_direct (hc l hlt hnc u hu) hr
    | _ => simp [HeapKnowledge.readPath] at hr

theorem ConfinedClosed.spineCells_public {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {v : Val} (hv : DirectNoConfined W v)
    {l : Nat} (hm : some l ∈ spineCells h v) :
    ∃ r, roleAt W l = some r ∧ r.owner = none := by
  have from_sp : ∀ {s : Nat}, (∃ r, roleAt W s = some r ∧ r.owner = none) →
      some l ∈ entriesAt h (some s) → ∃ r, roleAt W l = some r ∧ r.owner = none := by
    intro s ⟨rs, hrs, hos⟩ he
    simp only [entriesAt] at he
    cases hs : h[s]? with
    | none => rw [hs] at he; simp at he
    | some sv =>
      rw [hs] at he
      cases hse : spineEntries sv with
      | none => simp [hse] at he
      | some ls =>
        simp only [hse, Option.bind_some, Option.getD_some] at he
        have hlt : s < h.length := (List.getElem?_eq_some_iff.mp hs).1
        have hnc : isConfined W s = false := by simp [isConfined, hrs, hos]
        exact (hc s hlt hnc sv hs).2.2 ls l hse he
  simp only [spineCells, List.mem_append] at hm
  rcases hm with hm | hm
  · cases hlk : (fieldsOf v).lookup arraySpineKey with
    | none => rw [hlk] at hm; simp [entriesAt] at hm
    | some s =>
      rw [hlk] at hm
      exact from_sp (hv.1 arraySpineKey s (lookup_mem_pair hlk)) hm
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => rw [hd] at hm; simp [entriesAt] at hm
    | some s =>
      rw [hd] at hm
      exact from_sp (hv.2.1 s hd) hm

theorem DirectNoConfined.elementsOf_public {k : Nat} {W : WorldT k} {v : Val}
    (hv : DirectNoConfined W v) {l : Nat} (hm : HeapKnowledge.elementsOf v = some l) :
    ∃ r, roleAt W l = some r ∧ r.owner = none := by
  cases v with
  | objAt fs c oid =>
    simp only [HeapKnowledge.elementsOf] at hm
    cases hlk : fs.lookup arraySpineKey with
    | some s =>
      rw [hlk] at hm; cases hm
      exact hv.1 arraySpineKey l (by simpa [fieldsOf] using lookup_mem_pair hlk)
    | none =>
      rw [hlk] at hm
      cases c with
      | view s f n =>
        cases hm
        exact hv.2.1 l rfl
      | _ => simp at hm
  | _ => simp [HeapKnowledge.elementsOf] at hm

/-- The root slot of a concrete `Footprints.Region`, where it is rooted at one
(every region except `cls` and `all`). -/
def rootOf : Region → Option Nat
  | .field x _ | .fields x | .cells x | .path x _ _ | .pathFields x _ | .pathCells x _
  | .spine x _ | .elemSpines x _ => some x
  | .viewBuffer _ _ | .cls _ | .all | .allFields => none

/-- **Calculus disjointness for concrete regions** (counterpart of
`Model.lean`'s `closedOut_region_disjoint`): in a `ConfinedClosed` heap, every
location selected by a concrete `Footprints.Region` rooted at a
`DirectNoConfined` value is public (`isConfined W l = false`, hence
`ownedBy (some o) W l = false`). Requires no `ObjNoDup` side condition. -/
theorem confined_region_disjoint {k : Nat} {W : WorldT k} {h : Heap} {ρ : Env} {x l : Nat}
    (hc : ConfinedClosed W h) (hnp : DirectNoConfined W (ρ x))
    (r : Region) (hr : rootOf r = some x) (hmem : r.mem ρ h l = true) :
    isConfined W l = false := by
  have to_false : (∃ rl, roleAt W l = some rl ∧ rl.owner = none) → isConfined W l = false :=
    fun ⟨rl, hrl, ho⟩ => by simp [isConfined, hrl, ho]
  apply to_false
  cases r with
  | viewBuffer _ _ | cls _ | all | allFields => simp [rootOf] at hr
  | field y key =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem, beq_iff_eq] at hmem
    exact hnp.1 key l (lookup_mem_pair hmem)
  | fields y =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem, List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter] at hmem
    obtain ⟨⟨key, l'⟩, ⟨hkl, _⟩, rfl⟩ := hmem
    exact hnp.1 key l' hkl
  | cells y =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem, List.contains_iff_mem] at hmem
    exact hc.spineCells_public hnp hmem
  | path y p key =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      rw [hrp] at hmem; simp only [beq_iff_eq] at hmem
      exact (hc.readPath_direct hnp hrp).1 key l (lookup_mem_pair hmem)
  | pathFields y p =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      rw [hrp] at hmem
      simp only [List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter] at hmem
      obtain ⟨⟨key, l'⟩, ⟨hkl, _⟩, rfl⟩ := hmem
      exact (hc.readPath_direct hnp hrp).1 key l' hkl
  | pathCells y p =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      rw [hrp] at hmem; simp only [List.contains_iff_mem] at hmem
      exact hc.spineCells_public (hc.readPath_direct hnp hrp) hmem
  | spine y p =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      rw [hrp] at hmem; simp only [beq_iff_eq] at hmem
      exact (hc.readPath_direct hnp hrp).elementsOf_public hmem
  | elemSpines y p =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      rw [hrp] at hmem; simp only [List.any_eq_true] at hmem
      obtain ⟨o, ho, hm⟩ := hmem
      cases o with
      | none => cases hm
      | some c =>
        simp only at hm
        cases hcu : h[c]? with
        | none => rw [hcu] at hm; cases hm
        | some u =>
          rw [hcu] at hm; simp only [beq_iff_eq] at hm
          obtain ⟨rc, hrc, hoc⟩ := hc.spineCells_public (hc.readPath_direct hnp hrp) ho
          have hnc : isConfined W c = false := by simp [isConfined, hrc, hoc]
          have hlt : c < h.length := (List.getElem?_eq_some_iff.mp hcu).1
          exact (hc c hlt hnc u hcu).1 arraySpineKey l (lookup_mem_pair hm)

theorem confined_region_disjoint_owned {k : Nat} {W : WorldT k} {h : Heap} {ρ : Env} {x l : Nat}
    {o : Nat} (hc : ConfinedClosed W h) (hnp : DirectNoConfined W (ρ x))
    (r : Region) (hr : rootOf r = some x) (hmem : r.mem ρ h l = true) :
    ownedBy (some o) W l = false := by
  have hnc := confined_region_disjoint hc hnp r hr hmem
  cases ho : ownedBy (some o) W l with
  | false => rfl
  | true =>
    have := ownedBy_sub_isConfined (tag := o) ho
    rw [hnc] at this; cases this

/-- **Calculus disjointness for pure heap-data reachability**: no data path
from a `DirectNoConfined` root in a `ConfinedClosed` heap reaches a confined
location. -/
theorem ConfinedClosed.not_dataFollows {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) :
    ∀ {π : List Label} {v : Val} {l : Nat}, DirectNoConfined W v →
      DataFollows h v π l → isConfined W l = false
  | [], _, _, _, hf => False.elim hf
  | [a], _, _, hv, hf => hv.not_isConfined hf
  | a :: b :: π, _, _, hv, hf => by
    obtain ⟨l₀, u, hn, hu, hrest⟩ := hf
    have hnc := hv.not_isConfined hn
    have hlt : l₀ < h.length := (List.getElem?_eq_some_iff.mp hu).1
    exact hc.not_dataFollows (hc l₀ hlt hnc u hu) hrest

theorem ConfinedClosed.not_dataReaches {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {v : Val} {l : Nat} (hv : DirectNoConfined W v)
    (hr : DataReaches h v l) : isConfined W l = false :=
  let ⟨_, hf⟩ := hr
  hc.not_dataFollows hv hf

theorem AccStep.locs_public {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {v : Val} (hv : DirectNoConfined W v) {st : AccStep} {l : Nat}
    (hm : l ∈ st.locs h v) : ∃ r, roleAt W l = some r ∧ r.owner = none := by
  cases st with
  | field key =>
    simp only [AccStep.locs] at hm
    cases hlk : (fieldsOf v).lookup key with
    | none => rw [hlk] at hm; simp at hm
    | some l' =>
      rw [hlk] at hm; simp at hm; subst hm
      exact hv.1 key l (lookup_mem_pair hlk)
  | elems =>
    simp only [AccStep.locs, List.mem_append] at hm
    rcases hm with hm | hm
    · cases hel : HeapKnowledge.elementsOf v with
      | none => rw [hel] at hm; simp at hm
      | some s =>
        rw [hel] at hm; simp at hm; subst hm
        exact hv.elementsOf_public hel
    · simp only [List.mem_filterMap, id_eq] at hm
      obtain ⟨o, ho, rfl⟩ := hm
      exact hc.spineCells_public hv ho

/-- **Calculus disjointness for declared reach (`Acc(T)`)** (counterpart of
`Model.lean`'s `closedOut_reach_disjoint`): any location reached along any
declared-reach path `p : AccPath` from a `DirectNoConfined` root in a
`ConfinedClosed` heap is public (`isConfined W l = false`). -/
theorem confined_reach_disjoint {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) :
    ∀ {p : AccPath} {v : Val} {l : Nat}, DirectNoConfined W v →
      AccPath.reaches h v p l → isConfined W l = false
  | [], _, _, _, hr => False.elim hr
  | [st], _, _, hv, hr => by
    obtain ⟨r, hrl, ho⟩ := st.locs_public hc hv hr
    simp [isConfined, hrl, ho]
  | st :: st' :: rest, _, _, hv, hr => by
    obtain ⟨l₀, u, hl₀, hu, hrest⟩ := hr
    obtain ⟨r₀, hr₀, ho₀⟩ := st.locs_public hc hv hl₀
    have hnc : isConfined W l₀ = false := by simp [isConfined, hr₀, ho₀]
    have hlt : l₀ < h.length := (List.getElem?_eq_some_iff.mp hu).1
    exact confined_reach_disjoint hc (hc l₀ hlt hnc u hu) hrest

theorem confined_reachAny_disjoint {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {ps : List AccPath} {v : Val} {l : Nat}
    (hv : DirectNoConfined W v) (hr : AccPath.reachesAny h v ps l) :
    isConfined W l = false :=
  let ⟨_, _, hre⟩ := hr
  confined_reach_disjoint hc hv hre

/-! ## Fresh-only growth, Anchored, and ConfinedRule in the calculus -/

/-- **Fresh-only growth of module ownership**: an extending world never alters
whether an old location belongs to module `o`. -/
theorem ownedBy_freshGrowth {n m : Nat} (hle : m ≤ n) {W : WorldT n} {W' : WorldT m}
    (hx : WExt (trunc m hle W) W') {o : ComponentTag} {l : Nat}
    (hlt : l < (entries W).length) :
    ownedBy o W' l = ownedBy o W l := by
  have hlt' : l < (entries (trunc m hle W)).length := by simpa using hlt
  rw [WExt_ownedBy hx o hlt', ownedBy_trunc]

/-- **Fresh-only growth of confinement**: an extending world never alters
whether an old location is confined. -/
theorem isConfined_freshGrowth {n m : Nat} (hle : m ≤ n) {W : WorldT n} {W' : WorldT m}
    (hx : WExt (trunc m hle W) W') {l : Nat} (hlt : l < (entries W).length) :
    isConfined W' l = isConfined W l := by
  have hlt' : l < (entries (trunc m hle W)).length := by simpa using hlt
  rw [WExt_isConfined hx hlt', isConfined_trunc]

/-- **Calculus `Anchored` for `M.@state`**: for any extending world `W'` above
`W₀`, every old location in `ownedBy (some o) W'` was already in
`ownedBy (some o) W₀`, and every fresh location in `ownedBy (some o) W'` is
confined (`isConfined W' l = true`). -/
theorem confined_anchored {n m : Nat} (hle : m ≤ n) {W₀ : WorldT n} {W' : WorldT m}
    (hx : WExt (trunc m hle W₀) W') (o : Nat) :
    (∀ l < (entries W₀).length, ownedBy (some o) W' l = true → ownedBy (some o) W₀ l = true) ∧
    (∀ l, (entries W₀).length ≤ l → isConfined W' l = false → ownedBy (some o) W' l = false) := by
  refine ⟨fun l hlt hm => ?_, fun l _ hnc => ?_⟩
  · rwa [ownedBy_freshGrowth hle hx hlt] at hm
  · cases ho : ownedBy (some o) W' l with
    | false => rfl
    | true =>
      have := ownedBy_sub_isConfined (tag := o) ho
      rw [hnc] at this; cases this

/-- **Calculus `ConfinedRule`**: a transition that modifies only locations in
`ownedBy (some o) W` (plus fresh locations) leaves every location of any
concrete region `R` rooted at a `DirectNoConfined` value unchanged, and leaves
every location of any declared-reach path `AccPath` rooted at a
`DirectNoConfined` value unchanged. -/
theorem confined_rule {k : Nat} {W : WorldT k} {h h' : Heap} {ρ : Env} {o : Nat}
    (hc : ConfinedClosed W h)
    (hkeep : ∀ l < h.length, ownedBy (some o) W l = false → h'[l]? = h[l]?) :
    (∀ (x l : Nat) (r : Region), DirectNoConfined W (ρ x) → rootOf r = some x →
      r.mem ρ h l = true → l < h.length → h'[l]? = h[l]?) ∧
    (∀ (v : Val) (p : AccPath) (l : Nat), DirectNoConfined W v →
      AccPath.reaches h v p l → l < h.length → h'[l]? = h[l]?) := by
  refine ⟨fun x l r hnp hr hmem hlt => ?_, fun v p l hnp hre hlt => ?_⟩
  · exact hkeep l hlt (confined_region_disjoint_owned hc hnp r hr hmem)
  · have hnc := confined_reach_disjoint hc hnp hre
    have ho : ownedBy (some o) W l = false := by
      cases h' : ownedBy (some o) W l with
      | false => rfl
      | true =>
        have := ownedBy_sub_isConfined (tag := o) h'
        rw [hnc] at this; cases this
    exact hkeep l hlt ho

/-! ## Heap-update preservation lemmas for `ConfinedClosed` -/

/-- Writing any value to a confined location preserves `ConfinedClosed`. -/
theorem ConfinedClosed.set_confined {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {l : Nat} (hl : isConfined W l = true) (v : Val) :
    ConfinedClosed W (h.set l v) := by
  intro m hm hnc u hu
  have hne : m ≠ l := fun heq => by subst heq; rw [hl] at hnc; cases hnc
  rw [List.getElem?_set_ne (Ne.symm hne)] at hu
  exact hc m (by simpa using hm) hnc u hu

/-- Writing a `DirectNoConfined` value to any location preserves `ConfinedClosed`. -/
theorem ConfinedClosed.set_public {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) (l : Nat) {v : Val} (hv : DirectNoConfined W v) :
    ConfinedClosed W (h.set l v) := by
  intro m hm hnc u hu
  by_cases hml : m = l
  · subst hml
    rw [List.getElem?_set_self (by simpa using hm)] at hu
    cases hu; exact hv
  · rw [List.getElem?_set_ne (Ne.symm hml)] at hu
    exact hc m (by simpa using hm) hnc u hu

/-- Extending a `ConfinedClosed` world/heap when every old public location keeps
its contents and every fresh public location holds a `DirectNoConfined` value
preserves `ConfinedClosed`. -/
theorem ConfinedClosed.keep_outside {n m : Nat} (hle : m ≤ n) {W : WorldT n} {W' : WorldT m}
    {h h' : Heap} (hlen : h.length = (entries W).length)
    (hx : WExt (trunc m hle W) W')
    (hc : ConfinedClosed W h)
    (hkeep : ∀ l < h.length, isConfined W l = false → h'[l]? = h[l]?)
    (hfresh : ∀ l, h.length ≤ l → l < h'.length → isConfined W' l = false →
      ∀ v, h'[l]? = some v → DirectNoConfined W' v) :
    ConfinedClosed W' h' := by
  intro loc hlt hnc v hv
  by_cases hold : loc < h.length
  · have hnc0 : isConfined W loc = false := by
      have hfg := isConfined_freshGrowth hle hx (l := loc) (by omega)
      rw [hnc] at hfg; exact hfg.symm
    have hv0 : h[loc]? = some v := by rw [← hkeep loc hold hnc0]; exact hv
    have hd0 : DirectNoConfined W v := hc loc hold hnc0 v hv0
    exact ((DirectNoConfined.trunc hle).mpr hd0).mono hx
  · exact hfresh loc (Nat.le_of_not_lt hold) hlt hnc v hv

/-! ## `EffectSpec` bridge: `reachMem` disjointness and `ConfinedOrFresh` -/

open Verification.CallEffects in
/-- One `CallEffects.stepVal` step from a `DirectNoConfined` value in a
`ConfinedClosed` heap produces only `DirectNoConfined` values. -/
theorem stepVal_directNoConfined {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) {v u : Val} {step : String}
    (hv : DirectNoConfined W v) (hu : u ∈ stepVal h step v) :
    DirectNoConfined W u := by
  unfold stepVal at hu
  split at hu
  · simp only [List.mem_filterMap] at hu
    obtain ⟨o, ho, hget⟩ := hu
    cases o with
    | none => simp at hget
    | some l =>
      obtain ⟨r, hr, hown⟩ := hc.spineCells_public hv ho
      have hnc : isConfined W l = false := by simp [isConfined, hr, hown]
      have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hget).1
      exact hc l hlt hnc u hget
  · cases hlk : (fieldsOf v).lookup (.str step) with
    | none => rw [hlk] at hu; simp at hu
    | some l =>
      rw [hlk] at hu; dsimp only at hu
      cases hget : h[l]? with
      | none => rw [hget] at hu; simp at hu
      | some w =>
        rw [hget] at hu
        simp only [List.mem_singleton] at hu; subst hu
        obtain ⟨r, hr, hown⟩ := hv.1 (.str step) l (lookup_mem_pair hlk)
        have hnc : isConfined W l = false := by simp [isConfined, hr, hown]
        have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hget).1
        exact hc l hlt hnc u hget

open Verification.CallEffects in
/-- Every value in `CallEffects.reachVals h v path` starting from a
`DirectNoConfined` value in a `ConfinedClosed` heap is `DirectNoConfined`. -/
theorem reachVals_directNoConfined {k : Nat} {W : WorldT k} {h : Heap}
    (hc : ConfinedClosed W h) :
    ∀ (path : List String) {v u : Val},
      DirectNoConfined W v → u ∈ reachVals h v path → DirectNoConfined W u
  | [], _, _, hv, hu => by
    simp only [reachVals, List.foldl_nil, List.mem_singleton] at hu
    exact hu ▸ hv
  | s :: rest, v, u, hv, hu => by
    have ⟨w, hw, hu'⟩ := (reachVals_append h v [s] rest u).mp hu
    have hw' : w ∈ stepVal h s v := by simpa [reachVals] using hw
    exact reachVals_directNoConfined hc rest (stepVal_directNoConfined hc hv hw') hu'

open Verification.CallEffects in
/-- **Disjointness of `CallEffects.reachMem` from confined state**: every
location in `reachMem acc ρ h x` rooted at a `DirectNoConfined` value in a
`ConfinedClosed` heap is public (`isConfined W l = false`). -/
theorem reachMem_disjoint_confined {k : Nat} {W : WorldT k} {h : Heap} {ρ : Env}
    (hc : ConfinedClosed W h) {x l : Nat} {acc : List CallEffects.AccPath}
    (hv : DirectNoConfined W (ρ x)) (hm : CallEffects.reachMem acc ρ h x l = true) :
    isConfined W l = false := by
  simp only [CallEffects.reachMem, List.any_eq_true, List.contains_iff_mem] at hm
  obtain ⟨e, -, v, hvMem, hloc⟩ := hm
  have hdv : DirectNoConfined W v := reachVals_directNoConfined hc e.path hv hvMem
  unfold CallEffects.accEntryLocs at hloc
  rcases List.mem_append.mp hloc with hf | ha
  · obtain ⟨f, -, hlk⟩ := List.mem_filterMap.mp hf
    obtain ⟨r, hr, hown⟩ := hdv.1 (.str f) l (lookup_mem_pair hlk)
    simp [isConfined, hr, hown]
  · split at ha
    · simp only [List.mem_append, Option.mem_toList, List.mem_filterMap, id_eq] at ha
      rcases ha with (hlk | hds) | ⟨o, ho, rfl⟩
      · obtain ⟨r, hr, hown⟩ := hdv.1 arraySpineKey l (lookup_mem_pair hlk)
        simp [isConfined, hr, hown]
      · obtain ⟨r, hr, hown⟩ := hdv.2.1 l hds
        simp [isConfined, hr, hown]
      · obtain ⟨r, hr, hown⟩ := hc.spineCells_public hdv ho
        simp [isConfined, hr, hown]
    · cases ha

open Verification.CallEffects in
/-- Every non-`keep` entry of `sp` being either `.modState` or disjoint from a
concrete region `r` rooted at a `DirectNoConfined` slot (with `sp.dflt = .keep`)
implies `sp.bnd (WorldPreds.ofWorld W) ρ h l = .keep` for every `l` in `r`. -/
theorem effectSpec_bnd_keep_of_public_region {n : Nat} {W : WorldT n} {h : Heap} {ρ : Env}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ) (hc : ConfinedClosed W h)
    {sp : EffectSpec} (hwf : sp.wf = true) (hdflt : sp.dflt = .keep)
    {r : Region} {x : Nat} (hr : rootOf r = some x) (hpub : DirectNoConfined W (ρ x))
    (hdisj : ∀ e ∈ sp.entries, e.2 = .keep ∨ e.1 = .modState ∨ e.1.disjointBase r = true)
    {l : Nat} (hlt : l < h.length) (hm : r.mem ρ h l = true) :
    sp.bnd (WorldPreds.ofWorld W) ρ h l = .keep := by
  have hnc : isConfined W l = false := confined_region_disjoint hc hpub r hr hm
  unfold EffectSpec.bnd
  cases hcov : sp.cov (WorldPreds.ofWorld W) ρ h l with
  | nil => exact hdflt
  | cons c cs =>
    have hall : ∀ d ∈ c :: cs, d = .keep := by
      intro d hd
      rw [← hcov] at hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      obtain ⟨heS, hme⟩ := List.mem_filter.mp he
      rcases hdisj e heS with hk | hms | hd'
      · exact hk
      · rw [hms] at hme; simp [EffectRegion.mem, WorldPreds.ofWorld, hnc] at hme
      · have hwfE : e.1.wf = true := List.all_eq_true.mp hwf e heS
        exact False.elim (EffectRegion.disjointBase_sound hok hρ hρ (WorldPreds.fieldOk_ofWorld W) hwfE hd' hlt hm hme)
    have hle : (maxChanges (c :: cs)).le .keep = true :=
      maxChanges_le_of_all fun d hd => by rw [hall d hd]; rfl
    cases hm' : maxChanges (c :: cs) with
    | keep => exact hm'
    | _ => rw [hm'] at hle; cases hle

/-- A value whose own fields are either freshly allocated (`≥ m₀`) or confined
in `W` (`isConfined W l = true`). Unifies module-confined cells/containers/regexes
(`OwnConfined`) with fresh local objects (`FreshObjectAt`). -/
def ConfinedOrFresh {k : Nat} (m₀ : Nat) (W : WorldT k) (v : Val) : Prop :=
  ∀ key l, (key, l) ∈ fieldsOf v → m₀ ≤ l ∨ isConfined W l = true

/-- An array or typed array whose fields, descriptor spine, and element cells
are all either freshly allocated (`≥ m₀`) or confined in `W`. Unifies
`OwnConfinedArr` with `FreshRegionAt`. -/
def ConfinedOrFreshArr {k : Nat} (m₀ : Nat) (W : WorldT k) (h : Heap) (v : Val) : Prop :=
  ConfinedOrFresh m₀ W v ∧
  (∀ s, HeapKnowledge.descriptorSpine v = some s → m₀ ≤ s ∨ isConfined W s = true) ∧
  (∀ l, some l ∈ spineCells h v → m₀ ≤ l ∨ isConfined W l = true)

theorem OwnConfined.confinedOrFresh {k o m₀ : Nat} {W : WorldT k} {v : Val}
    (h : OwnConfined o W v) : ConfinedOrFresh m₀ W v := by
  intro key l hkl
  obtain ⟨r, hr, ho⟩ := h.1 key l hkl
  exact .inr (by simp [isConfined, hr, ho])

theorem FreshObjectAt.confinedOrFresh {k m₀ : Nat} {W : WorldT k} {v : Val}
    (h : FreshObjectAt m₀ v) : ConfinedOrFresh m₀ W v := by
  intro key l hkl
  cases v with
  | objAt fs c oid =>
    simp only [fieldsOf] at hkl
    exact .inl (h.2 l (List.mem_map.mpr ⟨(key, l), hkl, rfl⟩))
  | _ => simp [fieldsOf] at hkl

theorem OwnConfinedArr.confinedOrFreshArr {k o m₀ : Nat} {W : WorldT k} {h : Heap} {v : Val}
    (ha : OwnConfinedArr o W h v) : ConfinedOrFreshArr m₀ W h v := by
  refine ⟨ha.1.confinedOrFresh, fun s hs => ?_, fun l hl => ?_⟩
  · obtain ⟨r, hr, ho⟩ := ha.1.2.1 s hs
    exact .inr (by simp [isConfined, hr, ho])
  · obtain ⟨r, hr, ho⟩ := ha.2 l hl
    exact .inr (by simp [isConfined, hr, ho])

theorem ConfinedOrFresh.weaken_m₀ {k m₀ m₁ : Nat} {W : WorldT k} {v : Val}
    (hle : m₀ ≤ m₁) (h : ConfinedOrFresh m₁ W v) : ConfinedOrFresh m₀ W v :=
  fun key l hkl => (h key l hkl).imp (Nat.le_trans hle) id

theorem ConfinedOrFresh.field_mem_confined {k m₀ : Nat} {W : WorldT k} {σ : Env} {h : Heap}
    {x l : Nat} {key : PropKey}
    (hcf : ConfinedOrFresh m₀ W (σ x)) (hlt : l < m₀)
    (hm : (Region.field x key).mem σ h l = true) : isConfined W l = true := by
  simp only [Region.mem, beq_iff_eq] at hm
  rcases hcf key l (lookup_mem_pair hm) with hge | hc
  · omega
  · exact hc

theorem ConfinedOrFresh.fields_mem_confined {k m₀ : Nat} {W : WorldT k} {σ : Env} {h : Heap}
    {x l : Nat} (hcf : ConfinedOrFresh m₀ W (σ x)) (hlt : l < m₀)
    (hm : (Region.fields x).mem σ h l = true) : isConfined W l = true := by
  simp only [Region.mem, fieldLocs, List.elem_iff, List.mem_map, List.mem_filter] at hm
  obtain ⟨⟨key, m⟩, ⟨hmem, -⟩, rfl⟩ := hm
  rcases hcf key m hmem with hge | hc
  · omega
  · exact hc

theorem ConfinedOrFreshArr.spine_mem_confined {k m₀ : Nat} {W : WorldT k} {σ : Env} {h : Heap}
    {x l : Nat} (hcf : ConfinedOrFreshArr m₀ W h (σ x)) (hlt : l < m₀)
    (hm : (Region.spine x []).mem σ h l = true) : isConfined W l = true := by
  simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
  cases hv : σ x with
  | objAt fs c oid =>
    rw [hv] at hm hcf
    simp only [HeapKnowledge.elementsOf] at hm
    cases hlk : fs.lookup arraySpineKey with
    | some s' =>
      rw [hlk] at hm
      simp only [Option.some.injEq] at hm; subst hm
      rcases hcf.1 arraySpineKey s' (lookup_mem_pair hlk) with hge | hc
      · omega
      · exact hc
    | none =>
      rw [hlk] at hm
      cases c with
      | view s f n =>
        simp only [Option.some.injEq] at hm; subst hm
        rcases hcf.2.1 s rfl with hge | hc
        · omega
        · exact hc
      | _ => simp at hm
  | _ => rw [hv] at hm; simp [HeapKnowledge.elementsOf] at hm

theorem ConfinedOrFreshArr.cells_mem_confined {k m₀ : Nat} {W : WorldT k} {σ : Env} {h : Heap}
    {x l : Nat} (hcf : ConfinedOrFreshArr m₀ W h (σ x)) (hlt : l < m₀)
    (hm : (Region.cells x).mem σ h l = true) : isConfined W l = true := by
  simp only [Region.mem, List.contains_iff_mem] at hm
  rcases hcf.2.2 l hm with hge | hc
  · omega
  · exact hc

open Verification.CallEffects in
/-- If `spec` has a `(.modState, c)` entry with `δ.le c = true`, then any
confined location `l` (`wp.modLoc l = true`) has `δ.le (spec.bnd wp entry initial l) = true`. -/
theorem effectSpec_bnd_ge_of_modState {spec : EffectSpec} {wp : WorldPreds} {entry : Env}
    {initial : Heap} {δ c : Change} {l : Nat}
    (hmem : (EffectRegion.modState, c) ∈ spec.entries) (hle : δ.le c = true)
    (hm : wp.modLoc l = true) :
    δ.le (spec.bnd wp entry initial l) = true := by
  have hc_mem : c ∈ spec.cov wp entry initial l :=
    List.mem_map.mpr ⟨(.modState, c), List.mem_filter.mpr ⟨hmem, hm⟩, rfl⟩
  unfold EffectSpec.bnd
  cases hcov : spec.cov wp entry initial l with
  | nil => rw [hcov] at hc_mem; cases hc_mem
  | cons x xs =>
    rw [hcov] at hc_mem
    have hge := maxChanges_ge_mem hc_mem
    simp only [Change.le, decide_eq_true_eq] at hle hge ⊢
    omega

/-- A `(fn, recv)` pair whose invocation `.invoke fn recv args` from any heap
extending `m₀` produces a value satisfying `ConfinedOrFresh m₀ W`. -/
def ConfinedGetPair {k : Nat} (m₀ : Nat) (W : WorldT k) (fn recv : Val) : Prop :=
  ∀ (m : Nat) (h1 h2 : Heap) (args : List Val) (u : Val),
    m₀ ≤ h1.length →
    HeapObservations.Steps m h1 (.invoke fn recv args) h2 u → isVal u = true →
    ConfinedOrFresh m₀ W u

/-- A confined nested container (such as a module-private `WeakMap<K, Map<...>>`
or `Record<string, Map<...>>`): its own fields are `ConfinedOrFresh m₀ W`, and
evaluating `.readAt (.str "get") v` in any heap extending `m₀` yields a
`ConfinedGetPair`. -/
def ConfinedNested {k : Nat} (m₀ : Nat) (W : WorldT k) (v : Val) : Prop :=
  ConfinedOrFresh m₀ W v ∧
  ∀ (m : Nat) (h1 h2 : Heap) (fn : Val),
    m₀ ≤ h1.length →
    HeapObservations.Steps m h1 (.readAt (.str "get") v) h2 fn → isVal fn = true →
    ConfinedGetPair m₀ W fn v

/-- A confined module-private factory closure (such as `lazyRegExp`):
its own fields are `ConfinedOrFresh m₀ W`, and invoking it in any heap
extending `m₀` yields a `ConfinedOrFresh m₀ W` value while keeping every
old non-confined location (`l < m₀ ∧ isConfined W l = false`) unchanged. -/
def ConfinedClosure {k : Nat} (m₀ : Nat) (W : WorldT k) (v : Val) : Prop :=
  ConfinedOrFresh m₀ W v ∧
  ∀ (m : Nat) (h1 h2 : Heap) (recv : Val) (args : List Val) (u : Val),
    m₀ ≤ h1.length →
    HeapObservations.Steps m h1 (.invoke v recv args) h2 u → isVal u = true →
    ConfinedOrFresh m₀ W u ∧
    (∀ l, l < m₀ → isConfined W l = false → h2[l]? = h1[l]?)

/-! ## Entry publicness and entry-old public heap closure (`OldPublic`) -/

/-- Entry publicness for caller-side `@state` framing: the entry heap satisfies
`ConfinedClosed W h`, and every entry slot `< width` outside `modHolders` is
`DirectNoConfined W`. -/
def EntryPublic {k : Nat} (width : Nat) (modHolders : List Nat) (ρ : Env) (W : WorldT k) (h : Heap) : Prop :=
  ConfinedClosed W h ∧
  ∀ i, i < width → i ∉ modHolders → DirectNoConfined W (ρ i)

/-- Optional entry-publicness assumption: `True` when `pub = none` (no caller-side
`@state` framing), and `EntryPublic width mh ρ W h` when `pub = some mh`. -/
def PublicEntryHolds {k : Nat} (pub : Option (List Nat)) (width : Nat) (ρ : Env) (W : WorldT k) (h : Heap) : Prop :=
  match pub with
  | none => True
  | some mh => EntryPublic width mh ρ W h

theorem PublicEntryHolds.of_sub {k : Nat} {p₁ p₂ : Option (List Nat)} {width : Nat} {ρ : Env} {W : WorldT k} {h : Heap}
    (hsub : p₂ = none ∨ p₂ = p₁) (h1 : PublicEntryHolds p₁ width ρ W h) :
    PublicEntryHolds p₂ width ρ W h := by
  rcases hsub with rfl | rfl
  · trivial
  · exact h1

theorem EntryPublic.of_all_public {k : Nat} {width : Nat} {modHolders : List Nat}
    {ρ : Env} {W : WorldT k} {h : Heap}
    (hall : ∀ l r, roleAt W l = some r → r.owner = none)
    (hok : HeapOk k W h) (hρ : RootsOk W ρ) :
    EntryPublic width modHolders ρ W h := by
  have hdnc : ∀ v, RefsOk W v → DirectNoConfined W v := fun v hv => by
    refine ⟨fun key l hmem => ?_, fun s hs => ?_, fun ls l hse hmem => ?_⟩
    · cases v with
      | objAt fs c oid =>
        have hsr : SlotRole key (roleAt W l) := hv _ (TolerantFrames.Reach.slot_mem_refs (c := c) (i := oid) hmem)
        cases hr : roleAt W l with
        | none => rw [hr] at hsr; exact hsr.elim
        | some r => exact ⟨r, rfl, hall l r hr⟩
      | _ => simp [fieldsOf] at hmem
    · cases v with
      | objAt fs c oid =>
        cases c with
        | view s' f len =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hs
          subst hs
          have hsr := hv _ (by simp [refs] :
            Ref.view s' f len (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view s' f len) oid))
          obtain ⟨buf, ov, hr⟩ := hsr.2
          exact ⟨_, hr, hall s' _ hr⟩
        | _ => simp [HeapKnowledge.descriptorSpine] at hs
      | _ => simp [HeapKnowledge.descriptorSpine] at hs
    · cases v with
      | arr ls' =>
        simp only [spineEntries, Option.some.injEq] at hse
        subst hse
        have hmem_ref : Ref.elem l ∈ refs (.arr ls') := by
          simp only [refs, spineRefs, List.mem_filterMap]
          exact ⟨some l, hmem, rfl⟩
        have hsr := hv _ hmem_ref
        simp only [RefOk] at hsr
        obtain ⟨o, hr⟩ := hsr
        exact ⟨_, hr, hall l _ hr⟩
      | viewSpine fmt buf cells =>
        simp only [spineEntries, Option.some.injEq] at hse
        subst hse
        have hcm : l ∈ cells := by
          obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem
          cases heq; exact hc
        have hmem_ref : Ref.elem l ∈ refs (.viewSpine fmt buf cells) := by
          simp only [refs, List.mem_cons, List.mem_map]
          exact .inr ⟨l, hcm, rfl⟩
        have hsr := hv _ hmem_ref
        simp only [RefOk] at hsr
        obtain ⟨o, hr⟩ := hsr
        exact ⟨_, hr, hall l _ hr⟩
      | _ => simp [spineEntries] at hse
  refine ⟨fun m hm _ v hv => ?_, fun i _ _ => hdnc (ρ i) (hρ i)⟩
  have hlen : m < (roles W).length := by
    have := hok.1.1; simp only [roles_length, toList_length] at this ⊢; omega
  obtain ⟨u, hu, hsh⟩ := hok.2 m (roles W)[m] (List.getElem?_eq_getElem hlen)
  rw [hv] at hu; cases hu
  exact hdnc v hsh.2

/-- A location allocated in the entry heap `h₀` and public (not confined) in `W₀`. -/
def OldPublic {k : Nat} (W₀ : WorldT k) (h₀ : Heap) (l : Nat) : Prop :=
  l < h₀.length ∧ isConfined W₀ l = false

/-- Every direct heap reference of `v` (own fields, typed-array descriptor
spine, and spine entries — excluding closure captures `codeVals`) lies in
`OldPublic W₀ h₀`. -/
def DirectOldPublic {k : Nat} (W₀ : WorldT k) (h₀ : Heap) (v : Val) : Prop :=
  (∀ key l, (key, l) ∈ fieldsOf v → OldPublic W₀ h₀ l) ∧
  (∀ s, HeapKnowledge.descriptorSpine v = some s → OldPublic W₀ h₀ s) ∧
  (∀ ls l, spineEntries v = some ls → some l ∈ ls → OldPublic W₀ h₀ l)

/-- Every `OldPublic W₀ h₀` location in `h` holds a `DirectOldPublic W₀ h₀` value. -/
def OldPublicClosed {k : Nat} (W₀ : WorldT k) (h₀ h : Heap) : Prop :=
  ∀ m, OldPublic W₀ h₀ m → ∀ v, h[m]? = some v → DirectOldPublic W₀ h₀ v

theorem DirectOldPublic.of_inert {k : Nat} {W₀ : WorldT k} {h₀ : Heap} {v : Val}
    (hi : Inert allC v) : DirectOldPublic W₀ h₀ v := by
  have hd : DirectNoConfined W₀ v := DirectNoConfined.of_inert hi
  refine ⟨fun key l h => ?_, fun s h => ?_, fun ls l hse hm => ?_⟩
  · cases v <;> simp [fieldsOf] at h
    rename_i fs c oid
    cases fs with
    | nil => cases h
    | cons p ps =>
      have hhead := hi.1 (.key p.1)
      simp [next, fieldsOf, List.lookup] at hhead
  · have h0 := hi.1 .view; simp only [next] at h0; rw [h] at h0; cases h0
  · obtain ⟨i, hi'⟩ := List.getElem?_of_mem hm
    have h0 := hi.1 (.cell i); simp only [next, hse, hi'] at h0; cases h0

theorem DirectOldPublic.of_undef {k : Nat} {W₀ : WorldT k} {h₀ : Heap} :
    DirectOldPublic W₀ h₀ .undef :=
  ⟨fun _ _ h => by simp [fieldsOf] at h,
   fun _ h => by simp [HeapKnowledge.descriptorSpine] at h,
   fun _ _ h => by simp [spineEntries] at h⟩

theorem DirectOldPublic.of_nul {k : Nat} {W₀ : WorldT k} {h₀ : Heap} :
    DirectOldPublic W₀ h₀ .nul :=
  ⟨fun _ _ h => by simp [fieldsOf] at h,
   fun _ h => by simp [HeapKnowledge.descriptorSpine] at h,
   fun _ _ h => by simp [spineEntries] at h⟩

theorem DirectOldPublic.of_directNoConfined {k : Nat} {W₀ : WorldT k} {h₀ : Heap} {v : Val}
    (hok : HeapOk k W₀ h₀) (hd : DirectNoConfined W₀ v) : DirectOldPublic W₀ h₀ v := by
  have hlenW : (entries W₀).length = h₀.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have toOld : ∀ {l r}, roleAt W₀ l = some r → r.owner = none → OldPublic W₀ h₀ l := by
    intro l r hr ho
    exact ⟨by have := roleAt_lt hr; omega, by simp [isConfined, hr, ho]⟩
  exact ⟨fun key l h => let ⟨r, hr, ho⟩ := hd.1 key l h; toOld hr ho,
         fun s h => let ⟨r, hr, ho⟩ := hd.2.1 s h; toOld hr ho,
         fun ls l hse hm => let ⟨r, hr, ho⟩ := hd.2.2 ls l hse hm; toOld hr ho⟩

theorem oldPublic_of_entryPublic {k width : Nat} {mh : List Nat} {ρ : Env} {W₀ : WorldT k} {h₀ : Heap}
    (hok : HeapOk k W₀ h₀) (hep : EntryPublic width mh ρ W₀ h₀) :
    OldPublicClosed W₀ h₀ h₀ ∧ ∀ i, i < width → i ∉ mh → DirectOldPublic W₀ h₀ (ρ i) :=
  ⟨fun m hm v hv => DirectOldPublic.of_directNoConfined hok (hep.1 m hm.1 hm.2 v hv),
   fun i hi hnm => DirectOldPublic.of_directNoConfined hok (hep.2 i hi hnm)⟩

theorem oldPublic_not_isConfined {k₁ k₂ : Nat} {W₀ : WorldT k₁} {W : WorldT k₂} {h₀ : Heap} {l : Nat}
    (hroles : ∀ m, m < h₀.length → roleAt W m = roleAt W₀ m)
    (ho : OldPublic W₀ h₀ l) : isConfined W l = false := by
  simp only [isConfined, hroles l ho.1]
  exact ho.2

theorem DirectOldPublic.elementsOf {k : Nat} {W₀ : WorldT k} {h₀ : Heap} {v : Val} {l : Nat}
    (hv : DirectOldPublic W₀ h₀ v) (he : HeapKnowledge.elementsOf v = some l) : OldPublic W₀ h₀ l := by
  cases v with
  | objAt fs c oid =>
    simp only [HeapKnowledge.elementsOf] at he
    cases hl : fs.lookup arraySpineKey with
    | some s =>
      rw [hl] at he; cases he
      exact hv.1 arraySpineKey l (lookup_mem_pair hl)
    | none =>
      rw [hl] at he
      cases c with
      | view s f n =>
        cases he
        exact hv.2.1 l rfl
      | _ => simp at he
  | _ => simp [HeapKnowledge.elementsOf] at he

theorem OldPublicClosed.readPath {k : Nat} {W₀ : WorldT k} {h₀ h : Heap}
    (hcl : OldPublicClosed W₀ h₀ h) :
    ∀ {p : List String} {u w : Val}, DirectOldPublic W₀ h₀ u → HeapKnowledge.readPath h u p = some w →
      DirectOldPublic W₀ h₀ w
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
          exact hcl.readPath (hcl l (hu.1 (.str f) l (lookup_mem_pair hl)) v hv) hr
    | _ => simp [HeapKnowledge.readPath] at hr

theorem OldPublicClosed.entriesAt {k : Nat} {W₀ : WorldT k} {h₀ h : Heap}
    (hcl : OldPublicClosed W₀ h₀ h) {sp loc : Nat} (hsp : OldPublic W₀ h₀ sp)
    (hm : some loc ∈ Footprints.entriesAt h (some sp)) : OldPublic W₀ h₀ loc := by
  unfold Footprints.entriesAt at hm
  dsimp only at hm
  cases hu : h[sp]? with
  | none => rw [hu] at hm; simp at hm
  | some u =>
    rw [hu] at hm
    cases hse : spineEntries u with
    | none => simp [hse] at hm
    | some ls =>
      simp only [Option.bind_some, hse, Option.getD_some] at hm
      exact (hcl sp hsp u hu).2.2 ls loc hse hm

theorem OldPublicClosed.spineCells {k : Nat} {W₀ : WorldT k} {h₀ h : Heap}
    (hcl : OldPublicClosed W₀ h₀ h) {u : Val} {loc : Nat} (hu : DirectOldPublic W₀ h₀ u)
    (hm : some loc ∈ spineCells h u) : OldPublic W₀ h₀ loc := by
  simp only [Footprints.spineCells, List.mem_append] at hm
  rcases hm with hm | hm
  · cases hl : (fieldsOf u).lookup arraySpineKey with
    | none => rw [hl] at hm; simp [Footprints.entriesAt] at hm
    | some sp =>
      rw [hl] at hm
      exact hcl.entriesAt (hu.1 arraySpineKey sp (lookup_mem_pair hl)) hm
  · cases hd : HeapKnowledge.descriptorSpine u with
    | none => rw [hd] at hm; simp [Footprints.entriesAt] at hm
    | some sp =>
      rw [hd] at hm
      exact hcl.entriesAt (hu.2.1 sp hd) hm

/-- Every location selected by a root-anchored `Footprints.Region` rooted at a
`DirectOldPublic` slot lies in `OldPublic W₀ h₀`. -/
theorem oldPublic_region_mem {k : Nat} {W₀ : WorldT k} {h₀ h : Heap} {ρ : Env} {x : Nat}
    (hcl : OldPublicClosed W₀ h₀ h) (hx : DirectOldPublic W₀ h₀ (ρ x))
    (r : Region) (hr : Confinement.regionRootOf r = some x) {l : Nat}
    (hm : r.mem ρ h l = true) : OldPublic W₀ h₀ l := by
  cases r with
  | field y fk =>
    simp only [Confinement.regionRootOf, Option.some.injEq] at hr; subst hr
    simp only [Region.mem, beq_iff_eq] at hm
    exact hx.1 fk l (lookup_mem_pair hm)
  | fields y =>
    simp only [Confinement.regionRootOf, Option.some.injEq] at hr; subst hr
    simp only [Region.mem, fieldLocs, List.elem_iff, List.mem_map, List.mem_filter] at hm
    obtain ⟨⟨fk, m⟩, ⟨hmem, -⟩, rfl⟩ := hm
    exact hx.1 fk m hmem
  | cells y =>
    simp only [Confinement.regionRootOf, Option.some.injEq] at hr; subst hr
    simp only [Region.mem, List.contains_iff_mem] at hm
    exact hcl.spineCells hx hm
  | path y p fk =>
    simp only [Confinement.regionRootOf, Option.some.injEq] at hr; subst hr
    simp only [Region.mem] at hm
    cases hread : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hread] at hm; cases hm
    | some w =>
      rw [hread] at hm; simp only [beq_iff_eq] at hm
      exact (hcl.readPath hx hread).1 fk l (lookup_mem_pair hm)
  | pathFields y p =>
    simp only [Confinement.regionRootOf, Option.some.injEq] at hr; subst hr
    simp only [Region.mem] at hm
    cases hread : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hread] at hm; cases hm
    | some w =>
      rw [hread] at hm
      simp only [fieldLocs, List.elem_iff, List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, m⟩, ⟨hmem, -⟩, rfl⟩ := hm
      exact (hcl.readPath hx hread).1 fk m hmem
  | pathCells y p =>
    simp only [Confinement.regionRootOf, Option.some.injEq] at hr; subst hr
    simp only [Region.mem] at hm
    cases hread : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hread] at hm; cases hm
    | some w =>
      rw [hread] at hm; simp only [List.contains_iff_mem] at hm
      exact hcl.spineCells (hcl.readPath hx hread) hm
  | spine y p =>
    simp only [Confinement.regionRootOf, Option.some.injEq] at hr; subst hr
    simp only [Region.mem] at hm
    cases hread : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hread] at hm; cases hm
    | some w =>
      rw [hread] at hm; simp only [beq_iff_eq] at hm
      exact (hcl.readPath hx hread).elementsOf hm
  | elemSpines y p =>
    simp only [Confinement.regionRootOf, Option.some.injEq] at hr; subst hr
    simp only [Region.mem] at hm
    cases hread : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hread] at hm; cases hm
    | some w =>
      rw [hread] at hm
      have hnw := hcl.readPath hx hread
      obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp hm
      cases c with
      | none => simp at hce
      | some cl =>
        have hcl_old := hcl.spineCells hnw hc
        simp only at hce
        cases he : h[cl]? with
        | none => rw [he] at hce; cases hce
        | some e =>
          rw [he] at hce; simp only [beq_iff_eq] at hce
          exact (hcl cl hcl_old e he).1 arraySpineKey l (lookup_mem_pair hce)
  | viewBuffer _ _ | cls _ | allFields | all => simp [Confinement.regionRootOf] at hr

theorem oldPublic_stepVal {k : Nat} {W₀ : WorldT k} {h₀ h : Heap}
    (hcl : OldPublicClosed W₀ h₀ h) {v u : Val} {step : String}
    (hv : DirectOldPublic W₀ h₀ v) (hu : u ∈ CallEffects.stepVal h step v) :
    DirectOldPublic W₀ h₀ u := by
  unfold CallEffects.stepVal at hu
  split at hu
  · obtain ⟨c, hc, hcu⟩ := List.mem_filterMap.mp hu
    cases c with
    | none => simp at hcu
    | some cl =>
      exact hcl cl (hcl.spineCells hv hc) u hcu
  · cases hlk : (fieldsOf v).lookup (.str step) with
    | none => rw [hlk] at hu; simp at hu
    | some loc =>
      rw [hlk] at hu; dsimp only at hu
      cases hget : h[loc]? with
      | none => rw [hget] at hu; simp at hu
      | some w =>
        rw [hget] at hu; simp only [List.mem_singleton] at hu; subst hu
        exact hcl loc (hv.1 (.str step) loc (lookup_mem_pair hlk)) u hget

theorem oldPublic_reachVals {k : Nat} {W₀ : WorldT k} {h₀ h : Heap}
    (hcl : OldPublicClosed W₀ h₀ h) :
    ∀ (steps : List String) {v u : Val}, DirectOldPublic W₀ h₀ v →
      u ∈ CallEffects.reachVals h v steps → DirectOldPublic W₀ h₀ u
  | [], _, _, hv, hu => by
    simp only [CallEffects.reachVals, List.foldl_nil, List.mem_singleton] at hu
    exact hu ▸ hv
  | s :: rest, v, u, hv, hu => by
    have ⟨w, hw, hu'⟩ := (CallEffects.reachVals_append h v [s] rest u).mp hu
    have hw' : w ∈ CallEffects.stepVal h s v := by simpa [CallEffects.reachVals] using hw
    exact oldPublic_reachVals hcl rest (oldPublic_stepVal hcl hv hw') hu'

theorem oldPublic_reachMem {k : Nat} {W₀ : WorldT k} {h₀ h : Heap} {ρ : Env} {x : Nat}
    {acc : List CallEffects.AccPath} {l : Nat}
    (hcl : OldPublicClosed W₀ h₀ h) (hx : DirectOldPublic W₀ h₀ (ρ x))
    (hm : CallEffects.reachMem acc ρ h x l = true) : OldPublic W₀ h₀ l := by
  simp only [CallEffects.reachMem, List.any_eq_true, List.contains_iff_mem] at hm
  obtain ⟨e, -, v, hvMem, hloc⟩ := hm
  have hdv : DirectOldPublic W₀ h₀ v := oldPublic_reachVals hcl e.path hx hvMem
  unfold CallEffects.accEntryLocs at hloc
  rcases List.mem_append.mp hloc with hf | ha
  · obtain ⟨f, -, hlk⟩ := List.mem_filterMap.mp hf
    exact hdv.1 (.str f) l (lookup_mem_pair hlk)
  · split at ha
    · simp only [List.mem_append, Option.mem_toList, List.mem_filterMap, id_eq] at ha
      rcases ha with (hlk | hds) | ⟨o, ho, rfl⟩
      · exact hdv.1 arraySpineKey l (lookup_mem_pair hlk)
      · exact hdv.2.1 l hds
      · exact hcl.spineCells hdv ho
    · cases ha

/-- `OldPublicClosed` is preserved when every location `< h₀.length` keeps its
contents. -/
theorem OldPublicClosed.of_keep_below {k : Nat} {W₀ : WorldT k} {h₀ h h' : Heap}
    (hcl : OldPublicClosed W₀ h₀ h) (hkeep : ∀ m, m < h₀.length → h'[m]? = h[m]?) :
    OldPublicClosed W₀ h₀ h' := fun m hm v hv => hcl m hm v (by rw [← hkeep m hm.1]; exact hv)

/-- `OldPublicClosed` is preserved when every `OldPublic W₀ h₀` location keeps
its contents. -/
theorem OldPublicClosed.of_keep_oldPublic {k : Nat} {W₀ : WorldT k} {h₀ h h' : Heap}
    (hcl : OldPublicClosed W₀ h₀ h) (hkeep : ∀ m, OldPublic W₀ h₀ m → h'[m]? = h[m]?) :
    OldPublicClosed W₀ h₀ h' := fun m hm v hv => hcl m hm v (by rw [← hkeep m hm]; exact hv)

/-- `OldPublicClosed` is preserved by updating one location with a
`DirectOldPublic` value. -/
theorem OldPublicClosed.of_set {k : Nat} {W₀ : WorldT k} {h₀ h : Heap} {loc : Nat} {u : Val}
    (hcl : OldPublicClosed W₀ h₀ h) (hu : DirectOldPublic W₀ h₀ u) :
    OldPublicClosed W₀ h₀ (h.set loc u) := by
  intro m hm v hv
  by_cases hml : m = loc
  · subst hml
    rw [List.getElem?_set_self'] at hv
    cases hh : h[m]? with
    | none => rw [hh] at hv; cases hv
    | some _ => rw [hh] at hv; simp at hv; subst hv; exact hu
  · rw [List.getElem?_set_ne (Ne.symm hml)] at hv
    exact hcl m hm v hv

/-- Evaluating `.readAt key v` where `v` is `DirectOldPublic` in an
`OldPublicClosed` heap yields a `DirectOldPublic` value (including along
prototype chains). -/
theorem steps_readAt_oldPublic {k : Nat} {W₀ : WorldT k} {h₀ : Heap} :
    ∀ {n : Nat} {h h' : Heap} {key : PropKey} {v u : Val},
      HeapVals h → isVal v = true → isVal u = true →
      OldPublicClosed W₀ h₀ h → DirectOldPublic W₀ h₀ v →
      HeapObservations.Steps n h (.readAt key v) h' u → DirectOldPublic W₀ h₀ u
  | 0, _, _, _, _, _, _, _, hu, _, _, hst => by cases hst; simp [isVal] at hu
  | n + 1, h, h', key, v, u, hh, hv, hu, hcl, hd, hst => by
    cases hst with
    | next hs hr =>
      cases hs with
      | readC hs' => exact absurd hs' (value_no_step hv)
      | readField hlk hget =>
        cases hr with
        | refl => exact hcl _ (hd.1 key _ (lookup_mem_pair hlk)) _ hget
        | next hs2 _ => exact absurd hs2 (value_no_step (hh _ _ hget))
      | readProto _ hlk hget =>
        have hp_old := hcl _ (hd.1 CallArguments.protoField _ (lookup_mem_pair hlk)) _ hget
        exact steps_readAt_oldPublic hh (hh _ _ hget) hu hcl hp_old hr
      | readMissing _ _ =>
        cases hr with
        | refl => exact DirectOldPublic.of_undef
        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .undef = true))

/-- Evaluating `.elemAt arr idx` where `arr` is `DirectOldPublic` in an
`OldPublicClosed` heap yields a `DirectOldPublic` value. -/
theorem steps_elemAt_oldPublic {k n : Nat} {W₀ : WorldT k} {h₀ h h' : Heap}
    {arr idx u : Val} (hh : HeapVals h) (harr : isVal arr = true) (hidx : isVal idx = true) (hu : isVal u = true)
    (hcl : OldPublicClosed W₀ h₀ h) (hd : DirectOldPublic W₀ h₀ arr)
    (hst : HeapObservations.Steps n h (.elemAt arr idx) h' u) : DirectOldPublic W₀ h₀ u := by
  cases hst with
  | refl => simp [isVal] at hu
  | next hs hr =>
    cases hs with
    | elemC1 hs' => exact absurd hs' (value_no_step harr)
    | elemC2 _ hs' => exact absurd hs' (value_no_step hidx)
    | @elemRead ls b l _ _ hlk hget =>
      cases hr with
      | refl =>
        have hmem : some l ∈ ls := by
          unfold elemLoc at hlk
          cases hi : indexOfBits b with
          | none => rw [hi] at hlk; cases hlk
          | some idx' =>
            rw [hi] at hlk
            simp only [Option.bind_some] at hlk
            cases hg : ls[idx']? with
            | none => rw [hg] at hlk; cases hlk
            | some o =>
              rw [hg] at hlk
              cases o with
              | none => simp at hlk
              | some l' =>
                simp only [Option.bind_some, id_eq, Option.some.injEq] at hlk
                subst hlk
                exact List.mem_of_getElem? hg
        exact hcl l (hd.2.2 ls l rfl hmem) _ hget
      | next hs2 _ => exact absurd hs2 (value_no_step (hh _ _ hget))
    | elemAbsent _ =>
      cases hr with
      | refl => exact DirectOldPublic.of_undef
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .undef = true))
    | @elemStr s b _ =>
      cases hr with
      | refl =>
        unfold codeUnitAt
        split
        · exact DirectOldPublic.of_undef
        · exact DirectOldPublic.of_inert ⟨fun a => by cases a <;> rfl, rfl⟩
      | next hs2 _ =>
        have hvc : isVal (codeUnitAt s b) = true := by unfold codeUnitAt; split <;> rfl
        exact absurd hs2 (value_no_step hvc)

/-- Evaluating `.indexAt arr key` where `arr` is `DirectOldPublic` in an
`OldPublicClosed` heap yields a `DirectOldPublic` value. -/
theorem steps_indexAt_oldPublic {k : Nat} {W₀ : WorldT k} {h₀ : Heap} :
    ∀ {n : Nat} {h h' : Heap} {arr key u : Val},
      HeapVals h → isVal arr = true → isVal key = true → isVal u = true →
      OldPublicClosed W₀ h₀ h → DirectOldPublic W₀ h₀ arr →
      HeapObservations.Steps n h (.indexAt arr key) h' u → DirectOldPublic W₀ h₀ u
  | 0, _, _, _, _, _, _, _, _, hu, _, _, hst => by cases hst; simp [isVal] at hu
  | n + 1, h, h', arr, key, u, hh, harr, hkey, hu, hcl, hd, hst => by
    cases hst with
    | next hs hr =>
      cases hs with
      | indexC1 hs' => exact absurd hs' (value_no_step harr)
      | indexC2 _ hs' => exact absurd hs' (value_no_step hkey)
      | indexField _ hlk hget =>
        cases hr with
        | refl => exact hcl _ (hd.1 _ _ (lookup_mem_pair hlk)) _ hget
        | next hs2 _ => exact absurd hs2 (value_no_step (hh _ _ hget))
      | indexProto _ _ hlk hget =>
        have hp_old := hcl _ (hd.1 CallArguments.protoField _ (lookup_mem_pair hlk)) _ hget
        exact steps_indexAt_oldPublic hh (hh _ _ hget) hkey hu hcl hp_old hr
      | indexMissing _ _ _ =>
        cases hr with
        | refl => exact DirectOldPublic.of_undef
        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .undef = true))

/-- Evaluating `.writeAt f lhs rhs` where `rhs` is `DirectOldPublic` preserves
`OldPublicClosed W₀ h₀` and returns `.nul`. -/
theorem steps_writeAt_oldPublic {k n : Nat} {W₀ : WorldT k} {h₀ h h' : Heap} {f : PropKey}
    {lhs rhs u : Val} (hlhs : isVal lhs = true) (hrhs : isVal rhs = true) (hu : isVal u = true)
    (hcl : OldPublicClosed W₀ h₀ h) (hdr : DirectOldPublic W₀ h₀ rhs)
    (hst : HeapObservations.Steps n h (.writeAt f lhs rhs) h' u) :
    OldPublicClosed W₀ h₀ h' ∧ u = .nul := by
  cases hst with
  | refl => simp [isVal] at hu
  | next hs hr =>
    cases hs with
    | writeC1 hs' => exact absurd hs' (value_no_step hlhs)
    | writeC2 _ hs' => exact absurd hs' (value_no_step hrhs)
    | writeField _ _ =>
      cases hr with
      | refl => exact ⟨hcl.of_set hdr, rfl⟩
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))

/-! ## Closed public location sets (`ClosedPublic`) and `PreservesClosedPublic` -/

/-- A `(fn, recv)` pair whose invocation returns a `PublicValue` at any exit
world/heap typed by `HeapOk`. -/
def PublicGetPair (fn recv : Val) : Prop :=
  ∀ (m k' : Nat) (W' : WorldT k') (h1 h2 : Heap) (args : List Val) (u : Val),
    HeapOk k' W' h2 →
    HeapObservations.Steps m h1 (.invoke fn recv args) h2 u → isVal u = true →
    PublicValue W' h2 u

/-- A module-confined payload container (`Map`, `WeakMap`, `Set`): evaluating
`.readAt (.str "get") v` yields a `PublicGetPair`. -/
def PublicContainer (v : Val) : Prop :=
  ∀ (m : Nat) (h1 h2 : Heap) (fn : Val),
    HeapObservations.Steps m h1 (.readAt (.str "get") v) h2 fn → isVal fn = true →
    PublicGetPair fn v

/-- A module-confined depth-2 nested container (`WeakMap<K, Map<K2, V>>`):
evaluating `.readAt (.str "get") v` yields a `fn` whose invocation returns a
`PublicContainer`. -/
def PublicNestedContainer (v : Val) : Prop :=
  ∀ (m : Nat) (h1 h2 : Heap) (fn : Val),
    HeapObservations.Steps m h1 (.readAt (.str "get") v) h2 fn → isVal fn = true →
    ∀ (m' : Nat) (h3 h4 : Heap) (args : List Val) (u : Val),
      HeapObservations.Steps m' h3 (.invoke fn v args) h4 u → isVal u = true →
      PublicContainer u

theorem DirectIn.mono {Cl₁ Cl₂ : Nat → Prop} (hsub : ∀ l, Cl₁ l → Cl₂ l) {v : Val}
    (hv : DirectIn Cl₁ v) : DirectIn Cl₂ v :=
  ⟨fun k l h => hsub l (hv.1 k l h),
   fun s h => hsub s (hv.2.1 s h),
   fun ls l hse hm => hsub l (hv.2.2 ls l hse hm)⟩

theorem DirectIn.of_inert {Cl : Nat → Prop} {v : Val} (hi : Inert allC v) : DirectIn Cl v := by
  refine ⟨fun key l h => ?_, fun s h => ?_, fun ls l hse hm => ?_⟩
  · cases v <;> simp [fieldsOf] at h
    rename_i fs c oid
    cases fs with
    | nil => cases h
    | cons p ps =>
      have hhead := hi.1 (.key p.1)
      simp [next, fieldsOf, List.lookup] at hhead
  · have h0 := hi.1 .view; simp only [next] at h0; rw [h] at h0; cases h0
  · obtain ⟨i, hi'⟩ := List.getElem?_of_mem hm
    have h0 := hi.1 (.cell i); simp only [next, hse, hi'] at h0; cases h0

theorem DirectIn.of_undef {Cl : Nat → Prop} : DirectIn Cl .undef :=
  ⟨fun _ _ h => by simp [fieldsOf] at h,
   fun _ h => by simp [HeapKnowledge.descriptorSpine] at h,
   fun _ _ h => by simp [spineEntries] at h⟩

theorem DirectIn.of_nul {Cl : Nat → Prop} : DirectIn Cl .nul :=
  ⟨fun _ _ h => by simp [fieldsOf] at h,
   fun _ h => by simp [HeapKnowledge.descriptorSpine] at h,
   fun _ _ h => by simp [spineEntries] at h⟩

theorem DirectIn.of_empty_fields {Cl : Nat → Prop} {v : Val}
    (hf : fieldsOf v = []) (hd : HeapKnowledge.descriptorSpine v = none)
    (hs : spineEntries v = none) : DirectIn Cl v := by
  refine ⟨fun _ _ h => ?_, fun _ h => ?_, fun _ _ h => ?_⟩
  · rw [hf] at h; cases h
  · rw [hd] at h; cases h
  · rw [hs] at h; cases h

theorem ClosedPublic.trunc {k m : Nat} (hle : m ≤ k) {W : WorldT k} {h : Heap} {Cl : Nat → Prop} :
    ClosedPublic (Verification.trunc m hle W) h Cl ↔ ClosedPublic W h Cl := by
  simp only [ClosedPublic, roleAt_trunc]

theorem ClosedPublic.union {k : Nat} {W : WorldT k} {h : Heap} {Cl₁ Cl₂ : Nat → Prop}
    (h1 : ClosedPublic W h Cl₁) (h2 : ClosedPublic W h Cl₂) :
    ClosedPublic W h (fun l => Cl₁ l ∨ Cl₂ l) :=
  ⟨fun l hl => hl.elim (h1.1 l) (h2.1 l),
   fun l hl => hl.elim (h1.2.1 l) (h2.2.1 l),
   fun m hm u hu => hm.elim
     (fun h1m => (h1.2.2 m h1m u hu).mono fun _ => Or.inl)
     (fun h2m => (h2.2.2 m h2m u hu).mono fun _ => Or.inr)⟩

theorem ClosedPublic.mono_keep {k₁ k₂ : Nat} {W₁ : WorldT k₁} {W₂ : WorldT k₂} {h₁ h₂ : Heap}
    {Cl : Nat → Prop} (hle : k₂ ≤ k₁) (hx : WExt (Verification.trunc k₂ hle W₁) W₂)
    (hgrow : h₁.length ≤ h₂.length) (hkeep : ∀ l, l < h₁.length → h₂[l]? = h₁[l]?)
    (hcl : ClosedPublic W₁ h₁ Cl) : ClosedPublic W₂ h₂ Cl :=
  ⟨fun l hl =>
     let ⟨r, hr, ho⟩ := hcl.1 l hl
     ⟨r, WExt_roleAt hx (by simpa [roleAt_trunc] using hr), ho⟩,
   fun l hl => Nat.lt_of_lt_of_le (hcl.2.1 l hl) hgrow,
   fun m hm u hu =>
     have hlt := hcl.2.1 m hm
     hcl.2.2 m hm u (by rwa [← hkeep m hlt])⟩

theorem ClosedPublic.of_set {k : Nat} {W : WorldT k} {h : Heap} {Cl : Nat → Prop}
    (hcl : ClosedPublic W h Cl) {loc : Nat} {v : Val} (hv : DirectIn Cl v) :
    ClosedPublic W (h.set loc v) Cl :=
  ⟨hcl.1, fun l hl => by simp [hcl.2.1 l hl], fun m hm u hu => by
    by_cases hml : m = loc
    · subst hml
      rw [List.getElem?_set_self (hcl.2.1 m hm)] at hu
      cases hu; exact hv
    · rw [List.getElem?_set_ne (Ne.symm hml)] at hu
      exact hcl.2.2 m hm u hu⟩

theorem ClosedPublic.of_entryPublic {k width : Nat} {mh : List Nat} {ρ : Env} {W₀ : WorldT k} {h₀ : Heap}
    (hok : HeapOk k W₀ h₀) (hep : EntryPublic width mh ρ W₀ h₀) :
    ∃ Cl : Nat → Prop, ClosedPublic W₀ h₀ Cl ∧ ∀ i, i < width → i ∉ mh → DirectIn Cl (ρ i) := by
  let Cl : Nat → Prop := fun l => l < h₀.length ∧ isConfined W₀ l = false
  have hlenW : (entries W₀).length = h₀.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have toCl : ∀ {v}, DirectNoConfined W₀ v → DirectIn Cl v := fun hd =>
    let conv : ∀ {l r}, roleAt W₀ l = some r → r.owner = none → Cl l := fun hr ho =>
      ⟨by have := roleAt_lt hr; omega, by simp [isConfined, hr, ho]⟩
    ⟨fun k l h => let ⟨r, hr, ho⟩ := hd.1 k l h; conv hr ho,
     fun s h => let ⟨r, hr, ho⟩ := hd.2.1 s h; conv hr ho,
     fun ls l hse hm => let ⟨r, hr, ho⟩ := hd.2.2 ls l hse hm; conv hr ho⟩
  refine ⟨Cl, ⟨fun l hl => ?_, fun _ hl => hl.1, fun m hm u hu => toCl (hep.1 m hm.1 hm.2 u hu)⟩,
    fun i hi hnm => toCl (hep.2 i hi hnm)⟩
  have hltR : l < (roles W₀).length := by rw [roles_length, hlenW]; exact hl.1
  obtain ⟨r, hr⟩ : ∃ r, roleAt W₀ l = some r := ⟨(roles W₀)[l], List.getElem?_eq_getElem hltR⟩
  have hnc := hl.2
  simp only [isConfined, hr, Option.any_some] at hnc
  exact ⟨r, hr, Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hnc)⟩

theorem ClosedPublic.of_all_public {k : Nat} {W : WorldT k} {h : Heap}
    (hall : ∀ l r, roleAt W l = some r → r.owner = none) (hok : HeapOk k W h) :
    ClosedPublic W h (fun l => l < h.length) := by
  have hlenW : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have hro : ∀ (v : Val), RefsOk W v → DirectIn (fun l => l < h.length) v := fun v href => by
    have hlt : ∀ {l r}, roleAt W l = some r → l < h.length := fun hr => by
      have := roleAt_lt hr; omega
    refine ⟨fun key l hkl => ?_, fun s hs => ?_, fun ls l hse hmem => ?_⟩
    · cases v with
      | objAt fs c oid =>
        have hsr : SlotRole key (roleAt W l) := href _ (TolerantFrames.Reach.slot_mem_refs (c := c) (i := oid) hkl)
        cases hr : roleAt W l with
        | none => rw [hr] at hsr; exact hsr.elim
        | some r => exact hlt hr
      | _ => simp [fieldsOf] at hkl
    · cases v with
      | objAt fs c oid =>
        cases c with
        | view s' f n =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hs; subst hs
          have hsr := href _ (by simp [refs] : Ref.view s' f n (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view s' f n) oid))
          obtain ⟨_, _, hr⟩ := hsr.2; exact hlt hr
        | _ => simp [HeapKnowledge.descriptorSpine] at hs
      | _ => simp [HeapKnowledge.descriptorSpine] at hs
    · cases v with
      | arr ls' =>
        simp only [spineEntries, Option.some.injEq] at hse; subst hse
        have hsr := href _ (by simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some l, hmem, rfl⟩ : Ref.elem l ∈ refs (.arr ls'))
        obtain ⟨_, hr⟩ := hsr; exact hlt hr
      | viewSpine f buf cs =>
        simp only [spineEntries, Option.some.injEq] at hse; subst hse
        obtain ⟨c, hc, heq⟩ := List.mem_map.mp hmem; cases heq
        have hsr := href _ (by simp only [refs, List.mem_cons, List.mem_map]; exact .inr ⟨l, hc, rfl⟩ : Ref.elem l ∈ refs (.viewSpine f buf cs))
        obtain ⟨_, hr⟩ := hsr; exact hlt hr
      | _ => simp [spineEntries] at hse
  refine ⟨fun l hl => ?_, fun _ hl => hl, fun m hm u hu => ?_⟩
  · have hltR : l < (roles W).length := by rw [roles_length, hlenW]; exact hl
    exact ⟨(roles W)[l], List.getElem?_eq_getElem hltR, hall l _ (List.getElem?_eq_getElem hltR)⟩
  · have hltR : m < (roles W).length := by rw [roles_length, hlenW]; exact hm
    obtain ⟨w, hw, hsh⟩ := hok.2 m (roles W)[m] (List.getElem?_eq_getElem hltR)
    rw [hu] at hw; cases hw
    exact hro u hsh.2

theorem ClosedPublic.readPath_directIn {k : Nat} {W : WorldT k} {h : Heap} {Cl : Nat → Prop}
    (hc : ClosedPublic W h Cl) :
    ∀ {p : List String} {v u : Val}, DirectIn Cl v →
      HeapKnowledge.readPath h v p = some u → DirectIn Cl u
  | [], _, _, hv, hr => by simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; exact hr ▸ hv
  | f :: rest, v, u, hv, hr => by
    cases v with
    | objAt fs _ _ =>
      simp only [HeapKnowledge.readPath] at hr
      cases hlk : fs.lookup (.str f) with
      | none => rw [hlk] at hr; cases hr
      | some l =>
        simp only [hlk] at hr
        cases hu : h[l]? with
        | none => simp [hu] at hr
        | some w =>
          simp only [hu] at hr
          exact hc.readPath_directIn (hc.2.2 l (hv.1 (.str f) l (by simpa [fieldsOf] using lookup_mem_pair hlk)) w hu) hr
    | _ => simp [HeapKnowledge.readPath] at hr

theorem ClosedPublic.spineCells_in {k : Nat} {W : WorldT k} {h : Heap} {Cl : Nat → Prop}
    (hc : ClosedPublic W h Cl) {v : Val} (hv : DirectIn Cl v) {l : Nat} (hm : some l ∈ spineCells h v) :
    Cl l := by
  have from_sp : ∀ {s : Nat}, Cl s → some l ∈ entriesAt h (some s) → Cl l := by
    intro s hs he
    simp only [entriesAt] at he
    cases hget : h[s]? with
    | none => rw [hget] at he; simp at he
    | some sv =>
      rw [hget] at he
      cases hse : spineEntries sv with
      | none => simp [hse] at he
      | some ls =>
        simp only [hse, Option.bind_some, Option.getD_some] at he
        exact (hc.2.2 s hs sv hget).2.2 ls l hse he
  simp only [spineCells, List.mem_append] at hm
  rcases hm with hm | hm
  · cases hlk : (fieldsOf v).lookup arraySpineKey with
    | none => rw [hlk] at hm; simp [entriesAt] at hm
    | some s => rw [hlk] at hm; exact from_sp (hv.1 arraySpineKey s (lookup_mem_pair hlk)) hm
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => rw [hd] at hm; simp [entriesAt] at hm
    | some s => rw [hd] at hm; exact from_sp (hv.2.1 s hd) hm

theorem DirectIn.elementsOf_in {Cl : Nat → Prop} {v : Val} (hv : DirectIn Cl v)
    {l : Nat} (hm : HeapKnowledge.elementsOf v = some l) : Cl l := by
  cases v with
  | objAt fs c oid =>
    simp only [HeapKnowledge.elementsOf] at hm
    cases hlk : fs.lookup arraySpineKey with
    | some s => rw [hlk] at hm; cases hm; exact hv.1 arraySpineKey l (by simpa [fieldsOf] using lookup_mem_pair hlk)
    | none =>
      rw [hlk] at hm
      cases c with
      | view s f n => cases hm; exact hv.2.1 l rfl
      | _ => simp at hm
  | _ => simp [HeapKnowledge.elementsOf] at hm

/-- Every concrete `Footprints.Region` rooted at a `DirectIn Cl` slot in a
`ClosedPublic W h Cl` state is disjoint from `isConfined W`. -/
theorem closedPublic_region_disjoint {k : Nat} {W : WorldT k} {h : Heap} {Cl : Nat → Prop} {ρ : Env} {x l : Nat}
    (hc : ClosedPublic W h Cl) (hnp : DirectIn Cl (ρ x))
    (r : Region) (hr : rootOf r = some x) (hmem : r.mem ρ h l = true) :
    isConfined W l = false := by
  have to_false : Cl l → isConfined W l = false := fun hcl =>
    let ⟨rl, hrl, ho⟩ := hc.1 l hcl
    by simp [isConfined, hrl, ho]
  apply to_false
  cases r with
  | viewBuffer _ _ | cls _ | all | allFields => simp [rootOf] at hr
  | field y key =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem, beq_iff_eq] at hmem
    exact hnp.1 key l (lookup_mem_pair hmem)
  | fields y =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem, List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter] at hmem
    obtain ⟨⟨key, l'⟩, ⟨hkl, _⟩, rfl⟩ := hmem
    exact hnp.1 key l' hkl
  | cells y =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem, List.contains_iff_mem] at hmem
    exact hc.spineCells_in hnp hmem
  | path y p key =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      rw [hrp] at hmem; simp only [beq_iff_eq] at hmem
      exact (hc.readPath_directIn hnp hrp).1 key l (lookup_mem_pair hmem)
  | pathFields y p =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      rw [hrp] at hmem
      simp only [List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter] at hmem
      obtain ⟨⟨key, l'⟩, ⟨hkl, _⟩, rfl⟩ := hmem
      exact (hc.readPath_directIn hnp hrp).1 key l' hkl
  | pathCells y p =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      rw [hrp] at hmem; simp only [List.contains_iff_mem] at hmem
      exact hc.spineCells_in (hc.readPath_directIn hnp hrp) hmem
  | spine y p =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      rw [hrp] at hmem; simp only [beq_iff_eq] at hmem
      exact (hc.readPath_directIn hnp hrp).elementsOf_in hmem
  | elemSpines y p =>
    simp [rootOf] at hr; subst hr
    simp only [Region.mem] at hmem
    cases hrp : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hrp] at hmem; cases hmem
    | some v =>
      simp only [hrp, List.any_eq_true] at hmem
      have hv := hc.readPath_directIn hnp hrp
      obtain ⟨o, ho, he⟩ := hmem
      cases o with
      | none => simp at he
      | some c =>
        have hc_in : Cl c := hc.spineCells_in hv ho
        cases hgc : h[c]? with
        | none => simp [hgc] at he
        | some u =>
          simp only [hgc, beq_iff_eq] at he
          exact (hc.2.2 c hc_in u hgc).1 arraySpineKey l (lookup_mem_pair he)

/-- Evaluating `.readAt f obj` where `obj` is `DirectIn Cl` in a `ClosedPublic W h Cl`
heap yields a `DirectIn Cl` value. -/
theorem steps_readAt_closedPublic {k : Nat} {W : WorldT k} {Cl : Nat → Prop} :
    ∀ {n : Nat} {h h' : Heap} {f : PropKey} {obj u : Val},
      HeapVals h → isVal obj = true → isVal u = true →
      ClosedPublic W h Cl → DirectIn Cl obj →
      HeapObservations.Steps n h (.readAt f obj) h' u → DirectIn Cl u
  | 0, _, _, _, _, _, _, _, hu, _, _, hst => by cases hst; simp [isVal] at hu
  | n + 1, h, h', f, obj, u, hh, hobj, hu, hcl, hd, hst => by
    cases hst with
    | next hs hr =>
      cases hs with
      | readC hs' => exact absurd hs' (value_no_step hobj)
      | readField hlk hget =>
        cases hr with
        | refl => exact hcl.2.2 _ (hd.1 f _ (lookup_mem_pair hlk)) _ hget
        | next hs2 _ => exact absurd hs2 (value_no_step (hh _ _ hget))
      | readProto _ hlk hget =>
        have hp_in := hcl.2.2 _ (hd.1 CallArguments.protoField _ (lookup_mem_pair hlk)) _ hget
        exact steps_readAt_closedPublic hh (hh _ _ hget) hu hcl hp_in hr
      | readMissing _ _ =>
        cases hr with
        | refl => exact DirectIn.of_undef
        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .undef = true))

/-- Evaluating `.elemAt arr idx` where `arr` is `DirectIn Cl` in a `ClosedPublic W h Cl`
heap yields a `DirectIn Cl` value. -/
theorem steps_elemAt_closedPublic {k n : Nat} {W : WorldT k} {Cl : Nat → Prop} {h h' : Heap}
    {arr idx u : Val} (hh : HeapVals h) (harr : isVal arr = true) (hidx : isVal idx = true) (hu : isVal u = true)
    (hcl : ClosedPublic W h Cl) (hd : DirectIn Cl arr)
    (hst : HeapObservations.Steps n h (.elemAt arr idx) h' u) : DirectIn Cl u := by
  cases hst with
  | refl => simp [isVal] at hu
  | next hs hr =>
    cases hs with
    | elemC1 hs' => exact absurd hs' (value_no_step harr)
    | elemC2 _ hs' => exact absurd hs' (value_no_step hidx)
    | @elemRead ls b l _ _ hlk hget =>
      cases hr with
      | refl =>
        have hmem : some l ∈ ls := by
          unfold elemLoc at hlk
          cases hi : indexOfBits b with
          | none => rw [hi] at hlk; cases hlk
          | some idx' =>
            rw [hi] at hlk; simp only [Option.bind_some] at hlk
            cases hg : ls[idx']? with
            | none => rw [hg] at hlk; cases hlk
            | some o =>
              rw [hg] at hlk
              cases o with
              | none => simp at hlk
              | some l' =>
                simp only [Option.bind_some, id_eq, Option.some.injEq] at hlk
                subst hlk; exact List.mem_of_getElem? hg
        exact hcl.2.2 l (hd.2.2 ls l rfl hmem) _ hget
      | next hs2 _ => exact absurd hs2 (value_no_step (hh _ _ hget))
    | elemAbsent _ =>
      cases hr with
      | refl => exact DirectIn.of_undef
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .undef = true))
    | @elemStr s b _ =>
      cases hr with
      | refl =>
        unfold codeUnitAt; split
        · exact DirectIn.of_undef
        · exact DirectIn.of_inert ⟨fun a => by cases a <;> rfl, rfl⟩
      | next hs2 _ =>
        have hvc : isVal (codeUnitAt s b) = true := by unfold codeUnitAt; split <;> rfl
        exact absurd hs2 (value_no_step hvc)

/-- Evaluating `.indexAt arr key` where `arr` is `DirectIn Cl` in a `ClosedPublic W h Cl`
heap yields a `DirectIn Cl` value. -/
theorem steps_indexAt_closedPublic {k : Nat} {W : WorldT k} {Cl : Nat → Prop} :
    ∀ {n : Nat} {h h' : Heap} {arr key u : Val},
      HeapVals h → isVal arr = true → isVal key = true → isVal u = true →
      ClosedPublic W h Cl → DirectIn Cl arr →
      HeapObservations.Steps n h (.indexAt arr key) h' u → DirectIn Cl u
  | 0, _, _, _, _, _, _, _, _, hu, _, _, hst => by cases hst; simp [isVal] at hu
  | n + 1, h, h', arr, key, u, hh, harr, hkey, hu, hcl, hd, hst => by
    cases hst with
    | next hs hr =>
      cases hs with
      | indexC1 hs' => exact absurd hs' (value_no_step harr)
      | indexC2 _ hs' => exact absurd hs' (value_no_step hkey)
      | indexField _ hlk hget =>
        cases hr with
        | refl => exact hcl.2.2 _ (hd.1 _ _ (lookup_mem_pair hlk)) _ hget
        | next hs2 _ => exact absurd hs2 (value_no_step (hh _ _ hget))
      | indexProto _ _ hlk hget =>
        have hp_in := hcl.2.2 _ (hd.1 CallArguments.protoField _ (lookup_mem_pair hlk)) _ hget
        exact steps_indexAt_closedPublic hh (hh _ _ hget) hkey hu hcl hp_in hr
      | indexMissing _ _ _ =>
        cases hr with
        | refl => exact DirectIn.of_undef
        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .undef = true))

/-- Evaluating `.writeAt f lhs rhs` where `rhs` is `DirectIn Cl` preserves
`ClosedPublic W h Cl` and returns `.nul`. -/
theorem steps_writeAt_closedPublic {k n : Nat} {W : WorldT k} {Cl : Nat → Prop} {h h' : Heap} {f : PropKey}
    {lhs rhs u : Val} (hlhs : isVal lhs = true) (hrhs : isVal rhs = true) (hu : isVal u = true)
    (hcl : ClosedPublic W h Cl) (hdr : DirectIn Cl rhs)
    (hst : HeapObservations.Steps n h (.writeAt f lhs rhs) h' u) :
    ClosedPublic W h' Cl ∧ u = .nul := by
  cases hst with
  | refl => simp [isVal] at hu
  | next hs hr =>
    cases hs with
    | writeC1 hs' => exact absurd hs' (value_no_step hlhs)
    | writeC2 _ hs' => exact absurd hs' (value_no_step hrhs)
    | writeField _ _ =>
      cases hr with
      | refl => exact ⟨hcl.of_set hdr, rfl⟩
      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))

end Verification.ModuleOwnership
