module

public import Verification.Semantics.Footprints.ClosedFootprints

@[expose] public section

/-! # Rebasing a step's frame to the invocation's entry

A step's frame is read at the step's own positions `σ`, in the heap the step
starts in. The enclosing invocation's frame is read at its entry values
`ρ₀`, in its entry heap `h₀`. **Rebasing** maps each region of the step to
regions of the entry by checked evidence: a position's value is the value an
entry path reads (`link`), and a path read from it at the step's heap reads
the same value at the entry heap (`agree`). A class region and a cell are
read in themselves. A spine at a position's path whose location, where it
has one, is at or above the entry heap's length (`fresh`, `FreshIfSpine`) is
no entry location and rebases to none. A field at a nonempty path widens to
its key's class and element cells to the value class, by the step heap's
contents categories (`HeapCategories`); a field of a position's own value
and own locations without evidence become `all`. `Post.compose_at` composes an entry
frame so far with the step's frame through it: the one composition of a
body's steps (FOOTPRINTS.md, "Argument-path spine regions"). -/
namespace Verification.Footprints

/-- Resolving a concatenated path is resolving its suffix from the prefix's value. -/
theorem readPath_append (h : Heap) (x : Val) (p q : List String) :
    HeapKnowledge.readPath h x (p ++ q) =
      (HeapKnowledge.readPath h x p).bind (fun v => HeapKnowledge.readPath h v q) := by
  induction p generalizing x with
  | nil => rfl
  | cons f p ih =>
    cases x <;> simp only [List.cons_append, HeapKnowledge.readPath, Option.bind_none]
    rename_i fs code oid
    split
    · split
      · exact ih _
      · rfl
    · rfl

/-! ## Categories of a well-formed heap

The class a location's contents have follows from the reference to it: a
field location holds contents of its key's class (`keyClass`, the array
spine key's location holds an array spine), a spine's listed cell holds no
spine, and a typed array's descriptor names a view spine. On a
well-formed heap these hold of every value the heap holds (`HeapCategories`,
`HeapOk.categories`), so of every value read at a nonempty path; a value at
an empty path is a position's own, whose references the heap does not
vouch for. -/

/-- **Contents categories of a heap's own values**: each field location of
a value the heap holds has contents of its key's class, each cell a spine
of the heap lists (`spineEntries`) holds no spine, and the spine a typed
array's descriptor names holds a view spine. -/
structure HeapCategories (h : Heap) : Prop where
  fields : ∀ (l₀ : Nat) (v : Val) (k : PropKey) (l : Nat) (u : Val), h[l₀]? = some v →
    (fieldsOf v).lookup k = some l → h[l]? = some u → (keyClass k).selects u = true
  cells : ∀ (s : Nat) (ls : List (Option Nat)) (l : Nat) (u : Val), h[s]?.bind spineEntries = some ls →
    some l ∈ ls → h[l]? = some u → isArr u = false
  views : ∀ (l₀ : Nat) (fs : List (PropKey × Nat)) (i s : Nat) (f : ViewFormat) (n : Nat) (u : Val),
    h[l₀]? = some (.viewAt fs i s f n) → h[s]? = some u → Selector.views.selects u = true

/-- A well-formed heap's contents have valid references. -/
theorem HeapOk.contents_refs {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h) {l : Nat} {v : Val}
    (hv : h[l]? = some v) : RefsOk W v := by
  have hl : l < (roles W).length := by
    have := (List.getElem?_eq_some_iff.mp hv).1
    rw [hok.1.1] at this; simpa using this
  obtain ⟨u, hu, -, hr⟩ := hok.2 l (roles W)[l] (List.getElem?_eq_getElem hl)
  rw [hv] at hu; cases hu
  exact hr

/-- A valid value's field location has the role its key demands. -/
theorem slotRole_of_refs {k' : Nat} {W : WorldT k'} {v : Val} (hr : RefsOk W v) {k : PropKey} {l : Nat}
    (hl : (fieldsOf v).lookup k = some l) : SlotRole k (roleAt W l) := by
  cases v <;> simp only [fieldsOf, List.lookup_nil, reduceCtorEq] at hl
  rename_i fs c i
  have hmem : Ref.slot k l ∈ objRefs fs i := by
    simp only [objRefs, List.mem_cons, List.mem_map, reduceCtorEq, false_or]
    have hkl : (k, l) ∈ fs := by
      clear hr
      induction fs with
      | nil => simp at hl
      | cons p fs ih =>
        rcases p with ⟨k', l'⟩
        by_cases hk : k = k'
        · subst hk; simp [List.lookup] at hl; subst hl; simp
        · have : fs.lookup k = some l := by
            simpa [List.lookup, show (k == k') = false from by simpa using hk] using hl
          simp [ih this]
    exact ⟨(k, l), hkl, rfl⟩
  have hin : Ref.slot k l ∈ refs (.objAt fs c i) := by
    cases c <;> simp only [refs, List.mem_append] <;> simp [hmem]
  simpa [RefOk] using hr _ hin

/-- **A well-formed heap's categories.** -/
theorem HeapOk.categories {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h) : HeapCategories h where
  fields l₀ v k l u hv hl hu := by
    have hs := slotRole_of_refs (HeapOk.contents_refs hok hv) hl
    cases hr : roleAt W l with
    | none => rw [hr] at hs; cases hs
    | some r =>
      rw [hr] at hs
      obtain ⟨u', hu', hc, -⟩ := hok.2 l r hr
      rw [hu] at hu'; cases hu'
      unfold keyClass
      cases r with
      | mk b o =>
        cases b with
        | spine f =>
          cases f with
          | array =>
            obtain ⟨ls, rfl⟩ := hc; simp [SlotRole] at hs
            simp [hs, Selector.selects, Selector.arrays, Selector.has, contentsCategory]
          | view N _ _ => simp [SlotRole] at hs
        | field _ | cell _ =>
          simp only [SlotRole] at hs
          obtain ⟨rfl, hs⟩ := hs
          simp only [hs, ite_false]
          cases u <;> simp_all [Cat, isSourceVal, Selector.selects, Selector.values, Selector.has, contentsCategory]
        | elem | identity => simp [SlotRole] at hs
  cells s ls l u hs hl hu := by
    obtain ⟨⟨o, hr⟩, -⟩ := hok.entries_cells hs hl
    obtain ⟨u', hu', hc, -⟩ := hok.2 l _ hr
    rw [hu] at hu'; cases hu'
    cases u <;> simp_all [Cat, isSourceVal, isArr]
  views l₀ fs i s f n u hv hu := by
    have hr := HeapOk.contents_refs hok hv
    have hin : Ref.view s f n (fs.lookup arraySpineKey).isNone ∈ refs (.viewAt fs i s f n) := by
      simp [refs]
    obtain ⟨buf, o, hrole⟩ := (hr _ hin).2
    obtain ⟨u', hu', hc, -⟩ := hok.2 s _ hrole
    rw [hu] at hu'; cases hu'
    obtain ⟨cs, rfl, -⟩ := hc
    rfl

/-- A read at a nonempty path is the contents of a heap location. -/
theorem readPath_contents {h : Heap} : ∀ {p : List String} {x v : Val}, p ≠ [] →
    HeapKnowledge.readPath h x p = some v → ∃ l : Nat, h[l]? = some v := by
  intro p
  induction p with
  | nil => intro _ _ hp; exact absurd rfl hp
  | cons f p ih =>
    intro x v _ hr
    cases x <;> simp only [HeapKnowledge.readPath, reduceCtorEq] at hr
    split at hr
    · rename_i l _
      split at hr
      · rename_i u hu
        cases p with
        | nil => simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; subst hr; exact ⟨l, hu⟩
        | cons g q => exact ih (by simp) hr
      · cases hr
    · cases hr

/-- The cells a value's spine lists hold no spine. -/
theorem HeapCategories.elems {h : Heap} (hc : HeapCategories h) {v : Val} {l : Nat} {u : Val}
    (hm : some l ∈ spineCells h v) (hu : h[l]? = some u) : isArr u = false := by
  have entries : ∀ o, some l ∈ entriesAt h o → isArr u = false := by
    intro o ho
    cases o with
    | none => simp [entriesAt] at ho
    | some s =>
      simp only [entriesAt] at ho
      cases ht : h[s]?.bind spineEntries with
      | none => rw [ht] at ho; simp at ho
      | some ls => rw [ht] at ho; exact hc.cells s ls l u ht ho hu
  rcases List.mem_append.mp hm with hm | hm
  · exact entries _ hm
  · exact entries _ hm

/-! ## Rebasing -/

/-- Whether every entry of `Φ` whose intrinsic category overlaps spines keeps
changes within `extend`: array spines only append cells and view spines are
unchanged, so every entry spine cell stays a spine cell (`spinesExtendOnly_preserves_spineCells`). -/
def Footprint.spinesExtendOnly (Φ : Footprint) : Bool :=
  Φ.all fun e => e.1.cats.disjoint .spines || e.2.le .extend

theorem Footprint.spinesExtendOnly_preserves_spineCells {Φ : Footprint} {ρ₀ : Env} {h₀ h : Heap}
    (hs : Φ.spinesExtendOnly = true) (hcat : ClassOk intrinsicClasses ρ₀ h₀) (hp : Post Φ ρ₀ h₀ h)
    {l : Nat} (hm : isSpineCell h₀ l = true) : isSpineCell h l = true := by
  obtain ⟨v₀, hv₀_mem, hv₀_sp⟩ := List.any_eq_true.mp hm
  obtain ⟨s, hs_lt, rfl⟩ := List.getElem_of_mem hv₀_mem
  have hs₀ : h₀[s]? = some h₀[s] := List.getElem?_eq_getElem hs_lt
  obtain ⟨v, hv, ha⟩ := hp.2 s h₀[s] hs₀
  have hmem_h : v ∈ h := List.mem_of_getElem? hv
  cases hsp : spineEntries h₀[s] with
  | none => rw [hsp] at hv₀_sp; cases hv₀_sp
  | some ls₀ =>
    rw [hsp] at hv₀_sp
    have hcontain : some l ∈ ls₀ := List.contains_iff_mem.mp hv₀_sp
    rcases ha with rfl | ⟨e, he, hem, hch⟩
    · exact List.any_eq_true.mpr ⟨h₀[s], hmem_h, by simp [hsp, hcontain]⟩
    · have hle : e.2.le .extend = true := by
        have hall := List.all_eq_true.mp hs e he
        simp only [Bool.or_eq_true] at hall
        rcases hall with hdisj | hle
        · have hcls := hcat e.1 e.1.cats s rfl hem hs_lt
          simp only [Region.mem, hs₀] at hcls
          have hsp_sel : Selector.spines.selects h₀[s] = true := by
            generalize hu : h₀[s] = u at hsp ⊢
            cases u <;> simp [spineEntries, Selector.selects, Selector.spines, Selector.has, contentsCategory] at hsp ⊢
          have hfalse := Selector.selects_disjoint hdisj hcls
          rw [hsp_sel] at hfalse; cases hfalse
        · exact hle
      cases hv₀_eq : h₀[s] with
      | arr ms =>
        rw [hv₀_eq] at hsp hch
        simp only [spineEntries, Option.some.injEq] at hsp; subst hsp
        obtain ⟨more, rfl, -, -⟩ := hch.spine_extended hle
        exact List.any_eq_true.mpr ⟨.arr (ms ++ more), hmem_h, by simp [spineEntries, List.mem_append, hcontain]⟩
      | viewSpine f buf cs =>
        rw [hv₀_eq] at hsp hch
        simp only [spineEntries, Option.some.injEq] at hsp; subst hsp
        have rfl_v := hch.extend_view hle
        subst rfl_v
        exact List.any_eq_true.mpr ⟨.viewSpine f buf cs, hmem_h, by simp [spineEntries]; simpa using hcontain⟩
      | _ => rw [hv₀_eq] at hsp; simp [spineEntries] at hsp

/-- The evidence of a rebasing: for a step position, the entry position and
path whose read at the entry heap is its value; the step position's paths
whose read at the step's heap is its read at the entry heap; the positions and
paths whose value's spine, where it has one, is fresh; the positions and paths
whose element cells are all fresh (`FreshCells`); the positions and paths whose
element cells came from the entry heap (`CellsFrom`); positions holding either
an entry path with cell provenance or a fresh array region (`OrFreshPath`);
whether non-spine field locations at the step cannot be entry spine cells
(`allFieldsOk`); whether prior steps keep all spines within `extend`
(`spinesExtendOnly`); and an optional hint to widen linked non-spine fields
directly to `allFields` (`widenToAllFields`). -/
structure RebaseEvidence where
  link : Nat → Option (Nat × List String)
  agree : Nat → List String → Bool
  fresh : Nat → List String → Bool := fun _ _ => false
  freshCells : Nat → List String → Bool := fun _ _ => false
  cellsFrom : Nat → List String → Bool := fun _ _ => false
  orFreshPath : Nat → Option (Nat × List String) := fun _ => none
  allFieldsOk : Bool := false
  spinesExtendOnly : Bool := false
  widenToAllFields : Region → Bool := fun _ => false

/-- **Selected-location freshness of a spine slot**: where the value has a
`[]` slot, its location is at least `b`. It reads no heap; a value with no
such slot (`null`, a number, an object of no spine field) meets it. -/
def FreshIfSpine (b : Nat) (v : Tm) : Prop :=
  ∀ s, (fieldsOf v).lookup arraySpineKey = some s → b ≤ s

/-- **Disjunctive provenance or freshness**: `v` is either the value read at
entry path `(xVal, q)` with cell provenance (`CellsFrom h₀ h v`), or a fresh
array whose spine (if any) and every element cell are at or above `h₀.length`.
Covers nullable lazy allocation (`arr ??= zeros(n); arr[i] = v`). -/
def OrFreshPath (h₀ h : Heap) (xVal : Val) (q : List String) (v : Val) : Prop :=
  (HeapKnowledge.readPath h₀ xVal q = some v ∧ CellsFrom h₀ h v) ∨
    (FreshIfSpine h₀.length v ∧ FreshCells h₀.length h v)

theorem FreshAt.ifSpine {b : Nat} {v : Tm} (h : FreshAt b v) : FreshIfSpine b v := by
  obtain ⟨s, hs, hle⟩ := h
  intro s' hs'
  rw [spineOf_lookup hs] at hs'
  cases hs'
  exact hle

/-- The evidence holds of the step's positions `σ` at heap `h`, against the
entry values `ρ₀` at the entry heap `h₀`; and the step's state satisfies the
intrinsic category bounds (`intrinsicClasses`). -/
structure RebaseOk (ev : RebaseEvidence) (σ ρ₀ : Env) (h₀ h : Heap) : Prop where
  link : ∀ s x q, ev.link s = some (x, q) → HeapKnowledge.readPath h₀ (ρ₀ x) q = some (σ s)
  agree : ∀ s p, ev.agree s p = true → ∀ v, HeapKnowledge.readPath h (σ s) p = some v →
    HeapKnowledge.readPath h₀ (σ s) p = some v
  fresh : ∀ s p, ev.fresh s p = true → ∀ v, HeapKnowledge.readPath h (σ s) p = some v →
    FreshIfSpine h₀.length v
  freshCells : ∀ s p, ev.freshCells s p = true → ∀ v, HeapKnowledge.readPath h (σ s) p = some v →
    FreshCells h₀.length h v := by intro _ _ hf; cases hf
  cellsFrom : ∀ s p, ev.cellsFrom s p = true → ∀ v, HeapKnowledge.readPath h (σ s) p = some v →
    CellsFrom h₀ h v := by intro _ _ hf; cases hf
  orFreshPath : ∀ s x q, ev.orFreshPath s = some (x, q) →
    OrFreshPath h₀ h (ρ₀ x) q (σ s) := by intro _ _ _ hf; cases hf
  categories : ClassOk intrinsicClasses σ h
  nonSpineField : ev.allFieldsOk = true → ∀ (r : Region) (l : Nat), r.isNonSpineField = true →
    r.mem σ h l = true → l < h₀.length → isSpineCell h₀ l = false
  preserveSpineCells : ev.spinesExtendOnly = true → ∀ (l : Nat), l < h₀.length →
    isSpineCell h₀ l = true → isSpineCell h l = true

/-- A region selecting the spine at a path of a position, where the
evidence states that spine fresh, at any path depth. -/
def RebaseEvidence.freshPath (ev : RebaseEvidence) (s : Nat) (p : List String) (k : PropKey) : Bool :=
  k == arraySpineKey && ev.fresh s p

/-- A fresh path's spine selects no location of the entry heap. -/
theorem RebaseOk.fresh_path {ev σ ρ₀ h₀ h} (hk : RebaseOk ev σ ρ₀ h₀ h) {s p k l}
    (hf : ev.freshPath s p k = true) (hm : (Region.path s p k).mem σ h l = true) : h₀.length ≤ l := by
  simp only [RebaseEvidence.freshPath, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨rfl, hf⟩ := hf
  simp only [Region.mem] at hm
  split at hm
  · rename_i v hv
    exact hk.fresh s p hf v hv l (by simpa using hm)
  · cases hm

/-- Whether a step position's path is read at the entry heap as at the
step's: the empty path always. -/
def RebaseEvidence.reads (ev : RebaseEvidence) (s : Nat) (p : List String) : Bool :=
  p.isEmpty || ev.agree s p

/-- A path read from a linked position, where it agrees, as a path from the
entry position. -/
def RebaseEvidence.path (ev : RebaseEvidence) (s : Nat) (p : List String) : Option (Nat × List String) :=
  if ev.reads s p then (ev.link s).map fun (x, q) => (x, q ++ p) else none

/-- **Rebasing** a region read at the step's positions and heap into regions
read at the entry's (the note, §6, rebasing): a class region and `all` to
themselves; a fresh selected spine to none; a field, field locations, or
selected spine at a path the evidence links to the entry, to that entry path;
unlinked (or explicitly widened) non-spine field regions to `allFields` when
`allFieldsOk` holds; `allFields` to `allFields` when prior steps keep spines
within `extend` (`spinesExtendOnly`), else `.cls .values`; any other region to
its intrinsic category class (`Region.cats`). -/
def rebase (ev : RebaseEvidence) : Region → List Region
  | .field s k =>
    if ev.freshPath s [] k then []
    else if k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.field s k) then [.allFields]
    else match ev.path s [] with
      | some (x, q) => [.path x q k]
      | none =>
        if k == arraySpineKey then
          match ev.orFreshPath s with
          | some (x, q) => [.path x q k]
          | none => [.cls (keyClass k)]
        else if ev.allFieldsOk then [.allFields]
        else [.cls (keyClass k)]
  | .fields s =>
    if ev.allFieldsOk && ev.widenToAllFields (.fields s) then [.allFields]
    else match ev.path s [] with
      | some (x, q) => [.pathFields x q]
      | none => if ev.allFieldsOk then [.allFields] else [.cls .values]
  | .path s p k =>
    if ev.freshPath s p k then []
    else if k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.path s p k) then [.allFields]
    else match ev.path s p with
      | some (x, q) => [.path x q k]
      | none =>
        if p.isEmpty && k == arraySpineKey then
          match ev.orFreshPath s with
          | some (x, q) => [.path x q k]
          | none => [.cls (keyClass k)]
        else if k != arraySpineKey && ev.allFieldsOk then [.allFields]
        else [.cls (keyClass k)]
  | .pathFields s p =>
    if ev.allFieldsOk && ev.widenToAllFields (.pathFields s p) then [.allFields]
    else match ev.path s p with
      | some (x, q) => [.pathFields x q]
      | none => if ev.allFieldsOk then [.allFields] else [.cls .values]
  | .cls c => [.cls c]
  | .allFields => if ev.spinesExtendOnly then [.allFields] else [.cls .values]
  | .cells s =>
    if ev.freshCells s [] then []
    else match ev.path s [] with
    | some (x, q) => if ev.cellsFrom s [] then [.pathCells x q] else [.cls .values]
    | none => match ev.orFreshPath s with
      | some (x, q) => [.pathCells x q]
      | none => [.cls .values]
  | .pathCells s p =>
    if ev.freshCells s p then []
    else match ev.path s p with
    | some (x, q) => if ev.cellsFrom s p then [.pathCells x q] else [.cls .values]
    | none => if p.isEmpty then match ev.orFreshPath s with
      | some (x, q) => [.pathCells x q]
      | none => [.cls .values]
      else [.cls .values]
  | .all => [.all]
  | .spine s p => match ev.path s p with
    | some (x, q) => [.spine x q]
    | none => [.cls .spines]
  | .elemSpines _ _ => [.cls .arrays]
  | .viewBuffer _ _ => [.cls .views]

def rebaseAll (ev : RebaseEvidence) (Ψ : Footprint) : Footprint :=
  Ψ.flatMap fun e => (rebase ev e.1).map (·, e.2)

/-- A path the evidence rebases reads, at the entry heap from the entry
position, the value it reads at the step's heap from the step position. -/
theorem RebaseOk.path {ev σ ρ₀ h₀ h} (hk : RebaseOk ev σ ρ₀ h₀ h) {s p x q v}
    (he : ev.path s p = some (x, q)) (hv : HeapKnowledge.readPath h (σ s) p = some v) :
    HeapKnowledge.readPath h₀ (ρ₀ x) q = some v := by
  unfold RebaseEvidence.path at he
  split at he
  · rename_i hr
    cases hl : ev.link s with
    | none => rw [hl] at he; cases he
    | some xq =>
      obtain ⟨x', q'⟩ := xq
      rw [hl] at he
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h₀v : HeapKnowledge.readPath h₀ (σ s) p = some v := by
        simp only [RebaseEvidence.reads, Bool.or_eq_true, List.isEmpty_iff] at hr
        rcases hr with rfl | hr
        · simpa [HeapKnowledge.readPath] using hv
        · exact hk.agree s p hr v hv
      rw [readPath_append, hk.link s x' q' hl]
      simpa using h₀v
  · cases he

/-- **Fresh-spine erasure erases the spine's own location only** (without cell
freshness or cell provenance evidence): a selected spine's cells rebase to the
value class, and a class region, the all-views one among them, to itself,
whatever the evidence states fresh. Only a `[]` field location the evidence
states fresh is erased. -/
theorem rebase_erases_spine_only (ev : RebaseEvidence)
    (hfc : ∀ s p, ev.freshCells s p = false) (hcf : ∀ s p, ev.cellsFrom s p = false)
    (hof : ∀ s, ev.orFreshPath s = none) (s : Nat) (p : List String) (c : Selector) :
    rebase ev (.cells s) = [.cls .values] ∧ rebase ev (.pathCells s p) = [.cls .values] ∧
      rebase ev (.cls c) = [.cls c] ∧ ∀ k, rebase ev (.path s p k) = [] → k = arraySpineKey := by
  refine ⟨?_, ?_, rfl, fun k hk => ?_⟩
  · simp only [rebase, hfc, Bool.false_eq_true, ite_false, hcf, hof]
    split <;> simp
  · simp only [rebase, hfc, Bool.false_eq_true, ite_false, hcf, hof]
    split <;> simp
  · by_cases hf : ev.freshPath s p k = true
    · simp only [RebaseEvidence.freshPath, Bool.and_eq_true, beq_iff_eq] at hf
      exact hf.1
    · simp only [rebase, hf, Bool.false_eq_true, ite_false, hof] at hk
      split at hk
      · cases hk
      · split at hk
        · cases hk
        · split at hk
          · cases hk
          · split at hk <;> cases hk

/-- A location of the step's heap in a region is in the region's intrinsic
class at the entry heap, or an entry of the first action at `any` covers it. -/
private theorem cats_back {Φp ρ₀ σ h₀ h l} (hp : Post Φp ρ₀ h₀ h) (hcat : ClassOk intrinsicClasses σ h)
    (hl : l < h₀.length) {r : Region} (hm : r.mem σ h l = true) :
    (∃ s ∈ [Region.cls r.cats], s.mem ρ₀ h₀ l = true) ∨ ∃ e ∈ Φp, e.1.mem ρ₀ h₀ l = true ∧ e.2 = .any := by
  have hlh : l < h.length := Nat.lt_of_lt_of_le hl hp.1
  have hcls : (Region.cls r.cats).mem ρ₀ h l = true := by
    simpa [Region.mem] using hcat r r.cats l rfl hm hlh
  rcases cls_back (ρ := ρ₀) hp hl hcls with h | h
  · exact .inl ⟨.cls r.cats, List.mem_singleton_self _, h⟩
  · exact .inr h

/-- A location of the step's heap whose intrinsic category is `values` and
which is not a spine cell in the entry heap lies in `allFields` at the entry
heap, or an entry of `Φp` at `any` covers it. -/
private theorem allFields_back {Φp ρ₀ σ h₀ h l} (hp : Post Φp ρ₀ h₀ h) (hcat : ClassOk intrinsicClasses σ h)
    (hl : l < h₀.length) {r : Region} (hc : r.cats = .values) (hm : r.mem σ h l = true)
    (hns : isSpineCell h₀ l = false) :
    (∃ s ∈ [Region.allFields], s.mem ρ₀ h₀ l = true) ∨ ∃ e ∈ Φp, e.1.mem ρ₀ h₀ l = true ∧ e.2 = .any := by
  rcases cats_back hp hcat hl hm with ⟨s, hs, hsm⟩ | h
  · simp only [List.mem_singleton] at hs; subst hs
    rw [hc] at hsm
    simp only [Region.mem] at hsm
    split at hsm
    · rename_i v hv
      refine .inl ⟨.allFields, List.mem_singleton_self _, ?_⟩
      simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
      simpa [Selector.selects_values] using hsm
    · cases hsm
  · exact .inr h

theorem rebase_sound {Φp ρ₀ σ h₀ h ev l} (hp : Post Φp ρ₀ h₀ h) (hk : RebaseOk ev σ ρ₀ h₀ h)
    (hl : l < h₀.length) :
    ∀ {r : Region}, r.mem σ h l = true →
    (∃ s ∈ rebase ev r, s.mem ρ₀ h₀ l = true) ∨ ∃ e ∈ Φp, e.1.mem ρ₀ h₀ l = true ∧ e.2 = .any := by
  intro r hm
  cases r with
  | field s k =>
    by_cases hf : ev.freshPath s [] k = true
    · have := hk.fresh_path hf (by simpa using hm)
      omega
    simp only [Bool.not_eq_true] at hf
    by_cases hw : (k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.field s k)) = true
    · simp only [Bool.and_eq_true, bne_iff_ne] at hw
      have hcats : (Region.field s k).cats = .values := by simp [Region.cats, keyClass, hw.1.1]
      have hns : isSpineCell h₀ l = false :=
        hk.nonSpineField hw.1.2 (.field s k) l (by simp [Region.isNonSpineField, hw.1.1]) hm hl
      simpa [rebase, hf, hw.1.1, hw.1.2, hw.2] using allFields_back hp hk.categories hl hcats hm hns
    · simp only [Bool.not_eq_true] at hw
      cases he : ev.path s [] with
      | none =>
        by_cases hka : k == arraySpineKey
        · have hkeq : k = arraySpineKey := beq_iff_eq.mp hka
          cases ho : ev.orFreshPath s with
          | none =>
            simpa [rebase, hf, hw, he, hka, ho, Region.cats] using cats_back hp hk.categories hl hm
          | some xq =>
            obtain ⟨x, q⟩ := xq
            rcases hk.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
            · refine .inl ⟨.path x q k, by simp [rebase, hf, hw, he, hka, ho], ?_⟩
              simp only [Region.mem, hrp]
              simpa [Region.mem] using hm
            · have := hfsp l (by simpa [Region.mem, hkeq] using hm)
              omega
        · have hkf : (k == arraySpineKey) = false := Bool.eq_false_iff.mpr hka
          have hne : k ≠ arraySpineKey := by intro h; exact hka (beq_iff_eq.mpr h)
          cases ha : ev.allFieldsOk with
          | true =>
            have hcats : (Region.field s k).cats = .values := by simp [Region.cats, keyClass, hne]
            have hns : isSpineCell h₀ l = false :=
              hk.nonSpineField ha (.field s k) l (by simp [Region.isNonSpineField, hne]) hm hl
            simpa [rebase, hf, hw, he, hkf, ha] using allFields_back hp hk.categories hl hcats hm hns
          | false =>
            simpa [rebase, hf, hw, he, hkf, ha, Region.cats] using cats_back hp hk.categories hl hm
      | some xq =>
        obtain ⟨x, q⟩ := xq
        refine .inl ⟨.path x q k, by simp [rebase, hf, hw, he], ?_⟩
        simp only [Region.mem, hk.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
        simpa [Region.mem] using hm
  | fields s =>
    by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.fields s)) = true
    · simp only [Bool.and_eq_true] at hw
      have hns : isSpineCell h₀ l = false := hk.nonSpineField hw.1 (.fields s) l rfl hm hl
      simpa [rebase, hw.1, hw.2] using allFields_back hp hk.categories hl rfl hm hns
    · simp only [Bool.not_eq_true] at hw
      cases he : ev.path s [] with
      | none =>
        cases ha : ev.allFieldsOk with
        | true =>
          have hns : isSpineCell h₀ l = false := hk.nonSpineField ha (.fields s) l rfl hm hl
          simpa [rebase, hw, he, ha] using allFields_back hp hk.categories hl rfl hm hns
        | false =>
          simpa [rebase, hw, he, ha, Region.cats] using cats_back hp hk.categories hl hm
      | some xq =>
        obtain ⟨x, q⟩ := xq
        refine .inl ⟨.pathFields x q, by simp [rebase, hw, he], ?_⟩
        simp only [Region.mem, hk.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
        simpa [Region.mem] using hm
  | path s p k =>
    have hf : ev.freshPath s p k = false := by
      cases hfs : ev.freshPath s p k
      · rfl
      · have := hk.fresh_path hfs hm
        omega
    by_cases hw : (k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.path s p k)) = true
    · simp only [Bool.and_eq_true, bne_iff_ne] at hw
      have hcats : (Region.path s p k).cats = .values := by simp [Region.cats, keyClass, hw.1.1]
      have hns : isSpineCell h₀ l = false :=
        hk.nonSpineField hw.1.2 (.path s p k) l (by simp [Region.isNonSpineField, hw.1.1]) hm hl
      simpa [rebase, hf, hw.1.1, hw.1.2, hw.2] using allFields_back hp hk.categories hl hcats hm hns
    · simp only [Bool.not_eq_true] at hw
      cases he : ev.path s p with
      | none =>
        by_cases hpka : (p.isEmpty && (k == arraySpineKey)) = true
        · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hpka
          obtain ⟨rfl, rfl⟩ := hpka
          cases ho : ev.orFreshPath s with
          | none =>
            simpa [rebase, hf, hw, he, ho, Region.cats] using cats_back hp hk.categories hl hm
          | some xq =>
            obtain ⟨x, q⟩ := xq
            rcases hk.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
            · refine .inl ⟨.path x q arraySpineKey, by simp [rebase, hf, he, ho], ?_⟩
              simp only [Region.mem, hrp]
              simpa [Region.mem, HeapKnowledge.readPath] using hm
            · have := hfsp l (by simpa [Region.mem, HeapKnowledge.readPath] using hm)
              omega
        · have hpf : (p.isEmpty && (k == arraySpineKey)) = false := Bool.eq_false_iff.mpr hpka
          by_cases ha : (k != arraySpineKey && ev.allFieldsOk) = true
          · simp only [Bool.and_eq_true, bne_iff_ne] at ha
            have hcats : (Region.path s p k).cats = .values := by simp [Region.cats, keyClass, ha.1]
            have hns : isSpineCell h₀ l = false :=
              hk.nonSpineField ha.2 (.path s p k) l (by simp [Region.isNonSpineField, ha.1]) hm hl
            simpa [rebase, hf, hw, he, hpf, ha.1, ha.2] using allFields_back hp hk.categories hl hcats hm hns
          · simp only [Bool.not_eq_true] at ha
            simpa [rebase, hf, hw, he, hpf, ha, Region.cats] using cats_back hp hk.categories hl hm
      | some xq =>
        obtain ⟨x, q⟩ := xq
        refine .inl ⟨.path x q k, by simp [rebase, hf, hw, he], ?_⟩
        simp only [Region.mem] at hm ⊢
        split at hm
        · rename_i v hv; rw [hk.path he hv]; exact hm
        · cases hm
  | pathFields s p =>
    by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.pathFields s p)) = true
    · simp only [Bool.and_eq_true] at hw
      have hns : isSpineCell h₀ l = false := hk.nonSpineField hw.1 (.pathFields s p) l rfl hm hl
      simpa [rebase, hw.1, hw.2] using allFields_back hp hk.categories hl rfl hm hns
    · simp only [Bool.not_eq_true] at hw
      cases he : ev.path s p with
      | none =>
        cases ha : ev.allFieldsOk with
        | true =>
          have hns : isSpineCell h₀ l = false := hk.nonSpineField ha (.pathFields s p) l rfl hm hl
          simpa [rebase, hw, he, ha] using allFields_back hp hk.categories hl rfl hm hns
        | false =>
          simpa [rebase, hw, he, ha, Region.cats] using cats_back hp hk.categories hl hm
      | some xq =>
        obtain ⟨x, q⟩ := xq
        refine .inl ⟨.pathFields x q, by simp [rebase, hw, he], ?_⟩
        simp only [Region.mem] at hm ⊢
        split at hm
        · rename_i v hv; rw [hk.path he hv]; exact hm
        · cases hm
  | cls c =>
    rcases cls_back (ρ := ρ₀) hp hl (by simpa [Region.mem] using hm) with h | h
    · exact .inl ⟨.cls c, by simp [rebase], h⟩
    · exact .inr h
  | allFields =>
    cases hs : ev.spinesExtendOnly with
    | true =>
      have hns_h : isSpineCell h l = false := by
        simp only [Region.mem] at hm
        split at hm
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm; exact hm.2
        · cases hm
      have hns : isSpineCell h₀ l = false := by
        cases h0 : isSpineCell h₀ l
        · rfl
        · have := hk.preserveSpineCells hs l hl h0
          rw [this] at hns_h; cases hns_h
      simpa [rebase, hs] using allFields_back hp hk.categories hl rfl hm hns
    | false =>
      simpa [rebase, hs, Region.cats] using cats_back hp hk.categories hl hm
  | cells s =>
    by_cases hfc : ev.freshCells s [] = true
    · have := hk.freshCells s [] hfc (σ s) rfl l (List.contains_iff_mem.mp (by simpa [Region.mem] using hm))
      omega
    simp only [Bool.not_eq_true] at hfc
    cases he : ev.path s [] with
    | some xq =>
      obtain ⟨x, q⟩ := xq
      by_cases hcf : ev.cellsFrom s [] = true
      · refine .inl ⟨.pathCells x q, by simp [rebase, hfc, he, hcf], ?_⟩
        have hrp := hk.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)
        have hfrom := hk.cellsFrom s [] hcf (σ s) rfl l (List.contains_iff_mem.mp (by simpa [Region.mem] using hm)) hl
        simp [Region.mem, hrp, hfrom]
      · simp only [Bool.not_eq_true] at hcf
        simpa [rebase, hfc, he, hcf, Region.cats] using cats_back hp hk.categories hl hm
    | none =>
      cases ho : ev.orFreshPath s with
      | none =>
        simpa [rebase, hfc, he, ho, Region.cats] using cats_back hp hk.categories hl hm
      | some xq =>
        obtain ⟨x, q⟩ := xq
        rcases hk.orFreshPath s x q ho with ⟨hrp, hfrom⟩ | ⟨-, hfcells⟩
        · refine .inl ⟨.pathCells x q, by simp [rebase, hfc, he, ho], ?_⟩
          have hmem₀ := hfrom l (List.contains_iff_mem.mp (by simpa [Region.mem] using hm)) hl
          simp [Region.mem, hrp, hmem₀]
        · have := hfcells l (List.contains_iff_mem.mp (by simpa [Region.mem] using hm))
          omega
  | pathCells s p =>
    by_cases hfc : ev.freshCells s p = true
    · simp only [Region.mem] at hm
      split at hm
      · rename_i v hv
        have := hk.freshCells s p hfc v hv l (List.contains_iff_mem.mp hm)
        omega
      · cases hm
    simp only [Bool.not_eq_true] at hfc
    cases he : ev.path s p with
    | some xq =>
      obtain ⟨x, q⟩ := xq
      by_cases hcf : ev.cellsFrom s p = true
      · refine .inl ⟨.pathCells x q, by simp [rebase, hfc, he, hcf], ?_⟩
        simp only [Region.mem] at hm ⊢
        split at hm
        · rename_i v hv
          rw [hk.path he hv]
          exact List.contains_iff_mem.mpr (hk.cellsFrom s p hcf v hv l (List.contains_iff_mem.mp hm) hl)
        · cases hm
      · simp only [Bool.not_eq_true] at hcf
        simpa [rebase, hfc, he, hcf, Region.cats] using cats_back hp hk.categories hl hm
    | none =>
      by_cases hpe : p.isEmpty = true
      · have hpNil : p = [] := List.isEmpty_iff.mp hpe
        subst hpNil
        cases ho : ev.orFreshPath s with
        | none =>
          simpa [rebase, hfc, he, ho, Region.cats] using cats_back hp hk.categories hl hm
        | some xq =>
          obtain ⟨x, q⟩ := xq
          rcases hk.orFreshPath s x q ho with ⟨hrp, hfrom⟩ | ⟨-, hfcells⟩
          · refine .inl ⟨.pathCells x q, by simp [rebase, hfc, he, ho], ?_⟩
            have hmem₀ := hfrom l (List.contains_iff_mem.mp (by simpa [Region.mem, HeapKnowledge.readPath] using hm)) hl
            simp [Region.mem, hrp, hmem₀]
          · have := hfcells l (List.contains_iff_mem.mp (by simpa [Region.mem, HeapKnowledge.readPath] using hm))
            omega
      · simp only [Bool.not_eq_true] at hpe
        simpa [rebase, hfc, he, hpe, Region.cats] using cats_back hp hk.categories hl hm
  | all => exact .inl ⟨.all, by simp [rebase], by simpa [Region.mem] using hl⟩
  | spine s p =>
    cases he : ev.path s p with
    | none =>
      simpa [rebase, he, Region.cats] using cats_back hp hk.categories hl hm
    | some xq =>
      obtain ⟨x, q⟩ := xq
      refine .inl ⟨.spine x q, by simp [rebase, he], ?_⟩
      simp only [Region.mem] at hm ⊢
      split at hm
      · rename_i v hv; rw [hk.path he hv]; exact hm
      · cases hm
  | elemSpines s p =>
    simpa [rebase, Region.cats] using cats_back hp hk.categories hl hm
  | viewBuffer s p =>
    simpa [rebase, Region.cats] using cats_back hp hk.categories hl hm

/-- **Composition at the step's positions.** An entry frame so far, a step's
frame at its own positions and heap, the rebasing evidence, and an inclusion
justified by class evidence valid at the entry heap give the next entry
frame. With `σ = ρ₀` and the identity link it is `Post.compose` at a step
reading no path. -/
theorem Post.compose_at {Φp Ψ Φq : Footprint} {cl ρ₀ σ h₀ h h' ev}
    (hp : Post Φp ρ₀ h₀ h) (hn : Post Ψ σ h h') (hk : RebaseOk ev σ ρ₀ h₀ h)
    (hle : Footprint.le cl (Φp ++ rebaseAll ev Ψ) Φq = true) (hc : ClassOk cl ρ₀ h₀) :
    Post Φq ρ₀ h₀ h' := by
  refine ⟨Nat.le_trans hp.1 hn.1, fun l v₀ hv₀ => ?_⟩
  have hl := (List.getElem?_eq_some_iff.mp hv₀).1
  have hb : h₀.length ≤ h.length := hp.1
  obtain ⟨v₁, hv₁, ha₁⟩ := hp.2 l v₀ hv₀
  obtain ⟨v₂, hv₂, ha₂⟩ := hn.2 l v₁ hv₁
  refine ⟨v₂, hv₂, Allowed.mono hle hc hl ?_⟩
  have viaAny : ∀ e ∈ Φp, e.1.mem ρ₀ h₀ l = true → e.2 = .any →
      Allowed (Φp ++ rebaseAll ev Ψ) ρ₀ h₀ l v₀ v₂ := fun e hm hem hany =>
    .inr ⟨e, List.mem_append_left _ hm, hem, by rw [hany]; trivial⟩
  have stepEntry : ∀ e ∈ Ψ, e.1.mem σ h l = true →
      (∃ s, (s, e.2) ∈ rebaseAll ev Ψ ∧ s.mem ρ₀ h₀ l = true) ∨
        ∃ e' ∈ Φp, e'.1.mem ρ₀ h₀ l = true ∧ e'.2 = .any := by
    intro e hem hm
    rcases rebase_sound hp hk hl hm with ⟨s, hs, hsm⟩ | h
    · exact .inl ⟨s, List.mem_flatMap.mpr ⟨e, hem, List.mem_map.mpr ⟨s, hs, rfl⟩⟩, hsm⟩
    · exact .inr h
  rcases ha₁ with rfl | ⟨e₁, he₁, hm₁, hh₁⟩
  · rcases ha₂ with rfl | ⟨e₂, he₂, hm₂, hh₂⟩
    · exact .inl rfl
    · rcases stepEntry e₂ he₂ hm₂ with ⟨s, hs, hsm⟩ | ⟨e', he', hm', hany⟩
      · exact .inr ⟨(s, e₂.2), List.mem_append_right _ hs, hsm, hh₂.lower hb⟩
      · exact viaAny e' he' hm' hany
  · rcases ha₂ with rfl | ⟨e₂, he₂, hm₂, hh₂⟩
    · exact .inr ⟨e₁, List.mem_append_left _ he₁, hm₁, hh₁⟩
    · rcases stepEntry e₂ he₂ hm₂ with ⟨s, hs, hsm⟩ | ⟨e', he', hm', hany⟩
      · have hseq := hh₁.seq hb hh₂
        rcases Change.max_cases e₁.2 e₂.2 with hmax | hmax
        · exact .inr ⟨e₁, List.mem_append_left _ he₁, hm₁, by rw [← hmax]; exact hseq⟩
        · exact .inr ⟨(s, e₂.2), List.mem_append_right _ hs, hsm, by rw [← hmax]; exact hseq⟩
      · exact viaAny e' he' hm' hany

end Verification.Footprints
