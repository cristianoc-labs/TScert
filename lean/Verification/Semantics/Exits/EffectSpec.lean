module

public import Verification.Semantics.Footprints.RegionBounds

@[expose] public section

/-! # Layered closed effect specifications

A closed effect specification (`EffectSpec`) states a list of `(EffectRegion, Change)`
entries and a default change `dflt` (`else`) for locations no entry covers.
`EffectRegion` layers declared reach (`reach x acc`, `x.**`) alongside concrete
`Footprints.Region` entries (`base r`) without expanding `Footprints.Region` or
`ExitSchema`.

- Every entry in `acc : List AccPath` records an access path (field names and
  `"[*]"` array-element steps), the string field keys declared at that path, and
  whether the value at that path is an array or typed array (`array = true`).
- `AccPath.prefixClosed` checks that every non-empty path step in `acc` is
  declared by its prefix entry, and that no sentinel key (`"[*]"`, `"[]"`) occurs
  in `keys`. Under `prefixClosed`, keeping every location in `reach x acc` keeps
  the reach set itself invariant (`reachMem_stable`).
- `EffectSpec.bnd` takes the largest change (`Change.max`) among entries covering
  a location, or `dflt` when none covers it; `EffectSpec.Holds` requires the heap
  to grow and every old location to change within `bnd`.
- `EffectSpec.renameM` performs sound partial renaming (`holds_renameM`), raising
  `dflt` and every kept entry by the maximum change of dropped unmapped entries.
- `EffectSpec.covers` checks effect entailment (`covers_sound`) using region
  inclusion and disjointness by location kinds and keys (`RegionBounds`). -/
namespace Verification.CallEffects
open Verification Footprints

/-! ## Data types -/

/-- One node of a type-directed declared-reach tree `Acc(T)`:
`path` is the sequence of steps from the root (field names and `"[*]"` for
array elements), `keys` are the declared own string field names at that path,
and `array` marks whether the type at that path is an array or typed array. -/
structure AccPath where
  path : List String
  keys : List String
  array : Bool
  deriving DecidableEq, Repr

/-- A region in a closed effect specification: either a concrete footprint
region (`base`), the declared reach of a position (`reach`), module-private
confined state (`modState`, `"@state"`), or world-role object fields and
closure cells (`fields`, `"fields"`). -/
inductive EffectRegion where
  | base (r : Region)
  | reach (x : Nat) (acc : List AccPath)
  | modState
  | fields
  deriving DecidableEq, Repr

/-- Whether location `l` has an object-field or closure-cell role (non-spine,
non-element, non-identity). Invariant under `WExt` and `trunc`. -/
def _root_.Verification.isFieldLoc {k : Nat} (W : WorldT k) (l : Nat) : Bool :=
  match roleAt W l with
  | some r => match r.base with
    | .field _ | .cell _ => true
    | _ => false
  | none => false

/-- Every direct data reference of `v` (own fields, typed-array descriptor spine,
and spine entries — excluding closure captures `codeVals`) lies in `Cl`. -/
def _root_.Verification.ModuleOwnership.DirectIn (Cl : Nat → Prop) (v : Val) : Prop :=
  (∀ key l, (key, l) ∈ Footprints.fieldsOf v → Cl l) ∧
  (∀ s, HeapKnowledge.descriptorSpine v = some s → Cl s) ∧
  (∀ ls l, spineEntries v = some ls → some l ∈ ls → Cl l)

/-- A closed set `Cl` of public (`owner = none`) allocated locations in `(W, h)`:
every `l ∈ Cl` is allocated in `h` with `owner = none` in `W`, and holds a value
whose direct data references stay in `Cl`. -/
def _root_.Verification.ModuleOwnership.ClosedPublic {k : Nat} (W : WorldT k) (h : Heap) (Cl : Nat → Prop) : Prop :=
  (∀ l, Cl l → ∃ r, roleAt W l = some r ∧ r.owner = none) ∧
  (∀ l, Cl l → l < h.length) ∧
  (∀ m, Cl m → ∀ u, h[m]? = some u → Verification.ModuleOwnership.DirectIn Cl u)

/-- A value whose reachable data subgraph in `(W, h)` lies in some closed public set. -/
def _root_.Verification.ModuleOwnership.PublicValue {k : Nat} (W : WorldT k) (h : Heap) (v : Val) : Prop :=
  ∃ Cl : Nat → Prop, Verification.ModuleOwnership.ClosedPublic W h Cl ∧ Verification.ModuleOwnership.DirectIn Cl v

/-- Conditional preservation of closed public reachability across a call:
for every closed public set `Cl` covering receiver `r` and actuals `args`,
there is an extending closed public set `Cl'` (`∀ l, Cl l → Cl' l`) covering
the exit state `(V, h')` and return value `ret`. -/
def _root_.Verification.ModuleOwnership.PreservesClosedPublic {j m : Nat} (U : WorldT j) (h : Heap)
    (r : Tm) (args : List Tm) (V : WorldT m) (h' : Heap) (ret : Val) : Prop :=
  ∀ Cl : Nat → Prop, Verification.ModuleOwnership.ClosedPublic U h Cl →
    Verification.ModuleOwnership.DirectIn Cl r →
    (∀ a ∈ args, Verification.ModuleOwnership.DirectIn Cl a) →
    ∃ Cl' : Nat → Prop, (∀ l, Cl l → Cl' l) ∧
      Verification.ModuleOwnership.ClosedPublic V h' Cl' ∧
      Verification.ModuleOwnership.DirectIn Cl' ret

@[simp] theorem _root_.Verification.isFieldLoc_trunc {k j} (h : j ≤ k) (W : WorldT k) (l : Nat) :
    isFieldLoc (trunc j h W) l = isFieldLoc W l := by
  simp [isFieldLoc]

/-- World-derived per-location predicates consumed by `EffectSpec`:
`modLoc` selects module-confined locations (`isConfined W`) and
`fieldLoc` selects object-field and closure-cell locations (`isFieldLoc W`). -/
structure WorldPreds where
  modLoc : Nat → Bool := fun _ => false
  fieldLoc : Nat → Bool := fun _ => false

/-- The canonical `WorldPreds` of a world `W`. -/
def WorldPreds.ofWorld {k : Nat} (W : WorldT k) : WorldPreds :=
  ⟨isConfined W, isFieldLoc W⟩

/-- Whether `wp.fieldLoc` is sound with respect to `W`'s field/cell roles. -/
def WorldPreds.FieldOk {k : Nat} (W : WorldT k) (wp : WorldPreds) : Prop :=
  ∀ l, wp.fieldLoc l = true → isFieldLoc W l = true

theorem WorldPreds.fieldOk_ofWorld {k : Nat} (W : WorldT k) : (WorldPreds.ofWorld W).FieldOk W :=
  fun _ h => h

theorem isFieldLoc_role {k : Nat} {W : WorldT k} {l : Nat} (h : isFieldLoc W l = true) :
    ∃ role, roleAt W l = some role ∧ KindSet.fieldsAndCells.contains role.kind = true := by
  unfold isFieldLoc at h
  cases hr : roleAt W l with
  | none => rw [hr] at h; cases h
  | some role =>
    rw [hr] at h
    refine ⟨role, rfl, ?_⟩
    cases hb : role.base <;> simp [hb, Role.kind, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells] at h ⊢

/-- A closed effect specification: explicit region/change entries plus a default
change `dflt` (`else`) for every location not covered by any entry. -/
structure EffectSpec where
  entries : List (EffectRegion × Change)
  dflt : Change := .keep
  deriving DecidableEq, Repr

/-! ## Declared reach well-formedness and membership -/

/-- The maximum of a list of changes, `keep` for the empty list. -/
def maxChanges (cs : List Change) : Change := cs.foldr Change.max .keep

/-- Every declared field key appearing anywhere in a reach tree. -/
def AccPath.allKeys (acc : List AccPath) : List String :=
  acc.flatMap (·.keys)

/-- Whether any node of a reach tree is an array / typed array. -/
def AccPath.hasArray (acc : List AccPath) : Bool :=
  acc.any (·.array)

/-- Whether any node of a reach tree declares at least one field key. -/
def AccPath.hasField (acc : List AccPath) : Bool :=
  acc.any fun e => !e.keys.isEmpty

/-- The location kinds that locations in `reach x acc` may have. -/
def AccPath.bound (acc : List AccPath) : KindSet :=
  { field := AccPath.hasField acc
    cell := AccPath.hasField acc
    elem := AccPath.hasArray acc
    arraySpine := AccPath.hasArray acc
    viewSpine := AccPath.hasArray acc
    identity := false }

/-- Whether a reach tree `acc` is well-formed and prefix-closed:
no entry declares the sentinel keys `"[*]"` or `"[]"`, and every non-empty path
`p ++ [step]` has a parent entry at `p` declaring `step` (or `array = true` for
`"[*]"`). -/
def AccPath.prefixClosed (acc : List AccPath) : Bool :=
  acc.all fun e =>
    !(e.keys.contains "[*]") &&
    !(e.keys.contains "[]") &&
    match e.path.reverse with
    | [] => true
    | step :: revParent =>
      let parent := revParent.reverse
      acc.any fun e' =>
        e'.path == parent &&
        if step == "[*]" then e'.array else e'.keys.contains step

/-- One step from a value `v` along a declared-reach path: `"[*]"` reads all
present element cells of `v`'s spines; any other string reads the own field
under that string key. -/
def stepVal (h : Heap) (step : String) (v : Val) : List Val :=
  if step == "[*]" then
    (spineCells h v).filterMap fun o => o.bind fun l => h[l]?
  else
    match (fieldsOf v).lookup (.str step) with
    | some l => match h[l]? with | some u => [u] | none => []
    | none => []

/-- Values reachable from `v` in `h` along the step sequence `p`. -/
def reachVals (h : Heap) (v : Val) (p : List String) : List Val :=
  p.foldl (fun vs step => vs.flatMap (stepVal h step)) [v]

/-- Heap locations directly owned by value `u` according to reach node `e`:
its declared string fields plus, when `e.array = true`, its array/view spine
slots and present element cells. -/
def accEntryLocs (h : Heap) (e : AccPath) (u : Val) : List Nat :=
  let fLocs := e.keys.filterMap fun f => (fieldsOf u).lookup (.str f)
  let aLocs :=
    if e.array then
      ((fieldsOf u).lookup arraySpineKey).toList ++
      (HeapKnowledge.descriptorSpine u).toList ++
      (spineCells h u).filterMap id
    else []
  fLocs ++ aLocs

/-- Whether location `l` belongs to the declared reach of `ρ x` under `acc` in
heap `h`. -/
def reachMem (acc : List AccPath) (ρ : Env) (h : Heap) (x l : Nat) : Bool :=
  acc.any fun e => (reachVals h (ρ x) e.path).any fun u => (accEntryLocs h e u).contains l

/-! ## `EffectRegion` operations -/

def EffectRegion.mem (wp : WorldPreds) (ρ : Env) (h : Heap) : EffectRegion → Nat → Bool
  | .base r, l => r.mem ρ h l
  | .reach x acc, l => reachMem acc ρ h x l
  | .modState, l => wp.modLoc l
  | .fields, l => wp.fieldLoc l

/-- Whether every position named by `r` is at most `n`. -/
def EffectRegion.belowRow (n : Nat) : EffectRegion → Bool
  | .base (.field x _) | .base (.fields x) | .base (.cells x) | .base (.viewBuffer x _)
  | .base (.path x _ _) | .base (.pathFields x _) | .base (.pathCells x _)
  | .base (.spine x _) | .base (.elemSpines x _) | .reach x _ => decide (x ≤ n)
  | .base (.cls _) | .base .all | .base .allFields | .modState | .fields => true

/-- Partial renaming of a concrete `Footprints.Region` along `sub`. -/
def renameBaseRegionM (sub : Nat → Option Nat) : Region → Option Region
  | .field x k => (sub x).map (Region.field · k)
  | .fields x => (sub x).map Region.fields
  | .cells x => (sub x).map Region.cells
  | .viewBuffer x p => (sub x).map (Region.viewBuffer · p)
  | .path x p k => (sub x).map (Region.path · p k)
  | .pathFields x p => (sub x).map (Region.pathFields · p)
  | .pathCells x p => (sub x).map (Region.pathCells · p)
  | .spine x p => (sub x).map (Region.spine · p)
  | .elemSpines x p => (sub x).map (Region.elemSpines · p)
  | .cls c => some (.cls c)
  | .all => some .all
  | .allFields => some .allFields

/-- Partial renaming of an `EffectRegion` along `sub`. -/
def EffectRegion.renameM (sub : Nat → Option Nat) : EffectRegion → Option EffectRegion
  | .base r => (renameBaseRegionM sub r).map .base
  | .reach x acc => (sub x).map (EffectRegion.reach · acc)
  | .modState => some .modState
  | .fields => some .fields

/-- Location-kind bound of an `EffectRegion`. -/
def EffectRegion.bound : EffectRegion → KindSet
  | .base r => r.bound
  | .reach _ acc => AccPath.bound acc
  | .modState => KindSet.all
  | .fields => KindSet.fieldsAndCells

/-- Whether every `reach` tree in `r` is prefix-closed. -/
def EffectRegion.wf : EffectRegion → Bool
  | .base _ => true
  | .reach _ acc => AccPath.prefixClosed acc
  | .modState => true
  | .fields => true

/-- Whether a concrete `Footprints.Region` `r` is provably disjoint from a
declared reach `reach x acc` by location kinds or fixed field keys. -/
def regionDisjointReach (r : Region) (acc : List AccPath) : Bool :=
  (r.bound.inter (AccPath.bound acc)).isEmpty ||
  match r.key? with
  | some (.str k) => !(AccPath.allKeys acc).contains k
  | some (.sym _) => true
  | none => false

/-- Whether a concrete `Footprints.Region` `r` is provably disjoint from an
`EffectRegion` `R` at any well-formed state (even across different valid
environments). -/
def EffectRegion.disjointBase (r : Region) : EffectRegion → Bool
  | .base b => boundQuery.disjoint r b
  | .reach _ acc => regionDisjointReach r acc
  | .modState => false
  | .fields => (r.bound.inter KindSet.fieldsAndCells).isEmpty

/-- Whether two `EffectRegion`s are provably disjoint at any well-formed state. -/
def EffectRegion.disjoint : EffectRegion → EffectRegion → Bool
  | .base r, R => R.disjointBase r
  | R, .base r => R.disjointBase r
  | .reach _ acc₁, .reach _ acc₂ =>
    ((AccPath.bound acc₁).inter (AccPath.bound acc₂)).isEmpty
  | .fields, .reach _ acc | .reach _ acc, .fields =>
    (KindSet.fieldsAndCells.inter (AccPath.bound acc)).isEmpty
  | .modState, _ => false
  | _, .modState => false
  | .fields, .fields => false

/-- Whether a concrete key `k` is declared at path `a` in `acc` (treating `"[]"`
as the array spine key when `array = true`). -/
def declaresAt (acc : List AccPath) (a : List String) : PropKey → Bool
  | .str f => acc.any fun e => e.path == a && ((f == "[]" && e.array) || e.keys.contains f)
  | .sym _ => false

/-- Whether a concrete `Footprints.Region` `r` rooted at the same position as
`reach x acc` is syntactically included in `reach x acc`. -/
def baseSubReach (r : Region) (x : Nat) (acc : List AccPath) : Bool :=
  match r with
  | .field y k => y == x && declaresAt acc [] k
  | .path y p k => y == x && !(p.contains "[*]") && declaresAt acc p k
  | .spine y p => y == x && !(p.contains "[*]") && acc.any fun e => e.path == p && e.array
  | .cells y => y == x && acc.any fun e => e.path == [] && e.array
  | .pathCells y p => y == x && !(p.contains "[*]") && acc.any fun e => e.path == p && e.array
  | .elemSpines y p => y == x && !(p.contains "[*]") && acc.any fun e => e.path == p ++ ["[*]"] && e.array
  | .fields _ | .pathFields _ _ | .viewBuffer _ _ | .cls _ | .all | .allFields => false

/-- Sufficient syntactic inclusion between `EffectRegion`s. -/
def EffectRegion.sub : EffectRegion → EffectRegion → Bool
  | .base r₁, .base r₂ =>
    r₁ == r₂ || Region.sub intrinsicClasses r₁ r₂ ||
    match r₁, r₂ with
    | .path x [] k, .field y k' | .field x k, .path y [] k' => x == y && k == k'
    | .pathFields x [], .fields y | .fields x, .pathFields y [] => x == y
    | .pathCells x [], .cells y | .cells x, .pathCells y [] => x == y
    | _, _ => false
  | .base r₁, .reach x acc => baseSubReach r₁ x acc
  | .reach x₁ acc₁, .reach x₂ acc₂ => x₁ == x₂ && acc₁ == acc₂
  | .reach _ _, .base .all => true
  | .reach _ _, .base _ => false
  | .modState, .modState => true
  | .modState, .base .all => true
  | .modState, _ => false
  | _, .modState => false
  | .fields, .fields => true
  | .fields, .base .all => true
  | .fields, _ => false
  | _, .fields => false

/-! ## `EffectSpec` operations -/

/-- The canonical module-state-only closed effect specification (`{ "@state": "any" }`). -/
def EffectSpec.modStateOnly : EffectSpec := ⟨[(.modState, .any)], .keep⟩

/-- Whether `spec` mentions `.modState` with any change above `.keep`. -/
def EffectSpec.hasModState (spec : EffectSpec) : Bool :=
  spec.entries.any fun (R, c) => R == .modState && c != .keep

/-- Whether `spec` modifies at most module-private confined state (`@state`)
and keeps every non-confined location. -/
def EffectSpec.isModStateOnly (spec : EffectSpec) : Bool :=
  spec.dflt == .keep && spec.entries.all fun (R, c) => R == .modState || c == .keep

/-- Lift a concrete `Footprint` to an `EffectSpec` with default `keep`. -/
def EffectSpec.ofFootprint (Φ : Footprint) : EffectSpec :=
  ⟨Φ.map fun (r, c) => (.base r, c), .keep⟩

/-- The list of changes of entries in `spec` that cover `l` at `(wp, ρ, h)`. -/
def EffectSpec.cov (spec : EffectSpec) (wp : WorldPreds) (ρ : Env) (h : Heap) (l : Nat) : List Change :=
  (spec.entries.filter fun e => e.1.mem wp ρ h l).map Prod.snd

/-- The change `spec` permits at location `l` (read at `(wp, ρ, h)`): the
largest covering entry's change, or `spec.dflt` when no entry covers `l`. -/
def EffectSpec.bnd (spec : EffectSpec) (wp : WorldPreds) (ρ : Env) (h : Heap) (l : Nat) : Change :=
  match spec.cov wp ρ h l with
  | [] => spec.dflt
  | cs => maxChanges cs

/-- What `spec` requires of a heap transition `h₀ → h` at `(wp, ρ)`:
the heap does not shrink and every location of `h₀` changes within `spec.bnd`. -/
def EffectSpec.Holds (spec : EffectSpec) (wp : WorldPreds) (ρ : Env) (h₀ h : Heap) : Prop :=
  h₀.length ≤ h.length ∧
    ∀ l v, h₀[l]? = some v → ∃ v', h[l]? = some v' ∧ (spec.bnd wp ρ h₀ l).Holds h₀.length v v'

/-- Whether every position named by `spec` is at most `n`. -/
def EffectSpec.belowRow (n : Nat) (spec : EffectSpec) : Bool :=
  spec.entries.all fun e => e.1.belowRow n

/-- Whether every `reach` tree in `spec` is prefix-closed. -/
def EffectSpec.wf (spec : EffectSpec) : Bool :=
  spec.entries.all fun e => e.1.wf

/-- Sound partial renaming of an `EffectSpec` along `sub`: entries whose region
cannot be mapped are dropped, and `dflt` together with every kept entry is
raised by the maximum change of all dropped entries. -/
def EffectSpec.renameM (sub : Nat → Option Nat) (spec : EffectSpec) : EffectSpec :=
  let droppedMax := spec.entries.foldr (fun e acc =>
    match e.1.renameM sub with
    | some _ => acc
    | none => e.2.max acc) .keep
  let kept := spec.entries.filterMap fun e =>
    (e.1.renameM sub).map fun r' => (r', e.2.max droppedMax)
  ⟨kept, spec.dflt.max droppedMax⟩

/-- Partial renaming for binding the receiver and `n` leading actuals
(`Effect.drop n`): positions `x > n` shift down to `x - n`; positions `≤ n`
become unmapped. -/
def dropSub (n : Nat) (x : Nat) : Option Nat :=
  if n < x then some (x - n) else none

def EffectSpec.drop (n : Nat) (spec : EffectSpec) : EffectSpec :=
  spec.renameM (dropSub n)

/-- Sufficient check that `s₁` entails `s₂` (`EffectSpec.covers_sound`). -/
def EffectSpec.covers (s₁ s₂ : EffectSpec) : Bool :=
  s₁ == s₂ ||
  (s₁.entries.all (fun (r₁, c₁) =>
    s₂.entries.any (fun (r₂, c₂) => r₁.sub r₂ && c₁.le c₂) ||
    (c₁.le s₂.dflt && s₂.entries.all fun (r₂, c₂) => c₁.le c₂ || r₁.disjoint r₂)) &&
   s₁.dflt.le s₂.dflt &&
   s₂.entries.all fun (r₂, c₂) =>
     s₁.dflt.le c₂ || s₁.entries.any fun (r₁, _) => r₂.sub r₁)

/-! ## Helper lemmas on `maxChanges` and `Change` -/

private theorem change_le_refl (c : Change) : c.le c = true := by
  cases c <;> rfl

private theorem change_le_trans {a b c : Change} (h₁ : a.le b = true) (h₂ : b.le c = true) : a.le c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [Change.le, Change.rank]

private theorem change_le_max_iff {a b c : Change} : (a.max b).le c = true ↔ a.le c = true ∧ b.le c = true := by
  cases a <;> cases b <;> cases c <;> decide

private theorem change_max_keep_right (c : Change) : c.max .keep = c := by
  cases c <;> rfl

private theorem change_keep_le (c : Change) : Change.keep.le c = true := by
  cases c <;> rfl

private theorem change_le_any (c : Change) : c.le .any = true := by
  cases c <;> rfl

theorem maxChanges_ge_mem : ∀ {cs : List Change} {c : Change}, c ∈ cs → c.le (maxChanges cs) = true
  | [], _, h => by cases h
  | a :: cs, c, h => by
    simp only [List.mem_cons] at h
    simp only [maxChanges, List.foldr_cons]
    rcases h with rfl | h
    · exact Change.le_max_left c _
    · exact change_le_trans (maxChanges_ge_mem h) (Change.le_max_right a _)

theorem maxChanges_le_of_all : ∀ {cs : List Change} {d : Change},
    (∀ c ∈ cs, c.le d = true) → (maxChanges cs).le d = true
  | [], d, _ => change_keep_le d
  | a :: cs, d, h => by
    simp only [maxChanges, List.foldr_cons]
    exact change_le_max_iff.mpr ⟨h a (List.mem_cons_self ..),
      maxChanges_le_of_all fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

theorem maxChanges_mem_of_ne_nil : ∀ {cs : List Change}, cs ≠ [] → maxChanges cs ∈ cs
  | [], h => absurd rfl h
  | [a], _ => by simp [maxChanges, change_max_keep_right]
  | a :: b :: cs, _ => by
    have ih := maxChanges_mem_of_ne_nil (cs := b :: cs) (by simp)
    simp only [maxChanges, List.foldr_cons] at ih ⊢
    rcases Change.max_cases a (b.max (List.foldr Change.max .keep cs)) with hm | hm
    · rw [hm]; exact List.mem_cons_self ..
    · rw [hm]; exact List.mem_cons_of_mem _ ih

/-! ## Lemmas on `reachVals` and `reachMem` -/

private theorem foldl_flatMap_mem {α : Type} (f : α → String → List α) :
    ∀ (p : List String) (vs : List α) (u : α),
      u ∈ p.foldl (fun acc s => acc.flatMap (f · s)) vs ↔
      ∃ v ∈ vs, u ∈ p.foldl (fun acc s => acc.flatMap (f · s)) [v]
  | [], vs, u => by simp
  | s :: p, vs, u => by
    simp only [List.foldl_cons]
    rw [foldl_flatMap_mem f p]
    constructor
    · rintro ⟨w, hw, hu⟩
      rw [List.mem_flatMap] at hw
      obtain ⟨v, hv, hwv⟩ := hw
      refine ⟨v, hv, ?_⟩
      rw [foldl_flatMap_mem f p]
      exact ⟨w, by simpa using hwv, hu⟩
    · rintro ⟨v, hv, hu⟩
      rw [foldl_flatMap_mem f p] at hu
      obtain ⟨w, hw, huw⟩ := hu
      exact ⟨w, List.mem_flatMap.mpr ⟨v, hv, by simpa using hw⟩, huw⟩

theorem reachVals_append (h : Heap) (v : Val) (p q : List String) (u : Val) :
    u ∈ reachVals h v (p ++ q) ↔ ∃ w ∈ reachVals h v p, u ∈ reachVals h w q := by
  simp only [reachVals, List.foldl_append]
  exact foldl_flatMap_mem (fun x s => stepVal h s x) q _ u

theorem reachVals_snoc (h : Heap) (v : Val) (p : List String) (step : String) (u : Val) :
    u ∈ reachVals h v (p ++ [step]) ↔ ∃ w ∈ reachVals h v p, u ∈ stepVal h step w := by
  rw [reachVals_append]
  simp [reachVals]

theorem readPath_mem_reachVals (h : Heap) :
    ∀ {p : List String} {v u : Val},
      p.contains "[*]" = false → HeapKnowledge.readPath h v p = some u → u ∈ reachVals h v p
  | [], v, u, _, hr => by
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hr
    subst hr; simp [reachVals]
  | f :: p, v, u, hne, hr => by
    have hf : (f == "[*]") = false := by
      simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hne ⊢
      exact fun h => hne.1 h.symm
    have hp : p.contains "[*]" = false := by
      simp only [List.contains_cons, Bool.or_eq_false_iff] at hne; exact hne.2
    cases v with
    | objAt fs c i =>
      simp only [HeapKnowledge.readPath] at hr
      cases hlk : fs.lookup (.str f) with
      | none => simp [hlk] at hr
      | some l =>
        simp only [hlk] at hr
        cases hu : h[l]? with
        | none => simp [hu] at hr
        | some w =>
          simp only [hu] at hr
          have hstep : w ∈ stepVal h f (.objAt fs c i) := by
            simp [stepVal, hf, fieldsOf, hlk, hu]
          have hrest : u ∈ reachVals h w p := readPath_mem_reachVals h hp hr
          have := (reachVals_append h (.objAt fs c i) [f] p u).mpr
            ⟨w, by simpa [reachVals] using hstep, hrest⟩
          simpa using this
    | _ => simp [HeapKnowledge.readPath] at hr

theorem stepVal_refs {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h)
    {step : String} {v u : Val} (hu : u ∈ stepVal h step v) : RefsOk W u := by
  unfold stepVal at hu
  split at hu
  · simp only [List.mem_filterMap] at hu
    obtain ⟨o, -, ho⟩ := hu
    cases o with
    | none => simp at ho
    | some l =>
      simp only [Option.bind_some] at ho
      exact HeapOk.contents_refs hok ho
  · cases hlk : (fieldsOf v).lookup (.str step) with
    | none => simp [hlk] at hu
    | some l =>
      simp only [hlk] at hu
      cases hl : h[l]? with
      | none => simp [hl] at hu
      | some w =>
        simp only [hl, List.mem_singleton] at hu
        subst hu
        exact HeapOk.contents_refs hok hl

theorem reachVals_refs {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h) :
    ∀ (p : List String) {v u : Val}, RefsOk W v → u ∈ reachVals h v p → RefsOk W u
  | [], v, u, hv, hu => by simp [reachVals] at hu; subst hu; exact hv
  | step :: p, v, u, hv, hu => by
    have hcons : step :: p = [step] ++ p := rfl
    rw [hcons, reachVals_append] at hu
    obtain ⟨w, hw, hu'⟩ := hu
    have hw' : w ∈ stepVal h step v := by simpa [reachVals] using hw
    exact reachVals_refs hok p (stepVal_refs hok hw') hu'

/-- Every location in `accEntryLocs h e u` (with `RefsOk W u` and `HeapOk n W h`
and `"[]" ∉ e.keys`) has a valid role in `W` (`l < h.length`), its kind is in
`AccPath.bound acc`, and if its role carries a key `k`, then `k = .str f` for
some `f ∈ e.keys`. -/
theorem accEntryLocs_role {n : Nat} {W : WorldT n} {h : Heap} (hok : HeapOk n W h)
    {acc : List AccPath} {e : AccPath} (he : e ∈ acc) (hnoSpine : e.keys.contains "[]" = false)
    {u : Val} (hu : RefsOk W u) {l : Nat} (hl : l ∈ accEntryLocs h e u) :
    l < h.length ∧
    ∃ role, roleAt W l = some role ∧
      (AccPath.bound acc).contains role.kind = true ∧
      (∀ k, role.key? = some k → ∃ f ∈ e.keys, k = .str f) := by
  have hlt_of_role : ∀ {role}, roleAt W l = some role → l < h.length := by
    intro role hrole
    have := roleAt_lt hrole
    have hlen : h.length = (entries W).length := by simpa using hok.1.1
    omega
  simp only [accEntryLocs, List.mem_append] at hl
  rcases hl with hf | ha
  · simp only [List.mem_filterMap] at hf
    obtain ⟨f, hfm, hlk⟩ := hf
    have hne : (.str f : PropKey) ≠ arraySpineKey := by
      intro hq
      have hfq : f = "[]" := by cases hq; rfl
      subst hfq
      have := List.contains_iff_mem.mpr hfm
      rw [hnoSpine] at this; cases this
    have hsr := slotRole_of_refs hu hlk
    obtain ⟨role, hrole, hkey⟩ := slotRole_key hne hsr
    have hhasF : AccPath.hasField acc = true :=
      List.any_eq_true.mpr ⟨e, he, by
        cases hk : e.keys with
        | nil => rw [hk] at hfm; cases hfm
        | cons _ _ => rfl⟩
    have hkind : (AccPath.bound acc).contains role.kind = true := by
      cases role with
      | mk base owner =>
        cases base with
        | field _ => simp [AccPath.bound, Role.kind, BaseRole.kind, KindSet.contains, hhasF]
        | cell _ => simp [AccPath.bound, Role.kind, BaseRole.kind, KindSet.contains, hhasF]
        | _ => simp [Role.key?] at hkey
    exact ⟨hlt_of_role hrole, role, hrole, hkind, fun k hk => ⟨f, hfm, by rw [hkey] at hk; cases hk; rfl⟩⟩
  · split at ha
    · rename_i harr
      have hhasA : AccPath.hasArray acc = true := List.any_eq_true.mpr ⟨e, he, harr⟩
      simp only [List.mem_append, Option.mem_toList, List.mem_filterMap] at ha
      rcases ha with (hlk | hd) | ⟨o, ho, hoid⟩
      · have hsr := slotRole_of_refs hu hlk
        rcases hrole : roleAt W l with _ | role
        · rw [hrole] at hsr; cases hsr
        · rw [hrole] at hsr
          cases role with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array =>
                exact ⟨hlt_of_role hrole, ⟨.spine .array, owner⟩, rfl,
                  by simp [AccPath.bound, Role.kind, BaseRole.kind, KindSet.contains, hhasA],
                  fun _ hk => by simp [Role.key?] at hk⟩
              | view _ _ _ => simp [SlotRole] at hsr
            | _ => simp [SlotRole] at hsr
      · cases u with
        | objAt fs c i =>
          cases c with
          | view s f m =>
            simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd
            subst hd
            have hmem : Ref.view s f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view s f m) i) := by
              simp [refs]
            obtain ⟨buf, ov, hrole⟩ := (hu _ hmem).2
            exact ⟨hlt_of_role hrole, ⟨.spine (.view f m buf), ov⟩, hrole,
              by simp [AccPath.bound, Role.kind, BaseRole.kind, KindSet.contains, hhasA],
              fun _ hk => by simp [Role.key?] at hk⟩
          | _ => simp [HeapKnowledge.descriptorSpine] at hd
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      · cases o with
        | none => simp at hoid
        | some l' =>
          simp only [id_eq, Option.some.injEq] at hoid
          subst hoid
          obtain ⟨role, hrole, hk⟩ := cells_bound hok (List.contains_iff_mem.mpr ho)
          cases role with
          | mk base owner =>
            cases base with
            | elem =>
              exact ⟨hlt_of_role hrole, ⟨.elem, owner⟩, hrole,
                by simp [AccPath.bound, Role.kind, BaseRole.kind, KindSet.contains, hhasA],
                fun _ hkey => by simp [Role.key?] at hkey⟩
            | spine sp => cases sp <;> simp [Role.kind, BaseRole.kind, KindSet.contains, KindSet.elems] at hk
            | _ => simp [Role.kind, BaseRole.kind, KindSet.contains, KindSet.elems] at hk
    · simp at ha

theorem reachMem_role {n : Nat} {W : WorldT n} {h : Heap} {ρ : Env}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ) {acc : List AccPath}
    (hwf : AccPath.prefixClosed acc = true) {x l : Nat} (hm : reachMem acc ρ h x l = true) :
    l < h.length ∧
    ∃ role, roleAt W l = some role ∧
      (AccPath.bound acc).contains role.kind = true ∧
      (∀ k, role.key? = some k → ∃ f ∈ AccPath.allKeys acc, k = .str f) := by
  simp only [reachMem, List.any_eq_true, List.contains_iff_mem] at hm
  obtain ⟨e, he, u, hu, hl⟩ := hm
  have hwfE := List.all_eq_true.mp hwf e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwfE
  have huRefs : RefsOk W u := reachVals_refs hok e.path (hρ x) hu
  obtain ⟨hlt, role, hrole, hkind, hkey⟩ := accEntryLocs_role hok he hwfE.1.2 huRefs hl
  exact ⟨hlt, role, hrole, hkind, fun k hk =>
    let ⟨f, hfm, hkf⟩ := hkey k hk
    ⟨f, List.mem_flatMap.mpr ⟨e, he, hfm⟩, hkf⟩⟩

theorem reachMem_lt_length {n : Nat} {W : WorldT n} {h : Heap} {ρ : Env}
    (hok : HeapOk n W h) (hρ : RootsOk W ρ) {acc : List AccPath}
    (hwf : AccPath.prefixClosed acc = true) {x l : Nat} (hm : reachMem acc ρ h x l = true) :
    l < h.length :=
  (reachMem_role hok hρ hwf hm).1

/-! ## Stability of `reachMem` under `prefixClosed` -/

private theorem spineCells_eq_of_keep {h₀ h : Heap} {u : Val}
    (harr : ∀ s, (fieldsOf u).lookup arraySpineKey = some s → h[s]? = h₀[s]?)
    (hdesc : ∀ s, HeapKnowledge.descriptorSpine u = some s → h[s]? = h₀[s]?) :
    spineCells h u = spineCells h₀ u := by
  have heq : ∀ (o : Option Nat), (∀ s, o = some s → h[s]? = h₀[s]?) → entriesAt h o = entriesAt h₀ o := by
    intro o ho
    cases o with
    | none => rfl
    | some s => simp [entriesAt, ho s rfl]
  simp only [spineCells, heq _ harr, heq _ hdesc]

private theorem reachVals_eq_of_keep {acc : List AccPath} (hwf : AccPath.prefixClosed acc = true)
    {ρ : Env} {h₀ h : Heap} {x : Nat}
    (hkeep : ∀ l, reachMem acc ρ h₀ x l = true → h[l]? = h₀[l]?) :
    ∀ (k : Nat) (e : AccPath), e.path.length ≤ k → e ∈ acc →
      reachVals h (ρ x) e.path = reachVals h₀ (ρ x) e.path := by
  intro k
  induction k with
  | zero =>
    intro e hlen _
    have hp : e.path = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    simp [hp, reachVals]
  | succ k ih =>
    intro e hlen he
    cases hrev : e.path.reverse with
    | nil =>
      have hp : e.path = [] := by
        have := congrArg List.reverse hrev; simpa using this
      simp [hp, reachVals]
    | cons step revParent =>
      have hp : e.path = revParent.reverse ++ [step] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_cons] using this
      have hwfE := List.all_eq_true.mp hwf e he
      simp only [hrev, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hwfE
      obtain ⟨e', he', he'p, hdecl⟩ := hwfE.2
      have hlen' : e'.path.length ≤ k := by
        have : e.path.length = revParent.reverse.length + 1 := by simp [hp]
        rw [he'p]; omega
      have hprev : reachVals h (ρ x) revParent.reverse = reachVals h₀ (ρ x) revParent.reverse := by
        rw [← he'p]; exact ih e' hlen' he'
      rw [hp]
      simp only [reachVals, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (reachVals h (ρ x) revParent.reverse).flatMap (stepVal h step) =
        (reachVals h₀ (ρ x) revParent.reverse).flatMap (stepVal h₀ step)
      rw [hprev]
      have hfm : ∀ (xs : List Val) (f g : Val → List Val),
          (∀ u ∈ xs, f u = g u) → xs.flatMap f = xs.flatMap g := by
        intro xs f g hfg
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [hfg x (List.mem_cons_self ..), ih (fun u hu => hfg u (List.mem_cons_of_mem _ hu))]
      apply hfm
      intro u hu
      have hu' : u ∈ reachVals h₀ (ρ x) e'.path := by rwa [he'p]
      unfold stepVal
      split
      · rename_i hst
        have hstEq : step = "[*]" := beq_iff_eq.mp hst
        simp only [hstEq, ite_true] at hdecl
        have hsc : spineCells h u = spineCells h₀ u := spineCells_eq_of_keep
          (fun s hs => hkeep s (List.any_eq_true.mpr ⟨e', he', List.any_eq_true.mpr
            ⟨u, hu', List.contains_iff_mem.mpr (by simp [accEntryLocs, hdecl, hs])⟩⟩))
          (fun s hs => hkeep s (List.any_eq_true.mpr ⟨e', he', List.any_eq_true.mpr
            ⟨u, hu', List.contains_iff_mem.mpr (by simp [accEntryLocs, hdecl, hs])⟩⟩))
        rw [hsc]
        have hfmc : ∀ (os : List (Option Nat)) (f g : Option Nat → Option Val),
            (∀ o ∈ os, f o = g o) → os.filterMap f = os.filterMap g := by
          intro os f g hfg
          induction os with
          | nil => rfl
          | cons o os ih =>
            simp only [List.filterMap_cons, hfg o (List.mem_cons_self ..),
              ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))]
        apply hfmc
        intro o ho
        cases o with
        | none => rfl
        | some l =>
          simp only [Option.bind_some]
          exact hkeep l (List.any_eq_true.mpr ⟨e', he', List.any_eq_true.mpr
            ⟨u, hu', List.contains_iff_mem.mpr (by
              simp only [accEntryLocs, hdecl, ite_true, List.mem_append, List.mem_filterMap, id_eq]
              exact .inr (.inr ⟨some l, ho, rfl⟩))⟩⟩)
      · rename_i hst
        have hstNe : step ≠ "[*]" := fun heq => hst (beq_iff_eq.mpr heq)
        simp only [hstNe, ite_false] at hdecl
        cases hlk : (fieldsOf u).lookup (.str step) with
        | none => rfl
        | some l =>
          have hmemL : l ∈ accEntryLocs h₀ e' u := by
            simp only [accEntryLocs, List.mem_append, List.mem_filterMap]
            exact .inl ⟨step, List.contains_iff_mem.mp hdecl, hlk⟩
          have hl : h[l]? = h₀[l]? := hkeep l (List.any_eq_true.mpr ⟨e', he',
            List.any_eq_true.mpr ⟨u, hu', List.contains_iff_mem.mpr hmemL⟩⟩)
          dsimp only
          rw [hl]

/-- **Stability of declared reach**: when `acc` is prefix-closed and every
location in `reach x acc` at `h₀` retains its contents in `h`, the reach set
at `h` equals the reach set at `h₀`. -/
theorem reachMem_stable {acc : List AccPath} (hwf : AccPath.prefixClosed acc = true)
    {ρ : Env} {h₀ h : Heap} {x : Nat}
    (hkeep : ∀ l, reachMem acc ρ h₀ x l = true → h[l]? = h₀[l]?) (l : Nat) :
    reachMem acc ρ h x l = reachMem acc ρ h₀ x l := by
  have heq : ∀ e ∈ acc,
      ((reachVals h (ρ x) e.path).any fun u => (accEntryLocs h e u).contains l) =
      ((reachVals h₀ (ρ x) e.path).any fun u => (accEntryLocs h₀ e u).contains l) := by
    intro e he
    rw [reachVals_eq_of_keep hwf hkeep e.path.length e (Nat.le_refl _) he]
    have hcongr : ∀ u ∈ reachVals h₀ (ρ x) e.path, accEntryLocs h e u = accEntryLocs h₀ e u := by
      intro u hu
      simp only [accEntryLocs]
      split
      · rename_i harr
        have hsc : spineCells h u = spineCells h₀ u := spineCells_eq_of_keep
          (fun s hs => hkeep s (List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr
            ⟨u, hu, List.contains_iff_mem.mpr (by simp [accEntryLocs, harr, hs])⟩⟩))
          (fun s hs => hkeep s (List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr
            ⟨u, hu, List.contains_iff_mem.mpr (by simp [accEntryLocs, harr, hs])⟩⟩))
        rw [hsc]
      · rfl
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨u, hu, hm⟩ => ⟨u, hu, by rwa [← hcongr u hu]⟩,
           fun ⟨u, hu, hm⟩ => ⟨u, hu, by rwa [hcongr u hu]⟩⟩
  unfold reachMem
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨e, he, hm⟩ => ⟨e, he, by rw [← heq e he]; exact hm⟩,
         fun ⟨e, he, hm⟩ => ⟨e, he, by rw [heq e he]; exact hm⟩⟩

/-! ## Disjointness and inclusion soundness -/

theorem regionDisjointReach_sound {n : Nat} {W : WorldT n} {h : Heap} {σ ρ₀ : Env}
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ₀)
    {r : Region} {x : Nat} {acc : List AccPath} (hwf : AccPath.prefixClosed acc = true)
    (hd : regionDisjointReach r acc = true) {l : Nat}
    (hr : r.mem σ h l = true) (hrc : reachMem acc ρ₀ h x l = true) : False := by
  obtain ⟨hlt, role, hrole, hkind, hkey⟩ := reachMem_role hok hρ hwf hrc
  simp only [regionDisjointReach, Bool.or_eq_true] at hd
  rcases hd with hkindD | hkeyD
  · obtain ⟨role', hrole', hkind'⟩ := Region.bound_sound hok hσ r hlt hr
    rw [hrole] at hrole'; cases hrole'
    have h0 := KindSet.inter_isEmpty hkindD hkind'
    rw [hkind] at h0; cases h0
  · cases hk : r.key? with
    | none => rw [hk] at hkeyD; cases hkeyD
    | some k =>
      obtain ⟨role', hrole', hrk⟩ := Region.key_sound hok hσ r hk hr
      rw [hrole] at hrole'; cases hrole'
      obtain ⟨f, hfm, hkf⟩ := hkey k hrk
      cases k with
      | sym _ => cases hkf
      | str s =>
        cases hkf
        rw [hk] at hkeyD
        simp only [Bool.not_eq_true'] at hkeyD
        have := List.contains_iff_mem.mpr hfm
        rw [hkeyD] at this; cases this

theorem EffectRegion.disjointBase_sound {n : Nat} {W : WorldT n} {h : Heap} {wp : WorldPreds} {σ ρ₀ : Env}
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ₀) (hwp : wp.FieldOk W)
    {r : Region} {R : EffectRegion} (hwf : R.wf = true)
    (hd : R.disjointBase r = true) {l : Nat} (hlt : l < h.length)
    (hr : r.mem σ h l = true) (hR : R.mem wp ρ₀ h l = true) : False := by
  cases R with
  | base b =>
    simp only [EffectRegion.disjointBase, boundQuery, Bool.or_eq_true] at hd
    rcases hd with (hbd | hkd) | haf
    · obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
      obtain ⟨role', hrole', hk2⟩ := Region.bound_sound hok hρ b hlt hR
      rw [hrole] at hrole'; cases hrole'
      have := KindSet.inter_isEmpty hbd hk1
      rw [hk2] at this; cases this
    · unfold Region.keysApart at hkd
      split at hkd
      · rename_i a c ha hc
        obtain ⟨role, hrole, hk1⟩ := Region.key_sound hok hσ r ha hr
        obtain ⟨role', hrole', hk2⟩ := Region.key_sound hok hρ b hc hR
        rw [hrole] at hrole'; cases hrole'
        rw [hk1] at hk2; cases hk2
        simp at hkd
      · cases hkd
    · simp only [Region.allFieldsApart, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at haf
      rcases haf with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · exact Region.apart_of_allFields (ρ := ρ₀) (r := .allFields) (s := b)
          (by simp [Region.allFieldsApart, hc]) (by simpa [Region.mem] using hr) hR
      · exact Region.apart_of_allFields (ρ := σ) (r := r) (s := .allFields)
          (by simp [Region.allFieldsApart, hc]) hr (by simpa [EffectRegion.mem, Region.mem] using hR)
  | reach x acc =>
    exact regionDisjointReach_sound hok hσ hρ hwf hd hr hR
  | modState =>
    simp [EffectRegion.disjointBase] at hd
  | fields =>
    obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
    obtain ⟨role', hrole', hk2⟩ := isFieldLoc_role (hwp l hR)
    rw [hrole] at hrole'; cases hrole'
    have := KindSet.inter_isEmpty hd hk1
    rw [hk2] at this; cases this

theorem EffectRegion.disjoint_sound {n : Nat} {W : WorldT n} {h : Heap} {wp : WorldPreds} {σ ρ₀ : Env}
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ₀) (hwp : wp.FieldOk W)
    {R₁ R₂ : EffectRegion} (hwf₁ : R₁.wf = true) (hwf₂ : R₂.wf = true)
    (hd : R₁.disjoint R₂ = true) {l : Nat} (hlt : l < h.length)
    (h₁ : R₁.mem wp σ h l = true) (h₂ : R₂.mem wp ρ₀ h l = true) : False := by
  cases R₁ with
  | base r₁ => exact EffectRegion.disjointBase_sound hok hσ hρ hwp hwf₂ hd hlt h₁ h₂
  | reach x₁ acc₁ =>
    cases R₂ with
    | base r₂ => exact EffectRegion.disjointBase_sound hok hρ hσ hwp hwf₁ hd hlt h₂ h₁
    | reach x₂ acc₂ =>
      obtain ⟨-, role₁, hrole₁, hk₁, -⟩ := reachMem_role hok hσ hwf₁ h₁
      obtain ⟨-, role₂, hrole₂, hk₂, -⟩ := reachMem_role hok hρ hwf₂ h₂
      rw [hrole₁] at hrole₂; cases hrole₂
      have := KindSet.inter_isEmpty hd hk₁
      rw [hk₂] at this; cases this
    | modState => simp [EffectRegion.disjoint] at hd
    | fields =>
      obtain ⟨-, role₁, hrole₁, hk₁, -⟩ := reachMem_role hok hσ hwf₁ h₁
      obtain ⟨role₂, hrole₂, hk₂⟩ := isFieldLoc_role (hwp l h₂)
      rw [hrole₁] at hrole₂; cases hrole₂
      have := KindSet.inter_isEmpty hd hk₂
      rw [hk₁] at this; cases this
  | modState => cases R₂ <;> simp [EffectRegion.disjoint, EffectRegion.disjointBase] at hd
  | fields =>
    cases R₂ with
    | base r₂ => exact EffectRegion.disjointBase_sound hok hρ hσ hwp hwf₁ hd hlt h₂ h₁
    | reach x₂ acc₂ =>
      obtain ⟨role₁, hrole₁, hk₁⟩ := isFieldLoc_role (hwp l h₁)
      obtain ⟨-, role₂, hrole₂, hk₂, -⟩ := reachMem_role hok hρ hwf₂ h₂
      rw [hrole₁] at hrole₂; cases hrole₂
      have := KindSet.inter_isEmpty hd hk₁
      rw [hk₂] at this; cases this
    | modState | fields => simp [EffectRegion.disjoint] at hd

theorem declaresAt_mem_accEntryLocs {h : Heap} {acc : List AccPath} {a : List String} {k : PropKey}
    (hd : declaresAt acc a k = true) {ρ : Env} {x : Nat} {u : Val}
    (hu : u ∈ reachVals h (ρ x) a) {l : Nat} (hlk : (fieldsOf u).lookup k = some l) :
    reachMem acc ρ h x l = true := by
  cases k with
  | sym _ => simp [declaresAt] at hd
  | str f =>
    simp only [declaresAt, List.any_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true] at hd
    obtain ⟨e, he, hep, hf⟩ := hd
    refine List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr ⟨u, by rwa [hep], List.contains_iff_mem.mpr ?_⟩⟩
    simp only [accEntryLocs, List.mem_append]
    rcases hf with ⟨rfl, harr⟩ | hfm
    · exact .inr (by simp [harr, arraySpineKey, hlk])
    · exact .inl (List.mem_filterMap.mpr ⟨f, List.contains_iff_mem.mp hfm, hlk⟩)

theorem baseSubReach_sound {ρ : Env} {h : Heap} {r : Region} {x : Nat} {acc : List AccPath}
    (hs : baseSubReach r x acc = true) {l : Nat} (hm : r.mem ρ h l = true) :
    reachMem acc ρ h x l = true := by
  cases r with
  | field y k =>
    simp only [baseSubReach, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, hd⟩ := hs
    exact declaresAt_mem_accEntryLocs hd (show ρ y ∈ reachVals h (ρ y) [] by simp [reachVals])
      (by simpa [Region.mem] using hm)
  | path y p k =>
    simp only [baseSubReach, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
    obtain ⟨⟨rfl, hne⟩, hd⟩ := hs
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hr] at hm; cases hm
    | some u =>
      rw [hr] at hm; simp only [beq_iff_eq] at hm
      exact declaresAt_mem_accEntryLocs hd (readPath_mem_reachVals h hne hr) hm
  | spine y p =>
    simp only [baseSubReach, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true] at hs
    obtain ⟨⟨rfl, hne⟩, e, he, hep, harr⟩ := hs
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hr] at hm; cases hm
    | some u =>
      rw [hr] at hm; simp only [beq_iff_eq] at hm
      have hu : u ∈ reachVals h (ρ y) e.path := by rw [hep]; exact readPath_mem_reachVals h hne hr
      refine List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr ⟨u, hu, List.contains_iff_mem.mpr ?_⟩⟩
      simp only [accEntryLocs, harr, ite_true, List.mem_append, Option.mem_toList]
      cases u with
      | objAt fs c i =>
        simp only [HeapKnowledge.elementsOf] at hm
        cases hlk : fs.lookup arraySpineKey with
        | some s =>
          rw [hlk] at hm; cases hm
          exact .inr (.inl (.inl (by simpa [fieldsOf] using hlk)))
        | none =>
          rw [hlk] at hm
          cases c with
          | view s f m => cases hm; exact .inr (.inl (.inr rfl))
          | _ => simp at hm
      | _ => simp [HeapKnowledge.elementsOf] at hm
  | cells y =>
    simp only [baseSubReach, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hs
    obtain ⟨rfl, e, he, hep, harr⟩ := hs
    simp only [Region.mem, List.contains_iff_mem] at hm
    refine List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr ⟨ρ y, by simp [hep, reachVals],
      List.contains_iff_mem.mpr ?_⟩⟩
    simp only [accEntryLocs, harr, ite_true, List.mem_append, List.mem_filterMap, id_eq]
    exact .inr (.inr ⟨some l, hm, rfl⟩)
  | pathCells y p =>
    simp only [baseSubReach, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true] at hs
    obtain ⟨⟨rfl, hne⟩, e, he, hep, harr⟩ := hs
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hr] at hm; cases hm
    | some u =>
      rw [hr] at hm; simp only [List.contains_iff_mem] at hm
      have hu : u ∈ reachVals h (ρ y) e.path := by rw [hep]; exact readPath_mem_reachVals h hne hr
      refine List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr ⟨u, hu, List.contains_iff_mem.mpr ?_⟩⟩
      simp only [accEntryLocs, harr, ite_true, List.mem_append, List.mem_filterMap, id_eq]
      exact .inr (.inr ⟨some l, hm, rfl⟩)
  | elemSpines y p =>
    simp only [baseSubReach, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_true] at hs
    obtain ⟨⟨rfl, hne⟩, e, he, hep, harr⟩ := hs
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ y) p with
    | none => rw [hr] at hm; cases hm
    | some v =>
      rw [hr] at hm
      simp only [List.any_eq_true] at hm
      obtain ⟨o, ho, hlk⟩ := hm
      cases o with
      | none => simp at hlk
      | some c =>
        cases hc : h[c]? with
        | none => simp [hc] at hlk
        | some u =>
          simp only [hc, beq_iff_eq] at hlk
          have hv : v ∈ reachVals h (ρ y) p := readPath_mem_reachVals h hne hr
          have hu : u ∈ reachVals h (ρ y) e.path := by
            rw [hep, reachVals_snoc]
            refine ⟨v, hv, ?_⟩
            simp only [stepVal, beq_self_eq_true, ite_true, List.mem_filterMap]
            exact ⟨some c, ho, by simpa using hc⟩
          refine List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr ⟨u, hu, List.contains_iff_mem.mpr ?_⟩⟩
          simp only [accEntryLocs, harr, ite_true, List.mem_append, Option.mem_toList]
          exact .inr (.inl (.inl hlk))
  | fields _ | pathFields _ _ | viewBuffer _ _ | cls _ | all | allFields => simp [baseSubReach] at hs

theorem EffectRegion.sub_sound {wp : WorldPreds} {ρ : Env} {h : Heap}
    (hc : ClassOk intrinsicClasses ρ h) {R₁ R₂ : EffectRegion}
    (hs : R₁.sub R₂ = true) {l : Nat} (hlt : l < h.length) (hm : R₁.mem wp ρ h l = true) :
    R₂.mem wp ρ h l = true := by
  cases R₁ with
  | base r₁ =>
    cases R₂ with
    | base r₂ =>
      simp only [EffectRegion.sub, Bool.or_eq_true, beq_iff_eq] at hs
      rcases hs with (rfl | hs) | hs
      · exact hm
      · exact Region.sub_mem hs hc hlt hm
      · split at hs
        · simp only [Bool.and_eq_true, beq_iff_eq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm
        · simp only [Bool.and_eq_true, beq_iff_eq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm
        · simp only [beq_iff_eq] at hs; subst hs
          simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm
        · simp only [beq_iff_eq] at hs; subst hs
          simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm
        · simp only [beq_iff_eq] at hs; subst hs
          simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm
        · simp only [beq_iff_eq] at hs; subst hs
          simpa [EffectRegion.mem, Region.mem, HeapKnowledge.readPath] using hm
        · cases hs
    | reach x acc => exact baseSubReach_sound hs hm
    | modState | fields => simp [EffectRegion.sub] at hs
  | reach x₁ acc₁ =>
    cases R₂ with
    | base r₂ =>
      cases r₂ with
      | all => simpa [EffectRegion.mem, Region.mem] using hlt
      | _ => simp [EffectRegion.sub] at hs
    | reach x₂ acc₂ =>
      simp only [EffectRegion.sub, Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact hm
    | modState | fields => simp [EffectRegion.sub] at hs
  | modState =>
    cases R₂ with
    | modState => exact hm
    | base r₂ =>
      cases r₂ with
      | all => simpa [EffectRegion.mem, Region.mem] using hlt
      | _ => simp [EffectRegion.sub] at hs
    | reach _ _ | fields => simp [EffectRegion.sub] at hs
  | fields =>
    cases R₂ with
    | fields => exact hm
    | base r₂ =>
      cases r₂ with
      | all => simpa [EffectRegion.mem, Region.mem] using hlt
      | _ => simp [EffectRegion.sub] at hs
    | reach _ _ | modState => simp [EffectRegion.sub] at hs

/-! ## `EffectSpec` soundness theorems -/

theorem EffectSpec.holds_refl (spec : EffectSpec) (wp : WorldPreds) (ρ : Env) (h : Heap) :
    spec.Holds wp ρ h h :=
  ⟨Nat.le_refl _, fun _ v hv => ⟨v, hv, Change.Holds.refl _ _ _⟩⟩

theorem EffectSpec.holds_base_keep_iff (Φ : Footprint) (wp : WorldPreds) (ρ : Env) (h₀ h : Heap) :
    (EffectSpec.ofFootprint Φ).Holds wp ρ h₀ h ↔ Post Φ ρ h₀ h := by
  refine and_congr Iff.rfl (forall₂_congr fun l v => imp_congr Iff.rfl (exists_congr fun v' =>
    and_congr Iff.rfl ?_))
  have hcov : (EffectSpec.ofFootprint Φ).cov wp ρ h₀ l =
      (Φ.filter fun e => e.1.mem ρ h₀ l).map Prod.snd := by
    simp only [EffectSpec.cov, EffectSpec.ofFootprint]
    induction Φ with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨r, c⟩
      simp only [List.map_cons, List.filter_cons]
      have hm : EffectRegion.mem wp ρ h₀ (.base r) l = r.mem ρ h₀ l := rfl
      rw [hm]
      cases r.mem ρ h₀ l <;> simpa using ih
  unfold EffectSpec.bnd
  rw [hcov]
  cases hcs : (Φ.filter fun e => e.1.mem ρ h₀ l).map Prod.snd with
  | nil =>
    simp only [EffectSpec.ofFootprint, Change.Holds]
    constructor
    · intro h; exact .inl h
    · rintro (rfl | ⟨e, he, hm, _⟩)
      · rfl
      · have : e.2 ∈ (Φ.filter fun e => e.1.mem ρ h₀ l).map Prod.snd :=
          List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hm⟩, rfl⟩
        rw [hcs] at this; cases this
  | cons c cs =>
    dsimp only
    constructor
    · intro hh
      have hmem : maxChanges (c :: cs) ∈ c :: cs := maxChanges_mem_of_ne_nil (by simp)
      rw [← hcs] at hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
      obtain ⟨heΦ, hem⟩ := List.mem_filter.mp he
      exact .inr ⟨e, heΦ, hem, by rw [heq, hcs]; exact hh⟩
    · rintro (rfl | ⟨e, he, hm, hh⟩)
      · exact Change.Holds.refl _ _ _
      · have hmem : e.2 ∈ c :: cs := by
          rw [← hcs]; exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hm⟩, rfl⟩
        exact hh.mono (maxChanges_ge_mem hmem)

private theorem renameBaseRegionM_mem {sub : Nat → Option Nat} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x) {r r' : Region}
    (hr : renameBaseRegionM sub r = some r') (h : Heap) (l : Nat) :
    r'.mem ρ₂ h l = r.mem ρ₁ h l := by
  cases r with
  | cls c => cases hr; rfl
  | all | allFields => cases hr; rfl
  | field x k | fields x | cells x | viewBuffer x p | path x p k | pathFields x p | pathCells x p | spine x p | elemSpines x p =>
    simp only [renameBaseRegionM] at hr
    cases hx : sub x with
    | none => simp [hx] at hr
    | some y =>
      simp only [hx, Option.map_some, Option.some.injEq] at hr
      subst hr
      simp [Region.mem, hsub x y hx]

theorem EffectRegion.renameM_mem {sub : Nat → Option Nat} {wp : WorldPreds} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x) {R R' : EffectRegion}
    (hR : R.renameM sub = some R') (h : Heap) (l : Nat) :
    R'.mem wp ρ₂ h l = R.mem wp ρ₁ h l := by
  cases R with
  | base r =>
    simp only [EffectRegion.renameM] at hR
    cases hr : renameBaseRegionM sub r with
    | none => simp [hr] at hR
    | some r' =>
      simp only [hr, Option.map_some, Option.some.injEq] at hR
      subst hR
      exact renameBaseRegionM_mem hsub hr h l
  | reach x acc =>
    simp only [EffectRegion.renameM] at hR
    cases hx : sub x with
    | none => simp [hx] at hR
    | some y =>
      simp only [hx, Option.map_some, Option.some.injEq] at hR
      subst hR
      simp [EffectRegion.mem, reachMem, hsub x y hx]
  | modState | fields =>
    cases hR; rfl

private theorem foldr_droppedMax_ge {sub : Nat → Option Nat} :
    ∀ (es : List (EffectRegion × Change)) {e : EffectRegion × Change},
      e ∈ es → e.1.renameM sub = none →
      e.2.le (es.foldr (fun p acc => match p.1.renameM sub with | some _ => acc | none => p.2.max acc) .keep) = true
  | [], _, hm, _ => by cases hm
  | p :: es, e, hm, hnone => by
    simp only [List.mem_cons] at hm
    simp only [List.foldr_cons]
    rcases hm with rfl | hm
    · rw [hnone]; exact Change.le_max_left e.2 _
    · have ih := foldr_droppedMax_ge es hm hnone
      cases p.1.renameM sub with
      | some _ => exact ih
      | none => exact change_le_trans ih (Change.le_max_right p.2 _)

/-- **Soundness of partial renaming** (`EffectSpec.renameM`): every location's
bound under `spec` at `ρ₁` is at most its bound under `spec.renameM sub` at `ρ₂`. -/
theorem EffectSpec.bnd_renameM_le {sub : Nat → Option Nat} {wp : WorldPreds} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x) (spec : EffectSpec) (h : Heap) (l : Nat) :
    (spec.bnd wp ρ₁ h l).le ((spec.renameM sub).bnd wp ρ₂ h l) = true := by
  let droppedMax := spec.entries.foldr (fun e acc =>
    match e.1.renameM sub with | some _ => acc | none => e.2.max acc) .keep
  have hcov2 : (spec.renameM sub).cov wp ρ₂ h l =
      ((spec.entries.filterMap fun (e : EffectRegion × Change) =>
        (e.1.renameM sub).map fun r' => (r', e.2.max droppedMax)).filter
        (fun e => e.1.mem wp ρ₂ h l)).map Prod.snd := rfl
  unfold EffectSpec.bnd
  cases h2 : (spec.renameM sub).cov wp ρ₂ h l with
  | nil =>
    have hnoKept : ∀ e ∈ spec.entries, e.1.mem wp ρ₁ h l = true → e.1.renameM sub = none := by
      intro e he hm
      cases hr : e.1.renameM sub with
      | none => rfl
      | some r' =>
        have hmem2 : e.2.max droppedMax ∈ (spec.renameM sub).cov wp ρ₂ h l := by
          rw [hcov2]
          refine List.mem_map.mpr ⟨(r', e.2.max droppedMax), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
          · exact List.mem_filterMap.mpr ⟨e, he, by simp [hr]⟩
          · rw [EffectRegion.renameM_mem hsub hr h l]; exact hm
        rw [h2] at hmem2; cases hmem2
    cases h1 : spec.cov wp ρ₁ h l with
    | nil => exact Change.le_max_left spec.dflt droppedMax
    | cons c cs =>
      refine maxChanges_le_of_all fun d hd => ?_
      rw [← h1] at hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      obtain ⟨heS, hm⟩ := List.mem_filter.mp he
      exact change_le_trans (foldr_droppedMax_ge spec.entries heS (hnoKept e heS hm))
        (Change.le_max_right spec.dflt droppedMax)
  | cons c₂ cs₂ =>
    have hc₂Mem : c₂ ∈ (spec.renameM sub).cov wp ρ₂ h l := by rw [h2]; exact List.mem_cons_self ..
    rw [hcov2] at hc₂Mem
    obtain ⟨⟨r₂, c₂'⟩, hflt, rfl⟩ := List.mem_map.mp hc₂Mem
    obtain ⟨hfm, hm₂⟩ := List.mem_filter.mp hflt
    obtain ⟨e₂, he₂, hmap₂⟩ := List.mem_filterMap.mp hfm
    cases hr₂ : e₂.1.renameM sub with
    | none => simp [hr₂] at hmap₂
    | some r₂' =>
      simp only [hr₂, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap₂
      obtain ⟨rfl, rfl⟩ := hmap₂
      have hm₂' : e₂.1.mem wp ρ₁ h l = true := by
        rwa [← EffectRegion.renameM_mem hsub hr₂ h l]
      have h1Ne : spec.cov wp ρ₁ h l ≠ [] := by
        intro hnil
        have : e₂.2 ∈ spec.cov wp ρ₁ h l :=
          List.mem_map.mpr ⟨e₂, List.mem_filter.mpr ⟨he₂, hm₂'⟩, rfl⟩
        rw [hnil] at this; cases this
      cases h1 : spec.cov wp ρ₁ h l with
      | nil => exact absurd h1 h1Ne
      | cons c₁ cs₁ =>
        refine maxChanges_le_of_all fun d hd => ?_
        rw [← h1] at hd
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
        obtain ⟨heS, hm⟩ := List.mem_filter.mp he
        cases hr : e.1.renameM sub with
        | some r' =>
          have hmem2 : e.2.max droppedMax ∈ e₂.2.max droppedMax :: cs₂ := by
            rw [← h2, hcov2]
            refine List.mem_map.mpr ⟨(r', e.2.max droppedMax), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
            · exact List.mem_filterMap.mpr ⟨e, heS, by simp [hr]⟩
            · rw [EffectRegion.renameM_mem hsub hr h l]; exact hm
          exact change_le_trans (Change.le_max_left e.2 droppedMax) (maxChanges_ge_mem hmem2)
        | none =>
          have hdm := foldr_droppedMax_ge spec.entries heS hr
          have hle2 : droppedMax.le (e₂.2.max droppedMax) = true := Change.le_max_right _ _
          exact change_le_trans hdm (change_le_trans hle2 (maxChanges_ge_mem (List.mem_cons_self ..)))

theorem EffectSpec.holds_renameM {sub : Nat → Option Nat} {wp : WorldPreds} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x) {spec : EffectSpec} {h₀ h : Heap}
    (hs : spec.Holds wp ρ₁ h₀ h) : (spec.renameM sub).Holds wp ρ₂ h₀ h := by
  refine ⟨hs.1, fun l v hv => ?_⟩
  obtain ⟨v', hv', hc⟩ := hs.2 l v hv
  exact ⟨v', hv', hc.mono (EffectSpec.bnd_renameM_le hsub spec h₀ l)⟩

theorem EffectSpec.holds_congr {spec : EffectSpec} {wp : WorldPreds} {ρ₁ ρ₂ : Env} {h₀ h : Heap}
    {n : Nat} (hb : spec.belowRow n = true) (hsub : ∀ x ≤ n, ρ₂ x = ρ₁ x)
    (hs : spec.Holds wp ρ₁ h₀ h) :
    spec.Holds wp ρ₂ h₀ h := by
  have heq : ∀ l, spec.bnd wp ρ₂ h₀ l = spec.bnd wp ρ₁ h₀ l := by
    intro l
    have hcov : spec.cov wp ρ₂ h₀ l = spec.cov wp ρ₁ h₀ l := by
      unfold EffectSpec.cov
      congr 1
      apply List.filter_congr
      intro e he
      have hbe := List.all_eq_true.mp hb e he
      cases hr : e.1 with
      | reach x acc =>
        simp only [hr, EffectRegion.belowRow, decide_eq_true_eq] at hbe
        simp [EffectRegion.mem, reachMem, hsub x hbe]
      | modState | fields => rfl
      | base r =>
        cases r with
        | cls _ | all | allFields => rfl
        | field x _ | fields x | cells x | viewBuffer x _ | path x _ _ | pathFields x _ | pathCells x _ | spine x _ | elemSpines x _ =>
          simp only [hr, EffectRegion.belowRow, decide_eq_true_eq] at hbe
          simp [EffectRegion.mem, Region.mem, hsub x hbe]
    simp [EffectSpec.bnd, hcov]
  refine ⟨hs.1, fun l v hv => ?_⟩
  obtain ⟨v', hv', hc⟩ := hs.2 l v hv
  exact ⟨v', hv', by rw [heq l]; exact hc⟩

/-- **Soundness of `EffectSpec.covers`**: at a well-formed entry state,
`s₁.covers s₂ = true` implies `s₁.Holds wp ρ h₀ h → s₂.Holds wp ρ h₀ h`. -/
theorem EffectSpec.covers_sound {n : Nat} {W : WorldT n} {h₀ h : Heap} {wp : WorldPreds} {ρ : Env}
    (hok : HeapOk n W h₀) (hρ : RootsOk W ρ) (hwp : wp.FieldOk W)
    {s₁ s₂ : EffectSpec} (hwf₁ : s₁.wf = true) (hwf₂ : s₂.wf = true)
    (hcov : s₁.covers s₂ = true) (hs : s₁.Holds wp ρ h₀ h) : s₂.Holds wp ρ h₀ h := by
  simp only [EffectSpec.covers, Bool.or_eq_true, beq_iff_eq] at hcov
  rcases hcov with rfl | hcov
  · exact hs
  simp only [Bool.and_eq_true] at hcov
  obtain ⟨⟨h1, hdflt⟩, h2⟩ := hcov
  have hcls : ClassOk intrinsicClasses ρ h₀ := intrinsicClasses_ok hok hρ
  refine ⟨hs.1, fun l v hv => ?_⟩
  have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨v', hv', hc⟩ := hs.2 l v hv
  refine ⟨v', hv', hc.mono ?_⟩
  have bnd2_ge_of_all : ∀ (c : Change), c.le s₂.dflt = true →
      (∀ e₂ ∈ s₂.entries, e₂.1.mem wp ρ h₀ l = true → c.le e₂.2 = true) →
      c.le (s₂.bnd wp ρ h₀ l) = true := by
    intro c hcd hall
    unfold EffectSpec.bnd
    cases hc2 : s₂.cov wp ρ h₀ l with
    | nil => exact hcd
    | cons d ds =>
      have hdMem : d ∈ s₂.cov wp ρ h₀ l := by rw [hc2]; exact List.mem_cons_self ..
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hdMem
      obtain ⟨he₂s, hm₂⟩ := List.mem_filter.mp he₂
      exact change_le_trans (hall e₂ he₂s hm₂) (maxChanges_ge_mem (List.mem_cons_self ..))
  unfold EffectSpec.bnd
  cases hc1 : s₁.cov wp ρ h₀ l with
  | nil =>
    refine bnd2_ge_of_all s₁.dflt hdflt fun e₂ he₂ hm₂ => ?_
    have h2e := List.all_eq_true.mp h2 e₂ he₂
    simp only [Bool.or_eq_true, List.any_eq_true] at h2e
    rcases h2e with hle | ⟨e₁, he₁, hsub⟩
    · exact hle
    · have hm₁ : e₁.1.mem wp ρ h₀ l = true := EffectRegion.sub_sound hcls hsub hlt hm₂
      have : e₁.2 ∈ s₁.cov wp ρ h₀ l := List.mem_map.mpr ⟨e₁, List.mem_filter.mpr ⟨he₁, hm₁⟩, rfl⟩
      rw [hc1] at this; cases this
  | cons d₁ ds₁ =>
    dsimp only
    have hd₁Mem : maxChanges (d₁ :: ds₁) ∈ s₁.cov wp ρ h₀ l := by
      rw [hc1]; exact maxChanges_mem_of_ne_nil (by simp)
    obtain ⟨e₁, he₁, heq₁⟩ := List.mem_map.mp hd₁Mem
    obtain ⟨he₁s, hm₁⟩ := List.mem_filter.mp he₁
    rw [← heq₁]
    have h1e := List.all_eq_true.mp h1 e₁ he₁s
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h1e
    rcases h1e with ⟨e₂, he₂, hsub, hle⟩ | ⟨hcd, hdisj⟩
    · have hm₂ : e₂.1.mem wp ρ h₀ l = true := EffectRegion.sub_sound hcls hsub hlt hm₁
      have hmem₂ : e₂.2 ∈ s₂.cov wp ρ h₀ l := List.mem_map.mpr ⟨e₂, List.mem_filter.mpr ⟨he₂, hm₂⟩, rfl⟩
      cases hc2 : s₂.cov wp ρ h₀ l with
      | nil => rw [hc2] at hmem₂; cases hmem₂
      | cons d₂ ds₂ =>
        rw [hc2] at hmem₂
        exact change_le_trans hle (maxChanges_ge_mem hmem₂)
    · change e₁.2.le (s₂.bnd wp ρ h₀ l) = true
      refine bnd2_ge_of_all e₁.2 hcd fun e₂ he₂ hm₂ => ?_
      have hde := List.all_eq_true.mp hdisj e₂ he₂
      simp only [Bool.or_eq_true] at hde
      rcases hde with hle | hdis
      · exact hle
      · exact False.elim (EffectRegion.disjoint_sound hok hρ hρ hwp
          (List.all_eq_true.mp hwf₁ e₁ he₁s) (List.all_eq_true.mp hwf₂ e₂ he₂) hdis hlt hm₁ hm₂)

/-! ## Step composition for body checking -/

/-- **Composing an `EffectSpec` with one step's footprint `Post Ψ σ h h'`**:
if `spec` holds from `h₀` to `h` and every entry `(r, c) ∈ Ψ` maps every old
location `l < h₀.length` it touches into a region where `c ≤ spec.bnd wp ρ₀ h₀ l`,
then `spec` holds from `h₀` to `h'`. -/
theorem EffectSpec.compose_step {spec : EffectSpec} {wp : WorldPreds} {ρ₀ σ : Env} {h₀ h h' : Heap} {Ψ : Footprint}
    (hs : spec.Holds wp ρ₀ h₀ h) (hstep : Post Ψ σ h h')
    (hfit : ∀ e ∈ Ψ, ∀ l < h₀.length, e.1.mem σ h l = true → e.2.le (spec.bnd wp ρ₀ h₀ l) = true) :
    spec.Holds wp ρ₀ h₀ h' := by
  refine ⟨Nat.le_trans hs.1 hstep.1, fun l v₀ hv₀ => ?_⟩
  have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv₀).1
  obtain ⟨v₁, hv₁, hc₁⟩ := hs.2 l v₀ hv₀
  obtain ⟨v₂, hv₂, hc₂⟩ := hstep.2 l v₁ hv₁
  refine ⟨v₂, hv₂, ?_⟩
  rcases hc₂ with rfl | ⟨e, he, hm, hce⟩
  · exact hc₁
  · exact hc₁.trans hs.1 (hce.mono (hfit e he l hlt hm))

/-- When `spec` has `bnd wp ρ₀ h₀ l = .keep` for every `l` in `reach x acc` (at a
well-formed entry state with `prefixClosed acc`), `spec.Holds wp ρ₀ h₀ h` implies
`reachMem acc ρ₀ h x = reachMem acc ρ₀ h₀ x`. -/
theorem EffectSpec.reach_stable {n : Nat} {W : WorldT n} {spec : EffectSpec} {wp : WorldPreds} {ρ₀ : Env} {h₀ h : Heap}
    (hok : HeapOk n W h₀) (hρ : RootsOk W ρ₀) {x : Nat} {acc : List AccPath}
    (hwf : AccPath.prefixClosed acc = true)
    (hkeep : ∀ l < h₀.length, reachMem acc ρ₀ h₀ x l = true → spec.bnd wp ρ₀ h₀ l = .keep)
    (hs : spec.Holds wp ρ₀ h₀ h) (l : Nat) :
    reachMem acc ρ₀ h x l = reachMem acc ρ₀ h₀ x l := by
  refine reachMem_stable hwf (fun m hm => ?_) l
  have hlt := reachMem_lt_length hok hρ hwf hm
  obtain ⟨v, hv⟩ : ∃ v, h₀[m]? = some v := ⟨h₀[m], List.getElem?_eq_getElem hlt⟩
  obtain ⟨v', hv', hc⟩ := hs.2 m v hv
  rw [hkeep m hlt hm] at hc
  simp only [Change.Holds] at hc
  rw [hv', hv, hc]

/-- When an `EffectSpec` keeps a reach entry `(.reach x acc, .keep)` and every
other entry of `spec` whose change is not `.keep` is disjoint from `.reach x acc`,
every `l < h₀.length` in `reach x acc` has `spec.bnd wp ρ₀ h₀ l = .keep`. -/
theorem EffectSpec.bnd_keep_of_reach {n : Nat} {W : WorldT n} {spec : EffectSpec} {wp : WorldPreds} {ρ₀ : Env} {h₀ : Heap}
    (hok : HeapOk n W h₀) (hρ : RootsOk W ρ₀) (hwp : wp.FieldOk W) (hwf : spec.wf = true)
    {x : Nat} {acc : List AccPath} (hmem : (.reach x acc, .keep) ∈ spec.entries)
    (hother : ∀ e ∈ spec.entries, e.2 = .keep ∨ e.1.disjoint (.reach x acc) = true)
    {l : Nat} (hlt : l < h₀.length) (hl : reachMem acc ρ₀ h₀ x l = true) :
    spec.bnd wp ρ₀ h₀ l = .keep := by
  have hwfR : (EffectRegion.reach x acc).wf = true := List.all_eq_true.mp hwf _ hmem
  have hcovMem : Change.keep ∈ spec.cov wp ρ₀ h₀ l :=
    List.mem_map.mpr ⟨(.reach x acc, .keep), List.mem_filter.mpr ⟨hmem, hl⟩, rfl⟩
  have hallKeep : ∀ c ∈ spec.cov wp ρ₀ h₀ l, c = .keep := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨heS, hm⟩ := List.mem_filter.mp he
    rcases hother e heS with hk | hd
    · exact hk
    · exact False.elim (EffectRegion.disjoint_sound hok hρ hρ hwp
        (List.all_eq_true.mp hwf e heS) hwfR hd hlt hm hl)
  unfold EffectSpec.bnd
  cases hcs : spec.cov wp ρ₀ h₀ l with
  | nil => rw [hcs] at hcovMem; cases hcovMem
  | cons c cs =>
    dsimp only
    have hmax : maxChanges (c :: cs) ∈ spec.cov wp ρ₀ h₀ l := by
      rw [hcs]; exact maxChanges_mem_of_ne_nil (by simp)
    exact hallKeep _ hmax

/-! ## Caller-side declared-reach framing (`inReach`) -/

/-- Whether a concrete `Footprints.Region` lies inside one of the tracked reach
pairs `(slot, acc, pathPrefix)` (where `ρ slot ∈ reachVals h (ρ root) pathPrefix`). -/
def inReachPairs (pairs : List (Nat × List AccPath × List String)) : Region → Bool
  | .field x k => pairs.any fun (s, acc, a) => s == x && declaresAt acc a k
  | .path x p k => !(p.contains "[*]") && pairs.any fun (s, acc, a) => s == x && declaresAt acc (a ++ p) k
  | .spine x p => !(p.contains "[*]") && pairs.any fun (s, acc, a) => s == x && acc.any fun e => e.path == a ++ p && e.array
  | .cells x => pairs.any fun (s, acc, a) => s == x && acc.any fun e => e.path == a && e.array
  | .pathCells x p => !(p.contains "[*]") && pairs.any fun (s, acc, a) => s == x && acc.any fun e => e.path == a ++ p && e.array
  | .elemSpines x p => !(p.contains "[*]") && pairs.any fun (s, acc, a) => s == x && acc.any fun e => e.path == a ++ p ++ ["[*]"] && e.array
  | .fields _ | .pathFields _ _ | .viewBuffer _ _ | .cls _ | .all | .allFields => false

/-- **Soundness of `inReachPairs`**: if every pair `(s, acc, a) ∈ pairs` holds
`ρ s ∈ reachVals h (ρ root) a` for some root with `reachMem acc ρ h root` in
`keepRoots`, then every location of any region accepted by `inReachPairs` lies
in `reachMem` of one of those roots. -/
theorem inReachPairs_mem {ρ : Env} {h : Heap}
    {pairs : List (Nat × List AccPath × List String)}
    {P : Nat → List AccPath → Prop}
    (hpairs : ∀ s acc a, (s, acc, a) ∈ pairs → ∃ root, P root acc ∧ ρ s ∈ reachVals h (ρ root) a)
    {r : Region} (hir : inReachPairs pairs r = true) {l : Nat} (hm : r.mem ρ h l = true) :
    ∃ root acc, P root acc ∧ reachMem acc ρ h root l = true := by
  cases r with
  | fields _ | pathFields _ _ | viewBuffer _ _ | cls _ | all | allFields => simp [inReachPairs] at hir
  | field x k =>
    simp only [inReachPairs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hir
    obtain ⟨⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
    obtain ⟨root, hP, hrv⟩ := hpairs s acc a hmem
    exact ⟨root, acc, hP, declaresAt_mem_accEntryLocs hd hrv (by simpa [Region.mem] using hm)⟩
  | path x p k =>
    simp only [inReachPairs, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hir
    obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, hd⟩ := hir
    obtain ⟨root, hP, hrv⟩ := hpairs s acc a hmem
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ s) p with
    | none => rw [hr] at hm; cases hm
    | some u =>
      rw [hr] at hm; simp only [beq_iff_eq] at hm
      have hu : u ∈ reachVals h (ρ root) (a ++ p) :=
        (reachVals_append h (ρ root) a p u).mpr ⟨ρ s, hrv, readPath_mem_reachVals h hne hr⟩
      exact ⟨root, acc, hP, declaresAt_mem_accEntryLocs hd hu hm⟩
  | spine x p =>
    simp only [inReachPairs, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hir
    obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, e, he, hep, harr⟩ := hir
    obtain ⟨root, hP, hrv⟩ := hpairs s acc a hmem
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ s) p with
    | none => rw [hr] at hm; cases hm
    | some u =>
      rw [hr] at hm; simp only [beq_iff_eq] at hm
      have hu : u ∈ reachVals h (ρ root) e.path := by
        rw [hep, reachVals_append]
        exact ⟨ρ s, hrv, readPath_mem_reachVals h hne hr⟩
      refine ⟨root, acc, hP, List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr
        ⟨u, hu, List.contains_iff_mem.mpr ?_⟩⟩⟩
      simp only [accEntryLocs, harr, ite_true, List.mem_append, Option.mem_toList]
      cases u with
      | objAt fs c i =>
        simp only [HeapKnowledge.elementsOf] at hm
        cases hlk : fs.lookup arraySpineKey with
        | some sp =>
          rw [hlk] at hm; cases hm
          exact .inr (.inl (.inl (by simpa [fieldsOf] using hlk)))
        | none =>
          rw [hlk] at hm
          cases c with
          | view sp f m => cases hm; exact .inr (.inl (.inr rfl))
          | _ => simp at hm
      | _ => simp [HeapKnowledge.elementsOf] at hm
  | cells x =>
    simp only [inReachPairs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hir
    obtain ⟨⟨s, acc, a⟩, hmem, rfl, e, he, hep, harr⟩ := hir
    obtain ⟨root, hP, hrv⟩ := hpairs s acc a hmem
    simp only [Region.mem, List.contains_iff_mem] at hm
    refine ⟨root, acc, hP, List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr
      ⟨ρ s, by rwa [hep], List.contains_iff_mem.mpr ?_⟩⟩⟩
    simp only [accEntryLocs, harr, ite_true, List.mem_append, List.mem_filterMap, id_eq]
    exact .inr (.inr ⟨some l, hm, rfl⟩)
  | pathCells x p =>
    simp only [inReachPairs, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hir
    obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, e, he, hep, harr⟩ := hir
    obtain ⟨root, hP, hrv⟩ := hpairs s acc a hmem
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ s) p with
    | none => rw [hr] at hm; cases hm
    | some u =>
      rw [hr] at hm; simp only [List.contains_iff_mem] at hm
      have hu : u ∈ reachVals h (ρ root) e.path := by
        rw [hep, reachVals_append]
        exact ⟨ρ s, hrv, readPath_mem_reachVals h hne hr⟩
      refine ⟨root, acc, hP, List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr
        ⟨u, hu, List.contains_iff_mem.mpr ?_⟩⟩⟩
      simp only [accEntryLocs, harr, ite_true, List.mem_append, List.mem_filterMap, id_eq]
      exact .inr (.inr ⟨some l, hm, rfl⟩)
  | elemSpines x p =>
    simp only [inReachPairs, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hir
    obtain ⟨hne, ⟨s, acc, a⟩, hmem, rfl, e, he, hep, harr⟩ := hir
    obtain ⟨root, hP, hrv⟩ := hpairs s acc a hmem
    simp only [Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ s) p with
    | none => rw [hr] at hm; cases hm
    | some v =>
      rw [hr] at hm
      simp only [List.any_eq_true] at hm
      obtain ⟨o, ho, hlk⟩ := hm
      cases o with
      | none => simp at hlk
      | some c =>
        cases hc : h[c]? with
        | none => simp [hc] at hlk
        | some u =>
          simp only [hc, beq_iff_eq] at hlk
          have hv : v ∈ reachVals h (ρ root) (a ++ p) :=
            (reachVals_append h (ρ root) a p v).mpr ⟨ρ s, hrv, readPath_mem_reachVals h hne hr⟩
          have hu : u ∈ reachVals h (ρ root) e.path := by
            rw [hep, reachVals_snoc]
            refine ⟨v, hv, ?_⟩
            simp only [stepVal, beq_self_eq_true, ite_true, List.mem_filterMap]
            exact ⟨some c, ho, by simpa using hc⟩
          refine ⟨root, acc, hP, List.any_eq_true.mpr ⟨e, he, List.any_eq_true.mpr
            ⟨u, hu, List.contains_iff_mem.mpr ?_⟩⟩⟩
          simp only [accEntryLocs, harr, ite_true, List.mem_append, Option.mem_toList]
          exact .inr (.inl (.inl hlk))

/-! ## Module-confined state (`@state`) and world-predicate theorems -/

/-- `EffectSpec.Holds` depends on `wp` only on allocated locations `< h₀.length`. -/
theorem EffectSpec.holds_wp_congr {spec : EffectSpec} {wp₁ wp₂ : WorldPreds} {ρ : Env} {h₀ h : Heap}
    (heq : ∀ l < h₀.length, wp₁.modLoc l = wp₂.modLoc l ∧ wp₁.fieldLoc l = wp₂.fieldLoc l) :
    spec.Holds wp₁ ρ h₀ h ↔ spec.Holds wp₂ ρ h₀ h := by
  have hb : ∀ l < h₀.length, spec.bnd wp₁ ρ h₀ l = spec.bnd wp₂ ρ h₀ l := by
    intro l hlt
    have hc : spec.cov wp₁ ρ h₀ l = spec.cov wp₂ ρ h₀ l := by
      unfold EffectSpec.cov
      congr 1
      apply List.filter_congr
      intro e _
      cases e.1 <;> simp [EffectRegion.mem, (heq l hlt).1, (heq l hlt).2]
    simp [EffectSpec.bnd, hc]
  refine and_congr Iff.rfl (forall₂_congr fun l v => imp_congr_right fun hv => ?_)
  have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv).1
  rw [hb l hlt]

/-- When `spec` contains neither `.modState` nor `.fields`, `spec.Holds` is independent of `wp`. -/
theorem EffectSpec.holds_wp_irrel {spec : EffectSpec} {wp₁ wp₂ : WorldPreds} {ρ : Env} {h₀ h : Heap}
    (hno : spec.entries.all (fun e => e.1 != .modState && e.1 != .fields) = true) :
    spec.Holds wp₁ ρ h₀ h ↔ spec.Holds wp₂ ρ h₀ h := by
  have hb : ∀ l, spec.bnd wp₁ ρ h₀ l = spec.bnd wp₂ ρ h₀ l := by
    intro l
    have hc : spec.cov wp₁ ρ h₀ l = spec.cov wp₂ ρ h₀ l := by
      unfold EffectSpec.cov
      congr 1
      apply List.filter_congr
      intro e he
      have hne := List.all_eq_true.mp hno e he
      cases hr : e.1 with
      | base _ | reach _ _ => rfl
      | modState | fields => simp [hr] at hne
    simp [EffectSpec.bnd, hc]
  exact and_congr Iff.rfl (forall₂_congr fun l _ => imp_congr_right fun _ => by rw [hb l])

/-- Any heap-growing transition that keeps every public location (`wp.modLoc l = false`)
unchanged satisfies any `EffectSpec` that admits `(.modState, .any)`. -/
theorem EffectSpec.holds_of_keep_outside_confined {spec : EffectSpec} {wp : WorldPreds}
    {ρ : Env} {h₀ h : Heap}
    (hmem : (.modState, .any) ∈ spec.entries)
    (hlen : h₀.length ≤ h.length)
    (hkeep : ∀ l < h₀.length, wp.modLoc l = false → h[l]? = h₀[l]?) :
    spec.Holds wp ρ h₀ h := by
  refine ⟨hlen, fun l v hv => ?_⟩
  have hlt : l < h₀.length := (List.getElem?_eq_some_iff.mp hv).1
  cases hm : wp.modLoc l with
  | false =>
    exact ⟨v, (hkeep l hlt hm).trans hv, Change.Holds.refl _ _ _⟩
  | true =>
    have hlt' : l < h.length := Nat.lt_of_lt_of_le hlt hlen
    refine ⟨h[l]'hlt', List.getElem?_eq_getElem hlt', ?_⟩
    have hcovMem : Change.any ∈ spec.cov wp ρ h₀ l :=
      List.mem_map.mpr ⟨(.modState, .any), List.mem_filter.mpr ⟨hmem, by simpa [EffectRegion.mem] using hm⟩, rfl⟩
    unfold EffectSpec.bnd
    cases hcs : spec.cov wp ρ h₀ l with
    | nil => rw [hcs] at hcovMem; cases hcovMem
    | cons c cs =>
      have hge := maxChanges_ge_mem (cs := c :: cs) (c := .any) (by rw [← hcs]; exact hcovMem)
      have heq : maxChanges (c :: cs) = .any := by
        cases hmx : maxChanges (c :: cs) <;> simp [hmx, Change.le, Change.rank] at hge ⊢
      dsimp only; rw [heq]; trivial

/-- Any `isModStateOnly` specification keeps every old non-confined location
(`wp.modLoc l = false`) unchanged. -/
theorem EffectSpec.holds_modStateOnly_keeps_public {spec : EffectSpec} {wp : WorldPreds}
    {ρ : Env} {h₀ h : Heap}
    (hmo : spec.isModStateOnly = true)
    (hs : spec.Holds wp ρ h₀ h)
    {l : Nat} (hlt : l < h₀.length) (hnc : wp.modLoc l = false) :
    h[l]? = h₀[l]? := by
  simp only [EffectSpec.isModStateOnly, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at hmo
  obtain ⟨hdflt, hentries⟩ := hmo
  have hv : h₀[l]? = some (h₀[l]'hlt) := List.getElem?_eq_getElem hlt
  obtain ⟨v', hv', hch⟩ := hs.2 l _ hv
  have hbnd : spec.bnd wp ρ h₀ l = .keep := by
    unfold EffectSpec.bnd
    cases hcs : spec.cov wp ρ h₀ l with
    | nil => exact hdflt
    | cons c cs =>
      dsimp only
      have hmax : maxChanges (c :: cs) ∈ spec.cov wp ρ h₀ l := by
        rw [hcs]; exact maxChanges_mem_of_ne_nil (by simp)
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmax
      obtain ⟨heS, hm⟩ := List.mem_filter.mp he
      rw [← heq]
      rcases hentries e heS with heMod | heKeep
      · rw [heMod] at hm; simp [EffectRegion.mem, hnc] at hm
      · exact heKeep
  rw [hbnd] at hch
  simp only [Change.Holds] at hch
  rw [hv', hv, hch]

end Verification.CallEffects
