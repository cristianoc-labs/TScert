module

public import Verification.Semantics.Reach.Confinement
public import Verification.Programs.PromiseCalls
public import Verification.Programs.Parametricity
public import Verification.Programs.GraphCode
public import Verification.Programs.CertificateProducer

@[expose] public section

/-! # Checked local-object confinement

An untrusted per-node confinement table (`Table`) assigns each graph label `l`
four slot lists (`NodeConf`) over its claim context `0 .. width - 1`:
- `owned`: slots whose own non-spine field locations lie in `Priv`;
- `ownedArr`: slots whose spine location and element cells lie in `Priv`;
- `ownedSpines`: slots holding a fresh `.arr` spine whose cells lie in `Priv`;
- `holders`: a superset of all slots `< width` whose value may directly reach
  `Priv`.

`Table.framedNodes` lists labels whose expression mentions no slot in `holders`
(`freeSlotsNotIn width 0 pre.holders node.expression = true`); at each such
node, `Table.framed` supplies `Confinement.confinedFootprint pre.owned pre.ownedArr`
so the single pass keeps every index fact, cell fact and read link over those
confined objects across arbitrary-effect calls (including `top`).

`checkNode` checks each visited node's transition against its checked step
derivation (`derivChecked`) and outgoing edges (`edgeOk`). `checkNode_sound`
proves `ConfinedAt` preservation on normal and exceptional exits and discharges
`Footprints.Supported` at every framed node via
`Confinement.steps_confined_unreachable`, `Confinement.closedOut_of_keep_outside`,
and `PromiseCalls.callerFrame_post`, with zero client trust. -/
namespace Verification.LocalConfinement

open Verification Footprints HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates CertificateProducer
open Verification.TolerantFrames.Reach
open Verification.Confinement

/-- Per-node confinement state over the node's entry slots `0 .. width - 1`. -/
structure NodeConf where
  owned : List Nat := []
  ownedArr : List Nat := []
  ownedSpines : List Nat := []
  holders : List Nat := []
  /-- Slots whose values satisfy `ModuleOwnership.DirectOldPublic W₀ h₀`
  (every direct heap reference lies in `[0, h₀.length)` with `owner = none`). -/
  publicSlots : List Nat := []
  /-- Slots whose every own field location (including `arraySpineKey`) lies at
  or above `h₀.length`. Heap-independent: survives every step and loop. -/
  freshFields : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- Untrusted confinement proposal for a function's graph. -/
structure Table where
  nodes : Array NodeConf
  framedNodes : List Nat := []
  allocPriv : List Nat := []
  outsideNodes : List (Nat × Nat) := []
  /-- Optional module-confined entry holder slots; when `some mh`, the walk
  assumes `EntryPublic width mh` at `start` and checks `publicSlots` and
  `modOutsideNodes`. -/
  modHolders : Option (List Nat) := none
  /-- Call nodes `(l, sp)` framed by a closed `EffectSpec` `sp` over
  `publicSlots` and local confined slots. -/
  modOutsideNodes : List (Nat × CallEffects.EffectSpec) := []
  deriving DecidableEq, Repr

def Table.at (t : Table) (l : Nat) : NodeConf :=
  t.nodes.getD l {}

/-- The frame support specs induced by `t` at label `l`, combining local
confined footprints, outside-of-holders specs, and closed `@state` specs. -/
def Table.specsAt (t : Table) (l : Nat) : List FrameSpec :=
  let nc := t.at l
  let s1 :=
    if t.framedNodes.contains l && !(nc.owned.isEmpty && nc.ownedArr.isEmpty) then
      [.footprint (confinedFootprint nc.owned nc.ownedArr)]
    else []
  let s2 := (t.outsideNodes.filter (·.1 == l)).filterMap fun (_, w) =>
    if nc.owned.isEmpty && nc.ownedArr.isEmpty then none
    else some (.outside w nc.holders)
  let s3 := (t.modOutsideNodes.filter (·.1 == l)).filterMap fun (_, sp) =>
    if nc.publicSlots.isEmpty then none
    else some (.modSpec sp nc.publicSlots nc.owned nc.ownedArr nc.freshFields)
  s1 ++ s2 ++ s3

/-- The `SinglePass.framed` list induced by `t`, combining all support specs
per framed label so no spec shadows another under `SinglePass.framedAt`. -/
def Table.framed (t : Table) : List (Nat × List FrameSpec) :=
  let ls := (t.framedNodes ++ t.outsideNodes.map (·.1) ++ t.modOutsideNodes.map (·.1)).eraseDups
  ls.filterMap fun l =>
    let ss := t.specsAt l
    if ss.isEmpty then none else some (l, ss)

def NodeConf.shift (nc : NodeConf) : NodeConf :=
  { owned := nc.owned.map (· + 1)
    ownedArr := nc.ownedArr.map (· + 1)
    ownedSpines := nc.ownedSpines.map (· + 1)
    holders := nc.holders.map (· + 1)
    publicSlots := nc.publicSlots.map (· + 1)
    freshFields := nc.freshFields.map (· + 1) }

/-! ## Inert types (values with no heap references or code) -/

/-- Whether a normalized clause admits only primitive (`Reach.Inert`) values. -/
def inertClause {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .bool | .boolLit _ | .num | .numLit _ | .undef
  | .str | .strLit _ | .bigint | .symbol | .bigintLit _ | .symbolLit _
  | .numIn _ | .strIn _ | .int => true
  | _ => false

/-- Whether every value of type `A` in `G` is `Reach.Inert`. -/
def inertTy [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all inertClause

theorem inertClause_sound {G : NormalGraph ι} {c : PositiveNormalization.Clause (List ι)} {n W v}
    (hc : inertClause c = true) (hv : clauseSem G c n W v) : Inert allC v := by
  replace hv := hv.1
  cases c <;> simp only [inertClause, reduceCtorEq] at hc
  case nul =>
    have : v = .nul := by simpa [PositiveNormalization.semWithArgsWith, nulT] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case bool =>
    have : v = .tru ∨ v = .fls := by simpa [PositiveNormalization.semWithArgsWith, boolT] using hv
    rcases this with rfl | rfl <;> exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case boolLit b =>
    have : v = if b then .tru else .fls := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; cases b <;> exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case num =>
    obtain ⟨b, rfl⟩ : ∃ b, v = .num b := by simpa [PositiveNormalization.semWithArgsWith, numT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case numLit b =>
    have : v = .num b := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case undef =>
    have : v = .undef := by simpa [PositiveNormalization.semWithArgsWith, undefT] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case str =>
    obtain ⟨s, rfl⟩ : ∃ s, v = .str s := by simpa [PositiveNormalization.semWithArgsWith, strT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case strLit s =>
    have : v = .str s := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case bigint =>
    obtain ⟨i, rfl⟩ : ∃ i, v = .bigint i := by simpa [PositiveNormalization.semWithArgsWith, bigintT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case symbol =>
    obtain ⟨i, rfl⟩ : ∃ i, v = .sym i := by simpa [PositiveNormalization.semWithArgsWith, symbolT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case bigintLit i =>
    have : v = .bigint i := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case symbolLit i =>
    have : v = .sym i := by simpa [PositiveNormalization.semWithArgsWith] using hv
    subst this; exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case numIn S =>
    obtain ⟨b, -, rfl⟩ : ∃ b ∈ S, v = .num b := by simpa [PositiveNormalization.semWithArgsWith] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case strIn S =>
    obtain ⟨s, -, rfl⟩ : ∃ s ∈ S, v = .str s := by simpa [PositiveNormalization.semWithArgsWith] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩
  case int =>
    obtain ⟨b, rfl, -⟩ : ∃ b, v = .num b ∧ SafeIntegers.safeIntOfBits b ≠ none := by
      simpa [PositiveNormalization.semWithArgsWith, PositiveNormalization.intT] using hv
    exact ⟨fun a => by cases a <;> rfl, rfl⟩

theorem inertTy_sound [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι} {n W v}
    (hi : inertTy G A = true) (hv : meaning G A n W v) : Inert allC v := by
  simp only [inertTy, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨hplain, hall⟩ := hi
  obtain ⟨c, hcm, hsem⟩ := (expand_sem G A hplain n W v).mp hv
  exact inertClause_sound (hall c hcm) hsem

theorem inertTy_reassign [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι) (A : Ty ι) :
    inertTy (reassign G η) A = inertTy G A := rfl

/-! ## Bounded `HoldersCover` and free-slot checks -/

/-- Every slot `< width` outside `holders` holds a value with `NoPriv Priv`. -/
def HoldersCoverB (width : Nat) (ρ : Env) (holders : List Nat) (Priv : Nat → Prop) : Prop :=
  ∀ y, y < width → y ∉ holders → NoPriv Priv (ρ y)

mutual
/-- Executable check that every free slot of `t` at depth `d` is `< width` and
lies outside `holders`. -/
def freeSlotsNotIn (width d : Nat) (holders : List Nat) : Tm → Bool
  | .var i => i < d || (i - d < width && !holders.contains (i - d))
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => true
  | .objAt _ .absent _ => true
  | .makeAt .absent _ args => freeSlotsNotInAll width d holders args
  | .objAt _ (.bound t r pre) _ =>
      freeSlotsNotIn width d holders t && freeSlotsNotIn width d holders r && freeSlotsNotInAll width d holders pre
  | .makeAt (.bound t r pre) _ args =>
      freeSlotsNotIn width d holders t && freeSlotsNotIn width d holders r &&
      freeSlotsNotInAll width d holders pre && freeSlotsNotInAll width d holders args
  | .objAt _ (.graph _ _ _ _ caps _ _ _) _ => freeSlotsNotInAll width d holders caps
  | .makeAt (.graph _ _ _ _ caps _ _ _) _ args =>
      freeSlotsNotInAll width d holders caps && freeSlotsNotInAll width d holders args
  | .letE a b => freeSlotsNotIn width d holders a && freeSlotsNotIn width (d + 1) holders b
  | .invoke f r args =>
      freeSlotsNotIn width d holders f && freeSlotsNotIn width d holders r && freeSlotsNotInAll width d holders args
  | .construct f args => freeSlotsNotIn width d holders f && freeSlotsNotInAll width d holders args
  | .writeAt _ a b | .arith _ a b | .elemAt a b | .indexAt a b | .merge _ a b | .makeKey a b =>
      freeSlotsNotIn width d holders a && freeSlotsNotIn width d holders b
  | .readAt _ a | .test _ a | .lenOf a | .spread a | .throw a => freeSlotsNotIn width d holders a
  | .setElem a b c =>
      freeSlotsNotIn width d holders a && freeSlotsNotIn width d holders b && freeSlotsNotIn width d holders c
  | .arrLit args => freeSlotsNotInAll width d holders args
  | .ite c a b =>
      freeSlotsNotIn width d holders c && freeSlotsNotIn width d holders a && freeSlotsNotIn width d holders b
  | _ => false

def freeSlotsNotInAll (width d : Nat) (holders : List Nat) : List Tm → Bool
  | [] => true
  | a :: as => freeSlotsNotIn width d holders a && freeSlotsNotInAll width d holders as
end

private theorem freeSlotsNotInAll_iff (width d : Nat) (holders : List Nat) :
    ∀ xs, freeSlotsNotInAll width d holders xs = true ↔ ∀ a ∈ xs, freeSlotsNotIn width d holders a = true
  | [] => by simp [freeSlotsNotInAll]
  | a :: as => by
    simp only [freeSlotsNotInAll, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    rw [freeSlotsNotInAll_iff width d holders as]

theorem freeSlotsNotIn_sound {width : Nat} {holders : List Nat}
    {P : Nat → Prop} (hh : ∀ y, y < width → y ∉ holders → P y) :
    ∀ (t : Tm) (d : Nat), freeSlotsNotIn width d holders t = true → FreeSlotsOk d P t := by
  intro t
  induction t using Tm.induct
  case var i =>
    intro d h
    simp only [FreeSlotsOk]
    intro hge
    simp only [freeSlotsNotIn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with hlt | ⟨hltw, hnm⟩
    · omega
    · exact hh (i - d) hltw (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnm; cases hnm)
  case invoke f r args ihf ihr iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨ihf d h.1.1, ihr d h.1.2, fun a ha => iha a ha d (h.2 a ha)⟩
  case construct f args ihf iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨ihf d h.1, fun a ha => iha a ha d (h.2 a ha)⟩
  case letE a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb (d + 1) h.2⟩
  case objBound fs oid t r pre iht ihr ihp =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨iht d h.1.1, ihr d h.1.2, fun a ha => ihp a ha d (h.2 a ha)⟩
  case makeBound t r pre ns args iht ihr ihp iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨iht d h.1.1.1, ihr d h.1.1.2, fun a ha => ihp a ha d (h.1.2 a ha), fun a ha => iha a ha d (h.2 a ha)⟩
  case alloc ns args iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, freeSlotsNotInAll_iff] at h
    exact fun a ha => iha a ha d (h a ha)
  case objGraph fs oid n E K st caps k r comp _ ihc =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, freeSlotsNotInAll_iff] at h
    exact fun a ha => ihc a ha d (h a ha)
  case makeGraph n E K st caps k r comp ns args _ ihc iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true, freeSlotsNotInAll_iff] at h
    exact ⟨fun a ha => ihc a ha d (h.1 a ha), fun a ha => iha a ha d (h.2 a ha)⟩
  case arrLit args iha =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, freeSlotsNotInAll_iff] at h
    exact fun a ha => iha a ha d (h a ha)
  case setElem a b c iha ihb ihc =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1.1, ihb d h.1.2, ihc d h.2⟩
  case ite c a b ihc iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨ihc d h.1.1, iha d h.1.2, ihb d h.2⟩
  case write f a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case arith op a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case elemAt a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case index a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case merge dr a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case makeKey a b iha ihb =>
    intro d h; simp only [FreeSlotsOk]
    simp only [freeSlotsNotIn, Bool.and_eq_true] at h
    exact ⟨iha d h.1, ihb d h.2⟩
  case read f a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  case test k a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  case lenOf a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  case spread a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  case throw a iha =>
    intro d h; simp only [FreeSlotsOk]; exact iha d h
  all_goals
    intro d h
    simp [freeSlotsNotIn, FreeSlotsOk] at h ⊢

/-! ## Confined-effect footprints -/

/-- Whether a footprint modifies only locations inside `owned` (non-spine fields)
or `ownedArr` (cells, or spines at `≤ .grow`). Every other location is strictly
`.keep` (necessary because `InitStep` and `ScalarStep` admit object values). -/
def frameConfined (owned ownedArr : List Nat) (Φ : Footprint) : Bool :=
  Φ.all fun (R, δ) =>
    δ == .keep ||
    owned.any (fun x => regionSub R (.fields x)) ||
    ownedArr.any (fun x => regionSub R (.cells x)) ||
    (δ != .any && ownedArr.any (fun x => regionSub R (.spine x [])))

/-- Normalize empty-path `Footprints.Region` variants to their canonical direct forms
(`.field`, `.fields`, `.cells`), preserving `Region.mem` identically. -/
def normalizeBaseRegion : Region → Region
  | .path x [] k => .field x k
  | .pathFields x [] => .fields x
  | .pathCells x [] => .cells x
  | r => r

private theorem normalizeBaseRegion_mem (r : Region) (ρ : Env) (h : Heap) (l : Nat) :
    (normalizeBaseRegion r).mem ρ h l = r.mem ρ h l := by
  cases r with
  | path x p k =>
    cases p <;> simp [normalizeBaseRegion, Region.mem, HeapKnowledge.readPath]
  | pathFields x p =>
    cases p <;> simp [normalizeBaseRegion, Region.mem, HeapKnowledge.readPath]
  | pathCells x p =>
    cases p <;> simp [normalizeBaseRegion, Region.mem, HeapKnowledge.readPath]
  | _ => rfl

/-- Convert a `.keep`-default `EffectSpec` whose non-`keep` entries are all `.base`
regions into an equivalent `Footprint` (returning `none` otherwise). -/
def specToFootprint (sp : CallEffects.EffectSpec) : Option Footprint :=
  if sp.dflt != .keep then none
  else
    sp.entries.foldr
      (fun (R, δ) acc =>
        match acc with
        | none => none
        | some Φ =>
          if δ == .keep then some Φ
          else match R with
            | .base r => some ((normalizeBaseRegion r, δ) :: Φ)
            | _ => none)
      (some [])

/-- Whether an `EffectSpec` is `.keep`-default and every non-`keep` entry is confined
to `owned` / `ownedArr` (mirroring `frameConfined` for polymorphic call results). -/
def specConfined (owned ownedArr : List Nat) (sp : CallEffects.EffectSpec) : Bool :=
  match specToFootprint sp with
  | some Φ => frameConfined owned ownedArr Φ
  | none => false

private theorem specToFootprint_mem {entries : List (CallEffects.EffectRegion × Change)} {Φ : Footprint}
    (hfold : entries.foldr
      (fun (R, δ) acc =>
        match acc with
        | none => none
        | some Φ =>
          if δ == .keep then some Φ
          else match R with
            | .base r => some ((normalizeBaseRegion r, δ) :: Φ)
            | _ => none)
      (some []) = some Φ) :
    ∀ R δ, (R, δ) ∈ entries → δ ≠ .keep → ∃ r, R = .base r ∧ (normalizeBaseRegion r, δ) ∈ Φ := by
  induction entries generalizing Φ with
  | nil => intro _ _ hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨R0, δ0⟩
    simp only [List.foldr_cons] at hfold
    cases htl : tl.foldr _ (some []) with
    | none => rw [htl] at hfold; cases hfold
    | some Φtl =>
      rw [htl] at hfold
      intro R δ hm hne
      rcases List.mem_cons.mp hm with heq | hmt
      · cases heq
        have hbf : (δ0 == Change.keep) = false := by cases δ0 <;> simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hfold
        cases R0 with
        | base r =>
          simp only [Option.some.injEq] at hfold
          subst hfold
          exact ⟨r, rfl, List.mem_cons_self ..⟩
        | _ => cases hfold
      · obtain ⟨r, rfl, hmr⟩ := ih htl R δ hmt hne
        by_cases hk0 : (δ0 == Change.keep) = true
        · simp only [hk0, ↓reduceIte, Option.some.injEq] at hfold
          subst hfold
          exact ⟨r, rfl, hmr⟩
        · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hfold
          cases R0 with
          | base r0 =>
            simp only [Option.some.injEq] at hfold
            subst hfold
            exact ⟨r, rfl, List.mem_cons_of_mem _ hmr⟩
          | _ => cases hfold

private theorem specToFootprint_post {sp : CallEffects.EffectSpec} {Φ : Footprint}
    {modLoc : Nat → Bool} {ρ : Env} {h h' : Heap}
    (hconv : specToFootprint sp = some Φ) (hsp : sp.Holds modLoc ρ h h') :
    Post Φ ρ h h' := by
  unfold specToFootprint at hconv
  cases hd : sp.dflt with
  | keep =>
    simp only [hd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hconv
    refine ⟨hsp.1, fun l v hv => ?_⟩
    obtain ⟨v', hv', hch⟩ := hsp.2 l v hv
    refine ⟨v', hv', ?_⟩
    by_cases hk : sp.bnd modLoc ρ h l = Change.keep
    · rw [hk] at hch; exact .inl hch
    · unfold CallEffects.EffectSpec.bnd at hk
      cases hcs : sp.cov modLoc ρ h l with
      | nil => rw [hcs, hd] at hk; exact (hk rfl).elim
      | cons c1 rest =>
        rw [hcs] at hk
        have hmx := CallEffects.maxChanges_mem_of_ne_nil (cs := c1 :: rest) (by simp)
        have hcin : CallEffects.maxChanges (c1 :: rest) ∈ sp.cov modLoc ρ h l := by rw [hcs]; exact hmx
        simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hcin
        obtain ⟨⟨R, δ⟩, ⟨hmem, hrm⟩, hdeq⟩ := hcin
        dsimp only at hdeq
        have hne : δ ≠ Change.keep := hdeq.symm ▸ hk
        obtain ⟨r, rfl, hΦ⟩ := specToFootprint_mem hconv R δ hmem hne
        refine .inr ⟨(normalizeBaseRegion r, δ), hΦ, ?_, ?_⟩
        · rw [normalizeBaseRegion_mem]; exact hrm
        · rw [CallEffects.EffectSpec.bnd, hcs] at hch
          exact hdeq ▸ hch
  | _ => simp [hd] at hconv

private theorem spineCells_role_elem {n : Nat} {W : WorldT n} {h : Heap} {v : Val} {c : Nat}
    (hok : HeapOk n W h) (hv : RefsOk W v) (hc : some c ∈ spineCells h v) :
    ∃ oc, roleAt W c = some (.owned oc .elem) := by
  have from_spine : ∀ {s : Nat}, (∃ sf os, roleAt W s = some (.owned os (.spine sf))) →
      some c ∈ entriesAt h (some s) → ∃ oc, roleAt W c = some (.owned oc .elem) := by
    intro s ⟨sf, os, hrs⟩ hm
    obtain ⟨u, hu, hcat, hoku⟩ := hok.2 s _ hrs
    simp only [entriesAt, hu, Option.bind_some] at hm
    cases sf with
    | array =>
      obtain ⟨ls, rfl⟩ := hcat
      simp only [spineEntries, Option.getD_some] at hm
      have hr : Ref.elem c ∈ refs (.arr ls) := by
        simp only [refs, spineRefs, List.mem_filterMap]; exact ⟨some c, hm, rfl⟩
      exact hoku _ hr
    | view fmt len buf =>
      obtain ⟨cs, rfl, -⟩ := hcat
      simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hm
      obtain ⟨c', hc', hcc⟩ := hm
      subst hcc
      have hr : Ref.elem c' ∈ refs (.viewSpine fmt buf cs) := by
        simp only [refs, List.mem_cons, List.mem_map]; exact .inr ⟨c', hc', rfl⟩
      exact hoku _ hr
  simp only [spineCells, List.mem_append] at hc
  rcases hc with hc | hc
  · cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      rw [ho] at hc
      cases v with
      | objAt fs cc oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) :=
          hv _ (TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) (lookup_mem_pair ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; exact hsr.elim
        | some r =>
          cases r with
          | mk b o =>
            cases b with
            | spine sf => exact from_spine ⟨sf, o, hrs⟩ hc
            | field _ => rw [hrs] at hsr; exact (hsr.2 rfl).elim
            | cell _ => rw [hrs] at hsr; exact (hsr.2 rfl).elim
            | elem | identity => rw [hrs] at hsr; exact hsr.elim
      | _ => simp [fieldsOf] at ho
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      rw [hd] at hc
      cases v with
      | objAt fs cc oid =>
        cases cc with
        | view s' fmt len =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd
          subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view s' fmt len) oid))
          obtain ⟨buf, ov, hov⟩ := hsr.2
          exact from_spine ⟨.view fmt len buf, ov, hov⟩ hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

private theorem spineCells_lt {n : Nat} {W : WorldT n} {h : Heap} {v : Val} {c : Nat}
    (hok : HeapOk n W h) (hv : RefsOk W v) (hc : some c ∈ spineCells h v) : c < h.length := by
  have hlenW : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  obtain ⟨_, hrc⟩ := spineCells_role_elem hok hv hc
  have := roleAt_lt hrc
  omega

/-- A `Post Φ` transition whose footprint is `frameConfined` leaves every
allocated location outside `Priv` unchanged, and keeps `OwnedArrays` under the
extended private set `Priv ∪ [h.length, h'.length)`. -/
theorem frameConfined_sound {n n' : Nat} {W : WorldT n} {W' : WorldT n'} {Φ : Footprint}
    {ρ : Env} {h h' : Heap} {owned ownedArr : List Nat} {Priv : Nat → Prop}
    (hc : frameConfined owned ownedArr Φ = true)
    (hpost : Post Φ ρ h h')
    (hok : HeapOk n W h) (hok' : HeapOk n' W' h')
    (hof : OwnedFields ρ owned Priv) (hoa : OwnedArrays h ρ ownedArr Priv)
    (hρ : ∀ i, RefsOk W (ρ i)) (hρ' : ∀ i, RefsOk W' (ρ i)) :
    (∀ m, m < h.length → ¬ Priv m → h'[m]? = h[m]?) ∧
    OwnedArrays h' ρ ownedArr (fun loc => Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length)) := by
  have hall := List.all_eq_true.mp hc
  have hlenW : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  have hkeep : ∀ m, m < h.length → ¬ Priv m → h'[m]? = h[m]? := by
    intro m hm hnp
    obtain ⟨v, hv⟩ : ∃ v, h[m]? = some v := ⟨h[m], List.getElem?_eq_getElem hm⟩
    obtain ⟨v', hv', hal⟩ := hpost.2 m v hv
    rcases hal with rfl | ⟨⟨R, δ⟩, hmem, hrm, hch⟩
    · rw [hv', hv]
    · have h1 := hall (R, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at h1
      rcases h1 with ((rfl | ⟨x, hx, hsub⟩) | ⟨x, hx, hsub⟩) | ⟨_, x, hx, hsub⟩
      · simp only [Change.Holds] at hch; rw [hch] at hv'; rw [hv', hv]
      · have hm' := regionSub_mem hsub hrm
        simp only [Region.mem, List.contains_iff_mem] at hm'
        exact absurd (hof x hx m hm') hnp
      · have hm' := regionSub_mem hsub hrm
        simp only [Region.mem, List.contains_iff_mem] at hm'
        exact absurd ((hoa x hx).2 m hm') hnp
      · have hm' := regionSub_mem hsub hrm
        simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm'
        exact absurd ((hoa x hx).1 m hm') hnp
  refine ⟨hkeep, fun x hx => ⟨fun loc hl => .inl ((hoa x hx).1 loc hl), fun loc hl => ?_⟩⟩
  have hloc_lt : loc < h'.length := spineCells_lt hok' (hρ' x) hl
  have spine_kept : ∀ {s : Nat} {sf os}, roleAt W s = some (.owned os (.spine sf)) →
      (∀ c, some c ∈ entriesAt h (some s) → Priv c) →
      some loc ∈ entriesAt h' (some s) → Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length) := by
    intro s sf os hrs hold hc'
    have hslt : s < h.length := by have := roleAt_lt hrs; omega
    obtain ⟨v, hv⟩ : ∃ v, h[s]? = some v := ⟨h[s], List.getElem?_eq_getElem hslt⟩
    obtain ⟨v', hv', hal⟩ := hpost.2 s v hv
    have hsame_or_grow : v' = v ∨ Change.grow.Holds h.length v v' := by
      rcases hal with rfl | ⟨⟨R, δ⟩, hmem, hrm, hch⟩
      · exact .inl rfl
      · have h1 := hall (R, δ) hmem
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.any_eq_true] at h1
        rcases h1 with ((rfl | ⟨y, _, hsub⟩) | ⟨y, _, hsub⟩) | ⟨hne, _, _, _⟩
        · exact .inl hch
        · have hm' := regionSub_mem hsub hrm
          simp only [Region.mem, List.contains_iff_mem, fieldLocs, List.mem_map, List.mem_filter,
            bne_iff_ne] at hm'
          obtain ⟨⟨k, s'⟩, ⟨hpair, hk⟩, hs'⟩ := hm'
          subst hs'
          cases hy : ρ y
          case objAt fs cc oid =>
            rw [hy] at hpair; simp only [fieldsOf] at hpair
            have hsr : SlotRole k (roleAt W s') :=
              (hρ y) (.slot k s') (by rw [hy]; exact TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) hpair)
            rw [hrs] at hsr
            cases sf <;> simp only [SlotRole, Role.owned] at hsr
            exact absurd hsr hk
          all_goals (rw [hy] at hpair; simp [fieldsOf] at hpair)
        · have hm' := regionSub_mem hsub hrm
          simp only [Region.mem, List.contains_iff_mem] at hm'
          obtain ⟨oc, hel⟩ := spineCells_role_elem hok (hρ y) hm'
          rw [hrs] at hel; cases hel
        · have hle : δ.le .grow = true := by cases δ <;> simp_all [Change.le, Change.rank]
          exact .inr (Change.Holds.mono hle hch)
    simp only [entriesAt, hv', Option.bind_some] at hc'
    rcases hsame_or_grow with rfl | hgrow
    · exact .inl (hold loc (by simp only [entriesAt, hv, Option.bind_some]; exact hc'))
    · rcases hgrow with rfl | ⟨ls, ls', rfl, rfl, -, hnew, -⟩ | ⟨_, _, ha'⟩ | ⟨f, b, cs, cs', rfl, rfl, -, hnew⟩
      · exact .inl (hold loc (by simp only [entriesAt, hv, Option.bind_some]; exact hc'))
      · simp only [spineEntries, Option.getD_some] at hc'
        rcases hnew loc hc' with hold' | hge
        · exact .inl (hold loc (by simp [entriesAt, hv, spineEntries, hold']))
        · exact .inr ⟨hge, hloc_lt⟩
      · cases v' <;> simp_all [isArr, spineEntries]
      · simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hc'
        obtain ⟨c₀, hc₀, hce⟩ := hc'
        rw [← hce] at hloc_lt ⊢
        rcases hnew c₀ hc₀ with hold' | hge
        · exact .inl (hold c₀ (by simp [entriesAt, hv, spineEntries, hold']))
        · exact .inr ⟨hge, hloc_lt⟩
  simp only [spineCells, List.mem_append] at hl
  rcases hl with hl | hl
  · cases ho : (fieldsOf (ρ x)).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hl
    | some s =>
      rw [ho] at hl
      cases hvx : ρ x
      case objAt fs cc oid =>
        rw [hvx] at ho; simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) :=
          (hρ x) (.slot arraySpineKey s) (by rw [hvx]; exact TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) (lookup_mem_pair ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; exact hsr.elim
        | some r =>
          cases r with
          | mk b o =>
            cases b with
            | spine sf =>
              exact spine_kept hrs (fun c hc => (hoa x hx).2 c (by
                simp only [spineCells, hvx, fieldsOf, ho, List.mem_append]; exact .inl hc)) hl
            | field _ => rw [hrs] at hsr; exact (hsr.2 rfl).elim
            | cell _ => rw [hrs] at hsr; exact (hsr.2 rfl).elim
            | elem | identity => rw [hrs] at hsr; exact hsr.elim
      all_goals (rw [hvx] at ho; simp [fieldsOf] at ho)
  · cases hd : HeapKnowledge.descriptorSpine (ρ x) with
    | none => simp [hd, entriesAt] at hl
    | some s =>
      rw [hd] at hl
      cases hvx : ρ x
      case objAt fs cc oid =>
        rw [hvx] at hd
        cases cc with
        | view s' fmt len =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd
          subst hd
          have hsr := (hρ x) _ (by rw [hvx]; simp [refs] :
            Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ x))
          obtain ⟨buf, ov, hov⟩ := hsr.2
          exact spine_kept hov (fun c hc => (hoa x hx).2 c (by
            simp only [spineCells, hvx, HeapKnowledge.descriptorSpine, List.mem_append]; exact .inr hc)) hl
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      all_goals (rw [hvx] at hd; simp [HeapKnowledge.descriptorSpine] at hd)

/-! ## Checked per-node confinement transition -/

section Check
variable {ι : Type} [DecidableEq ι]

/-- Check a step's derivation at the node's claim and step knowledge. -/
def derivChecked (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : ProgramCertificates.Evidence ι) : Bool :=
  (ProgramCertificates.claim deriv).term == node.expression &&
    PromiseCalls.intRefines G c.context (ProgramCertificates.claim deriv).context stepK.indices &&
    (ProgramCertificates.checkTreeUsing G images deriv codes sums ||
      PromiseCalls.requiresTree G images stepK codes sums deriv)

theorem derivChecked_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : ProgramCertificates.Evidence ι) :
    derivChecked (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      derivChecked G images codes sums c node stepK deriv := by
  simp only [derivChecked, Parametricity.checkTree_reassign, Parametricity.requiresTree_reassign,
    Parametricity.intRefines_reassign]

/-- Whether `t` is an object-literal allocation (not an array-object wrapper). -/
def isFreshObjectTerm : Tm → Bool
  | .makeAt .absent ns _ => !ns.contains arraySpineKey
  | .merge _ _ _ => true
  | .makeKey _ _ => true
  | _ => false

/-- Whether `t` is the lowered array-object wrapper `.makeAt .absent [arraySpineKey, proto] [.var si, .var pi]`
whose spine slot `si` is in `ownedSpines`. -/
def isFreshArrObjTerm (width : Nat) (ownedSpines : List Nat) : Tm → Bool
  | .makeAt .absent [k1, k2] [.var si, .var pi] =>
      k1 == arraySpineKey && k2 == CallArguments.protoField && ownedSpines.contains si && pi < width
  | .letE (.arrLit _) (.makeAt .absent [k1, k2] [.var 0, .var pi]) =>
      k1 == arraySpineKey && k2 == CallArguments.protoField && 0 < pi && pi - 1 < width
  | _ => false

/-- Whether a step derivation establishes a confined normal frame. -/
def confinedCallNormal (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Bool :=
  match deriv with
  | some d =>
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      match ExpressionEffects.selectedEffect d with
      | some eff => frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame eff node.expression)
      | none => false
  | none => false

theorem confinedCallNormal_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    confinedCallNormal (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      confinedCallNormal G images codes sums c node stepK deriv pre := by
  cases deriv with
  | none => rfl
  | some d => simp only [confinedCallNormal, derivChecked_reassign]

/-- Whether `expr` is an element write `x[i] = y` on an `ownedArr` slot `x`
(with variable or numeric-literal index). -/
def isConfArrElemWrite (width : Nat) (pre : NodeConf) : Tm → Bool
  | .writeAt f (.var x) (.setElem (.readAt f' (.var x')) iv (.var y)) =>
      f == arraySpineKey && f' == arraySpineKey && x == x' &&
      x < width && y < width && pre.ownedArr.contains x &&
      match iv with
      | .var i => i < width
      | .num _ => true
      | _ => false
  | _ => false

/-- Graph-independent core of `nodePostN`, factored over `isInert` and `isConfCall`. -/
def nodePostNCore (width : Nat) (expr : Tm) (isInert isConfCall : Bool)
    (pre : NodeConf) (allocIntoPriv : Bool) : NodeConf :=
  let sh := pre.shift
  let unreach := freeSlotsNotIn width 0 pre.holders expr
  if Purity.inspectTerm expr && checkScope width expr then
    if isFreshArrObjTerm width pre.ownedSpines expr then
      if allocIntoPriv then
        { sh with owned := 0 :: sh.owned, ownedArr := 0 :: sh.ownedArr, holders := 0 :: sh.holders }
      else if unreach then sh
      else {}
    else if isFreshObjectTerm expr then
      if allocIntoPriv then
        { sh with owned := 0 :: sh.owned, holders := 0 :: sh.holders }
      else if unreach then sh
      else {}
    else if expr matches .arrLit _ then
      if allocIntoPriv then
        { sh with ownedSpines := 0 :: sh.ownedSpines, holders := 0 :: sh.holders }
      else if unreach then sh
      else {}
    else if unreach then sh
    else if isInert then sh
    else match expr with
      | .var i =>
          if i < width then
            { owned := if pre.owned.contains i then 0 :: sh.owned else sh.owned
              ownedArr := if pre.ownedArr.contains i then 0 :: sh.ownedArr else sh.ownedArr
              ownedSpines := if pre.ownedSpines.contains i then 0 :: sh.ownedSpines else sh.ownedSpines
              holders := if pre.holders.contains i then 0 :: sh.holders else sh.holders }
          else {}
      | _ => { sh with holders := 0 :: sh.holders }
  else if unreach then
    sh
  else if isConfArrElemWrite width pre expr then
    sh
  else
    match expr with
    | .writeAt f (.var x) (.var y) =>
        if f != arraySpineKey && x < width && y < width &&
            (!pre.holders.contains y || pre.owned.contains x) then
          sh
        else {}
    | _ =>
        if isConfCall then
          if isInert then sh else { sh with holders := 0 :: sh.holders }
        else {}

/-- Checked closed `EffectSpec` selected by a call node's step derivation,
falling back to `EffectSpec.ofFootprint (callerFrame ...)` for normal-frame calls
(such as `out.push(...)` on a `freshFields` array). -/
def modCallSpec (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Option CallEffects.EffectSpec :=
  match deriv with
  | some d =>
      if derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d then
        match ExpressionEffects.selectedEffect d with
        | some eff =>
            match PromiseCalls.callerSpec eff node.expression with
            | some sp => some sp
            | none => some (CallEffects.EffectSpec.ofFootprint (PromiseCalls.callerFrame eff node.expression))
        | none => none
      else none
  | none => none

theorem modCallSpec_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) :
    modCallSpec (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      modCallSpec G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d => simp only [modCallSpec, derivChecked_reassign]

/-- Whether `sp` keeps every `OldPublic W₀ h₀` location unchanged: its default
change is `keep` and every non-`keep` entry is either `.modState` or a local
confined/fresh `.base` region (whose locations lie at or above `h₀.length`). -/
def specKeepsOldPublic (owned ownedArr freshF : List Nat) (sp : CallEffects.EffectSpec) : Bool :=
  sp.dflt == .keep &&
  sp.entries.all fun (R, ch) =>
    ch == .keep || R == .modState ||
    match R with
    | .base r => localRegion owned ownedArr freshF r
    | _ => false

/-- Whether a pure expression allocates an object whose own fields (including
`arraySpineKey`) are all freshly allocated (`h.length ≤ loc`). -/
def isFreshFieldsTerm (width : Nat) : Tm → Bool
  | .makeAt .absent _ _ => true
  | .letE (.arrLit _) (.makeAt .absent [k1, k2] [.var 0, .var pi]) =>
      k1 == arraySpineKey && k2 == CallArguments.protoField && 0 < pi && pi - 1 < width
  | _ => false

/-- Post-step `freshFields` (over `push v ρ`, width `width + 1`). Completely
heap-independent: every existing `freshFields` slot survives every step. -/
def freshFieldsPostN (width : Nat) (expr : Tm) (pre : NodeConf) : List Nat :=
  let sh := pre.freshFields.map (· + 1)
  if Purity.inspectTerm expr && checkScope width expr then
    if isFreshFieldsTerm width expr then 0 :: sh
    else match expr with
      | .var i => if i < width && pre.freshFields.contains i then 0 :: sh else sh
      | _ => sh
  else sh

/-- Whether a pure expression reads an entry-old public value from `pub`. -/
def resPubExpr (width : Nat) (pub : List Nat) : Tm → Bool
  | .var i => i < width && pub.contains i
  | .readAt _ (.var i) => i < width && pub.contains i
  | .elemAt (.var i) (.var j) => i < width && j < width && pub.contains i
  | .indexAt (.var i) (.var j) => i < width && j < width && pub.contains i
  | _ => false

/-- Post-step `publicSlots` (over `push v ρ`, width `width + 1`) when
`pre.publicSlots` is non-empty. Completely orthogonal to `nodePostNCore`. -/
def publicPostNCore (width : Nat) (expr : Tm) (isInert isConfCall : Bool)
    (mSpec : Option CallEffects.EffectSpec) (rhsInert : Nat → Bool)
    (pre : NodeConf) (resRetAliasPub : Bool := false) : List Nat :=
  if pre.publicSlots.isEmpty then []
  else
    let sh := pre.publicSlots.map (· + 1)
    if Purity.inspectTerm expr && checkScope width expr then
      if isInert || resPubExpr width pre.publicSlots expr then 0 :: sh else sh
    else if isConfArrElemWrite width pre expr then
      0 :: sh
    else
      match expr with
      | .writeAt f (.var x) (.var y) =>
          if x < width && y < width &&
              ((f != arraySpineKey && pre.owned.contains x) ||
                pre.freshFields.contains x ||
                pre.publicSlots.contains y || rhsInert y) then
            0 :: sh
          else []
      | _ =>
          let keepsHeap :=
            isConfCall || mSpec.any (specKeepsOldPublic pre.owned pre.ownedArr pre.freshFields)
          if keepsHeap then
            if isInert || resRetAliasPub then 0 :: sh else sh
          else []

/-- Whether a normal frame `frame` touches only local confined/fresh regions
(whose locations lie at or above `h₀.length`), keeping every `OldPublic W₀ h₀`
location unchanged. -/
def frameKeepsOldPublic (owned ownedArr freshF : List Nat) (frame : Footprint) : Bool :=
  frame.all fun (r, ch) => ch == .keep || localRegion owned ownedArr freshF r

/-- Whether a step derivation establishes a normal frame keeping every
`OldPublic W₀ h₀` location unchanged (using `owned`, `ownedArr`, or `freshFields`). -/
def oldPublicCallNormal (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Bool :=
  match deriv with
  | some d =>
      derivChecked G images codes sums c node stepK d &&
      ExpressionEffects.selectedOperands d &&
      match ExpressionEffects.selectedEffect d with
      | some eff => frameKeepsOldPublic pre.owned pre.ownedArr pre.freshFields (PromiseCalls.callerFrame eff node.expression)
      | none => false
  | none => false

theorem oldPublicCallNormal_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    oldPublicCallNormal (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      oldPublicCallNormal G images codes sums c node stepK deriv pre := by
  cases deriv with
  | none => rfl
  | some d => simp only [oldPublicCallNormal, derivChecked_reassign]

/-- Checked return-alias slot `a < c.context.length` established by a call's
selected effect (`PromiseCalls.sameLinks`), guaranteeing `v = ρ a` on normal return. -/
def callRetAliasSlot (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Option Nat :=
  match deriv with
  | some d =>
      if derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d then
        match ExpressionEffects.selectedEffect d with
        | some eff =>
            (PromiseCalls.sameLinks eff node.expression).findSome? fun lk =>
              if lk.value > 0 && lk.value - 1 < c.context.length then some (lk.value - 1) else none
        | none => none
      else none
  | none => none

theorem callRetAliasSlot_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) :
    callRetAliasSlot (reassign G η) (images.reassign η) codes sums c node stepK deriv =
      callRetAliasSlot G images codes sums c node stepK deriv := by
  cases deriv with
  | none => rfl
  | some d => simp only [callRetAliasSlot, derivChecked_reassign]

/-- Whether an `oldPublicCallNormal` step also establishes a return alias to a
slot already in `pre.publicSlots`, keeping `0` (`v = ρ a`) in `publicSlots`. -/
def callRetAliasPub (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) : Bool :=
  oldPublicCallNormal G images codes sums c node stepK deriv pre &&
  match callRetAliasSlot G images codes sums c node stepK deriv with
  | some a => pre.publicSlots.contains a
  | none => false

theorem callRetAliasPub_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι)) (pre : NodeConf) :
    callRetAliasPub (reassign G η) (images.reassign η) codes sums c node stepK deriv pre =
      callRetAliasPub G images codes sums c node stepK deriv pre := by
  simp only [callRetAliasPub, oldPublicCallNormal_reassign, callRetAliasSlot_reassign]

def publicPostN (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (extraSpec : Option CallEffects.EffectSpec := none) : List Nat :=
  publicPostNCore c.context.length node.expression (inertTy G c.type)
    (oldPublicCallNormal G images codes sums c node stepK deriv pre)
    ((modCallSpec G images codes sums c node stepK deriv).orElse fun _ => extraSpec)
    (fun y => inertTy G (c.context.getD y []))
    pre
    (callRetAliasPub G images codes sums c node stepK deriv pre)

theorem publicPostN_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (extraSpec : Option CallEffects.EffectSpec := none) :
    publicPostN (reassign G η) (images.reassign η) codes sums node c stepK deriv pre extraSpec =
      publicPostN G images codes sums node c stepK deriv pre extraSpec := by
  simp only [publicPostN, inertTy_reassign, oldPublicCallNormal_reassign, modCallSpec_reassign, callRetAliasPub_reassign]

/-- The post-step normal `NodeConf` (over `push v ρ`, width `c.context.length + 1`)
determined by the checked rule at node `l`. -/
def nodePostN (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (allocIntoPriv : Bool)
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false) : NodeConf :=
  let isConf := confinedCallNormal G images codes sums c node stepK deriv pre ||
    (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))
  let base := nodePostNCore c.context.length node.expression (inertTy G c.type) isConf pre allocIntoPriv
  { base with
    publicSlots := publicPostN G images codes sums node c stepK deriv pre extraSpec
    freshFields := freshFieldsPostN c.context.length node.expression pre }

/-- The post-step exceptional `NodeConf`: resets `Priv` to empty on handler
edges, matching the single pass's `dropHeap`. -/
def nodePostE : NodeConf := {}

/-- Whether an edge from `post` (width `srcWidth + 1`, with result at slot `0`)
with `pushed` and `mapping` delivers `dst` (at width `dstWidth`). -/
def edgeOk (post : NodeConf) (srcWidth : Nat) (pushed : Bool) (mapping : Mapping)
    (dstWidth : Nat) (dst : NodeConf) : Bool :=
  let idx := fun i => if pushed then i else i + 1
  dst.owned.all (fun j => j < dstWidth && post.owned.contains (idx (slot mapping j))) &&
  dst.ownedArr.all (fun j => j < dstWidth && post.ownedArr.contains (idx (slot mapping j))) &&
  dst.ownedSpines.all (fun j => j < dstWidth && post.ownedSpines.contains (idx (slot mapping j))) &&
  (List.range dstWidth).all (fun j =>
    dst.holders.contains j || (idx (slot mapping j) < srcWidth + 1 && !post.holders.contains (idx (slot mapping j)))) &&
  dst.publicSlots.all (fun j => j < dstWidth && post.publicSlots.contains (idx (slot mapping j))) &&
  dst.freshFields.all (fun j => j < dstWidth && post.freshFields.contains (idx (slot mapping j)))

/-- Normal exits of a node, matching `SinglePass.Exit.ofNode`. -/
def normalExits (node : Node) : List (Target × Bool) :=
  match node.continuation with
  | .ret => []
  | .bind t => [(t, true)]
  | .effect t => [(t, false)]
  | .branch y m => [(y, false), (m, false)]
  | .branchBind y m => [(y, true), (m, true)]
  | .tagBind _ y m => [(y, true), (m, true)]

/-- Check one visited node `l` of `conf`. -/
def checkNode (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (claims : List (PointClaim ι)) (conf : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false) : Bool :=
  let pre := conf.at l
  let width := c.context.length
  let framedOk := !conf.framedNodes.contains l || freeSlotsNotIn width 0 pre.holders node.expression
  let outsideOk := !conf.outsideNodes.any (·.1 == l) ||
    (conf.outsideNodes.all (fun p => p.1 != l || p.2 == width) &&
      (confinedCallNormal G images codes sums c node stepK deriv pre ||
        isConfArrElemWrite width pre node.expression))
  let modOutsideOk := !conf.modOutsideNodes.any (·.1 == l) ||
    (conf.modHolders.isSome &&
      conf.modOutsideNodes.all fun p =>
        p.1 != l || modCallSpec G images codes sums c node stepK deriv == some p.2)
  let postN := nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf
  let dstW := fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0
  let normOk := (normalExits node).all fun (t, pushed) =>
    edgeOk postN width pushed t.mapping (dstW t.label) (conf.at t.label)
  let handOk := match node.handler with
    | none => true
    | some t =>
        let dst := conf.at t.label
        dst.owned.isEmpty && dst.ownedArr.isEmpty && dst.ownedSpines.isEmpty && dst.publicSlots.isEmpty && dst.freshFields.isEmpty
  framedOk && outsideOk && modOutsideOk && normOk && handOk

theorem nodePostN_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : NodeConf) (allocIntoPriv : Bool)
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false) :
    nodePostN (reassign G η) (images.reassign η) codes sums node c stepK deriv pre allocIntoPriv extraSpec extraConf =
      nodePostN G images codes sums node c stepK deriv pre allocIntoPriv extraSpec extraConf := by
  simp only [nodePostN, inertTy_reassign, confinedCallNormal_reassign, publicPostN_reassign]

theorem checkNode_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (claims : List (PointClaim ι))
    (conf : Table) (l : Nat) (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false) :
    checkNode (reassign G η) (images.reassign η) codes sums claims conf l node c stepK deriv extraSpec extraConf =
      checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf := by
  simp only [checkNode, nodePostN_reassign, confinedCallNormal_reassign, modCallSpec_reassign]

/-! ## Soundness of `checkNode` -/

/-- Witnessed local-object confinement invariant at `(l, ρ, h)` for a specific
private set `Priv ⊆ [m₀, h.length)`. -/
def ConfinedWith (conf : Table) (width : Nat → Nat) (l : Nat) (ρ : Env) (m₀ : Nat) (h : Heap)
    (Priv : Nat → Prop) : Prop :=
  let nc := conf.at l
  (∀ loc, Priv loc → m₀ ≤ loc ∧ loc < h.length) ∧
  ClosedOut h Priv ∧
  OwnedFields ρ nc.owned Priv ∧
  OwnedArrays h ρ nc.ownedArr Priv ∧
  OwnedSpines ρ nc.ownedSpines Priv ∧
  HoldersCoverB (width l) ρ nc.holders Priv

/-- The semantic confinement invariant at `(l, ρ, h)` relative to entry heap
length `m₀`: there exists a set of private locations `Priv ⊆ [m₀, h.length)`
closed from outside (`ClosedOut h Priv`) containing all owned fields, arrays
and spines of `conf.at l`, and disjoint from every slot `< width` outside
`(conf.at l).holders`. -/
def ConfinedAt (conf : Table) (width : Nat → Nat) (l : Nat) (ρ : Env) (m₀ : Nat) (h : Heap) : Prop :=
  ∃ Priv : Nat → Prop, ConfinedWith conf width l ρ m₀ h Priv

/-- Empty confinement holds at every heap and environment (`Priv = ∅`). -/
theorem confinedAt_empty {conf : Table} {width : Nat → Nat} {l : Nat} {ρ : Env} {m₀ : Nat} {h : Heap}
    (he : conf.at l = {}) : ConfinedAt conf width l ρ m₀ h := by
  refine ⟨fun _ => False, fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [he] at hx; cases hx
  · intro x hx; rw [he] at hx; cases hx
  · intro x hx; rw [he] at hx; cases hx
  · intro y _ _ _ _ hf; exact hf

/-- `ConfinedWith` is preserved by an edge passing `edgeOk` with the same `Priv`. -/
theorem confinedWith_edge {conf : Table} {width : Nat → Nat} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {ρ : Env} {v : Val} {m₀ : Nat} {h : Heap}
    {Priv : Nat → Prop}
    (he : edgeOk post srcWidth pushed mapping (width t) (conf.at t) = true)
    (hbd : ∀ loc, Priv loc → m₀ ≤ loc ∧ loc < h.length)
    (hcl : ClosedOut h Priv)
    (hof : OwnedFields (push v ρ) post.owned Priv)
    (hoa : OwnedArrays h (push v ρ) post.ownedArr Priv)
    (hos : OwnedSpines (push v ρ) post.ownedSpines Priv)
    (hhl : HoldersCoverB (srcWidth + 1) (push v ρ) post.holders Priv) :
    ConfinedWith conf width t (mapEnv mapping (if pushed then push v ρ else ρ)) m₀ h Priv := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.contains_iff_mem, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hO, hA⟩, hS⟩, hH⟩, _⟩, _⟩ := he
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨hbd, hcl, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 := (hO x hx).2
    simp only [mapEnv, hpush]
    exact hof _ h1
  · intro x hx
    have h1 := (hA x hx).2
    simp only [mapEnv, hpush]
    exact hoa _ h1
  · intro x hx
    have h1 := (hS x hx).2
    simp only [mapEnv, hpush]
    exact hos _ h1
  · intro y hy hnm
    rcases hH y hy with hm | ⟨hlt, hnp⟩
    · exact absurd hm hnm
    · simp only [mapEnv, hpush]
      exact hhl _ hlt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnp; cases hnp)

/-- `ConfinedAt` is preserved by an edge passing `edgeOk`. -/
theorem confinedAt_edge {conf : Table} {width : Nat → Nat} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {ρ : Env} {v : Val} {m₀ : Nat} {h : Heap}
    {Priv : Nat → Prop}
    (he : edgeOk post srcWidth pushed mapping (width t) (conf.at t) = true)
    (hbd : ∀ loc, Priv loc → m₀ ≤ loc ∧ loc < h.length)
    (hcl : ClosedOut h Priv)
    (hof : OwnedFields (push v ρ) post.owned Priv)
    (hoa : OwnedArrays h (push v ρ) post.ownedArr Priv)
    (hos : OwnedSpines (push v ρ) post.ownedSpines Priv)
    (hhl : HoldersCoverB (srcWidth + 1) (push v ρ) post.holders Priv) :
    ConfinedAt conf width t (mapEnv mapping (if pushed then push v ρ else ρ)) m₀ h :=
  ⟨Priv, confinedWith_edge he hbd hcl hof hoa hos hhl⟩

/-- Shifting `OwnedFields` / `OwnedArrays` / `OwnedSpines` / `HoldersCoverB` across `push v ρ`. -/
private theorem shift_ownedFields {ρ : Env} {v : Val} {xs : List Nat} {Priv : Nat → Prop}
    (h : OwnedFields ρ xs Priv) : OwnedFields (push v ρ) (xs.map (· + 1)) Priv := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa [push] using h y hy

private theorem shift_ownedArrays {hp : Heap} {ρ : Env} {v : Val} {xs : List Nat} {Priv : Nat → Prop}
    (h : OwnedArrays hp ρ xs Priv) : OwnedArrays hp (push v ρ) (xs.map (· + 1)) Priv := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa [push] using h y hy

private theorem shift_ownedSpines {ρ : Env} {v : Val} {xs : List Nat} {Priv : Nat → Prop}
    (h : OwnedSpines ρ xs Priv) : OwnedSpines (push v ρ) (xs.map (· + 1)) Priv := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  simpa [push] using h y hy

private theorem shift_holdersCoverB {width : Nat} {ρ : Env} {v : Val} {hs : List Nat} {Priv : Nat → Prop}
    (hv : NoPriv Priv v) (h : HoldersCoverB width ρ hs Priv) :
    HoldersCoverB (width + 1) (push v ρ) (hs.map (· + 1)) Priv := by
  intro y hy hnm
  cases y with
  | zero => simpa [push] using hv
  | succ k =>
    have hk : k ∉ hs := fun hkm => hnm (List.mem_map.mpr ⟨k, hkm, rfl⟩)
    simpa [push] using h k (by omega) hk

private theorem shift_holdersCoverB_add0 {width : Nat} {ρ : Env} {v : Val} {hs : List Nat} {Priv : Nat → Prop}
    (h : HoldersCoverB width ρ hs Priv) :
    HoldersCoverB (width + 1) (push v ρ) (0 :: hs.map (· + 1)) Priv := by
  intro y hy hnm
  cases y with
  | zero => exact absurd (List.mem_cons_self) hnm
  | succ k =>
    have hk : k ∉ hs := fun hkm => hnm (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, hkm, rfl⟩))
    simpa [push] using h k (by omega) hk

private theorem noPriv_ext {n : Nat} {W : WorldT n} {h h' : Heap} {Priv : Nat → Prop} {v : Val}
    (hok : HeapOk n W h) (hv : RefsOk W v) (hno : NoPriv Priv v) :
    NoPriv (fun loc => Priv loc ∨ (h.length ≤ loc ∧ loc < h'.length)) v := by
  have hlenW : (entries W).length = h.length := by
    have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
  intro l hl hp'
  rcases hp' with hp | ⟨hge, _⟩
  · exact hno l hl hp
  · have hlt : l < h.length := by
      have htb := refsOk_tmRefsBelow hok hv
      -- Directly from `leaves_lt_of_refsOkN` through `RefsOk` on a value:
      by_cases hi : Inert allC v
      · exact False.elim ((NoPriv.of_inert hi (Priv := fun _ => True)) l hl trivial)
      · exact htb v (vals_all allC _ .empty true false (mem_vals_self hi)) l hl
    omega

/-- Multi-step heap prefix for `Purity.inspectTerm`. -/
private theorem inspect_steps_prefix : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → Purity.inspectTerm t = true → HeapVals h → h.IsPrefix h' := by
  intro k
  induction k with
  | zero =>
    intro h h' t t' hst _ _
    cases hst; exact List.prefix_refl _
  | succ k ih =>
    intro h h' t t' hst hp hh
    cases hst with
    | next hs hrest =>
      obtain ⟨hpref, hp'⟩ := Purity.inspect_step hs hp hh
      exact hpref.trans (ih hrest hp' (step_heapVals hs hh))

private theorem prefix_keep {h h' : Heap} (hp : h.IsPrefix h') :
    h.length ≤ h'.length ∧ ∀ m, m < h.length → h'[m]? = h[m]? := by
  obtain ⟨xs, rfl⟩ := hp
  exact ⟨by simp, fun m hm => List.getElem?_append_left hm⟩



/-- When every location of `Priv` keeps its exact contents from `h` to `h'`,
`OwnedArrays` is preserved. -/
private theorem ownedArrays_of_same {n : Nat} {W : WorldT n} {h h' : Heap} {ρ : Env} {ownedArr : List Nat}
    {Priv : Nat → Prop} (hoa : OwnedArrays h ρ ownedArr Priv) (hρ : ∀ i, RefsOk W (ρ i))
    (hsame : ∀ loc, Priv loc → h'[loc]? = h[loc]?) :
    OwnedArrays h' ρ ownedArr Priv := by
  intro y hy
  refine ⟨(hoa y hy).1, fun loc hl => ?_⟩
  have hsc_eq : spineCells h' (ρ y) = spineCells h (ρ y) := by
    unfold spineCells; congr 1
    · cases ho : (fieldsOf (ρ y)).lookup arraySpineKey with
      | none => rfl
      | some sp =>
        have hsp : Priv sp := (hoa y hy).1 sp (by
          cases hvx : ρ y
          case objAt fs cc oid => rw [hvx] at ho; simp only [fieldsOf] at ho; simp [HeapKnowledge.elementsOf, ho]
          all_goals (rw [hvx] at ho; simp [fieldsOf] at ho))
        simp [entriesAt, hsame sp hsp]
    · cases hd : HeapKnowledge.descriptorSpine (ρ y) with
      | none => rfl
      | some sp =>
        have hsp : Priv sp := (hoa y hy).1 sp (by
          cases hvx : ρ y
          case objAt fs cc oid =>
            rw [hvx] at hd
            cases cc with
            | view s' fmt len =>
              simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd
              subst hd
              have hsr := (hρ y) _ (by rw [hvx]; simp [refs] :
                Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ y))
              have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hsr.1
              simp [HeapKnowledge.elementsOf, hnone]
            | _ => simp [HeapKnowledge.descriptorSpine] at hd
          all_goals (rw [hvx] at hd; simp [HeapKnowledge.descriptorSpine] at hd))
        simp [entriesAt, hsame sp hsp]
  exact (hoa y hy).2 loc (by rw [← hsc_eq]; exact hl)

theorem inspect_instantiate_vals {w : Nat} {t : Tm} {ρ : Env} {d : Nat}
    (hp : Purity.inspectTerm t = true) (hc : ProgramCertificates.checkScope (w + d) t = true)
    (hvals : ∀ i, i < w → isVal (ρ i) = true) : Purity.inspectTerm (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d
  case var i =>
    simp only [instantiate]
    split
    · rfl
    · have hi : i - d < w := by simp [ProgramCertificates.checkScope] at hc; omega
      exact Purity.inspect_value (hvals (i - d) hi)
  all_goals
    simp only [Purity.inspect_makeAt_iff, Purity.inspect_arrLit_iff, Purity.inspectTerm,
      Purity.inspectTermList_eq_all, instantiate, instantiateArgs_eq_map, List.all_eq_true,
      List.mem_map, Bool.and_eq_true, ProgramCertificates.checkScope, ProgramCertificates.checkScopes_iff] at hp hc ⊢
  all_goals first
    | (simp [isVal] at hp ⊢; done)
    | (simp_all [Nat.add_assoc]; done)

private theorem elemWriteKeep_sound {w : Nat}
    {pre : NodeConf} {expr : Tm} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hcw : isConfArrElemWrite w pre expr = true)
    (hval_lt : ∀ i, i < w → isVal (ρ i) = true)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hlt : ∀ loc, Priv loc → loc < s.h.length)
    (hoa : OwnedArrays s.h ρ pre.ownedArr Priv)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ expr) s'.h v) :
    (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    OwnedArrays s'.h ρ pre.ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)) ∧
    v = .nul := by
  let PrivExt : Nat → Prop := fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)
  obtain ⟨x, iv, y, hex, hxlt, hylt, hxmem, hivc⟩ :
      ∃ x iv y, expr = .writeAt arraySpineKey (.var x) (.setElem (.readAt arraySpineKey (.var x)) iv (.var y)) ∧
        x < w ∧ y < w ∧ x ∈ pre.ownedArr ∧
        (match iv with | .var i => decide (i < w) | .num _ => true | _ => false) = true := by
    generalize heq : expr = e at hcw
    unfold isConfArrElemWrite at hcw
    split at hcw
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at hcw
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hxlt⟩, hylt⟩, hxmem⟩, hivc⟩ := hcw
      exact ⟨_, _, _, rfl, hxlt, hylt, hxmem, hivc⟩
    · cases hcw
  rw [hex] at hsteps
  have hvx : isVal (ρ x) = true := hval_lt x hxlt
  have hvy : isVal (ρ y) = true := hval_lt y hylt
  have hviv : isVal (instantiate 0 ρ iv) = true := by
    cases iv with
    | var i =>
      simp only [decide_eq_true_eq] at hivc
      simpa [instantiate] using hval_lt i hivc
    | num _ => rfl
    | _ => simp at hivc
  simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
  have hrun : ∀ {k' h1 h2}, Steps k' h1 (.writeAt arraySpineKey (ρ x)
      (.setElem (.readAt arraySpineKey (ρ x)) (instantiate 0 ρ iv) (ρ y))) h2 v →
      h1 = s.h → h2 = s'.h →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ pre.ownedArr PrivExt ∧ v = .nul := by
    intro k' h1 h2 hst hh1 hh2
    subst hh1
    have hnoWrite : ∀ (m : Nat) {hm t0 rx}, isVal rx = true →
        (match rx with | .objAt fs _ _ => fs.lookup arraySpineKey = none | _ => True) →
        Steps m hm (.writeAt arraySpineKey rx t0) h2 v → False := by
      intro m
      induction m with
      | zero => intro hm t0 rx _ _ hst'; cases hst'; simp [isVal] at hval
      | succ m ih =>
        intro hm t0 rx hvrx hnone hst'
        cases hst' with
        | next st hrest =>
          cases rx with
          | objAt fs c oid =>
            cases st with
            | writeC1 s1 => exact value_no_step hvrx s1
            | writeC2 _ _ => exact ih hvrx hnone hrest
            | writeField _ hfd _ => simp [hfd] at hnone
          | _ =>
            cases st with
            | writeC1 s1 => exact value_no_step hvrx s1
            | writeC2 _ _ => exact ih hvrx trivial hrest
    obtain ⟨flds, cd, oid, hrx⟩ : ∃ flds cd oid, ρ x = .objAt flds cd oid := by
      have key : ∀ {r : Tm}, (∀ f c o, r ≠ .objAt f c o) →
          (match r with | .objAt fs _ _ => fs.lookup arraySpineKey = none | _ => True) := by
        intro r hne; cases r with | objAt f c o => exact (hne f c o rfl).elim | _ => trivial
      exact Classical.byContradiction fun h =>
        hnoWrite _ hvx (key fun f c o heq => h ⟨f, c, o, heq⟩) hst
    rw [hrx] at hst
    cases hst with
    | refl => simp [isVal] at hval
    | next st1 hst1 =>
      cases st1 with
      | writeC1 s1 => exact absurd s1 (value_no_step rfl)
      | writeC2 _ s1 =>
        cases s1 with
        | setC1 s2 =>
          cases s2 with
          | readC s3 => exact absurd s3 (value_no_step rfl)
          | readProto hnone _ _ => exact False.elim (hnoWrite _ rfl (by simp [hnone]) hst1)
          | readMissing hnone _ => exact False.elim (hnoWrite _ rfl (by simp [hnone]) hst1)
          | readField hfd hlu =>
            rename_i u target
            have htargetP : Priv target := (hoa x hxmem).1 target (by
              simp [hrx, HeapKnowledge.elementsOf, hfd])
            cases hst1 with
            | refl => simp [isVal] at hval
            | next st2 hst2 =>
              have huval : isVal u = true := heapVals_of_indexed s target u hlu
              obtain ⟨b', xs, _, rfl, hcase⟩ :=
                ExpressionEffects.elem_set_inv rfl huval hviv hvy st2
              have hlenW : (entries s.W).length = s.h.length := by
                have := s.ok.1.1; simp only [toList, List.length_map] at this; exact this.symm
              rcases hcase with ⟨cell, hcell, rfl, rfl⟩ | ⟨idx, _, _, rfl, rfl⟩
              · have hcm : some cell ∈ xs := by
                  unfold elemLoc at hcell
                  cases hi' : indexOfBits b' with
                  | none => simp [hi'] at hcell
                  | some ix =>
                    simp only [hi', Option.bind_some] at hcell
                    cases hq : xs[ix]? with
                    | none => simp [hq] at hcell
                    | some o =>
                      simp only [hq, Option.bind_some] at hcell
                      cases hcell
                      exact List.mem_of_getElem? hq
                have hcell_in_spine : some cell ∈ spineCells s.h (ρ x) := by
                  simp only [hrx, spineCells, Footprints.fieldsOf, hfd, entriesAt, hlu,
                    Option.bind_some, spineEntries, List.mem_append]
                  exact .inl hcm
                have hcellP : Priv cell := (hoa x hxmem).2 cell hcell_in_spine
                cases hst2 with
                | refl => simp [isVal] at hval
                | next st3 hst3 =>
                  cases st3 with
                  | writeC1 s4 => exact absurd s4 (value_no_step rfl)
                  | writeC2 _ s4 => exact absurd s4 (value_no_step (by rfl : isVal (.arr xs) = true))
                  | writeField _ hfd' _ =>
                    rename_i target'
                    rw [hfd] at hfd'; cases hfd'
                    have hv_eq : s'.h = (s.h.set cell (ρ y)).set target (.arr xs) ∧ v = .nul := by
                      cases hst3 with
                      | refl => exact ⟨hh2.symm, rfl⟩
                      | next s4 _ => exact absurd s4 (value_no_step (by rfl : isVal .nul = true))
                    obtain ⟨hh', rfl⟩ := hv_eq
                    have hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := by
                      intro loc _ hnp
                      have hnt : target ≠ loc := fun e => hnp (e ▸ htargetP)
                      have hnc : cell ≠ loc := fun e => hnp (e ▸ hcellP)
                      rw [hh', List.getElem?_set_ne hnt, List.getElem?_set_ne hnc]
                    refine ⟨hkeep, fun z hz => ⟨fun loc hl => .inl ((hoa z hz).1 loc hl),
                      fun loc hl => ?_⟩, rfl⟩
                    obtain ⟨ocell, hrole_cell⟩ := spineCells_role_elem s.ok (hρ_ok x) hcell_in_spine
                    have hcellIn : ∀ {sp : Option Nat},
                        (∀ m, sp = some m → ∀ oc, roleAt s.W m ≠ some (.owned oc .elem)) →
                        some loc ∈ entriesAt s'.h sp → some loc ∈ entriesAt s.h sp := by
                      intro sp hne hme
                      cases sp with
                      | none => simp [entriesAt] at hme
                      | some m =>
                        by_cases hteq : target = m
                        · subst hteq
                          have hlt0 : target < (s.h.set cell (ρ y)).length := by
                            simpa using (List.getElem?_eq_some_iff.mp hlu).1
                          simpa [entriesAt, hh', List.getElem?_set_self hlt0, hlu] using hme
                        · have hnc : cell ≠ m := fun e => hne m rfl ocell (e ▸ hrole_cell)
                          simpa [entriesAt, hh', List.getElem?_set_ne hteq, List.getElem?_set_ne hnc] using hme
                    simp only [spineCells, List.mem_append] at hl
                    rcases hl with hl | hl
                    · exact .inl ((hoa z hz).2 loc (by
                        simp only [spineCells, List.mem_append]
                        exact .inl (hcellIn (fun m hm oc hce => by
                          cases hrz : ρ z with
                          | objAt fs cc oid =>
                            rw [hrz] at hm; simp only [Footprints.fieldsOf] at hm
                            have hsr : SlotRole arraySpineKey (roleAt s.W m) :=
                              (hρ_ok z) (.slot arraySpineKey m) (by
                                rw [hrz]; exact TolerantFrames.Reach.slot_mem_refs (c := cc) (i := oid) (lookup_mem_pair hm))
                            rw [hce] at hsr; exact hsr
                          | _ => rw [hrz] at hm; simp [Footprints.fieldsOf] at hm) hl)))
                    · exact .inl ((hoa z hz).2 loc (by
                        simp only [spineCells, List.mem_append]
                        exact .inr (hcellIn (fun m hm oc hce => by
                          cases hrz : ρ z with
                          | objAt fs cc oid =>
                            cases cc with
                            | view s' fmt len =>
                              simp only [hrz, HeapKnowledge.descriptorSpine, Option.some.injEq] at hm
                              have hsr := (hρ_ok z) _ (by rw [hrz]; simp [refs] :
                                Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ z))
                              obtain ⟨buf, ov, hov⟩ := hsr.2
                              rw [← hm, hov] at hce; cases hce
                            | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm
                          | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm) hl)))
              · cases hst2 with
                | refl => simp [isVal] at hval
                | next st3 hst3 =>
                  cases st3 with
                  | writeC1 s4 => exact absurd s4 (value_no_step rfl)
                  | writeC2 _ s4 => exact absurd s4 (value_no_step (by rfl : isVal (.arr _) = true))
                  | writeField _ hfd' _ =>
                    rename_i target'
                    rw [hfd] at hfd'; cases hfd'
                    have hv_eq : s'.h = (s.h ++ [ρ y]).set target (.arr (placeAt xs idx s.h.length)) ∧ v = .nul := by
                      cases hst3 with
                      | refl => exact ⟨hh2.symm, rfl⟩
                      | next s4 _ => exact absurd s4 (value_no_step (by rfl : isVal .nul = true))
                    obtain ⟨hh', rfl⟩ := hv_eq
                    have hkeep : ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]? := by
                      intro loc hlt0 hnp
                      have hnt : target ≠ loc := fun e => hnp (e ▸ htargetP)
                      rw [hh', List.getElem?_set_ne hnt, List.getElem?_append_left hlt0]
                    refine ⟨hkeep, fun z hz => ⟨fun loc hl => .inl ((hoa z hz).1 loc hl),
                      fun loc hl => ?_⟩, rfl⟩
                    have hcellIn : ∀ {sp : Option Nat},
                        (∀ m, sp = some m → m < s.h.length) →
                        (∀ c, some c ∈ entriesAt s.h sp → Priv c) →
                        some loc ∈ entriesAt s'.h sp → PrivExt loc := by
                      intro sp hspLt hspOld hme
                      cases sp with
                      | none => simp [entriesAt] at hme
                      | some m =>
                        by_cases hteq : target = m
                        · subst hteq
                          have hlt0 : target < s.h.length := (List.getElem?_eq_some_iff.mp hlu).1
                          have hlt_app : target < (s.h ++ [ρ y]).length := by rw [List.length_append]; omega
                          simp only [entriesAt, hh', List.getElem?_set_self hlt_app,
                            Option.bind_some, spineEntries, Option.getD_some] at hme
                          rcases ExpressionEffects.placeAt_mem hme with hme | rfl
                          · exact .inl ((hoa x hxmem).2 loc (by
                              simp only [hrx, spineCells, Footprints.fieldsOf, hfd, entriesAt, hlu,
                                Option.bind_some, spineEntries, List.mem_append]
                              exact .inl hme))
                          · exact .inr ⟨Nat.le_refl _, by rw [hh']; simp⟩
                        · have hlt0 : m < s.h.length := hspLt m rfl
                          simp only [entriesAt, hh', List.getElem?_set_ne hteq,
                            List.getElem?_append_left hlt0] at hme
                          exact .inl (hspOld loc hme)
                    simp only [spineCells, List.mem_append] at hl
                    rcases hl with hl | hl
                    · exact hcellIn
                        (fun m hm => hlt m ((hoa z hz).1 m (by
                          cases hrz : ρ z <;> simp_all [HeapKnowledge.elementsOf, Footprints.fieldsOf])))
                        (fun c hc => (hoa z hz).2 c (by simp only [spineCells, List.mem_append]; exact .inl hc))
                        hl
                    · exact hcellIn
                        (fun m hm => by
                          cases hrz : ρ z with
                          | objAt fs cc oid =>
                            cases cc with
                            | view s' fmt len =>
                              simp only [hrz, HeapKnowledge.descriptorSpine, Option.some.injEq] at hm
                              have hsr := (hρ_ok z) _ (by rw [hrz]; simp [refs] :
                                Ref.view s' fmt len (fs.lookup arraySpineKey).isNone ∈ refs (ρ z))
                              obtain ⟨buf, _, hov⟩ := hsr.2
                              have hltW := roleAt_lt hov
                              omega
                            | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm
                          | _ => simp [hrz, HeapKnowledge.descriptorSpine] at hm)
                        (fun c hc => (hoa z hz).2 c (by simp only [spineCells, List.mem_append]; exact .inr hc))
                        hl
        | setC2 _ s2 => exact absurd s2 (value_no_step hviv)
        | setC3 _ _ s2 => exact absurd s2 (value_no_step hvy)
      | writeField hv_bad _ _ => simp [isVal] at hv_bad
  exact hrun hsteps rfl rfl

/-- **Witnessed single-node soundness of `checkNode`** (normal exits and framed
return): tracks the exact private location set `Priv ↦ Priv'`, abstracting the
typing assumptions on `ρ` (`hval_lt`, `hscoped`, `hinert_v`, `hCallKeep`) so
both ordinary (`EnvOk`) and masked scoped-callback runs can discharge it. -/
theorem checkNode_sound_normal_with_gen {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool}
    {ρ : Env} {m₀ : Nat} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf = true)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hinert_v : inertTy G c.type = true → Inert allC v)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hm₀ : m₀ ≤ s.h.length)
    (htb : TmRefsBelow m₀ node.expression)
    (hconf : ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ m₀ s.h Priv)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (hCallKeep : confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ (conf.at l).ownedArr (fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)))
    (hextra_conf : extraConf = true → ∀ sp, extraSpec = some sp → ∃ modLoc, sp.Holds modLoc ρ s.h s'.h) :
    (l ∈ conf.framedNodes →
      Supported (confinedFootprint (conf.at l).owned (conf.at l).ownedArr) ρ s.h s'.h) ∧
    (∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w (conf.at l).holders).Supported ρ s.h s'.h) ∧
    (isConfArrElemWrite c.context.length (conf.at l) node.expression = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    (confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨
        ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
         isConfArrElemWrite c.context.length (conf.at l) node.expression ||
         confinedCallNormal G images codes sums c node stepK deriv (conf.at l) ||
         (extraConf && extraSpec.any (specConfined (conf.at l).owned (conf.at l).ownedArr))) = true ∧
        s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      ∀ t pushed, (t, pushed) ∈ normalExits node →
        ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
          t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) m₀ s'.h Priv' := by
  let widthFn : Nat → Nat := fun (lbl : Nat) => ((claims[lbl]?).map fun (pc : PointClaim ι) => pc.context.length).getD 0
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hfrOk, houtOk⟩, _⟩, hnormOk⟩, _⟩ := hchk
  obtain ⟨hbd, hcl, hof, hoa, hos, hhl⟩ := hconf
  dsimp only at hhl; rw [hwl] at hhl
  have hge : ∀ loc, Priv loc → m₀ ≤ loc := fun loc hp => (hbd loc hp).1
  have hlt : ∀ loc, Priv loc → loc < s.h.length := fun loc hp => (hbd loc hp).2
  have hlen : s.h.length ≤ s'.h.length := by
    have key : ∀ {j h₁ h₂ t₁ t₂}, Steps j h₁ t₁ h₂ t₂ → h₁.length ≤ h₂.length := by
      intro j h₁ h₂ t₁ t₂ hst
      induction hst with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key hsteps

  let PrivExt : Nat → Prop := fun loc => Priv loc ∨ (s.h.length ≤ loc ∧ loc < s'.h.length)
  have hElemWriteKeep : isConfArrElemWrite c.context.length pre node.expression = true →
      (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
      OwnedArrays s'.h ρ pre.ownedArr PrivExt ∧ v = .nul := fun hcw =>
    elemWriteKeep_sound hcw hval_lt hρ_ok hlt hoa hval hsteps
  have unreach_run : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true →
      (∀ loc, Priv loc → s'.h[loc]? = s.h[loc]?) ∧ ClosedOut s'.h Priv ∧ NoPriv Priv v := by
    intro hun
    have hhlv : ∀ y, y < c.context.length → y ∉ pre.holders → isVal (ρ y) = true ∧ NoPriv Priv (ρ y) :=
      fun y hy hnm => ⟨hval_lt y hy, hhl y hy hnm⟩
    have hf := freeSlotsNotIn_sound hhlv node.expression 0 hun
    have hroots := instantiate_noPriv_empty hge htb hf
    obtain ⟨hsame, hcl', hr'⟩ := steps_confined_unreachable (heapVals_of_indexed s) hsteps hlt hcl hroots
    exact ⟨hsame, hcl', noPriv_of_val hr'⟩
  have hframed : l ∈ conf.framedNodes →
      Supported (confinedFootprint pre.owned pre.ownedArr) ρ s.h s'.h := by
    intro hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hfrOk
    rcases hfrOk with hnm | hun
    · rw [List.contains_iff_mem.mpr hmem] at hnm; cases hnm
    · exact confinedFootprint_supported hof hoa (unreach_run hun).1
  have houtside : ∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w pre.holders).Supported ρ s.h s'.h := by
    intro w hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at houtOk
    rcases houtOk with hno | ⟨hwAll, hcc⟩
    · have hany : conf.outsideNodes.any (·.1 == l) = true :=
        List.any_eq_true.mpr ⟨(l, w), hmem, beq_self_eq_true l⟩
      rw [hany] at hno; cases hno
    · have hweq : w = c.context.length := by
        have h1 := List.all_eq_true.mp hwAll (l, w) hmem
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
        exact h1.resolve_left (fun h => h rfl)
      subst hweq
      rcases hcc with hcc | hcw
      · exact outside_supported hcl hhl (hCallKeep hcc).1
      · exact outside_supported hcl hhl (hElemWriteKeep hcw).1
  refine ⟨hframed, houtside, fun hcw => (hElemWriteKeep hcw).1, fun hcc => (hCallKeep hcc).1, ?_⟩
  let canExtend : Bool :=
    (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
    isConfArrElemWrite c.context.length pre node.expression ||
    confinedCallNormal G images codes sums c node stepK deriv pre ||
    (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))
  let postN := nodePostN G images codes sums node c stepK deriv pre (conf.allocPriv.contains l) extraSpec extraConf
  suffices hpost : ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
      ClosedOut s'.h Priv' ∧
      OwnedFields (push v ρ) postN.owned Priv' ∧
      OwnedArrays s'.h (push v ρ) postN.ownedArr Priv' ∧
      OwnedSpines (push v ρ) postN.ownedSpines Priv' ∧
      HoldersCoverB (c.context.length + 1) (push v ρ) postN.holders Priv' by
    obtain ⟨Priv', hsub, h1, h2, h3, h4, h5, h6⟩ := hpost
    exact ⟨Priv', hsub, fun t pushed hmem =>
      confinedWith_edge (width := widthFn) (List.all_eq_true.mp hnormOk (t, pushed) hmem) h1 h2 h3 h4 h5 h6⟩
  have hsub_priv : ∀ loc, Priv loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length :=
    fun _ hp => .inl hp
  have hsub_ext : canExtend = true → ∀ loc, PrivExt loc →
      Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length :=
    fun hc _ hp => hp.imp id (fun h => ⟨hc, h⟩)
  have hbd_ext : ∀ loc, PrivExt loc → m₀ ≤ loc ∧ loc < s'.h.length := by
    intro loc hp
    rcases hp with hp | ⟨h1, h2⟩
    · exact ⟨(hbd loc hp).1, Nat.lt_of_lt_of_le (hbd loc hp).2 hlen⟩
    · exact ⟨Nat.le_trans hm₀ h1, h2⟩
  have hof_ext : OwnedFields (push v ρ) pre.shift.owned PrivExt :=
    fun x hx loc hl => .inl (shift_ownedFields hof x hx loc hl)
  have hos_ext : OwnedSpines (push v ρ) pre.shift.ownedSpines PrivExt := by
    intro x hx
    obtain ⟨ls, hls, hall⟩ := shift_ownedSpines hos x hx
    exact ⟨ls, hls, fun loc hl => .inl (hall loc hl)⟩
  have hhl_ext : HoldersCoverB c.context.length ρ pre.holders PrivExt :=
    fun y hy hnm => noPriv_ext s.ok (hρ_ok y) (hhl y hy hnm)
  have hEmpty : ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
      ClosedOut s'.h Priv' ∧
      OwnedFields (push v ρ) ({} : NodeConf).owned Priv' ∧
      OwnedArrays s'.h (push v ρ) ({} : NodeConf).ownedArr Priv' ∧
      OwnedSpines (push v ρ) ({} : NodeConf).ownedSpines Priv' ∧
      HoldersCoverB (c.context.length + 1) (push v ρ) ({} : NodeConf).holders Priv' :=
    ⟨fun _ => False, fun _ h => False.elim h, fun _ h => False.elim h, ClosedOut.empty _,
      (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ _ _ _ h => h)⟩
  have hShiftUnreach : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true →
      ∃ Priv' : Nat → Prop,
        (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
        (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
        ClosedOut s'.h Priv' ∧
        OwnedFields (push v ρ) pre.shift.owned Priv' ∧
        OwnedArrays s'.h (push v ρ) pre.shift.ownedArr Priv' ∧
        OwnedSpines (push v ρ) pre.shift.ownedSpines Priv' ∧
        HoldersCoverB (c.context.length + 1) (push v ρ) pre.shift.holders Priv' := by
    intro hun
    obtain ⟨hsame, hcl', hnov⟩ := unreach_run hun
    exact ⟨Priv, hsub_priv, fun loc hp => ⟨(hbd loc hp).1, Nat.lt_of_lt_of_le (hbd loc hp).2 hlen⟩, hcl',
      shift_ownedFields hof, shift_ownedArrays (ownedArrays_of_same hoa hρ_ok hsame),
      shift_ownedSpines hos, shift_holdersCoverB hnov hhl⟩
  dsimp only [postN, nodePostN, nodePostNCore]
  by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
  · have hce_insp : canExtend = true := by simp [canExtend, hinsp]
    simp only [hinsp, ↓reduceIte]
    simp only [Bool.and_eq_true] at hinsp
    have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
      inspect_instantiate_vals (d := 0) hinsp.1 (by simpa using hinsp.2) hval_lt
    have hpref := inspect_steps_prefix hsteps hinst (heapVals_of_indexed s)
    obtain ⟨_, hkeep⟩ := prefix_keep hpref
    have hcl_ext : ClosedOut s'.h PrivExt := closedOut_of_keep_outside s.ok hcl (fun m hm _ => hkeep m hm)
    have hoa_ext : OwnedArrays s'.h (push v ρ) pre.shift.ownedArr PrivExt := by
      have hoa' := ownedArrays_of_same hoa hρ_ok (fun loc hp => hkeep loc (hlt loc hp))
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨fun loc hl => .inl ((hoa' y hy).1 loc (by simpa [push] using hl)),
             fun loc hl => .inl ((hoa' y hy).2 loc (by simpa [push] using hl))⟩
    by_cases hfarr : isFreshArrObjTerm c.context.length pre.ownedSpines node.expression = true
    · simp only [hfarr, ↓reduceIte]
      by_cases halloc : conf.allocPriv.contains l = true
      · simp only [halloc, ↓reduceIte]
        cases hex : node.expression with
        | makeAt cc ns args =>
          rw [hex] at hfarr
          cases cc with
          | bound _ _ _ => simp [isFreshArrObjTerm] at hfarr
          | graph _ _ _ _ _ _ _ _ => simp [isFreshArrObjTerm] at hfarr
          | view _ _ _ => simp [isFreshArrObjTerm] at hfarr
          | absent =>
          cases ns with
          | nil => simp [isFreshArrObjTerm] at hfarr
          | cons k1 ns' =>
            cases ns' with
            | nil => simp [isFreshArrObjTerm] at hfarr
            | cons k2 ns'' =>
              cases ns'' with
              | cons _ _ => simp [isFreshArrObjTerm] at hfarr
              | nil =>
                cases args with
                | nil => simp [isFreshArrObjTerm] at hfarr
                | cons a1 args' =>
                  cases args' with
                  | nil => simp [isFreshArrObjTerm] at hfarr
                  | cons a2 args'' =>
                    cases args'' with
                    | cons _ _ => simp [isFreshArrObjTerm] at hfarr
                    | nil =>
                      cases a1 with
                      | var si =>
                        cases a2 with
                        | var pi =>
                      simp only [isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
                        decide_eq_true_eq] at hfarr
                      obtain ⟨⟨⟨rfl, rfl⟩, hsi⟩, hpi⟩ := hfarr
                      obtain ⟨ls, hls, hls_priv⟩ := hos si hsi
                      rw [hex] at hsteps
                      simp only [instantiate, instantiateArgs, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hls] at hsteps
                      obtain ⟨hff, hfe, hfc⟩ := steps_makeArrObj_fresh (hval_lt pi hpi) hval hsteps
                      refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, ?_, hos_ext, shift_holdersCoverB_add0 hhl_ext⟩
                      · intro x hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · intro loc hl; exact .inr (hff loc (by simpa [push] using hl))
                        · exact hof_ext x hx
                      · intro x hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · refine ⟨fun loc hl => .inr (hfe loc (by simpa [push] using hl)),
                            fun loc hl => .inl (hls_priv loc (hfc loc (by simpa [push] using hl)))⟩
                        · exact hoa_ext x hx
                        | _ => simp [isFreshArrObjTerm] at hfarr
                      | _ => simp [isFreshArrObjTerm] at hfarr
        | letE a b =>
          rw [hex] at hfarr hsteps
          cases a with
          | arrLit args =>
            cases b with
            | makeAt cc ns bargs =>
              cases cc with
              | absent =>
                cases ns with
                | nil => simp [isFreshArrObjTerm] at hfarr
                | cons k1 ns' =>
                  cases ns' with
                  | nil => simp [isFreshArrObjTerm] at hfarr
                  | cons k2 ns'' =>
                    cases ns'' with
                    | cons _ _ => simp [isFreshArrObjTerm] at hfarr
                    | nil =>
                      cases bargs with
                      | nil => simp [isFreshArrObjTerm] at hfarr
                      | cons a1 bargs' =>
                        cases bargs' with
                        | nil => simp [isFreshArrObjTerm] at hfarr
                        | cons a2 bargs'' =>
                          cases bargs'' with
                          | cons _ _ => simp [isFreshArrObjTerm] at hfarr
                          | nil =>
                            cases a1 with
                            | var z =>
                              cases z with
                              | succ _ => simp [isFreshArrObjTerm] at hfarr
                              | zero =>
                                cases a2 with
                                | var pi =>
                                  simp only [isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfarr
                                  obtain ⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩ := hfarr
                                  have hpi_not_lt : ¬(pi < 1) := by omega
                                  simp only [instantiate, instantiateArgs, ↓reduceIte,
                                    show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
                                  obtain ⟨hff, hfe, hfc⟩ := steps_letArrObj_fresh (hval_lt (pi - 1) hpi)
                                    (hscoped (pi - 1)) hval hsteps
                                  refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, ?_, hos_ext, shift_holdersCoverB_add0 hhl_ext⟩
                                  · intro x hx
                                    rcases List.mem_cons.mp hx with rfl | hx
                                    · intro loc hl; exact .inr (hff loc (by simpa [push] using hl))
                                    · exact hof_ext x hx
                                  · intro x hx
                                    rcases List.mem_cons.mp hx with rfl | hx
                                    · refine ⟨fun loc hl => .inr (hfe loc (by simpa [push] using hl)),
                                        fun loc hl => .inr (hfc loc (by simpa [push] using hl))⟩
                                    · exact hoa_ext x hx
                                | _ => simp [isFreshArrObjTerm] at hfarr
                            | _ => simp [isFreshArrObjTerm] at hfarr
              | _ => simp [isFreshArrObjTerm] at hfarr
            | _ => simp [isFreshArrObjTerm] at hfarr
          | _ => simp [isFreshArrObjTerm] at hfarr
        | _ => rw [hex] at hfarr; simp [isFreshArrObjTerm] at hfarr
      · simp only [halloc, Bool.false_eq_true, ↓reduceIte]
        by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
        · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
        · simp only [hun, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
    · simp only [hfarr, Bool.false_eq_true, ↓reduceIte]
      by_cases hfobj : isFreshObjectTerm node.expression = true
      · simp only [hfobj, ↓reduceIte]
        by_cases halloc : conf.allocPriv.contains l = true
        · simp only [halloc, ↓reduceIte]
          have hff : ∀ loc ∈ fieldLocs v, s.h.length ≤ loc ∧ loc < s'.h.length := by
            cases hex : node.expression with
            | makeAt cc ns args =>
              rw [hex] at hfobj hsteps
              cases cc <;> try simp [isFreshObjectTerm] at hfobj
              simp only [instantiate] at hsteps
              exact steps_makeAt_fresh hsteps hval
            | merge d a b =>
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              exact steps_merge_fresh hsteps hval
            | makeKey a b =>
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              exact steps_makeKey_fresh hsteps hval
            | _ => rw [hex] at hfobj; simp [isFreshObjectTerm] at hfobj
          refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, hoa_ext, hos_ext, shift_holdersCoverB_add0 hhl_ext⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · intro loc hl; exact .inr (hff loc (by simpa [push] using hl))
          · exact hof_ext x hx
        · simp only [halloc, Bool.false_eq_true, ↓reduceIte]
          by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
          · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
          · simp only [hun, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
      · simp only [hfobj, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i harr
          by_cases halloc : conf.allocPriv.contains l = true
          · simp only [halloc, ↓reduceIte]
            cases hex : node.expression with
            | arrLit args =>
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              obtain ⟨ls, rfl, hls⟩ := steps_arrLit_fresh hsteps hval
              refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, ?_, shift_holdersCoverB_add0 hhl_ext⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨ls, rfl, fun loc hl => .inr (hls loc hl)⟩
              · exact hos_ext x hx
            | _ => rw [hex] at harr; simp at harr
          · simp only [halloc, Bool.false_eq_true, ↓reduceIte]
            by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
            · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
            · simp only [hun, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
        · by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
          · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
          · simp only [hun, Bool.false_eq_true, ↓reduceIte]
            by_cases hinert : inertTy G c.type = true
            · simp only [hinert, ↓reduceIte]
              have hni : Inert allC v := hinert_v hinert
              exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext,
                shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext⟩
            · simp only [hinert, Bool.false_eq_true, ↓reduceIte]
              cases hex : node.expression with
              | var i =>
                by_cases hilt : i < c.context.length
                · simp only [hilt, ↓reduceIte]
                  rw [hex] at hsteps; simp only [instantiate] at hsteps
                  have hveq : v = ρ i := PromiseCalls.steps_value (hval_lt i hilt) hsteps
                  subst hveq
                  refine ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, ?_, ?_, ?_, ?_⟩
                  · intro x hx
                    by_cases hi : pre.owned.contains i = true
                    · simp only [hi, ↓reduceIte] at hx
                      rcases List.mem_cons.mp hx with rfl | hx
                      · intro loc hl; exact .inl (hof i (List.contains_iff_mem.mp hi) loc (by simpa [push] using hl))
                      · exact hof_ext x hx
                    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact hof_ext x hx
                  · intro x hx
                    by_cases hi : pre.ownedArr.contains i = true
                    · simp only [hi, ↓reduceIte] at hx
                      rcases List.mem_cons.mp hx with rfl | hx
                      · have h0 := hoa_ext (i + 1) (List.mem_map.mpr ⟨i, List.contains_iff_mem.mp hi, rfl⟩)
                        simpa [push] using h0
                      · exact hoa_ext x hx
                    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact hoa_ext x hx
                  · intro x hx
                    by_cases hi : pre.ownedSpines.contains i = true
                    · simp only [hi, ↓reduceIte] at hx
                      rcases List.mem_cons.mp hx with rfl | hx
                      · have h0 := hos_ext (i + 1) (List.mem_map.mpr ⟨i, List.contains_iff_mem.mp hi, rfl⟩)
                        simpa [push] using h0
                      · exact hos_ext x hx
                    · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hx; exact hos_ext x hx
                  · by_cases hi : pre.holders.contains i = true
                    · simp only [hi, ↓reduceIte]; exact shift_holdersCoverB_add0 hhl_ext
                    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
                      exact shift_holdersCoverB (hhl_ext i hilt (fun hm => hi (List.contains_iff_mem.mpr hm))) hhl_ext
                · simp only [hilt, ↓reduceIte]; exact hEmpty
              | _ =>
                exact ⟨PrivExt, hsub_ext hce_insp, hbd_ext, hcl_ext, hof_ext, hoa_ext, hos_ext, shift_holdersCoverB_add0 hhl_ext⟩
  · simp only [hinsp, Bool.false_eq_true, ↓reduceIte]
    by_cases hun : freeSlotsNotIn c.context.length 0 pre.holders node.expression = true
    · simp only [hun, ↓reduceIte]; exact hShiftUnreach hun
    · simp only [hun, Bool.false_eq_true, ↓reduceIte]
      by_cases hcw : isConfArrElemWrite c.context.length pre node.expression = true
      · have hce_cw : canExtend = true := by simp [canExtend, hcw]
        simp only [hcw, ↓reduceIte]
        obtain ⟨hkeep_out, hoa_c, rfl⟩ := hElemWriteKeep hcw
        exact ⟨PrivExt, hsub_ext hce_cw, hbd_ext, closedOut_of_keep_outside s.ok hcl hkeep_out, hof_ext,
          shift_ownedArrays hoa_c, hos_ext, shift_holdersCoverB (NoPriv.of_inert inert_nul) hhl_ext⟩
      · simp only [hcw, Bool.false_eq_true, ↓reduceIte]
        have hExtraKeep : (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr)) = true →
            (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
            OwnedArrays s'.h ρ pre.ownedArr PrivExt := by
          intro hxc
          simp only [Bool.and_eq_true] at hxc
          obtain ⟨hec, hsp_any⟩ := hxc
          cases hxs : extraSpec with
          | none => rw [hxs] at hsp_any; cases hsp_any
          | some sp =>
            rw [hxs] at hsp_any
            simp only [Option.any_some, specConfined] at hsp_any
            cases hconv : specToFootprint sp with
            | none => rw [hconv] at hsp_any; cases hsp_any
            | some Φ =>
              rw [hconv] at hsp_any
              obtain ⟨modLoc, hholds⟩ := hextra_conf hec sp hxs
              exact frameConfined_sound hsp_any (specToFootprint_post hconv hholds) s.ok s'.ok hof hoa hρ_ok hρ'_ok
        have hCallCase : (confinedCallNormal G images codes sums c node stepK deriv pre ||
              (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))) = true →
            ∃ Priv' : Nat → Prop,
              (∀ loc, Priv' loc → Priv loc ∨ canExtend = true ∧ s.h.length ≤ loc ∧ loc < s'.h.length) ∧
              (∀ loc, Priv' loc → m₀ ≤ loc ∧ loc < s'.h.length) ∧
              ClosedOut s'.h Priv' ∧
              OwnedFields (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).owned Priv' ∧
              OwnedArrays s'.h (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).ownedArr Priv' ∧
              OwnedSpines (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).ownedSpines Priv' ∧
              HoldersCoverB (c.context.length + 1) (push v ρ) (if inertTy G c.type then pre.shift else { pre.shift with holders := 0 :: pre.shift.holders }).holders Priv' := by
          intro hcc
          have hce_cc : canExtend = true := by
            rcases Bool.or_eq_true_iff.mp hcc with h1 | h2
            · simp [canExtend, h1]
            · simp [canExtend, h2]
          obtain ⟨hkeep_out, hoa_c⟩ : (∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
              OwnedArrays s'.h ρ pre.ownedArr PrivExt := by
            rcases Bool.or_eq_true_iff.mp hcc with h1 | h2
            · exact hCallKeep h1
            · exact hExtraKeep h2
          have hcl_c : ClosedOut s'.h PrivExt := closedOut_of_keep_outside s.ok hcl hkeep_out
          have hoa_sh : OwnedArrays s'.h (push v ρ) pre.shift.ownedArr PrivExt := shift_ownedArrays hoa_c
          by_cases hinert : inertTy G c.type = true
          · simp only [hinert, ↓reduceIte]
            have hni : Inert allC v := hinert_v hinert
            exact ⟨PrivExt, hsub_ext hce_cc, hbd_ext, hcl_c, hof_ext, hoa_sh, hos_ext,
              shift_holdersCoverB (NoPriv.of_inert hni) hhl_ext⟩
          · simp only [hinert, Bool.false_eq_true, ↓reduceIte]
            exact ⟨PrivExt, hsub_ext hce_cc, hbd_ext, hcl_c, hof_ext, hoa_sh, hos_ext, shift_holdersCoverB_add0 hhl_ext⟩
        cases hex : node.expression with
        | writeAt f a b =>
          cases a with
          | var x =>
            cases b with
            | var y =>
              by_cases hwc : (f != arraySpineKey && x < c.context.length && y < c.context.length &&
                  (!pre.holders.contains y || pre.owned.contains x)) = true
              · simp only [hwc, ↓reduceIte]
                simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
                  Bool.not_eq_true', List.contains_iff_mem] at hwc
                obtain ⟨⟨⟨hfne, hxlt⟩, hylt⟩, hy_or_x⟩ := hwc
                rw [hex] at hsteps; simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                have hcond : NoPriv Priv (ρ y) ∨ ∀ loc ∈ fieldLocs (ρ x), Priv loc :=
                  hy_or_x.imp (fun hnm => hhl y hylt (fun hm => by rw [List.contains_iff_mem.mpr hm] at hnm; cases hnm)) (hof x)
                obtain ⟨hlenw, hcl', -, hsp⟩ := steps_writeAt_val_confined (hval_lt x hxlt) (hval_lt y hylt) hval hfne (hρ_ok x) hcl hcond hsteps
                have hbd' : ∀ loc, Priv loc → m₀ ≤ loc ∧ loc < s'.h.length := by
                  intro loc hp; rw [hlenw]; exact hbd loc hp
                have hoa' : OwnedArrays s'.h (push v ρ) pre.shift.ownedArr Priv := by
                  intro z hz
                  obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz
                  refine ⟨fun loc hl => (hoa z₀ hz₀).1 loc (by simpa [push] using hl), fun loc hl => ?_⟩
                  have := hsp (ρ z₀) (hρ_ok z₀)
                  exact (hoa z₀ hz₀).2 loc (by simpa [push, this] using hl)
                have hvnul : v = .nul := by
                  have hvx := hval_lt x hxlt
                  have hvy := hval_lt y hylt
                  generalize hh' : s'.h = h' at hsteps
                  generalize hx : ρ x = rx at hsteps hvx
                  generalize hy : ρ y = ry at hsteps hvy
                  cases hsteps with
                  | refl => simp [isVal] at hval
                  | next hs hr =>
                    cases hs with
                    | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                    | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                    | writeField _ _ _ =>
                      cases hr with
                      | refl => rfl
                      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                subst hvnul
                exact ⟨Priv, hsub_priv, hbd', hcl', shift_ownedFields hof, hoa', shift_ownedSpines hos,
                  shift_holdersCoverB (NoPriv.of_inert inert_nul) hhl⟩
              · simp only [hwc, Bool.false_eq_true, ↓reduceIte]; exact hEmpty
            | _ =>
              by_cases hcc : (confinedCallNormal G images codes sums c node stepK deriv pre ||
                  (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))) = true
              · simpa only [hex, hcc, ↓reduceIte] using hCallCase hcc
              · simpa only [hex, hcc, Bool.false_eq_true, ↓reduceIte] using hEmpty
          | _ =>
            by_cases hcc : (confinedCallNormal G images codes sums c node stepK deriv pre ||
                (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))) = true
            · simpa only [hex, hcc, ↓reduceIte] using hCallCase hcc
            · simpa only [hex, hcc, Bool.false_eq_true, ↓reduceIte] using hEmpty
        | _ =>
          by_cases hcc : (confinedCallNormal G images codes sums c node stepK deriv pre ||
              (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))) = true
          · simpa only [hex, hcc, ↓reduceIte] using hCallCase hcc
          · simpa only [hex, hcc, Bool.false_eq_true, ↓reduceIte] using hEmpty

theorem checkNode_sound_normal_with {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool}
    {ε : HeapKnowledge.EntryState}
    {ρ : Env} {m₀ : Nat} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val} {Priv : Nat → Prop}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : m₀ ≤ s.h.length)
    (htb : TmRefsBelow m₀ node.expression)
    (hconf : ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ m₀ s.h Priv)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hextra_conf : extraConf = true → ∀ sp, extraSpec = some sp → ∃ modLoc, sp.Holds modLoc ρ s.h s'.h) :
    (l ∈ conf.framedNodes →
      Supported (confinedFootprint (conf.at l).owned (conf.at l).ownedArr) ρ s.h s'.h) ∧
    (∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w (conf.at l).holders).Supported ρ s.h s'.h) ∧
    (isConfArrElemWrite c.context.length (conf.at l) node.expression = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    (confinedCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ∀ loc, loc < s.h.length → ¬ Priv loc → s'.h[loc]? = s.h[loc]?) ∧
    ∃ Priv' : Nat → Prop,
      (∀ loc, Priv' loc → Priv loc ∨
        ((Purity.inspectTerm node.expression && checkScope c.context.length node.expression) ||
         isConfArrElemWrite c.context.length (conf.at l) node.expression ||
         confinedCallNormal G images codes sums c node stepK deriv (conf.at l) ||
         (extraConf && extraSpec.any (specConfined (conf.at l).owned (conf.at l).ownedArr))) = true ∧
        s.h.length ≤ loc ∧ loc < s'.h.length) ∧
      ∀ t pushed, (t, pushed) ∈ normalExits node →
        ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
          t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) m₀ s'.h Priv' :=
  checkNode_sound_normal_with_gen hchk hwl
    (fun i hi => (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1)
    he.1 (fun hinert => inertTy_sound hinert (he'.2 0 c.type rfl))
    hρ_ok hρ'_ok hm₀ htb hconf hval hsteps
    (fun hcc => by
      unfold confinedCallNormal at hcc
      cases hd : deriv with
      | none => rw [hd] at hcc; cases hcc
      | some d =>
        rw [hd] at hcc
        simp only [Bool.and_eq_true] at hcc
        obtain ⟨⟨hdc, hops⟩, hfc⟩ := hcc
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc; cases hfc
        | some eff =>
          rw [heff] at hfc
          simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (claim d).type)
              (eff.callPost (isConfined s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρ (claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
          have hpf : Post (PromiseCalls.callerFrame eff node.expression) ρ s.h s'.h :=
            PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
          exact frameConfined_sound hfc hpf s.ok s'.ok hconf.2.2.1 hconf.2.2.2.1 hρ_ok hρ'_ok)
    hextra_conf

/-- **Single-node soundness of `checkNode`** (normal exits and framed return):
wrapper over `checkNode_sound_normal_with`. -/
theorem checkNode_sound_normal {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {ε : HeapKnowledge.EntryState}
    {ρ : Env} {m₀ : Nat} {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hwl : ((claims[l]?).map (·.context.length)).getD 0 = c.context.length)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : m₀ ≤ s.h.length)
    (htb : TmRefsBelow m₀ node.expression)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ m₀ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    (l ∈ conf.framedNodes →
      Supported (confinedFootprint (conf.at l).owned (conf.at l).ownedArr) ρ s.h s'.h) ∧
    (∀ w, (l, w) ∈ conf.outsideNodes →
      (FrameSpec.outside w (conf.at l).holders).Supported ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0)
        t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) m₀ s'.h := by
  obtain ⟨Priv, hcw⟩ := hconf
  obtain ⟨h1, h2, _, _, Priv', _, hex⟩ :=
    checkNode_sound_normal_with hchk hcodes hsums hwl he he' hρ_ok hρ'_ok hkS hm₀ htb hcw hval href hsteps hkn
      (fun h => by cases h)
  exact ⟨h1, h2, fun t pushed hmem => ⟨Priv', hex t pushed hmem⟩⟩

/-- **Single-node soundness of `checkNode` on the handler edge** with `Priv = ∅`. -/
theorem checkNode_sound_handler_with {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool}
    {t : Target} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf = true)
    (hh : node.handler = some t) :
    ConfinedWith conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) t.label ρ m₀ h (fun _ => False) := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨⟨⟨⟨ho, ha⟩, hs⟩, _⟩, _⟩⟩ := hchk
  refine ⟨fun _ hf => False.elim hf, ClosedOut.empty h, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [ho] at hx; cases hx
  · intro x hx; rw [ha] at hx; cases hx
  · intro x hx; rw [hs] at hx; cases hx
  · intro _ _ _ _ _ hf; exact hf

/-- **Single-node soundness of `checkNode` on the handler edge**: the handler
target's `owned`, `ownedArr`, `ownedSpines` are empty, so `ConfinedAt` holds
at `Priv = ∅` for every heap and environment. -/
theorem checkNode_sound_handler {G : NormalGraph ι} {images : InstanceImageCheck G} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)} {conf : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool}
    {t : Target} {ρ : Env} {m₀ : Nat} {h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf = true)
    (hh : node.handler = some t) :
    ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) t.label ρ m₀ h :=
  ⟨fun _ => False, checkNode_sound_handler_with hchk hh⟩

/-! ## Entry-old public heap closure and caller-side `@state` framing -/

/-- Entry-old publicness and fresh-field invariant at `(l, ρ, h)`:
1. When `(conf.at l).publicSlots` is non-empty, `OldPublicClosed W₀ h₀ h` holds
   and every slot in `(conf.at l).publicSlots` holds a `DirectOldPublic W₀ h₀` value.
2. Every slot in `(conf.at l).freshFields` has all own field locations (including
   `arraySpineKey`) at or above `h₀.length`. -/
def OldPublicAt {k₀ : Nat} (conf : Table) (l : Nat) (ρ : Env) (W₀ : WorldT k₀) (h₀ h : Heap) : Prop :=
  ((conf.at l).publicSlots ≠ [] →
    ModuleOwnership.OldPublicClosed W₀ h₀ h ∧
    ∀ x ∈ (conf.at l).publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)) ∧
  (∀ x ∈ (conf.at l).freshFields, ∀ fk loc, (fk, loc) ∈ fieldsOf (ρ x) → h₀.length ≤ loc)

theorem oldPublicAt_empty {k₀ : Nat} {conf : Table} {l : Nat} {ρ : Env} {W₀ : WorldT k₀} {h₀ h : Heap}
    (he : (conf.at l).publicSlots = []) (hf : (conf.at l).freshFields = []) : OldPublicAt conf l ρ W₀ h₀ h :=
  ⟨fun hne => absurd he hne, fun _ hx => by rw [hf] at hx; cases hx⟩

theorem oldPublicAt_edge {k₀ : Nat} {conf : Table} {post : NodeConf} {srcWidth : Nat}
    {pushed : Bool} {mapping : Mapping} {t : Nat} {dstWidth : Nat} {ρ : Env} {v : Val}
    {W₀ : WorldT k₀} {h₀ h : Heap}
    (he : edgeOk post srcWidth pushed mapping dstWidth (conf.at t) = true)
    (hpost : post.publicSlots ≠ [] →
      ModuleOwnership.OldPublicClosed W₀ h₀ h ∧
      ∀ x ∈ post.publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x))
    (hfresh : ∀ x ∈ post.freshFields, ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → h₀.length ≤ loc) :
    OldPublicAt conf t (mapEnv mapping (if pushed then push v ρ else ρ)) W₀ h₀ h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at he
  have hP := he.1.2
  have hF := he.2
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨fun hne => ?_, fun x hx fk loc hfl => ?_⟩
  · cases hd : (conf.at t).publicSlots with
    | nil => exact absurd hd hne
    | cons y ys =>
      have hy : y ∈ (conf.at t).publicSlots := by rw [hd]; exact List.mem_cons_self
      have hy_in := (hP y hy).2
      have hne_post : post.publicSlots ≠ [] := fun hp => by rw [hp] at hy_in; cases hy_in
      obtain ⟨hcl, hpub⟩ := hpost hne_post
      refine ⟨hcl, fun x hx => ?_⟩
      simp only [mapEnv, hpush]
      exact hpub _ (hP x (hd ▸ hx)).2
  · simp only [mapEnv, hpush] at hfl
    exact hfresh _ (hF x hx).2 fk loc hfl

/-- Every location selected by a `localRegion owned ownedArr freshF` lies at or
above `m₀`. -/
theorem localRegion_mem_ge {m₀ : Nat} {h : Heap} {ρ : Env} {owned ownedArr freshF : List Nat} {Priv : Nat → Prop}
    (hbd : ∀ l, Priv l → m₀ ≤ l)
    (hof : OwnedFields ρ owned Priv) (hoa : OwnedArrays h ρ ownedArr Priv)
    (hff : ∀ x ∈ freshF, ∀ fk loc, (fk, loc) ∈ fieldsOf (ρ x) → m₀ ≤ loc)
    {r : Region} (hlr : localRegion owned ownedArr freshF r = true) {l : Nat} (hm : r.mem ρ h l = true) :
    m₀ ≤ l := by
  cases r with
  | field x fk =>
    simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
    simp only [Region.mem, beq_iff_eq] at hm
    rcases hlr with hfx | hloc
    · exact hff x hfx fk l (lookup_mem_pair hm)
    · split at hloc
      · rename_i heq
        have hfk : fk = arraySpineKey := by simpa using heq
        subst hfk
        have hx : x ∈ ownedArr := List.contains_iff_mem.mp hloc
        have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
          cases hρx : ρ x with
          | objAt fs c oid =>
            rw [hρx] at hm; simp only [Footprints.fieldsOf] at hm
            simp [HeapKnowledge.elementsOf, hm]
          | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
        exact hbd l ((hoa x hx).1 l hel)
      · rename_i hne
        have hfk : fk ≠ arraySpineKey := by simpa using hne
        have hx : x ∈ owned := List.contains_iff_mem.mp hloc
        have hfl : l ∈ fieldLocs (ρ x) := by
          simp only [fieldLocs, List.mem_map, List.mem_filter, bne_iff_ne]
          exact ⟨(fk, l), ⟨lookup_mem_pair hm, hfk⟩, rfl⟩
        exact hbd l (hof x hx l hfl)
  | fields x =>
    simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
    simp only [Region.mem, List.contains_iff_mem] at hm
    rcases hlr with hfx | hox
    · simp only [fieldLocs, List.mem_map, List.mem_filter] at hm
      obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
      exact hff x hfx fk l' hmem
    · exact hbd l (hof x hox l hm)
  | cells x =>
    simp only [localRegion, List.contains_iff_mem] at hlr
    simp only [Region.mem, List.contains_iff_mem] at hm
    exact hbd l ((hoa x hlr).2 l hm)
  | spine x p =>
    cases p with
    | nil =>
      simp only [localRegion, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
      exact hbd l ((hoa x hlr).1 l hm)
    | cons _ _ => simp [localRegion] at hlr
  | path x p fk =>
    cases p with
    | nil =>
      simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, beq_iff_eq] at hm
      rcases hlr with hfx | hloc
      · exact hff x hfx fk l (lookup_mem_pair hm)
      · split at hloc
        · rename_i heq
          have hfk : fk = arraySpineKey := by simpa using heq
          subst hfk
          have hx : x ∈ ownedArr := List.contains_iff_mem.mp hloc
          have hel : HeapKnowledge.elementsOf (ρ x) = some l := by
            cases hρx : ρ x with
            | objAt fs c oid =>
              rw [hρx] at hm; simp only [Footprints.fieldsOf] at hm
              simp [HeapKnowledge.elementsOf, hm]
            | _ => rw [hρx] at hm; simp [Footprints.fieldsOf] at hm
          exact hbd l ((hoa x hx).1 l hel)
        · rename_i hne
          have hfk : fk ≠ arraySpineKey := by simpa using hne
          have hx : x ∈ owned := List.contains_iff_mem.mp hloc
          have hfl : l ∈ fieldLocs (ρ x) := by
            simp only [fieldLocs, List.mem_map, List.mem_filter, bne_iff_ne]
            exact ⟨(fk, l), ⟨lookup_mem_pair hm, hfk⟩, rfl⟩
          exact hbd l (hof x hx l hfl)
    | cons _ _ => simp [localRegion] at hlr
  | pathFields x p =>
    cases p with
    | nil =>
      simp only [localRegion, Bool.or_eq_true, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
      rcases hlr with hfx | hox
      · simp only [fieldLocs, List.mem_map, List.mem_filter] at hm
        obtain ⟨⟨fk, l'⟩, ⟨hmem, _⟩, rfl⟩ := hm
        exact hff x hfx fk l' hmem
      · exact hbd l (hof x hox l hm)
    | cons _ _ => simp [localRegion] at hlr
  | pathCells x p =>
    cases p with
    | nil =>
      simp only [localRegion, List.contains_iff_mem] at hlr
      simp only [Region.mem, HeapKnowledge.readPath, List.contains_iff_mem] at hm
      exact hbd l ((hoa x hlr).2 l hm)
    | cons _ _ => simp [localRegion] at hlr
  | _ => cases hlr

/-- Soundness of `modCallSpec`: recovers `sp.wf` and `sp.Holds (isConfined s.W)`. -/
theorem modCallSpec_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι} {node : Node}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {sp : CallEffects.EffectSpec} {ε : HeapKnowledge.EntryState} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hms : modCallSpec G images codes sums c node stepK deriv = some sp)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true) (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    sp.wf = true ∧ sp.Holds (isConfined s.W) ρ s.h s'.h := by
  unfold modCallSpec at hms
  cases hd : deriv with
  | none => rw [hd] at hms; cases hms
  | some d =>
    rw [hd] at hms
    dsimp only at hms
    by_cases hcond : (derivChecked G images codes sums c node stepK d && ExpressionEffects.selectedOperands d) = true
    · simp only [hcond, ↓reduceIte] at hms
      obtain ⟨hdc, hops⟩ := Bool.and_eq_true_iff.mp hcond
      cases heff : ExpressionEffects.selectedEffect d with
      | none => rw [heff] at hms; cases hms
      | some eff =>
        rw [heff] at hms
        simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
        obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
        have hsafe : SafePost (excOf G) (meaning G (claim d).type)
            (eff.callPost (isConfined s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
              (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
            (instantiate 0 ρ (claim d).term) := by
          rcases Bool.or_eq_true_iff.mp htree with htree | hreq
          · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
              (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
          · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
            rw [heff] at heff'; cases heff'
            exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
        rw [hterm] at hsafe
        have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
        dsimp only at hms
        cases hcs : PromiseCalls.callerSpec eff node.expression with
        | some sp' =>
          rw [hcs] at hms; simp only [Option.some.injEq] at hms; subst hms
          exact ⟨PromiseCalls.callerSpec_wf hcs, PromiseCalls.callerSpec_holds hcs hcp⟩
        | none =>
          rw [hcs] at hms; simp only [Option.some.injEq] at hms; subst hms
          refine ⟨by simp [CallEffects.EffectSpec.ofFootprint, CallEffects.EffectSpec.wf, CallEffects.EffectRegion.wf], ?_⟩
          exact (CallEffects.EffectSpec.holds_base_keep_iff _ _ _ _ _).mpr
            (PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp))
    · simp only [hcond] at hms; cases hms

/-- Soundness of `specKeepsOldPublic`: every `OldPublic W₀ h₀` location keeps
its contents across a call meeting `sp.Holds modLoc` for any `modLoc` agreeing
with `isConfined W₀` below `h₀.length`. -/
private theorem specKeepsOldPublic_keep {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap}
    {s : TolerantFrames.IndexedHeap} {h' : Heap} {ρ : Env}
    {owned ownedArr freshF : List Nat} {Priv : Nat → Prop} {sp : CallEffects.EffectSpec}
    {modLoc : Nat → Bool}
    (hbd : ∀ loc, Priv loc → h₀.length ≤ loc ∧ loc < s.h.length)
    (hof : OwnedFields ρ owned Priv) (hoa : OwnedArrays s.h ρ ownedArr Priv)
    (hff : ∀ x ∈ freshF, ∀ fk loc, (fk, loc) ∈ fieldsOf (ρ x) → h₀.length ≤ loc)
    (hmod : ∀ m, m < h₀.length → modLoc m = isConfined W₀ m)
    (hm₀ : h₀.length ≤ s.h.length)
    (hkop : specKeepsOldPublic owned ownedArr freshF sp = true)
    (hsp : sp.Holds modLoc ρ s.h h') :
    ∀ m, ModuleOwnership.OldPublic W₀ h₀ m → h'[m]? = s.h[m]? := by
  simp only [specKeepsOldPublic, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hkop
  obtain ⟨hdflt, hall⟩ := hkop
  intro m hm
  have hlt : m < s.h.length := Nat.lt_of_lt_of_le hm.1 hm₀
  obtain ⟨u, hu⟩ : ∃ u, s.h[m]? = some u := ⟨s.h[m], List.getElem?_eq_getElem hlt⟩
  have hnc : modLoc m = false := by
    rw [hmod m hm.1]
    exact ModuleOwnership.oldPublic_not_isConfined (fun _ _ => rfl) hm
  have hcov_keep : ∀ c ∈ sp.cov modLoc ρ s.h m, c = .keep := by
    intro c hc
    simp only [CallEffects.EffectSpec.cov, List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨R, c'⟩, ⟨hmem, hrm⟩, rfl⟩ := hc
    rcases hall (R, c') hmem with (hk | rfl) | hloc
    · exact hk
    · simp only [CallEffects.EffectRegion.mem, hnc] at hrm; cases hrm
    · cases R with
      | base r =>
        have hge := localRegion_mem_ge (fun l hp => (hbd l hp).1) hof hoa hff hloc hrm
        exact absurd hm.1 (Nat.not_lt.mpr hge)
      | reach _ _ | modState => simp at hloc
  have hbnd : sp.bnd modLoc ρ s.h m = .keep := by
    unfold CallEffects.EffectSpec.bnd
    cases hcs : sp.cov modLoc ρ s.h m with
    | nil => exact hdflt
    | cons c cs =>
      have hmax : CallEffects.maxChanges (c :: cs) ∈ sp.cov modLoc ρ s.h m := by
        rw [hcs]; exact CallEffects.maxChanges_mem_of_ne_nil (by simp)
      exact hcov_keep _ hmax
  obtain ⟨u', hu', hch⟩ := hsp.2 m u hu
  rw [hbnd] at hch
  simp only [Change.Holds] at hch
  rw [hu', hch, hu]

/-- Soundness of `callRetAliasSlot`: when a checked call's selected effect
establishes a return-alias link to slot `a`, the normal return value equals `ρ a`. -/
theorem callRetAliasSlot_sound {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {c : PointClaim ι} {node : Node} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {a : Nat}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {s s' : TolerantFrames.IndexedHeap}
    {k : Nat} {v : Val}
    (hret : callRetAliasSlot G images codes sums c node stepK deriv = some a)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    v = ρ a := by
  unfold callRetAliasSlot at hret
  cases hd : deriv with
  | none => rw [hd] at hret; cases hret
  | some d =>
    rw [hd] at hret; dsimp only at hret
    split at hret
    · rename_i hok
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hdc, hops⟩ := hok
      cases heff : ExpressionEffects.selectedEffect d with
      | none => rw [heff] at hret; cases hret
      | some eff =>
        rw [heff] at hret
        simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
        obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
        have hsafe : SafePost (excOf G) (meaning G (claim d).type)
            (eff.callPost (isConfined s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
              (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
            (instantiate 0 ρ (claim d).term) := by
          rcases Bool.or_eq_true_iff.mp htree with htree | hreq
          · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
              (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
          · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
            rw [heff] at heff'; cases heff'
            exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
        rw [hterm] at hsafe
        have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
        have hsl := PromiseCalls.sameLinks_holds hcp
        obtain ⟨lk, hlk_mem, hlk_some⟩ := List.exists_of_findSome?_eq_some hret
        split at hlk_some
        · rename_i hlt
          simp only [Option.some.injEq] at hlk_some
          have hholds := hsl lk hlk_mem
          -- `sameLinks` produces `⟨0, b + 1, true, .str "", false⟩`, so `lk.cell = 0`, `lk.alias = true`, `lk.value = b + 1`
          have hlk_shape : lk.cell = 0 ∧ lk.alias = true := by
            cases hex : node.expression with
            | invoke fn r args =>
              rw [hex] at hlk_mem
              simp only [PromiseCalls.sameLinks] at hlk_mem
              obtain ⟨F, _, hFm⟩ := List.mem_filterMap.mp hlk_mem
              simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hFm
              obtain ⟨p, _, b, _, rfl⟩ := hFm
              exact ⟨rfl, rfl⟩
            | _ => rw [hex] at hlk_mem; simp [PromiseCalls.sameLinks] at hlk_mem
          simp only [hlk_shape.1, hlk_shape.2, ↓reduceIte] at hholds
          have hpos_val : lk.value > 0 := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt; exact hlt.1
          have hval_eq : lk.value = a + 1 := by omega
          rw [hval_eq] at hholds
          simpa [push] using hholds
        · cases hlk_some
    · cases hret

/-- Generalized single-node soundness of `publicSlots` and `modOutsideNodes`,
abstracting typing assumptions on `ρ` so both ordinary and masked scoped runs apply. -/
theorem checkNode_sound_oldPublic_extra_gen {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf = true)
    (hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true)
    (hinert_v : inertTy G c.type = true → Inert allC v)
    (hwrite_inert : ∀ f x y, node.expression = .writeAt f (.var x) (.var y) →
      x < c.context.length → y < c.context.length → inertTy G (c.context.getD y []) = true → Inert allC (ρ y))
    (hρ_ok : ∀ i, RefsOk s.W (ρ i))
    (hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v)
    (holdPubCall : oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) = true →
      ModuleOwnership.OldPublicClosed W₀ h₀ s.h → ModuleOwnership.OldPublicClosed W₀ h₀ s'.h)
    (hmodCall : ∀ sp, modCallSpec G images codes sums c node stepK deriv = some sp →
      specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields sp = true →
      sp.Holds (isConfined s.W) ρ s.h s'.h)
    (hextra : ∀ sp, extraSpec = some sp →
      ∃ modLoc, (∀ m, m < h₀.length → modLoc m = isConfined W₀ m) ∧ sp.Holds modLoc ρ s.h s'.h)
    (hretAliasPub : callRetAliasPub G images codes sums c node stepK deriv (conf.at l) = true →
      (∀ x ∈ (conf.at l).publicSlots, ModuleOwnership.DirectOldPublic W₀ h₀ (ρ x)) →
      ModuleOwnership.DirectOldPublic W₀ h₀ v) :
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      OldPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ s'.h := by
  let pre := conf.at l
  simp only [checkNode, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hnormOk⟩, _⟩ := hchk
  obtain ⟨Priv, hbd, hcl_priv, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  have hfreshPost : ∀ x ∈ freshFieldsPostN c.context.length node.expression (conf.at l),
      ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → h₀.length ≤ loc := by
    have hsh_ff : ∀ x ∈ (conf.at l).freshFields.map (· + 1),
        ∀ fk loc, (fk, loc) ∈ fieldsOf (push v ρ x) → h₀.length ≤ loc := by
      intro x hx fk loc hfl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hff y hy fk loc (by simpa [push] using hfl)
    unfold freshFieldsPostN
    by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
    · simp only [hinsp, ↓reduceIte]
      by_cases hft : isFreshFieldsTerm c.context.length node.expression = true
      · simp only [hft, ↓reduceIte]
        intro x hx fk loc hfl
        rcases List.mem_cons.mp hx with rfl | hx
        · simp only [push] at hfl
          cases hex : node.expression with
          | makeAt cc ns args =>
            rw [hex] at hft hsteps
            cases cc <;> try simp [isFreshFieldsTerm] at hft
            exact Nat.le_trans hm₀ (steps_makeAt_fresh_all hsteps hval fk loc hfl).1
          | letE a b =>
            rw [hex] at hft hsteps
            cases a with
            | arrLit args =>
              cases b with
              | makeAt cc ns bargs =>
                cases cc with
                | absent =>
                  cases ns with
                  | nil => simp [isFreshFieldsTerm] at hft
                  | cons k1 ns' =>
                    cases ns' with
                    | nil => simp [isFreshFieldsTerm] at hft
                    | cons k2 ns'' =>
                      cases ns'' with
                      | cons _ _ => simp [isFreshFieldsTerm] at hft
                      | nil =>
                        cases bargs with
                        | nil => simp [isFreshFieldsTerm] at hft
                        | cons a1 bargs' =>
                          cases bargs' with
                          | nil => simp [isFreshFieldsTerm] at hft
                          | cons a2 bargs'' =>
                            cases bargs'' with
                            | cons _ _ => simp [isFreshFieldsTerm] at hft
                            | nil =>
                              cases a1 with
                              | var z =>
                                cases z with
                                | succ _ => simp [isFreshFieldsTerm] at hft
                                | zero =>
                                  cases a2 with
                                  | var pi =>
                                    simp only [isFreshFieldsTerm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hft
                                    obtain ⟨⟨⟨rfl, rfl⟩, hpos⟩, hpi⟩ := hft
                                    have hpi_not_lt : ¬(pi < 1) := by omega
                                    simp only [instantiate, instantiateArgs, ↓reduceIte,
                                      show (0 : Nat) < 1 by omega, hpi_not_lt] at hsteps
                                    exact Nat.le_trans hm₀ (steps_letArrObj_fresh_all hval hsteps fk loc hfl).1
                                  | _ => simp [isFreshFieldsTerm] at hft
                              | _ => simp [isFreshFieldsTerm] at hft
                | _ => simp [isFreshFieldsTerm] at hft
              | _ => simp [isFreshFieldsTerm] at hft
            | _ => simp [isFreshFieldsTerm] at hft
          | _ => rw [hex] at hft; simp [isFreshFieldsTerm] at hft
        · exact hsh_ff x hx fk loc hfl
      · simp only [hft, Bool.false_eq_true, ↓reduceIte]
        cases hex : node.expression with
        | var i =>
          rw [hex] at hsteps
          by_cases hvi : (decide (i < c.context.length) && (conf.at l).freshFields.contains i) = true
          · simp only [hvi, ↓reduceIte]
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hvi
            intro x hx fk loc hfl
            rcases List.mem_cons.mp hx with rfl | hx
            · simp only [push] at hfl
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
              have hv_eq : v = ρ i := by
                generalize hh' : s'.h = h' at hsteps
                cases hsteps with
                | refl => rfl
                | next hs _ => exact absurd hs (value_no_step (hval_lt i hvi.1))
              rw [hv_eq] at hfl; exact hff i hvi.2 fk loc hfl
            · exact hsh_ff x hx fk loc hfl
          · simp only [hvi, Bool.false_eq_true, ↓reduceIte]; exact hsh_ff
        | _ => exact hsh_ff
    · simp only [hinsp, Bool.false_eq_true, ↓reduceIte]; exact hsh_ff
  intro t pushed hmem
  have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
  apply oldPublicAt_edge hedge ?_ hfreshPost
  intro hne_post
  have hne_pre : (conf.at l).publicSlots ≠ [] := by
    intro hemp
    simp only [nodePostN, publicPostN, publicPostNCore, List.isEmpty_iff.mpr hemp, ↓reduceIte] at hne_post
    exact hne_post rfl
  obtain ⟨hcl, hpub⟩ := hold_pub hne_pre
  have hsh_pub : ∀ x ∈ (conf.at l).publicSlots.map (· + 1), ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    simpa [push] using hpub y hy
  have hres_inert : inertTy G c.type = true → ModuleOwnership.DirectOldPublic W₀ h₀ v := fun hi =>
    ModuleOwnership.DirectOldPublic.of_inert (hinert_v hi)
  have hemp_false : (conf.at l).publicSlots.isEmpty = false := by
    cases h : (conf.at l).publicSlots with
    | nil => exact absurd h hne_pre
    | cons _ _ => rfl
  simp only [nodePostN, publicPostN, publicPostNCore, hemp_false, Bool.false_eq_true, ↓reduceIte] at hne_post ⊢
  by_cases hinsp : (Purity.inspectTerm node.expression && checkScope c.context.length node.expression) = true
  · simp only [hinsp, ↓reduceIte]
    simp only [Bool.and_eq_true] at hinsp
    have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
      inspect_instantiate_vals (d := 0) hinsp.1 (by simpa using hinsp.2) hval_lt
    have hpref := inspect_steps_prefix hsteps hinst (heapVals_of_indexed s)
    obtain ⟨_, hkeep⟩ := prefix_keep hpref
    have hcl' : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h :=
      hcl.of_keep_below fun m hm => hkeep m (Nat.lt_of_lt_of_le hm hm₀)
    refine ⟨hcl', fun x hx => ?_⟩
    by_cases hres : (inertTy G c.type || resPubExpr c.context.length (conf.at l).publicSlots node.expression) = true
    · simp only [hres, ↓reduceIte] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · change ModuleOwnership.DirectOldPublic W₀ h₀ v
        simp only [Bool.or_eq_true] at hres
        rcases hres with hi | he_case
        · exact hres_inert hi
        · cases hex : node.expression with
          | var i =>
            rw [hex] at he_case hsteps
            simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
            simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
            have hv_eq : v = ρ i := by
              generalize hh' : s'.h = h' at hsteps
              cases hsteps with
              | refl => rfl
              | next hs _ => exact absurd hs (value_no_step (hval_lt i he_case.1))
            rw [hv_eq]; exact hpub i he_case.2
          | readAt fk e1 =>
            cases e1 with
            | var i =>
              rw [hex] at he_case hsteps
              simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
              exact ModuleOwnership.steps_readAt_oldPublic (heapVals_of_indexed s) (hval_lt i he_case.1)
                hval hcl (hpub i he_case.2) hsteps
            | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
          | elemAt e1 e2 =>
            cases e1 with
            | var i =>
              cases e2 with
              | var j =>
                rw [hex] at he_case hsteps
                simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
                simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                exact ModuleOwnership.steps_elemAt_oldPublic (heapVals_of_indexed s)
                  (hval_lt i he_case.1.1) (hval_lt j he_case.1.2) hval hcl (hpub i he_case.2) hsteps
              | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
            | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
          | indexAt e1 e2 =>
            cases e1 with
            | var i =>
              cases e2 with
              | var j =>
                rw [hex] at he_case hsteps
                simp only [resPubExpr, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at he_case
                simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
                exact ModuleOwnership.steps_indexAt_oldPublic (heapVals_of_indexed s)
                  (hval_lt i he_case.1.1) (hval_lt j he_case.1.2) hval hcl (hpub i he_case.2) hsteps
              | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
            | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
          | _ => rw [hex] at he_case; simp [resPubExpr] at he_case
      · exact hsh_pub x hx
    · simp only [hres] at hx
      exact hsh_pub x hx
  · simp only [hinsp] at hne_post ⊢
    by_cases hcw : isConfArrElemWrite c.context.length (conf.at l) node.expression = true
    · simp only [hcw, ↓reduceIte]
      have hlt : ∀ loc, Priv loc → loc < s.h.length := fun loc hp => (hbd loc hp).2
      obtain ⟨hkeep, _, rfl⟩ := elemWriteKeep_sound hcw hval_lt hρ_ok hlt hoa hval hsteps
      have hcl' : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h :=
        hcl.of_keep_below fun m hm => hkeep m (Nat.lt_of_lt_of_le hm hm₀) (fun hp => Nat.not_lt.mpr (hbd m hp).1 hm)
      refine ⟨hcl', fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ModuleOwnership.DirectOldPublic.of_nul
      · exact hsh_pub x hx
    · simp only [hcw] at hne_post ⊢
      have hcallBranch :
          (if (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
                ((modCallSpec G images codes sums c node stepK deriv).orElse fun _ => extraSpec).any
                  (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields)) = true then
             if (inertTy G c.type || callRetAliasPub G images codes sums c node stepK deriv (conf.at l)) = true then
               0 :: (conf.at l).publicSlots.map (· + 1)
             else (conf.at l).publicSlots.map (· + 1)
           else []) ≠ [] →
          ModuleOwnership.OldPublicClosed W₀ h₀ s'.h ∧
            ∀ x ∈ (if (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
                ((modCallSpec G images codes sums c node stepK deriv).orElse fun _ => extraSpec).any
                  (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields)) = true then
              if (inertTy G c.type || callRetAliasPub G images codes sums c node stepK deriv (conf.at l)) = true then
                0 :: (conf.at l).publicSlots.map (· + 1)
              else (conf.at l).publicSlots.map (· + 1)
            else []), ModuleOwnership.DirectOldPublic W₀ h₀ (push v ρ x) := by
        intro hne_c
        by_cases hkh : (oldPublicCallNormal G images codes sums c node stepK deriv (conf.at l) ||
            ((modCallSpec G images codes sums c node stepK deriv).orElse fun _ => extraSpec).any
              (specKeepsOldPublic (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields)) = true
        · simp only [hkh, ↓reduceIte]
          have hcl' : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h := by
            simp only [Bool.or_eq_true] at hkh
            rcases hkh with hcc | hms_any
            · exact holdPubCall hcc hcl
            · cases hms : modCallSpec G images codes sums c node stepK deriv with
              | none =>
                rw [hms] at hms_any
                cases hes : extraSpec with
                | none => rw [hes] at hms_any; cases hms_any
                | some sp =>
                  rw [hes] at hms_any; simp only [Option.orElse_none, Option.any_some] at hms_any
                  obtain ⟨modLoc, hmod, hsp⟩ := hextra sp hes
                  exact hcl.of_keep_oldPublic (specKeepsOldPublic_keep hbd hof hoa hff hmod hm₀ hms_any hsp)
              | some sp =>
                rw [hms] at hms_any; simp only [Option.orElse_some, Option.any_some] at hms_any
                have hsp := hmodCall sp hms hms_any
                exact hcl.of_keep_oldPublic (specKeepsOldPublic_keep hbd hof hoa hff
                  (fun m hm => by simp [isConfined, hroles m hm]) hm₀ hms_any hsp)
          split
          · rename_i hi
            refine ⟨hcl', fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · rcases Bool.or_eq_true_iff.mp hi with hi | hra
              · exact hres_inert hi
              · exact hretAliasPub hra hpub
            · exact hsh_pub x hx
          · exact ⟨hcl', hsh_pub⟩
        · simp only [hkh] at hne_c; exact absurd rfl hne_c
      cases hex : node.expression with
      | writeAt f e1 e2 =>
        cases e1 with
        | var x =>
          cases e2 with
          | var y =>
            rw [hex] at hne_post hsteps
            dsimp only at hne_post ⊢
            by_cases hwc : (decide (x < c.context.length) && decide (y < c.context.length) &&
                (f != arraySpineKey && (conf.at l).owned.contains x || (conf.at l).freshFields.contains x ||
                  (conf.at l).publicSlots.contains y || inertTy G (c.context.getD y []))) = true
            · simp only [hwc, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne,
                List.contains_iff_mem] at hwc
              obtain ⟨⟨hxlt, hylt⟩, hcase⟩ := hwc
              simp only [instantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hsteps
              have hcl_vnul : ModuleOwnership.OldPublicClosed W₀ h₀ s'.h ∧ v = .nul := by
                rcases hcase with ((⟨hfne, hxown⟩ | hxfresh) | hypub) | hyinert
                · obtain ⟨_, _, hkeep, _⟩ := steps_writeAt_val_confined (hval_lt x hxlt) (hval_lt y hylt) hval
                    hfne (hρ_ok x) hcl_priv (.inr fun loc hl => hof x hxown loc hl) hsteps
                  have hvnul : v = .nul := by
                    have hvx := hval_lt x hxlt
                    have hvy := hval_lt y hylt
                    generalize hh' : s'.h = h' at hsteps
                    generalize hrx : ρ x = rx at hsteps hvx
                    generalize hry : ρ y = ry at hsteps hvy
                    cases hsteps with
                    | refl => simp [isVal] at hval
                    | next hs hr =>
                      cases hs with
                      | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                      | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                      | writeField _ _ _ =>
                        cases hr with
                        | refl => rfl
                        | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                  refine ⟨hcl.of_keep_below fun m hm => hkeep m fun xl hxl hmeq => ?_, hvnul⟩
                  subst hmeq
                  exact Nat.not_lt.mpr (hbd m (hof x hxown m hxl)).1 hm
                · have hvx := hval_lt x hxlt
                  have hvy := hval_lt y hylt
                  generalize hh' : s'.h = h' at hsteps
                  generalize hrx : ρ x = rx at hsteps hvx
                  generalize hry : ρ y = ry at hsteps hvy
                  cases hsteps with
                  | refl => simp [isVal] at hval
                  | next hs hr =>
                    cases hs with
                    | writeC1 hs' => exact absurd hs' (value_no_step hvx)
                    | writeC2 _ hs' => exact absurd hs' (value_no_step hvy)
                    | writeField _ hlk _ =>
                      cases hr with
                      | refl =>
                        have hge := hff x hxfresh f _ (by rw [hrx]; exact lookup_mem_pair hlk)
                        exact ⟨hcl.of_keep_below fun m hm => List.getElem?_set_ne (by omega), rfl⟩
                      | next hs2 _ => exact absurd hs2 (value_no_step (by rfl : isVal .nul = true))
                · exact ModuleOwnership.steps_writeAt_oldPublic (hval_lt x hxlt) (hval_lt y hylt) hval
                    hcl (hpub y hypub) hsteps
                · exact ModuleOwnership.steps_writeAt_oldPublic (hval_lt x hxlt) (hval_lt y hylt) hval
                    hcl (ModuleOwnership.DirectOldPublic.of_inert (hwrite_inert f x y hex hxlt hylt hyinert)) hsteps
              obtain ⟨hcl', rfl⟩ := hcl_vnul
              refine ⟨hcl', fun z hz => ?_⟩
              rcases List.mem_cons.mp hz with rfl | hz
              · exact ModuleOwnership.DirectOldPublic.of_nul
              · exact hsh_pub z hz
            · simp only [hwc] at hne_post; exact absurd rfl hne_post
          | _ => rw [hex] at hne_post; exact hcallBranch hne_post
        | _ => rw [hex] at hne_post; exact hcallBranch hne_post
      | _ => rw [hex] at hne_post; exact hcallBranch hne_post

/-- **Single-node soundness of `publicSlots` and `modOutsideNodes`** (normal exits
and `@state`-framed returns): preserves `OldPublicAt` on every normal exit and
discharges `FrameSpec.modSpec` at every `(l, sp) ∈ conf.modOutsideNodes`. -/
theorem checkNode_sound_oldPublic_extra {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {extraSpec : Option CallEffects.EffectSpec} {extraConf : Bool}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (_hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n)
    (hextra : ∀ sp, extraSpec = some sp →
      ∃ modLoc, (∀ m, m < h₀.length → modLoc m = isConfined W₀ m) ∧ sp.Holds modLoc ρ s.h s'.h) :
    (∀ sp, (l, sp) ∈ conf.modOutsideNodes → (conf.at l).publicSlots ≠ [] →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields).SupportedIn
        stepK ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      OldPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ s'.h := by
  let pre := conf.at l
  have hchk' := hchk
  simp only [checkNode, Bool.and_eq_true] at hchk'
  obtain ⟨⟨⟨⟨_, _⟩, hmodOk⟩, _⟩, _⟩ := hchk'
  have hconf_orig := hconf
  have hold_orig := hold
  obtain ⟨Priv, hbd, _, hof, hoa, _, _⟩ := hconf
  obtain ⟨hold_pub, hff⟩ := hold
  refine ⟨?_, checkNode_sound_oldPublic_extra_gen hchk
    (fun i hi => (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1)
    (fun hi => inertTy_sound hi (he'.2 0 c.type rfl))
    (fun _ _ y _ _ hylt hyinert => by
      have hget : c.context[y]? = some (c.context.getD y []) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hylt]; rfl
      exact inertTy_sound hyinert (he.2 y _ hget))
    hρ_ok hm₀ hroles hconf_orig hold_orig hval hsteps
    (fun hcc hcl => by
      unfold oldPublicCallNormal at hcc
      cases hd : deriv with
      | none => rw [hd] at hcc; cases hcc
      | some d =>
        rw [hd] at hcc
        simp only [Bool.and_eq_true] at hcc
        obtain ⟨⟨hdc, hops⟩, hfc⟩ := hcc
        cases heff : ExpressionEffects.selectedEffect d with
        | none => rw [heff] at hfc; cases hfc
        | some eff =>
          rw [heff] at hfc
          simp only [derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
          obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
          have hsafe : SafePost (excOf G) (meaning G (claim d).type)
              (eff.callPost (isConfined s.W) (ExpressionEffects.receiverOf (instantiate 0 ρ (claim d).term))
                (ExpressionEffects.actualsOf (instantiate 0 ρ (claim d).term)) s.h) s.n s.W s.h
              (instantiate 0 ρ (claim d).term) := by
            rcases Bool.or_eq_true_iff.mp htree with htree | hreq
            · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
                (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
            · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
              rw [heff] at heff'; cases heff'
              exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
          rw [hterm] at hsafe
          have hcp := GraphCode.returnsPost_of_safePost hsafe k s'.h v hkn hsteps hval
          have hpf := PromiseCalls.callerFrame_post (CallEffects.Effect.callPost_within hcp)
          refine hcl.of_keep_below fun m hm => ?_
          have hlt : m < s.h.length := Nat.lt_of_lt_of_le hm hm₀
          obtain ⟨u, hu⟩ : ∃ u, s.h[m]? = some u := ⟨s.h[m], List.getElem?_eq_getElem hlt⟩
          obtain ⟨u', hu', hch⟩ := hpf.2 m u hu
          rcases hch with rfl | ⟨⟨r', ch'⟩, hmem', hrm', hch'⟩
          · rw [hu', hu]
          · have h1 := List.all_eq_true.mp hfc (r', ch') hmem'
            simp only [Bool.or_eq_true, beq_iff_eq] at h1
            rcases h1 with rfl | hlr
            · simp only [Change.Holds] at hch'; rw [hu', hch', hu]
            · exact absurd hm (Nat.not_lt.mpr (localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm')))
    (fun sp hms _ => (modCallSpec_sound hms hcodes hsums he hkS hval href hsteps hkn).2)
    hextra
    (fun hra hpub => by
      simp only [callRetAliasPub, Bool.and_eq_true] at hra
      cases hslot : callRetAliasSlot G images codes sums c node stepK deriv with
      | none => rw [hslot] at hra; cases hra.2
      | some a =>
        rw [hslot] at hra
        have hv_eq := callRetAliasSlot_sound hslot hcodes hsums he hkS hval href hsteps hkn
        rw [hv_eq]
        exact hpub a (List.contains_iff_mem.mp hra.2))⟩
  intro sp hmem hne
  obtain ⟨hcl, hpub⟩ := hold_pub hne
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hmodOk
  rcases hmodOk with hno | ⟨_, hall⟩
  · have hany : conf.modOutsideNodes.any (·.1 == l) = true :=
      List.any_eq_true.mpr ⟨(l, sp), hmem, beq_self_eq_true l⟩
    rw [hany] at hno; cases hno
  · have hms : modCallSpec G images codes sums c node stepK deriv = some sp := by
      have h1 := List.all_eq_true.mp hall (l, sp) hmem
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h1
      exact h1.resolve_left (fun h => h rfl)
    obtain ⟨hwf, hsp⟩ := modCallSpec_sound hms hcodes hsums he hkS hval href hsteps hkn
    intro T hT
    exact specKeepsFootprint_supported_gen hwf hT hsp hkS s.ok hρ_ok
      (fun x r loc hpx hr _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        exact ModuleOwnership.oldPublic_not_isConfined hroles
          (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm))
      (fun x acc loc hpx _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        exact ModuleOwnership.oldPublic_not_isConfined hroles
          (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm))
      (fun x r r' loc hpx hr hlr _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        have hlt0 := (ModuleOwnership.oldPublic_region_mem hcl (hpub x hx) r hr hm).1
        cases hrm' : r'.mem ρ s.h loc with
        | false => rfl
        | true =>
          have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
          exact absurd hlt0 (Nat.not_lt.mpr hge))
      (fun x acc r' loc hpx hlr _ hm => by
        have hx : x ∈ pre.publicSlots := List.contains_iff_mem.mp hpx
        have hlt0 := (ModuleOwnership.oldPublic_reachMem hcl (hpub x hx) hm).1
        cases hrm' : r'.mem ρ s.h loc with
        | false => rfl
        | true =>
          have hge := localRegion_mem_ge (fun l' hp => (hbd l' hp).1) hof hoa hff hlr hrm'
          exact absurd hlt0 (Nat.not_lt.mpr hge))

theorem checkNode_sound_oldPublic {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι}
    {stepK : HeapKnowledge.Knowledge} {deriv : Option (ProgramCertificates.Evidence ι)}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    {s s' : TolerantFrames.IndexedHeap} {k : Nat} {v : Val}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (he' : EnvOk G (c.type :: c.context) (push v ρ) s'.n s'.W)
    (hρ_ok : ∀ i, RefsOk s.W (ρ i)) (hρ'_ok : ∀ i, RefsOk s'.W (ρ i))
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hm₀ : h₀.length ≤ s.h.length)
    (hroles : ∀ m, m < h₀.length → roleAt s.W m = roleAt W₀ m)
    (hconf : ConfinedAt conf (fun lbl => ((claims[lbl]?).map (·.context.length)).getD 0) l ρ h₀.length s.h)
    (hold : OldPublicAt conf l ρ W₀ h₀ s.h)
    (hval : isVal v = true)
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) s'.h v) (hkn : k < s.n) :
    (∀ sp, (l, sp) ∈ conf.modOutsideNodes → (conf.at l).publicSlots ≠ [] →
      (FrameSpec.modSpec sp (conf.at l).publicSlots (conf.at l).owned (conf.at l).ownedArr (conf.at l).freshFields).SupportedIn
        stepK ρ s.h s'.h) ∧
    ∀ t pushed, (t, pushed) ∈ normalExits node →
      OldPublicAt conf t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) W₀ h₀ s'.h :=
  checkNode_sound_oldPublic_extra hchk hcodes hsums he he' hρ_ok hρ'_ok hkS hm₀ hroles hconf hold hval href hsteps hkn
    (fun _ h => by cases h)

/-- Handler target has empty `publicSlots` and `freshFields`, so `OldPublicAt` holds vacuously. -/
theorem checkNode_sound_oldPublic_handler {k₀ : Nat} {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {claims : List (PointClaim ι)}
    {conf : Table} {l : Nat} {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)} {extraSpec : Option CallEffects.EffectSpec}
    {extraConf : Bool}
    {t : Target} {ρ : Env} {W₀ : WorldT k₀} {h₀ h : Heap}
    (hchk : checkNode G images codes sums claims conf l node c stepK deriv extraSpec extraConf = true)
    (hh : node.handler = some t) :
    OldPublicAt conf t.label ρ W₀ h₀ h := by
  simp only [checkNode, hh, Bool.and_eq_true, List.isEmpty_iff] at hchk
  exact oldPublicAt_empty hchk.2.1.2 hchk.2.2

end Check

/-! ## Untrusted confinement proposer -/

section Propose
variable {ι : Type} [DecidableEq ι]

def listInter (a b : List Nat) : List Nat :=
  a.filter b.contains

def listUnion (a b : List Nat) : List Nat :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

def mapOut (post : NodeConf) (srcWidth : Nat) (pushed : Bool) (mapping : Mapping) (dstWidth : Nat) : NodeConf :=
  let idx := fun i => if pushed then i else i + 1
  let slots := List.range dstWidth
  { owned := slots.filter fun j => post.owned.contains (idx (slot mapping j))
    ownedArr := slots.filter fun j => post.ownedArr.contains (idx (slot mapping j))
    ownedSpines := slots.filter fun j => post.ownedSpines.contains (idx (slot mapping j))
    holders := slots.filter fun j =>
      let src := idx (slot mapping j)
      src >= srcWidth + 1 || post.holders.contains src
    publicSlots := slots.filter fun j => post.publicSlots.contains (idx (slot mapping j))
    freshFields := slots.filter fun j => post.freshFields.contains (idx (slot mapping j)) }

def mergeConf (a b : NodeConf) : NodeConf :=
  { owned := listInter a.owned b.owned
    ownedArr := listInter a.ownedArr b.ownedArr
    ownedSpines := listInter a.ownedSpines b.ownedSpines
    holders := listUnion a.holders b.holders
    publicSlots := listInter a.publicSlots b.publicSlots
    freshFields := listInter a.freshFields b.freshFields }

/-- Untrusted heuristic for whether a call at `node.expression` is likely to
have a confined normal frame, read from the callee's signature type in `c.context`. -/
def callLikelyConfined (G : NormalGraph ι) (c : PointClaim ι) (node : Node) (pre : NodeConf) : Bool :=
  match node.expression with
  | .invoke (.var fi) _ _ =>
      match c.context[fi]? with
      | some F =>
          (expand G F).any fun cl => match cl with
            | .arrs arrs rest =>
                arrs.any (fun a => frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame a.effect node.expression)) ||
                rest.any (fun a => frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame a.effect node.expression))
            | .callable _ _ arrs rest _ =>
                arrs.any (fun a => frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame a.effect node.expression)) ||
                rest.any (fun a => frameConfined pre.owned pre.ownedArr (PromiseCalls.callerFrame a.effect node.expression))
            | _ => false
      | none => false
  | _ => false

/-- Untrusted heuristic for a call's closed `EffectSpec` mentioning `.modState`,
read from the callee's signature type in `c.context`. -/
def callLikelyModSpec (G : NormalGraph ι) (c : PointClaim ι) (node : Node) : Option CallEffects.EffectSpec :=
  let hasMod : CallEffects.Effect → Bool := fun eff =>
    match eff.spec with
    | some sp => sp.entries.any fun e => e.1 == .modState
    | none => false
  let pickArr := fun (a : CallEffects.Arrow (Ty ι)) =>
    if hasMod a.effect then PromiseCalls.callerSpec a.effect node.expression else none
  let pickRest := fun (a : CallEffects.RestArrow (Ty ι)) =>
    if hasMod a.effect then PromiseCalls.callerSpec a.effect node.expression else none
  match node.expression with
  | .invoke (.var fi) _ _ =>
      match c.context[fi]? with
      | some F =>
          (expand G F).findSome? fun cl => match cl with
            | .arrs arrs rest => arrs.findSome? pickArr <|> rest.findSome? pickRest
            | .callable _ _ arrs rest _ => arrs.findSome? pickArr <|> rest.findSome? pickRest
            | _ => none
      | none => none
  | _ => none

/-- Untrusted heuristic for whether a call at `node.expression` is likely to
have a normal frame keeping every `OldPublic` location unchanged, returning that
frame (as an `EffectSpec` via `ofFootprint`) when present. -/
def callLikelyOldPublicSpec (G : NormalGraph ι) (c : PointClaim ι) (node : Node) (pre : NodeConf) :
    Option CallEffects.EffectSpec :=
  let pick := fun (eff : CallEffects.Effect) =>
    if eff.spec.isNone then
      let fr := PromiseCalls.callerFrame eff node.expression
      if frameKeepsOldPublic pre.owned pre.ownedArr pre.freshFields fr then
        some (CallEffects.EffectSpec.ofFootprint fr)
      else none
    else none
  match node.expression with
  | .invoke (.var fi) _ _ =>
      match c.context[fi]? with
      | some F =>
          (expand G F).findSome? fun cl => match cl with
            | .arrs arrs rest =>
                arrs.findSome? (fun a => pick a.effect) <|> rest.findSome? (fun a => pick a.effect)
            | .callable _ _ arrs rest _ =>
                arrs.findSome? (fun a => pick a.effect) <|> rest.findSome? (fun a => pick a.effect)
            | _ => none
      | none => none
  | _ => none

def callLikelyOldPublic (G : NormalGraph ι) (c : PointClaim ι) (node : Node) (pre : NodeConf) : Bool :=
  (callLikelyOldPublicSpec G c node pre).isSome

/-- Untrusted proposer mirror of `callRetAliasSlot`: inspects arrows of `c.context[fi]?`
for a return-alias postcondition (`PromiseCalls.sameLinks`). -/
def callLikelyRetAliasSlot (G : NormalGraph ι) (c : PointClaim ι) (node : Node) : Option Nat :=
  match node.expression with
  | .invoke (.var fi) _ _ =>
      match c.context[fi]? with
      | some F =>
          let pick (eff : CallEffects.Effect) : Option Nat :=
            (PromiseCalls.sameLinks eff node.expression).findSome? fun lk =>
              if lk.value > 0 && lk.value - 1 < c.context.length then some (lk.value - 1) else none
          (expand G F).findSome? fun cl => match cl with
            | .arrs arrs rest =>
                arrs.findSome? (fun a => pick a.effect) <|> rest.findSome? (fun a => pick a.effect)
            | .callable _ _ arrs rest _ =>
                arrs.findSome? (fun a => pick a.effect) <|> rest.findSome? (fun a => pick a.effect)
            | _ => none
      | none => none
  | _ => none

/-- Untrusted per-node post-state mirror of `nodePostN` for fixed-point proposal. -/
def proposePostN (G : NormalGraph ι) (node : Node) (c : PointClaim ι)
    (pre : NodeConf) (allocIntoPriv : Bool)
    (extraSpec : Option CallEffects.EffectSpec := none) (extraConf : Bool := false) : NodeConf × Bool :=
  let width := c.context.length
  let isInert := inertTy G c.type
  let isConfCall := callLikelyConfined G c node pre ||
    (extraConf && extraSpec.any (specConfined pre.owned pre.ownedArr))
  let isOldPubCall := callLikelyOldPublic G c node pre
  let mSpec := (callLikelyModSpec G c node).orElse fun _ => extraSpec
  let isRetAliasPub := isOldPubCall &&
    match callLikelyRetAliasSlot G c node with
    | some a => pre.publicSlots.contains a
    | none => false
  let pub := publicPostNCore width node.expression isInert isOldPubCall mSpec
    (fun y => inertTy G (c.context.getD y [])) pre isRetAliasPub
  let sh := pre.shift
  let unreach := freeSlotsNotIn width 0 pre.holders node.expression
  let (base, esc) :=
    if Purity.inspectTerm node.expression && checkScope width node.expression then
      if isFreshArrObjTerm width pre.ownedSpines node.expression then
        if allocIntoPriv then
          ({ sh with owned := 0 :: sh.owned, ownedArr := 0 :: sh.ownedArr, holders := 0 :: sh.holders }, false)
        else if unreach then (sh, false)
        else ({}, true)
      else if isFreshObjectTerm node.expression then
        if allocIntoPriv then
          ({ sh with owned := 0 :: sh.owned, holders := 0 :: sh.holders }, false)
        else if unreach then (sh, false)
        else ({}, true)
      else if node.expression matches .arrLit _ then
        if allocIntoPriv then
          ({ sh with ownedSpines := 0 :: sh.ownedSpines, holders := 0 :: sh.holders }, false)
        else if unreach then (sh, false)
        else ({}, true)
      else if unreach then (sh, false)
      else if isInert then (sh, false)
      else match node.expression with
        | .var i =>
            if i < width then
              ({ owned := if pre.owned.contains i then 0 :: sh.owned else sh.owned
                 ownedArr := if pre.ownedArr.contains i then 0 :: sh.ownedArr else sh.ownedArr
                 ownedSpines := if pre.ownedSpines.contains i then 0 :: sh.ownedSpines else sh.ownedSpines
                 holders := if pre.holders.contains i then 0 :: sh.holders else sh.holders }, false)
            else ({}, true)
        | _ => ({ sh with holders := 0 :: sh.holders }, false)
    else if unreach then
      (sh, false)
    else if isConfArrElemWrite width pre node.expression then
      (sh, false)
    else
      match node.expression with
      | .writeAt f (.var x) (.var y) =>
          if f != arraySpineKey && x < width && y < width &&
              (!pre.holders.contains y || pre.owned.contains x) then
            (sh, false)
          else ({}, !(pre.owned.isEmpty && pre.ownedArr.isEmpty && pre.ownedSpines.isEmpty))
      | _ =>
          if isConfCall then
            (if isInert then sh else { sh with holders := 0 :: sh.holders }, false)
          else ({}, !(pre.owned.isEmpty && pre.ownedArr.isEmpty && pre.ownedSpines.isEmpty))
  ({ base with publicSlots := pub, freshFields := freshFieldsPostN width node.expression pre }, esc)

/-- Run one fixed-point pass for a chosen `allocPriv` set; returns the converged
node table and whether any non-empty confined set escaped. Rounds visit the
reached nodes in label order; a node is recomputed only when its entry
changed since its last visit (`dirty`), since its post-state, its escape and
the merges it makes are functions of that entry and merging the same out
again changes nothing. The escape is that of every reached node at its final
entry (`esc`). The program and claims are read as arrays. -/
def runFixedPoint (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (allocPriv : List Nat) (startPublic : List Nat := [])
    (extraCallSpec : Nat → Option CallEffects.EffectSpec := fun _ => none)
    (extraConf : Bool := false) : Array NodeConf × Bool := Id.run do
  let nodes := P.toArray
  let cls := claims.toArray
  let n := nodes.size
  let widthAt := fun (l : Nat) => ((cls[l]?).map (·.context.length)).getD 0
  let mut reached := Array.replicate n false
  let mut dirty := Array.replicate n false
  let mut esc := Array.replicate n false
  let mut tbl : Array NodeConf := Array.replicate n {}
  if start < n then
    reached := reached.set! start true
    dirty := dirty.set! start true
    tbl := tbl.set! start { publicSlots := startPublic }
  let mut changed := true
  let mut iter := 0
  let maxIter := n * 4 + 16
  while changed && iter < maxIter do
    changed := false
    iter := iter + 1
    for l in List.range n do
      if reached[l]! && dirty[l]! then
        dirty := dirty.set! l false
        let some node := nodes[l]? | continue
        let c : PointClaim ι := (cls[l]?).getD ⟨[], []⟩
        let pre := tbl.getD l {}
        let (postN, e) := proposePostN G node c pre (allocPriv.contains l) (extraCallSpec l) extraConf
        esc := esc.set! l e
        for (t, pushed) in normalExits node do
          if t.label < n then
            let out := mapOut postN c.context.length pushed t.mapping (widthAt t.label)
            if !reached[t.label]! then
              reached := reached.set! t.label true
              tbl := tbl.set! t.label out
              dirty := dirty.set! t.label true
              changed := true
            else
              let merged := mergeConf (tbl.getD t.label {}) out
              if merged != tbl.getD t.label {} then
                tbl := tbl.set! t.label merged
                dirty := dirty.set! t.label true
                changed := true
        if let some t := node.handler then
          if t.label < n then
            let emptyH : NodeConf := { holders := (tbl.getD t.label {}).holders }
            if !reached[t.label]! then
              reached := reached.set! t.label true
              tbl := tbl.set! t.label {}
              dirty := dirty.set! t.label true
              changed := true
            else
              let merged := mergeConf (tbl.getD t.label {}) emptyH
              if merged != tbl.getD t.label {} then
                tbl := tbl.set! t.label merged
                dirty := dirty.set! t.label true
                changed := true
  let escaped := (List.range n).any fun l => reached[l]! && esc[l]!
  return (tbl, escaped)

/-- **Untrusted confinement proposer**: finds locally allocated objects/arrays
that never escape and marks unreachable writing calls as framed, and when
`publicEntry = some mh` is active, also tracks entry-old public slots across
`@state` calls (`modOutsideNodes`). Returns an empty table (`framed = []`) when
no node benefits from framing, keeping zero overhead for ordinary functions. -/
def propose (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι)) (start : Nat)
    (publicEntry : Option (List Nat) := none)
    (extraCallSpec : Nat → Option CallEffects.EffectSpec := fun _ => none)
    (forcePublic : Bool := false) (extraConf : Bool := false) : Table := Id.run do
  let nodes := P.toArray
  let cls := claims.toArray
  let n := nodes.size
  let hasCall := P.any fun node => match node.expression with
    | .invoke .. | .construct .. => true
    | _ => false
  if !hasCall && !forcePublic then return ⟨#[], [], [], [], none, []⟩
  let hasModCall := publicEntry.isSome && (forcePublic || (List.range n).any fun l =>
    match nodes[l]?, cls[l]? with
    | some node, some c => (callLikelyModSpec G c node).isSome
    | _, _ => false)
  let mut allocs : List Nat := []
  for l in List.range n do
    let some nd := nodes[l]? | continue
    let e := nd.expression
    if Purity.inspectTerm e then
      if isFreshObjectTerm e || (e matches .arrLit _) ||
          (match e with
           | .makeAt .absent [k1, k2] [.var _, .var _] => k1 == arraySpineKey && k2 == CallArguments.protoField
           | .letE (.arrLit _) (.makeAt .absent [k1, k2] [.var 0, .var pi]) =>
               k1 == arraySpineKey && k2 == CallArguments.protoField && 0 < pi
           | _ => false) then
        allocs := allocs ++ [l]
  if allocs.isEmpty && !hasModCall && !forcePublic then return ⟨#[], [], [], [], none, []⟩
  let startWidth := ((cls[start]?).map (·.context.length)).getD 0
  let startPub : List Nat :=
    if hasModCall then
      match publicEntry with
      | some mh => (List.range startWidth).filter (!mh.contains ·)
      | none => []
    else []
  let collect := fun (t : Array NodeConf) => Id.run do
    let mut fr : List Nat := []
    let mut out : List (Nat × Nat) := []
    let mut modOut : List (Nat × CallEffects.EffectSpec) := []
    for l in List.range n do
      let some node := nodes[l]? | continue
      let nc := t.getD l {}
      let c := (cls[l]?).getD ⟨[], []⟩
      let width := c.context.length
      if !Purity.inspectTerm node.expression then
        if !(nc.owned.isEmpty && nc.ownedArr.isEmpty) then
          if freeSlotsNotIn width 0 nc.holders node.expression then
            fr := fr ++ [l]
          else if callLikelyConfined G c node nc ||
              isConfArrElemWrite width nc node.expression then
            out := out ++ [(l, width)]
        if hasModCall && !nc.publicSlots.isEmpty then
          if let some sp := callLikelyModSpec G c node <|> callLikelyOldPublicSpec G c node nc then
            modOut := modOut ++ [(l, sp)]
    return (fr, out, modOut)
  let (tbl0, esc0) := runFixedPoint G P claims start allocs startPub extraCallSpec extraConf
  let mut chosen := allocs
  let mut tbl := tbl0
  if esc0 && allocs.length ≤ 16 then
    chosen := []
    for a in allocs do
      let tryList := chosen ++ [a]
      let (t', e') := runFixedPoint G P claims start tryList startPub extraCallSpec extraConf
      if !e' then
        chosen := tryList
        tbl := t'
    if chosen.isEmpty then
      chosen := allocs
      tbl := tbl0
    else
      let (tBase, _) := runFixedPoint G P claims start chosen startPub extraCallSpec extraConf
      tbl := tBase
      let (baseF, baseO, _) := collect tbl
      let mut bestO := baseO.length
      let mut bestF := baseF.length
      for a in allocs do
        if !chosen.contains a then
          let tryList := chosen ++ [a]
          let (t', _) := runFixedPoint G P claims start tryList startPub extraCallSpec extraConf
          let (f', o', _) := collect t'
          if o'.length > bestO || (o'.length == bestO && f'.length > bestF) ||
              (forcePublic && o'.length ≥ bestO && f'.length ≥ bestF) then
            chosen := tryList
            tbl := t'
            bestO := o'.length
            bestF := f'.length
  let (framed, outside, modOutside) := collect tbl
  if framed.isEmpty && outside.isEmpty && modOutside.isEmpty && !forcePublic then
    return ⟨#[], [], [], [], none, []⟩
  let mhOpt := if modOutside.isEmpty && !forcePublic then none else publicEntry
  let tblFinal := if mhOpt.isNone && !forcePublic then tbl.map (fun nc => { nc with publicSlots := [], freshFields := [] }) else tbl
  return ⟨tblFinal, framed, chosen, outside, mhOpt, modOutside⟩

end Propose

end Verification.LocalConfinement
