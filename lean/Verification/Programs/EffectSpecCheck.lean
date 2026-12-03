module

public import Verification.Programs.ArgumentRegionCertificates
public import Verification.Programs.LocalConfinement

@[expose] public section

/-! # Checked closed `EffectSpec` and `FreshRegionAt` verification

An untrusted per-node table (`Table`) assigns each graph label `l` five slot
lists (`SpecNode`) over its claim context `0 .. width - 1`:
- `links`: `(j, x, q)` stating `readPath initial (entry x) q = some (ρ j)`;
- `freshSpines`: slots `j` holding a fresh `.arr` spine whose cells are all at
  or above `initial.length`;
- `freshArr`: slots `j` holding a fresh plain array region
  (`FreshRegionAt initial.length h (ρ j)`);
- `orFresh`: `(j, x, q)` stating `OrFreshPath initial h (entry x) q (ρ j)`;
- `orFreshCell`: `(j, x, q)` stating `ρ j` is a fresh local cell object
  (`FreshObjectAt initial.length (ρ j)`) whose `"value"` slot holds a value
  satisfying `OrFreshPath initial h (entry x) q`.

`checkNode` checks each visited node's step effect against the goal
`EffectSpec` (and optional `FreshRegionAt` return obligation) using proved
step effects (`Purity.inspectTerm`, `ExpressionEffects.fieldWriteStep`,
`ExpressionEffects.denseWriteSlot`, `ExpressionEffects.elemWriteStep`,
`ExpressionEffects.selectedEffect`), `Footprints.rebase`, and cross-world role
disjointness (`disjointBaseCross`). `checkNode_sound_normal` and
`checkNode_sound_handler` prove `SpecAt` preservation on normal and
exceptional exits, discharging `EffectSpec.Holds` and `FreshRegionAt` on
returns. -/
namespace Verification.EffectSpecCheck

open Verification Footprints CallEffects HeapObservations ControlFlow PointClaims
open ProgramTyping PositiveGraphs PositiveRules PositiveCertificates ProgramCertificates
open CertificateProducer GraphCode ArgumentRegionGraph ArgumentRegionFresh
open LocalConfinement

/-! ## Untrusted table and goal -/

/-- Per-node entry-relative provenance and fresh-array facts over slots
`0 .. width - 1`. -/
structure SpecNode where
  links : List (Nat × Nat × List String) := []
  freshSpines : List Nat := []
  freshArr : List Nat := []
  orFresh : List (Nat × Nat × List String) := []
  orFreshCell : List (Nat × Nat × List String) := []
  deriving DecidableEq, Repr, Inhabited

/-- Untrusted per-label table for checking a closed `EffectSpec` (and optional
`FreshRegionAt` return). -/
structure Table where
  nodes : Array SpecNode
  deriving DecidableEq, Repr

def Table.at (t : Table) (l : Nat) : SpecNode :=
  t.nodes.getD l {}

/-- A closed effect-spec check goal for `SinglePass.run`. -/
structure Goal where
  spec : CallEffects.EffectSpec
  onThrow : Bool := false
  freshRegion : Bool := false
  table : Table
  deriving DecidableEq, Repr

/-! ## Local helpers -/

private theorem change_le_trans_local {a b c : Change} (h1 : a.le b = true) (h2 : b.le c = true) :
    a.le c = true := by
  simp only [Change.le, decide_eq_true_eq] at h1 h2 ⊢; omega

private theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {fs : List (α × β)} {k : α} {v : β}, fs.lookup k = some v → (k, v) ∈ fs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true => rw [hk] at h; cases h; simp [eq_of_beq hk]
    | false => rw [hk] at h; exact .tail _ (mem_of_lookup_some h)

private theorem readPath_refsOk_local {n₀ : Nat} {W₀ : WorldT n₀} {h : Heap}
    (hh : HeapOk n₀ W₀ h) : ∀ {v : Tm} {q : List String} {u : Tm},
    RefsOk W₀ v → HeapKnowledge.readPath h v q = some u → RefsOk W₀ u
  | v, [], u, hv, hr => by
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; exact hr ▸ hv
  | v, f :: q, u, hv, hr => by
    cases v with
    | objAt fs cd oid =>
      simp only [HeapKnowledge.readPath] at hr
      cases hlk : fs.lookup (.str f) with
      | none => rw [hlk] at hr; cases hr
      | some l =>
        rw [hlk] at hr; dsimp only at hr
        cases hl : h[l]? with
        | none => rw [hl] at hr; cases hr
        | some w =>
          rw [hl] at hr; dsimp only at hr
          have hsr : SlotRole (.str f) (roleAt W₀ l) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
          cases hr0 : roleAt W₀ l with
          | none => rw [hr0] at hsr; cases hsr
          | some r0 =>
            obtain ⟨w', hw', -, hwr⟩ := hh.2 l r0 hr0
            rw [hl] at hw'; cases hw'
            exact readPath_refsOk_local hh hwr hr
    | _ => simp [HeapKnowledge.readPath] at hr

private theorem steps_letE_split_local {k : Nat} {h h' : Heap} {a b v : Tm}
    (hv : isVal v = true) (hst : Steps k h (.letE a b) h' v) :
    ∃ k₁ k₂ h₁ u, isVal u = true ∧ Steps k₁ h a h₁ u ∧ Steps k₂ h₁ (subst 0 u b) h' v := by
  induction k generalizing h a with
  | zero => cases hst; simp [isVal] at hv
  | succ k ih =>
    cases hst with
    | next hs hrest =>
      cases hs with
      | letC hs1 =>
        obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := ih hrest
        exact ⟨k₁ + 1, k₂, h₁, u, hu, .next hs1 h1, h2⟩
      | letV hua => exact ⟨0, k, h, a, hua, .refl, hrest⟩

/-! ## Role preservation and cross-world disjointness -/

/-- World `W` preserves every location role established by entry world `W₀`. -/
def RolesPreserved {n₀ n : Nat} (W₀ : WorldT n₀) (W : WorldT n) : Prop :=
  ∀ l role, roleAt W₀ l = some role → roleAt W l = some role

/-- Whether a concrete step-heap region `r` is provably disjoint from an
entry-heap `EffectRegion` `R` using only role invariants (which `RolesPreserved`
transports from `W₀` to `W`). -/
def disjointBaseCross (r : Region) : EffectRegion → Bool
  | .base b => (r.bound.inter b.bound).isEmpty || r.keysApart b
  | .reach x acc => (EffectRegion.reach x acc).disjointBase r

theorem disjointBaseCross_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {entry σ : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    {r : Region} {R : EffectRegion} (hwf : R.wf = true)
    (hd : disjointBaseCross r R = true) {l : Nat}
    (hlt₀ : l < initial.length) (hlt : l < h.length)
    (hr : r.mem σ h l = true) (hR : R.mem entry initial l = true) : False := by
  cases R with
  | base b =>
    simp only [disjointBaseCross, Bool.or_eq_true] at hd
    rcases hd with hbd | hkd
    · obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
      obtain ⟨role₀, hrole₀, hk2⟩ := Region.bound_sound hok₀ hρ₀ b hlt₀ hR
      have hrole' := hroles l role₀ hrole₀
      rw [hrole'] at hrole; cases hrole
      have := KindSet.inter_isEmpty hbd hk1
      rw [hk2] at this; cases this
    · unfold Region.keysApart at hkd
      split at hkd
      · rename_i a c ha hc
        obtain ⟨role, hrole, hk1⟩ := Region.key_sound hok hσ r ha hr
        obtain ⟨role₀, hrole₀, hk2⟩ := Region.key_sound hok₀ hρ₀ b hc hR
        have hrole' := hroles l role₀ hrole₀
        rw [hrole'] at hrole; cases hrole
        rw [hk1] at hk2; cases hk2
        simp at hkd
      · cases hkd
  | reach x acc =>
    obtain ⟨-, role₀, hrole₀, hk₀, hkey₀⟩ := reachMem_role hok₀ hρ₀ hwf hR
    have hroleW : roleAt W l = some role₀ := hroles l role₀ hrole₀
    simp only [disjointBaseCross, EffectRegion.disjointBase, regionDisjointReach, Bool.or_eq_true] at hd
    rcases hd with hbd | hkd
    · obtain ⟨role, hrole, hk1⟩ := Region.bound_sound hok hσ r hlt hr
      rw [hroleW] at hrole; cases hrole
      have := KindSet.inter_isEmpty hbd hk1
      rw [hk₀] at this; cases this
    · cases hk : r.key? with
      | none => rw [hk] at hkd; cases hkd
      | some a =>
        rw [hk] at hkd
        obtain ⟨role, hrole, hrk⟩ := Region.key_sound hok hσ r hk hr
        rw [hroleW] at hrole; cases hrole
        obtain ⟨f₁, hf₁, hfeq⟩ := hkey₀ a hrk
        subst hfeq
        simp only [Bool.not_eq_true'] at hkd
        have hc : (AccPath.allKeys acc).contains f₁ = true := List.contains_iff_mem.mpr hf₁
        rw [hc] at hkd; cases hkd

/-! ## Checking a step's footprint against `EffectSpec` -/

/-- Collapse empty-path regions (`path x [] k`, `pathFields x []`, `pathCells x []`)
to their direct equivalents so `EffectRegion.sub` matches rebased regions against
direct spec entries regardless of which form each side uses. -/
def normalizeRegion : Region → Region
  | .path x [] k => .field x k
  | .pathFields x [] => .fields x
  | .pathCells x [] => .cells x
  | r => r

def normalizeEffectRegion : EffectRegion → EffectRegion
  | .base r => .base (normalizeRegion r)
  | r => r

private theorem normalizeRegion_mem (ρ : Env) (h : Heap) (r : Region) (l : Nat) :
    (normalizeRegion r).mem ρ h l = r.mem ρ h l := by
  cases r with
  | path x p k => cases p <;> simp [normalizeRegion, Region.mem, HeapKnowledge.readPath]
  | pathFields x p => cases p <;> simp [normalizeRegion, Region.mem, HeapKnowledge.readPath]
  | pathCells x p => cases p <;> simp [normalizeRegion, Region.mem, HeapKnowledge.readPath]
  | _ => rfl

private theorem normalizeEffectRegion_mem (ρ : Env) (h : Heap) (R : EffectRegion) (l : Nat) :
    (normalizeEffectRegion R).mem ρ h l = R.mem ρ h l := by
  cases R with
  | base r => exact normalizeRegion_mem ρ h r l
  | reach _ _ => rfl

/-- Whether an entry-heap region `r` at change `δ` is permitted by `spec`. -/
def entryRegionFitsSpec (spec : CallEffects.EffectSpec) (r : Region) (δ : Change) : Bool :=
  δ == .keep ||
  spec.entries.any (fun e => δ.le e.2 && EffectRegion.sub (.base (normalizeRegion r)) (normalizeEffectRegion e.1)) ||
  (δ.le spec.dflt && spec.entries.all fun e => δ.le e.2 || e.1.disjointBase r)

theorem entryRegionFitsSpec_sound {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {spec : CallEffects.EffectSpec} (hwf : spec.wf = true)
    {r : Region} {δ : Change} (hfit : entryRegionFitsSpec spec r δ = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : r.mem entry initial l = true) :
    δ.le (spec.bnd entry initial l) = true := by
  simp only [entryRegionFitsSpec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.any_eq_true] at hfit
  rcases hfit with (rfl | ⟨e₀, he₀, hle₀, hsub₀⟩) | ⟨hdflt, hall⟩
  · cases spec.bnd entry initial l <;> rfl
  · have hmn : (EffectRegion.base (normalizeRegion r)).mem entry initial l = true := by
      simpa [EffectRegion.mem, normalizeRegion_mem] using hm
    have hme₀ : e₀.1.mem entry initial l = true := by
      rw [← normalizeEffectRegion_mem]
      exact EffectRegion.sub_sound (intrinsicClasses_ok hok₀ hρ₀) hsub₀ hlt₀ hmn
    have hmem_c : e₀.2 ∈ spec.cov entry initial l :=
      List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, hme₀⟩, rfl⟩
    unfold EffectSpec.bnd
    cases hc : spec.cov entry initial l with
    | nil => rw [hc] at hmem_c; cases hmem_c
    | cons x xs =>
      rw [hc] at hmem_c
      exact change_le_trans_local hle₀ (maxChanges_ge_mem hmem_c)
  · have hcov : ∀ c ∈ spec.cov entry initial l, δ.le c = true := by
      intro c hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := List.all_eq_true.mp hall (R, c) he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · have hwfE : R.wf = true := List.all_eq_true.mp hwf (R, c) he
        exact False.elim (EffectRegion.disjointBase_sound hok₀ hρ₀ hρ₀ hwfE hdisj hlt₀ hm hme)
    unfold EffectSpec.bnd
    cases hc : spec.cov entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hx : δ.le x = true := hcov x (by rw [hc]; exact .head _)
      exact change_le_trans_local hx (maxChanges_ge_mem (cs := x :: xs) (.head _))

/-- Whether a step-heap region `r` at change `δ` fits inside `spec`, either by
cross-world role disjointness against `spec.dflt` or by rebasing `r` via `ev`
into entry-heap regions covered by `spec`. -/
def stepRegionFitsSpec (spec : CallEffects.EffectSpec) (ev : RebaseEvidence)
    (r : Region) (δ : Change) : Bool :=
  δ == .keep ||
  (δ.le spec.dflt && spec.entries.all fun e => δ.le e.2 || disjointBaseCross r e.1) ||
  (rebase ev r).all fun r' => entryRegionFitsSpec spec r' δ

def stepFrameFitsSpec (spec : CallEffects.EffectSpec) (ev : RebaseEvidence) (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => stepRegionFitsSpec spec ev r δ

/-- **Soundness of `stepFrameFitsSpec`**: if `spec.Holds entry initial h` and a
step satisfies `Post Φ σ h h'` with valid rebasing evidence `ev` and preserved
roles `RolesPreserved W₀ W`, then `spec.Holds entry initial h'`. -/
theorem stepFrameFitsSpec_sound {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h h' : Heap} {entry σ : Env} {spec : CallEffects.EffectSpec}
    {ev : RebaseEvidence} {Φ : Footprint}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hroles : RolesPreserved W₀ W)
    (hwf : spec.wf = true)
    (hprior : spec.Holds entry initial h)
    (hstep : Post Φ σ h h')
    (hreb : RebaseOk ev σ entry initial h)
    (hfit : stepFrameFitsSpec spec ev Φ = true) :
    spec.Holds entry initial h' := by
  refine EffectSpec.compose_step hprior hstep fun ⟨r, δ⟩ hmem l hlt₀ hrm => ?_
  have hlt : l < h.length := Nat.lt_of_lt_of_le hlt₀ hprior.1
  obtain ⟨v, hv⟩ : ∃ v, initial[l]? = some v := ⟨initial[l]'hlt₀, List.getElem?_eq_getElem hlt₀⟩
  obtain ⟨u, hu⟩ : ∃ u, h[l]? = some u := ⟨h[l]'hlt, List.getElem?_eq_getElem hlt⟩
  have hrf := List.all_eq_true.mp hfit (r, δ) hmem
  simp only [stepRegionFitsSpec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrf
  rcases hrf with (rfl | ⟨hdflt, hall⟩) | hrebs
  · cases spec.bnd entry initial l <;> rfl
  · have hcov : ∀ c ∈ spec.cov entry initial l, δ.le c = true := by
      intro c hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem entry initial l = true := by
        simpa [EffectSpec.cov] using hc
      have h1 := List.all_eq_true.mp hall (R, c) he
      simp only [Bool.or_eq_true] at h1
      rcases h1 with hle | hdisj
      · exact hle
      · have hwfE : R.wf = true := List.all_eq_true.mp hwf (R, c) he
        exact False.elim (disjointBaseCross_sound hok₀ hρ₀ hok hσ hroles hwfE hdisj hlt₀ hlt hrm hme)
    unfold EffectSpec.bnd
    cases hc : spec.cov entry initial l with
    | nil => exact hdflt
    | cons x xs =>
      have hx : δ.le x = true := hcov x (by rw [hc]; exact .head _)
      exact change_le_trans_local hx (maxChanges_ge_mem (cs := x :: xs) (.head _))
  · by_cases hany : spec.bnd entry initial l = .any
    · rw [hany]; cases δ <;> rfl
    · have hcat_eq : contentsCategory u = contentsCategory v := by
        obtain ⟨u', hu', hbu⟩ := hprior.2 l v hv
        rw [hu] at hu'; cases hu'
        cases hb : spec.bnd entry initial l with
        | any => exact absurd hb hany
        | keep => rw [hb] at hbu; cases hbu; rfl
        | init =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨hnv, hnu⟩
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [nullish, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
        | scalar =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨_, hvna, huna⟩
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [isArr, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
        | extend =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨_, hvna, huna⟩ | ⟨xs, extra, rfl, rfl, -⟩
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [isArr, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
          · rfl
        | grow =>
          rw [hb] at hbu
          rcases hbu with rfl | ⟨xs, ys, rfl, rfl, -⟩ | ⟨_, hvna, huna⟩ | ⟨f, xs, ys, rfl, rfl, -⟩
          · rfl
          · rfl
          · have hv' : contentsCategory v = .value := by cases v <;> simp_all [isArr, contentsCategory]
            have hu'' : contentsCategory u = .value := by cases u <;> simp_all [isArr, contentsCategory]
            exact hu''.trans hv'.symm
          · rfl
      have hcls_at : ∀ c : Selector, (Region.cls c).mem σ h l = true → (Region.cls c).mem entry initial l = true := by
        intro c hcm
        simp only [Region.mem, hu, hv, Selector.selects] at hcm ⊢
        rwa [← hcat_eq]
      have hcats_at : (Region.cls r.cats).mem entry initial l = true := by
        apply hcls_at
        have hc := hreb.categories r r.cats l rfl hrm hlt
        simpa [Region.mem] using hc
      -- Now show `∃ r' ∈ rebase ev r, r'.mem entry initial l = true`!
      have hex : ∃ r' ∈ rebase ev r, r'.mem entry initial l = true := by
          cases r with
          | cls c => exact ⟨.cls c, by simp [rebase], hcls_at c (by simpa [Region.mem] using hrm)⟩
          | all => exact ⟨.all, by simp [rebase], by simpa [Region.mem] using hlt₀⟩
          | allFields =>
            cases hsp : ev.spinesExtendOnly with
            | false =>
              exact ⟨.cls .values, by simp [rebase, hsp], by simpa [Region.cats] using hcats_at⟩
            | true =>
              refine ⟨.allFields, by simp [rebase, hsp], ?_⟩
              simp only [Region.mem, hu, hv, Bool.and_eq_true, Bool.not_eq_true'] at hrm ⊢
              have hia : isArr v = false := by
                cases hv' : v <;> cases hu' : u <;> simp_all [contentsCategory, isArr]
              refine ⟨hia, ?_⟩
              cases hisp : isSpineCell initial l with
              | false => rfl
              | true =>
                have := hreb.preserveSpineCells hsp l hlt₀ hisp
                rw [this] at hrm; cases hrm.2
          | field s k =>
            by_cases hfp : ev.freshPath s [] k = true
            · have := hreb.fresh_path hfp (by simpa using hrm); omega
            · simp only [Bool.not_eq_true] at hfp
              by_cases hw : (k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.field s k)) = true
              · simp only [Bool.and_eq_true, bne_iff_ne] at hw
                have hns := hreb.nonSpineField hw.1.2 (.field s k) l (by simp [Region.isNonSpineField, hw.1.1]) hrm hlt₀
                have hcv : (Region.cls .values).mem entry initial l = true := by
                  have hcats : (Region.field s k).cats = .values := by simp [Region.cats, keyClass, hw.1.1]
                  rwa [hcats] at hcats_at
                refine ⟨.allFields, by simp [rebase, hfp, hw.1.1, hw.1.2, hw.2], ?_⟩
                simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                simpa [Region.mem, hv, Selector.selects_values] using hcv
              · simp only [Bool.not_eq_true] at hw
                cases he : ev.path s [] with
                | some xq =>
                  obtain ⟨x, q⟩ := xq
                  refine ⟨.path x q k, by simp [rebase, hfp, hw, he], ?_⟩
                  simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                  simpa [Region.mem] using hrm
                | none =>
                  by_cases hka : k == arraySpineKey
                  · have hkeq : k = arraySpineKey := beq_iff_eq.mp hka
                    cases ho : ev.orFreshPath s with
                    | none =>
                      exact ⟨.cls (keyClass k), by simp [rebase, hfp, hw, he, hka, ho], by simpa [Region.cats] using hcats_at⟩
                    | some xq =>
                      obtain ⟨x, q⟩ := xq
                      rcases hreb.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
                      · refine ⟨.path x q k, by simp [rebase, hfp, hw, he, hka, ho], ?_⟩
                        simp only [Region.mem, hrp]; simpa [Region.mem] using hrm
                      · have := hfsp l (by simpa [Region.mem, hkeq] using hrm); omega
                  · have hkf : (k == arraySpineKey) = false := Bool.eq_false_iff.mpr hka
                    have hne : k ≠ arraySpineKey := fun h => hka (beq_iff_eq.mpr h)
                    cases ha : ev.allFieldsOk with
                    | true =>
                      have hns := hreb.nonSpineField ha (.field s k) l (by simp [Region.isNonSpineField, hne]) hrm hlt₀
                      have hcv : (Region.cls .values).mem entry initial l = true := by
                        have hcats : (Region.field s k).cats = .values := by simp [Region.cats, keyClass, hne]
                        rwa [hcats] at hcats_at
                      refine ⟨.allFields, by simp [rebase, hfp, he, hkf, ha], ?_⟩
                      simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                      simpa [Region.mem, hv, Selector.selects_values] using hcv
                    | false =>
                      exact ⟨.cls (keyClass k), by simp [rebase, hfp, he, hkf, ha], by simpa [Region.cats] using hcats_at⟩
          | fields s =>
            by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.fields s)) = true
            · simp only [Bool.and_eq_true] at hw
              have hns := hreb.nonSpineField hw.1 (.fields s) l rfl hrm hlt₀
              refine ⟨.allFields, by simp [rebase, hw.1, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s [] with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.pathFields x q, by simp [rebase, hw, he], ?_⟩
                simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                simpa [Region.mem] using hrm
              | none =>
                cases ha : ev.allFieldsOk with
                | true =>
                  have hns := hreb.nonSpineField ha (.fields s) l rfl hrm hlt₀
                  refine ⟨.allFields, by simp [rebase, he, ha], ?_⟩
                  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                  simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
                | false =>
                  exact ⟨.cls .values, by simp [rebase, he, ha], by simpa [Region.cats] using hcats_at⟩
          | path s p k =>
            have hfp : ev.freshPath s p k = false := by
              cases hfs : ev.freshPath s p k
              · rfl
              · have := hreb.fresh_path hfs hrm; omega
            by_cases hw : (k != arraySpineKey && ev.allFieldsOk && ev.widenToAllFields (.path s p k)) = true
            · simp only [Bool.and_eq_true, bne_iff_ne] at hw
              have hns := hreb.nonSpineField hw.1.2 (.path s p k) l (by simp [Region.isNonSpineField, hw.1.1]) hrm hlt₀
              have hcv : (Region.cls .values).mem entry initial l = true := by
                have hcats : (Region.path s p k).cats = .values := by simp [Region.cats, keyClass, hw.1.1]
                rwa [hcats] at hcats_at
              refine ⟨.allFields, by simp [rebase, hfp, hw.1.1, hw.1.2, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.mem, hv, Selector.selects_values] using hcv
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.path x q k, by simp [rebase, hfp, hw, he], ?_⟩
                simp only [Region.mem] at hrm ⊢
                split at hrm
                · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
                · cases hrm
              | none =>
                by_cases hpka : (p.isEmpty && (k == arraySpineKey)) = true
                · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hpka
                  obtain ⟨rfl, rfl⟩ := hpka
                  cases ho : ev.orFreshPath s with
                  | none =>
                    exact ⟨.cls (keyClass arraySpineKey), by simp [rebase, hfp, he, ho], by simpa [Region.cats] using hcats_at⟩
                  | some xq =>
                    obtain ⟨x, q⟩ := xq
                    rcases hreb.orFreshPath s x q ho with ⟨hrp, -⟩ | ⟨hfsp, -⟩
                    · refine ⟨.path x q arraySpineKey, by simp [rebase, hfp, he, ho], ?_⟩
                      simp only [Region.mem, hrp]; simpa [Region.mem, HeapKnowledge.readPath] using hrm
                    · have := hfsp l (by simpa [Region.mem, HeapKnowledge.readPath] using hrm); omega
                · have hpf : (p.isEmpty && (k == arraySpineKey)) = false := Bool.eq_false_iff.mpr hpka
                  by_cases ha : (k != arraySpineKey && ev.allFieldsOk) = true
                  · simp only [Bool.and_eq_true, bne_iff_ne] at ha
                    have hns := hreb.nonSpineField ha.2 (.path s p k) l (by simp [Region.isNonSpineField, ha.1]) hrm hlt₀
                    have hcv : (Region.cls .values).mem entry initial l = true := by
                      have hcats : (Region.path s p k).cats = .values := by simp [Region.cats, keyClass, ha.1]
                      rwa [hcats] at hcats_at
                    refine ⟨.allFields, by simp [rebase, hfp, he, hpf, ha.1, ha.2], ?_⟩
                    simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                    simpa [Region.mem, hv, Selector.selects_values] using hcv
                  · simp only [Bool.not_eq_true] at ha
                    exact ⟨.cls (keyClass k), by simp [rebase, hfp, he, hpf, ha], by simpa [Region.cats] using hcats_at⟩
          | pathFields s p =>
            by_cases hw : (ev.allFieldsOk && ev.widenToAllFields (.pathFields s p)) = true
            · simp only [Bool.and_eq_true] at hw
              have hns := hreb.nonSpineField hw.1 (.pathFields s p) l rfl hrm hlt₀
              refine ⟨.allFields, by simp [rebase, hw.1, hw.2], ?_⟩
              simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
              simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
            · simp only [Bool.not_eq_true] at hw
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                refine ⟨.pathFields x q, by simp [rebase, hw, he], ?_⟩
                simp only [Region.mem] at hrm ⊢
                split at hrm
                · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
                · cases hrm
              | none =>
                cases ha : ev.allFieldsOk with
                | true =>
                  have hns := hreb.nonSpineField ha (.pathFields s p) l rfl hrm hlt₀
                  refine ⟨.allFields, by simp [rebase, he, ha], ?_⟩
                  simp only [Region.mem, hv, hns, Bool.not_false, Bool.and_true]
                  simpa [Region.cats, Region.mem, hv, Selector.selects_values] using hcats_at
                | false =>
                  exact ⟨.cls .values, by simp [rebase, he, ha], by simpa [Region.cats] using hcats_at⟩
          | cells s =>
            by_cases hfc : ev.freshCells s [] = true
            · have := hreb.freshCells s [] hfc (σ s) rfl l (by simpa [Region.mem] using hrm); omega
            · simp only [Bool.not_eq_true] at hfc
              cases he : ev.path s [] with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                cases hcf : ev.cellsFrom s [] with
                | true =>
                  refine ⟨.pathCells x q, by simp [rebase, hfc, he, hcf], ?_⟩
                  have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem] using hrm
                  have hcf' := hreb.cellsFrom s [] hcf (σ s) rfl l hmemc hlt₀
                  simp only [Region.mem, hreb.path he (show HeapKnowledge.readPath h (σ s) [] = some (σ s) from rfl)]
                  exact decide_eq_true hcf'
                | false =>
                  exact ⟨.cls .values, by simp [rebase, hfc, he, hcf], by simpa [Region.cats] using hcats_at⟩
              | none =>
                cases ho : ev.orFreshPath s with
                | none =>
                  exact ⟨.cls .values, by simp [rebase, hfc, he, ho], by simpa [Region.cats] using hcats_at⟩
                | some xq =>
                  obtain ⟨x, q⟩ := xq
                  have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem] using hrm
                  rcases hreb.orFreshPath s x q ho with ⟨hrp, hcf'⟩ | ⟨-, hfc'⟩
                  · refine ⟨.pathCells x q, by simp [rebase, hfc, he, ho], ?_⟩
                    simp only [Region.mem, hrp]
                    exact decide_eq_true (hcf' l hmemc hlt₀)
                  · have := hfc' l hmemc; omega
          | pathCells s p =>
            by_cases hfc : ev.freshCells s p = true
            · simp only [Region.mem] at hrm
              split at hrm
              · rename_i v0 hv0
                have := hreb.freshCells s p hfc v0 hv0 l (by simpa using hrm); omega
              · cases hrm
            · simp only [Bool.not_eq_true] at hfc
              cases he : ev.path s p with
              | some xq =>
                obtain ⟨x, q⟩ := xq
                cases hcf : ev.cellsFrom s p with
                | true =>
                  refine ⟨.pathCells x q, by simp [rebase, hfc, he, hcf], ?_⟩
                  simp only [Region.mem] at hrm ⊢
                  split at hrm
                  · rename_i v0 hv0
                    rw [hreb.path he hv0]
                    exact decide_eq_true (hreb.cellsFrom s p hcf v0 hv0 l (by simpa using hrm) hlt₀)
                  · cases hrm
                | false =>
                  exact ⟨.cls .values, by simp [rebase, hfc, he, hcf], by simpa [Region.cats] using hcats_at⟩
              | none =>
                cases hp0 : p.isEmpty with
                | true =>
                  have hp_nil : p = [] := List.isEmpty_iff.mp hp0
                  subst hp_nil
                  cases ho : ev.orFreshPath s with
                  | none =>
                    exact ⟨.cls .values, by simp [rebase, hfc, he, ho], by simpa [Region.cats] using hcats_at⟩
                  | some xq =>
                    obtain ⟨x, q⟩ := xq
                    have hmemc : some l ∈ spineCells h (σ s) := by simpa [Region.mem, HeapKnowledge.readPath] using hrm
                    rcases hreb.orFreshPath s x q ho with ⟨hrp, hcf'⟩ | ⟨-, hfc'⟩
                    · refine ⟨.pathCells x q, by simp [rebase, hfc, he, ho], ?_⟩
                      simp only [Region.mem, hrp]
                      exact decide_eq_true (hcf' l hmemc hlt₀)
                    · have := hfc' l hmemc; omega
                | false =>
                  exact ⟨.cls .values, by simp [rebase, hfc, he, hp0], by simpa [Region.cats] using hcats_at⟩
          | spine s p =>
            cases he : ev.path s p with
            | some xq =>
              obtain ⟨x, q⟩ := xq
              refine ⟨.spine x q, by simp [rebase, he], ?_⟩
              simp only [Region.mem] at hrm ⊢
              split at hrm
              · rename_i v0 hv0; rw [hreb.path he hv0]; exact hrm
              · cases hrm
            | none =>
              exact ⟨.cls .spines, by simp [rebase, he], by simpa [Region.cats] using hcats_at⟩
          | elemSpines s p =>
            exact ⟨.cls .arrays, by simp [rebase], by simpa [Region.cats] using hcats_at⟩
      obtain ⟨r', hr'm, hr'mem⟩ := hex
      exact entryRegionFitsSpec_sound hok₀ hρ₀ hwf (List.all_eq_true.mp hrebs r' hr'm) hlt₀ hr'mem

/-! ## Spine-growth and preservation helpers -/

/-- Whether `spec` guarantees every array and view spine in the entry heap
changes at most by `grow`, establishing `CellsFrom initial h v` for entry
paths. -/
def specSpinesGrow (spec : CallEffects.EffectSpec) : Bool :=
  spec.dflt.le .grow &&
  spec.entries.all fun (R, δ) =>
    δ.le .grow || (!R.bound.arraySpine && !R.bound.viewSpine)

theorem cellsFrom_of_specSpinesGrow {n₀ : Nat} {W₀ : WorldT n₀} {initial h : Heap} {entry : Env}
    {spec : CallEffects.EffectSpec} (hsg : specSpinesGrow spec = true)
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hwf : spec.wf = true) (hholds : spec.Holds entry initial h)
    {v : Tm} (hv : RefsOk W₀ v) :
    CellsFrom initial h v := by
  simp only [specSpinesGrow, Bool.and_eq_true, List.all_eq_true] at hsg
  obtain ⟨hdflt, hentries⟩ := hsg
  have hgrow_loc : ∀ s, s < initial.length →
      (roleAt W₀ s = some (.spine .array) ∨ ∃ f m, roleAt W₀ s = some (.spine (.view f m))) →
      (spec.bnd entry initial s).le .grow = true := by
    intro s hs hsp
    have hcov : ∀ e ∈ spec.entries, e.1.mem entry initial s = true → e.2.le .grow = true := by
      intro e he hme
      have h1 := hentries e he
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hle | ⟨hna, hnv⟩
      · exact hle
      · cases hr : e.1 with
        | base r =>
          obtain ⟨role, hrole, hbd⟩ := Region.bound_sound hok₀ hρ₀ r hs (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ha | ⟨f, m, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hna
            simp only [Role.kind, KindSet.contains] at hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hnv
            simp only [Role.kind, KindSet.contains] at hbd
            rw [hnv] at hbd; cases hbd
        | reach x acc =>
          have hwfE : (EffectRegion.reach x acc).wf = true := by
            have := List.all_eq_true.mp hwf e he; rwa [hr] at this
          obtain ⟨-, role, hrole, hbd, -⟩ := reachMem_role hok₀ hρ₀ hwfE (by simpa [EffectRegion.mem, hr] using hme)
          rcases hsp with ha | ⟨f, m, hv'⟩
          · rw [ha] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hna
            simp only [Role.kind, KindSet.contains] at hbd
            rw [hna] at hbd; cases hbd
          · rw [hv'] at hrole; cases hrole
            simp only [EffectRegion.bound, hr] at hnv
            simp only [Role.kind, KindSet.contains] at hbd
            rw [hnv] at hbd; cases hbd
    unfold EffectSpec.bnd
    cases hf : spec.cov entry initial s with
    | nil => exact hdflt
    | cons x xs =>
      apply maxChanges_le_of_all
      intro c hc
      have hmem : c ∈ spec.cov entry initial s := by rw [hf]; exact hc
      obtain ⟨R, he, hme⟩ : ∃ R, (R, c) ∈ spec.entries ∧ R.mem entry initial s = true := by
        simpa [EffectSpec.cov] using hmem
      exact hcov (R, c) he hme
  intro c hc hlt
  have check_spine : ∀ {s : Nat},
      (roleAt W₀ s = some (.spine .array) ∨ ∃ f m, roleAt W₀ s = some (.spine (.view f m))) →
      some c ∈ entriesAt h (some s) → some c ∈ entriesAt initial (some s) := by
    intro s hsp hch
    have hltS : s < initial.length := by
      have hlenW : (entries W₀).length = initial.length := by
        have := hok₀.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ha | ⟨f, m, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, initial[s]? = some w₀ := ⟨initial[s]'hltS, List.getElem?_eq_getElem hltS⟩
    obtain ⟨w', hw', hch0⟩ := hholds.2 s w₀ hw₀
    have hle := hgrow_loc s hltS hsp
    have hgrow := hch0.mono hle
    simp only [entriesAt, hw₀, hw', Option.bind_some] at hch ⊢
    rcases hgrow with rfl | ⟨xs, ys, rfl, rfl, -, hcells, -⟩ | ⟨-, hna, -⟩ | ⟨f, cs, cs', rfl, rfl, -, hview⟩
    · exact hch
    · simp only [spineEntries, Option.getD_some] at hch ⊢
      rcases hcells c hch with h1 | h2
      · exact h1
      · omega
    · rcases hsp with ha | ⟨f, m, hv'⟩
      · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok₀.2 s (.spine .array) ha
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
      · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok₀.2 s (.spine (.view f m)) hv'
        rw [hw₀] at hw1; cases hw1; simp [isArr] at hna
    · simp only [spineEntries, Option.getD_some, List.mem_map, Option.some.injEq] at hch ⊢
      obtain ⟨c', hc', rfl⟩ := hch
      rcases hview c' hc' with h1 | h2
      · exact ⟨c', h1, rfl⟩
      · omega
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W₀ s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W₀ s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | spine sp =>
            cases sp with
            | array => exact check_spine (.inl hrs) (by simpa [fieldsOf, ho] using hc)
            | view f m => rw [hrs] at hsr; simp [SlotRole] at hsr
          | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          exact check_spine (.inr ⟨f, m, hsr.2⟩) hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

/-- Whether a step footprint `Φ` changes array and view spines at most by
`extend` (preserving `FreshRegionAt`, `FreshCells`, and `CellsFrom`). -/
def stepSpinesExtend (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) => δ.le .extend || (!r.cats.array && !r.cats.view)

/-- Whether a step footprint `Φ` leaves `cellKey` (`"value"`) fields
unchanged (preserving `orFreshCell` across calls and array writes). -/
def stepKeepsCellKey (Φ : Footprint) : Bool :=
  Φ.all fun (r, δ) =>
    δ == .keep ||
    (r.bound.inter (Footprints.slotBound cellKey)).isEmpty ||
    r.keysApart (.field 0 cellKey)

theorem freshRegionAt_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hp : Post Φ σ h h') (hf : FreshRegionAt b h v) :
    FreshRegionAt b h' v := by
  obtain ⟨s, ls, hs, hle, hls, hcells⟩ := hf
  obtain ⟨w', hw', hch⟩ := hp.2 s (.arr ls) hls
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact ⟨s, ls, hs, hle, hw', hcells⟩
  · have h1 := List.all_eq_true.mp hse (r, δ) hmem
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with hleE | ⟨hna, -⟩
    · have hex := hδ.mono hleE
      rcases hex with rfl | ⟨-, hna, -⟩ | ⟨xs, extra, hxeq, rfl, hextra, -⟩
      · exact ⟨s, ls, hs, hle, hw', hcells⟩
      · simp [isArr] at hna
      · cases hxeq
        refine ⟨s, ls ++ extra, hs, hle, hw', fun c hc => ?_⟩
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · exact hcells c hc
        · exact Nat.le_trans hbm (hextra c hc)
    · have hlt : s < h.length := (List.getElem?_eq_some_iff.mp hls).1
      have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
      simp only [Region.mem, hls, Selector.selects, contentsCategory, Selector.has] at hcat
      rw [hna] at hcat; cases hcat

theorem freshCells_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env} {b : Nat}
    {h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : b ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hf : FreshCells b h v) :
    FreshCells b h' v := by
  have check : ∀ {s : Nat},
      (roleAt W s = some (.spine .array) ∨ ∃ f m, roleAt W s = some (.spine (.view f m))) →
      (∀ c, some c ∈ entriesAt h (some s) → b ≤ c) →
      ∀ c, some c ∈ entriesAt h' (some s) → b ≤ c := by
    intro s hsp hold c hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ha | ⟨f, m, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    simp only [entriesAt, hw', Option.bind_some] at hc
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hold c (by simp [entriesAt, hw, hc])
    · have h1 := List.all_eq_true.mp hse (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hleE | ⟨hna, hnv⟩
      · have hex := hδ.mono hleE
        rcases hex with rfl | ⟨-, hna, -⟩ | ⟨xs, extra, rfl, rfl, hextra, -⟩
        · exact hold c (by simp [entriesAt, hw, hc])
        · rcases hsp with ha | ⟨f, m, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s (.spine .array) ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s (.spine (.view f m)) hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
        · simp only [spineEntries, Option.getD_some, List.mem_append] at hc
          rcases hc with hc | hc
          · exact hold c (by simp [entriesAt, hw, spineEntries, hc])
          · exact Nat.le_trans hbm (hextra c hc)
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        simp only [Region.mem, hw, Selector.selects] at hcat
        rcases hsp with ha | ⟨f, m, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s (.spine .array) ha
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s (.spine (.view f m)) hv'
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
  intro c hc
  simp only [spineCells, List.mem_append] at hc
  rcases hc with hc | hc
  · cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      rw [ho] at hc
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | spine sp =>
            cases sp with
            | array =>
              exact check (.inl hrs) (fun c' hc' => hf c' (by simp [spineCells, fieldsOf, ho, hc'])) c hc
            | view _ _ => rw [hrs] at hsr; simp [SlotRole] at hsr
          | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      rw [hd] at hc
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          exact check (.inr ⟨f, m, hsr.2⟩)
            (fun c' hc' => hf c' (by simp [spineCells, HeapKnowledge.descriptorSpine, hc'])) c hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

theorem cellsFrom_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {v : Tm}
    (hse : stepSpinesExtend Φ = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hcf : CellsFrom initial h v) :
    CellsFrom initial h' v := by
  have check : ∀ {s : Nat},
      (roleAt W s = some (.spine .array) ∨ ∃ f m, roleAt W s = some (.spine (.view f m))) →
      ∀ c, c < initial.length → some c ∈ entriesAt h' (some s) → some c ∈ entriesAt h (some s) := by
    intro s hsp c hlt0 hc
    have hlt : s < h.length := by
      have hlenW : (entries W).length = h.length := by
        have := hok.1.1; simp only [toList, List.length_map] at this; exact this.symm
      rcases hsp with ha | ⟨f, m, hv'⟩
      · have := roleAt_lt ha; omega
      · have := roleAt_lt hv'; omega
    obtain ⟨w, hw⟩ : ∃ w, h[s]? = some w := ⟨h[s]'hlt, List.getElem?_eq_getElem hlt⟩
    obtain ⟨w', hw', hch⟩ := hp.2 s w hw
    simp only [entriesAt, hw, hw', Option.bind_some] at hc ⊢
    rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
    · exact hc
    · have h1 := List.all_eq_true.mp hse (r, δ) hmem
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
      rcases h1 with hleE | ⟨hna, hnv⟩
      · have hex := hδ.mono hleE
        rcases hex with rfl | ⟨-, hna, -⟩ | ⟨xs, extra, rfl, rfl, hextra, -⟩
        · exact hc
        · rcases hsp with ha | ⟨f, m, hv'⟩
          · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s (.spine .array) ha
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
          · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s (.spine (.view f m)) hv'
            rw [hw] at hw1; cases hw1; simp [isArr] at hna
        · simp only [spineEntries, Option.getD_some, List.mem_append] at hc ⊢
          rcases hc with hc | hc
          · exact hc
          · have := hextra c hc; omega
      · have hcat := intrinsicClasses_ok hok hσ r r.cats s rfl hrm hlt
        simp only [Region.mem, hw, Selector.selects] at hcat
        rcases hsp with ha | ⟨f, m, hv'⟩
        · obtain ⟨w1, hw1, ⟨ls, rfl⟩, -⟩ := hok.2 s (.spine .array) ha
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hna] at hcat; cases hcat
        · obtain ⟨w1, hw1, ⟨cs, rfl, -⟩, -⟩ := hok.2 s (.spine (.view f m)) hv'
          rw [hw] at hw1; cases hw1
          simp only [contentsCategory, Selector.has] at hcat
          rw [hnv] at hcat; cases hcat
  intro c hc hlt0
  apply hcf c _ hlt0
  simp only [spineCells, List.mem_append] at hc ⊢
  rcases hc with hc | hc
  · left
    cases ho : (fieldsOf v).lookup arraySpineKey with
    | none => simp [ho, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        simp only [fieldsOf] at ho
        have hsr : SlotRole arraySpineKey (roleAt W s) := hv _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some ho))
        cases hrs : roleAt W s with
        | none => rw [hrs] at hsr; cases hsr
        | some r =>
          cases r with
          | spine sp =>
            cases sp with
            | array => exact check (.inl hrs) c hlt0 (by simpa [fieldsOf, ho] using hc)
            | view _ _ => rw [hrs] at hsr; simp [SlotRole] at hsr
          | _ => rw [hrs] at hsr; simp [SlotRole] at hsr
      | _ => simp [fieldsOf] at ho
  · right
    cases hd : HeapKnowledge.descriptorSpine v with
    | none => simp [hd, entriesAt] at hc
    | some s =>
      cases v with
      | objAt fs cd oid =>
        cases cd with
        | view sp f m =>
          simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hd; subst hd
          have hsr := hv _ (by simp [refs] :
            Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid))
          exact check (.inr ⟨f, m, hsr.2⟩) c hlt0 hc
        | _ => simp [HeapKnowledge.descriptorSpine] at hd
      | _ => simp [HeapKnowledge.descriptorSpine] at hd

theorem orFreshPath_of_stepSpinesExtend {n : Nat} {W : WorldT n} {σ : Env}
    {initial h h' : Heap} {Φ : Footprint} {xVal v : Val} {q : List String}
    (hse : stepSpinesExtend Φ = true) (hbm : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hv : RefsOk W v)
    (hp : Post Φ σ h h') (hof : OrFreshPath initial h xVal q v) :
    OrFreshPath initial h' xVal q v := by
  rcases hof with ⟨hrp, hcf⟩ | ⟨hsp, hfc⟩
  · exact .inl ⟨hrp, cellsFrom_of_stepSpinesExtend hse hbm hok hσ hv hp hcf⟩
  · exact .inr ⟨hsp, freshCells_of_stepSpinesExtend hse hbm hok hσ hv hp hfc⟩

theorem cellKey_kept_of_stepKeepsCellKey {n : Nat} {W : WorldT n} {σ : Env}
    {h h' : Heap} {Φ : Footprint} {c : Val} {loc : Nat} {v : Val}
    (hkc : stepKeepsCellKey Φ = true) (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hc_ok : RefsOk W c) (hlk : (fieldsOf c).lookup cellKey = some loc) (hget : h[loc]? = some v)
    (hp : Post Φ σ h h') : h'[loc]? = some v := by
  have hrole : roleAt W loc = some (.field cellKey) ∨ roleAt W loc = some (.cell cellKey) := by
    cases c with
    | objAt fs cd oid =>
      simp only [fieldsOf] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := hc_ok _ (TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hr : roleAt W loc with
      | none => rw [hr] at hsr; cases hsr
      | some r =>
        cases r with
        | field k => rw [hr] at hsr; exact .inl (by rw [hsr.1])
        | cell k => rw [hr] at hsr; exact .inr (by rw [hsr.1])
        | spine sp =>
          cases sp with
          | array => rw [hr] at hsr; simp [SlotRole, cellKey, arraySpineKey] at hsr
          | view _ _ => rw [hr] at hsr; simp [SlotRole] at hsr
        | elem | identity => rw [hr] at hsr; simp [SlotRole] at hsr
    | _ => simp [fieldsOf] at hlk
  have hlt : loc < h.length := (List.getElem?_eq_some_iff.mp hget).1
  obtain ⟨v', hv', hch⟩ := hp.2 loc v hget
  rcases hch with rfl | ⟨⟨r, δ⟩, hmem, hrm, hδ⟩
  · exact hv'
  · have h1 := List.all_eq_true.mp hkc (r, δ) hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with (rfl | hbd) | hka
    · cases hδ; exact hv'
    · obtain ⟨role, hrole', hkind⟩ := Region.bound_sound hok hσ r hlt hrm
      rcases hrole with hr' | hr'
      · rw [hr'] at hrole'; cases hrole'
        have hkc' : (Footprints.slotBound cellKey).contains (Role.field cellKey).kind = true := by
          simp [Footprints.slotBound, cellKey, arraySpineKey, Role.kind, KindSet.contains, KindSet.fieldsAndCells]
        have := KindSet.inter_isEmpty hbd hkind
        rw [hkc'] at this; cases this
      · rw [hr'] at hrole'; cases hrole'
        have hkc' : (Footprints.slotBound cellKey).contains (Role.cell cellKey).kind = true := by
          simp [Footprints.slotBound, cellKey, arraySpineKey, Role.kind, KindSet.contains, KindSet.fieldsAndCells]
        have := KindSet.inter_isEmpty hbd hkind
        rw [hkc'] at this; cases this
    · unfold Region.keysApart at hka
      split at hka
      · rename_i a c' ha hc'
        have hc_eq : c' = cellKey := by
          simp only [Region.key?, cellKey, arraySpineKey] at hc'
          exact (Option.some.inj hc').symm
        subst hc_eq
        obtain ⟨role, hrole', hrk⟩ := Region.key_sound hok hσ r ha hrm
        rcases hrole with hr' | hr'
        · rw [hr'] at hrole'; cases hrole'
          simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hka
        · rw [hr'] at hrole'; cases hrole'
          simp only [Role.key?, Option.some.injEq] at hrk; subst hrk; simp at hka
      · cases hka

/-! ## Fresh array wrapper construction lemma -/

theorem steps_makeArrObj_freshRegion {k : Nat} {h h' : Heap} {ls : List (Option Nat)} {pval : Tm} {v : Val}
    {b : Nat} (hbm : b ≤ h.length) (hls : ∀ loc, some loc ∈ ls → b ≤ loc)
    (hpval : isVal pval = true) (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, pval]) h' v) :
    FreshRegionAt b h' v := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
      cases idx with
      | zero => simp at ha; subst ha; exact absurd hs' (value_no_step (by rfl : isVal (.arr ls) = true))
      | succ j =>
        cases j with
        | zero => simp at ha; subst ha; exact absurd hs' (value_no_step hpval)
        | succ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length [arraySpineKey, CallArguments.protoField]) .absent (h.length + 2)) = true := rfl
      cases hrest with
      | refl =>
        refine ⟨h.length, ls, ?_, hbm, ?_, hls⟩
        · simp [spineOf, fieldsOf, slots]
        · simp
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

theorem steps_letArrObj_freshRegion {k : Nat} {h h' : Heap} {args : List Tm} {pval : Tm} {v : Val}
    {b : Nat} (hbm : b ≤ h.length) (hpval : isVal pval = true) (hscp : Scoped 0 pval) (hv : isVal v = true)
    (hst : Steps k h (.letE (.arrLit args)
      (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, pval])) h' v) :
    FreshRegionAt b h' v := by
  obtain ⟨k₁, k₂, h₁, u, hu, h1, h2⟩ := steps_letE_split_local hv hst
  obtain ⟨ls, rfl, hls⟩ := Confinement.steps_arrLit_fresh h1 hu
  have hlen1 : h.length ≤ h₁.length := by
    have key : ∀ {j a c t₁ t₂}, Steps j a t₁ c t₂ → a.length ≤ c.length := by
      intro j a c t₁ t₂ hr
      induction hr with
      | refl => exact Nat.le_refl _
      | next hs _ ih => exact Nat.le_trans (Footprints.step_length_le hs) ih
    exact key h1
  simp only [subst, substArgs_eq_map, List.map_cons, List.map_nil,
    subst_above hscp (Nat.zero_le 0)] at h2
  exact steps_makeArrObj_freshRegion (Nat.le_trans hbm hlen1) (fun loc hl => Nat.le_trans hbm (hls loc hl).1) hpval hv h2

/-- Evaluating `.makeAt .absent [cellKey] [u]` where `u` is a value allocates a
fresh cell object holding `u` at `cellKey`. -/
theorem steps_makeCell_fresh {k : Nat} {h h' : Heap} {u v : Val} {b : Nat}
    (hbm : b ≤ h.length) (hu : isVal u = true) (hv : isVal v = true)
    (hst : Steps k h (.makeAt .absent [cellKey] [u]) h' v) :
    FreshObjectAt b v ∧ ∃ loc, (fieldsOf v).lookup cellKey = some loc ∧ h'[loc]? = some u := by
  cases hst with
  | refl => simp [isVal] at hv
  | next hs hrest =>
    cases hs with
    | @makeArg _ _ _ idx _ _ _ _ ha _ hs' =>
      cases idx with
      | zero => simp at ha; subst ha; exact absurd hs' (value_no_step hu)
      | succ _ => simp at ha
    | makeFields _ _ =>
      have hv0 : isVal (.objAt (slots h.length [cellKey]) .absent (h.length + 1)) = true := rfl
      cases hrest with
      | refl =>
        refine ⟨⟨⟨slots h.length [cellKey], .absent, h.length + 1, rfl⟩, fun loc hloc => ?_⟩,
          h.length, ?_, ?_⟩
        · simp only [ownOf, fieldsOf, slots, List.map_cons, List.map_nil, List.mem_singleton] at hloc
          subst hloc; exact hbm
        · simp [fieldsOf, slots]
        · simp
      | next hs2 _ => exact absurd hs2 (value_no_step hv0)

/-- Evaluating `.readAt cellKey c` where `c` has `cellKey` at `loc` with `h[loc]? = some u`
returns `u` without changing the heap. -/
theorem steps_readCell {k : Nat} {h h' : Heap} {c u v : Val} {loc : Nat}
    (hhv : Confinement.HeapVals h) (hc : isVal c = true) (hlk : (fieldsOf c).lookup cellKey = some loc)
    (hget : h[loc]? = some u) (hv : isVal v = true)
    (hst : Steps k h (.readAt cellKey c) h' v) : h' = h ∧ v = u := by
  cases c with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    cases hst with
    | refl => simp [isVal] at hv
    | next hs hrest =>
      cases hs with
      | readC hs1 => exact absurd hs1 (value_no_step hc)
      | readField hfd hlu =>
        rw [hlk] at hfd; cases hfd
        rw [hget] at hlu; cases hlu
        cases hrest with
        | refl => exact ⟨rfl, rfl⟩
        | next hs2 _ => exact absurd hs2 (value_no_step (hhv loc u hget))
      | readProto hnone _ _ => rw [hlk] at hnone; cases hnone
      | readMissing hnone _ => rw [hlk] at hnone; cases hnone
  | _ => simp [fieldsOf] at hlk

/-- Evaluating `.writeAt cellKey c u` where `c` is an object with `cellKey` at `loc`
modifies ONLY `loc` to `u` and returns `.nul`. -/
theorem steps_writeCell {k : Nat} {h h' : Heap} {c u v : Val} {loc : Nat}
    (hc : isVal c = true) (hu : isVal u = true)
    (hlk : (fieldsOf c).lookup cellKey = some loc)
    (hv : isVal v = true)
    (hst : Steps k h (.writeAt cellKey c u) h' v) :
    h' = h.set loc u ∧ v = .nul := by
  cases c with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    cases hst with
    | refl => simp [isVal] at hv
    | next hs hrest =>
      cases hs with
      | writeC1 hs1 => exact absurd hs1 (value_no_step hc)
      | writeC2 _ hs2 => exact absurd hs2 (value_no_step hu)
      | writeField _ hfd _ =>
        rw [hlk] at hfd; cases hfd
        cases hrest with
        | refl => exact ⟨rfl, rfl⟩
        | next hs3 _ => exact absurd hs3 (value_no_step rfl)
  | _ => simp [fieldsOf] at hlk

/-! ## Semantic invariant and per-node checker -/

/-- The semantic invariant maintained at `(l, ρ, h)` relative to `(entry, initial)`:
the accumulated effect satisfies `spec.Holds entry initial h`, the heap only
grows, and every fact in `tbl.at l` holds. -/
structure SpecAt (spec : CallEffects.EffectSpec) (tbl : Table)
    (entry : Env) (initial : Heap) (l : Nat) (ρ : Env) (h : Heap) : Prop where
  holds : spec.Holds entry initial h
  len : initial.length ≤ h.length
  links : ∀ p ∈ (tbl.at l).links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (ρ p.1)
  freshSpines : ∀ j ∈ (tbl.at l).freshSpines, ∃ ls, ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c
  freshArr : ∀ j ∈ (tbl.at l).freshArr, FreshRegionAt initial.length h (ρ j)
  orFresh : ∀ p ∈ (tbl.at l).orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)
  orFreshCell : ∀ p ∈ (tbl.at l).orFreshCell,
    FreshObjectAt initial.length (ρ p.1) ∧
    ∃ loc v, (fieldsOf (ρ p.1)).lookup cellKey = some loc ∧
      h[loc]? = some v ∧ OrFreshPath initial h (entry p.2.1) p.2.2 v

/-- Check that `tbl.at start` holds trivially on function entry: every link is
an identity link `(j, j, [])`, and all fresh / orFresh lists are empty. -/
def checkStartEntry (tbl : Table) (start : Nat) : Bool :=
  let st := tbl.at start
  st.links.all (fun p => p.1 == p.2.1 && p.2.2.isEmpty) &&
  st.freshSpines.isEmpty &&
  st.freshArr.isEmpty &&
  st.orFresh.isEmpty &&
  st.orFreshCell.isEmpty

theorem specAt_start {spec : CallEffects.EffectSpec} {tbl : Table} {start : Nat}
    {entry : Env} {initial : Heap} (hstart : checkStartEntry tbl start = true) :
    SpecAt spec tbl entry initial start entry initial := by
  simp only [checkStartEntry, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    List.isEmpty_iff] at hstart
  obtain ⟨⟨⟨⟨hlinks, hfs⟩, hfa⟩, hof⟩, hofc⟩ := hstart
  refine ⟨EffectSpec.holds_refl spec entry initial, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨j, x, q⟩ hm
    have h1 := hlinks (j, x, q) hm
    simp only at h1
    obtain ⟨rfl, rfl⟩ := h1
    rfl
  · intro j hm; rw [hfs] at hm; cases hm
  · intro j hm; rw [hfa] at hm; cases hm
  · intro p hm; rw [hof] at hm; cases hm
  · intro p hm; rw [hofc] at hm; cases hm

/-! ### Edge transfer -/

def SpecNode.shift (sn : SpecNode) : SpecNode :=
  { links := sn.links.map fun (j, x, q) => (j + 1, x, q)
    freshSpines := sn.freshSpines.map (· + 1)
    freshArr := sn.freshArr.map (· + 1)
    orFresh := sn.orFresh.map fun (j, x, q) => (j + 1, x, q)
    orFreshCell := sn.orFreshCell.map fun (j, x, q) => (j + 1, x, q) }

/-- Whether destination `dst` is entailed by post-step state `post` (indexed in
`push v ρ`, slot `0` = result `v`, slot `j + 1` = pre-step slot `j`) along an
edge with `pushed` and slot mapping `m`. -/
def edgeOk (spec : CallEffects.EffectSpec) (post : SpecNode) (pushed : Bool) (m : Mapping) (dst : SpecNode) : Bool :=
  let srcSlot := fun j =>
    let k := PointClaims.slot m j
    if pushed then k else k + 1
  dst.links.all (fun p => post.links.contains (srcSlot p.1, p.2)) &&
  dst.freshSpines.all (fun j => post.freshSpines.contains (srcSlot j)) &&
  dst.freshArr.all (fun j => post.freshArr.contains (srcSlot j)) &&
  dst.orFresh.all (fun p =>
    post.orFresh.contains (srcSlot p.1, p.2) ||
    post.freshArr.contains (srcSlot p.1) ||
    (specSpinesGrow spec && post.links.contains (srcSlot p.1, p.2))) &&
  dst.orFreshCell.all (fun p => post.orFreshCell.contains (srcSlot p.1, p.2))

private theorem safe_steps_world {Ξ T : Fam} :
    ∀ {k n : Nat} {W : WorldT n} {h h' : Heap} {t t' : Tm},
    k < n → Steps k h t h' t' → Safe Ξ T n W h t →
    ∃ (m : Nat) (hm : m ≤ n) (U : WorldT m), WExt (trunc m hm W) U ∧ RefsOk U t'
  | 0, n, W, _, _, _, _, _, .refl, hs => ⟨n, Nat.le_refl n, W, by rw [trunc_id]; exact WExt_refl _, hs.refs⟩
  | k + 1, n + 1, W, _, _, _, _, hkn, .next step rest, hs => by
    obtain ⟨_, hstep⟩ := hs
    rcases hstep with (⟨hv, _⟩ | hth) | ⟨W₁, h₁, t₁, hW₁, _, step', _, hs'⟩
    · exact absurd step (value_no_step hv)
    · exact absurd step hth.no_step
    · obtain ⟨rfl, rfl⟩ := Step_det step step'
      obtain ⟨m, hm, U, hU, htr⟩ := safe_steps_world (Nat.lt_of_succ_lt_succ hkn) rest hs'
      have hm' : m ≤ n + 1 := Nat.le_trans hm (Nat.le_succ n)
      have htr1 : WExt (trunc m hm' W) (trunc m hm W₁) := by
        simpa [trunc_trunc] using WExt_trunc hm hW₁
      exact ⟨m, hm', U, WExt_trans htr1 hU, htr⟩

theorem specAt_edge {n₀ nU : Nat} {W₀ : WorldT n₀} {U : WorldT nU}
    {spec : CallEffects.EffectSpec} {tbl : Table} {post : SpecNode}
    {pushed : Bool} {m : Mapping} {t : Nat} {entry ρ : Env} {v : Val} {initial h : Heap}
    (he : edgeOk spec post pushed m (tbl.at t) = true)
    (hwf : spec.wf = true) (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hroots : RootsOk U (push v ρ))
    (hholds : spec.Holds entry initial h) (hlen : initial.length ≤ h.length)
    (hlinks : ∀ p ∈ post.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (push v ρ p.1))
    (hfs : ∀ j ∈ post.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c)
    (hfa : ∀ j ∈ post.freshArr, FreshRegionAt initial.length h (push v ρ j))
    (hof : ∀ p ∈ post.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (push v ρ p.1))
    (hofc : ∀ p ∈ post.orFreshCell,
      FreshObjectAt initial.length (push v ρ p.1) ∧
      ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
        h[loc]? = some u ∧ OrFreshPath initial h (entry p.2.1) p.2.2 u) :
    SpecAt spec tbl entry initial t (mapEnv m (if pushed then push v ρ else ρ)) h := by
  simp only [edgeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at he
  obtain ⟨⟨⟨⟨hl, hs⟩, ha⟩, ho⟩, hc⟩ := he
  have hpush : ∀ k, (if pushed then push v ρ else ρ) k = push v ρ (if pushed then k else k + 1) := by
    intro k; cases pushed <;> rfl
  refine ⟨hholds, hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simpa [mapEnv, hpush] using hlinks _ (hl p hp)
  · intro j hj; simpa [mapEnv, hpush] using hfs _ (hs j hj)
  · intro j hj; simpa [mapEnv, hpush] using hfa _ (ha j hj)
  · intro p hp
    simp only [mapEnv, hpush]
    rcases ho p hp with (h1 | h2) | ⟨hsg, h3⟩
    · exact hof _ h1
    · have hfr := hfa _ h2
      exact .inr ⟨hfr.freshAt.ifSpine, hfr.freshCells (hfr.noDescriptorSpine (hroots _))⟩
    · have hrp := hlinks _ h3
      exact .inl ⟨hrp, cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds
        (readPath_refsOk_local hok₀ (hρ₀ p.2.1) hrp)⟩
  · intro p hp; simpa [mapEnv, hpush] using hofc _ (hc p hp)

/-! ### Step-position slot extraction and rebasing evidence -/

/-- Slot holding call position `p` in an `.invoke` or `.construct` term (matching
`CallEffects.callEnv`: `0` = receiver, `i + 1` = `i`-th actual). -/
def callPosSlot : Tm → Nat → Option Nat
  | .invoke _ (.var r) _, 0 => some r
  | .invoke _ _ args, p + 1 => match args[p]? with
    | some (.var j) => some j
    | _ => none
  | .construct _ args, p + 1 => match args[p]? with
    | some (.var j) => some j
    | _ => none
  | _, _ => none

/-- Build `RebaseEvidence` from `pre : SpecNode` and a position-to-slot map `slotOf`. -/
def mkRebaseEv (spec : CallEffects.EffectSpec) (pre : SpecNode) (slotOf : Nat → Option Nat) : RebaseEvidence :=
  let lnk := fun p => (slotOf p).bind fun s => (pre.links.find? (·.1 == s)).map (·.2)
  let isFresh := fun p => (slotOf p).any pre.freshArr.contains
  { link := lnk
    agree := fun _ _ => false
    fresh := fun p q => q.isEmpty && isFresh p
    freshCells := fun p q => q.isEmpty && isFresh p
    cellsFrom := fun p q => q.isEmpty && (lnk p).isSome && specSpinesGrow spec
    orFreshPath := fun p => (slotOf p).bind fun s => (pre.orFresh.find? (·.1 == s)).map (·.2)
    allFieldsOk := false
    spinesExtendOnly := false }

theorem mkRebaseEv_ok {n₀ n : Nat} {W₀ : WorldT n₀} {W : WorldT n}
    {initial h : Heap} {entry ρ σ : Env} {spec : CallEffects.EffectSpec}
    {tbl : Table} {l : Nat} {slotOf : Nat → Option Nat}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hok : HeapOk n W h) (hσ : RootsOk W σ)
    (hwf : spec.wf = true)
    (hsat : SpecAt spec tbl entry initial l ρ h)
    (hslot : ∀ p s, slotOf p = some s → σ p = ρ s) :
    RebaseOk (mkRebaseEv spec (tbl.at l) slotOf) σ entry initial h := by
  have hlink : ∀ p x q, (mkRebaseEv spec (tbl.at l) slotOf).link p = some (x, q) →
      HeapKnowledge.readPath initial (entry x) q = some (σ p) := by
    intro p x q hl
    simp only [mkRebaseEv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
    obtain ⟨s, hs, ⟨s', x', q'⟩, hfind, hpair⟩ := hl
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hxe, hqe⟩ := hpair
    subst hxe; subst hqe
    have hseq : s' = s := by simpa using List.find?_some hfind
    subst hseq
    rw [hslot p s' hs]
    exact hsat.links (s', x', q') (List.mem_of_find?_eq_some hfind)
  refine ⟨hlink, (fun _ _ hf => by cases hf), ?_, ?_, ?_, ?_, intrinsicClasses_ok hok hσ,
    (fun hf => by cases hf), (fun hf => by cases hf)⟩
  · intro p q hf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
      List.contains_iff_mem] at hf
    obtain ⟨rfl, s, hs, hmem⟩ := hf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    rw [hslot p s hs]
    exact (hsat.freshArr s hmem).freshAt.ifSpine
  · intro p q hf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.any_eq_true,
      List.contains_iff_mem] at hf
    obtain ⟨rfl, s, hs, hmem⟩ := hf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    have hfr := hsat.freshArr s hmem
    rw [← hslot p s hs] at hfr
    exact hfr.freshCells (hfr.noDescriptorSpine (hσ p))
  · intro p q hcf v hv
    simp only [mkRebaseEv, Bool.and_eq_true, List.isEmpty_iff, Option.isSome_iff_exists] at hcf
    obtain ⟨⟨rfl, ⟨⟨x, q'⟩, hl⟩⟩, hsg⟩ := hcf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    have hrp := hlink p x q' hl
    exact cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hsat.holds
      (readPath_refsOk_local hok₀ (hρ₀ x) hrp)
  · intro p x q hof
    simp only [mkRebaseEv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hof
    obtain ⟨s, hs, ⟨s', x', q'⟩, hfind, hpair⟩ := hof
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hxe, hqe⟩ := hpair
    subst hxe; subst hqe
    have hseq : s' = s := by simpa using List.find?_some hfind
    subst hseq
    rw [hslot p s' hs]
    exact hsat.orFresh (s', x', q') (List.mem_of_find?_eq_some hfind)

/-- Build the entry-position substitution for renaming a callee `EffectSpec` at
a call term `t` using `pre.links`. -/
def calleeSub (pre : SpecNode) (t : Tm) (p : Nat) : Option Nat :=
  (callPosSlot t p).bind fun s =>
    (pre.links.find? fun e => e.1 == s && e.2.2.isEmpty).map fun e => e.2.1

/-! ### Per-node checker -/

section Check
variable {ι : Type} [DecidableEq ι]

/-- Check if `t` is a fresh cell write `.writeAt cellKey (.var c) (.var u)`
where `c` is in `pre.orFreshCell` and `u` satisfies `OrFreshPath` for every
`(c', x', q') ∈ pre.orFreshCell` (ensuring soundness even without cell
aliasing proofs). -/
def isFreshCellWrite (width : Nat) (spec : CallEffects.EffectSpec) (pre : SpecNode) : Tm → Bool
  | .writeAt k (.var c) (.var u) =>
      k == cellKey && c < width && u < width &&
      pre.orFreshCell.any (·.1 == c) &&
      pre.orFreshCell.all fun (_, x', q') =>
        pre.freshArr.contains u ||
        pre.orFresh.contains (u, x', q') ||
        (specSpinesGrow spec && pre.links.contains (u, x', q'))
  | _ => false

/-- Whether `spec` keeps every region in `rsp.entries` unchanged at `initial`
(so `rsp.entries` select the exact same locations at step heap `h` as at
`initial`, allowing `rsp.Holds entry h h'` to compose with `spec.Holds entry initial h`).
For now we require every entry of `rsp` to be `.keep` and syntactically present
as a `.keep` entry in `spec` whose `reach` tree is kept by `spec` (no other entry
in `spec` can widen any location of it). -/
def specKeepsEntry (spec : CallEffects.EffectSpec) (r : EffectRegion) : Bool :=
  let heapStable : Bool := match r with
    | .reach _ _ | .base (.field _ _) | .base (.fields _) | .base .all => true
    | _ => false
  heapStable &&
  spec.entries.any (fun e => e.1 == r && e.2 == .keep) &&
  spec.entries.all (fun e => e.2 == .keep || e.1.disjoint r)

/-- Check if a call term `t` with checked derivation `d` and selected effect
`eff` satisfies `spec` (either via `eff.spec` renaming + `covers`, or via
`stepFrameFitsSpec` on `eff.schema.normal.frame`), and on throw when `onThrow`. -/
def callFitsSpec (spec : CallEffects.EffectSpec) (onThrow : Bool) (pre : SpecNode)
    (t : Tm) (eff : CallEffects.Effect) : Bool :=
  let ev := mkRebaseEv spec pre (callPosSlot t)
  let specMatch := match eff.spec with
    | some csp =>
      let rsp := csp.renameM (calleeSub pre t)
      csp.wf && spec.wf && rsp.wf && rsp.covers spec &&
      rsp.entries.all fun (r, δ) => δ == .keep && specKeepsEntry spec r
    | none => false
  let normalOk := specMatch || stepFrameFitsSpec spec ev eff.schema.normal.frame
  let throwOk := !onThrow || stepFrameFitsSpec spec ev eff.schema.exceptional.frame
  normalOk && throwOk

/-- Whether `t` is a pure/allocating `throw e` (preserves old locations on throw
and never returns normally). -/
def isPureThrow (width : Nat) : Tm → Bool
  | .throw a => Purity.inspectTerm a && ProgramCertificates.checkScope width a
  | _ => false

/-- Compute the post-step `SpecNode` (indexed in `push v ρ`, slot `0` = result `v`)
and whether the step's effect fits `spec` (and `onThrow`). Returns `none` if
the step does not fit `spec`. -/
def stepCheck (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) (pre : SpecNode) : Option SpecNode :=
  let width := c.context.length
  let sh := pre.shift
  let t := node.expression
  -- 1. Pure / allocating expression (`Purity.inspectTerm`): leaves all old locations unchanged.
  if Purity.inspectTerm t && ProgramCertificates.checkScope width t then
    let outLinks : List (Nat × Nat × List String) := match t with
      | .var j => (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | _ => []
    let outFreshSpines : List Nat := match t with
      | .var j => if pre.freshSpines.contains j then [0] else []
      | .arrLit _ => [0]
      | _ => []
    let outFreshArr : List Nat := match t with
      | .var j => if pre.freshArr.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outOrFresh : List (Nat × Nat × List String) := match t with
      | .var j =>
        ((pre.orFresh.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)) ++
        (if specSpinesGrow spec then (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q) else [])
      | .readAt k (.var j) =>
        if k == cellKey && j < width then
          (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
        else []
      | _ => []
    let outOrFreshCell : List (Nat × Nat × List String) := match t with
      | .var j => (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .makeAt .absent [k] [.var u] =>
        if k == cellKey && u < width then
          ((pre.orFresh.filter (·.1 == u)).map fun (_, x, q) => (0, x, q)) ++
          (if specSpinesGrow spec then (pre.links.filter (·.1 == u)).map fun (_, x, q) => (0, x, q) else [])
        else []
      | _ => []
    some {
      links := outLinks ++ sh.links
      freshSpines := outFreshSpines ++ sh.freshSpines
      freshArr := outFreshArr ++ sh.freshArr
      orFresh := outOrFresh ++ sh.orFresh
      orFreshCell := outOrFreshCell ++ sh.orFreshCell
    }
  -- 1b. Pure throw (`throw e` where `e` is pure/allocating): never returns normally,
  -- preserves all old locations on throw.
  else if isPureThrow width t then
    some {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      orFresh := sh.orFresh
      orFreshCell := sh.orFreshCell
    }
  -- 2. Write to a fresh local cell `c.value = u` where `c ∈ orFreshCell`.
  else if isFreshCellWrite width spec pre t then
    some {
      links := sh.links
      freshSpines := sh.freshSpines
      freshArr := sh.freshArr
      orFresh := sh.orFresh
      orFreshCell := sh.orFreshCell
    }
  -- 3. Dense in-bounds array element write (`ExpressionEffects.denseWriteSlot`).
  else if let some i := ExpressionEffects.denseWriteSlot G c.context stepK t then
    let frame := ExpressionEffects.elemWriteFrame i .keep
    let ev := mkRebaseEv spec pre some
    if stepFrameFitsSpec spec ev frame then
      some {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := sh.freshArr
        orFresh := sh.orFresh
        orFreshCell := sh.orFreshCell
      }
    else none
  -- 4. Direct field write (`ExpressionEffects.fieldWriteStep`).
  else if let some (i, f) := ExpressionEffects.fieldWriteStep G c.context t then
    let frame := ExpressionEffects.fieldWriteFrame i f
    let ev := mkRebaseEv spec pre some
    if stepFrameFitsSpec spec ev frame then
      let extOk := stepSpinesExtend frame
      let keepsC := extOk && stepKeepsCellKey frame
      some {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if extOk then sh.freshArr else []
        orFresh := if extOk then sh.orFresh else []
        orFreshCell := if keepsC then sh.orFreshCell else []
      }
    else none
  -- 5. General element write (`ExpressionEffects.elemWriteStep`).
  else if let some (i, δ) := ExpressionEffects.elemWriteStep G c.context t then
    let frame := ExpressionEffects.elemWriteFrame i δ
    let ev := mkRebaseEv spec pre some
    if stepFrameFitsSpec spec ev frame then
      let extOk := stepSpinesExtend frame
      some {
        links := sh.links
        freshSpines := sh.freshSpines
        freshArr := if extOk then sh.freshArr else []
        orFresh := if extOk then sh.orFresh else []
        orFreshCell := if extOk then sh.orFreshCell else []
      }
    else none
  -- 6. Call with checked derivation `deriv`.
  else match deriv with
  | some d =>
    if LocalConfinement.derivChecked G images codes sums c node stepK d &&
       ExpressionEffects.selectedOperands d then
      match ExpressionEffects.selectedEffect d with
      | some eff =>
        if callFitsSpec spec onThrow pre t eff then
          let extOk := stepSpinesExtend eff.schema.normal.frame
          let keepsC := extOk && stepKeepsCellKey eff.schema.normal.frame
          let outFA := if eff.schema.normal.freshRegionResult then [0] else []
          some {
            links := sh.links
            freshSpines := sh.freshSpines
            freshArr := outFA ++ (if extOk then sh.freshArr else [])
            orFresh := if extOk then sh.orFresh else []
            orFreshCell := if keepsC then sh.orFreshCell else []
          }
        else none
      | none => none
    else none
  | none => none

/-- Check whether `node` at label `l` passes the effect-spec check (and
`freshRegion` return check when `node.continuation = .ret`). -/
def checkNode (G : NormalGraph ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec) (onThrow : Bool)
    (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) : Bool :=
  let pre := tbl.at l
  let needExc := onThrow || node.handler.isSome
  match stepCheck G images codes sums spec needExc c node stepK deriv pre with
  | none => false
  | some post =>
    let retOk := match node.continuation with
      | .ret => !freshRegion || post.freshArr.contains 0
      | _ => true
    let normOk := (LocalConfinement.normalExits node).all fun (t, pushed) =>
      edgeOk spec post pushed t.mapping (tbl.at t.label)
    let handOk := match node.handler with
      | none => true
      | some t =>
        let dst := tbl.at t.label
        dst.freshSpines.isEmpty && dst.freshArr.isEmpty && dst.orFresh.isEmpty && dst.orFreshCell.isEmpty &&
        dst.links.all fun p =>
          match PointClaims.slot t.mapping p.1 with
          | 0 => false
          | j + 1 => pre.links.contains (j, p.2)
    retOk && normOk && handOk

theorem stepCheck_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec)
    (onThrow : Bool) (c : PointClaim ι) (node : Node)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (pre : SpecNode) :
    stepCheck (reassign G η) (images.reassign η) codes sums spec onThrow c node stepK deriv pre =
      stepCheck G images codes sums spec onThrow c node stepK deriv pre := by
  have hd : ∀ d, LocalConfinement.derivChecked (reassign G η) (images.reassign η) codes sums c node stepK d =
      LocalConfinement.derivChecked G images codes sums c node stepK d :=
    fun d => LocalConfinement.derivChecked_reassign G η images codes sums c node stepK d
  have h1 : ExpressionEffects.denseWriteSlot (reassign G η) c.context stepK node.expression =
      ExpressionEffects.denseWriteSlot G c.context stepK node.expression := rfl
  have h2 : ExpressionEffects.fieldWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.fieldWriteStep G c.context node.expression := rfl
  have h3 : ExpressionEffects.elemWriteStep (reassign G η) c.context node.expression =
      ExpressionEffects.elemWriteStep G c.context node.expression := rfl
  unfold stepCheck
  simp only [h1, h2, h3, hd]

theorem checkNode_reassign (G : NormalGraph ι) (η : MixedAssignment ι) (images : InstanceImageCheck G)
    (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (spec : CallEffects.EffectSpec)
    (onThrow : Bool) (freshRegion : Bool) (tbl : Table) (l : Nat)
    (node : Node) (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι)) :
    checkNode (reassign G η) (images.reassign η) codes sums spec onThrow freshRegion tbl l node c stepK deriv =
      checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv := by
  simp only [checkNode, stepCheck_reassign]

/-! ## Soundness of `checkNode` -/

private theorem steps_len_le : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → h.length ≤ h'.length
  | 0, _, _, _, _, .refl => Nat.le_refl _
  | _ + 1, _, _, _, _, .next hs hrest => Nat.le_trans (Footprints.step_length_le hs) (steps_len_le hrest)

private theorem steps_val_eq : ∀ {k : Nat} {h h' : Heap} {u v : Tm},
    isVal u = true → Steps k h u h' v → h' = h ∧ v = u
  | 0, _, _, _, _, _, .refl => ⟨rfl, rfl⟩
  | _ + 1, _, _, _, _, hu, .next hs _ => absurd hs (value_no_step hu)

private theorem inspect_steps_prefix : ∀ {k : Nat} {h h' : Heap} {t t' : Tm},
    Steps k h t h' t' → Purity.inspectTerm t = true → Confinement.HeapVals h → h.IsPrefix h'
  | 0, _, _, _, _, .refl, _, _ => List.prefix_refl _
  | _ + 1, _, _, _, _, .next hs hrest, hp, hh =>
    let ⟨hpref, hp'⟩ := Purity.inspect_step hs hp hh
    hpref.trans (inspect_steps_prefix hrest hp' (Confinement.step_heapVals hs hh))

private theorem post_nil_of_prefix {ρ : Env} {h h' : Heap} (hp : h.IsPrefix h') :
    Post [] ρ h h' := by
  obtain ⟨xs, rfl⟩ := hp
  refine ⟨by simp, fun l v hv => ?_⟩
  have hlt : l < h.length := (List.getElem?_eq_some_iff.mp hv).1
  exact ⟨v, by rw [List.getElem?_append_left hlt]; exact hv, .inl rfl⟩

private theorem throw_no_val : ∀ {k : Nat} {h h' : Heap} {a v : Tm},
    Steps k h (.throw a) h' v → isVal v = true → False
  | 0, _, _, _, _, .refl, hv => by simp [isVal] at hv
  | _ + 1, _, _, _, _, .next hs hrest, hv => by
    cases hs with
    | throwC _ => exact throw_no_val hrest hv

private theorem throw_inspect_prefix : ∀ {k : Nat} {h h' : Heap} {a t' : Tm},
    Steps k h (.throw a) h' t' → Purity.inspectTerm a = true → Confinement.HeapVals h → h.IsPrefix h'
  | 0, _, _, _, _, .refl, _, _ => List.prefix_refl _
  | _ + 1, _, _, _, _, .next hs hrest, hp, hh => by
    cases hs with
    | throwC hs1 =>
      obtain ⟨hpref, hp'⟩ := Purity.inspect_step hs1 hp hh
      exact hpref.trans (throw_inspect_prefix hrest hp' (Confinement.step_heapVals hs1 hh))

private theorem val_not_raises {v e : Tm} (hv : isVal v = true) (hr : Raises v e) : False := by
  cases v <;> cases hr <;> simp [isVal] at hv

private theorem writeCell_no_raises {k : Nat} {h h' : Heap} {c u t' e : Tm} {loc : Nat}
    (hc : isVal c = true) (hu : isVal u = true) (hlk : (fieldsOf c).lookup cellKey = some loc)
    (hst : Steps k h (.writeAt cellKey c u) h' t') (hraise : Raises t' e) : False := by
  cases c with
  | objAt fs cd oid =>
    simp only [fieldsOf] at hlk
    cases hst with
    | refl =>
      cases hraise with
      | writeC1 hr => exact val_not_raises hc hr
      | writeC2 _ hr => exact val_not_raises hu hr
    | next hs hrest =>
      cases hs with
      | writeC1 hs1 => exact absurd hs1 (value_no_step hc)
      | writeC2 _ hs2 => exact absurd hs2 (value_no_step hu)
      | writeField _ hfd _ =>
        cases hrest with
        | refl => cases hraise
        | next hs3 _ => exact absurd hs3 (value_no_step rfl)
  | _ => simp [fieldsOf] at hlk

/-- Every location in `R` at `initial` has `spec.bnd entry initial l = .keep`
when `specKeepsEntry spec R = true`. -/
private theorem specKeepsEntry_bnd {n₀ : Nat} {W₀ : WorldT n₀} {initial : Heap} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {spec : CallEffects.EffectSpec} (hwf : spec.wf = true)
    {R : EffectRegion} (hwfR : R.wf = true) (hk : specKeepsEntry spec R = true)
    {l : Nat} (hlt₀ : l < initial.length) (hm : R.mem entry initial l = true) :
    spec.bnd entry initial l = .keep := by
  simp only [specKeepsEntry, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨-, e₀, he₀, rfl, hk₀⟩, hall⟩ := hk
  have hmem_c : Change.keep ∈ spec.cov entry initial l :=
    List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, hm⟩, hk₀⟩
  have hall_k : ∀ c ∈ spec.cov entry initial l, c = .keep := by
    intro c hc
    obtain ⟨R', he', hm'⟩ : ∃ R', (R', c) ∈ spec.entries ∧ R'.mem entry initial l = true := by
      simpa [EffectSpec.cov] using hc
    rcases hall (R', c) he' with rfl | hdisj
    · rfl
    · have hwf' : R'.wf = true := List.all_eq_true.mp hwf (R', c) he'
      exact False.elim (EffectRegion.disjoint_sound hok₀ hρ₀ hρ₀ hwf' hwfR hdisj hlt₀ hm' hm)
  unfold EffectSpec.bnd
  cases hc : spec.cov entry initial l with
  | nil => rw [hc] at hmem_c; cases hmem_c
  | cons x xs =>
    have hle : (maxChanges (x :: xs)).le .keep = true :=
      maxChanges_le_of_all fun c hcm => by
        rw [hall_k c (by rw [hc]; exact hcm)]; rfl
    cases hm' : maxChanges (x :: xs) with
    | keep => exact hm'
    | _ => rw [hm'] at hle; cases hle

/-- Composing `spec.Holds entry initial h` with a callee's renamed `rsp.Holds entry h h'`
when `rsp.covers spec = true` and `spec` keeps every entry of `rsp` unchanged. -/
private theorem spec_compose_spec {n₀ : Nat} {W₀ : WorldT n₀} {initial h h' : Heap} {entry : Env}
    (hok₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    {spec rsp : CallEffects.EffectSpec} (hwf : spec.wf = true) (hwfR : rsp.wf = true)
    (hcov : rsp.covers spec = true)
    (hkeeps : rsp.entries.all (fun (r, δ) => δ == .keep && specKeepsEntry spec r) = true)
    (hprior : spec.Holds entry initial h) (hstep : rsp.Holds entry h h') :
    spec.Holds entry initial h' := by
  have hmem_eq : ∀ e ∈ rsp.entries, ∀ l < initial.length, e.1.mem entry h l = e.1.mem entry initial l := by
    intro ⟨R, δ⟩ hmem l hlt₀
    have hk := List.all_eq_true.mp hkeeps (R, δ) hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    have hwfE : R.wf = true := List.all_eq_true.mp hwfR (R, δ) hmem
    cases R with
    | reach x acc =>
      exact EffectSpec.reach_stable hok₀ hρ₀ hwfE
        (fun l' hlt' hm' => specKeepsEntry_bnd hok₀ hρ₀ hwf hwfE hk.2 hlt' hm') hprior l
    | base r =>
      have hst : (match (EffectRegion.base r) with
          | .reach _ _ | .base (.field _ _) | .base (.fields _) | .base .all => true
          | _ => false) = true := by
        have hke := hk.2
        simp only [specKeepsEntry, Bool.and_eq_true] at hke
        exact hke.1.1
      cases r with
      | field _ _ | fields _ => rfl
      | all =>
        have hltH : l < h.length := Nat.lt_of_lt_of_le hlt₀ hprior.1
        simp [EffectRegion.mem, Region.mem, hlt₀, hltH]
      | _ => simp at hst
  have hbnd_eq : ∀ l < initial.length, rsp.bnd entry h l = rsp.bnd entry initial l := by
    intro l hlt₀
    have hcov_eq : rsp.cov entry h l = rsp.cov entry initial l := by
      unfold EffectSpec.cov
      congr 1
      exact List.filter_congr fun e he => hmem_eq e he l hlt₀
    simp only [EffectSpec.bnd, hcov_eq]
  refine ⟨Nat.le_trans hprior.1 hstep.1, fun l v hv => ?_⟩
  have hlt₀ : l < initial.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨u, hu, h1⟩ := hprior.2 l v hv
  obtain ⟨w, hw, h2⟩ := hstep.2 l u hu
  rw [hbnd_eq l hlt₀] at h2
  refine ⟨w, hw, ?_⟩
  unfold EffectSpec.bnd at h2
  cases hrc : rsp.cov entry initial l with
  | cons c cs =>
    rw [hrc] at h2
    have hleK : (maxChanges (c :: cs)).le .keep = true := by
      refine maxChanges_le_of_all fun d hd => ?_
      have hdm : d ∈ rsp.cov entry initial l := by rw [hrc]; exact hd
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hdm
      obtain ⟨heR, -⟩ := List.mem_filter.mp he
      have hk := List.all_eq_true.mp hkeeps e heR
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      rw [hk.1]; rfl
    have heq := h2.mono hleK
    simp only [Change.Holds] at heq
    rw [heq]; exact h1
  | nil =>
    rw [hrc] at h2
    have hle : rsp.dflt.le (spec.bnd entry initial l) = true := by
      simp only [EffectSpec.covers, Bool.or_eq_true, beq_iff_eq] at hcov
      rcases hcov with rfl | hcov
      · rw [EffectSpec.bnd, hrc]; cases rsp.dflt <;> rfl
      · simp only [Bool.and_eq_true] at hcov
        obtain ⟨⟨-, hdflt⟩, h2c⟩ := hcov
        have hcls := intrinsicClasses_ok hok₀ hρ₀
        unfold EffectSpec.bnd
        cases hsc : spec.cov entry initial l with
        | nil => exact hdflt
        | cons d ds =>
          have hdMem : d ∈ spec.cov entry initial l := by rw [hsc]; exact .head _
          obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hdMem
          obtain ⟨he₂s, hm₂⟩ := List.mem_filter.mp he₂
          have h2e := List.all_eq_true.mp h2c e₂ he₂s
          simp only [Bool.or_eq_true, List.any_eq_true] at h2e
          rcases h2e with hdle | ⟨e₁, he₁, hsub⟩
          · exact change_le_trans_local hdle (maxChanges_ge_mem (.head _))
          · have hm₁ := EffectRegion.sub_sound hcls hsub hlt₀ hm₂
            have hmem₁ : e₁.2 ∈ rsp.cov entry initial l :=
              List.mem_map.mpr ⟨e₁, List.mem_filter.mpr ⟨he₁, hm₁⟩, rfl⟩
            rw [hrc] at hmem₁; cases hmem₁
    exact h1.trans hprior.1 (h2.mono hle)

private theorem callPosSlot_sound {t : Tm} {ρ : Env} {p s : Nat}
    (hs : callPosSlot t p = some s) :
    CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ t))
      (ExpressionEffects.actualsOf (instantiate 0 ρ t)) p = ρ s := by
  cases t with
  | invoke f recv args =>
    cases p with
    | zero =>
      cases recv with
      | var r =>
        simp only [callPosSlot, Option.some.injEq] at hs; subst hs
        simp [CallEffects.callEnv, ExpressionEffects.receiverOf, instantiate]
      | _ => simp [callPosSlot] at hs
    | succ p =>
      simp only [callPosSlot] at hs
      cases ha : args[p]? with
      | none => rw [ha] at hs; cases hs
      | some a =>
        rw [ha] at hs
        cases a with
        | var j =>
          simp only [Option.some.injEq] at hs; subst hs
          simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha]
        | _ => cases hs
  | construct f args =>
    cases p with
    | zero => simp [callPosSlot] at hs
    | succ p =>
      simp only [callPosSlot] at hs
      cases ha : args[p]? with
      | none => rw [ha] at hs; cases hs
      | some a =>
        rw [ha] at hs
        cases a with
        | var j =>
          simp only [Option.some.injEq] at hs; subst hs
          simp [CallEffects.callEnv, ExpressionEffects.actualsOf, instantiate, ha]
        | _ => cases hs
  | _ => cases p <;> simp [callPosSlot] at hs

private theorem callEnv_refsOk {n : Nat} {W : WorldT n} {t : Tm}
    (hr : RefsOk W t) :
    RootsOk W (CallEffects.callEnv (ExpressionEffects.receiverOf t) (ExpressionEffects.actualsOf t)) := by
  intro p
  cases p with
  | zero =>
    simp only [CallEffects.callEnv, ↓reduceIte]
    cases t with
    | invoke f recv args =>
      simp only [ExpressionEffects.receiverOf]
      intro ref hmem
      exact hr ref (by simp [refs, hmem])
    | _ => simp [ExpressionEffects.receiverOf, RefsOk, refs]
  | succ p =>
    simp only [CallEffects.callEnv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases t with
    | invoke f recv args =>
      simp only [ExpressionEffects.actualsOf]
      cases ha : args[p]? with
      | none => simp [List.getD_eq_getElem?_getD, ha, RefsOk, refs]
      | some a =>
        simp only [List.getD_eq_getElem?_getD, ha, Option.getD_some]
        intro ref hmem
        exact hr ref (by
          simp only [refs, List.mem_append]
          exact .inr (by
            have hsub : ∀ xs, a ∈ xs → ref ∈ refs a → ref ∈ refsArgs xs := by
              intro xs hx hrf
              induction xs with
              | nil => cases hx
              | cons y ys ih =>
                simp only [List.mem_cons] at hx
                simp only [refsArgs, List.mem_append]
                rcases hx with rfl | hx
                · exact .inl hrf
                · exact .inr (ih hx)
            exact hsub args (List.mem_of_getElem? ha) hmem))
    | construct f args =>
      simp only [ExpressionEffects.actualsOf]
      cases ha : args[p]? with
      | none => simp [List.getD_eq_getElem?_getD, ha, RefsOk, refs]
      | some a =>
        simp only [List.getD_eq_getElem?_getD, ha, Option.getD_some]
        intro ref hmem
        exact hr ref (by
          simp only [refs, List.mem_append]
          exact .inr (by
            have hsub : ∀ xs, a ∈ xs → ref ∈ refs a → ref ∈ refsArgs xs := by
              intro xs hx hrf
              induction xs with
              | nil => cases hx
              | cons y ys ih =>
                simp only [List.mem_cons] at hx
                simp only [refsArgs, List.mem_append]
                rcases hx with rfl | hx
                · exact .inl hrf
                · exact .inr (ih hx)
            exact hsub args (List.mem_of_getElem? ha) hmem))
    | _ => simp [ExpressionEffects.actualsOf, RefsOk, refs]

private theorem call_deriv_safePost {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι}
    {node : Node} {stepK : HeapKnowledge.Knowledge} {d : ProgramCertificates.Evidence ι}
    {eff : CallEffects.Effect} {ε : HeapKnowledge.EntryState} {ρ : Env} {s : TolerantFrames.IndexedHeap}
    (hdc : LocalConfinement.derivChecked G images codes sums c node stepK d = true)
    (hops : ExpressionEffects.selectedOperands d = true)
    (heff : ExpressionEffects.selectedEffect d = some eff)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (href : RefsOk s.W (instantiate 0 ρ node.expression)) :
    SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h) s.n s.W s.h
      (instantiate 0 ρ node.expression) := by
  simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
  obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
  have hs : SafePost (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
        (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
      (instantiate 0 ρ (ProgramCertificates.claim d).term) := by
    rcases Bool.or_eq_true_iff.mp htree with htree | hreq
    · exact ExpressionEffects.selected_sound d htree hops heff hcodes hsums
        (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
    · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound hcodes hsums d hreq
      rw [heff] at heff'; cases heff'
      exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
  rwa [hterm] at hs

private theorem call_deriv_safePostExc {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} {c : PointClaim ι}
    {node : Node} {stepK : HeapKnowledge.Knowledge} {d : ProgramCertificates.Evidence ι}
    {eff : CallEffects.Effect} {ε : HeapKnowledge.EntryState} {ρ : Env} {s : TolerantFrames.IndexedHeap}
    (hdc : LocalConfinement.derivChecked G images codes sums c node stepK d = true)
    (hops : ExpressionEffects.selectedOperands d = true)
    (heff : ExpressionEffects.selectedEffect d = some eff)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (he : EnvOk G c.context ρ s.n s.W) (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (href : RefsOk s.W (instantiate 0 ρ node.expression)) :
    SafePostExc (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h)
      (eff.callExc (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
        (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression)) s.h) s.n s.W s.h
      (instantiate 0 ρ node.expression) := by
  simp only [LocalConfinement.derivChecked, Bool.and_eq_true, beq_iff_eq] at hdc
  obtain ⟨⟨hterm, hctx⟩, htree⟩ := hdc
  have hs : SafePostExc (excOf G) (meaning G (ProgramCertificates.claim d).type)
      (eff.callPost (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
        (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim d).term)) s.h)
      (eff.callExc (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim d).term))
        (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim d).term)) s.h) s.n s.W s.h
      (instantiate 0 ρ (ProgramCertificates.claim d).term) := by
    rcases Bool.or_eq_true_iff.mp htree with htree | hreq
    · exact ExpressionEffects.selected_sound_exc d htree hops heff hcodes hsums
        (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) s.adm s.ok (by rw [hterm]; exact href)
    · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_exc hcodes hsums d hreq
      rw [heff] at heff'; cases heff'
      exact hs (PromiseCalls.envOk_intRefines hctx he hkS.2.2.2.2.2) hkS s.adm s.ok (by rw [hterm]; exact href)
  rwa [hterm] at hs

private theorem shift_links_ok {pre : SpecNode} {entry ρ : Env} {v : Val} {initial : Heap}
    (hl : ∀ p ∈ pre.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (ρ p.1)) :
    ∀ p ∈ pre.shift.links, HeapKnowledge.readPath initial (entry p.2.1) p.2.2 = some (push v ρ p.1) := by
  intro p hp
  obtain ⟨⟨j, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp
  exact hl (j, x, q) hm

private theorem shift_freshSpines_ok {pre : SpecNode} {ρ : Env} {v : Val} {initial : Heap}
    (hf : ∀ j ∈ pre.freshSpines, ∃ ls, ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c) :
    ∀ j ∈ pre.shift.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c, some c ∈ ls → initial.length ≤ c := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact hf j₀ hm

private theorem shift_freshArr_of_post {n : Nat} {W : WorldT n} {σ ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hp : Post Φ σ h h')
    (hfa : ∀ j ∈ pre.freshArr, FreshRegionAt initial.length h (ρ j)) :
    ∀ j ∈ pre.shift.freshArr, FreshRegionAt initial.length h' (push v ρ j) := by
  intro j hj
  obtain ⟨j₀, hm, rfl⟩ := List.mem_map.mp hj
  exact freshRegionAt_of_stepSpinesExtend hse hlen hok hσ hp (hfa j₀ hm)

private theorem shift_orFresh_of_post {n : Nat} {W : WorldT n} {σ entry ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hof : ∀ p ∈ pre.orFresh, OrFreshPath initial h (entry p.2.1) p.2.2 (ρ p.1)) :
    ∀ p ∈ pre.shift.orFresh, OrFreshPath initial h' (entry p.2.1) p.2.2 (push v ρ p.1) := by
  intro p hp'
  obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  exact orFreshPath_of_stepSpinesExtend hse hlen hok hσ (hρ j₀) hp (hof (j₀, x, q) hm)

private theorem shift_orFreshCell_of_post {n : Nat} {W : WorldT n} {σ entry ρ : Env} {v : Val}
    {initial h h' : Heap} {Φ : Footprint} {pre : SpecNode}
    (hse : stepSpinesExtend Φ = true) (hkc : stepKeepsCellKey Φ = true)
    (hlen : initial.length ≤ h.length)
    (hok : HeapOk n W h) (hσ : RootsOk W σ) (hρ : RootsOk W ρ) (hp : Post Φ σ h h')
    (hofc : ∀ p ∈ pre.orFreshCell,
      FreshObjectAt initial.length (ρ p.1) ∧
      ∃ loc u, (fieldsOf (ρ p.1)).lookup cellKey = some loc ∧
        h[loc]? = some u ∧ OrFreshPath initial h (entry p.2.1) p.2.2 u) :
    ∀ p ∈ pre.shift.orFreshCell,
      FreshObjectAt initial.length (push v ρ p.1) ∧
      ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
        h'[loc]? = some u ∧ OrFreshPath initial h' (entry p.2.1) p.2.2 u := by
  intro p hp'
  obtain ⟨⟨j₀, x, q⟩, hm, rfl⟩ := List.mem_map.mp hp'
  obtain ⟨hfo, loc, u, hlk, hget, hofu⟩ := hofc (j₀, x, q) hm
  have hu_refs : RefsOk W u := by
    cases hrj : ρ j₀ with
    | objAt fs cd oid =>
      rw [hrj] at hlk; simp only [fieldsOf] at hlk
      have hsr : SlotRole cellKey (roleAt W loc) := (hρ j₀) (.slot cellKey loc) (by
        rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk))
      cases hrl : roleAt W loc with
      | none => rw [hrl] at hsr; cases hsr
      | some role =>
        obtain ⟨w, hw, -, hwr⟩ := hok.2 loc role hrl
        rw [hget] at hw; cases hw; exact hwr
    | _ => rw [hrj] at hlk; simp [fieldsOf] at hlk
  have hget' : h'[loc]? = some u :=
    cellKey_kept_of_stepKeepsCellKey hkc hok hσ (hρ j₀) hlk hget hp
  exact ⟨hfo, loc, u, hlk, hget', orFreshPath_of_stepSpinesExtend hse hlen hok hσ hu_refs hp hofu⟩

/-- **Single-node soundness on normal return / normal exit**: if `checkNode` accepts
and `SpecAt` holds on entry to `l`, then after normal execution of `node.expression`
to `v` in `h'`, `spec.Holds entry initial h'` holds, `freshRegion` implies
`FreshRegionAt initial.length h' v` when `node.continuation = .ret`, and `SpecAt`
holds at every normal exit target. -/
theorem checkNode_sound_normal {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {v : Val} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρ s.n s.W) (hρ : RootsOk s.W ρ)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hval : isVal v = true)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' v) (hkn : k < s.n) :
    spec.Holds ε.env ε.heap h' ∧
    (node.continuation = .ret → freshRegion = true → FreshRegionAt ε.heap.length h' v) ∧
    ∀ t pushed, (t, pushed) ∈ LocalConfinement.normalExits node →
      SpecAt spec tbl ε.env ε.heap t.label (mapEnv t.mapping (if pushed then push v ρ else ρ)) h' := by
  unfold checkNode at hchk
  dsimp only at hchk
  cases hsc : stepCheck G images codes sums spec (onThrow || node.handler.isSome) c node stepK deriv (tbl.at l) with
  | none => rw [hsc] at hchk; cases hchk
  | some post =>
    rw [hsc] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨hretOk, hnormOk⟩, _⟩ := hchk
    have hlen_step : s.h.length ≤ h'.length := steps_len_le hsteps
    have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len hlen_step
    have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi =>
      (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1
    have hpost_core :
        spec.Holds ε.env ε.heap h' ∧
        (∀ p ∈ post.links, HeapKnowledge.readPath ε.heap (ε.env p.2.1) p.2.2 = some (push v ρ p.1)) ∧
        (∀ j ∈ post.freshSpines, ∃ ls, push v ρ j = .arr ls ∧ ∀ c', some c' ∈ ls → ε.heap.length ≤ c') ∧
        (∀ j ∈ post.freshArr, FreshRegionAt ε.heap.length h' (push v ρ j)) ∧
        (∀ p ∈ post.orFresh, OrFreshPath ε.heap h' (ε.env p.2.1) p.2.2 (push v ρ p.1)) ∧
        (∀ p ∈ post.orFreshCell,
          FreshObjectAt ε.heap.length (push v ρ p.1) ∧
          ∃ loc u, (fieldsOf (push v ρ p.1)).lookup cellKey = some loc ∧
            h'[loc]? = some u ∧ OrFreshPath ε.heap h' (ε.env p.2.1) p.2.2 u) := by
      unfold stepCheck at hsc
      dsimp only at hsc
      -- Branch 1: Pure / allocating
      by_cases h1 : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = true
      · rw [ite_eq_left h1] at hsc; cases hsc
        simp only [Bool.and_eq_true] at h1
        have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
          HeapExpressionRules.inspect_instantiate (d := 0) h1.1 (by simpa using h1.2) he
        have hpref : s.h.IsPrefix h' := inspect_steps_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
        have hpost_nil : Post [] ρ s.h h' := post_nil_of_prefix hpref
        have hholds' : spec.Holds ε.env ε.heap h' :=
          EffectSpec.compose_step hsat.holds hpost_nil (fun _ hm => by cases hm)
        have hse_nil : stepSpinesExtend [] = true := rfl
        have hkc_nil : stepKeepsCellKey [] = true := rfl
        have hsh_l := shift_links_ok (v := v) hsat.links
        have hsh_fs := shift_freshSpines_ok (v := v) hsat.freshSpines
        have hsh_fa := shift_freshArr_of_post (v := v) hse_nil hsat.len s.ok hρ hpost_nil hsat.freshArr
        have hsh_of := shift_orFresh_of_post (v := v) hse_nil hsat.len s.ok hρ hρ hpost_nil hsat.orFresh
        have hsh_ofc := shift_orFreshCell_of_post (v := v) hse_nil hkc_nil hsat.len s.ok hρ hρ hpost_nil hsat.orFreshCell
        have hvar_eq : ∀ j, node.expression = .var j → v = ρ j := by
          intro j heq
          have hjlt : j < c.context.length := by
            have := h1.2; rw [heq] at this; simpa [ProgramCertificates.checkScope] using this
          rw [heq] at hsteps; simp only [instantiate] at hsteps
          exact (steps_val_eq (hval_lt j hjlt) hsteps).2
        refine ⟨hholds', ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var j =>
              rw [hex] at hp
              obtain ⟨⟨j', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hjeq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hjeq; subst hjeq
              simpa [push, hvar_eq j' hex] using hsat.links (j', x, q) hmem
            | _ => rw [hex] at hp; cases hp
          · exact hsh_l p hp
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshSpines.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                simpa [push, hvar_eq i hex] using hsat.freshSpines i (List.contains_iff_mem.mp hc)
              · simp only [hc] at hj; cases hj
            | arrLit args =>
              rw [hex] at hj hsteps
              simp only [List.mem_singleton] at hj; subst hj
              simp only [instantiate] at hsteps
              obtain ⟨ls, rfl, hls⟩ := Confinement.steps_arrLit_fresh hsteps hval
              exact ⟨ls, rfl, fun c' hc' => Nat.le_trans hsat.len (hls c' hc').1⟩
            | _ => rw [hex] at hj; cases hj
          · exact hsh_fs j hj
        · intro j hj
          simp only [List.mem_append] at hj
          rcases hj with hj | hj
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hj
              by_cases hc : (tbl.at l).freshArr.contains i = true
              · simp only [hc, ↓reduceIte, List.mem_singleton] at hj; subst hj
                have hfr := freshRegionAt_of_stepSpinesExtend hse_nil hsat.len s.ok hρ hpost_nil
                  (hsat.freshArr i (List.contains_iff_mem.mp hc))
                simpa [push, hvar_eq i hex] using hfr
              · simp only [hc] at hj; cases hj
            | makeAt pr ks es =>
              rw [hex] at hj hsteps
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines (.makeAt pr ks es) = true
              · simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                cases pr with
                | absent =>
                  cases ks with
                  | cons k1 ks1 =>
                    cases ks1 with
                    | cons k2 ks2 =>
                      cases ks2 with
                      | nil =>
                        cases es with
                        | cons e1 es1 =>
                          cases es1 with
                          | cons e2 es2 =>
                            cases es2 with
                            | nil =>
                              cases e1 with
                              | var si =>
                                cases e2 with
                                | var pi =>
                                  simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true, beq_iff_eq,
                                    decide_eq_true_eq, List.contains_iff_mem] at hfa
                                  obtain ⟨⟨⟨rfl, rfl⟩, hsmem⟩, hpi⟩ := hfa
                                  obtain ⟨ls, hls_eq, hls_ge⟩ := hsat.freshSpines si hsmem
                                  have hst' : Steps k s.h (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.arr ls, ρ pi]) h' v := by
                                    simpa [instantiate, hls_eq] using hsteps
                                  exact steps_makeArrObj_freshRegion hsat.len hls_ge (hval_lt pi hpi) hval hst'
                                | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                              | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                          | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              · simp only [hfa] at hj; cases hj
            | letE a b =>
              rw [hex] at hj hsteps
              by_cases hfa : LocalConfinement.isFreshArrObjTerm c.context.length (tbl.at l).freshSpines (.letE a b) = true
              · simp only [hfa, ↓reduceIte, List.mem_singleton] at hj; subst hj
                cases a with
                | arrLit args =>
                  cases b with
                  | makeAt pr ks es =>
                    cases pr with
                    | absent =>
                      cases ks with
                      | cons k1 ks1 =>
                        cases ks1 with
                        | cons k2 ks2 =>
                          cases ks2 with
                          | nil =>
                            cases es with
                            | cons e1 es1 =>
                              cases es1 with
                              | cons e2 es2 =>
                                cases es2 with
                                | nil =>
                                  cases e1 with
                                  | var z =>
                                    cases z with
                                    | zero =>
                                      cases e2 with
                                      | var pi =>
                                        cases pi with
                                        | zero => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                        | succ pi =>
                                          simp only [LocalConfinement.isFreshArrObjTerm, Bool.and_eq_true,
                                            beq_iff_eq, decide_eq_true_eq] at hfa
                                          obtain ⟨⟨⟨rfl, rfl⟩, -⟩, hpi⟩ := hfa
                                          have hpi' : pi < c.context.length := by simpa using hpi
                                          have hsc_pi : Scoped 0 (ρ pi) :=
                                            (meaning_value (he.2 pi (c.context[pi]'hpi') (List.getElem?_eq_getElem hpi'))).2
                                          have hst' : Steps k s.h
                                              (.letE (.arrLit (instantiateArgs 0 ρ args))
                                                (.makeAt .absent [arraySpineKey, CallArguments.protoField] [.var 0, ρ pi])) h' v := by
                                            simpa [instantiate, Nat.add_comm] using hsteps
                                          exact steps_letArrObj_freshRegion hsat.len (hval_lt pi hpi') hsc_pi hval hst'
                                      | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                    | succ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                                | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                              | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                            | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                          | cons _ _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                        | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                      | nil => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                    | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                  | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
                | _ => simp [LocalConfinement.isFreshArrObjTerm] at hfa
              · simp only [hfa] at hj; cases hj
            | _ => rw [hex] at hj; simp [LocalConfinement.isFreshArrObjTerm] at hj
          · exact hsh_fa j hj
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              simp only [List.mem_append] at hp
              rcases hp with hp | hp
              · obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
                simp only [beq_iff_eq] at hieq; subst hieq
                have hof' := orFreshPath_of_stepSpinesExtend hse_nil hsat.len s.ok hρ (hρ i') hpost_nil
                  (hsat.orFresh (i', x, q) hmem)
                simpa [push, hvar_eq i' hex] using hof'
              · by_cases hsg : specSpinesGrow spec = true
                · simp only [hsg, ↓reduceIte] at hp
                  obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                  obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
                  simp only [beq_iff_eq] at hieq; subst hieq
                  have hrp := hsat.links (i', x, q) hmem
                  have hcf' := cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds'
                    (readPath_refsOk_local hok₀ (hρ₀ x) hrp)
                  rw [push, hvar_eq i' hex]
                  exact .inl ⟨hrp, hcf'⟩
                · simp only [Bool.not_eq_true] at hsg; simp [hsg] at hp
            | readAt k0 a0 =>
              rw [hex] at hp hsteps
              cases a0 with
              | var i =>
                by_cases hc : (k0 == cellKey && decide (i < c.context.length)) = true
                · simp only [hc, ↓reduceIte] at hp
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                  obtain ⟨rfl, hilt⟩ := hc
                  obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                  obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
                  simp only [beq_iff_eq] at hieq; subst hieq
                  obtain ⟨-, loc, u, hlk, hget, hofu⟩ := hsat.orFreshCell (i', x, q) hmem
                  simp only [instantiate] at hsteps
                  obtain ⟨hh_eq, rfl⟩ := steps_readCell (Confinement.heapVals_of_indexed s) (hval_lt i' hilt)
                    hlk hget hval hsteps
                  rw [hh_eq]; exact hofu
                · simp only [Bool.not_eq_true] at hc; simp [hc] at hp
              | _ => cases hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_of p hp
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with hp | hp
          · cases hex : node.expression with
            | var i =>
              rw [hex] at hp
              obtain ⟨⟨i', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
              obtain ⟨hmem, hieq⟩ := List.mem_filter.mp hfm
              simp only [beq_iff_eq] at hieq; subst hieq
              have hsh1 := hsh_ofc (i' + 1, x, q) (List.mem_map.mpr ⟨(i', x, q), hmem, rfl⟩)
              simpa [push, hvar_eq i' hex] using hsh1
            | makeAt pr ks es =>
              rw [hex] at hp hsteps
              cases pr with
              | absent =>
                cases ks with
                | cons k0 ks0 =>
                  cases ks0 with
                  | nil =>
                    cases es with
                    | cons e0 es0 =>
                      cases es0 with
                      | nil =>
                        cases e0 with
                        | var u =>
                          by_cases hc : (k0 == cellKey && decide (u < c.context.length)) = true
                          · simp only [hc, ↓reduceIte] at hp
                            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
                            obtain ⟨rfl, hult⟩ := hc
                            simp only [instantiate] at hsteps
                            obtain ⟨hfo, loc, hlk, hget⟩ := steps_makeCell_fresh hsat.len (hval_lt u hult) hval hsteps
                            simp only [List.mem_append] at hp
                            rcases hp with hp | hp
                            · obtain ⟨⟨u', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                              obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                              simp only [beq_iff_eq] at hueq; subst hueq
                              have hofu' := orFreshPath_of_stepSpinesExtend hse_nil hsat.len s.ok hρ (hρ u') hpost_nil
                                (hsat.orFresh (u', x, q) hmem)
                              exact ⟨hfo, loc, ρ u', hlk, hget, hofu'⟩
                            · by_cases hsg : specSpinesGrow spec = true
                              · simp only [hsg, ↓reduceIte] at hp
                                obtain ⟨⟨u', x, q⟩, hfm, rfl⟩ := List.mem_map.mp hp
                                obtain ⟨hmem, hueq⟩ := List.mem_filter.mp hfm
                                simp only [beq_iff_eq] at hueq; subst hueq
                                have hrp := hsat.links (u', x, q) hmem
                                have hcf' := cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds'
                                  (readPath_refsOk_local hok₀ (hρ₀ x) hrp)
                                exact ⟨hfo, loc, ρ u', hlk, hget, .inl ⟨hrp, hcf'⟩⟩
                              · simp only [Bool.not_eq_true] at hsg; simp [hsg] at hp
                          · simp only [Bool.not_eq_true] at hc; simp [hc] at hp
                        | _ => simp at hp
                      | cons _ _ => simp at hp
                    | nil => simp at hp
                  | cons _ _ => simp at hp
                | nil => simp at hp
              | _ => simp at hp
            | _ => rw [hex] at hp; cases hp
          · exact hsh_ofc p hp
      have h1f : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hsc
      -- Branch 1b: Pure throw (unreachable on normal return)
      by_cases h1b : isPureThrow c.context.length node.expression = true
      · cases hex : node.expression with
        | throw a =>
          rw [hex] at hsteps; simp only [instantiate] at hsteps
          exact absurd hval (fun hv => throw_no_val hsteps hv)
        | _ => rw [hex] at h1b; simp [isPureThrow] at h1b
      have h1bf : isPureThrow c.context.length node.expression = false := Bool.eq_false_iff.mpr h1b
      simp only [h1bf, Bool.false_eq_true, ↓reduceIte] at hsc
      -- Branch 2: Fresh local cell write `c.value = u`
      by_cases h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true
      · simp only [h2, ↓reduceIte] at hsc; cases hsc
        cases hex : node.expression with
        | writeAt k0 e1 e2 =>
          cases e1 with
          | var ci =>
            cases e2 with
            | var ui =>
              rw [hex] at h2
              simp only [isFreshCellWrite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                List.any_eq_true, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h2
              obtain ⟨⟨⟨⟨rfl, hclt⟩, hult⟩, ⟨⟨ci', x0, q0⟩, hcmem, hcieq⟩⟩, hall_u⟩ := h2
              subst hcieq
              obtain ⟨hfo_c, loc, w0, hlk_c, hget_c, -⟩ := hsat.orFreshCell (ci', x0, q0) hcmem
              rw [hex] at hsteps; simp only [instantiate] at hsteps
              obtain ⟨hh', rfl⟩ := steps_writeCell (hval_lt ci' hclt) (hval_lt ui hult) hlk_c hval hsteps
              have hloc_ge : ε.heap.length ≤ loc := hfo_c.2 loc (by
                cases hrc : ρ ci' with
                | objAt fs cd oid =>
                  rw [hrc] at hlk_c
                  simp only [fieldsOf] at hlk_c
                  simp only [ownOf, List.mem_map]
                  exact ⟨(cellKey, loc), mem_of_lookup_some hlk_c, rfl⟩
                | _ => rw [hrc] at hlk_c; simp [fieldsOf] at hlk_c)
              have hholds' : spec.Holds ε.env ε.heap h' := by
                refine ⟨by rw [hh']; simpa using hsat.len, fun m mv hmv => ?_⟩
                have hmlt : m < ε.heap.length := (List.getElem?_eq_some_iff.mp hmv).1
                have hne : loc ≠ m := by omega
                obtain ⟨u0, hu0, hch⟩ := hsat.holds.2 m mv hmv
                exact ⟨u0, by rw [hh', List.getElem?_set_ne hne]; exact hu0, hch⟩
              have hpost_cell : Post [(.field ci' cellKey, .any)] ρ s.h h' := by
                refine ⟨by rw [hh']; simp, fun m mv hmv => ?_⟩
                by_cases hmeq : loc = m
                · subst hmeq
                  have hltm : loc < s.h.length := (List.getElem?_eq_some_iff.mp hmv).1
                  refine ⟨ρ ui, by rw [hh', List.getElem?_set_self hltm], .inr ⟨(.field ci' cellKey, .any),
                    .head _, by simpa [Region.mem] using hlk_c, trivial⟩⟩
                · exact ⟨mv, by rw [hh', List.getElem?_set_ne hmeq]; exact hmv, .inl rfl⟩
              have hse_cell : stepSpinesExtend [(.field ci' cellKey, .any)] = true := rfl
              refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
                shift_freshArr_of_post hse_cell hsat.len s.ok hρ hpost_cell hsat.freshArr,
                shift_orFresh_of_post hse_cell hsat.len s.ok hρ hρ hpost_cell hsat.orFresh, ?_⟩
              intro p hp
              obtain ⟨⟨j₀, x', q'⟩, hmem', rfl⟩ := List.mem_map.mp hp
              obtain ⟨hfo', loc', w', hlk', hget', hof'⟩ := hsat.orFreshCell (j₀, x', q') hmem'
              by_cases hleq : loc = loc'
              · subst hleq
                have hltl : loc < s.h.length := (List.getElem?_eq_some_iff.mp hget').1
                refine ⟨hfo', loc, ρ ui, hlk', by rw [hh', List.getElem?_set_self hltl], ?_⟩
                rcases hall_u (j₀, x', q') hmem' with (hfu | hofu) | ⟨hsg, hlu⟩
                · have hfr := freshRegionAt_of_stepSpinesExtend hse_cell hsat.len s.ok hρ hpost_cell
                    (hsat.freshArr ui hfu)
                  have hfr' := hsat.freshArr ui hfu
                  exact .inr ⟨hfr.freshAt.ifSpine, hfr.freshCells (hfr'.noDescriptorSpine (hρ ui))⟩
                · exact orFreshPath_of_stepSpinesExtend hse_cell hsat.len s.ok hρ (hρ ui) hpost_cell
                    (hsat.orFresh (ui, x', q') hofu)
                · have hrp := hsat.links (ui, x', q') hlu
                  exact .inl ⟨hrp, cellsFrom_of_specSpinesGrow hsg hok₀ hρ₀ hwf hholds'
                    (readPath_refsOk_local hok₀ (hρ₀ x') hrp)⟩
              · have hw'_refs : RefsOk s.W w' := by
                  cases hrj : ρ j₀ with
                  | objAt fs cd oid =>
                    rw [hrj] at hlk'; simp only [fieldsOf] at hlk'
                    have hsr : SlotRole cellKey (roleAt s.W loc') := (hρ j₀) (.slot cellKey loc') (by
                      rw [hrj]; exact TolerantFrames.Reach.slot_mem_refs (mem_of_lookup_some hlk'))
                    cases hrl : roleAt s.W loc' with
                    | none => rw [hrl] at hsr; cases hsr
                    | some role =>
                      obtain ⟨w1, hw1, -, hwr⟩ := s.ok.2 loc' role hrl
                      rw [hget'] at hw1; cases hw1; exact hwr
                  | _ => rw [hrj] at hlk'; simp [fieldsOf] at hlk'
                refine ⟨hfo', loc', w', hlk', by rw [hh', List.getElem?_set_ne hleq]; exact hget',
                  orFreshPath_of_stepSpinesExtend hse_cell hsat.len s.ok hρ hw'_refs hpost_cell hof'⟩
            | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
          | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
        | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
      have h2f : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hsc
      -- Branch 3: Dense in-bounds array element write
      cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
      | some i =>
        rw [h3] at hsc; dsimp only at hsc
        split at hsc
        · rename_i hfit
          cases hsc
          have hspe := ExpressionEffects.denseWriteSlot_sound h3 he s.ok hkS hsafe
          have hpost : Post (ExpressionEffects.elemWriteFrame i .keep) ρ s.h h' :=
            GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn hsteps hval
          have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
          have hholds' := stepFrameFitsSpec_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb hfit
          have hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
          have hkc : stepKeepsCellKey (ExpressionEffects.elemWriteFrame i .keep) = true := rfl
          exact ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines,
            shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr,
            shift_orFresh_of_post hse hsat.len s.ok hρ hρ hpost hsat.orFresh,
            shift_orFreshCell_of_post hse hkc hsat.len s.ok hρ hρ hpost hsat.orFreshCell⟩
        · cases hsc
      | none =>
        rw [h3] at hsc; dsimp only at hsc
        -- Branch 4: Direct field write
        cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
        | some ifp =>
          obtain ⟨i, f⟩ := ifp
          rw [h4] at hsc; dsimp only at hsc
          split at hsc
          · rename_i hfit
            cases hsc
            have hspe := ExpressionEffects.fieldWriteStep_sound h4 he s.ok hsafe
            have hpost : Post (ExpressionEffects.fieldWriteFrame i f) ρ s.h h' :=
              (GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn hsteps hval).1
            have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
            have hholds' := stepFrameFitsSpec_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb hfit
            refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, ?_⟩
            · intro j hj
              by_cases hse : stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hse, ↓reduceIte] at hj
                exact shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr j hj
              · simp only [hse] at hj; cases hj
            · intro p hp
              by_cases hse : stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) = true
              · simp only [hse, ↓reduceIte] at hp
                exact shift_orFresh_of_post hse hsat.len s.ok hρ hρ hpost hsat.orFresh p hp
              · simp only [hse] at hp; cases hp
            · intro p hp
              by_cases hkc : (stepSpinesExtend (ExpressionEffects.fieldWriteFrame i f) &&
                  stepKeepsCellKey (ExpressionEffects.fieldWriteFrame i f)) = true
              · simp only [hkc, ↓reduceIte] at hp
                simp only [Bool.and_eq_true] at hkc
                exact shift_orFreshCell_of_post hkc.1 hkc.2 hsat.len s.ok hρ hρ hpost hsat.orFreshCell p hp
              · simp only [hkc] at hp; cases hp
          · cases hsc
        | none =>
          rw [h4] at hsc; dsimp only at hsc
          -- Branch 5: General element write
          cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
          | some idp =>
            obtain ⟨i, δ⟩ := idp
            rw [h5] at hsc; dsimp only at hsc
            split at hsc
            · rename_i hfit
              cases hsc
              have hspe := ExpressionEffects.elemWriteStep_sound h5 he s.ok hsafe
              have hpost : Post (ExpressionEffects.elemWriteFrame i δ) ρ s.h h' :=
                (GraphCode.returnsPost_of_safePost (HeapObservations.SafePostExc.post hspe) k h' v hkn hsteps hval).1
              have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hρ hwf hsat (fun _ _ h => Option.some.inj h ▸ rfl)
              have hholds' := stepFrameFitsSpec_sound hok₀ hρ₀ s.ok hρ hroles hwf hsat.holds hpost hreb hfit
              have hkc : stepKeepsCellKey (ExpressionEffects.elemWriteFrame i δ) = true := by
                cases δ <;> rfl
              refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, ?_⟩
              · intro j hj
                by_cases hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hse, ↓reduceIte] at hj
                  exact shift_freshArr_of_post hse hsat.len s.ok hρ hpost hsat.freshArr j hj
                · simp only [hse] at hj; cases hj
              · intro p hp
                by_cases hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hse, ↓reduceIte] at hp
                  exact shift_orFresh_of_post hse hsat.len s.ok hρ hρ hpost hsat.orFresh p hp
                · simp only [hse] at hp; cases hp
              · intro p hp
                by_cases hse : stepSpinesExtend (ExpressionEffects.elemWriteFrame i δ) = true
                · simp only [hse, ↓reduceIte] at hp
                  exact shift_orFreshCell_of_post hse hkc hsat.len s.ok hρ hρ hpost hsat.orFreshCell p hp
                · simp only [hse] at hp; cases hp
            · cases hsc
          | none =>
            rw [h5] at hsc; dsimp only at hsc
            -- Branch 6: Call with checked derivation `deriv`
            cases hd : deriv with
            | none => rw [hd] at hsc; cases hsc
            | some d =>
              rw [hd] at hsc; dsimp only at hsc
              split at hsc
              · rename_i hdc_ops
                simp only [Bool.and_eq_true] at hdc_ops
                cases heff : ExpressionEffects.selectedEffect d with
                | none => rw [heff] at hsc; cases hsc
                | some eff =>
                  rw [heff] at hsc; dsimp only at hsc
                  split at hsc
                  · rename_i hcf
                    cases hsc
                    have hsp_call := call_deriv_safePost hdc_ops.1 hdc_ops.2 heff hcodes hsums he hkS href
                    have hcp := GraphCode.returnsPost_of_safePost hsp_call k h' v hkn hsteps hval
                    let σ := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
                      (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression))
                    have hσ_ok : RootsOk s.W σ := callEnv_refsOk href
                    have hpost : Post eff.schema.normal.frame σ s.h h' :=
                      CallEffects.Effect.callPost_within hcp
                    simp only [callFitsSpec, Bool.and_eq_true, Bool.or_eq_true] at hcf
                    have hholds' : spec.Holds ε.env ε.heap h' := by
                      rcases hcf.1 with hsm | hsf
                      · cases hcsp : eff.spec with
                        | none => rw [hcsp] at hsm; cases hsm
                        | some csp =>
                          rw [hcsp] at hsm
                          simp only [Bool.and_eq_true] at hsm
                          obtain ⟨⟨⟨⟨_, _⟩, hwfR⟩, hcov⟩, hkeeps⟩ := hsm
                          have hsub : ∀ p x, calleeSub (tbl.at l) node.expression p = some x → ε.env x = σ p := by
                            intro p x hsub
                            simp only [calleeSub, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hsub
                            obtain ⟨sl, hsl, ⟨sl', x', q'⟩, hfind, hxeq⟩ := hsub
                            subst hxeq
                            have hpred := List.find?_some hfind
                            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hpred
                            obtain ⟨rfl, rfl⟩ := hpred
                            have hrp := hsat.links (sl', x', []) (List.mem_of_find?_eq_some hfind)
                            simp only [HeapKnowledge.readPath, Option.some.injEq] at hrp
                            rw [hrp]; exact (callPosSlot_sound hsl).symm
                          have hstep_sp := EffectSpec.holds_renameM hsub (CallEffects.Effect.callPost_spec hcsp hcp)
                          exact spec_compose_spec hok₀ hρ₀ hwf hwfR hcov hkeeps hsat.holds hstep_sp
                      · have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hσ_ok hwf hsat
                          (fun p sl hsl => callPosSlot_sound hsl)
                        exact stepFrameFitsSpec_sound hok₀ hρ₀ s.ok hσ_ok hroles hwf hsat.holds hpost hreb hsf
                    refine ⟨hholds', shift_links_ok hsat.links, shift_freshSpines_ok hsat.freshSpines, ?_, ?_, ?_⟩
                    · intro j hj
                      simp only [List.mem_append] at hj
                      rcases hj with hj | hj
                      · by_cases hfr_res : eff.schema.normal.freshRegionResult = true
                        · simp only [hfr_res, ↓reduceIte, List.mem_singleton] at hj; subst hj
                          obtain ⟨sp, ls, hsp, hge, hls, hcs⟩ := CallEffects.Effect.callPost_freshRegion hfr_res hcp
                          exact ⟨sp, ls, hsp, Nat.le_trans hsat.len hge, hls, fun c' hc' => Nat.le_trans hsat.len (hcs c' hc')⟩
                        · simp only [hfr_res] at hj; cases hj
                      · by_cases hse : stepSpinesExtend eff.schema.normal.frame = true
                        · simp only [hse, ↓reduceIte] at hj
                          exact shift_freshArr_of_post hse hsat.len s.ok hσ_ok hpost hsat.freshArr j hj
                        · simp only [hse] at hj; cases hj
                    · intro p hp
                      by_cases hse : stepSpinesExtend eff.schema.normal.frame = true
                      · simp only [hse, ↓reduceIte] at hp
                        exact shift_orFresh_of_post hse hsat.len s.ok hσ_ok hρ hpost hsat.orFresh p hp
                      · simp only [hse] at hp; cases hp
                    · intro p hp
                      by_cases hkc : (stepSpinesExtend eff.schema.normal.frame &&
                          stepKeepsCellKey eff.schema.normal.frame) = true
                      · simp only [hkc, ↓reduceIte] at hp
                        simp only [Bool.and_eq_true] at hkc
                        exact shift_orFreshCell_of_post hkc.1 hkc.2 hsat.len s.ok hσ_ok hρ hpost hsat.orFreshCell p hp
                      · simp only [hkc] at hp; cases hp
                  · cases hsc
              · cases hsc
    obtain ⟨hholds', hlinks', hfs', hfa', hof', hofc'⟩ := hpost_core
    refine ⟨hholds', ?_, ?_⟩
    · intro hret hfr
      rw [hret] at hretOk
      simp only [hfr, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hretOk
      simpa [push] using hfa' 0 hretOk
    · intro t pushed hmem
      have hedge := List.all_eq_true.mp hnormOk (t, pushed) hmem
      obtain ⟨m, hm, U, hWext, hvref⟩ := safe_steps_world hkn hsteps hsafe
      have hroots : RootsOk U (push v ρ) := fun j => match j with
        | 0 => hvref
        | j + 1 => RefsOk_mono hWext (RefsOk_trunc hm (hρ j))
      exact specAt_edge hedge hwf hok₀ hρ₀ hroots hholds' hlen' hlinks' hfs' hfa' hof' hofc'

/-- **Single-node soundness on exceptional exit**: when `node.expression` raises
`e` in `h'`, `onThrow = true` or `node.handler.isSome = true` implies
`spec.Holds entry initial h'`, and when `node.handler = some t`, `SpecAt` holds
at the handler target `t.label`. -/
theorem checkNode_sound_handler {G : NormalGraph ι} {images : InstanceImageCheck G}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    {spec : CallEffects.EffectSpec} {onThrow freshRegion : Bool} {tbl : Table} {l : Nat}
    {node : Node} {c : PointClaim ι} {stepK : HeapKnowledge.Knowledge}
    {deriv : Option (ProgramCertificates.Evidence ι)}
    {n₀ : Nat} {W₀ : WorldT n₀} {ε : HeapKnowledge.EntryState}
    {ρ : Env} {s : TolerantFrames.IndexedHeap} {h' : Heap} {t' e : Tm} {k : Nat}
    (hchk : checkNode G images codes sums spec onThrow freshRegion tbl l node c stepK deriv = true)
    (hwf : spec.wf = true)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hok₀ : HeapOk n₀ W₀ ε.heap) (hρ₀ : RootsOk W₀ ε.env)
    (hroles : RolesPreserved W₀ s.W)
    (he : EnvOk G c.context ρ s.n s.W)
    (hkS : HeapKnowledge.Holds stepK ε ρ s.h)
    (hsat : SpecAt spec tbl ε.env ε.heap l ρ s.h)
    (hsafe : Safe (excOf G) (meaning G c.type) s.n s.W s.h (instantiate 0 ρ node.expression))
    (href : RefsOk s.W (instantiate 0 ρ node.expression))
    (hraise : Raises t' e)
    (hsteps : Steps k s.h (instantiate 0 ρ node.expression) h' t') (hkn : k < s.n) :
    ((onThrow = true ∨ node.handler.isSome = true) → spec.Holds ε.env ε.heap h') ∧
    ∀ t, node.handler = some t →
      SpecAt spec tbl ε.env ε.heap t.label (mapEnv t.mapping (push e ρ)) h' := by
  unfold checkNode at hchk
  dsimp only at hchk
  cases hsc : stepCheck G images codes sums spec (onThrow || node.handler.isSome) c node stepK deriv (tbl.at l) with
  | none => rw [hsc] at hchk; cases hchk
  | some post =>
    rw [hsc] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨_, _⟩, hhandOk⟩ := hchk
    have hlen' : ε.heap.length ≤ h'.length := Nat.le_trans hsat.len (steps_len_le hsteps)
    have hval_lt : ∀ i, i < c.context.length → isVal (ρ i) = true := fun i hi =>
      (meaning_value (he.2 i (c.context[i]'hi) (List.getElem?_eq_getElem hi))).1
    have hholds_exc : (onThrow || node.handler.isSome) = true → spec.Holds ε.env ε.heap h' := by
      intro hneed
      unfold stepCheck at hsc
      dsimp only at hsc
      by_cases h1 : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = true
      · simp only [Bool.and_eq_true] at h1
        have hinst : Purity.inspectTerm (instantiate 0 ρ node.expression) = true :=
          HeapExpressionRules.inspect_instantiate (d := 0) h1.1 (by simpa using h1.2) he
        have hpref := inspect_steps_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
        exact EffectSpec.compose_step hsat.holds (post_nil_of_prefix (ρ := ρ) hpref) (fun _ hm => by cases hm)
      have h1f : (Purity.inspectTerm node.expression && ProgramCertificates.checkScope c.context.length node.expression) = false :=
        Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hsc
      by_cases h1b : isPureThrow c.context.length node.expression = true
      · cases hex : node.expression with
        | throw a =>
          rw [hex] at h1b hsteps
          simp only [isPureThrow, Bool.and_eq_true] at h1b
          simp only [instantiate] at hsteps
          have hinst : Purity.inspectTerm (instantiate 0 ρ a) = true :=
            HeapExpressionRules.inspect_instantiate (d := 0) h1b.1 (by simpa using h1b.2) he
          have hpref := throw_inspect_prefix hsteps hinst (Confinement.heapVals_of_indexed s)
          exact EffectSpec.compose_step hsat.holds (post_nil_of_prefix (ρ := ρ) hpref) (fun _ hm => by cases hm)
        | _ => rw [hex] at h1b; simp [isPureThrow] at h1b
      have h1bf : isPureThrow c.context.length node.expression = false := Bool.eq_false_iff.mpr h1b
      simp only [h1bf, Bool.false_eq_true, ↓reduceIte] at hsc
      by_cases h2 : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = true
      · cases hex : node.expression with
        | writeAt k0 e1 e2 =>
          cases e1 with
          | var ci =>
            cases e2 with
            | var ui =>
              rw [hex] at h2 hsteps
              simp only [isFreshCellWrite, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                List.any_eq_true] at h2
              obtain ⟨⟨⟨⟨rfl, hclt⟩, hult⟩, ⟨⟨ci', x0, q0⟩, hcmem, hcieq⟩⟩, _⟩ := h2
              subst hcieq
              obtain ⟨-, loc, _, hlk, -, -⟩ := hsat.orFreshCell (ci', x0, q0) hcmem
              simp only [instantiate] at hsteps
              exact False.elim (writeCell_no_raises (hval_lt ci' hclt) (hval_lt ui hult) hlk hsteps hraise)
            | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
          | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
        | _ => rw [hex] at h2; simp [isFreshCellWrite] at h2
      have h2f : isFreshCellWrite c.context.length spec (tbl.at l) node.expression = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hsc
      cases h3 : ExpressionEffects.denseWriteSlot G c.context stepK node.expression with
      | some i =>
        have hspe := ExpressionEffects.denseWriteSlot_sound h3 he s.ok hkS hsafe
        have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn hsteps hraise
        rw [heq]; exact hsat.holds
      | none =>
        rw [h3] at hsc; dsimp only at hsc
        cases h4 : ExpressionEffects.fieldWriteStep G c.context node.expression with
        | some ifp =>
          have hspe := ExpressionEffects.fieldWriteStep_sound h4 he s.ok hsafe
          have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn hsteps hraise
          rw [heq]; exact hsat.holds
        | none =>
          rw [h4] at hsc; dsimp only at hsc
          cases h5 : ExpressionEffects.elemWriteStep G c.context node.expression with
          | some idp =>
            have hspe := ExpressionEffects.elemWriteStep_sound h5 he s.ok hsafe
            have heq : h' = s.h := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn hsteps hraise
            rw [heq]; exact hsat.holds
          | none =>
            rw [h5] at hsc; dsimp only at hsc
            cases hd : deriv with
            | none => rw [hd] at hsc; cases hsc
            | some d =>
              rw [hd] at hsc; dsimp only at hsc
              split at hsc
              · rename_i hdc_ops
                simp only [Bool.and_eq_true] at hdc_ops
                cases heff : ExpressionEffects.selectedEffect d with
                | none => rw [heff] at hsc; cases hsc
                | some eff =>
                  rw [heff] at hsc; dsimp only at hsc
                  split at hsc
                  · rename_i hcf
                    have hspe := call_deriv_safePostExc hdc_ops.1 hdc_ops.2 heff hcodes hsums he hkS href
                    have hce := GraphCode.raisesPost_of_safePostExc hspe k h' t' e hkn hsteps hraise
                    let σ := CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ node.expression))
                      (ExpressionEffects.actualsOf (instantiate 0 ρ node.expression))
                    have hσ_ok : RootsOk s.W σ := callEnv_refsOk href
                    have hpost : Post eff.schema.exceptional.frame σ s.h h' :=
                      CallEffects.Effect.callExc_exitFrame hce
                    simp only [callFitsSpec, Bool.and_eq_true, Bool.or_eq_true, hneed, Bool.not_true,
                      Bool.false_or] at hcf
                    have hreb := mkRebaseEv_ok hok₀ hρ₀ s.ok hσ_ok hwf hsat
                      (fun p sl hsl => callPosSlot_sound hsl)
                    exact stepFrameFitsSpec_sound hok₀ hρ₀ s.ok hσ_ok hroles hwf hsat.holds hpost hreb hcf.2
                  · cases hsc
              · cases hsc
    refine ⟨fun h => hholds_exc (Bool.or_eq_true_iff.mpr h), fun t ht => ?_⟩
    have hh' : spec.Holds ε.env ε.heap h' := hholds_exc (by simp [ht])
    rw [ht] at hhandOk
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hhandOk
    obtain ⟨⟨⟨⟨hfs, hfa⟩, hof⟩, hofc⟩, hlinks⟩ := hhandOk
    refine ⟨hh', hlen', ?_, (fun j hj => by rw [hfs] at hj; cases hj),
      (fun j hj => by rw [hfa] at hj; cases hj),
      (fun p hp => by rw [hof] at hp; cases hp),
      (fun p hp => by rw [hofc] at hp; cases hp)⟩
    intro p hp
    have h1 := hlinks p hp
    cases hs : PointClaims.slot t.mapping p.1 with
    | zero => rw [hs] at h1; cases h1
    | succ j =>
      rw [hs] at h1
      have hmem := List.contains_iff_mem.mp h1
      simpa [mapEnv, hs, push] using hsat.links (j, p.2) hmem

end Check

/-! ## Untrusted `Table` proposer -/

section Propose
variable {ι : Type} [DecidableEq ι]

def listInterP {α : Type} [BEq α] (a b : List α) : List α :=
  a.filter b.contains

def mergeSpecNode (spec : CallEffects.EffectSpec) (a b : SpecNode) : SpecNode :=
  let orFreshA := (a.orFresh ++ (if specSpinesGrow spec then a.links else [])).eraseDups
  let orFreshB := (b.orFresh ++ (if specSpinesGrow spec then b.links else [])).eraseDups
  let orFresh :=
    ((orFreshA.filter fun (j, x, q) => orFreshB.contains (j, x, q) || b.freshArr.contains j) ++
     (orFreshB.filter fun (j, _, _) => a.freshArr.contains j)).eraseDups
  { links := listInterP a.links b.links
    freshSpines := listInterP a.freshSpines b.freshSpines
    freshArr := listInterP a.freshArr b.freshArr
    orFresh := orFresh
    orFreshCell := listInterP a.orFreshCell b.orFreshCell }

def mapOutSpec (post : SpecNode) (pushed : Bool) (m : Mapping) (dstWidth : Nat) : SpecNode :=
  let src := fun j =>
    let k := PointClaims.slot m j
    if pushed then k else k + 1
  let slots := List.range dstWidth
  { links := slots.flatMap fun j =>
      (post.links.filter (·.1 == src j)).map fun (_, x, q) => (j, x, q)
    freshSpines := slots.filter fun j => post.freshSpines.contains (src j)
    freshArr := slots.filter fun j => post.freshArr.contains (src j)
    orFresh := slots.flatMap fun j =>
      (post.orFresh.filter (·.1 == src j)).map fun (_, x, q) => (j, x, q)
    orFreshCell := slots.flatMap fun j =>
      (post.orFreshCell.filter (·.1 == src j)).map fun (_, x, q) => (j, x, q) }

def mapHandlerSpec (pre : SpecNode) (m : Mapping) (dstWidth : Nat) : SpecNode :=
  let slots := List.range dstWidth
  { links := slots.flatMap fun j =>
      match PointClaims.slot m j with
      | 0 => []
      | k + 1 => (pre.links.filter (·.1 == k)).map fun (_, x, q) => (j, x, q) }

/-- Inspect the callee type of a call expression in `c.context` to predict
whether its normal frame keeps spines extending, keeps `cellKey`, and produces
a fresh plain array region. Untrusted: `checkNode` checks the actual selected
effect. -/
def callEffectHints (G : NormalGraph ι) (c : PointClaim ι) (t : Tm) : Bool × Bool × Bool :=
  let effectsOfTy (F : Ty ι) : List CallEffects.Effect :=
    (expand G F).flatMap fun cl => match cl with
      | .arrs a v => a.map (·.effect) ++ v.map (·.effect)
      | .callable _ _ a v _ => a.map (·.effect) ++ v.map (·.effect)
      | _ => []
  let fromClause (k : PropKey) (cl : PositiveNormalization.Clause (Ty ι)) : List CallEffects.Effect :=
    let fromMethods (ms : List (MethodMembers.Sig (Ty ι))) : List CallEffects.Effect :=
      (ms.filter (·.key == k)).flatMap fun m => m.calls.map (·.effect) ++ m.rests.map (·.effect)
    let fromViews (vs : List (PropKey × Ty ι)) : List CallEffects.Effect :=
      (vs.filter (·.1 == k)).flatMap fun (_, vty) => effectsOfTy vty
    let fromStored (fs : List (PropKey × StorageRole × Ty ι)) : List CallEffects.Effect :=
      (fs.filter (·.1 == k)).flatMap fun (_, _, vty) => effectsOfTy vty
    match cl with
    | .refs f r v _ ms _ _ => fromMethods ms ++ fromViews v ++ fromStored f ++ r.flatMap fromStored
    | .dict f r v _ _ ms _ _ _ => fromMethods ms ++ fromViews v ++ fromStored f ++ r.flatMap fromStored
    | .callable f r _ _ ms => fromMethods ms ++ fromStored f ++ r.flatMap fromStored
    | _ => []
  let effectsOfField (objTy : Ty ι) (k : PropKey) : List CallEffects.Effect :=
    (expand G objTy).flatMap fun cl =>
      let own := fromClause k cl
      let proto := match cl with
        | .refs _ _ v _ _ _ _ | .dict _ _ v _ _ _ _ _ _ =>
          (v.filter (·.1 == CallArguments.protoField)).flatMap fun (_, pty) =>
            (expand G pty).flatMap (fromClause k)
        | _ => []
      own ++ proto
  let effs : List CallEffects.Effect := match t with
    | .invoke (.var fi) _ _ => match c.context[fi]? with | some F => effectsOfTy F | none => []
    | .construct (.var fi) _ => match c.context[fi]? with | some F => effectsOfTy F | none => []
    | .invoke (.readAt k (.var obj)) _ _ => match c.context[obj]? with | some O => effectsOfField O k | none => []
    | _ => []
  if effs.isEmpty then (false, false, false)
  else
    let extOk := effs.any fun e => stepSpinesExtend e.schema.normal.frame
    let keepsC := effs.any fun e => stepSpinesExtend e.schema.normal.frame && stepKeepsCellKey e.schema.normal.frame
    let freshRes := effs.any fun e => e.schema.normal.freshRegionResult
    (extOk, keepsC, freshRes)

def proposeStep (G : NormalGraph ι) (spec : CallEffects.EffectSpec)
    (c : PointClaim ι) (node : Node) (pre : SpecNode) : SpecNode :=
  let width := c.context.length
  let sh := pre.shift
  let t := node.expression
  if Purity.inspectTerm t && ProgramCertificates.checkScope width t then
    let outLinks := match t with
      | .var j => (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | _ => []
    let outFreshSpines := match t with
      | .var j => if pre.freshSpines.contains j then [0] else []
      | .arrLit _ => [0]
      | _ => []
    let outFreshArr := match t with
      | .var j => if pre.freshArr.contains j then [0] else []
      | _ => if LocalConfinement.isFreshArrObjTerm width pre.freshSpines t then [0] else []
    let outOrFresh := match t with
      | .var j =>
        ((pre.orFresh.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)) ++
        (if specSpinesGrow spec then (pre.links.filter (·.1 == j)).map fun (_, x, q) => (0, x, q) else [])
      | .readAt k (.var j) =>
        if k == cellKey && j < width then
          (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
        else []
      | _ => []
    let outOrFreshCell := match t with
      | .var j => (pre.orFreshCell.filter (·.1 == j)).map fun (_, x, q) => (0, x, q)
      | .makeAt .absent [k] [.var u] =>
        if k == cellKey && u < width then
          ((pre.orFresh.filter (·.1 == u)).map fun (_, x, q) => (0, x, q)) ++
          (if specSpinesGrow spec then (pre.links.filter (·.1 == u)).map fun (_, x, q) => (0, x, q) else [])
        else []
      | _ => []
    { links := outLinks ++ sh.links
      freshSpines := outFreshSpines ++ sh.freshSpines
      freshArr := outFreshArr ++ sh.freshArr
      orFresh := outOrFresh ++ sh.orFresh
      orFreshCell := outOrFreshCell ++ sh.orFreshCell }
  else if isPureThrow width t then
    sh
  else if isFreshCellWrite width spec pre t then
    sh
  else if let some (i, f) := ExpressionEffects.fieldWriteStep G c.context t then
    let frame := ExpressionEffects.fieldWriteFrame i f
    let extOk := stepSpinesExtend frame
    let keepsC := extOk && stepKeepsCellKey frame
    { links := sh.links
      freshSpines := sh.freshSpines
      freshArr := if extOk then sh.freshArr else []
      orFresh := if extOk then sh.orFresh else []
      orFreshCell := if keepsC then sh.orFreshCell else [] }
  else if let some (i, δ) := ExpressionEffects.elemWriteStep G c.context t then
    let extOk := stepSpinesExtend (ExpressionEffects.elemWriteFrame i δ)
    { links := sh.links
      freshSpines := sh.freshSpines
      freshArr := if extOk then sh.freshArr else []
      orFresh := if extOk then sh.orFresh else []
      orFreshCell := if extOk then sh.orFreshCell else [] }
  else
    let (extOk, keepsC, freshRes) := callEffectHints G c t
    { links := sh.links
      freshSpines := sh.freshSpines
      freshArr := (if freshRes then [0] else []) ++ (if extOk then sh.freshArr else [])
      orFresh := if extOk then sh.orFresh else []
      orFreshCell := if keepsC then sh.orFreshCell else [] }

/-- Propose an untrusted `Table` for checking `spec` on `(P, claims, start)` via
bounded greatest-fixed-point propagation from `start`. -/
def proposeTable (G : NormalGraph ι) (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (spec : CallEffects.EffectSpec) : Table := Id.run do
  let n := P.length
  let mut reached : Array Bool := Array.replicate n false
  let mut nodes : Array SpecNode := Array.replicate n {}
  if start < n then
    let startWidth := match claims[start]? with | some c => c.context.length | none => 0
    let initLinks := (List.range startWidth).map fun i => (i, i, [])
    reached := reached.set! start true
    nodes := nodes.set! start { links := initLinks }
  let maxIters := n * 4 + 8
  for _ in List.range maxIters do
    let mut changed := false
    for l in List.range n do
      if reached.getD l false then
        match P[l]?, claims[l]? with
        | some node, some cl =>
          let pre := nodes.getD l {}
          let post := proposeStep G spec cl node pre
          for (t, pushed) in LocalConfinement.normalExits node do
            if t.label < n then
              let dstWidth := match claims[t.label]? with | some dc => dc.context.length | none => 0
              let cand := mapOutSpec post pushed t.mapping dstWidth
              if !reached.getD t.label false then
                reached := reached.set! t.label true
                nodes := nodes.set! t.label cand
                changed := true
              else
                let old := nodes.getD t.label {}
                let merged := mergeSpecNode spec old cand
                if merged != old then
                  nodes := nodes.set! t.label merged
                  changed := true
          match node.handler with
          | none => pure ()
          | some t =>
            if t.label < n then
              let dstWidth := match claims[t.label]? with | some dc => dc.context.length | none => 0
              let cand := mapHandlerSpec pre t.mapping dstWidth
              if !reached.getD t.label false then
                reached := reached.set! t.label true
                nodes := nodes.set! t.label cand
                changed := true
              else
                let old := nodes.getD t.label {}
                let merged : SpecNode := { links := listInterP old.links cand.links }
                if merged != old then
                  nodes := nodes.set! t.label merged
                  changed := true
        | _, _ => pure ()
    if !changed then break
  return { nodes }

end Propose

end Verification.EffectSpecCheck



