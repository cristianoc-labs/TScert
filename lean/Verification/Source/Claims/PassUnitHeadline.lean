module

public import Verification.Source.Claims.PassUnitSafe
public import Verification.Programs.TolerantFramesSinglePassSound
import all Verification.Source.SourceRequests
import all Verification.Source.Claims.Json

@[expose] public section

/-! # The single pass's unit theorem: the headline

`member_safe`: a member `passGroup` accepts is safe. `passUnit_safe`
(PassUnitInferred): from
mode 8's exact acceptance condition of a unit, every member of its group is
safe, under the graph-level hypotheses `RunSound` and `RunKeepsSummaries`
(H3, `PassGroupChecks`, proved in PassUnitMemberRun;
docs/SINGLE-PASS-THEOREM.md). -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore
open PositiveCertificates (InstanceImageCheck)
open HeapExpressionRules (Checker)
open CertificateProducer (Answered)

/-- A file's checked summaries are sound at its frozen store's graph and
image check, for a request over that store (proved). -/
theorem summaries_of_checked {f : FilePlans} {r : Req f} (ht : r.types = f.F.store)
    {sums : List (ProgramCertificates.ReadSummary (EquationStore.CheckedLabel f.F.equations f.F.primitive))}
    (h : summariesChecked r sums = true) :
    ProgramCertificates.SummariesSound (StoreView.graph f.F.store) (StoreView.images f.F.store) sums := by
  simp only [summariesChecked, Bool.and_eq_true] at h
  have hs := ProgramCertificates.checkReadSummaries_sound h.2
  have key : ∀ t : EquationStore.Checked f.F.equations f.F.primitive, t = f.F.store →
      ProgramCertificates.SummariesSound (StoreView.graph t) (StoreView.images t) sums →
      ProgramCertificates.SummariesSound (StoreView.graph f.F.store) (StoreView.images f.F.store) sums := by
    rintro t rfl h; exact h
  exact key r.types ht hs

private inductive NonPolyMain {σ ι : Type} [Labels ι] [StoreView σ ι]
    (G : NormalGraph ι) (I : InstanceImageCheck G) (r : SourceRequest σ ι)
    (codes : CodeEntry ι → Bool) (a : Answered G) : Prop where
  | direct (c : RunCall G I) (after a_fc : Answered G) :
      r.poly = none →
      FreshCodesAccepted G I codes c.freshCodes a a_fc →
      MainCall r c codes .ordinary a_fc → c.bound = mainBound r → regionOf c.regional = regionalSpec r →
      specOf c.effectSpec = specGoalOf r →
      c.Accepts after → summariesChecked r after.summaries.toList = true → NonPolyMain G I r codes a
  | fallback (c₁ : RunCall G I) (a₁ a_fc : Answered G) :
      r.poly = none →
      r.fresh = false →
      FreshCodesAccepted G I codes c₁.freshCodes a a_fc →
      MainCall r c₁ codes .ordinary a_fc → c₁.bound = none →
      regionOf c₁.regional = some (r.footprint, [], r.onThrow) → specOf c₁.effectSpec = specGoalOf r →
      c₁.Accepts a₁ →
      summariesChecked r a₁.summaries.toList = true →
      (r.regional = none ∨ ∃ (c₂ : RunCall G I) (a₂ : Answered G),
        c₂.freshCodes = c₁.freshCodes ∧ MainCall r c₂ codes .ordinary a_fc ∧
        c₂.bound = none ∧ regionOf c₂.regional = regionalSpec r ∧ specOf c₂.effectSpec = specGoalOf r ∧
        c₂.Accepts a₂ ∧ summariesChecked r a₂.summaries.toList = true) →
      NonPolyMain G I r codes a
  | regionalSpec (Φ : Footprints.Closed) (regions : List Footprints.ArgumentSpineRegion)
      (c : RunCall G I) (after a_fc : Answered G) :
      r.poly = none → r.regional = some (Φ, regions) → r.fresh = false → r.freshRegion = false → r.freshObj = false →
      r.effectSpec = none → r.footprint = .top → r.onThrow = false →
      FreshCodesAccepted G I codes c.freshCodes a a_fc →
      MainCall r c codes .ordinary a_fc → c.bound = none → c.regional = none →
      specOf c.effectSpec = some (CallEffects.EffectSpec.ofFootprint (Φ.fp ++ regions.map Footprints.ArgumentSpineRegion.entry),
        r.stated.any (·.onThrow), false, false, {}) →
      c.Accepts after → summariesChecked r after.summaries.toList = true →
      NonPolyMain G I r codes a
  | closedSpec (c : RunCall G I) (after a_fc : Answered G) :
      r.poly = none → r.regional = none → r.fresh = false → r.confinedEntry = {} →
      r.effectSpec = none →
      FreshCodesAccepted G I codes c.freshCodes a a_fc →
      MainCall r c codes .ordinary a_fc → c.bound = none → c.regional = none →
      specOf c.effectSpec = some (CallEffects.EffectSpec.ofFootprint r.footprint.fp, r.onThrow, r.freshRegion, r.freshObj, {}) →
      c.Accepts after → summariesChecked r after.summaries.toList = true →
      NonPolyMain G I r codes a

/-- **An unqualified member is safe** (proved, under `RunSound` and
`RunKeepsSummaries`): its codes accepted in order make a sound table
(`codesAccepted_sound`), each code's guarantee gives its assertions
(`codesAccepted_guarantees`), and its main graph accepted gives safety, the
footprint (by its bound, its purity or the regional fallback), the
postcondition, the stated regions and the assertions. -/
theorem ordinary_requestSafe {f : FilePlans} {r : Req f}
    {acceptedCodes : List (CodeRequest (EquationStore.CheckedLabel f.F.equations f.F.primitive) × Nat)}
    {a₀ a₁ : Answered (StoreView.graph f.F.store)}
    (hrun : RunSound (EquationStore.CheckedLabel f.F.equations f.F.primitive))
    (hkeep : RunKeepsSummaries (EquationStore.CheckedLabel f.F.equations f.F.primitive))
    (htypes : r.types = f.F.store)
    (hq : r.qualification = none)
    (hregs : ∀ Φ regions, r.regional = some (Φ, regions) → r.async = false ∧ r.fresh = false ∧
      GraphCode.ArgumentPathTracking.checkEntryFields (RequestJson.graph r.toRequest) r.inputs regions = true)
    (hcov : ∀ p ∈ r.codes.zipIdx, p ∈ acceptedCodes ∨
      ((codeHintsAt r p.2).requirements = [] ∧ RequestJson.asyncAdmits p.1.async p.1.entry.row.effect = true))
    (hcodes : CodesAccepted (StoreView.graph f.F.store) (StoreView.images f.F.store) r [] acceptedCodes a₀ a₁)
    (hmain : MainAccepted (StoreView.graph f.F.store) (StoreView.images f.F.store) r
      (GraphCode.admits (acceptedCodes.map (·.1.entry))) a₁) :
    RequestSafe r := by
  have hadm : ∀ η, r.Admits η := fun η => by simp [SourceRequest.Admits, hq]
  have hnone : ProgramCertificates.CodesSound (StoreView.graph f.F.store) (GraphCode.admits []) := by
    intro c hc; simp [GraphCode.admits] at hc
  have hnonpoly_req : NonPolyMain (StoreView.graph f.F.store) (StoreView.images f.F.store) r
      (GraphCode.admits (acceptedCodes.map (·.1.entry))) a₁ → RequestSafe r := by
    intro hnpm
    have hpolyNone : r.poly = none := by
      cases hnpm with
      | direct _ _ _ hp _ _ _ _ _ _ _ => exact hp
      | fallback _ _ _ hp _ _ _ _ _ _ _ _ _ => exact hp
      | regionalSpec _ _ _ _ _ hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hp
      | closedSpec _ _ _ hp _ _ _ _ _ _ _ _ _ _ _ => exact hp
    have primary : ∃ (c : RunCall (StoreView.graph f.F.store) (StoreView.images f.F.store))
        (after a_fc : Answered (StoreView.graph f.F.store)),
        FreshCodesAccepted (StoreView.graph f.F.store) (StoreView.images f.F.store)
          (GraphCode.admits (acceptedCodes.map (·.1.entry))) c.freshCodes a₁ a_fc ∧
        MainCall r c (GraphCode.admits (acceptedCodes.map (·.1.entry))) .ordinary a_fc ∧
        c.Accepts after ∧ summariesChecked r after.summaries.toList = true := by
      cases hnpm with
      | direct c after a_fc _ hfc hm _ _ _ hacc hs => exact ⟨c, after, a_fc, hfc, hm, hacc, hs⟩
      | fallback c₁ a₂ a_fc _ _ hfc hm _ _ _ hacc hs _ => exact ⟨c₁, a₂, a_fc, hfc, hm, hacc, hs⟩
      | regionalSpec _ _ c after a_fc _ _ _ _ _ _ _ _ hfc hm _ _ _ hacc hs => exact ⟨c, after, a_fc, hfc, hm, hacc, hs⟩
      | closedSpec c after a_fc _ _ _ _ _ hfc hm _ _ _ hacc hs => exact ⟨c, after, a_fc, hfc, hm, hacc, hs⟩
    obtain ⟨c, after, a_fc, hfc_acc, hm, hacc, hs⟩ := primary
    have hsums := summaries_of_checked htypes hs
    have hsub_fc : ∀ s ∈ a_fc.summaries.toList, s ∈ after.summaries.toList := by
      intro s hs'
      obtain ⟨-, -, -, -, -, -, -, -, -, hans, -, -, -⟩ := hm
      obtain ⟨⟨counts, trace, hres⟩, -⟩ := hacc
      have := hkeep _ _ c s (hans ▸ hs')
      rwa [hres] at this
    have hsub : ∀ s ∈ a₁.summaries.toList, s ∈ after.summaries.toList :=
      fun s hs' => hsub_fc s (freshCodesAccepted_keeps hkeep hfc_acc s hs')
    have htable : ProgramCertificates.CodesSound (StoreView.graph f.F.store)
        (GraphCode.admits (acceptedCodes.map (·.1.entry))) := by
      have := codesAccepted_sound hrun hkeep hsums hcodes hsub hnone
      rwa [List.nil_append] at this
    have hcodeG := codesAccepted_guarantees hrun hkeep hsums hcodes hsub hnone
    have guarantee : ∀ (c' : RunCall (StoreView.graph f.F.store) (StoreView.images f.F.store))
        (after' a_fc' : Answered (StoreView.graph f.F.store)),
        FreshCodesAccepted (StoreView.graph f.F.store) (StoreView.images f.F.store)
          (GraphCode.admits (acceptedCodes.map (·.1.entry))) c'.freshCodes a₁ a_fc' →
        MainCall r c' (GraphCode.admits (acceptedCodes.map (·.1.entry))) .ordinary a_fc' →
        c'.Accepts after' → summariesChecked r after'.summaries.toList = true →
        (∀ Φ regions exc, regionOf c'.regional = some (Φ, regions, exc) →
          GraphCode.ArgumentPathTracking.checkEntryFields (StoreView.graph f.F.store) r.inputs regions = true) →
        GraphGuarantee (StoreView.graph f.F.store) (fun _ => True) r.program r.start r.goal r.inputs
          r.entrySeparation r.entryIndices r.assertions c'.bound r.ensures (regionOf c'.regional)
          (specOf c'.effectSpec) (Verification.TolerantFrames.Target.publicEntryOf c'.confinement)
          (Verification.TolerantFrames.Target.preservesPublicOf c'.confinement)
          (Verification.TolerantFrames.Target.modConfinedOf c'.confinement) := by
      intro c' after' a_fc' hfc' hm' hacc' hs' hreg'
      have hsums' := summaries_of_checked htypes hs'
      have hsub' : ∀ s ∈ a_fc'.summaries.toList, s ∈ after'.summaries.toList := by
        intro s hs0
        obtain ⟨-, -, -, -, -, -, -, -, -, hans', -, -, -⟩ := hm'
        obtain ⟨⟨counts', trace', hres'⟩, -⟩ := hacc'
        have := hkeep _ _ c' s (hans' ▸ hs0)
        rwa [hres'] at this
      have hfcS := freshCodesAccepted_sound hrun hkeep htable hsums' hfc' hsub'
      exact main_guarantee hrun hm' .ordinary htable hfcS hacc' hsums' hreg'
    have stated : ∀ (c' : RunCall (StoreView.graph f.F.store) (StoreView.images f.F.store)),
        regionOf c'.regional = regionalSpec r → ∀ Φ regions exc, regionOf c'.regional = some (Φ, regions, exc) →
          GraphCode.ArgumentPathTracking.checkEntryFields (StoreView.graph f.F.store) r.inputs regions = true := by
      intro c' hc' Φ regions exc h
      rw [hc'] at h
      simp only [regionalSpec, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨Φ', regions'⟩, hr, rfl, rfl, -⟩ := h
      exact (hregs _ _ hr).2.2
    have fallbackRegions : ∀ (c' : RunCall (StoreView.graph f.F.store) (StoreView.images f.F.store)),
        regionOf c'.regional = some (r.footprint, [], r.onThrow) → ∀ Φ regions exc,
          regionOf c'.regional = some (Φ, regions, exc) →
          GraphCode.ArgumentPathTracking.checkEntryFields (StoreView.graph f.F.store) r.inputs regions = true := by
      intro c' hc' Φ regions exc h
      rw [hc'] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact checkEntryFields_nil _ _
    have noRegions : ∀ (c' : RunCall (StoreView.graph f.F.store) (StoreView.images f.F.store)),
        c'.regional = none → ∀ Φ regions exc, regionOf c'.regional = some (Φ, regions, exc) →
          GraphCode.ArgumentPathTracking.checkEntryFields (StoreView.graph f.F.store) r.inputs regions = true := by
      intro c' hc' _ _ _ h; rw [hc'] at h; cases h
    have hprimary : ∃ (bound : Option RunBound)
        (regional : Option (Footprints.Closed × List Footprints.ArgumentSpineRegion × Bool))
        (es : Option (CallEffects.EffectSpec × Bool × Bool × Bool × EffectSpecCheck.ConfinedEntry))
        (pub : Option (List Nat)) (pp : Option Nat) (mc : List Nat),
        (pub = none ∨ pub = r.publicEntry) ∧
        (r.preservesPublic = true → pp = some (r.inputs.length - r.siblings.length) ∧ ∀ i ∈ mc, i ∈ r.confinedEntry.modOwned) ∧
        GraphGuarantee (StoreView.graph f.F.store) (fun _ => True) r.program
          r.start r.goal r.inputs r.entrySeparation r.entryIndices r.assertions bound r.ensures regional es pub pp mc := by
      cases hnpm with
      | direct c after a_fc _ hfc hm _ hreg _ hacc hs => exact ⟨_, _, _, _, _, _, hm.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2, guarantee c after a_fc hfc hm hacc hs (stated c hreg)⟩
      | fallback c₁ a₂ a_fc _ _ hfc hm _ hreg _ hacc hs _ => exact ⟨_, _, _, _, _, _, hm.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2, guarantee c₁ a₂ a_fc hfc hm hacc hs (fallbackRegions c₁ hreg)⟩
      | regionalSpec _ _ c after a_fc _ _ _ _ _ _ _ _ hfc hm _ hreg _ hacc hs =>
        exact ⟨_, _, _, _, _, _, hm.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2, guarantee c after a_fc hfc hm hacc hs (noRegions c hreg)⟩
      | closedSpec c after a_fc _ _ _ _ _ hfc hm _ hreg _ hacc hs =>
        exact ⟨_, _, _, _, _, _, hm.2.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.2, guarantee c after a_fc hfc hm hacc hs (noRegions c hreg)⟩
    obtain ⟨bound, regional, es, pub, pp, mc, hpubSub, hppSub, g⟩ := hprimary
    refine ⟨fun _ η _ n W h ρ he hpub hρ => g.safe η trivial n W h ρ he (ModuleOwnership.PublicEntryHolds.of_sub hpubSub hpub) (program_source_refsOk g.source W) hρ,
      ?_, ?_, ?_,
      fun _ η _ n W h ρ he hpub hρ => g.asserted η trivial n W h ρ he (ModuleOwnership.PublicEntryHolds.of_sub hpubSub hpub) (program_source_refsOk g.source W) hρ,
      ?_, ?_, (fun pe hp => by rw [hpolyNone] at hp; cases hp),
      fun hpp η n W h L d he hpub hce href =>
        have hmc : ∀ i ∈ mc, ∀ k loc, (k, loc) ∈ Footprints.fieldsOf (envOf L d i) → isConfined W loc = true := by
          intro i hi k loc hkl
          rcases hce.1 i ((hppSub hpp).2 i hi) k loc hkl with hge | hcf
          · have href_loc : Ref.slot k loc ∈ refs (envOf L d i) := by
              cases hval : envOf L d i <;> rw [hval] at hkl <;> simp [Footprints.fieldsOf] at hkl
              rename_i fs desc id
              have hmem : Ref.slot k loc ∈ objRefs fs id :=
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(k, loc), hkl, rfl⟩)
              cases desc <;> simp [refs, hmem]
            have hlt : loc < h.length := by
              have hlen : (entries W).length = h.length := by
                have := he.2.2.2.2.1.1; simp only [toList, List.length_map] at this; exact this.symm
              have hok := href i (.slot k loc) href_loc
              simp only [RefOk] at hok
              have hsome : roleAt W loc ≠ none := by intro hn; rw [hn] at hok; exact hok
              have hltW : loc < (entries W).length := by
                cases hget : (entries W)[loc]? with
                | none => exact absurd (by simp [roleAt, List.getElem?_eq_none_iff.mp hget]) hsome
                | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
              omega
            omega
          · exact hcf
        g.preservesPub (r.inputs.length - r.siblings.length) (hppSub hpp).1 _ _ (program_nodes r.program)
          η trivial n W h L d r.comp he (ModuleOwnership.PublicEntryHolds.of_sub hpubSub hpub) hmc (gotoOf_refsOk g.source href)⟩
    · intro heffect η n W h L d he hpub href hvalues hd
      cases hnpm with
      | direct c after a_fc _ hfc hm hb hreg _ hacc hs =>
        have g' := guarantee c after a_fc hfc hm hacc hs (stated c hreg)
        rw [hb] at g'
        exact footprint_of_bound g' heffect η n W h L d he (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub) href hvalues hd
      | fallback c₁ a₂ a_fc _ hfr hfc hm _ hreg _ hacc hs _ =>
        have g' := guarantee c₁ a₂ a_fc hfc hm hacc hs (fallbackRegions c₁ hreg)
        rw [hreg] at g'
        exact footprint_of_fallback g' hfr η n W h L d he (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub) href
      | regionalSpec _ _ _ _ _ _ _ hfr _ _ _ hfp hot _ _ _ _ _ _ _ =>
        rcases heffect with h | h | h
        · exact absurd hfp h
        · rw [hot] at h; cases h
        · rw [hfr] at h; cases h
      | closedSpec c after a_fc _ _ hfr _ _ hfc hm _ hreg hsp hacc hs =>
        have g' := guarantee c after a_fc hfc hm hacc hs (noRegions c hreg)
        have hsd := g'.specd _ _ _ _ {} hsp _ _ (program_nodes r.program) η trivial n W h L d r.comp he
          (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub)
          (EffectSpecCheck.ConfinedEntry.holdsAlways_empty h W (envOf L d)) (gotoOf_refsOk g'.source href)
        refine HeapObservations.SafePostExc.weaken (fun h' _ hq => ?_) (fun h' hq hot => ?_) hsd
        · exact ⟨Footprints.Closed.holds_iff.mpr (Footprints.Closed.post_iff.mp
            ((CallEffects.EffectSpec.holds_base_keep_iff r.footprint.fp (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h').mp hq.1)),
            fun hf => by rw [hfr] at hf; cases hf⟩
        · exact Footprints.Closed.holds_iff.mpr (Footprints.Closed.post_iff.mp
            ((CallEffects.EffectSpec.holds_base_keep_iff r.footprint.fp (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h').mp (hq hot)))
    · intro _ hne η n W h L d he hpub href
      exact g.ensured hne _ _ (program_nodes r.program) η trivial n W h L d r.comp he
        (ModuleOwnership.PublicEntryHolds.of_sub hpubSub hpub) (gotoOf_refsOk g.source href)
    · intro Φ regions hr η n W h L d he hpub href
      have hspec : regionalSpec r = some (Φ, regions, r.stated.any (·.onThrow)) := by
        simp [regionalSpec, hr]
      cases hnpm with
      | direct c after a_fc _ hfc hm _ hreg _ hacc hs =>
        have g' := guarantee c after a_fc hfc hm hacc hs (stated c hreg)
        exact g'.regionally Φ regions _ (hreg.trans hspec) _ _ (program_nodes r.program) η trivial n W h L d r.comp he
          (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub) (gotoOf_refsOk g'.source href)
      | fallback _ _ a_fc _ _ hfc _ _ _ _ _ _ hrest =>
        rcases hrest with hnone' | ⟨c₂, a₂, hfc_eq, hm, _, hreg, _, hacc, hs⟩
        · rw [hnone'] at hr; cases hr
        · have g' := guarantee c₂ a₂ a_fc (hfc_eq ▸ hfc) hm hacc hs (stated c₂ hreg)
          exact g'.regionally Φ regions _ (hreg.trans hspec) _ _ (program_nodes r.program) η trivial n W h L d r.comp he
            (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub) (gotoOf_refsOk g'.source href)
      | regionalSpec Φ' regions' c after a_fc _ hr' _ _ _ _ _ _ hfc hm _ hreg hsp hacc hs =>
        rw [hr] at hr'; cases hr'
        have g' := guarantee c after a_fc hfc hm hacc hs (noRegions c hreg)
        have hsd := g'.specd _ _ _ _ {} hsp _ _ (program_nodes r.program) η trivial n W h L d r.comp he
          (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub)
          (EffectSpecCheck.ConfinedEntry.holdsAlways_empty h W (envOf L d)) (gotoOf_refsOk g'.source href)
        refine HeapObservations.SafePostExc.weaken (fun h' _ hq => ?_) (fun h' hq hot => ?_) hsd
        · exact Footprints.ArgumentSpineRegionsWithin.iff_post.mpr
            ((CallEffects.EffectSpec.holds_base_keep_iff _ (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h').mp hq.1)
        · exact Footprints.ArgumentSpineRegionsWithin.iff_post.mpr
            ((CallEffects.EffectSpec.holds_base_keep_iff _ (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h').mp (hq hot))
      | closedSpec _ _ _ _ hregNone _ _ _ _ _ _ _ _ _ _ =>
        rw [hregNone] at hr; cases hr
    · intro ci q hci η n W h ρ he hρ l k hk j h' ρ' hj hreach
      have hmem : (q, ci) ∈ r.codes.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hci
      rcases hcov (q, ci) hmem with hacc_c | ⟨hreq_nil, _⟩
      · exact (hcodeG (q, ci) hacc_c).asserted η trivial n W h ρ he trivial
          (program_source_refsOk (hcodeG (q, ci) hacc_c).source W) hρ l k hk j h' ρ' hj hreach
      · simp only [hreq_nil] at hk; cases hk
    · have hspecRun : ∀ sp ot fr fo ce, specGoalOf r = some (sp, ot, fr, fo, ce) →
          ∀ η n W h (L : List Tm) (d : Tm),
            EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
              (envOf L d) n W h →
            ModuleOwnership.PublicEntryHolds r.publicEntry r.inputs.length (envOf L d) W h →
            ce.HoldsAlways h W (envOf L d) →
            RootsOk W (envOf L d) →
            HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
              (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument (envOf L d)))
              (fun h' v => sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h' ∧
                (fr = true → Footprints.FreshRegionAt h.length h' v) ∧
                (fo = true → Footprints.FreshObjectAt h.length v))
              (fun h' => ot = true → sp.Holds (CallEffects.WorldPreds.ofWorld W) (envOf L d) h h')
              n W h (gotoOf r.program r.start L d r.comp) := by
        intro sp ot fr fo ce hsg η n W h L d he hpub hce href
        cases hnpm with
        | direct c after a_fc _ hfc hm _ hreg hsp hacc hs =>
          have g' := guarantee c after a_fc hfc hm hacc hs (stated c hreg)
          exact g'.specd sp ot fr fo ce (hsp.trans hsg) _ _ (program_nodes r.program) η trivial n W h L d r.comp he
            (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub) hce
            (gotoOf_refsOk g'.source href)
        | fallback c₁ a₂ a_fc _ _ hfc hm _ hreg hsp hacc hs _ =>
          have g' := guarantee c₁ a₂ a_fc hfc hm hacc hs (fallbackRegions c₁ hreg)
          exact g'.specd sp ot fr fo ce (hsp.trans hsg) _ _ (program_nodes r.program) η trivial n W h L d r.comp he
            (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub) hce
            (gotoOf_refsOk g'.source href)
        | regionalSpec _ _ _ _ _ _ _ _ hfrReg hfrObj hspNone _ _ _ _ _ _ _ _ _ =>
          simp [specGoalOf, hspNone, hfrReg, hfrObj] at hsg
        | closedSpec c after a_fc _ _ _ hceEmpty hspNone hfc hm _ hreg hsp hacc hs =>
          simp only [specGoalOf, hspNone] at hsg
          split at hsg
          · simp only [Option.some.injEq, Prod.mk.injEq] at hsg
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsg
            have g' := guarantee c after a_fc hfc hm hacc hs (noRegions c hreg)
            have hsd := g'.specd _ _ _ _ {} hsp _ _ (program_nodes r.program) η trivial n W h L d r.comp he
              (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub)
              (EffectSpecCheck.ConfinedEntry.holdsAlways_empty h W (envOf L d)) (gotoOf_refsOk g'.source href)
            refine HeapObservations.SafePostExc.weaken (fun h' _ hq => ?_) (fun _ _ hot => by cases hot) hsd
            refine ⟨⟨hq.1.1, fun l v hv => ?_⟩, hq.2.1, hq.2.2⟩
            have hlt : l < h'.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hv).1 hq.1.1
            exact ⟨h'[l]'hlt, List.getElem?_eq_getElem hlt, by simp [CallEffects.EffectSpec.bnd, CallEffects.EffectSpec.cov, Footprints.Change.Holds]⟩
          · cases hsg
      refine ⟨fun sp ot hsp η n W h L d he hpub hce href => ?_,
              fun hfr η n W h L d he hpub hce href => ?_,
              fun hfo η n W h L d he hpub hce href => ?_⟩
      · have hsg : specGoalOf r = some (sp, ot, r.freshRegion, r.freshObj, r.confinedEntry) := by simp [specGoalOf, hsp]
        exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.1) (fun _ h => h)
          (hspecRun sp ot r.freshRegion r.freshObj r.confinedEntry hsg η n W h L d he hpub hce href)
      · cases hsp : r.effectSpec with
        | some p =>
          obtain ⟨sp, ot⟩ := p
          have hsg : specGoalOf r = some (sp, ot, true, r.freshObj, r.confinedEntry) := by simp [specGoalOf, hsp, hfr]
          exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.2.1 rfl) (fun _ _ => trivial)
            (hspecRun sp ot true r.freshObj r.confinedEntry hsg η n W h L d he hpub hce href)
        | none =>
          have hsg : specGoalOf r = some ({ entries := [], dflt := .any }, false, true, r.freshObj, r.confinedEntry) := by
            simp [specGoalOf, hsp, hfr]
          exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.2.1 rfl) (fun _ _ => trivial)
            (hspecRun { entries := [], dflt := .any } false true r.freshObj r.confinedEntry hsg η n W h L d he hpub hce href)
      · cases hsp : r.effectSpec with
        | some p =>
          obtain ⟨sp, ot⟩ := p
          have hsg : specGoalOf r = some (sp, ot, r.freshRegion, true, r.confinedEntry) := by simp [specGoalOf, hsp, hfo]
          exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.2.2 rfl) (fun _ _ => trivial)
            (hspecRun sp ot r.freshRegion true r.confinedEntry hsg η n W h L d he hpub hce href)
        | none =>
          have hsg : specGoalOf r = some ({ entries := [], dflt := .any }, false, r.freshRegion, true, r.confinedEntry) := by
            simp [specGoalOf, hsp, hfo]
          exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.2.2 rfl) (fun _ _ => trivial)
            (hspecRun { entries := [], dflt := .any } false r.freshRegion true r.confinedEntry hsg η n W h L d he hpub hce href)
  -- Dispatch `hmain` into polymorphic vs non-polymorphic cases.
  cases hmain with
  | direct c after a_fc hp hfc hm hb hreg hsp hacc hs =>
    exact hnonpoly_req (.direct c after a_fc hp hfc hm hb hreg hsp hacc hs)
  | fallback c₁ a₂ a_fc _ hp hfr hfc hm hb hreg hsp hacc hs hrest =>
    exact hnonpoly_req (.fallback c₁ a₂ a_fc hp hfr hfc hm hb hreg hsp hacc hs hrest)
  | regionalSpec Φ regions c after a_fc _ hp hr hfr hfrReg hfrObj hspNone hfp hot hfc hm hb hc_reg hsp hacc hs =>
    exact hnonpoly_req (.regionalSpec Φ regions c after a_fc hp hr hfr hfrReg hfrObj hspNone hfp hot hfc hm hb hc_reg hsp hacc hs)
  | closedSpec c after a_fc _ hp hr hfr hceEmpty hspNone hfc hm hb hc_reg hsp hacc hs =>
    exact hnonpoly_req (.closedSpec c after a_fc hp hr hfr hceEmpty hspNone hfc hm hb hc_reg hsp hacc hs)
  | poly g conf c after a_pc hfp hot hfr hreg hppFalse hm hb hc_reg hpoly hconf hmatch hpcAcc hacc hs =>
    have hsums := summaries_of_checked htypes hs
    obtain ⟨hP, -, hst, hin, hgoal, has, hidx, hc_cd, hchk, hans, hens, hsep, hpubSub, _⟩ := hm
    have hsub_pc : ∀ s ∈ a_pc.summaries.toList, s ∈ after.summaries.toList := by
      intro s hs'
      obtain ⟨counts, trace, hres⟩ := hacc
      have := hkeep _ _ c s (hans ▸ hs')
      rwa [hres] at this
    have hsub : ∀ s ∈ a₁.summaries.toList, s ∈ after.summaries.toList :=
      fun s hs' => hsub_pc s (polyCodesAccepted_keeps hkeep hpcAcc s hs')
    have htable : ProgramCertificates.CodesSound (StoreView.graph f.F.store)
        (GraphCode.admits (acceptedCodes.map (·.1.entry))) := by
      have := codesAccepted_sound hrun hkeep hsums hcodes hsub hnone
      rwa [List.nil_append] at this
    have hcodeG := codesAccepted_guarantees hrun hkeep hsums hcodes hsub hnone
    have hpcS : PolyCalls.PolyCodesSound (StoreView.graph f.F.store) c.polyCodes :=
      polyCodesAccepted_sound hrun Verification.TolerantFrames.run_sound_single_pass_poly hkeep
        htable hsums hpcAcc hsub_pc
    have hres := Verification.TolerantFrames.run_sound_single_pass_poly
      (StoreView.graph f.F.store) (StoreView.images f.F.store) c after (fun _ => True) g conf
      hacc hpoly hconf hc_reg hb (hchk ▸ .ordinary) (hc_cd ▸ htable) hpcS hsums
    have hGeq : RequestJson.graph r.toRequest = StoreView.graph f.F.store := by
      show StoreView.graph r.types = _; rw [htypes]
    have hpubSub' : conf.modHolders = none ∨ conf.modHolders = r.publicEntry := by
      simpa [Verification.TolerantFrames.Target.publicEntryOf, hconf] using hpubSub
    have hcodeA : CodeAssertionsClause r := by
      intro ci q hci η n W h ρ he hρ l k hk j h' ρ' hj hreach
      have hmem : (q, ci) ∈ r.codes.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hci
      rcases hcov (q, ci) hmem with hacc_c | ⟨hreq_nil, _⟩
      · exact (hcodeG (q, ci) hacc_c).asserted η trivial n W h ρ he trivial
          (program_source_refsOk (hcodeG (q, ci) hacc_c).source W) hρ l k hk j h' ρ' hj hreach
      · simp only [hreq_nil] at hk; cases hk
    have hfpC : FootprintClause r := by
      intro heffect
      rcases heffect with h | h | h
      · exact absurd hfp h
      · rw [hot] at h; cases h
      · rw [hfr] at h; cases h
    have hregC : RegionalClause r := by
      intro Φ regions hr; rw [hreg] at hr; cases hr
    cases hrp : r.poly with
    | none =>
      cases hsp : g.selfPoly with
      | some _ => rw [hrp, hsp] at hmatch; exact False.elim hmatch
      | none =>
        rw [hrp, hsp] at hmatch
        rw [hsp] at hres
        dsimp only at hres
        rw [hP, hst, hin, hgoal, hsep, hidx, has, hens] at hres
        refine ⟨fun _ η _ n W h ρ he hpub hρ =>
            hres.safe η trivial n W h ρ (hGeq ▸ he) (ModuleOwnership.PublicEntryHolds.of_sub hpubSub' hpub)
              (program_source_refsOk hres.source W) hρ,
          hfpC,
          fun _ hne η n W h L d he hpub href =>
            hres.ensured hne _ _ (program_nodes r.program) η trivial n W h L d r.comp (hGeq ▸ he)
              (ModuleOwnership.PublicEntryHolds.of_sub hpubSub' hpub) (gotoOf_refsOk hres.source href),
          hregC,
          fun _ η _ n W h ρ he hpub hρ =>
            hres.asserted η trivial n W h ρ (hGeq ▸ he) (ModuleOwnership.PublicEntryHolds.of_sub hpubSub' hpub)
              (program_source_refsOk hres.source W) hρ,
          hcodeA, ?_, (fun pe hp => by rw [hrp] at hp; cases hp), fun h => by rw [hppFalse] at h; cases h⟩
        refine ⟨fun sp ot hsp' η n W h L d he hpub hce href => ?_,
                fun hfr' η n W h L d he hpub hce href => ?_,
                fun hfo' η n W h L d he hpub hce href => ?_⟩
        · have hsg : specGoalOf r = some (sp, ot, r.freshRegion, r.freshObj, r.confinedEntry) := by simp [specGoalOf, hsp']
          exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.1) (fun _ h => h)
            (hres.specd sp ot r.freshRegion r.freshObj r.confinedEntry (hmatch.trans hsg) _ _ (program_nodes r.program)
              η trivial n W h L d r.comp (hGeq ▸ he)
              (ModuleOwnership.PublicEntryHolds.of_sub hpubSub' hpub) hce (gotoOf_refsOk hres.source href))
        · cases hsp' : r.effectSpec with
          | some p =>
            obtain ⟨sp, ot⟩ := p
            have hsg : specGoalOf r = some (sp, ot, true, r.freshObj, r.confinedEntry) := by simp [specGoalOf, hsp', hfr']
            exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.2.1 rfl) (fun _ _ => trivial)
              (hres.specd sp ot true r.freshObj r.confinedEntry (hmatch.trans hsg) _ _ (program_nodes r.program)
                η trivial n W h L d r.comp (hGeq ▸ he)
                (ModuleOwnership.PublicEntryHolds.of_sub hpubSub' hpub) hce (gotoOf_refsOk hres.source href))
          | none =>
            have hsg : specGoalOf r = some ({ entries := [], dflt := .any }, false, true, r.freshObj, r.confinedEntry) := by
              simp [specGoalOf, hsp', hfr']
            exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.2.1 rfl) (fun _ _ => trivial)
              (hres.specd { entries := [], dflt := .any } false true r.freshObj r.confinedEntry (hmatch.trans hsg) _ _
                (program_nodes r.program) η trivial n W h L d r.comp (hGeq ▸ he)
                (ModuleOwnership.PublicEntryHolds.of_sub hpubSub' hpub) hce (gotoOf_refsOk hres.source href))
        · cases hsp' : r.effectSpec with
          | some p =>
            obtain ⟨sp, ot⟩ := p
            have hsg : specGoalOf r = some (sp, ot, r.freshRegion, true, r.confinedEntry) := by simp [specGoalOf, hsp', hfo']
            exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.2.2 rfl) (fun _ _ => trivial)
              (hres.specd sp ot r.freshRegion true r.confinedEntry (hmatch.trans hsg) _ _ (program_nodes r.program)
                η trivial n W h L d r.comp (hGeq ▸ he)
                (ModuleOwnership.PublicEntryHolds.of_sub hpubSub' hpub) hce (gotoOf_refsOk hres.source href))
          | none =>
            have hsg : specGoalOf r = some ({ entries := [], dflt := .any }, false, r.freshRegion, true, r.confinedEntry) := by
              simp [specGoalOf, hsp', hfo']
            exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.2.2 rfl) (fun _ _ => trivial)
              (hres.specd { entries := [], dflt := .any } false r.freshRegion true r.confinedEntry (hmatch.trans hsg) _ _
                (program_nodes r.program) η trivial n W h L d r.comp (hGeq ▸ he)
                (ModuleOwnership.PublicEntryHolds.of_sub hpubSub' hpub) hce (gotoOf_refsOk hres.source href))
    | some pe =>
      cases hsp : g.selfPoly with
      | none => rw [hrp, hsp] at hmatch; exact False.elim hmatch
      | some sp =>
        rw [hrp, hsp] at hmatch
        obtain ⟨hpe, hce, hrecv, hnp, hcbs, hspNone, hfrReg, hfrObj⟩ := hmatch
        rw [hsp] at hres
        dsimp only at hres
        rw [hP, hst, hin, hgoal, hsep, hidx, hens] at hres
        refine ⟨(fun h => by rw [hrp] at h; cases h),
          hfpC,
          (fun h => by rw [hrp] at h; cases h),
          hregC,
          (fun h => by rw [hrp] at h; cases h),
          hcodeA,
          ⟨(fun _ _ h => by rw [hspNone] at h; cases h), (fun h => by rw [hfrReg] at h; cases h), (fun h => by rw [hfrObj] at h; cases h)⟩,
          fun pe' hpe' => ?_, fun h => by rw [hppFalse] at h; cases h⟩
        rw [hrp] at hpe'; cases hpe'
        refine ⟨sp, hpe, hce, hrecv, hnp, hcbs, ?_⟩
        refine ⟨hres.source, fun E K hPK η _ n W h L d comp he hpub hceH hgo cbSigs hcbSigs I hanch hbd hcbOk => ?_⟩
        rw [hGeq] at he hcbSigs ⊢
        exact hres.polySafe E K hPK η trivial n W h L d comp he
          (ModuleOwnership.PublicEntryHolds.of_sub hpubSub' hpub) hceH hgo cbSigs hcbSigs I hanch hbd hcbOk

/-- **A qualified member is safe** (proved, under `RunSound`): its one call
at its checker gives safety and assertions at its admitted instances; its
footprint, postcondition, regions, effect spec and codes are absent. -/
theorem qualified_requestSafe {f : FilePlans} {r : Req f}
    {q : QualifiedBody (RequestJson.graph r.toRequest) (StoreView.images r.types)}
    {c : RunCall (RequestJson.graph r.toRequest) (StoreView.images r.types)}
    {a₀ after : Answered (RequestJson.graph r.toRequest)}
    (hrun : RunSound (EquationStore.CheckedLabel f.F.equations f.F.primitive))
    (hq : r.qualification = some q) (hfp : r.footprint = .top) (hot : r.onThrow = false) (hfr : r.fresh = false)
    (hens : r.ensures = []) (hreg : r.regional = none) (hsp : r.effectSpec = none) (hfrReg : r.freshRegion = false)
    (hfrObj : r.freshObj = false)
    (hpp : r.preservesPublic = false)
    (hpoly : r.poly = none)
    (hcodes : r.codes = [])
    (hm : MainCall r c (GraphCode.admits []) (.qualified q.body q.ordinary) a₀) (hregc : c.regional = none)
    (hfc_nil : c.freshCodes = [])
    (hacc : c.Accepts after) (hs : summariesChecked r after.summaries.toList = true) :
    RequestSafe r := by
  have hnone : ProgramCertificates.CodesSound (RequestJson.graph r.toRequest) (GraphCode.admits []) := by
    intro c hc; simp [GraphCode.admits] at hc
  simp only [summariesChecked, Bool.and_eq_true] at hs
  have hfcS : EffectSpecCheck.FreshCodesSound (RequestJson.graph r.toRequest) c.freshCodes := by
    rw [hfc_nil]; intro _ h; cases h
  have g := main_guarantee hrun hm (.qualified q) hnone hfcS hacc
    (ProgramCertificates.checkReadSummaries_sound hs.2) (fun _ _ _ h => by rw [hregc] at h; cases h)
  have hadm : ∀ η, r.Admits η → q.Admits η := fun η h => by simpa [SourceRequest.Admits, hq] using h
  refine ⟨fun _ η ha n W h ρ he hpub hρ => g.safe η (hadm η ha) n W h ρ he (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub) (program_source_refsOk g.source W) hρ,
    ?_, ?_, ?_,
    fun _ η ha n W h ρ he hpub hρ => g.asserted η (hadm η ha) n W h ρ he (ModuleOwnership.PublicEntryHolds.of_sub hm.2.2.2.2.2.2.2.2.2.2.2.2.1 hpub) (program_source_refsOk g.source W) hρ,
    ?_, ?_, (fun _ hp => by rw [hpoly] at hp; cases hp), fun h => by rw [hpp] at h; cases h⟩
  · intro heffect
    rcases heffect with h | h | h
    · exact absurd hfp h
    · rw [hot] at h; cases h
    · rw [hfr] at h; cases h
  · intro _ hne; exact absurd hens hne
  · intro Φ regions h; rw [hreg] at h; cases h
  · intro ci q' hci; rw [hcodes] at hci; cases hci
  · exact ⟨fun _ _ h => (by rw [hsp] at h; cases h), fun h => (by rw [hfrReg] at h; cases h), fun h => (by rw [hfrObj] at h; cases h)⟩

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

theorem admits_recandidated (r : SourceRequest σ ι) c η :
    ({ r with candidates := c } : SourceRequest σ ι).Admits η ↔ r.Admits η := by
  unfold SourceRequest.Admits
  cases h : r.qualification <;> simp_all

/-- A request safe at other candidates is safe (proved): its safety reads
no candidate. -/
theorem requestSafe_recandidated (r : SourceRequest σ ι) c :
    RequestSafe { r with candidates := c } → RequestSafe r := by
  intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨fun hp η hη => h1 hp η ((admits_recandidated r c η).2 hη), h2, h3, h4,
    fun hp η hη => h5 hp η ((admits_recandidated r c η).2 hη), h6, h7, ?_, h9⟩
  intro pe hpe
  obtain ⟨sp, h1', h2', h3', h4', h5', hpg⟩ := h8 pe hpe
  exact ⟨sp, h1', h2', h3', h4', h5', ⟨hpg.source, fun E K hPK η hη => hpg.polySafe E K hPK η ((admits_recandidated r c η).2 hη)⟩⟩
end

/-- **A member `passGroup` accepts is safe** (proved, under `RunSound` and
`RunKeepsSummaries`, its plans over the file's store): its plan crosses the exhaustive certification boundary and its
request is safe. -/
theorem member_safe {f : FilePlans} {j : Nat}
    (hrun : RunSound (EquationStore.CheckedLabel f.F.equations f.F.primitive))
    (hkeep : RunKeepsSummaries (EquationStore.CheckedLabel f.F.equations f.F.primitive))
    (hover : OverStore f) (h : MemberAccepted f j) : MemberSafe f j := by
  cases h with
  | ordinary name pos r acceptedCodes a₀ a₁ hplan hq _ hregs hcov hcodes hmain =>
    exact ⟨_, _, hplan, rfl, ordinary_requestSafe hrun hkeep (hover.graph hplan) hq hregs
      hcov hcodes hmain⟩
  | qualified name pos r q c a₀ after hplan hq _ hfp hot hfr hens hreg hsp hfrReg hfrObj hpp hpoly hcodes hm _ hregc _ hfc_nil hacc hs =>
    exact ⟨_, _, hplan, rfl, qualified_requestSafe hrun hq hfp hot hfr hens hreg hsp hfrReg hfrObj hpp hpoly hcodes hm hregc hfc_nil hacc hs⟩

end Verification.SourceClaimJson.PassUnit
