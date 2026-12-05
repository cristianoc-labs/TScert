module

public import Verification.Source.Claims.PassUnitMemberRun

@[expose] public section

/-! # The single pass's unit theorem: an accepted member is safe

`member_safe`: a member `passGroup` accepts (`MemberAccepted`) is safe
(`MemberSafe`), under `RunSound` and `RunKeepsSummaries`, its plans over the
file's frozen store. Then the headline
(`passUnit_safe`) from mode 8's exact acceptance condition. -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore
open PositiveCertificates (InstanceImageCheck)
open HeapExpressionRules (Checker)
open CertificateProducer (Answered)

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- No region has its entry fields' conditions. -/
theorem checkEntryFields_nil (G : NormalGraph ι) (inputs : List (Ty ι)) :
    GraphCode.ArgumentPathTracking.checkEntryFields G inputs [] = true := by
  simp [GraphCode.ArgumentPathTracking.checkEntryFields, GraphCode.ArgumentPathTracking.stableFields]

/-- **A main call's guarantee** (under `RunSound`): a call of the pass over a
request's own graph (`MainCall`), accepted, its checker covering `admits`,
its codes and the summaries it leaves sound, its regions meeting their
entry conditions, guarantees
the request's graph at its bound, postcondition and regional option. -/
theorem main_guarantee {G : NormalGraph ι} {I : InstanceImageCheck G} {r : SourceRequest σ ι}
    (hrun : RunSound ι) {c : RunCall G I} {codes : CodeEntry ι → Bool} {checker : SinglePass.PassChecker G I}
    {a after : Answered G} {admits : MixedAssignment ι → Prop}
    (hm : MainCall r c codes checker a) (hscope : CheckerScope G I checker admits)
    (hcodes : ProgramCertificates.CodesSound G codes)
    (hfc : EffectSpecCheck.FreshCodesSound G c.freshCodes)
    (hacc : c.Accepts after) (hsums : ProgramCertificates.SummariesSound G I after.summaries.toList)
    (hreg : ∀ Φ regions exc, regionOf c.regional = some (Φ, regions, exc) →
      GraphCode.ArgumentPathTracking.checkEntryFields G r.inputs regions = true) :
    GraphGuarantee G admits r.program r.start r.goal r.inputs r.entrySeparation r.entryIndices r.assertions
      c.bound r.ensures (regionOf c.regional) (specOf c.effectSpec)
      (Verification.TolerantFrames.Target.publicEntryOf c.confinement)
      (Verification.TolerantFrames.Target.preservesPublicOf c.confinement)
      (Verification.TolerantFrames.Target.modConfinedOf c.confinement) := by
  obtain ⟨hP, -, hst, hin, hgoal, has, hidx, hc, hchk, -, hens, hsep, -⟩ := hm
  have hg := hrun G I c after admits hacc (hchk ▸ hscope) (hc ▸ hcodes) hfc hsums (hin ▸ hreg)
  rw [hP, hst, hin, hgoal, hsep, hidx, has, hens] at hg
  exact hg

omit [Labels ι] [StoreView σ ι] in
/-- An environment's roots of a frame are its values' and its default's. -/
theorem envOf_roots {n : Nat} {W : WorldT n} {L : List Tm} {d : Tm} (h : RootsOk W (envOf L d)) :
    (∀ v ∈ L, RefsOk W v) ∧ RefsOk W d := by
  refine ⟨fun v hv => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have := h i
    simpa [envOf, List.getD_eq_getElem?_getD, hi] using this
  · have := h L.length
    simpa [envOf] using this

omit [Labels ι] [StoreView σ ι] in
/-- **The term running a checked graph has valid references** where its
frame does: the graph's node expressions mention no location. -/
theorem gotoOf_refsOk {P : Program} {start : Nat} {n : Nat} {W : WorldT n} {L : List Tm} {d : Tm} {comp : ComponentTag}
    (hsrc : P.all (fun node => ObjectCoherence.sourceTerm node.expression) = true)
    (hρ : RootsOk W (envOf L d)) : RefsOk W (gotoOf P start L d comp) := by
  obtain ⟨hL, hd⟩ := envOf_roots hρ
  intro r hr
  simp only [gotoOf, refs, refsArgs_eq, List.mem_append, List.mem_flatMap, List.mem_map] at hr
  rcases hr with (⟨e, ⟨node, hn, rfl⟩, he⟩ | ⟨v, hv, hr⟩) | hr
  · exact program_source_refsOk hsrc W node hn r he
  · exact hL v hv r hr
  · exact hd r hr

omit [Labels ι] [StoreView σ ι] in
/-- A guarantee's safety, as the term running the graph. -/
theorem guarantee_goto {G : NormalGraph ι} {admits : MixedAssignment ι → Prop} {P : Program} {start : Nat}
    {goal : Goal ι} {inputs sep idx assertions bound ensures regional effectSpec publicEntry preservesPublic modConfined} {comp : ComponentTag}
    (g : GraphGuarantee G admits P start goal inputs sep idx assertions bound ensures regional effectSpec publicEntry preservesPublic modConfined)
    {η} (hη : admits η) {n W h L d}
    (he : EntryHolds (reassign G η) inputs sep idx (envOf L d) n W h)
    (hpub : ModuleOwnership.PublicEntryHolds publicEntry inputs.length (envOf L d) W h)
    (hroots : RootsOk W (envOf L d)) :
    Safe (excOf (reassign G η)) (GoalHolds (reassign G η) goal (goal.argument (envOf L d))) n W h
      (gotoOf P start L d comp) := by
  obtain ⟨hE, hρ⟩ := GraphCode.goto_refs (gotoOf_refsOk (start := start) (comp := comp) g.source hroots)
  have hs := g.safe η hη n W h (envOf L d) he hpub (program_source_refsOk g.source W) hρ
  rw [← program_nodes P] at hs
  exact GraphCode.safe_of_sim n W h .goto hE hs

/-- **A request's footprint from its main run** (proved): a guarantee at
`mainBound` gives the claimed footprint, the bound's own clause where the
run had one, the purity of the graph otherwise. -/
theorem footprint_of_bound {G : NormalGraph ι} {r : SourceRequest σ ι} {regional effectSpec publicEntry preservesPublic modConfined}
    (g : GraphGuarantee G (fun _ => True) r.program r.start r.goal r.inputs r.entrySeparation r.entryIndices
      r.assertions (mainBound r) r.ensures regional effectSpec publicEntry preservesPublic modConfined)
    (heffect : r.footprint ≠ .top ∨ r.onThrow = true ∨ r.fresh = true)
    (η : MixedAssignment ι) (n : Nat) (W : WorldT n) (h : Heap) (L : List Tm) (d : Tm)
    (he : EntryHolds (reassign G η) r.inputs r.entrySeparation r.entryIndices (envOf L d) n W h)
    (hpub : ModuleOwnership.PublicEntryHolds publicEntry r.inputs.length (envOf L d) W h)
    (hroots : RootsOk W (envOf L d))
    (hvalues : ∀ v ∈ L, isVal v = true) (hd : isVal d = true) :
    HeapObservations.SafePostExc (excOf (reassign G η))
      (GoalHolds (reassign G η) r.goal (r.goal.argument (envOf L d)))
      (fun h' v => r.footprint.Holds h h' ∧ (r.fresh = true → Footprints.FreshAt h.length v))
      (fun h' => r.onThrow = true → r.footprint.Holds h h') n W h (gotoOf r.program r.start L d r.comp) := by
  cases hb : mainBound r with
  | some x =>
    have hx : x = RunBound.ofRequest r.footprint r.onThrow r.fresh := by
      unfold mainBound at hb; split at hb
      · injection hb with hb; exact hb.symm
      · cases hb
    subst hx
    -- A throw bounded by the request is within its footprint: by the
    -- exceptional bound where that is not `⊤`, by the heap's growth where
    -- it is.
    have hg := ProgramTyping.SafePostExc.grow (b := h.length) (Nat.le_refl _)
      (g.bounded _ _ _ hb _ _ (program_nodes r.program) η trivial n W h L d r.comp he hpub (gotoOf_refsOk g.source hroots)
        hvalues hd)
    refine HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.1) (fun h' hq ho => ?_) hg
    by_cases ht : r.footprint = .top
    · rw [ht]; exact Footprints.Closed.holds_top.mpr hq.2
    · have := hq.1
      simp only [ho, ite_true] at this
      exact this ht
  | none =>
    have hcond : ¬ ((!(r.footprint == .top && !r.onThrow && !r.fresh) &&
        !(!r.fresh && r.program.all fun n => Purity.pureTerm n.expression)) = true) := by
      intro hc; unfold mainBound at hb; rw [ite_eq_left hc] at hb; cases hb
    have htop : (r.footprint == .top && !r.onThrow && !r.fresh) = false := by
      rcases heffect with hf | ho | hf
      · simp [beq_iff_eq, hf]
      · simp [ho]
      · simp [hf]
    rw [htop] at hcond
    have hpure : (!r.fresh && r.program.all fun n => Purity.pureTerm n.expression) = true := by
      cases hq : (!r.fresh && r.program.all fun n => Purity.pureTerm n.expression)
      · rw [hq] at hcond; exact absurd rfl hcond
      · rfl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpure
    obtain ⟨hfresh, hall⟩ := hpure
    have hp : ∀ e ∈ r.program.map (·.expression), Purity.pureTerm e = true := by
      intro e he
      obtain ⟨node, hn, rfl⟩ := List.mem_map.mp he
      exact List.all_eq_true.mp hall node hn
    have hs := guarantee_goto (comp := r.comp) g trivial he hpub hroots
    exact HeapObservations.SafePostExc.weaken
      (fun _ _ h => ⟨Footprints.Closed.Holds.mono (Footprints.Closed.empty_le _)
        h, fun hf => by rw [hfresh] at hf; cases hf⟩)
      (fun _ h _ => Footprints.Closed.Holds.mono (Footprints.Closed.empty_le _) h)
      (CallEffects.pure_safe_exc (.goto hp hvalues hd) hs)

/-- **A request's footprint from the regional fallback** (proved): a run
within the claimed footprint off no region is within it everywhere. -/
theorem footprint_of_fallback {G : NormalGraph ι} {r : SourceRequest σ ι} {bound effectSpec publicEntry preservesPublic modConfined}
    (g : GraphGuarantee G (fun _ => True) r.program r.start r.goal r.inputs r.entrySeparation r.entryIndices
      r.assertions bound r.ensures (some (r.footprint, [], r.onThrow)) effectSpec publicEntry preservesPublic modConfined)
    (hfr : r.fresh = false)
    (η : MixedAssignment ι) (n : Nat) (W : WorldT n) (h : Heap) (L : List Tm) (d : Tm)
    (he : EntryHolds (reassign G η) r.inputs r.entrySeparation r.entryIndices (envOf L d) n W h)
    (hpub : ModuleOwnership.PublicEntryHolds publicEntry r.inputs.length (envOf L d) W h)
    (hroots : RootsOk W (envOf L d)) :
    HeapObservations.SafePostExc (excOf (reassign G η))
      (GoalHolds (reassign G η) r.goal (r.goal.argument (envOf L d)))
      (fun h' v => r.footprint.Holds h h' ∧ (r.fresh = true → Footprints.FreshAt h.length v))
      (fun h' => r.onThrow = true → r.footprint.Holds h h') n W h (gotoOf r.program r.start L d r.comp) :=
  HeapObservations.SafePostExc.weaken
    (fun _ _ hq => ⟨Footprints.ArgumentSpineRegionsWithin.nil_holds hq, fun hf => by rw [hfr] at hf; cases hf⟩)
    (fun _ hq ho => Footprints.ArgumentSpineRegionsWithin.nil_holds (hq ho))
    (g.regionally _ _ _ rfl _ _ (program_nodes r.program) η trivial n W h L d r.comp he hpub (gotoOf_refsOk g.source hroots))

end


end Verification.SourceClaimJson.PassUnit
