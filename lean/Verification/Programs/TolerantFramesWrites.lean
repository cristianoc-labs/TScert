module

public import Verification.Programs.TolerantFramesSteps

@[expose] public section

/-! # Tolerant frames: the pass's writing steps

A step the pass does not frame (`ordinary`, `written`, `boundedWrite`, and the
calls its predicates do not find keeping the heap) reads every fact
(`SinglePass.materialize … true`, `SinglePass.lean` 1322) and the store keeps
what its rule's output states (`applyDelta`). This module states, for such a
step:

- its judgment in the two-exit form `NodesChecked` takes, its rule's output on
  the normal exit (`judgment_with_output`), from an effect judgment: a typed
  field write within `{values: any, spines: keep}`
  (`field_write_judgment`), an element write within
  `{values: any, spines: grow}` (`element_write_judgment`), an allocation
  within `{values: keep, spines: keep}` (`allocated_judgment`), and a step
  with no effect judgment within `{values: any, spines: any}` on both exits
  (`top_judgment`, from `safePost_grow`: a run only grows the heap);
- both exits of the step (`writing_frame`): the action of each exit's effect,
  the residual budget, the type, the rule's output and the named facts each
  exit's effect keeps. -/
namespace Verification.TolerantFrames
variable {ε : Verification.HeapKnowledge.EntryState}
open Verification Footprints HeapObservations
open Verification.SinglePass (Atom)

/-! ## A run only grows the heap -/

/-- **A run only grows the heap**: a normal-only judgment holds on both exits
with each exit's heap at least as long as the first one. -/
theorem safePost_grow {Ξ T : Fam} {Q : Post} : ∀ {n W h t} (b : Nat), b ≤ h.length →
    SafePost Ξ T Q n W h t →
    SafePostExc Ξ T (fun h' v => b ≤ h'.length ∧ Q h' v) (fun h' => b ≤ h'.length) n W h t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t b hb hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, ht, hq⟩ | hr) | ⟨U, h', t', hx, hu, st, hh, hs'⟩
    · exact .inl (.inl ⟨hv, ht, hb, hq⟩)
    · exact .inl (.inr ⟨hr, hb⟩)
    · exact .inr ⟨U, h', t', hx, hu, st, hh, ih b (Nat.le_trans hb (Footprints.step_length_le st)) hs'⟩

section Writes
variable {ι : Type} [DecidableEq ι]
open ProgramTyping PositiveCertificates ProgramCertificates PositiveGraphs PositiveRules HeapExpressionRules

/-! ## Judgments with the rule's output -/

/-- **A step's effect judgment with its rule's output**: the checker's `run`
accepted the step with output `out` from the facts `k`, and the step's term
meets `cn` and `ce` from `h`: the form `NodesChecked` takes, with `out` the
normal exit's post. -/
theorem judgment_with_output {G : NormalGraph ι} {images : InstanceImageCheck G} (checker : Checker G images)
    {j : Sequent ι} {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} (hr : (checker.run j k e codes sums).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {cn ce : Footprints.Closed} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (hexc : SafePostExc (excOf G) (meaning G j.type) (fun h' _ => cn.Holds h h') (fun h' => ce.Holds h h') n W h
      (instantiate 0 ρ j.term)) :
    SafePostExc (excOf G) (meaning G j.type) (fun h' v => cn.Holds h h' ∧ HeapKnowledge.Holds out ε (push v ρ) h')
      (fun h' => ce.Holds h h' ∧ True) n W h (instantiate 0 ρ j.term) :=
  SafePostExc.weaken (fun _ _ hq => hq) (fun _ hq => ⟨hq.1, trivial⟩)
    (SafePostExc.cross_upto n (fun _ _ _ _ _ _ _ _ hb _ => hb) W W h _ hh hh hexc
      (SafePostExc.of_post (R := fun _ => True) (fun _ => trivial)
        (checker.sound hr hcodes hsums he hk hw hh (SafePostExcW.refs hexc) hρ)))

/-- **A step with no effect judgment**, an ordinary call or expression: its
rule's output, both exits within `{values: any, spines: any}`. -/
theorem top_judgment {G : NormalGraph ι} {images : InstanceImageCheck G} (checker : Checker G images)
    {j : Sequent ι} {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} (hr : (checker.run j k e codes sums).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePostExc (excOf G) (meaning G j.type)
      (fun h' v => Footprints.Closed.top.Holds h h' ∧ HeapKnowledge.Holds out ε (push v ρ) h')
      (fun h' => Footprints.Closed.top.Holds h h' ∧ True) n W h (instantiate 0 ρ j.term) := by
  exact SafePostExc.weaken (fun _ _ hq => ⟨Footprints.Closed.holds_top.mpr hq.1, hq.2⟩)
    (fun _ hq => ⟨Footprints.Closed.holds_top.mpr hq, trivial⟩)
    (safePost_grow h.length (Nat.le_refl _) (checker.sound hr hcodes hsums he hk hw hh href hρ))

/-- **A write within a closed effect, with its rule's output**: a field or
element write the pass's footprint check admits within `c`
(`ExpressionEffects.writeWithin`, `SinglePass.lean` 1360), in the form
`NodesChecked` takes. -/
theorem write_judgment {G : NormalGraph ι} {images : InstanceImageCheck G} (checker : Checker G images)
    {j : Sequent ι} {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} (hr : (checker.run j k e codes sums).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums) {c : Footprints.Closed}
    (hc : ExpressionEffects.writeWithin G j.context c j.term = true)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePostExc (excOf G) (meaning G j.type) (fun h' v => c.Holds h h' ∧ HeapKnowledge.Holds out ε (push v ρ) h')
      (fun h' => c.Holds h h' ∧ True) n W h (instantiate 0 ρ j.term) :=
  judgment_with_output checker hr hcodes hsums he hk hw hh hρ
    (ExpressionEffects.write_within_exc hc he hh (erase (checker.sound hr hcodes hsums he hk hw hh href hρ)))

/-- **A typed field write**, within `{values: any, spines: keep}`
(`ExpressionEffects.field_write_within_exc`), with its rule's output. -/
theorem field_write_judgment {G : NormalGraph ι} {images : InstanceImageCheck G} (checker : Checker G images)
    {j : Sequent ι} {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} (hr : (checker.run j k e codes sums).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hc : ExpressionEffects.fieldWriteWithin G j.context fieldWriteEffect j.term = true)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePostExc (excOf G) (meaning G j.type)
      (fun h' v => fieldWriteEffect.Holds h h' ∧ HeapKnowledge.Holds out ε (push v ρ) h')
      (fun h' => fieldWriteEffect.Holds h h' ∧ True) n W h (instantiate 0 ρ j.term) :=
  judgment_with_output checker hr hcodes hsums he hk hw hh hρ
    (ExpressionEffects.field_write_within_exc hc he hh (erase (checker.sound hr hcodes hsums he hk hw hh href hρ)))

/-- **An element write at any index of any array**, within
`{values: any, spines: grow}`, with its rule's output (`write_judgment` at
`growEffect`). -/
theorem element_write_judgment {G : NormalGraph ι} {images : InstanceImageCheck G} (checker : Checker G images)
    {j : Sequent ι} {k out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)} (hr : (checker.run j k e codes sums).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    (hc : ExpressionEffects.writeWithin G j.context growEffect j.term = true)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePostExc (excOf G) (meaning G j.type)
      (fun h' v => growEffect.Holds h h' ∧ HeapKnowledge.Holds out ε (push v ρ) h')
      (fun h' => growEffect.Holds h h' ∧ True) n W h (instantiate 0 ρ j.term) :=
  write_judgment checker hr hcodes hsums hc he hk hw hh hρ href

/-- **A step whose checked normal effect is empty, an allocation among them**,
at the production checker: its normal exit within `{values: keep, spines: keep}` with its rule's
output, its throw within `{values: any, spines: any}`. -/
theorem preserving_judgment {G : NormalGraph ι} {images : InstanceImageCheck G}
    {j : Sequent ι} {kE out : HeapKnowledge.Knowledge} {e : StepEvidence ι} {codes : CodeEntry ι → Bool}
    {sums : List (ReadSummary ι)}
    (hpres : (Checker.ordinary G images).normal j kE e codes sums = Footprints.Closed.empty)
    (hr : ((Checker.ordinary G images).run j kE e codes sums).value = some out)
    (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds kE ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    (href : RefsOk W (instantiate 0 ρ j.term)) :
    SafePostExc (excOf G) (meaning G j.type)
      (fun h' v => Footprints.Closed.empty.Holds h h' ∧ HeapKnowledge.Holds out ε (push v ρ) h')
      (fun h' => Footprints.Closed.top.Holds h h' ∧ True) n W h (instantiate 0 ρ j.term) := by
  have hboth := cross_upto n (fun _ _ _ _ _ _ _ _ hb _ => hb) W W h _ hh hh
    ((Checker.ordinary G images).normal_sound hr hcodes hsums he hk hw hh href hpres)
    ((Checker.ordinary G images).sound hr hcodes hsums he hk hw hh href hρ)
  exact SafePostExc.weaken (fun _ _ hq => ⟨hq.2.1.1, hq.2.2⟩)
    (fun _ hq => ⟨Footprints.Closed.holds_top.mpr hq, trivial⟩) (safePost_grow h.length (Nat.le_refl _) hboth)

end Writes

/-! ## Both exits of a writing step -/

/-- **A step's exits with the named facts its effects keep.** A judgment whose
normal exit is within `cn` with post `Qn` and whose throw is within `ce`, run
with budget left: a normal return is an action of `cn` with the residual
budget, the value's type, `Qn`, and the named facts `Sn` that hold after
every action of `cn`, at `η[r ↦ v]`; a throw is an action of `ce` with the
raised value closed and of the exception family, and the named facts `Se`
that hold after every action of `ce`. -/
theorem writing_frame {Ξ T : Fam} {cn ce : Footprints.Closed} {Qn : Post} {Sn Se : List Atom} {η ρ : Env}
    {r m : Nat} {s : IndexedHeap} {t t' : Tm} {h' : Heap} {k : Nat}
    (hsafe : SafePostExc Ξ T (fun h' v => cn.Holds s.h h' ∧ Qn h' v) (fun h' => ce.Holds s.h h' ∧ True)
      s.n s.W s.h t)
    (hst : Steps k s.h t h' t') (hk : k < s.n)
    (hSn : Box cn.fp (Named ε Sn η) ρ m s) (hSe : Box ce.fp (Named ε Se η) ρ m s)
    (hr : ∀ a ∈ Sn, r ∉ a.names) :
    (isVal t' = true → ∃ s' : IndexedHeap, Action cn.fp ρ s s' ∧ s'.h = h' ∧ s'.n + k = s.n ∧
        T s'.n s'.W t' ∧ Qn h' t' ∧ Named ε Sn (Env.set η r t') ρ m s') ∧
      (∀ x, Raises t' x → ∃ s' : IndexedHeap, Action ce.fp ρ s s' ∧ s'.h = h' ∧ s'.n + k = s.n ∧
        Scoped 0 x ∧ Ξ s'.n s'.W x ∧ Named ε Se η ρ m s') := by
  refine ⟨fun hv => ?_, fun x hx => ?_⟩
  · obtain ⟨s', ha, he', hn', hT, hq⟩ := action_normal (ρ := ρ) hsafe hst hv hk
    exact ⟨s', ha, he', hn', hT, hq, named_set t' hr (hSn s' ha)⟩
  · obtain ⟨s', ha, he', hn', hsc, hΞ, -⟩ := action_throw (ρ := ρ) hsafe hst hx hk
    exact ⟨s', ha, he', hn', hsc, hΞ, hSe s' ha⟩

end Verification.TolerantFrames
