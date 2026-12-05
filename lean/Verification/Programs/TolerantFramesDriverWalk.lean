module

public import Verification.Programs.TolerantFramesRunSound
public import Verification.Programs.TolerantFramesDriverReached

@[expose] public section

/-! # Tolerant frames: the driver's record read as the walk

`SinglePass.run` is `SinglePass.runWalk`'s record read by
`SinglePass.Walk.outcome`; `runWalk` sets up the walk and runs
`SinglePass.drive`, which visits the queue's first node on fuel. Proved
here about those functions: a drive that returns has visited its queue to
the end, each visit from the queue's first node (`Drives`,
`drives_of_drive`), so a property every visit keeps holds of its result
(`Drives.inv`); an accepted call is a walk that returned, its record
visiting at least the nodes the start reaches, its answers the call's
(`walk_of_accepts`, where a stopped walk is never accepted:
`WalkStopsRefuse`).

The record read as the proof's walk (`ofPass`): a label visited where its
record says so; its entry state and implications the recorded ones; the
states into a node other than a loop head those every processed edge
carried, each with its implications; into a loop head, its own entry,
where a processed edge enters it. With the loop heads, label contexts,
written assertions, merge edges and merge counters the call and the record
give (`passHeads`, `passCtx`, `passStated`, `passEdgesIn`, `passFresh`),
each edge state into a head is the head's entry by construction
(`ofPass_heads`). `RecordSound` is what the record must give beyond it, and
`run_traversedA` builds the walk of `RunTraversedA` from it. -/
namespace Verification.TolerantFrames
open Verification Footprints HeapObservations
open ProgramTyping ControlFlow CertificateProducer PositiveCertificates PositiveGraphs ProgramCertificates
open PositiveRules LabelStore

section Drive
variable {ι : Type} [DecidableEq ι] [Hashable ι] {G : NormalGraph ι}

/-- **The visits of a drive**: from `σ`, each step visits the queue's first
node over the rest of the queue (`SinglePass.drive`'s step), until the queue
is empty at `σ'`. -/
inductive Drives (visit : SinglePass.WalkState ι G → Nat → Except (SinglePass.WalkStop ι G) (SinglePass.WalkState ι G)) :
    SinglePass.WalkState ι G → SinglePass.WalkState ι G → Prop where
  | done {σ} : σ.queue = [] → Drives visit σ σ
  | step {σ σ₁ σ'} {l : Nat} {rest : List Nat} : σ.queue = l :: rest → visit { σ with queue := rest } l = .ok σ₁ →
      Drives visit σ₁ σ' → Drives visit σ σ'

/-- **A drive that returns made its visits** (`Drives`). -/
theorem drives_of_drive {visit : SinglePass.WalkState ι G → Nat → Except (SinglePass.WalkStop ι G) (SinglePass.WalkState ι G)} :
    ∀ (fuel : Nat) (σ σ' : SinglePass.WalkState ι G), SinglePass.drive visit fuel σ = .ok σ' → Drives visit σ σ'
  | 0, σ, σ', h => by
    cases hq : σ.queue with
    | nil => simp only [SinglePass.drive, hq, Except.ok.injEq] at h; subst h; exact .done hq
    | cons l rest => simp [SinglePass.drive, hq] at h
  | fuel + 1, σ, σ', h => by
    cases hq : σ.queue with
    | nil => simp only [SinglePass.drive, hq, Except.ok.injEq] at h; subst h; exact .done hq
    | cons l rest =>
      simp only [SinglePass.drive, hq] at h
      cases hv : visit { σ with queue := rest } l with
      | error e => rw [hv] at h; cases h
      | ok σ₁ => rw [hv] at h; exact .step hq hv (drives_of_drive fuel σ₁ σ' h)

/-- A drive's result has an empty queue. -/
theorem Drives.queue {visit : SinglePass.WalkState ι G → Nat → Except (SinglePass.WalkStop ι G) (SinglePass.WalkState ι G)}
    {σ σ' : SinglePass.WalkState ι G} (h : Drives visit σ σ') : σ'.queue = [] := by
  induction h with
  | done hq => exact hq
  | step _ _ _ ih => exact ih

/-- **A property every visit keeps holds of a drive's result.** -/
theorem Drives.inv {visit : SinglePass.WalkState ι G → Nat → Except (SinglePass.WalkStop ι G) (SinglePass.WalkState ι G)}
    (Q : SinglePass.WalkState ι G → Prop)
    (hstep : ∀ σ σ₁ l rest, σ.queue = l :: rest → Q σ → visit { σ with queue := rest } l = .ok σ₁ → Q σ₁)
    {σ σ' : SinglePass.WalkState ι G} (h : Drives visit σ σ') (h0 : Q σ) : Q σ' := by
  induction h with
  | done _ => exact h0
  | step hq hv _ ih => exact ih (hstep _ _ _ _ hq h0 hv)

end Drive

section Record
variable {ι : Type} [Labels ι]

/-- A call's setup (`SinglePass.setup` over its arguments). -/
def RunCall.setup {G : NormalGraph ι} {I : InstanceImageCheck G} (c : Target.RunCall G I) :
    Except (SinglePass.WalkStop ι G) (SinglePass.WalkEnv ι G I × SinglePass.WalkState ι G) :=
  SinglePass.setup G I c.pool c.fuel c.P c.claims c.start c.inputs c.goal c.assertions c.cuts c.candidates
    c.entryIndices c.suggestions c.known c.codes c.aliases c.passChecker c.answers c.reference c.debugNode
    c.bound c.givenImplies c.givenArgs c.ensures c.givenInputs c.entrySeparation c.observe c.tracing
    c.observeEntry c.regional false c.framed c.givenFresh c.poly.isSome

/-- The walk of a call (`SinglePass.runWalk` over its arguments). -/
def RunCall.walk {G : NormalGraph ι} {I : InstanceImageCheck G} (c : Target.RunCall G I) :
    Except (SinglePass.WalkStop ι G) (SinglePass.WalkState ι G × Nat) :=
  SinglePass.runWalk G I c.pool c.fuel c.P c.claims c.start c.inputs c.goal c.assertions c.cuts c.candidates
    c.entryIndices c.suggestions c.known c.codes c.aliases c.passChecker c.answers c.reference c.debugNode
    c.bound c.givenImplies c.givenArgs c.ensures c.givenInputs c.entrySeparation c.observe c.tracing
    c.observeEntry c.regional false c.framed c.givenFresh c.poly.isSome

omit [Labels ι] in
private theorem outcome_after_effectSpec {out : SinglePass.Outcome ι} {es : Option EffectSpecCheck.Goal}
    {chk : EffectSpecCheck.Goal → Bool} {msg : EffectSpecCheck.Goal → String}
    (h : (match out, es with
      | .accepted, some g => if chk g = true then SinglePass.Outcome.accepted else SinglePass.Outcome.refused (msg g)
      | out, _ => out) = SinglePass.Outcome.accepted) :
    out = .accepted ∧ ∀ g, es = some g → chk g = true := by
  cases out with
  | accepted =>
    refine ⟨rfl, fun g hg => ?_⟩
    rw [hg] at h
    dsimp only at h
    split at h
    · rename_i hc; exact hc
    · cases h
  | _ => cases es <;> cases h

omit [Labels ι] in
private theorem outcome_after_poly {out : SinglePass.Outcome ι} {po : Option PolyCalls.Goal}
    {co : Option LocalConfinement.Table} {chk : PolyCalls.Goal → LocalConfinement.Table → Bool}
    {msg : PolyCalls.Goal → LocalConfinement.Table → String}
    (h : (match out, po, co with
      | .accepted, some g, some conf =>
          if chk g conf = true then SinglePass.Outcome.accepted else SinglePass.Outcome.refused (msg g conf)
      | out, _, _ => out) = SinglePass.Outcome.accepted) :
    out = .accepted ∧ ∀ g conf, po = some g → co = some conf → chk g conf = true := by
  cases out with
  | accepted =>
    refine ⟨rfl, fun g conf hpo hco => ?_⟩
    rw [hpo, hco] at h
    dsimp only at h
    split at h
    · rename_i hc; exact hc
    · cases h
  | _ => cases po <;> cases co <;> cases h

omit [Labels ι] in
private theorem outcome_after_if {out : SinglePass.Outcome ι} {b : Bool} {msg : String}
    (h : (if b = true then out else SinglePass.Outcome.refused msg) = SinglePass.Outcome.accepted) :
    b = true ∧ out = .accepted := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

/-- **An accepted call's walk**: either it stopped with an accepted
outcome, or it returned a record that visited at least the nodes the start
reaches, its answers those the call leaves (`run` is the record's
`Walk.outcome`). -/
theorem walk_of_accepts' {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} (h : c.AcceptsWalk after) :
    (∃ stop : SinglePass.WalkStop ι G, RunCall.walk c = .error stop ∧ stop.outcome.outcome = .accepted) ∨
      ∃ σ reach, RunCall.walk c = .ok (σ, reach) ∧ reach ≤ σ.walk.visited ∧ σ.answers = after := by
  obtain ⟨counts, trace, h⟩ := h
  unfold Target.RunCall.result SinglePass.run at h
  cases hw : RunCall.walk c with
  | error stop =>
    unfold RunCall.walk at hw
    rw [hw] at h
    exact .inl ⟨stop, rfl, (Prod.mk.inj h).1⟩
  | ok p =>
    obtain ⟨σ, reach⟩ := p
    unfold RunCall.walk at hw
    rw [hw] at h
    have ho0 := (Prod.mk.inj h).1
    have ha : σ.answers = after := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
    have ho1 := (outcome_after_poly ho0).1
    have hconf_out := (outcome_after_effectSpec ho1).1
    have hout : σ.walk.outcome reach = .accepted := by
      cases hc : c.confinement with
      | none =>
        simp only [hc] at hconf_out
        split at hconf_out
        · cases hconf_out
        · exact hconf_out
      | some conf =>
        simp only [hc] at hconf_out
        exact (outcome_after_if hconf_out).2
    refine .inr ⟨σ, reach, rfl, ?_, ha⟩
    unfold SinglePass.Walk.outcome at hout
    split at hout
    · cases hout
    · omega

/-- **An accepted call with a confinement table** has `c.framed = combinedFramed conf c.poly`
and passed `SinglePass.checkWalkConfinement` on the walk it returned. -/
theorem confinement_of_accepts {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {conf : LocalConfinement.Table}
    (h : c.AcceptsWalk after) (hc : c.confinement = some conf)
    {σ reach} (hw : RunCall.walk c = .ok (σ, reach)) :
    c.framed = SinglePass.combinedFramed conf c.poly ∧
      SinglePass.checkWalkConfinement G (if c.poly.isSome then I else after.images I) c.codes after.summaries.toList c.P c.claims c.start c.inputs.length conf σ.walk
        (match c.poly with | some g => g.extraCallSpecAt | none => fun _ => none)
        (match c.poly with | some g => g.selfPoly.isNone | none => false) = true := by
  obtain ⟨counts, trace, h⟩ := h
  unfold Target.RunCall.result SinglePass.run at h
  unfold RunCall.walk at hw
  rw [hw, hc] at h
  have ho0 := (Prod.mk.inj h).1
  have ha : σ.answers = after := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  subst ha
  have hconf_out := (outcome_after_effectSpec (outcome_after_poly ho0).1).1
  dsimp only at hconf_out
  have hcond := (outcome_after_if hconf_out).1
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  exact hcond.1.1

/-- **An accepted call with a confinement table** passed
`SinglePass.checkStartDirectPublic` on its start node. -/
theorem startDirectPublic_of_accepts_any {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {conf : LocalConfinement.Table}
    (h : c.AcceptsWalk after) (hc : c.confinement = some conf)
    {σ reach} (hw : RunCall.walk c = .ok (σ, reach)) :
    SinglePass.checkStartDirectPublic c.inputs.length c.start conf = true := by
  obtain ⟨counts, trace, h⟩ := h
  unfold Target.RunCall.result SinglePass.run at h
  unfold RunCall.walk at hw
  rw [hw, hc] at h
  have ho0 := (Prod.mk.inj h).1
  have ha : σ.answers = after := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  subst ha
  have hconf_out := (outcome_after_effectSpec (outcome_after_poly ho0).1).1
  dsimp only at hconf_out
  have hcond := (outcome_after_if hconf_out).1
  simp only [Bool.and_eq_true] at hcond
  exact hcond.1.2

/-- **An accepted call with a confinement table** passed
`SinglePass.checkStartNoConfined` on its start node. -/
theorem startNoConfined_of_accepts_any {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {conf : LocalConfinement.Table}
    (h : c.AcceptsWalk after) (hc : c.confinement = some conf)
    {σ reach} (hw : RunCall.walk c = .ok (σ, reach)) :
    SinglePass.checkStartNoConfined c.inputs.length c.start conf = true := by
  obtain ⟨counts, trace, h⟩ := h
  unfold Target.RunCall.result SinglePass.run at h
  unfold RunCall.walk at hw
  rw [hw, hc] at h
  have ho0 := (Prod.mk.inj h).1
  have ha : σ.answers = after := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  subst ha
  have hconf_out := (outcome_after_effectSpec (outcome_after_poly ho0).1).1
  dsimp only at hconf_out
  have hcond := (outcome_after_if hconf_out).1
  simp only [Bool.and_eq_true] at hcond
  exact hcond.2

/-- **An accepted non-polymorphic call with a confinement table** passed
`SinglePass.checkStartDirectPublic` on its start node. -/
theorem startDirectPublic_of_accepts {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {conf : LocalConfinement.Table}
    (h : c.AcceptsWalk after) (hc : c.confinement = some conf) (_hpoly : c.poly = none)
    {σ reach} (hw : RunCall.walk c = .ok (σ, reach)) :
    SinglePass.checkStartDirectPublic c.inputs.length c.start conf = true :=
  startDirectPublic_of_accepts_any h hc hw

/-- **An accepted call with an effect-spec goal** passed
`SinglePass.checkWalkEffectSpec` on the walk it returned. -/
theorem effectSpec_of_accepts {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {g : EffectSpecCheck.Goal}
    (h : c.AcceptsWalk after) (hes : c.effectSpec = some g)
    {σ reach} (hw : RunCall.walk c = .ok (σ, reach)) :
    SinglePass.checkWalkEffectSpec G (after.images I) c.codes after.summaries.toList c.P c.claims c.start g σ.walk
      (match c.poly with | some pg => pg.extraCallSpecAt | none => fun _ => none)
      (if c.poly.isSome then none else c.confinement.bind (·.modHolders))
      (if c.poly.isSome then 0 else c.inputs.length)
      (if c.poly.isSome then {} else g.confined)
      (if c.poly.isSome then fun _ => [] else
        match c.confinement with
        | some conf => fun l => if conf.framedNodes.contains l then (conf.at l).owned else []
        | none => fun _ => [])
      (if c.poly.isSome then [] else c.freshCodes)
      (!c.poly.isSome)
      (if c.poly.isSome then [] else c.inputs)
      (if c.poly.isSome then fun _ => [] else SinglePass.specConfOwnedArr c.confinement) = true := by
  obtain ⟨counts, trace, h⟩ := h
  unfold Target.RunCall.result SinglePass.run at h
  unfold RunCall.walk at hw
  rw [hw] at h
  have ho0 := (Prod.mk.inj h).1
  have ha : σ.answers = after := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  subst ha
  exact (outcome_after_effectSpec (outcome_after_poly ho0).1).2 g hes

/-- **An accepted call with a polymorphic goal and confinement table** passed
`SinglePass.checkWalkPoly` on the walk it returned. -/
theorem poly_of_accepts {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} {g : PolyCalls.Goal} {conf : LocalConfinement.Table}
    (h : c.AcceptsWalk after) (hp : c.poly = some g) (hc : c.confinement = some conf)
    {σ reach} (hw : RunCall.walk c = .ok (σ, reach)) :
    ScopedCallbacks.assertionsDisjointFrom c.claims g c.assertions = true ∧
    SinglePass.checkWalkPoly G I c.codes after.summaries.toList c.P c.claims c.start c.inputs c.polyCodes g conf σ.walk c.entryIndices c.ensures c.goal.slot = true := by
  obtain ⟨counts, trace, h⟩ := h
  unfold Target.RunCall.result SinglePass.run at h
  unfold RunCall.walk at hw
  rw [hw] at h
  have ho0 := (Prod.mk.inj h).1
  have ha : σ.answers = after := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
  subst ha
  exact Bool.and_eq_true _ _ |>.mp ((outcome_after_poly ho0).2 g conf hp hc)

variable (ι) in
/-- **A stopped walk is never accepted**: every outcome `runWalk` stops
with is a refusal, a gap or an observation (`WalkStopsRefuse`, by the stop's
type: `walkStopsRefuse`). -/
def WalkStopsRefuse : Prop :=
  ∀ (G : NormalGraph ι) (I : InstanceImageCheck G) (c : Target.RunCall G I) (stop : SinglePass.WalkStop ι G),
    RunCall.walk c = .error stop → stop.outcome.outcome ≠ .accepted

/-- **A stopped walk is never accepted, by its type**
(`StopOutcome.outcome_ne_accepted`). -/
theorem walkStopsRefuse : WalkStopsRefuse ι :=
  fun _ _ _ stop _ => stop.outcome.outcome_ne_accepted

/-- **An accepted call's walk returned** (`walk_of_accepts'` and
`WalkStopsRefuse`). -/
theorem walk_of_accepts (hstop : WalkStopsRefuse ι) {G : NormalGraph ι} {I : InstanceImageCheck G}
    {c : Target.RunCall G I} {after : Answered G} (h : c.AcceptsWalk after) :
    ∃ σ reach, RunCall.walk c = .ok (σ, reach) ∧ reach ≤ σ.walk.visited ∧ σ.answers = after := by
  rcases walk_of_accepts' h with ⟨stop, hw, ha⟩ | h
  · exact (hstop G I c stop hw ha).elim
  · exact h

/-- **A successful setup checked the program's syntax**: each node
expression of the call's program mentions no location
(`ObjectCoherence.sourceTerm`). -/
theorem setup_source {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I} {p} (h : RunCall.setup c = .ok p) :
    c.P.all (fun node => ObjectCoherence.sourceTerm node.expression) = true := by
  unfold RunCall.setup SinglePass.setup at h
  repeat' (first | split at h | extract_lets at h)
  all_goals first | (cases h; done) | skip
  all_goals
    rename_i hsrc
    first
      | exact Bool.not_eq_false' _ |>.mp hsrc
      | (simp only [Bool.not_eq_true'] at *; simp_all)

/-- **An accepted call's program mentions no location** (`setup_source`). -/
theorem accepts_source {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : Answered G} (h : c.AcceptsWalk after) :
    c.P.all (fun node => ObjectCoherence.sourceTerm node.expression) = true := by
  obtain ⟨σ, reach, hw, -, -⟩ := walk_of_accepts walkStopsRefuse h
  unfold RunCall.walk SinglePass.runWalk at hw
  cases hr : RunCall.setup c with
  | error stop =>
    unfold RunCall.setup at hr
    simp only [hr, bind, Except.bind] at hw
    cases hw
  | ok p => exact setup_source hr

omit [Labels ι] in
/-- **The record read as the proof's walk**, with the loop heads `heads`: a
label visited where its record says so; its recorded entry state and
implications; into a node other than a head, the states and implications
the processed edges carried, in order; into a head, its own entry where a
processed edge enters it. -/
def ofPass (r : SinglePass.Walk ι) (heads : Nat → Bool) : Walk ι where
  visited l := ∃ x, r.labels[l]? = some x ∧ x.visited = true
  entry l := ((r.labels[l]?).bind (·.entry)).getD { names := [] }
  implies l := ((r.labels[l]?).map (·.implies)).getD []
  incoming t := if heads t then
      (if r.edges.toList.any (·.target.label == t) then
        [(((r.labels[t]?).bind (·.entry)).getD { names := [] }, ((r.labels[t]?).map (·.implies)).getD [])] else [])
    else ((r.incoming[t]?).getD []).zip ((r.incomingImpl[t]?).getD [])

omit [Labels ι] in
/-- **Each edge state into a head is the head's entry**, by the reading. -/
theorem ofPass_heads (r : SinglePass.Walk ι) (heads : Nat → Bool) :
    ∀ t, heads t = true → ∀ e ∈ (ofPass r heads).incoming t,
      e = ((ofPass r heads).entry t, (ofPass r heads).implies t) := by
  intro t ht e he
  simp only [ofPass, ht, ite_true] at he
  split at he
  · exact List.mem_singleton.mp he
  · simp at he

/-- **A call's loop heads cut every cycle of the nodes `loopHeads`
reaches** (`loopHeads_cuts`; the start marked besides,
`HeadsCutCycles.mono`). -/
theorem passHeads_cuts {G : NormalGraph ι} {I : InstanceImageCheck G}
    (c : Target.RunCall G I) :
    HeadsCutCycles (SinglePass.nodeSucc c.P.toArray) c.P.toArray.size
      (fun t => (SinglePass.loopHeads c.P.toArray c.start).2[t]?.getD false) (passHeads c) := by
  refine HeadsCutCycles.mono (fun v hv => ?_) (loopHeads_cuts c.P.toArray c.start)
  unfold passHeads passIsHead
  split
  · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split
    · rename_i hs
      subst hs
      by_cases hlt : c.start < (SinglePass.loopHeads c.P.toArray c.start).1.size
      · simp [hlt]
      · simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hv
    · exact hv
  · exact hv

/-- The initial in-degrees of the reached graph, with heads cut. -/
@[nospecialize] def passDegrees {G : NormalGraph ι} {I : InstanceImageCheck G} (c : Target.RunCall G I) : Array Nat :=
  SinglePass.inDegrees c.P.toArray (SinglePass.loopHeads c.P.toArray c.start).2 (passIsHead c.P c.start)

/-- The setup marks targets with more than one incoming edge as merges. -/
@[nospecialize] def passMerging {G : NormalGraph ι} {I : InstanceImageCheck G} (c : Target.RunCall G I) : Array Bool :=
  (passDegrees c).map (· > 1)

/-- A budget of at least two selects a merge. -/
theorem passMerging_of_degree {G : NormalGraph ι} {I : InstanceImageCheck G} (c : Target.RunCall G I) (t : Nat)
    (h : 2 ≤ ((passDegrees c)[t]?).getD 0) : (passMerging c)[t]! = true := by
  simp only [passMerging, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases hd : (passDegrees c)[t]? with
  | none => simp [hd] at h
  | some n =>
    simp only [hd, Option.getD_some] at h
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq]
    omega

/-- A call's written assertions by label (`byLabel`, as `runWalk` reads
them). -/
def passStated {G : NormalGraph ι} {I : InstanceImageCheck G} (c : Target.RunCall G I) (t : Nat) :
    Option HeapKnowledge.Knowledge :=
  (CertificateProducer.byLabel c.P.toArray.size c.assertions)[t]?.getD none

omit [Labels ι] in
/-- A record's edges into each merge, as the merge reads them. -/
def passEdgesIn (r : SinglePass.Walk ι) (t : Nat) :
    List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping) :=
  (r.incomingEdges[t]?).getD []

omit [Labels ι] in
/-- A record's fresh counter at each merge, where the merge started. -/
def passFresh (r : SinglePass.Walk ι) (t : Nat) : Nat :=
  (((r.labels[t]?).bind (·.merge)).map (·.2)).getD 0

/-- **What the driver's record of a returned walk gives**, read as the
proof's walk (`ofPass`): every visited node checked with its searches as
oracles; the walk's construction with the written facts (`TraversedA`);
the start entered. -/
structure RecordSound (G : NormalGraph ι) (I : InstanceImageCheck G) (c : Target.RunCall G I)
    (σ : SinglePass.WalkState ι G) : Prop where
  node : ∀ l, (ofPass σ.walk (passHeads c)).visited l →
    Nonempty (NodeChecked G I c.codes c.passChecker c.P (ofPass σ.walk (passHeads c)) (List.range c.inputs.length)
      (passCtx c) l c.poly.isSome)
  traversed : TraversedA G (ofPass σ.walk (passHeads c)) (List.range c.inputs.length) (passHeads c) (passCtx c)
    (passEdgesIn σ.walk) (passFresh σ.walk) (passStated c)
  start : StartEntered c (ofPass σ.walk (passHeads c)) (passCtx c) (passStated c)
  merging : ∀ t, passHeads c t = false →
    2 ≤ ((ofPass σ.walk (passHeads c)).incoming t).length → (passMerging c)[t]! = true

variable (ι) in
/-- **(Named hypothesis) The driver's record of an accepted call is
sound** (`RecordSound`): a walk that returned, visiting at least the nodes
the start reaches, whose final summaries are sound. -/
def RecordsSound : Prop :=
  ∀ (G : NormalGraph ι) (I : InstanceImageCheck G) (c : Target.RunCall G I) (σ : SinglePass.WalkState ι G) reach,
    RunCall.walk c = .ok (σ, reach) → reach ≤ σ.walk.visited →
    SummariesSound G I σ.answers.summaries.toList → RecordSound G I c σ

/-- **(`run_traversedA`) The driver's walk from its record**: an accepted
call's walk returned (`walk_of_accepts`), its record read as the proof's
walk (`ofPass`), each edge state into a head the head's entry
(`ofPass_heads`), the rest from `RecordsSound`. -/
theorem run_traversedA (hstop : WalkStopsRefuse ι) (hrec : RecordsSound ι) : RunTraversedA ι := by
  intro G I c after hacc hsums
  obtain ⟨σ, reach, hw, hle, ha⟩ := walk_of_accepts hstop hacc
  have hr := hrec G I c σ reach hw hle (ha ▸ hsums)
  exact ⟨⟨ofPass σ.walk (passHeads c), passHeads c, passCtx c, passEdgesIn σ.walk, passFresh σ.walk,
    passStated c, fun l hl => Classical.choice (hr.node l hl), hr.traversed, ofPass_heads σ.walk (passHeads c),
    hr.start, (fun _ => rfl), rfl, rfl⟩⟩

end Record

end Verification.TolerantFrames
