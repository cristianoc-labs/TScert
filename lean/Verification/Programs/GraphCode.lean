module

public import Verification.Programs.Parametricity
public import Verification.Programs.ExpressionEffects
public import Verification.Programs.FrameChecks
public import Verification.Programs.CodeConditions

@[expose] public section

/-! # Graph code: a closure whose body is a checked graph

A closure's code may be a control-flow graph (`CallCode.graph`), the body form
a module function has. Invoking it starts a run of that graph at its entry
(`Tm.goto`), which the term machine executes node by node (`Tm.frame`), with
the graph machine's transitions as its steps. This file proves that the two
machines agree: a run of graph code simulates `ControlFlow.Transition`
step for step, so the graph checker's safety theorem (`accepted_inputs_safe`)
is safety of the term that runs the code. -/
namespace Verification.GraphCode
variable {ε : Verification.HeapKnowledge.EntryState}
open ControlFlow PointClaims ProgramTyping PositiveGraphs PositiveRules
open PositiveCertificates (InstanceImageCheck finiteInstanceImages)
open CertificateProducer (successors)

/-- The graph a code's node lists describe. -/
def program (E : List Tm) (K : List (Continuation × Option Target)) : Program :=
  (E.zip K).map fun (e, k, x) => ⟨e, k, x⟩

theorem program_node {E : List Tm} {K : List (Continuation × Option Target)} {l : Nat}
    {node : Node} (h : (program E K)[l]? = some node) :
    E[l]? = some node.expression ∧ K[l]? = some (node.continuation, node.handler) := by
  simp only [program, List.getElem?_map] at h
  obtain ⟨⟨e, k, x⟩, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.getElem?_zip_eq_some.mp hz
  exact ⟨this.1, this.2⟩

theorem push_envOf (v : Tm) (L : List Tm) (d : Tm) : push v (envOf L d) = envOf (v :: L) d := by
  funext i; cases i <;> rfl

theorem mapEnv_envOf (m : Option (List Nat)) (L : List Tm) (d : Tm) :
    mapEnv m (envOf L d) = envOf (envMap m L d).1 (envMap m L d).2 := by
  funext i
  cases m with
  | none => rfl
  | some slots =>
    simp only [mapEnv, slot, envOf, envMap]
    by_cases hi : i < slots.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · have hn : slots[i]? = none := List.getElem?_eq_none (by omega)
      simp [List.getD_eq_getElem?_getD, hn]

/-- A term that runs graph code, and the graph machine's state it stands for. -/
inductive Sim (E : List Tm) (K : List (Continuation × Option Target)) : Tm → State → Prop where
  | goto : Sim E K (.goto E K l L d comp) (.at l (envOf L d))
  | frame : Sim E K (.frame E K t L d k x comp) (.eval t (envOf L d) k x)
  | done : isVal v = true → Sim E K v (.done v)
  | raised : isVal v = true → isSourceVal v = true → Sim E K (.throw v) (.raised v)

theorem sim_goto {E K l m L d} :
    Sim E K (.goto E K l (envMap m L d).1 (envMap m L d).2 comp) (.at l (mapEnv m (envOf L d))) := by
  rw [mapEnv_envOf]; exact .goto

/-- Each transition of the graph is one step of the term that runs it. -/
theorem sim_step {E K ts s h h' s'} (hs : Sim E K ts s)
    (step : Transition (program E K) h s h' s') : ∃ ts', Step h ts h' ts' ∧ Sim E K ts' s' := by
  cases hs with
  | goto =>
    cases step with
    | enter hn =>
      obtain ⟨he, hk⟩ := program_node hn
      exact ⟨_, .gotoEnter he hk, .frame⟩
  | frame =>
    cases step with
    | expr st => exact ⟨_, .frameC st, .frame⟩
    | ret hv => exact ⟨_, .frameRet hv, .done hv⟩
    | bind hv =>
      refine ⟨_, .frameBind hv, ?_⟩
      rw [push_envOf]; exact sim_goto
    | effect hv => exact ⟨_, .frameEffect hv, sim_goto⟩
    | yes => exact ⟨_, .frameYes, sim_goto⟩
    | no => exact ⟨_, .frameNo, sim_goto⟩
    | yesBind =>
      refine ⟨_, .frameYesBind, ?_⟩
      rw [push_envOf]; exact sim_goto
    | noBind =>
      refine ⟨_, .frameNoBind, ?_⟩
      rw [push_envOf]; exact sim_goto
    | tagBind hv =>
      refine ⟨_, .frameTag hv, ?_⟩
      rw [push_envOf]; exact sim_goto
    | handle hr =>
      refine ⟨_, .frameHandle hr, ?_⟩
      rw [push_envOf]; exact sim_goto
    | raise hr => exact ⟨_, .frameRaise hr, .raised (raises_val hr) (raises_sourceVal hr)⟩
  | done hv => cases step
  | raised _ _ => cases step

/-- An environment's values are a list's, or its default. -/
theorem envOf_refs {n : Nat} {W : WorldT n} {L : List Tm} {d : Tm} (hr : ∀ i, RefsOk W (envOf L d i)) :
    (∀ a ∈ L, RefsOk W a) ∧ RefsOk W d := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    have := hr i
    simpa [envOf, List.getD_eq_getElem?_getD, hi] using this
  · have := hr L.length
    simpa [envOf] using this

theorem envOf_refs_of {n : Nat} {W : WorldT n} {L : List Tm} {d : Tm} (hL : ∀ a ∈ L, RefsOk W a)
    (hd : RefsOk W d) : ∀ i, RefsOk W (envOf L d i) := by
  intro i
  simp only [envOf]
  rcases getD_mem_or L i d with h | h
  · exact hL _ h
  · rw [h]; exact hd

/-- **A graph run's term refers to what its state does**, and to the code's
node expressions. -/
theorem sim_refs {E K ts s} {n : Nat} {W : WorldT n} (hs : Sim E K ts s) (hE : ∀ e ∈ E, RefsOk W e)
    (hr : StateRefs W s) : RefsOk W ts := by
  cases hs with
  | goto =>
    obtain ⟨hL, hd⟩ := envOf_refs hr
    intro r hr'
    simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap] at hr'
    rcases hr' with (⟨e, he, h⟩ | ⟨a, ha, h⟩) | h
    · exact hE e he r h
    · exact hL a ha r h
    · exact hd r h
  | frame =>
    obtain ⟨ht, hρ⟩ := hr
    obtain ⟨hL, hd⟩ := envOf_refs hρ
    intro r hr'
    simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap] at hr'
    rcases hr' with ((⟨e, he, h⟩ | h) | ⟨a, ha, h⟩) | h
    · exact hE e he r h
    · exact ht r h
    · exact hL a ha r h
    · exact hd r h
  | done => exact hr
  | raised => exact fun r h => hr r (by simpa [refs] using h)

/-- The code's nodes are its node expressions'. -/
theorem program_refs {n : Nat} {W : WorldT n} {E : List Tm} {K : List (Continuation × Option Target)}
    (hE : ∀ e ∈ E, RefsOk W e) : ∀ node ∈ program E K, RefsOk W node.expression := by
  intro node hm
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hm
  exact hE _ (List.mem_of_getElem? (program_node hl).1)

/-- A graph run's entry refers to its code's node expressions and its frame. -/
theorem goto_refs {n : Nat} {W : WorldT n} {E : List Tm} {K : List (Continuation × Option Target)}
    {l : Nat} {L : List Tm} {d : Tm} (href : RefsOk W (.goto E K l L d comp)) :
    (∀ e ∈ E, RefsOk W e) ∧ ∀ i, RefsOk W (envOf L d i) := by
  refine ⟨fun e he r h => href r (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inl ⟨e, he, h⟩)), ?_⟩
  apply envOf_refs_of
  · exact fun a ha r h => href r (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨a, ha, h⟩))
  · exact fun r h => href r (by simp only [refs, refsArgs_eq, List.mem_append]; exact .inr h)

/-- **The term running graph code is as safe as the graph.** -/
theorem safe_of_sim {E K T} : ∀ (n : Nat) (W : WorldT n) (h : Heap) {ts s},
    Sim E K ts s → (∀ e ∈ E, RefsOk W e) → SafeGraph Ξ (program E K) T n W h s → Safe Ξ T n W h ts := by
  intro n
  induction n with
  | zero => intro W h ts s hs hE hg; exact sim_refs hs hE hg
  | succ n ih =>
    intro W h ts s hs hE hg
    obtain ⟨hr, hg⟩ := hg
    refine ⟨sim_refs hs hE hr, ?_⟩
    rcases hg with (⟨v, rfl, hv, hT⟩ | ⟨v, rfl, hsc⟩) | ⟨U, h', s', hx, hu, step, hh, hg⟩
    · cases hs; exact Or.inl (Or.inl ⟨hv, hT⟩)
    · cases hs with
      | raised hv hj => exact Or.inl (Or.inr ⟨v, .throwV hv hj, hsc⟩)
    · obtain ⟨ts', st, hs'⟩ := sim_step hs step
      exact Or.inr ⟨U, h', ts', hx, hu, st, hh,
        ih U h' hs' (fun e he => RefsOk_mono hx (RefsOk_trunc _ (hE e he))) hg⟩

/-- A node of the lists is a node of the graph they describe. -/
theorem program_node_of {E : List Tm} {K : List (Continuation × Option Target)} {l : Nat} {e : Tm}
    {k : Continuation} {x : Option Target} (he : E[l]? = some e) (hk : K[l]? = some (k, x)) :
    (program E K)[l]? = some ⟨e, k, x⟩ := by
  have hz : (E.zip K)[l]? = some (e, (k, x)) := List.getElem?_zip_eq_some.mpr ⟨he, hk⟩
  simp [program, hz]

/-- **Each step of the term that runs graph code is a transition of the
graph** (proved): the converse of `sim_step`. -/
theorem sim_step_back {E K ts s h h' ts'} (hs : Sim E K ts s) (step : Step h ts h' ts') :
    ∃ s', Transition (program E K) h s h' s' ∧ Sim E K ts' s' := by
  cases hs with
  | goto =>
    cases step with
    | gotoEnter he hk => exact ⟨_, .enter (program_node_of he hk), .frame⟩
  | frame =>
    cases step with
    | frameC st => exact ⟨_, .expr st, .frame⟩
    | frameRet hv => exact ⟨_, .ret hv, .done hv⟩
    | frameBind hv => exact ⟨_, .bind hv, by rw [push_envOf]; exact sim_goto⟩
    | frameEffect hv => exact ⟨_, .effect hv, sim_goto⟩
    | frameYes => exact ⟨_, .yes, sim_goto⟩
    | frameNo => exact ⟨_, .no, sim_goto⟩
    | frameYesBind => exact ⟨_, .yesBind, by rw [push_envOf]; exact sim_goto⟩
    | frameNoBind => exact ⟨_, .noBind, by rw [push_envOf]; exact sim_goto⟩
    | frameTag hv => exact ⟨_, .tagBind hv, by rw [push_envOf]; exact sim_goto⟩
    | frameHandle hr => exact ⟨_, .handle hr, by rw [push_envOf]; exact sim_goto⟩
    | frameRaise hr => exact ⟨_, .raise hr, .raised (raises_val hr) (raises_sourceVal hr)⟩
  | done hv => exact absurd step (value_no_step hv)
  | raised hv _ => exact absurd step (raises_no_step (.throwV hv ‹_›))

/-- A graph state's references are those of the term that runs it. -/
theorem stateRefs_of_sim {E K ts s} {n : Nat} {W : WorldT n} (hs : Sim E K ts s) (hr : RefsOk W ts) :
    StateRefs W s := by
  cases hs with
  | goto =>
    refine envOf_refs_of (fun a ha r h => hr r ?_) (fun r h => hr r ?_)
    · simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨a, ha, h⟩)
    · simp only [refs, refsArgs_eq, List.mem_append]; exact .inr h
  | frame =>
    refine ⟨fun r h => hr r ?_, envOf_refs_of (fun a ha r h => hr r ?_) (fun r h => hr r ?_)⟩
    · simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr h))
    · simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨a, ha, h⟩)
    · simp only [refs, refsArgs_eq, List.mem_append]; exact .inr h
  | done => exact hr
  | raised => exact fun r h => hr r (by simpa [refs] using h)

/-- **The graph is as safe as the term that runs it** (proved): the
converse of `safe_of_sim`. -/
theorem safeGraph_of_sim {E K T} : ∀ (n : Nat) (W : WorldT n) (h : Heap) {ts s},
    Sim E K ts s → Safe Ξ T n W h ts → SafeGraph Ξ (program E K) T n W h s := by
  intro n
  induction n with
  | zero => intro W h ts s hs ht; exact stateRefs_of_sim hs ht
  | succ n ih =>
    intro W h ts s hs ht
    obtain ⟨hr, ht⟩ := ht
    refine ⟨stateRefs_of_sim hs hr, ?_⟩
    rcases ht with (⟨hv, hT⟩ | ⟨v, hrs, hsc⟩) | ⟨U, h', ts', hx, hu, st, hh, ht⟩
    · cases hs with
      | goto => simp [isVal] at hv
      | frame => simp [isVal] at hv
      | done => exact .inl (.inl ⟨_, rfl, hv, hT⟩)
      | raised => simp [isVal] at hv
    · cases hs with
      | goto => cases hrs
      | frame => cases hrs
      | done hv => exact absurd hrs (fun h => by rw [raises_not_val h] at hv; contradiction)
      | raised hv _ =>
        cases hrs with
        | throwV => exact .inl (.inr ⟨v, rfl, hsc⟩)
        | throwC hr' => rw [raises_not_val hr'] at hv; contradiction
    · obtain ⟨s', tr, hs'⟩ := sim_step_back hs st
      exact .inr ⟨U, h', s', hx, hu, tr, hh, ih U h' hs' ht⟩

/-- A graph run started at an entry the checker accepted is safe. -/
theorem goto_safe {G : NormalGraph ι} [DecidableEq ι] {images : InstanceImageCheck G} {sums : List (ProgramCertificates.ReadSummary ι)} {Rty : Goal ι}
    {E K C start inputs} {codes : CodeEntry ι → Bool} {entrySeparation : HeapSeparation.Separation}
    {entryIndices : List HeapKnowledge.IndexAtom}
    (hc : checkEntryUsing (sums := sums) (entrySeparation := entrySeparation) (entryIndices := entryIndices)
      G images Rty (program E K) C start inputs codes = true)
    (hcodes : ProgramCertificates.CodesSound G codes) (hsums : ProgramCertificates.SummariesSound G images sums)
    (n W h L d) (he : EnvOk G inputs (envOf L d) n W) (hw : WorldAdm W)
    (hh : HeapOk n W h) (href : RefsOk W (.goto E K start L d comp))
    (hsep : HeapSeparation.Holds entrySeparation (envOf L d) := by exact HeapSeparation.empty_holds _)
    (hidx : HeapKnowledge.IndexHolds ⟨envOf L d, h⟩ entryIndices (envOf L d) h := by exact HeapKnowledge.indexHolds_nil _ _) :
    Safe (excOf G) (GoalHolds G Rty (Rty.argument (envOf L d))) n W h (.goto E K start L d comp) :=
  safe_of_sim n W h .goto (goto_refs href).1
    (accepted_inputs_safe hc n W h (envOf L d) he hw hh (program_refs (goto_refs href).1) (goto_refs href).2
      hcodes hsums hsep hidx)

/-- A normal-return postcondition up to the current budget, independent of the
world chosen by a parallel safety derivation. Throws impose no postcondition. -/
def ReturnsPost (Q : HeapObservations.Post) (n : Nat) (h : Heap) (t : Tm) : Prop :=
  ∀ k h' v, k < n → HeapObservations.Steps k h t h' v → isVal v = true → Q h' v

theorem returnsPost_of_safePost {T Q} : ∀ {n W h t},
    HeapObservations.SafePost Ξ T Q n W h t → ReturnsPost Q n h t := by
  intro n
  induction n with
  | zero => intro W h t hs k h' v hk; omega
  | succ n ih =>
    intro W h t hs k h' v hk run hv
    cases run with
    | refl =>
      rcases hs.2 with (⟨_, _, hq⟩ | hr) | ⟨_, _, _, _, _, st, _, _⟩
      · exact hq
      · exact absurd hr (val_not_thrown hv)
      · exact False.elim (value_no_step hv st)
    | next st run =>
      rcases hs.2 with (⟨ht, _, _⟩ | hr) | ⟨U, h'', t'', _, _, st', _, hs'⟩
      · exact False.elim (value_no_step ht st)
      · exact absurd st hr.no_step
      · obtain ⟨rfl, rfl⟩ := Step_det st st'
        exact ih hs' _ _ _ (by omega) run hv

theorem ReturnsPost.step {Q n h t h' t'} (hp : ReturnsPost Q (n+1) h t)
    (st : Step h t h' t') : ReturnsPost Q n h' t' := by
  intro k h'' v hk run hv
  exact hp (k+1) h'' v (by omega) (.next st run) hv

theorem ReturnsPost.value {Q n h v} (hp : ReturnsPost Q (n+1) h v)
    (hv : isVal v = true) : Q h v := hp 0 h v (by omega) .refl hv

/-- A postcondition of the heap a run raises in, up to the current budget,
independent of the world a parallel safety derivation chose. -/
def RaisesPost (R : Heap → Prop) (n : Nat) (h : Heap) (t : Tm) : Prop :=
  ∀ k h' t' v, k < n → HeapObservations.Steps k h t h' t' → Raises t' v → R h'

theorem raisesPost_of_safePostExc {T Q R} : ∀ {n W h t},
    HeapObservations.SafePostExc Ξ T Q R n W h t → RaisesPost R n h t := by
  intro n
  induction n with
  | zero => intro W h t hs k h' t' v hk; omega
  | succ n ih =>
    intro W h t hs k h' t' v hk run hr
    cases run with
    | refl =>
      rcases hs.2 with (⟨hv, _, _⟩ | ⟨_, hR⟩) | ⟨_, _, _, _, _, st, _, _⟩
      · rw [raises_not_val hr] at hv; contradiction
      · exact hR
      · exact absurd st (raises_no_step hr)
    | next st run =>
      rcases hs.2 with (⟨ht, _, _⟩ | ⟨hth, _⟩) | ⟨U, h'', t'', _, _, st', _, hs'⟩
      · exact False.elim (value_no_step ht st)
      · exact absurd st hth.no_step
      · obtain ⟨rfl, rfl⟩ := Step_det st st'
        exact ih hs' _ h' t' v (by omega) run hr

theorem RaisesPost.step {R n h t h' t'} (hp : RaisesPost R (n+1) h t)
    (st : Step h t h' t') : RaisesPost R n h' t' := by
  intro k h'' t'' v hk run hr
  exact hp (k+1) h'' t'' v (by omega) (.next st run) hr

theorem RaisesPost.raised {R n h t v} (hp : RaisesPost R (n+1) h t) (hr : Raises t v) : R h :=
  hp 0 h t v (by omega) .refl hr

/-! ## Fresh spines along a graph

A run within a footprint may change a spine beyond it where that spine was
allocated during the run: the old locations are those below where the run
started, and a spine allocated later is none of them. A node's facts name the
slots of its entry whose values have such a spine; each edge carries them,
and a node's value adds to them where it is fresh. The facts read no heap:
an object's fields are fixed at its allocation. -/

open Footprints (FreshAt)

/-- The values at the slots `F` have an array spine allocated at or after `b`. -/
def FreshOk (F : List Nat) (b : Nat) (ρ : Env) : Prop := ∀ i ∈ F, FreshAt b (ρ i)

/-- A label's facts: none past the list. -/
def factsAt (facts : List (List Nat)) (l : Nat) : List Nat := facts.getD l []

/-- Labels in a region from which no normal return is possible. Missing
labels are outside the region. Membership is checked at every node. -/
def deadAt (dead : List Bool) (l : Nat) : Bool := dead.getD l false

def deadContinuation (dead : List Bool) (k : Continuation) : Bool :=
  k != .ret && (successors k).all fun t => deadAt dead t.label

def deadHandler (dead : List Bool) (x : Option Target) : Bool :=
  match x with
  | none => true
  | some t => deadAt dead t.label

@[nospecialize] def deadNode (G : NormalGraph ι) (dead : List Bool)
    (node : Node) (c : NodeEvidence ι) : Bool :=
  (ExpressionEffects.emptyType G (result c) || deadContinuation dead node.continuation) &&
    deadHandler dead node.handler

/-- One refinement step after another, each reading the region by label in
constant time, until a step changes nothing or the fuel runs out. -/
def deadIterate (nodes : Array (Node × Bool)) : Nat → Array Bool → Array Bool
  | 0, dead => dead
  | fuel + 1, dead =>
    let at_ := fun (l : Nat) => dead.getD l false
    let next := nodes.map fun (node, empty) =>
      (empty || (node.continuation != .ret && (successors node.continuation).all fun t => at_ t.label)) &&
        (match node.handler with | none => true | some t => at_ t.label)
    if next = dead then dead else deadIterate nodes fuel next

/-- Candidate region, refined by removing nodes whose normal or exceptional
successor may return, under an exceptional bound `Ψ` of `⊤` (none
otherwise). The independent node check validates the result. -/
@[nospecialize] def inferDead (G : NormalGraph ι) (P : Program) (C : Certificate ι) (Ψ : Footprints.Closed) :
    List Bool :=
  if Ψ != .top then [] else
  let nodes := ((P.zip C).map fun (node, c) => (node, ExpressionEffects.emptyType G (result c))).toArray
  (deadIterate nodes (P.length + 1) (Array.replicate P.length true)).toList

/-- Whether a continuation binds the value it receives at slot 0 of its
destinations. -/
def pushes : Continuation → Bool
  | .bind _ | .branchBind _ _ | .tagBind _ _ _ => true
  | _ => false

/-- Whether slot `j` of a destination's environment, before its slot map, is
fresh: the bound value where the continuation binds it and it is fresh, a
source slot otherwise. -/
def freshSlot (F : List Nat) (pushed out : Bool) : Nat → Bool
  | 0 => if pushed then out else F.contains 0
  | j + 1 => if pushed then F.contains j else F.contains (j + 1)

/-- The slots of `D` a destination keeps fresh (`freshSlot` at each slot's
source through `mapping`), with the source's fresh slots `S` as a set: the
inference's filter of an edge, each slot found in constant time. -/
def freshKept (D : List Nat) (S : Std.HashSet Nat) (pushed out : Bool) (mapping : Mapping) : List Nat :=
  if D.isEmpty then [] else
  let arr := mapping.map List.toArray
  D.filter fun i =>
    match (match arr with | none => i | some a => a[i]?.getD 0) with
    | 0 => if pushed then out else S.contains 0
    | j + 1 => if pushed then S.contains j else S.contains (j + 1)

/-- A list of slots as a set. -/
def slotSet (F : List Nat) : Std.HashSet Nat := F.foldl (·.insert ·) {}

/-- The destinations' facts follow from the source's and from the node's
value, fresh where `out`; and a return under a fresh-result goal returns a
fresh value. -/
def edgesFresh (facts : List (List Nat)) (F : List Nat) (out ret : Bool) (k : Continuation) : Bool :=
  (successors k).all (fun t => (factsAt facts t.label).all fun i =>
    freshSlot F (pushes k) out (slot t.mapping i)) &&
    (k != .ret || !ret || out)

/-- What an edge check establishes of the value a node returns. -/
def TargetsFresh (facts : List (List Nat)) (b : Nat) (ret : Bool) (ρ : Env) (v : Tm) (k : Continuation) : Prop :=
  (∀ t ∈ successors k, FreshOk (factsAt facts t.label) b
    (mapEnv t.mapping (if pushes k then push v ρ else ρ))) ∧
    (k = .ret → ret = true → FreshAt b v)

/-- **The edge transfer of slot facts**, for any property `P` of a slot's
value that reads no heap: the destinations' facts hold where the source's
do and the node's value has `P` where `out`. -/
theorem edgesFresh_holds {P : Tm → Prop} {facts : List (List Nat)} {F : List Nat} {out ret : Bool}
    {k : Continuation} {ρ : Env} {v : Tm} (he : edgesFresh facts F out ret k = true)
    (hF : ∀ i ∈ F, P (ρ i)) (hout : out = true → P v) :
    ∀ t ∈ successors k, ∀ i ∈ factsAt facts t.label,
      P (mapEnv t.mapping (if pushes k then push v ρ else ρ) i) := by
  simp only [edgesFresh, Bool.and_eq_true, List.all_eq_true] at he
  intro t ht i hi
  have hs := he.1 t ht i hi
  simp only [mapEnv]
  generalize slot t.mapping i = j at hs ⊢
  cases hp : pushes k
  · simp only [hp, Bool.false_eq_true, ite_false] at hs ⊢
    cases j with
    | zero => exact hF 0 (by simpa [freshSlot] using hs)
    | succ j => exact hF (j + 1) (by simpa [freshSlot] using hs)
  · simp only [hp, ite_true] at hs ⊢
    cases j with
    | zero => exact hout (by simpa [freshSlot] using hs)
    | succ j => exact hF j (by simpa [freshSlot] using hs)

theorem edgesFresh_sound {facts : List (List Nat)} {F : List Nat} {out ret : Bool} {k : Continuation}
    {b : Nat} {ρ : Env} {v : Tm} (he : edgesFresh facts F out ret k = true)
    (hF : FreshOk F b ρ) (hout : out = true → FreshAt b v) : TargetsFresh facts b ret ρ v k := by
  refine ⟨fun t ht => edgesFresh_holds (P := FreshAt b) he hF hout t ht, fun hk hr => ?_⟩
  simp only [edgesFresh, Bool.and_eq_true] at he
  subst hk
  simp [hr] at he
  exact hout he.2

/-- A slot copy of a fresh slot. -/
def varFresh (F : List Nat) : Tm → Bool
  | .var j => F.contains j
  | _ => false

/-- A call at a selected signature stating a fresh result. -/
def callFresh [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι)) (c : NodeEvidence ι) (t : Tm) : Bool :=
  (match ExpressionEffects.selectedEffect c.expression with
    | some eff => eff.schema.normal.freshResult
    | none => false) &&
    ExpressionEffects.selectedOperands c.expression &&
    decide ((ProgramCertificates.claim c.expression).term = t) &&
    ProgramCertificates.checkTreeUsing G images c.expression (sums := sums)

/-- A call whose receiver is a slot holding a fresh spine. -/
def receiverFresh (F : List Nat) : Tm → Bool
  | .invoke _ (.var j) _ => F.contains j
  | _ => false

/-- The call positions, from `i`, of actuals that are slots holding a fresh
spine. -/
def freshActuals (F : List Nat) : List Tm → Nat → List Nat
  | [], _ => []
  | a :: as, i => (if varFresh F a then [i] else []) ++ freshActuals F as (i + 1)

/-- **The fresh call positions** of a call or a construction: the receiver
(`0`) and each actual (`i + 1` for the `i`-th) that is a slot holding a
fresh spine. -/
def freshPositions (F : List Nat) : Tm → List Nat
  | .invoke _ r args => (if varFresh F r then [0] else []) ++ freshActuals F args 1
  | .construct _ args => freshActuals F args 1
  | _ => []

theorem freshActuals_mem {F : List Nat} {args : List Tm} {k i : Nat} (hi : i ∈ freshActuals F args k) :
    k ≤ i ∧ ∃ j, args[i - k]? = some (.var j) ∧ j ∈ F := by
  induction args generalizing k with
  | nil => cases hi
  | cons a as ih =>
    simp only [freshActuals, List.mem_append] at hi
    rcases hi with hi | hi
    · split at hi
      · rename_i hv
        simp only [List.mem_singleton] at hi
        subst hi
        cases a <;> simp only [varFresh, Bool.false_eq_true] at hv
        exact ⟨Nat.le_refl _, _, by simp, List.contains_iff_mem.mp hv⟩
      · cases hi
    · obtain ⟨hk, j, hj, hF⟩ := ih hi
      refine ⟨by omega, j, ?_, hF⟩
      rw [show i - k = (i - (k + 1)) + 1 by omega]
      simpa using hj

/-- **The receiver's position is fresh exactly where its slot is**: the
positions' `0` is `receiverFresh`. -/
theorem freshPositions_zero (F : List Nat) (t : Tm) : (freshPositions F t).contains 0 = receiverFresh F t := by
  have hnot : ∀ args, (freshActuals F args 1).contains 0 = false := fun args => by
    cases h : (freshActuals F args 1).contains 0
    · rfl
    · have := (freshActuals_mem (List.contains_iff_mem.mp h)).1
      omega
  cases t <;> simp only [freshPositions, receiverFresh, List.contains_nil]
  case invoke f r args =>
    rw [List.contains_append, hnot, Bool.or_false]
    cases r <;> simp [varFresh]
  case construct f args => exact hnot args

/-- **The fresh positions hold fresh spines** at the call's positions
(`callEnv`), where the slots `F` do. -/
theorem freshPositions_sound {F : List Nat} {b : Nat} {ρ : Env} {t : Tm} (hF : FreshOk F b ρ) :
    Footprints.FreshPositions (freshPositions F t)
      b (CallEffects.callEnv (ExpressionEffects.receiverOf (instantiate 0 ρ t))
        (ExpressionEffects.actualsOf (instantiate 0 ρ t))) := by
  have hact : ∀ (r : Tm) (args : List Tm) i, i ∈ freshActuals F args 1 →
      FreshAt b (CallEffects.callEnv r (args.map (instantiate 0 ρ)) i) := by
    intro r args i hi
    obtain ⟨hk, j, hj, hjF⟩ := freshActuals_mem hi
    have hi0 : i ≠ 0 := by omega
    have hget : (args.map (instantiate 0 ρ)).getD (i - 1) .undef = ρ j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hj]
      simp [instantiate]
    simp only [CallEffects.callEnv, hi0, ite_false, hget]
    exact hF j hjF
  intro i hi
  cases t <;> simp only [freshPositions, List.not_mem_nil] at hi
  case invoke f r args =>
    simp only [instantiate, instantiateArgs_eq_map, ExpressionEffects.receiverOf, ExpressionEffects.actualsOf]
    rcases List.mem_append.mp hi with hi | hi
    · split at hi
      · rename_i hv
        simp only [List.mem_singleton] at hi
        subst hi
        cases r <;> simp only [varFresh, Bool.false_eq_true] at hv
        simpa [CallEffects.callEnv, instantiate] using hF _ (List.contains_iff_mem.mp hv)
      · cases hi
    · exact hact _ args i hi
  case construct f args =>
    simp only [instantiate, instantiateArgs_eq_map, ExpressionEffects.receiverOf, ExpressionEffects.actualsOf]
    exact hact _ args i hi

/-- **A selected call's local effect**: the closed bound below the
invocation's mark of its signature's normal-exit frame (`Effect.frame`),
each entry instantiated at the call's positions, an entry on a fresh
position's spine discharged (`Footprint.boundBelow`). It reads no bound. -/
def selectedGrades (F : List Nat) (e : ProgramCertificates.Evidence ι) : List Footprints.Closed :=
  if ExpressionEffects.selectedOperands e then match ExpressionEffects.selectedEffect e with
    | some eff => [Footprints.Footprint.boundBelow (freshPositions F (ProgramCertificates.claim e).term) eff.frame]
    | none => []
  else []

/-- **A selected call within the bound**: its local effect below it, the
frame's check entry by entry (`Footprint.boundBelow_le`). -/
def selectedWithinAt (Φ : Footprints.Closed) (F : List Nat) (e : ProgramCertificates.Evidence ι) : Bool :=
  ExpressionEffects.selectedOperands e && match ExpressionEffects.selectedEffect e with
    | some eff => (Footprints.Footprint.boundBelow (freshPositions F (ProgramCertificates.claim e).term)
        eff.frame).le Φ
    | none => false

/-- **A selected call's check is its grade below the bound** (proved). -/
theorem selectedWithinAt_eq_grades (Φ : Footprints.Closed) (F : List Nat) (e : ProgramCertificates.Evidence ι) :
    selectedWithinAt Φ F e = (selectedGrades F e).any (·.le Φ) := by
  unfold selectedWithinAt selectedGrades
  cases ExpressionEffects.selectedOperands e
  · simp
  · cases ExpressionEffects.selectedEffect e <;> simp

/-- **A selected call's transition is within the bound below the mark**
where its grade is below the bound (`Footprint.boundBelow_sound`). -/
theorem selectedWithin_sound {Φ : Footprints.Closed} {F : List Nat} {b : Nat} {ρ : Env} {t : Tm}
    {eff : CallEffects.Effect} {n : Nat} {W : WorldT n} {h h' : Heap} (hF : FreshOk F b ρ)
    (hh : HeapOk n W h) (href : RefsOk W (instantiate 0 ρ t))
    (hle : (Footprints.Footprint.boundBelow (freshPositions F t) eff.frame).le Φ = true)
    (hq : eff.within (ExpressionEffects.receiverOf (instantiate 0 ρ t)) (ExpressionEffects.actualsOf (instantiate 0 ρ t))
      h h') :
    Φ.HoldsOn (· < b) h h' :=
  (Footprints.Footprint.boundBelow_sound
    (Footprints.intrinsicClasses_ok hh (ExpressionEffects.callEnv_rootsOk_of_refs href))
    hq (freshPositions_sound hF)).mono hle

/-- **A selected call's local effect on a throw**: the closed bound below
the invocation's mark of its signature's exceptional-exit frame (the note's
rule Call at the exceptional exit, `Effect.summary`), each entry
instantiated at the call's positions, an entry on a fresh position's spine
discharged (`Footprint.boundBelow`); a throw of the call's evaluation
keeps the heap (`ExpressionEffects.selected_sound_exc`). It reads no
bound. -/
def selectedThrowGrades (F : List Nat) (e : ProgramCertificates.Evidence ι) : List Footprints.Closed :=
  if ExpressionEffects.selectedOperands e then
    match ExpressionEffects.selectedEffect e with
    | some eff => [Footprints.Footprint.boundBelow (freshPositions F (ProgramCertificates.claim e).term)
        (eff.summary (ExpressionEffects.actualsOf (ProgramCertificates.claim e).term).length).exceptional.frame]
    | none => []
  else []

/-- **A selected call's throw within the bound**: its exceptional exit's
local effect below it, the frame's check entry by entry
(`Footprint.boundBelow_le`). -/
def selectedThrowsWithinAt (Φ : Footprints.Closed) (F : List Nat) (e : ProgramCertificates.Evidence ι) : Bool :=
  ExpressionEffects.selectedOperands e &&
    match ExpressionEffects.selectedEffect e with
    | some eff => (Footprints.Footprint.boundBelow (freshPositions F (ProgramCertificates.claim e).term)
        (eff.summary (ExpressionEffects.actualsOf (ProgramCertificates.claim e).term).length).exceptional.frame).le Φ
    | none => false

/-- **A selected call's throw check is its exceptional grade below the
bound** (proved). -/
theorem selectedThrowsWithinAt_eq_grades (Φ : Footprints.Closed) (F : List Nat) (e : ProgramCertificates.Evidence ι) :
    selectedThrowsWithinAt Φ F e = (selectedThrowGrades F e).any (·.le Φ) := by
  unfold selectedThrowsWithinAt selectedThrowGrades
  cases ExpressionEffects.selectedEffect e <;> cases ExpressionEffects.selectedOperands e <;> simp

/-- **Every run's heap grows**, on a normal return and on a throw: from a
heap at least `b` long every exit heap is too. -/
theorem safePostExc_grow {Ξ T : Fam} {Q : HeapObservations.Post} {R : Heap → Prop} {b : Nat} :
    ∀ {n W h t}, b ≤ h.length → HeapObservations.SafePostExc Ξ T Q R n W h t →
      HeapObservations.SafePostExc Ξ T (fun h' v => Q h' v ∧ b ≤ h'.length) (fun h' => R h' ∧ b ≤ h'.length)
        n W h t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t hb hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, ht, hq⟩ | ⟨hth, hr⟩) | ⟨U, h', t', hx, hu, step, hh, hs⟩
    · exact .inl (.inl ⟨hv, ht, hq, hb⟩)
    · exact .inl (.inr ⟨hth, hr, hb⟩)
    · exact .inr ⟨U, h', t', hx, hu, step, hh, ih (Nat.le_trans hb (Footprints.step_length_le step)) hs⟩

/-- **A selected call's throw is within the bound below the mark** where
its exceptional grade is below the bound: the throw read at heaps gives the
exceptional exit's frame (`Effect.callExc_frame`), within its closed bound
below the mark (`Footprint.boundBelow_sound`). -/
theorem selectedThrowWithin_sound {Φ : Footprints.Closed} {F : List Nat} {b : Nat} {ρ : Env} {t : Tm}
    {eff : CallEffects.Effect} {n k : Nat} {W : WorldT k} {h h' : Heap} (hF : FreshOk F b ρ)
    (hh : HeapOk k W h) (href : RefsOk W (instantiate 0 ρ t))
    (hle : (Footprints.Footprint.boundBelow (freshPositions F t) (eff.summary n).exceptional.frame).le Φ = true)
    (hq : eff.callExc (ExpressionEffects.receiverOf (instantiate 0 ρ t)) (ExpressionEffects.actualsOf (instantiate 0 ρ t))
      h h') :
    Φ.HoldsOn (· < b) h h' :=
  (Footprints.Footprint.boundBelow_sound
    (Footprints.intrinsicClasses_ok hh (ExpressionEffects.callEnv_rootsOk_of_refs href))
    (CallEffects.Effect.callExc_frame n hq)
    (freshPositions_sound hF)).mono hle

/-- A node's run is within a closed bound `Φ` on the locations below `b`, on
normal return, from the heap it starts in, where the slots `F` hold spines
allocated at or after `b`; and its value has such a spine where `out`. Where
`thr`, the heap a throw leaves is within the bound too. The precondition is
the same point context and knowledge that ordinary graph checking
established. -/
def NodeWithin [DecidableEq ι] (G : NormalGraph ι) (Φ : Footprints.Closed) (c : NodeEvidence ι) (t : Tm)
    (F : List Nat) (out thr : Bool) : Prop :=
  ∀ ε n W h ρ (b : Nat), b ≤ h.length → FreshOk F b ρ →
    EnvOk G (entry c) ρ n W → PromiseCalls.ImpliesOk G c.implies ρ n W → HeapKnowledge.Holds (entryFacts G c) ε ρ h →
    WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ t) → RootsOk W ρ →
    HeapObservations.SafePostExc (excOf G) (meaning G (result c))
      (fun h' v => Φ.HoldsOn (· < b) h h' ∧ (out = true → FreshAt b v))
      (fun h' => thr = true → Φ.HoldsOn (· < b) h h') n W h (instantiate 0 ρ t)

/-- A handler's facts follow from the node's: the thrown value, bound at
slot 0, is never fresh, and each other slot keeps the freshness of the source
slot it maps. -/
def handlerFresh (facts : List (List Nat)) (F : List Nat) (l : Target) : Bool :=
  (factsAt facts l.label).all fun i => match slot l.mapping i with
    | 0 => false
    | j + 1 => F.contains j

/-- The handler transfer of slot facts, for any property `P` of a slot's
value: the thrown value has none. -/
theorem handlerFresh_holds {P : Tm → Prop} {facts : List (List Nat)} {F : List Nat} {l : Target} {ρ : Env}
    (hf : handlerFresh facts F l = true) (hF : ∀ i ∈ F, P (ρ i)) (u : Tm) :
    ∀ i ∈ factsAt facts l.label, P (mapEnv l.mapping (push u ρ) i) := by
  intro i hi
  have hs := List.all_eq_true.mp hf i hi
  simp only [mapEnv]
  generalize slot l.mapping i = j at hs ⊢
  cases j with
  | zero => cases hs
  | succ j => exact hF j (by simpa using hs)

theorem handlerFresh_sound {facts : List (List Nat)} {F : List Nat} {l : Target} {b : Nat} {ρ : Env}
    (hf : handlerFresh facts F l = true) (hF : FreshOk F b ρ) (u : Tm) :
    FreshOk (factsAt facts l.label) b (mapEnv l.mapping (push u ρ)) :=
  handlerFresh_holds (P := FreshAt b) hf hF u

/-- While a node runs, the invocation need not be within its bound yet. Only
the node's normal return, within the bound on the locations below where the
invocation started, extends the invocation's run within it
(`Closed.Holds.trans_on`), and establishes its destinations' facts. A throw
a handler outside the checked no-return region catches is within the bound
too, and establishes the handler's facts; a throw leaving the invocation is within it where `exc`. -/
def BoundState (Φ : Footprints.Closed) (facts : List (List Nat)) (dead : List Bool)
    (ret exc : Bool) (initial : Heap) (n : Nat) (h : Heap) : State → Prop
  | .at l ρ => deadAt dead l = true ∨
      (Φ.Holds initial h ∧ FreshOk (factsAt facts l) initial.length ρ)
  | .done v => Φ.Holds initial h ∧ (ret = true → FreshAt initial.length v)
  | .eval t ρ k handler =>
      ReturnsPost (fun h' v => deadContinuation dead k = true ∨
        (Φ.Holds initial h' ∧ TargetsFresh facts initial.length ret ρ v k)) n h t ∧
      match handler with
      | none => exc = true → RaisesPost (Φ.Holds initial) n h t
      | some l => deadAt dead l.label = true ∨
          (RaisesPost (Φ.Holds initial) n h t ∧
          ∀ u, FreshOk (factsAt facts l.label) initial.length (mapEnv l.mapping (push u ρ)))
  | .raised _ => exc = true → Φ.Holds initial h

/-- A node no environment reaches: a slot of its entry has a type no value
meets. -/
def unreachableEntry (G : NormalGraph ι) (c : NodeEvidence ι) : Bool :=
  (entry c).any fun A => ExpressionEffects.emptyType G A

theorem unreachableEntry_sound {G : NormalGraph ι} {c : NodeEvidence ι} {ρ n W}
    (hu : unreachableEntry G c = true) (he : EnvOk G (entry c) ρ n W) : False := by
  obtain ⟨A, hA, hnil⟩ := List.any_eq_true.mp hu
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
  exact ExpressionEffects.emptyType_sound hnil (he.2 i A hi)

/-- What the bounded run reads of each node: none for a node no environment
reaches; inside the no-return region, checked closure under every exit and
an empty normal result at a return continuation; outside it, the node within
the bound and freshness transferred along normal edges and handlers outside
the region. Exceptional guarantees admit no region exemption. -/
def NodesWithin [DecidableEq ι] (G : NormalGraph ι) (Φ : Footprints.Closed) (P : Program) (C : Certificate ι)
    (facts : List (List Nat)) (dead : List Bool) (ret exc : Bool) : Prop :=
  ∀ (l : Nat) (node : Node) (c : NodeEvidence ι), P[l]? = some node → C[l]? = some c →
    unreachableEntry G c = true ∨
    ((deadAt dead l = true → deadNode G dead node c = true ∧ exc = false) ∧
     (deadAt dead l = false →
      (∀ t, node.handler = some t → deadAt dead t.label = true ∨ handlerFresh facts (factsAt facts l) t = true) ∧
      ∃ out, NodeWithin G Φ c node.expression (factsAt facts l) out
        ((!deadHandler dead node.handler) || exc) ∧
        edgesFresh facts (factsAt facts l) out ret node.continuation = true))

theorem bounded_step [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {sums : List (ProgramCertificates.ReadSummary ι)} {Φ : Footprints.Closed} {Rty : Goal ι} {v0 : Tm} {P : Program}
    {C : Certificate ι} {facts : List (List Nat)} {dead : List Bool} {ret exc : Bool} {codes}
    (hg : checkGraphUsing (sums := sums) G images Rty P C codes = true)
    (hcodes : ProgramCertificates.CodesSound G codes) (hsums : ProgramCertificates.SummariesSound G images sums)
    (hnodes : NodesWithin G Φ P C facts dead ret exc)
    {initial n W h s h' s'} (hw : WorldAdm W) (hh : HeapOk (n+1) W h)
    (hP : ∀ node ∈ P, RefsOk W node.expression)
    (hs : StateOk G Rty C v0 ε (n+1) W h s) (hp : BoundState Φ facts dead ret exc initial (n+1) h s)
    (st : Transition P h s h' s') : BoundState Φ facts dead ret exc initial n h' s' := by
  cases st with
  | @enter l node _ ρ hn =>
    obtain ⟨hρr, c, hc, he, hi, -, hf⟩ := hs
    have hexpr : RefsOk (trunc n (Nat.le_succ n) W) (instantiate 0 ρ node.expression) :=
      RefsOk_trunc _ (node_refs (hP node (List.mem_of_getElem? hn)) hρr)
    rcases hnodes _ _ c hn hc with hu | ⟨hdead, hlive⟩
    · exact (unreachableEntry_sound hu he).elim
    cases hd : deadAt dead l with
    | true =>
      obtain ⟨hdn, hexc⟩ := hdead hd
      simp only [deadNode, Bool.and_eq_true, Bool.or_eq_true] at hdn
      refine ⟨?_, ?_⟩
      · rcases hdn.1 with hempty | hcont
        · obtain ⟨actual, hactual, hterm, -⟩ := graph_node hg hcodes hsums hc
          cases hn.symm.trans hactual
          have hsafe := HeapObservations.erase (HeapObservations.consequence
            (fun _ _ _ hu => hu.1) (fun _ _ h => h)
            (hterm ε n _ h ρ (he.transfer n (Nat.le_succ n) _ (WExt_refl _))
              (hi.transfer n (Nat.le_succ n) _ (WExt_refl _)) (entryFacts_holds he hf)
              (WorldAdm_trunc _ hw) (HeapOk_trunc n W h hh) hexpr (fun i => RefsOk_trunc _ (hρr i))))
          exact returnsPost_of_safePost (ExpressionEffects.noReturn_sound hempty hsafe)
        · intro k h' v hk run hv
          exact .inl hcont
      · cases hx : node.handler with
        | none => intro hx; rw [hexc] at hx; cases hx
        | some t => exact .inl (by simpa [deadHandler, hx] using hdn.2)
    | false =>
      have hp := hp.resolve_left (by simp [hd])
      obtain ⟨hx, out, ht, hedge⟩ := hlive hd
      have hrun := ht ε n _ h _ initial.length (Footprints.Closed.holds_iff.mp hp.1).1 hp.2
        (he.transfer n (Nat.le_succ n) _ (WExt_refl _))
        (hi.transfer n (Nat.le_succ n) _ (WExt_refl _)) (entryFacts_holds he hf)
        (WorldAdm_trunc _ hw) (HeapOk_trunc n W h hh) hexpr (fun i => RefsOk_trunc _ (hρr i))
      have hraises : ((!deadHandler dead node.handler) || exc) = true →
          RaisesPost (Φ.Holds initial) n h (instantiate 0 ρ node.expression) := by
        intro hthr k h'' t'' v hk run hr
        exact Footprints.Closed.Holds.trans_on hp.1 (raisesPost_of_safePostExc hrun k h'' t'' v hk run hr hthr)
      refine ⟨returnsPost_of_safePost (HeapObservations.weaken (fun _ _ hpost => .inr
        ⟨Footprints.Closed.Holds.trans_on hp.1 hpost.1, edgesFresh_sound hedge hp.2 hpost.2⟩) hrun.post), ?_⟩
      cases hk : node.handler with
      | none => intro hexc; exact hraises (by simp [hk, deadHandler, hexc])
      | some t =>
        cases hd : deadAt dead t.label with
        | true => exact .inl hd
        | false =>
          exact .inr ⟨hraises (by simp [hk, deadHandler, hd]),
            handlerFresh_sound ((hx t hk).resolve_left (by simp [hd])) hp.2⟩
  | @expr _ t _ t' ρ k handler st =>
    refine ⟨hp.1.step st, ?_⟩
    cases handler with
    | none => exact fun he => (hp.2 he).step st
    | some l => exact Or.imp id (fun h => ⟨h.1.step st, h.2⟩) hp.2
  | ret hv =>
    rcases hp.1.value hv with hd | ⟨hb, ht⟩
    · simp [deadContinuation] at hd
    · exact ⟨hb, ht.2 rfl⟩
  | bind hv =>
    rcases hp.1.value hv with hd | ⟨hb, ht⟩
    · exact .inl (by simpa [deadContinuation, successors] using hd)
    · exact .inr ⟨hb, by simpa [pushes] using ht.1 _ (by simp [successors])⟩
  | effect hv =>
    rcases hp.1.value hv with hd | ⟨hb, ht⟩
    · exact .inl (by simpa [deadContinuation, successors] using hd)
    · exact .inr ⟨hb, by simpa [pushes] using ht.1 _ (by simp [successors])⟩
  | yes =>
    rcases hp.1.value rfl with hd | ⟨hb, ht⟩
    · simp only [deadContinuation, successors, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hd
      exact .inl hd.2.1
    · exact .inr ⟨hb, by simpa [pushes] using ht.1 _ (by simp [successors])⟩
  | no =>
    rcases hp.1.value rfl with hd | ⟨hb, ht⟩
    · simp only [deadContinuation, successors, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hd
      exact .inl hd.2.2
    · exact .inr ⟨hb, by simpa [pushes] using ht.1 _ (by simp [successors])⟩
  | yesBind =>
    rcases hp.1.value rfl with hd | ⟨hb, ht⟩
    · simp only [deadContinuation, successors, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hd
      exact .inl hd.2.1
    · exact .inr ⟨hb, by simpa [pushes] using ht.1 _ (by simp [successors])⟩
  | noBind =>
    rcases hp.1.value rfl with hd | ⟨hb, ht⟩
    · simp only [deadContinuation, successors, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hd
      exact .inl hd.2.2
    · exact .inr ⟨hb, by simpa [pushes] using ht.1 _ (by simp [successors])⟩
  | tagBind hv =>
    rcases hp.1.value hv with hd | ⟨hb, ht⟩
    · simp only [deadContinuation, successors, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at hd
      split
      · exact .inl hd.2.1
      · exact .inl hd.2.2
    · apply Or.inr
      refine ⟨hb, ?_⟩
      split
      · exact by simpa [pushes] using ht.1 _ (by simp [successors])
      · exact by simpa [pushes] using ht.1 _ (by simp [successors])
  | handle hr => exact Or.imp id (fun h => ⟨h.1.raised hr, h.2 _⟩) hp.2
  | raise hr => exact fun he => (hp.2 he).raised hr

/-- The effect proof reuses ordinary graph progress and its point assertions.
There is one control-flow checker, including for cycles and branch refinements. -/
theorem bounded_safe_of_sim [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {sums : List (ProgramCertificates.ReadSummary ι)} {Φ : Footprints.Closed} {Rty : Goal ι} {v0 : Tm} {E : List Tm} {K : List (Continuation × Option Target)}
    {C : Certificate ι} {facts : List (List Nat)} {dead : List Bool} {ret exc : Bool}
    {codes : CodeEntry ι → Bool} (hg : checkGraphUsing (sums := sums) G images Rty (program E K) C codes = true)
    (hcodes : ProgramCertificates.CodesSound G codes) (hsums : ProgramCertificates.SummariesSound G images sums)
    (hnodes : NodesWithin G Φ (program E K) C facts dead ret exc) (hv0 : isVal v0 = true) :
    ∀ n W h ts s initial, Sim E K ts s → WorldAdm W → HeapOk n W h → (∀ e ∈ E, RefsOk W e) →
      StateOk G Rty C v0 ε n W h s → BoundState Φ facts dead ret exc initial n h s →
      HeapObservations.SafePostExc (excOf G) (GoalHolds G Rty v0)
        (fun h' v => Φ.Holds initial h' ∧ (ret = true → FreshAt initial.length v))
        (fun h' => exc = true → Φ.Holds initial h') n W h ts := by
  intro n
  induction n with
  | zero => intro W h ts s initial sim _ _ hE hs _; exact sim_refs sim hE hs.1
  | succ n ih =>
    intro W h ts s initial sim hw hh hE hs hp
    refine ⟨sim_refs sim hE hs.1, ?_⟩
    rcases state_progress hg hcodes hsums hv0 hw hh (program_refs hE) hs with
      (⟨v, rfl, hv, ht⟩ | ⟨v, rfl, hsc⟩) | ⟨U, h', s', hx, hu, st, hok, hs'⟩
    · cases sim; exact .inl (.inl ⟨hv, ht, hp⟩)
    · cases sim with
      | raised hv hj => exact .inl (.inr ⟨⟨v, .throwV hv hj, hsc⟩, hp⟩)
    · obtain ⟨ts', step, sim'⟩ := sim_step sim st
      exact .inr ⟨U, h', ts', hx, hu, step, hok,
        ih U h' ts' s' initial sim' hu hok (fun e he => RefsOk_mono hx (RefsOk_trunc _ (hE e he))) hs'
          (bounded_step hg hcodes hsums hnodes hw hh (program_refs hE) hs hp st)⟩

theorem goto_bounded [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {sums : List (ProgramCertificates.ReadSummary ι)} {Φ : Footprints.Closed} {Rty : Goal ι} {E : List Tm} {K : List (Continuation × Option Target)}
    {C : Certificate ι} {start inputs} {facts : List (List Nat)} {dead : List Bool} {ret exc : Bool}
    {codes : CodeEntry ι → Bool} {entrySeparation : HeapSeparation.Separation}
    {entryIndices : List HeapKnowledge.IndexAtom}
    (hc : checkEntryUsing (sums := sums) (entrySeparation := entrySeparation) (entryIndices := entryIndices)
      G images Rty (program E K) C start inputs codes = true)
    (hcodes : ProgramCertificates.CodesSound G codes) (hsums : ProgramCertificates.SummariesSound G images sums)
    (hnodes : NodesWithin G Φ (program E K) C facts dead ret exc)
    (hstart : factsAt facts start = [])
    (n W h L d) (he : EnvOk G inputs (envOf L d) n W) (hw : WorldAdm W)
    (hh : HeapOk n W h) (href : RefsOk W (.goto E K start L d comp))
    (hsep : HeapSeparation.Holds entrySeparation (envOf L d) := by exact HeapSeparation.empty_holds _)
    (hidx : HeapKnowledge.IndexHolds ⟨envOf L d, h⟩ entryIndices (envOf L d) h := by exact HeapKnowledge.indexHolds_nil _ _) :
    HeapObservations.SafePostExc (excOf G) (GoalHolds G Rty (Rty.argument (envOf L d)))
      (fun h' v => Φ.Holds h h' ∧ (ret = true → FreshAt h.length v))
      (fun h' => exc = true → Φ.Holds h h') n W h (.goto E K start L d comp) := by
  simp only [checkEntryUsing_eq, Bool.and_eq_true] at hc
  have hx := hc.2
  split at hx
  · rename_i c hstart'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨⟨hin, himp, harg⟩, hk⟩, hslot⟩ := hx
    -- The promised argument, where the goal states one, is an input's value.
    have hv0 : isVal (Rty.argument (envOf L d)) = true := by
      unfold Goal.argument
      cases hs : Rty.slot with
      | none => rfl
      | some s =>
        rw [hs] at hslot
        have hlt : s < inputs.length := by simpa using hslot
        exact (meaning_value (he.2 s inputs[s] (List.getElem?_eq_getElem hlt))).1
    apply bounded_safe_of_sim hc.1 hcodes hsums hnodes hv0 n W h _ _ h .goto hw hh (goto_refs href).1
    · refine ⟨(goto_refs href).2, c, hstart', ?_, ?_, ?_, ?_⟩
      · simpa only [hin] using he
      · rw [himp]; exact PromiseCalls.ImpliesOk.nil G _ n W
      · intro p hp
        rw [harg] at hp
        unfold Goal.argument
        cases hs : Rty.slot with
        | none => rw [hs] at hp; cases hp
        | some s =>
          rw [hs] at hp
          cases List.mem_singleton.mp hp
          rfl
      · exact entryKnows_sound hk (by simpa only [hin] using he) hsep hidx
    · apply Or.inr
      refine ⟨Footprints.Closed.Holds.refl Φ h, ?_⟩
      rw [hstart]; intro i hi; cases hi
  · contradiction

/-! ## The postcondition a graph's returns establish

A unit stating facts of its result and of its inputs (`Effect.ensures`:
position `0` the result, `q + 1` the entry value of input `q`) is checked at
each return: the knowledge after the returned expression, its result at slot
`0`, entails each fact, an input's position read at a slot holding that
input's entry value there. Which slots hold an input's entry value is
carried along every edge (`trackTable`, untrusted; `edgesTrack` checks each
edge a run may take). The facts then hold of every value a normal run
returns, with the inputs' entry values, in the heap it returns in. -/

/-- Pairs of a slot and an input: the slot holds the input's entry value. -/
abbrev Tracked := List (Nat × Nat)

/-- Each pair's slot holds, in `ρ`, its input's value in `ρ0`. -/
def TracksAt (t : Tracked) (ρ ρ0 : Env) : Prop := ∀ p ∈ t, ρ p.1 = ρ0 p.2

/-- The pairs after a value is pushed. -/
def shiftTracked (t : Tracked) : Tracked := t.map fun p => (p.1 + 1, p.2)

theorem shiftTracked_holds {t : Tracked} {ρ ρ0 : Env} (v : Tm) (h : TracksAt t ρ ρ0) :
    TracksAt (shiftTracked t) (push v ρ) ρ0 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h q hq

/-- Each target pair is read through the mapping from a source pair. -/
def trackFollows (sources : Tracked) (m : Mapping) (targets : Tracked) : Bool :=
  targets.all fun p => sources.contains (slot m p.1, p.2)

theorem trackFollows_sound {sources targets : Tracked} {m : Mapping} {ρ ρ0 : Env}
    (hc : trackFollows sources m targets = true) (hs : TracksAt sources ρ ρ0) :
    TracksAt targets (mapEnv m ρ) ρ0 := by
  intro p hp
  exact hs _ (List.contains_iff_mem.mp (List.all_eq_true.mp hc p hp))

/-- A node's edges, its handler's included, each with whether it pushes a
value before its mapping. -/
def edgesOf (k : Continuation) (x : Option Target) : List (Target × Bool) :=
  (match k with
    | .ret => []
    | .bind t => [(t, true)]
    | .effect t => [(t, false)]
    | .branch y n => [(y, false), (n, false)]
    | .branchBind y n => [(y, true), (n, true)]
    | .tagBind _ y n => [(y, true), (n, true)]) ++ x.toList.map fun t => (t, true)

/-- A node's pairs: none where the table reaches no run there. -/
def trackedAt (T : List (Option Tracked)) (l : Nat) : Option Tracked := T[l]?.bind id

/-- The pairs carried across an edge with mapping `m` and target width `w`:
equivalent to iterating `i ∈ [0, w)` and matching `slot m i`, in `O(w · |sources|)`
time without repeated linked-list indexing. -/
def carryTracked (sources : Tracked) (m : Mapping) (w : Nat) : Tracked :=
  if sources.isEmpty || w == 0 then [] else
  match m with
  | none =>
    sources.filter fun p => p.1 < w
  | some slots =>
    let rec tail (j : Nat) (z : Tracked) (a : List (Nat × Nat)) : List (Nat × Nat) :=
      if j < w then
        tail (j + 1) z (z.foldl (fun a' p => (j, p.2) :: a') a)
      else a.reverse
    termination_by w - j
    let rec go (i : Nat) (xs : List Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
      if i < w then
        match xs with
        | s :: rest =>
          let acc := sources.foldl (fun a p => if p.1 == s then (i, p.2) :: a else a) acc
          go (i + 1) rest acc
        | [] =>
          let z := sources.filter fun p => p.1 == 0
          if z.isEmpty then acc.reverse else tail i z acc
      else acc.reverse
    termination_by w - i
    go 0 slots []

/-- The pairs at each node: the seed at the entry, carried along every edge
to each slot whose mapping reads a slot holding the input, those every
predecessor carries, computed by worklist propagation. Untrusted: `edgesTrack`
checks every edge. -/
def trackTableWithWidths (P : Program) (widths : Array Nat) (start : Nat) (seed : Tracked) :
    List (Option Tracked) := Id.run do
  let nodes := P.toArray
  let mut table : Array (Option Tracked) := Array.replicate nodes.size none
  if start < nodes.size then
    table := table.set! start (some seed)
  let mut queued : Array Bool := Array.replicate nodes.size false
  let mut work : List Nat := []
  if start < nodes.size then
    queued := queued.set! start true
    work := [start]
  let mut fuel := (2 * nodes.size + 2) * (nodes.size + 1)
  while !work.isEmpty && fuel > 0 do
    let l :: rest := work | break
    work := rest
    queued := queued.set! l false
    fuel := fuel - 1
    let some here := table.getD l none | continue
    let some node := nodes[l]? | continue
    let varResult : Tracked := match node.expression with
      | .var s => here.filterMap fun p => if p.1 == s then some (0, p.2) else none
      | _ => []
    let normalEdges := (edgesOf node.continuation none).map (·, true)
    let handlerEdges := node.handler.toList.map fun t => ((t, true), false)
    for (e, isNormal) in normalEdges ++ handlerEdges do
      let dst := e.1.label
      if dst >= nodes.size then continue
      let sources := if e.2 then (if isNormal then varResult else []) ++ shiftTracked here else here
      let carried := carryTracked sources e.1.mapping (widths.getD dst 0)
      let current := table.getD dst none
      let merged := match current with
        | none => some carried
        | some old => some (old.filter carried.contains)
      if merged != current then
        table := table.set! dst merged
        if !queued.getD dst true then
          queued := queued.set! dst true
          work := dst :: work
  return table.toList

/-- The pairs at each node: the seed at the entry, carried along every edge
to each slot whose mapping reads a slot holding the input, those every
predecessor carries. Untrusted: `edgesTrack` checks every edge. -/
@[nospecialize] def trackTable (P : Program) (C : Certificate ι) (start : Nat) (seed : Tracked) :
    List (Option Tracked) :=
  trackTableWithWidths P (C.map fun c => (entry c).length).toArray start seed

/-- Every edge out of a node the table reaches carries its pairs: the table
reaches the target, and the target's pairs follow. -/
def edgesTrack (T : List (Option Tracked)) (l : Nat) (node : Node) : Bool :=
  match trackedAt T l with
  | none => true
  | some here => (edgesOf node.continuation node.handler).all fun e =>
      match trackedAt T e.1.label with
      | none => false
      | some there => trackFollows (if e.2 then shiftTracked here else here) e.1.mapping there

/-- Each edge's target holds its pairs after the edge. -/
def NextTracks (T : List (Option Tracked)) (k : Continuation) (x : Option Target) (ρ ρ0 : Env) : Prop :=
  ∀ e ∈ edgesOf k x, ∀ v, ∃ t, trackedAt T e.1.label = some t ∧
    TracksAt t (mapEnv e.1.mapping (if e.2 then push v ρ else ρ)) ρ0

theorem edgesTrack_sound {T : List (Option Tracked)} {l : Nat} {node : Node} {here : Tracked} {ρ ρ0 : Env}
    (hc : edgesTrack T l node = true) (hl : trackedAt T l = some here) (hs : TracksAt here ρ ρ0) :
    NextTracks T node.continuation node.handler ρ ρ0 := by
  intro e he v
  simp only [edgesTrack, hl] at hc
  have hx := List.all_eq_true.mp hc e he
  split at hx
  · cases hx
  · rename_i there ht
    refine ⟨there, ht, trackFollows_sound hx ?_⟩
    rcases e with ⟨tgt, b⟩
    cases b
    · exact hs
    · exact shiftTracked_holds v hs

/-- The source slot of a fact's position at a return: `0` the result, `q + 1`
the slot after the result holding input `q`'s entry value. -/
def trackedSlot (t : Tracked) (j : Nat) : Nat :=
  if j = 0 then 0 else match t.find? (fun p => p.2 == j - 1) with
    | some p => p.1 + 1
    | none => 0

/-- One past the largest position a list of facts names. -/
def slotBound (ens : List HeapKnowledge.IndexFact) : Nat :=
  (ens.flatMap HeapKnowledge.IndexFact.slots).foldr max 0 + 1

theorem le_foldr_max {l : List Nat} {s : Nat} (h : s ∈ l) : s ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- The mapping reading a return's facts from its output's slots. -/
def returnMapping (t : Tracked) (ens : List HeapKnowledge.IndexFact) : Mapping :=
  some ((List.range (slotBound ens)).map (trackedSlot t))

/-- Each fact names the result or an input some pair holds. -/
def namesTracked (t : Tracked) (ens : List HeapKnowledge.IndexFact) : Bool :=
  ens.all fun F => F.slots.all fun j => j == 0 || t.any fun p => p.2 == j - 1

theorem returnMapping_eq {t : Tracked} {ens : List HeapKnowledge.IndexFact} {F : HeapKnowledge.IndexFact}
    (hF : F ∈ ens) (hn : namesTracked t ens = true) {ρ ρ0 : Env} {v : Tm} (ht : TracksAt t ρ ρ0) :
    ∀ s ∈ F.slots, mapEnv (returnMapping t ens) (push v ρ) s = push v ρ0 s := by
  intro s hs
  have hlt : s < slotBound ens :=
    Nat.lt_succ_of_le (le_foldr_max (List.mem_flatMap.mpr ⟨F, hF, hs⟩))
  have hmap : slot (returnMapping t ens) s = trackedSlot t s := by
    simp [returnMapping, slot, hlt]
  simp only [mapEnv, hmap]
  have hj := List.all_eq_true.mp (List.all_eq_true.mp hn F hF) s hs
  unfold trackedSlot
  cases s with
  | zero => rfl
  | succ q =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Bool.or_eq_true] at hj
    rcases hj with h0 | hj
    · simp at h0
    simp only [Nat.add_sub_cancel] at hj
    cases hf : t.find? (fun p => p.2 == q) with
    | none =>
      obtain ⟨p, hp, hpq⟩ := List.any_eq_true.mp hj
      exact absurd hpq (by simpa using List.find?_eq_none.mp hf p hp)
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have hpq : p.2 = q := by simpa using List.find?_some hf
      show ρ p.1 = ρ0 q
      rw [← hpq]
      exact ht p hp

/-- What a return meets in the heap `h` it returns in: each fact, at `ρ`, the
result pushed onto the inputs' entry values. -/
def EnsuresAt (ens : List HeapKnowledge.IndexFact) (ε : HeapKnowledge.EntryState) (h : Heap) (ρ : Env) : Prop :=
  ∀ F ∈ ens, F.HoldsAt ε ρ h

/-- Whether a knowledge, its result at slot `0`, entails the facts, each
input's position read at the slot after the result its pair names. -/
def returnEntails (k : HeapKnowledge.Knowledge) (t : Tracked) (ens : List HeapKnowledge.IndexFact) : Bool :=
  namesTracked t ens && HeapKnowledge.indicesCheckWith (HeapKnowledge.guardTags k) (HeapLinks.aliases k.links) k.links k.indices
    (ens.map fun F => ⟨F, none, false⟩) (returnMapping t ens)

theorem returnEntails_sound {k : HeapKnowledge.Knowledge} {t : Tracked} {ens : List HeapKnowledge.IndexFact}
    {ρ ρ0 : Env} {h : Heap} {v : Tm}
    (hc : returnEntails k t ens = true) (hk : HeapKnowledge.Holds k ε (push v ρ) h) (ht : TracksAt t ρ ρ0) :
    EnsuresAt ens ε h (push v ρ0) := by
  simp only [returnEntails, Bool.and_eq_true] at hc
  intro F hF
  have hheld := HeapKnowledge.indicesCheckWith_sound (HeapKnowledge.guardTags_sound hk)
    (fun x y hy => HeapLinks.aliases_eq hk.2.2.1 hy) hk.2.2.1
    hc.2 hk.2.2.2.2.2 ⟨F, none, false⟩ (List.mem_map_of_mem hF) (fun b hb => by cases hb)
  exact (HeapKnowledge.IndexFact.holdsAt_congr (returnMapping_eq hF hc.1 ht)).mp hheld

/-- The inputs a list of facts names, each held at its own slot on entry:
position `q + 1` names input `q`. -/
def namedInputs (ens : List HeapKnowledge.IndexFact) : Tracked :=
  ((ens.flatMap HeapKnowledge.IndexFact.slots).filterMap fun j =>
    if j = 0 then none else some (j - 1, j - 1)).eraseDups

/-- The table reaches the entry with pairs each holding its input at its own slot. -/
def startTracks (T : List (Option Tracked)) (start : Nat) : Bool :=
  match trackedAt T start with
  | some t => t.all fun p => p.1 == p.2
  | none => false

/-- A return the table reaches entails the facts: its node's entry admits no
value, its result type none (a throw), or its output entails them. -/
def returnOk (G : NormalGraph ι) (c : NodeEvidence ι) (k : Continuation) (here : Option Tracked)
    (ens : List HeapKnowledge.IndexFact) : Bool :=
  match k, here with
  | .ret, some t => unreachableEntry G c || ExpressionEffects.emptyType G (result c) ||
      returnEntails (outFacts G c) t ens
  | _, _ => true

/-- With the table `T`: it reaches the entry, every edge out of a node it
reaches carries its pairs, and every return it reaches entails the facts. -/
def returnsEnsureWith (G : NormalGraph ι) (P : Program) (C : Certificate ι)
    (ens : List HeapKnowledge.IndexFact) (start : Nat) (T : List (Option Tracked)) : Bool :=
  startTracks T start && (List.range P.length).all fun l =>
    match P[l]?, C[l]? with
    | some node, some c => edgesTrack T l node && returnOk G c node.continuation (trackedAt T l) ens
    | _, _ => true

/-- Every return of a graph a run may reach entails the facts, the inputs'
slots carried by `trackTable`. -/
def returnsEnsure (G : NormalGraph ι) (P : Program) (C : Certificate ι)
    (ens : List HeapKnowledge.IndexFact) (start : Nat) : Bool :=
  returnsEnsureWith G P C ens start (trackTable P C start (namedInputs ens))

/-- A run whose values meet no type returns none: any postcondition holds of
its normal returns. -/
theorem SafePost_empty {Ξ T : Fam} {Q Q' : HeapObservations.Post} (hT : ∀ k U u, T k U u → False) :
    ∀ {n W h t}, HeapObservations.SafePost Ξ T Q n W h t → HeapObservations.SafePost Ξ T Q' n W h t := by
  intro n
  induction n with
  | zero => intro _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t hs
    refine ⟨hs.1, ?_⟩
    rcases hs.2 with (⟨_, ht, _⟩ | hr) | ⟨U, h', t', hx, hu, st, hh, hs⟩
    · exact (hT _ _ _ ht).elim
    · exact .inl (.inr hr)
    · exact .inr ⟨U, h', t', hx, hu, st, hh, ih hs⟩

theorem returnsEnsure_at {G : NormalGraph ι} {P : Program} {C : Certificate ι}
    {ens : List HeapKnowledge.IndexFact} {start : Nat} {T : List (Option Tracked)}
    (h : returnsEnsureWith G P C ens start T = true) {l : Nat} {node : Node}
    {c : NodeEvidence ι} (hn : P[l]? = some node) (hc : C[l]? = some c) :
    edgesTrack T l node = true ∧ returnOk G c node.continuation (trackedAt T l) ens = true := by
  simp only [returnsEnsureWith, Bool.and_eq_true, List.all_eq_true] at h
  have hl : l ∈ List.range P.length := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1
  have := h.2 l hl
  rw [hn, hc] at this
  simpa only [Bool.and_eq_true] using this

/-- What the run reads of a state for the postcondition, `ρ0` the inputs'
entry values: at a node, its pairs hold; a return's expression returns
values meeting the facts, and each edge's target holds its pairs; a
finished run's value meets them in its heap. -/
def EnsState (T : List (Option Tracked)) (ens : List HeapKnowledge.IndexFact) (ε : HeapKnowledge.EntryState) (n : Nat) (h : Heap) :
    State → Prop
  | .at l ρ => ∃ t, trackedAt T l = some t ∧ TracksAt t ρ ε.env
  | .eval t ρ k x => (k = Continuation.ret → ReturnsPost (fun h' v => EnsuresAt ens ε h' (push v ε.env)) n h t) ∧
      NextTracks T k x ρ ε.env
  | .done v => EnsuresAt ens ε h (push v ε.env)
  | _ => True

theorem ensures_step [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {sums : List (ProgramCertificates.ReadSummary ι)} {Rty : Goal ι} {v0 : Tm} {P : Program}
    {C : Certificate ι} {ens : List HeapKnowledge.IndexFact} {codes} {start : Nat}
    {T : List (Option Tracked)}
    (hg : checkGraphUsing (sums := sums) G images Rty P C codes = true)
    (hcodes : ProgramCertificates.CodesSound G codes) (hsums : ProgramCertificates.SummariesSound G images sums)
    (hens : returnsEnsureWith G P C ens start T = true)
    {n W h s h' s'} (hw : WorldAdm W) (hh : HeapOk (n+1) W h)
    (hP : ∀ node ∈ P, RefsOk W node.expression)
    (hs : StateOk G Rty C v0 ε (n+1) W h s) (hp : EnsState T ens ε (n+1) h s)
    (st : Transition P h s h' s') : EnsState T ens ε n h' s' := by
  cases st with
  | @enter l node _ ρ hn =>
    obtain ⟨hρr, c, hc, he, hi, -, hf⟩ := hs
    obtain ⟨t, htl, htr⟩ := hp
    obtain ⟨hedges, hret⟩ := returnsEnsure_at hens hn hc
    refine ⟨fun hk => ?_, edgesTrack_sound hedges htl htr⟩
    obtain ⟨actual, hactual, hterm, -⟩ := graph_node hg hcodes hsums hc
    cases hn.symm.trans hactual
    have hrun := hterm ε n _ h ρ (he.transfer n (Nat.le_succ n) _ (WExt_refl _))
      (hi.transfer n (Nat.le_succ n) _ (WExt_refl _)) (entryFacts_holds he hf)
      (WorldAdm_trunc _ hw) (HeapOk_trunc n W h hh)
      (RefsOk_trunc _ (node_refs (hP node (List.mem_of_getElem? hn)) hρr)) (fun i => RefsOk_trunc _ (hρr i))
    simp only [returnOk, hk, htl, Bool.or_eq_true] at hret
    rcases hret with (hu | hempty) | hr
    · exact (unreachableEntry_sound hu he).elim
    · exact returnsPost_of_safePost (SafePost_empty
        (fun _ _ _ hu => ExpressionEffects.emptyType_sound hempty hu.1) hrun)
    exact returnsPost_of_safePost (HeapObservations.weaken
      (fun h'' v hq => returnEntails_sound hr hq htr) hrun)
  | expr st => exact ⟨fun hk => (hp.1 hk).step st, hp.2⟩
  | ret hv => exact (hp.1 rfl).value hv
  | @bind v _ _ l _ hv => exact hp.2 (l, true) (List.mem_append_left _ (List.mem_singleton_self _)) v
  | @effect v _ _ l _ hv => exact hp.2 (l, false) (List.mem_append_left _ (List.mem_singleton_self _)) v
  | @yes _ _ y n _ => exact hp.2 (y, false) (List.mem_append_left _ (by simp)) .tru
  | @no _ _ y n _ => exact hp.2 (n, false) (List.mem_append_left _ (by simp)) .fls
  | @yesBind _ _ y n _ => exact hp.2 (y, true) (List.mem_append_left _ (by simp)) .tru
  | @noBind _ _ y n _ => exact hp.2 (n, true) (List.mem_append_left _ (by simp)) .fls
  | @tagBind v _ _ tag y n _ hv =>
    split
    · exact hp.2 (y, true) (List.mem_append_left _ (by simp)) v
    · exact hp.2 (n, true) (List.mem_append_left _ (by simp)) v
  | @handle _ v _ _ _ l hr => exact hp.2 (l, true) (List.mem_append_right _ (by simp)) v
  | raise hr => trivial

/-- **A graph's returns meet its postcondition**: run from a state the safety
proof and the postcondition's reading admit, it is safe, and every value it
returns meets the facts, with the inputs' entry values `ρ0`, in the heap it
returns in. -/
theorem ensures_safe_of_sim [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {sums : List (ProgramCertificates.ReadSummary ι)} {Rty : Goal ι} {v0 : Tm} {E : List Tm}
    {K : List (Continuation × Option Target)} {C : Certificate ι} {ens : List HeapKnowledge.IndexFact}
    {codes : CodeEntry ι → Bool} {start : Nat} {T : List (Option Tracked)}
    (hg : checkGraphUsing (sums := sums) G images Rty (program E K) C codes = true)
    (hcodes : ProgramCertificates.CodesSound G codes) (hsums : ProgramCertificates.SummariesSound G images sums)
    (hens : returnsEnsureWith G (program E K) C ens start T = true) (hv0 : isVal v0 = true) :
    ∀ n W h ts s, Sim E K ts s → WorldAdm W → HeapOk n W h → (∀ e ∈ E, RefsOk W e) →
      StateOk G Rty C v0 ε n W h s → EnsState T ens ε n h s →
      HeapObservations.SafePost (excOf G) (GoalHolds G Rty v0) (fun h' v => EnsuresAt ens ε h' (push v ε.env))
        n W h ts := by
  intro n
  induction n with
  | zero => intro W h ts s sim _ _ hE hs _; exact sim_refs sim hE hs.1
  | succ n ih =>
    intro W h ts s sim hw hh hE hs hp
    refine ⟨sim_refs sim hE hs.1, ?_⟩
    rcases state_progress hg hcodes hsums hv0 hw hh (program_refs hE) hs with
      (⟨v, rfl, hv, ht⟩ | ⟨v, rfl, hsc⟩) | ⟨U, h', s', hx, hu, st, hok, hs'⟩
    · cases sim; exact .inl (.inl ⟨hv, ht, hp⟩)
    · cases sim with
      | raised hv hj => exact .inl (.inr ⟨v, .throwV hv hj, hsc⟩)
    · obtain ⟨ts', step, sim'⟩ := sim_step sim st
      exact .inr ⟨U, h', ts', hx, hu, step, hok,
        ih U h' ts' s' sim' hu hok (fun e he => RefsOk_mono hx (RefsOk_trunc _ (hE e he))) hs'
          (ensures_step hg hcodes hsums hens hw hh (program_refs hE) hs hp st)⟩

/-- A graph run started at an entry the checker accepted, whose returns
entail the postcondition, is safe, and every value it returns meets it,
with the inputs' values at the start. -/
theorem goto_ensures [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {sums : List (ProgramCertificates.ReadSummary ι)} {Rty : Goal ι} {E : List Tm}
    {K : List (Continuation × Option Target)} {C : Certificate ι} {start inputs}
    {ens : List HeapKnowledge.IndexFact} {codes : CodeEntry ι → Bool}
    {entrySeparation : HeapSeparation.Separation} {entryIndices : List HeapKnowledge.IndexAtom}
    (hc : checkEntryUsing (sums := sums) (entrySeparation := entrySeparation) (entryIndices := entryIndices)
      G images Rty (program E K) C start inputs codes = true)
    (hcodes : ProgramCertificates.CodesSound G codes) (hsums : ProgramCertificates.SummariesSound G images sums)
    (hens : returnsEnsure G (program E K) C ens start = true)
    (n W h L d) (he : EnvOk G inputs (envOf L d) n W) (hw : WorldAdm W)
    (hh : HeapOk n W h) (href : RefsOk W (.goto E K start L d comp))
    (hsep : HeapSeparation.Holds entrySeparation (envOf L d) := by exact HeapSeparation.empty_holds _)
    (hidx : HeapKnowledge.IndexHolds ⟨envOf L d, h⟩ entryIndices (envOf L d) h := by exact HeapKnowledge.indexHolds_nil _ _) :
    HeapObservations.SafePost (excOf G) (GoalHolds G Rty (Rty.argument (envOf L d)))
      (fun h' v => EnsuresAt ens ⟨envOf L d, h⟩ h' (push v (envOf L d))) n W h (.goto E K start L d comp) := by
  simp only [checkEntryUsing_eq, Bool.and_eq_true] at hc
  have hx := hc.2
  have hstartT : startTracks (trackTable (program E K) C start (namedInputs ens)) start = true := by
    simp only [returnsEnsure, returnsEnsureWith, Bool.and_eq_true] at hens; exact hens.1
  split at hx
  · rename_i c hstart'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨⟨hin, himp, harg⟩, hk⟩, hslot⟩ := hx
    have hv0 : isVal (Rty.argument (envOf L d)) = true := by
      unfold Goal.argument
      cases hs : Rty.slot with
      | none => rfl
      | some s =>
        rw [hs] at hslot
        have hlt : s < inputs.length := by simpa using hslot
        exact (meaning_value (he.2 s inputs[s] (List.getElem?_eq_getElem hlt))).1
    apply ensures_safe_of_sim hc.1 hcodes hsums hens hv0 n W h _ _ .goto hw hh (goto_refs href).1
    · refine ⟨(goto_refs href).2, c, hstart', ?_, ?_, ?_, ?_⟩
      · simpa only [hin] using he
      · rw [himp]; exact PromiseCalls.ImpliesOk.nil G _ n W
      · intro p hp
        rw [harg] at hp
        unfold Goal.argument
        cases hs : Rty.slot with
        | none => rw [hs] at hp; cases hp
        | some s =>
          rw [hs] at hp
          cases List.mem_singleton.mp hp
          rfl
      · exact entryKnows_sound hk (by simpa only [hin] using he) hsep hidx
    · simp only [startTracks] at hstartT
      split at hstartT
      · rename_i t ht
        refine ⟨t, ht, fun p hp => ?_⟩
        have := List.all_eq_true.mp hstartT p hp
        rw [beq_iff_eq.mp this]
      · cases hstartT
  · contradiction

/-- A node's typed write within the bound: of a field holding a value or of
an element, or an initializing write of a field the node's knowledge states
holds `null` or `undefined`. -/
def writeWithinAt (G : NormalGraph ι) (Φ : Footprints.Closed) (c : NodeEvidence ι) (t : Tm) : Bool :=
  ExpressionEffects.writeWithin G (entry c) Φ t || ExpressionEffects.initWriteWithin G (entry c) (entryFacts G c) Φ t ||
    ExpressionEffects.denseWriteWithin G (entry c) (entryFacts G c) Φ t

theorem writeWithinAt_sound [DecidableEq ι] {G : NormalGraph ι} {Φ : Footprints.Closed} {c : NodeEvidence ι}
    {t : Tm} {T ρ n W h} (hc : writeWithinAt G Φ c t = true) (he : EnvOk G (entry c) ρ n W) (hh : HeapOk n W h)
    (hk : HeapKnowledge.Holds (entryFacts G c) ε ρ h) (hs : Safe (excOf G) T n W h (instantiate 0 ρ t)) :
    HeapObservations.SafePostExc (excOf G) T (fun h' _ => Φ.Holds h h') (fun h' => Φ.Holds h h') n W h
      (instantiate 0 ρ t) := by
  simp only [writeWithinAt, Bool.or_eq_true] at hc
  rcases hc with (hc | hc) | hc
  · exact ExpressionEffects.write_within_exc hc he hh hs
  · exact ExpressionEffects.init_write_within_exc hc he hh hk hs
  · exact ExpressionEffects.dense_write_within_exc hc he hh hk hs

/-- **A node the bound check accepts is within the bound** on the locations
below where the invocation started: an inspection, which preserves the heap,
a typed write of a field holding a value, or a call at a selected signature
within the bound, its receiver's spine, where the signature excepts it, fresh;
each beside the node's ordinary safety. Its value is fresh where it copies a
fresh slot or a call's signature states a fresh result. -/
theorem nodePost_of_checked [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {sums : List (ProgramCertificates.ReadSummary ι)}
    {Φ : Footprints.Closed} {c : NodeEvidence ι} {t : Tm} {F : List Nat}
    (hscope : ProgramCertificates.checkScope (entry c).length t = true)
    (hcases : ((ExpressionEffects.check G (entry c) t || writeWithinAt G Φ c t) ||
      (decide ((ProgramCertificates.claim c.expression).term = t) &&
        (ProgramCertificates.checkTreeUsing G images c.expression (sums := sums) ||
          PromiseCalls.requiresTree G images (entryFacts G c) (fun _ => false) sums c.expression) &&
        selectedWithinAt Φ F c.expression) || ExpressionEffects.emptyType G (result c)) = true)
    (hterm : ExpressionOk G c t) (hsums : ProgramCertificates.SummariesSound G images sums) :
    ∀ n W h ρ (b : Nat), b ≤ h.length → FreshOk F b ρ →
      EnvOk G (entry c) ρ n W → PromiseCalls.ImpliesOk G c.implies ρ n W → HeapKnowledge.Holds (entryFacts G c) ε ρ h →
      WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ t) → RootsOk W ρ →
      HeapObservations.SafePost (excOf G) (meaning G (result c))
        (fun h' v => Φ.HoldsOn (· < b) h h' ∧ ((varFresh F t || callFresh G images sums c t) = true → FreshAt b v))
        n W h (instantiate 0 ρ t) := by
  intro j V h' ρ b hb hF henv himp hknowledge hworld hheap href hρ
  have hsafe := HeapObservations.erase (HeapObservations.consequence (fun _ _ _ hu => hu.1) (fun _ _ h => h)
    (hterm ε j V h' ρ henv himp hknowledge hworld hheap href hρ))
  -- A slot copy returns the slot's value.
  by_cases hvar : varFresh F t = true
  · cases t <;> simp only [varFresh, reduceCtorEq] at hvar
    rename_i i
    simp only [ProgramCertificates.checkScope, decide_eq_true_eq] at hscope
    have hval : isVal (ρ i) = true := by
      obtain ⟨A, hA⟩ : ∃ A, (entry c)[i]? = some A := ⟨_, List.getElem?_eq_getElem hscope⟩
      exact (meaning_value (henv.2 i A hA)).1
    have hinst : instantiate 0 ρ (.var i) = ρ i := by simp [instantiate]
    rw [hinst] at hsafe ⊢
    exact HeapObservations.refine_value hval
      ⟨(Footprints.Closed.Holds.refl Φ h').on _, fun _ => hF i (List.contains_iff_mem.mp hvar)⟩ hsafe
  simp only [Bool.not_eq_true] at hvar
  -- The node's footprint.
  have hwithin : HeapObservations.SafePost (excOf G) (meaning G (result c))
      (fun h'' _ => Φ.HoldsOn (· < b) h' h'') j V h' (instantiate 0 ρ t) := by
    simp only [Bool.or_eq_true] at hcases
    rcases hcases with ((hexpr | hwrite) | hcall) | hempty
    rotate_right
    · exact ExpressionEffects.noReturn_sound hempty hsafe
    · exact HeapObservations.weaken (fun h'' _ hq =>
        (Footprints.Closed.Holds.mono (Footprints.Closed.empty_le _) hq).on _)
        (ExpressionEffects.sound hexpr hscope henv hworld hheap hsafe)
    · exact HeapObservations.weaken (fun _ _ hq => hq.on _)
        (HeapObservations.SafePostExc.post (writeWithinAt_sound hwrite henv hheap hknowledge hsafe))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcall
      obtain ⟨⟨hterm', htree⟩, hsel⟩ := hcall
      simp only [selectedWithinAt, Bool.and_eq_true] at hsel
      obtain ⟨hops, hsel⟩ := hsel
      split at hsel
      · rename_i eff heff
        have hs : HeapObservations.SafePost (excOf G) (meaning G (ProgramCertificates.claim c.expression).type)
            (eff.callPost (CallEffects.WorldPreds.ofWorld V) (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim c.expression).term))
            (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim c.expression).term)) h')
            j V h' (instantiate 0 ρ (ProgramCertificates.claim c.expression).term) := by
          simp only [Bool.or_eq_true] at htree
          rcases htree with htree | htree
          · exact ExpressionEffects.selected_sound c.expression htree hops heff
              (ProgramCertificates.codesSound_none _) hsums (by simpa only [ControlFlow.entry] using henv) hworld hheap
              (by rw [hterm']; exact href)
          · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound (ProgramCertificates.codesSound_none _) hsums
              c.expression htree
            rw [heff] at heff'
            cases heff'
            exact hs (by simpa only [ControlFlow.entry] using henv) hknowledge hworld hheap (by rw [hterm']; exact href)
        rw [hterm'] at hs hsel
        exact HeapObservations.weaken (fun h'' v hq => selectedWithin_sound hF hheap href hsel (CallEffects.Effect.callPost_within hq)) hs
      · cases hsel
  -- The node's value.
  by_cases hcf : callFresh G images sums c t = true
  · simp only [callFresh, Bool.and_eq_true, decide_eq_true_eq] at hcf
    obtain ⟨⟨⟨hfr, hops⟩, hterm'⟩, htree⟩ := hcf
    split at hfr
    · rename_i eff heff
      have hs := ExpressionEffects.selected_sound c.expression htree hops heff
        (ProgramCertificates.codesSound_none _) hsums (by simpa only [ControlFlow.entry] using henv) hworld hheap
        (by rw [hterm']; exact href)
      rw [hterm'] at hs
      have hboth := HeapObservations.cross_upto j (fun _ _ _ _ _ _ _ _ hu _ => hu) V V h' _ hheap hheap hwithin hs
      exact HeapObservations.weaken (fun h'' v hq =>
        ⟨hq.1, fun _ => (CallEffects.Effect.callPost_fresh hfr hq.2).lower (Nat.le_trans hb (Nat.le_refl _))⟩) hboth
    · cases hfr
  · simp only [Bool.not_eq_true] at hcf
    exact HeapObservations.weaken (fun _ _ hq => ⟨hq, fun h => by simp [hvar, hcf] at h⟩) hwithin

/-- Whether a node's throw is within the bound: an inspection, a typed
write, or a selected invocation or construction whose exceptional exit's
frame is within the bound (`selectedThrowsWithinAt`). -/
def throwsWithin [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (Φ : Footprints.Closed) (F : List Nat) (c : NodeEvidence ι) (t : Tm) : Bool :=
  (ExpressionEffects.check G (entry c) t || writeWithinAt G Φ c t) ||
    (decide ((ProgramCertificates.claim c.expression).term = t) &&
      (ProgramCertificates.checkTreeUsing G images c.expression (sums := sums) ||
        PromiseCalls.requiresTree G images (entryFacts G c) (fun _ => false) sums c.expression) &&
      selectedThrowsWithinAt Φ F c.expression) ||
  -- A node no environment reaches: a slot of its entry has no value.
  (entry c).any (fun A => ExpressionEffects.emptyType G A)

theorem throwsWithin_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {sums : List (ProgramCertificates.ReadSummary ι)}
    {Φ : Footprints.Closed} {c : NodeEvidence ι} {t : Tm} {F : List Nat}
    (hscope : ProgramCertificates.checkScope (entry c).length t = true)
    (hthrows : throwsWithin G images sums Φ F c t = true)
    (hterm : ExpressionOk G c t) (hsums : ProgramCertificates.SummariesSound G images sums) :
    ∀ n W h ρ (b : Nat), b ≤ h.length → FreshOk F b ρ →
      EnvOk G (entry c) ρ n W → PromiseCalls.ImpliesOk G c.implies ρ n W → HeapKnowledge.Holds (entryFacts G c) ε ρ h →
      WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ t) → RootsOk W ρ →
      HeapObservations.SafePostExc (excOf G) (meaning G (result c)) (fun _ _ => True)
        (fun h' => Φ.HoldsOn (· < b) h h') n W h (instantiate 0 ρ t) := by
  intro j V h' ρ b _ hF henv himp hknowledge hworld hheap href hρ
  have hsafe := HeapObservations.erase (HeapObservations.consequence (fun _ _ _ hu => hu.1) (fun _ _ h => h)
    (hterm ε j V h' ρ henv himp hknowledge hworld hheap href hρ))
  simp only [throwsWithin, Bool.or_eq_true] at hthrows
  rcases hthrows with ((hexpr | hwrite) | hcall) | hempty
  rotate_right
  · obtain ⟨A, hA, hnil⟩ := List.any_eq_true.mp hempty
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
    exact (ExpressionEffects.emptyType_sound hnil (henv.2 i A hi)).elim
  · exact HeapObservations.SafePostExc.weaken (fun _ _ _ => trivial)
      (fun h'' hq => (Footprints.Closed.Holds.mono (Footprints.Closed.empty_le _) hq).on _)
      (ExpressionEffects.sound_exc hexpr hscope henv hworld hheap hsafe)
  · exact HeapObservations.SafePostExc.weaken (fun _ _ _ => trivial) (fun _ hq => hq.on _)
      (writeWithinAt_sound hwrite henv hheap hknowledge hsafe)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcall
    obtain ⟨⟨hterm', htree⟩, hsel⟩ := hcall
    simp only [selectedThrowsWithinAt, Bool.and_eq_true] at hsel
    obtain ⟨hops, hsel⟩ := hsel
    split at hsel
    · rename_i eff heff
      have hs : HeapObservations.SafePostExc (excOf G) (meaning G (ProgramCertificates.claim c.expression).type)
          (eff.callPost (CallEffects.WorldPreds.ofWorld V) (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim c.expression).term))
            (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim c.expression).term)) h')
          (eff.callExc (ExpressionEffects.receiverOf (instantiate 0 ρ (ProgramCertificates.claim c.expression).term)) (ExpressionEffects.actualsOf (instantiate 0 ρ (ProgramCertificates.claim c.expression).term)) h')
          j V h' (instantiate 0 ρ (ProgramCertificates.claim c.expression).term) := by
        rcases Bool.or_eq_true_iff.mp htree with htree | hreq
        · exact ExpressionEffects.selected_sound_exc c.expression htree hops heff
            (ProgramCertificates.codesSound_none _) hsums (by simpa only [ControlFlow.entry] using henv) hworld hheap
            (by rw [hterm']; exact href)
        · obtain ⟨eff', heff', hs⟩ := PromiseCalls.requiresTree_sound_exc
            (ProgramCertificates.codesSound_none _) hsums c.expression hreq
          rw [heff] at heff'; cases heff'
          exact hs (by simpa only [ControlFlow.entry] using henv) hknowledge hworld hheap (by rw [hterm']; exact href)
      rw [hterm'] at hs hsel
      exact HeapObservations.SafePostExc.weaken (fun _ _ _ => trivial)
        (fun h'' hq => selectedThrowWithin_sound hF hheap href hsel hq) hs
    · cases hsel

/-- A node within the bound on normal return, and on a throw where its
throw is checked. -/
theorem nodeWithin_of_checked [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {sums : List (ProgramCertificates.ReadSummary ι)}
    {Φ : Footprints.Closed} {c : NodeEvidence ι} {t : Tm} {F : List Nat} {thr : Bool}
    (hscope : ProgramCertificates.checkScope (entry c).length t = true)
    (hcases : ((ExpressionEffects.check G (entry c) t || writeWithinAt G Φ c t) ||
      (decide ((ProgramCertificates.claim c.expression).term = t) &&
        (ProgramCertificates.checkTreeUsing G images c.expression (sums := sums) ||
          PromiseCalls.requiresTree G images (entryFacts G c) (fun _ => false) sums c.expression) &&
        selectedWithinAt Φ F c.expression) || ExpressionEffects.emptyType G (result c)) = true)
    (hthrows : thr = true → throwsWithin G images sums Φ F c t = true)
    (hterm : ExpressionOk G c t) (hsums : ProgramCertificates.SummariesSound G images sums) :
    NodeWithin G Φ c t F (varFresh F t || callFresh G images sums c t) thr := by
  intro ε j V h' ρ b hb hF henv himp hknowledge hworld hheap href hρ
  have hpost := nodePost_of_checked hscope hcases hterm hsums j V h' ρ b hb hF henv himp hknowledge hworld hheap href hρ
  cases thr with
  | false =>
    exact HeapObservations.SafePostExc.of_post (fun _ h => absurd h (by simp)) hpost
  | true =>
    have hexc := throwsWithin_sound hscope (hthrows rfl) hterm hsums j V h' ρ b hb hF henv himp hknowledge hworld hheap href hρ
    have hboth := HeapObservations.SafePostExc.cross_upto j (fun _ _ _ _ _ _ _ _ hu _ => hu) V V h' _ hheap hheap
      (HeapObservations.SafePostExc.of_post (R := fun _ => True) (fun _ => trivial) hpost) hexc
    exact HeapObservations.SafePostExc.weaken (fun _ _ hq => hq.1) (fun _ hq _ => hq.2) hboth

/-! ## A unit's table of checked code

Graph code is checked by the graph checker, and its creation is typed by
naming what was checked (`ProgramCertificates.Rule.funGraph`). A unit's
certificate therefore checks its codes in order, each against the table of the
ones before it — a code creates only code nested in it, whose check comes
first — and the unit's own graph against the whole table. -/

/-- A table as the evidence checker reads it. -/
def admits [DecidableEq ι] (table : List (CodeEntry ι)) (c : CodeEntry ι) : Bool :=
  table.contains c

/-- Candidate facts, read by no proof: from every slot at each label but the
entry, which has none, each pass, in the order control flows from the entry
(the last node first), removes what a transfer does not establish, until none
does; without a fresh call, or without a fixpoint, none at all. The check
below decides whether the result holds on every edge. -/
@[nospecialize] def freshPass (nodes : List ((Node × NodeEvidence ι) × Nat)) (calls : Array Bool)
    (facts : Array (List Nat)) : Array (List Nat) :=
  nodes.foldr (fun ((node, _), l) facts =>
    let F := facts.getD l []
    let out := varFresh F node.expression || calls.getD l false
    let FS := slotSet F
    let facts := (successors node.continuation).foldl (fun facts t =>
      facts.modify t.label fun D => freshKept D FS (pushes node.continuation) out t.mapping) facts
    -- A handler binds the thrown value, never fresh, before the node's slots.
    match node.handler with
    | some t => facts.modify t.label fun D => freshKept D FS true false t.mapping
    | none => facts) facts

@[nospecialize] def freshIterate (nodes : List ((Node × NodeEvidence ι) × Nat)) (calls : Array Bool) :
    Nat → Array (List Nat) → Option (Array (List Nat))
  | 0, _ => none
  | fuel + 1, facts =>
    let next := freshPass nodes calls facts
    if next = facts then some facts else freshIterate nodes calls fuel next

@[nospecialize] def inferFresh [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (P : Program) (C : Certificate ι) (start : Nat) : List (List Nat) :=
  let nodes := (P.zip C).zipIdx
  let calls := (nodes.map fun ((node, c), _) => callFresh G images sums c node.expression).toArray
  if !calls.any id then [] else
  let init := (nodes.map fun ((_, c), l) => if l = start then [] else List.range (entry c).length).toArray
  ((freshIterate nodes calls (P.length + 2) init).map Array.toList).getD []

/-- **A node's throw within the bounds** `(Φ, Ψ)` (`SinglePass.footprintCheck`'s
throw condition): a throw a handler outside the checked no-return region
catches continues within the normal bound `Φ`; one that escapes completes
the run exceptionally, its prefix within `Φ`, so within the exceptional
bound `Ψ` where that is not `⊤`, `Φ` inside it. -/
@[nospecialize] def nodeThrowsWithin [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι)) (Φ Ψ : Footprints.Closed) (F : List Nat)
    (dead : List Bool) (node : Node) (c : NodeEvidence ι) : Bool :=
  let live := !deadHandler dead node.handler
  (!live || throwsWithin G images sums Φ F c node.expression) &&
    (live || Ψ == .top || (Φ.le Ψ && throwsWithin G images sums Ψ F c node.expression))

/-- One node of a graph within the bounds `(Φ, Ψ)` of its two exits: a
handler's facts following from its own, and its throw within the bounds
(`nodeThrowsWithin`); its destinations' facts following from its own; and an
inspection (which preserves the heap), a typed write of a field holding a
value, or a call at a selected signature within `Φ`. A node of the no-return
region needs `Ψ = ⊤`. Pure graphs retain the independent operational rule,
which also covers their handlers. -/
@[nospecialize] def nodeChecked [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (Φ Ψ : Footprints.Closed) (facts : List (List Nat)) (dead : List Bool) (ret : Bool) (l : Nat) (node : Node) (c : NodeEvidence ι) : Bool :=
  if deadAt dead l then deadNode G dead node c && Ψ == .top else
  let F := factsAt facts l
  -- The unreachability test, which expands every type of the node's entry,
  -- runs only where the node is not otherwise within the bound.
  ((match node.handler with | none => true | some t => deadAt dead t.label || handlerFresh facts F t) &&
    nodeThrowsWithin G images sums Φ Ψ F dead node c &&
    ProgramCertificates.checkScope (entry c).length node.expression &&
    edgesFresh facts F (varFresh F node.expression || callFresh G images sums c node.expression) ret node.continuation &&
    ((ExpressionEffects.check G (entry c) node.expression ||
      writeWithinAt G Φ c node.expression) ||
      (decide ((ProgramCertificates.claim c.expression).term = node.expression) &&
        (ProgramCertificates.checkTreeUsing G images c.expression (sums := sums) ||
          PromiseCalls.requiresTree G images (entryFacts G c) (fun _ => false) sums c.expression) &&
        selectedWithinAt Φ F c.expression) ||
      -- A node typed at a type no value has never returns normally.
      ExpressionEffects.emptyType G (result c))) || unreachableEntry G c

@[nospecialize] def nodeCheckedResult [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (Φ Ψ : Footprints.Closed) (facts : List (List Nat)) (dead : List Bool) (ret : Bool) (l : Nat) (node : Node) (c : NodeEvidence ι) :
    ProgramCertificates.CheckResult ι Unit :=
  if deadAt dead l then ProgramCertificates.CheckResult.ofBool (deadNode G dead node c && Ψ == .top) else
  let F := factsAt facts l
  ((ProgramCertificates.CheckResult.ofBool ((match node.handler with | none => true | some t => deadAt dead t.label || handlerFresh facts F t) &&
      nodeThrowsWithin G images sums Φ Ψ F dead node c &&
      ProgramCertificates.checkScope (entry c).length node.expression &&
      edgesFresh facts F (varFresh F node.expression || callFresh G images sums c node.expression) ret node.continuation)).bind fun _ =>
    ((ProgramCertificates.CheckResult.ofBool (ExpressionEffects.check G (entry c) node.expression ||
      writeWithinAt G Φ c node.expression)).orElse fun _ =>
    (ProgramCertificates.CheckResult.ofBool (decide ((ProgramCertificates.claim c.expression).term = node.expression))).bind fun _ =>
    ((ProgramCertificates.checkTreeResult G images c.expression (sums := sums)).orElse fun _ =>
      ProgramCertificates.CheckResult.ofBool
        (PromiseCalls.requiresTree G images (entryFacts G c) (fun _ => false) sums c.expression)).bind fun _ =>
    ProgramCertificates.CheckResult.ofBool (selectedWithinAt Φ F c.expression)).orElse fun _ =>
    ProgramCertificates.CheckResult.ofBool (ExpressionEffects.emptyType G (result c))).orElse fun _ =>
  ProgramCertificates.CheckResult.ofBool (unreachableEntry G c)

/-- Every node within the run's bound `B` (`RunBound`: the bounds of the two
exits and whether the result is fresh), at the facts inferred for the
graph, the entry with none; with a fresh result, every return a fresh
value. -/
@[nospecialize] def compositionalCheckedResult [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (B : ProgramTyping.RunBound) (start : Nat) (P : Program) (C : Certificate ι) :
    ProgramCertificates.CheckResult ι Unit :=
  let facts := inferFresh G images sums P C start
  let dead := inferDead G P C B.1.exceptional
  (ProgramCertificates.CheckResult.ofBool (factsAt facts start).isEmpty).bind fun _ =>
  ProgramCertificates.CheckResult.all (P.zip C).zipIdx fun ((node, c), l) =>
    (nodeCheckedResult G images sums B.1.normal B.1.exceptional facts dead B.2 l node c).at (.node l)

theorem entryFacts_reassign [DecidableEq ι] (G : NormalGraph ι) (η : MixedAssignment ι) (c : NodeEvidence ι) :
    entryFacts (reassign G η) c = entryFacts G c := rfl

/-- **A code's obligations, checked node by node**: the code has obligations
(`ProgramTyping.codeObligations`: its arity and scope, no precondition, every
exported postcondition established by its run), and its run is within the
bounds they give (`CodeObligations.bound`, none where both exits are `⊤`
with no fresh result or the body is pure), node by node
(`compositionalCheckedResult`), with a fresh result where they ask one. -/
@[nospecialize] def effectCheckedResult [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (c : CodeEntry ι) (C : Certificate ι) : ProgramCertificates.CheckResult ι Unit :=
  match ProgramTyping.codeObligations c with
  | none => ProgramCertificates.CheckResult.ofBool false
  | some o => match o.bound with
    | none => pure ()
    | some b => compositionalCheckedResult G images sums (b, o.freshResult) c.start (program c.exprs c.conts) C

/-- What a code entry's graph is checked to return: its signature's result,
or its signature's promise about the parameter it names, at that parameter's
place in the frame. -/
def _root_.Verification.ProgramTyping.CodeEntry.goal (c : CodeEntry ι) : Goal ι :=
  match c.row.effect.promise with
  | some (.guards p) => .guards c.row.result (frameOffset c.spine + p)
  | some (.asserts p) => .asserts c.row.result (frameOffset c.spine + p)
  | none => .plain c.row.result

/-- What code assumes of its frame at entry: its signature's precondition on
the call's values, at the frame's slots, which are the call's positions for
code collecting no rest (`TypingBasics.PreAt`). -/
def codeEntryIndices (c : CodeEntry ι) : List HeapKnowledge.IndexAtom :=
  if c.spine = none then c.row.effect.pre.map fun F => { fact := F } else []

theorem codeEntryIndices_holds {c : CodeEntry ι} {L : List Tm} {h : Heap}
    (hp : PreAt c.row.effect c.spine L h) : HeapKnowledge.IndexHolds ⟨envOf L .nul, h⟩ (codeEntryIndices c) (envOf L .nul) h := by
  intro a ha _
  unfold codeEntryIndices at ha
  split at ha
  · rename_i hs
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp ha
    exact hp hs F hF
  · cases ha

/-- One code entry, checked at its signature from the frame the signature
describes, against an earlier table. -/
@[nospecialize] def codeCheckedResult [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (table : List (CodeEntry ι)) (c : CodeEntry ι) (C : ControlFlow.Certificate ι) : ProgramCertificates.CheckResult ι Unit :=
  (effectCheckedResult G images sums c C).bind fun _ =>
  checkEntryResult (sums := sums) (entryIndices := codeEntryIndices c) G images c.goal (program c.exprs c.conts)
    C c.start (codeFrame c.arity c.row c.captures c.spine) (admits table)

/-- Check codes in order, each against the table of those before it. -/
@[nospecialize] def extendTableResult [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι)) :
    List (CodeEntry ι) → List (CodeEntry ι × ControlFlow.Certificate ι) →
      ProgramCertificates.CheckResult ι (List (CodeEntry ι))
  | table, [] => pure table
  | table, (c, C) :: rest =>
      ((codeCheckedResult G images sums table c C).at (.code table.length)).bind fun _ => extendTableResult G images sums (table ++ [c]) rest

/-- A unit's codes, checked from the empty table. -/
@[nospecialize] def checkCodesResult [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (checks : List (CodeEntry ι × ControlFlow.Certificate ι)) :
    ProgramCertificates.CheckResult ι (List (CodeEntry ι)) :=
  extendTableResult G images sums [] checks

/-! ### A node's referenced derivation

The footprint inspection of calls, throws and fresh results reads a node
referencing its step's proof, or stating only its sequent, as the node with
that derivation written out (`NodeEvidence.explicit`), as the graph check
does (`ControlFlow.checkGraphResult_explicit`). -/

section
variable [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (sums : List (ProgramCertificates.ReadSummary ι))
  (c : NodeEvidence ι)

end

end Verification.GraphCode
