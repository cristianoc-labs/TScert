module

public import Verification.Programs.ArgumentRegionFresh

@[expose] public section

/-! Whole-graph composition of entry-relative spine bounds. Ordinary graph
checking supplies progress and typing; regional node obligations supply effects
and result provenance. This module does not decode or check those obligations. -/
namespace Verification.GraphCode.ArgumentRegionGraph
variable {ε : Verification.HeapKnowledge.EntryState}
open ControlFlow PointClaims ProgramTyping PositiveGraphs PositiveRules Footprints
open PositiveCertificates (InstanceImageCheck)
open CertificateProducer (successors)
open ArgumentRegionFresh (FreshValue FreshHold FreshTables FreshWithin FieldFresh FieldsHold)

/-- An entry heap and environment with a well-formed world typing them. -/
def InitHeapOk (entry : Env) (initial : Heap) : Prop :=
  ∃ n₀ W₀, HeapOk n₀ W₀ initial ∧ RootsOk W₀ entry

theorem InitHeapOk.classOk {entry : Env} {initial : Heap} (h : InitHeapOk entry initial) :
    ClassOk intrinsicClasses entry initial := by
  obtain ⟨_, _, hh, hρ⟩ := h
  exact intrinsicClasses_ok hh hρ

private theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {fs : List (α × β)} {k : α} {v : β}, fs.lookup k = some v → (k, v) ∈ fs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true =>
      rw [hk] at h; cases h
      simp [eq_of_beq hk]
    | false =>
      rw [hk] at h
      exact .tail _ (mem_of_lookup_some h)

private theorem slot_mem_refs {fs : List (PropKey × Nat)} {cd : CallCode} {oid : Nat}
    {k : PropKey} {l : Nat} (hlk : fs.lookup k = some l) :
    Ref.slot k l ∈ refs (.objAt fs cd oid) := by
  have hmem : Ref.slot k l ∈ objRefs fs oid := by
    simp only [objRefs, List.mem_cons, List.mem_map]
    exact .inr ⟨(k, l), mem_of_lookup_some hlk, rfl⟩
  cases cd <;> simp [refs, hmem]

private theorem readPath_refsOk {n₀ : Nat} {W₀ : WorldT n₀} {h : Heap}
    (hh : HeapOk n₀ W₀ h) : ∀ {v : Tm} {q : List String} {u : Tm},
    RefsOk W₀ v → HeapKnowledge.readPath h v q = some u → RefsOk W₀ u
  | v, [], u, hv, hr => by
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hr
    exact hr ▸ hv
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
          have hmem : Ref.slot (.str f) l ∈ refs (.objAt fs cd oid) := slot_mem_refs hlk
          have hsr : SlotRole (.str f) (roleAt W₀ l) := hv _ hmem
          have ⟨role, hrole⟩ : ∃ role, roleAt W₀ l = some role := by
            cases hr0 : roleAt W₀ l with
            | none => rw [hr0] at hsr; cases hsr
            | some r => exact ⟨r, rfl⟩
          obtain ⟨w', hw', -, hwr⟩ := hh.2 l role hrole
          rw [hl] at hw'; cases hw'
          exact readPath_refsOk hh hwr hr
    | _ => simp [HeapKnowledge.readPath] at hr

def NodeWithin [DecidableEq ι] (G : NormalGraph ι) (Φ : Footprints.Closed)
    (regions : List ArgumentSpineRegion) (c : NodeEvidence ι) (t : Tm)
    (facts : List ArgumentPathTracking.Fact) (F : List Nat) (Fs : List (Nat × String))
    (origins : List ArgumentSpineRegion) (thr : Bool) : Prop :=
  ∀ ε n W h ρ initial entry,
    InitHeapOk entry initial →
    ArgumentSpineRegionsWithin Φ regions entry initial h → ArgumentPathTracking.Holds facts ρ entry initial →
    (∀ i ∈ F, FreshValue initial.length (ρ i)) → FieldsHold Fs initial.length ρ h →
    EnvOk G (ControlFlow.entry c) ρ n W → PromiseCalls.ImpliesOk G c.implies ρ n W →
    HeapKnowledge.Holds (entryFacts G c) ε ρ h → WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ t) → RootsOk W ρ →
    (0 < n → ArgumentPathTracking.StableNow (ArgumentPathTracking.stableFields regions) entry initial W) →
    HeapObservations.SafePostExc (excOf G) (meaning G (result c))
      (fun h' v => ArgumentSpineRegionsWithin Φ regions entry initial h' ∧
        ∀ r ∈ origins, HeapKnowledge.readPath initial (entry r.position) r.path = some v)
      (fun h' => thr = true → ArgumentSpineRegionsWithin Φ regions entry initial h')
      n W h (instantiate 0 ρ t)

/-! ## The step-frame rule

Every step of a body has a local effect: a frame read at the step's own
positions in the heap it starts in, on normal return and on a throw. A node
is within the stated frame when its frame, rebased to the invocation's entry
through the tracked slots (`Footprints.rebase`), is included in the stated
frame (`Footprint.le`); `Post.compose_at` composes the two. It is one rule
for every step: a call at its signature's frame (`callStep`), an element
write (`writeStepEffect`), a field write (`fieldStepEffect`), a step within the
closed bound (`closedStep`), each
only extracting the step's frame (FOOTPRINTS.md, "Argument-path spine
regions"). -/

/-- A step's local effect: its frame on normal return and on a throw, read
at the step's positions, and the node slot each position holds. -/
structure StepEffect where
  slot : Nat → Option Nat
  normal : Footprint
  raised : Footprint

/-- A node's step meets its local effect: from a context ordinary graph
checking established, at positions agreeing with the slots `slot` names, its
normal return, and where `thr` its throw, meets the frame from the heap the
step starts in. The positions' values have valid references. -/
def StepOk [DecidableEq ι] (G : NormalGraph ι) (c : NodeEvidence ι) (t : Tm) (se : StepEffect) (thr : Bool) :
    Prop :=
  ∀ ε n W h ρ, EnvOk G (ControlFlow.entry c) ρ n W → PromiseCalls.ImpliesOk G c.implies ρ n W →
    HeapKnowledge.Holds (entryFacts G c) ε ρ h → WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ t) → RootsOk W ρ →
    ∃ σ : Env, (∀ p s, se.slot p = some s → σ p = ρ s) ∧ RootsOk W σ ∧
      HeapObservations.SafePostExc (excOf G) (meaning G (result c))
        (fun h' _ => Post se.normal σ h h') (fun h' => thr = true → Post se.raised σ h h')
        n W h (instantiate 0 ρ t)

/-- The stated frame: the closed bound and the spine regions' entries. -/
def statedFrame (Φ : Footprints.Closed) (regions : List ArgumentSpineRegion) : Footprint :=
  Φ.fp ++ regions.map ArgumentSpineRegion.entry

/-- Where a step position's value comes from: the entry path a tracked fact
states of the slot it holds. -/
def nodeLink (facts : List ArgumentPathTracking.Fact) (se : StepEffect) (p : Nat) : Option (Nat × List String) :=
  (se.slot p).bind fun s => (facts.find? (·.slot == s)).map fun f => (f.region.position, f.region.path)

/-- A step position's one-field path read at the entry heap as at the
step's: its value an entry value, and the field one the stated frame
traverses, whose entry witness `StableNow` keeps. -/
def nodeAgree (regions : List ArgumentSpineRegion) (facts : List ArgumentPathTracking.Fact) (se : StepEffect)
    (p : Nat) (q : List String) : Bool :=
  match nodeLink facts se p, q with
  | some (x, []), [f] => (ArgumentPathTracking.stableFields regions).contains (x, f)
  | _, _ => false

/-- A step position holding a node slot whose value is fresh. -/
def nodeFresh (F : List Nat) (se : StepEffect) (p : Nat) : Bool :=
  match se.slot p with
  | some s => F.contains s
  | none => false

/-- A step position holding a node slot whose field is fresh. -/
def nodeFreshField (Fs : List (Nat × String)) (se : StepEffect) (p : Nat) (f : String) : Bool :=
  match se.slot p with
  | some s => Fs.contains (s, f)
  | none => false

/-- Whether every entry of `Ψ` either changes at most by `grow` or is
guaranteed by `intrinsicClasses` to exclude array and view spines (so every
spine in the entry heap changes at most by `grow`, establishing `CellsFrom`). -/
def frameSpinesGrow (Ψ : Footprint) : Bool :=
  Ψ.all fun (r, δ) => δ.le .grow || match intrinsicClasses r with
    | some c => !c.array && !c.view
    | none => false

theorem cellsFrom_of_frameSpinesGrow {Ψ : Footprint} {entry : Env} {initial h : Heap}
    (hg : frameSpinesGrow Ψ = true) {n₀ : Nat} {W₀ : WorldT n₀}
    (hh₀ : HeapOk n₀ W₀ initial) (hρ₀ : RootsOk W₀ entry)
    (hp : Post Ψ entry initial h) {v : Tm} (hv : RefsOk W₀ v) :
    CellsFrom initial h v := by
  have hcat := intrinsicClasses_ok hh₀ hρ₀
  have hgrow : ∀ (s : Nat) (w : Val), initial[s]? = some w →
      (contentsCategory w = .array ∨ contentsCategory w = .view) →
      ∀ e ∈ Ψ, e.1.mem entry initial s = true → e.2.le .grow = true := by
    intro s w hs hw e hmem hrm
    have h1 := List.all_eq_true.mp hg e hmem
    simp only [Bool.or_eq_true] at h1
    rcases h1 with hle | hcl
    · exact hle
    · cases hcr : intrinsicClasses e.1 with
      | none => rw [hcr] at hcl; cases hcl
      | some c =>
        rw [hcr] at hcl
        have hlt : s < initial.length := (List.getElem?_eq_some_iff.mp hs).1
        have hcls := hcat e.1 c s hcr hrm hlt
        simp only [Region.mem, hs, Selector.selects] at hcls
        rcases hw with ha | hv'
        · rw [ha] at hcls; simp [Selector.has] at hcls; simp [hcls] at hcl
        · rw [hv'] at hcls; simp [Selector.has] at hcls; simp [hcls] at hcl
  apply CellsFrom.of_post_any hp
  · intro s hs
    cases v with
    | objAt fs cd oid =>
      simp only [fieldsOf] at hs
      have hmem : Ref.slot arraySpineKey s ∈ refs (.objAt fs cd oid) := slot_mem_refs hs
      have hsr : SlotRole arraySpineKey (roleAt W₀ s) := hv _ hmem
      have hrole : ∃ o, roleAt W₀ s = some ⟨.spine .array, o⟩ := by
        rcases hr0 : roleAt W₀ s with _ | role
        · rw [hr0] at hsr; cases hsr
        · rw [hr0] at hsr
          cases role with
          | mk base owner =>
            cases base with
            | spine sp =>
              cases sp with
              | array => exact ⟨owner, rfl⟩
              | view _ _ _ => simp [SlotRole] at hsr
            | _ => simp [SlotRole] at hsr
      obtain ⟨o, hrole⟩ := hrole
      obtain ⟨w, hw, hsh, -⟩ := hh₀.2 s ⟨.spine .array, o⟩ hrole
      have hlt : s < initial.length := (List.getElem?_eq_some_iff.mp hw).1
      obtain ⟨ls, rfl⟩ := hsh
      exact ⟨hlt, hgrow s (.arr ls) hw (.inl rfl)⟩
    | _ => simp [fieldsOf] at hs
  · intro s hs
    cases v with
    | objAt fs cd oid =>
      cases cd with
      | view sp f m =>
        simp only [HeapKnowledge.descriptorSpine, Option.some.injEq] at hs
        subst hs
        have hmem : Ref.view sp f m (fs.lookup arraySpineKey).isNone ∈ refs (.objAt fs (.view sp f m) oid) := by
          simp [refs]
        obtain ⟨buf, ov, hrole⟩ := (hv _ hmem).2
        obtain ⟨w, hw, hsh, -⟩ := hh₀.2 sp ⟨.spine (.view f m buf), ov⟩ hrole
        have hlt : sp < initial.length := (List.getElem?_eq_some_iff.mp hw).1
        obtain ⟨cs, rfl, -⟩ := hsh
        exact ⟨hlt, hgrow sp (.viewSpine f buf cs) hw (.inr rfl)⟩
      | _ => simp [HeapKnowledge.descriptorSpine] at hs
    | _ => simp [HeapKnowledge.descriptorSpine] at hs

def nodeRebase (Φ : Footprints.Closed) (regions : List ArgumentSpineRegion)
    (facts : List ArgumentPathTracking.Fact) (F : List Nat)
    (Fs : List (Nat × String)) (se : StepEffect) : RebaseEvidence :=
  let frame := statedFrame Φ regions
  let base : RebaseEvidence :=
    { link := nodeLink facts se
      agree := nodeAgree regions facts se
      fresh := fun p q => match q with
        | [] => nodeFresh F se p
        | [f] => nodeFreshField Fs se p f
        | _ => false
      cellsFrom := fun p q => q.isEmpty && (nodeLink facts se p).isSome && frameSpinesGrow frame
      allFieldsOk := true
      spinesExtendOnly := frame.spinesExtendOnly }
  { base with
    widenToAllFields := fun r =>
      let rebased := match r with
        | .field s k => (base.path s []).map fun (x, q) => Region.path x q k
        | .fields s => (base.path s []).map fun (x, q) => Region.pathFields x q
        | .path s p k => (base.path s p).map fun (x, q) => Region.path x q k
        | .pathFields s p => (base.path s p).map fun (x, q) => Region.pathFields x q
        | _ => none
      match rebased with
      | some r' => !frame.any fun e => e.1 != .cls .values && e.1 != .all && Region.sub intrinsicClasses r' e.1
      | none => false }

/-- **The common check**: the step's frames, rebased to the entry, are
included in the stated frame under intrinsic region categories. -/
def stepWithin (Φ : Footprints.Closed) (regions : List ArgumentSpineRegion)
    (facts : List ArgumentPathTracking.Fact) (F : List Nat) (Fs : List (Nat × String)) (se : StepEffect)
    (thr : Bool) : Bool :=
  let frame := statedFrame Φ regions
  let ev := nodeRebase Φ regions facts F Fs se
  Footprint.le intrinsicClasses (frame ++ rebaseAll ev se.normal) frame &&
    (!thr || Footprint.le intrinsicClasses (frame ++ rebaseAll ev se.raised) frame)

/-- The tracked facts and the entry world's witnesses are rebasing evidence. -/
theorem nodeRebase_ok {Φ : Footprints.Closed} {regions : List ArgumentSpineRegion}
    {facts : List ArgumentPathTracking.Fact}
    {F : List Nat} {Fs : List (Nat × String)} {se : StepEffect} {σ ρ entry : Env} {initial h : Heap} {n : Nat}
    {W : WorldT n}
    (hσ : ∀ p s, se.slot p = some s → σ p = ρ s) (hσr : RootsOk W σ)
    (hinit : InitHeapOk entry initial) (hp : Post (statedFrame Φ regions) entry initial h)
    (hf : ArgumentPathTracking.Holds facts ρ entry initial)
    (hF : ∀ i ∈ F, FreshValue initial.length (ρ i)) (hFs : FieldsHold Fs initial.length ρ h)
    (hst : ArgumentPathTracking.StableNow (ArgumentPathTracking.stableFields regions) entry initial W)
    (hn : 0 < n) (hh : HeapOk n W h) :
    RebaseOk (nodeRebase Φ regions facts F Fs se) σ entry initial h := by
  have hlink : ∀ p x q, nodeLink facts se p = some (x, q) →
      HeapKnowledge.readPath initial (entry x) q = some (σ p) := by
    intro p x q hl
    simp only [nodeLink, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
    obtain ⟨s, hs, f, hfind, hfq⟩ := hl
    simp only [Prod.mk.injEq] at hfq
    obtain ⟨rfl, rfl⟩ := hfq
    have hslot : f.slot = s := by simpa using List.find?_some hfind
    rw [hσ p s hs, ← hslot]
    exact hf f (List.mem_of_find?_eq_some hfind)
  refine ⟨hlink, fun p q hq v hv => ?_, fun p q hp' v hv => ?_,
    (fun _ _ hf => by cases hf),
    (fun p q hcf v hv => ?_),
    (fun _ _ _ hf => by cases hf),
    intrinsicClasses_ok hh hσr,
    fun _ r l hnf hm hl => ?_, fun hsp l _ h0 => Footprint.spinesExtendOnly_preserves_spineCells hsp hinit.classOk hp h0⟩
  · simp only [nodeRebase] at hq
    unfold nodeAgree at hq
    split at hq
    · rename_i x f hl
      have he : entry x = σ p := by simpa [HeapKnowledge.readPath] using hlink p x [] hl
      rw [← he] at hv ⊢
      exact hst.agree (List.contains_iff_mem.mp hq) hn hh hv
    · cases hq
  · simp only [nodeRebase] at hp'
    match q, hp' with
    | [], hp' =>
      simp only [nodeFresh] at hp'
      simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
      subst hv
      split at hp'
      · rename_i s hs
        rw [hσ p s hs]
        exact (hF s (List.contains_iff_mem.mp hp')).2
      · cases hp'
    | [f], hp' =>
      simp only [nodeFreshField] at hp'
      split at hp'
      · rename_i s hs
        rw [hσ p s hs] at hv
        exact hFs (s, f) (List.contains_iff_mem.mp hp') v hv
      · cases hp'
  · simp only [nodeRebase, Bool.and_eq_true, List.isEmpty_iff, Option.isSome_iff_exists] at hcf
    obtain ⟨⟨rfl, ⟨⟨x, q'⟩, hl⟩⟩, hfg⟩ := hcf
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hv
    subst hv
    obtain ⟨n₀, W₀, hh₀, hρ₀⟩ := hinit
    exact cellsFrom_of_frameSpinesGrow hfg hh₀ hρ₀ hp (readPath_refsOk hh₀ (hρ₀ x) (hlink p x q' hl))
  · cases hsp : isSpineCell initial l with
    | false => rfl
    | true =>
      have hlh : l < h.length := Nat.lt_of_lt_of_le hl hp.1
      obtain ⟨role, hrole, hbound⟩ := Region.bound_sound hh hσr r hlh hm
      obtain ⟨o, helem⟩ := hst.2 l hsp
      rw [helem] at hrole; cases hrole
      have hne : r.bound.contains (Role.owned o .elem).kind = false := by
        cases r with
        | field _ k | path _ _ k =>
          have hk : k ≠ arraySpineKey := by simpa [Region.isNonSpineField] using hnf
          simp [Region.bound, Footprints.slotBound, hk, Role.kind, Role.owned, BaseRole.kind, KindSet.contains, KindSet.fieldsAndCells]
        | fields _ | pathFields _ _ => rfl
        | _ => simp [Region.isNonSpineField] at hnf
      rw [hne] at hbound; cases hbound

/-- **The step-frame rule.** A step meeting its local effect, whose frames
the common check includes in the stated frame, keeps the invocation within
it. -/
theorem nodeWithin_of_step [DecidableEq ι] {G : NormalGraph ι} {Φ : Footprints.Closed}
    {regions : List ArgumentSpineRegion} {c : NodeEvidence ι} {t : Tm}
    {facts : List ArgumentPathTracking.Fact} {F : List Nat} {Fs : List (Nat × String)} {se : StepEffect}
    {thr : Bool}
    (hs : StepOk G c t se thr) (hc : stepWithin Φ regions facts F Fs se thr = true) :
    NodeWithin G Φ regions c t facts F Fs [] thr := by
  intro ε n W h ρ initial entry hinit hb hf hF hFs he hi hk hw hh href hρ hst
  cases n with
  | zero => exact href
  | succ n =>
    simp only [stepWithin, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨σ, hσ, hσr, hrun⟩ := hs ε (n + 1) W h ρ he hi hk hw hh href hρ
    have hp := ArgumentSpineRegionsWithin.iff_post.mp hb
    have hok := nodeRebase_ok (Φ := Φ) (regions := regions) hσ hσr hinit hp hf hF hFs (hst (Nat.succ_pos n)) (Nat.succ_pos n) hh
    apply HeapObservations.SafePostExc.weaken _ _ hrun
    · intro h' _ hq
      exact ⟨ArgumentSpineRegionsWithin.iff_post.mpr
        (Post.compose_at hp hq hok hc.1 hinit.classOk), fun r hr => nomatch hr⟩
    · intro h' hq hthr
      have hle : Footprint.le intrinsicClasses (statedFrame Φ regions ++
          rebaseAll (nodeRebase Φ regions facts F Fs se) se.raised) (statedFrame Φ regions) = true := by
        rcases hc.2 with hf | hle
        · rw [hthr] at hf; cases hf
        · exact hle
      exact ArgumentSpineRegionsWithin.iff_post.mpr (Post.compose_at hp (hq hthr) hok hle hinit.classOk)

/-! ## Fresh fields along edges -/

/-- A label's fresh fields: none past the list. -/
def fieldsAt (facts : List (List (Nat × String))) (l : Nat) : List (Nat × String) := facts.getD l []

/-- Whether field `f` of slot `j` of a destination's environment, before its
slot map, is fresh: of the bound value where the continuation binds it and
its field is fresh (`out`), of a source slot otherwise. -/
def fieldSlot (Fs : List (Nat × String)) (out : List String) (pushed : Bool) : Nat → String → Bool
  | 0, f => if pushed then out.contains f else Fs.contains (0, f)
  | j + 1, f => if pushed then Fs.contains (j, f) else Fs.contains (j + 1, f)

/-- The destinations' fresh fields follow from the source's and the node's
value's. -/
def edgesFields (facts : List (List (Nat × String))) (Fs : List (Nat × String)) (out : List String)
    (k : Continuation) : Bool :=
  (successors k).all fun t => (fieldsAt facts t.label).all fun p =>
    fieldSlot Fs out (pushes k) (slot t.mapping p.1) p.2

/-- A handler's fresh fields follow from the node's: the thrown value has
none. -/
def handlerFields (facts : List (List (Nat × String))) (Fs : List (Nat × String)) (l : Target) : Bool :=
  (fieldsAt facts l.label).all fun p => match slot l.mapping p.1 with
    | 0 => false
    | j + 1 => Fs.contains (j, p.2)

theorem edgesFields_holds {facts : List (List (Nat × String))} {Fs : List (Nat × String)} {out : List String}
    {k : Continuation} {b : Nat} {ρ : Env} {h : Heap} {v : Tm} (he : edgesFields facts Fs out k = true)
    (hF : FieldsHold Fs b ρ h) (hout : ∀ f ∈ out, FieldFresh b h v f) :
    ∀ t ∈ successors k, FieldsHold (fieldsAt facts t.label) b
      (mapEnv t.mapping (if pushes k then push v ρ else ρ)) h := by
  intro t ht p hp
  have hs := List.all_eq_true.mp (List.all_eq_true.mp he t ht) p hp
  simp only [mapEnv]
  generalize slot t.mapping p.1 = j at hs ⊢
  cases hpk : pushes k
  · simp only [hpk, Bool.false_eq_true, ite_false] at hs ⊢
    cases j with
    | zero => exact hF (0, p.2) (by simpa [fieldSlot] using hs)
    | succ j => exact hF (j + 1, p.2) (by simpa [fieldSlot] using hs)
  · simp only [hpk, ite_true] at hs ⊢
    cases j with
    | zero => exact hout p.2 (by simpa [fieldSlot] using hs)
    | succ j => exact hF (j, p.2) (by simpa [fieldSlot] using hs)

theorem handlerFields_holds {facts : List (List (Nat × String))} {Fs : List (Nat × String)} {l : Target}
    {b : Nat} {ρ : Env} {h : Heap} (hf : handlerFields facts Fs l = true) (hF : FieldsHold Fs b ρ h) (u : Tm) :
    FieldsHold (fieldsAt facts l.label) b (mapEnv l.mapping (push u ρ)) h := by
  intro p hp
  have hs := List.all_eq_true.mp hf p hp
  simp only [mapEnv]
  generalize slot l.mapping p.1 = j at hs ⊢
  cases j with
  | zero => cases hs
  | succ j => exact hF (j, p.2) (by simpa using hs)

/-- A node's fresh-field obligation: from fresh values at `F` and fresh
fields at `Fs`, its normal return and its throw keep every field of `Fs`,
and its value has a fresh field `f` for each `f ∈ out`. -/
def FieldsWithin [DecidableEq ι] (G : NormalGraph ι) (c : NodeEvidence ι) (t : Tm) (F : List Nat)
    (Fs : List (Nat × String)) (out : List String) : Prop :=
  ∀ ε n W h ρ (b : Nat), b ≤ h.length → (∀ i ∈ F, FreshValue b (ρ i)) → FieldsHold Fs b ρ h →
    EnvOk G (ControlFlow.entry c) ρ n W → PromiseCalls.ImpliesOk G c.implies ρ n W →
    HeapKnowledge.Holds (entryFacts G c) ε ρ h → WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ t) → RootsOk W ρ →
    HeapObservations.SafePostExc (excOf G) (meaning G (result c))
      (fun h' v => FieldsHold Fs b ρ h' ∧ ∀ f ∈ out, FieldFresh b h' v f)
      (fun h' => FieldsHold Fs b ρ h') n W h (instantiate 0 ρ t)

/-- What the bounded run reads of each node: its regional obligation, its
freshness obligation, and the transfer of its provenance and fresh facts
along its normal edges and its handler. -/
def NodesWithin [DecidableEq ι] (G : NormalGraph ι) (Φ : Footprints.Closed)
    (regions : List ArgumentSpineRegion) (P : Program) (C : Certificate ι)
    (table : List (List ArgumentPathTracking.Fact)) (ft : FreshTables) (exc : Bool) : Prop :=
  ∀ l node c, P[l]? = some node → C[l]? = some c →
    ∃ origins outF outC outFs,
      NodeWithin G Φ regions c node.expression (ArgumentPathTracking.atLabel table l) (factsAt ft.values l)
        (fieldsAt ft.fields l) origins (node.handler.isSome || exc) ∧
      ArgumentPathTracking.checkEdges table (ArgumentPathTracking.atLabel table l) origins node.continuation = true ∧
      ArgumentPathTracking.checkHandler table (ArgumentPathTracking.atLabel table l) node.handler = true ∧
      FreshWithin G c node.expression (factsAt ft.values l) (factsAt ft.cells l) outF outC node.handler.isSome ∧
      edgesFresh ft.values (factsAt ft.values l) outF false node.continuation = true ∧
      edgesFresh ft.cells (factsAt ft.cells l) outC false node.continuation = true ∧
      FieldsWithin G c node.expression (factsAt ft.values l) (fieldsAt ft.fields l) outFs ∧
      edgesFields ft.fields (fieldsAt ft.fields l) outFs node.continuation = true ∧
      ∀ target, node.handler = some target →
        handlerFresh ft.values (factsAt ft.values l) target = true ∧
        handlerFresh ft.cells (factsAt ft.cells l) target = true ∧
        handlerFields ft.fields (fieldsAt ft.fields l) target = true

/-- A label's facts: provenance, and fresh values and cells against the
invocation's entry heap. -/
def LabelHolds (table : List (List ArgumentPathTracking.Fact)) (ft : FreshTables) (l : Nat)
    (ρ entry : Env) (initial h : Heap) : Prop :=
  ArgumentPathTracking.Holds (ArgumentPathTracking.atLabel table l) ρ entry initial ∧
    FreshHold (factsAt ft.values l) (factsAt ft.cells l) initial.length ρ h ∧
    FieldsHold (fieldsAt ft.fields l) initial.length ρ h

def BoundState (Φ : Footprints.Closed) (regions : List ArgumentSpineRegion)
    (table : List (List ArgumentPathTracking.Fact)) (ft : FreshTables) (exc : Bool) (initial : Heap) (entry : Env)
    (n : Nat) (h : Heap) : State → Prop
  | .at l ρ => ArgumentSpineRegionsWithin Φ regions entry initial h ∧ LabelHolds table ft l ρ entry initial h
  | .done _ => ArgumentSpineRegionsWithin Φ regions entry initial h
  | .eval t ρ k handler =>
      ReturnsPost (fun h' v => ArgumentSpineRegionsWithin Φ regions entry initial h' ∧
        ∀ target ∈ successors k, LabelHolds table ft target.label
          (mapEnv target.mapping (if pushes k then push v ρ else ρ)) entry initial h') n h t ∧
      match handler with
      | none => exc = true → RaisesPost (ArgumentSpineRegionsWithin Φ regions entry initial) n h t
      | some target => RaisesPost (fun h' => ArgumentSpineRegionsWithin Φ regions entry initial h' ∧
            ∀ v, FreshHold (factsAt ft.values target.label) (factsAt ft.cells target.label) initial.length
              (mapEnv target.mapping (push v ρ)) h' ∧
              FieldsHold (fieldsAt ft.fields target.label) initial.length (mapEnv target.mapping (push v ρ)) h')
            n h t ∧
          ∀ v, ArgumentPathTracking.Holds (ArgumentPathTracking.atLabel table target.label)
            (mapEnv target.mapping (push v ρ)) entry initial
  | .raised _ => exc = true → ArgumentSpineRegionsWithin Φ regions entry initial h

theorem bounded_step [DecidableEq ι] {G : NormalGraph ι} {Φ : Footprints.Closed}
    {regions : List ArgumentSpineRegion} {Rty : Goal ι} {v0 : Tm} {P : Program}
    {C : Certificate ι} {table : List (List ArgumentPathTracking.Fact)} {ft : FreshTables} {exc : Bool}
    (hnodes : NodesWithin G Φ regions P C table ft exc)
    {initial entry n W h s h' s'} (hinit : InitHeapOk entry initial) (hw : WorldAdm W) (hh : HeapOk (n+1) W h)
    (hst : 0 < n + 1 → ArgumentPathTracking.StableNow (ArgumentPathTracking.stableFields regions) entry initial W)
    (hP : ∀ node ∈ P, RefsOk W node.expression)
    (hs : StateOk G Rty C v0 ε (n+1) W h s)
    (hp : BoundState Φ regions table ft exc initial entry (n+1) h s)
    (st : Transition P h s h' s') :
    BoundState Φ regions table ft exc initial entry n h' s' := by
  cases st with
  | @enter l node _ ρ hn =>
    obtain ⟨hρr, c, hc, he, hi, -, hf⟩ := hs
    have hexpr : RefsOk (trunc n (Nat.le_succ n) W) (instantiate 0 ρ node.expression) :=
      RefsOk_trunc _ (node_refs (hP node (List.mem_of_getElem? hn)) hρr)
    obtain ⟨origins, outF, outC, outFs, ht, hedge, hhandler, hfr, hef, hec, hfl, hefl, hhf⟩ :=
      hnodes l node c hn hc
    have he' := he.transfer n (Nat.le_succ n) _ (WExt_refl _)
    have hi' := hi.transfer n (Nat.le_succ n) _ (WExt_refl _)
    have hk := entryFacts_holds he hf
    have hh' := HeapOk_trunc n W h hh
    have hrun := ht ε n _ h ρ initial entry hinit hp.1 hp.2.1 hp.2.2.1.values hp.2.2.2 he' hi' hk
      (WorldAdm_trunc _ hw) hh' hexpr (fun i => RefsOk_trunc _ (hρr i))
      (fun _ => (hst (Nat.succ_pos n)).transfer (Nat.le_succ n) (WExt_refl _))
    have hfresh := hfr ε n _ h ρ initial.length (ArgumentSpineRegionsWithin.iff_post.mp hp.1).1 hp.2.2.1 he' hi' hk
      (WorldAdm_trunc _ hw) hh' hexpr (fun i => RefsOk_trunc _ (hρr i))
    have hfld := hfl ε n _ h ρ initial.length (ArgumentSpineRegionsWithin.iff_post.mp hp.1).1 hp.2.2.1.values
      hp.2.2.2 he' hi' hk (WorldAdm_trunc _ hw) hh' hexpr (fun i => RefsOk_trunc _ (hρr i))
    have hboth0 := HeapObservations.SafePostExc.cross_upto n (fun _ _ _ _ _ _ _ _ hu _ => hu) _ _ h _ hh' hh'
      hrun hfresh
    have hboth := HeapObservations.SafePostExc.cross_upto n (fun _ _ _ _ _ _ _ _ hu _ => hu) _ _ h _ hh' hh'
      hboth0 hfld
    refine ⟨returnsPost_of_safePost (HeapObservations.weaken
      (fun _ _ post => ⟨post.1.1.1, fun target htarget =>
        ⟨ArgumentPathTracking.checkEdges_sound hedge hp.2.1 post.1.1.2 target htarget,
          ⟨edgesFresh_holds hef hp.2.2.1.values post.1.2.1 target htarget,
            edgesFresh_holds hec post.1.2.2.2 post.1.2.2.1 target htarget⟩,
          edgesFields_holds hefl post.2.1 post.2.2 target htarget⟩⟩) hboth.post), ?_⟩
    cases hk : node.handler with
    | none =>
      intro hexc k h'' t'' v hb run hr
      exact (raisesPost_of_safePostExc hboth k h'' t'' v hb run hr).1.1 (by simp [hk, hexc])
    | some target =>
      refine ⟨?_, ArgumentPathTracking.checkHandler_sound hhandler hp.2.1 target hk⟩
      intro k h'' t'' v hb run hr
      have hr' := raisesPost_of_safePostExc hboth k h'' t'' v hb run hr
      have hcells := hr'.1.2 (by simp [hk])
      obtain ⟨hhv, hhc, hhfl⟩ := hhf target hk
      exact ⟨hr'.1.1 (by simp [hk]), fun u => ⟨⟨handlerFresh_holds hhv hp.2.2.1.values u,
        handlerFresh_holds hhc hcells u⟩, handlerFields_holds hhfl hr'.2 u⟩⟩
  | @expr _ t _ t' ρ k handler st =>
    refine ⟨hp.1.step st, ?_⟩
    cases handler with
    | none => exact fun he => (hp.2 he).step st
    | some l => exact ⟨hp.2.1.step st, hp.2.2⟩
  | ret hv => exact (hp.1.value hv).1
  | bind hv =>
    have post := hp.1.value hv
    exact ⟨post.1, by simpa [pushes] using post.2 _ (by simp [successors])⟩
  | effect hv =>
    have post := hp.1.value hv
    exact ⟨post.1, by simpa [pushes] using post.2 _ (by simp [successors])⟩
  | yes =>
    have post := hp.1.value rfl
    exact ⟨post.1, by simpa [pushes] using post.2 _ (by simp [successors])⟩
  | no =>
    have post := hp.1.value rfl
    exact ⟨post.1, by simpa [pushes] using post.2 _ (by simp [successors])⟩
  | yesBind =>
    have post := hp.1.value rfl
    exact ⟨post.1, by simpa [pushes] using post.2 _ (by simp [successors])⟩
  | noBind =>
    have post := hp.1.value rfl
    exact ⟨post.1, by simpa [pushes] using post.2 _ (by simp [successors])⟩
  | tagBind hv =>
    have post := hp.1.value hv
    refine ⟨post.1, ?_⟩
    split
    · exact by simpa [pushes] using post.2 _ (by simp [successors])
    · exact by simpa [pushes] using post.2 _ (by simp [successors])
  | handle hr =>
    have hq := hp.2.1.raised hr
    exact ⟨hq.1, hp.2.2 _, (hq.2 _).1, (hq.2 _).2⟩
  | raise hr => exact fun he => (hp.2 he).raised hr

theorem bounded_safe_of_sim [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {sums : List (ProgramCertificates.ReadSummary ι)} {Φ : Footprints.Closed} {regions : List ArgumentSpineRegion} {Rty : Goal ι} {v0 : Tm} {E : List Tm} {K : List (Continuation × Option Target)}
    {C : Certificate ι} {table : List (List ArgumentPathTracking.Fact)} {ft : FreshTables} {exc : Bool}
    {codes : CodeEntry ι → Bool} (hg : checkGraphUsing (sums := sums) G images Rty (program E K) C codes = true)
    (hcodes : ProgramCertificates.CodesSound G codes) (hsums : ProgramCertificates.SummariesSound G images sums)
    (hnodes : NodesWithin G Φ regions (program E K) C table ft exc) (hv0 : isVal v0 = true) :
    ∀ n W h ts s initial entry, InitHeapOk entry initial → Sim E K ts s → WorldAdm W → HeapOk n W h → (∀ e ∈ E, RefsOk W e) →
      (0 < n → ArgumentPathTracking.StableNow (ArgumentPathTracking.stableFields regions) entry initial W) →
      StateOk G Rty C v0 ε n W h s → BoundState Φ regions table ft exc initial entry n h s →
      HeapObservations.SafePostExc (excOf G) (GoalHolds G Rty v0)
        (fun h' _ => ArgumentSpineRegionsWithin Φ regions entry initial h')
        (fun h' => exc = true → ArgumentSpineRegionsWithin Φ regions entry initial h') n W h ts := by
  intro n
  induction n with
  | zero => intro W h ts s initial entry _ sim _ _ hE _ hs _; exact GraphCode.sim_refs sim hE hs.1
  | succ n ih =>
    intro W h ts s initial entry hcat sim hw hh hE hst hs hp
    refine ⟨GraphCode.sim_refs sim hE hs.1, ?_⟩
    rcases state_progress hg hcodes hsums hv0 hw hh (GraphCode.program_refs hE) hs with
      (⟨v, rfl, hv, ht⟩ | ⟨v, rfl, hsc⟩) | ⟨U, h', s', hx, hu, st, hok, hs'⟩
    · cases sim; exact .inl (.inl ⟨hv, ht, hp⟩)
    · cases sim with
      | raised hv hj => exact .inl (.inr ⟨⟨v, .throwV hv hj, hsc⟩, hp⟩)
    · obtain ⟨ts', step, sim'⟩ := sim_step sim st
      exact .inr ⟨U, h', ts', hx, hu, step, hok,
        ih U h' ts' s' initial entry hcat sim' hu hok (fun e he => RefsOk_mono hx (RefsOk_trunc _ (hE e he)))
          (fun _ => (hst (Nat.succ_pos n)).transfer (Nat.le_succ n) hx) hs'
          (bounded_step hnodes hcat hw hh hst (GraphCode.program_refs hE) hs hp st)⟩

theorem goto_bounded [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {sums : List (ProgramCertificates.ReadSummary ι)} {Φ : Footprints.Closed} {regions : List ArgumentSpineRegion} {Rty : Goal ι} {E : List Tm} {K : List (Continuation × Option Target)}
    {C : Certificate ι} {start inputs} {table : List (List ArgumentPathTracking.Fact)} {exc : Bool}
    {codes : CodeEntry ι → Bool} {entrySeparation : HeapSeparation.Separation}
    {entryIndices : List HeapKnowledge.IndexAtom}
    (hc : checkEntryUsing (sums := sums) (entrySeparation := entrySeparation) (entryIndices := entryIndices)
      G images Rty (program E K) C start inputs codes = true)
    (hcodes : ProgramCertificates.CodesSound G codes) (hsums : ProgramCertificates.SummariesSound G images sums)
    (hnodes : NodesWithin G Φ regions (program E K) C table ft exc)
    (hstart : ArgumentPathTracking.checkEntry (ArgumentPathTracking.atLabel table start) = true)
    (hfresh : ((factsAt ft.values start).isEmpty && (factsAt ft.cells start).isEmpty) = true)
    (hfieldStart : (fieldsAt ft.fields start).isEmpty = true)
    (hfields : ArgumentPathTracking.checkEntryFields G inputs regions = true)
    (n W h L d) (he : EnvOk G inputs (envOf L d) n W) (hw : WorldAdm W)
    (hh : HeapOk n W h) (href : RefsOk W (.goto E K start L d comp))
    (hsep : HeapSeparation.Holds entrySeparation (envOf L d) := by exact HeapSeparation.empty_holds _)
    (hidx : HeapKnowledge.IndexHolds ⟨envOf L d, h⟩ entryIndices (envOf L d) h := by exact HeapKnowledge.indexHolds_nil _ _) :
    HeapObservations.SafePostExc (excOf G) (GoalHolds G Rty (Rty.argument (envOf L d)))
      (fun h' _ => ArgumentSpineRegionsWithin Φ regions (envOf L d) h h')
      (fun h' => exc = true → ArgumentSpineRegionsWithin Φ regions (envOf L d) h h') n W h (.goto E K start L d comp) := by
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
    apply bounded_safe_of_sim hc.1 hcodes hsums hnodes hv0 n W h _ _ h (envOf L d)
      ⟨n, W, hh, (GraphCode.goto_refs href).2⟩ .goto hw hh
      (GraphCode.goto_refs href).1
      (fun hn => ArgumentPathTracking.checkEntryFields_sound hfields (by simpa only [hin] using he) hn hh)
    · refine ⟨(GraphCode.goto_refs href).2, c, hstart', ?_, ?_, ?_, ?_⟩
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
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at hfresh
      simp only [List.isEmpty_iff] at hfieldStart
      refine ⟨Footprints.Post.refl _ _ _,
        ArgumentPathTracking.checkEntry_sound hstart _ _, ⟨?_, ?_⟩, ?_⟩
      · intro i hi; rw [hfresh.1] at hi; cases hi
      · intro i hi; rw [hfresh.2] at hi; cases hi
      · intro p hp; rw [hfieldStart] at hp; cases hp
  · contradiction

end Verification.GraphCode.ArgumentRegionGraph
