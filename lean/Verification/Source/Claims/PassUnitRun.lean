module

public import Verification.Source.Claims.PassUnitVerdict
public import Verification.Programs.TolerantFramesSinglePassSound
public import Verification.Source.UnitCheck
import all Verification.Source.Claims.MemberSettle
import all Verification.Source.Claims.Json

@[expose] public section

/-! # Mode 8 acceptance and per-SCC unit soundness

Every accepted per-SCC unit check (`UnitCheck.unitPlan` followed by
`FilePlans.passGroupMode8`) is witnessed by `Mode8Accepted` and establishes
`PassUnitSafe` for every member of the accepted SCC (`unitVerdict_sound`,
`mode8Accepted_sound`), discharging `RunSound` via `run_sound_single_pass` and
`runKeepsSummaries`. Under SHA-256 collision resistance on the canonical
`UnitInput.wire`, a replayed accepted unit output establishes the same
`Mode8Accepted` and `PassUnitSafe` for the exact front, leader, member indices,
and callee imports of the unit (`replayedUnit_sound`). -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore

/-- Acceptance at mode 8's single per-SCC print site (`UnitCheck.unitResult`),
indexed by its prepared plans and leader. -/
inductive Mode8Accepted : FilePlans → Nat → Prop where
  | unit
    {u : UnitCheck.UnitInput} {imports : GroupImports} {est : Established}
    {tables : List (String × RowTable)} {sameFileChecks : List (String × String × RowTable)}
    {names : Option (List String)} {front : PlanningFront u.force}
    {updated : Option (PlanningFront u.force)} {known : List (String × Option StandIn)}
    {f₀ : FilePlans} {lines : Std.HashMap String Json}
    {keep : Nat → List (Nat × List HeapKnowledge.Candidate)}
    {i fuel : Nat} {counting : Bool} {deps : List String}
    (hp : UnitCheck.unitPlan u imports est tables sameFileChecks names front known = .ok (f₀, updated))
    (hselected : i ∈ (preparedMode8 u.force lines true f₀).fr.selected names)
    (ha : (let f := preparedMode8 u.force lines true f₀
      (f.passGroupMode8 true u.force keep fuel (f.fr.group i) (counting := counting) (located := true)).2.1) = .ok deps) :
    Mode8Accepted (preparedMode8 u.force lines true f₀) i

/-- Acceptance of a per-SCC unit (`UnitCheck.unitPlan` + `passGroupMode8`)
establishes safety for every member of the accepted SCC (proved). -/
theorem unitVerdict_sound
    {u : UnitCheck.UnitInput} {imports : GroupImports} {est : Established}
    {tables : List (String × RowTable)} {sameFileChecks : List (String × String × RowTable)}
    {names : Option (List String)} {front : PlanningFront u.force}
    {updated : Option (PlanningFront u.force)} {known : List (String × Option StandIn)}
    {f₀ : FilePlans} {lines : Std.HashMap String Json}
    {keep : Nat → List (Nat × List HeapKnowledge.Candidate)}
    {i fuel : Nat} {counting : Bool} {deps : List String}
    (hp : UnitCheck.unitPlan u imports est tables sameFileChecks names front known = .ok (f₀, updated))
    (ha : (let f := preparedMode8 u.force lines true f₀
      (f.passGroupMode8 true u.force keep fuel (f.fr.group i) (counting := counting) (located := true)).2.1) = .ok deps) :
    PassUnitSafe (preparedMode8 u.force lines true f₀) i := by
  apply passGroupMode8_safe (fun _ _ => Verification.TolerantFrames.run_sound_single_pass)
    (fun _ _ => Verification.TolerantFrames.runKeepsSummaries) _ ha
  have h := withHeadFacts_overStore (UnitCheck.unitPlan_overStore hp) (given := lines) (entries := false) (inferred := true)
  unfold preparedMode8
  split
  · exact withFalseStartFact_overStore h
  · exact h

/-- Every member of a group accepted by mode 8 is safe (proved). -/
theorem mode8Accepted_sound {f : FilePlans} {i : Nat}
    (h : Mode8Accepted f i) : PassUnitSafe f i := by
  cases h with
  | unit hp _ ha => exact unitVerdict_sound hp ha

/-- **Safety of a replayed per-SCC unit verdict** (proved): under SHA-256
collision resistance on the canonical `UnitInput.wire`, an accepted output
published by `UnitCheck.unitResult` establishes `Mode8Accepted` and
`PassUnitSafe` for the exact front, leader, member indices, and imports of `u`. -/
theorem replayedUnit_sound {u v : UnitCheck.UnitInput} {digest : String → δ}
    (hkey : digest u.wire = digest v.wire)
    (hcoll : digest u.wire = digest v.wire → u.wire = v.wire)
    {out : UnitCheck.UnitOutput} {bytes : String}
    (hpub : UnitCheck.unitResult v = .ok (out, bytes))
    (hacc : UnitCheck.unitOutputAccepted bytes = true) :
    ∃ claims raw leader i membersIdx updated f₀,
      u.mode = 8 ∧
      UnitCheck.unitFront u = .ok (claims, raw) ∧
      u.members.head? = some leader ∧
      let hasInit := u.members.any UnitRef.isInit
      let owned := (u.ownedCells ++ (u.bindings.filter (·.2.ownedCell)).map (·.1)).eraseDups
      let initOrd := if hasInit then u.initOrder <|> raw.initOrder else u.initOrder
      let fr₀ := { raw with moduleOwned := owned, moduleConfined := u.confinedBindings, initOrder := initOrd, initRef := UnitCheck.unitInitRef u.members }
      let refs := (GroupProjection.UnitNames.ofFront fr₀).references
      (refs.finIdxOf? leader).map Fin.val = some i ∧
      u.members.mapM (fun id => match (Std.HashMap.ofList refs.toList.zipIdx).get? id with
        | some j => Except.ok j | none => .error s!"missing unit member {repr id}") = .ok membersIdx ∧
      let fr := { fr₀ with groupTable := membersIdx.foldl (fun gs j => gs.setIfInBounds j membersIdx) fr₀.groupTable }
      let imp := UnitCheck.unitImports u fr membersIdx
      let order := (PassProposals.calleesFirst fr membersIdx).filter (!fr.isInitialization ·)
      let front : PlanningFront u.force := {
        claims, raw := fr, qualified := imp.imports.qualified,
        proposalInputs := some ⟨order, fr.init.flatMap SourceElaboration.stmtNames, imp.known, false⟩
      }
      let names := some [memberName (fr.unitId i)]
      UnitCheck.unitPlan u imp.imports imp.est imp.tables imp.sameFileChecks names front imp.known = .ok (f₀, updated) ∧
      Mode8Accepted (preparedMode8 u.force {} true f₀) i ∧
      PassUnitSafe (preparedMode8 u.force {} true f₀) i := by
  obtain ⟨claims, raw, leader, i, membersIdx, updated, f₀, deps,
    hmode, hfront, hleader, hidx, hmembers, hp, hsel, ha⟩ :=
    UnitCheck.replayedUnitAccepted_premise (hcoll hkey) hpub hacc
  exact ⟨claims, raw, leader, i, membersIdx, updated, f₀,
    hmode, hfront, hleader, hidx, hmembers, hp,
    Mode8Accepted.unit hp hsel ha, unitVerdict_sound hp ha⟩

/-! ## Per-statement initialization partitioning soundness -/

/-- A binding published by a verified per-statement initialization unit:
its name, its runtime value at each unfolding depth, the publisher's frozen
graph and published type, and the post-statement world above which the value
meets that type at every budget up to the unfolding depth. -/
structure PublishedBinding where
  name : String
  val : Nat → Tm
  {ι : Type}
  [instLabels : Labels ι]
  graph : NormalGraph ι
  ty : Ty ι
  level : Nat
  postWorld : WorldT level
  meets : ∀ i, ∀ j ≤ i, ∀ V : WorldT j, Above postWorld V → meaning graph ty j V (val i)

/-- Type agreement across a `BindingInterface` boundary: every value meeting
the publisher's type in the publisher's graph meets the consumer's installed
type in the consumer's graph at the same budget and world. -/
def BindingAgrees (b : PublishedBinding) {ι : Type} [Labels ι] (G : NormalGraph ι) (A : Ty ι) : Prop :=
  ∀ j (V : WorldT j) w, meaning b.graph b.ty j V w → meaning G A j V w

/-- One verified per-statement initialization unit in a partitioned module
initialization sequence:
- its `FilePlans`, leader `leader`, initialization member `member`, and lowered
  request `req`, witnessed by `Mode8Accepted`,
- its entry world `entryWorld` and post-step world `exitWorld` with
  `Above entryWorld exitWorld`,
- the bindings it reads from earlier initialization units (`reads`) and the
  bindings it publishes (`publishes`), each published binding holding above
  `exitWorld`. -/
structure PartitionedInitStep where
  f : FilePlans
  leader : Nat
  member : Nat
  name : String
  pos : Span
  req : Req f
  hmem : member ∈ f.fr.group leader
  hplan : PlanAt f member name pos req
  haccepted : Mode8Accepted f leader
  entryLevel : Nat
  entryWorld : WorldT entryLevel
  exitLevel : Nat
  exitWorld : WorldT exitLevel
  hadvance : Above entryWorld exitWorld
  reads : List (String × Ty (Lab f))
  publishes : List PublishedBinding
  hpubWorld : ∀ b ∈ publishes, Above b.postWorld exitWorld

/-- Every verified per-statement initialization step satisfies `RequestSafe`
(proved directly from `mode8Accepted_sound`). -/
theorem PartitionedInitStep.requestSafe (s : PartitionedInitStep) : RequestSafe s.req :=
  requestSafe_of_member (mode8Accepted_sound s.haccepted s.member s.hmem) s.hplan

/-- Sequential well-ordering of a partitioned initialization sequence from
base world `W₀` to final world `W_end`:
- each step's entry world lies above the previous step's exit world (`Above`),
- every binding read by a step via `BindingInterface` was published by a
  strictly earlier step in the sequence with matching type (`BindingAgrees`). -/
inductive InitChain : List PublishedBinding → ∀ {N M : Nat}, WorldT N → WorldT M → List PartitionedInitStep → Prop where
  | nil {env : List PublishedBinding} {N M : Nat} {W₀ : WorldT N} {W₁ : WorldT M}
      (h : Above W₀ W₁) : InitChain env W₀ W₁ []
  | cons {env : List PublishedBinding} {N M : Nat} {W₀ : WorldT N} {W_end : WorldT M}
      (s : PartitionedInitStep) (rest : List PartitionedInitStep)
      (hprev : Above W₀ s.entryWorld)
      (hreads : ∀ r ∈ s.reads, ∃ b ∈ env, b.name = r.1 ∧ BindingAgrees b (graphOf s.f) r.2 ∧
        Above b.postWorld s.entryWorld)
      (hrest : InitChain (env ++ s.publishes) s.exitWorld W_end rest) :
      InitChain env W₀ W_end (s :: rest)

/-- All bindings published by a list of partitioned initialization steps. -/
def InitChain.published (steps : List PartitionedInitStep) : List PublishedBinding :=
  steps.flatMap (·.publishes)

/-- **Whole-module initialization soundness from per-statement verification**
(proved): over any well-ordered sequence `steps` of `Mode8Accepted`
per-statement initialization units starting from base world `W₀` and ending at
`W_end`:
1. `Above W₀ W_end` (the final post-initialization world extends the base world),
2. Every per-statement initialization unit in `steps` is `RequestSafe`,
3. Every incoming `BindingInterface` slot read by any step `s ∈ steps` holds a
   runtime value meeting `s`'s installed input type at every budget in every
   world above `s.entryWorld`, and
4. Every binding published by any step in `steps` (together with any prior
   bindings already holding above `W₀`) meets its published type at every budget
   in every world above `W_end` — discharging the `moduleCell` outside contracts
   for all downstream module functions. -/
theorem initPartition_sequence_safe
    {env : List PublishedBinding} {N M : Nat} {W₀ : WorldT N} {W_end : WorldT M}
    {steps : List PartitionedInitStep}
    (hchain : InitChain env W₀ W_end steps)
    (henv : ∀ b ∈ env, Above b.postWorld W₀) :
    Above W₀ W_end ∧
    (∀ s ∈ steps, RequestSafe s.req) ∧
    (∀ s ∈ steps, ∀ r ∈ s.reads, ∃ b ∈ env ++ InitChain.published steps,
      b.name = r.1 ∧ ∀ i, ∀ j ≤ i, ∀ V : WorldT j, Above s.entryWorld V →
        meaning (graphOf s.f) r.2 j V (b.val i)) ∧
    (∀ b ∈ env ++ InitChain.published steps,
      ∀ i, ∀ j ≤ i, ∀ V : WorldT j, Above W_end V → meaning b.graph b.ty j V (b.val i)) := by
  induction hchain with
  | nil h =>
    refine ⟨h, (fun _ hs => by cases hs), (fun _ hs => by cases hs), ?_⟩
    intro b hb i j hj V hV
    simp only [InitChain.published, List.flatMap_nil, List.append_nil] at hb
    exact b.meets i j hj V ((henv b hb).base_trans (h.base_trans hV))
  | @cons env N M W₀ W_end s rest hprev hreads hrest ih =>
    have hW₀_exit : Above W₀ s.exitWorld := hprev.base_trans s.hadvance
    have henv' : ∀ b ∈ env ++ s.publishes, Above b.postWorld s.exitWorld := by
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (henv b hb).base_trans hW₀_exit
      · exact s.hpubWorld b hb
    obtain ⟨hrest_above, hrest_safe, hrest_reads, hrest_pub⟩ := ih henv'
    have htotal : Above W₀ W_end := hW₀_exit.base_trans hrest_above
    have hsafe : ∀ s' ∈ s :: rest, RequestSafe s'.req := by
      intro s' hs'
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact PartitionedInitStep.requestSafe s'
      · exact hrest_safe s' hs'
    have hreadAll : ∀ s' ∈ s :: rest, ∀ r ∈ s'.reads,
        ∃ b ∈ env ++ InitChain.published (s :: rest),
          b.name = r.1 ∧ ∀ i, ∀ j ≤ i, ∀ V : WorldT j, Above s'.entryWorld V →
            meaning (graphOf s'.f) r.2 j V (b.val i) := by
      intro s' hs' r hr
      rcases List.mem_cons.mp hs' with rfl | hs'
      · obtain ⟨b, hb, hname, hagree, hbEntry⟩ := hreads r hr
        refine ⟨b, List.mem_append_left _ hb, hname, fun i j hj V hV => ?_⟩
        exact hagree j V (b.val i) (b.meets i j hj V (hbEntry.base_trans hV))
      · obtain ⟨b, hb, hname, hmeets⟩ := hrest_reads s' hs' r hr
        have hb' : b ∈ env ++ InitChain.published (s :: rest) := by
          simpa [InitChain.published, List.flatMap_cons, List.append_assoc] using hb
        exact ⟨b, hb', hname, hmeets⟩
    have hpubAll : ∀ b ∈ env ++ InitChain.published (s :: rest),
        ∀ i, ∀ j ≤ i, ∀ V : WorldT j, Above W_end V → meaning b.graph b.ty j V (b.val i) := by
      intro b hb
      have hb' : b ∈ (env ++ s.publishes) ++ InitChain.published rest := by
        simpa [InitChain.published, List.flatMap_cons, List.append_assoc] using hb
      exact hrest_pub b hb'
    exact ⟨htotal, hsafe, hreadAll, hpubAll⟩

end Verification.SourceClaimJson.PassUnit
