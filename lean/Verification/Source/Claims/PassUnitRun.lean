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
      let hasInit := u.members.contains .initialization
      let owned := (u.ownedCells ++ (u.bindings.filter (·.2.ownedCell)).map (·.1)).eraseDups
      let initOrd := if hasInit then u.initOrder <|> raw.initOrder else u.initOrder
      let fr₀ := { raw with moduleOwned := owned, initOrder := initOrd }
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

end Verification.SourceClaimJson.PassUnit
