module

public import Verification.Source.Claims.PassUnitVerdict
public import Verification.Programs.TolerantFramesSinglePassSound
public import Verification.Source.UnitCheck
import all Verification.Source.Claims.MemberSettle
import all Verification.Source.Claims.Json
import all Verification.Source.RequestCli

@[expose] public section

/-! # The single pass's unit theorem over the graph theorem

`passUnitVerdict_safe` takes the two run-level statements. The pass keeps
the read summaries it was given by proof (`runKeepsSummaries`), so mode 8's
accepted verdict gives the unit's safety from the graph theorem alone
(`passUnitVerdict_safe_run`), and the graph theorem is proved
(`run_sound_single_pass`): `passUnitVerdict_sound`. -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore

/-- **Mode 8's accepted verdict, from the graph theorem**: where `RunSound`
holds, every member of the group of a unit the command prints accepted is
safe. -/
theorem passUnitVerdict_safe_run
    (hrun : ∀ (ι : Type) [Labels ι], RunSound ι)
    {ast : Json} {fileKey : String} {budget : PositiveCertificates.SearchBudget}
    {selection : Option (List String)} {standIns : StandIns} {force : List String} {f₀ : FilePlans}
    {prepare : String → FilePlans → FilePlans}
    {check : FilePlans → List Nat → List String × Except String (List String)}
    {givenLines : Std.HashMap String Json} {infer : Bool}
    {keep : Nat → List (Nat × List HeapKnowledge.Candidate)} {i fuel : Nat} {compare : Bool} {debugNode repeats : Nat}
    {«given» : Option (Std.HashMap String Json)} {observe : Option String} {counting located : Bool}
    {deps : List String}
    (hplanned : (∃ est tables front known, fragmentPlansFromInterfaces ast fileKey budget selection standIns force est tables front known =
        .ok f₀) ∨
      (∃ ms notes, fragmentPlansWithModules ast fileKey budget selection standIns force prepare check =
        .ok (f₀, ms, notes)))
    (haccepted : ((preparedMode8 force givenLines infer f₀).passGroupMode8 infer force keep fuel
      ((preparedMode8 force givenLines infer f₀).fr.group i) compare debugNode repeats given observe counting
      located).2.1 = .ok deps) :
    PassUnitSafe (preparedMode8 force givenLines infer f₀) i :=
  passUnitVerdict_safe hrun (fun _ _ => Verification.TolerantFrames.runKeepsSummaries) hplanned haccepted

/-- **Mode 8's accepted verdict is sound**: every member of the group of a
unit the command prints accepted is safe. The statement has no premise
beyond the command's own: the file's plans and the accepted verdict. -/
theorem passUnitVerdict_sound
    {ast : Json} {fileKey : String} {budget : PositiveCertificates.SearchBudget}
    {selection : Option (List String)} {standIns : StandIns} {force : List String} {f₀ : FilePlans}
    {prepare : String → FilePlans → FilePlans}
    {check : FilePlans → List Nat → List String × Except String (List String)}
    {givenLines : Std.HashMap String Json} {infer : Bool}
    {keep : Nat → List (Nat × List HeapKnowledge.Candidate)} {i fuel : Nat} {compare : Bool} {debugNode repeats : Nat}
    {«given» : Option (Std.HashMap String Json)} {observe : Option String} {counting located : Bool}
    {deps : List String}
    (hplanned : (∃ est tables front known, fragmentPlansFromInterfaces ast fileKey budget selection standIns force est tables front known =
        .ok f₀) ∨
      (∃ ms notes, fragmentPlansWithModules ast fileKey budget selection standIns force prepare check =
        .ok (f₀, ms, notes)))
    (haccepted : ((preparedMode8 force givenLines infer f₀).passGroupMode8 infer force keep fuel
      ((preparedMode8 force givenLines infer f₀).fr.group i) compare debugNode repeats given observe counting
      located).2.1 = .ok deps) :
    PassUnitSafe (preparedMode8 force givenLines infer f₀) i :=
  passUnitVerdict_safe_run (fun _ _ => Verification.TolerantFrames.run_sound_single_pass) hplanned haccepted

/-- Acceptance with explicit import answers establishes safety for the
requests planned on the supplied front, including a group-local front. -/
theorem sliceVerdict_sound {imports : GroupImports} {ast : Json} {fileKey : String}
    {budget : PositiveCertificates.SearchBudget} {names : Option (List String)} {standIns : StandIns}
    {force : List String} {est : Established} {tables : List (String × RowTable)}
    {front updated : Option (PlanningFront force)} {known : List (String × Option StandIn)} {f₀ : FilePlans}
    {lines : Std.HashMap String Json} {keep : Nat → List (Nat × List HeapKnowledge.Candidate)}
    {i fuel : Nat} {counting : Bool} {deps : List String}
    (hp : imports.plan ast fileKey budget names standIns force est tables front known = .ok (f₀, updated))
    (ha : (let f := preparedMode8 force lines true f₀
      (f.passGroupMode8 true force keep fuel (f.fr.group i) (counting := counting) (located := true)).2.1) = .ok deps) :
    PassUnitSafe (preparedMode8 force lines true f₀) i := by
  apply passGroupMode8_safe (fun _ _ => Verification.TolerantFrames.run_sound_single_pass)
    (fun _ _ => Verification.TolerantFrames.runKeepsSummaries) _ ha
  have h := withHeadFacts_overStore (groupImportsPlan_overStore hp) (given := lines) (entries := false) (inferred := true)
  unfold preparedMode8
  split
  · exact withFalseStartFact_overStore h
  · exact h

/-- The byte strings the driver hashes, in program and proposal order. -/
def sliceInputLines (s : GroupProjection.Slice) : List (List UInt8) :=
  s.wire.toByteArray.data.toList.splitOn 10

private theorem equalInputs {digest : α → β} {xs ys : List α}
    (keys : xs.map digest = ys.map digest)
    (collision : ∀ x ∈ xs, ∀ y ∈ ys, digest x = digest y → x = y) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at keys
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj keys
      have hh := collision x (by simp) y (by simp) head
      have ht := ih tail (fun a ha b hb => collision a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      rw [hh, ht]

theorem wire_eq_of_lineDigests {s t : GroupProjection.Slice} {digest : List UInt8 → δ}
    (keys : (sliceInputLines s).map digest = (sliceInputLines t).map digest)
    (collision : ∀ x ∈ sliceInputLines s, ∀ y ∈ sliceInputLines t, digest x = digest y → x = y) :
    s.wire = t.wire := by
  have h := congrArg ([(10 : UInt8)].intercalate ·) (equalInputs keys collision)
  simp only [sliceInputLines, List.intercalate_splitOn] at h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp h))

/-- Safety of the prepared group selected by a replayed physical verdict
line. The store supplies the publication and SHA-256 identifies its input
bytes; the remaining premises are the worker's read and accepted flag. -/
theorem replayedSliceVerdict_sound {s t : GroupProjection.Slice} {digest : List UInt8 → δ}
    (keys : (sliceInputLines s).map digest = (sliceInputLines t).map digest)
    (collision : ∀ x ∈ sliceInputLines s, ∀ y ∈ sliceInputLines t, digest x = digest y → x = y)
    {resume : Option String} {front : Option (RequestCli.PreparedSliceFront t)}
    {previous payload : Json} {bytes : String}
    (published : RequestCli.sliceResult t true resume front = .ok (previous, bytes))
    (reply : Json.parse bytes = .ok payload) {p : RequestCli.PreparedFile} {i : Nat}
    {sites : GroupProjection.Sites} {plan : Except String FilePlans} {line : String} {answers : RequestCli.GroupAnswers}
    (read : RequestCli.readSliceResult p i s sites "check-slice" payload true plan = .ok (some line, answers))
    (accepted : RequestCli.lineAccepted line = true) :
    ∃ fileKey claims raw leader j imports names planning known f₀ updated,
      s.ast.getObjValAs? String "file" = .ok fileKey ∧ RequestCli.sliceFront s = .ok (claims, raw) ∧
      s.members.head? = some leader ∧
      ((GroupProjection.UnitNames.ofFront {raw with moduleOwned := s.owned, initOrder := s.initOrder}).references.finIdxOf? leader).map Fin.val = some j ∧
      s.imports = .ok imports ∧ imports.plan s.ast fileKey s.budget names {} s.force s.established s.tables
        (some planning) known = .ok (f₀, updated) ∧ PassUnitSafe (preparedMode8 s.force {} true f₀) j := by
  obtain ⟨k, claims, raw, leader, j, imports, hk, hr, hl, hj, hi, hc⟩ :=
    RequestCli.replayedLine_premise (wire_eq_of_lineDigests keys collision) published reply read accepted
  obtain ⟨names, planning, known, f₀, updated, _, hp, ha⟩ := hc
  exact ⟨k, claims, raw, leader, j, imports, names, planning, known, f₀, updated,
    hk, hr, hl, hj, hi, hp, sliceVerdict_sound hp ha⟩

/-- The plans checked at a fresh module's print site in `establishStep`.
The supplied lines are `moduleLines location` in `verifyUnitsFile`. -/
def preparedModuleMode8 (force : List String) (infer : Bool) (lines : Std.HashMap String Json)
    (location : String) (f₀ : FilePlans) (reads : List FragmentRead)
    (incoming : Established) (tables : List (String × RowTable)) : FilePlans :=
  stepPlans (fun location f => preparedMode8 force (RequestCli.forModule location lines) infer f)
    location f₀ reads incoming tables

/-- A fresh module's accepted group is safe. The premises are its core
planning result and the successful pass result printed by `establishStep`;
wire-prefixing the dependency identities preserves this success. -/
theorem freshModuleVerdict_sound
    {m : ModuleNeed} {budget : PositiveCertificates.SearchBudget} {force : List String}
    {forced : StandIns} {imported : List (String × QualifiedEffect)}
    {depends : List (String × List String)} {f₀ : FilePlans}
    {moduleLines : String → Std.HashMap String Json} {reads : List FragmentRead}
    {incoming : Established} {tables : List (String × RowTable)}
    {infer : Bool} {keep : Nat → List (Nat × List HeapKnowledge.Candidate)}
    {i fuel : Nat} {located : Bool} {deps : List String}
    (hplanned : fragmentPlansCore m.module.document m.module.location budget (some m.names)
      forced force imported depends true true none true = .ok f₀)
    (haccepted : (let f := preparedModuleMode8 force infer (moduleLines m.module.location) m.module.location f₀ reads incoming tables
      (f.passGroupMode8 infer force keep fuel (f.fr.group i)
        (given := some (RequestCli.moduleGiven f.fr.ast
          (moduleLines ((f.fr.ast.getObjValAs? String "file").toOption.getD "")))) (located := located)).2.1) = .ok deps) :
    PassUnitSafe (preparedModuleMode8 force infer (moduleLines m.module.location) m.module.location f₀ reads incoming tables) i := by
  have h₀ := fragmentPlansCore_overStore hplanned
  have hp : OverStore (preparedMode8 force (RequestCli.forModule m.module.location (moduleLines m.module.location)) infer
      f₀) := by
    unfold preparedMode8
    split
    · exact withFalseStartFact_overStore (withHeadFacts_overStore h₀)
    · exact withHeadFacts_overStore h₀
  exact passGroupMode8_safe (fun _ _ => Verification.TolerantFrames.run_sound_single_pass)
    (fun _ _ => Verification.TolerantFrames.runKeepsSummaries) (stepPlans_overStore hp) haccepted

/-- **A plan replaced by one over the same request's store keeps the plans
over the store** (proved). -/
theorem overStore_withPlan {f : FilePlans} (hover : OverStore f) {i : Nat}
    {x y : FunctionPlan (EquationStore.Checked f.F.equations f.F.primitive) (EquationStore.CheckedLabel f.F.equations f.F.primitive)}
    (hx : f.plans[i]? = some (.ok x)) (hy : y.parts.2.2.types = x.parts.2.2.types) : OverStore (f.withPlan i y) := by
  have key : ∀ (j : Nat) p, (f.plans.set i (.ok y))[j]? = some (.ok p) → p.parts.2.2.types = f.F.store := by
    intro j p hj
    rw [List.getElem?_set] at hj
    split at hj
    · rename_i hij
      subst hij
      split at hj
      · cases hj; exact hy.trans (hover _ _ hx)
      · cases hj
    · exact hover j p hj
  exact key

/-- Acceptance at either mode 8 print site for a group checked in this
process, indexed by its prepared plans and leader. The main-file branch
uses either planning route; the fresh-module branch uses the core planner,
module preparation and row refusal. Cached module projections have no
constructor. Planning inputs are universally quantified, as in
`passUnitVerdict_sound`. -/
inductive Mode8Accepted : FilePlans → Nat → Prop where
  | main
    {ast : Json} {fileKey : String} {budget : PositiveCertificates.SearchBudget}
    {selection : Option (List String)} {standIns : StandIns} {force : List String} {f₀ : FilePlans}
    {prepare : String → FilePlans → FilePlans}
    {check : FilePlans → List Nat → List String × Except String (List String)}
    {givenLines : Std.HashMap String Json} {infer : Bool}
    {keep : Nat → List (Nat × List HeapKnowledge.Candidate)} {i fuel : Nat} {compare : Bool} {debugNode repeats : Nat}
    {«given» : Option (Std.HashMap String Json)} {observe : Option String} {counting located : Bool}
    {deps : List String}
    (hplanned : (∃ est tables front known, fragmentPlansFromInterfaces ast fileKey budget selection standIns force est tables front known =
        .ok f₀) ∨
      (∃ ms notes, fragmentPlansWithModules ast fileKey budget selection standIns force prepare check =
        .ok (f₀, ms, notes)))
    (hselected : i ∈ (preparedMode8 force givenLines infer f₀).fr.selected selection)
    (haccepted : ((preparedMode8 force givenLines infer f₀).passGroupMode8 infer force keep fuel
      ((preparedMode8 force givenLines infer f₀).fr.group i) compare debugNode repeats given observe counting
      located).2.1 = .ok deps) :
    Mode8Accepted (preparedMode8 force givenLines infer f₀) i
  | slice
    {imports : GroupImports} {ast : Json} {fileKey : String}
    {budget : PositiveCertificates.SearchBudget} {names : Option (List String)} {standIns : StandIns}
    {force : List String} {est : Established} {tables : List (String × RowTable)}
    {front updated : Option (PlanningFront force)} {known : List (String × Option StandIn)} {f₀ : FilePlans}
    {lines : Std.HashMap String Json} {keep : Nat → List (Nat × List HeapKnowledge.Candidate)}
    {i fuel : Nat} {counting : Bool} {deps : List String}
    (hp : imports.plan ast fileKey budget names standIns force est tables front known = .ok (f₀, updated))
    (hselected : i ∈ (preparedMode8 force lines true f₀).fr.selected names)
    (ha : (let f := preparedMode8 force lines true f₀
      (f.passGroupMode8 true force keep fuel (f.fr.group i) (counting := counting) (located := true)).2.1) = .ok deps) :
    Mode8Accepted (preparedMode8 force lines true f₀) i
  | freshModule
    {m : ModuleNeed} {budget : PositiveCertificates.SearchBudget} {force : List String}
    {forced : StandIns} {imported : List (String × QualifiedEffect)}
    {depends : List (String × List String)} {f₀ : FilePlans}
    {moduleLines : String → Std.HashMap String Json} {reads : List FragmentRead}
    {incoming : Established} {tables : List (String × RowTable)}
    {infer : Bool} {keep : Nat → List (Nat × List HeapKnowledge.Candidate)}
    {i fuel : Nat} {located : Bool} {deps : List String}
    (hplanned : fragmentPlansCore m.module.document m.module.location budget (some m.names)
      forced force imported depends true true none true = .ok f₀)
    (hselected : i ∈ establishChecked m
      (preparedModuleMode8 force infer (moduleLines m.module.location) m.module.location f₀ reads incoming tables))
    (haccepted : (let f := preparedModuleMode8 force infer (moduleLines m.module.location) m.module.location f₀ reads incoming tables
      (f.passGroupMode8 infer force keep fuel (f.fr.group i)
        (given := some (RequestCli.moduleGiven f.fr.ast
          (moduleLines ((f.fr.ast.getObjValAs? String "file").toOption.getD "")))) (located := located)).2.1) = .ok deps) :
    Mode8Accepted (preparedModuleMode8 force infer (moduleLines m.module.location) m.module.location f₀ reads incoming tables) i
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

/-- Every member of a group accepted at a mode 8 in-process check is safe. -/
theorem mode8Accepted_sound {f : FilePlans} {i : Nat}
    (h : Mode8Accepted f i) : PassUnitSafe f i := by
  cases h with
  | main hplanned _ haccepted => exact passUnitVerdict_sound hplanned haccepted
  | slice hp _ ha => exact sliceVerdict_sound hp ha
  | freshModule hplanned _ haccepted => exact freshModuleVerdict_sound hplanned haccepted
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
