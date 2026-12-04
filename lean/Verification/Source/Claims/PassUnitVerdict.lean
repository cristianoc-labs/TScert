module

public import Verification.Source.Claims.PassUnitMemberRun
public import Verification.Source.Claims.PassUnitInterfaces

@[expose] public section

/-! # The single pass's unit theorem: the command's verdict

`passUnitVerdict_safe`: where the single pass (`verifyUnitsFile`) prints a unit's
line `"accepted": true`, every member of the unit's group is safe, under the
graph-level hypotheses `RunSound` and `RunKeepsSummaries` alone. docs/SINGLE-PASS-THEOREM.md, section 1. -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore

/-- **The headline: the single pass's accepted verdict** (proved, under `RunSound`
and `RunKeepsSummaries`). The single pass plans the file from the interfaces it
reads (`fragmentPlansFromInterfaces`, its rows and unbound-import checks
included) or with its modules checked in the invocation
(`fragmentPlansWithModules`), prepares it (`preparedUnit`: the given head
facts, the false start fact where `--force-proposals` names `start-facts`), and
prints unit `i` accepted where `passGroup` accepts its group; every member
of that group is safe. Every other argument of the command is free: the
comparison, node, repetition, observation, given lines, counting and
location flags, the modules' checks and the interface file's entries and
rows. -/
theorem passUnitVerdict_safe
    (hrun : ∀ (ι : Type) [Labels ι], RunSound ι) (hkeep : ∀ (ι : Type) [Labels ι], RunKeepsSummaries ι)
    {ast : Json} {fileKey : String} {budget : PositiveCertificates.SearchBudget}
    {selection : Option (List String)} {standIns : StandIns} {force : List String} {f₀ : FilePlans}
    {prepare : String → FilePlans → FilePlans}
    {check : FilePlans → List Nat → List String × Except String (List String)}
    {givenLines : Std.HashMap String Json} {infer : Bool}
    {keep : Nat → List (Nat × List HeapKnowledge.Candidate)} {i fuel : Nat} {compare : Bool} {debugNode repeats : Nat}
    {given : Option (Std.HashMap String Json)} {observe : Option String} {counting located : Bool}
    {deps : List String}
    (hplanned : (∃ est tables front known, fragmentPlansFromInterfaces ast fileKey budget selection standIns force est tables front known =
        .ok f₀) ∨
      (∃ ms notes, fragmentPlansWithModules ast fileKey budget selection standIns force prepare check =
        .ok (f₀, ms, notes)))
    (haccepted : ((preparedUnit force givenLines infer f₀).passGroupUnit infer force keep fuel
      ((preparedUnit force givenLines infer f₀).fr.group i) compare debugNode repeats given observe counting
      located).2.1 = .ok deps) :
    PassUnitSafe (preparedUnit force givenLines infer f₀) i :=
  passUnitCli_safe hrun hkeep hplanned haccepted

end Verification.SourceClaimJson.PassUnit
