module

public import Verification.Programs.TolerantFramesExitStart
public import Verification.Programs.TolerantFramesExitStructural
public import Verification.Programs.TolerantFramesVisitSummaries
public import Verification.Programs.TolerantFramesRegionalTyping
public import Verification.Programs.TolerantFramesRegionalReadback
public import Verification.Programs.TolerantFramesDriverSetup
public import Verification.Programs.TolerantFramesExitWidths
public import Verification.Programs.TolerantFramesConfined
public import Verification.Programs.TolerantFramesPoly

@[expose] public section

/-! # Tolerant frames: the single pass's graph theorem

`run_sound_single_pass` composes the per-node side's graph theorem
(`run_sound_pass`) with the walk side's record soundness and checks
(`recordsSound_of`, `recordsChecked_of`) and `exitsYield_of_kept`.
The accepted setup supplies start-contract projection. -/
namespace Verification.TolerantFrames
open Verification PositiveGraphs PositiveCertificates LabelStore PositiveRules

section Run
variable {ι : Type} [Labels ι]

/-- The graph theorem under exit delivery. -/
theorem run_sound_single_pass_of_exits
    (hex : ExitsYield ι) : Target.RunSound ι :=
  have htables := regionalVisitTables_of_recordedAgreement
    (regionalRecordedTableAgreement regionalRecordedReadback)
  have hstep := regionalStepBridge (ι := ι)
  have hv := visitsRecord_of (visitsRest_of (exitsPushOk_of exitsWidth) (visitsSettle_of (visitStepPrefix_of_exitStep exitStepPrefix)) visitsImplications) visitExits_answers_prefix
  run_sound_pass (recordsSound_of setupRecords_of hv) (recordsChecked_of setupRecords_of hv) (nodesYield_of subtypeAnswersAll hex) linearNearFuelEq
    (regionsHeld_of (regionsRecorded_of_visitTables htables) (regionsTyped_of_visitTables htables hstep))

/-- Every checked walk preserves its start's written assertion. -/
theorem WalkChecked.startWrittenImpliesStated {G : NormalGraph ι} {I : InstanceImageCheck G}
    {c : Target.RunCall G I} {r : RunWalkA G I c} (hc : WalkChecked c r) :
    ExitChecks.StartWrittenImpliesStated r := by
  obtain ⟨dead, hn, hg, hm, σ, reach, hw, hr, hs⟩ := hc
  obtain ⟨env, σ0, hsetup, hE, hi⟩ := returnedWalk_setup_inv hw
  have kept := hE.startKept
  unfold passStated at kept
  rw [← r.stated_eq] at kept
  exact fun _ _ _ h => Verification.TolerantFrames.startWrittenImpliesStated kept h

/-- An accepted single pass gives the graph's modeled safety property. -/
theorem run_sound_single_pass : Target.RunSound ι :=
  run_sound_single_pass_of_exits (exitsYield_of_kept
    (fun _ _ _ _ _ _ _ hc => hc.startWrittenImpliesStated))

/-- An accepted effect-polymorphic single pass (`c.poly = some g`, `c.confinement = some conf`)
gives `Target.GraphGuarantee` (for callers) or `Target.PolyGraphGuarantee` (for HOFs and wrappers). -/
theorem run_sound_single_pass_poly : Target.RunSoundPoly ι :=
  have hv := visitsRecord_of (visitsRest_of (exitsPushOk_of exitsWidth) (visitsSettle_of (visitStepPrefix_of_exitStep exitStepPrefix)) visitsImplications) visitExits_answers_prefix
  run_sound_pass_poly (recordsSound_of setupRecords_of hv) (recordsChecked_of setupRecords_of hv)
    (nodesYield_of subtypeAnswersAll (exitsYield_of_kept (fun _ _ _ _ _ _ _ hc => hc.startWrittenImpliesStated)))
    linearNearFuelEq

/-- **The single pass's graph theorem at framed returns**
(`run_sound_passR` from the record soundness and checks
`run_sound_single_pass` composes). -/
theorem run_sound_framed : RunSoundFramed ι :=
  have htables := regionalVisitTables_of_recordedAgreement
    (regionalRecordedTableAgreement regionalRecordedReadback)
  have hstep := regionalStepBridge (ι := ι)
  have hv := visitsRecord_of (visitsRest_of (exitsPushOk_of exitsWidth) (visitsSettle_of (visitStepPrefix_of_exitStep exitStepPrefix)) visitsImplications) visitExits_answers_prefix
  run_sound_passR (recordsSound_of setupRecords_of hv) (recordsChecked_of setupRecords_of hv) linearNearFuelEq
    (regionsHeld_of (regionsRecorded_of_visitTables htables) (regionsTyped_of_visitTables htables hstep))

/-- **A call whose walk accepted is accepted in the framed mode at its
framed nodes** (`acceptsFramed_of_walk` with the nodes' kept yields
`run_sound_single_pass` reads). -/
theorem acceptsFramed_of_acceptedWalk {G : NormalGraph ι} {I : InstanceImageCheck G} {c : Target.RunCall G I}
    {after : CertificateProducer.Answered G} {admits} (hacc : c.AcceptsWalk after) (hpoly : c.poly = none) :
    c.AcceptsFramed after admits (framedFOf c.framed) (framedSOf c.framed) :=
  acceptsFramed_of_walk (nodesYield_of subtypeAnswersAll (exitsYield_of_kept
    (fun _ _ _ _ _ _ _ hc => hc.startWrittenImpliesStated))) hacc hpoly

end Run

end Verification.TolerantFrames
