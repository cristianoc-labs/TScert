module

import all Verification.FramingLogic.EffectLanguage.Model
import all Verification.FramingLogic.EffectLanguage.Rules
import all Verification.FramingLogic.TolerantFrames.Bridges.ExitProposals
import all Verification.FramingLogic.TolerantFrames.Bridges.Grow
import all Verification.FramingLogic.TolerantFrames.Bridges.ModelTyped
import all Verification.FramingLogic.TolerantFrames.Bridges.ParityArithmeticBridges
import all Verification.FramingLogic.TolerantFrames.Bridges.Transfer
import all Verification.FramingLogic.TolerantFrames.CommandBodies
import all Verification.FramingLogic.TolerantFrames.CommandComposition
import all Verification.FramingLogic.TolerantFrames.CommandLoops
import all Verification.FramingLogic.TolerantFrames.CommandSummaries
import all Verification.FramingLogic.TolerantFrames.Examples
import all Verification.FramingLogic.TolerantFrames.Instances
import all Verification.FramingLogic.TolerantFrames.KindsModelRules
import all Verification.FramingLogic.TolerantFrames.ModelLoop
import all Verification.FramingLogic.TolerantFrames.ModelRules
import all Verification.FramingLogic.TolerantFrames.NamedCounterexample
import all Verification.FramingLogic.TolerantFrames.ParityAssertions
import all Verification.FramingLogic.TolerantFrames.ParityDerivations
import all Verification.FramingLogic.TolerantFrames.ParityEvidence
import all Verification.FramingLogic.TolerantFrames.Tests.ParityDerivationTests
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
The formalisation of the paper "Tolerant frames" rests on Lean's standard
axioms alone. The build fails when a safe declaration of any module under
`Verification.FramingLogic` depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (`sorryAx`, or one the project
declares). This module imports every such module, which
`tests/axiom-check-imports.mts` checks. These declarations are the
definitions and rules of the paper stated in Lean, its worked examples, the
counter-model where a statement of the paper needs a premise, and the
bridges from the implementation's rules to the paper's; the paper cites
them, and acceptance reads none of them.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let library := `Verification.FramingLogic
  let imported := env.header.moduleNames
  -- Every safe declaration of the paper's formalisation rests on the standard
  -- axioms.
  let mut checked := 0
  for module in imported, data in env.header.moduleData do
    unless library.isPrefixOf module do continue
    for info in data.constants do
      if info.isUnsafe then continue
      let decl := info.name
      checked := checked + 1
      for axiom_ in ← liftCoreM <| collectAxioms decl do
        unless standard.contains axiom_ do
          throwError "{decl} depends on the axiom {axiom_}"
  if checked == 0 then throwError "no declaration of the paper's formalisation found"
