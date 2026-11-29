module

import all Verification.Paper.EffectLanguage.Model
import all Verification.Paper.EffectLanguage.Rules
import all Verification.Paper.TolerantFrames.Bridges.ExitProposals
import all Verification.Paper.TolerantFrames.Bridges.Grow
import all Verification.Paper.TolerantFrames.Bridges.ModelTyped
import all Verification.Paper.TolerantFrames.Bridges.ParityArithmeticBridges
import all Verification.Paper.TolerantFrames.Bridges.Transfer
import all Verification.Paper.TolerantFrames.CommandBodies
import all Verification.Paper.TolerantFrames.CommandComposition
import all Verification.Paper.TolerantFrames.CommandLoops
import all Verification.Paper.TolerantFrames.CommandSummaries
import all Verification.Paper.TolerantFrames.Examples
import all Verification.Paper.TolerantFrames.Instances
import all Verification.Paper.TolerantFrames.KindsModelRules
import all Verification.Paper.TolerantFrames.ModelLoop
import all Verification.Paper.TolerantFrames.ModelRules
import all Verification.Paper.TolerantFrames.NamedCounterexample
import all Verification.Paper.TolerantFrames.ParityAssertions
import all Verification.Paper.TolerantFrames.ParityDerivations
import all Verification.Paper.TolerantFrames.ParityEvidence
import all Verification.Paper.TolerantFrames.Tests.ParityDerivationTests
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
The formalisation of the paper "Tolerant frames" rests on Lean's standard
axioms alone. The build fails when a safe declaration of any module under
`Verification.Paper` depends on an axiom other than `propext`,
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
  let library := `Verification.Paper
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
