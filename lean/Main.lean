/- Check a source file's units by the single pass (mode 8), and the module
interfaces its imports read. -/
module

public import Verification.Source.RequestCli
public import Verification.Source.UnitCheck
public import Verification.Source.RuleExport

@[expose] public section

open Verification Lean

/-- The command (`start`, the process's start, for its work table): a refusal exits 1 with its record (`RequestCli.refuse`), a
usage error 2, and an operational failure (a file it cannot read or write,
any exception) 3, with a first line `error: `. -/
def command (start : Nat) (args : List String) : IO UInt32 := do
  let (budgetOverride, args) ← match args with
    | "--subtype-rounds" :: rounds :: rest => do
      match rounds.toNat? with
      | some n => pure (some ({ rounds := n } : Verification.PositiveCertificates.SearchBudget), rest)
      | none => IO.eprintln "usage: subtype rounds must be a natural number"; return 2
    | _ => pure (none, args)
  let budget := budgetOverride.getD {}
  let (force, args) := match args with
    | "--force-proposals" :: controls :: rest => (controls.splitOn "," |>.filter (!·.isEmpty), rest)
    | _ => ([], args)
  match args with
  | ["--check-unit", "8", unitPath] =>
      Verification.UnitCheck.checkUnitFile unitPath budgetOverride force
  | ["--unit-worker", "8"] =>
      Verification.UnitCheck.unitWorker
  | ["--module-interface-plan", astPath, selection] =>
      Verification.RequestCli.interfacePlanFile astPath selection
  | ["--module-interface", request] =>
      Verification.RequestCli.interfaceFile request budget
  | ["--verify-interface-stage", mode, ast, interfaces, key, depth, names] =>
      match mode, depth.toNat? with
      | "8", some fuel =>
        -- Quiet but where its counts are asked (`TSCERT_COUNTS`, dev/perf-gate.mts).
        let quiet := (← IO.getEnv "TSCERT_COUNTS").isNone
        Verification.RequestCli.verifyUnitsFile ast key fuel (if names.isEmpty then none else some names) budget interfaces quiet force
      | _, _ => usage
  | ["--file-worker", mode, ast, interfaces, key, depth, names] =>
      match mode, depth.toNat? with
      | "8", some fuel =>
        Verification.RequestCli.fileWorker ast key fuel (if names.isEmpty then none else some names) budget interfaces start force
      | _, _ => usage
  | ["--lower-control-flow", astPath] =>
      Verification.RequestCli.flowFile astPath
  | ["--export", "rules", "arithmetic"] => do
      IO.print Verification.RuleExport.rulesMarkdown
      return 0
  | _ => usage
where
  usage : IO UInt32 := do
    IO.eprintln "usage: verifier --verify-interface-stage 8 <ast.json> <interfaces.json> <file-key> <depth> <names>"
    IO.eprintln "       verifier --file-worker 8 <ast.json> <interfaces.json> <file-key> <depth> <names>   (requests on standard input)"
    IO.eprintln "       verifier --check-unit 8 <unit-input.json>"
    IO.eprintln "       verifier --unit-worker 8   (JSON-line requests on standard input)"
    IO.eprintln "       verifier --module-interface-plan <ast.json> <selection.json>"
    IO.eprintln "       verifier --module-interface <request.json>"
    IO.eprintln "       verifier --lower-control-flow <ast.json>"
    IO.eprintln "       verifier --export rules arithmetic   (the arithmetic rules as Markdown)"
    IO.eprintln "       (any mode may be preceded by --subtype-rounds <rounds>; <names> selects units by a member's name, comma-separated)"
    IO.eprintln "       (control invocations may add --force-proposals <names> after the budget)"
    return 2

def main (args : List String) : IO UInt32 := do
  -- The work table recorded where profiling (`TSCERT_PROFILE`), written at
  -- the end (`RequestCli.writeWork`).
  Verification.SinglePass.profiling.set (← IO.getEnv "TSCERT_PROFILE").isSome
  Verification.SinglePass.dumping.set (← IO.getEnv "TSCERT_DUMP").isSome
  let start ← IO.monoNanosNow
  try
    let code ← command start args
    Verification.RequestCli.writeWork start
    return code
  catch e =>
    IO.eprintln s!"error: {e}"
    return 3
