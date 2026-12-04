#!/usr/bin/env node
// Unified CLI entrypoint for `@cristianoc/tscert`: dispatches `--effects` (and
// the legacy `--paper` alias) to the experimental effect-polymorphic mode
// (`dev/effect-language.mts`) and everything else to the proved verifier
// (`pipeline/verify-source.mts`).
import { realpathSync } from "node:fs";
import { runCli } from "../pipeline/verify-source.mts";
import { runPaperCli } from "./effect-language.mts";

const entryPoint = (): boolean => {
  try {
    return process.argv[1] !== undefined && realpathSync(process.argv[1]) === realpathSync(import.meta.filename);
  } catch {
    return false;
  }
};

if (entryPoint()) {
  const args = process.argv.slice(2);
  const effectsIdx = args.indexOf("--effects");
  const modeIdx = effectsIdx >= 0 ? effectsIdx : args.indexOf("--paper");
  if (modeIdx >= 0) {
    const rest = [...args.slice(0, modeIdx), ...args.slice(modeIdx + 1)];
    await runPaperCli(rest);
  } else {
    await runCli(args);
    if (args.length === 1 && (args[0] === "--help" || args[0] === "-h")) {
      process.stdout.write(
        "\nEffect-polymorphic mode (bounded effect variables, confined @state, @callbackRequires):\n" +
        "  tscert --effects [--batch] file.ts [more-files.ts ...] [--project dir] [--json]\n" +
        "  tscert-paper     [--batch] file.ts [more-files.ts ...] [--project dir] [--json]\n" +
        "Use `tscert --effects --help` for effect-mode options and trust boundary.\n",
      );
    }
  }
}
