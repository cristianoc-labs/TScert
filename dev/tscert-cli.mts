#!/usr/bin/env node
// Unified CLI entrypoint for `@cristianoc/tscert`: dispatches `--paper` to the
// experimental paper-rules mode (`dev/effect-language.mts`) and everything else to
// the proved verifier (`pipeline/verify-source.mts`).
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
  const paperIdx = args.indexOf("--paper");
  if (paperIdx >= 0) {
    const rest = [...args.slice(0, paperIdx), ...args.slice(paperIdx + 1)];
    await runPaperCli(rest);
  } else {
    await runCli(args);
    if (args.length === 1 && (args[0] === "--help" || args[0] === "-h")) {
      process.stdout.write(
        "\nPaper-rules mode (bounded effect variables, confined @state, @callbackRequires):\n" +
        "  tscert --paper [--batch] file.ts [more-files.ts ...] [--project dir] [--json]\n" +
        "  tscert-paper   [--batch] file.ts [more-files.ts ...] [--project dir] [--json]\n" +
        "Use `tscert --paper --help` for paper-mode options and trust boundary.\n",
      );
    }
  }
}
