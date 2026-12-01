#!/usr/bin/env node
/* CLI wrapper around tools/fragment-parse.mts for parsing one TypeScript file
 * into its Fragment JSON document. */
import { writeText } from "../tools/files.mts";
import { tsconfigOf, type SeenDiagnostic } from "../tools/declaration-graph.mts";
import { close, parseFile } from "../tools/fragment-parse.mts";
import { messageOf } from "../tools/thrown.mts";

const [file, ...rest] = process.argv.slice(2);
const options = new Map<string, string>();
for (let [flag, value] = rest; flag !== undefined && value !== undefined &&
    ["--project", "--typescript-diagnostics"].includes(flag) && !options.has(flag); [flag, value] = rest) {
  options.set(flag, value);
  rest.splice(0, 2);
}
if (!file || rest.length) {
  process.stderr.write("usage: dev/fragment-parse.mts <file.ts> [--project tsconfig-or-directory]" +
    " [--typescript-diagnostics out.json]\n");
  process.exit(2);
}
// The TypeScript errors the gate read, written whether or not it accepts
// the source: a refusal over one of them is located by them.
const seen: SeenDiagnostic[] = [];
const project = options.get("--project");
try {
  process.stdout.write(JSON.stringify(parseFile(file, false,
    project ? tsconfigOf(project) : undefined, file, (d) => seen.push(d)), null, 1));
  close();
} catch (error) {
  process.stderr.write(messageOf(error) + "\n");
  process.exitCode = 1;
} finally {
  const out = options.get("--typescript-diagnostics");
  if (out) writeText(out, JSON.stringify(seen, null, 1) + "\n");
}
