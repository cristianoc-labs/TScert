#!/usr/bin/env node
/** Command-line entry point for `tools/unchecked.mts`:
 *
 *   node dev/unchecked.mts [--list] [--project DIR --expect] [--contracts]
 */
import fs from "node:fs";
import { availableParallelism } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { runChild } from "../tools/child-output.mts";
import { moduleLocation } from "../tools/url-strings.mts";
import type { Json } from "../tools/calculus.mts";
import type { ReplacedInput } from "../tools/shadow-contracts.mts";
import { EXPECTED, KINDS, REASONED, check, decodeResult, present, type Found, type Result } from "../tools/unchecked.mts";

const args = process.argv.slice(2);
const projectAt = args.indexOf("--project");
const projectDir = projectAt < 0 ? "tools" : present(args[projectAt + 1]);
const config = path.resolve(projectDir, "tsconfig.json");
if (args.includes("--contracts")) {
  // The external `any` inputs the shadow program reads at a reviewed
  // contract, once each, for the review.
  const inputs: ReplacedInput[] = [];
  check(config, 0, 1, inputs);
  for (const line of new Set(inputs.map((input) => `${input.contract}: ${input.member}  (${path.basename(input.file)})`)))
    console.log(line);
  process.exit(0);
}
const workerAt = args.indexOf("--worker");
if (workerAt >= 0) {
  // One part of the files, in a process and a compiler of its own.
  const [part, parts] = (args[workerAt + 1] ?? "").split("/").map(Number);
  if (part === undefined || parts === undefined) throw new Error("--worker PART/PARTS");
  process.stdout.write(JSON.stringify(check(config, part, parts)), () => process.exit(0));
  await new Promise<never>(() => undefined);
}
// The files are checked in parallel, each part by a compiler of its own.
const parts = Math.max(1, Math.min(8, availableParallelism() - 1));
// Each part runs in a process of its own through tools/child-output.mts,
// which checks what the child delivers.
const runPart = async (part: number): Promise<Result> => {
  const ran = await runChild(process.execPath,
    [fileURLToPath(moduleLocation(import.meta.url)), "--project", projectDir, "--worker", `${part}/${parts}`]);
  const parsed: Json | undefined = ran.code === 0 ? JSON.parse(ran.stdout) : undefined;
  const result = decodeResult(parsed);
  if (!result) throw new Error(`part ${part} of ${parts} of unchecked.mts failed (${ran.code ?? ran.signal ?? "no exit code"})`);
  return result;
};
const results = await Promise.all(Array.from({ length: parts }, (_, part) => runPart(part)));
const files = results[0]?.files ?? [];
const found = results.flatMap((result) => result.found)
  .sort((a, b) => a.file.localeCompare(b.file) || a.line - b.line || a.column - b.column);
// One line per site and report: a declaration and its initializer typed `any`
// on one line are one site.
const sites = found.filter((w, i) =>
  !found.slice(0, i).some((v) => v.file === w.file && v.line === w.line && v.kind === w.kind));
const show = (w: Found): string => `${w.file}:${w.line}:${w.column}  [${w.kind}]  ${w.text}`;
if (args.includes("--expect")) {
  // Every report on a line expecting its kind, and every expectation met.
  const expected = files.flatMap((file) =>
    fs.readFileSync(file, "utf8").split("\n").flatMap((line, i) => {
      const kinds = EXPECTED.exec(line)?.[1];
      return kinds === undefined ? [] : kinds.split(/, */).map((kind) => ({ file, line: i + 1, kind }));
    }));
  const unexpected = sites.filter((w) => !expected.some((e) => e.file === w.file && e.line === w.line && e.kind === w.kind));
  const missed = expected.filter((e) => !sites.some((w) => w.file === e.file && w.line === e.line && w.kind === e.kind));
  for (const w of unexpected) console.log(`unexpected: ${show(w)}`);
  for (const e of missed) console.log(`missed: ${e.file}:${e.line}  [${e.kind}]`);
  console.log(`${expected.length} expected reports, ${expected.length - missed.length} made, ${unexpected.length} unexpected`);
  process.exitCode = unexpected.length || missed.length ? 1 : 0;
} else {
  const failing = sites.filter((w) => w.reason === null);
  if (args.includes("--list"))
    for (const w of sites) console.log(`${show(w)}${w.reason === null ? "" : `\n    asserted: ${w.reason}`}`);
  else for (const w of failing) console.log(`${REASONED.includes(w.kind) ? "no reason" : "error"}: ${show(w)}`);
  const counts = KINDS.map((kind) => `${sites.filter((w) => w.kind === kind).length} \`${kind}\``);
  console.log(`\n${counts.join(", ")} in ${new Set(sites.map((w) => w.file)).size} of ${files.length} files;` +
    ` ${sites.length - failing.length} assertions with a reason, ${failing.length} errors`);
  process.exitCode = failing.length ? 1 : 0;
}
