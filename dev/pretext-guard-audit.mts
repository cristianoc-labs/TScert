#!/usr/bin/env node
// Audit every raw `throw` statement and `checked.ts` guard helper call across
// `dev/paper-rules/pretext/src/*.ts` by its standardized runtime-guard marker
// (see `dev/paper-rules/README.md`), and count `// REFACTOR` markers across
// `dev/paper-rules/pretext/src/*.ts`. Asserts:
//   - 0 raw `throw` statements outside `checked.ts`
//   - 0 `missing()` calls across `dev/paper-rules/pretext/src/*.ts`
//   - 0 `// PAPER` comments across `dev/paper-rules/pretext/src/*.ts` (including `.d.ts`)
//   - 0 verification workarounds on runtime guards
//   - 0 unmarked guard sites
//   node dev/pretext-guard-audit.mts
import { readdirSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { close as closeParser, openText } from "../tools/fragment-parse.mts";
import { syntax as ts } from "../tools/syntax.mts";

type CheckedHelper = "failRange" | "failError" | "checkOrThrow" | "checkOrThrowError";

type GuardKind = "rawThrow" | "forbiddenMissing" | CheckedHelper;

type GuardCategory =
  | "boundary check (api)"
  | "boundary check (host)"
  | "domain guard (packed-table)"
  | "domain guard (regex)"
  | "domain guard (float)"
  | "verification workaround"
  | "unmarked";

type GuardSite = {
  readonly file: string;
  readonly line: number;
  readonly kind: GuardKind;
  readonly category: GuardCategory;
  readonly reason: string;
  readonly snippet: string;
};

const CHECKED_HELPERS: readonly CheckedHelper[] = [
  "checkOrThrow",
  "checkOrThrowError",
  "failRange",
  "failError",
];

const CATEGORIES: readonly GuardCategory[] = [
  "boundary check (api)",
  "boundary check (host)",
  "domain guard (packed-table)",
  "domain guard (regex)",
  "domain guard (float)",
  "verification workaround",
  "unmarked",
];

const MARKER_PATTERNS: readonly { readonly category: GuardCategory; readonly pattern: RegExp }[] = [
  { category: "boundary check (api)", pattern: /\/\/\s*boundary check \(api\):\s*(.+)$/ },
  { category: "boundary check (host)", pattern: /\/\/\s*boundary check \(host\):\s*(.+)$/ },
  { category: "domain guard (packed-table)", pattern: /\/\/\s*domain guard \(packed-table\):\s*(.+)$/ },
  { category: "domain guard (regex)", pattern: /\/\/\s*domain guard \(regex\):\s*(.+)$/ },
  { category: "domain guard (float)", pattern: /\/\/\s*domain guard \(float\):\s*(.+)$/ },
  { category: "verification workaround", pattern: /\/\/\s*(?:PAPER:\s*workaround|REFACTOR)\b\s*(.+)$/ },
];

const PAPER_COMMENT_PATTERN = /\/\/\s*PAPER\b/;
const REFACTOR_COMMENT_PATTERN = /\/\/\s*REFACTOR\s*\(([^)]+)\):\s*(.+)$/;

type LineFinding = {
  readonly file: string;
  readonly line: number;
  readonly snippet: string;
};

function matchCheckedHelper(name: string): CheckedHelper | null {
  for (const helper of CHECKED_HELPERS) {
    if (name === helper) return helper;
  }
  return null;
}

function matchMarker(text: string): { readonly category: GuardCategory; readonly reason: string } | null {
  for (const entry of MARKER_PATTERNS) {
    const m = entry.pattern.exec(text);
    if (m !== null && m[1] !== undefined) {
      return { category: entry.category, reason: m[1].trim() };
    }
  }
  return null;
}

function classifySite(lines: readonly string[], lineNumber: number): { readonly category: GuardCategory; readonly reason: string } {
  const current = lines[lineNumber - 1] ?? "";
  const onLine = matchMarker(current);
  if (onLine !== null) return onLine;
  for (let offset = 1; offset <= 2; offset++) {
    const idx = lineNumber - 1 - offset;
    if (idx < 0) break;
    const prev = (lines[idx] ?? "").trim();
    if (!prev.startsWith("//")) break;
    const matched = matchMarker(prev);
    if (matched !== null) return matched;
  }
  return { category: "unmarked", reason: "" };
}

function lineOfOffset(sourceText: string, offset: number): number {
  let line = 1;
  const limit = offset < sourceText.length ? offset : sourceText.length;
  for (let i = 0; i < limit; i++) {
    if (sourceText.charCodeAt(i) === 10) line++;
  }
  return line;
}

function scanFile(filePath: string, fileName: string): readonly GuardSite[] {
  const sourceText = readFileSync(filePath, "utf8");
  const lines = sourceText.split(/\r?\n/);
  const sf = openText(filePath, sourceText);
  const sites: GuardSite[] = [];

  function record(node: ts.Node, kind: GuardKind): void {
    const lineNumber = lineOfOffset(sourceText, node.getStart(sf));
    const classified = fileName === "checked.ts"
      ? { category: "boundary check (api)" as const, reason: "central checked.ts helper" }
      : classifySite(lines, lineNumber);
    sites.push({
      file: fileName,
      line: lineNumber,
      kind,
      category: classified.category,
      reason: classified.reason,
      snippet: (lines[lineNumber - 1] ?? "").trim(),
    });
  }

  function visit(node: ts.Node): void {
    if (ts.isThrowStatement(node)) {
      record(node, "rawThrow");
    } else if (ts.isCallExpression(node) && ts.isIdentifier(node.expression)) {
      if (node.expression.text === "missing") {
        record(node, "forbiddenMissing");
      } else {
        const helper = matchCheckedHelper(node.expression.text);
        if (helper !== null) record(node, helper);
      }
    }
    node.forEachChild(visit);
  }

  visit(sf);
  return sites;
}

function padRight(s: string, width: number): string {
  return s.length >= width ? s : s + " ".repeat(width - s.length);
}

function padLeft(s: string, width: number): string {
  return s.length >= width ? s : " ".repeat(width - s.length) + s;
}

function countByCategory(sites: readonly GuardSite[], category: GuardCategory): number {
  let n = 0;
  for (const s of sites) {
    if (s.category === category) n++;
  }
  return n;
}

function countByKind(sites: readonly GuardSite[], kind: GuardKind): number {
  let n = 0;
  for (const s of sites) {
    if (s.kind === kind) n++;
  }
  return n;
}

function scanComments(filePath: string, fileName: string): {
  readonly paperComments: readonly LineFinding[];
  readonly refactorComments: readonly LineFinding[];
} {
  const lines = readFileSync(filePath, "utf8").split(/\r?\n/);
  const paperComments: LineFinding[] = [];
  const refactorComments: LineFinding[] = [];
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i] ?? "";
    if (PAPER_COMMENT_PATTERN.test(line)) {
      paperComments.push({ file: fileName, line: i + 1, snippet: line.trim() });
    }
    if (REFACTOR_COMMENT_PATTERN.test(line)) {
      refactorComments.push({ file: fileName, line: i + 1, snippet: line.trim() });
    }
  }
  return { paperComments, refactorComments };
}

function main(): void {
  const repoRoot = resolve(import.meta.dirname, "..");
  const srcDir = join(repoRoot, "dev/paper-rules/pretext/src");
  const allTsFiles = readdirSync(srcDir)
    .filter((f) => f.endsWith(".ts"))
    .sort();
  const files = allTsFiles.filter((f) => !f.endsWith(".d.ts"));

  const allSites: GuardSite[] = [];
  const implSites: GuardSite[] = [];
  const byFile = new Map<string, readonly GuardSite[]>();
  const paperComments: LineFinding[] = [];
  const refactorByFile = new Map<string, readonly LineFinding[]>();
  let totalRefactors = 0;

  for (const f of allTsFiles) {
    const found = scanComments(join(srcDir, f), f);
    for (const p of found.paperComments) paperComments.push(p);
    refactorByFile.set(f, found.refactorComments);
    totalRefactors += found.refactorComments.length;
  }

  try {
    for (const f of files) {
      const sites = scanFile(join(srcDir, f), f);
      byFile.set(f, sites);
      for (const s of sites) {
        allSites.push(s);
        if (f !== "checked.ts") implSites.push(s);
      }
    }
  } finally {
    closeParser();
  }

  console.log("Pretext runtime-guard audit (dev/paper-rules/pretext/src/*.ts)");
  console.log(
    `${padRight("File", 22)} ${padLeft("throw", 5)} ${padLeft("chk", 4)} ${padLeft("miss", 4)} ${padLeft("api", 4)} ${padLeft("host", 4)} ${padLeft("table", 5)} ${padLeft("regex", 5)} ${padLeft("float", 5)} ${padLeft("work", 4)} ${padLeft("unmk", 4)} ${padLeft("refac", 5)}`,
  );
  console.log("-".repeat(82));

  for (const f of files) {
    const sites = byFile.get(f) ?? [];
    const rawThrows = countByKind(sites, "rawThrow");
    const missCount = countByKind(sites, "forbiddenMissing");
    const checkedCalls = sites.length - rawThrows - missCount;
    const catSites = f === "checked.ts" ? [] : sites;
    const refacCount = (refactorByFile.get(f) ?? []).length;
    console.log(
      `${padRight(f, 22)} ${padLeft(String(rawThrows), 5)} ${padLeft(String(checkedCalls), 4)} ${padLeft(String(missCount), 4)} ${padLeft(String(countByCategory(catSites, "boundary check (api)")), 4)} ${padLeft(String(countByCategory(catSites, "boundary check (host)")), 4)} ${padLeft(String(countByCategory(catSites, "domain guard (packed-table)")), 5)} ${padLeft(String(countByCategory(catSites, "domain guard (regex)")), 5)} ${padLeft(String(countByCategory(catSites, "domain guard (float)")), 5)} ${padLeft(String(countByCategory(catSites, "verification workaround")), 4)} ${padLeft(String(countByCategory(catSites, "unmarked")), 4)} ${padLeft(String(refacCount), 5)}`,
    );
  }

  const implRawThrows = countByKind(implSites, "rawThrow");
  const checkedFileThrows = countByKind(byFile.get("checked.ts") ?? [], "rawThrow");
  const totalMissing = countByKind(allSites, "forbiddenMissing");
  const totalCheckedCalls = implSites.length - implRawThrows - countByKind(implSites, "forbiddenMissing");
  console.log("-".repeat(82));
  console.log(
    `${padRight("IMPL TOTAL (11 files)", 22)} ${padLeft(String(implRawThrows), 5)} ${padLeft(String(totalCheckedCalls), 4)} ${padLeft(String(totalMissing), 4)} ${padLeft(String(countByCategory(implSites, "boundary check (api)")), 4)} ${padLeft(String(countByCategory(implSites, "boundary check (host)")), 4)} ${padLeft(String(countByCategory(implSites, "domain guard (packed-table)")), 5)} ${padLeft(String(countByCategory(implSites, "domain guard (regex)")), 5)} ${padLeft(String(countByCategory(implSites, "domain guard (float)")), 5)} ${padLeft(String(countByCategory(implSites, "verification workaround")), 4)} ${padLeft(String(countByCategory(implSites, "unmarked")), 4)} ${padLeft(String(totalRefactors), 5)}`,
  );
  console.log(`(checked.ts holds the ${checkedFileThrows} centralized throw statements; missing() calls: ${totalMissing}; // PAPER comments across all ${allTsFiles.length} .ts files: ${paperComments.length})`);

  console.log("\nHelper breakdown (11 implementation files):");
  for (const h of CHECKED_HELPERS) {
    console.log(`  ${padRight(h, 22)} ${padLeft(String(countByKind(implSites, h)), 2)}`);
  }

  console.log("\nCategory breakdown (11 implementation files):");
  for (const cat of CATEGORIES) {
    const n = countByCategory(implSites, cat);
    console.log(`  ${padRight(cat, 30)} ${padLeft(String(n), 2)}`);
  }

  const badRawThrows = implSites.filter((s) => s.kind === "rawThrow");
  const badMissing = allSites.filter((s) => s.kind === "forbiddenMissing");
  const workarounds = implSites.filter((s) => s.category === "verification workaround");
  const unmarked = implSites.filter((s) => s.category === "unmarked");

  if (badRawThrows.length > 0) {
    process.stderr.write("\nRaw throws outside checked.ts:\n");
    for (const s of badRawThrows) {
      process.stderr.write(`  ${s.file}:${s.line} ${s.snippet}\n`);
    }
    process.exitCode = 1;
  }
  if (badMissing.length > 0) {
    process.stderr.write("\nForbidden missing() calls:\n");
    for (const s of badMissing) {
      process.stderr.write(`  ${s.file}:${s.line} ${s.snippet}\n`);
    }
    process.exitCode = 1;
  }
  if (paperComments.length > 0) {
    process.stderr.write("\nRemaining // PAPER comments:\n");
    for (const p of paperComments) {
      process.stderr.write(`  ${p.file}:${p.line} ${p.snippet}\n`);
    }
    process.exitCode = 1;
  }
  if (workarounds.length > 0) {
    process.stderr.write("\nVerification workarounds:\n");
    for (const s of workarounds) {
      process.stderr.write(`  ${s.file}:${s.line} [${s.kind}] ${s.reason}\n`);
    }
    process.exitCode = 1;
  }
  if (unmarked.length > 0) {
    process.stderr.write("\nUnmarked guards:\n");
    for (const s of unmarked) {
      process.stderr.write(`  ${s.file}:${s.line} [${s.kind}] ${s.snippet}\n`);
    }
    process.exitCode = 1;
  }
}

main();
