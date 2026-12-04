#!/usr/bin/env node
// Audit every raw `throw` statement, `checked.ts` guard helper call,
// `// invariant check` marker, and `// REFACTOR` marker across
// `dev/effect-language/pretext/src/*.ts` (see `dev/effect-language/README.md`). Asserts:
//   - 0 raw `throw` statements outside `checked.ts`
//   - 0 `missing()` calls across `dev/effect-language/pretext/src/*.ts`
//   - 0 `'missing value'` string arguments to `checked.ts` helpers
//   - 0 `// PAPER` comments across all `.ts` files (including `.d.ts`)
//   - 0 `// REFACTOR` markers on guard sites
//   - 0 trailing `// REFACTOR` comments
//   - every `// REFACTOR (<tag>):` uses one of the 7 closed tags
//   - 0 unmarked guard sites
//   node dev/pretext-guard-audit.mts
import { readdirSync, readFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { close as closeParser, openText } from "../tools/fragment-parse.mts";
import { syntax as ts } from "../tools/syntax.mts";

type CheckedHelper = "failRange" | "failError" | "checkOrThrow" | "checkOrThrowError";

type GuardKind = "rawThrow" | "forbiddenMissing" | CheckedHelper;

type GuardCategory =
  | "central helper"
  | "boundary check (api)"
  | "boundary check (host)"
  | "domain guard (packed-table)"
  | "domain guard (regex)"
  | "domain guard (float)"
  | "invariant check"
  | "verification workaround"
  | "unmarked";

type RefactorTag =
  | "cfg-scaling"
  | "local-binding"
  | "dense-write"
  | "map-materialization"
  | "branch-split"
  | "loop-shape"
  | "effect-framing";

type GuardSite = {
  readonly file: string;
  readonly line: number;
  readonly kind: GuardKind;
  readonly category: GuardCategory;
  readonly reason: string;
  readonly markerLine: number | null;
  readonly hasMissingValueMsg: boolean;
  readonly snippet: string;
};

type LineFinding = {
  readonly file: string;
  readonly line: number;
  readonly tag: string;
  readonly snippet: string;
};

const CHECKED_HELPERS: readonly CheckedHelper[] = [
  "checkOrThrow",
  "checkOrThrowError",
  "failRange",
  "failError",
];

const IMPL_CATEGORIES: readonly GuardCategory[] = [
  "boundary check (api)",
  "boundary check (host)",
  "domain guard (packed-table)",
  "domain guard (regex)",
  "domain guard (float)",
  "invariant check",
  "verification workaround",
  "unmarked",
];

const ALLOWED_REFACTOR_TAGS: readonly RefactorTag[] = [
  "cfg-scaling",
  "local-binding",
  "dense-write",
  "map-materialization",
  "branch-split",
  "loop-shape",
  "effect-framing",
];

const MARKER_PATTERNS: readonly { readonly category: GuardCategory; readonly pattern: RegExp }[] = [
  { category: "boundary check (api)", pattern: /\/\/\s*boundary check \(api\):\s*(.+)$/ },
  { category: "boundary check (host)", pattern: /\/\/\s*boundary check \(host\):\s*(.+)$/ },
  { category: "domain guard (packed-table)", pattern: /\/\/\s*domain guard \(packed-table\):\s*(.+)$/ },
  { category: "domain guard (regex)", pattern: /\/\/\s*domain guard \(regex\):\s*(.+)$/ },
  { category: "domain guard (float)", pattern: /\/\/\s*domain guard \(float\):\s*(.+)$/ },
  { category: "invariant check", pattern: /\/\/\s*invariant check \(([^)]+)\):\s*(.+)$/ },
  { category: "verification workaround", pattern: /\/\/\s*REFACTOR\b\s*(.+)$/ },
];

const PAPER_COMMENT_PATTERN = /\/\/\s*PAPER\b/;
const ANY_REFACTOR_PATTERN = /\/\/\s*REFACTOR\b/;
const TRAILING_REFACTOR_PATTERN = /\S.*\/\/\s*REFACTOR\b/;
const STANDALONE_REFACTOR_PATTERN = /^\s*\/\/\s*REFACTOR\s*\(([^)]+)\):\s*(.+)$/;
const INVARIANT_COMMENT_PATTERN = /\/\/\s*invariant check\s*\(([^)]+)\):\s*(.+)$/;

function matchCheckedHelper(name: string): CheckedHelper | null {
  for (const helper of CHECKED_HELPERS) {
    if (name === helper) return helper;
  }
  return null;
}

function isAllowedRefactorTag(tag: string): boolean {
  for (const allowed of ALLOWED_REFACTOR_TAGS) {
    if (tag === allowed) return true;
  }
  return false;
}

function matchMarker(text: string): { readonly category: GuardCategory; readonly reason: string } | null {
  for (const entry of MARKER_PATTERNS) {
    const m = entry.pattern.exec(text);
    if (m !== null) {
      const reason = entry.category === "invariant check" ? (m[2] ?? "").trim() : (m[1] ?? "").trim();
      if (reason.length > 0) {
        return { category: entry.category, reason };
      }
    }
  }
  return null;
}

function classifySite(lines: readonly string[], lineNumber: number): {
  readonly category: GuardCategory;
  readonly reason: string;
  readonly markerLine: number | null;
} {
  const current = lines[lineNumber - 1] ?? "";
  const onLine = matchMarker(current);
  if (onLine !== null) return { ...onLine, markerLine: lineNumber };
  for (let offset = 1; offset <= 2; offset++) {
    const idx = lineNumber - 1 - offset;
    if (idx < 0) break;
    const prev = (lines[idx] ?? "").trim();
    if (!prev.startsWith("//")) break;
    const matched = matchMarker(prev);
    if (matched !== null) return { ...matched, markerLine: idx + 1 };
  }
  return { category: "unmarked", reason: "", markerLine: null };
}

function lineOfOffset(sourceText: string, offset: number): number {
  let line = 1;
  const limit = offset < sourceText.length ? offset : sourceText.length;
  for (let i = 0; i < limit; i++) {
    if (sourceText.charCodeAt(i) === 10) line++;
  }
  return line;
}

function callHasMissingValueArg(node: ts.CallExpression): boolean {
  for (const arg of node.arguments) {
    if (ts.isStringLiteral(arg) && arg.text === "missing value") {
      return true;
    }
  }
  return false;
}

function scanFile(filePath: string, fileName: string): readonly GuardSite[] {
  const sourceText = readFileSync(filePath, "utf8");
  const lines = sourceText.split(/\r?\n/);
  const sf = openText(filePath, sourceText);
  const sites: GuardSite[] = [];

  function record(node: ts.Node, kind: GuardKind, hasMissingValueMsg: boolean): void {
    const lineNumber = lineOfOffset(sourceText, node.getStart(sf));
    const classified = fileName === "checked.ts"
      ? { category: "central helper" as const, reason: "central checked.ts helper", markerLine: null }
      : classifySite(lines, lineNumber);
    sites.push({
      file: fileName,
      line: lineNumber,
      kind,
      category: classified.category,
      reason: classified.reason,
      markerLine: classified.markerLine,
      hasMissingValueMsg,
      snippet: (lines[lineNumber - 1] ?? "").trim(),
    });
  }

  function visit(node: ts.Node): void {
    if (ts.isThrowStatement(node)) {
      record(node, "rawThrow", false);
    } else if (ts.isCallExpression(node) && ts.isIdentifier(node.expression)) {
      if (node.expression.text === "missing") {
        record(node, "forbiddenMissing", false);
      } else {
        const helper = matchCheckedHelper(node.expression.text);
        if (helper !== null) record(node, helper, callHasMissingValueArg(node));
      }
    }
    node.forEachChild(visit);
  }

  visit(sf);
  return sites;
}

function scanComments(filePath: string, fileName: string): {
  readonly paperComments: readonly LineFinding[];
  readonly refactorComments: readonly LineFinding[];
  readonly trailingRefactors: readonly LineFinding[];
  readonly badTagRefactors: readonly LineFinding[];
  readonly invariantComments: readonly LineFinding[];
} {
  const lines = readFileSync(filePath, "utf8").split(/\r?\n/);
  const paperComments: LineFinding[] = [];
  const refactorComments: LineFinding[] = [];
  const trailingRefactors: LineFinding[] = [];
  const badTagRefactors: LineFinding[] = [];
  const invariantComments: LineFinding[] = [];

  for (let i = 0; i < lines.length; i++) {
    const line = lines[i] ?? "";
    const trimmed = line.trim();
    if (PAPER_COMMENT_PATTERN.test(line)) {
      paperComments.push({ file: fileName, line: i + 1, tag: "", snippet: trimmed });
    }
    if (ANY_REFACTOR_PATTERN.test(line)) {
      if (TRAILING_REFACTOR_PATTERN.test(line)) {
        trailingRefactors.push({ file: fileName, line: i + 1, tag: "", snippet: trimmed });
      }
      const m = STANDALONE_REFACTOR_PATTERN.exec(line);
      if (m === null || m[1] === undefined) {
        badTagRefactors.push({ file: fileName, line: i + 1, tag: "(malformed)", snippet: trimmed });
      } else {
        const tag = m[1].trim();
        refactorComments.push({ file: fileName, line: i + 1, tag, snippet: trimmed });
        if (!isAllowedRefactorTag(tag)) {
          badTagRefactors.push({ file: fileName, line: i + 1, tag, snippet: trimmed });
        }
      }
    }
    const invMatch = INVARIANT_COMMENT_PATTERN.exec(line);
    if (invMatch !== null && invMatch[1] !== undefined) {
      invariantComments.push({ file: fileName, line: i + 1, tag: invMatch[1].trim(), snippet: trimmed });
    }
  }
  return { paperComments, refactorComments, trailingRefactors, badTagRefactors, invariantComments };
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

function main(): void {
  const repoRoot = resolve(import.meta.dirname, "..");
  const srcDir = join(repoRoot, "dev/effect-language/pretext/src");
  const allTsFiles = readdirSync(srcDir)
    .filter((f) => f.endsWith(".ts"))
    .sort();
  const files = allTsFiles.filter((f) => !f.endsWith(".d.ts"));
  const implFileCount = files.filter((f) => f !== "checked.ts").length;

  const allSites: GuardSite[] = [];
  const implSites: GuardSite[] = [];
  const byFile = new Map<string, readonly GuardSite[]>();
  const paperComments: LineFinding[] = [];
  const trailingRefactors: LineFinding[] = [];
  const badTagRefactors: LineFinding[] = [];
  const allRefactors: LineFinding[] = [];
  const allInvariantComments: LineFinding[] = [];
  const refactorByFile = new Map<string, readonly LineFinding[]>();

  for (const f of allTsFiles) {
    const found = scanComments(join(srcDir, f), f);
    for (const p of found.paperComments) paperComments.push(p);
    for (const t of found.trailingRefactors) trailingRefactors.push(t);
    for (const b of found.badTagRefactors) badTagRefactors.push(b);
    for (const r of found.refactorComments) allRefactors.push(r);
    for (const inv of found.invariantComments) allInvariantComments.push(inv);
    refactorByFile.set(f, found.refactorComments);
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

  const throwingInvMarkers = new Set<string>();
  for (const s of implSites) {
    if (s.category === "invariant check" && s.markerLine !== null) {
      throwingInvMarkers.add(`${s.file}:${s.markerLine}`);
    }
  }
  const nonThrowingInvComments = allInvariantComments.filter(
    (c) => !throwingInvMarkers.has(`${c.file}:${c.line}`),
  );

  console.log("Pretext runtime-guard audit (dev/effect-language/pretext/src/*.ts)");
  console.log(
    `${padRight("File", 22)} ${padLeft("throw", 5)} ${padLeft("chk", 4)} ${padLeft("miss", 4)} ${padLeft("api", 4)} ${padLeft("host", 4)} ${padLeft("table", 5)} ${padLeft("regex", 5)} ${padLeft("float", 5)} ${padLeft("inv", 4)} ${padLeft("work", 4)} ${padLeft("unmk", 4)} ${padLeft("refac", 5)}`,
  );
  console.log("-".repeat(87));

  for (const f of files) {
    const sites = byFile.get(f) ?? [];
    const rawThrows = countByKind(sites, "rawThrow");
    const missCount = countByKind(sites, "forbiddenMissing");
    const checkedCalls = sites.length - rawThrows - missCount;
    const catSites = f === "checked.ts" ? [] : sites;
    const refacCount = (refactorByFile.get(f) ?? []).length;
    console.log(
      `${padRight(f, 22)} ${padLeft(String(rawThrows), 5)} ${padLeft(String(checkedCalls), 4)} ${padLeft(String(missCount), 4)} ${padLeft(String(countByCategory(catSites, "boundary check (api)")), 4)} ${padLeft(String(countByCategory(catSites, "boundary check (host)")), 4)} ${padLeft(String(countByCategory(catSites, "domain guard (packed-table)")), 5)} ${padLeft(String(countByCategory(catSites, "domain guard (regex)")), 5)} ${padLeft(String(countByCategory(catSites, "domain guard (float)")), 5)} ${padLeft(String(countByCategory(catSites, "invariant check")), 4)} ${padLeft(String(countByCategory(catSites, "verification workaround")), 4)} ${padLeft(String(countByCategory(catSites, "unmarked")), 4)} ${padLeft(String(refacCount), 5)}`,
    );
  }

  const implRawThrows = countByKind(implSites, "rawThrow");
  const checkedFileThrows = countByKind(byFile.get("checked.ts") ?? [], "rawThrow");
  const totalMissing = countByKind(allSites, "forbiddenMissing");
  const totalCheckedCalls = implSites.length - implRawThrows - countByKind(implSites, "forbiddenMissing");
  console.log("-".repeat(87));
  console.log(
    `${padRight(`IMPL TOTAL (${implFileCount} files)`, 22)} ${padLeft(String(implRawThrows), 5)} ${padLeft(String(totalCheckedCalls), 4)} ${padLeft(String(totalMissing), 4)} ${padLeft(String(countByCategory(implSites, "boundary check (api)")), 4)} ${padLeft(String(countByCategory(implSites, "boundary check (host)")), 4)} ${padLeft(String(countByCategory(implSites, "domain guard (packed-table)")), 5)} ${padLeft(String(countByCategory(implSites, "domain guard (regex)")), 5)} ${padLeft(String(countByCategory(implSites, "domain guard (float)")), 5)} ${padLeft(String(countByCategory(implSites, "invariant check")), 4)} ${padLeft(String(countByCategory(implSites, "verification workaround")), 4)} ${padLeft(String(countByCategory(implSites, "unmarked")), 4)} ${padLeft(String(allRefactors.length), 5)}`,
  );
  console.log(
    `(checked.ts holds the ${checkedFileThrows} centralized throw statements; missing() calls: ${totalMissing}; // PAPER comments across all ${allTsFiles.length} .ts files: ${paperComments.length})`,
  );

  console.log(`\nHelper breakdown (${implFileCount} implementation files):`);
  for (const h of CHECKED_HELPERS) {
    console.log(`  ${padRight(h, 22)} ${padLeft(String(countByKind(implSites, h)), 2)}`);
  }

  console.log(`\nCategory breakdown (${implFileCount} implementation files):`);
  for (const cat of IMPL_CATEGORIES) {
    const n = countByCategory(implSites, cat);
    console.log(`  ${padRight(cat, 30)} ${padLeft(String(n), 2)}`);
  }

  const throwingInvCount = countByCategory(implSites, "invariant check");
  console.log(
    `\nInvariant checks: ${throwingInvCount} throwing, ${nonThrowingInvComments.length} non-throwing`,
  );
  for (const c of nonThrowingInvComments) {
    console.log(`  [non-throwing] ${c.file}:${c.line} (${c.tag})`);
  }

  console.log(`\nREFACTOR tag breakdown (${allRefactors.length} total):`);
  for (const tag of ALLOWED_REFACTOR_TAGS) {
    const n = allRefactors.filter((r) => r.tag === tag).length;
    console.log(`  ${padRight(tag, 22)} ${padLeft(String(n), 2)}`);
  }

  const badRawThrows = implSites.filter((s) => s.kind === "rawThrow");
  const badMissing = allSites.filter((s) => s.kind === "forbiddenMissing");
  const badMissingMsg = implSites.filter((s) => s.hasMissingValueMsg);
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
  if (badMissingMsg.length > 0) {
    process.stderr.write("\nGeneric 'missing value' messages in checked.ts helper calls:\n");
    for (const s of badMissingMsg) {
      process.stderr.write(`  ${s.file}:${s.line} [${s.kind}] ${s.snippet}\n`);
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
    process.stderr.write("\nREFACTOR markers on guard sites:\n");
    for (const s of workarounds) {
      process.stderr.write(`  ${s.file}:${s.line} [${s.kind}] ${s.reason}\n`);
    }
    process.exitCode = 1;
  }
  if (trailingRefactors.length > 0) {
    process.stderr.write("\nTrailing // REFACTOR comments (must sit on the line above):\n");
    for (const t of trailingRefactors) {
      process.stderr.write(`  ${t.file}:${t.line} ${t.snippet}\n`);
    }
    process.exitCode = 1;
  }
  if (badTagRefactors.length > 0) {
    process.stderr.write("\nUnknown or malformed // REFACTOR tags:\n");
    for (const b of badTagRefactors) {
      process.stderr.write(`  ${b.file}:${b.line} [${b.tag}] ${b.snippet}\n`);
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
