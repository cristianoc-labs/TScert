// The observed stages' tests (STAGE-STORE.md, "Observed stages"): a parse
// replays after an unchanged run, its imported modules' stages replay where the parse executes
// again and execute where a file of the project changed, and a change to an imported module, to a
// declaration file reached through node_modules, to the tsconfig, to the
// family descriptions or to the TypeScript package, and a module added where
// it changes resolution, each make it execute; forged entries are refused;
// TypeScript's diagnostics replay by the same mechanism. The confined
// compiler is killed on a read the API's queries do not serve, and the stages'
// code reads the file system only through tools/files.mts. Replay controls
// use fresh processes, and the parse's run real compilers: they run beside
// the controls of tests/single-pass-controls.mts. The retirement control reuses one process.
// --node-only runs the controls that do not require the sandbox; --reads
// only the check that the stages' code reads through tools/files.mts, a fast
// check of test-all.sh.
import assert from "node:assert/strict";
import { spawnSync, type SpawnSyncReturns } from "node:child_process";
import { chmodSync, cpSync, mkdirSync, readdirSync, readFileSync, rmSync, statSync, symlinkSync, unlinkSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { runDirectory } from "../pipeline/run-directory.mts";
import { Recorder, invokeInProcess } from "../pipeline/stages.mts";
import { canonical, directoryIdentity, inProcessCode, inProcessOnly, processCode, sha256, unkeyed, type Canonical }
  from "../pipeline/stage-execution.mts";
import { textCodec } from "../pipeline/in-process-execution.mts";
import { Store } from "../pipeline/stage-store.mts";
import { compilerImplementation, launcherForTests, openCompiler, releaseCompiler, useInstallationForTests } from "../tools/compiler-channel.mts";
import { syntax as ts } from "../tools/syntax.mts";
import { nodeResolve, processRetirement, observed, observationsHold, type Observation } from "../tools/files.mts";

const here = import.meta.dirname;
const repository = resolve(here, "..");

// --- the keyed code: every file of the node side but the named exclusions,
// so any edit or new file of it changes the key; the stages' code reads the
// file system only through tools/files.mts, by the compiler's own parse
if (process.argv[2] === "--reads") {
  for (const name of [...unkeyed, ...inProcessOnly])
    assert.ok(statSync(join(repository, name)).isFile(), `the exclusion ${name} names no file`);
  const listed = (code: typeof processCode): string[] => {
    assert.ok("identity" in code, "unidentified" in code ? code.unidentified : "");
    const entries = code.identity;
    return Array.isArray(entries) ? entries.map((e) => Array.isArray(e) ? String(e[0]) : "") : [];
  };
  const processFiles = listed(processCode), inProcessFiles = listed(inProcessCode);
  assert.ok(processFiles.includes("pipeline/stage-execution.mts") && inProcessFiles.includes("tools/fragment-parse.mts"));
  for (const name of unkeyed) assert.ok(!processFiles.includes(name) && !inProcessFiles.includes(name), name);
  assert.ok(processFiles.every((f) => f.startsWith("pipeline/") && !inProcessOnly.includes(f)), processFiles.join(", "));
  // Earlier keys followed imports by a scan of each module's text, which
  // the reviews' inputs below defeated. Under directory identity a module
  // holding any of them is keyed like any other: an edit of it, or a new
  // one, changes the identity; an edit of an excluded file does not.
  const scratch = runDirectory("loads-");
  mkdirSync(join(scratch, "pipeline"));
  const loads = ['const n = 1 / "/"; await import(name); const s = "//";', String.raw`eval(code);`,
    String.raw`import { runInNewContext } from "node:vm";`, 'const n = 1 / (await import(name)).n / 2;',
    'const s = `${/}/.test("}") ? import(name) : 0}`;', 'import { readFileSync } from /* c */ "node:fs";',
    'const m = (0, eval)("1"); const f = new Function("return 1");'];
  const identity = (): string => {
    const now = directoryIdentity(["pipeline"], ["pipeline/stages.mts"], scratch);
    assert.ok("identity" in now);
    return canonical(now.identity);
  };
  writeFileSync(join(scratch, "pipeline", "stages.mts"), "export const policy = 1;\n");
  for (const [i, text] of loads.entries()) {
    const before = identity();
    writeFileSync(join(scratch, "pipeline", `hidden-${i}.mts`), text + "\n");
    const added = identity();
    assert.notEqual(added, before, `a new module holding ${text}`);
    writeFileSync(join(scratch, "pipeline", `hidden-${i}.mts`), text + "\n// edited\n");
    assert.notEqual(identity(), added, `an edit of a module holding ${text}`);
  }
  const keyed = identity();
  writeFileSync(join(scratch, "pipeline", "stages.mts"), "export const policy = 2;\n");
  assert.equal(identity(), keyed, "an edit of an excluded file");

  // The import guard, over the compiler's parse: a declaration or an
  // `import(…)` whose specifier names Node's file system, modules,
  // processes, workers or vm, or an `import(…)` of anything but a string.
  const node = ["fs", "fs/promises", "module", "child_process", "worker_threads", "vm"];
  const reads = (file: ts.SourceFile): string[] => {
    const found: string[] = [];
    const visit = (n: ts.Node): void => {
      const specifier = ts.isImportDeclaration(n) || ts.isExportDeclaration(n) ? n.moduleSpecifier
        : ts.isCallExpression(n) && n.expression.kind === ts.SyntaxKind.ImportKeyword ? n.arguments[0] ?? n : undefined;
      if (specifier !== undefined) {
        if (!ts.isStringLiteral(specifier)) found.push("a computed import");
        else if (node.includes(specifier.text.replace(/^node:/, ""))) found.push(specifier.text);
      }
      n.forEachChild(visit);
    };
    visit(file);
    return found;
  };
  const parsed = (directory: string, files: readonly string[], use: (file: string, source: ts.SourceFile) => void): void => {
    const api = openCompiler({ cwd: directory });
    let thrown: { error: unknown } | null = null;
    try {
      const config = join(directory, "tsconfig.json");
      const project = api.updateSnapshot({ openProjects: [config] }).getProject(config);
      assert.ok(project, `TypeScript did not load ${config}`);
      for (const file of files) {
        const source = project.program.getSourceFile(file);
        assert.ok(source, `TypeScript did not parse ${file}`);
        use(file, source);
      }
    } catch (error) {
      thrown = { error };
      throw error;
    } finally {
      releaseCompiler(api, thrown);
    }
  };
  const guard = join(scratch, "guard");
  mkdirSync(guard);
  writeFileSync(join(guard, "tsconfig.json"), JSON.stringify({ compilerOptions: { module: "preserve", target: "es2022",
    noEmit: true, allowImportingTsExtensions: true }, include: ["*.mts"] }));
  const controls: [string, boolean][] = [];
  for (const specifier of node) for (const quote of ['"', "'"]) {
    const literal = quote + "node:" + specifier + quote;
    controls.push([`import x from ${literal};`, true], [`import ${literal};`, true],
      [`const m = await import(${literal});`, true], [`export { x } from /* c */ ${literal};`, true]);
  }
  controls.push([String.raw`import { readFileSync } from "node:fs";`, true],
    ["const name = 'node:fs'; const m = await import(name);", true],
    ['import { join } from /* c */ "node:path";', false], ['// import "node:fs";', false],
    ['const text = \'import "node:fs";\';', false]);
  const names = controls.map(([text], i) => {
    writeFileSync(join(guard, `c${i}.mts`), `${text}\nexport {};\n`);
    return join(guard, `c${i}.mts`);
  });
  parsed(guard, names, (file, source) => {
    const [text, refused] = controls[names.indexOf(file)];
    assert.equal(reads(source).length > 0, refused, text);
  });
  // The execution adapters read the code they identify and a process
  // stage's inputs, never an observed stage's. tools/module-hooks.mts runs
  // Node's resolution and loading for tools/files.mts, its one importer,
  // which observes what each read.
  const adapters = ["tools/files.mts", "tools/module-hooks.mts", "pipeline/stage-execution.mts", "pipeline/run-directory.mts"];
  const checked = inProcessFiles.filter((f) => !adapters.includes(f)).map((f) => join(repository, f));
  // An import declaration, an export-from or an `import(…)` naming it; an
  // `import(…)` of anything but a string is refused above.
  const hooksImport = (file: ts.SourceFile): boolean => {
    let found = false;
    const visit = (n: ts.Node): void => {
      const specifier = ts.isImportDeclaration(n) || ts.isExportDeclaration(n) ? n.moduleSpecifier
        : ts.isCallExpression(n) && n.expression.kind === ts.SyntaxKind.ImportKeyword ? n.arguments[0] : undefined;
      if (specifier !== undefined && ts.isStringLiteral(specifier) && /(^|\/)module-hooks\.mts$/.test(specifier.text)) found = true;
      n.forEachChild(visit);
    };
    visit(file);
    return found;
  };
  const hooksControls: [string, boolean][] = [['import { loadObserved } from "./module-hooks.mts";', true],
    ['const m = await import("./module-hooks.mts");', true], ["const f = async () => (await import('../tools/module-hooks.mts')).loadObserved;", true],
    ['export { loadObserved } from "./module-hooks.mts";', true], ['const text = "./module-hooks.mts";', false]];
  const hooksNames = hooksControls.map(([text], i) => {
    writeFileSync(join(guard, `h${i}.mts`), `${text}\nexport {};\n`);
    return join(guard, `h${i}.mts`);
  });
  parsed(guard, hooksNames, (file, source) => {
    const [text, refused] = hooksControls[hooksNames.indexOf(file)];
    assert.equal(hooksImport(source), refused, text);
  });
  parsed(join(repository, "tools"), checked, (file, source) => {
    assert.deepEqual(reads(source), [], `${file} reads the file system other than through tools/files.mts`);
    assert.ok(!hooksImport(source), `${file} imports tools/module-hooks.mts, whose reads only tools/files.mts observes`);
  });
  process.stdout.write("observed stages: the keyed code is every node-side file but the named exclusions; " +
    "the stages' code reads the file system only through tools/files.mts\n");
  process.exit(0);
}
// A run of one observed stage in this process, printed as its attempt.
if (process.argv[2] === "--run") {
  const [stage, source, project, families, installation] = process.argv.slice(3);
  // A child loads the front end only where its stage uses it.
  if (families === "changed") {
    const { compilerApiFamily } = await import("../tools/compiler-api.mts");
    const { useFamiliesForTests } = await import("../tools/family-activation.mts");
    useFamiliesForTests([{ ...compilerApiFamily, corrections: compilerApiFamily.corrections.slice(1) }]);
  }
  if (installation !== "-") useInstallationForTests(installation);
  const recorder = new Recorder(null);
  if (stage === "resolution" || stage === "mutation") {
    invokeInProcess({ stage: "parse", inputs: [{ role: "control", bytes: stage + source + families }], observed: { compiler: compilerImplementation }, codec: textCodec,
      run: (): string => {
        if (stage === "resolution") return nodeResolve(families, source) ?? "unresolved";
        const path = join(installation, "node_modules", "typescript", "package.json");
        writeFileSync(path, readFileSync(path, "utf8") + "\n");
        return "installation changed during execution";
      } }, { force: false, recorder });
  } else {
    const { parseSource, typeScriptErrors } = await import("../pipeline/verify-source.mts");
    if (stage === "diagnostics") typeScriptErrors(recorder, source, project);
    else parseSource(source, project, runDirectory("observed-"), recorder);
  }
  const record = recorder.records.find((r) => r.stage === (stage === "resolution" || stage === "mutation" ? "parse" : stage));
  process.stdout.write(JSON.stringify({ execution: record?.execution, ineligible: record?.ineligible, key: record?.key,
    modules: recorder.records.filter((r) => r.stage === "module").map((r) => r.execution) }));
  process.exit(0);
}

// A module stage reads the run's tag selection by family (STAGE-STORE.md,
// "Shared work"): an entry replays where the families it consulted carry the
// same tags, whatever the others carry, and misses where one it consulted
// differs or is absent; its reads are never the enclosing record's.
if (process.argv[2] === "--selection") {
  const { moduleCall, parseCall } = await import("../pipeline/parse-stage.mts");
  const { compilerApiFamily } = await import("../tools/compiler-api.mts");
  const [fixtureDir, examples] = process.argv.slice(3);
  const marker = compilerApiFamily.marker;
  const invoke = (absolute: string, project: string, selection: Map<string, (number | string)[]>): string => {
    const made = observed(() => invokeInProcess(moduleCall({ absolute, location: `./${absolute.split("/").at(-1)}`,
      tsconfigPath: project, selection }), { force: false, recorder: null }));
    assert.ok(!made.observations.some(([o]) => o === "input"), "a module's input reads are never its enclosing record's");
    return made.value.record.execution;
  };
  const names = join(examples, "compiler-api-project", "node-names.ts");
  const config = join(examples, "compiler-api-project", "tsconfig.json");
  const tags = (...t: number[]) => new Map<string, (number | string)[]>([[marker, t]]);
  assert.equal(invoke(names, config, tags(ts.SyntaxKind.Identifier)), "executed");
  assert.equal(invoke(names, config, tags(ts.SyntaxKind.Identifier)), "replayed", "the same selection");
  assert.equal(invoke(names, config, new Map([...tags(ts.SyntaxKind.Identifier), ["unconsulted", [1]]])), "replayed",
    "a family the module does not consult");
  assert.equal(invoke(names, config, tags(ts.SyntaxKind.Identifier, ts.SyntaxKind.NumericLiteral)), "executed",
    "the consulted family's tags differ");
  assert.equal(invoke(names, config, new Map()), "executed", "the consulted family absent");
  assert.equal(invoke(names, config, tags(ts.SyntaxKind.Identifier)), "replayed", "the first selection again");
  // A module that consults no family shares one entry across selections.
  const dep = join(fixtureDir, "dep.ts"), project = join(fixtureDir, "tsconfig.json");
  assert.equal(invoke(dep, project, tags(ts.SyntaxKind.Identifier)), "executed");
  assert.equal(invoke(dep, project, tags(ts.SyntaxKind.NumericLiteral)), "replayed", "no family consulted");
  // A parse stage with an explicit shared selection reads it by family too.
  const invokeParse = (absolute: string, project: string, selection: Map<string, (number | string)[]>): string =>
    invokeInProcess(parseCall(readFileSync(absolute), absolute, project, absolute, [], selection),
      { force: false, recorder: null }).record.execution;
  assert.equal(invokeParse(names, config, tags(ts.SyntaxKind.Identifier)), "executed");
  assert.equal(invokeParse(names, config, tags(ts.SyntaxKind.Identifier)), "replayed", "parse with the same selection");
  assert.equal(invokeParse(names, config, new Map([...tags(ts.SyntaxKind.Identifier), ["unconsulted", [1]]])), "replayed",
    "parse with an unconsulted family");
  assert.equal(invokeParse(names, config, tags(ts.SyntaxKind.Identifier, ts.SyntaxKind.NumericLiteral)), "executed",
    "parse when the consulted family's tags differ");
  assert.equal(invokeParse(dep, project, tags(ts.SyntaxKind.Identifier)), "executed");
  assert.equal(invokeParse(dep, project, tags(ts.SyntaxKind.NumericLiteral)), "replayed",
    "parse consulting no family shares one entry across selections");
  // A process cache computed from a named input is kept for none, and the
  // stage reading it through the cache publishes nothing.
  const { noteInput, remembered } = await import("../tools/files.mts");
  type Kept<V> = Map<string, import("../tools/files.mts").Remembered<V>>;
  const cache: Kept<number> = new Map();
  let computed = 0;
  const read = (): number => remembered(cache, "k", () => {
    computed++;
    noteInput("selection/x", "null");
    return computed;
  });
  const stage = observed(() => [read(), read()]);
  assert.deepEqual(stage.value, [1, 2], "computed again, kept for none");
  assert.match(stage.incomplete ?? "", /named input/);
  // So is one around a stage that reads its named input.
  const around: Kept<number> = new Map();
  let inner = 0;
  const viaStage = (): number => remembered(around, "k", () => observed(() => {
    inner++;
    noteInput("selection/x", "null");
    return inner;
  }).value);
  assert.deepEqual(observed(() => [viaStage(), viaStage()]).value, [1, 2], "a cache around a stage reading an input");
  // And one around a stage replaying an entry that read its named input.
  const replays: Kept<string> = new Map();
  let now = tags(ts.SyntaxKind.Identifier);
  const viaReplay = (): string => remembered(replays, "k", () => invokeInProcess(moduleCall({ absolute: names,
    location: "./node-names.ts", tsconfigPath: config, selection: now }), { force: false, recorder: null }).record.execution);
  observed(() => {
    assert.equal(viaReplay(), "replayed");
    now = tags(ts.SyntaxKind.StringLiteral);
    assert.equal(viaReplay(), "executed", "a cache around a replayed stage keeps nothing: the new selection executes");
  });
  // A stage whose call does not answer its named input publishes nothing.
  const unanswered = invokeInProcess({ stage: "parse", inputs: [{ role: "control", bytes: "unanswered input" }],
    observed: { compiler: compilerImplementation }, codec: textCodec, run: (): string => {
      noteInput("selection/x", "null");
      return "";
    } }, { force: false, recorder: null }).record;
  assert.equal(unanswered.key, null, "no entry for an input its invocation does not answer");
  assert.match(unanswered.ineligible ?? "", /not this invocation's/);
  process.stdout.write("module entries: the selection read by family\n");
  process.exit(0);
}

if (process.argv[2] === "--resolve") {
  process.stdout.write(nodeResolve(process.argv[3], process.argv[4]) ?? "unresolved");
  process.exit(0);
}

// An incomplete resolution can populate Node's caches without observing the
// link target. Later execution must be refused even when every observation holds.
if (process.argv[2] === "--retarget") {
  const directory = process.argv[3];
  const parent = join(directory, "main.ts");
  const inward = process.argv[4] === "#guard";
  const specifier = inward ? "#guard" : "exported";
  const reason = inward ? /non-relative target/ : /symbolic link/;
  const target = join(directory, inward ? "node_modules/redirected/target.js" : "node_modules/exported/target.js");
  const invoke = (name: string, run: () => string): ReturnType<typeof invokeInProcess<string>> =>
    invokeInProcess({ stage: "parse", inputs: [{ role: "control", bytes: name }],
      observed: { compiler: compilerImplementation }, codec: textCodec, run }, { force: false, recorder: null });
  const stable = (): string => "independent replay";
  assert.equal(invoke("stable", stable).record.execution, "executed");
  let observations: readonly Observation[] = [];
  const first = invoke("linked", () => {
    const made = observed(() => nodeResolve(specifier, parent) ?? "unresolved");
    observations = made.observations;
    return made.value;
  });
  assert.match(first.value, inward ? /\/a\.js$/ : /third\.js$/);
  assert.equal(first.record.execution, "executed");
  assert.equal(first.record.key, null);
  assert.match(first.record.ineligible ?? "", reason);
  assert.match(processRetirement() ?? "", reason);
  rmSync(target);
  symlinkSync(inward ? "../../b.js" : "other.js", target);
  assert.equal(observationsHold(observations), true);
  const fresh = spawnSync(process.execPath, [import.meta.filename, "--resolve", specifier, parent], { encoding: "utf8" });
  assert.equal(fresh.status, 0, fresh.stderr);
  assert.match(fresh.stdout, inward ? /\/b\.js$/ : /other\.js$/);
  let executed = false;
  assert.throws(() => invoke("linked", () => {
    executed = true;
    return nodeResolve(specifier, parent) ?? "unresolved";
  }), /fresh process is needed/);
  assert.equal(executed, false);
  assert.equal(invoke("stable", stable).record.execution, "replayed");
  process.exit(0);
}

// A scope link can change while both package trees and manifests stay intact.
if (process.argv[2] === "--retarget-scope") {
  const directory = process.argv[3], specifier = process.argv[4];
  const link = join(directory, "link"), parent = join(link, "main.js");
  let observations: readonly Observation[] = [];
  const invoke = (): ReturnType<typeof invokeInProcess<string>> =>
    invokeInProcess({ stage: "parse",
      inputs: [{ role: "control", bytes: parent + specifier }], observed: { compiler: compilerImplementation }, codec: textCodec,
      run: (): string => {
        const made = observed(() => nodeResolve(specifier, parent) ?? "unresolved");
        observations = made.observations;
        return made.value;
      } }, { force: false, recorder: null });
  const first = invoke();
  assert.equal(first.record.execution, "executed");
  assert.equal(first.record.ineligible, null);
  assert.match(first.value, /\/a\/target\.js$/);
  assert.equal(observationsHold(observations), true);
  unlinkSync(link);
  symlinkSync("b", link);
  assert.equal(observationsHold(observations), false);
  const fresh = spawnSync(process.execPath, [import.meta.filename, "--resolve", specifier, parent], { encoding: "utf8" });
  assert.equal(fresh.status, 0, fresh.stderr);
  assert.match(fresh.stdout, /\/b\/target\.js$/);
  assert.throws(invoke, /fresh process is needed/);
  process.exit(0);
}

const dir = runDirectory("tscert-observed-");
const root = join(dir, "store");
const store = new Store(root);
const fixture = join(dir, "project");
const write = (path: string, text: string): void => {
  mkdirSync(dirname(join(fixture, path)), { recursive: true });
  writeFileSync(join(fixture, path), text);
};
write("tsconfig.json", JSON.stringify({ compilerOptions: { strict: true, noEmit: true, target: "es2022", module: "preserve",
  moduleResolution: "bundler" }, files: ["main.ts"] }));
write("main.ts", [
  'import { dep } from "./dep";',
  'import { lib } from "pkg";',
  'import { m } from "./mod";',
  "export function f(x: number): number {",
  "  return dep(x) + lib(x) + m(x);",
  "}",
  "",
].join("\n"));
write("dep.ts", "export function dep(x: number): number {\n  return x;\n}\n");
write("node_modules/pkg/package.json", JSON.stringify({ name: "pkg", version: "1.0.0", types: "index.d.ts" }));
write("node_modules/pkg/index.d.ts", "export declare function lib(x: number): number;\n");
write("mod/index.ts", "export function m(x: number): number {\n  return x;\n}\n");
const main = join(fixture, "main.ts"), project = join(fixture, "tsconfig.json");

type Attempt = { execution: string; ineligible: string | null; key: string | null; modules: string[] };
/** One stage in a fresh process. */
function run(stage: "parse" | "diagnostics" | "resolution" | "mutation" = "parse", families: string = "reviewed", installation: string = "-", parent: string = main): Attempt {
  const p = spawnSync(process.execPath, [import.meta.filename, "--run", stage, parent, project, families, installation],
    { encoding: "utf8", env: { ...process.env, TSCERT_STAGE_STORE: root } });
  assert.equal(p.status, 0, p.stderr);
  const parsed: unknown = JSON.parse(p.stdout);
  if (typeof parsed !== "object" || parsed === null || !("execution" in parsed) || typeof parsed.execution !== "string")
    throw Error(`no attempt: ${p.stdout}`);
  const ineligible = "ineligible" in parsed && typeof parsed.ineligible === "string" ? parsed.ineligible : null;
  const key = "key" in parsed && typeof parsed.key === "string" ? parsed.key : null;
  const modules = "modules" in parsed && Array.isArray(parsed.modules)
    ? parsed.modules.filter((m: unknown): m is string => typeof m === "string") : [];
  return { execution: parsed.execution, ineligible, key, modules };
}
/** The stage executes, publishing an entry, then replays it. */
function executesThenReplays(what: string, stage: "parse" | "diagnostics" = "parse", families: string = "reviewed",
    installation: string = "-"): string {
  const first = run(stage, families, installation);
  assert.equal(first.execution, "executed", `${what}: ${JSON.stringify(first)}`);
  assert.equal(first.ineligible, null, `${what}: ${JSON.stringify(first)}`);
  const second = run(stage, families, installation);
  assert.equal(second.execution, "replayed", `${what}, unchanged: ${JSON.stringify(second)}`);
  assert.equal(second.key, first.key);
  return second.key ?? "";
}

const installation = join(dir, "installation");
for (const name of ["typescript", "@typescript"])
  cpSync(join(repository, "tools", "node_modules", name), join(installation, "node_modules", name), { recursive: true });

// --- publication requires the compiler identity after the stage's run
const mutated = run("mutation", "reviewed", installation);
assert.equal(mutated.execution, "executed");
assert.match(mutated.ineligible ?? "", /compiler differs/);
assert.equal(mutated.key, null);

// --- Node resolution, through the same observed-stage entry point
// The compiler package's conditional and wildcard imports remain replayable.
for (const specifier of ["#getExePath", "#enums/characterCodes", "#vscode-jsonrpc/node"]) {
  const parent = join(installation, "node_modules/typescript/dist/api/sync/api.js");
  const attempt = run("resolution", specifier, "-", parent);
  assert.equal(attempt.execution, "executed");
  assert.equal(attempt.ineligible, null);
  assert.equal(run("resolution", specifier, "-", parent).execution, "replayed");
}

write("node_modules/exported/package.json", JSON.stringify({ name: "exported", exports: "./target.js" }));
write("node_modules/exported/target.js", "export {};\n");
write("node_modules/exported/other.js", "export {};\n");
write("node_modules/exported/target.d.ts", "export declare const x: number;\n");
write("node_modules/exported/other.d.ts", "export declare const x: string;\n");
assert.equal(run("resolution", "exported").ineligible, null);
assert.equal(run("resolution", "exported").execution, "replayed");
const target = join(fixture, "node_modules/exported/target.js");
rmSync(target);
symlinkSync("other.js", target);
const linked = run("resolution", "exported");
assert.equal(linked.execution, "executed", "inserting an export-target link invalidates the directory observation");
assert.match(linked.ineligible ?? "", /symbolic link/);
write("node_modules/exported/third.js", "export {};\n");
rmSync(target);
symlinkSync("third.js", target);
assert.match(run("resolution", "exported").ineligible ?? "", /symbolic link/);

const retarget = spawnSync(process.execPath, [import.meta.filename, "--retarget", fixture],
  { encoding: "utf8", env: { ...process.env, TSCERT_STAGE_STORE: root } });
assert.equal(retarget.status, 0, retarget.stderr);

// Imports and self-references bind the real directory of a symlinked scope,
// even when its manifests, entries and the original target stay unchanged.
for (const specifier of ["#local", "scope-self"]) {
  const directory = join(dir, specifier === "#local" ? "import-scope" : "self-scope");
  for (const name of ["a", "b"]) {
    mkdirSync(join(directory, name), { recursive: true });
    writeFileSync(join(directory, name, "package.json"), JSON.stringify({
      name: "scope-self", exports: "./target.js", imports: { "#local": "./target.js" },
    }));
    for (const file of ["main.js", "target.js"])
      writeFileSync(join(directory, name, file), "export {};\n");
  }
  const link = join(directory, "link"), parent = join(link, "main.js");
  symlinkSync("a", link);
  const first = run("resolution", specifier, "-", parent);
  assert.equal(first.execution, "executed");
  assert.equal(first.ineligible, null);
  assert.equal(run("resolution", specifier, "-", parent).execution, "replayed");
  unlinkSync(link);
  symlinkSync("b", link);
  const second = run("resolution", specifier, "-", parent);
  assert.equal(second.execution, "executed");
  assert.equal(second.ineligible, null);
  assert.notEqual(second.key, first.key);
  assert.equal(run("resolution", specifier, "-", parent).execution, "replayed");
  unlinkSync(link);
  symlinkSync("a", link);
  const stale = spawnSync(process.execPath, [import.meta.filename, "--retarget-scope", directory, specifier],
    { encoding: "utf8", env: { ...process.env, TSCERT_STAGE_STORE: join(directory, "store") } });
  assert.equal(stale.status, 0, stale.stderr);
}

// Null exports do not establish a self-reference. A scope search stops at
// node_modules, even when the containing project names the requested package.
for (const boundary of [false, true]) {
  const name = boundary ? "boundary" : "null-self";
  write("package.json", JSON.stringify({ name, exports: boundary ? "./local.js" : null }));
  write("local.js", "export {};\n");
  const parent = boundary ? join(fixture, "node_modules/unscoped/main.js") : main;
  if (boundary) write("node_modules/unscoped/main.js", "export {};\n");
  write(`node_modules/${name}/a.js`, "export {};\n");
  write(`node_modules/${name}/b.js`, "export {};\n");
  for (const target of ["a.js", "b.js"]) {
    write(`node_modules/${name}/package.json`, JSON.stringify({ name, exports: `./${target}` }));
    const attempt = run("resolution", name, "-", parent);
    assert.equal(attempt.execution, "executed");
    assert.equal(attempt.ineligible, null);
    assert.equal(run("resolution", name, "-", parent).execution, "replayed");
  }
}
write("node_modules/null-exports/package.json", JSON.stringify({ exports: null, main: "index.js" }));
write("node_modules/null-exports/index.js", "export {};\n");
assert.match(run("resolution", "null-exports").ineligible ?? "", /states no exports/);

// A package import to the scope's own file replays; one redirected to another
// package lookup is not accounted for.
write("package.json", JSON.stringify({ imports: { "#local": { default: ["./local.js"] } } }));
write("local.js", "export {};\n");
assert.equal(run("resolution", "#local").ineligible, null);
assert.equal(run("resolution", "#local").execution, "replayed");
write("package.json", JSON.stringify({ imports: { "#guard": { default: ["redirected/guard"] }, "#local": "./local.js" } }));
assert.match(run("resolution", "#local").ineligible ?? "", /non-relative target/);
const external = join(dir, "node_modules/redirected");
mkdirSync(external, { recursive: true });
writeFileSync(join(external, "package.json"), JSON.stringify({ exports: { "./guard": "./a.js" } }));
writeFileSync(join(external, "a.js"), "export {};\n");
writeFileSync(join(external, "b.js"), "export {};\n");
const incompleteImport = (): void => {
  const attempt = run("resolution", "#guard");
  assert.equal(attempt.execution, "executed");
  assert.match(attempt.ineligible ?? "", /non-relative target/);
  assert.equal(attempt.key, null);
};
incompleteImport();
writeFileSync(join(external, "package.json"), JSON.stringify({ exports: { "./guard": "./b.js" } }));
incompleteImport();
write("node_modules/redirected/package.json", JSON.stringify({ exports: { "./guard": "./near.js" } }));
write("node_modules/redirected/near.js", "export {};\n");
incompleteImport();
// The redirected package's link points inward; retargeting preserves every
// recorded answer, but fresh resolution changes and the worker must retire.
write("a.js", "export {};\n");
write("b.js", "export {};\n");
write("node_modules/redirected/package.json", JSON.stringify({ exports: { "./guard": "./target.js" } }));
symlinkSync("../../a.js", join(fixture, "node_modules/redirected/target.js"));
const inwardRetarget = spawnSync(process.execPath, [import.meta.filename, "--retarget", fixture, "#guard"],
  { encoding: "utf8", env: { ...process.env, TSCERT_STAGE_STORE: join(dir, "inward-store") } });
assert.equal(inwardRetarget.status, 0, inwardRetarget.stderr);
rmSync(join(fixture, "package.json"));
rmSync(join(fixture, "local.js"));

if (process.argv[2] !== "--node-only") {
  // --- a parse replays after an unchanged run; each change makes it execute
  executesThenReplays("a first parse");
  // --- each imported module's lowering is a stage of its own, nested in the
  // parse (STAGE-STORE.md, "Shared work"): a parse executing again replays
  // the modules' entries, and a changed module executes alone
  const parseEntries = (): void => {
    rmSync(join(root, "entries", "parse"), { recursive: true });
    rmSync(join(root, "observed", "parse"), { recursive: true });
  };
  parseEntries();
  const again = run();
  assert.equal(again.execution, "executed");
  assert.deepEqual(again.modules, ["replayed", "replayed"], `the modules' entries replay: ${JSON.stringify(again)}`);
  write("dep.ts", "export function dep(x: number): number {\n  return x + 1;\n}\n");
  const changed = run();
  assert.equal(changed.execution, "executed", "an imported module changed: the parse's entry no longer holds");
  // Each module is lowered in the project rooted at it: its read set holds
  // what that project's compilers read, the module, what it imports and
  // the project's declaration files. A module's change misses its own
  // entry; another module's entry replays.
  assert.deepEqual(changed.modules, ["executed", "replayed"], `the changed module executes again: ${JSON.stringify(changed)}`);
  assert.equal(run().execution, "replayed", "an imported module changed, then unchanged");
  // An edit of the importer executes its parse and replays every module.
  const importer = readFileSync(main, "utf8");
  write("main.ts", importer + "export const edited: number = 1;\n");
  const edited = run();
  assert.equal(edited.execution, "executed", "the importer changed");
  assert.deepEqual(edited.modules, ["replayed", "replayed"], `the modules replay: ${JSON.stringify(edited)}`);
  write("main.ts", importer);
  assert.equal(run().execution, "replayed", "the importer changed, then unchanged");
  const selection = spawnSync(process.execPath, [import.meta.filename, "--selection", fixture, join(repository, "pipeline")],
    { encoding: "utf8", env: { ...process.env, TSCERT_STAGE_STORE: join(dir, "selection-store") } });
  assert.equal(selection.status, 0, selection.stderr);
  write("node_modules/pkg/index.d.ts", "export declare function lib(x: number): number;\nexport declare const other: string;\n");
  executesThenReplays("a declaration file reached through node_modules changed");
  write("tsconfig.json", JSON.stringify({ compilerOptions: { strict: true, noEmit: true, target: "es2023", module: "preserve",
    moduleResolution: "bundler" }, files: ["main.ts"] }));
  executesThenReplays("the tsconfig changed");
  // `./mod` resolved to `mod/index.ts`; a `mod.ts` beside it is found first.
  write("mod.ts", "export function m(x: number): number {\n  return 2 * x;\n}\n");
  executesThenReplays("a module added where it changes resolution");
  executesThenReplays("the family descriptions changed", "parse", "changed");
  const reviewed = run();
  assert.equal(reviewed.execution, "replayed", "the reviewed descriptions again");

  // --- the TypeScript package: a clone of the installation, then changed
  executesThenReplays("another TypeScript installation", "parse", "reviewed", installation);
  const manifest = join(installation, "node_modules", "typescript", "package.json");
  chmodSync(manifest, 0o644);
  writeFileSync(manifest, readFileSync(manifest, "utf8") + "\n");
  executesThenReplays("the TypeScript package changed", "parse", "reviewed", installation);

  // --- forged entries are refused
  const replayedKey = run().key ?? "";
  const preKeys = readdirSync(join(root, "observed", "parse"));
  const preKey = preKeys.find((p) => readdirSync(join(root, "observed", "parse", p)).includes(replayedKey)) ?? "";
  assert.ok(preKey, "the replayed entry is referenced under its pre-key");
  const references = join(root, "observed", "parse", preKey);
  const entry = (key: string): string => join(root, "entries", "parse", key);
  const found = store.finished("parse", replayedKey, null);
  assert.ok(found);
  // An entry whose observations answer otherwise now, the only one referenced.
  const input: unknown = JSON.parse(found.result.input);
  const observations = typeof input === "object" && input !== null && "observations" in input &&
    Array.isArray(input.observations) ? input.observations : [];
  const forgedObservations: Canonical[] = observations.map((o: unknown) =>
    Array.isArray(o) && o[0] === "read" && o[1] === join(fixture, "dep.ts") ? ["read", o[1], "0".repeat(64)] : (o as Canonical)); // asserted: the observations of the entry this test's run just published
  const forgedInput = JSON.stringify({ ...(input as object), observations: forgedObservations }); // asserted: the manifest object just parsed
  assert.notEqual(forgedInput, found.result.input, "the forged entry differs");
  const forgedKey = sha256(forgedInput);
  store.publishFinished("parse", forgedKey, { ...found.result, input: forgedInput });
  store.reference("observed", "parse", preKey, forgedKey);
  rmSync(join(references, replayedKey));
  assert.equal(run().execution, "executed", "an entry whose observations do not hold");
  // A reference to an entry of another pre-key: its manifest is not this one's.
  const other = readdirSync(join(root, "observed", "parse")).find((p) => p !== preKey) ?? "";
  const otherKey = readdirSync(join(root, "observed", "parse", other))[0] ?? "";
  for (const k of readdirSync(references)) rmSync(join(references, k));
  store.reference("observed", "parse", preKey, otherKey);
  assert.equal(run().execution, "executed", "a reference to another pre-key's entry");
  // A stored result altered after publication.
  for (const k of readdirSync(references)) rmSync(join(references, k));
  store.reference("observed", "parse", preKey, replayedKey);
  assert.equal(run().execution, "replayed", "the valid entry again");
  const stdout = join(entry(replayedKey), "stdout");
  chmodSync(entry(replayedKey), 0o755);
  chmodSync(stdout, 0o644);
  writeFileSync(stdout, readFileSync(stdout, "utf8").replace("\"code\":", "\"code\": "));
  assert.equal(run().execution, "executed", "an entry whose stored result was altered");

  // --- TypeScript's diagnostics replay by the same mechanism
  executesThenReplays("TypeScript's diagnostics", "diagnostics");
  write("dep.ts", "export function dep(x: number): string {\n  return x;\n}\n");
  executesThenReplays("TypeScript's diagnostics, an imported module changed", "diagnostics");

  // --- the confined compiler is killed on any read its queries do not serve
  const launcher = launcherForTests();
  if (launcher === null) throw Error("the compiler is not confined on this platform");
  const version = spawnSync(launcher, ["--version"], { encoding: "utf8" });
  assert.equal(version.status, 0, version.stderr);
  const directReads: readonly (readonly [string, string])[] = [["a file", main], ["a missing file", join(fixture, "absent", "x.ts")]];
  for (const [what, read] of directReads) {
    const direct: SpawnSyncReturns<string> = spawnSync(launcher, ["--noEmit", read], { encoding: "utf8" });
    // macOS's sandbox kills the compiler; Linux's shows it no such path.
    if (process.platform === "linux") {
      assert.ok(direct.status !== 0 && direct.signal === null, `the compiler reading ${what} itself: ${JSON.stringify(direct)}`);
      assert.match(direct.stdout + direct.stderr, /TS6053|not found/, `the compiler reading ${what} finds nothing`);
    } else assert.equal(direct.signal, "SIGKILL", `the compiler reading ${what} itself: ${JSON.stringify(direct)}`);
  }
  // Through the API, with directory queries the client declines.
  const declining = openCompiler({ cwd: fixture, tsserverPath: launcher,
    fs: { readFile: () => undefined, fileExists: () => undefined } });
  if (process.platform === "linux")
    assert.equal(declining.updateSnapshot({ openProjects: [project] }).getProject(project), undefined,
      "a query the client declines finds nothing");
  else assert.throws(() => declining.updateSnapshot({ openProjects: [project] }), "a query the client declines kills the compiler");

}

process.stdout.write(process.argv[2] === "--node-only"
  ? "observed stages: Node resolution, retirement, compiler identity\n"
  : "observed stages: replay, invalidation, forged entries, confinement\n");
