// The execution adapter of process stages and the node side's code identity
// (STAGE-STORE.md, "Keys"). It describes an invocation
// (the stage, its argument vector, environment, exit protocol, input digests
// and output roles, with the identities of its executable and of the Node
// runtime), runs it in a fresh directory holding its inputs under their role
// names, classifies its exit, and delivers its outputs to the caller's paths.
// It identifies code by content: the node side's keyed files, an executable
// with its linked libraries, the runner the executable runs under, the
// runtime. The replay policy and the store
// (`stages.mts`, `stage-store.mts`) choose between running an invocation
// here and returning an entry whose stored description is its own.
import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { closeSync, constants as fsConstants, existsSync, fstatSync, openSync, readdirSync, readFileSync, readSync, realpathSync, statSync, unlinkSync, writeFileSync, writeSync }
  from "node:fs";
import { createRequire } from "node:module";
import { arch, constants, platform, release } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { runDirectory } from "./run-directory.mts";
import type { Cpu } from "./stage-store.mts";

const here = import.meta.dirname;
const installed = import.meta.filename.endsWith(".mjs");

function installedNativeDirectory(): string {
  const bundled = resolve(here, "../native");
  if (existsSync(bundled)) return bundled;
  const name = `@cristianoc/tscert-${platform()}-${arch()}`;
  try {
    return dirname(createRequire(import.meta.url).resolve(`${name}/package.json`));
  } catch (error) {
    throw Error(`TScert requires ${name}. The preview supports Linux x64 and macOS arm64. Install with optional dependencies enabled.`, { cause: error });
  }
}

const nativeDirectory = installed ? installedNativeDirectory() : null;

/** The stages of the pipeline's entry point (STAGE-STORE.md). */
export type StageName = "parse" | "module" | "lower" | "interface-plan" | "module-interface" | "pass" | "unit" | "diagnostics";
export const stageNames: readonly StageName[] = ["parse", "module", "lower", "interface-plan", "module-interface", "pass",
  "unit", "diagnostics"];
export const isStageName = (value: unknown): value is StageName => stageNames.some((s) => s === value);

/** The repository's build of the audited program, the Lean verifier, at its
 * build location. */
export const verifierBuild: string = nativeDirectory === null ? resolve(here, "../lean/.lake/build/bin/verifier") : join(nativeDirectory, "verifier");
/** The verifier every production stage runs. */
export const verifier: string = verifierBuild;
/** The runner every process stage's program runs under
 * (`runner/stage-runner.c`, built by `make build-runner`), which reports the
 * CPU time of the stage's processes. */
export const runnerBuild: string = nativeDirectory === null ? resolve(here, "runner/_build/stage-runner") : join(nativeDirectory, "stage-runner");

/** A JSON value with object keys sorted, arrays in their order: the
 * canonical encoding keys are digests of. */
export type Canonical = null | boolean | number | string | readonly Canonical[] | { readonly [key: string]: Canonical };
const isCanonicalList = (value: Canonical): value is readonly Canonical[] => Array.isArray(value);
export function canonical(value: Canonical): string {
  if (value === null || typeof value !== "object") return JSON.stringify(value);
  if (isCanonicalList(value)) return `[${value.map(canonical).join(",")}]`;
  const record: { readonly [key: string]: Canonical } = value;
  return `{${Object.keys(record).sort().map((k) => `${JSON.stringify(k)}:${canonical(record[k])}`).join(",")}}`;
}
export const sha256 = (bytes: string | Buffer): string => createHash("sha256").update(bytes).digest("hex");

// ---------------------------------------------------------------------------
// Implementation identity

/** A file's digest, memoized within the process by its status (device,
 * inode, size, modification and change times): a file rewritten in place
 * changes its change time. */
const digests = new Map<string, { signature: string; digest: string }>();
/** The files an identity being held reads (`heldIdentity`), each with its
 * status when first read. */
let digestsRead: Map<string, string | null> | null = null;
/** Note that the identity being held read `path`, at `status`. */
function noteRead(path: string, status: string | null): void {
  if (digestsRead && !digestsRead.has(path)) digestsRead.set(path, status);
}
/** Bound the allocation for a native executable or library. The synchronous
 * reads finish consuming each block before the next file can reuse it. */
const digestBlock = Buffer.allocUnsafe(256 * 1024);
export function digestFile(path: string, size: bigint = statSync(path, { bigint: true }).size): string {
  if (size <= BigInt(digestBlock.length)) return sha256(readFileSync(path));
  const hash = createHash("sha256");
  const fd = openSync(path, "r");
  try {
    let count: number;
    while ((count = readSync(fd, digestBlock)) > 0) hash.update(digestBlock.subarray(0, count));
    return hash.digest("hex");
  } finally {
    closeSync(fd);
  }
}
function known(path: string): { signature: string; digest: string } {
  const s = statSync(path, { bigint: true });
  const signature = `${s.dev}:${s.ino}:${s.size}:${s.mtimeNs}:${s.ctimeNs}`;
  noteRead(path, signature);
  const held = digests.get(path);
  if (held?.signature === signature) return held;
  const fresh = { signature, digest: digestFile(path, s.size) };
  digests.set(path, fresh);
  return fresh;
}
const fileDigest = (path: string): string => known(path).digest;

const repository = resolve(here, "..");

/** The files of the node side no key covers (STAGE-STORE.md, "Keys"): each
 * chooses among entries whose stored manifest is the invocation's own,
 * publishes or records attempts, orchestrates stages over inputs their
 * manifests bind, or presents outcomes. */
export const unkeyed: readonly string[] = [
  "pipeline/stages.mts", "pipeline/stage-store.mts", "pipeline/module-interfaces.mts", "pipeline/unit-scheduler.mts", "pipeline/verify-source.mts", "pipeline/run-cases.mts",
  "pipeline/cases.mts",
  "pipeline/run-example.mts", "pipeline/fixture-links.mts", "tools/diagnostic.mts", "tools/diagnostic-view.mts",
  "tools/claim-text.mts", "tools/fact-text.mts", "tools/unchecked.mts", "tools/shadow-contracts.mts", "tools/strip-types.mts",
  "tools/compiler-processes.mts", "tools/child-output.mts",
];
/** The in-process stages' own modules, which no process stage executes. */
export const inProcessOnly: readonly string[] = [
  "pipeline/parse-stage.mts", "pipeline/in-process-execution.mts",
];

/** The digests, by sorted repository path, of the executable modules directly in
 * `directories` of `root` but `excluded`; or why they are not read. */
export function directoryIdentity(directories: readonly string[], excluded: readonly string[], root: string = repository):
    { identity: Canonical } | { unidentified: string } {
  try {
    const extension = installed ? ".mjs" : ".mts";
    const skip = new Set(excluded.map((path) => installed ? path.replace(/\.mts$/, ".mjs") : path));
    const files = directories.flatMap((d) => readdirSync(join(root, d), { withFileTypes: true })
      .filter((e) => e.name.endsWith(extension)).map((e) => {
        const path = `${d}/${e.name}`;
        if (!e.isFile()) throw Error(`${path} is no file`);
        return path;
      }))
      .filter((path) => !skip.has(path)).sort();
    return { identity: files.map((path) => [path, fileDigest(join(root, path))]) };
  } catch (error) {
    return { unidentified: `the node side's code is not read: ${error instanceof Error ? error.message : String(error)}` };
  }
}

/** A code identity captured when the process loads its modules, and whether
 * the file set or any content differs from disk now. */
export type LoadedCode = { identity: Canonical; changed: () => boolean };
function captureIdentity(directories: readonly string[], excluded: readonly string[]): LoadedCode | { unidentified: string } {
  const captured = directoryIdentity(directories, excluded);
  if ("unidentified" in captured) return captured;
  const encoded = canonical(captured.identity);
  return { identity: captured.identity, changed: (): boolean => {
    const now = directoryIdentity(directories, excluded);
    return !("identity" in now) || canonical(now.identity) !== encoded;
  } };
}

/** A process stage's code: the executable modules directly in `pipeline/` but the
 * unkeyed ones and the in-process stages' own. */
export const processCode: LoadedCode | { unidentified: string } =
  captureIdentity(["pipeline"], [...unkeyed, ...inProcessOnly]);
/** An in-process stage's code: the executable modules directly in `pipeline/` and
 * `tools/` but the unkeyed ones. */
export const inProcessCode: LoadedCode | { unidentified: string } = captureIdentity(["pipeline", "tools"], unkeyed);
/** Why a captured code identity gives no key now, or null. */
export const codeFailure = (code: LoadedCode | { unidentified: string }): string | null =>
  "unidentified" in code ? code.unidentified : code.changed() ? "loaded node-side modules differ from disk" : null;

/** The operating system's build, which identifies the files of its sealed
 * system volume on macOS; null elsewhere. */
let systemBuild: string | null | undefined;
export function osBuild(): string | null {
  if (systemBuild !== undefined) return systemBuild;
  systemBuild = null;
  if (platform() === "darwin") {
    const plist = readFileSync("/System/Library/CoreServices/SystemVersion.plist", "utf8");
    const at = /<key>ProductBuildVersion<\/key>\s*<string>([^<]+)<\/string>/.exec(plist);
    systemBuild = at?.[1] ?? null;
  }
  return systemBuild;
}
/** What identifies the system files a confined compiler can read: on macOS
 * the build of the sealed system volume it may read; on Linux, where its
 * sandbox shows it no system file but `/dev` and `/proc`, the kernel's
 * release; null elsewhere. */
export function systemIdentity(): string | null {
  if (platform() === "darwin") return osBuild();
  if (platform() === "linux") return `linux ${release()}`;
  return null;
}
/** The directories of macOS's sealed system volume. */
const systemPrefixes = ["/usr/lib/", "/System/", "/bin/", "/usr/bin/"];
const onSystemVolume = (path: string): boolean => systemPrefixes.some((s) => path.startsWith(s));

/** The dynamic libraries an executable links, transitively: each outside
 * the system volume by its digest, each on it by the system's build; or why
 * they are not identified. A file's libraries are the names its Mach-O load
 * commands state (`loadCommands`). */
export function linkedLibraries(executable: string): Canonical | string {
  if (platform() === "linux") return loaderLibraries(executable);
  const build = osBuild();
  if (platform() !== "darwin" || build === null) return "dynamic libraries are identified on macOS and Linux only";
  const identified: Canonical[] = [];
  const seen = new Set<string>();
  // Each file to read: the executable as named, then each library by its
  // real path; each with its digest.
  for (let work = [{ path: executable, digest: fileDigest(realpathSync(executable)) }], item = work.shift();
      item !== undefined; item = work.shift()) {
    const next = item.path;
    const commands = loadCommands(next, item.digest);
    if (typeof commands === "string") return `${next}: ${commands}`;
    // A name relative to the loader or its run paths is resolved as dyld
    // resolves it: `@loader_path` by the loading file's directory,
    // `@executable_path` by the executable's, `@rpath` by the first run
    // path of the loader or the executable naming an existing file.
    const paths: string[] = [];
    for (const p of commands.libraries) {
      const resolved = p.startsWith("@") ? resolveLoaderName(p, next, executable, commands.runPaths) : p;
      if (resolved === null) return `a library dyld's rules do not resolve here: ${p} (from ${next})`;
      paths.push(resolved);
    }
    for (const p of paths) {
      if (seen.has(p)) continue;
      seen.add(p);
      noteRead(p, statusOf(p));
      if (onSystemVolume(p)) identified.push([p, `system ${build}`]);
      else {
        const real = realpathSync(p);
        const digest = fileDigest(real);
        identified.push([p, digest]);
        work.push({ path: real, digest });
      }
    }
  }
  return identified;
}

/** The libraries an ELF executable loads on Linux, each by its digest: the
 * program interpreter its `PT_INTERP` header names, and every library that
 * interpreter lists for it (`--list`, the resolution `ldd` reports: run
 * paths, the loader's cache and its default directories), in an environment
 * with no variable, the one a keyed stage's program runs in as far as `LD_`
 * variables go (`executableIdentity` refuses them); an executable with no
 * interpreter loads none. Or why they are not identified: a preload list
 * (`/etc/ld.so.preload`), which every program loads, or a library the
 * interpreter does not find. Memoized by the executable's digest. */
const loaderLibrariesOf = new Map<string, Canonical | string>();
function loaderLibraries(executable: string): Canonical | string {
  try {
    statSync("/etc/ld.so.preload");
    return "/etc/ld.so.preload names libraries every program loads";
  } catch {
    // No preload list.
  }
  let real: string;
  try {
    real = realpathSync(executable);
  } catch {
    return `${executable} does not resolve`;
  }
  const digest = fileDigest(real);
  const held = loaderLibrariesOf.get(digest);
  if (held !== undefined) return held;
  const interpreter = programInterpreter(real);
  let found: Canonical | string;
  if (interpreter === null) found = [];
  else if (interpreter.startsWith("its ")) found = `${executable}: ${interpreter}`;
  else {
    const listed = spawnSync(interpreter, ["--list", real], { encoding: "utf8", env: {} });
    if (listed.status !== 0) found = `${interpreter} --list ${executable} fails: ${(listed.stderr || listed.stdout).trim().slice(0, 200)}`;
    else {
      const identified: Canonical[] = [[interpreter, fileDigest(realpathSync(interpreter))]];
      found = identified;
      for (const line of listed.stdout.split("\n")) {
        const at = /^\s*(?:(\S+) => )?(\S+) \(0x[0-9a-f]+\)\s*$/.exec(line);
        if (/=> not found/.test(line)) { found = `${executable}: the loader finds no ${line.trim().split(" ")[0]}`; break; }
        // The kernel's virtual library has no file.
        if (at === null || !(at[2] ?? "").startsWith("/")) continue;
        const path = at[2] ?? "";
        if (path === interpreter || identified.some((i) => Array.isArray(i) && i[0] === path)) continue;
        identified.push([path, fileDigest(realpathSync(path))]);
      }
    }
  }
  if (fileDigest(real) === digest) loaderLibrariesOf.set(digest, found);
  return found;
}

/** The program interpreter an ELF file's `PT_INTERP` header names, null for
 * one without, or why it is not read (a string starting "its "). */
function programInterpreter(file: string): string | null {
  const descriptor = openSync(file, "r");
  try {
    const bytes = (offset: number, length: number): Buffer => {
      const buffer = Buffer.alloc(length);
      const read = readSync(descriptor, buffer, 0, length, offset);
      if (read !== length) throw Error(`the file ends at ${offset + read} before ${offset + length}`);
      return buffer;
    };
    const ident = bytes(0, 16);
    if (ident.readUInt32BE(0) !== 0x7f454c46) return "its ELF header is missing";
    const wide = ident[4] === 2;
    if (ident[5] !== 1) return "its ELF data is not little-endian";
    const header = bytes(0, wide ? 64 : 52);
    const phoff = wide ? Number(header.readBigUInt64LE(32)) : header.readUInt32LE(28);
    const phentsize = header.readUInt16LE(wide ? 54 : 42), phnum = header.readUInt16LE(wide ? 56 : 44);
    for (let i = 0; i < phnum; i++) {
      const entry = bytes(phoff + i * phentsize, phentsize);
      if (entry.readUInt32LE(0) !== 3) continue; // PT_INTERP
      const offset = wide ? Number(entry.readBigUInt64LE(8)) : entry.readUInt32LE(4);
      const size = wide ? Number(entry.readBigUInt64LE(32)) : entry.readUInt32LE(16);
      const name = bytes(offset, size);
      const nul = name.indexOf(0);
      return name.toString("utf8", 0, nul < 0 ? size : nul);
    }
    return null;
  } catch (error) {
    return `its program headers are not read: ${error instanceof Error ? error.message : String(error)}`;
  } finally {
    closeSync(descriptor);
  }
}

/** The load commands of a Mach-O file that name libraries (its own install
 * name and every library it loads: required, weak, re-exported, lazy,
 * upward) and its run paths, in their order; or why the file is no Mach-O
 * file read here: one holding a command that names a library or changes
 * dyld's search otherwise (`LC_LAZY_LOAD_DYLIB_INFO`,
 * `LC_DYLD_ENVIRONMENT`), or a universal file whose architectures (those
 * its table counts, and an arm64 one described right after a 32-bit table)
 * differ in their libraries or run paths. Memoized by the file's digest
 * (`digest`), where the bytes read are the ones it names. */
type LoadCommands = { libraries: readonly string[]; runPaths: readonly string[] };
const loadCommandsOf = new Map<string, LoadCommands | string>();
const dylibCommands: ReadonlySet<number> = new Set([0xc, 0xd, 0x80000018, 0x8000001f, 0x20, 0x80000023]);
const runPathCommand = 0x8000001c;
const unreadCommands: ReadonlyMap<number, string> = new Map([[0x27, "LC_DYLD_ENVIRONMENT"], [0x3a, "LC_LAZY_LOAD_DYLIB_INFO"]]);
function loadCommands(file: string, digest: string): LoadCommands | string {
  const held = loadCommandsOf.get(digest);
  if (held !== undefined) return held;
  let found: LoadCommands | string;
  const descriptor = openSync(file, "r");
  try {
    const bytes = (offset: number, length: number): Buffer => {
      const buffer = Buffer.alloc(length);
      const read = readSync(descriptor, buffer, 0, length, offset);
      if (read !== length) throw Error(`the file ends at ${offset + read} before ${offset + length}`);
      return buffer;
    };
    // One architecture's image at `base`: a 32- or 64-bit little-endian header.
    const image = (base: number): LoadCommands => {
      const libraries: string[] = [], runPaths: string[] = [];
      const header = bytes(base, 28);
      const magic = header.readUInt32LE(0);
      if (magic !== 0xfeedface && magic !== 0xfeedfacf) throw Error(`no little-endian Mach-O header at ${base}`);
      const count = header.readUInt32LE(16), size = header.readUInt32LE(20);
      const commands = bytes(base + (magic === 0xfeedfacf ? 32 : 28), size);
      const name = (start: number, end: number): string => {
        const offset = commands.readUInt32LE(start + 8);
        if (offset < 12 || start + offset >= end) throw Error("a load command's name lies outside it");
        const nul = commands.indexOf(0, start + offset);
        return commands.toString("utf8", start + offset, nul < 0 || nul > end ? end : nul);
      };
      for (let i = 0, start = 0; i < count; i++) {
        if (start + 8 > size) throw Error("the load commands end early");
        const command = commands.readUInt32LE(start), length = commands.readUInt32LE(start + 4);
        if (length < 8 || start + length > size) throw Error("a load command's size is out of range");
        const unread = unreadCommands.get(command);
        if (unread !== undefined) throw Error(`it holds ${unread}`);
        if (dylibCommands.has(command)) libraries.push(name(start, start + length));
        if (command === runPathCommand) runPaths.push(name(start, start + length));
        start += length;
      }
      return { libraries, runPaths };
    };
    const magic = bytes(0, 4).readUInt32BE(0);
    if (magic === 0xcafebabe || magic === 0xcafebabf) {
      // A universal file: big-endian architecture entries, 32- or 64-bit offsets.
      const wide = magic === 0xcafebabf, width = wide ? 32 : 20;
      const count = bytes(4, 4).readUInt32BE(0);
      // dyld also loads an arm64 slice a 32-bit table describes right after
      // its last entry, outside its count.
      const entries = bytes(8, (count + (wide ? 0 : 1)) * width);
      const hidden = !wide && entries.readUInt32BE(count * width) === 0x0100000c ? 1 : 0;
      const slices = Array.from({ length: count + hidden }, (_, i) =>
        image(wide ? Number(entries.readBigUInt64BE(i * width + 8)) : entries.readUInt32BE(i * width + 8)));
      // dyld loads one architecture; the others must agree with it.
      const first = slices[0];
      if (first === undefined) throw Error("a universal file without architectures");
      const named = (c: LoadCommands): string => JSON.stringify([c.libraries, c.runPaths]);
      if (slices.some((c) => named(c) !== named(first))) throw Error("its architectures differ in their libraries or run paths");
      found = first;
    } else found = image(0);
  } catch (error) {
    found = `its load commands are not read: ${error instanceof Error ? error.message : String(error)}`;
  } finally {
    closeSync(descriptor);
  }
  if (fileDigest(file) === digest) loadCommandsOf.set(digest, found);
  return found;
}

/** A library name relative to its loader, resolved, or null. */
function resolveLoaderName(name: string, loader: string, executable: string, loaderRunPaths: readonly string[]):
    string | null {
  const expand = (path: string): string => path.replace(/^@loader_path/, dirname(loader))
    .replace(/^@executable_path/, dirname(executable));
  const exists = (path: string): boolean => {
    try {
      statSync(path);
      return true;
    } catch {
      return false;
    }
  };
  if (name.startsWith("@loader_path/") || name.startsWith("@executable_path/")) {
    const path = resolve(expand(name));
    return exists(path) ? path : null;
  }
  if (!name.startsWith("@rpath/")) return null;
  const rest = name.slice("@rpath/".length);
  let executableRunPaths: readonly string[] = [];
  if (loader !== executable) {
    const commands = loadCommands(executable, fileDigest(executable));
    if (typeof commands === "string") return null;
    executableRunPaths = commands.runPaths;
  }
  for (const base of [...loaderRunPaths, ...executableRunPaths]) {
    const path = resolve(expand(base), rest);
    if (exists(path)) return path;
  }
  return null;
}

/** The mutation verifiers this process runs, by real path: builds of the
 * verifier with test-only mutations (`tests/single-pass-mutations.mts`), audited as
 * the verifier is. */
const mutationBuilds = new Set<string>();
/** Treat `executable`, a mutation verifier built from the repository's
 * verifier build, as an audited program: its I/O is the verifier's, and the
 * variable `TSCERT_TEST_MUTATIONS`, which its invocation's environment fixes. */
export function auditMutationVerifier(executable: string): void {
  mutationBuilds.add(realpathSync(executable));
}

/** The programs whose I/O is audited, beside the repository's builds: a
 * test's stand-ins, each with the files it reads or runs. */
const auditedForTests = new Map<string, readonly string[]>();
/** Treat `program` as audited, its only dependencies itself, its
 * interpreter and `dependencies`: for the store's tests, whose stand-in
 * stages are shell scripts. */
export function auditForTests(program: string, dependencies: readonly string[]): void {
  auditedForTests.set(realpathSync(program), dependencies);
}

/** A file's status, as the digests' memo reads it (`known`), or null where
 * it names nothing. */
function statusOf(path: string): string | null {
  try {
    const s = statSync(path, { bigint: true });
    return `${s.dev}:${s.ino}:${s.size}:${s.mtimeNs}:${s.ctimeNs}`;
  } catch {
    return null;
  }
}
/** Identities computed once and kept while the status of every file they
 * were computed from is unchanged: the paths named, each file a digest was
 * taken of while computing it, and those files' real paths. Each file's
 * status is the one observed before it was read, and the identity is kept
 * only where every status is still the same after the computation: a file
 * that changed during it has the identity computed again, so a kept
 * identity is the one computing it again gives. A file rewritten in place
 * changes its change time, and a path re-pointed changes the file it names.
 * Files changing during every one of three computations leave the program
 * unidentified. */
const heldIdentities = new Map<string, { files: [string, string | null][]; value: { identity: Canonical } | { unidentified: string } }>();
/** An in-process test barrier after an identity is computed and before its
 * files' statuses are compared again. */
let identifiedForTests: (() => void) | null = null;
export function pauseIdentificationForTests(hook: (() => void) | null): void {
  identifiedForTests = hook;
}
function heldIdentity(key: string, named: readonly string[],
    compute: () => { identity: Canonical } | { unidentified: string }): { identity: Canonical } | { unidentified: string } {
  const held = heldIdentities.get(key);
  if (held && held.files.every(([path, status]) => statusOf(path) === status)) return held.value;
  heldIdentities.delete(key);
  for (let attempt = 0; attempt < 3; attempt++) {
    const outer = digestsRead;
    const read = new Map<string, string | null>(named.map((path) => [path, statusOf(path)]));
    digestsRead = read;
    let value: { identity: Canonical } | { unidentified: string };
    try {
      value = compute();
    } finally {
      digestsRead = outer;
      if (outer) for (const [path, status] of read) if (!outer.has(path)) outer.set(path, status);
    }
    identifiedForTests?.();
    const files = [...read];
    if (files.every(([path, status]) => statusOf(path) === status)) {
      heldIdentities.set(key, { files, value });
      return value;
    }
  }
  return { unidentified: "the files identifying it changed while it was identified" };
}
/** The identity of an audited program's executable: its digest, its linked
 * libraries and the platform it runs on; or why it has none. Only the
 * repository's build of the verifier and its mutation builds are audited: their
 * I/O is the files their arguments name, standard output and standard error;
 * they start no process, do not read their working directory's path, and
 * read no environment variable the invocation does not fix (the Lean
 * runtime's are unset). Any other program (a test's stand-in,
 * a stand-in for an injected failure) has dependencies that are not
 * identified. A mutation verifier (`auditMutationVerifier`) is audited as
 * the verifier is, beside the one variable that selects its mutations. */
function executableIdentity(program: string, environment: Readonly<Record<string, string>>):
    { identity: Canonical } | { unidentified: string } {
  return heldIdentity(`program ${program} ${canonical(environment)}`, [program],
    () => computedExecutableIdentity(program, environment));
}
function computedExecutableIdentity(program: string, environment: Readonly<Record<string, string>>):
    { identity: Canonical } | { unidentified: string } {
  if (Object.keys(environment).some((name) => name.startsWith("DYLD_")))
    return { unidentified: "child DYLD_ environment variables have unidentified code dependencies" };
  if (Object.keys(environment).some((name) => name.startsWith("LD_")))
    return { unidentified: "child LD_ environment variables have unidentified code dependencies" };
  let real: string;
  try {
    real = realpathSync(program);
  } catch {
    return { unidentified: `${program} does not resolve` };
  }
  const builds = mutationBuilds.has(real) || [verifierBuild].some((b) => {
    try {
      return realpathSync(b) === real;
    } catch {
      return false;
    }
  });
  const declared = auditedForTests.get(real);
  if (!builds && declared === undefined)
    return { unidentified: `${basename(program)} is not the repository's build of an audited program` };
  const files: Canonical[] = [];
  if (declared !== undefined) {
    // A script: itself, its interpreter and what it declares.
    const interpreter = /^#!(\S+)/.exec(readFileSync(real, "utf8"))?.[1];
    for (const dependency of [...(interpreter ? [interpreter] : []), ...declared]) {
      if (onSystemVolume(dependency) && osBuild() !== null) files.push([dependency, `system ${osBuild()}`]);
      else files.push([dependency, fileDigest(realpathSync(dependency))]);
    }
    return { identity: { executable: fileDigest(real), files, platform: platform(), arch: arch() } };
  }
  const linked = linkedLibraries(real);
  if (typeof linked === "string") return { unidentified: linked };
  return { identity: { executable: fileDigest(real), libraries: linked, platform: platform(), arch: arch() } };
}

/** The runner's identity: its executable and linked libraries by content,
 * and the platform; or why it has none. */
function runnerIdentity(): { identity: Canonical } | { unidentified: string } {
  return heldIdentity("runner", [runnerBuild], computedRunnerIdentity);
}
function computedRunnerIdentity(): { identity: Canonical } | { unidentified: string } {
  let real: string;
  try {
    real = realpathSync(runnerBuild);
  } catch {
    return { unidentified: "the stage runner is not built (make build-runner)" };
  }
  const linked = linkedLibraries(real);
  if (typeof linked === "string") return { unidentified: `the stage runner: ${linked}` };
  return { identity: { executable: fileDigest(real), libraries: linked, platform: platform(), arch: arch() } };
}

/** The Node runtime the adapters run on: its executable and linked
 * libraries by content, its options (`execArgv`, `NODE_OPTIONS`); or why it
 * is not identified. */
function diskNodeIdentity(): { identity: Canonical } | { unidentified: string } {
  if (Object.keys(process.env).some((name) => name.startsWith("DYLD_")))
    return { unidentified: "Node DYLD_ environment variables have unidentified code dependencies" };
  if (Object.keys(process.env).some((name) => name.startsWith("LD_")))
    return { unidentified: "Node LD_ environment variables have unidentified code dependencies" };
  const options = [...process.execArgv, process.env["NODE_OPTIONS"] ?? ""].join(" ");
  if (/(?:^|[\s"'])(?:--(?:import|require|loader|experimental[-_]loader)(?:[=\s"']|$)|-r)/.test(options))
    return { unidentified: "Node import, require or loader options have unidentified code dependencies" };
  const real = realpathSync(process.execPath);
  const linked = linkedLibraries(real);
  if (typeof linked === "string") return { unidentified: `Node: ${linked}` };
  return { identity: { executable: fileDigest(real), libraries: linked, options: [...process.execArgv],
    nodeOptions: process.env["NODE_OPTIONS"] ?? null, platform: platform(), arch: arch() } };
}

/** The runtime identity captured with the adapter's loaded code. */
const loadedRuntime = diskNodeIdentity();
export function nodeIdentity(): { identity: Canonical } | { unidentified: string } {
  if ("unidentified" in loadedRuntime) return loadedRuntime;
  try {
    if (canonical(heldIdentity("node", [process.execPath], diskNodeIdentity)) === canonical(loadedRuntime))
      return loadedRuntime;
  } catch {
    // A missing or unreadable runtime dependency cannot authorize replay.
  }
  return { unidentified: "loaded Node runtime differs from disk" };
}

// ---------------------------------------------------------------------------
// Process stages

/** One argument of a process stage: literal text, an input file bound by
 * content under the name of its role, an output file the stage writes
 * under the name of its role and the caller receives at `path`, or an output
 * file the stage writes under the name of its role in its directory without
 * its command line naming it, kept with its result and delivered nowhere
 * (`written`: the work table of a profiled verifier stage). */
export type Argument = { text: string } | { input: string; path: string } | { output: string; path: string } |
  { written: string };

/** A stage's exit protocol: success is status 0; a refusal is `status` with
 * a record whose first line starts with `prefix` and whose last line is
 * `end of refusal`. Anything else is an operational failure. */
export type Protocol = { refusal: { status: number; prefix: string } | null };

/** The line that ends a refusal record. */
export const refusalEnd = "end of refusal";

export type ProcessCall = {
  stage: StageName;
  program: string;
  arguments: readonly Argument[];
  /** The child's whole environment. */
  environment: Readonly<Record<string, string>>;
  protocol: Protocol;
};

/** How long the runner lets a program run past SIGTERM before killing its
 * group (`GRACE_MS` of `runner/stage-runner.c`), and how long past that the
 * runner itself is killed, when its watchdog kills the stage's group. */
const graceMs = 250, runnerBackstopMs = 2_000;
/** The memory a process stage's program may use, its physical footprint
 * as the runner reads it: `TSCERT_STAGE_MEMORY` gibibytes, 8 by default. A
 * program over it is stopped as at its time limit, and the stage fails as
 * a tool failure, published nowhere. */
export const memoryLimitBytes: number = (() => {
  const given = process.env["TSCERT_STAGE_MEMORY"];
  const gib = given === undefined ? 8 : Number(given);
  if (!Number.isFinite(gib) || gib <= 0) throw Error(`TSCERT_STAGE_MEMORY is no positive number of gibibytes: ${given}`);
  return Math.round(gib * 2 ** 30);
})();
/** What, beside the limit, decides whether a process stage times out. */
export const resourcePolicy: string = canonical({ output: "files", killSignal: "SIGTERM", graceMs, kill: "process group",
  spawn: "spawnSync" });
export const text = (bytes: Buffer): string => new TextDecoder("utf-8").decode(bytes);

/** Whether a stage's exit is a finished result under its protocol. */
export function finishedExit(protocol: Protocol, status: number | null, stdout: string, stderr: string): boolean {
  if (status === 0) return true;
  const detail = stderr.trim() || stdout.trim();
  const lines = detail.split("\n");
  return protocol.refusal !== null && status === protocol.refusal.status &&
    detail.startsWith(protocol.refusal.prefix) && lines.at(-1) === refusalEnd;
}

/** A file's bytes, or null where its path names nothing. */
export function readOrAbsent(path: string): Buffer | null {
  try {
    return readFileSync(path);
  } catch (error) {
    if (error instanceof Error && "code" in error && (error.code === "ENOENT" || error.code === "ENOTDIR")) return null;
    throw error;
  }
}

/** The verifier's refusal. */
export const verifierProtocol: Protocol = { refusal: { status: 1, prefix: "reject: " } };

/** The directory of a profiled request (docs/drafts/on-demand-processing.md,
 * "Accounting"): `TSCERT_PROFILE` in the request's environment, inherited by
 * every process of the request; null where it is unset. Every stage attempt
 * of the request is appended to its `invocations.jsonl`, and each verifier
 * stage's work table, executed or replayed, is kept there by attempt
 * (`profileAttempt`, stages.mts). */
export function profileDirectory(): string | null {
  const named = process.env["TSCERT_PROFILE"];
  return named ? resolve(named) : null;
}
/** The output role of a profiled verifier stage's work table. */
export const workRole = "work.jsonl";

/** A verifier invocation, its command line read by its modes:
 * `[--subtype-rounds n] --module-interface-plan <fragment> <selection>`,
 * `… --module-interface <request>`,
 * `… --verify-interface-stage <mode> <fragment> <interfaces> <file-key> <depth> <names>`,
 * `… --file-worker <mode> <fragment> <interfaces> <file-key> <depth> <names>` (a worker stage, `startProcess`),
 * `… --lower-control-flow <fragment>`. */
export function verifierCall(program: string, args: readonly string[],
    environment: Readonly<Record<string, string>> = {}): ProcessCall {
  const budget = args[0] === "--subtype-rounds" ? args.slice(0, 2).map((t) => ({ text: t })) : [];
  const afterBudget = args.slice(budget.length);
  const controls = afterBudget[0] === "--force-proposals" ? afterBudget.slice(0, 2).map(text => ({ text })) : [];
  const [mode, ...rest] = afterBudget.slice(controls.length);
  // A profiled request (`TSCERT_PROFILE`, `profileDirectory`): the verifier
  // records its work table (`TSCERT_PROFILE` in its environment, so in the
  // stage's key) and writes it as the output `work.jsonl`.
  const profiled = profileDirectory() !== null;
  // A shadowed request (`TSCERT_GROUP_SHADOW`): the worker also checks each
  // group on the whole file and compares (docs/drafts/function-replay.md),
  // the setting in the stage's key.
  const shadow = process.env["TSCERT_GROUP_SHADOW"];
  const settings = { ...environment, ...(profiled ? { TSCERT_PROFILE: "1" } : {}), ...(shadow ? { TSCERT_GROUP_SHADOW: shadow } : {}) };
  const call = (stage: StageName, list: Argument[]): ProcessCall =>
    ({ stage, program, arguments: [...budget, ...controls, { text: mode }, ...list, ...(profiled ? [{ written: workRole }] : [])],
      environment: settings, protocol: verifierProtocol });
  if (mode === "--module-interface-plan" && rest.length === 2)
    return call("interface-plan", [{ input: "fragment.json", path: rest[0] }, { input: "selection.json", path: rest[1] }]);
  if (mode === "--module-interface" && rest.length === 1)
    return { ...call("module-interface", [{ input: "request.json", path: rest[0] }]), protocol: { refusal: null } };
  if ((mode === "--verify-interface-stage" || mode === "--file-worker") && rest.length === 6)
    return call("pass", [{ text: rest[0] }, { input: "fragment.json", path: rest[1] },
      { input: "interfaces.json", path: rest[2] }, ...rest.slice(3).map((text) => ({ text }))]);
  if (mode === "--lower-control-flow" && rest.length === 1)
    return call("lower", [{ input: "fragment.json", path: rest[0] }]);
  throw Error(`not a verifier stage: ${args.join(" ")}`);
}

/** A process invocation as bound: the program as the caller's working
 * directory names it, its argument vector, environment and exit protocol,
 * its input files by role, its outputs, its input description (whose
 * canonical text a key is the digest of), and why it is not
 * replay-eligible, or null. */
export type BoundProcess = {
  program: string;
  argv: readonly string[];
  environment: Readonly<Record<string, string>>;
  protocol: Protocol;
  inputFiles: readonly (readonly [string, Buffer])[];
  outputs: readonly { role: string; path: string | null }[];
  manifest: Canonical;
  sliceImplementation: Canonical;
  input: string;
  ineligible: string | null;
};

/** Bind a process call: each input file read by content under its role's
 * name, each output at its role's name or, at an input's path, at that
 * input's; its description names the stage, this adapter's code, the
 * runtime, the executable, the runner, the argument vector, the environment, the exit
 * protocol, the input digests and the output roles. */
export function bindProcess(call: ProcessCall): BoundProcess {
  const program = resolve(call.program);
  const argv: string[] = [];
  const inputs: Canonical[] = [];
  const inputFiles: [string, Buffer][] = [];
  const outputs: { role: string; path: string | null }[] = [];
  const roles = new Set<string>();
  const inputRoles = new Map<string, string>();
  for (const a of call.arguments) if ("input" in a) inputRoles.set(resolve(a.path), a.input);
  for (const a of call.arguments) {
    if ("text" in a) {
      argv.push(a.text);
      continue;
    }
    if ("written" in a) {
      if (roles.has(a.written) || a.written !== basename(a.written))
        throw Error(`stage ${call.stage}: role ${a.written} is not one file name`);
      roles.add(a.written);
      outputs.push({ role: a.written, path: null });
      continue;
    }
    const role = "input" in a ? a.input : a.output;
    if (roles.has(role) || role !== basename(role)) throw Error(`stage ${call.stage}: role ${role} is not one file name`);
    roles.add(role);
    if ("output" in a) {
      // An output at an input's path names that input, as the caller's
      // arguments do: the program sees the alias, and a refusal leaves the
      // caller's input intact.
      const alias = inputRoles.get(resolve(a.path));
      argv.push(alias ?? role);
      if (alias === undefined) outputs.push({ role, path: a.path });
      continue;
    }
    argv.push(role);
    const bytes = readOrAbsent(a.path);
    if (bytes !== null) inputFiles.push([role, bytes]);
    inputs.push([role, bytes === null ? null : sha256(bytes)]);
  }
  const implementation = executableIdentity(program, call.environment);
  const runner = runnerIdentity();
  const runtime = nodeIdentity();
  const manifest: Canonical = {
    stage: call.stage,
    code: "identity" in processCode ? processCode.identity : null,
    runtime: "identity" in runtime ? runtime.identity : null,
    implementation: "identity" in implementation ? implementation.identity : null,
    runner: "identity" in runner ? runner.identity : null,
    argv,
    environment: call.environment,
    protocol: call.protocol.refusal === null ? null
      : { status: call.protocol.refusal.status, prefix: call.protocol.refusal.prefix },
    inputs,
    outputs: outputs.map((o) => o.role),
  };
  const ineligible = codeFailure(processCode)
    ?? ("unidentified" in implementation ? implementation.unidentified
      : "unidentified" in runner ? runner.unidentified
      : "unidentified" in runtime ? runtime.unidentified : null);
  return { program, argv, environment: call.environment, protocol: call.protocol, inputFiles, outputs, manifest,
    sliceImplementation: { code: manifest.code, runtime: manifest.runtime, executable: manifest.implementation,
      runner: manifest.runner, environment: manifest.environment }, input: canonical(manifest), ineligible };
}

/** A fresh directory for a process stage of `stage` to run in. */
export const executionDirectory = (stage: StageName): string => runDirectory(`stage-${stage}-`);

/** How a run ended: a finished result, the expiry of its own limit, or an
 * operational failure (a signal, an exit outside its protocol, a spawn
 * failure). */
export type Ran = "executed" | "timed-out" | "failed";

/** A process stage's run: how it ended, its exit, its output bytes and
 * text, and the output files it wrote, by role. */
export type ProcessRun = {
  ran: Ran;
  status: number | null;
  signal: NodeJS.Signals | null;
  error: Error | undefined;
  stdoutBytes: Buffer;
  stderrBytes: Buffer;
  stdout: string;
  stderr: string;
  produced: [string, Buffer][];
  /** The CPU time of the stage's processes, up to their end or their kill. */
  cpu: Cpu;
};

/** The runner's report (`runner/stage-runner.c`): the errno of a program
 * that did not execute, a failure of the runner's own, whether the time
 * limit expired, the memory read where the memory limit was exceeded, and
 * the CPU time and peak memory of the stage's processes. */
function readReport(report: string):
    { execErrno: number | null; runnerFailure: string | null; expired: boolean; exceeded: number | null; cpu: Cpu;
      exit: number | null; signal: NodeJS.Signals | null } {
  const exec = /^exec (\d+)$/m.exec(report);
  const failed = /^runner (\S+) (\d+)$/m.exec(report);
  const used = /^cpu (\d+) (\d+) (\d+)$/m.exec(report);
  const memory = /^memory (\d+)$/m.exec(report);
  const exited = /^exit (\d+)$/m.exec(report), signalled = /^signal (\d+)$/m.exec(report);
  return { exit: exited ? Number(exited[1]) : null, signal: signalled ? signalNames.get(Number(signalled[1])) ?? null : null,
    execErrno: exec ? Number(exec[1]) : null,
    runnerFailure: failed ? `${failed[1]} ${errnoNames.get(Number(failed[2])) ?? failed[2]}` : null,
    expired: /^deadline$/m.test(report),
    exceeded: memory ? Number(memory[1]) : null,
    cpu: used ? { userMs: Number(used[1]) / 1000, systemMs: Number(used[2]) / 1000, peakBytes: Number(used[3]),
      covers: "the stage's program and the descendants it waited for" }
      : { unavailable: "the stage runner reported no CPU time" } };
}
/** An open file's whole contents. */
function readDescriptor(fd: number): Buffer {
  const bytes = Buffer.alloc(fstatSync(fd).size);
  let read = 0;
  for (let n = 1; n > 0 && read < bytes.length; read += n) n = readSync(fd, bytes, read, bytes.length - read, read);
  return bytes.subarray(0, read);
}
const errnoNames = new Map(Object.entries(constants.errno).map(([name, n]) => [n, name]));
const signalNames = new Map<number, NodeJS.Signals>(Object.entries(constants.signals)
  .flatMap(([name, n]): [number, NodeJS.Signals][] => isSignal(name) ? [[n, name]] : []));
function isSignal(name: string): name is NodeJS.Signals {
  return name in constants.signals;
}
/** Run a bound process stage in `directory`, a fresh empty directory: its
 * inputs written there under their roles' names, the program run there with
 * the argument vector and the call's environment under the runner, which
 * signals its process group at `limitMs`, or once the program's memory
 * exceeds `memoryLimitBytes`, and kills it `graceMs` later, its
 * exit classified by its protocol; its outputs delivered to
 * the caller's paths. The program's standard output and standard error, and
 * the runner's report, go to files unlinked before the program starts, so a
 * stream's size is bounded by the file system alone; the report is the
 * runner's descriptor 3, which the program does not inherit. */
export function executeProcess(bound: BoundProcess, directory: string, limitMs: number): ProcessRun {
  for (const [role, bytes] of bound.inputFiles) writeFileSync(join(directory, role), bytes);
  const files: number[] = [];
  let p: ReturnType<typeof spawnSync>, stdoutBytes: Buffer, stderrBytes: Buffer, report: string;
  try {
    for (const name of ["stdout", "stderr", "report"]) {
      const path = `${directory}.${name}`;
      files.push(openSync(path, "w+"));
      unlinkSync(path);
    }
    const [stdoutFile, stderrFile, reportFile] = files;
    p = spawnSync(runnerBuild, [String(limitMs), String(memoryLimitBytes), bound.program, ...bound.argv], {
      cwd: directory,
      env: { ...bound.environment },
      timeout: limitMs + graceMs + runnerBackstopMs,
      killSignal: "SIGKILL",
      stdio: ["pipe", stdoutFile, stderrFile, reportFile],
    });
    stdoutBytes = readDescriptor(stdoutFile);
    stderrBytes = readDescriptor(stderrFile);
    report = readDescriptor(reportFile).toString("utf8");
  } finally {
    for (const fd of files) closeSync(fd);
  }
  if (p.error && "code" in p.error && p.error.code === "ENOENT" && p.error.message.includes(runnerBuild))
    throw Error("the stage runner is not built (make build-runner)");
  const { execErrno, runnerFailure, expired, exceeded, cpu } = readReport(report);
  const gib = (bytes: number): string =>
    bytes >= 2 ** 30 ? `${(bytes / 2 ** 30).toFixed(1)} GiB` : `${Math.round(bytes / 2 ** 20)} MiB`;
  // A program that did not execute fails as a spawn failure does; a failure
  // of the runner's own fails the run.
  const error = p.error ?? (execErrno !== null
    ? Object.assign(Error(`spawnSync ${bound.program} ${errnoNames.get(execErrno) ?? execErrno}`),
      { code: errnoNames.get(execErrno) ?? String(execErrno), errno: -execErrno })
    : runnerFailure !== null ? Error(`the stage runner failed: ${runnerFailure}`)
    : exceeded !== null ? Error(`memory limit: its footprint reached ${gib(exceeded)}, over the limit of ` +
      `${gib(memoryLimitBytes)} (TSCERT_STAGE_MEMORY)`) : undefined);
  const status = execErrno === null && runnerFailure === null ? p.status : null;
  const stdout = text(stdoutBytes), stderr = text(stderrBytes);
  // A timeout is the expiry of this attempt's own enforced limit.
  const timedOut = expired || ((p.error && "code" in p.error && p.error.code === "ETIMEDOUT") ?? false);
  const finished = !error && !p.signal && status !== null && finishedExit(bound.protocol, status, stdout, stderr);
  const produced: [string, Buffer][] = [];
  for (const o of bound.outputs) {
    const bytes = readOrAbsent(join(directory, o.role));
    if (bytes !== null) produced.push([o.role, bytes]);
  }
  deliver(bound, produced);
  return { ran: timedOut ? "timed-out" : finished ? "executed" : "failed", status, signal: p.signal,
    error, stdoutBytes, stderrBytes, stdout, stderr, produced, cpu };
}

/** Write a stage's output files, by role, to the caller's paths. */
export function deliver(bound: BoundProcess, produced: readonly (readonly [string, Buffer])[]): void {
  const byRole = new Map(produced);
  for (const o of bound.outputs) {
    const bytes = byRole.get(o.role);
    if (bytes !== undefined && o.path !== null) writeFileSync(o.path, bytes);
  }
}

// ---------------------------------------------------------------------------
// Worker stages

/** A request the file worker reads, one line on its standard input
 * (docs/REQUEST-PROTOCOL.md, "The file worker"; `WorkerWire.decodeRequest`):
 * the units to check by identity, or null for every unit its selection
 * checks, in order. */
export type WorkerRequest = { units: readonly string[] | null };
/** A unit the file worker's selection checks: its identity and its group's
 * members. */
export type WorkerUnit = { unit: string; members: readonly string[] };
/** The file worker's first line (`WorkerWire.preparedLine`): the units its
 * selection checks, in the order their checks run, and the module units the
 * interfaces establish. */
export type WorkerPrepared = { selected: readonly WorkerUnit[]; established: readonly string[] };
/** A contract a unit's check read (`WorkerWire.memberRead`,
 * `WorkerWire.valueRead`), recorded where the check reads it: a member `key`
 * of the declaration whose row states it, by the identity the Fragment's
 * declaration document gives that declaration and the key as the document
 * writes one (`PropertyKey`), or a value of that document, by its
 * declaration and binding. */
export type ContractRead =
  | { member: { declaration: { module: string; name: string; span: [number, number] };
      key: string | { symbol: number } } }
  | { value: { module: string; name: string; specifier: string; imported: string; local: string } };
/** A unit's verdict line (`WorkerWire.verdictLine`), as mode 8 prints it,
 * with the first elaboration refusal among its group's members, or null, and
 * the contracts its group's check read: its group accepted or refused. */
export type VerdictLine =
  { unit: string; members: readonly string[]; accepted: true; depends: readonly string[]; elaboration: string | null;
    contracts: readonly ContractRead[] } |
  { unit: string; members: readonly string[]; refusal: string; elaboration: string | null;
    contracts: readonly ContractRead[] };

/** A parsed JSON value's own fields, exactly `fields`, or a refusal. */
function exactFields(value: unknown, fields: readonly string[], what: string): { [key: string]: unknown } {
  if (typeof value !== "object" || value === null || Array.isArray(value)) throw Error(`${what}: not an object`);
  const v: { [key: string]: unknown } = { ...value };
  const keys = Object.keys(v);
  if (keys.length !== fields.length || keys.some((k) => !fields.includes(k)))
    throw Error(`${what}: expected the fields ${fields.join(", ")}, got ${keys.join(", ")}`);
  return v;
}
const isStrings = (x: unknown): x is string[] => Array.isArray(x) && x.every((e) => typeof e === "string");
/** A verdict line, read field by field. */
export function decodeVerdictLine(text: string): VerdictLine {
  const what = "a unit's verdict line";
  const value: unknown = JSON.parse(text);
  const accepted = typeof value === "object" && value !== null && "accepted" in value;
  const v = exactFields(value, accepted ? ["unit", "members", "accepted", "depends", "elaboration", "contracts"]
    : ["unit", "members", "refusal", "elaboration", "contracts"], what);
  const { unit, members, depends, refusal, elaboration } = v;
  if (typeof unit !== "string" || !isStrings(members)) throw Error(`${what}: no unit and members`);
  if (!(elaboration === null || typeof elaboration === "string")) throw Error(`${what}: a malformed elaboration refusal`);
  const read = v["contracts"];
  if (!Array.isArray(read)) throw Error(`${what}: no contracts`);
  const contracts = read.map((c: unknown) => decodeContractRead(c, `${what}'s contract`));
  if (accepted) {
    if (v["accepted"] !== true || !isStrings(depends)) throw Error(`${what}: no dependencies`);
    return { unit, members, accepted: true, depends, elaboration, contracts };
  }
  if (typeof refusal !== "string") throw Error(`${what}: no refusal`);
  return { unit, members, refusal, elaboration, contracts };
}
/** A contract read (`ContractRead`), read field by field. */
export function decodeContractRead(value: unknown, what: string): ContractRead {
  const text = (o: { [key: string]: unknown }, key: string): string => {
    const t = o[key];
    if (typeof t !== "string") throw Error(`${what}: no ${key}`);
    return t;
  };
  const isMember = typeof value === "object" && value !== null && "member" in value;
  const { member, value: read } = exactFields(value, [isMember ? "member" : "value"], what);
  if (isMember) {
    const m = exactFields(member, ["declaration", "key"], what);
    const d = exactFields(m["declaration"], ["module", "name", "span"], what);
    const span = d["span"];
    if (!Array.isArray(span) || span.length !== 2) throw Error(`${what}: no span`);
    const [start, end]: unknown[] = span;
    if (typeof start !== "number" || typeof end !== "number") throw Error(`${what}: no span`);
    const k = m["key"];
    let key: string | { symbol: number };
    if (typeof k === "string") key = k;
    else {
      const symbol = exactFields(k, ["symbol"], what)["symbol"];
      if (typeof symbol !== "number") throw Error(`${what}: no key`);
      key = { symbol };
    }
    return { member: { declaration: { module: text(d, "module"), name: text(d, "name"), span: [start, end] }, key } };
  }
  const r = exactFields(read, ["module", "name", "specifier", "imported", "local"], what);
  return { value: { module: text(r, "module"), name: text(r, "name"), specifier: text(r, "specifier"),
    imported: text(r, "imported"), local: text(r, "local") } };
}
/** The file worker's preparation line, read field by field. */
export function decodeWorkerPrepared(text: string): WorkerPrepared {
  const what = "the file worker's preparation line";
  const parsed: unknown = JSON.parse(text);
  const { selected, established } = exactFields(parsed, ["selected", "established"], what);
  if (!Array.isArray(selected) || !isStrings(established)) throw Error(`${what}: malformed`);
  return { selected: selected.map((u: unknown): WorkerUnit => {
    const { unit, members } = exactFields(u, ["unit", "members"], `${what}'s unit`);
    if (typeof unit !== "string" || !isStrings(members)) throw Error(`${what}: a unit without its members`);
    return { unit, members };
  }), established };
}

/** A process stage started under the runner, read while it runs
 * (`startProcess`). */
export type Started = {
  /** The bytes of its standard output written since the last call. */
  readOutput(): Buffer;
  /** Whether the runner has ended: its report's last line is written. */
  ended(): boolean;
  /** The program's CPU time and peak memory so far, as the runner reads
   * them (`stage-runner --cpu`), or null where they are not read. */
  cpu(): { userMs: number; systemMs: number; peakBytes: number } | null;
  /** Signal the runner (SIGTERM: it signals the program's group and kills it
   * after its grace; SIGKILL: its watchdog kills the group). */
  signal(signal: "SIGTERM" | "SIGKILL"): void;
  /** Its output file of `role` as written so far, or null. */
  output(role: string): Buffer | null;
  /** Once ended: how the program ended, its standard error, the runner's
   * account of its CPU time, its output files, and the descriptors closed. */
  finish(): { status: number | null; signal: NodeJS.Signals | null; error: Error | undefined; expired: boolean;
    exceeded: number | null; stderrBytes: Buffer; cpu: Cpu; produced: [string, Buffer][] };
};

/** Start a bound process stage in `directory`, a fresh empty directory, as
 * `executeProcess` runs one, with `stdin` as its standard input, and return
 * at once: its standard output, standard error and the runner's report are
 * files, unlinked, read while it runs. The runner's own limit is `limitMs`;
 * a caller enforcing a finer clock signals the runner (`Started.signal`). */
export function startProcess(bound: BoundProcess, directory: string, limitMs: number, stdin: Buffer): Started {
  for (const [role, bytes] of bound.inputFiles) writeFileSync(join(directory, role), bytes);
  const files: number[] = [];
  for (const name of ["stdin", "stdout", "stderr", "report"]) {
    const path = `${directory}.${name}`;
    if (name === "stdin") writeFileSync(path, stdin);
    files.push(openSync(path, name === "stdin" ? "r" : "w+"));
    unlinkSync(path);
  }
  const [stdinFile, stdoutFile, stderrFile, reportFile] = files;
  const child = spawn(runnerBuild, [String(limitMs), String(memoryLimitBytes), bound.program, ...bound.argv], {
    cwd: directory, env: { ...bound.environment }, stdio: [stdinFile, stdoutFile, stderrFile, reportFile] });
  let spawnError: Error | undefined;
  child.on("error", (error) => { spawnError = error; });
  closeSync(stdinFile);
  let read = 0;
  let closed = false;
  const report = (): string => readDescriptor(reportFile).toString("utf8");
  const runnerPid = child.pid;
  return {
    readOutput(): Buffer {
      const size = fstatSync(stdoutFile).size;
      if (size <= read) return Buffer.alloc(0);
      const bytes = Buffer.alloc(size - read);
      let n = 0;
      while (n < bytes.length) {
        const got = readSync(stdoutFile, bytes, n, bytes.length - n, read + n);
        if (got <= 0) break;
        n += got;
      }
      read += n;
      return bytes.subarray(0, n);
    },
    ended(): boolean {
      if (runnerPid === undefined) return true;
      return /^(cpu \d+ \d+ \d+|runner \S+ \d+)$/m.test(report());
    },
    cpu(): { userMs: number; systemMs: number; peakBytes: number } | null {
      const pid = /^child (\d+)$/m.exec(report())?.[1];
      if (pid === undefined) return null;
      const p = spawnSync(runnerBuild, ["--cpu", pid], { encoding: "utf8" });
      const used = p.status === 0 ? /^cpu (\d+) (\d+) (\d+)\n$/.exec(p.stdout) : null;
      return used ? { userMs: Number(used[1]) / 1000, systemMs: Number(used[2]) / 1000, peakBytes: Number(used[3]) } : null;
    },
    signal(signal: "SIGTERM" | "SIGKILL"): void {
      try {
        if (runnerPid !== undefined) process.kill(runnerPid, signal);
      } catch {
        // (the runner has ended)
      }
    },
    output(role: string): Buffer | null {
      return readOrAbsent(join(directory, role));
    },
    finish() {
      const text = report();
      const stderrBytes = readDescriptor(stderrFile);
      if (!closed) for (const fd of files.slice(1)) closeSync(fd);
      closed = true;
      const r = readReport(text);
      const error = spawnError ?? (r.execErrno !== null
        ? Object.assign(Error(`spawn ${bound.program} ${errnoNames.get(r.execErrno) ?? r.execErrno}`),
          { code: errnoNames.get(r.execErrno) ?? String(r.execErrno), errno: -r.execErrno })
        : r.runnerFailure !== null ? Error(`the stage runner failed: ${r.runnerFailure}`)
        : r.exceeded !== null ? Error(`memory limit: its footprint reached ${(r.exceeded / 2 ** 30).toFixed(1)} GiB, over ` +
          `the limit of ${(memoryLimitBytes / 2 ** 30).toFixed(1)} GiB (TSCERT_STAGE_MEMORY)`)
        : runnerPid === undefined ? Error("the stage runner did not start") : undefined);
      const produced: [string, Buffer][] = [];
      for (const o of bound.outputs) {
        const bytes = readOrAbsent(join(directory, o.role));
        if (bytes !== null) produced.push([o.role, bytes]);
      }
      return { status: r.execErrno === null && r.runnerFailure === null ? r.exit : null, signal: r.signal, error,
        expired: r.expired, exceeded: r.exceeded, stderrBytes, cpu: r.cpu, produced };
    },
  };
}

/** The implementation identity of a `"unit"` stage (verifier executable +
 * libraries, stage runner, keyed `pipeline/` modules, Node runtime, and child
 * environment), or why it is not replay-eligible. */
export type UnitImplementation = {
  manifest: {
    readonly code: Canonical;
    readonly runtime: Canonical;
    readonly implementation: Canonical;
    readonly runner: Canonical;
    readonly environment: Canonical;
  };
  ineligible: string | null;
};

export function bindUnitImplementation(program: string,
    environment: Readonly<Record<string, string>> = {}): UnitImplementation {
  const resolved = resolve(program);
  const implementation = executableIdentity(resolved, environment);
  const runner = runnerIdentity();
  const runtime = nodeIdentity();
  const ineligible = codeFailure(processCode)
    ?? ("unidentified" in implementation ? implementation.unidentified
      : "unidentified" in runner ? runner.unidentified
      : "unidentified" in runtime ? runtime.unidentified : null);
  return {
    manifest: {
      code: "identity" in processCode ? processCode.identity : null,
      runtime: "identity" in runtime ? runtime.identity : null,
      implementation: "identity" in implementation ? implementation.identity : null,
      runner: "identity" in runner ? runner.identity : null,
      environment,
    },
    ineligible,
  };
}

/** A persistent worker process started under `stage-runner` with a non-blocking
 * FIFO standard input and unlinked file standard output, error and report. */
export type PersistentProcess = {
  /** Non-blocking write of `buf` starting at `offset`; returns bytes written (0 on EAGAIN). */
  writeStdin(buf: Buffer, offset: number): number;
  /** Close stdin cleanly, sending EOF to the worker. */
  closeStdin(): void;
  /** Bytes written to stdout since the last call. */
  readOutput(): Buffer;
  /** Whether the runner has finished and written its final report line. */
  ended(): boolean;
  /** Current CPU time and peak memory of the child via `stage-runner --cpu`, or null. */
  cpu(): { userMs: number; systemMs: number; peakBytes: number } | null;
  /** Signal the stage runner (SIGTERM or SIGKILL). */
  signal(signal: "SIGTERM" | "SIGKILL"): void;
  /** Close remaining descriptors and return the runner's final report. */
  finish(): { status: number | null; signal: NodeJS.Signals | null; error: Error | undefined; expired: boolean;
    exceeded: number | null; stderrBytes: Buffer; cpu: Cpu };
};

/** Start a persistent worker process under `stage-runner` in `directory` with
 * an unlinked POSIX FIFO as its blocking stdin (non-blocking write end held by
 * the parent) and unlinked files for stdout, stderr, and the runner report. */
export function startPersistentProcess(program: string, argv: readonly string[],
    environment: Readonly<Record<string, string>>, directory: string, backstopMs: number): PersistentProcess {
  const fifoPath = `${directory}.stdin.fifo`;
  const mk = spawnSync("mkfifo", [fifoPath], { encoding: "utf8" });
  if (mk.status !== 0)
    throw Error(`mkfifo failed for persistent worker: ${(mk.stderr || mk.error?.message || "unknown error").trim()}`);
  let dummyReader = -1;
  let writerFd = -1;
  let childStdin = -1;
  const files: number[] = [];
  try {
    dummyReader = openSync(fifoPath, fsConstants.O_RDONLY | fsConstants.O_NONBLOCK);
    writerFd = openSync(fifoPath, fsConstants.O_WRONLY | fsConstants.O_NONBLOCK);
    childStdin = openSync(fifoPath, fsConstants.O_RDONLY);
    closeSync(dummyReader);
    dummyReader = -1;
    unlinkSync(fifoPath);
    for (const name of ["stdout", "stderr", "report"]) {
      const path = `${directory}.${name}`;
      files.push(openSync(path, "w+"));
      unlinkSync(path);
    }
  } catch (error) {
    if (dummyReader >= 0) closeSync(dummyReader);
    if (writerFd >= 0) closeSync(writerFd);
    if (childStdin >= 0) closeSync(childStdin);
    for (const fd of files) closeSync(fd);
    try { unlinkSync(fifoPath); } catch { /* already unlinked */ }
    throw error;
  }
  const [stdoutFile, stderrFile, reportFile] = files;
  const child = spawn(runnerBuild, [String(backstopMs), String(memoryLimitBytes), resolve(program), ...argv], {
    cwd: directory, env: { ...environment }, stdio: [childStdin, stdoutFile, stderrFile, reportFile] });
  let spawnError: Error | undefined;
  child.on("error", (error) => { spawnError = error; });
  closeSync(childStdin);
  let stdinClosed = false;
  let read = 0;
  let closed = false;
  const report = (): string => readDescriptor(reportFile).toString("utf8");
  const runnerPid = child.pid;
  const closeWriter = (): void => {
    if (!stdinClosed) {
      stdinClosed = true;
      closeSync(writerFd);
    }
  };
  return {
    writeStdin(buf: Buffer, offset: number): number {
      if (stdinClosed) throw Error("worker stdin is closed");
      try {
        return writeSync(writerFd, buf, offset, buf.length - offset);
      } catch (error) {
        if (error instanceof Error && "code" in error && (error.code === "EAGAIN" || error.code === "EWOULDBLOCK"))
          return 0;
        throw error;
      }
    },
    closeStdin(): void {
      closeWriter();
    },
    readOutput(): Buffer {
      const size = fstatSync(stdoutFile).size;
      if (size <= read) return Buffer.alloc(0);
      const bytes = Buffer.alloc(size - read);
      let n = 0;
      while (n < bytes.length) {
        const got = readSync(stdoutFile, bytes, n, bytes.length - n, read + n);
        if (got <= 0) break;
        n += got;
      }
      read += n;
      return bytes.subarray(0, n);
    },
    ended(): boolean {
      if (runnerPid === undefined) return true;
      return /^(cpu \d+ \d+ \d+|runner \S+ \d+)$/m.test(report());
    },
    cpu(): { userMs: number; systemMs: number; peakBytes: number } | null {
      const pid = /^child (\d+)$/m.exec(report())?.[1];
      if (pid === undefined) return null;
      const p = spawnSync(runnerBuild, ["--cpu", pid], { encoding: "utf8" });
      const used = p.status === 0 ? /^cpu (\d+) (\d+) (\d+)\n$/.exec(p.stdout) : null;
      return used ? { userMs: Number(used[1]) / 1000, systemMs: Number(used[2]) / 1000, peakBytes: Number(used[3]) } : null;
    },
    signal(signal: "SIGTERM" | "SIGKILL"): void {
      try {
        if (runnerPid !== undefined) process.kill(runnerPid, signal);
      } catch {
        // (the runner has ended)
      }
    },
    finish() {
      closeWriter();
      const text = report();
      const stderrBytes = readDescriptor(stderrFile);
      if (!closed) for (const fd of files) closeSync(fd);
      closed = true;
      const r = readReport(text);
      const error = spawnError ?? (r.execErrno !== null
        ? Object.assign(Error(`spawn ${program} ${errnoNames.get(r.execErrno) ?? r.execErrno}`),
          { code: errnoNames.get(r.execErrno) ?? String(r.execErrno), errno: -r.execErrno })
        : r.runnerFailure !== null ? Error(`the stage runner failed: ${r.runnerFailure}`)
        : r.exceeded !== null ? Error(`memory limit: its footprint reached ${(r.exceeded / 2 ** 30).toFixed(1)} GiB, over ` +
          `the limit of ${(memoryLimitBytes / 2 ** 30).toFixed(1)} GiB (TSCERT_STAGE_MEMORY)`)
        : runnerPid === undefined ? Error("the stage runner did not start") : undefined);
      return { status: r.execErrno === null && r.runnerFailure === null ? r.exit : null, signal: r.signal, error,
        expired: r.expired, exceeded: r.exceeded, stderrBytes, cpu: r.cpu };
    },
  };
}
