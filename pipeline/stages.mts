// The common invocation mechanism of the pipeline's stages (DESIGN.md, "The
// stage store"): its replay policy, outside every key. Every stage of
// `verify-source.mts` and every control of the suites runs through
// `invokeProcess` or `invokeInProcess`: an invocation is bound by its
// execution adapter (`stage-execution.mts` for a process stage,
// `in-process-execution.mts` for an in-process one), whose description
// keys it, and its attempt is recorded (its input description, timing,
// limit, outcome and, where its dependencies are identified, its complete
// stage key). This module decides whether a replay-eligible invocation of a
// replayed stage returns an entry the store (`stage-store.mts`) holds at its
// key, reuses a timeout observed there, or executes through its adapter, and
// publishes what an execution produced.
//   node pipeline/stages.mts clean [--forget-host=<host>]…
//                                     removes entries, timeout observations and unheld snapshots,
//                                     the named hosts' owners counting as stopped
//   node pipeline/stages.mts evict    one eviction pass within TSCERT_STORE_BUDGET, its summary printed
import { spawn, spawnSync } from "node:child_process";
import { randomUUID } from "node:crypto";
import { appendFileSync, mkdirSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { StringDecoder } from "node:string_decoder";
import { homedir } from "node:os";
import { join, resolve } from "node:path";
import { readMeasurement, Store, type Cpu, type Measurement, type StoredResult } from "./stage-store.mts";
import { inputRead, isOperation, observationsHold, type Observation } from "../tools/files.mts";
import { liveCompilers, observeCompilers, type LiveCompiler } from "../tools/compiler-processes.mts";
import { bindProcess, canonical, codeFailure, deliver, executeProcess, executionDirectory, finishedExit, processCode, isStageName, profileDirectory, readOrAbsent, resourcePolicy, runnerBuild, sha256, stageNames, startProcess, text, workRole,
  type BoundProcess, type Canonical, type ProcessCall, type StageName, type Started } from "./stage-execution.mts";
import { bindInProcess, observedInput, runInProcess, type InProcessCall } from "./in-process-execution.mts";

export type { Cpu, Measurement } from "./stage-store.mts";

/** The stages that replay: every stage. A replayed check is the verifier's
 * result for exactly its key's inputs: the verifier's check mode reads the
 * three files its arguments name and prints its judgment, and reads no clock,
 * randomness, environment or working directory (DESIGN.md, the trust
 * surface). The parse and TypeScript's diagnostics are observed stages, keyed
 * by the file system's answers to their reads (STAGE-STORE.md, "Observed
 * stages"). */
const replayedStages: ReadonlySet<StageName> = new Set<StageName>(stageNames);

/** How an attempt ended: a finished result it computed (`executed`), one it
 * replayed, a timeout observation it reused, its own limit expiring, an operational failure (a
 * signal, an exit outside the stage's protocol, a spawn failure) or an
 * interruption of its run. */
export type Execution = "executed" | "replayed" | "timeout-replayed" | "timed-out" | "failed" | "interrupted";
const executions: readonly Execution[] = ["executed", "replayed", "timeout-replayed", "timed-out", "failed", "interrupted"];

/** What a replay measured, beside the stored attempt's own measurement. */
export type Replay = { lookupMs: number; validationMs: number; materializationMs: number; stored: Measurement };

/** One attempt of one stage invocation. */
export type AttemptRecord = {
  attempt: string;
  stage: StageName;
  /** The complete stage key, or null where the invocation is not
   * replay-eligible (`ineligible` says why). */
  key: string | null;
  ineligible: string | null;
  /** The invocation's input description: the key's preimage where it has
   * a key, its known inputs where it has none. */
  manifest: Canonical;
  /** Where a process stage ran: its program and its execution directory,
   * outside the key. */
  context: { program: string; directory: string } | null;
  forced: boolean;
  /** The enforced wall-clock limit, or null for a stage with none of its own. */
  limitMs: number | null;
  execution: Execution;
  exitStatus: number | null;
  /** Monotonic elapsed wall time of the attempt: its execution, or its
   * lookup, validation and materialization. For an interrupted attempt read
   * from a log, wall time from its start until the log is read. */
  elapsedMs: number;
  cpu: Cpu;
  replay: Replay | null;
};

export type UnitVerdict = "verified" | "refused" | "timed-out" | "failed";
export type ProgressEvent =
  | { kind: "stage"; stage: StageName; state: "started" | Execution; elapsedMs?: number }
  | { kind: "note"; message: string; emit?: boolean }
  | { kind: "unit"; stage: StageName; unit: string; state: "started" }
  | { kind: "unit"; stage: StageName; unit: string; state: "finished"; verdict: UnitVerdict | null;
      execution: Execution; elapsedMs: number; done: number; total: number | null };

/** The invocation records of one run, in the order the invocations started,
 * appended as JSON lines to `file` where one is given: a start event before
 * the stage runs and the attempt's record after it, so an attempt with a
 * start and no record was interrupted. */
export class Recorder {
  readonly records: AttemptRecord[] = [];
  private readonly file: string | null;
  private readonly progress: ((event: ProgressEvent) => void) | undefined;
  constructor(file: string | null, progress?: (event: ProgressEvent) => void) {
    this.file = file;
    this.progress = progress;
  }
  start(record: AttemptRecord, startedAt: number, live: boolean = true): void {
    if (this.file) appendFileSync(this.file, JSON.stringify({ event: "start", record, startedAt }) + "\n");
    if (live) this.starting(record.stage);
  }
  starting(stage: StageName, unit: string | null = null): void {
    this.progress?.(unit === null
      ? { kind: "stage", stage, state: "started" }
      : { kind: "unit", stage, unit, state: "started" });
  }
  note(message: string, emit: boolean = false): void {
    this.progress?.({ kind: "note", message, emit });
  }
  finish(record: AttemptRecord): void {
    this.records.push(record);
    if (this.file) appendFileSync(this.file, JSON.stringify({ event: "end", record }) + "\n");
    this.progress?.({ kind: "stage", stage: record.stage, state: record.execution, elapsedMs: record.elapsedMs });
  }
  finishUnit(record: AttemptRecord, unit: string, verdict: UnitVerdict | null, done: number, total: number | null): void {
    this.records.push(record);
    if (this.file) appendFileSync(this.file, JSON.stringify({ event: "end", record }) + "\n");
    this.progress?.({ kind: "unit", stage: record.stage, unit, state: "finished", verdict,
      execution: record.execution, elapsedMs: record.elapsedMs, done, total });
  }
}

/** A profiled request's record of an attempt (`profileDirectory`): the
 * attempt appended to the request's `invocations.jsonl`, and its work table
 * among `outputs` written to `work/<attempt>.jsonl`. Off, nothing. */
function profileAttempt(record: AttemptRecord, outputs: readonly (readonly [string, Buffer])[]): void {
  const directory = profileDirectory();
  if (directory === null) return;
  mkdirSync(join(directory, "work"), { recursive: true });
  const work = outputs.find(([role]) => role === workRole);
  if (work) writeFileSync(join(directory, "work", `${record.attempt}.jsonl`), work[1]);
  appendFileSync(join(directory, "invocations.jsonl"), JSON.stringify({ event: "end", record }) + "\n");
}

/** The store setting: `TSCERT_STAGE_STORE` names the store's directory, or is
 * `off` to force execution; unset, the store is `$XDG_CACHE_HOME/tscert/stages`,
 * defaulting to `~/.cache/tscert/stages`. */
export function storeSetting(): { off: true } | { off: false; directory: string } {
  const named = process.env["TSCERT_STAGE_STORE"];
  if (named === "off") return { off: true };
  if (named) return { off: false, directory: resolve(named) };
  const cache = process.env["XDG_CACHE_HOME"] || join(homedir(), ".cache");
  return { off: false, directory: join(cache, "tscert", "stages") };
}
/** The store, or null where it is off. */
export function currentStore(): Store | null {
  const setting = storeSetting();
  return setting.off ? null : new Store(setting.directory);
}
/** The store's size budget in bytes: `TSCERT_STORE_BUDGET`, a number of
 * bytes with an optional K, M, G or T suffix (powers of 1024), by default
 * 15 GiB. */
export function storeBudget(): number {
  const named = process.env["TSCERT_STORE_BUDGET"];
  if (!named) return 15 * 1024 ** 3;
  const m = /^(\d+(?:\.\d+)?)([KMGT]?)$/i.exec(named.trim());
  if (!m) throw Error(`TSCERT_STORE_BUDGET is a number of bytes with an optional K, M, G or T suffix: ${named}`);
  return Math.floor(Number(m[1]) * 1024 ** " KMGT".indexOf((m[2] || " ").toUpperCase()));
}
/** Start an eviction pass of the store where one is due, in a detached
 * process of its own: the orchestrators (the case runner, the census, the
 * controls) call it as they start, and their run does not wait for it. */
export function startEviction(): void {
  const store = currentStore();
  if (!store?.evictionDue()) return;
  storeBudget(); // an invalid budget stops the orchestrator, where it is seen
  spawn(process.execPath, [import.meta.filename, "evict"], { detached: true, stdio: "ignore" }).unref();
}
/** Whether recorded timeouts are retried: `TSCERT_RETRY_TIMEOUTS=1` executes a
 * stage whose key holds a timeout observation and no finished result, at the
 * current limit, and replays finished results as before. The suites set it
 * (`test-all.sh`, `pipeline/run-cases.mts`): a timeout a suite reports is one
 * of its own run, never one an earlier run recorded under another load. The
 * census leaves it unset and reuses recorded timeouts, a result of its own. */
export function retryingTimeouts(): boolean {
  return process.env["TSCERT_RETRY_TIMEOUTS"] === "1";
}

// ---------------------------------------------------------------------------
// Process stages

/** A process stage's result, its output bytes and their text, and its
 * attempt's record. */
export type Invoked = {
  status: number | null;
  signal: NodeJS.Signals | null;
  error: Error | undefined;
  stdoutBytes: Buffer;
  stderrBytes: Buffer;
  stdout: string;
  stderr: string;
  record: AttemptRecord;
};

export type InvokeOptions = {
  limitMs: number;
  /** Execute without consulting stored results or timeout observations. */
  force: boolean;
  recorder: Recorder | null;
};

/** How often a process waiting for another's execution of a key looks
 * again, and what it waits on. */
const claimPollMs = 50;
/** How long a process waits for another's claim of a key before reporting a tool failure: the stage's limit, after which the holder's execution is
 * killed, and as long again for its publication. */
export const claimWaitMs = (limitMs: number): number => 2 * limitMs;
const pause = new Int32Array(new SharedArrayBuffer(4));

/** Run a process stage through its adapter (`bindProcess`,
 * `executeProcess`). A replay-eligible invocation of a replayed stage, not
 * forced, replays a finished result stored at its key, or reports a timeout
 * observed there at a limit no smaller than its own unless timeouts are
 * retried (`retryingTimeouts`); executed, its finished result or its
 * timeout is published. */
export function invokeProcess(call: ProcessCall, options: InvokeOptions): Invoked {
  if (!Number.isSafeInteger(options.limitMs) || options.limitMs <= 0)
    throw Error("a process stage limit must be a positive integer number of milliseconds");
  if (call.environment?.TSCERT_SLICE_DRIVER === "1") {
    const first = invokeProcesses([call], options, 1)[0];
    if (!first) throw Error(`stage ${call.stage}: completed without a result`);
    return first;
  }
  const attempt = randomUUID();
  const started = performance.now();
  const startedAt = Date.now();
  const store = currentStore();
  const forced = options.force || store === null;
  let directory: string | null = null;
  let release: (() => void) | null = null;
  try {
    const bound = bindProcess(call);
    const { input } = bound;
    let ineligible = bound.ineligible;
    let key = ineligible === null ? sha256(input) : null;
    const record = (execution: Execution, exitStatus: number | null, replay: Replay | null, cpu: Cpu): AttemptRecord => ({
      attempt, stage: call.stage, key, ineligible, manifest: bound.manifest, context: directory === null ? null : { program: bound.program, directory },
      forced, limitMs: options.limitMs, execution, exitStatus, elapsedMs: performance.now() - started,
      cpu: replay ? replay.stored.cpu : cpu, replay,
    });
    options.recorder?.start(record("interrupted", null, null, { unavailable: "the attempt was interrupted" }), startedAt);
    const replaying = key !== null && store !== null && replayedStages.has(call.stage) ? { key, store } : null;
    // Within the store, one process executes a key at a time: another
    // process's execution of the same key is waited for, and its result
    // replayed (`Store.claim`). A wait outlasting the holder's own limit and
    // its grace (`claimWaitMs`) reports a failure without starting a second executor.
    const deadline = performance.now() + claimWaitMs(options.limitMs);
    for (let waited = 0; replaying && !forced; waited++) {
      if (waited > 0 && release === null) {
        if (performance.now() > deadline) {
          const error = new Error(`stage claim deadline exceeded for ${call.stage}`);
          const done = record("failed", null, null, { unavailable: "waiting for an execution claim" });
          options.recorder?.finish(done);
          return { status: null, signal: null, error, stdoutBytes: Buffer.alloc(0), stderrBytes: Buffer.alloc(0),
            stdout: "", stderr: "", record: done };
        }
        Atomics.wait(pause, 0, 0, claimPollMs);
      }
      const found = replaying.store.finished(call.stage, replaying.key, input);
      if (found) {
        const materializing = performance.now();
        deliver(bound, found.result.outputs);
        const done = record("replayed", found.result.exitStatus, { lookupMs: found.lookupMs,
          validationMs: found.validationMs, materializationMs: performance.now() - materializing,
          stored: found.result.measurement }, found.result.measurement.cpu);
        options.recorder?.finish(done);
        profileAttempt(done, found.result.outputs);
        return { status: found.result.exitStatus, signal: null, error: undefined, stdoutBytes: found.result.stdout,
          stderrBytes: found.result.stderr, stdout: text(found.result.stdout), stderr: text(found.result.stderr),
          record: done };
      }
      const observed = retryingTimeouts() ? null
        : replaying.store.timeout(call.stage, replaying.key, input, options.limitMs, resourcePolicy);
      if (observed) {
        const { observation } = observed;
        const done = record("timeout-replayed", null, { lookupMs: observed.lookupMs, validationMs: 0,
          materializationMs: 0, stored: { attempt: observation.attempt, elapsedMs: observation.elapsedMs,
            limitMs: observation.limitMs, cpu: observation.cpu } }, observation.cpu);
        options.recorder?.finish(done);
        profileAttempt(done, []);
        return { status: null, signal: null, error: undefined, stdoutBytes: Buffer.alloc(0), stderrBytes: Buffer.alloc(0),
          stdout: "", stderr: "", record: done };
      }
      if (release !== null) break;
      const claimed = replaying.store.claim(call.stage, replaying.key);
      if (claimed === "held") continue;
      release = claimed;
      // Recheck publication after acquiring: the preceding owner may have
      // published between our lookup and acquisition.
    }
    directory = executionDirectory(call.stage);
    const run = executeProcess(bound, directory, options.limitMs);
    const elapsedMs = performance.now() - started;
    ineligible ??= codeFailure(processCode);
    if (ineligible !== null) key = null;
    const done = record(run.ran, run.status, null, run.cpu);
    // The code that ran is the code the key names, or nothing is published.
    const publishing = replaying && key !== null ? replaying : null;
    if (publishing && run.ran === "executed")
      publishing.store.publishFinished(call.stage, publishing.key, { input, exitStatus: run.status, stdout: run.stdoutBytes,
        stderr: run.stderrBytes, outputs: run.produced, measurement: { attempt, elapsedMs, limitMs: options.limitMs,
          cpu: done.cpu } });
    if (publishing && run.ran === "timed-out")
      publishing.store.publishTimeout(call.stage, publishing.key, { input, attempt, elapsedMs, limitMs: options.limitMs,
        policy: resourcePolicy, cpu: done.cpu });
    release?.();
    release = null;
    options.recorder?.finish(done);
    profileAttempt(done, run.produced);
    return { status: run.status, signal: run.signal, error: run.error, stdoutBytes: run.stdoutBytes,
      stderrBytes: run.stderrBytes, stdout: run.stdout, stderr: run.stderr, record: done };
  } finally {
    release?.();
    if (directory !== null) rmSync(directory, { recursive: true, force: true });
  }
}

type SliceChannel = {
  handleLine: (line: string) => boolean;
  activeElapsedMs: (now: number) => number;
  release: () => void;
};

/** Per-process slice-protocol channel for `TSCERT_SLICE_DRIVER=1` stages
 * (`--module-interface`), sharing the `"pass"` slice store with file workers. */
function createSliceChannel(store: Store | null, forced: boolean, ineligible: string | null,
    sliceImplementation: Canonical, directory: string, limitMs: number): SliceChannel {
  const sliceStage: StageName = "pass";
  const replaying = store !== null && replayedStages.has(sliceStage) ? store : null;
  let slice: { input: string; key: string; hit: boolean; proposal: boolean; probe: boolean; started: number } | null = null;
  const claim: { release: (() => void) | null } = { release: null };
  let claimMs = 0;
  return {
    handleLine(line: string): boolean {
      if (["slice-lookup check-slice", "slice-lookup propose-slice", "slice-lookup probe-check-slice"].includes(line)) {
        if (slice !== null) throw Error("overlapping slice operations");
        const probe = line === "slice-lookup probe-check-slice";
        const proposal = line !== "slice-lookup check-slice";
        const digests = sliceDigests(join(directory, "slice-input"));
        const describe = (operation: string, resume?: string): string =>
          canonical({ operation, implementation: sliceImplementation, ...digests,
            ...(resume === undefined ? {} : { resume: sha256(resume) }) });
        const checkInput = describe("check-slice");
        const proposalInput = describe("propose-slice");
        let input = proposal && !probe ? proposalInput : checkInput;
        let key = sha256(input);
        const started = performance.now();
        const active = ineligible === null ? replaying : null;
        let found = forced ? null : active?.finished(sliceStage, key, input);
        if (active && !forced && !found && !probe) {
          const claimKey = sha256(checkInput);
          for (;;) {
            const owner = active.claim(sliceStage, claimKey);
            if (owner !== "held") claim.release = owner;
            found = active.finished(sliceStage, key, input);
            if (found || claim.release) break;
            if (claimMs >= claimWaitMs(limitMs)) throw Error("slice claim deadline exceeded");
            const waiting = performance.now();
            Atomics.wait(pause, 0, 0, claimPollMs);
            claimMs += performance.now() - waiting;
          }
        }
        let reply = "null";
        let checked = false;
        if (!found && active && !forced) {
          const wantsCheck = !proposal || probe;
          const otherInput = wantsCheck ? proposalInput : checkInput;
          const other = active.finished(sliceStage, sha256(otherInput), otherInput);
          if (other?.result.exitStatus) throw Error("invalid stored slice exit status");
          if (other && wantsCheck) {
            const resume = `{"resume":${text(other.result.stdout)}}`;
            input = describe("check-slice", resume);
            key = sha256(input);
            found = active.finished(sliceStage, key, input);
            if (!probe) reply = resume;
          } else if (other) {
            checked = true;
            reply = `{"checked":${text(other.result.stdout)}}`;
          }
        }
        if (found?.result.exitStatus) throw Error("invalid stored slice exit status");
        slice = { input, key, hit: !!found || checked, probe, proposal, started };
        const tmp = join(directory, "slice-reply.tmp");
        writeFileSync(tmp, found ? found.result.stdout : reply);
        renameSync(tmp, join(directory, "slice-reply"));
        return true;
      }
      if (slice?.probe && !slice.hit) {
        if (line !== "slice-skip") throw Error("a probe miss must end before proposal planning");
        slice = null;
        return true;
      }
      if (slice === null) return false;
      const freshPhysical = line.startsWith("slice-result-physical ");
      const physical = freshPhysical || line === "slice-physical";
      if (physical ? slice.proposal || (freshPhysical && slice.hit)
          : slice.hit ? line !== "slice-hit" : !line.startsWith("slice-result "))
        throw Error("unexpected slice response");
      if (!slice.hit && (!physical || freshPhysical) && replaying && ineligible === null) {
        replaying.publishFinished(sliceStage, slice.key, { input: slice.input, exitStatus: 0,
          stdout: Buffer.from(line.slice(line.indexOf(" ") + 1)), stderr: Buffer.alloc(0), outputs: [],
          measurement: { attempt: randomUUID(), elapsedMs: performance.now() - slice.started,
            limitMs, cpu: { unavailable: "included in the interface stage" } } });
      }
      claim.release?.();
      claim.release = null;
      slice = null;
      return true;
    },
    activeElapsedMs(now: number): number {
      return slice !== null ? now - slice.started : 0;
    },
    release(): void {
      claim.release?.();
      claim.release = null;
      slice = null;
    },
  };
}

/** Run a batch of independent process stages concurrently (bounded by
 * `maxConcurrency`), preserving each stage's store replay, claim locking,
 * publication, timeout observation, and deterministic result order. */
export function invokeProcesses(calls: readonly ProcessCall[], options: InvokeOptions,
    maxConcurrency: number): Invoked[] {
  if (!Number.isSafeInteger(options.limitMs) || options.limitMs <= 0)
    throw Error("a process stage limit must be a positive integer number of milliseconds");
  const hasSliceDriver = calls.some((c) => c.environment?.TSCERT_SLICE_DRIVER === "1");
  if (!hasSliceDriver && (calls.length <= 1 || maxConcurrency <= 1)) return calls.map((call) => invokeProcess(call, options));
  const store = currentStore();
  const forced = options.force || store === null;
  type Slot = {
    call: ProcessCall;
    attempt: string;
    started: number;
    startedAt: number;
    bound: BoundProcess;
    input: string;
    ineligible: string | null;
    key: string | null;
    replaying: { key: string; store: Store } | null;
    deadline: number;
    directory: string | null;
    release: (() => void) | null;
    running: Started | null;
    runStarted: number;
    stdoutChunks: Buffer[];
    sliceDriver: boolean;
    sliceChannel: SliceChannel | null;
    lineDecoder: StringDecoder | null;
    lineBuffer: string;
    lastLineAt: number;
    interfaceResult: string | null;
    protocolError: Error | null;
    state: "waiting" | "ready" | "running" | "done";
    result: Invoked | null;
    produced: readonly (readonly [string, Buffer])[];
    lastClaimCheck: number;
  };
  const makeRecord = (slot: Slot, execution: Execution, exitStatus: number | null,
      replay: Replay | null, cpu: Cpu): AttemptRecord => ({
    attempt: slot.attempt, stage: slot.call.stage, key: slot.key, ineligible: slot.ineligible,
    manifest: slot.bound.manifest,
    context: slot.directory === null ? null : { program: slot.bound.program, directory: slot.directory },
    forced, limitMs: options.limitMs, execution, exitStatus, elapsedMs: performance.now() - slot.started,
    cpu: replay ? replay.stored.cpu : cpu, replay,
  });
  const tryReplay = (slot: Slot): boolean => {
    if (slot.replaying === null || forced) return false;
    const found = slot.replaying.store.finished(slot.call.stage, slot.replaying.key, slot.input);
    if (found) {
      const materializing = performance.now();
      deliver(slot.bound, found.result.outputs);
      const done = makeRecord(slot, "replayed", found.result.exitStatus, { lookupMs: found.lookupMs,
        validationMs: found.validationMs, materializationMs: performance.now() - materializing,
        stored: found.result.measurement }, found.result.measurement.cpu);
      slot.release?.();
      slot.release = null;
      slot.produced = found.result.outputs;
      slot.result = { status: found.result.exitStatus, signal: null, error: undefined,
        stdoutBytes: found.result.stdout, stderrBytes: found.result.stderr,
        stdout: text(found.result.stdout), stderr: text(found.result.stderr), record: done };
      slot.state = "done";
      return true;
    }
    const observed = retryingTimeouts() ? null
      : slot.replaying.store.timeout(slot.call.stage, slot.replaying.key, slot.input, options.limitMs, resourcePolicy);
    if (observed) {
      const { observation } = observed;
      const done = makeRecord(slot, "timeout-replayed", null, { lookupMs: observed.lookupMs, validationMs: 0,
        materializationMs: 0, stored: { attempt: observation.attempt, elapsedMs: observation.elapsedMs,
          limitMs: observation.limitMs, cpu: observation.cpu } }, observation.cpu);
      slot.release?.();
      slot.release = null;
      slot.produced = [];
      slot.result = { status: null, signal: null, error: undefined,
        stdoutBytes: Buffer.alloc(0), stderrBytes: Buffer.alloc(0), stdout: "", stderr: "", record: done };
      slot.state = "done";
      return true;
    }
    return false;
  };
  const slots: Slot[] = [];
  const backstopMs = options.limitMs + 35_000;
  try {
    for (const call of calls) {
      const started = performance.now();
      const startedAt = Date.now();
      const bound = bindProcess(call);
      const { input } = bound;
      const ineligible = bound.ineligible;
      const key = ineligible === null ? sha256(input) : null;
      const replaying = key !== null && store !== null && replayedStages.has(call.stage) ? { key, store } : null;
      const slot: Slot = {
        call, attempt: randomUUID(), started, startedAt, bound, input, ineligible, key, replaying,
        deadline: started + claimWaitMs(options.limitMs), directory: null, release: null, running: null,
        runStarted: 0, stdoutChunks: [],
        sliceDriver: bound.environment.TSCERT_SLICE_DRIVER === "1",
        sliceChannel: null, lineDecoder: null, lineBuffer: "", lastLineAt: 0,
        interfaceResult: null, protocolError: null,
        state: "waiting", result: null, produced: [], lastClaimCheck: 0,
      };
      slots.push(slot);
      if (tryReplay(slot)) continue;
      if (slot.replaying !== null && !forced) {
        const claimed = slot.replaying.store.claim(slot.call.stage, slot.replaying.key);
        if (claimed === "held") {
          slot.lastClaimCheck = performance.now();
          continue;
        }
        slot.release = claimed;
        if (tryReplay(slot)) continue;
      }
      slot.state = "ready";
    }
    let active = 0;
    const drainSliceOutput = (slot: Slot, chunk: Buffer, final: boolean): void => {
      if (!slot.sliceDriver || slot.protocolError !== null || slot.lineDecoder === null) return;
      if (chunk.length > 0) slot.lineBuffer += slot.lineDecoder.write(chunk);
      if (final) slot.lineBuffer += slot.lineDecoder.end();
      try {
        for (;;) {
          const nl = slot.lineBuffer.indexOf("\n");
          if (nl === -1) break;
          const line = slot.lineBuffer.slice(0, nl).replace(/\r$/, "");
          slot.lineBuffer = slot.lineBuffer.slice(nl + 1);
          slot.lastLineAt = performance.now();
          if (line.startsWith("interface-result ")) {
            slot.interfaceResult = line.slice("interface-result ".length);
          } else if (slot.sliceChannel?.handleLine(line)) {
            continue;
          } else if (line.length > 0) {
            throw Error(`unexpected line from slice-driven stage: ${line.slice(0, 120)}`);
          }
        }
      } catch (error) {
        slot.protocolError = error instanceof Error ? error : new Error(String(error));
      }
    };
    const launchReady = (): void => {
      for (const slot of slots) {
        if (active >= maxConcurrency) break;
        if (slot.state !== "ready") continue;
        slot.directory = executionDirectory(slot.call.stage);
        slot.runStarted = performance.now();
        if (slot.sliceDriver) {
          const driverBackstop = Math.min((options.limitMs + claimWaitMs(options.limitMs)) * 200, 2 ** 31 - 1);
          slot.running = startProcess(slot.bound, slot.directory, driverBackstop, Buffer.alloc(0));
          slot.sliceChannel = createSliceChannel(store, forced, slot.ineligible,
            slot.bound.sliceImplementation, slot.directory, options.limitMs);
          slot.lineDecoder = new StringDecoder("utf8");
          slot.lineBuffer = "";
          slot.lastLineAt = slot.runStarted;
        } else {
          slot.running = startProcess(slot.bound, slot.directory, options.limitMs, Buffer.alloc(0));
        }
        slot.state = "running";
        active++;
      }
    };
    const settleRunning = (slot: Slot, timedOutBackstop: boolean): void => {
      const proc = slot.running;
      if (proc === null) return;
      const tail = proc.readOutput();
      if (slot.sliceDriver) {
        drainSliceOutput(slot, tail, true);
        slot.sliceChannel?.release();
        slot.sliceChannel = null;
      } else if (tail.length > 0) {
        slot.stdoutChunks.push(tail);
      }
      const ended = proc.finish();
      slot.running = null;
      active--;
      const stdoutBytes = slot.sliceDriver
        ? (slot.interfaceResult !== null ? Buffer.from(slot.interfaceResult + "\n") : Buffer.alloc(0))
        : Buffer.concat(slot.stdoutChunks);
      const stdout = text(stdoutBytes);
      const stderr = text(ended.stderrBytes);
      const elapsedMs = performance.now() - slot.started;
      const timedOut = ended.expired || timedOutBackstop;
      const error = slot.protocolError ?? ended.error;
      const finished = !error && !ended.signal && ended.status !== null && !timedOut &&
        finishedExit(slot.bound.protocol, ended.status, stdout, stderr);
      const ran: Execution = timedOut ? "timed-out" : finished ? "executed" : "failed";
      slot.ineligible ??= codeFailure(processCode);
      if (slot.ineligible !== null) slot.key = null;
      const done = makeRecord(slot, ran, ended.status, null, ended.cpu);
      deliver(slot.bound, ended.produced);
      const publishing = slot.replaying !== null && slot.key !== null ? slot.replaying : null;
      if (publishing && ran === "executed")
        publishing.store.publishFinished(slot.call.stage, publishing.key, {
          input: slot.input, exitStatus: ended.status, stdout: stdoutBytes, stderr: ended.stderrBytes,
          outputs: ended.produced, measurement: { attempt: slot.attempt, elapsedMs, limitMs: options.limitMs,
            cpu: done.cpu },
        });
      if (publishing && ran === "timed-out")
        publishing.store.publishTimeout(slot.call.stage, publishing.key, {
          input: slot.input, attempt: slot.attempt, elapsedMs, limitMs: options.limitMs,
          policy: resourcePolicy, cpu: done.cpu,
        });
      slot.release?.();
      slot.release = null;
      if (slot.directory !== null) {
        rmSync(slot.directory, { recursive: true, force: true });
        slot.directory = null;
      }
      slot.produced = ended.produced;
      slot.result = { status: ended.status, signal: ended.signal, error, stdoutBytes,
        stderrBytes: ended.stderrBytes, stdout, stderr, record: done };
      slot.state = "done";
    };
    launchReady();
    while (slots.some((s) => s.state !== "done")) {
      const now = performance.now();
      let progressed = false;
      for (const slot of slots) {
        if (slot.state === "running" && slot.running !== null) {
          const chunk = slot.running.readOutput();
          if (slot.sliceDriver) {
            if (chunk.length > 0) {
              drainSliceOutput(slot, chunk, false);
              progressed = true;
            }
            if (slot.protocolError !== null) {
              slot.running.signal("SIGKILL");
              Atomics.wait(pause, 0, 0, 50);
              settleRunning(slot, false);
              progressed = true;
            } else if (slot.running.ended()) {
              settleRunning(slot, false);
              progressed = true;
            } else if ((slot.sliceChannel?.activeElapsedMs(now) ?? 0) > options.limitMs ||
                now - slot.lastLineAt > options.limitMs) {
              slot.running.signal("SIGKILL");
              Atomics.wait(pause, 0, 0, 50);
              settleRunning(slot, true);
              progressed = true;
            }
          } else {
            if (chunk.length > 0) slot.stdoutChunks.push(chunk);
            if (slot.running.ended()) {
              settleRunning(slot, false);
              progressed = true;
            } else if (now - slot.runStarted > backstopMs) {
              slot.running.signal("SIGKILL");
              Atomics.wait(pause, 0, 0, 50);
              settleRunning(slot, true);
              progressed = true;
            }
          }
        } else if (slot.state === "waiting" && now - slot.lastClaimCheck >= claimPollMs) {
          slot.lastClaimCheck = now;
          if (tryReplay(slot)) {
            progressed = true;
          } else if (now > slot.deadline) {
            const error = new Error(`stage claim deadline exceeded for ${slot.call.stage}`);
            const done = makeRecord(slot, "failed", null, null, { unavailable: "waiting for an execution claim" });
            slot.produced = [];
            slot.result = { status: null, signal: null, error, stdoutBytes: Buffer.alloc(0),
              stderrBytes: Buffer.alloc(0), stdout: "", stderr: "", record: done };
            slot.state = "done";
            progressed = true;
          } else if (slot.replaying !== null && !forced) {
            const claimed = slot.replaying.store.claim(slot.call.stage, slot.replaying.key);
            if (claimed !== "held") {
              slot.release = claimed;
              if (!tryReplay(slot)) slot.state = "ready";
              progressed = true;
            }
          }
        }
      }
      launchReady();
      if (!progressed && slots.some((s) => s.state !== "done")) Atomics.wait(pause, 0, 0, 10);
    }
    const results: Invoked[] = [];
    for (const slot of slots) {
      if (slot.result === null) throw Error(`stage ${slot.call.stage}: completed without a result`);
      options.recorder?.start(makeRecord(slot, "interrupted", null, null,
        { unavailable: "the attempt was interrupted" }), slot.startedAt, false);
      options.recorder?.finish(slot.result.record);
      profileAttempt(slot.result.record, slot.produced);
      results.push(slot.result);
    }
    return results;
  } finally {
    for (const slot of slots) {
      slot.sliceChannel?.release();
      slot.sliceChannel = null;
      if (slot.running !== null) {
        slot.running.signal("SIGKILL");
        slot.running.finish();
        slot.running = null;
      }
      slot.release?.();
      slot.release = null;
      if (slot.directory !== null) {
        rmSync(slot.directory, { recursive: true, force: true });
        slot.directory = null;
      }
    }
  }
}

// ---------------------------------------------------------------------------
// Worker stages

/** A worker stage's protocol (STAGE-STORE.md, "Worker stages"): the parts
 * its preparation line names, in the order the worker answers them; the
 * request line asking for some parts (null: every part); and the part an
 * answer line answers. */
export type WorkerProtocol = {
  parts(prepared: string): string[];
  request(parts: readonly string[] | null): string;
  partOf(answer: string): string;
  verdict?(answer: string): "verified" | "refused";
};
/** One part of a worker stage's result: the preparation (`part` null) or a
 * part it names; how it was obtained; its exit status (the preparation's
 * as the program exited where it ended there, 0 for an answered part), its
 * line and standard error; and its attempt's record. */
export type WorkerPart = {
  part: string | null;
  execution: Execution;
  status: number | null;
  stdout: string;
  stderr: string;
  error: Error | undefined;
  record: AttemptRecord;
};
/** A worker stage's result: its preparation, then each part its
 * preparation names that has a result, in order; and how many worker
 * processes it started. */
export type WorkerRun = { preparation: WorkerPart; parts: WorkerPart[]; starts: number;
  slices: { physicalChecks: number; executed: number; replayed: number; proposalsExecuted: number; proposalsReplayed: number } };

/** What decides whether a worker stage's part times out, beside its limit:
 * the process stage's policy, the worker started with `spawn` and each part
 * timed from the line before it. */
export const workerPolicy: string = canonical({ process: resourcePolicy, spawn: "spawn", clock: "each part from the line before" });
/** How often the driver of a worker reads its output and clock. */
const workerPollMs = 5;
/** How long the driver of a worker waits for its runner's report after
 * killing it. */
const lostMs = 3_000;

/** Lean writes one compact JSON value per line. The first is the group's program.
 * Each remaining line is a named result consumed in proposal order. */
function sliceDigests(path: string): { slice: string; proposals: string[] } {
  const bytes = readFileSync(path);
  const digests: string[] = [];
  let offset = 0;
  for (let end = bytes.indexOf(10); end !== -1; end = bytes.indexOf(10, offset)) {
    digests.push(sha256(bytes.subarray(offset, end)));
    offset = end + 1;
  }
  digests.push(sha256(bytes.subarray(offset)));
  const slice = digests.shift();
  if (slice === undefined) throw Error("missing slice program digest");
  return { slice, proposals: digests };
}
/** The worker manifest and part ID identify each physical result. */
const partInput = (manifest: Canonical, part: string | null): string => canonical({ worker: manifest, part });

/** The difference of two of a verifier's work tables (`RequestCli.writeWork`):
 * the work recorded in `now` and not in `before`, and a `process` line of
 * `ns`. */
function workBetween(before: Buffer | null, now: Buffer | null, ns: number): Buffer {
  const rows = (b: Buffer | null): Map<string, { kind: string; item: string; count: number; ns: number; selfNs: number }> => {
    const m = new Map<string, { kind: string; item: string; count: number; ns: number; selfNs: number }>();
    for (const line of (b?.toString("utf8") ?? "").split("\n")) {
      if (line === "") continue;
      const v: unknown = JSON.parse(line);
      if (typeof v !== "object" || v === null || !("kind" in v) || !("item" in v) || !("count" in v) || !("ns" in v) ||
          !("selfNs" in v) || typeof v.kind !== "string" || typeof v.item !== "string" || typeof v.count !== "number" ||
          typeof v.ns !== "number" || typeof v.selfNs !== "number" || v.kind === "process") continue;
      m.set(`${v.kind}\t${v.item}`, { kind: v.kind, item: v.item, count: v.count, ns: v.ns, selfNs: v.selfNs });
    }
    return m;
  };
  const old = rows(before);
  const out: string[] = [];
  for (const [k, w] of rows(now)) {
    const o = old.get(k);
    const d = { kind: w.kind, item: w.item, count: w.count - (o?.count ?? 0), ns: w.ns - (o?.ns ?? 0),
      selfNs: w.selfNs - (o?.selfNs ?? 0) };
    if (d.count > 0 || d.ns > 0) out.push(JSON.stringify(d));
  }
  out.push(JSON.stringify({ kind: "process", item: "", count: 1, ns: Math.round(ns), selfNs: Math.round(ns) }));
  return Buffer.from(out.join("\n") + "\n");
}

/** Run a worker stage (STAGE-STORE.md, "Worker stages"): a process that
 * prepares once, prints its preparation line, then answers each part its
 * request names with one line, in order. Each part's result is an entry of
 * its own, keyed by the worker's description and the part
 * (`partInput`), replayed where the store holds it and otherwise
 * published as its line arrives. A part over `limitMs`, timed from the line
 * before it, stops the worker; that part alone is recorded as a timeout,
 * and a new worker answers the parts after it. A part over the memory limit
 * stops it likewise, its failure published nowhere. The preparation over
 * its limit or the memory limit, or refused, ends the stage with no part. */
export function invokeWorker(call: ProcessCall, protocol: WorkerProtocol, options: InvokeOptions): WorkerRun {
  if (!Number.isSafeInteger(options.limitMs) || options.limitMs <= 0)
    throw Error("a process stage limit must be a positive integer number of milliseconds");
  const store = currentStore();
  const forced = options.force || store === null;
  const bound = bindProcess(call);
  let ineligible = bound.ineligible;
  const replaying = ineligible === null && store !== null && replayedStages.has(call.stage) ? store : null;
  const fineClock = bound.environment.TSCERT_SLICE_DRIVER === "1";
  const policy = fineClock ? canonical({ worker: workerPolicy, sliceClaim: "outside the part clock", physicalFallback: "separate bounded check" }) : workerPolicy;
  const keyOf = (part: string | null): string => sha256(partInput(bound.manifest, part));
  const record = (part: string | null, attempt: string, directory: string | null, execution: Execution,
      exitStatus: number | null, elapsedMs: number, cpu: Cpu, replay: Replay | null): AttemptRecord => ({
    attempt, stage: call.stage, key: ineligible === null ? keyOf(part) : null, ineligible,
    manifest: { worker: bound.manifest, part }, context: directory === null ? null : { program: bound.program, directory },
    forced, limitMs: options.limitMs, execution, exitStatus, elapsedMs, cpu: replay ? replay.stored.cpu : cpu, replay });
  let finishedParts = 0;
  const verdictFor = (execution: Execution, stdout: string | null): UnitVerdict | null => {
    if (execution === "timed-out" || execution === "timeout-replayed") return "timed-out";
    if (execution === "failed") return "failed";
    return stdout !== null && protocol.verdict ? protocol.verdict(stdout) : null;
  };
  const finishRecord = (r: AttemptRecord, work: Buffer | null, stdout: string | null = null): void => {
    const part = r.manifest !== null && typeof r.manifest === "object" && "part" in r.manifest ? r.manifest.part : null;
    options.recorder?.start(r, Date.now() - r.elapsedMs, false);
    if (typeof part === "string") {
      finishedParts++;
      options.recorder?.finishUnit(r, part, verdictFor(r.execution, stdout), finishedParts, state.parts?.length ?? null);
    } else {
      options.recorder?.finish(r);
    }
    profileAttempt(r, work === null ? [] : [[workRole, work]]);
  };
  const publish = (part: string | null, attempt: string, exitStatus: number, stdout: Buffer, stderr: Buffer,
      work: Buffer | null, elapsedMs: number, cpu: Cpu): void => {
    if (replaying !== null && ineligible === null)
      replaying.publishFinished(call.stage, keyOf(part), { input: partInput(bound.manifest, part), exitStatus, stdout,
        stderr, outputs: work === null ? [] : [[workRole, work]], measurement: { attempt, elapsedMs, limitMs: options.limitMs, cpu } });
  };
  // A part's stored result or timeout observation.
  const lookup = (part: string | null): WorkerPart | null => {
    if (replaying === null || forced) return null;
    const input = partInput(bound.manifest, part);
    const started = performance.now();
    const found = replaying.finished(call.stage, keyOf(part), input);
    if (found) {
      const stdout = text(found.result.stdout);
      const r = record(part, randomUUID(), null, "replayed", found.result.exitStatus, performance.now() - started,
        found.result.measurement.cpu, { lookupMs: found.lookupMs, validationMs: found.validationMs,
          materializationMs: 0, stored: found.result.measurement });
      finishRecord(r, found.result.outputs.find(([role]) => role === workRole)?.[1] ?? null, part === null ? null : stdout);
      return { part, execution: "replayed", status: found.result.exitStatus, stdout,
        stderr: text(found.result.stderr), error: undefined, record: r };
    }
    const observed = retryingTimeouts() ? null
      : replaying.timeout(call.stage, keyOf(part), input, options.limitMs, policy);
    if (!observed) return null;
    const { observation } = observed;
    const r = record(part, randomUUID(), null, "timeout-replayed", null, performance.now() - started, observation.cpu,
      { lookupMs: observed.lookupMs, validationMs: 0, materializationMs: 0, stored: { attempt: observation.attempt,
        elapsedMs: observation.elapsedMs, limitMs: observation.limitMs, cpu: observation.cpu } });
    finishRecord(r, null);
    return { part, execution: "timeout-replayed", status: null, stdout: "", stderr: "", error: undefined, record: r };
  };
  const state: { preparation: WorkerPart | null; parts: string[] | null; results: Map<string, WorkerPart> } =
    { preparation: null, parts: null, results: new Map() };
  // Everything the store holds: the preparation, then the parts it names.
  const lookUpAll = (): void => {
    state.preparation ??= lookup(null);
    const p = state.preparation;
    if (state.parts === null && p !== null && p.execution === "replayed" && p.status === 0) state.parts = protocol.parts(p.stdout);
    for (const part of state.parts ?? []) if (!state.results.has(part)) {
      const found = lookup(part);
      if (found) state.results.set(part, found);
    }
  };
  const done = (): boolean => state.preparation !== null &&
    (state.preparation.status !== 0 || (state.parts ?? []).every((p) => state.results.has(p)) && state.parts !== null);
  const slices = { physicalChecks: 0, executed: 0, replayed: 0, proposalsExecuted: 0, proposalsReplayed: 0 };
  const result = (starts: number): WorkerRun => {
    if (state.preparation === null) throw Error("a worker stage ended without its preparation");
    return { preparation: state.preparation, parts: (state.parts ?? []).flatMap((p) => state.results.get(p) ?? []), starts, slices };
  };
  const progress = (): number => (state.preparation === null ? 0 : 1) + state.results.size;
  lookUpAll();
  if (done()) return result(0);
  // One process at a time executes a worker within the store: another's
  // execution is waited for while it publishes parts, and they replay.
  let release: (() => void) | null = null;
  try {
    if (replaying !== null && !forced) {
      const workerKey = sha256(canonical({ worker: bound.manifest }));
      let seen = progress(), since = performance.now();
      for (;;) {
        const claimed = replaying.claim(call.stage, workerKey);
        // Recheck after acquiring: the preceding owner may have published.
        lookUpAll();
        if (done()) {
          if (claimed !== "held") claimed();
          return result(0);
        }
        if (claimed !== "held") {
          release = claimed;
          break;
        }
        if (progress() !== seen) {
          seen = progress();
          since = performance.now();
        }
        if (performance.now() - since > claimWaitMs(options.limitMs))
          throw Error(`stage claim deadline exceeded for ${call.stage}: no part published within ${claimWaitMs(options.limitMs)} ms`);
        Atomics.wait(pause, 0, 0, claimPollMs);
      }
    }
    ineligible ??= codeFailure(processCode);
    // The parts to request: those without a result, in order; null where
    // the preparation is not known, every part.
    let pending: string[] | null = state.parts === null ? null : state.parts.filter((p) => !state.results.has(p));
    for (let starts = 1; ; starts++) {
      const outcome = runWorker(pending);
      if (outcome === "ended") return result(starts);
      pending = outcome;
    }
  } finally {
    release?.();
  }

  /** One worker process asked for `pending`: "ended" where the stage's
   * result is complete or failed, or the parts still to request after a part
   * over its limit. */
  function runWorker(pending: string[] | null): "ended" | string[] {
    const directory = executionDirectory(call.stage);
    const started = performance.now();
    // The runner's own limit, a bound the driver's clock stays within: the
    // preparation and every part requested at the limit each.
    const backstop = Math.min((options.limitMs + (fineClock ? options.limitMs + claimWaitMs(options.limitMs) : 0)) *
      ((pending?.length ?? 1000) + 2), 2 ** 31 - 1);
    const running = startProcess(bound, directory, backstop, Buffer.from(protocol.request(pending) + "\n"));
    let fine = fineClock;
    let slice: { input: string; key: string; hit: boolean; proposal: boolean; probe: boolean; started: number } | null = null;
    const claim: { release: (() => void) | null } = { release: null };
    const decoder = new StringDecoder("utf8");
    let scheduled = false;
    options.recorder?.starting(call.stage);
    let ended = false;
    try {
      let asked = pending;
      let prepared = false, index = 0, pieceStart = started, buffered = "", stopped = false, killAt = Infinity;
      let claimMs = 0;
      let physicalStart: number | null = null;
      let lastCpu = { userMs: 0, systemMs: 0 };
      let lastWork: Buffer | null = null;
      // A piece whose program was not read as its line arrived (the program
      // ending at once after its last line): its record waits for the
      // runner's account at the end.
      const held: { unread: { r: AttemptRecord; work: Buffer | null; stdout: string | null; publish: (cpu: Cpu) => void } | null } = { unread: null };
      /** The piece the worker is in: the preparation (null), a requested
       * part, or none (undefined) once every one is answered. */
      const current = (): string | null | undefined => !prepared ? null : asked !== null && index < asked.length ? asked[index] : undefined;
      const measure = (now: number, end: Cpu | null): { cpu: Cpu; work: Buffer | null } => {
        const c = end === null ? running.cpu() : "userMs" in end ? end : null;
        const cpu: Cpu = c === null ? end ?? { unavailable: "the worker's program was not read" }
          : { userMs: Math.max(0, c.userMs - lastCpu.userMs), systemMs: Math.max(0, c.systemMs - lastCpu.systemMs),
            peakBytes: c.peakBytes, covers: "the worker's program over this part" };
        if (c !== null) lastCpu = c;
        const output = profileDirectory() === null ? null : running.output(workRole);
        const work = output === null ? null : workBetween(lastWork, output, (now - pieceStart) * 1e6);
        lastWork = output;
        return { cpu, work };
      };
      const answer = (line: string): void => {
        const part = current();
        if (part === undefined) throw Error("a worker answered more parts than it was asked");
        const now = performance.now();
        const { cpu, work } = measure(now, null);
        const attempt = randomUUID();
        const r = record(part, attempt, directory, "executed", 0, now - pieceStart, cpu, null);
        if (part === null) {
          const named = protocol.parts(line);
          if (state.parts !== null && canonical(state.parts) !== canonical(named))
            throw Error("a worker's preparation names other parts than the stored preparation");
          state.parts = named;
          asked ??= named.filter((p) => !state.results.has(p));
          prepared = true;
          if (state.preparation !== null && state.preparation.status === 0 && state.preparation.stdout !== line + "\n")
            throw Error("a worker's preparation line differs from the stored preparation");
          state.preparation ??= { part: null, execution: "executed", status: 0, stdout: line + "\n", stderr: "",
            error: undefined, record: r };
        } else {
          if (protocol.partOf(line) !== part) throw Error(`a worker answered ${protocol.partOf(line)} for ${part}`);
          state.results.set(part, { part, execution: "executed", status: 0, stdout: line + "\n", stderr: "",
            error: undefined, record: r });
          index++;
        }
        const elapsedMs = now - pieceStart;
        // A restarted worker prepares again: its preparation is published
        // once, by the worker that first computed it, and checked equal here.
        const again = part === null && state.preparation !== null && state.preparation.record.attempt !== attempt;
        const publishAt = (measured: Cpu): void => {
          if (!again) publish(part, attempt, 0, Buffer.from(line + "\n"), Buffer.alloc(0), work, elapsedMs, measured);
        };
        if (held.unread !== null) {
          held.unread.publish(held.unread.r.cpu);
          finishRecord(held.unread.r, held.unread.work, held.unread.stdout);
        }
        held.unread = null;
        const partStdout = part === null ? null : line;
        if ("unavailable" in cpu) held.unread = { r, work, stdout: partStdout, publish: publishAt };
        else {
          publishAt(cpu);
          finishRecord(r, work, partStdout);
        }
        claimMs = 0;
        physicalStart = null;
        pieceStart = now;
        const next = current();
        if (next !== undefined) options.recorder?.starting(call.stage, next);
      };
      const workerLine = (line: string): void => {
        if (!fine || !prepared) return answer(line);
        if (!scheduled) {
          if (!line.startsWith("slice-order ")) {
            // Workers implementing the single-line protocol answer in request order.
            fine = false;
            return answer(line);
          }
          const order: unknown = JSON.parse(line.slice("slice-order ".length));
          if (!Array.isArray(order) || !order.every((v: unknown): v is string => typeof v === "string") ||
              canonical([...order].sort()) !== canonical([...(asked ?? [])].sort())) throw Error("wrong slice schedule");
          asked = order;
          scheduled = true;
          return;
        }
        if (typeof current() !== "string") throw Error("unexpected slice after the requested units");
        if (line.startsWith("slice-verdict ") && slice === null)
          return answer(line.slice("slice-verdict ".length));
        if (physicalStart !== null) throw Error("expected the physical verdict");
        if (["slice-lookup check-slice", "slice-lookup propose-slice", "slice-lookup probe-check-slice"].includes(line)) {
          if (slice !== null) throw Error("overlapping slice operations");
          const probe = line === "slice-lookup probe-check-slice";
          const proposal = line !== "slice-lookup check-slice";
          const digests = sliceDigests(join(directory, "slice-input"));
          const describe = (operation: string, resume?: string): string =>
            canonical({ operation, implementation: bound.sliceImplementation, ...digests,
              ...(resume === undefined ? {} : { resume: sha256(resume) }) });
          const checkInput = describe("check-slice");
          const proposalInput = describe("propose-slice");
          let input = proposal && !probe ? proposalInput : checkInput;
          let key = sha256(input);
          const started = performance.now();
          const active = ineligible === null ? replaying : null;
          let found = forced ? null : active?.finished(call.stage, key, input);
          if (active && !forced && !found && !probe) {
            // Both operations compute the same proposal. One claim covers
            // the pair, including the lookup after the preceding publication.
            const claimKey = sha256(checkInput);
            for (;;) {
              const owner = active.claim(call.stage, claimKey);
              if (owner !== "held") claim.release = owner;
              found = active.finished(call.stage, key, input);
              if (found || claim.release) break;
              if (claimMs >= claimWaitMs(options.limitMs)) throw Error("slice claim deadline exceeded");
              const waiting = performance.now();
              Atomics.wait(pause, 0, 0, claimPollMs);
              claimMs += performance.now() - waiting;
            }
          }
          let reply = "null";
          let checked = false;
          if (!found && active && !forced) {
            const wantsCheck = !proposal || probe;
            const otherInput = wantsCheck ? proposalInput : checkInput;
            const other = active.finished(call.stage, sha256(otherInput), otherInput);
            if (other?.result.exitStatus) throw Error("invalid stored slice exit status");
            if (other && wantsCheck) {
              const resume = `{"resume":${text(other.result.stdout)}}`;
              input = describe("check-slice", resume);
              key = sha256(input);
              found = active.finished(call.stage, key, input);
              if (!probe) reply = resume;
            } else if (other) {
              checked = true;
              reply = `{"checked":${text(other.result.stdout)}}`;
            }
          }
          if (found?.result.exitStatus) throw Error("invalid stored slice exit status");
          slice = { input, key, hit: !!found || checked, probe, proposal, started };
          const tmp = join(directory, "slice-reply.tmp");
          writeFileSync(tmp, found ? found.result.stdout : reply);
          renameSync(tmp, join(directory, "slice-reply"));
          return;
        }
        if (slice?.probe && !slice.hit) {
          if (line !== "slice-skip") throw Error("a probe miss must end before proposal planning");
          slice = null;
          return;
        }
        const freshPhysical = line.startsWith("slice-result-physical ");
        const physical = freshPhysical || line === "slice-physical";
        if (!slice || (physical ? slice.proposal || (freshPhysical && slice.hit)
          : slice.hit ? line !== "slice-hit" : !line.startsWith("slice-result ")))
          throw Error("unexpected slice response");
        if (!slice.hit && (!physical || freshPhysical) && replaying && ineligible === null) {
          replaying.publishFinished(call.stage, slice.key, { input: slice.input, exitStatus: 0,
            stdout: Buffer.from(line.slice(line.indexOf(" ") + 1)), stderr: Buffer.alloc(0), outputs: [],
            measurement: { attempt: randomUUID(), elapsedMs: performance.now() - slice.started,
              limitMs: options.limitMs, cpu: { unavailable: "included in the worker part" } } });
        }
        if (physical) {
          // The published result supplies its proposals. The physical
          // diagnostic has its own time limit within this file's part.
          physicalStart = performance.now();
          slices.physicalChecks++;
          slices.executed++;
        } else if (slice.proposal) {
          if (slice.hit) slices.proposalsReplayed++;
          else slices.proposalsExecuted++;
        } else if (slice.hit) slices.replayed++;
        else slices.executed++;
        claim.release?.();
        claim.release = null;
        slice = null;
      };
      // Read lines as they arrive; stop the worker where a piece, or its end
      // after the last line, outlasts its limit, timed from the line before.
      // After the SIGKILL, the runner's report is waited for `lostMs`: a
      // runner that never reports its end (killed, or its program's end
      // missed) is a tool failure of the piece the worker was in.
      let lostAt = Infinity, lost = false;
      for (;;) {
        ended = running.ended();
        buffered += decoder.write(running.readOutput());
        for (let nl = buffered.indexOf("\n"); nl >= 0; nl = buffered.indexOf("\n")) {
          const line = buffered.slice(0, nl);
          buffered = buffered.slice(nl + 1);
          if (!stopped) workerLine(line);
        }
        if (ended) break;
        const now = performance.now();
        if (!stopped && now - (physicalStart ?? (pieceStart + claimMs)) > options.limitMs) {
          stopped = true;
          running.signal("SIGTERM");
          killAt = now + 2_000;
        } else if (now > killAt) {
          running.signal("SIGKILL");
          killAt = Infinity;
          lostAt = now + lostMs;
        } else if (now > lostAt) {
          lost = true;
          ended = true;
          break;
        }
        Atomics.wait(pause, 0, 0, workerPollMs);
      }
      const end = running.finish();
      if (lost) end.error = Error(`the stage runner reported no end ${lostMs} ms after its kill`);
      const now = performance.now();
      const part = current();
      if (held.unread !== null) {
        // The runner's account of the program's CPU time beyond the last
        // piece read.
        const late = held.unread;
        const total = end.cpu;
        late.r.cpu = "userMs" in total ? { userMs: Math.max(0, total.userMs - lastCpu.userMs),
          systemMs: Math.max(0, total.systemMs - lastCpu.systemMs), peakBytes: total.peakBytes,
          covers: "the worker's program over this part and its end" } : total;
        if ("userMs" in total) lastCpu = total;
        late.publish(late.r.cpu);
        finishRecord(late.r, late.work, late.stdout);
        held.unread = null;
      }
      const { cpu, work } = measure(now, end.cpu);
      const stderr = text(end.stderrBytes);
      if (part === undefined && end.status === 0 && end.error === undefined && end.signal === null) return "ended";
      const attempt = randomUUID();
      if ((stopped && !lost && part !== undefined) || end.exceeded !== null) {
        // A piece over its time or memory limit: that piece alone; a timeout
        // is published, a memory failure nowhere. A worker stopped after its
        // last line, or whose runner reported no end, failed.
        const execution: Execution = stopped ? "timed-out" : "failed";
        const r = record(part ?? null, attempt, directory, execution, null, now - pieceStart, cpu, null);
        if (stopped && replaying !== null && ineligible === null)
          replaying.publishTimeout(call.stage, keyOf(part ?? null), { input: partInput(bound.manifest, part ?? null), attempt,
            elapsedMs: now - pieceStart, limitMs: options.limitMs, policy, cpu });
        finishRecord(r, work);
        const over: WorkerPart = { part: part ?? null, execution, status: null, stdout: "", stderr,
          error: stopped ? undefined : end.error, record: r };
        if (part === null || part === undefined) {
          state.preparation ??= over;
          return "ended";
        }
        state.results.set(part, over);
        const rest = (asked ?? []).slice(index + 1);
        return rest.length === 0 ? "ended" : rest;
      }
      const refusal = bound.protocol.refusal;
      if (part === null && refusal !== null && end.status === refusal.status && end.error === undefined &&
          end.signal === null && stderr.startsWith(refusal.prefix) && stderr.trim().split("\n").at(-1) === "end of refusal") {
        // The preparation refused: its refusal record is its result.
        const r = record(null, attempt, directory, "executed", end.status, now - pieceStart, cpu, null);
        publish(null, attempt, end.status, Buffer.alloc(0), end.stderrBytes, work, now - pieceStart, cpu);
        finishRecord(r, work);
        state.preparation = { part: null, execution: "executed", status: end.status, stdout: "", stderr, error: undefined, record: r };
        return "ended";
      }
      // Any other end: an operational failure of the piece it was in.
      const r = record(part ?? null, attempt, directory, "failed", end.status, now - pieceStart, cpu, null);
      finishRecord(r, work);
      const failure: WorkerPart = { part: part ?? null, execution: "failed", status: end.status, stdout: "", stderr,
        error: end.error ?? Error(end.signal !== null ? `killed by ${end.signal}` : `exited with status ${end.status}` +
          `${part === undefined ? " after its parts" : ""}: ${stderr.trim().split("\n")[0] || "no output"}`), record: r };
      if (part === null || part === undefined) state.preparation = failure;
      else state.results.set(part, failure);
      return "ended";
    } finally {
      if (!ended) {
        running.signal("SIGKILL");
        for (let waited = 0; !running.ended() && waited < 400; waited++) Atomics.wait(pause, 0, 0, workerPollMs);
        running.finish();
      }
      claim.release?.();
      rmSync(directory, { recursive: true, force: true });
    }
  }
}

/** Whether an attempt ran its stage: executed, timed out or failed, not
 * replayed. */
export const ran = (record: AttemptRecord): boolean =>
  record.execution === "executed" || record.execution === "timed-out" || record.execution === "failed";

/** This process's control operations: how many executed and how many
 * replayed, and the wall time of those that executed. */
export const controlOperations: { executed: number; replayed: number; elapsedMs: number } =
  { executed: 0, replayed: 0, elapsedMs: 0 };

/** A control's run of the operation it tests (STAGE-STORE.md, "Controls"):
 * an invocation like any other, replayed where the store holds a finished
 * result for its key, and required to have run or to have replayed
 * that result; a replayed timeout is no run. */
export function tested(call: ProcessCall, limitMs: number = 30_000): Invoked {
  const invoked = invokeProcess(call, { limitMs, force: false, recorder: null });
  const { execution } = invoked.record;
  if (execution === "replayed") controlOperations.replayed++;
  else if (ran(invoked.record)) {
    controlOperations.executed++;
    controlOperations.elapsedMs += invoked.record.elapsedMs;
  } else throw Error(`control: ${call.stage} neither ran nor replayed a finished result (${execution})`);
  return invoked;
}

// ---------------------------------------------------------------------------
// In-process stages

/** The observations of a stored observed entry whose description is exactly
 * `manifest` with them, read field by field; null for any other entry. */
function storedObservations(input: string, manifest: { readonly [key: string]: Canonical }): Observation[] | null {
  let parsed: unknown;
  try {
    parsed = JSON.parse(input);
  } catch {
    return null;
  }
  const listed = typeof parsed === "object" && parsed !== null && "observations" in parsed ? parsed.observations : null;
  if (!Array.isArray(listed)) return null;
  const observations: Observation[] = [];
  for (const o of listed) {
    if (!Array.isArray(o) || o.length !== 3) return null;
    const [operation, path, answer]: unknown[] = o;
    if (!isOperation(operation) || typeof path !== "string" || !(answer === null || typeof answer === "string")) return null;
    observations.push([operation, path, answer]);
  }
  return observedInput(manifest, observations) === input ? observations : null;
}

/** The CPU time of in-process attempts, each attempt's own: a nested
 * attempt's time is its own and not its enclosing attempt's. Each attempt is
 * a frame of a stack. Its pipeline time is the process's (`process.cpuUsage`)
 * over the attempt but its nested attempts'. The compiler processes' time
 * goes to the innermost attempt running: a compiler process outlives an attempt where its
 * session is retained (`tools/declaration-session.mts`), so each is read by
 * the runner (`stage-runner --cpu`) at the start and end of each interval in
 * which the attempt is the innermost one, when it starts (from zero) and just before
 * it ends (`compiler-processes.mts`); the attempt adds the differences. A
 * process is named by its generation, which a reused process id does not
 * repeat. */
type Sample = { userMs: number; systemMs: number; peakBytes: number };
type Frame = {
  started: number;
  cpu: NodeJS.CpuUsage;
  /** The pipeline time of the attempts nested in this one, in microseconds. */
  nested: { user: number; system: number };
  userMs: number; systemMs: number; peakBytes: number | null; counted: number; unread: number;
  /** Each compiler's reading at the start of the current interval. */
  baseline: Map<number, Sample | null>;
  ended: boolean;
};
const frames: Frame[] = [];
/** A compiler process's CPU time and lifetime peak memory so far, or null
 * where it is not read. */
let failingReadings: number = 0;
/** Tests only: the next `count` readings are not taken. */
export function failCompilerReadingsForTests(count: number): void {
  failingReadings = count;
}
function sample(compiler: LiveCompiler): Sample | null {
  if (failingReadings > 0) {
    failingReadings--;
    return null;
  }
  const p = spawnSync(runnerBuild, ["--cpu", String(compiler.pid)], { encoding: "utf8" });
  const used = p.status === 0 ? /^cpu (\d+) (\d+) (\d+)\n$/.exec(p.stdout) : null;
  return used ? { userMs: Number(used[1]) / 1000, systemMs: Number(used[2]) / 1000, peakBytes: Number(used[3]) } : null;
}
const zero: Sample = { userMs: 0, systemMs: 0, peakBytes: 0 };
/** For the controls: by compiler generation, the CPU time the attempts
 * counted, and the process's last reading as it ended, its lifetime's. */
export const compilerAccounts: Map<number, { countedMs: number; lifetimeMs: number | null }> = new Map();
const accountOf = (generation: number): { countedMs: number; lifetimeMs: number | null } => {
  const account = compilerAccounts.get(generation) ?? { countedMs: 0, lifetimeMs: null };
  compilerAccounts.set(generation, account);
  return account;
};
/** Add a compiler's time between `from` and `to` to an attempt. */
function count(frame: Frame, generation: number, from: Sample | null, to: Sample | null): void {
  frame.counted++;
  if (from === null || to === null) {
    frame.unread++;
    return;
  }
  frame.userMs += to.userMs - from.userMs;
  frame.systemMs += to.systemMs - from.systemMs;
  frame.peakBytes = Math.max(frame.peakBytes ?? 0, to.peakBytes);
  accountOf(generation).countedMs += to.userMs - from.userMs + to.systemMs - from.systemMs;
}
/** The running compilers' readings. */
const readings = (): Map<number, Sample | null> =>
  new Map(liveCompilers().map((compiler) => [compiler.generation, sample(compiler)]));
/** End a frame's interval at `now` (a process that ended unannounced has no
 * reading, and counts as not read), or begin one. */
function closeInterval(frame: Frame, now: Map<number, Sample | null>): void {
  for (const [generation, from] of frame.baseline) count(frame, generation, from, now.get(generation) ?? null);
  frame.baseline.clear();
}
function openInterval(frame: Frame, now: Map<number, Sample | null>): void {
  frame.baseline = new Map(now);
}
/** The innermost attempt running. */
const counting = (): Frame | undefined => frames.at(-1);
observeCompilers({
  started: (compiler: LiveCompiler): void => {
    counting()?.baseline.set(compiler.generation, zero);
  },
  ending: (compiler: LiveCompiler): void => {
    const top = counting();
    if (!top || !top.baseline.has(compiler.generation)) return;
    const last = sample(compiler);
    accountOf(compiler.generation).lifetimeMs = last && last.userMs + last.systemMs;
    count(top, compiler.generation, top.baseline.get(compiler.generation) ?? null, last);
    top.baseline.delete(compiler.generation);
  },
});
/** An attempt's frame begun: its clocks started, then the interval of the
 * attempt it interrupts ended and its own begun at the same readings, where
 * a compiler runs. */
function beginFrame(): Frame {
  const frame: Frame = { started: performance.now(), cpu: process.cpuUsage(), nested: { user: 0, system: 0 },
    userMs: 0, systemMs: 0, peakBytes: null, counted: 0, unread: 0, baseline: new Map(), ended: false };
  const now = readings();
  const top = counting();
  if (top) closeInterval(top, now);
  openInterval(frame, now);
  frames.push(frame);
  return frame;
}
/** An attempt's frame ended: its interval closed and the enclosing attempt's
 * resumed at the same readings, and told of this attempt's pipeline time; the
 * attempt's own pipeline time, in microseconds. */
function endFrame(frame: Frame): NodeJS.CpuUsage {
  frame.ended = true;
  const at = frames.lastIndexOf(frame);
  if (at >= 0) frames.splice(at, 1);
  const now = readings();
  closeInterval(frame, now);
  const resumed = counting();
  if (resumed) openInterval(resumed, now);
  const inclusive = process.cpuUsage(frame.cpu);
  const parent = frames.at(-1);
  if (parent) {
    parent.nested.user += inclusive.user;
    parent.nested.system += inclusive.system;
  }
  return { user: inclusive.user - frame.nested.user, system: inclusive.system - frame.nested.system };
}

/** Run an in-process stage through its adapter (`bindInProcess`,
 * `runInProcess`), recording its attempt: an exception it throws is an
 * operational failure, recorded and thrown on. A replay-eligible invocation
 * of a replayed stage with a codec replays and publishes as a process stage
 * does. An observed stage replays a referenced entry whose observations hold
 * now, and is published where they are complete. */
export function invokeInProcess<T>(call: InProcessCall<T>, options: { force: boolean; recorder: Recorder | null }):
    { value: T; record: AttemptRecord } {
  const frame = beginFrame();
  enclosing.push(options);
  try {
    return attemptInProcess(call, options, frame);
  } finally {
    enclosing.pop();
    if (!frame.ended) endFrame(frame);
  }
}
/** The options of the in-process invocations running, innermost last. */
const enclosing: { force: boolean; recorder: Recorder | null }[] = [];
/** An in-process stage invoked while another runs, a parse's module stage:
 * forced where the enclosing invocation is, and recorded by its recorder. */
export function invokeNested<T>(call: InProcessCall<T>): { value: T; record: AttemptRecord } {
  return invokeInProcess(call, enclosing.at(-1) ?? { force: false, recorder: null });
}
function attemptInProcess<T>(call: InProcessCall<T>, options: { force: boolean; recorder: Recorder | null },
    frame: Frame): { value: T; record: AttemptRecord } {
  const attempt = randomUUID();
  const started = frame.started;
  const startedAt = Date.now();
  const store = currentStore();
  const forced = options.force || store === null;
  const { manifest, input, identityFailure } = bindInProcess(call);
  let ineligible = identityFailure();
  // An observed stage's manifest here is its pre-key's; its key is known
  // once its observations are.
  let key = ineligible === null ? sha256(input) : null;
  let recorded: Canonical = manifest;
  // The attempt's own record, at its end; the start event's, `interrupted`,
  // ends no frame.
  const record = (execution: Execution, replay: Replay | null): AttemptRecord => {
    const used = execution === "interrupted" ? process.cpuUsage(frame.cpu) : endFrame(frame);
    const measured: Cpu = frame.unread > 0
      ? { unavailable: `${frame.unread} of the attempt's ${frame.counted} compiler process readings were not read` }
      : { userMs: used.user / 1000 + frame.userMs, systemMs: used.system / 1000 + frame.systemMs,
        peakBytes: frame.peakBytes,
        covers: frame.counted > 0 ? "the pipeline's process and the compiler processes running during it"
          : "the pipeline's process" };
    return {
      attempt, stage: call.stage, key, ineligible, manifest: recorded, context: null, forced, limitMs: null, execution,
      exitStatus: null, elapsedMs: performance.now() - started, cpu: replay ? replay.stored.cpu : measured, replay,
    };
  };
  options.recorder?.start(record("interrupted", null), startedAt);
  const replaying = key !== null && store !== null && call.codec && replayedStages.has(call.stage)
    ? { key, store, codec: call.codec } : null;
  if (replaying && !forced) {
    const candidates = call.observed ? replaying.store.candidates("observed", call.stage, replaying.key) : [replaying.key];
    for (const candidate of candidates) {
      const found = replaying.store.finished(call.stage, candidate, call.observed ? null : input);
      if (!found) continue;
      let validationMs = found.validationMs;
      if (call.observed) {
        const validating = performance.now();
        const observations = storedObservations(found.result.input, manifest);
        // A named input's read answers as the invocation's own input does;
        // every other observation as the file system does now.
        const inputs = call.observed.inputs;
        const holds = observations !== null &&
          observations.every(([o, name, answer]) => o !== "input" || (inputs !== undefined && inputs(name) === answer)) &&
          observationsHold(observations.filter(([o]) => o !== "input"));
        validationMs += performance.now() - validating;
        if (!holds) continue;
        // The replayed value depends on the inputs it read, as an executed one
        // does: a process cache computing it keeps none.
        for (const [o, name] of observations) if (o === "input") inputRead(name);
        key = candidate;
        recorded = { ...manifest, observations: observations.length };
      }
      const materializing = performance.now();
      const value = replaying.codec.decode(found.result.stdout);
      const done = record("replayed", { lookupMs: found.lookupMs, validationMs,
        materializationMs: performance.now() - materializing, stored: found.result.measurement });
      options.recorder?.finish(done);
      profileAttempt(done, []);
      return { value, record: done };
    }
  }
  let ran: ReturnType<typeof runInProcess<T>>;
  try {
    ran = runInProcess(call);
  } catch (error) {
    options.recorder?.finish(record("failed", null));
    throw error;
  }
  const { value, observations, incomplete } = ran;
  if (incomplete !== null) {
    ineligible ??= incomplete;
    key = null;
  }
  ineligible ??= identityFailure();
  if (ineligible !== null) key = null;
  let fullInput = input;
  if (call.observed && key !== null) {
    fullInput = observedInput(manifest, observations);
    key = sha256(fullInput);
    recorded = { ...manifest, observations: observations.length };
  }
  const done = record("executed", null);
  if (replaying && key !== null) {
    const result: StoredResult = { input: fullInput, exitStatus: 0, stdout: replaying.codec.encode(value),
      stderr: Buffer.alloc(0), outputs: [], measurement: { attempt, elapsedMs: done.elapsedMs, limitMs: null, cpu: done.cpu } };
    replaying.store.publishFinished(call.stage, key, result);
    if (call.observed) replaying.store.reference("observed", call.stage, replaying.key, key);
  }
  options.recorder?.finish(done);
  profileAttempt(done, []);
  return { value, record: done };
}

// ---------------------------------------------------------------------------
// Records read back

/** Decode a manifest's JSON values. */
function readCanonical(value: unknown): Canonical {
  if (value === null || typeof value === "string" || typeof value === "boolean") return value;
  if (typeof value === "number" && Number.isFinite(value)) return value;
  if (Array.isArray(value)) return value.map((entry: unknown) => readCanonical(entry));
  if (typeof value === "object") {
    const fields: { [key: string]: unknown } = { ...value };
    return Object.fromEntries(Object.entries(fields).map(([key, entry]) => [key, readCanonical(entry)]));
  }
  throw Error("not a manifest JSON value");
}

/** An invocation record a run wrote, read field by field. */
export function readAttemptRecord(value: unknown): AttemptRecord {
  const fail = (): never => {
    throw Error(`not an attempt record: ${JSON.stringify(value)?.slice(0, 200)}`);
  };
  if (typeof value !== "object" || value === null) return fail();
  const v: { [key: string]: unknown } = { ...value };
  const fields = ["attempt", "stage", "key", "ineligible", "manifest", "context", "forced", "limitMs", "execution",
    "exitStatus", "elapsedMs", "cpu", "replay"];
  if (Object.keys(v).sort().join() !== [...fields].sort().join()) return fail();
  const nullableString = (x: unknown): x is string | null => x === null || typeof x === "string";
  const nullableNumber = (x: unknown): x is number | null => x === null || typeof x === "number";
  const { attempt, stage, key, ineligible, forced, limitMs, execution, exitStatus, elapsedMs } = v;
  const manifest = readCanonical(v["manifest"]);
  const found = executions.find((e) => e === execution);
  const measured = readMeasurement({ attempt: "", elapsedMs: 0, limitMs: null, cpu: v["cpu"] });
  if (typeof attempt !== "string" || !isStageName(stage) || !nullableString(key) || !nullableString(ineligible) ||
      typeof forced !== "boolean" || !nullableNumber(limitMs) || found === undefined ||
      !nullableNumber(exitStatus) || typeof elapsedMs !== "number" || !measured)
    return fail();
  const c = v["context"];
  let context: AttemptRecord["context"] = null;
  if (c !== null) {
    const f: { [key: string]: unknown } = typeof c === "object" && c !== null ? { ...c } : fail();
    const { program, directory } = f;
    if (Object.keys(f).sort().join() !== "directory,program" || typeof program !== "string" ||
        typeof directory !== "string")
      return fail();
    context = { program, directory };
  }
  const r = v["replay"];
  let replay: Replay | null = null;
  if (r !== null) {
    const f: { [key: string]: unknown } = typeof r === "object" && r !== null ? { ...r } : fail();
    const { lookupMs, validationMs, materializationMs } = f;
    const stored = readMeasurement(f["stored"]);
    if (Object.keys(f).sort().join() !== "lookupMs,materializationMs,stored,validationMs" ||
        typeof lookupMs !== "number" || typeof validationMs !== "number" || typeof materializationMs !== "number" ||
        !stored)
      return fail();
    replay = { lookupMs, validationMs, materializationMs, stored };
  }
  return { attempt, stage, key, ineligible, manifest, context, forced, limitMs, execution: found, exitStatus, elapsedMs,
    cpu: measured.cpu, replay };
}

/** The attempts of a run's invocation log (`Recorder`), in order; an attempt
 * started and never recorded is `interrupted`. */
export function readInvocationLog(file: string): AttemptRecord[] {
  const bytes = readOrAbsent(file);
  if (bytes === null) return [];
  const records: AttemptRecord[] = [];
  const open = new Map<string, number>();
  for (const line of bytes.toString("utf8").split("\n")) {
    if (line === "") continue;
    const event: unknown = JSON.parse(line);
    if (typeof event !== "object" || event === null) throw Error(`not an invocation event: ${line.slice(0, 200)}`);
    const e: { [key: string]: unknown } = { ...event };
    if (e["event"] === "start" && Object.keys(e).sort().join() === "event,record,startedAt" && typeof e["startedAt"] === "number" && Number.isFinite(e["startedAt"])) {
      const record = readAttemptRecord(e["record"]);
      open.set(record.attempt, records.length);
      records.push({ ...record, execution: "interrupted",
        elapsedMs: Math.max(record.elapsedMs, Date.now() - e["startedAt"]),
        cpu: { unavailable: "the attempt was interrupted" } });
    } else if (e["event"] === "end" && Object.keys(e).sort().join() === "event,record") {
      const record = readAttemptRecord(e["record"]);
      const at = open.get(record.attempt);
      if (at !== undefined) {
        records[at] = record;
        open.delete(record.attempt);
      } else records.push(record);
    } else throw Error(`not an invocation event: ${line.slice(0, 200)}`);
  }
  return records;
}

if (import.meta.filename === resolve(process.argv[1] ?? "") && (process.argv[2] === "clean" || process.argv[2] === "evict")) {
  const store = currentStore();
  if (!store) {
    process.stderr.write(`TSCERT_STAGE_STORE is off: there is no store to ${process.argv[2]}\n`);
    process.exitCode = 2;
  } else if (process.argv[2] === "clean") {
    const options = process.argv.slice(3);
    const forget = options.map((o) => /^--forget-host=(.+)$/.exec(o)?.[1]);
    if (forget.some((h) => h === undefined)) {
      process.stderr.write(`usage: node pipeline/stages.mts clean [--forget-host=<host>]…\n`);
      process.exitCode = 2;
    } else {
      store.clean(forget.filter((h) => h !== undefined));
      process.stdout.write(`cleaned ${store.root}\n`);
    }
  } else {
    const pass = store.evictionPass(storeBudget());
    process.stdout.write(pass ? JSON.stringify(pass) + "\n" : `another pass is running in ${store.root}\n`);
  }
}
