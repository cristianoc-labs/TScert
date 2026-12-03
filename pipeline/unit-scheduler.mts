// Cross-file per-SCC unit scheduler, persistent `--unit-worker 8` pool,
// content-addressed `"unit"` stage-store integration, and link-time row-table
// verification (docs/drafts/per-scc-interfaces.md).
import { randomUUID } from "node:crypto";
import { rmSync } from "node:fs";
import { availableParallelism } from "node:os";
import { StringDecoder } from "node:string_decoder";
import {
  bindUnitImplementation,
  canonical,
  codeFailure,
  decodeContractRead,
  executionDirectory,
  memoryLimitBytes,
  processCode,
  resourcePolicy,
  sha256,
  startPersistentProcess,
  text,
  verifier,
  type Canonical,
  type ContractRead,
  type PersistentProcess,
  type UnitImplementation,
} from "./stage-execution.mts";
import { claimWaitMs, currentStore, retryingTimeouts, type AttemptRecord, type Cpu, type Execution, type Recorder, type Replay, type UnitVerdict } from "./stages.mts";
import type { Store } from "./stage-store.mts";

// ---------------------------------------------------------------------------
// Strict JSON helpers (zero `any`, zero unchecked casts, lossless 64-bit integers)
// Lean's `ReplayKey` encodes `UInt64` (e.g. IEEE-754 `numLit` bit patterns like
// `4607182418800017408`) as bare JSON integers > Number.MAX_SAFE_INTEGER.
// Wrap unquoted integer tokens of >= 16 digits in a per-process nonce string
// before `JSON.parse`, and restore them verbatim when serializing wire JSON.

type JsonRecord = { readonly [key: string]: Canonical };

const u64Nonce = `__TSCERT_U64_${randomUUID().replaceAll("-", "")}_`;
const u64QuotePattern = new RegExp(`"${u64Nonce}(-?\\d{16,})"`, "g");
const hasLongIntPattern = /\d{16}/;

function protectLargeInts(raw: string): string {
  if (!hasLongIntPattern.test(raw)) return raw;
  const chunks: string[] = [];
  let last = 0;
  let i = 0;
  const n = raw.length;
  while (i < n) {
    const ch = raw[i];
    if (ch === "\"") {
      i++;
      while (i < n) {
        const c = raw[i];
        if (c === "\\") { i += 2; continue; }
        if (c === "\"") { i++; break; }
        i++;
      }
      continue;
    }
    if ((ch === "-" && i + 1 < n && raw[i + 1] >= "0" && raw[i + 1] <= "9") || (ch !== undefined && ch >= "0" && ch <= "9")) {
      const start = i;
      if (ch === "-") i++;
      const digitStart = i;
      while (i < n && raw[i] >= "0" && raw[i] <= "9") i++;
      const digits = i - digitStart;
      const next = raw[i];
      const isFloat = next === "." || next === "e" || next === "E";
      if (!isFloat && digits >= 16) {
        chunks.push(raw.slice(last, start), `"${u64Nonce}${raw.slice(start, i)}"`);
        last = i;
      } else if (isFloat) {
        while (i < n && /[0-9eE.+\-]/.test(raw[i] ?? "")) i++;
      }
      continue;
    }
    i++;
  }
  if (chunks.length === 0) return raw;
  chunks.push(raw.slice(last));
  return chunks.join("");
}

function stringifyWire(value: Canonical): string {
  const s = JSON.stringify(value);
  if (s === undefined) throw Error("non-JSON value");
  return s.includes(u64Nonce) ? s.replace(u64QuotePattern, "$1") : s;
}

const openBraceBuf = Buffer.from("{", "utf8");
const closeBraceBuf = Buffer.from("}", "utf8");
const closeBraceNlBuf = Buffer.from("}\n", "utf8");
const openBracketBuf = Buffer.from("[", "utf8");
const closeBracketBuf = Buffer.from("]", "utf8");
const commaBuf = Buffer.from(",", "utf8");

function jsonBuf(value: Canonical): Buffer {
  return Buffer.from(stringifyWire(value), "utf8");
}

function buildJsonObject(parts: readonly [string, Buffer][]): Buffer {
  const chunks: Buffer[] = [openBraceBuf];
  for (let i = 0; i < parts.length; i++) {
    const entry = parts[i];
    if (entry === undefined) continue;
    if (i > 0) chunks.push(commaBuf);
    chunks.push(Buffer.from(JSON.stringify(entry[0]) + ":", "utf8"), entry[1]);
  }
  chunks.push(closeBraceBuf);
  return Buffer.concat(chunks);
}

function buildJsonLine(parts: readonly [string, Buffer][]): Buffer {
  const chunks: Buffer[] = [openBraceBuf];
  for (let i = 0; i < parts.length; i++) {
    const entry = parts[i];
    if (entry === undefined) continue;
    if (i > 0) chunks.push(commaBuf);
    chunks.push(Buffer.from(JSON.stringify(entry[0]) + ":", "utf8"), entry[1]);
  }
  chunks.push(closeBraceNlBuf);
  return Buffer.concat(chunks);
}

function buildJsonArray(items: readonly Buffer[]): Buffer {
  if (items.length === 0) return Buffer.from("[]", "utf8");
  const chunks: Buffer[] = [openBracketBuf];
  for (let i = 0; i < items.length; i++) {
    const item = items[i];
    if (item === undefined) continue;
    if (i > 0) chunks.push(commaBuf);
    chunks.push(item);
  }
  chunks.push(closeBracketBuf);
  return Buffer.concat(chunks);
}

const isCanonicalList = (value: Canonical | undefined): value is readonly Canonical[] => Array.isArray(value);

function isJsonRecord(value: Canonical | undefined): value is JsonRecord {
  return value !== undefined && value !== null && typeof value === "object" && !isCanonicalList(value);
}

function isCanonical(value: unknown): value is Canonical {
  if (value === null || typeof value === "string" || typeof value === "boolean") return true;
  if (typeof value === "number") return Number.isFinite(value);
  if (Array.isArray(value)) return value.every(isCanonical);
  if (typeof value === "object") return Object.values(value).every(isCanonical);
  return false;
}

function parseJson(raw: string, what: string): Canonical {
  let value: unknown;
  try {
    value = JSON.parse(protectLargeInts(raw));
  } catch (error) {
    throw Error(`${what}: invalid JSON: ${error instanceof Error ? error.message : String(error)}`);
  }
  if (!isCanonical(value)) throw Error(`${what}: non-JSON value`);
  return value;
}

function asObject(value: Canonical | undefined, what: string): JsonRecord {
  if (!isJsonRecord(value)) throw Error(`${what}: expected object`);
  return value;
}

function asArray(value: Canonical | undefined, what: string): readonly Canonical[] {
  if (!isCanonicalList(value)) throw Error(`${what}: expected array`);
  return value;
}

function asString(value: Canonical | undefined, what: string): string {
  if (typeof value !== "string") throw Error(`${what}: expected string`);
  return value;
}

function asBool(value: Canonical | undefined, what: string): boolean {
  if (typeof value !== "boolean") throw Error(`${what}: expected boolean`);
  return value;
}

function asNumber(value: Canonical | undefined, what: string): number {
  if (typeof value !== "number") throw Error(`${what}: expected number`);
  return value;
}

function asStringArray(value: Canonical | undefined, what: string): string[] {
  return asArray(value, what).map((item, i) => asString(item, `${what}[${i}]`));
}

function asSpan(value: Canonical | undefined, what: string): [number, number] {
  const pair = asArray(value, what);
  if (pair.length !== 2) throw Error(`${what}: expected 2-element span`);
  return [asNumber(pair[0], `${what}[0]`), asNumber(pair[1], `${what}[1]`)];
}

// ---------------------------------------------------------------------------
// Wire types & decoders for `--unit-worker 8`

export type ModuleImportRef = {
  local: string;
  module: string;
  name: string;
  span: [number, number];
};

export type StatedInfo = {
  effect: Canonical;
  ensures: Canonical;
  guard: Canonical;
  parallelEligible: boolean;
};

export type InspectedUnit = {
  ref: Canonical;
  refKey: string;
  unitId: string;
  name: string;
  namePos: [number, number];
  localDeps: string[];
  initBindingsRead: string[];
  imports: ModuleImportRef[];
  stated: StatedInfo | null;
  async: boolean;
  generic: boolean;
  unboundFree: string[];
};

export function isInitUnitId(unitId: string): boolean {
  return unitId === "init" || unitId.startsWith("init:");
}

export type InspectedInitBinding = {
  name: string;
  written: boolean;
  ownedCell: boolean;
  bindingInterface: Canonical | null;
  ownerRefKey: string;
};

export type InspectedModule = {
  location: string;
  units: InspectedUnit[];
  groups: Canonical[][];
  unitIds: Map<string, string>;
  initBindings: InspectedInitBinding[];
  ownedCells: string[];
  confinedBindings: { name: string; kind: string }[];
  stableFunctions: string[];
  classes: string[];
  hasApplications: boolean;
};

export type ProjectedUnit = {
  inputBuf: Buffer;
  inputDigest: string;
  declMap: Map<string, Canonical> | null;
};

export type FunctionInterfaceWire = {
  kind: "function";
  name: string;
  certified: boolean;
  ordinary: boolean;
  effect: Canonical;
  ensures: Canonical;
  guard: Canonical;
  rowTableBuf: Buffer | null;
  rowTableHash: string;
  unit: string;
};

const ordinaryEffectCanonical = canonical({
  exits: {
    exceptional: {
      ensures: [],
      frame: [
        { change: "any", region: { cls: { array: false, value: true, view: false } } },
        { change: "any", region: { cls: { array: true, value: false, view: false } } },
        { change: "any", region: { cls: { array: false, value: false, view: true } } },
      ],
    },
    normal: {
      ensures: [],
      frame: [
        { change: "any", region: { cls: { array: false, value: true, view: false } } },
        { change: "any", region: { cls: { array: true, value: false, view: false } } },
        { change: "any", region: { cls: { array: false, value: false, view: true } } },
      ],
    },
  },
  resultExits: {
    exceptional: {
      ensures: [],
      frame: [
        { change: "any", region: { cls: { array: false, value: true, view: false } } },
        { change: "any", region: { cls: { array: true, value: false, view: false } } },
        { change: "any", region: { cls: { array: false, value: false, view: true } } },
      ],
    },
    normal: {
      ensures: [],
      frame: [
        { change: "any", region: { cls: { array: false, value: true, view: false } } },
        { change: "any", region: { cls: { array: true, value: false, view: false } } },
        { change: "any", region: { cls: { array: false, value: false, view: true } } },
      ],
    },
  },
});

function isOrdinaryContract(effect: Canonical, ensures: Canonical, guard: Canonical): boolean {
  return guard === null && isCanonicalList(ensures) && ensures.length === 0 && canonical(effect) === ordinaryEffectCanonical;
}

export type BindingInterfaceWire = {
  kind: "binding";
  name: string;
  bindingKind: string;
  ownedCell: boolean;
  rawBuf: Buffer;
};

export type MemberInterfaceWire = FunctionInterfaceWire | BindingInterfaceWire;

export type UnitVerdictWire =
  | {
      accepted: true;
      unit: Canonical;
      members: readonly Canonical[];
      depends: string[];
      localDepends: readonly Canonical[];
      contracts: readonly Canonical[];
    }
  | {
      accepted: false;
      unit: Canonical;
      members: readonly Canonical[];
      refusal: Canonical;
      elaboration: string | null;
      contracts: readonly Canonical[];
      rawBuf: Buffer;
    };

export type UnitOutputWire = {
  verdict: UnitVerdictWire;
  members: Map<string, MemberInterfaceWire>;
  assumed: Map<string, { buf: Buffer; hash: string }>;
  interfaceDigest: string;
};

export type RenderedRefusal = {
  refusal: string;
  elaboration: string | null;
  contracts: readonly ContractRead[];
};

function decodeWorkerError(parsed: Canonical): string | null {
  if (isJsonRecord(parsed)) {
    const err = parsed["error"];
    if (typeof err === "string" && Object.keys(parsed).length === 1) return err;
  }
  return null;
}

function decodeInspectedModule(parsed: Canonical): InspectedModule {
  const obj = asObject(parsed, "inspect-module");
  const location = asString(obj["location"], "inspect-module.location");
  const rawUnits = asArray(obj["units"], "inspect-module.units");
  const units: InspectedUnit[] = rawUnits.map((raw, i) => {
    const u = asObject(raw, `inspect-module.units[${i}]`);
    const ref = u["ref"];
    if (ref === undefined) throw Error(`inspect-module.units[${i}].ref missing`);
    const rawImports = asArray(u["imports"], `inspect-module.units[${i}].imports`);
    const imports: ModuleImportRef[] = rawImports.map((impRaw, j) => {
      const imp = asObject(impRaw, `inspect-module.units[${i}].imports[${j}]`);
      return {
        local: asString(imp["local"], "import.local"),
        module: asString(imp["module"], "import.module"),
        name: asString(imp["name"], "import.name"),
        span: asSpan(imp["span"], "import.span"),
      };
    });
    const rawStated = u["stated"];
    let stated: StatedInfo | null = null;
    if (rawStated !== undefined && rawStated !== null) {
      const s = asObject(rawStated, `inspect-module.units[${i}].stated`);
      if (s["effect"] === undefined || s["ensures"] === undefined || s["guard"] === undefined)
        throw Error(`inspect-module.units[${i}].stated missing fields`);
      stated = {
        effect: s["effect"],
        ensures: s["ensures"],
        guard: s["guard"],
        parallelEligible: asBool(s["parallelEligible"], "stated.parallelEligible"),
      };
    }
    const namePosArr = asArray(u["namePos"], "unit.namePos");
    if (namePosArr.length !== 2) throw Error("unit.namePos must be [start, end]");
    const namePos: [number, number] = [asNumber(namePosArr[0], "unit.namePos[0]"), asNumber(namePosArr[1], "unit.namePos[1]")];
    const unboundFree = u["unboundFree"] === undefined ? [] : asStringArray(u["unboundFree"], "unit.unboundFree");
    return {
      ref,
      refKey: canonical(ref),
      unitId: asString(u["unitId"], "unit.unitId"),
      name: asString(u["name"], "unit.name"),
      namePos,
      localDeps: asStringArray(u["localDeps"], "unit.localDeps"),
      initBindingsRead: asStringArray(u["initBindingsRead"], "unit.initBindingsRead"),
      imports,
      stated,
      async: asBool(u["async"], "unit.async"),
      generic: asBool(u["generic"], "unit.generic"),
      unboundFree,
    };
  });
  const initBindings: InspectedInitBinding[] = asArray(obj["initBindings"], "inspect-module.initBindings").map((raw, i) => {
    const b = asObject(raw, `initBindings[${i}]`);
    const ifaceRaw = b["interface"];
    const bindingInterface = ifaceRaw === undefined || ifaceRaw === null ? null : ifaceRaw;
    const ownerRaw = b["owner"];
    const ownerRefKey = ownerRaw === undefined ? canonical("initialization") : canonical(ownerRaw);
    return {
      name: asString(b["name"], "initBinding.name"),
      written: asBool(b["written"], "initBinding.written"),
      ownedCell: asBool(b["ownedCell"], "initBinding.ownedCell"),
      bindingInterface,
      ownerRefKey,
    };
  });
  const groups: Canonical[][] = asArray(obj["groups"], "inspect-module.groups").map((g, i) =>
    [...asArray(g, `inspect-module.groups[${i}]`)],
  );
  const unitIds = new Map<string, string>();
  for (const pairRaw of asArray(obj["unitIds"], "inspect-module.unitIds")) {
    const pair = asArray(pairRaw, "inspect-module.unitIds entry");
    if (pair.length !== 2 || pair[0] === undefined) throw Error("inspect-module.unitIds entry must be [ref, id]");
    unitIds.set(canonical(pair[0]), asString(pair[1], "unitIds id"));
  }
  return {
    location,
    units,
    groups,
    unitIds,
    initBindings,
    ownedCells: asStringArray(obj["ownedCells"], "inspect-module.ownedCells"),
    confinedBindings: asArray(obj["confinedBindings"] ?? [], "inspect-module.confinedBindings").map((raw, i) => {
      const b = asObject(raw, `inspect-module.confinedBindings[${i}]`);
      return {
        name: asString(b["name"], `confinedBindings[${i}].name`),
        kind: asString(b["kind"], `confinedBindings[${i}].kind`),
      };
    }),
    stableFunctions: asStringArray(obj["stableFunctions"], "inspect-module.stableFunctions"),
    classes: asStringArray(obj["classes"], "inspect-module.classes"),
    hasApplications: obj["hasApplications"] === true,
  };
}

function decodeProjectedUnit(parsed: Canonical, needDeclMap: boolean): ProjectedUnit {
  const obj = asObject(parsed, "project-unit");
  const input = obj["input"];
  if (input === undefined) throw Error("project-unit.input missing");
  const wire = asString(obj["wire"], "project-unit.wire");
  let declMap: Map<string, Canonical> | null = null;
  if (needDeclMap) {
    declMap = new Map<string, Canonical>();
    if (obj["declMap"] !== undefined && obj["declMap"] !== null) {
      for (const pairRaw of asArray(obj["declMap"], "project-unit.declMap")) {
        const pair = asArray(pairRaw, "project-unit.declMap entry");
        if (pair.length !== 2 || pair[0] === undefined || pair[1] === undefined)
          throw Error("project-unit.declMap entry must be a pair");
        declMap.set(canonical(pair[0]), pair[1]);
      }
    }
  }
  return { inputBuf: jsonBuf(input), inputDigest: sha256(wire), declMap };
}

function decodeUnitOutput(rawLine: string, keepContracts: boolean): UnitOutputWire {
  const parsed = parseJson(rawLine, "UnitOutput");
  const workerErr = decodeWorkerError(parsed);
  if (workerErr !== null) throw Error(`unit-worker check-unit error: ${workerErr}`);
  const obj = asObject(parsed, "UnitOutput");
  const vRaw = obj["verdict"];
  const vObj = asObject(vRaw, "UnitOutput.verdict");
  const accepted = asBool(vObj["accepted"], "verdict.accepted");
  const unit = vObj["unit"];
  if (unit === undefined || vRaw === undefined) throw Error("verdict.unit missing");
  const membersList = asArray(vObj["members"], "verdict.members");
  const rawContracts = asArray(vObj["contracts"], "verdict.contracts");
  const contracts = keepContracts ? rawContracts : [];
  let verdict: UnitVerdictWire;
  if (accepted) {
    const localDepends = vObj["localDepends"] === undefined ? [] : asArray(vObj["localDepends"], "verdict.localDepends");
    verdict = {
      accepted: true,
      unit,
      members: membersList,
      depends: asStringArray(vObj["depends"], "verdict.depends"),
      localDepends,
      contracts,
    };
  } else {
    const refusal = vObj["refusal"];
    if (refusal === undefined) throw Error("verdict.refusal missing");
    const elabRaw = vObj["elaboration"];
    const elaboration = elabRaw === null || elabRaw === undefined ? null : asString(elabRaw, "verdict.elaboration");
    verdict = {
      accepted: false,
      unit,
      members: membersList,
      refusal,
      elaboration,
      contracts,
      rawBuf: jsonBuf(vRaw),
    };
  }
  const ifaceRaw = obj["interface"];
  const ifaceObj = asObject(ifaceRaw, "UnitOutput.interface");
  const interfaceDigest = sha256(stringifyWire(ifaceObj));
  const members = new Map<string, MemberInterfaceWire>();
  for (const entryRaw of asArray(ifaceObj["members"], "interface.members")) {
    const pair = asArray(entryRaw, "interface.members entry");
    if (pair.length !== 2 || pair[1] === undefined) throw Error("interface.members entry must be [name, iface]");
    const keyName = asString(pair[0], "interface.members name");
    const mObj = asObject(pair[1], "member interface");
    const kind = asString(mObj["kind"], "member interface kind");
    if (kind === "function") {
      const effect = mObj["effect"], ensures = mObj["ensures"], guard = mObj["guard"], rowTable = mObj["rowTable"];
      if (effect === undefined || ensures === undefined || guard === undefined || rowTable === undefined)
        throw Error("function interface missing fields");
      const certified = asBool(mObj["certified"], "function interface certified");
      const ordinary = isOrdinaryContract(effect, ensures, guard);
      const rowTableBuf = (certified && !ordinary) ? jsonBuf(rowTable) : null;
      const rowTableHash = rowTableBuf === null ? "" : sha256(rowTableBuf);
      members.set(keyName, {
        kind: "function",
        name: asString(mObj["name"], "function interface name"),
        certified,
        ordinary,
        effect,
        ensures,
        guard,
        rowTableBuf,
        rowTableHash,
        unit: asString(mObj["unit"], "function interface unit"),
      });
    } else if (kind === "binding") {
      if (mObj["bindingEnv"] === undefined) throw Error("binding interface missing bindingEnv");
      members.set(keyName, {
        kind: "binding",
        name: asString(mObj["name"], "binding interface name"),
        bindingKind: asString(mObj["bindingKind"], "binding interface bindingKind"),
        ownedCell: asBool(mObj["ownedCell"], "binding interface ownedCell"),
        rawBuf: jsonBuf(pair[1]),
      });
    } else {
      throw Error(`unknown member interface kind: ${kind}`);
    }
  }
  const assumed = new Map<string, { buf: Buffer; hash: string }>();
  for (const entryRaw of asArray(obj["assumed"], "UnitOutput.assumed")) {
    const pair = asArray(entryRaw, "assumed entry");
    if (pair.length !== 2 || pair[1] === undefined) throw Error("assumed entry must be [localName, rowTable]");
    const buf = jsonBuf(pair[1]);
    assumed.set(asString(pair[0], "assumed localName"), { buf, hash: sha256(buf) });
  }
  return { verdict, members, assumed, interfaceDigest };
}

// ---------------------------------------------------------------------------
// Persistent `--unit-worker 8` pool (synchronous poll loop, per-request timeout & OOM isolation)

const pauseArray = new Int32Array(new SharedArrayBuffer(4));
const workerPollMs = 2;
const claimPollMs = 50;
const lostGraceMs = 2_000;
const workerBackstopMs = 7_200_000;
const workerRecycleAgeMs = 900_000;
const workerRecyclePeakBytes = Math.floor(memoryLimitBytes * 0.6);
const workerModuleCacheCap = 8;

export type WorkerReply =
  | { kind: "ok"; line: string; elapsedMs: number; cpu: Cpu }
  | { kind: "timed-out"; elapsedMs: number; cpu: Cpu }
  | { kind: "memory-limit"; message: string; elapsedMs: number; cpu: Cpu }
  | { kind: "failed"; message: string; elapsedMs: number; cpu: Cpu };

type PendingRequest = {
  payload: Buffer;
  moduleRef?: { moduleId: string; buildPayload: (includeAst: boolean) => Buffer } | undefined;
  limitMs: number;
  onDone: (reply: WorkerReply) => void;
};

type ActiveJob = {
  req: PendingRequest;
  written: number;
  startedAt: number;
  cpuBefore: { userMs: number; systemMs: number; peakBytes: number } | null;
  timedOut: boolean;
  writeFailed: boolean;
  killAt: number;
  lostAt: number;
};

type WorkerSlot = {
  directory: string;
  proc: PersistentProcess;
  decoder: StringDecoder;
  buffer: string;
  active: ActiveJob | null;
  loadedModules: Set<string>;
  spawnedAt: number;
};

function defaultConcurrency(): number {
  const given = process.env["TSCERT_UNIT_JOBS"];
  if (given !== undefined && given !== "") {
    const n = Number(given);
    if (Number.isSafeInteger(n) && n >= 1) return n;
  }
  return Math.max(1, availableParallelism());
}

/** Bounded pool of persistent Lean `--unit-worker 8` processes running under
 * `stage-runner` (8 GiB memory limit + watchdog cleanup). Workers are spawned
 * lazily up to `maxWorkers`; a timed-out, OOM, or crashed worker is killed and
 * discarded while all other workers continue unaffected. */
export class UnitWorkerPool implements Disposable {
  private readonly program: string;
  private readonly environment: Readonly<Record<string, string>>;
  private readonly maxWorkers: number;
  private readonly workers: WorkerSlot[] = [];
  private readonly retiring: { slot: WorkerSlot; killAt: number }[] = [];
  private readonly pending: PendingRequest[] = [];
  private disposed = false;

  constructor(program: string = verifier, environment: Readonly<Record<string, string>> = {},
      maxWorkers: number = defaultConcurrency()) {
    this.program = program;
    this.environment = environment;
    this.maxWorkers = Math.max(1, maxWorkers);
  }

  get capacity(): number {
    return this.maxWorkers;
  }

  get inFlight(): number {
    let n = this.pending.length;
    for (const w of this.workers) if (w.active !== null) n++;
    return n;
  }

  /** Enqueue one pre-serialized newline-terminated JSON-line Buffer. */
  submitRaw(payload: Buffer, limitMs: number, onDone: (reply: WorkerReply) => void): void {
    if (this.disposed) throw Error("UnitWorkerPool is disposed");
    this.pending.push({ payload, limitMs, onDone });
    this.dispatch();
  }

  /** Enqueue one JSON-line request; its `onDone` fires during `step()`. */
  submit(request: Canonical, limitMs: number, onDone: (reply: WorkerReply) => void): void {
    this.submitRaw(Buffer.from(stringifyWire(request) + "\n", "utf8"), limitMs, onDone);
  }

  /** Run a single pre-serialized request synchronously to completion. */
  callSyncRaw(payload: Buffer, limitMs: number): WorkerReply {
    let reply: WorkerReply | null = null;
    this.submitRaw(payload, limitMs, (r) => { reply = r; });
    while (reply === null) {
      const progressed = this.step();
      if (reply === null && !progressed) Atomics.wait(pauseArray, 0, 0, workerPollMs);
    }
    return reply;
  }

  /** Run a single request synchronously to completion (used for fast setup/link calls). */
  callSync(request: Canonical, limitMs: number): WorkerReply {
    return this.callSyncRaw(Buffer.from(stringifyWire(request) + "\n", "utf8"), limitMs);
  }

  /** Enqueue one module-scoped request; sends `ast` only on the first call to
   * a given worker for `moduleId` and prefers idle workers that already hold it. */
  submitWithModule(
    moduleId: string,
    buildPayload: (includeAst: boolean) => Buffer,
    limitMs: number,
    onDone: (reply: WorkerReply) => void,
  ): void {
    if (this.disposed) throw Error("UnitWorkerPool is disposed");
    this.pending.push({ payload: Buffer.alloc(0), moduleRef: { moduleId, buildPayload }, limitMs, onDone });
    this.dispatch();
  }

  /** Run a single module-scoped request synchronously to completion. */
  callSyncWithModule(
    moduleId: string,
    buildPayload: (includeAst: boolean) => Buffer,
    limitMs: number,
  ): WorkerReply {
    let reply: WorkerReply | null = null;
    this.submitWithModule(moduleId, buildPayload, limitMs, (r) => { reply = r; });
    while (reply === null) {
      const progressed = this.step();
      if (reply === null && !progressed) Atomics.wait(pauseArray, 0, 0, workerPollMs);
    }
    return reply;
  }

  private spawnWorker(): WorkerSlot {
    const directory = executionDirectory("unit");
    const proc = startPersistentProcess(this.program, ["--unit-worker", "8"], this.environment, directory, workerBackstopMs);
    const slot: WorkerSlot = {
      directory,
      proc,
      decoder: new StringDecoder("utf8"),
      buffer: "",
      active: null,
      loadedModules: new Set(),
      spawnedAt: performance.now(),
    };
    this.workers.push(slot);
    return slot;
  }

  private destroyWorker(slot: WorkerSlot): ReturnType<PersistentProcess["finish"]> {
    const idx = this.workers.indexOf(slot);
    if (idx >= 0) this.workers.splice(idx, 1);
    const end = slot.proc.finish();
    try {
      rmSync(slot.directory, { recursive: true, force: true });
    } catch {
      // Best-effort cleanup of worker directory.
    }
    return end;
  }

  private dispatch(): void {
    while (this.pending.length > 0) {
      const peek = this.pending[0];
      const wantMod = peek?.moduleRef?.moduleId;
      let slot = wantMod !== undefined
        ? this.workers.find((w) => w.active === null && w.loadedModules.has(wantMod)) ??
          this.workers.find((w) => w.active === null)
        : this.workers.find((w) => w.active === null);
      if (slot === undefined) {
        if (this.workers.length >= this.maxWorkers) break;
        slot = this.spawnWorker();
      }
      const req = this.pending.shift();
      if (req === undefined) break;
      if (req.moduleRef !== undefined) {
        const alreadyLoaded = slot.loadedModules.has(req.moduleRef.moduleId);
        req.payload = req.moduleRef.buildPayload(!alreadyLoaded);
        if (!alreadyLoaded) {
          if (slot.loadedModules.size >= workerModuleCacheCap) slot.loadedModules.clear();
          slot.loadedModules.add(req.moduleRef.moduleId);
        }
        req.moduleRef = undefined;
      }
      const cpuBefore = slot.proc.cpu();
      const job: ActiveJob = {
        req,
        written: 0,
        startedAt: performance.now(),
        cpuBefore,
        timedOut: false,
        writeFailed: false,
        killAt: Infinity,
        lostAt: Infinity,
      };
      slot.active = job;
      this.flushStdin(slot, job);
    }
  }

  private flushStdin(slot: WorkerSlot, job: ActiveJob): boolean {
    if (job.written >= job.req.payload.length || job.timedOut || job.writeFailed) return false;
    let wroteAny = false;
    try {
      while (job.written < job.req.payload.length) {
        const n = slot.proc.writeStdin(job.req.payload, job.written);
        if (n <= 0) break;
        job.written += n;
        wroteAny = true;
      }
      if (job.written >= job.req.payload.length) {
        job.req.payload = Buffer.alloc(0);
        job.written = 0;
      }
    } catch {
      // EPIPE or write failure: worker has exited; let stage-runner finish its report.
      job.writeFailed = true;
      job.lostAt = performance.now() + lostGraceMs;
    }
    return wroteAny;
  }

  private cpuDelta(before: { userMs: number; systemMs: number; peakBytes: number } | null,
      after: { userMs: number; systemMs: number; peakBytes: number } | null): Cpu {
    if (after === null) return { unavailable: "the unit worker's CPU time was not read" };
    if (before === null) {
      return {
        userMs: after.userMs,
        systemMs: after.systemMs,
        peakBytes: after.peakBytes,
        covers: "the unit worker over this request",
      };
    }
    return {
      userMs: Math.max(0, after.userMs - before.userMs),
      systemMs: Math.max(0, after.systemMs - before.systemMs),
      peakBytes: after.peakBytes,
      covers: "the unit worker over this request",
    };
  }

  /** Advance all active workers by one non-blocking poll tick. Returns true if
   * any I/O or completion occurred. */
  step(): boolean {
    this.dispatch();
    let progressed = false;
    const now = performance.now();
    // Snapshot array since failed/timed-out workers are removed during iteration.
    for (const slot of [...this.workers]) {
      const job = slot.active;
      if (job === null) continue;
      if (this.flushStdin(slot, job)) progressed = true;
      const chunk = slot.proc.readOutput();
      if (chunk.length > 0) {
        slot.buffer += slot.decoder.write(chunk);
        progressed = true;
      }
      const nl = slot.buffer.indexOf("\n");
      if (nl >= 0 && !job.timedOut) {
        const line = slot.buffer.slice(0, nl).replace(/\r$/, "");
        slot.buffer = slot.buffer.slice(nl + 1);
        const cpuAfter = slot.proc.cpu();
        const finishedAt = performance.now();
        const elapsedMs = finishedAt - job.startedAt;
        slot.active = null;
        progressed = true;
        // Recycle idle workers before they approach the process backstop timer
        // or the per-worker memory ceiling across long-running files.
        const tooOld = finishedAt - slot.spawnedAt > workerRecycleAgeMs;
        const tooBig = cpuAfter !== null && cpuAfter.peakBytes > workerRecyclePeakBytes;
        if (tooOld || tooBig) {
          const idx = this.workers.indexOf(slot);
          if (idx >= 0) this.workers.splice(idx, 1);
          slot.proc.closeStdin();
          this.retiring.push({ slot, killAt: finishedAt + 500 });
        }
        job.req.onDone({ kind: "ok", line, elapsedMs, cpu: this.cpuDelta(job.cpuBefore, cpuAfter) });
        continue;
      }
      const ended = slot.proc.ended();
      if (ended || now > job.lostAt) {
        if (!ended) slot.proc.signal("SIGKILL");
        const end = this.destroyWorker(slot);
        const elapsedMs = performance.now() - job.startedAt;
        const cpu: Cpu = "userMs" in end.cpu
          ? this.cpuDelta(job.cpuBefore, { userMs: end.cpu.userMs, systemMs: end.cpu.systemMs, peakBytes: end.cpu.peakBytes ?? 0 })
          : end.cpu;
        progressed = true;
        if (end.exceeded !== null) {
          job.req.onDone({ kind: "memory-limit", message: end.error?.message ?? "memory limit exceeded", elapsedMs, cpu });
        } else if (job.timedOut && ended) {
          job.req.onDone({ kind: "timed-out", elapsedMs, cpu });
        } else {
          const stderrFirst = text(end.stderrBytes).trim().split("\n")[0] ?? "";
          const reason = end.error?.message ?? (end.signal ? `killed by ${end.signal}`
            : `exited with status ${end.status}: ${stderrFirst || "no output"}`);
          job.req.onDone({ kind: "failed", message: reason, elapsedMs, cpu });
        }
        continue;
      }
      if (!job.timedOut && now - job.startedAt > job.req.limitMs) {
        job.timedOut = true;
        slot.proc.signal("SIGTERM");
        job.killAt = now + lostGraceMs;
        progressed = true;
      } else if (job.timedOut && now > job.killAt) {
        slot.proc.signal("SIGKILL");
        job.killAt = Infinity;
        job.lostAt = now + lostGraceMs;
        progressed = true;
      }
    }
    this.reapRetiring(now);
    this.dispatch();
    return progressed;
  }

  private reapRetiring(now: number): void {
    for (let i = this.retiring.length - 1; i >= 0; i--) {
      const entry = this.retiring[i];
      if (entry === undefined) continue;
      if (entry.slot.proc.ended()) {
        this.retiring.splice(i, 1);
        this.destroyWorker(entry.slot);
      } else if (now > entry.killAt) {
        entry.slot.proc.signal("SIGKILL");
        this.retiring.splice(i, 1);
        this.destroyWorker(entry.slot);
      }
    }
  }

  [Symbol.dispose](): void {
    if (this.disposed) return;
    this.disposed = true;
    const allSlots = [...this.workers, ...this.retiring.map((r) => r.slot)];
    this.retiring.length = 0;
    for (const slot of allSlots) {
      slot.proc.closeStdin();
      slot.proc.signal("SIGTERM");
    }
    const deadline = performance.now() + 500;
    const remaining = new Set(allSlots);
    while (remaining.size > 0 && performance.now() < deadline) {
      for (const slot of [...remaining]) {
        if (slot.proc.ended()) {
          remaining.delete(slot);
          this.destroyWorker(slot);
        }
      }
      if (remaining.size > 0) Atomics.wait(pauseArray, 0, 0, 5);
    }
    for (const slot of [...remaining]) {
      slot.proc.signal("SIGKILL");
      this.destroyWorker(slot);
    }
  }
}

// ---------------------------------------------------------------------------
// Tarjan SCC (deterministic order)

function tarjanScc(count: number, edges: readonly (readonly number[])[]): number[][] {
  let index = 0;
  const indices = new Int32Array(count).fill(-1);
  const lowlink = new Int32Array(count).fill(-1);
  const onStack = new Uint8Array(count);
  const stack: number[] = [];
  const components: number[][] = [];

  function strongConnect(v: number): void {
    indices[v] = index;
    lowlink[v] = index;
    index++;
    stack.push(v);
    onStack[v] = 1;
    for (const w of edges[v] ?? []) {
      if (indices[w] === -1) {
        strongConnect(w);
        if (lowlink[w] < lowlink[v]) lowlink[v] = lowlink[w];
      } else if (onStack[w] === 1) {
        if (indices[w] < lowlink[v]) lowlink[v] = indices[w];
      }
    }
    if (lowlink[v] === indices[v]) {
      const comp: number[] = [];
      for (;;) {
        const w = stack.pop();
        if (w === undefined) break;
        onStack[w] = 0;
        comp.push(w);
        if (w === v) break;
      }
      comp.sort((a, b) => a - b);
      components.push(comp);
    }
  }

  for (let v = 0; v < count; v++) {
    if (indices[v] === -1) strongConnect(v);
  }
  return components;
}

// ---------------------------------------------------------------------------
// Cross-file SCC graph model

type ModuleEntry = {
  location: string;
  isMain: boolean;
  moduleId: string;
  moduleIdBuf: Buffer;
  astBuf: Buffer;
  /** Temporary parsed AST retained only until `unbound-imports` completes, then cleared. */
  astForUnbound: JsonRecord | null;
  absentNames: Set<string>;
  inspected: InspectedModule | null;
  applicationsFailed: boolean;
};

type FunctionEdge = {
  localName: string;
  remoteName: string;
  target: SccNode;
  sameFile: boolean;
  cut: boolean;
  kind: "stated" | "inferred" | "ordinary";
  stated: StatedInfo | null;
};

type InitEdge = {
  target: SccNode;
  readBindings: string[];
  readsClass: boolean;
  allWritten: boolean;
  writtenInterfaces: [string, Canonical][];
  kind: "stated" | "inferred" | "include-init";
};

type SccNode = {
  key: string;
  sortKey: string;
  location: string;
  isMain: boolean;
  leaderUnitId: string;
  wireUnitId: string;
  members: InspectedUnit[];
  memberRefs: Canonical[];
  memberUnitIds: string[];
  hasInit: boolean;
  functionEdges: FunctionEdge[];
  initEdges: InitEdge[];
  dependents: SccNode[];
  // Scheduling & execution state:
  inferredRemaining: number;
  fallbackState: Map<string, "certified" | "ordinary">;
  lastCrossCertified: Set<string>;
  recheckCount: number;
  remappedContracts: ContractRead[];
  output: UnitOutputWire | null;
  lastInterfaceDigest: string | null;
  execution: Execution | null;
  timeoutLimitMs: number | null;
  timeoutAttempt: string | null;
  memoryError: string | null;
  toolError: string | null;
  renderedRefusal: RenderedRefusal | null;
};

// ---------------------------------------------------------------------------
// Contract remapping & fallback StoredFailure string formatting

function remapContractRead(raw: Canonical, declMap: ReadonlyMap<string, Canonical>): ContractRead | null {
  if (isJsonRecord(raw) && "member" in raw) {
    const member = asObject(raw["member"], "contract.member");
    const decl = member["declaration"];
    if (decl !== undefined) {
      const physical = declMap.get(canonical(decl)) ?? decl;
      const remapped: Canonical = {
        member: {
          ...member,
          declaration: physical,
        },
      };
      try {
        return decodeContractRead(remapped, "unit contract read");
      } catch {
        return null;
      }
    }
  }
  try {
    return decodeContractRead(raw, "unit contract read");
  } catch {
    return null;
  }
}

function fallbackFormatStoredFailure(failure: Canonical): string {
  if (typeof failure === "string") return failure;
  if (isJsonRecord(failure)) {
    const planning = failure["planning"];
    if (typeof planning === "string") return planning;
    const textVal = failure["text"];
    if (typeof textVal === "string") return textVal;
    const located = failure["located"];
    if (isJsonRecord(located)) {
      const heading = typeof located["heading"] === "string" ? located["heading"] : "";
      const reason = typeof located["reason"] === "string" ? located["reason"] : "";
      return heading ? `${heading}: ${reason}` : reason || stringifyWire(failure);
    }
  }
  return stringifyWire(failure);
}

// ---------------------------------------------------------------------------
// Public entry point: schedule & check units of one parsed fragment

export type UnitScheduleOptions = {
  fragmentPath: string;
  fragmentJson: string;
  fileKey: string;
  select: readonly string[] | null;
  fuel: number;
  rounds: number;
  force: readonly string[];
  counting: boolean;
  familySelection: string;
  limitMs: number;
  storeForce: boolean;
  recorder: Recorder | null;
  program?: string;
  concurrency?: number;
  extraEnv?: Readonly<Record<string, string>>;
};

export type ScheduledUnitLine =
  | {
      unit: string;
      members: string[];
      accepted: true;
      depends: string[];
      elaboration: string | null;
      contracts: ContractRead[];
    }
  | {
      unit: string;
      members: string[];
      refusal: string;
      elaboration: string | null;
      contracts: ContractRead[];
    };

export type UnitScheduleResult =
  | {
      kind: "front-refusal";
      detail: string;
      log: string[];
    }
  | {
      kind: "tool-failure";
      detail: string;
      log: string[];
    }
  | {
      kind: "verdicts";
      lines: ScheduledUnitLine[];
      log: string[];
    };

function decodeFileFastPath(raw: string): { lines: ScheduledUnitLine[]; log: string[] } {
  const obj = asObject(parseJson(raw, "file-fast-path"), "file-fast-path");
  const rawLines = asArray(obj["lines"], "file-fast-path.lines");
  const lines: ScheduledUnitLine[] = rawLines.map((item, i) => {
    const o = asObject(item, `file-fast-path.lines[${i}]`);
    const unit = asString(o["unit"], `file-fast-path.lines[${i}].unit`);
    const members = asStringArray(o["members"], `file-fast-path.lines[${i}].members`);
    const elabRaw = o["elaboration"];
    const elaboration = elabRaw === null || elabRaw === undefined ? null : asString(elabRaw, `file-fast-path.lines[${i}].elaboration`);
    const contracts = asArray(o["contracts"], `file-fast-path.lines[${i}].contracts`).map((c) => decodeContractRead(c, "file-fast-path contract"));
    if (o["accepted"] === true) {
      const depends = asStringArray(o["depends"], `file-fast-path.lines[${i}].depends`);
      return { unit, members, accepted: true, depends, elaboration, contracts };
    }
    const refusal = asString(o["refusal"], `file-fast-path.lines[${i}].refusal`);
    return { unit, members, refusal, elaboration, contracts };
  });
  const log = asStringArray(obj["log"], "file-fast-path.log");
  return { lines, log };
}

/** Discover cross-file SCCs, execute them in parallel through the persistent
 * `--unit-worker 8` pool and content-addressed `"unit"` stage store, link-check
 * parallel `stated` edges (with single-step `Ordinary` refusal fallback), and
 * return verdict lines matching `verify-source.mts`. */
export function scheduleUnits(options: UnitScheduleOptions): UnitScheduleResult {
  const scheduleStartedAt = performance.now();
  const program = options.program ?? verifier;
  const workerEnv: Record<string, string> = { ...(options.extraEnv ?? {}) };
  if (process.env["TSCERT_PASS_REFUSALS"] === "raw") workerEnv["TSCERT_PASS_REFUSALS"] = "raw";
  const unitImpl: UnitImplementation = bindUnitImplementation(program, workerEnv);
  const store: Store | null = currentStore();
  const storeForced = options.storeForce || store === null;

  // Lightweight file-level fast-path: on an exact repeat of `(unitImpl, fragmentJson, options)`
  // with no edits, replay the complete verdict list in one store lookup without parsing
  // `fragment.json`, spawning `--unit-worker 8`, or projecting individual SCCs.
  const fastPathEnabled = !options.counting && process.env["TSCERT_NO_FILE_FAST_PATH"] !== "1";
  const fileIneligible = unitImpl.ineligible ?? codeFailure(processCode);
  const fileManifest: Canonical = {
    stage: "unit",
    op: "file-fast-path",
    ...unitImpl.manifest,
    fragmentDigest: sha256(options.fragmentJson),
    fileKey: options.fileKey,
    select: options.select === null ? null : [...options.select],
    fuel: options.fuel,
    rounds: options.rounds,
    force: [...options.force],
    counting: options.counting,
    familySelection: options.familySelection,
  };
  const fileManifestText = canonical(fileManifest);
  const fileFastPathKey = fastPathEnabled && fileIneligible === null ? sha256(fileManifestText) : null;
  if (store !== null && !storeForced && fileFastPathKey !== null && !retryingTimeouts()) {
    const found = store.finished("unit", fileFastPathKey, fileManifestText);
    if (found) {
      const decoded = decodeFileFastPath(text(found.result.stdout).trim());
      options.recorder?.finish({
        attempt: randomUUID(),
        stage: "unit",
        key: fileFastPathKey,
        ineligible: null,
        manifest: fileManifest,
        context: null,
        forced: false,
        limitMs: options.limitMs,
        execution: "replayed",
        exitStatus: found.result.exitStatus,
        elapsedMs: performance.now() - scheduleStartedAt,
        cpu: found.result.measurement.cpu,
        replay: {
          lookupMs: found.lookupMs,
          validationMs: found.validationMs,
          materializationMs: 0,
          stored: found.result.measurement,
        },
      });
      return { kind: "verdicts", lines: decoded.lines, log: decoded.log };
    }
  }

  const modulesByLocation = new Map<string, ModuleEntry>();
  let mainLocation = "";
  let mainEntry: ModuleEntry;
  let mainForUnbound: JsonRecord | null = null;
  let rawModulesForUnbound: readonly Canonical[] | null = null;
  {
    const fragment = asObject(parseJson(options.fragmentJson, "fragment.json"), "fragment.json");
    mainLocation = asString(fragment["file"], "fragment.file");
    const rawModules = asArray(fragment["modules"], "fragment.modules");
    const mainDoc: JsonRecord = { ...fragment, modules: [] };
    const mainAstBuf = jsonBuf(mainDoc);
    const mainModuleId = sha256(mainAstBuf);
    mainEntry = {
      location: mainLocation,
      isMain: true,
      moduleId: mainModuleId,
      moduleIdBuf: jsonBuf(mainModuleId),
      astBuf: mainAstBuf,
      astForUnbound: null,
      absentNames: new Set(),
      inspected: null,
      applicationsFailed: false,
    };
    modulesByLocation.set(mainLocation, mainEntry);
    if (rawModules.length > 0) {
      mainForUnbound = fragment;
      rawModulesForUnbound = rawModules;
    }
    for (let i = 0; i < rawModules.length; i++) {
      const m = asObject(rawModules[i], `fragment.modules[${i}]`);
      const location = asString(m["location"], `modules[${i}].location`);
      const absentNames = new Set<string>();
      for (const a of asArray(m["absent"], `modules[${i}].absent`)) {
        absentNames.add(asString(asObject(a, "absent")["name"], "absent.name"));
      }
      const doc: JsonRecord = {
        file: location,
        sourceSha256: m["sourceSha256"] ?? "",
        declarations: m["declarations"] ?? {},
        init: m["init"] ?? [],
        functions: m["functions"] ?? [],
        modules: [],
        omittedMentions: [],
        exportedBindings: m["exportedBindings"] ?? [],
      };
      const modAstBuf = jsonBuf(doc);
      const modId = sha256(modAstBuf);
      modulesByLocation.set(location, {
        location,
        isMain: false,
        moduleId: modId,
        moduleIdBuf: jsonBuf(modId),
        astBuf: modAstBuf,
        astForUnbound: rawModules.length > 0 ? doc : null,
        absentNames,
        inspected: null,
        applicationsFailed: false,
      });
    }
  }

  const budgetBuf = jsonBuf({ rounds: options.rounds, select: true, rerun: true });
  const log: string[] = [];

  using pool = new UnitWorkerPool(program, workerEnv, options.concurrency);

  // Helper: call `inspect-module` for one module (cached in `entry.inspected`),
  // then check written `declarations.applications` once for the module so
  // individual SCC units do not duplicate all module-wide applications.
  const inspectOne = (entry: ModuleEntry): { ok: true; inspected: InspectedModule } | { ok: false; kind: "refusal" | "error"; detail: string } => {
    if (entry.inspected !== null) return { ok: true, inspected: entry.inspected };
    const startedAt = performance.now();
    const reply = pool.callSyncWithModule(
      entry.moduleId,
      (includeAst) => {
        const parts: [string, Buffer][] = [
          ["op", jsonBuf("inspect-module")],
          ["moduleId", entry.moduleIdBuf],
          ["location", jsonBuf(entry.location)],
        ];
        if (entry.absentNames.size > 0) parts.push(["hasAbsent", jsonBuf(true)]);
        if (includeAst) parts.push(["ast", entry.astBuf]);
        return buildJsonLine(parts);
      },
      options.limitMs,
    );
    if (reply.kind === "timed-out" || reply.kind === "memory-limit" || reply.kind === "failed") {
      const execution: Execution = reply.kind === "timed-out" ? "timed-out" : "failed";
      options.recorder?.finish({
        attempt: randomUUID(),
        stage: "unit",
        key: null,
        ineligible: unitImpl.ineligible ?? "inspect-module",
        manifest: { stage: "unit", op: "inspect-module", location: entry.location },
        context: { program, directory: "unit-worker" },
        forced: storeForced,
        limitMs: options.limitMs,
        execution,
        exitStatus: null,
        elapsedMs: performance.now() - startedAt,
        cpu: reply.cpu,
        replay: null,
      });
      if (reply.kind === "timed-out")
        return { ok: false, kind: "error", detail: `timeout: verifier --unit-worker inspect-module did not finish within ${options.limitMs / 1000} s` };
      return { ok: false, kind: "error", detail: `tool failure: verifier --unit-worker inspect-module failed: ${reply.message}` };
    }
    const parsed = parseJson(reply.line, "inspect-module reply");
    const err = decodeWorkerError(parsed);
    if (err !== null) return { ok: false, kind: "refusal", detail: `reject: ${err}` };
    entry.inspected = decodeInspectedModule(parsed);
    if (entry.inspected.hasApplications) {
      const appReply = pool.callSyncWithModule(
        entry.moduleId,
        (includeAst) => {
          const parts: [string, Buffer][] = [
            ["op", jsonBuf("check-applications")],
            ["moduleId", entry.moduleIdBuf],
            ["budget", budgetBuf],
          ];
          if (includeAst) parts.push(["ast", entry.astBuf]);
          return buildJsonLine(parts);
        },
        options.limitMs,
      );
      if (appReply.kind === "timed-out")
        return { ok: false, kind: "error", detail: `timeout: verifier --unit-worker check-applications did not finish within ${options.limitMs / 1000} s` };
      if (appReply.kind !== "ok")
        return { ok: false, kind: "error", detail: `tool failure: verifier --unit-worker check-applications failed: ${appReply.message}` };
      const appParsed = parseJson(appReply.line, "check-applications reply");
      const appErr = decodeWorkerError(appParsed);
      if (appErr !== null) {
        if (entry.isMain) return { ok: false, kind: "refusal", detail: `reject: ${appErr}` };
        entry.applicationsFailed = true;
      }
    }
    return { ok: true, inspected: entry.inspected };
  };

  // 1. Inspect main module and build its intra-file SCCs.
  const mainInspected = inspectOne(mainEntry);
  if (!mainInspected.ok) {
    log.push(mainInspected.detail);
    return mainInspected.kind === "refusal"
      ? { kind: "front-refusal", detail: mainInspected.detail, log }
      : { kind: "tool-failure", detail: mainInspected.detail, log };
  }

  // Per-module intra-file SCC builder.
  const sccsByModule = new Map<string, {
    nodes: SccNode[];
    byFnName: Map<string, SccNode>;
    byRefKey: Map<string, SccNode>;
    byUnitId: Map<string, SccNode>;
    initNode: SccNode | null;
    initNodes: SccNode[];
  }>();
  const allNodes = new Map<string, SccNode>();

  const buildModuleSccs = (entry: ModuleEntry): {
    ok: true;
    built: {
      nodes: SccNode[];
      byFnName: Map<string, SccNode>;
      byRefKey: Map<string, SccNode>;
      byUnitId: Map<string, SccNode>;
      initNode: SccNode | null;
      initNodes: SccNode[];
    };
  } | { ok: false; kind: "refusal" | "error"; detail: string } => {
    const existing = sccsByModule.get(entry.location);
    if (existing !== undefined) return { ok: true, built: existing };
    const res = inspectOne(entry);
    if (!res.ok) return res;
    const ins = res.inspected;
    const unitByRefKey = new Map<string, InspectedUnit>(ins.units.map((u) => [u.refKey, u]));
    const nodes: SccNode[] = [];
    const byFnName = new Map<string, SccNode>();
    const byRefKey = new Map<string, SccNode>();
    const byUnitId = new Map<string, SccNode>();
    let initNode: SccNode | null = null;
    const initNodes: SccNode[] = [];
    for (const groupRefs of ins.groups) {
      const members = groupRefs.map((ref) => {
        const u = unitByRefKey.get(canonical(ref));
        if (u === undefined) throw Error(`inspect-module group references unknown unit ${canonical(ref)}`);
        return u;
      });
      const leader = members[0];
      if (leader === undefined) continue;
      const leaderUnitId = leader.unitId;
      const wireUnitId = entry.isMain ? leaderUnitId : `module:${entry.location}#${leaderUnitId}`;
      const node: SccNode = {
        key: `${entry.location}#${leaderUnitId}`,
        sortKey: `${entry.location}\0${leaderUnitId}`,
        location: entry.location,
        isMain: entry.isMain,
        leaderUnitId,
        wireUnitId,
        members,
        memberRefs: members.map((m) => m.ref),
        memberUnitIds: members.map((m) => m.unitId),
        hasInit: members.some((m) => isInitUnitId(m.unitId)),
        functionEdges: [],
        initEdges: [],
        dependents: [],
        inferredRemaining: 0,
        fallbackState: new Map(),
        lastCrossCertified: new Set(),
        recheckCount: 0,
        remappedContracts: [],
        output: null,
        lastInterfaceDigest: null,
        execution: null,
        timeoutLimitMs: null,
        timeoutAttempt: null,
        memoryError: null,
        toolError: null,
        renderedRefusal: null,
      };
      nodes.push(node);
      if (node.hasInit) initNodes.push(node);
      allNodes.set(node.key, node);
      for (const m of members) {
        byRefKey.set(m.refKey, node);
        byUnitId.set(m.unitId, node);
        if (m.unitId === "init") initNode = node;
        else if (!isInitUnitId(m.unitId)) byFnName.set(m.name, node);
      }
    }
    const built = { nodes, byFnName, byRefKey, byUnitId, initNode, initNodes };
    sccsByModule.set(entry.location, built);
    return { ok: true, built };
  };

  const mainBuilt = buildModuleSccs(mainEntry);
  if (!mainBuilt.ok) {
    log.push(mainBuilt.detail);
    return mainBuilt.kind === "refusal"
      ? { kind: "front-refusal", detail: mainBuilt.detail, log }
      : { kind: "tool-failure", detail: mainBuilt.detail, log };
  }

  // 2. Discover transitively reachable SCCs across files starting from selected roots.
  const select = options.select;
  const rootNodes = mainBuilt.built.nodes.filter((n) => {
    if (select === null) return true;
    return n.members.some((m) => select.includes(m.name) || (isInitUnitId(m.unitId) && select.includes(":init")));
  });

  const reachableSet = new Set<SccNode>();
  const exploreQueue: SccNode[] = [];
  const enqueueExplore = (node: SccNode): void => {
    if (!reachableSet.has(node)) {
      reachableSet.add(node);
      exploreQueue.push(node);
    }
  };
  for (const r of rootNodes) enqueueExplore(r);

  while (exploreQueue.length > 0) {
    const node = exploreQueue.shift();
    if (node === undefined) break;
    const modEntry = modulesByLocation.get(node.location);
    const modBuilt = sccsByModule.get(node.location);
    if (modEntry === undefined || modBuilt === undefined || modEntry.inspected === null) continue;
    const ins = modEntry.inspected;
    const seenFnEdge = new Set<string>();
    const initReads = new Set<string>();

    for (const m of node.members) {
      // Same-file function dependencies.
      for (const depName of m.localDeps) {
        const target = modBuilt.byFnName.get(depName);
        if (target === undefined || target === node) continue;
        if (seenFnEdge.has(depName)) continue;
        seenFnEdge.add(depName);
        const targetUnit = target.members.find((u) => u.name === depName) ?? null;
        node.functionEdges.push({
          localName: depName,
          remoteName: depName,
          target,
          sameFile: true,
          cut: false,
          kind: "inferred",
          stated: targetUnit?.stated ?? null,
        });
        enqueueExplore(target);
      }
      // Same-file `:init` bindings read.
      for (const b of m.initBindingsRead) initReads.add(b);
      // Cross-file import dependencies.
      for (const imp of m.imports) {
        if (seenFnEdge.has(imp.local)) continue;
        const targetMod = modulesByLocation.get(imp.module);
        if (targetMod === undefined) continue;
        const targetBuilt = buildModuleSccs(targetMod);
        if (!targetBuilt.ok) {
          log.push(targetBuilt.detail);
          return targetBuilt.kind === "refusal"
            ? { kind: "front-refusal", detail: targetBuilt.detail, log }
            : { kind: "tool-failure", detail: targetBuilt.detail, log };
        }
        const targetInspected = targetMod.inspected;
        if (targetInspected === null || targetMod.applicationsFailed || !targetInspected.stableFunctions.includes(imp.name)) continue;
        const targetNode = targetBuilt.built.byFnName.get(imp.name);
        if (targetNode === undefined || targetNode === node) continue;
        const withinSpan = targetNode.members.some(
          (u) => u.name === imp.name && imp.span[0] <= u.namePos[0] && u.namePos[1] <= imp.span[1],
        );
        if (!withinSpan) continue;
        seenFnEdge.add(imp.local);
        const targetUnit = targetNode.members.find((u) => u.name === imp.name) ?? null;
        node.functionEdges.push({
          localName: imp.local,
          remoteName: imp.name,
          target: targetNode,
          sameFile: false,
          cut: false,
          kind: "inferred",
          stated: targetUnit?.stated ?? null,
        });
        enqueueExplore(targetNode);
      }
    }

    // Same-file init edges: both function SCCs and per-statement init SCCs can
    // read bindings owned by other init SCCs in the same module.
    if (initReads.size > 0) {
      const classSet = new Set(ins.classes);
      const bindingByName = new Map(ins.initBindings.map((b) => [b.name, b]));
      const byTarget = new Map<SccNode, string[]>();
      for (const b of [...initReads].sort()) {
        const info = bindingByName.get(b);
        const target = info !== undefined
          ? modBuilt.byRefKey.get(info.ownerRefKey)
          : modBuilt.initNode;
        if (target === undefined || target === null || target === node) continue;
        let list = byTarget.get(target);
        if (list === undefined) {
          list = [];
          byTarget.set(target, list);
        }
        list.push(b);
      }
      for (const [target, readBindings] of byTarget) {
        const readsClass = readBindings.some((b) => classSet.has(b) || !bindingByName.has(b));
        const writtenInterfaces: [string, Canonical][] = [];
        let allWritten = !readsClass;
        for (const b of readBindings) {
          const info = bindingByName.get(b);
          if (info === undefined || !info.written || info.ownedCell || info.bindingInterface === null) {
            allWritten = false;
          } else {
            writtenInterfaces.push([b, info.bindingInterface]);
          }
        }
        node.initEdges.push({
          target,
          readBindings,
          readsClass,
          allWritten,
          writtenInterfaces,
          kind: readsClass ? "include-init" : allWritten ? "stated" : "inferred",
        });
        enqueueExplore(target);
      }
    }

    // Soundness invariant (`PassUnit.initPartition_sequence_safe`): every
    // top-level initialization statement runs sequentially at module load, so
    // an unverified init unit can mutate bindings or cells established by an
    // earlier init unit. Whenever any init unit is explored, an imported
    // module's function is explored for certification, or a function depends on
    // module init (`initReads.size > 0`), explore all init units of that module.
    if (node.hasInit || !node.isMain || initReads.size > 0) {
      for (const initN of modBuilt.initNodes) enqueueExplore(initN);
    }
  }

  const reachableNodes = [...reachableSet].sort((a, b) => (a.sortKey < b.sortKey ? -1 : a.sortKey > b.sortKey ? 1 : 0));
  if (reachableNodes.length === 0) {
    return { kind: "verdicts", lines: [], log };
  }

  // 3. Break cross-file SCC cycles deterministically (lexicographic acyclic cut to Ordinary).
  const nodeIndex = new Map<SccNode, number>(reachableNodes.map((n, i) => [n, i]));
  const crossAdj: number[][] = reachableNodes.map((n) => {
    const targets = new Set<number>();
    for (const e of n.functionEdges) {
      const ti = nodeIndex.get(e.target);
      if (ti !== undefined) targets.add(ti);
    }
    for (const ie of n.initEdges) {
      const ti = nodeIndex.get(ie.target);
      if (ti !== undefined) targets.add(ti);
    }
    return [...targets].sort((a, b) => a - b);
  });
  const crossSccs = tarjanScc(reachableNodes.length, crossAdj);
  for (const comp of crossSccs) {
    if (comp.length <= 1) continue;
    const inComp = new Set<SccNode>(comp.map((idx) => reachableNodes[idx]).filter((n): n is SccNode => n !== undefined));
    for (const node of inComp) {
      for (const e of node.functionEdges) {
        if (inComp.has(e.target) && node.sortKey < e.target.sortKey) {
          e.cut = true;
          e.kind = "ordinary";
        }
      }
    }
  }

  // 4. Classify edges (`stated` parallel vs `inferred` wait) and wire wait counts.
  const canParallelStated = options.force.length === 0;
  for (const node of reachableNodes) {
    const waitTargets = new Set<SccNode>();
    for (const e of node.functionEdges) {
      if (e.cut) {
        e.kind = "ordinary";
        continue;
      }
      if (canParallelStated && e.stated !== null && e.stated.parallelEligible) {
        e.kind = "stated";
      } else {
        e.kind = "inferred";
        waitTargets.add(e.target);
      }
    }
    for (const ie of node.initEdges) {
      if (ie.kind === "inferred") waitTargets.add(ie.target);
    }
    node.inferredRemaining = waitTargets.size;
    for (const dep of waitTargets) dep.dependents.push(node);
  }

  // Compute unbound imports via `--unit-worker 8` (`SourceClaimJson.unboundImports`)
  // when the fragment carries imported program modules. Fail closed on worker
  // timeout or error so `FilePlans.refuseUnbound` is never silently bypassed.
  const unboundByModule = new Map<string, Buffer>();
  const emptyArrayBuf = Buffer.from("[]", "utf8");
  if (rawModulesForUnbound !== null && mainForUnbound !== null) {
    const queryUnbound = (
      docWithModules: Canonical,
      label: string,
    ): { ok: true; unbound: Buffer } | { ok: false; detail: string } => {
      const reply = pool.callSync({ op: "unbound-imports", ast: docWithModules }, options.limitMs);
      if (reply.kind === "timed-out") {
        return {
          ok: false,
          detail: `timeout: verifier --unit-worker unbound-imports (${label}) did not finish within ${options.limitMs / 1000} s`,
        };
      }
      if (reply.kind !== "ok") {
        return {
          ok: false,
          detail: `tool failure: verifier --unit-worker unbound-imports (${label}) failed: ${reply.message}`,
        };
      }
      let parsed: Canonical;
      try {
        parsed = parseJson(reply.line, "unbound-imports");
      } catch (error) {
        return {
          ok: false,
          detail: `tool failure: verifier --unit-worker unbound-imports (${label}): ${error instanceof Error ? error.message : String(error)}`,
        };
      }
      const err = decodeWorkerError(parsed);
      if (err !== null) {
        return {
          ok: false,
          detail: `tool failure: verifier --unit-worker unbound-imports (${label}): ${err}`,
        };
      }
      const unboundVal = asObject(parsed, "unbound-imports")["unbound"];
      if (unboundVal === undefined) {
        return { ok: false, detail: `tool failure: verifier --unit-worker unbound-imports (${label}): missing unbound field` };
      }
      return { ok: true, unbound: jsonBuf(unboundVal) };
    };
    const mainUnbound = queryUnbound(mainForUnbound, mainLocation);
    if (!mainUnbound.ok) {
      log.push(mainUnbound.detail);
      return { kind: "tool-failure", detail: mainUnbound.detail, log };
    }
    unboundByModule.set(mainLocation, mainUnbound.unbound);
    for (const [loc, entry] of modulesByLocation) {
      if (entry.isMain || entry.inspected === null || entry.astForUnbound === null) continue;
      if (entry.inspected.units.some((u) => u.imports.some((imp) => modulesByLocation.has(imp.module)))) {
        const modUnbound = queryUnbound({ ...entry.astForUnbound, modules: rawModulesForUnbound }, loc);
        if (!modUnbound.ok) {
          log.push(modUnbound.detail);
          return { kind: "tool-failure", detail: modUnbound.detail, log };
        }
        unboundByModule.set(loc, modUnbound.unbound);
      }
    }
  }
  // Release parsed AST trees before Pass 1; all subsequent calls splice off-heap `astBuf`.
  mainForUnbound = null;
  rawModulesForUnbound = null;
  for (const entry of modulesByLocation.values()) entry.astForUnbound = null;

  // 5. Global ready queue + content-addressed `"unit"` store + persistent pool.
  const mainTotalUnits = reachableNodes.filter((n) => n.isMain).length;
  let mainCompletedUnits = 0;

  // Whether `node` is closed-accepted: accepted itself, with every same-file
  // dependency and every assumed cross-file dependency also closed-accepted.
  const isClosedAccepted = (node: SccNode, visiting: Set<SccNode> = new Set()): boolean => {
    if (visiting.has(node)) return true;
    if (node.output === null || !node.output.verdict.accepted) return false;
    visiting.add(node);
    const modBuilt = sccsByModule.get(node.location);
    if (modBuilt !== undefined && (!node.isMain || node.hasInit || node.initEdges.length > 0)) {
      for (const initN of modBuilt.initNodes) {
        if (!isClosedAccepted(initN, visiting)) return false;
      }
    }
    for (const e of node.functionEdges) {
      if (e.cut) continue;
      if (e.sameFile) {
        if (!isClosedAccepted(e.target, visiting)) return false;
      } else {
        const fb = node.fallbackState.get(e.localName);
        if (fb === "ordinary") continue;
        if (e.kind === "stated" && fb === undefined) {
          if (!isClosedAccepted(e.target, visiting)) return false;
        } else {
          const member = e.target.output?.members.get(e.remoteName);
          if (member !== undefined && member.kind === "function" && member.certified &&
              !isClosedAccepted(e.target, visiting)) return false;
        }
      }
    }
    for (const ie of node.initEdges) {
      if (!isClosedAccepted(ie.target, visiting)) return false;
    }
    return true;
  };

  // During Pass 1, a target whose own verdict is accepted may have parallel
  // `stated` callees or a `stated`/`include-init` `:init` still in flight
  // (`execution === null`). Treat still-pending transitive dependencies as
  // optimistically accepted during Pass 1; Step 6 verifies `isClosedAccepted`
  // once Pass 1 finishes and falls back to `ordinary` + recheck if any failed.
  const isClosedAcceptedOrPending = (node: SccNode, visiting: Set<SccNode> = new Set()): boolean => {
    if (visiting.has(node)) return true;
    if (node.execution === null) return true;
    if (node.output === null || !node.output.verdict.accepted) return false;
    visiting.add(node);
    const modBuilt = sccsByModule.get(node.location);
    if (modBuilt !== undefined && (!node.isMain || node.hasInit || node.initEdges.length > 0)) {
      for (const initN of modBuilt.initNodes) {
        if (!isClosedAcceptedOrPending(initN, visiting)) return false;
      }
    }
    for (const e of node.functionEdges) {
      if (e.cut) continue;
      if (e.sameFile) {
        if (!isClosedAcceptedOrPending(e.target, visiting)) return false;
      } else {
        const fb = node.fallbackState.get(e.localName);
        if (fb === "ordinary") continue;
        if (e.kind === "stated" && fb === undefined) {
          if (!isClosedAcceptedOrPending(e.target, visiting)) return false;
        } else {
          const member = e.target.output?.members.get(e.remoteName);
          if (member !== undefined && member.kind === "function" && member.certified &&
              !isClosedAcceptedOrPending(e.target, visiting)) return false;
        }
      }
    }
    for (const ie of node.initEdges) {
      if (!isClosedAcceptedOrPending(ie.target, visiting)) return false;
    }
    return true;
  };

  const buildUnitArgs = (node: SccNode, optimisticClosed: boolean): {
    calleesBuf: Buffer;
    bindingsBuf: Buffer;
    includeInit: boolean;
    crossCertified: Set<string>;
  } => {
    const calleeEntries: [string, Buffer][] = [];
    const crossCertified = new Set<string>();
    const pairBuf = (name: string, valueBuf: Buffer): Buffer =>
      Buffer.concat([openBracketBuf, Buffer.from(JSON.stringify(name) + ",", "utf8"), valueBuf, closeBracketBuf]);
    const ordinaryBuf = jsonBuf({ kind: "ordinary" });
    for (const e of node.functionEdges) {
      const fb = node.fallbackState.get(e.localName);
      if (e.cut || fb === "ordinary") {
        calleeEntries.push([e.localName, pairBuf(e.localName, ordinaryBuf)]);
        continue;
      }
      const calleeUnit = e.sameFile ? "" : `callee:${e.localName}#${e.remoteName}`;
      if (e.kind === "stated" && fb === undefined && e.stated !== null) {
        calleeEntries.push([e.localName, pairBuf(e.localName, jsonBuf({
          kind: "stated",
          effect: e.stated.effect,
          ensures: e.stated.ensures,
          guard: e.stated.guard,
          unit: calleeUnit,
        }))]);
        continue;
      }
      // `inferred` or `fallback === "certified"`: consume target's published interface.
      // Cross-file imports require `certified: true` and closed-accepted target
      // (matching `establishChecked` across modules); accepted same-file callees
      // that are not `RowTable`-certifiable (generic, rest-variadic, non-laid-out)
      // use `kind: "sameFile"`.
      const acceptedTarget = e.target.output?.verdict.accepted === true;
      const member = acceptedTarget ? e.target.output?.members.get(e.remoteName) : undefined;
      if (member !== undefined && member.kind === "function" && !member.ordinary) {
        const targetClosed = e.sameFile || (optimisticClosed ? isClosedAcceptedOrPending(e.target) : isClosedAccepted(e.target));
        if (member.certified && member.rowTableBuf !== null && targetClosed) {
          if (!e.sameFile) crossCertified.add(e.localName);
          calleeEntries.push([e.localName, pairBuf(e.localName, buildJsonObject([
            ["kind", jsonBuf("certified")],
            ["effect", jsonBuf(member.effect)],
            ["ensures", jsonBuf(member.ensures)],
            ["guard", jsonBuf(member.guard)],
            ["rowTable", member.rowTableBuf],
            ["unit", jsonBuf(calleeUnit)],
          ]))]);
        } else if (e.sameFile) {
          calleeEntries.push([e.localName, pairBuf(e.localName, jsonBuf({
            kind: "sameFile",
            effect: member.effect,
            ensures: member.ensures,
            guard: member.guard,
            unit: calleeUnit,
          }))]);
        } else {
          calleeEntries.push([e.localName, pairBuf(e.localName, ordinaryBuf)]);
        }
      } else {
        calleeEntries.push([e.localName, pairBuf(e.localName, ordinaryBuf)]);
      }
    }
    calleeEntries.sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
    const calleesBuf = buildJsonArray(calleeEntries.map((x) => x[1]));

    const bindingEntries: [string, Buffer][] = [];
    let includeInit = false;
    for (const ie of node.initEdges) {
      if (ie.kind === "include-init") {
        includeInit = true;
      } else if (ie.kind === "stated") {
        for (const [bName, iface] of ie.writtenInterfaces) {
          bindingEntries.push([bName, pairBuf(bName, jsonBuf(iface))]);
        }
      } else {
        const initOut = ie.target.output;
        let allPresent = initOut !== null;
        if (initOut !== null) {
          for (const bName of ie.readBindings) {
            const member = initOut.members.get(bName);
            if (member !== undefined && member.kind === "binding") {
              bindingEntries.push([bName, pairBuf(bName, member.rawBuf)]);
            } else {
              allPresent = false;
            }
          }
        }
        if (!allPresent) {
          includeInit = true;
        }
      }
    }
    if (includeInit) bindingEntries.length = 0;
    bindingEntries.sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
    const bindingsBuf = buildJsonArray(bindingEntries.map((x) => x[1]));
    return { calleesBuf, bindingsBuf, includeInit, crossCertified };
  };

  type PreparedUnit = {
    node: SccNode;
    inputBuf: Buffer | null;
    declMap: Map<string, Canonical> | null;
    manifest: Canonical;
    manifestText: string;
    key: string | null;
    ineligible: string | null;
    attempt: string;
    startedAt: number;
    claimDeadline: number;
    lastClaimCheck: number;
    release: (() => void) | null;
  };

  const makeAttemptRecord = (
    prep: PreparedUnit,
    execution: Execution,
    exitStatus: number | null,
    elapsedMs: number,
    cpu: Cpu,
    replay: Replay | null,
  ): AttemptRecord => ({
    attempt: prep.attempt,
    stage: "unit",
    key: prep.key,
    ineligible: prep.ineligible,
    manifest: prep.manifest,
    context: execution === "replayed" || execution === "timeout-replayed" ? null : { program, directory: "unit-worker" },
    forced: storeForced,
    limitMs: options.limitMs,
    execution,
    exitStatus,
    elapsedMs,
    cpu: replay ? replay.stored.cpu : cpu,
    replay,
  });

  const verdictKindOf = (node: SccNode): UnitVerdict => {
    if (node.execution === "timed-out" || node.execution === "timeout-replayed") return "timed-out";
    if (node.memoryError !== null || node.toolError !== null) return "failed";
    return node.output?.verdict.accepted === true ? "verified" : "refused";
  };

  const readyQueue: SccNode[] = reachableNodes.filter((n) => n.inferredRemaining === 0);
  const claimWaiters: PreparedUnit[] = [];
  const activeClaims = new Set<() => void>();
  const acquireClaim = (prep: PreparedUnit, release: () => void): void => {
    const wrapped = (): void => {
      if (activeClaims.delete(wrapped)) release();
    };
    activeClaims.add(wrapped);
    prep.release = wrapped;
  };
  let inFlightProjects = 0;
  let inFlightChecks = 0;
  let fatalError: string | null = null;

  const finishNode = (
    prep: PreparedUnit,
    execution: Execution,
    exitStatus: number | null,
    elapsedMs: number,
    cpu: Cpu,
    replay: Replay | null,
    isRecheck: boolean,
  ): void => {
    prep.release?.();
    prep.release = null;
    prep.inputBuf = null;
    const node = prep.node;
    node.execution = execution;
    if (node.isMain && node.output !== null) {
      const declMap = prep.declMap ?? new Map<string, Canonical>();
      node.remappedContracts = node.output.verdict.contracts
        .map((c) => remapContractRead(c, declMap))
        .filter((c): c is ContractRead => c !== null);
      node.output.verdict.contracts = [];
    }
    prep.declMap = null;
    const record = makeAttemptRecord(prep, execution, exitStatus, elapsedMs, cpu, replay);
    if (node.isMain) {
      if (!isRecheck) mainCompletedUnits++;
      options.recorder?.finishUnit(record, node.wireUnitId, verdictKindOf(node), mainCompletedUnits, mainTotalUnits);
    } else {
      options.recorder?.finish(record);
    }
    if (!isRecheck) {
      for (const dep of node.dependents) {
        dep.inferredRemaining--;
        if (dep.inferredRemaining === 0) readyQueue.push(dep);
      }
    }
  };

  const tryStoreReplay = (prep: PreparedUnit, isRecheck: boolean): boolean => {
    if (store === null || storeForced || prep.key === null) return false;
    const found = store.finished("unit", prep.key, prep.manifestText);
    if (found) {
      const out = decodeUnitOutput(text(found.result.stdout).trim(), prep.node.isMain);
      prep.node.output = out;
      prep.node.lastInterfaceDigest = out.interfaceDigest;
      finishNode(
        prep,
        "replayed",
        found.result.exitStatus,
        performance.now() - prep.startedAt,
        found.result.measurement.cpu,
        {
          lookupMs: found.lookupMs,
          validationMs: found.validationMs,
          materializationMs: 0,
          stored: found.result.measurement,
        },
        isRecheck,
      );
      return true;
    }
    if (!retryingTimeouts()) {
      const observed = store.timeout("unit", prep.key, prep.manifestText, options.limitMs, resourcePolicy);
      if (observed) {
        prep.node.output = null;
        prep.node.timeoutLimitMs = observed.observation.limitMs;
        prep.node.timeoutAttempt = observed.observation.attempt;
        finishNode(
          prep,
          "timeout-replayed",
          null,
          performance.now() - prep.startedAt,
          observed.observation.cpu,
          {
            lookupMs: observed.lookupMs,
            validationMs: 0,
            materializationMs: 0,
            stored: {
              attempt: observed.observation.attempt,
              elapsedMs: observed.observation.elapsedMs,
              limitMs: observed.observation.limitMs,
              cpu: observed.observation.cpu,
            },
          },
          isRecheck,
        );
        return true;
      }
    }
    return false;
  };

  const dispatchCheck = (prep: PreparedUnit, isRecheck: boolean): void => {
    const inputBuf = prep.inputBuf;
    if (inputBuf === null) throw Error(`missing projected input for ${prep.node.wireUnitId}`);
    prep.inputBuf = null;
    inFlightChecks++;
    if (prep.node.isMain) options.recorder?.starting("unit", prep.node.wireUnitId);
    else options.recorder?.starting("unit");
    pool.submitRaw(
      buildJsonLine([
        ["op", jsonBuf("check-unit")],
        ["input", inputBuf],
      ]),
      options.limitMs,
      (reply) => {
      inFlightChecks--;
      const elapsedMs = performance.now() - prep.startedAt;
      const codeErr = codeFailure(processCode);
      const ineligible = prep.ineligible ?? codeErr;
      const publishKey = ineligible === null ? prep.key : null;
      if (reply.kind === "ok") {
        try {
          const out = decodeUnitOutput(reply.line, prep.node.isMain);
          prep.node.output = out;
          prep.node.lastInterfaceDigest = out.interfaceDigest;
          if (store !== null && publishKey !== null) {
            store.publishFinished("unit", publishKey, {
              input: prep.manifestText,
              exitStatus: 0,
              stdout: Buffer.from(reply.line + "\n", "utf8"),
              stderr: Buffer.alloc(0),
              outputs: [],
              measurement: { attempt: prep.attempt, elapsedMs, limitMs: options.limitMs, cpu: reply.cpu },
            });
          }
          finishNode(prep, "executed", 0, elapsedMs, reply.cpu, null, isRecheck);
        } catch (error) {
          prep.node.output = null;
          prep.node.toolError = error instanceof Error ? error.message : String(error);
          finishNode(prep, "failed", null, elapsedMs, reply.cpu, null, isRecheck);
        }
      } else if (reply.kind === "timed-out") {
        prep.node.output = null;
        prep.node.timeoutLimitMs = options.limitMs;
        prep.node.timeoutAttempt = prep.attempt;
        if (store !== null && publishKey !== null) {
          store.publishTimeout("unit", publishKey, {
            input: prep.manifestText,
            attempt: prep.attempt,
            elapsedMs,
            limitMs: options.limitMs,
            policy: resourcePolicy,
            cpu: reply.cpu,
          });
        }
        finishNode(prep, "timed-out", null, elapsedMs, reply.cpu, null, isRecheck);
      } else if (reply.kind === "memory-limit") {
        prep.node.output = null;
        prep.node.memoryError = reply.message;
        finishNode(prep, "failed", null, elapsedMs, reply.cpu, null, isRecheck);
      } else {
        prep.node.output = null;
        prep.node.toolError = reply.message;
        finishNode(prep, "failed", null, elapsedMs, reply.cpu, null, isRecheck);
      }
    });
  };

  const prepareAndSubmit = (node: SccNode, isRecheck: boolean): void => {
    const modEntry = modulesByLocation.get(node.location);
    if (modEntry === undefined) {
      fatalError = `missing module entry for ${node.location}`;
      return;
    }
    const { calleesBuf, bindingsBuf, includeInit, crossCertified } = buildUnitArgs(node, !isRecheck);
    node.lastCrossCertified = crossCertified;
    const unboundBuf = unboundByModule.get(node.location) ?? emptyArrayBuf;
    const unitForce = node.isMain ? options.force.filter((f) => f !== "imports") : [...options.force];
    const baseReqParts: [string, Buffer][] = [
      ["op", jsonBuf("project-unit")],
      ["moduleId", modEntry.moduleIdBuf],
      ["location", jsonBuf(node.location)],
      ["members", jsonBuf(node.memberRefs)],
      ["callees", calleesBuf],
      ["bindings", bindingsBuf],
      ["unbound", unboundBuf],
      ["fuel", jsonBuf(options.fuel)],
      ["budget", budgetBuf],
      ["force", jsonBuf(unitForce)],
      ["counting", jsonBuf(options.counting)],
      ["familySelection", jsonBuf(options.familySelection)],
      ["needDeclMap", jsonBuf(node.isMain)],
    ];
    if (includeInit) baseReqParts.push(["includeInit", jsonBuf(true)]);
    if (modEntry.absentNames.size > 0) baseReqParts.push(["hasAbsent", jsonBuf(true)]);
    inFlightProjects++;
    pool.submitWithModule(
      modEntry.moduleId,
      (includeAst) => buildJsonLine(includeAst ? [...baseReqParts, ["ast", modEntry.astBuf]] : baseReqParts),
      options.limitMs,
      (projReply) => {
      inFlightProjects--;
      if (fatalError !== null) return;
      if (projReply.kind === "timed-out") {
        fatalError = `timeout: verifier --unit-worker project-unit (${node.wireUnitId}) did not finish within ${options.limitMs / 1000} s`;
        return;
      }
      if (projReply.kind !== "ok") {
        fatalError = `tool failure: verifier --unit-worker project-unit (${node.wireUnitId}): ${projReply.message}`;
        return;
      }
      let projected: ProjectedUnit;
      try {
        const parsed = parseJson(projReply.line, "project-unit reply");
        const err = decodeWorkerError(parsed);
        if (err !== null) {
          fatalError = `project-unit (${node.wireUnitId}): ${err}`;
          return;
        }
        projected = decodeProjectedUnit(parsed, node.isMain);
      } catch (error) {
        fatalError = `project-unit (${node.wireUnitId}): ${error instanceof Error ? error.message : String(error)}`;
        return;
      }
      const manifest: Canonical = {
        stage: "unit",
        ...unitImpl.manifest,
        inputDigest: projected.inputDigest,
      };
      const manifestText = canonical(manifest);
      const ineligible = unitImpl.ineligible ?? codeFailure(processCode);
      const key = ineligible === null ? sha256(manifestText) : null;
      const startedAt = performance.now();
      const prep: PreparedUnit = {
        node,
        inputBuf: projected.inputBuf,
        declMap: projected.declMap,
        manifest,
        manifestText,
        key,
        ineligible,
        attempt: randomUUID(),
        startedAt,
        claimDeadline: startedAt + claimWaitMs(options.limitMs),
        lastClaimCheck: 0,
        release: null,
      };
      if (tryStoreReplay(prep, isRecheck)) {
        prep.inputBuf = null;
        return;
      }
      if (store !== null && !storeForced && prep.key !== null) {
        const claimed = store.claim("unit", prep.key);
        if (claimed === "held") {
          prep.lastClaimCheck = performance.now();
          claimWaiters.push(prep);
          return;
        }
        acquireClaim(prep, claimed);
        if (tryStoreReplay(prep, isRecheck)) {
          prep.inputBuf = null;
          return;
        }
      }
      dispatchCheck(prep, isRecheck);
    });
  };

  const maxInFlightProjects = Math.max(1, Math.min(pool.capacity, 2));

  const runQueue = (isRecheck: boolean): { ok: true } | { ok: false; detail: string } => {
    fatalError = null;
    try {
      while (fatalError === null && (readyQueue.length > 0 || claimWaiters.length > 0 || inFlightProjects > 0 || inFlightChecks > 0)) {
        let progressed = false;
        while (
          readyQueue.length > 0 &&
          fatalError === null &&
          inFlightProjects < maxInFlightProjects &&
          inFlightProjects + inFlightChecks < pool.capacity
        ) {
          const node = readyQueue.shift();
          if (node === undefined) break;
          prepareAndSubmit(node, isRecheck);
          progressed = true;
        }
        if (pool.step()) progressed = true;
        const now = performance.now();
        for (let i = claimWaiters.length - 1; i >= 0; i--) {
          const prep = claimWaiters[i];
          if (prep === undefined) continue;
          if (now - prep.lastClaimCheck < claimPollMs) continue;
          prep.lastClaimCheck = now;
          if (tryStoreReplay(prep, isRecheck)) {
            prep.inputBuf = null;
            claimWaiters.splice(i, 1);
            progressed = true;
            continue;
          }
          if (now > prep.claimDeadline) {
            prep.inputBuf = null;
            claimWaiters.splice(i, 1);
            prep.node.toolError = `stage claim deadline exceeded for unit ${prep.node.wireUnitId}`;
            finishNode(prep, "failed", null, now - prep.startedAt, { unavailable: "waiting for an execution claim" }, null, isRecheck);
            progressed = true;
            continue;
          }
          if (store !== null && prep.key !== null) {
            const claimed = store.claim("unit", prep.key);
            if (claimed !== "held") {
              claimWaiters.splice(i, 1);
              acquireClaim(prep, claimed);
              if (tryStoreReplay(prep, isRecheck)) prep.inputBuf = null;
              else dispatchCheck(prep, isRecheck);
              progressed = true;
            }
          }
        }
        if (fatalError === null && !progressed && (claimWaiters.length > 0 || inFlightProjects > 0 || inFlightChecks > 0)) {
          Atomics.wait(pauseArray, 0, 0, (inFlightProjects > 0 || inFlightChecks > 0) ? workerPollMs : claimPollMs);
        }
      }
      return fatalError === null ? { ok: true } : { ok: false, detail: fatalError };
    } finally {
      for (const release of [...activeClaims]) release();
      activeClaims.clear();
      for (const prep of claimWaiters) prep.release = null;
      claimWaiters.length = 0;
    }
  };

  // Run initial DAG pass.
  const firstPass = runQueue(false);
  if (!firstPass.ok) {
    log.push(firstPass.detail);
    return { kind: "tool-failure", detail: firstPass.detail, log };
  }

  // 6. Link-time check for parallel `stated` edges + single-step fallback:
  //    - function `stated` edges: `certified` when callee accepted with a
  //      tightened/different RowTable, `ordinary` when callee refused/uncertified.
  //    - `:init` `stated` (`written`) edges: if caller was refused and `:init`
  //      published a tighter `claimed` BindingInterface (e.g. a const closure
  //      annotated with an arrow type), re-check caller with `:init`'s bindings.
  for (let round = 0; round < reachableNodes.length + 1; round++) {
    const toRecheck = new Set<SccNode>();
    for (const node of reachableNodes) {
      if (node.output === null) continue;
      if (!node.output.verdict.accepted) {
        let recheckInit = false;
        for (const ie of node.initEdges) {
          if (ie.kind === "stated" && ie.target.output?.verdict.accepted === true) {
            const initOut = ie.target.output;
            const hasTighter = ie.readBindings.some((b) => {
              const m = initOut.members.get(b);
              return m !== undefined && m.kind === "binding" && m.bindingKind !== "written";
            });
            if (hasTighter) {
              ie.kind = "inferred";
              recheckInit = true;
            }
          }
        }
        if (recheckInit) toRecheck.add(node);
        continue;
      }
      for (const e of node.functionEdges) {
        if (e.kind !== "stated" || e.cut || node.fallbackState.has(e.localName) || e.stated === null) continue;
        const target = e.target;
        const iface = target.output?.verdict.accepted === true ? target.output.members.get(e.remoteName) : undefined;
        const certifiedTarget = iface !== undefined && iface.kind === "function" && iface.certified &&
          (e.sameFile || isClosedAccepted(target));
        let ok = false;
        if (certifiedTarget &&
            iface.rowTableBuf !== null &&
            canonical(iface.effect) === canonical(e.stated.effect) &&
            canonical(iface.ensures) === canonical(e.stated.ensures) &&
            canonical(iface.guard) === canonical(e.stated.guard)) {
          const callerTable = node.output.assumed.get(e.localName);
          if (callerTable === undefined) {
            ok = true;
          } else if (iface.name === e.localName && iface.rowTableHash === callerTable.hash) {
            ok = true;
          } else {
            const matchReply = pool.callSyncRaw(
              buildJsonLine([
                ["op", jsonBuf("match-rows")],
                ["callee", iface.rowTableBuf],
                ["calleeName", jsonBuf(iface.name)],
                ["caller", callerTable.buf],
                ["callerName", jsonBuf(e.localName)],
              ]),
              options.limitMs,
            );
            if (matchReply.kind === "ok") {
              const parsed = parseJson(matchReply.line, "match-rows");
              const err = decodeWorkerError(parsed);
              if (err === null) ok = asBool(asObject(parsed, "match-rows")["ok"], "match-rows.ok");
            }
          }
        }
        const sameFileAccepted = e.sameFile && iface !== undefined && iface.kind === "function";
        if (!ok) {
          node.fallbackState.set(e.localName, (certifiedTarget || sameFileAccepted) ? "certified" : "ordinary");
          toRecheck.add(node);
        }
      }
      // Verify every cross-file certified callee consumed optimistically in Pass 1
      // while its module's `:init` or parallel `stated` dependencies were still in flight.
      for (const e of node.functionEdges) {
        if (e.sameFile || e.cut || !node.lastCrossCertified.has(e.localName)) continue;
        if (node.fallbackState.get(e.localName) === "ordinary") continue;
        if (!isClosedAccepted(e.target)) {
          node.fallbackState.set(e.localName, "ordinary");
          toRecheck.add(node);
        }
      }
    }
    if (toRecheck.size === 0) break;
    // Re-run invalidated callers and propagate interface or acceptance changes
    // transitively across the downstream non-cut DAG in topological order.
    const nonCutDepsOf = (n: SccNode): SccNode[] => {
      const deps: SccNode[] = [];
      for (const e of n.functionEdges) {
        if (!e.cut && !deps.includes(e.target)) deps.push(e.target);
      }
      for (const ie of n.initEdges) {
        if (!deps.includes(ie.target)) deps.push(ie.target);
      }
      return deps;
    };
    const nonCutDependents = new Map<SccNode, SccNode[]>();
    for (const n of reachableNodes) nonCutDependents.set(n, []);
    for (const n of reachableNodes) {
      for (const target of nonCutDepsOf(n)) {
        nonCutDependents.get(target)?.push(n);
      }
    }
    const readsTargetInterface = (dep: SccNode, target: SccNode): boolean => {
      if (dep.initEdges.some((ie) => ie.target === target && ie.kind === "inferred")) return true;
      return dep.functionEdges.some((e) => {
        if (e.cut || e.target !== target) return false;
        const fb = dep.fallbackState.get(e.localName);
        return (e.kind === "inferred" && fb !== "ordinary") || fb === "certified";
      });
    };
    const pending = new Set<SccNode>(toRecheck);
    for (let waveStep = 0; pending.size > 0 && waveStep < reachableNodes.length + 1; waveStep++) {
      // Transitive downstream cone of `pending`: no node in `pending` runs before
      // any upstream node in `cone` that could still change its inputs.
      const cone = new Set<SccNode>(pending);
      const stack: SccNode[] = [...pending];
      while (stack.length > 0) {
        const cur = stack.pop();
        if (cur === undefined) break;
        for (const dep of nonCutDependents.get(cur) ?? []) {
          if (!cone.has(dep)) {
            cone.add(dep);
            stack.push(dep);
          }
        }
      }
      let wave = [...pending].filter((n) => nonCutDepsOf(n).every((u) => !cone.has(u)));
      if (wave.length === 0) {
        // Defensive fallback if an un-cut init cycle ever arose: break by lowest sortKey.
        const first = [...pending].sort((a, b) => (a.sortKey < b.sortKey ? -1 : a.sortKey > b.sortKey ? 1 : 0))[0];
        if (first !== undefined) wave = [first];
      }
      const beforeState = new Map<SccNode, { digest: string | null; accepted: boolean; closed: boolean }>();
      for (const n of wave) {
        pending.delete(n);
        beforeState.set(n, {
          digest: n.lastInterfaceDigest,
          accepted: n.output?.verdict.accepted === true,
          closed: isClosedAccepted(n),
        });
        n.recheckCount++;
        readyQueue.push(n);
      }
      const wavePass = runQueue(true);
      if (!wavePass.ok) {
        log.push(wavePass.detail);
        return { kind: "tool-failure", detail: wavePass.detail, log };
      }
      for (const n of wave) {
        const before = beforeState.get(n);
        const afterAccepted = n.output?.verdict.accepted === true;
        const afterClosed = isClosedAccepted(n);
        const changed = before === undefined ||
          n.lastInterfaceDigest !== before.digest ||
          afterAccepted !== before.accepted ||
          afterClosed !== before.closed;
        if (changed) {
          for (const dep of nonCutDependents.get(n) ?? []) {
            if (readsTargetInterface(dep, n)) pending.add(dep);
          }
        }
      }
    }
  }

  // 7. Render physical refusals (only on refused units) and assemble verdict lines.
  const renderRefusal = (node: SccNode): RenderedRefusal => {
    if (node.renderedRefusal !== null) return node.renderedRefusal;
    const out = node.output;
    if (out === null || out.verdict.accepted) throw Error("renderRefusal called on non-refused unit");
    const modEntry = modulesByLocation.get(node.location);
    const fallbackContracts = node.remappedContracts;
    if (modEntry !== undefined) {
      const { calleesBuf, bindingsBuf, includeInit } = buildUnitArgs(node, false);
      const unboundBuf = unboundByModule.get(node.location) ?? emptyArrayBuf;
      const unitForce = node.isMain ? options.force.filter((f) => f !== "imports") : [...options.force];
      const baseReqParts: [string, Buffer][] = [
        ["op", jsonBuf("render-refusal")],
        ["moduleId", modEntry.moduleIdBuf],
        ["location", jsonBuf(node.location)],
        ["members", jsonBuf(node.memberRefs)],
        ["callees", calleesBuf],
        ["bindings", bindingsBuf],
        ["unbound", unboundBuf],
        ["fuel", jsonBuf(options.fuel)],
        ["budget", budgetBuf],
        ["force", jsonBuf(unitForce)],
        ["counting", jsonBuf(options.counting)],
        ["familySelection", jsonBuf(options.familySelection)],
        ["verdict", out.verdict.rawBuf],
      ];
      if (includeInit) baseReqParts.push(["includeInit", jsonBuf(true)]);
      if (modEntry.absentNames.size > 0) baseReqParts.push(["hasAbsent", jsonBuf(true)]);
      const reply = pool.callSyncWithModule(
        modEntry.moduleId,
        (includeAst) => buildJsonLine(includeAst ? [...baseReqParts, ["ast", modEntry.astBuf]] : baseReqParts),
        options.limitMs,
      );
      if (reply.kind === "ok") {
        const parsed = parseJson(reply.line, "render-refusal");
        const err = decodeWorkerError(parsed);
        if (err === null) {
          const obj = asObject(parsed, "render-refusal");
          const elabRaw = obj["elaboration"];
          const rendered: RenderedRefusal = {
            refusal: asString(obj["refusal"], "render-refusal.refusal"),
            elaboration: elabRaw === null || elabRaw === undefined ? null : asString(elabRaw, "render-refusal.elaboration"),
            contracts: asArray(obj["contracts"], "render-refusal.contracts").map((c) => decodeContractRead(c, "rendered contract")),
          };
          node.renderedRefusal = rendered;
          return rendered;
        }
      }
    }
    const fallback: RenderedRefusal = {
      refusal: fallbackFormatStoredFailure(out.verdict.refusal),
      elaboration: out.verdict.elaboration,
      contracts: fallbackContracts,
    };
    node.renderedRefusal = fallback;
    return fallback;
  };

  // Map a unit's external `depends` and same-file `localDepends` (`UnitRef[]`) +
  // its compositional graph edges to physical dependency unit IDs.
  const resolvePhysicalDepends = (
    node: SccNode,
    rawDeps: readonly string[],
    localDeps: readonly Canonical[],
  ): string[] => {
    const out = new Set<string>();
    const modBuilt = sccsByModule.get(node.location);
    const unitIdMap = modulesByLocation.get(node.location)?.inspected?.unitIds;
    for (const dep of rawDeps) {
      if (dep.startsWith("module:")) {
        out.add(dep);
      } else if (dep.startsWith("callee:")) {
        const edge = node.functionEdges.find((e) => !e.sameFile && `callee:${e.localName}#${e.remoteName}` === dep);
        if (edge !== undefined && edge.target !== node) out.add(edge.target.wireUnitId);
      } else if (isInitUnitId(dep)) {
        const initTarget = modBuilt?.byUnitId.get(dep) ?? modBuilt?.initNode;
        if (initTarget !== undefined && initTarget !== null && initTarget !== node) out.add(initTarget.wireUnitId);
      } else {
        const name = dep.replace(/@.*$/, "");
        const target = modBuilt?.byFnName.get(name);
        if (target !== undefined && target !== node) out.add(target.wireUnitId);
      }
    }
    for (const ref of localDeps) {
      const target = modBuilt?.byRefKey.get(canonical(ref));
      if (target !== undefined && target !== node) {
        out.add(target.wireUnitId);
      } else {
        const phys = unitIdMap?.get(canonical(ref));
        if (phys !== undefined && phys !== node.leaderUnitId) {
          out.add(node.isMain ? phys : `module:${node.location}#${phys}`);
        }
      }
    }
    // Include compositional edges whose contract was actually assumed (`stated` or `certified`),
    // plus `:init` whenever the unit reads a top-level binding from `:init`.
    for (const e of node.functionEdges) {
      const fb = node.fallbackState.get(e.localName);
      if (e.cut || fb === "ordinary") continue;
      if (e.kind === "stated" && fb === undefined) {
        out.add(e.target.wireUnitId);
      } else {
        const acceptedTarget = e.target.output?.verdict.accepted === true;
        const member = acceptedTarget ? e.target.output?.members.get(e.remoteName) : undefined;
        if (member !== undefined && member.kind === "function" && !member.ordinary &&
            (e.sameFile || (member.certified && isClosedAccepted(e.target)))) {
          out.add(e.target.wireUnitId);
        }
      }
    }
    for (const ie of node.initEdges) {
      if (ie.target !== node) out.add(ie.target.wireUnitId);
    }
    if (modBuilt !== undefined && (!node.isMain || (!node.hasInit && node.initEdges.length > 0))) {
      for (const initN of modBuilt.initNodes) {
        if (initN !== node) out.add(initN.wireUnitId);
      }
    }
    return [...out];
  };

  const lines: ScheduledUnitLine[] = [];
  let canPublishFastPath = store !== null && !storeForced && fileFastPathKey !== null && codeFailure(processCode) === null;
  for (const node of reachableNodes) {
    if (node.toolError !== null) {
      log.push(`unit ${node.wireUnitId}: tool failure: ${node.toolError}`);
      return { kind: "tool-failure", detail: `tool failure: verifier --unit-worker failed checking ${node.wireUnitId}: ${node.toolError}`, log };
    }
    if (node.memoryError !== null) {
      canPublishFastPath = false;
      log.push(`unit ${node.wireUnitId}: tool failure: ${node.memoryError}`);
      continue;
    }
    if (node.execution === "timed-out" || node.execution === "timeout-replayed") {
      canPublishFastPath = false;
      const limitSec = (node.timeoutLimitMs ?? options.limitMs) / 1000;
      const msg = `timeout: verifier --unit-worker did not finish within ${limitSec} s` +
        (node.execution === "timeout-replayed" ? " (an earlier attempt; TSCERT_RETRY_TIMEOUTS=1 runs it again)" : "");
      lines.push({
        unit: node.wireUnitId,
        members: [...node.memberUnitIds],
        refusal: msg,
        elaboration: null,
        contracts: [],
      });
      log.push(`unit ${node.wireUnitId}: ${msg}`);
      continue;
    }
    if (node.output === null) {
      const msg = `tool failure: verifier --unit-worker produced no output for ${node.wireUnitId}`;
      log.push(msg);
      return { kind: "tool-failure", detail: msg, log };
    }
    const v = node.output.verdict;
    if (v.accepted) {
      const depends = resolvePhysicalDepends(node, v.depends, v.localDepends);
      const contracts = node.isMain ? node.remappedContracts : [];
      const line: ScheduledUnitLine = {
        unit: node.wireUnitId,
        members: [...node.memberUnitIds],
        accepted: true,
        depends,
        elaboration: null,
        contracts,
      };
      lines.push(line);
      if (node.isMain) log.push(JSON.stringify(line));
    } else {
      const rendered = renderRefusal(node);
      const line: ScheduledUnitLine = {
        unit: node.wireUnitId,
        members: [...node.memberUnitIds],
        refusal: rendered.refusal,
        elaboration: node.isMain ? rendered.elaboration : null,
        contracts: node.isMain ? [...rendered.contracts] : [],
      };
      lines.push(line);
      if (node.isMain) log.push(JSON.stringify(line));
    }
  }

  if (canPublishFastPath && store !== null && fileFastPathKey !== null) {
    const elapsedMs = performance.now() - scheduleStartedAt;
    store.publishFinished("unit", fileFastPathKey, {
      input: fileManifestText,
      exitStatus: 0,
      stdout: Buffer.from(JSON.stringify({ lines, log }) + "\n", "utf8"),
      stderr: Buffer.alloc(0),
      outputs: [],
      measurement: {
        attempt: randomUUID(),
        elapsedMs,
        limitMs: options.limitMs,
        cpu: { userMs: 0, systemMs: 0, peakBytes: null, covers: "file-fast-path" },
      },
    });
  }

  return { kind: "verdicts", lines, log };
}
