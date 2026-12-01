/* What a thrown value says. Defining no language: a `catch` binds `unknown`,
 * and every tool here reports what it caught the same way, so the one reading
 * of a thrown value lives on its own rather than being asserted at each of
 * them.
 */
import { errorCause, errorStack, ownDataProperty } from "./extern-runtime.mts";

/** What a thrown value that says nothing readable is reported as. */
const unreadableMessage = "a thrown object that owns no string message";

/** The message of what was thrown. A primitive is converted by `String`,
 * which runs no code of a primitive's. Of an object, the string it holds at
 * its own `message` as a data property, read by its descriptor, which calls
 * no getter; an `Error` owning no `message`, as `new Error()`, inherits
 * `Error.prototype`'s, `""`; any other object, whose getter or conversion
 * would run its own code, is the fixed `unreadableMessage`. */
export function messageOf(thrown: unknown): string {
  if (thrown === null || typeof thrown !== "object" && typeof thrown !== "function") return String(thrown);
  const message: unknown = Object.getOwnPropertyDescriptor(thrown, "message")?.value;
  if (typeof message === "string") return message;
  return thrown instanceof Error && !Object.hasOwn(thrown, "message") ? "" : unreadableMessage;
}

/** One string field of what was thrown, read as an own data property without
 * running a getter; `undefined` where the value is no object or holds no own
 * string there. */
export function stringFieldOf(thrown: unknown, key: string): string | undefined {
  if (thrown === null || (typeof thrown !== "object" && typeof thrown !== "function")) return undefined;
  const value: unknown = Object.getOwnPropertyDescriptor(thrown, key)?.value;
  return typeof value === "string" ? value : undefined;
}

/** One field of what was thrown, where a caller looks for one a child process
 * attaches — `stderr`, `code`, `killed`. A thrown value is `unknown` until
 * something reads it, and this is that reading. */
export function fieldOf(thrown: unknown, key: string): unknown {
  if (!thrown || typeof thrown !== "object") return undefined;
  const property = ownDataProperty(thrown, key);
  return property.present ? property.value : undefined;
}


/** Whether what was thrown is the engine exhausting the call stack. */
function stackExhaustion(thrown: unknown): boolean {
  return thrown instanceof RangeError && messageOf(thrown) === "Maximum call stack size exceeded";
}

/** Constructed compiler failures registered by identity, matching `ioFailures`
 * so `toolFailureOf` reads `request`, `readable` and `cause` without trusting
 * prototype-chain spoofing (`Object.create(CompilerFailure.prototype)`). */
const compilerFailures = new WeakMap<object, { readonly request: string; readonly readable: boolean; readonly cause: unknown }>();

/** A failure of a request to the compiler: whatever its call into the
 * compiler's package threw (`compiler-channel.mts` makes every request's
 * failure one), the request's name, and whether the channel's later replies
 * stay readable, which only a panic the compiler replied leaves them. */
export class CompilerFailure extends Error {
  readonly request: string;
  readonly readable: boolean;
  constructor(request: string, cause: unknown, context: string = "") {
    super(`${messageOf(cause).split("\n")[0] ?? ""}${context}`, { cause });
    this.request = request;
    this.readable = !context && !stackExhaustion(cause) && messageOf(cause).startsWith("panic:");
  }
}

/** The compiler failure for `request` that threw `cause`, entered in
 * `compilerFailures` outside the constructor so `toolFailureOf` reads its
 * fields by identity. */
export function compilerFailure(request: string, cause: unknown, context: string = ""): CompilerFailure {
  const failure = new CompilerFailure(request, cause, context);
  compilerFailures.set(failure, { request: failure.request, readable: failure.readable, cause });
  return failure;
}

/** A failure of a file-system operation of the front end: whatever it threw,
 * the operation and the path. Only `ioFailure` constructs one. */
class IoFailure extends Error {
  readonly operation: string;
  readonly path: string;
  constructor(operation: string, path: string, cause: unknown) {
    super(`${operation} ${path}: ${messageOf(cause).split("\n")[0] ?? ""}`, { cause });
    this.operation = operation;
    this.path = path;
  }
}

/** Causes registered by the maker, weakly keyed by the error identity. */
const ioFailures = new WeakMap<object, { readonly cause: unknown }>();

/** The failure of `operation` at `path` that threw `cause`, entered in the
 * table. */
export function ioFailure(operation: string, path: string, cause: unknown): Error {
  const failure = new IoFailure(operation, path, cause);
  ioFailures.set(failure, { cause });
  return failure;
}

/** The failure `thrown` is, with what its operation threw; undefined for any
 * other value. */
export function ioFailureOf(thrown: unknown): { readonly cause: unknown } | undefined {
  return thrown !== null && typeof thrown === "object" ? ioFailures.get(thrown) : undefined;
}

/** A failure of the tool itself, not a refusal of the source, by kind:
 * - `panic`: the compiler process panicked on a query and replied so;
 * - `api`: any other failure of a request to the compiler (`CompilerFailure`),
 *   or an error raised in the compiler's package before the front end's code;
 * - `stack`: the front end exhausted the call stack, also inside a request;
 * - `io`: a file-system operation of the front end failed (`IoFailure`, which
 *   `files.mts` makes of whatever such an operation throws), where no absence
 *   was asked for (`orAbsent`).
 * `readable` is whether the channel's later replies may be read: only after
 * a replied panic. The query is the outermost API frame (the request's name
 * where there is none), the caller the first frame of the front end's own
 * code; the reason is the first line of the message. An error carrying a tool
 * failure as its `cause` is that failure. */
export type ToolFailure = { kind: "panic" | "api" | "stack" | "io"; readable: boolean; query: string; caller: string; reason: string };
export function toolFailureOf(thrown: unknown): ToolFailure | null {
  if (!(thrown instanceof Error) || thrown === null || typeof thrown !== "object") return null;
  const request = compilerFailures.get(thrown) ?? null;
  const io = ioFailureOf(thrown) !== undefined;
  if (!request && !io) {
    const inner = toolFailureOf(errorCause(thrown));
    if (inner) return inner;
  }
  const compiler = /[/\\](typescript|@typescript)[/\\]/;
  const rawLines = errorStack(thrown).split("\n");
  const frames: string[] = [];
  for (const l of rawLines) {
    const trimmed = l.trim();
    if (trimmed.startsWith("at ")) frames.push(trimmed);
  }
  const inCompiler: boolean[] = [];
  for (const f of frames) inCompiler.push(compiler.test(f));
  const own = (f: string): boolean => !compiler.test(f) && !(io && /^at ioFailure \(/.test(f)) && !/compiler-channel\.m[jt]s/.test(f) && /\.m[jt]s:\d+/.test(f);
  let firstOwn = -1;
  for (let i = 0; i < frames.length; i++) {
    const f = frames[i];
    if (f !== undefined && own(f)) {
      firstOwn = i;
      break;
    }
  }
  const message = messageOf(thrown);
  const stack = stackExhaustion(thrown) || (request !== null && stackExhaustion(request.cause));
  const panic = message.startsWith("panic:");
  const limit = firstOwn < 0 ? frames.length : firstOwn;
  let compilerBeforeOwn = false;
  for (let i = 0; i < limit; i++) {
    if (inCompiler[i]) {
      compilerBeforeOwn = true;
      break;
    }
  }
  if (!request && !stack && !panic && !io && !compilerBeforeOwn)
    return null;
  const outer = inCompiler.lastIndexOf(true);
  const query = outer >= 0 ? (/^at (\S+)/.exec(frames[outer] ?? "")?.[1] ?? "?") : request?.request ?? "?";
  let callerFrame = "";
  for (let i = outer + 1; i < frames.length; i++) {
    const f = frames[i];
    if (f !== undefined && own(f)) {
      callerFrame = f;
      break;
    }
  }
  const caller = /\/([^/]+:\d+):\d+\)?$/.exec(callerFrame)?.[1] ?? "?";
  return { kind: stack ? "stack" : panic ? "panic" : io ? "io" : "api", readable: request ? request.readable : panic || io,
    query, caller, reason: message.split("\n")[0] ?? "" };
}
/** A catch that makes a refusal, an absence or an unknown of what it caught
 * calls this first: a tool failure is none of them, and is thrown on. */
export function passToolFailure(thrown: unknown): void {
  if (toolFailureOf(thrown)) throw thrown;
}
/** The compiler's API (typescript 7.0.2) panics writing the type of an empty
 * array literal TypeScript types as a tuple (`[] as const`, or `[]` where a
 * destructuring or a tuple type is its context) into a reply, observed of
 * `Checker.getTypeAtLocation` and `TypeObject.getTypes`; it writes a declared
 * `[]` and a literal with an element. Its report says so. */
const emptyTuplePanic = "panic: interface conversion: checker.TypeData is *checker.TypeReference, not *checker.TupleType";
/** The report of a tool failure: no verdict on the source, located. */
export function toolFailureText(failure: ToolFailure, at: string): string {
  return failure.kind === "stack"
    ? `tool failure: the front end exhausted the call stack (at ${failure.caller}${failure.query === "?" ? "" : `, in ${failure.query}`}) ${at}`
    : failure.kind === "io" ? `tool failure: the file system failed (called from ${failure.caller}): ${failure.reason} ${at}`
    : failure.reason.startsWith(emptyTuplePanic)
      ? `tool failure: the compiler's API failed in ${failure.query} (called from ${failure.caller}): a type ` +
        "TypeScript gives here holds an empty array literal's tuple type (`[] as const`, or `[]` where a " +
        `destructuring or a tuple type is its context), which the compiler's API cannot write (${failure.reason}) ${at}`
      : `tool failure: the compiler's API failed in ${failure.query} (called from ${failure.caller}): ${failure.reason} ${at}`;
}
