/* Part of the trusted front end: minimal trusted extern wrapper confining the
 * four unmodeled JavaScript/V8 runtime reflection primitives (`Error.stack`,
 * `Error.cause`, `Object.getOwnPropertyDescriptor` on arbitrary objects, and
 * `Reflect.ownKeys` on arbitrary objects). Callers verify against these
 * exported signatures while this module's implementation remains refused
 * (SOURCE-REWRITES.md, "JavaScript and V8 runtime reflection"). */

/** The own data property `key` of `object`, read through
 * `Object.getOwnPropertyDescriptor` without invoking accessors. */
export type OwnDataProperty =
  | { readonly present: true; readonly value: unknown }
  | { readonly present: false };

/** The stack text of `thrown` as a string when it is an `Error` whose `stack`
 * reads as a string, or `""` otherwise (including when a custom
 * `Error.prepareStackTrace` returns a non-string). Reading `stack` invokes
 * V8's lazy stack getter (unrestricted effect). */
export function errorStack(thrown: unknown): string {
  if (!(thrown instanceof Error)) return "";
  const stack: unknown = thrown.stack;
  return typeof stack === "string" ? stack : "";
}

/** The `cause` property of `thrown` when it is an `Error`, or `undefined`
 * otherwise. Reading `cause` follows JavaScript `[[Get]]` (unrestricted
 * effect). */
export function errorCause(thrown: unknown): unknown {
  return thrown instanceof Error ? thrown.cause : undefined;
}

/** Whether `object` owns `key` as a data property, with its value; `{ present:
 * false }` for an absent property or an accessor property. Reads through
 * `Object.getOwnPropertyDescriptor`, invoking no getter on non-Proxy objects.
 * Admits host objects (R8). */
export function ownDataProperty(object: object, key: string): OwnDataProperty {
  const descriptor = Object.getOwnPropertyDescriptor(object, key);
  return descriptor !== undefined && "value" in descriptor
    ? { present: true, value: descriptor.value }
    : { present: false };
}

/** Every own string and symbol key of `object`, as a fresh array from
 * `Reflect.ownKeys`. Admits host objects (R8). */
export function ownKeysOf(object: object): (string | symbol)[] {
  return Reflect.ownKeys(object);
}
