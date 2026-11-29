// `types.isUint8Array` of `node:util` and `isUint8Array` of `node:util/types`
// guard `unknown` as `Uint8Array` within the empty footprint (`module-hooks.mts#digestOf`).
import { createHash } from "node:crypto";
import { types } from "node:util";
import { isUint8Array } from "node:util/types";

export function digestOf(source: unknown): string | null {
  if (typeof source !== "string" && !types.isUint8Array(source)) return null;
  try {
    return createHash("sha256").update(source).digest("hex");
  } catch {
    return null;
  }
}

export function directLength(value: unknown): number {
  return isUint8Array(value) ? value.length : -1;
}

export function onlyBytes(values: readonly unknown[]): Uint8Array[] {
  return values.filter(types.isUint8Array);
}
