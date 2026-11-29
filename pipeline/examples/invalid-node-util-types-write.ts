// A member of `node:util`'s `types` is an import binding, which no code writes.
import { types } from "node:util";

export function replace(): void {
  types.isUint8Array = (x: unknown): x is Uint8Array => false;
}
