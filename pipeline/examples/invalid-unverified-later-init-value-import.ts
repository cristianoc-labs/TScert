// Importing a function that reads an earlier verified `const` from a module
// with a later refused top-level `const` statement must not certify its
// `Modifies<{}>` footprint: at module load, the later statement mutates the
// tuple element to `undefined`, and `crash([1])` throws `TypeError` under Node.
import { getNum } from "@fixture/unverified-later-init";

export function crash(xs: number[]): string {
  if (xs.length > 0) {
    const n = getNum();
    return n.toFixed(0) + String(xs[0]!);
  }
  return "";
}
