// `node:util`'s `types` is read only through member reads: aliasing it as a
// value is refused.
import { types } from "node:util";

export function alias(): unknown {
  const t = types;
  return t;
}
