// `createRequire` admits a string path or file URL string alone; a `URL`
// object is outside the stated contract, avoiding own getters on it.
import { createRequire } from "node:module";

export function loadFromUrl(base: URL): unknown {
  return createRequire(base);
}
