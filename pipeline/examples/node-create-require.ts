// `createRequire(path)` with a string returns `(id: string) => unknown` at an
// unrestricted effect (`module-hooks.mts`).
import { createRequire } from "node:module";

export function loadFrom(base: string, specifier: string): unknown {
  const req: (id: string) => unknown = createRequire(base);
  return req(specifier);
}
