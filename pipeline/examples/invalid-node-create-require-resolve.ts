// The function `createRequire` returns is stated as `(id: string) => unknown`
// alone; its `resolve` property is not stated.
import { createRequire } from "node:module";

export function resolveFrom(base: string, specifier: string): string {
  return createRequire(base).resolve(specifier);
}
