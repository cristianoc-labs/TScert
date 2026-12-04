// Negative: a module `const` container that escapes via `return` is not
// confined, so mutating it violates `Effects<{ "@state": "any" }, void>`.
const leakedMap = new Map<string, number>();

export function leakMap(): Map<string, number> {
  return leakedMap;
}

export function writeLeakedMap(): Effects<{ "@state": "any" }, void> {
  leakedMap.set("x", 1);
}
