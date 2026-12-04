// Negative: an exported `const` container is externally visible, so mutating
// it violates `Effects<{ "@state": "any" }, void>`.
export const exportedCache = new Map<string, number>();

export function writeExported(): Effects<{ "@state": "any" }, void> {
  exportedCache.set("a", 1);
}
