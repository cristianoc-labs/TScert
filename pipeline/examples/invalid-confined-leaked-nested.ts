// Negative: a nested `WeakMap`'s inner `Map` escapes via `return`, so mutating
// the inner `Map` violates `Effects<{ "@state": "any" }, void>`.
type Key = { id: number };
const leakyNested = new WeakMap<Key, Map<number, number>>();

export function leakNestedInner(k: Key): Map<number, number> | undefined {
  return leakyNested.get(k);
}

export function writeLeakyNested(k: Key): Effects<{ "@state": "any" }, void> {
  let m = leakyNested.get(k);
  if (m === undefined) {
    m = new Map<number, number>();
    leakyNested.set(k, m);
  }
  m.set(0, 1);
}
