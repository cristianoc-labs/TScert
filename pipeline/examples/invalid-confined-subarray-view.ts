// Negative: storing a caller's `Int32Array.subarray(...)` into a module cache
// and mutating it aliases the caller's underlying buffer, violating
// `Effects<{ "@state": "any" }, void>`.
type Key = { id: number };
const badViews = new WeakMap<Key, Int32Array>();

export function absorbSubarray(k: Key, src: Int32Array): void {
  badViews.set(k, src.subarray(0));
}

export function mutateSubarrayCache(k: Key): Effects<{ "@state": "any" }, void> {
  const v = badViews.get(k);
  if (v !== undefined) v[0] = 99;
}
