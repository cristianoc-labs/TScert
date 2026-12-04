// Negative: a module `WeakMap` that absorbs a caller's array parameter and
// mutates it on retrieval is not confined; claiming `Effects<{ "@state": "any" }, void>`
// lets a caller observe `xs.pop()` and read `undefined` at `xs[i]!`.
type Key = { id: number };
const badMap = new WeakMap<Key, number[]>();

export function absorbIntoMap(k: Key, xs: number[]): void {
  badMap.set(k, xs);
}

export function mutateAbsorbedMap(k: Key): Effects<{ "@state": "any" }, void> {
  const a = badMap.get(k);
  if (a !== undefined) a.pop();
}

/** @requires safeInteger(i) && 0 <= i && i < xs.length */
export function unsafeCaller(k: Key, xs: number[], i: number): number {
  absorbIntoMap(k, xs);
  mutateAbsorbedMap(k);
  return xs[i]!;
}
