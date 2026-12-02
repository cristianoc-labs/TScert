// A field invariant (`0 <= b.idx < xs.length`) does NOT survive
// `Modifies<{ fields: "any" }, void>`: `resetBox` overwrites `b.idx` with `-1`.
function resetBox(b: { idx: number }): Modifies<{ fields: "any" }, void> {
  b.idx = -1;
}

/**
 * @requires safeInteger(b.idx) && 0 <= b.idx && b.idx < xs.length
 */
export function caller(b: { idx: number }, xs: number[]): number {
  resetBox(b);
  return xs[b.idx]!;
}
