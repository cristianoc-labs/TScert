// Pure `Modifies<{ views: "grow" }, void>` mutates typed-array view contents
// while preserving both object fields and plain-array element invariants.
function writeByte(v: Uint8Array): Modifies<{ views: "grow" }, void> {
  if (v.length > 0) v[0] = 42;
}

/**
 * @requires safeInteger(box.idx) && 0 <= box.idx && box.idx < xs.length && safeInteger(i) && 0 <= i && i < xs.length && (forall k in xs: safeInteger(xs[k]) && 0 <= xs[k] && xs[k] < ys.length)
 */
export function caller(
  v: Uint8Array,
  box: { idx: number },
  xs: number[],
  ys: number[],
  i: number,
): number {
  writeByte(v);
  return xs[box.idx]! + ys[xs[i]!]!;
}
