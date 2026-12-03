// Direct in-bounds dense-array write (`Effects<{ "arr[#]": "any" }, void>`):
// `arr[i] = v` on a `Dense<number[]>` with `0 <= i < arr.length` mutates only
// element cells of `arr`, preserving array lengths and quantified invariants
// over unrelated arrays at callers.

/**
 * @requires safeInteger(i) && 0 <= i && i < arr.length
 */
export function writeDenseInBounds(
  arr: Dense<number[]>,
  i: number,
  v: number,
): Effects<{ "arr[#]": "any" }, void> {
  arr[i] = v;
}

/**
 * @requires safeInteger(i) && 0 <= i && i < xs.length && i < ys.length
 * @requires forall k in rows: rows[k] === null || 1 <= rows[k].length
 * @ensures forall k in rows: rows[k] === null || 1 <= rows[k].length
 */
export function callerPreservesLengths(
  xs: Dense<number[]>,
  ys: number[],
  rows: (number[] | null)[],
  i: number,
): number {
  writeDenseInBounds(xs, i, 7);
  return ys[i]!;
}
