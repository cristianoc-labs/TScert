// `Elem-Len-Extend`: monotone lower bounds on element lengths (`1 <= rows[i].length`)
// inside a quantified invariant survive `Modifies<{ spines: "extend" }, void>`.
function extendAll(rows: number[][]): Modifies<{ spines: "extend" }, void> {
  for (let i = 0; i < rows.length; i++) {
    rows[i]!.push(0);
  }
}

/**
 * @requires safeInteger(n) && 0 <= n && n <= rows.length && safeInteger(j) && 0 <= j && j < n && (forall i < n of rows: 1 <= rows[i].length)
 */
export function readFirstAfterExtend(
  rows: number[][],
  n: number,
  j: number,
): number {
  extendAll(rows);
  return rows[j]![0]!;
}
