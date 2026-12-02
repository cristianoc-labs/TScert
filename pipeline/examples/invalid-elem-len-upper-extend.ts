// Upper bounds on element lengths (`rows[i].length < out.length`) are NOT
// monotone under `Modifies<{ spines: "extend" }, void>` because `push` increases
// `rows[i].length`.
function extendAll(rows: number[][]): Modifies<{ spines: "extend" }, void> {
  for (let i = 0; i < rows.length; i++) {
    rows[i]!.push(0);
  }
}

/**
 * @requires safeInteger(n) && 0 <= n && n <= rows.length && safeInteger(j) && 0 <= j && j < n && (forall i < n of rows: rows[i].length < out.length)
 */
export function badUpperAfterExtend(
  rows: number[][],
  out: number[],
  n: number,
  j: number,
): number {
  extendAll(rows);
  return out[rows[j]!.length]!;
}
