// A writable `Dense<number[]>` CAN alias `readonly number[]`: writing `-1`
// clobbers `forall k in b: 0 <= b[k] && b[k] < out.length`.
/**
 * @requires safeInteger(i) && 0 <= i && i < a.length && i < b.length && (forall k in b: safeInteger(b[k]) && 0 <= b[k] && b[k] < out.length)
 */
export function clobberReadonly(
  a: Dense<number[]>,
  b: readonly number[],
  out: number[],
  i: number,
): number {
  a[i] = -1;
  return out[b[i]!]!;
}
