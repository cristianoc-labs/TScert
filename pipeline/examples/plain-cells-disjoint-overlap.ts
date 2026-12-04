// `Plain-Cells-Disj` with overlapping but unaliasable element contracts:
// a writable `Dense<(number | null)[]>` cell contract admits `null`, whereas
// `readonly number[]` excludes `null`, so they cannot share an element cell.
/**
 * @requires safeInteger(i) && 0 <= i && i < a.length && i < b.length && (forall k in b: safeInteger(b[k]) && 0 <= b[k] && b[k] < out.length)
 */
export function writeNullablePreservesReadonlyNumbers(
  a: Dense<(number | null)[]>,
  b: readonly number[],
  out: number[],
  i: number,
): number {
  a[i] = null;
  return out[b[i]!]!;
}

/**
 * @requires safeInteger(i) && 0 <= i && i < a.length && i < b.length && (forall k in b: safeInteger(b[k]) && 0 <= b[k] && b[k] < out.length)
 */
export function writeUnionPreservesNumbers(
  a: Dense<(number | string)[]>,
  b: number[],
  out: number[],
  i: number,
): number {
  a[i] = "tag";
  return out[b[i]!]!;
}

/**
 * @requires safeInteger(i) && 0 <= i && i < a.length && i < b.length && (forall k in b: b[k] === false || (safeInteger(b[k]) && 0 <= b[k] && b[k] < out.length))
 */
export function writeOverlappingUnionsDisjointCells(
  a: Dense<(boolean | string)[]>,
  b: readonly (number | boolean)[],
  out: number[],
  i: number,
): number {
  a[i] = "x";
  const v = b[i]!;
  return typeof v === "number" ? out[v]! : 0;
}
