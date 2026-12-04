// Nullable dense array lazily allocated via `zeros(n)`: `zeros` certifies a
// fresh plain-array region (`FreshRegionAt`), so `arr ??= zeros(n); arr[i] = v`
// satisfies `Effects<{ "arr[#]": "any" }, Dense<number[]>>`.

/**
 * @requires safeInteger(count) && 0 <= count
 * @ensures result.length === count
 */
function zeros(count: number): Modifies<{}, Fresh<Dense<number[]>>> {
  const out: Dense<number[]> = [];
  /** @invariant safeInteger(count) && safeInteger(i) && 0 <= i && i <= count && out.length === i */
  for (let i = 0; i < count; i++) out.push(0);
  return out;
}

/**
 * @requires safeInteger(n) && safeInteger(i) && 0 <= i && i < n
 * @requires arr === null || n <= arr.length
 * @ensures result.length >= n
 */
export function writeDenseNullable(
  arr: Dense<number[]> | null,
  n: number,
  i: number,
  v: number,
): Effects<{ "arr[#]": "any" }, Dense<number[]>> {
  arr ??= zeros(n);
  arr[i] = v;
  return arr;
}
