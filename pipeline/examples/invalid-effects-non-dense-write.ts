// Negative: non-`Dense` `number[]` may have a hole at `i < arr.length`, so
// writing `arr[i] = v` mutates the spine and violates `Effects<{ "arr[#]": "any" }, void>`.

/**
 * @requires safeInteger(i) && 0 <= i && i < arr.length
 */
export function writeNonDenseInBounds(
  arr: number[],
  i: number,
  v: number,
): Effects<{ "arr[#]": "any" }, void> {
  arr[i] = v;
}
