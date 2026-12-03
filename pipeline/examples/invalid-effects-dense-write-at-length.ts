// Negative: `i <= arr.length` permits appending at `i === arr.length`, so
// `Effects<{ "arr[#]": "any" }, void>` is refused.

/**
 * @requires safeInteger(i) && 0 <= i && i <= arr.length
 */
export function writeDenseAtLength(
  arr: Dense<number[]>,
  i: number,
  v: number,
): Effects<{ "arr[#]": "any" }, void> {
  arr[i] = v;
}
