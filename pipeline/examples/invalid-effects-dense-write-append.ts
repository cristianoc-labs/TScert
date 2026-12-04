// Negative: appending `arr[arr.length] = v` on `Dense<number[]>` grows the
// spine, violating `Effects<{ "arr[#]": "any" }, void>`.
export function writeDenseAppend(
  arr: Dense<number[]>,
  v: number,
): Effects<{ "arr[#]": "any" }, void> {
  arr[arr.length] = v;
}
