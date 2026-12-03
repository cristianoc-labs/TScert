// Spine-region extend effect (`Effects<{ "xs[*]": "extend" }, void>`):
// `xs.push(v)` extends `xs`'s spine without shrinking it or mutating unrelated
// arrays, so callers keep `i < xs.length` and unrelated array lengths.

export function appendOne(
  xs: number[],
  v: number,
): Effects<{ "xs[*]": "extend" }, void> {
  xs.push(v);
}

/**
 * @requires safeInteger(i) && 0 <= i && i < xs.length && i < ys.length
 */
export function callerKeepsBounds(xs: number[], ys: number[], i: number): number {
  appendOne(xs, 42);
  return ys[i]!;
}
