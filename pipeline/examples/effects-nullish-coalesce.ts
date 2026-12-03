// Nullish coalescing `??` with a fresh fallback allocation under closed
// `Effects<P, T>`: `const ends = graphemeEnds ?? new Int32Array(seg.length)`
// and `const out = arr ?? zeros(n)` are handled identically to ternaries by
// proved CFG `FreshRegionAt` / `OrFreshPath` and typed-array view bounds.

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
export function writeDenseNullishCoalesce(
  arr: Dense<number[]> | null,
  n: number,
  i: number,
  v: number,
): Effects<{ "arr[#]": "any" }, Dense<number[]>> {
  const out = arr ?? zeros(n);
  out[i] = v;
  return out;
}

export function fillEndsNullishViews(
  graphemeEnds: Int32Array | null,
  seg: string,
): Effects<{ views: "grow" }, Int32Array> {
  const ends = graphemeEnds ?? new Int32Array(seg.length);
  if (ends.length > 0) ends[0] = 1;
  return ends;
}
