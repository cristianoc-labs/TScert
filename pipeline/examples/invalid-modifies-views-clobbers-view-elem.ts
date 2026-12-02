// A quantified invariant on a typed-array view `w` does NOT survive
// `Modifies<{ views: "grow" }, void>`: `v` and `w` may alias (e.g. `subarray`).
function overwriteView(v: Uint8Array): Modifies<{ views: "grow" }, void> {
  if (v.length > 0) v[0] = 99;
}

/**
 * @requires v.length > 0 && w.length > 0 && (forall k in w: safeInteger(w[k]) && 0 <= w[k] && w[k] < xs.length)
 */
export function caller(v: Uint8Array, w: Uint8Array, xs: number[]): number {
  overwriteView(v);
  return xs[w[0]!]!;
}
