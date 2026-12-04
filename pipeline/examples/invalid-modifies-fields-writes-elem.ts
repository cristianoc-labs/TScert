// Writing an array element cell violates `Modifies<{ fields: "any" }, void>`
// because element cells are disjoint from object fields (`Fields-Disj`).
function badWrite(xs: number[]): Modifies<{ fields: "any" }, void> {
  if (xs.length > 0) xs[0] = -1;
}

/**
 * @requires xs.length > 0 && (forall k in xs: safeInteger(xs[k]) && 0 <= xs[k] && xs[k] < ys.length)
 */
export function caller(xs: number[], ys: number[]): number {
  badWrite(xs);
  return ys[xs[0]!]!;
}
