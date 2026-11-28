// Passing a callback whose type carries `@requires` where an unguarded
// callback type is expected lets the callee invoke it out of bounds.
/** @requires safeInteger(i) && 0 <= i && i < xs.length */
type IndexedVisitor = (xs: number[], i: number) => number;

function unguarded(xs: number[], cb: (xs: number[], i: number) => number): number {
  return cb(xs, xs.length);
}

export function broken(xs: number[]): number {
  const v: IndexedVisitor = (ys, i) => ys[i]!;
  return unguarded(xs, v);
}
