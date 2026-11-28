// A higher-order function calling its callback without establishing the
// callback type's `@requires` returns `undefined` at `number` under Node.
/** @requires safeInteger(i) && 0 <= i && i < xs.length */
type IndexedVisitor = (xs: number[], i: number) => number;

export function broken(xs: number[], cb: IndexedVisitor): number {
  return cb(xs, xs.length);
}
