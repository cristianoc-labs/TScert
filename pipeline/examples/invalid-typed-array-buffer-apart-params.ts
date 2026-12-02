// Two typed-array parameters may view the same backing buffer, so no
// `bufferApart` fact separates them. Writing `b[0] = 200` invalidates the
// quantified bound on `a` (run under Node: with `u = new Uint8Array([0])`,
// `readAfterParamWrite(u, u, ["ok"])` returns `undefined` at `string`).

/** @requires a.length > 0 && b.length > 0 && items.length > 0
 *  @requires forall k in a: safeInteger(a[k]) && 0 <= a[k] && a[k] < items.length */
export function readAfterParamWrite(a: Uint8Array, b: Uint8Array, items: string[]): string {
  b[0] = 200;
  return items[a[0]!]!;
}
