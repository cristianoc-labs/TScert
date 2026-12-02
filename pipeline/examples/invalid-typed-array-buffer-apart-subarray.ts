// `subarray` shares the receiver's backing buffer, so it emits no `bufferApart`
// fact against `a`. Writing `b[0] = 200` overwrites `a[0]` and invalidates the
// quantified bound on `a` (run under Node: `readAfterSubarrayWrite(["ok"])`
// returns `undefined` at `string`).

/** @requires items.length === 1 */
export function readAfterSubarrayWrite(items: string[]): string {
  const a = new Uint8Array(1);
  a[0] = 0;
  const b = a.subarray(0, 1);
  b[0] = 200;
  return items[a[0]!]!;
}
