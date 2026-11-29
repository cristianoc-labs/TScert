// A parameter `DataView` may share its `ArrayBuffer` with `u8`: writing through
// `dv.setUint8` mutates `u8[0]` past `xs.length`, breaking the quantified
// invariant on `u8` (run under Node: NaN).
/** @requires 0 < u8.length && (forall i in u8: safeInteger(u8[i]) && 0 <= u8[i] && u8[i] < xs.length) */
export function readAfterWrite(dv: DataView, u8: Uint8Array, xs: number[]): number {
  dv.setUint8(0, 5);
  return xs[u8[0]!]! + 1;
}
