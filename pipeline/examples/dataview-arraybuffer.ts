// An unescaped local `const view = new DataView(new ArrayBuffer(8))` lowers to
// `PrivateDataView`, whose `set*` writes only its unshared buffer, preserving
// `Modifies<{}, number>` and typed-array bounds across the write.
export function numberOfBits(bits: bigint): Modifies<{}, number> {
  const view = new DataView(new ArrayBuffer(8));
  view.setBigUint64(0, bits, false);
  return view.getFloat64(0, false);
}

/** @requires 0 < u8.length && (forall i in u8: safeInteger(u8[i]) && 0 <= u8[i] && u8[i] < xs.length) */
export function privateViewBounds(
  u8: Uint8Array,
  xs: number[],
): Modifies<{}, number> {
  const view = new DataView(new ArrayBuffer(8), 0, 8);
  view.setFloat64(0, 1.5, true);
  const hi = view.getUint32(4, true);
  return xs[u8[0]!]! + view.byteLength + view.byteOffset + hi;
}

// A general `DataView` over a separate `ArrayBuffer` or passed as a parameter
// carries `{ views: "grow" }` on `set*`, preserving ordinary values and spines.
export function writeGeneralView(dv: DataView, n: number): Modifies<{ values: "keep"; spines: "keep"; views: "grow" }, number> {
  const ab = new ArrayBuffer(8);
  const local = new DataView(ab, 0, 8);
  local.setUint8(0, n);
  dv.setUint8(0, n);
  return ab.byteLength + local.byteLength + local.byteOffset + dv.getUint8(0);
}
