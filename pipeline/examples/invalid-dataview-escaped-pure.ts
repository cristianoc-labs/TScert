// A `DataView` passed to a caller-supplied callback can be aliased through
// `view.buffer` to a `Uint8Array`, so its `set*` carries `{ views: "grow" }`
// and does not meet `Modifies<{}, void>`.
export function escapedView(
  leak: (dv: DataView) => Modifies<{}, void>,
): Modifies<{}, void> {
  const view = new DataView(new ArrayBuffer(8));
  leak(view);
  view.setBigUint64(0, 1n, false);
}
