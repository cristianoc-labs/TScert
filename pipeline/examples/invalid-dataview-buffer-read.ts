// `DataView.prototype.buffer` is not stated in the overlay, so reading it is
// refused at source.
export function readBuffer(dv: DataView): number {
  return dv.buffer.byteLength;
}
