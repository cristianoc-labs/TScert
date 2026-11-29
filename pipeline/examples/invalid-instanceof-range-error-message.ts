// `instanceof RangeError` narrows nothing: an object holding
// `RangeError.prototype` without `RangeError` constructing it may hold any
// `message` (run under Node: a number).
export function text(e: unknown): string {
  return e instanceof RangeError ? e.message : "";
}
