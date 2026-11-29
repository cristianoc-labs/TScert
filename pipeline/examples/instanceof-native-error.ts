// `e instanceof C` for each standard `NativeError` constructor and
// `AggregateError` walks `e`'s prototype chain for `C.prototype`, writing
// nothing (`emptyEffect`).
export function isNativeError(e: unknown): Modifies<{}, boolean> {
  return (
    e instanceof RangeError ||
    e instanceof TypeError ||
    e instanceof SyntaxError ||
    e instanceof ReferenceError ||
    e instanceof URIError ||
    e instanceof EvalError ||
    e instanceof AggregateError
  );
}
