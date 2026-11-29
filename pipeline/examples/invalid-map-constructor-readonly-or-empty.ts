// Negative control for `new Map(m ?? [])`: a `ReadonlyMap` may be a program
// object whose iterator runs arbitrary client code, so it does not meet the
// host `NativeMapView` union form.
export function copyReadonly(
  m: ReadonlyMap<string, string> | null,
): Modifies<{}, Map<string, string>> {
  return new Map<string, string>(m ?? []);
}
