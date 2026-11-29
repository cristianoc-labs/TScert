// Negative control for inline spread of a program's iterable: `ReadonlyMap`
// runs arbitrary client iterator code, so spreading `binders.values()` inside
// `&&` cannot satisfy a pure `Modifies<{}>` footprint.
export function pureHasSpelled(
  binders: ReadonlyMap<number, { spelled: string }>,
  id: number,
  name: string,
): Modifies<{}, boolean> {
  if (
    !binders.has(id) &&
    [...binders.values()].some((b) => b.spelled === name)
  ) {
    return true;
  }
  return false;
}
