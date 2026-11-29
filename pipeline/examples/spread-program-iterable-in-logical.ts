// A spread of a program's iterable (`ReadonlyMap.values()`) on the right-hand
// side of `&&` inside an `if` condition runs in place only when the guard
// holds (declaration-graph.mts#collectDeclarations line 3883).
export function hasSpelled(
  binders: ReadonlyMap<number, { spelled: string }>,
  id: number,
  name: string,
): boolean {
  if (
    !binders.has(id) &&
    [...binders.values()].some((b) => b.spelled === name)
  ) {
    return true;
  }
  return false;
}
