// Spreading a ReadonlyMap's values() inside a findIndex callback: a program's
// object meeting ReadonlyMap may shrink the list in next(), so findIndex cannot
// assume a spine-preserving callback.
export function first(
  names: ReadonlyMap<string, number>,
  list: readonly number[],
): number {
  let seen = 0;
  list.findIndex((n: number): boolean => {
    seen = n;
    const items = [...names.values()];
    return items.length > 0;
  });
  return seen;
}
