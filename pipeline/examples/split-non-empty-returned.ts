// A non-empty `split` result returned to a mutable `string[]` (or union
// containing `string[]`) selects the general array overload, while a tuple
// return keeps the required-position overload (`intrinsics.mts#unionIterationKinds`).
const allowed: readonly string[] = ["a", "b", "c"];

export function splitAllowed(name: string): string[] | undefined {
  const kinds = name.split("|");
  return kinds.length > 1 && kinds.every((k) => allowed.includes(k))
    ? kinds
    : undefined;
}

export function splitDirect(name: string): string[] {
  const kinds = name.split(",");
  return kinds;
}

export function splitTuple(name: string): [string, ...string[]] {
  const kinds = name.split(",");
  return kinds;
}
