// `new Map(base?.methods ?? [])` constructs a Map from the union of a host Map
// and an empty/entries array (fragment-classes.mts#classBody).
type Base = { methods: Map<string, string> };

export function copyMethods(
  base: Base | null,
): Modifies<{}, Map<string, string>> {
  return new Map<string, string>(base?.methods ?? []);
}
