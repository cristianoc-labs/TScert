// A spread of a `ReadonlyMap`'s `values()`, as `collectInstances`'s
// `[...instances.values()]` in `declaration-graph.mts`: lowered via the
// iterator protocol like a loop over the same call (`for-of-readonly-map-values`).
export function listed(m: ReadonlyMap<string, number>): number[] {
  return [...m.values()];
}
