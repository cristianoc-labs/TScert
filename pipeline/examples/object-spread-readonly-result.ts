// Merging a host-free mutable object with a field override directly into a
// record type whose required fields are `readonly` views (`ObjectMerge` `vs`).
type MutableOpts = { fresh: boolean; onThrow: boolean };
type ReadonlyOpts = { readonly fresh: boolean; readonly onThrow: boolean };

export function withThrow(base: MutableOpts): ReadonlyOpts {
  const result: ReadonlyOpts = { ...base, onThrow: true };
  return result;
}
