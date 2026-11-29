// Discriminated union whose arms distinguish a required object field from
// `field?: never`: `!== undefined` in a ternary narrows the receiver to the
// present arm through `presentSlice`.
type Entry =
  | { readonly guards: { readonly param: number }; readonly returns?: never }
  | { readonly returns: { readonly param: number }; readonly guards?: never };

export function sameEntry(a: Entry, b: Entry): boolean {
  return a.guards !== undefined
    ? b.guards !== undefined && a.guards.param === b.guards.param
    : b.guards === undefined && a.returns.param === b.returns.param;
}
