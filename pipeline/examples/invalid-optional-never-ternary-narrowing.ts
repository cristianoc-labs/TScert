// Without narrowing `b.guards !== undefined`, reading `b.guards!.param` throws
// `TypeError` when `b` is on the `returns` arm (run under Node).
type Entry =
  | { readonly guards: { readonly param: number }; readonly returns?: never }
  | { readonly returns: { readonly param: number }; readonly guards?: never };

export function badSameEntry(a: Entry, b: Entry): boolean {
  return a.guards !== undefined ? a.guards.param === b.guards!.param : true;
}
