// Without `exactOptionalPropertyTypes`, `x?: number` admits a present
// `undefined`, and `!== undefined` still narrows competing `?: never` arms.
type Opt = { x?: number };
export function make(): Opt {
  const o: Opt = { x: undefined };
  return o;
}

type Region =
  | { readonly field: { readonly x: number }; readonly fields?: never }
  | { readonly fields: { readonly x: number }; readonly field?: never };

export function regionPosition(r: Region): number {
  if (r.field !== undefined) return r.field.x;
  return r.fields.x;
}
