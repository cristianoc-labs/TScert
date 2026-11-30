// Without `exactOptionalPropertyTypes`, `field?: never` admits `field: undefined`,
// so `"field" in r` holds on `{ fields: { x: 1 }, field: undefined }` and
// `getField` returns `undefined` at `{ readonly x: number }`.
type Region =
  | { readonly field: { readonly x: number }; readonly fields?: never }
  | { readonly fields: { readonly x: number }; readonly field?: never };

export function getField(r: Region): { readonly x: number } {
  if ("field" in r) return r.field;
  return r.fields;
}
