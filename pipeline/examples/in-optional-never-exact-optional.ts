// With `exactOptionalPropertyTypes`, competing `?: never` fields forbid those
// keys from being present, so `"k" in r` drops every competing arm.
type Region =
  | "all"
  | { readonly cls: { readonly value: boolean }; readonly field?: never; readonly fields?: never }
  | { readonly field: { readonly x: number }; readonly cls?: never; readonly fields?: never }
  | { readonly fields: { readonly x: number }; readonly cls?: never; readonly field?: never };

export function regionPosition(r: Region): number | null {
  if (r === "all") return null;
  if ("cls" in r) return null;
  if ("field" in r) return r.field.x;
  if ("fields" in r) return r.fields.x;
  const unhandled: never = r;
  return unhandled;
}
