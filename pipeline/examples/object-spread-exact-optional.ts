// Under exactOptionalPropertyTypes, an optional field the operand holds is
// never undefined, so spreading it over `{ a: "" }` yields `string | number`.
export function optionalOverlap(o: { a?: number; b: number }): {
  a: string | number;
} {
  return { a: "", ...o };
}
