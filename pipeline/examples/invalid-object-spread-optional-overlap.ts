// Without exactOptionalPropertyTypes, `{ a?: number; b: number }` admits
// `{ a: undefined, b: 1 }`, whose spread over `{ a: "" }` yields `{ a: undefined }`,
// violating `{ a: string | number }` (run under Node).
export function optionalOverlap(o: { a?: number; b: number }): {
  a: string | number;
} {
  return { a: "", ...o };
}
