// Spreading shallow-copies `narrow.box` by reference: widening the nested
// mutable property `{ a: number }` to `{ a: number | string }` lets the caller
// write a string into `narrow.box.a`, so `narrow.box.a.toFixed(1)` throws
// TypeError under Node.
type Narrow = { box: { a: number } };
type Wide = { box: { a: number | string }; tag: string };

export function widenNestedMutable(narrow: Narrow): Wide {
  return { ...narrow, tag: "ok" };
}
