// TypeScript treats mutable arrays covariantly: passing an existing `number[]`
// into `Map.set` expecting `{ values: (number | string)[] }` lets `push("oops")`
// corrupt the caller's `number[]`, so `nums[1].toFixed(1)` throws `TypeError`
// under Node.
type Tag = number | string;
type Entry = { values: Tag[] };

export function bad(values: number[]): void {
  const groups = new Map<string, Entry>();
  groups.set("k", { values });
  const g = groups.get("k");
  if (g) g.values.push("oops");
}
