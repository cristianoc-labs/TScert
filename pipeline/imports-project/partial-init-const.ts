// A module whose top-level code has a pure literal constant BEFORE a refused
// init statement (`start = jumped(0)`), and a pure literal constant AFTER it.
// Only the suffix constant (`afterItems`) is kept and certified; `beforeItems`
// could be mutated by the refused statement and remains absent.
function jumped(x: number): number {
  debugger;
  return x;
}
export const beforeItems: readonly { name: string }[] = [{ name: "before" }];
export const start: number = jumped(0);
export const afterItems: readonly { name: string }[] = [
  { name: "pos" },
  { name: "end" },
];
export function beforeNames(): Modifies<
  { values: "any"; spines: "grow" },
  string[]
> {
  return beforeItems.map((m) => m.name);
}
export function afterNames(): Modifies<
  { values: "any"; spines: "grow" },
  string[]
> {
  return afterItems.map((m) => m.name);
}
