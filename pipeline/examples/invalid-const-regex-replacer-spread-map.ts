// Unsafe under Node: a regex replacer callback that calls `xs.pop()` mutates
// array spines, so `xs.map(...)` leaves a hole and `[...mapped]` yields
// `undefined` at index 1, throwing `TypeError` when reading `s.length`.
const popOnMatch = (xs: string[], path: string): string =>
  path.replace(/a/g, (c) => {
    xs.pop();
    return c;
  });

export function spreadMutatingMap(xs: string[]): number {
  const ys: string[] = [
    ...xs.map((p) => popOnMatch(xs, p)),
    ...xs.map((p) => p),
  ];
  let total = 0;
  for (const s of ys) total = total + s.length;
  return total;
}
