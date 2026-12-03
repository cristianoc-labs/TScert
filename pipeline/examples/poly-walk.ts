type Visitor<E extends Footprint> = (i: number) => Modifies<E, void>;

export function walk<E extends AtMost<{ "xs[*]": "keep"; else: "any" }>>(
  xs: number[],
  visit: Visitor<E>,
): number {
  const c = { i: 0 };
  let sum = 0;
  /** @invariant safeInteger(c.i) && 0 <= c.i */
  while (c.i < xs.length) {
    visit(c.i);
    sum += xs[c.i]!;
    c.i++;
  }
  return sum;
}

export function sumAndTrace(xs: number[]): number {
  const visited: number[] = [];
  return walk<{ "visited[*]": "extend" }>(xs, (i) => {
    visited.push(i);
  });
}
