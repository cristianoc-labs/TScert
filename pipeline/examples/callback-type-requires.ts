// Function-type `@requires` preconditions on type aliases, inline callback
// parameter types, optional callbacks, forwarding HOFs, and annotated closures.
/** @requires safeInteger(i) && 0 <= i && i < xs.length */
type IndexedVisitor = (xs: number[], i: number) => Modifies<{}, number>;

function forward(xs: number[], cb?: IndexedVisitor): Modifies<{}, number> {
  let sum = 0;
  for (let i = 0; i < xs.length; i++) {
    if (cb !== undefined) sum += cb(xs, i);
  }
  return sum;
}

function walkOptional(xs: number[], cb?: IndexedVisitor): Modifies<{}, number> {
  return forward(xs, cb);
}

function walkInline(
  xs: number[],
  cb: /** @requires safeInteger(i) && 0 <= i && i < ys.length */ (ys: number[], i: number) => Modifies<{}, number>,
): Modifies<{}, number> {
  let sum = 0;
  for (let i = 0; i < xs.length; i++) sum += cb(xs, i);
  return sum;
}

export function run(xs: number[]): number {
  const reader: IndexedVisitor = (ys: number[], i: number): Modifies<{}, number> => ys[i]!;
  return walkOptional(xs, (ys, i) => ys[i]!) + walkInline(xs, (ys, i) => ys[i]!) + walkOptional(xs, reader);
}
