// Negative: a module `let` binding that absorbs a caller's array parameter and
// mutates it is not confined; mutating it under `Effects<{ "@state": "any" }, void>`
// lets a caller observe `xs.pop()` and read `undefined` at `xs[i]!`.
let stashedArr: number[] | null = null;

export function absorbIntoLet(xs: number[]): void {
  stashedArr = xs;
}

export function mutateStashedLet(): Effects<{ "@state": "any" }, void> {
  if (stashedArr !== null) stashedArr.pop();
}

/** @requires safeInteger(i) && 0 <= i && i < xs.length */
export function unsafeCaller(xs: number[], i: number): number {
  absorbIntoLet(xs);
  mutateStashedLet();
  return xs[i]!;
}
