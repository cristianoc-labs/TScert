// Negative: a callee without `@state` (mutating `p.flags`) may shrink
// `p.flags`, so a caller cannot preserve `p.flags.length === p.widths.length`
// across it (`badCaller` returns `undefined` at `p.flags[i]!` under Node).
type Prepared = {
  /** @stable */ readonly widths: number[];
  /** @stable */ readonly flags: number[];
};

function popFlags(p: Prepared): void {
  p.flags.pop();
}

/** @requires safeInteger(i) && 0 <= i */
export function badCaller(p: Prepared, i: number): number {
  if (p.flags.length !== p.widths.length) return 0;
  popFlags(p);
  if (i < p.widths.length) return p.flags[i]!;
  return 0;
}
