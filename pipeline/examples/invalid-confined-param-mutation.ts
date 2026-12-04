// Negative: mutating a parameter's array under `Effects<{ "@state": "any" }, void>`
// is refused; a caller relying on `@state` framing would read `undefined`.
type Prepared = {
  /** @stable */ readonly widths: number[];
};

export function lieAboutParam(p: Prepared): Effects<{ "@state": "any" }, void> {
  p.widths.pop();
}

/** @requires safeInteger(i) && 0 <= i && i < p.widths.length */
export function unsafeCaller(p: Prepared, i: number): number {
  lieAboutParam(p);
  return p.widths[i]!;
}
