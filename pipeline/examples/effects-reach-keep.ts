// Declared reach (`Effects<{ "prepared.**": "keep"; else: "any" }, void>`):
// a callee keeping `prepared.**` while mutating `out` via `else: "any"`
// preserves `prepared.widths.length` at callers (both directly and through
// destructured local aliases).

type Prepared = {
  /** @stable */ readonly widths: number[];
  readonly count: number;
};

type Out = {
  wholeWidth: number;
};

function recordWidth(
  prepared: Prepared,
  out: Out,
): Effects<{ "prepared.**": "keep"; else: "any" }, void> {
  out.wholeWidth = prepared.count;
}

export function measure(
  prepared: Prepared,
  out: Out,
): Effects<{ "prepared.**": "keep"; else: "any" }, void> {
  recordWidth(prepared, out);
  out.wholeWidth = out.wholeWidth + 1;
}

/**
 * @requires safeInteger(i) && 0 <= i && i < prepared.widths.length
 */
export function readAfterMeasure(
  prepared: Prepared,
  out: Out,
  i: number,
): number {
  const { widths } = prepared;
  measure(prepared, out);
  return widths[i]!;
}
