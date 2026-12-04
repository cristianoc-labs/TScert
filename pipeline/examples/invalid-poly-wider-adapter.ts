type LineVisitor<E extends Footprint> = (
  width: number,
  start: number,
  end: number,
) => Modifies<E, void>;
type Range = { width: number; start: number; end: number };
type RangeVisitor<E extends Footprint> = (range: Range) => Modifies<E, void>;
type Prepared = { widths: number[]; flags: number[] };
type Cursor = { segmentIndex: number };

export function walkLines<
  E extends AtMost<{ "prepared.**": "keep"; else: "any" }>,
>(prepared: Prepared, onLine?: LineVisitor<E>): number {
  const cursor: Cursor = { segmentIndex: 0 };
  let lines = 0;
  /** @invariant safeInteger(cursor.segmentIndex) && 0 <= cursor.segmentIndex */
  while (cursor.segmentIndex < prepared.widths.length) {
    const start = cursor.segmentIndex;
    onLine?.(prepared.widths[start]!, start, start + 1);
    lines += prepared.widths[cursor.segmentIndex]! >= 0 ? 1 : 0;
    cursor.segmentIndex = start + 1;
  }
  return lines;
}

export function widerAdapter<F extends AtMost<{ else: "any" }>>(
  prepared: Prepared,
  onRange: RangeVisitor<F>,
): number {
  return walkLines<F>(prepared, (w, s, e) => {
    onRange({ width: w, start: s, end: e });
  });
}
