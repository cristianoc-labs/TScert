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

/** @requires safeInteger(i) && 0 <= i */
export function countOnly(p: Prepared, i: number): number {
  if (p.flags.length !== p.widths.length) return 0;
  walkLines(p, undefined);
  if (i < p.widths.length) return p.flags[i]!;
  return 0;
}

export function walkRanges<
  F extends AtMost<{ "prepared.**": "keep"; else: "any" }>,
>(prepared: Prepared, onRange: RangeVisitor<F>): number {
  return walkLines<F>(prepared, (w, s, e) => {
    onRange({ width: w, start: s, end: e });
  });
}

/** @requires safeInteger(i) && 0 <= i */
export function rangesCaller(p: Prepared, i: number): number {
  if (p.flags.length !== p.widths.length) return 0;
  const seen: number[] = [];
  walkRanges<{ "seen[*]": "extend" }>(p, (r) => {
    seen.push(r.width);
  });
  if (i < p.widths.length) return p.flags[i]!;
  return 0;
}
