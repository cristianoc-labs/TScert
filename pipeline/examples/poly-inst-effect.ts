type LineVisitor<E extends Footprint> = (
  width: number,
  start: number,
  end: number,
) => Modifies<E, void>;
type Prepared = { widths: number[]; flags: number[] };
type Cursor = { segmentIndex: number };

export function walkLines<
  E extends AtMost<{ "prepared.**": "keep"; else: "any" }>,
>(prepared: Prepared, onLine: LineVisitor<E>): number {
  const cursor: Cursor = { segmentIndex: 0 };
  let lines = 0;
  /** @invariant safeInteger(cursor.segmentIndex) && 0 <= cursor.segmentIndex */
  while (cursor.segmentIndex < prepared.widths.length) {
    const start = cursor.segmentIndex;
    onLine(prepared.widths[start]!, start, start + 1);
    lines += prepared.widths[cursor.segmentIndex]! >= 0 ? 1 : 0;
    cursor.segmentIndex = start + 1;
  }
  return lines;
}

/** @requires safeInteger(i) && 0 <= i */
export function caller(p: Prepared, i: number): number {
  if (p.flags.length !== p.widths.length) return 0;
  const lines: number[] = [];
  walkLines<{ "lines[*]": "extend" }>(p, (w) => {
    lines.push(w);
  });
  if (i < p.widths.length) return p.flags[i]!;
  return 0;
}

/** @requires safeInteger(i) && 0 <= i */
export function outside(p: Prepared, q: number[], i: number): number {
  if (i >= q.length) return 0;
  const lines: number[] = [];
  walkLines<{ "lines[*]": "extend" }>(p, (w) => {
    lines.push(w);
  });
  return q[i]!;
}

/** @requires safeInteger(i) && 0 <= i */
export function callerTwoCalls(p: Prepared, i: number): number {
  if (p.flags.length !== p.widths.length) return 0;
  const lines: number[] = [];
  const marks: number[] = [];
  walkLines<{ "lines[*]": "extend" }>(p, (w) => {
    lines.push(w);
  });
  walkLines<{ "marks[*]": "extend" }>(p, (w) => {
    marks.push(w);
  });
  if (i < p.widths.length) return p.flags[i]!;
  return 0;
}
