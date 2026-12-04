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

function touch(p: Prepared, n: number): void {
  p.flags = [n];
}

/** @requires safeInteger(i) && 0 <= i */
export function callerTouched(p: Prepared, i: number): number {
  if (p.flags.length !== p.widths.length) return 0;
  const lines: number[] = [];
  walkLines<{ "lines[*]": "extend" }>(p, (w) => {
    lines.push(w);
  });
  touch(p, 0);
  if (i < p.widths.length) return p.flags[i]!;
  return 0;
}
