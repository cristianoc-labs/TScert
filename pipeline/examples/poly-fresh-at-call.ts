type LineVisitor<E extends Footprint> = (
  width: number,
  start: number,
  end: number,
) => Modifies<E, void>;
type Prepared = { widths: number[]; flags: number[] };
type Cursor = { segmentIndex: number };
type Holder = { v: number[] };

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

export function returnedAfter(p: Prepared): number[] {
  const widths: number[] = [];
  walkLines<{ "widths[*]": "extend" }>(p, (w) => {
    widths.push(w);
  });
  return widths;
}

export function storedAfter(p: Prepared, out: Holder): number {
  const visited: number[] = [];
  const n = walkLines<{ "visited[*]": "extend" }>(p, (w) => {
    visited.push(w);
  });
  out.v = visited;
  return n;
}
