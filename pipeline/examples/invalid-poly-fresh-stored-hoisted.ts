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

export function storedByHoisted(p: Prepared): number {
  const visited: number[] = [1];
  stash();
  return walkLines<{ "visited[*]": "extend" }>(p, (w) => {
    visited.push(w);
  });
  function stash(): void {
    p.widths = visited;
  }
}
