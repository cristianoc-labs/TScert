type CursorVisitor<E extends Footprint> = (
  v: number,
  seg: number,
) => Modifies<E, void>;
/** @invariant this.ys.length === this.xs.length */
type Handle = { xs: number[]; ys: Uint8Array };
type Cursor = { segmentIndex: number };

/** @requires safeInteger(cursor.segmentIndex) && 0 <= cursor.segmentIndex
 *  @ensures safeInteger(cursor.segmentIndex) && 0 <= cursor.segmentIndex
 *  @ensures result === false || cursor.segmentIndex < h.xs.length */
function normalizeCursor(
  h: Handle,
  cursor: Cursor,
): Modifies<{ "cursor.segmentIndex": "scalar" }, boolean> {
  if (cursor.segmentIndex >= h.xs.length) return false;
  return true;
}

/** @requires safeInteger(cursor.segmentIndex) && 0 <= cursor.segmentIndex && cursor.segmentIndex < h.xs.length
 *  @ensures safeInteger(cursor.segmentIndex) && 0 <= cursor.segmentIndex */
export function walkCursorUnbounded<
  E extends AtMost<{ "h.**": "keep"; else: "any" }>,
>(h: Handle, cursor: Cursor, onStep?: CursorVisitor<E>): number {
  const { xs, ys } = h;
  const n = xs.length;
  let total = 0;
  /** @invariant safeInteger(cursor.segmentIndex) && safeInteger(n) && 0 <= cursor.segmentIndex && cursor.segmentIndex < n && ys.length === n && xs.length === n */
  while (true) {
    const start = cursor.segmentIndex;
    const v = xs[start]!;
    total += v;
    cursor.segmentIndex = start + 1;
    onStep?.(v, cursor.segmentIndex);
    if (!normalizeCursor(h, cursor)) break;
  }
  return total;
}
