type Visitor<E extends Footprint> = (v: number) => Modifies<E, void>;
type CursorVisitor<E extends Footprint> = (
  v: number,
  seg: number,
) => Modifies<E, void>;

/** @invariant this.ys.length === this.xs.length */
type Handle = { xs: number[]; ys: Uint8Array };
type Cursor = { segmentIndex: number };
type Profile = { eps: number };

let cachedProfile: Profile | null = null;
function getProfile(): Effects<{ "@state": "any" }, Profile> {
  return (cachedProfile ??= { eps: 1 });
}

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

export function walkDestructuredConfined<
  E extends AtMost<{ "h.**": "keep"; else: "any" }>,
>(h: Handle, onStep?: Visitor<E>): number {
  const { xs, ys } = h;
  const n = xs.length;
  const profile = getProfile();
  let i = 0;
  let total = profile.eps;
  /** @invariant safeInteger(i) && safeInteger(n) && 0 <= i && xs.length === n && ys.length === n */
  while (true) {
    if (i >= n) return total;
    const v = xs[i]!;
    total += v;
    onStep?.(v);
    i++;
  }
}

/** @requires safeInteger(cursor.segmentIndex) && 0 <= cursor.segmentIndex && cursor.segmentIndex < h.xs.length
 *  @ensures safeInteger(cursor.segmentIndex) && 0 <= cursor.segmentIndex */
export function walkCursor<
  E extends AtMost<{
    "h.**": "keep";
    "cursor.segmentIndex": "keep";
    else: "any";
  }>,
>(h: Handle, cursor: Cursor, onStep?: CursorVisitor<E>): number {
  const { xs, ys } = h;
  const n = xs.length;
  const profile = getProfile();
  let total = profile.eps;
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

export function outerForwardFresh<
  E extends AtMost<{ "h.**": "keep"; else: "any" }>,
>(h: Handle, onStep?: CursorVisitor<E>): number {
  const cursor: Cursor = { segmentIndex: 0 };
  if (!normalizeCursor(h, cursor)) return 0;
  return walkCursor<E>(h, cursor, onStep);
}

export function outerForwardJoinState<
  E extends AtMost<{ "h.**": "keep"; else: "any" }>,
>(h: Handle, onStep?: CursorVisitor<E>): number {
  const cursor: Cursor = { segmentIndex: 0 };
  if (!normalizeCursor(h, cursor)) return 0;
  return walkCursor<Join<E, { "@state": "any" }>>(h, cursor, (v, s) => {
    const p = getProfile();
    onStep?.(v + p.eps, s);
  });
}
