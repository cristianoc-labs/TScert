type Visitor<E extends Footprint> = (i: number) => Modifies<E, void>;

/** @invariant this.segmentFlags.length === this.widths.length */
export type Prepared = {
  widths: number[];
  segmentFlags: Uint8Array;
};

function readFlag(p: Prepared, i: number): Effects<{}, number> {
  return Number.isSafeInteger(i) && i >= 0 && i < p.widths.length
    ? p.segmentFlags[i]!
    : 0;
}

function walkPrepared<E extends AtMost<{ "p.**": "keep"; else: "any" }>>(
  p: Prepared,
  onItem: Visitor<E>,
): number {
  let total = 0;
  const n = p.widths.length;
  /** @invariant safeInteger(i) && safeInteger(n) && 0 <= i && p.segmentFlags.length === n && p.widths.length === n */
  for (let i = 0; i < n; i++) {
    total += p.segmentFlags[i]!;
    onItem(i);
  }
  return total;
}

export function callSelfMutating(p: Prepared): number {
  return walkPrepared<{ "p.widths[*]": "extend" }>(p, (i) => {
    readFlag(p, i);
    p.widths.push(0);
  });
}
