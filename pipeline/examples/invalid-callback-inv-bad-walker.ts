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

export function badWalker<E extends AtMost<{ "p.**": "keep"; else: "any" }>>(
  p: Prepared,
  onItem: Visitor<E>,
): number {
  p.widths.push(0);
  onItem(0);
  return p.widths.length;
}

export function callBadWalker(p: Prepared): number {
  return badWalker<{}>(p, (i) => {
    readFlag(p, i);
  });
}
