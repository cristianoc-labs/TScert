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

let savedVisitor: ((i: number) => void) | null = null;

export function stashWalker<E extends AtMost<{ "p.**": "keep"; else: "any" }>>(
  p: Prepared,
  onItem: Visitor<E>,
): number {
  savedVisitor = onItem;
  return p.widths.length;
}

export function callStashWalker(p: Prepared): number {
  return stashWalker<{}>(p, (i) => {
    readFlag(p, i);
  });
}
