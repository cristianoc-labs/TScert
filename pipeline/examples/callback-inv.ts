type Visitor<E extends Footprint> = (i: number) => Modifies<E, void>;

/** @invariant this.segmentFlags.length === this.widths.length */
export type Prepared = {
  widths: number[];
  segmentFlags: Uint8Array;
};

/** @invariant this.data.segmentFlags.length === this.data.widths.length */
export type RichHandle = {
  data: Prepared;
  tag: number;
};

export type Cursor = {
  index: number;
};

export type Stats = {
  count: number;
};

let bias: number = 0;

function getBias(): Effects<{ "@state": "any" }, number> {
  bias += 1;
  return bias;
}

function readFlag(
  p: Prepared,
  i: number,
): Effects<{ "@state": "any" }, number> {
  const b = getBias();
  return Number.isSafeInteger(i) && i >= 0 && i < p.widths.length
    ? p.segmentFlags[i]! + b
    : b;
}

function readRichFlag(
  flow: RichHandle,
  i: number,
): Effects<{ "@state": "any" }, number> {
  return readFlag(flow.data, i) + flow.tag;
}

function idRich(flow: RichHandle): RichHandle {
  return flow;
}

function walkPreparedInner<E extends AtMost<{ "p.**": "keep"; else: "any" }>>(
  p: Prepared,
  cursor: Cursor,
  onItem: Visitor<E> | undefined,
  stats: Stats | null,
): number {
  const b = getBias();
  let total = b;
  const n = p.widths.length;
  /** @invariant safeInteger(i) && safeInteger(n) && 0 <= i && p.segmentFlags.length === n && p.widths.length === n */
  for (let i = 0; i < n; i++) {
    total += p.segmentFlags[i]!;
    cursor.index = i;
    if (stats !== null) stats.count += 1;
    onItem?.(i);
  }
  return total;
}

export function walkPreparedForward<
  E extends AtMost<{ "p.**": "keep"; else: "any" }>,
>(p: Prepared, onItem?: Visitor<E>, stats: Stats = { count: 0 }): number {
  const cursor: Cursor = { index: 0 };
  return walkPreparedInner<E>(p, cursor, onItem, stats);
}

export function countLines(p: Prepared): Effects<{ "@state": "any" }, number> {
  return walkPreparedForward(p);
}

export function stepLine(
  p: Prepared,
  cursor: Cursor,
): Effects<{ "@state": "any"; "cursor.index": "any" }, number> {
  return walkPreparedInner(p, cursor, undefined, null);
}

export function useCountLines(p: Prepared): number {
  const n = countLines(p);
  return n + readFlag(p, 0);
}

export function useStepLine(p: Prepared, cursor: Cursor): number {
  const n = stepLine(p, cursor);
  return n + readFlag(p, 0);
}

export function collectWithLines(p: Prepared): number[] {
  const out: number[] = [];
  walkPreparedForward<{ "out[*]": "extend"; "@state": "any" }>(p, (i) => {
    out.push(readFlag(p, i));
  });
  return out;
}

export function walkRichRanges<
  E extends AtMost<{ "flow.**": "keep"; else: "any" }>,
>(flow: RichHandle, onLine: (v: number) => Modifies<E, void>): number {
  const local = idRich(flow);
  const data = local.data;
  return walkPreparedForward<Join<E, { "@state": "any" }>>(data, (i) => {
    onLine(readRichFlag(local, i));
  });
}
