type IndexVisitor<E extends Footprint> = (i: number) => Modifies<E, void>;

type LineVisitor<E extends Footprint> = (
  width: number,
  startSegmentIndex: number,
  startGraphemeIndex: number,
  endSegmentIndex: number,
  endGraphemeIndex: number,
) => Modifies<E, void>;

/** @invariant this.breakableFitAdvances.length === this.widths.length */
export type PreparedData = {
  widths: number[];
  breakableFitAdvances: (number[] | null)[];
};

/** @invariant this.data.breakableFitAdvances.length === this.data.widths.length */
export type RichFlow = {
  data: PreparedData;
  wholeWidth: number | null;
  wholeStart: number;
  wholeEnd: number;
};

let modCounter: number = 0;

function bumpCounter(): Effects<{ "@state": "any" }, number> {
  modCounter += 1;
  return modCounter;
}

function unsealFlow(flow: RichFlow): RichFlow {
  return flow;
}

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function forEachWithIndex<
  E extends AtMost<{ "arr[*]": "keep"; else: "any" }>,
>(arr: number[], cb: IndexVisitor<E>): void {
  /** @invariant safeInteger(i) && 0 <= i */
  for (let i = 0; i < arr.length; i++) {
    cb(i);
  }
}

export function sumDirect(xs: number[]): number {
  const acc = { total: 0 };
  forEachWithIndex<{ "acc.total": "any" }>(xs, (i) => {
    acc.total += xs[i]!;
  });
  return acc.total;
}

/** @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(startSegmentIndex) && 0 <= startSegmentIndex && startSegmentIndex < prepared.widths.length
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(startGraphemeIndex) && 0 <= startGraphemeIndex
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => startGraphemeIndex === 0 || (prepared.breakableFitAdvances[startSegmentIndex] !== null && startGraphemeIndex < prepared.breakableFitAdvances[startSegmentIndex].length)
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(endSegmentIndex) && 0 <= endSegmentIndex && endSegmentIndex <= prepared.widths.length
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(endGraphemeIndex) && 0 <= endGraphemeIndex */
function walkPreparedInner<
  E extends AtMost<{ "prepared.**": "keep"; else: "any" }>,
>(prepared: PreparedData, onLine?: LineVisitor<E>): number {
  const n = prepared.widths.length;
  let count = 0;
  /** @invariant safeInteger(i) && safeInteger(n) && 0 <= i && prepared.widths.length === n && prepared.breakableFitAdvances.length === n */
  for (let i = 0; i < n; i++) {
    const w = prepared.widths[i]!;
    const adv = prepared.breakableFitAdvances[i];
    const g = adv !== null && adv !== undefined && adv.length > 0 ? 0 : 0;
    count += 1;
    onLine?.(w, i, g, i + 1, 0);
  }
  return count;
}

/** @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(startSegmentIndex) && 0 <= startSegmentIndex && startSegmentIndex < prepared.widths.length
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(startGraphemeIndex) && 0 <= startGraphemeIndex
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => startGraphemeIndex === 0 || (prepared.breakableFitAdvances[startSegmentIndex] !== null && startGraphemeIndex < prepared.breakableFitAdvances[startSegmentIndex].length)
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(endSegmentIndex) && 0 <= endSegmentIndex && endSegmentIndex <= prepared.widths.length
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(endGraphemeIndex) && 0 <= endGraphemeIndex */
export function walkPreparedForward<
  E extends AtMost<{ "prepared.**": "keep"; else: "any" }>,
>(prepared: PreparedData, onLine?: LineVisitor<E>): number {
  const n = prepared.widths.length;
  if (n === 0) return 0;
  if (n === 1) {
    const start = n - 1;
    onLine?.(prepared.widths[start]!, start, 0, n, 0);
    return n;
  }
  return walkPreparedInner<E>(prepared, onLine);
}

/** @requires safeInteger(startSegmentIndex) && 0 <= startSegmentIndex && startSegmentIndex < flow.data.widths.length
 *  @requires safeInteger(startGraphemeIndex) && 0 <= startGraphemeIndex
 *  @requires startGraphemeIndex === 0 || (flow.data.breakableFitAdvances[startSegmentIndex] !== null && startGraphemeIndex < flow.data.breakableFitAdvances[startSegmentIndex].length)
 *  @requires safeInteger(endSegmentIndex) && 0 <= endSegmentIndex && endSegmentIndex <= flow.data.widths.length */
function createLineLike(
  flow: RichFlow,
  width: number,
  startSegmentIndex: number,
  startGraphemeIndex: number,
  endSegmentIndex: number,
): Effects<{ "@state": "any" }, number> {
  const b = bumpCounter();
  let total = width + b + flow.data.widths[startSegmentIndex]!;
  if (startGraphemeIndex > 0) {
    const adv = flow.data.breakableFitAdvances[startSegmentIndex]!;
    total += adv[startGraphemeIndex]!;
  }
  return total + endSegmentIndex;
}

export function walkRichRanges<
  E extends AtMost<{ "prepared.**": "keep"; else: "any" }>,
>(prepared: RichFlow, onOut: (v: number) => Modifies<E, void>): number {
  const flow = unsealFlow(prepared);
  return walkPreparedForward<Join<E, { "@state": "any" }>>(
    flow.data,
    (
      width,
      startSegmentIndex,
      startGraphemeIndex,
      endSegmentIndex,
      _endGraphemeIndex,
    ) => {
      onOut(
        createLineLike(
          flow,
          width,
          startSegmentIndex,
          startGraphemeIndex,
          endSegmentIndex,
        ),
      );
    },
  );
}

export function findWholeLike(flow: RichFlow): RichFlow {
  const lineCount = walkPreparedForward<{
    "flow.wholeWidth": "any";
    "flow.wholeStart": "any";
    "flow.wholeEnd": "any";
  }>(
    flow.data,
    (width, startSegmentIndex, _startGraphemeIndex, endSegmentIndex) => {
      const firstW = flow.data.widths[startSegmentIndex]!;
      flow.wholeWidth = width + firstW;
      flow.wholeStart = startSegmentIndex;
      flow.wholeEnd = endSegmentIndex;
    },
  );
  if (lineCount !== 1) flow.wholeWidth = null;
  return flow;
}
