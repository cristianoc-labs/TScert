// Tests for rule Callback-Pre (`@callbackRequires`):
// - Positive:
//   1. `forEachWithIndex` + `sumDirect`: direct outer-argument capture (`arr === xs`)
//   2. `walkPreparedInner` + `walkPreparedForward` + `walkRichRanges` + `createLineLike`:
//      Pretext shape — HOF forwards `onLine` to inner walker, caller passes `flow.data`
//      kept by `flow.**`, callback calls `createLineLike(flow, ...)` using both
//      `startSegmentIndex < flow.data.widths.length` and indexed-element
//      `flow.data.breakableFitAdvances[startSegmentIndex]` bounds!
//   3. `findWholeLike`: inline callback with fewer parameters than callback type
//      (omits trailing `endGraphemeIndex`, keeping bounds on bound params).
// - Negative (all 6 unsound counterexamples, each refused):
//   1. `badHofViolatesPre`: HOF calls `cb(arr.length)` violating `i < arr.length`
//   2. `badForwardWrongOuter`: HOF forwards `cb` with wrong outer param `other`
//   3. `badForwardNoPre`: HOF forwards `cb` to helper with no `@callbackRequires`
//   4. `callerStrongerBound`: callback body assumes `xs[i + 1]!` beyond `i < arr.length`
//   5. `callerMutatesPath`: caller passes `box.xs` while callback mutates `box.xs = []`
//   6. `escapingHof`: HOF escapes `cb` into module state while declaring `@callbackRequires`

type Footprint = {
  [location: string]:
    | "keep"
    | "init"
    | "scalar"
    | "extend"
    | "grow"
    | "any"
    | true;
};
type AtMost<P extends Footprint> = Footprint;
type Effects<P extends Footprint, T> = T;
type Join<E extends Footprint, P extends Footprint> = Footprint;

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

export type Box = {
  xs: number[];
};

let stashedCb: ((i: number) => void) | null = null;
let modCounter: number = 0;

function bumpCounter(): Effects<{ "@state": "any" }, number> {
  modCounter += 1;
  return modCounter;
}

function unsealFlow(flow: RichFlow): RichFlow {
  return flow;
}

// Positive 1: direct capture (`forEachWithIndex` + `sumDirect`)
/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function forEachWithIndex<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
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

// Positive 2: Pretext shape (forwarding + kept field path `flow.data` + indexed element bound)
/** @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(startSegmentIndex) && 0 <= startSegmentIndex && startSegmentIndex < prepared.widths.length
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(startGraphemeIndex) && 0 <= startGraphemeIndex
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => startGraphemeIndex === 0 || (prepared.breakableFitAdvances[startSegmentIndex] !== null && startGraphemeIndex < prepared.breakableFitAdvances[startSegmentIndex].length)
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(endSegmentIndex) && 0 <= endSegmentIndex && endSegmentIndex <= prepared.widths.length
 *  @callbackRequires onLine: (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, endGraphemeIndex) => safeInteger(endGraphemeIndex) && 0 <= endGraphemeIndex */
function walkPreparedInner<E extends AtMost<{ "prepared.**": "keep"; else: "any" }>>(
  prepared: PreparedData,
  onLine?: LineVisitor<E>,
): number {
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
export function walkPreparedForward<E extends AtMost<{ "prepared.**": "keep"; else: "any" }>>(
  prepared: PreparedData,
  onLine?: LineVisitor<E>,
): number {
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

export function walkRichRanges<E extends AtMost<{ "prepared.**": "keep"; else: "any" }>>(
  prepared: RichFlow,
  onOut: (v: number) => Modifies<E, void>,
): number {
  const flow = unsealFlow(prepared);
  return walkPreparedForward<Join<E, { "@state": "any" }>>(
    flow.data,
    (width, startSegmentIndex, startGraphemeIndex, endSegmentIndex, _endGraphemeIndex) => {
      onOut(createLineLike(flow, width, startSegmentIndex, startGraphemeIndex, endSegmentIndex));
    },
  );
}

// Positive 3: `findWholeLike` — shorter closure arity (4 params instead of 5)
export function findWholeLike(flow: RichFlow): RichFlow {
  const lineCount = walkPreparedForward<{
    "flow.wholeWidth": "any";
    "flow.wholeStart": "any";
    "flow.wholeEnd": "any";
  }>(flow.data, (width, startSegmentIndex, _startGraphemeIndex, endSegmentIndex) => {
    const firstW = flow.data.widths[startSegmentIndex]!;
    flow.wholeWidth = width + firstW;
    flow.wholeStart = startSegmentIndex;
    flow.wholeEnd = endSegmentIndex;
  });
  if (lineCount !== 1) flow.wholeWidth = null;
  return flow;
}

// Negative 1: HOF violates `@callbackRequires` (passes `arr.length`)
/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function badHofViolatesPre<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
  cb(arr.length);
}

// Negative 2: HOF forwards `cb` with wrong outer parameter (`other` instead of `arr`)
/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function badForwardWrongOuter<E extends AtMost<{ "arr[*]": "keep"; "other[*]": "keep"; else: "any" }>>(
  arr: number[],
  other: number[],
  cb: IndexVisitor<E>,
): void {
  forEachWithIndex<E>(other, cb);
}

// Negative 3: HOF forwards `cb` to helper with NO `@callbackRequires`
function noPreHelper<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
  if (arr.length > 0) cb(0);
}

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function badForwardNoPre<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
  noPreHelper<E>(arr, cb);
}

// Negative 4: callback body assumes stronger bound (`xs[i + 1]!`) than `i < arr.length`
export function callerStrongerBound(xs: number[]): number {
  const acc = { total: 0 };
  forEachWithIndex<{ "acc.total": "any" }>(xs, (i) => {
    acc.total += xs[i + 1]!;
  });
  return acc.total;
}

// Negative 5: caller passes mutable `box.xs` while callback mutates `box.xs = []`
export function callerMutatesPath(box: Box): number {
  const acc = { total: 0 };
  forEachWithIndex<{ "box.xs": "any"; "acc.total": "any" }>(box.xs, (i) => {
    box.xs = [];
    acc.total += box.xs[i]!;
  });
  return acc.total;
}

// Negative 6: HOF escapes `cb` into module state while declaring `@callbackRequires`
/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function escapingHof<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
  stashedCb = cb;
  if (arr.length > 0) cb(0);
}
