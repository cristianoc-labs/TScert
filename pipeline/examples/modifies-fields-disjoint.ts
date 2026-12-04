// `Modifies<{ fields: "any" }, void>` writes object fields (including dynamic
// fields on array elements) and module cells while keeping array spines,
// element cells, element spines, and typed-array views unchanged.
let counter: number = 0;

function setAll(boxes: { count: number }[]): Modifies<{ fields: "any" }, void> {
  for (let i = 0; i < boxes.length; i++) {
    boxes[i]!.count = i;
  }
}

function bumpAndSet(
  boxes: { count: number }[],
): Modifies<{ fields: "any" }, void> {
  counter += 1;
  setAll(boxes);
}

/**
 * @requires xs.length === ys.length && safeInteger(i) && 0 <= i && i < xs.length && (forall k in xs: safeInteger(xs[k]) && 0 <= xs[k] && xs[k] < ys.length) && v.length > 0
 */
export function caller(
  boxes: { count: number }[],
  xs: number[],
  ys: number[],
  v: Uint8Array,
  i: number,
): number {
  bumpAndSet(boxes);
  return ys[xs[i]!]! + v[0]! + counter;
}
