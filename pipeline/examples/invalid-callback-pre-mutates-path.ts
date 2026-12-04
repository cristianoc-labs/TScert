type IndexVisitor<E extends Footprint> = (i: number) => Modifies<E, void>;

export type Box = {
  xs: number[];
};

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
function forEachWithIndex<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
  /** @invariant safeInteger(i) && 0 <= i */
  for (let i = 0; i < arr.length; i++) {
    cb(i);
  }
}

export function callerMutatesPath(box: Box): number {
  const acc = { total: 0 };
  forEachWithIndex<{ "box.xs": "any"; "acc.total": "any" }>(box.xs, (i) => {
    box.xs = [];
    acc.total += box.xs[i]!;
  });
  return acc.total;
}
