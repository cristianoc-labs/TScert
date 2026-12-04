type IndexVisitor<E extends Footprint> = (i: number) => Modifies<E, void>;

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

export function callerStrongerBound(xs: number[]): number {
  const acc = { total: 0 };
  forEachWithIndex<{ "acc.total": "any" }>(xs, (i) => {
    acc.total += xs[i + 1]!;
  });
  return acc.total;
}
