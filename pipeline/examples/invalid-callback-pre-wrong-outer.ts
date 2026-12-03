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

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function badForwardWrongOuter<
  E extends AtMost<{ "arr[*]": "keep"; "other[*]": "keep"; else: "any" }>,
>(arr: number[], other: number[], cb: IndexVisitor<E>): void {
  forEachWithIndex<E>(other, cb);
}
