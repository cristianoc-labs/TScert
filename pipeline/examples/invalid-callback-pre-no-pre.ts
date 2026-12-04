type IndexVisitor<E extends Footprint> = (i: number) => Modifies<E, void>;

function noPreHelper<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
  if (arr.length > 0) cb(0);
}

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function badForwardNoPre<
  E extends AtMost<{ "arr[*]": "keep"; else: "any" }>,
>(arr: number[], cb: IndexVisitor<E>): void {
  noPreHelper<E>(arr, cb);
}
