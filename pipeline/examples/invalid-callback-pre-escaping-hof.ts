type IndexVisitor<E extends Footprint> = (i: number) => Modifies<E, void>;

let stashedCb: ((i: number) => void) | null = null;

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function escapingHof<
  E extends AtMost<{ "arr[*]": "keep"; else: "any" }>,
>(arr: number[], cb: IndexVisitor<E>): void {
  stashedCb = cb;
  if (arr.length > 0) cb(0);
}
