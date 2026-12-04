type IndexVisitor<E extends Footprint> = (i: number) => Modifies<E, void>;

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function badHofViolatesPre<
  E extends AtMost<{ "arr[*]": "keep"; else: "any" }>,
>(arr: number[], cb: IndexVisitor<E>): void {
  cb(arr.length);
}
