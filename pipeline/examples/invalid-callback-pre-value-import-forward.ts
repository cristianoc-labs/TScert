import { badHof } from "@fixture/callback-pre-lib";

type IndexVisitor<E extends Footprint> = (i: number) => Modifies<E, void>;

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function forwardBadHof<
  E extends AtMost<{ "arr[*]": "keep"; else: "any" }>,
>(arr: number[], cb: IndexVisitor<E>): void {
  badHof<E>(arr, cb);
}
