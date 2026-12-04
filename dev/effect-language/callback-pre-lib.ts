// Cross-module library for rule Callback-Pre (`@callbackRequires`):
// - `goodHof`: establishes `0 <= i && i < arr.length` before calling `cb(i)` (accepted).
// - `badHof`: declares `@callbackRequires` but calls `cb(arr.length)` out of bounds (refused).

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

type IndexVisitor<E extends Footprint> = (i: number) => Modifies<E, void>;

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function goodHof<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
  /** @invariant safeInteger(i) && 0 <= i */
  for (let i = 0; i < arr.length; i++) {
    cb(i);
  }
}

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function badHof<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
  cb(arr.length);
}
