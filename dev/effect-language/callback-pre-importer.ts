// Cross-module caller and forwarder for rule Callback-Pre (`@callbackRequires`):
// - `useGoodHof`: calls imported verified `goodHof` -> accepted.
// - `useBadHof`: calls imported `badHof` (which violates `callbackPreCheckOk`) -> refused.
// - `forwardBadHof`: forwards `cb` to imported `badHof` -> refused.
import { badHof, goodHof } from "./callback-pre-lib.js";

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

export function useGoodHof(xs: number[]): number {
  const acc = { total: 0 };
  goodHof<{ "acc.total": "any" }>(xs, (i) => {
    acc.total += xs[i]!;
  });
  return acc.total;
}

export function useBadHof(xs: number[]): number {
  const acc = { total: 0 };
  badHof<{ "acc.total": "any" }>(xs, (i) => {
    acc.total += xs[i]!;
  });
  return acc.total;
}

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function forwardBadHof<E extends AtMost<{ "arr[*]": "keep"; else: "any" }>>(
  arr: number[],
  cb: IndexVisitor<E>,
): void {
  badHof<E>(arr, cb);
}
