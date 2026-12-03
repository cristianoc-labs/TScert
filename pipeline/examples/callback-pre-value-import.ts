import { goodHof } from "@fixture/callback-pre-lib";

type IndexVisitor<E extends Footprint> = (i: number) => Modifies<E, void>;

export function useGoodHof(xs: number[]): number {
  const acc = { total: 0 };
  goodHof<{ "acc.total": "any" }>(xs, (i) => {
    acc.total += xs[i]!;
  });
  return acc.total;
}

/** @callbackRequires cb: (i) => safeInteger(i) && 0 <= i && i < arr.length */
export function forwardGoodHof<
  E extends AtMost<{ "arr[*]": "keep"; else: "any" }>,
>(arr: number[], cb: IndexVisitor<E>): void {
  goodHof<E>(arr, cb);
}
