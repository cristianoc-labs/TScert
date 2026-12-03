import { badHof } from "@fixture/callback-pre-lib";

export function useBadHof(xs: number[]): number {
  const acc = { total: 0 };
  badHof<{ "acc.total": "any" }>(xs, (i) => {
    acc.total += xs[i]!;
  });
  return acc.total;
}
