type Term = { kind: "var"; i: number } | { kind: "num"; v: number };
type Box = { t: Term };

export function bad(box: Box, mutate: () => void): number {
  if (box.t.kind === "var") return box.t.i;
  let sum = 0;
  for (const _ of [1, 2]) {
    sum += box.t.v;
    mutate();
  }
  return sum;
}
