// Negative control for `bounded-literal-element-read`: reading `t.args[0]`
// without a length bound is refused (under Node, `args = []` passes `undefined`
// to `readKind`, which throws `TypeError`).
type Term = { k: "atom"; name: string } | { k: "ref"; args: Term[] };

function readKind(arg: Term): string {
  return arg.k;
}

export function unsafeFirstArg(t: Term): string {
  return t.k === "ref" ? readKind(t.args[0]) : t.k;
}
