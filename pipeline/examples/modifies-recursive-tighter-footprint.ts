// A recursive function with a conservative written Modifies bound whose
// body actually keeps values and spines retains narrowed fields across its
// recursive call (fragment-support.mts#completes).
type Stmt = { k: "return" } | { k: "if"; then: Stmt[]; else_: Stmt[] | null };

function helper(
  ss: Stmt[],
): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  return ss.some((s) => s.k === "return" || helper(s.then));
}

export function completes(
  ss: Stmt[],
): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  const last = ss.at(-1);
  if (!last) return true;
  if (last.k === "if") {
    return last.else_ === null || completes(last.then) || completes(last.else_);
  }
  return helper(ss);
}
