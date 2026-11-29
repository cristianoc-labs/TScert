// When a recursive function with Modifies<{ values: "any"; spines: "grow" }>
// actually mutates a field, a narrowed field cannot survive the recursive call.
type IfStmt = { k: "if"; then: Stmt[]; else_: Stmt[] | null };
type Stmt = { k: "clear"; target: IfStmt } | IfStmt;

export function mutates(
  ss: Stmt[],
): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  const last = ss.at(-1);
  if (!last) return true;
  if (last.k === "clear") {
    last.target.else_ = null;
    return false;
  }
  return last.else_ === null || mutates(last.then) || mutates(last.else_);
}
