type Expr =
  | { k: "bin"; pos: [number, number]; op: string; l: Expr; r: Expr }
  | { k: "lit"; pos: [number, number]; lit: { a: string } }
  | { k: "id"; pos: [number, number]; name: string };

type Gate = {
  span(
    n: number,
  ): Modifies<{ values: "keep"; spines: "keep" }, [number, number]>;
};

export function mergeSeparatedAlloc(
  gate: Gate,
  pos: [number, number],
  at: [number, number],
  receiver: Expr,
  body: Expr,
  other: Expr,
  chainLeft: boolean,
  absent: boolean,
  op: string,
): Modifies<{ values: "any"; spines: "grow" }, Expr | null> {
  if (other.k !== "lit") return null;
  const test: Expr = {
    k: "bin",
    pos,
    op: absent ? "==" : "!=",
    l: receiver,
    r: { k: "lit", pos: [at[0], at[0] + 1], lit: { a: "null" } },
  };
  const comparison: Expr = {
    k: "bin",
    pos: gate.span(1),
    op,
    l: chainLeft ? body : other,
    r: chainLeft ? other : body,
  };
  return {
    k: "bin",
    pos: gate.span(2),
    op: absent ? "||" : "&&",
    l: test,
    r: comparison,
  };
}
