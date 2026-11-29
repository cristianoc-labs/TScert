type Shape = "string" | "number";
type Expr =
  | {
      k: "typeofTest";
      pos: [number, number];
      shape: Shape;
      equal: boolean;
      e: Expr;
    }
  | { k: "lit"; v: number };
type Gate = {
  span(
    n: number,
  ): Modifies<{ values: "keep"; spines: "keep" }, [number, number]>;
  expr(n: number): Modifies<{ values: "any"; spines: "grow" }, Expr>;
};

function isTypeOf(x: number): boolean {
  return x > 0;
}

function shapeOf(x: number): Shape | undefined {
  return x === 1 ? "string" : x === 2 ? "number" : undefined;
}

export function classifyTypeof(
  gate: Gate,
  left: number,
  right: number,
  op: string,
): Modifies<{ values: "any"; spines: "grow" }, Expr> {
  const pair =
    isTypeOf(left) && shapeOf(right)
      ? { operand: left, shape: shapeOf(right) }
      : isTypeOf(right) && shapeOf(left)
        ? { operand: right, shape: shapeOf(left) }
        : null;
  if (pair?.shape) {
    return {
      k: "typeofTest",
      pos: gate.span(left),
      shape: pair.shape,
      equal: op === "===" || op === "==",
      e: gate.expr(pair.operand),
    };
  }
  return { k: "lit", v: 0 };
}

export function spreadAndFreshLiteral(x: number): {
  shape: Shape | undefined;
  label: string;
} {
  const base = { a: 1 };
  const merged = { ...base, shape: shapeOf(x), label: "initial" };
  merged.label = "updated";
  return { shape: merged.shape, label: merged.label };
}
