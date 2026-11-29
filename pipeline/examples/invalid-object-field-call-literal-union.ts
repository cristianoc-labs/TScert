type Shape = "string" | "number";

function shapeOf(x: number): Shape | undefined {
  return x === 1 ? "string" : undefined;
}

export function uncheckedShape(right: number): string {
  const pair = { operand: right, shape: shapeOf(right) };
  // Unsafe: pair.shape may be undefined; under Node uncheckedShape(0) throws TypeError.
  return (pair.shape as Shape).toUpperCase();
}
