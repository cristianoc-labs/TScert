// Negative: `xs.pop()` shrinks the spine, violating `Effects<{ "xs[*]": "grow" }, void>`.
export function popUnderGrow(
  xs: number[],
): Effects<{ "xs[*]": "grow" }, void> {
  xs.pop();
}
