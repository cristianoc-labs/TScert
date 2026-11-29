// Negative control for `split-passed-to-mutable-array`: once a `split` result
// is passed to a function accepting mutable `string[]` that pops it, returning
// `lines[0]` as `string` is refused (under Node, `unsafeAfterMutablePass("a")`
// returns `undefined` at `string`).
function dropLast(xs: string[]): void {
  xs.pop();
}

export function unsafeAfterMutablePass(text: string): string {
  const lines = text.split("\n");
  dropLast(lines);
  return lines[0];
}
