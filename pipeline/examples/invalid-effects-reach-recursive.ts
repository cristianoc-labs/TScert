// Negative: recursive type in declared reach `"node.**"` is refused at the
// parser because `Acc(T)` requires a finite access tree.

interface Node {
  readonly next: Node | null;
  readonly val: number;
}

export function touch(
  node: Node,
): Effects<{ "node.**": "keep"; else: "any" }, number> {
  return node.val;
}
