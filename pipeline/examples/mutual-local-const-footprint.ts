type Node = { k: "leaf"; value: number } | { k: "wrap"; inner: Node };

export function evaluateNode(root: Node, out: number[]): Modifies<{ values: "any"; spines: "grow" }, number> {
  const named = (node: Node): number => {
    if (node.k === "leaf") return record(node.value);
    return outer(node.inner);
  };
  const outer = (node: Node): number => {
    if (node.k === "wrap") return named(node.inner);
    return record(node.value);
  };
  const record = (v: number): number => {
    out.push(v);
    return v;
  };
  return named(root);
}
