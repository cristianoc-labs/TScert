type Node = { k: "leaf"; value: number } | { k: "wrap"; inner: Node };

export function mapMutatingLocal(nodes: Node[]): number[] {
  const named = (node: Node): number => {
    if (node.k === "leaf") return node.value;
    return outer(node.inner);
  };
  const outer = (node: Node): number => {
    nodes.pop();
    if (node.k === "wrap") return named(node.inner);
    return node.value;
  };
  return nodes.map(n => named(n));
}
