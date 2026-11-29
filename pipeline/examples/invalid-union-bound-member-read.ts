// Negative control for `union-bound-member-read`: a field present on only one
// arm of the union bound is refused (under Node, passing a `NodeB` returns
// `undefined` at `number`).
interface NodeA {
  k: 1;
  onlyA: number;
}

interface NodeB {
  k: 2;
  onlyB: number;
}

type AnyNode = NodeA | NodeB;

export function badUnionBound<T extends AnyNode>(x: T): number {
  return (x as NodeA).onlyA;
}
