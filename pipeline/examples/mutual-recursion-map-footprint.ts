// Mutually recursive unannotated functions preserving the heap, one calling
// `Array.prototype.map` with its peer: simultaneous group footprint inference
// (`PassProposals`) proposes `{value: keep, spine: keep}` for the group, so
// `v.map(decodeNode)` produces a dense `Node[]` (calculus.mts#termsOf).
type Input = number | Input[];
type Node = { kind: "leaf"; value: number } | { kind: "list"; items: Node[] };

function decodeList(v: Input): Node[] {
  if (!Array.isArray(v)) throw Error("expected array");
  return v.map(decodeNode);
}

export function decodeNode(v: Input): Node {
  if (typeof v === "number") return { kind: "leaf", value: v };
  return { kind: "list", items: decodeList(v) };
}
