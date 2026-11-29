type NameNode = { readonly text: string };
type MutableDecl = {
  name: NameNode | undefined;
};
type Gate = {
  flag: boolean;
  run(): Modifies<{ values: "any"; spines: "grow" }, void>;
};

export function mutableAcrossTry(gate: Gate, node: MutableDecl): NameNode {
  if (!node.name) throw new Error("anonymous");
  const outer = gate.flag;
  try {
    gate.run();
    // Unsafe: gate.run() may set node.name = undefined; under Node returns undefined at NameNode.
    return node.name;
  } finally {
    gate.flag = outer;
  }
}
