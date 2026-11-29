type NameNode = { readonly kind: "id"; readonly text: string };
type BodyNode = { readonly kind: "block"; readonly count: number };
type Decl = {
  readonly name?: NameNode;
  readonly body?: BodyNode;
  readonly tag: "fn";
};
type Gate = {
  guardBody: boolean;
  strict: boolean;
  headerTypes<T>(read: () => T): T;
  leave(): Modifies<{ values: "any"; spines: "grow" }, void>;
};

export function lowerDecl(
  gate: Gate,
  node: Decl,
  signature: Decl = node,
): { name: string; sigName: string; count: number; strict: boolean } {
  if (!node.name) throw new Error("anonymous");
  if (!signature.name) throw new Error("anonymous signature");
  if (!node.body) throw new Error("no body");
  const outerGuard = gate.guardBody;
  const outerStrict = gate.strict;
  gate.strict = true;
  try {
    const header = gate.headerTypes(() => ({ guard: true as boolean | null }));
    gate.guardBody = header.guard !== null;
    return {
      name: node.name.text,
      sigName: signature.name.text,
      count: node.body.count,
      strict: gate.strict,
    };
  } finally {
    gate.leave();
    gate.strict = outerStrict;
    gate.guardBody = outerGuard;
  }
}
