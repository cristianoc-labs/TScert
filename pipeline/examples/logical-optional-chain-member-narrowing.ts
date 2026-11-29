// Value-producing logical `&&` chain containing a member-rooted optional-chain
// literal comparison (`node.modifiers?.length === 1 && node.modifiers[0]`),
// matching declaration-graph.mts#resolutionSymbolOf.
type Modifier = { readonly kind: number };
type Node = { readonly modifiers?: readonly Modifier[] };

export function hasSingleReadonly(node: Node | null): boolean {
  const ok =
    !!node &&
    node.modifiers?.length === 1 &&
    node.modifiers[0]?.kind === 1;
  return ok;
}
