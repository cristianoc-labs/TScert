type Term = { k: "leaf"; v: number } | { k: "node"; child: Term };

function mapParts(
  t: Term,
  go: (part: Term, ...further: unknown[]) => Modifies<{ values: "any"; spines: "grow" }, Term>,
): Modifies<{ values: "any"; spines: "grow" }, Term> {
  if (t.k === "leaf") return t;
  return { k: "node", child: go(t.child) };
}

export function settle(term: Term, refused: (e: unknown) => never): Modifies<{ values: "any"; spines: "grow" }, Term> {
  const go = (t: Term): Term => {
    if (t.k === "leaf") return mapParts(t, go);
    try {
      return go(t.child);
    } catch (e) {
      return refused(e);
    }
  };
  return go(term);
}
