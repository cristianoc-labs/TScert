// Two mutually recursive pure functions infer spine-preserving footprints
// together, keeping mapped arrays dense for spread and subsequent maps
// (`shadow-contracts.mts#print`, `shadow-contracts.mts#printSignature`).
type Term =
  | { k: "atom"; name: string }
  | { k: "tuple"; required: Term[]; optional: Term[] }
  | { k: "fn"; params: Term[]; result: Term };

export function printTerm(term: Term): string | null {
  switch (term.k) {
    case "atom":
      return term.name;
    case "tuple": {
      const required = term.required.map(printTerm);
      const optional = term.optional.map(printTerm);
      if (![...required, ...optional].every((p): p is string => p !== null))
        return null;
      const positions = [...required, ...optional.map((p) => `(${p})?`)];
      return `[${positions.join(", ")}]`;
    }
    case "fn":
      return printSig(term.params, term.result);
  }
}

export function printSig(params: readonly Term[], result: Term): string | null {
  const printed = params.map(printTerm);
  const res = printTerm(result);
  if (!printed.every((p): p is string => p !== null) || res === null)
    return null;
  const written = printed.map((p: string | null, i) => `p${i}: ${p}`);
  return `(${written.join(", ")}) => ${res}`;
}
