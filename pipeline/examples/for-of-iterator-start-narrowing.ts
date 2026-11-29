type Term = { kind: "var"; i: number } | { kind: "num"; v: number };
type TermPart = { k: "term"; t: Term } | { k: "terms"; ts: Term[] };

function children(t: { kind: "num"; v: number }): TermPart[] {
  return [{ k: "terms", ts: [t] }];
}

export function collect(part: TermPart): number {
  const seen = new Set<number>();
  const record = (t: Term): void => {
    if (t.kind === "var") seen.add(t.i);
  };
  switch (part.k) {
    case "term":
      if (part.t.kind === "var") seen.add(part.t.i);
      else
        for (const inner of children(part.t))
          if (inner.k === "term") record(inner.t);
      break;
    case "terms":
      part.ts.forEach(record);
      break;
  }
  return seen.size;
}
