// Unasserted literal-index reads on arrays (`xs[0]`, `xs[1]`) when the
// expected type excludes `undefined` and linear facts prove the index is
// strictly below `xs.length` (`IndexWrites.boundedReadCheck`).
type Term = { k: "atom"; name: string } | { k: "ref"; args: Term[] };

function wrap(arg: Term): Term {
  return { k: "ref", args: [arg] };
}

export function assimilateSingleArg(t: Term): Term {
  const assimilated = (type: Term): Term =>
    type.k === "ref" && type.args.length === 1 && type.args[0]
      ? wrap(type.args[0])
      : type;
  return assimilated(t);
}

export function secondOfReadonly(xs: readonly Term[], fallback: Term): Term {
  if (xs.length >= 2) return xs[1];
  return fallback;
}
