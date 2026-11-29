// Negative control for ternary contextual unification: a non-fresh array
// parameter whose elements hold a narrower mutable field cannot unify with a
// sibling array of wider mutable fields; writing the wider variant corrupts
// the caller's array at run time.
type Binding =
  | { k: "destructure"; target: string }
  | { k: "plain"; id: number };
type NarrowParam = {
  name: string;
  binding: { k: "destructure"; target: string } | null;
};
type Param = { name: string; binding: Binding | null };

export function corrupt(
  xs: NarrowParam[],
  ys: Param[],
  flag: boolean,
): Param[] {
  const params = flag ? xs : ys;
  params.forEach((p) => {
    p.binding = { k: "plain", id: 1 };
  });
  return params;
}
