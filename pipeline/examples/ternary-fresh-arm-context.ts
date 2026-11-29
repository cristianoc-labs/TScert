// An unannotated conditional expression whose one arm constructs a fresh array
// or record (such as `xs.map(...)` or `[]`) and whose sibling arm has a wider
// mutable-field contract unifies at the sibling's contract, matching
// fragment-classes.mts#classBody (`params`).
type Binding =
  | { k: "destructure"; target: string }
  | { k: "plain"; id: number };
type Param = { name: string; binding: Binding | null };
type Out = { k: "id"; name: string } | { k: "lit"; value: number };

export function buildParams(
  names: readonly string[],
  fallback: () => Param[],
  hasOwn: boolean,
  hasBase: boolean,
  withDefault: boolean,
): Out[] {
  const params = hasOwn
    ? names.map((name) => {
        const binding: Binding | null = withDefault
          ? { k: "destructure", target: name }
          : null;
        return { name, binding };
      })
    : hasBase
      ? fallback()
      : [];
  const actuals: Out[] = params.map((p) => ({ k: "id", name: p.name }));
  return actuals;
}
