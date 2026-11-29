// `every`, `map`, and `forEach` skip holes on a sparse array receiver
// (`declaration-graph.mts#nodeOrigin`, `declaration-graph.mts#exportedName`).
export function allSame(
  items: readonly number[],
  read: (n: number) => string | null,
): string | null {
  const mapped = items.map((x) => read(x));
  const [first] = mapped;
  return first !== undefined &&
    first !== null &&
    mapped.every((o) => o === first)
    ? first
    : null;
}

export function mapAndJoin(
  items: readonly number[],
  read: (n: number) => string | null,
): string {
  const mapped = items.map((x) => read(x));
  const formatted = mapped.map((p) => `(${p})`);
  let count = 0;
  mapped.forEach(() => {
    count++;
  });
  return `${count}:${formatted.join(",")}`;
}

export function sparseGuardMap(
  items: readonly number[],
  read: (n: number) => string | null,
): string {
  const mapped = items.map((x) => read(x));
  return mapped.every((x): x is string => x !== null)
    ? mapped.map((s) => s.toUpperCase()).join(",")
    : "";
}
