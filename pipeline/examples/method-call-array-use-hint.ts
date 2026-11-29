type Tag = number | string;
type Entry = { first: Tag; values: Tag[]; count: () => number };

function countReadonly(xs: readonly Tag[]): number {
  return xs.length;
}

export function groupTags(tags: readonly Tag[]): number {
  const groups = new Map<string, Entry>();
  for (const t of tags) {
    const key = typeof t === "number" ? "n" : "s";
    const known = groups.get(key);
    if (known) {
      known.values.push(t);
      continue;
    }
    const values = [t];
    groups.set(key, { first: t, values, count: () => countReadonly(values) });
  }
  const reverse = new Map<string, Entry>();
  for (const t of tags) {
    const values = [t];
    const n = countReadonly(values);
    reverse.set(`${t}:${n}`, { first: t, values, count: () => n });
  }
  let total = 0;
  for (const g of groups.values()) total += g.count();
  for (const g of reverse.values()) total += g.values.length;
  return total;
}
