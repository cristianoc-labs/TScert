type Key = string | { symbol: string };

const keyText = (name: Key): Modifies<{ values: "any"; spines: "grow" }, string> =>
  typeof name === "string" ? name : `[symbol ${name.symbol}]`;

export function findField(fields: { name: Key }[], target: Key): { name: Key } | undefined {
  return fields.find(f => keyText(f.name) === keyText(target));
}
