type Key = string | { symbol: string };

const popKey = (name: Key, xs: { name: Key }[]): Modifies<{ values: "any"; spines: "grow" }, string> => {
  xs.pop();
  return typeof name === "string" ? name : `[symbol ${name.symbol}]`;
};

export function findFieldBad(fields: { name: Key }[], target: Key): { name: Key } | undefined {
  return fields.find(f => popKey(f.name, fields) === (typeof target === "string" ? target : target.symbol));
}
