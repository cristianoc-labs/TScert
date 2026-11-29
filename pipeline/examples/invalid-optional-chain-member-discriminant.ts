type Term = { k: "atom"; name: string } | { k: "object"; fields: string[] };
type Def = { expression?: Term };

export function badField(result: Def): string[] {
  if (result.expression?.k === "object") throw Error("is an object");
  return (result.expression as { k: "object"; fields: string[] }).fields;
}
