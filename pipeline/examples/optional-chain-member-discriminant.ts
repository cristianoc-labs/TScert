type Term = { k: "atom"; name: string } | { k: "object"; fields: string[] };
type Def = { expression?: Term };

export function addField(result: Def): string[] {
  if (result.expression?.k !== "object") throw Error("not an object");
  result.expression.fields.push("x");
  return result.expression.fields;
}

export function readStringLabel(box: { inner?: { label?: string | number } }): number {
  if (typeof box.inner?.label !== "string") return 0;
  return box.inner.label.length;
}
