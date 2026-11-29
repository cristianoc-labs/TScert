// TypeScript checks interface methods bivariantly: passing a local closure
// expecting `string` in `{ type: onlyString }` where `DocMap.type` takes
// `string | number` compiles under `tsc` but throws `TypeError` on `t.toUpperCase()`
// when called with `42` under Node.
interface DocMap {
  type(t: string | number, ...further: unknown[]): string;
}

function runMap(m: DocMap): string {
  return m.type(42, 0);
}

export function bad(): string {
  const onlyString = (t: string): string => t.toUpperCase();
  return runMap({ type: onlyString });
}
