// Unsafe under Node: spreading a union whose one arm is a sparse `string[]`
// (produced by mutating `xs` inside `map`) puts `undefined` into `out`,
// throwing `TypeError` when reading `s.length`.
export function spreadUnionWithSparse(flag: boolean, xs: string[]): number {
  const sparse = xs.map((x) => {
    xs.pop();
    return x;
  });
  const part = flag ? sparse : ["ok"];
  const out: string[] = ["k", ...part];
  let total = 0;
  for (const s of out) total = total + s.length;
  return total;
}
