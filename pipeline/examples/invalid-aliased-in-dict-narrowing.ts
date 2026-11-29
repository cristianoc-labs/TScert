// Reading an optional field on the branch where a `const` holding `"a" in box`
// is `false`: under Node `bad({})` reads `undefined.n` and throws `TypeError`.
type Box = { a?: { n: number } };
export function bad(box: Box): number {
  const has = "a" in box;
  if (!has) {
    const x: { n: number } = box.a as unknown as { n: number };
    return x.n;
  }
  return 0;
}
