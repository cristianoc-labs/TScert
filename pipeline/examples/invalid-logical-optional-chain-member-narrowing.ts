// A call inside a value-producing `&&` chain after a member-rooted
// optional-chain comparison (`box.value?.tag === "a"`) may overwrite mutable
// `box.value`; TypeScript keeps the narrowing, so under Node
// `badMutatedChain(box, () => { box.value = { tag: "b" }; })` returns
// `undefined` at return type `number | boolean`.
type Item = { readonly tag: "a"; readonly n: number } | { readonly tag: "b" };
type Box = { value?: Item };

export function badMutatedChain(box: Box, touch: () => void): number | boolean {
  return box.value?.tag === "a" && (touch(), box.value.n);
}
