type Item = { readonly name: string };

export function findShrinking(
  items: readonly Item[],
  alias: Item[],
  target: string,
): Item | undefined {
  // Unsafe when alias === items: pop() shrinks items while find visits the captured length,
  // passing undefined on index 1 and throwing TypeError under Node.
  return items.find((item) => {
    alias.pop();
    return item.name === target;
  });
}
