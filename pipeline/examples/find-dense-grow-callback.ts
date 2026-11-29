type Item =
  | { readonly tag: "a"; readonly name: string }
  | { readonly tag: "b"; readonly name: string };
type SpecialItem = { readonly tag: "b"; readonly name: string };

const log: string[] = [];

function recordAndMatch(
  name: string,
  target: string,
): Modifies<{ values: "any"; spines: "grow" }, boolean> {
  log.push(name);
  return name === target;
}

export function findWithGrow(
  items: readonly Item[],
  target: string,
): Modifies<{ values: "any"; spines: "grow" }, Item | undefined> {
  return items.find((item) => recordAndMatch(item.name, target));
}

export function findIndexWithGrow(
  items: readonly Item[],
  target: string,
): Modifies<{ values: "any"; spines: "grow" }, number> {
  return items.findIndex((item) => recordAndMatch(item.name, target));
}

export function findGuardWithGrow(
  items: readonly Item[],
  target: string,
): Modifies<{ values: "any"; spines: "grow" }, SpecialItem | undefined> {
  return items.find(
    (item): item is SpecialItem =>
      recordAndMatch(item.name, target) && item.tag === "b",
  );
}
