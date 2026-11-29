// Negative control for named guard closure plain-row offers: the plain row
// retains the guard's actual heap effect, so a guard that mutates a captured
// array cannot satisfy a pure caller calling `findIndex`.
type Item = { k: "super"; name: string } | { k: "other"; value: number };

export function impureGuardIndex(
  items: readonly Item[],
  log: string[],
): Modifies<{}, number> {
  const isSuper = (item: Item): item is { k: "super"; name: string } => {
    log.push(item.k);
    return item.k === "super";
  };
  return items.findIndex(isSuper);
}
