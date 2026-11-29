// A named local guard closure offers its plain Boolean form at longer callback
// rows such as `Array.prototype.findIndex` and `some`
// (fragment-classes.mts#classBody `body.findIndex(isSuperCall)`).
type Item = { k: "super"; name: string } | { k: "other"; value: number };

export function superIndex(items: readonly Item[]): number {
  const isSuper = (item: Item): item is { k: "super"; name: string } =>
    item.k === "super";
  const index = items.findIndex(isSuper);
  return items.some(isSuper) ? index : -1;
}
