// A class with a generic method and a mutable nullable field: aliasing `b`
// through `b.pick(b)` and mutating `current` to `null` breaks the narrowed
// `number` on `b.current` (run under Node: `broken()` returns `null`, not a
// number, even though TypeScript accepts it).
class Box {
  current: number | null = null;
  pick<T>(x: T): T {
    return x;
  }
}
function clear(alias: { current: number | null }): void {
  alias.current = null;
}
export function broken(): number {
  const b = new Box();
  b.current = 1;
  const same: { current: number | null } = b.pick(b);
  clear(same);
  return b.current;
}
