// A class with a generic method and a mutable nullable field whose
// initializer (`null`) needs contextual widening in `Synthesis.fit`:
// the prototype's generic method scheme binds different fresh rows from the
// instance type's, so `withinM` needs quantified-α renaming (`SchemeBinds`).
class Box {
  current: number | null = null;
  pick<T>(x: T): T {
    return x;
  }
}
export function make(): Box {
  const b = new Box();
  b.current = 1;
  return b;
}
export function use(b: Box): string {
  return b.pick("ok");
}
