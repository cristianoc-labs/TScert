// A top-level `const` closure referencing a later top-level `const` closure:
// the later constant is an early binding of the initialization unit, and
// every call runs after its declaration.
const outer = (x: number): number => inner(x) + 1;

const inner = (x: number): number => x * 2;

export const initialized: number = outer(3);

export function run(x: number): number {
  return outer(x);
}
