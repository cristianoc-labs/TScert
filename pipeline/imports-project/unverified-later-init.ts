// A module whose first top-level `const` is read by an exported function
// claiming `Modifies<{}, number>`, followed by separate top-level `const`
// statements that alias and poison the tuple at module load.
const tuple: [number] = [42];

export function getNum(): Modifies<{}, number> {
  return tuple[0];
}

function poison(a: (number | undefined)[]): void {
  a[0] = undefined;
}

const wide: (number | undefined)[] = tuple;
const done: void = poison(wide);
