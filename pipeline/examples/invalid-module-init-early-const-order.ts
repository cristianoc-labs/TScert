// Calling a top-level `const` closure before the later `const` it reads runs
// throws a `ReferenceError` at module load (run under Node).
const outer = (x: number): number => inner(x) + 1;

export const tooEarly: number = outer(3);

const inner = (x: number): number => x * 2;
