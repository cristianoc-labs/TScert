// Mutually recursive functions where one pops an array passed through the
// cycle: the group changes spines arbitrarily, so `xs.map(stepA)` leaves a
// hole in the result (run under Node: `0 in run([[1, 2], [3]])` has a hole
// at index 1 in the outer mapped array).
function stepB(xs: number[][]): number {
  xs.pop();
  return xs.length > 10 ? stepA(xs) : 0;
}

function stepA(xs: number[][]): number {
  return stepB(xs);
}

export function run(xs: number[][]): number[] {
  return xs.map(() => stepA(xs));
}
