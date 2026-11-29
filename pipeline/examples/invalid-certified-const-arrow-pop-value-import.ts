// An imported `export const` arrow falsely claiming `Modifies<{}>` while
// popping its argument fails its own module's certification, so it is read
// at the ordinary effect and `map` cannot produce a dense `number[]`
// (run under Node: `1 in shrunk([1, 2])` is `false`).
import { falselyPreservingPop } from "@fixture/const-arrow";

export function shrunk(xs: number[]): number[] {
  return xs.map((x) => falselyPreservingPop(xs) + x);
}
