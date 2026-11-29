import type { Gate } from "../examples/cyclic-class-method-value-import.ts";

export function check(this: Gate, n: number): boolean {
  return this.ok(n);
}
