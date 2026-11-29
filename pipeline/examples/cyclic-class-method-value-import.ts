// A concrete top-level class with concrete methods (`ok`) imported in a cycle
// with a helper module taking `this: Gate` assigns the same variadic method
// contract in both modules, so the store-map check accepts `helper.check`.
import * as helper from "@fixture/cyclic-class-method-helper";

export class Gate {
  flag: boolean = true;
  ok(n: number): boolean {
    return n > 0 && this.flag;
  }
  check: typeof helper.check = helper.check;
}

export function run(n: number): boolean {
  return new Gate().check(n);
}
