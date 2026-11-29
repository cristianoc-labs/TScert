// An imported concrete class method with a rest parameter does not gain a
// `...unknown[]` extension: widening `RestBase` to `{ m(a: number, b: number): string }`
// fails the contract and throws `TypeError` under Node (`rest[0].toUpperCase`).
import { RestBase } from "@fixture/base-class-method";

interface TwoNum {
  m(a: number, b: number): string;
}

export function bad(): string {
  const b: RestBase = new RestBase();
  const t: TwoNum = b;
  return t.m(1, 42);
}
