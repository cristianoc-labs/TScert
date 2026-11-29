// A member of `node:util`'s `types` that no entry of the overlay reviews is
// refused where it is read.
import { types } from "node:util";

export function check(value: unknown): boolean {
  return types.isDate(value);
}
