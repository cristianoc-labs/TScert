// Negative control for partial module-init omission: a constant declared
// before a refused top-level statement stays absent, so a function reading it
// is not certified and its `Modifies` footprint is not trusted by an importer.
import { beforeNames } from "@fixture/partial-init-const";

export function names(): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return beforeNames();
}
