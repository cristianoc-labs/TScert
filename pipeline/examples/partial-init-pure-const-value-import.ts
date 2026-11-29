// An imported function reading a pure literal constant declared strictly after
// a refused top-level statement in its module is certified at its stated
// `Modifies` footprint (declaration-graph.mts#libraryTerm calling
// compiler-api.mts#nodeListMembers).
import { afterNames } from "@fixture/partial-init-const";

export function names(): Modifies<{ values: "any"; spines: "grow" }, string[]> {
  return afterNames();
}
