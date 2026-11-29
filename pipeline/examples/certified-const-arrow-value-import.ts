// Imported `export const` arrow functions (stated `Modifies<{}>` and
// unannotated preserving), even from a module whose top-level initialization
// is left out, are certified and read at their proved preserving footprints,
// so `map` callbacks calling them produce dense arrays (array-prototype.mts#init).
import { makeEntry, unannotatedEntry, type Entry } from "@fixture/const-arrow";

export const entries: Entry[] = [1, 2, 3].map((n) => makeEntry(n, true));

export function buildEntries(xs: readonly number[]): Entry[] {
  return xs.map((n) => unannotatedEntry(n));
}
