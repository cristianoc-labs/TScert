// filter callback inside a function passed to flatMap.
// Census functions:
// array-prototype.mts#primitivePrototype
// array-prototype.mts#functionPrototype
// array-prototype.mts#reviewedEntries
// array-prototype.mts#mergeRefusal
// array-prototype.mts#prototype
import type { SpecEntry } from "../../tools/array-prototype.mts";
export function entries(
  name: string,
  spec: readonly SpecEntry[],
  primitive: Readonly<Record<string, readonly SpecEntry[]>> &
    Readonly<Record<"string" | "number" | "boolean", readonly SpecEntry[]>>,
  interfaces: Map<string, readonly SpecEntry[]>,
): SpecEntry[] {
  const from = name === "Array" ? ["Array", "ReadonlyArray"] : [name];
  return [spec, ...Object.values(primitive), ...interfaces.values()].flatMap(
    (entries) => entries.filter((entry) => from.includes(entry.from)),
  );
}
