// Assigning a non-null array from a call to a module cell narrows it past
// the statement, even though the call ran before the write (files.mts#runtimeConditions).
declare function load(): string[];

let cached: readonly string[] | null = null;

export function get(): readonly string[] {
  if (cached) return cached;
  cached = [...load(), "default"];
  return cached;
}
