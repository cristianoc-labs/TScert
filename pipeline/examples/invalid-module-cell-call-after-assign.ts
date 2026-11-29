// A call after assigning a module cell may overwrite the cell back to null,
// so the narrowing does not survive the subsequent call.
declare function load(): string[];
declare function touch(): void;

let cached: readonly string[] | null = null;

export function bad(): readonly string[] {
  if (cached) return cached;
  cached = [...load(), "default"];
  touch();
  return cached;
}
