// A fresh object literal without a callable toJSON serializes to a string
// even when nested fields hold open records (declaration-session.mts#inDeclarationSession);
// unknown values serialize to string | undefined (client-prototype.mts#query).
interface Entry {
  readonly name: string;
  readonly tags: readonly string[];
}

export function descriptor(config: string, families: readonly Entry[]): string {
  return JSON.stringify({ role: "declaration", config, families });
}

export function cacheKey(
  method: string,
  params: unknown,
  value: unknown,
): [string, string] {
  const key = `${method}\0${JSON.stringify(params)}`;
  return [key, JSON.stringify(value) ?? ""];
}
