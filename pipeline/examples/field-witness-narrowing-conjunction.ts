type Val = "keep" | "any";
type Store = "keep" | "grow" | "any";
type Member = {
  name: { text: string };
  optional: boolean;
  text: string | null;
};

export function parseMembers(
  members: Member[],
): { value: Val; store: Store } | null {
  let value: Val | null = null;
  let store: Store | null = null;
  const seen = new Set<string>();
  for (const member of members) {
    if (seen.has(member.name.text)) return null;
    seen.add(member.name.text);
    const text = member.text;
    if (
      member.name.text === "value" &&
      !member.optional &&
      (text === "keep" || text === "any")
    )
      value = text;
    else if (
      member.name.text === "store" &&
      !member.optional &&
      (text === "keep" || text === "grow" || text === "any")
    )
      store = text;
    else return null;
  }
  if (value === null || store === null) return null;
  return { value, store };
}
