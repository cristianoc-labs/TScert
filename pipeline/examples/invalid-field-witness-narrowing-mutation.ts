// TypeScript does not invalidate a narrowed field witness across a callback
// that mutates the aliased object: returning `member.name.text` as `"value"`
// after `mutate()` actually returns `"other"` under Node.
type Member = { name: { text: string } };

export function staleFieldWitness(member: Member, mutate: () => void): "value" {
  const before = member.name.text;
  if (before.length > 0 && member.name.text === "value") {
    mutate();
    return member.name.text;
  }
  return "value";
}
