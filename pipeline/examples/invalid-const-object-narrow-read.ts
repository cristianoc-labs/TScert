export function aliasNarrow(out: { refusal: null }[]): { refusal: string | null } {
  const box = { refusal: null };
  out.push(box);
  return box;
}
