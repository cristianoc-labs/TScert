export function merge(flag1: boolean, flag2: boolean): { refusal: string | null; admitted: ReadonlySet<string> } {
  const none = { refusal: null, admitted: new Set<string>() };
  if (flag1) return none;
  if (flag2) return none;
  return { refusal: "bad", admitted: new Set() };
}
