// `text.split("\n")` bound to an unannotated `const` that is passed to a
// function taking mutable `string[]` (including inside a closure) takes the
// general `string[]` overload, while a read-only `split` keeps `[string, ...string[]]`.
function reasonAt(lines: string[], line: number): string | null {
  return lines[line] ?? null;
}

export function splitCapturedAndPassed(text: string): (string | null)[] {
  const lines = text.split("\n");
  const found: (string | null)[] = [];
  const atLine = (n: number): void => {
    found.push(reasonAt(lines, n));
  };
  atLine(0);
  return found;
}

export function splitDirectArg(text: string): string | null {
  return reasonAt(text.split("\n"), 0);
}

export function splitReadOnlyStillNonEmpty(text: string): string {
  const lines = text.split("\n");
  return lines[0];
}
