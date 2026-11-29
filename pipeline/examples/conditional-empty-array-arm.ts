function acceptMutable(xs: string[]): number {
  xs.push("end");
  return xs.length;
}

export function conditionalEmpty(cond: boolean, ns: readonly number[]): number {
  const toStr = (n: number): string => String(n);
  const a = cond ? ns.map(toStr) : [];
  const b = cond ? [] : ns.map(toStr);
  return acceptMutable(a) + acceptMutable(b);
}
