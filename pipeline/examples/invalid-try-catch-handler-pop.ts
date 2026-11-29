export function mapCatchPop(xs: number[], mayThrow: (n: number) => Modifies<{ values: "keep"; spines: "keep" }, number>): number[] {
  const go = (n: number): number => {
    try {
      return mayThrow(n);
    } catch (_e) {
      xs.pop();
      return n;
    }
  };
  return xs.map(n => go(n));
}
