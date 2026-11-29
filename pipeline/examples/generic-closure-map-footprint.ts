function growId(x: number): Modifies<{ values: "any"; spines: "grow" }, number> {
  return x + 1;
}

export function mapGeneric(gs: { x: number }[][]): { x: number }[][] {
  const wrap = <P extends { x: number }>(p: P): { x: number } => ({ x: growId(p.x) });
  return gs.map(g => g.map(p => wrap(p)));
}
