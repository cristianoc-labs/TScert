export function mapGenericPop(gs: { x: number }[]): { x: number }[] {
  const wrap = <P extends { x: number }>(p: P): { x: number } => {
    gs.pop();
    return { x: p.x };
  };
  return gs.map(p => wrap(p));
}
