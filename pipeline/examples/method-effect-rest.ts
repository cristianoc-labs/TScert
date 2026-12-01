// A stated closure collecting a rest array: its code is checked at the
// signature its annotation states, statement included, and a `map` callback
// calling it is within the empty footprint.
const sum = (...ns: number[]): Modifies<{}, number> => ns.length;

export function counts(xs: number[]): number[] {
  const r: number[] = xs.map((x) => sum(x, x));
  return r;
}

export function localRest(): number {
  const f = (...ns: number[]): Modifies<{}, number> => ns.length;
  return f(1, 2);
}
