// A fresh object literal holding an open record may run a nested toJSON
// hook that shrinks the mapped array, so JSON.stringify has top footprint
// and cannot keep map's spine.
interface Entry {
  readonly name: string;
}

export function mapped(xs: number[], entry: Entry): number[] {
  return xs.map((x) => {
    JSON.stringify({ role: "a", entry });
    return x;
  });
}
