// A spine region stated with a class map instead of a change: a class map at
// a spine region is outside the fragment and refused at the reader.
export function grow(xs: number[]): Modifies<{ values: "any"; "xs[*]": { spines: "grow" } }, void> {
  xs.push(1);
}
