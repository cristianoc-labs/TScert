// Exported `const` function literals with explicit signatures, beside a
// top-level statement the gate refuses (`debugger` via `jumped`): each
// `const` arrow reading nothing from the refused initialization is lowered
// and certified as a module function, while one that falsely claims
// `Modifies<{}>` while popping its array is refused by its own unit.
function jumped(x: number): number {
  debugger;
  return x;
}
export const ignored: number = jumped(0);

export type Entry = { readonly tag: number; readonly flag: boolean };

export const makeEntry = (
  tag: number,
  flag?: boolean,
): Modifies<{}, Entry> => ({
  tag,
  flag: flag ?? false,
});

export const unannotatedEntry = (tag: number): Entry => ({
  tag,
  flag: true,
});

export const falselyPreservingPop = (xs: number[]): Modifies<{}, number> => {
  xs.pop();
  return 0;
};
