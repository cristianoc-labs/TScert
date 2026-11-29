// Returning an existing `{ name: string; res: null }` alias from a contextually
// typed method in an object spread cannot widen its mutable `res` field to
// `number | null`: TypeScript accepts it, but writing `item.res = 1` through
// `Scope.named` mutates `narrow.res` to `1` while the owner expects `null`.

export type Item = { name: string; res: number | null };
export type Narrow = { name: string; res: null };

export type Scope = {
  x: number;
  named: (a: number) => Item;
};

export function bad(scope: Scope, narrow: Narrow): Scope {
  const inner: Scope = {
    ...scope,
    named(a) {
      if (a > 0) return narrow;
      return scope.named(a);
    },
  };
  return inner;
}
