// A fresh object literal with a callable toJSON may return undefined from
// JSON.stringify, so it cannot satisfy a string return contract.
export function encode(x: number): string {
  return JSON.stringify({
    x,
    toJSON(): undefined {
      return undefined;
    },
  });
}
