// A module-level const closure calling `String.prototype.replace` with a global
// regex literal and a pure replacer callback gets `{ value: any, spine: keep }`
// rather than falling back to the first overload (`keep/keep`), so its closure
// passes its footprint check and `map` over it produces a dense array that can
// be spread-copied into `string[]` before a subsequent spread.
const quote = (path: string): string => `"${path.replace(/[\\"]/g, (c) => `\\${c}`)}"`;
const named = (path: string): string[] => [
  ...new Set([path, path.replace(/^\/private\/(var|tmp|etc)\//, "/$1/")]),
];

export function profile(a: string, b: string): string {
  const own = [
    ...named(a).map((p) => `(subpath ${quote(p)})`),
    ...[b].flatMap(named).map((p) => `(literal ${quote(p)})`),
  ].join(" ");
  return own;
}
