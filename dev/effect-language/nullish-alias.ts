// Nullish-coalescing alias resolution in `dev/effect-annotations.mts` (`resolve_`):
// `const out = ends ?? new Int32Array(n)` resolves to `ends` just like the
// equivalent ternary `ends !== null ? ends : new Int32Array(n)`.
// - `fillEnds`: helper mutating `ends` -> accepted.
// - `useNullishViews`: passes `ends ?? new Int32Array(n)` under `views: grow` -> accepted.
// - `useNullishNamed`: passes `ends ?? new Int32Array(n)` under `ends[*]: grow, ends[#]: any` -> accepted.
// - `useNullishEmpty`: passes `ends ?? new Int32Array(n)` under `{}` -> refused (unsafe: mutates `ends`).
// - `useNullishTwoParams`: passes `ends ?? fallback` under `ends[*]: grow, ends[#]: any` -> refused (unsafe: may mutate `fallback`).

type Footprint = {
  [location: string]:
    | "keep"
    | "init"
    | "scalar"
    | "extend"
    | "grow"
    | "any"
    | true;
};
type Effects<P extends Footprint, T> = T;

export function fillEnds(
  ends: Int32Array,
): Effects<{ "ends[*]": "grow"; "ends[#]": "any" }, number> {
  if (ends.length > 0) ends[0] = 1;
  return ends.length;
}

/** @requires safeInteger(n) && 0 <= n */
export function useNullishViews(
  ends: Int32Array | null,
  n: number,
): Effects<{ views: "grow" }, number> {
  const out = ends ?? new Int32Array(n);
  return fillEnds(out);
}

/** @requires safeInteger(n) && 0 <= n */
export function useNullishNamed(
  ends: Int32Array | null,
  n: number,
): Effects<{ "ends[*]": "grow"; "ends[#]": "any" }, number> {
  const out = ends ?? new Int32Array(n);
  return fillEnds(out);
}

/** @requires safeInteger(n) && 0 <= n */
export function useNullishEmpty(
  ends: Int32Array | null,
  n: number,
): Effects<{}, number> {
  const out = ends ?? new Int32Array(n);
  return fillEnds(out);
}

export function useNullishTwoParams(
  ends: Int32Array | null,
  fallback: Int32Array,
): Effects<{ "ends[*]": "grow"; "ends[#]": "any" }, number> {
  const out = ends ?? fallback;
  return fillEnds(out);
}
