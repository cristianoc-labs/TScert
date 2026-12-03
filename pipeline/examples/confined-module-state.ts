// Confined module-private state (`Effects<{ "@state": "any" }, T>`):
// - Callee side: `let` lazy cache, `const` Record cache, `const` Map cache,
//   nested `WeakMap<Prepared, Map<number, number>>` cache, confined sticky
//   `RegExp`, and confined scratch array with `splice`/`push`/`pop`/`shift`/
//   `unshift`/`reverse`.
// - Caller side: sequential calls, loops, destructured aliases, and mixed
//   `{ "out[*]": "extend"; "@state": "any" }` calls preserve caller array
//   lengths and invariants.

type Prepared = {
  /** @stable */ readonly widths: number[];
  /** @stable */ readonly flags: number[];
};

// 1. Confined `let` lazy cache
let cachedBias: { value: number } | null = null;
function getBias(): Effects<{ "@state": "any" }, { value: number }> {
  return (cachedBias ??= { value: 1 });
}

// 2. Confined `Record` cache
type RuleKey = "a" | "k";
const ruleCache: Partial<Record<RuleKey, number>> = {};
function lookupRule(key: RuleKey): Effects<{ "@state": "any" }, number> {
  const hit = ruleCache[key];
  if (hit !== undefined) return hit;
  const fresh = key.length;
  ruleCache[key] = fresh;
  return fresh;
}

// 3. Confined `Map` cache
const mapCache = new Map<number, number>();
function lookupMap(k: number): Effects<{ "@state": "any" }, number> {
  const hit = mapCache.get(k);
  if (hit !== undefined) return hit;
  const fresh = k + 1;
  mapCache.set(k, fresh);
  return fresh;
}

// 4. Confined nested `WeakMap<Prepared, Map<number, number>>` cache
const nestedCache = new WeakMap<Prepared, Map<number, number>>();
function getNested(p: Prepared, k: number): Effects<{ "@state": "any" }, number> {
  let inner = nestedCache.get(p);
  if (inner === undefined) {
    inner = new Map<number, number>();
    nestedCache.set(p, inner);
  }
  const hit = inner.get(k);
  if (hit !== undefined) return hit;
  const fresh = k + 2;
  inner.set(k, fresh);
  return fresh;
}

// 5. Confined sticky/global RegExp (`lastIndex` mutation stays in `@state`)
const tokenRe = /[a-z]+/g;
function matchToken(s: string): Effects<{ "@state": "any" }, boolean> {
  return tokenRe.test(s);
}

// 6. Confined scratch array with splice/push/pop/shift/unshift/reverse
const scratch: number[] = [];
function exerciseScratch(n: number): Effects<{ "@state": "any" }, number> {
  scratch.splice(0);
  scratch.push(n, n + 1);
  scratch.unshift(0);
  scratch.reverse();
  const popped = scratch.pop();
  const shifted = scratch.shift();
  return (popped ?? 0) + (shifted ?? 0);
}

// 7. Mixed `{ "out[*]": "extend"; "@state": "any" }` helper
function helperOut(
  out: number[],
  key: RuleKey,
): Effects<{ "out[*]": "extend"; "@state": "any" }, void> {
  const v = lookupRule(key);
  out.push(v);
}

// Caller 1: sequential `@state` calls preserve `p.flags.length === p.widths.length`
/** @requires safeInteger(i) && 0 <= i */
export function callerSequential(p: Prepared, i: number): number {
  if (p.flags.length !== p.widths.length) return 0;
  const a = getBias().value;
  const b = lookupRule("k");
  const c = lookupMap(i);
  const d = getNested(p, i);
  const e = matchToken("abc") ? 1 : 0;
  const f = exerciseScratch(i);
  if (i < p.widths.length) return p.flags[i]! + a + b + c + d + e + f;
  return 0;
}

// Caller 2: loop calling `@state` helpers preserves bounds and parallel lengths
/** @requires safeInteger(i) && 0 <= i */
export function callerLoop(p: Prepared, i: number): number {
  if (p.flags.length !== p.widths.length) return 0;
  let total = 0;
  /** @invariant safeInteger(k) && 0 <= k && p.flags.length === p.widths.length */
  for (let k = 0; k < p.widths.length; k++) {
    total += p.widths[k]! + lookupRule("k") + getNested(p, k);
  }
  if (i < p.widths.length) return p.flags[i]! + total;
  return total;
}

// Caller 3: destructured aliases remain framed across `@state` calls
/** @requires safeInteger(i) && 0 <= i */
export function callerDestructured(p: Prepared, i: number): number {
  const { widths, flags } = p;
  if (flags.length !== widths.length) return 0;
  const b = getBias().value + lookupMap(i);
  if (i < widths.length) return flags[i]! + b;
  return 0;
}

// Caller 4: mixed `{ "out[*]": "extend"; "@state": "any" }` + local `out.push` in a loop
/** @requires safeInteger(i) && 0 <= i */
export function callerMixed(p: Prepared, i: number): number {
  if (p.flags.length !== p.widths.length) return 0;
  const out: number[] = [];
  /** @invariant safeInteger(k) && 0 <= k && p.flags.length === p.widths.length */
  for (let k = 0; k < p.widths.length; k++) {
    helperOut(out, "k");
    out.push(p.widths[k]! + getBias().value);
  }
  if (i < p.widths.length) return p.flags[i]! + out.length;
  return out.length;
}
