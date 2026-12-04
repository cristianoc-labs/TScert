// Pretext `prepare.ts`-style confined scratch state (`resetScriptRuns` /
// `readScriptRuns`) using `let` scalars and a module-private `number[]` stack
// with `splice`, `push`, and in-bounds element writes, framed against a
// caller's parallel arrays.

const ANY_SCRIPT = 31;
let scriptRead: number = 0;
let scriptMask: number = ANY_SCRIPT;
const scriptOpenBrackets: number[] = [];

function resetScriptRuns(): Effects<{ "@state": "any" }, void> {
  scriptRead = 0;
  scriptMask = ANY_SCRIPT;
  scriptOpenBrackets.splice(0);
}

/** @requires safeInteger(to) && to <= text.length */
function readScriptRuns(text: string, to: number): Effects<{ "@state": "any" }, number> {
  let read = scriptRead;
  if (!(Number.isSafeInteger(read) && 0 <= read)) return scriptMask;
  /** @invariant safeInteger(read) && 0 <= read && safeInteger(to) && to <= text.length */
  while (read < text.length && (read < to || scriptMask === ANY_SCRIPT)) {
    const c = text.charCodeAt(read);
    const scripts = (c & 7) + 1;
    const opened = c === 41 ? scriptOpenBrackets.lastIndexOf(40) : -1;
    if (opened >= 0) {
      const saved = scriptOpenBrackets[opened + 1];
      if (saved !== undefined && saved !== 0) {
        scriptMask = saved;
      }
      scriptOpenBrackets.splice(opened + 2);
    }
    if ((scriptMask & scripts) !== 0) {
      scriptMask &= scripts;
    } else {
      /** @invariant safeInteger(k) && k < scriptOpenBrackets.length */
      for (let k = scriptOpenBrackets.length - 1; k > 0 && scriptOpenBrackets[k] === 0; k -= 2) {
        scriptOpenBrackets[k] = scriptMask & -scriptMask;
      }
      scriptMask = scripts;
    }
    if (c === 40) {
      if (scriptOpenBrackets.length === 64) scriptOpenBrackets.splice(0, 2);
      scriptOpenBrackets.push(c, 0);
    }
    read = read + 1;
  }
  scriptRead = read;
  return scriptMask;
}

/** @requires safeInteger(i) && 0 <= i */
export function measureRuns(
  text: string,
  widths: number[],
  flags: number[],
  i: number,
): number {
  if (flags.length !== widths.length) return 0;
  resetScriptRuns();
  let acc = 0;
  /** @invariant safeInteger(k) && 0 <= k && flags.length === widths.length */
  for (let k = 0; k < widths.length && k <= text.length; k++) {
    acc += readScriptRuns(text, k) + widths[k]!;
  }
  if (i < widths.length) return flags[i]! + acc;
  return acc;
}
