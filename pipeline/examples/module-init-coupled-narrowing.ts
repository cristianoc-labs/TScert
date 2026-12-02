// Top-level `const` bindings coupled with expression statements (assertion
// narrowing, evolving array push) and unannotated contextual initializers
// (first-use tuple hint) stay grouped in module initialization alongside
// unrelated separable `const` bindings.
function getMaybe(): string | null {
  return "ok";
}

function assertNonNull(v: string | null): asserts v is string {
  if (v === null) throw new Error("null");
}

const maybe: string | null = getMaybe();
assertNonNull(maybe);
export const narrowedLen: number = maybe.length;

const out = [];
out.push("a");
export const firstOut: string | undefined = out[0];

const values = [1, 2];
export const pair: [number, number] = values;

export const independent: number = 1;
