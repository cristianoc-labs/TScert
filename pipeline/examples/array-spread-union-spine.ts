// Spreading a union of dense array objects (`Field[] | never[]`, or a tuple
// union `[string] | string[]`) into an array literal verifies across every arm.
type Field = { name: string; readonly: boolean };
const readonlyField = (name: string): Field => ({ name, readonly: true });
const methodField = (name: string): Field => ({ name, readonly: false });
const record = (fields: Field[]): number => fields.length;

export function dispatchLike(native: boolean): number {
  const mark = native ? [readonlyField("m")] : [];
  const f = (): number => record([methodField("k"), ...mark]);
  return f();
}

export function spreadTupleOrArray(flag: boolean, xs: string[]): string[] {
  const part: [string] | string[] = flag ? ["a"] : xs;
  return ["z", ...part];
}
