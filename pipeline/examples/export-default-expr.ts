type Key = "a" | "b";
const handled = { a: 1, b: 1 } satisfies Record<Key, 1>;
void handled;

const helper = (k: Key): number => (k === "a" ? 1 : 2);

function describe(k: Key): number {
  return helper(k);
}

function strictThis(this: number): number {
  return this;
}

function run(k: Key): number {
  return describe(k) + strictThis.call(10);
}

const api: { run: typeof run } = { run };
export default api;
