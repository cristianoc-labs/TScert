// Two mutually recursive functions where one pops a shared array cannot infer
// a spine-preserving footprint: mapping with them produces a sparse array that
// cannot be returned as dense `string[]`.
const shared: number[] = [1, 2];

function ping(n: number): string {
  return n > 0 ? pong(n - 1) : "done";
}

function pong(n: number): string {
  shared.pop();
  return n > 0 ? ping(n - 1) : "done";
}

export function run(): string[] {
  return shared.map(ping);
}
