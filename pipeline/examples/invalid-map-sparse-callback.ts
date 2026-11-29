// A present element does not make `map`'s third callback argument dense.
export function run(): string {
  const labels = [1, 2];
  const mapped = labels.map((value) => {
    labels.pop();
    return value;
  });
  return mapped.map((value, index, array) => array[1].toFixed()).join(",");
}
