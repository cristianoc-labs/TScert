// A present element does not make `every`'s third callback argument dense.
export function run(): boolean {
  const labels = [1, 2];
  const mapped = labels.map((value) => {
    labels.pop();
    return value;
  });
  return mapped.every((value, index, array) => array[1].toFixed() === "2");
}
