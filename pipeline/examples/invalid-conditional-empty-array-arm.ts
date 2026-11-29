// Contextual typing of an empty array arm `[]` in `cond ? nums : []` must not
// widen an existing mutable `number[]` into `(number | string)[]`: pushing
// `"oops"` corrupts `nums`, so `nums[1].toFixed(1)` throws `TypeError` under Node.
function pushTag(xs: (number | string)[]): void {
  xs.push("oops");
}

export function bad(cond: boolean, nums: number[]): void {
  const a = cond ? nums : [];
  pushTag(a);
}
