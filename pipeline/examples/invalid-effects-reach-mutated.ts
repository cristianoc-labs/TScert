// Negative: mutating `prepared.widths[0] = 1` violates
// `Effects<{ "prepared.**": "keep"; else: "any" }, void>`.

type Prepared = {
  /** @stable */ readonly widths: Dense<number[]>;
};

/**
 * @requires 0 < prepared.widths.length
 */
export function mutateReach(
  prepared: Prepared,
): Effects<{ "prepared.**": "keep"; else: "any" }, void> {
  prepared.widths[0] = 1;
}
