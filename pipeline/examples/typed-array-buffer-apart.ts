// Freshly allocated typed arrays carry distinct backing buffers (`bufferApart`),
// so element writes to `segmentFlags` (a parameter) and `gapSegments` (another
// fresh typed array) preserve quantified element facts on `segmentItems` across
// a single merged loop (Pretext `rich-inline.ts#prepareRichInline`).

/** @requires safeInteger(n) && 0 <= n && segmentFlags.length === n && items.length > 0 && items.length <= 2147483647
 *  @ensures result.length === n
 *  @ensures forall k in result: safeInteger(result[k]) && 0 <= result[k] && result[k] < items.length */
export function fillMerged(segmentFlags: Uint8Array, items: string[], n: number): Int32Array {
  const segmentItems = new Int32Array(n);
  const gapSegments = new Uint8Array(n);
  let i = 0;
  /** @invariant safeInteger(i) && safeInteger(n) && 0 <= i && i <= n && items.length > 0 && items.length <= 2147483647
   *  @invariant segmentFlags.length === n && segmentItems.length === n && gapSegments.length === n
   *  @invariant forall k < i of segmentItems: safeInteger(segmentItems[k]) && 0 <= segmentItems[k] && segmentItems[k] < items.length */
  while (i < n) {
    segmentFlags[i] = segmentFlags[i]! | 1;
    const next = i + 1;
    segmentItems[i] = 0;
    gapSegments[i] = 1;
    i = next;
  }
  return segmentItems;
}

/** @requires safeInteger(n) && 0 < n && segmentFlags.length === n && items.length > 0 && items.length <= 2147483647 */
export function firstItemAfterMerged(segmentFlags: Uint8Array, items: string[], n: number): string {
  const segmentItems = fillMerged(segmentFlags, items, n);
  return items[segmentItems[0]!]!;
}
