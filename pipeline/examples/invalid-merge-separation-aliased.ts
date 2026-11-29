type Box = { v: "ok" | "bad" };

export function aliasedAcrossMerge(flag: boolean, other: Box): "ok" {
  const chosen: Box = flag ? { v: "ok" } : other;
  if (chosen.v !== "ok") return "ok";
  other.v = "bad";
  // Unsafe when flag is false: chosen === other, so chosen.v is now "bad" under Node.
  return chosen.v;
}
