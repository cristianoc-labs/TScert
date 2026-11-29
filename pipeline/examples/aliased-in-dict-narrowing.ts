// A `const` holding `"k" in o` narrows a recursive dictionary (whose index
// union is not in canonical label order) and a record with an optional field
// on the branch where the constant is `true`.
type JsonObject = { [key: string]: JsonValue | undefined };
type JsonValue = null | boolean | number | string | JsonValue[] | JsonObject;
type JsonRead = JsonValue | undefined;

export function readDict(stated: JsonObject): JsonRead {
  const guards = "guards" in stated;
  const about: JsonRead = guards
    ? stated.guards
    : "asserts" in stated
      ? stated.asserts
      : undefined;
  return about;
}

type Box = { a?: { n: number } };
export function readOpt(box: Box): number {
  const has = "a" in box;
  return has && box.a !== undefined ? box.a.n : 0;
}
