type PropertyKey = string | { symbol: number };
type Index = { readonly: boolean; value: number };
type Obj =
  | { k: "atom"; name: string }
  | {
      k: "object";
      fields: { name: PropertyKey; optional: boolean }[];
      stringIndex: Index | null;
      numberIndex?: Index;
      symbolIndex?: Index;
      calls: number[];
    };

export function expandLike(
  names: string[],
  b1: boolean,
  b2: boolean,
  b3: boolean,
  ro: boolean,
  val: number,
): Obj {
  const index = { readonly: ro, value: val };
  const indexes = {
    stringIndex: b1 ? index : null,
    ...(b2 && !b1 ? { numberIndex: index } : {}),
    ...(b3 ? { symbolIndex: index } : {}),
  };
  return {
    k: "object",
    fields: names.map((name) => ({ name, optional: false })),
    ...indexes,
    calls: [],
  };
}

export function spreadLast(
  b1: boolean,
  b2: boolean,
  ro: boolean,
  val: number,
): Obj {
  const index = { readonly: ro, value: val };
  const indexes = {
    stringIndex: b1 ? index : null,
    ...(b2 ? { symbolIndex: index } : {}),
  };
  return { k: "object", fields: [], calls: [], ...indexes };
}

export function closedSpread(ro: boolean, val: number): () => Obj {
  const index = { readonly: ro, value: val };
  const indexes = { stringIndex: index };
  return () => ({ k: "object", fields: [], calls: [], ...indexes });
}
