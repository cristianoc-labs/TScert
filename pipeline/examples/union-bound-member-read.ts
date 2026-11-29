// Reading common fields and methods on a type parameter whose upper bound is a
// union of object contracts (`boundOf` expands a meet row to its bound's
// single-clause labels, and property reads widen through the bound).
interface NodeA {
  k: 1;
  pos: number;
  end: number;
  file: { readonly name: string };
}

interface NodeB {
  k: 2;
  pos: number;
  end: number;
  file: { readonly name: string };
}

type AnyNode = NodeA | NodeB;

export function selectByPosition(
  as: readonly NodeA[],
  bs: readonly NodeB[],
  pos: number,
  end: number,
  name: string,
): AnyNode | undefined {
  const resolvedAmong = <T extends AnyNode>(
    candidates: readonly T[],
  ): T | undefined => {
    return candidates.find(
      (m) => m.pos === pos && m.end === end && m.file.name === name,
    );
  };
  return resolvedAmong(as) ?? resolvedAmong(bs);
}
