type Doc = { a: string; b: string };
type DocMap = {
  type: (t: string, ...further: unknown[]) => string;
  site: (s: string, ...further: unknown[]) => string;
};

function mapDoc(doc: Doc, m: DocMap): Doc {
  return { a: m.type(doc.a, 0, true), b: m.site(doc.b, 1) };
}

export function renameDoc(doc: Doc, from: string, to: string): Doc {
  const term = (t: string): string => (t === from ? to : t);
  const site = (s: string): string => (s.startsWith(from) ? to : s);
  return mapDoc(doc, { type: term, site });
}
