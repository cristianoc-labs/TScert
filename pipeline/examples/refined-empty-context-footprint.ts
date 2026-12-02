type Clause = { readonly name?: { readonly text: string }; readonly namedBindings?: { readonly kind: number } };
type Stmt = { readonly importClause?: Clause; readonly moduleSpecifier: { readonly text: string } };

function entries(s: string, key: string): readonly { readonly member?: string }[] {
  return s === key ? [{ member: s }] : [];
}

/** A pure filter callback whose optional-chaining + logical chain leaves an
 * unreachable branch where `s.importClause` has declared type `undefined` and
 * `stepK.indices` records `notUndefined`: `intRefine` refines the context to
 * empty, and `footprintCheck` (`emptyContextAt`) discharges the unreachable
 * call's footprint. */
export function filterDefaultImports(stmts: readonly Stmt[]): Stmt[] {
  return stmts.filter(s =>
    !!s.importClause?.name &&
    (!s.importClause.namedBindings || s.importClause.namedBindings.kind === 1) &&
    entries(s.moduleSpecifier.text, "default").some(e => e.member !== undefined));
}
