-- Equations/Trees.lean owns closed-tree constructors, substitutions, rendering and label interpretation.
module

public import Verification.Source.Equations.Trees
-- Equations/Declarations.lean decodes declaration terms and represents binder contexts.
public import Verification.Source.Equations.Declarations
-- Equations/ClaimWire.lean decodes producer rows and rewrites claim label lists.
public import Verification.Source.Equations.ClaimWire
-- Equations/State.lean owns construction drafts, pending jobs and obligations.
public import Verification.Source.Equations.State
-- Equations/Interning.lean allocates keyed heads and lifts parameterized signatures.
public import Verification.Source.Equations.Interning
-- Equations/Core.lean lowers type terms, declaration bodies and producer labels.
public import Verification.Source.Equations.Core
-- Equations/Annotations.lean walks source annotations and establishes unit binder scopes.
public import Verification.Source.Equations.Annotations
-- Equations/Instances.lean proposes scheme instances by structural matching.
public import Verification.Source.Equations.Instances
-- Equations/Finishing.lean compacts heads and validates equations and declared bounds.
public import Verification.Source.Equations.Finishing
-- Equations/Source.lean combines source annotations, imported values, generics and claims.
public import Verification.Source.Equations.Source

@[expose] public section

/-! Lowering source declarations to recursive equations (`RECURSIVE-EQUATIONS.md`
§8). The parser's declaration document, the function tree's annotations and
the source-claims labels become one table of equations, validated by
`Equations.ofRaw`, and unions of closed labels over it. Heads are made per
source declaration, per unit and per type-literal occurrence, never per
instance, so a growing family (`Pair<[T, U]>`, `Promise`'s `catch`) is
finitely many heads. Head allocation is keyed by source occurrence and has no
instance-count cutoff. An alias cycle not guarded by a constructor is refused.
The subtype execution budget governs the subsequent declared-bound checks.

Lowering is untrusted in what it proposes (the hash-consing of literal
heads) and trusted in what it states: the equations
are the meaning of the source. The source path reads it through
`EquationLowering.source` (`SourceClaimJson.equationFront`), and the store
elaboration grows is its state (`EquationStore`). -/
namespace Verification.EquationLowering
open Lean EquationGraphs PositiveGraphs PositiveNormalization PositiveRules PositiveCertificates
  CallEffects

/-- Declaration decoding and pack analysis depend only on the declaration row. -/
def prepareDefinition (row : Json) : Except String (Definition × List Nat) := do
  let d ← decodeDefinition row
  return (d, (packedParameters d.expression).eraseDups)

end Verification.EquationLowering
end

public section
namespace Verification.EquationLowering
open Lean EquationGraphs PositiveGraphs PositiveNormalization PositiveRules PositiveCertificates
  CallEffects

/-- Each entry is computed from its key. JSON equality compares the entire
row, including parameter defaults, bases and the type expression. -/
structure DefinitionCache where
  private mk ::
  private entries : Std.HashMap Json (Except String (Definition × List Nat)) := {}

def DefinitionCache.empty : DefinitionCache := ⟨{}⟩

instance : EmptyCollection DefinitionCache := ⟨DefinitionCache.empty⟩

def DefinitionCache.ofDocument (document : Json) : DefinitionCache :=
  let rows := (document.getObjValAs? (Array Json) "definitions").toOption.getD #[]
  ⟨rows.foldl (fun cache row => cache.insert row (prepareDefinition row)) {}⟩

def DefinitionCache.read (cache : DefinitionCache) (row : Json) : Except String (Definition × List Nat) :=
  match cache.entries.get? row with
  | some entry => entry
  | none => prepareDefinition row

end Verification.EquationLowering
end

@[expose] public section
namespace Verification.EquationLowering
open Lean EquationGraphs PositiveGraphs PositiveNormalization PositiveRules PositiveCertificates
  CallEffects

/-- **The source path's lowering.** `ast` is the parser's function tree with
its declaration document (`tools/declaration-types.mts`), `claims` the
source-claims document (§9.1). -/
def source (ast claims : Json)
    (budget : PositiveCertificates.SearchBudget := {}) (cache : DefinitionCache := ∅) : Except Failure SourceLowering := do
  let document ← (field ast "declarations").mapError Failure.refusal
  let rows ← (arr document "definitions").mapError Failure.refusal
  let decoded ← (rows.mapM cache.read).mapError Failure.refusal
  let (ds, packings) := decoded.unzip
  if let some i := (List.range ds.size).find? (fun i => ImplicitDependency.arrayProto.selects ds[i]!.identity) then
    if i != 0 || !ds[i]!.parameters.isEmpty then throw (.refusal "ArrayProto must be the first declaration")
  let ((annotations, values, generics, units, initBinders, claims), s) ←
    ((lowerSource ast claims).run
        { doc := ds, identities := identityIndex ds, packings, subtypeBudget := budget, tags := tagSymbols document }).mapError
      Failure.refusal
  let b ← (compact s).mapError Failure.refusal
  let _ ← b.finish
  let rn := b.rn
  let rename (j : Json) : Except String Json := do
    let ts ← (← j.getArr?).toList.mapM Tree.fromJson
    return unionJson (rn ts)
  return {
    store := b.store
    annotations := annotations.map fun (p, U) => (p, rn U)
    arrays := s.arrayAnnotations.map fun (p, a) => (p, a.map rn)
    values := values.map fun (n, sp, U) => (n, sp, rn U)
    generics := generics.map fun g =>
      { g with type := g.type.map (·.map rn), bounds := g.bounds.map fun (n, B) => (n, B.map rn) }
    units := units.map fun (p, bs) => (p, bs.map fun (n, t, B) => (n, treeRename b.rename t, B.map rn))
    initBinders := initBinders.map fun (n, t, B) => (n, treeRename b.rename t, B.map rn)
    claims := ← (documentForm rename claims).mapError Failure.refusal }


end Verification.EquationLowering
