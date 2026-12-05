module

public import Lean.Data.Json
public import Verification.Semantics.Exits.CallEffects
public import Verification.Source.EffectCodec

@[expose] public section

/-! The JSON instances of an effect and of the values documents share with
it: an effect is read and written in its one serialized form
(`EffectCodec`, the request protocol's grammar), an index fact and a linear
term in the same codec wherever they occur, a closed footprint as
`{"value", "spine"}` and a promise as `{"guards": {"param"}}` or
`{"asserts": {"param"}}`. A declaration's statement is its exits in the
same codec (`StatedEffect`). -/
namespace Verification.EffectJson
open Lean CallEffects

/-- A change's wire name. -/
def changeName : Footprints.Change → String
  | .keep => "keep"
  | .init => "init"
  | .scalar => "scalar"
  | .extend => "extend"
  | .grow => "grow"
  | .any => "any"

def changeOf (allowed : List Footprints.Change) (name : String) : Except String Footprints.Change :=
  match allowed.find? (changeName · == name) with
  | some d => pure d
  | none => throw s!"invalid footprint change '{name}'"

instance : ToJson Footprints.Closed :=
  ⟨fun c => Json.mkObj [("value", toJson (changeName c.value)), ("spine", toJson (changeName c.spines))]⟩

/-- On a value `extend` and `grow` are `scalar`, so `value` is `keep`,
`init`, `scalar` or `any`; on a spine `init` and `scalar` are `keep`, so
`spine` is `keep`, `extend`, `grow` or `any` (`extend` keeps a view spine,
`Change.onView`). The wire's `spine` is the change of both spine components
(`Footprints.Closed.ofSpines`), and a closed footprint is written with its
spine bound (`Footprints.Closed.spines`). -/
instance : FromJson Footprints.Closed := ⟨fun j => do
  let c : Footprints.Closed := .ofSpines (← changeOf [.keep, .init, .scalar, .any] (← j.getObjValAs? String "value"))
    (← changeOf [.keep, .extend, .grow, .any] (← j.getObjValAs? String "spine"))
  if toJson c != j then throw "a closed footprint has exactly the fields value and spine"
  pure c⟩

instance : ToJson TypePromise := ⟨fun
  | .guards p => Json.mkObj [("guards", Json.mkObj [("param", toJson p)])]
  | .asserts p => Json.mkObj [("asserts", Json.mkObj [("param", toJson p)])]⟩

instance : FromJson TypePromise := ⟨fun j => do
  let p ← match j.getObjVal? "guards", j.getObjVal? "asserts" with
    | .ok g, .error _ => pure (TypePromise.guards (← g.getObjValAs? Nat "param"))
    | .error _, .ok a => pure (TypePromise.asserts (← a.getObjValAs? Nat "param"))
    | _, _ => throw "a promise is a guard's or an assertion function's"
  if toJson p != j then throw "a promise has exactly one field, and its parameter"
  pure p⟩

-- An index fact, in a precondition at the call's positions (`0` the
-- receiver, `i + 1` the `i`-th actual), in a postcondition at the return's
-- positions and in diagnostics' knowledge, and a linear term (with
-- `"atEntry": true` for an entry term `old(t)`, the note "Tolerant frames",
-- section 6): the serialized effect's codec, read exactly.
instance : ToJson HeapKnowledge.Term.Kind := ⟨EffectCodec.kindJ⟩
instance : FromJson HeapKnowledge.Term.Kind := ⟨EffectCodec.kindOf⟩
instance : ToJson HeapKnowledge.GuardTag := ⟨EffectCodec.guardJ⟩
instance : FromJson HeapKnowledge.GuardTag := ⟨EffectCodec.guardOf⟩
instance : ToJson HeapKnowledge.Term := ⟨EffectCodec.termJ⟩
instance : FromJson HeapKnowledge.Term := ⟨EffectCodec.exactly EffectCodec.termJ EffectCodec.termOf⟩
instance : ToJson HeapKnowledge.IndexFact := ⟨EffectCodec.factJ⟩
instance : FromJson HeapKnowledge.IndexFact :=
  ⟨EffectCodec.exactly EffectCodec.factJ (EffectCodec.factOf EffectCodec.nestingLimit)⟩

/-! ## Effects -/

/-- **An effect is admitted as a contract**: read in its serialized form
(`EffectCodec.decode`), and refused unless every exact view write it states
has its range among its preconditions (`Effect.exactWritesRequired`, whose
theorem `Effect.exactWrite_pre` the exact write's rule reads). Natives and
library declarations arrive through it. -/
def admit (j : Json) : Except String Effect := do
  let e ← EffectCodec.decode j
  if !e.exactWritesRequired then
    throw "an exact element write states its range among its preconditions"
  pure e

instance : FromJson Effect := ⟨admit⟩

/-- **An effect is written in its serialized form** where it serializes
(`EffectCodec.checked`); a writer that can refuse uses this. -/
def effectJson (e : Effect) : Except String Json := (·.encode) <$> EffectCodec.checked e

/-- **An effect inside a document is its writing** (`EffectCodec.encode`); a
writer of a document holding effects writes it through
`EffectCodec.document`, which refuses the whole document, naming the
place, where an effect does not read back as one. -/
instance : ToJson Effect := ⟨EffectCodec.encode⟩

/-- A callable's exits (a statement's, a claim's), read exactly. -/
instance : FromJson (Exits ExitSchema) := ⟨EffectCodec.decodeExits⟩
instance : ToJson (Exits ExitSchema) := ⟨EffectCodec.exitsJ⟩

/-- **An effect as a declaration's result annotation states it**
(`Modifies<P, T>`, the Fragment's and the request's `stated`): a closed
footprint, whether it also bounds a throw, whether the result's array spine
is fresh, and the spine regions it excepts. The documents write its exits
(`StatedEffect.exits`); the effect it states is `StatedEffect.effect`. -/
structure StatedEffect where
  closed : Footprints.Closed
  onThrow : Bool
  fresh : Bool
  regions : List Footprints.ArgumentSpineRegion
  retAlias : Option Nat := none
  spec : Option CallEffects.EffectSpec := none
  freshRegion : Bool := false
  freshObj : Bool := false
  poly : Option CallEffects.PolyEffect := none
  preservesPublic : Bool := false
  deriving Repr, DecidableEq

/-- **The exits a statement states** (`Exits.ofStated`), with any return-alias
postcondition (`IndexFact.same 0 (p + 1)`), optional fresh array region
postcondition (`OperationPostF.freshRegion 0`), and optional fresh object
postcondition (`OperationPostF.freshObject 0`) attached to the normal exit. -/
def StatedEffect.exits (s : StatedEffect) : Exits ExitSchema :=
  let x := Exits.ofStated s.closed s.onThrow s.fresh
    (match s.retAlias with | some p => [.same 0 (p + 1)] | none => []) s.regions
  let extra : List Parity.FormulaSchema :=
    (if s.freshRegion then [.operation (.freshRegion 0)] else []) ++
    (if s.freshObj then [.operation (.freshObject 0)] else [])
  if extra.isEmpty then x
  else { x with normal := { x.normal with ensures := x.normal.ensures ++ extra } }

/-- **The effect a statement states** (`Effect.ofStated`), with the
precondition `pre` its declaration states, its optional closed `EffectSpec`,
its optional polymorphic `PolyEffect`, and no promise. -/
def StatedEffect.effect (s : StatedEffect) (pre : List HeapKnowledge.IndexFact := []) : Effect :=
  { Effect.ofStated s.closed none s.onThrow s.fresh pre [] s.regions with
    exits := s.exits, spec := s.spec, poly := s.poly, preservesPublic := s.preservesPublic }

theorem StatedEffect.effect_exits (s : StatedEffect) (pre : List HeapKnowledge.IndexFact) :
    (s.effect pre).exits = s.exits := rfl

/-- The argument region an entry of a frame states, where it is one
(`ArgumentSpineRegion.entry`): a path's field or spine, or a path's
fields, at a change. -/
def spineRegionOf : Footprints.Region × Footprints.Change → Option Footprints.ArgumentSpineRegion
  | (.path p path k, δ) => some ⟨p, path, some k, δ, false, false⟩
  | (.pathFields p path, δ) => some ⟨p, path, none, δ, false, false⟩
  | (.allFields, δ) => some ⟨0, [], none, δ, true, false⟩
  | (.pathCells p path, δ) => some ⟨p, path, none, δ, false, true⟩
  | _ => none

/-- **The statement whose exits these are**, where there is one: the normal
frame's class bound and spine regions, the fresh result, optional return-alias
transport, optional fresh array region, and a throw within the frame where the
exceptional exit is the normal frame and the frame is no `⊤`. A statement is
exactly such exits (checked: the statement's exits are the exits read); others
are refused. -/
def StatedEffect.ofExits (x : Exits ExitSchema) : Except String StatedEffect :=
  let Φ := x.normal.frame
  let retAlias := x.normal.facts.findSome? fun
    | .same 0 (p + 1) => some p
    | _ => none
  let freshRegion := decide (Parity.FormulaF.operation (.freshRegion 0) ∈ x.normal.ensures)
  let freshObj := decide (Parity.FormulaF.operation (.freshObject 0) ∈ x.normal.ensures)
  let s : StatedEffect := ⟨Φ.classBound, decide (x.exceptional = ⟨Φ, []⟩) && !decide (Φ = Parity.topEffect),
    decide (Parity.FormulaF.operation (.freshSpine 0) ∈ x.normal.ensures), Φ.filterMap spineRegionOf, retAlias, none,
    freshRegion, freshObj, none, false⟩
  if s.exits = x then .ok s
  else .error "a statement states a closed frame with spine regions, a throw within it or none, and a fresh result"

theorem StatedEffect.ofExits_exits {x : Exits ExitSchema} {s : StatedEffect} (h : StatedEffect.ofExits x = .ok s) :
    s.exits = x := by
  unfold StatedEffect.ofExits at h
  dsimp only at h
  split at h
  · cases h; assumption
  · cases h

/-- The closed bound a statement gives its unit's claim: its closed footprint
without spine regions or closed `EffectSpec`, `top` with them. -/
def StatedEffect.footprint (s : StatedEffect) : Footprints.Closed :=
  if s.regions.isEmpty && s.spec.isNone && s.poly.isNone then s.closed else .top

/-- **A claim's exits**: a closed frame on a normal return (with any proposed
fresh-spine, return-alias, and fresh-region postconditions), and on a throw the
same frame where `onThrow`, `⊤` otherwise (`Exits.ofClosed`). -/
def classExits (c : Footprints.Closed) (onThrow : Bool) (retAlias : Option Nat := none)
    (fresh : Bool := false) (freshRegion : Bool := false) (freshObj : Bool := false) : Exits ExitSchema :=
  let x := Exits.ofClosed c onThrow
  let ens := (if fresh then [.operation (.freshSpine 0)] else []) ++
    (match retAlias with
     | some p => [.operation (.fact .after 0 (.same 0 (p + 1)))]
     | none => []) ++
    (if freshRegion then [.operation (.freshRegion 0)] else []) ++
    (if freshObj then [.operation (.freshObject 0)] else [])
  if ens.isEmpty then x else { x with normal := { x.normal with ensures := ens } }

/-- **The closed frame, throw flag, optional return-alias, fresh flag,
fresh-region flag, and fresh-object flag of a claim's exits**, where they are
such exits (checked: `classExits` of the result is the exits read); a throw flag
at the frame `⊤`, which states no exit of its own, reads as unset. -/
def classOfExits (x : Exits ExitSchema) : Except String (Footprints.Closed × Bool × Option Nat × Bool × Bool × Bool) :=
  let c := x.normal.frame.classBound
  let retAlias := x.normal.facts.findSome? fun
    | .same 0 (p + 1) => some p
    | _ => none
  let fresh := decide (Parity.FormulaF.operation (.freshSpine 0) ∈ x.normal.ensures)
  let freshRegion := decide (Parity.FormulaF.operation (.freshRegion 0) ∈ x.normal.ensures)
  let freshObj := decide (Parity.FormulaF.operation (.freshObject 0) ∈ x.normal.ensures)
  let t := decide (x.exceptional = ⟨x.normal.frame, []⟩) && !decide (c = .top)
  if classExits c t retAlias fresh freshRegion freshObj = x then .ok (c, t, retAlias, fresh, freshRegion, freshObj)
  else .error "a claim states a closed frame, and a throw within it or none"

theorem classOfExits_sound {x : Exits ExitSchema} {c : Footprints.Closed} {t : Bool} {ra : Option Nat}
    {fr frReg frObj : Bool} (h : classOfExits x = .ok (c, t, ra, fr, frReg, frObj)) :
    classExits c t ra fr frReg frObj = x := by
  unfold classOfExits at h
  dsimp only at h
  split at h
  · cases h; assumption
  · cases h

/-- Shift an `EffectSpec`'s positions past the receiver (position `0` refused;
every parameter position `p + 1` becomes `p`). -/
def effectSpecPastReceiver (spec : CallEffects.EffectSpec) : Option CallEffects.EffectSpec :=
  (spec.entries.mapM fun (e : CallEffects.EffectRegion × Footprints.Change) =>
    (e.1.renameM fun p => if p = 0 then none else some (p - 1)).map (·, e.2)).map fun es =>
    { entries := es, dflt := spec.dflt }

private theorem effectRegion_mem_of_eq {r : CallEffects.EffectRegion} {wp : CallEffects.WorldPreds} {n : Nat} {ρ₁ ρ₂ : Env} {h : Heap} {l : Nat}
    (hb : r.belowRow n = true) (heq : ∀ x ≤ n, ρ₁ x = ρ₂ x) :
    r.mem wp ρ₁ h l = r.mem wp ρ₂ h l := by
  cases r with
  | base br =>
    cases br with
    | cls _ | all | allFields => rfl
    | field x _ | fields x | cells x | viewBuffer x _ | path x _ _ | pathFields x _ | pathCells x _ | spine x _ | elemSpines x _ =>
      have hx : x ≤ n := by simpa [CallEffects.EffectRegion.belowRow] using hb
      simp [CallEffects.EffectRegion.mem, Footprints.Region.mem, heq x hx]
  | reach x acc =>
    have hx : x ≤ n := by simpa [CallEffects.EffectRegion.belowRow] using hb
    simp [CallEffects.EffectRegion.mem, CallEffects.reachMem, heq x hx]
  | modState | fields => rfl

theorem effectSpec_holds_of_env {spec : CallEffects.EffectSpec} {wp : CallEffects.WorldPreds} {n : Nat} {ρ₁ ρ₂ : Env} {h₀ h : Heap}
    (hb : spec.belowRow n = true) (heq : ∀ x ≤ n, ρ₁ x = ρ₂ x)
    (hh : spec.Holds wp ρ₁ h₀ h) : spec.Holds wp ρ₂ h₀ h := by
  refine ⟨hh.1, fun l v hv => ?_⟩
  obtain ⟨v', hv', hch⟩ := hh.2 l v hv
  refine ⟨v', hv', ?_⟩
  have hcov : spec.cov wp ρ₁ h₀ l = spec.cov wp ρ₂ h₀ l := by
    simp only [CallEffects.EffectSpec.cov]
    congr 1
    exact List.filter_congr fun e he =>
      effectRegion_mem_of_eq (List.all_eq_true.mp hb e he) heq
  simpa [CallEffects.EffectSpec.bnd, hcov] using hch

private theorem list_mapM_filter_cov {wp : CallEffects.WorldPreds} {sub : Nat → Option Nat} {ρ₁ ρ₂ : Env}
    (hsub : ∀ x y, sub x = some y → ρ₂ y = ρ₁ x) (h : Heap) (l : Nat) :
    ∀ {es es' : List (CallEffects.EffectRegion × Footprints.Change)},
      es.mapM (fun (e : CallEffects.EffectRegion × Footprints.Change) => (e.1.renameM sub).map (·, e.2)) = some es' →
      (es'.filter fun e => e.1.mem wp ρ₂ h l).map Prod.snd =
      (es.filter fun e => e.1.mem wp ρ₁ h l).map Prod.snd
  | [], _, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm; rfl
  | (r, c) :: rest, es', hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hm
    obtain ⟨⟨r', c'⟩, ⟨r'', hr, heq⟩, rest', hrest, rfl⟩ := hm
    cases heq
    have ih := list_mapM_filter_cov (wp := wp) hsub h l hrest
    have hmem : r'.mem wp ρ₂ h l = r.mem wp ρ₁ h l := CallEffects.EffectRegion.renameM_mem hsub hr h l
    simp only [List.filter_cons]
    rw [hmem]
    cases r.mem wp ρ₁ h l <;> simpa using ih

theorem effectSpec_holds_pastReceiver {spec spec' : CallEffects.EffectSpec} {wp : CallEffects.WorldPreds} {ρ₁ ρ₂ : Env} {h₀ h : Heap}
    (hp : effectSpecPastReceiver spec = some spec') (heq : ∀ x, ρ₂ x = ρ₁ (x + 1))
    (hh : spec'.Holds wp ρ₂ h₀ h) : spec.Holds wp ρ₁ h₀ h := by
  simp only [effectSpecPastReceiver, Option.map_eq_some_iff] at hp
  obtain ⟨es', hes', rfl⟩ := hp
  have hsub : ∀ x y, (if x = 0 then none else some (x - 1)) = some y → ρ₂ y = ρ₁ x := by
    intro x y hxy
    split at hxy
    · cases hxy
    · rename_i hx
      cases hxy
      have : x - 1 + 1 = x := by omega
      rw [heq (x - 1), this]
  refine ⟨hh.1, fun l v hv => ?_⟩
  obtain ⟨v', hv', hch⟩ := hh.2 l v hv
  have hcov : ({ entries := es', dflt := spec.dflt } : CallEffects.EffectSpec).cov wp ρ₂ h₀ l =
      spec.cov wp ρ₁ h₀ l := list_mapM_filter_cov hsub h₀ l hes'
  refine ⟨v', hv', ?_⟩
  simpa [CallEffects.EffectSpec.bnd, hcov] using hch

end Verification.EffectJson
