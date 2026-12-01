module

public import Verification.Programs.ControlFlow
public import Std.Data.HashMap

@[expose] public section

/-! Bounded, untrusted evidence search. Supplied point claims are immutable.
Search fuel and the finite type vocabulary affect success, never acceptance.
The final consumer checks the actual program and exact supplied claims again. -/
namespace Verification.CertificateProducer
open ProgramTyping PositiveGraphs PositiveNormalization PositiveRules
open ProgramCertificates PointClaims ControlFlow
open CallEffects (Arrow RestArrow Contract Effect)
open PositiveCertificates (InstanceImageCheck finiteInstanceImages)

/-- Nanoseconds this process spent in the forward pass (`produceRawUsing`),
read by `--verify-units` to print its phase times. A measurement only. -/
initialize forwardNanos : IO.Ref Nat ← IO.mkRef 0

private unsafe def timedImpl {α : Type} (r : IO.Ref Nat) (f : Unit → α) : α :=
  match unsafeIO (do
      let t0 ← IO.monoNanosNow
      let a ← IO.lazyPure f
      let t1 ← IO.monoNanosNow
      r.modify (· + (t1 - t0))
      pure a) with
  | .ok a => a
  | .error _ => f ()

/-- `f ()`, its time added to `r`. -/
@[implemented_by timedImpl] def timed {α : Type} (_r : IO.Ref Nat) (f : Unit → α) : α := f ()

/-- How many types search gathers by following a graph's rows: an equation
graph's rows reach infinitely many (a recursive family, each member naming
larger ones), of which a proof relates only those near its pair. Search
only; acceptance reads no such bound. -/
def searchLimit : Nat := 120

/-- The types the rows of `S` reach, breadth first: every one when they are
fewer than `searchLimit`, as `readsFrom` gives them, else the nearest. -/
@[nospecialize] def searchReads [DecidableEq ι] (G : NormalGraph ι) (S : List ι) : List ι := Id.run do
  let mut seen := S.eraseDups
  let mut frontier := seen
  for _ in [0:searchLimit] do
    if frontier.isEmpty || seen.length ≥ searchLimit then break
    let fresh := (frontier.flatMap (reads G)).foldl (fun acc l =>
      if seen.contains l || acc.contains l then acc else l :: acc) []
    seen := seen ++ fresh.reverse
    frontier := fresh.reverse
  return seen

/-- `freeMapOf`'s iteration, each row's free rows read from a hash map of
the previous map (its first entry for a row, as `fv` reads it) rather than
by a scan of the list. -/
@[nospecialize] def freeMapHashed [DecidableEq ι] [Hashable ι] (G : NormalGraph ι) (D : List ι) :
    Nat → FreeMap ι → FreeMap ι
  | 0, V => V
  | fuel + 1, V =>
    let H : Std.HashMap ι (List ι) := V.foldr (fun (k, v) m => m.insert k v) {}
    let f := fun (i : ι) => H.getD i []
    let step (i : ι) : List ι :=
      let bound := match G.schemes i with
        | some s => s.binders
        | none => []
      ((if G.params i then [i] else []) ++
        (PositiveRules.meetParts G i).flatMap (fun q => if G.params q then [q] else f q) ++ f i ++
        (PositiveRules.reads G i).flatMap fun l => (f l).filter (fun p => !bound.contains p)).eraseDups
    let V' := D.map fun i => (i, step i)
    if D.all (fun i => (step i).length == (f i).length) then V' else freeMapHashed G D fuel V'

/-- A free map over `D`, iterated to its fixed point: `freeMapOf`'s, its
lookups hashed (`freeMapHashed`). Untrusted: the instance's checks read
it. -/
@[nospecialize] def searchFree [DecidableEq ι] [Hashable ι] (G : NormalGraph ι) (D : List ι) : FreeMap ι :=
  freeMapHashed G D (D.length + 1) []

/-- What a label representation proposes for an instance of a scheme row at
given arrows: the binders' instances, and a table of the images of the
scheme's signatures' operands under them, each computed from the
representation's own syntax (an equation label's structural substitution,
RECURSIVE-EQUATIONS §4.3). Untrusted: the image check decides
(`InstanceImageCheck`). A representation with nothing to propose, a finite
table, gives none. -/
class Instantiates (ι : Type) where
  propose : SchemeRow ι → PositiveRules.Ops ι → List (RestArrow (List ι)) →
    Option (List (List ι) × InstTable ι)

structure PointClaim (ι : Type) where
  context : List (Ty ι)
  type : Ty ι
  deriving DecidableEq, Repr

@[nospecialize] def signature (c : NodeEvidence ι) : PointClaim ι := ⟨entry c, result c⟩

/-- Claims are part of the request, not facts the producer may replace. -/
@[nospecialize] def acceptResult [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (R : ControlFlow.Goal ι) (P : Program)
    (claims : List (PointClaim ι)) (C : ControlFlow.Certificate ι) (start : Nat)
    (inputs : List (Ty ι) := []) (codes : CodeEntry ι → Bool := fun _ => false)
    (checker : HeapExpressionRules.Checker G images := HeapExpressionRules.Checker.ordinary G images)
    (sums : List (ReadSummary ι) := []) (entrySeparation : HeapSeparation.Separation := {})
    (entryIndices : List HeapKnowledge.IndexAtom := []) : CheckResult ι Unit :=
  (CheckResult.ofBool (decide (C.map signature = claims))).bind fun _ =>
  checkEntryResult (checker := checker) (sums := sums) (entrySeparation := entrySeparation)
    (entryIndices := entryIndices) G images R P C start inputs codes

/-- Known rows with the instances proving them. -/
abbrev KnownInstances (ι : Type) :=
  List (List ι × PositiveRules.Ops ι × List (RestArrow (List ι)) ×
    PositiveCertificates.Instance ι)

/-- The table built while matching, and the instances found for the
instantiated binders. -/
structure InstState (ι : Type) where
  table : InstTable ι := []
  found : Ctx ι := []
  /-- Meet rows of binders not yet found, matched against a clause row: the
  meet's parameters, its clauses and the row. A binder's instance is a type
  whose meet with the other parameters' instances and the clauses that row
  holds. -/
  meets : List (List ι × List (Clause (List ι)) × ι) := []

/-- Match the scheme-side type `S` against the graph's type `T` under context
`κ`, adding table entries: a parameter row to its context image, a top binder
to `T` (recorded as its instance), a row free of the context to itself, a
clause row to a clause row matched operand by operand, a meet row to the meet
row or clause row its binder's image makes it, and a scheme row to a
scheme row, its binders standing for the other's. Untrusted:
`compareInstancesState` validates the candidate's images and bounds. -/
@[nospecialize] def matchRow [DecidableEq ι] [Instantiates ι] (G : NormalGraph ι) (bs : List ι) (V : FreeMap ι) :
    Nat → InstState ι → Ctx ι → List ι → List ι → Option (InstState ι)
  | 0, _, _, _, _ => none
  | fuel + 1, st, κ, S, T =>
    let add (st : InstState ι) (p : ι) (T : List ι) : InstState ι :=
      { st with table := (p, κ, T) :: st.table }
    let pairs (st : InstState ι) (κ : Ctx ι) (xs ys : List (List ι)) : Option (InstState ι) :=
      if xs.length = ys.length then
        (xs.zip ys).foldlM (fun st xy => matchRow G bs V fuel st κ xy.1 xy.2) st
      else none
    -- Instantiation replaces operands, not effects, density, field keys or
    -- other clause structure. Check that structure before selecting an
    -- overload: matching operands alone can choose a wrong first candidate
    -- and hide a valid later signature from the independent checker.
    let clauses (st : InstState ι) (κ : Ctx ι)
        (a b : Clause (List ι)) : Option (InstState ι) :=
      if a.map (fun _ => ()) == b.map (fun _ => ()) then
        pairs st κ a.operands b.operands
      else none
    match S with
    | [p] =>
      match entryImg st.table κ p with
      | some U => if U = T then some st else none
      | none =>
        if G.params p then
          match κ.lookup p with
          | some U => if U = T then some (add st p T) else none
          | none =>
            if bs.contains p then
              match st.found.lookup p with
              | some U => if U = T then some st else none
              | none => some { st with found := (p, T) :: st.found }
            else if T = [p] then some (add st p T) else none
        else if T = [p] && fixedBy G κ V p then some (add st p T)
        else match G.schemes p, T with
          | some s, [j] =>
            match G.schemes j with
            | some s2 =>
              if s2.binders.length = s.binders.length ∧
                  s2.signatures.length = s.signatures.length ∧
                  s2.variadic.length = s.variadic.length ∧
                  s2.bounds.length = s.bounds.length then
                let κ' := enter V p κ s.binders s2.binders
                -- Bounds are read outside the binders, so under `κ`.
                ((s.bounds.zip s2.bounds).foldlM (fun st pq =>
                  matchRow G bs V fuel st κ pq.1.2 pq.2.2) (add st p [j])).bind fun st =>
                ((s.signatures.zip s2.signatures).foldlM (fun st pq =>
                  if pq.1.effect != pq.2.effect then none else pairs st κ' pq.1.operands pq.2.operands)
                  st).bind fun st =>
                (s.variadic.zip s2.variadic).foldlM (fun st pq =>
                  if pq.1.effect != pq.2.effect then none else pairs st κ' pq.1.operands pq.2.operands) st
              else none
            | none => none
          | none, [j] =>
            match G.meets p with
            | some (q, cs) =>
              -- A meet row: its parameters' images decide its own. Before
              -- every binder's instance is found, nothing is matched.
              let qs := q :: G.meetParams p
              let ops := cs.flatMap Clause.operands
              let fixed (st : InstState ι) : Option (InstState ι) :=
                ops.foldlM (fun st S => matchRow G bs V fuel st κ S S) st
              let image (q : ι) := (κ.lookup q).orElse fun _ => if bs.contains q then none else some [q]
              match qs.mapM image, G.meets j with
              | none, _ => some { st with meets := (qs, cs, j) :: st.meets }
              | some Us, some (r, ds) =>
                let rs := r :: G.meetParams j
                if Us.all (fun U => rs.any (U == [·])) ∧ rs.all (fun r => Us.contains [r]) ∧
                    ds.length = cs.length then
                  (cs.zip ds).foldlM (fun st cd => clauses st κ cd.1 cd.2)
                    (add st p [j])
                else if Us.contains [j] then fixed (add st p [j]) else none
              | some _, none => fixed (add st p [j])
            | none =>
              if (G p).length = (G j).length then
                ((G p).zip (G j)).foldlM (fun st cd => clauses st κ cd.1 cd.2)
                  (add st p [j])
              else none
          | _, _ => none
    | _ =>
      let positional := if S.length = T.length then
          (S.zip T).foldlM (fun st xy => matchRow G bs V fuel st κ [xy.1] [xy.2]) st
        else none
      -- A union is a set of labels: its fixed labels match themselves in `T`,
      -- and its one other label takes the rest (`undefined | T` against
      -- `boolean | undefined`).
      let fixed := S.filter fun p => T.contains p && !G.params p &&
        fixedBy G κ V p
      let bySet := match S.filter (!fixed.contains ·) with
        | [p] => matchRow G bs V fuel (fixed.foldl (fun st q => add st q [q]) st) κ [p]
            (T.filter (!fixed.contains ·))
        | _ => none
      -- A union of binders and fixed rows (`T | U`): its image is theirs
      -- together. Before the binders' instances are found, nothing is matched.
      let byParts : Option (InstState ι) := do
        let (st, img, deferred) ← S.foldlM (fun (acc : InstState ι × List ι × Bool) l =>
          let (st, img, deferred) := acc
          if G.params l then
            match κ.lookup l with
            | some U => some (add st l U, img ++ U, deferred)
            | none =>
              if bs.contains l then
                match st.found.lookup l with
                | some U => some (st, img ++ U, deferred)
                | none => some (st, img, true)
              else some (add st l [l], img ++ [l], deferred)
          else if fixedBy G κ V l then some (add st l [l], img ++ [l], deferred)
          else none) (st, [], false)
        if deferred || (img.all (· ∈ T) && T.all (· ∈ img)) then some st else none
      positional.orElse fun _ => bySet.orElse fun _ => byParts

@[nospecialize] def matchSig [DecidableEq ι] [Instantiates ι] (G : NormalGraph ι) (bs : List ι) (V : FreeMap ι) (fuel : Nat)
    (st : InstState ι) (κ : Ctx ι) (p q : Arrow (List ι)) :
    Option (InstState ι) := do
  if !p.effect.covers q.effect || p.arguments.length != q.arguments.length then none
  -- A scheme receiver admitting every value admits the target's
  -- (`receiverUniverse`): it is not matched.
  let pairs := if receiverUniverse G p.receiver q.receiver then (p.result :: p.arguments).zip (q.result :: q.arguments)
    else (p.receiver :: p.result :: p.arguments).zip (q.receiver :: q.result :: q.arguments)
  pairs.foldlM (fun st xy => matchRow G bs V fuel st κ xy.1 xy.2) st

@[nospecialize] def matchRest [DecidableEq ι] [Instantiates ι] (G : NormalGraph ι) (bs : List ι) (V : FreeMap ι) (fuel : Nat)
    (st : InstState ι) (κ : Ctx ι) (p q : RestArrow (List ι)) :
    Option (InstState ι) := do
  if !p.effect.covers q.effect || p.arguments.1.length != q.arguments.1.length then none
  let pairs := if receiverUniverse G p.receiver q.receiver then (p.arguments.2 :: p.result :: p.arguments.1).zip (q.arguments.2 :: q.result :: q.arguments.1)
    else (p.receiver :: p.arguments.2 :: p.result :: p.arguments.1).zip (q.receiver :: q.arguments.2 :: q.result :: q.arguments.1)
  pairs.foldlM (fun st xy => matchRow G bs V fuel st κ xy.1 xy.2) st

/-- Propose a substitution by matching the rows read by a scheme and its target. -/
@[nospecialize] def matchedInstance [DecidableEq ι] [Hashable ι] [Instantiates ι]
    (G : NormalGraph ι) (fuel : Nat) (s : SchemeRow ι)
    (L : PositiveRules.Ops ι) (M : List (RestArrow (List ι))) : Option (PositiveCertificates.Instance ι) := do
  -- A target signature no scheme signature matches by effect and arity is
  -- matched by none (`matchSig`, `matchRest`): the rows are not read.
  if !(L.all fun q => s.signatures.any fun p => p.effect.covers q.effect && p.arguments.length == q.arguments.length) ||
      !(M.all fun q => s.variadic.any fun p =>
        p.effect.covers q.effect && p.arguments.1.length == q.arguments.1.length) then none
  let roots := (s.signatures.flatMap Arrow.operands ++ s.variadic.flatMap RestArrow.operands ++
    L.flatMap Arrow.operands ++ M.flatMap RestArrow.operands).flatten
  let D := searchReads G roots
  let V := searchFree G D
  -- Each target signature matched against one of the scheme's, fixed
  -- against fixed and variadic against variadic.
  let each (κ : Ctx ι) (st : InstState ι) : Option (InstState ι) := do
    let st ← L.foldlM (fun st q =>
      s.signatures.findSome? fun p => matchSig G s.binders V fuel st κ p q) st
    M.foldlM (fun st q =>
      s.variadic.findSome? fun p => matchRest G s.binders V fuel st κ p q) st
  let first ← each [] {}
  -- A binder read only through meet rows: an instance whose meet with the
  -- other parameters' instances and the row's clauses is the target row.
  -- The target itself is a candidate even when it is opaque; image equality
  -- and bound validation decide whether that proposal establishes inclusion.
  let targetOps := (L.flatMap Arrow.operands ++ M.flatMap RestArrow.operands).eraseDups
  let throughMeet (found : Ctx ι) (b : ι) : Option (Ty ι) := first.meets.findSome? fun (qs, cs, j) =>
    if !qs.contains b then none else ([j] :: targetOps).find? fun U =>
      match qs.mapM (fun q => if q == b then some U else
          (found.lookup q).orElse fun _ => if s.binders.contains q then none else some [q]) with
      | some Us =>
        let Ls := Us.map (PositiveRules.clausesOf G) ++ [cs]
        U == [j] || (Us.all G.plainTy &&
          (PositiveRules.sameClauses (G j) (PositiveRules.meetMany Ls) ||
            PositiveRules.sameClauses (G j) (PositiveRules.meetMany Ls.reverse)))
      | none => false
  let mut found := first.found
  for _ in [:s.binders.length] do
    for b in s.binders do
      if (found.lookup b).isNone then
        if let some U := throughMeet found b then found := (b, U) :: found
  let θs := s.binders.map fun b => (found.lookup b).getD [b]
  let κ₀ := s.binders.zip θs
  -- An instance found through a meet row is named by no target row: the
  -- table's domain holds it too.
  let (D, V) := if first.meets.isEmpty then (D, V) else
    let D := searchReads G (roots ++ θs.flatten)
    (D, searchFree G D)
  let each (κ : Ctx ι) (st : InstState ι) : Option (InstState ι) := do
    let st ← L.foldlM (fun st q =>
      s.signatures.findSome? fun p => matchSig G s.binders V fuel st κ p q) st
    M.foldlM (fun st q =>
      s.variadic.findSome? fun p => matchRest G s.binders V fuel st κ p q) st
  let final ← each κ₀ {}
  some ⟨final.table, θs, D, V⟩

/-- The instance unification proposes: of the whole signatures, or, where that
fails (a result the target spells otherwise, `Pair<[number, string]>` for
`Pair<[T, U]>`), of the signatures without their results, the instance's own
signatures, by the renaming's substitution, then matched. Images are the
substitution: the instance rule compares each target signature with an image
by inclusion, so no image is respelled. -/
@[nospecialize] def unifiedInstance [DecidableEq ι] [Hashable ι] [Instantiates ι]
    (G : NormalGraph ι) (sub : Option (Renaming G)) (s : SchemeRow ι)
    (L : PositiveRules.Ops ι) (M : List (RestArrow (List ι))) : Option (PositiveCertificates.Instance ι) :=
  let exact : Option (PositiveRules.Ops ι) := do
    let r ← sub
    let noResult (a : Arrow (List ι)) : Arrow (List ι) := { a with result := [] }
    let (θs, _) ← Instantiates.propose { s with signatures := s.signatures.map noResult }
      (L.map noResult) []
    some (s.signatures.map (Arrow.map (r.substitute (s.binders.zip θs))))
  let proposal := (Instantiates.propose s L M).orElse fun _ => do
    let L' ← exact
    let (θs, table) ← Instantiates.propose s L' M
    some (θs, table)
  proposal.map fun (θs, table) => ⟨table, θs, [], []⟩

/-- Untrusted instance alternatives: the unified instance, then the row-matched
one. Only the common comparison operation validates these choices. -/
@[nospecialize] def instanceCandidates [DecidableEq ι] [Hashable ι] [Instantiates ι]
    (G : NormalGraph ι) (sub : Option (Renaming G)) (fuel : Nat) (s : SchemeRow ι)
    (L : PositiveRules.Ops ι) (M : List (RestArrow (List ι))) : List (PositiveCertificates.Instance ι) :=
  (unifiedInstance G sub s L M).toList ++ (matchedInstance G fuel s L M).toList

/-- `instanceCandidates` as proposals: the row-matched instance is computed
only when the engine reaches it, after the unified one is refuted. -/
@[nospecialize] def instanceProposals [DecidableEq ι] [Hashable ι] [Instantiates ι]
    (G : NormalGraph ι) (sub : Option (Renaming G)) (fuel : Nat) (s : SchemeRow ι)
    (L : PositiveRules.Ops ι) (M : List (RestArrow (List ι))) : PositiveCertificates.Proposals ι :=
  ((unifiedInstance G sub s L M).toList.map fun c => Thunk.pure (some c)) ++
    [Thunk.mk fun _ => matchedInstance G fuel s L M]

/-- How deep instance matching follows a type's rows: search only. -/
def instanceFuel : Nat := 64

/-- A scheme row below an arrow type. -/
@[nospecialize] def instantiationUsing [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (fuel : Nat) (A B : Ty ι) :
    PositiveCertificates.Proposals ι :=
  match A, PositiveCertificates.instanceTarget G B with
  | [i], some (L, M, _) =>
    match G.schemes i with
    | some s => instanceProposals G images.sub fuel s L M
    | none => []
  | [i], none =>
    match G.schemes i, expand G B with
    | some s, [.ctors L M _ _ _] =>
      if s.construct then
        instanceProposals G images.sub fuel s (L.map (·.withReceiver (s.signatures.head?.map (·.receiver) |>.getD [])))
          (M.map (·.withReceiver (s.variadic.head?.map (·.receiver) |>.getD [])))
      else []
    | _, _ => []
  | _, _ => []

/-- Instances of prototype members a table's rows ask for: for a row whose
source's prototype chain holds, under a target method's key, a scheme row,
instances whose signatures are the method's with either host as receiver. -/
@[nospecialize] def rowInstances [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (fuel : Nat) (table : Table ι) : KnownInstances ι :=
  (table.flatMap fun (A, B) =>
    let methods := (expand G B).flatMap fun c => match c with
      | .refs _ _ _ _ ns _ _ | .dict _ _ _ _ _ ns _ _ _ => ns
      | _ => []
    (expand G A).flatMap fun c => match c with
      | .refs a bs vs _ _ _ _ =>
        match (Stored.views (a :: bs).flatten ++ vs).lookup CallArguments.protoField with
        | some P => (PositiveCertificates.protoChain G PositiveRules.protoChainDepth P).flatMap fun P => methods.flatMap fun q =>
            match PositiveRules.viewOf G P q.key with
            | some [i] => match G.schemes i with
              | some s =>
                -- The target host can expose the declaration application
                -- needed to infer a receiver-dependent scheme instance.
                -- Coverage still checks the source against that receiver.
                let hosts := [A, B].eraseDups.flatMap fun receiver =>
                  let L := q.calls.map (·.withReceiver receiver)
                  let M := q.rests.map (·.withReceiver receiver)
                  (instanceCandidates G images.sub fuel s L M).map fun c => ([i], L, M, c)
                -- Arguments and results can determine an inherited method's
                -- instance even when its receiver is a proper base type.
                -- Infer without the receiver, then check the full signatures.
                let inferred := match images.sub with
                  | none => []
                  | some r =>
                    let shape := { s with
                      signatures := s.signatures.map (·.withReceiver [])
                      variadic := s.variadic.map (·.withReceiver []) }
                    (instanceCandidates G images.sub fuel shape
                      (q.calls.map (·.withReceiver [])) (q.rests.map (·.withReceiver []))).flatMap fun c =>
                      let subst := r.substitute (s.binders.zip c.instances)
                      let L := s.signatures.map (Arrow.map subst)
                      let M := s.variadic.map (RestArrow.map subst)
                      (instanceCandidates G images.sub fuel s L M).map fun c => ([i], L, M, c)
                hosts ++ inferred
              | none => []
            | _ => []
        | none => []
      | _ => [])

/-- The common subtype operation with candidate instances found by matching. -/
@[nospecialize] def comparisonUsing [DecidableEq ι] [Hashable ι] [Instantiates ι]
    (G : NormalGraph ι) (images : InstanceImageCheck G) (A B : Ty ι) :
    PositiveCertificates.ComparisonResult (PositiveCertificates.SubtypeChoices ι) :=
  PositiveCertificates.compareUsing G images A B
    (instantiationUsing G images instanceFuel)
    (rowInstances G images instanceFuel)

theorem comparisonUsing_sound [DecidableEq ι] [Hashable ι] [Instantiates ι]
    {G : NormalGraph ι} {images : InstanceImageCheck G} {A B}
    (h : (comparisonUsing G images A B).accepted = true) :
    ∀ η, FamLe (mixedMeaning G η A) (mixedMeaning G η B) :=
  PositiveCertificates.compareUsing_sound h

/-- Instantiation choices, or the typed reason subtype search is unfinished. -/
@[nospecialize] def subtypeSearch [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (A B : Ty ι) : CheckResult ι (PositiveCertificates.SubtypeChoices ι) :=
  -- Search's comparisons skip the rerun without selection; checks keep it.
  CheckResult.fromComparison images.budget.rounds A B (comparisonUsing G images.searching A B)

theorem subtypeSearch_sound [DecidableEq ι] [Hashable ι] [Instantiates ι] {G : NormalGraph ι}
    {images : InstanceImageCheck G} {A B : Ty ι} (h : (subtypeSearch G images A B).accepted = true) :
    ∀ η, FamLe (mixedMeaning G η A) (mixedMeaning G η B) :=
  comparisonUsing_sound (by rwa [subtypeSearch, CheckResult.accepted_fromComparison] at h)

/-! ### Search with answered requests

The subtype requests one search context answered, by source and target. A
context is one graph, one image check and the label type's class
dictionaries: the caller that holds them creates the answers and passes them
only to searches in that context, so a stored answer is `subtypeSearch`'s
for the same arguments. A search step returns its result and the answers it
grew; a failed step keeps the answers its attempts found. -/

deriving instance Hashable for Tag

/-- Answered subtype requests, each `subtypeSearch`'s whole result, an
exhaustion included; and the read summaries search proposed in one request's
scope, each checked once when added, with the answer per receiver, key and
result (`summaryUsing`). -/
structure Answered {ι : Type} [BEq ι] [Hashable ι] (G : NormalGraph ι) where
  subtypes : Std.HashMap (Ty ι × Ty ι) (CheckResult ι (PositiveCertificates.SubtypeChoices ι)) := {}
  summaries : Array (ReadSummary ι) := #[]
  summaryAnswers : Std.HashMap (Ty ι × PropKey × Ty ι) (CheckResult ι Nat) := {}
  /-- Member-test slices of an object's field (`PromiseCalls.memberFieldSlice`),
  by the object's type, the field, the tags, the answer and the candidates:
  a pure function of these, so an entry is its value. -/
  fieldSlices : Std.HashMap (Ty ι × PropKey × List Tag × Bool × Ty ι) (Ty ι) := {}
  fieldSlices_ok : ∀ [DecidableEq ι] k r, fieldSlices.get? k = some r →
      r = PromiseCalls.memberFieldSlice G k.1 k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2 := by
    intro _ _ _ h
    simp at h
  /-- The passes of the candidate search (`produceRawUsing`) over every graph
  searched, the most over one graph, and the candidates it left out: an
  account of the search, read by no check. -/
  candidatePasses : Nat := 0
  candidatePassesMax : Nat := 0
  candidatesLeftOut : Nat := 0
  /-- The inclusions the answered requests established, each proved. -/
  proved : Std.HashSet (Ty ι × Ty ι) := {}
  proved_sound : ∀ S T, proved.contains (S, T) = true →
      ∀ η, FamLe (mixedMeaning G η S) (mixedMeaning G η T) := by
    intro _ _ h
    simp at h

/-- The proved inclusions as the image check reads them: the producer's own
checks answer an established comparison without deciding it again. -/
@[nospecialize] def Answered.images [DecidableEq ι] [Hashable ι] {G : NormalGraph ι} (s : Answered G)
    (images : InstanceImageCheck G) : InstanceImageCheck G :=
  { images with
    known := fun S T => images.known S T || s.proved.contains (S, T)
    known_sound := fun S T h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact images.known_sound S T h
      · exact s.proved_sound S T h }

theorem Answered.images_knownExt [DecidableEq ι] [Hashable ι] {G : NormalGraph ι} (s : Answered G)
    (images : InstanceImageCheck G) : PositiveCertificates.KnownExt images (s.images images) :=
  ⟨rfl, fun S T h => by simp [Answered.images, h]⟩

/-- The cached `memberFieldSlice` entries of `s`, proved equal to
`PromiseCalls.memberFieldSlice G`. -/
@[nospecialize] def Answered.slices [DecidableEq ι] [Hashable ι] {G : NormalGraph ι} (s : Answered G) :
    PromiseCalls.FieldSlices G where
  slice A f ts q candidates := (s.fieldSlices.get? (A, f, ts, q, candidates)).getD
    (PromiseCalls.memberFieldSlice G A f ts q candidates)
  slice_eq := by
    funext A f ts q candidates
    cases h : s.fieldSlices.get? (A, f, ts, q, candidates) with
    | none => rfl
    | some r => exact s.fieldSlices_ok _ _ h

/-- `PromiseCalls.memberFieldSlice`, answered again from the table where its
inputs were asked before. -/
@[nospecialize] def fieldSliceS [inst0 : DecidableEq ι] [Hashable ι] (G : NormalGraph ι) (A : Ty ι) (f : PropKey)
    (ts : List Tag) (q : Bool) (candidates : Ty ι) : StateM (Answered G) (Ty ι) := fun s =>
  let key := (A, f, ts, q, candidates)
  match s.fieldSlices.get? key with
  | some r => (r, s)
  | none =>
    let r := PromiseCalls.memberFieldSlice G A f ts q candidates
    (r, { s with
      fieldSlices := s.fieldSlices.insert key r
      fieldSlices_ok := fun {inst} k' r' hm => by
        obtain rfl : inst = inst0 := Subsingleton.elim _ _
        rw [Std.HashMap.get?_insert] at hm
        split at hm
        · rename_i hk
          obtain rfl : key = k' := beq_iff_eq.mp hk
          exact (Option.some.inj hm).symm
        · exact s.fieldSlices_ok k' r' hm })

/-- An established inclusion recorded with its proof. -/
@[nospecialize] def Answered.prove [DecidableEq ι] [Hashable ι] {G : NormalGraph ι} (s : Answered G)
    (A B : Ty ι) (h : ∀ η, FamLe (mixedMeaning G η A) (mixedMeaning G η B)) : Answered G :=
  { s with
    proved := s.proved.insert (A, B)
    proved_sound := fun S T hm => by
      rw [Std.HashSet.contains_insert] at hm
      rcases Bool.or_eq_true_iff.mp hm with he | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (beq_iff_eq.mp he)
        exact h
      · exact s.proved_sound S T hm }

/-- A search step threading the answered requests: a `CheckResult`
computation whose answers persist across its failed alternatives. -/
def SearchM {ι : Type} [BEq ι] [Hashable ι] (G : NormalGraph ι) (α : Type) : Type :=
  Answered G → CheckResult ι α × Answered G

namespace SearchM
variable {ι : Type} [BEq ι] [Hashable ι] {G : NormalGraph ι}

@[inline] def lift (r : CheckResult ι α) : SearchM G α := fun s => (r, s)

/-- As `CheckResult.bind`, the answers threaded. -/
@[nospecialize] def bind (x : SearchM G α) (f : α → SearchM G β) : SearchM G β := fun s =>
  let (r, s) := x s
  match r.value with
  | none => (⟨none, r.exhaustion⟩, s)
  | some a =>
    let (t, s) := f a s
    (if t.value.isSome then t else { t with exhaustion := r.exhaustion <|> t.exhaustion }, s)

instance : Monad (SearchM G) where
  pure a := lift (pure a)
  bind := bind

/-- As `CheckResult.orElse`, the answers of the failed attempt kept. -/
@[nospecialize] def orElse (x : SearchM G α) (next : Unit → SearchM G α) : SearchM G α := fun s =>
  let (r, s) := x s
  match r.value with
  | some a => (⟨some a, none⟩, s)
  | none =>
    let (t, s) := next () s
    (if t.value.isSome then { t with exhaustion := none }
     else { t with exhaustion := r.exhaustion <|> t.exhaustion }, s)

instance : Alternative (SearchM G) where
  failure := lift failure
  orElse := orElse

instance : MonadLift Option (SearchM G) where
  monadLift o := lift (CheckResult.fromOption o)

instance : MonadLift (CheckResult ι) (SearchM G) where
  monadLift := lift

instance : Coe (CheckResult ι α) (SearchM G α) := ⟨lift⟩

instance : Coe (Option α) (SearchM G α) := ⟨fun o => lift (CheckResult.fromOption o)⟩

/-- As `CheckResult.map`. -/
@[nospecialize] def map (f : α → β) (x : SearchM G α) : SearchM G β := fun s =>
  let (r, s) := x s
  (r.map f, s)

/-- The whole result as a value, the answers kept: for a caller that reads
its exhaustion. -/
@[nospecialize] def result (x : SearchM G α) : SearchM G (CheckResult ι α) := fun s =>
  let (r, s) := x s
  (pure r, s)

/-- `x`'s value where it has one, else `y`, `x`'s exhaustion dropped, as an
`if let some e := x then e else y` over pure results. -/
@[nospecialize] def firstOr (x : SearchM G α) (y : SearchM G α) : SearchM G α := fun s =>
  let (r, s) := x s
  match r.value with
  | some a => (pure a, s)
  | none => y s

/-- A step whose result is read as a value of a state computation. -/
@[inline] def toState (x : SearchM G α) : StateM (Answered G) (CheckResult ι α) := fun s => x s

end SearchM

/-- As `List.findCheck?`, the answers threaded through the candidates.
Tail-recursive over the candidate list so long pools run in constant stack space. -/
@[nospecialize] def _root_.List.findSearch? {ι : Type} [BEq ι] [Hashable ι] {G : NormalGraph ι} (xs : List β)
    (f : β → SearchM G α) : SearchM G α :=
  go none xs
where
  go (exh : Option (Exhaustion ι)) : List β → SearchM G α
    | [] => fun s => (⟨none, exh⟩, s)
    | x :: xs => fun s =>
      let (r, s) := f x s
      match r.value with
      | some a => (⟨some a, none⟩, s)
      | none => go (exh <|> r.exhaustion) xs s

/-- Fast check for `Represents G B c` (`G.plainTy B ∧ expand G B = [c]`),
short-circuiting multi-label unions as soon as two non-empty clauses appear. -/
@[nospecialize] def representsClause [DecidableEq ι] (G : NormalGraph ι) (B : Ty ι) (c : Clause (Ty ι)) : Bool :=
  match B with
  | [] => false
  | [l] => G.plain l && G l == [c]
  | _ => go false B
where
  go (found : Bool) : List ι → Bool
    | [] => found
    | l :: ls =>
      if !G.plain l then false
      else match G l with
        | [] => go found ls
        | [c'] => if found || c' != c then false else go true ls
        | _ => false

/-- Subtype search as the producer asks it: an answered request is answered
again from its first answer, `subtypeSearch`'s for the same graph, image
check, source and target, an acceptance where its inclusion is among the
proved ones (`proved`). Untrusted: the consumer checks every result. -/
@[nospecialize] def subtypeUsing [DecidableEq ι] [Hashable ι] [Instantiates ι]
    (G : NormalGraph ι) (images : InstanceImageCheck G) (A B : Ty ι) :
    SearchM G (PositiveCertificates.SubtypeChoices ι) := fun s =>
  match s.subtypes.get? (A, B) with
  -- A cached acceptance stands where its inclusion is proved
  -- (`proved_sound`), as its one writer below records it.
  | some r => (if r.value.isSome && !s.proved.contains (A, B) then { r with value := none } else r, s)
  | none =>
    let r := subtypeSearch G images A B
    let s := { s with subtypes := s.subtypes.insert (A, B) r }
    (r, if h : r.accepted = true then s.prove A B (subtypeSearch_sound h) else s)

/-- The read summaries of the current request's scope, as its table. -/
@[inline] def currentSummaries [BEq ι] [Hashable ι] {G : NormalGraph ι} : SearchM G (List (ReadSummary ι)) := fun s =>
  (pure s.summaries.toList, s)

/-- An evidence tree checked as the consumer checks it, against the current
table of read summaries. -/
@[nospecialize] def checkTreeS [DecidableEq ι] [Hashable ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (codes : CodeEntry ι → Bool := fun _ => false) : SearchM G Unit := fun s =>
  (checkTreeResult G (s.images images) e codes s.summaries.toList, s)

/-- The index of a read summary for a read of `f` at a receiver of type `C`
at result `B`: each member's view of `f`, compared to `B` where it differs.
A new summary is checked once (`checkReadSummaryResult`) and appended to
the table; the answer, a failure included, is kept per receiver, key and
result. Untrusted: the consumer checks the table and each use. -/
@[nospecialize] def summaryUsing [DecidableEq ι] [Hashable ι] [Instantiates ι]
    (G : NormalGraph ι) (images : InstanceImageCheck G) (C : Ty ι) (f : PropKey) (B : Ty ι) :
    SearchM G Nat := fun s =>
  match s.summaryAnswers.get? (C, f, B) with
  | some r => (r, s)
  | none =>
    let arms : SearchM G (List (SummaryArm ι)) := (members G C).mapM fun a => do
      let [c] := expand G [a] | none
      let some (_, vs) := namedMembers c | none
      let V ← vs.lookup f
      if f == lengthKey && !lengthExcluded G V then none
      if V == B then pure ⟨V, none⟩ else do
        let p ← subtypeUsing G images V B
        pure ⟨V, some p⟩
    let (found, s) := arms s
    let r : CheckResult ι (ReadSummary ι) := found.bind fun arms =>
      let summary : ReadSummary ι := ⟨C, f, B, arms⟩
      (checkReadSummaryResult G images summary).map fun _ => summary
    match r.value with
    | some summary =>
      let index := s.summaries.size
      let table := s.summaries.push summary
      let answered := s.summaryAnswers.insert (C, f, B) (pure index)
      (pure index, { s with summaries := table, summaryAnswers := answered })
    | none =>
      let failed : CheckResult ι Nat := ⟨none, r.exhaustion⟩
      (failed, { s with summaryAnswers := s.summaryAnswers.insert (C, f, B) failed })

/-- Certified covariant field-subtyping pairs witnessing `MergeOkWith` for
merging `R` and `S` (dropping `d`) into `N`. Fast path: returns `[]` with no
subtype searches when `ObjectMerge.MergeOk G d R S N` already holds. -/
@[nospecialize] def mergeSubsUsing [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (d : List PropKey) (R S N : Ty ι) :
    SearchM G (List (Ty ι × Ty ι × PositiveCertificates.SubtypeChoices ι)) := fun s0 =>
  if ObjectMerge.MergeOk G d R S N then (pure [], s0)
  else if !G.plainTy R || !G.plainTy S then (failure, s0)
  else Id.run do
    let cas := expand G R
    let cbs := expand G S
    let crs := expand G N
    if !cas.all ObjectMerge.hostFree || !cbs.all ObjectMerge.hostFree then return (failure, s0)
    let mut s := s0
    let mut subs : List (Ty ι × Ty ι × PositiveCertificates.SubtypeChoices ι) := []
    let mut exh : Option (Exhaustion ι) := none
    for ca in cas do
      for cb in cbs do
        let pairs := subs.map fun e => (e.1, e.2.1)
        if crs.any (ObjectMerge.MergeClauseWith (ObjectMerge.subIn pairs) G d ca cb ·) then
          continue
        let mut matched := false
        for cr in crs do
          let cands := (ObjectMerge.mergeClauseSubPairs G ca cb cr).filter fun p =>
            !ObjectMerge.subIn pairs p.1 p.2
          if !ObjectMerge.MergeClauseWith (ObjectMerge.subIn (pairs ++ cands)) G d ca cb cr then
            continue
          let mut found : List (Ty ι × Ty ι × PositiveCertificates.SubtypeChoices ι) := []
          for (X, Y) in cands do
            let (r, s') := subtypeUsing G images X Y s
            s := s'
            exh := exh <|> r.exhaustion
            if let some p := r.value then
              found := found ++ [(X, Y, p)]
          let allPairs := pairs ++ found.map fun e => (e.1, e.2.1)
          if ObjectMerge.MergeClauseWith (ObjectMerge.subIn allPairs) G d ca cb cr then
            subs := subs ++ found
            matched := true
            break
        if !matched then return (⟨none, exh⟩, s)
    if ObjectMerge.MergeOkWith (ObjectMerge.subIn (subs.map fun e => (e.1, e.2.1))) G d R S N then
      return (pure subs, s)
    else
      return (⟨none, exh⟩, s)

/-- Proofs that the member of key `k` on `O` covers each signature of `F`:
for each fixed one, a member signature of as many parameters, each claimed
parameter within the member's and the member's result within the claimed;
for each variadic one, a member's of as many fixed parameters, likewise, the
claimed rest within the member's too. -/
@[nospecialize] def memberProofsUsing [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (O : Ty ι) (k : PropKey)
    (F : Ty ι) : SearchM G (List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι) ×
      List (List (PositiveCertificates.SubtypeChoices ι) × PositiveCertificates.SubtypeChoices ι × PositiveCertificates.SubtypeChoices ι) ×
      List (PositiveCertificates.SubtypeChoices ι)) := do
  let m ← ProgramTyping.memberOf G O k
  -- At a quantified signature, the member bound to its host is the scheme.
  if expand G F = [] && m.schemes.contains F then return ([], [], [])
  let [.arrs L S] := expand G F | none
  let calls ← L.mapM fun q => m.calls.findSearch? fun c => do
    if q.arguments.length != c.arguments.length || !c.effect.bindCovers 0 q.effect then none
    let ps ← (q.arguments.zip c.arguments).mapM fun (D, C) => subtypeUsing G images D C
    let pr ← subtypeUsing G images c.result q.result
    pure (ps, pr)
  let rests ← S.mapM fun s => m.rests.findSearch? fun c => do
    if s.arguments.1.length != c.arguments.1.length || !c.effect.bindCovers 0 s.effect then none
    let ps ← (s.arguments.1.zip c.arguments.1).mapM fun (D, C) => subtypeUsing G images D C
    let pe ← subtypeUsing G images s.arguments.2 c.arguments.2
    let pr ← subtypeUsing G images c.result s.result
    pure (ps, pe, pr)
  -- The object's type within each type the member's host must meet.
  let receivers ← m.receivers.mapM fun T => subtypeUsing G images O T
  pure (calls, rests, receivers)

/-- A subsumption step to `A`. Where the types are not comparable as they are,
search proposes a comparison with each aliased label read as its alias, which
only a body check that admits those aliases accepts. -/
@[nospecialize] def coerce [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (aliases : List (ι × ι)) (e : ProgramCertificates.Evidence ι) (A : Ty ι) :
    SearchM G (ProgramCertificates.Evidence ι) := do
  if (claim e).type = A then return e
  let p ← (subtypeUsing G images (claim e).type A).orElse fun _ =>
    if aliases.isEmpty then none else
      subtypeUsing G images (ProgramCertificates.renameTy aliases (claim e).type)
        (ProgramCertificates.renameTy aliases A)
  return .node ⟨(claim e).context, (claim e).term, A⟩ (.sub p) [e]

/-- A subsumption step to `A` by a comparison already made: `p` compares
`e`'s type to `A`, as `coerce` would compare them again. -/
def coerceBy [DecidableEq ι] (p : PositiveCertificates.SubtypeChoices ι) (e : ProgramCertificates.Evidence ι) (A : Ty ι) :
    ProgramCertificates.Evidence ι :=
  if (claim e).type = A then e else .node ⟨(claim e).context, (claim e).term, A⟩ (.sub p) [e]

instance [DecidableEq ι] (G : NormalGraph ι) (B : Ty ι) (tag : Tag) (q : Bool) :
    Decidable (Answers G B tag q) := by unfold Answers; infer_instance

/-- The arms a chain of tests decided by the context selects: each step a
test of a slot whose type answers it, with the arm taken. The final term is
the first that is no such test. A chain costs one search step, however long:
each of its steps is decided, so nothing is searched. -/
def decidedChain [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) : Tm → List (Tm × Bool) × Tm
  | t@(.ite (.test tag (.var i)) u e) =>
    match Γ[i]? with
    | some B =>
      if decide (Answers G B tag true) then
        let (steps, last) := decidedChain G Γ u
        ((t, true) :: steps, last)
      else if decide (Answers G B tag false) then
        let (steps, last) := decidedChain G Γ e
        ((t, false) :: steps, last)
      else ([], t)
    | none => ([], t)
  | t => ([], t)

/-- A list's elements not in `seen`, each once, in the order of their first
occurrence, with `seen` grown by them: `eraseDups` where the hash agrees
with equality, as every label type's does. -/
@[nospecialize] def keepFirst {α : Type} [BEq α] [Hashable α] (seen : Std.HashSet α) (l : List α) :
    Std.HashSet α × Array α :=
  l.foldl (fun (seen, kept) a => if seen.contains a then (seen, kept) else (seen.insert a, kept.push a))
    (seen, #[])

/-- `keepFirst`, an element that is one object with an element already met
passed over before it is hashed: a list of shared values (a graph's claimed
types, one object per type) is read at the cost of its addresses. -/
unsafe def keepFirstShared {α : Type} [BEq α] [Hashable α] (seen : Std.HashSet α) (l : List α) :
    Std.HashSet α × Array α :=
  let r := l.foldl (fun (acc : Std.HashSet α × Std.HashSet USize × Array α) a =>
      let p := ptrAddrUnsafe a
      if acc.2.1.contains p then acc
      else if acc.1.contains a then (acc.1, acc.2.1.insert p, acc.2.2)
      else (acc.1.insert a, acc.2.1.insert p, acc.2.2.push a)) (seen, {}, #[])
  (r.1, r.2.2)

attribute [implemented_by keepFirstShared] keepFirst

/-- The type a term's parts determine (typing by synthesis): a variable's
slot type, and a field's or view's type read from a receiver whose
synthesized type is one record clause. None for any other term. Search tries
it before the pool's types. Untrusted: it only orders alternatives. -/
@[nospecialize] def synthesized [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) : Tm → Option (Ty ι)
  | .var i => Γ[i]?
  | .readAt f a => (synthesized G Γ a).bind fun R => match expand G R with
    | [.refs fs [] vs _ _ _ _] => ((Stored.views fs).lookup f).orElse fun _ => vs.lookup f
    | _ => none
  | _ => none

/-- Candidate types for a term's part: the synthesized one first, then the
pool's, each once. -/
@[nospecialize] def synthesizedFirst [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (a : Tm) (pool : List (Ty ι)) : List (Ty ι) :=
  match synthesized G Γ a with
  | some R => R :: pool.filter (· != R)
  | none => pool

/-- Search ordinary typing rules. Every recursive expression request decreases
search fuel, including implicit let typing. Suggestions only prioritize candidate
types; every premise is proved in the actual context, even when the suggestion
came from a different context. No execution budget is inspected. -/
@[nospecialize] def expressionWithUsing [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (pool : List (Ty ι))
    (suggestions : List (Sequent ι)) (aliases : List (ι × ι))
    (admits : CallEffects.Effect → Tm → Bool) :
    Nat → List (Ty ι) → Tm → Ty ι → SearchM G (ProgramCertificates.Evidence ι)
  | 0, _, _, _ => failure
  | fuel+1, Γ, t, A => Id.run do
    -- A slot no value meets makes the context unsatisfiable: splitting it
    -- leaves no case, so the sequent holds whatever the term and its type.
    -- This is a node a refinement proved unreachable (`unionVar`).
    if let some i := Γ.findIdx? List.isEmpty then
      return some (ProgramCertificates.Evidence.node ⟨Γ,t,A⟩ (.unionVar i) [])
    let leaf := fun B r => ProgramCertificates.Evidence.node ⟨Γ,t,B⟩ r []
    let leaf' := fun (i : Nat) (C : Ty ι) => ProgramCertificates.Evidence.node ⟨Γ,.var i,C⟩ .var []
    let recur := expressionWithUsing G images pool suggestions aliases admits fuel
    -- A slot of the empty type holds no value: the point is unreachable, and
    -- eliminating that union leaves no premise.
    if let some i := Γ.findIdx? (·.isEmpty) then
      return some (.node ⟨Γ,t,A⟩ (.unionVar i) [])
    -- Union elimination refines an immutable receiver slot in each premise;
    -- it neither evaluates the operation twice nor inserts a runtime tag test.
    let splitReceiver := fun receiver => do
      let .var i := receiver | none
      let C ← Γ[i]?
      let B := ProgramTyping.members G C
      -- One member left of several labels splits too: the others hold no
      -- value a step can reach (`conflicting`).
      if B.length ≤ 1 && B.length == C.length then none else do
        let ps ← B.mapM fun b => recur (Γ.set i [b]) t A
        pure (ProgramCertificates.Evidence.node ⟨Γ,t,A⟩ (.unionVar i) ps)
    -- The types an operand may be read at as a string: a slot's own, then
    -- the pool's, each all strings.
    let stringOperands := fun (a : Tm) =>
      ((match a with | .var i => (Γ[i]?).toList | _ => []) ++ pool).filter fun S =>
        decide (Answers G S .isStr true)
    let tryLitOrFam := fun (litC : Clause (Ty ι)) (litR : Rule ι) (famC : Clause (Ty ι)) (famR : Rule ι)
        (direct? : Option ι) =>
      if representsClause G A litC then pure (leaf A litR)
      else if representsClause G A famC then pure (leaf A famR)
      else
        let litB? : Option (Ty ι) :=
          (direct?.bind fun l => if representsClause G [l] litC then some [l] else none).orElse fun _ =>
            pool.find? (representsClause G · litC)
        let tryLit : SearchM G (ProgramCertificates.Evidence ι) := match litB? with
          | some B => coerce G images aliases (leaf B litR) A
          | none => failure
        tryLit.orElse fun _ => match pool.find? (representsClause G · famC) with
          | some B => coerce G images aliases (leaf B famR) A
          | none => failure
    match t with
    | .var i => return (SearchM.lift (CheckResult.fromOption Γ[i]?)).bind fun B => coerce G images aliases (leaf B .var) A
    | .nul =>
      if representsClause G A .nul then return pure (leaf A .nul)
      return match pool.find? (representsClause G · .nul) with
        | some B => coerce G images aliases (leaf B .nul) A
        | none => failure
    | .undef =>
      if representsClause G A .undef then return pure (leaf A .undef)
      return match pool.find? (representsClause G · .undef) with
        | some B => coerce G images aliases (leaf B .undef) A
        | none => failure
    | .tru => return tryLitOrFam (.boolLit true) .truLit .bool .tru none
    | .fls => return tryLitOrFam (.boolLit false) .flsLit .bool .fls none
    -- A number has one rule: its own singleton. Reaching `number`, or any
    -- union above it, is the coercion's job, exactly as for a boolean literal.
    | .num b =>
      -- Its own singleton where the claim names one, the family where it does
      -- not: a literal claimed at `number` has no singleton label to coerce
      -- from, exactly as a Boolean claimed at `boolean` has none.
      return tryLitOrFam (.numLit b) .numLit .num .num (G.literal (.num b))
    | .str s =>
      return tryLitOrFam (.strLit s) .strLit .str .str (G.literal (.str s))
    | .bigint i =>
      return tryLitOrFam (.bigintLit i) .bigintLit .bigint .bigint none
    -- Graph code: its captures at their slots' types, the code the unit's
    -- table checked; the claim or a pool type. A function's (`Rule.funGraph`)
    -- has a fresh bag; with a rest, each variadic signature's spine is at a
    -- pool type that is its rest spine. A class value's (`Rule.ctorGraph`)
    -- has its receiver slot at a pool type that is exactly `undefined`, what
    -- `new` passes there. A callable object's (`Rule.callableGraph`) has the
    -- bag's initializers, then the captures.
    | .makeAt (.graph _ _ _ _ caps kind rest _) ns inits =>
      let some slots := ProgramCertificates.varSlots caps | return none
      let some ps := slots.mapM (fun i => (Γ[i]?).map fun C => leaf' i C) | return none
      let arraysOf := fun (S : List (RestArrow (Ty ι))) =>
        if rest then S.mapM fun p => pool.find? fun R => decide (RestSpine G R p.arguments.2) else some []
      let fresh := ns == [codeField] && inits == [.nul]
      let classFields := ns.head? == some codeField && inits.head? == some .nul
      return (A :: pool).findSearch? fun F => do
        if let (.construct, some (_, s)) := (kind, ProgramCertificates.schemeOf G F) then
          if !fresh || rest || !s.construct then none else do
            let U ← pool.find? fun U => decide (expand G U = [.undef])
            coerce G images aliases (.node ⟨Γ,t,F⟩ (.ctorScheme U) ps) A
        else
        match kind, expand G F with
        | .call, [.arrs _ S] =>
          if !fresh then none else do
          coerce G images aliases (.node ⟨Γ,t,F⟩ (.funGraph (← arraysOf S)) ps) A
        | .construct, [.ctors _ [] P []] =>
          if !classFields || P.map Prod.fst != ns.tail || inits.length != ns.length then none else do
          let U ← pool.find? fun U => decide (expand G U = [.undef])
          let eas ← (inits.tail.zip (P.map (·.2.2))).mapM fun (a,D) => recur Γ a D
          coerce G images aliases (.node ⟨Γ,t,F⟩ (.ctorGraph U) (eas ++ ps)) A
        | .call, [.callable P [] _ S] =>
          if P.map Prod.fst != ns || inits.length != ns.length then none else do
          let eas ← (inits.zip (P.map (·.2.2))).mapM fun (a,D) => recur Γ a D
          coerce G images aliases (.node ⟨Γ,t,F⟩ (.callableGraph (← arraysOf S)) (eas ++ ps)) A
        | _, _ => none
    -- `new f(args)`: a construct signature of the constructor's type taking at
    -- least as many parameters as there are actuals; each omitted position
    -- proves `undefined`, as a call's does. A signature stating a
    -- precondition is taken where `admits` holds of it at the term, the
    -- knowledge at the step establishing it (`call-requires`), in its order.
    | .construct f args =>
      let own := match f with | .var i => (Γ[i]?).toList | _ => []
      let tryCtor (F : Ty ι) : SearchM G (ProgramCertificates.Evidence ι) := do
        let [.ctors L S _ _ _] := expand G F | none
        let flags := args.map fun a => match a with | .spread _ => true | _ => false
        let candidates : List (CallEffects.MethodArrow (Ty ι) ⊕ CallEffects.MethodRestArrow (Ty ι)) :=
          (if flags.any id then [] else L.map .inl) ++ S.map .inr
        candidates.findSearch? fun c => match c with
        | .inl p => do
          if args.length > p.arguments.length ||
            !(p.effect.plain || p.effect.promise.isNone && admits p.effect t) then none else do
          let ef ← recur Γ f F
          let eas ← (args.zip p.arguments).mapM fun (a,D) => recur Γ a D
          let eus ← (p.arguments.drop args.length).mapM fun D => recur Γ .undef D
          let sub ← subtypeUsing G images p.result A
          pure (coerceBy sub (.node ⟨Γ,t,p.result⟩ (.construct p.effect) (ef :: eas ++ eus)) A)
        -- A variadic construct signature: the fixed actuals at its
        -- parameters, then the further parts as a variadic call's.
        | .inr ⟨(), (Ps, P), B, effect⟩ => do
          let k := Ps.length
          if args.length < k || (flags.take k).any id || !effect.plain then none else do
          let ef ← recur Γ f F
          let eas ← (args.zip Ps).mapM fun (a,D) => recur Γ a D
          let parts := args.drop k
          let partFlags := flags.drop k
          let eps ← if partFlags.any id then do
              let E ← restElem G P
              parts.mapM fun a => match a with
                | .spread s => pool.findSearch? fun S =>
                    if decide (SpreadsInto G S E) then recur Γ s S else none
                | a => recur Γ a E
            else do
              let [.pack T []] := expand G P | none
              parts.zipIdx.mapM fun (a, i) => do recur Γ a (← positionTy T i)
          let sub ← subtypeUsing G images B A
          let e := ProgramCertificates.Evidence.node ⟨Γ,t,B⟩ (.constructRest k partFlags P) (ef :: eas ++ eps)
          (checkTreeS G images e).map fun _ => coerceBy sub e A
      let (seenOwn, ownArr) := keepFirst {} own
      return (ownArr.toList.findSearch? tryCtor).orElse fun _ =>
        (keepFirst seenOwn pool).2.toList.findSearch? tryCtor
    -- `.bind`'s forwarding descriptor: a leaf whose checker reads the saved
    -- slots from the context; the claimed type, or a pool type, is its result.
    | .makeAt (.bound (.var _) (.var _) _) [] [] =>
      return (A :: pool).findSearch? fun F =>
        match expand G F with
        | [.arrs ..] =>
          if checkTreeUsing G images (leaf F .bindE) then coerce G images aliases (leaf F .bindE) A
          else if checkTreeUsing G images (leaf F .bindRestE) then coerce G images aliases (leaf F .bindRestE) A
          else none
        | _ => none
    -- A member bound to its host: a leaf whose checker reads the object's type
    -- from the context; the claimed type, or a pool type, is its result.
    | .letE (.readAt k (.var i)) (.makeAt (.bound (.var 0) (.var _) []) [] []) =>
      let schemes := match Γ[i]? with
        | some O => ProgramTyping.memberSchemes G O k
        | none => []
      let direct : SearchM G (ProgramCertificates.Evidence ι) := (A :: schemes ++ pool).findSearch? fun F => do
        let (ps, rs, vs) ← memberProofsUsing G images (← Γ[i]?) k F
        (checkTreeS G images (leaf F (.bindMember ps rs vs))).bind fun _ =>
          coerce G images aliases (leaf F (.bindMember ps rs vs)) A
      -- A union of hosts: each label's member bound to it (`unionVar`).
      return direct.orElse fun _ => splitReceiver (.var i)
    | .letE a b =>
      let tryLet (B : Ty ι) : SearchM G (ProgramCertificates.Evidence ι) := do
        let ea ← recur Γ a B
        let eb ← recur (B :: Γ) b A
        return ProgramCertificates.Evidence.node ⟨Γ,t,A⟩ .letE [ea,eb]
      let spineTypes : List (Ty ι) := match a, b with
        | .arrLit _, .makeAt .absent [sKey, _] [.var 0, _] =>
          (expand G A).filterMap fun
            | .refs fs _ vs _ _ _ _ => (Stored.views fs).lookup sKey <|> vs.lookup sKey
            | _ => none
        | _, _ => []
      return (spineTypes.findSearch? tryLet).orElse fun _ =>
        let exactTypes := suggestions.reverse.filterMap fun j =>
          if j.context == Γ && j.term == a then some j.type else none
        let termTypes := suggestions.reverse.filterMap fun j =>
          if j.term == a then some j.type else none
        let variableType := match a with | .var i => (Γ[i]?).toList | _ => []
        let preferred := variableType ++ exactTypes ++ termTypes
        let (seenPref, prefArr) := keepFirst {} preferred
        (prefArr.toList.findSearch? tryLet).orElse fun _ =>
          (keepFirst seenPref pool).2.toList.findSearch? tryLet
    | .invoke f recv args =>
      -- A callee read from a slot is tried first at the slot's own type, a
      -- fixed signature of it before its variadic ones (a call of a guard at
      -- its promise signature, beside one taking further arguments), and
      -- those before any variadic one of the pool: coercing it to
      -- each of those first, where its own type is fixed, fails at the cost
      -- of a table over the pool each time. Order only; every premise is
      -- still proved.
      let own := match f with | .var i => (Γ[i]?).toList | _ => []
      -- A variadic callee: the receiver at the signature's receiver, the fixed
      -- actuals at its parameters, then the further parts: with a spread, each
      -- at the element rest's element, or a spread of a pool spine type whose
      -- elements are; without one, each at its position in the rest's tuple.
      let variadic := fun (candidates : List (Ty ι)) => candidates.findSearch? fun F => do
        (restSigs G F).findSearch? fun ⟨Rt, (Ps, P), B, effect⟩ => do
          -- Fixed actuals first; a shorter call omits trailing fixed positions,
          -- each proving `undefined`, and writes no further part.
          let k := min args.length Ps.length
          let omitted := Ps.drop k
          let parts := args.drop k
          if !omitted.isEmpty && !parts.isEmpty then none else do
          let ef ← recur Γ f F
          let er ← recur Γ recv Rt
          let eas ← (args.zip Ps).mapM fun (a,D) => recur Γ a D
          let eus ← omitted.mapM fun D => recur Γ .undef D
          let flags := parts.map fun a => match a with | .spread _ => true | _ => false
          -- A rest that is a packed binder takes one spread of the spine of
          -- one of its values, after the fixed actuals.
          if let ([.spread (.readAt key a)], some q) :=
              (parts, P.find? fun l => G.parameterKinds l == some .packed) then
            if key == CallArguments.arraySpineField && omitted.isEmpty then
              let ea ← ((Γ ++ pool).filter fun C => decide (PackedBy G C q)).findSearch? fun C => recur Γ a C
              let sub ← subtypeUsing G images B A
              let e := ProgramCertificates.Evidence.node ⟨Γ,t,B⟩
                (.callPacked effect k q P) (ef :: er :: eas ++ [ea])
              return ← (checkTreeS G images e).map fun _ => coerceBy sub e A
          let eps ← if flags.any id then do
              let E ← restElem G P
              parts.mapM fun a => match a with
                | .spread s => pool.findSearch? fun S =>
                    if decide (SpreadsInto G S E) then recur Γ s S else none
                | a => recur Γ a E
            else do
              let [.pack T []] := expand G P | none
              parts.zipIdx.mapM fun (a, i) => do recur Γ a (← positionTy T i)
          let sub ← subtypeUsing G images B A
          let e := ProgramCertificates.Evidence.node ⟨Γ,t,B⟩
            (.callRest effect k omitted.length flags P) (ef :: er :: eas ++ eus ++ eps)
          (checkTreeS G images e).map fun _ => coerceBy sub e A
      let direct := fun (candidates : List (Ty ι)) => candidates.findSearch? fun F => do
        let (L,r) ← match expand G F with
          | [.arrs L _] => some (L,Rule.app)
          | [.callable _ _ L _ _] => some (L,Rule.callCallable)
          | _ => none
        -- A signature promising its receiver's elements first: its call keeps
        -- more of the heap knowledge than a plain one at the same callback.
        -- Before them, a signature stating a precondition `admits` holds of
        -- at the term, as a construct signature's is: its postcondition is
        -- what the call can state there.
        let ordered := L.filter (!·.effect.schema.normal.elementsWhenTrue.isEmpty) ++ L.filter (·.effect.schema.normal.elementsWhenTrue.isEmpty)
        let stating := fun (p : Arrow (Ty ι)) => p.effect.requires.isSome || !p.effect.pre.isEmpty
        -- The signatures stating a precondition `admits` holds of, then
        -- those stating none: a signature stating one `admits` refuses is
        -- not usable, and one it admits was tried first. Each precondition
        -- is decided once, where its signature is reached.
        let attempt := fun (p : Arrow (Ty ι)) => do
          -- Require every operand before searching the premises. A signature
          -- with more positions than the call writes is usable when each
          -- remaining contract admits `undefined`, the value bound there.
          if args.length > p.arguments.length then none else do
            let omitted := p.arguments.drop args.length
            let ef ← recur Γ f F
            let er ← recur Γ recv p.receiver
            let eas ← (args.zip p.arguments).mapM fun (a,D) => recur Γ a D
            let eus ← omitted.mapM fun D => recur Γ .undef D
            let sub ← subtypeUsing G images p.result A
            pure (coerceBy sub (.node ⟨Γ,t,p.result⟩ (r p.effect) (ef :: er :: eas ++ eus)) A)
        (ordered.findSearch? fun p => if stating p && admits p.effect t then attempt p else none) <|>
          ordered.findSearch? fun p => if stating p then none else attempt p
      -- A callee or, for a method dispatched on its object, the receiver.
      return (direct own <|> variadic own <|> variadic pool <|> direct pool).firstOr
        (splitReceiver f <|> splitReceiver recv)
    | .makeAt .absent ns inits =>
      return (A :: pool).findSearch? fun R => do
        if !(decide ns.Nodup) then none else do
        if inits.length != ns.length then none else do
        match expand G R with
        -- A stable key is a view the literal allocates at its initial value
        -- alone (`HasTyUsing.alloc`).
        | [.refs B [] V [] [] ks st] =>
          let all := ns.filterMap fun n => ((Stored.views B ++ V).lookup n).map (n, ·)
          if all.length != ns.length || Stored.views B != stablePart st false all || stablePart st true all != V ||
            !ks.all (fun K => ns.all K.admits) || !st.all ns.contains ||
            (!st.isEmpty && ns.contains CallArguments.arraySpineField) then none else do
          let ps ← (inits.zip (all.map Prod.snd)).mapM fun (a,D) => recur Γ a D
          coerce G images aliases (.node ⟨Γ,t,R⟩ .alloc ps) A
        -- A literal allocated directly at a dictionary, each field an index
        -- may admit at that index's type.
        | [.dict B [] [] ix os [] [] cs] =>
          if B.map Prod.fst != ns || ns.contains CallArguments.protoField ||
            !B.all (fun f => (ix ++ cellViews cs).all fun y => !y.1.may f.1 || f.2.2 == y.2) ||
            !os.all (fun o => !ns.contains o.key && cs.all fun y => !y.1.may o.key ||
              o.type == y.2.2 || (G.plainTy y.2.2 && (expand G y.2.2).isEmpty)) then none else do
          let ps ← (inits.zip (B.map (·.2.2))).mapM fun (a,D) => recur Γ a D
          coerce G images aliases (.node ⟨Γ,t,R⟩ .alloc ps) A
        | _ => none
    | .indexAt a key =>
      -- A key of a class within an index's reads through it: a string
      -- through a string index, a number through a number or string index, a
      -- symbol through a symbol index.
      return (synthesizedFirst G Γ a (A :: pool)).findSearch? fun R => do
        let [.dict _ [] _ ix _ _ _ _ _] := expand G R | none
        ix.findSearch? fun (Kx, E) =>
        [IndexKeys.strings, .numeric, .symbols].findSearch? fun KK => do
          if !KK.within Kx then none else do
          (A :: pool).findSearch? fun K => do
            if expand G K != [keyClause KK] then none else do
            (A :: pool).findSearch? fun U => do
              if expand G U != [.undef] then none else do
              let B := E ++ U
              let ea ← recur Γ a R
              let ek ← recur Γ key K
              let sub ← subtypeUsing G images B A
              pure (coerceBy sub (.node ⟨Γ,t,B⟩ (.indexDict Kx KK E U) [ea, ek]) A)
    | .readAt f a =>
      let direct := (synthesizedFirst G Γ a pool).findSearch? fun R => do
        -- An invariant field reads at its contract; a view field at its bound;
        -- an optional field, writable or readonly, at its type or `undefined`; a key a
        -- bound does not admit at the prototype's field or view.
        let (B,r) ← (show Option (Ty ι × Rule ι) from match expand G R with
          | [.refs fs [] vs os _ ks _] =>
            ((Stored.views fs).lookup f).map (·,Rule.read) <|>
              ((vs.lookup f).bind fun B => if f == lengthKey && !lengthExcluded G B then none else some (B, Rule.readView)) <|>
              (((os.find? (·.key == f)).map (·.type)).bind fun E => pool.findSome? fun U =>
                if expand G U == [.undef] then some (E ++ U, Rule.readOptional E U) else none) <|>
              (if ks.any (fun K => !K.admits f) then
                ((Stored.views fs ++ vs).lookup CallArguments.protoField).bind fun P =>
                  match expand G P with
                  | [.refs gs [] ws _ _ _ _] =>
                    ((Stored.views gs ++ ws.filter (·.1 != lengthKey)).lookup f).map (·, Rule.readProto P)
                  | _ => none
              else none)
          | [.callable fs _ _ _ _] => ((Stored.views fs).lookup f).map (·,Rule.readCallable)
          | [.ctors _ _ fs _ vs] => ((Stored.views fs).lookup f).map (·,Rule.readCallable) <|> (vs.lookup f).map (·,Rule.readBagView)
          -- A dictionary's named field or view, else its index, which may miss.
          -- The index holds of every present field, an optional one included.
          | [.dict fs [] vs ix _ _ _ _ _] =>
            ((Stored.views fs).lookup f).map (·,Rule.read) <|>
            ((vs.lookup f).bind fun B => if f == lengthKey && !lengthExcluded G B then none else some (B, Rule.readView)) <|>
            (numericFirst ix).findSome? fun (K, B) => if !K.surely f then none else
              pool.findSome? fun U =>
                if expand G U == [.undef] then some (B ++ U, Rule.readDict K B U) else none
          | _ => none )
        let ea ← recur Γ a R
        let sub ← subtypeUsing G images B A
        pure (coerceBy sub (.node ⟨Γ,t,B⟩ r [ea]) A)
      -- A read of a slot holding a union, each member's view of the key
      -- within `A`: one checked summary of the request's table.
      let summarized : SearchM G (ProgramCertificates.Evidence ι) := do
        let .var i := a | none
        let C ← Γ[i]?
        if (ProgramTyping.members G C).length ≤ 1 then none else do
        let k ← summaryUsing G images C f A
        pure (.node ⟨Γ,t,A⟩ (.readSummary k) [])
      return summarized.orElse fun _ => direct.orElse fun _ => splitReceiver a
    | .writeAt f a b =>
      let direct := (synthesizedFirst G Γ a pool).findSearch? fun R => do
        let (fs,r) ← match expand G R with
          | [.refs fs [] _ _ _ _ _] => some (fs,Rule.write)
          | [.callable fs _ _ _ _] | [.ctors _ _ fs _ _] => some (fs,Rule.writeCallable)
          | _ => none
        let B ← (Stored.views fs).lookup f
        let ea ← recur Γ a R
        let eb ← recur Γ b B
        (A :: pool).findSearch? fun N =>
          if !representsClause G N .nul then none else
          let e := ProgramCertificates.Evidence.node ⟨Γ,t,N⟩ r [ea,eb]
          (checkTreeS G images e).bind fun _ => coerce G images aliases e A
      return direct.orElse fun _ => splitReceiver a
    | .arith op a b =>
      -- Each operand at a pool type of the operand clauses the operator
      -- takes (numbers and bigints; for a comparison also strings and the
      -- other primitives `ToNumeric` converts, every printable primitive for
      -- `+`), or any pool type for an equality, the
      -- right one only where the pair classifies or one operand decides the
      -- equality; the rule then checks every pair and the result, at the
      -- requested type when it holds the result's kind, else coerced.
      let equality := op == .eq || op == .looseEq
      let okOperand (R : Ty ι) : Bool := equality || G.plainTy R && !(expand G R).isEmpty &&
        (expand G R).all fun c => numberClause c || bigintClause c
          || (op.relational && (ObjectMerge.stringClause c || numericClause c))
          || (op == .add && printableClause c)
      let okPair (R S : Ty ι) : Bool := (operandsResult G op R S).isSome ||
        decide (EqualityDecided G op R) || decide (EqualityDecided G op S)
      let operandHints (x : Tm) : List (Ty ι) := match x with
        | .var i => (Γ[i]?).toList
        | .readAt .. => (synthesized G Γ x).toList
        | .num n =>
          ((G.literal (.num n)).bind fun l => if representsClause G [l] (.numLit n) then some [l] else none).toList ++
            (pool.find? (representsClause G · .num)).toList
        | .str s =>
          ((G.literal (.str s)).bind fun l => if representsClause G [l] (.strLit s) then some [l] else none).toList ++
            (pool.find? (representsClause G · .str)).toList
        | .nul => (pool.find? (representsClause G · .nul)).toList
        | .undef => (pool.find? (representsClause G · .undef)).toList
        | .tru => (pool.find? (representsClause G · (.boolLit true))).toList ++
            (pool.find? (representsClause G · .bool)).toList
        | .fls => (pool.find? (representsClause G · (.boolLit false))).toList ++
            (pool.find? (representsClause G · .bool)).toList
        | .bigint n => (pool.find? (representsClause G · (.bigintLit n))).toList ++
            (pool.find? (representsClause G · .bigint)).toList
        | _ => []
      let tryPair (R : Ty ι) (ea : ProgramCertificates.Evidence ι) (S : Ty ι) : SearchM G (ProgramCertificates.Evidence ι) := do
        let eb ← recur Γ b S
        (A :: pool).findSearch? fun N =>
          if !decide (OperatorTypes G op R S N) then none else
          let e := ProgramCertificates.Evidence.node ⟨Γ,t,N⟩ .arith [ea,eb]
          (checkTreeS G images e).bind fun _ => coerce G images aliases e A
      let hintsA := (operandHints a).filter okOperand
      let hintsB := (operandHints b).filter okOperand
      let fast := hintsA.findSearch? fun R => do
        let ea ← recur Γ a R
        (hintsB.filter (okPair R)).findSearch? (tryPair R ea)
      return fast.orElse fun _ =>
        let operands := pool.filter okOperand
        (hintsA ++ operands).findSearch? fun R => do
          let ea ← recur Γ a R
          ((hintsB ++ operands).filter (okPair R)).findSearch? (tryPair R ea)
    -- A literal with spreads: a spine type of any length at some element
    -- type, each plain part at it, and for each spread a pool spine type
    -- whose elements it admits.
    | .arrLit inits =>
      let flags := inits.map fun a => match a with | .spread _ => true | _ => false
      if flags.any id then
        let direct := (A :: pool).findSearch? fun L => do
          let [.list ⟨[], [], some E, _, _⟩ []] := expand G L | none
          let es ← inits.mapM fun a => match a with
            | .spread src => pool.findSearch? fun S =>
                if decide (SpreadsInto G S E) then recur Γ src S else none
            | a => recur Γ a E
          coerce G images aliases (.node ⟨Γ,t,L⟩ (.arrParts E flags) es) A
        return direct.orElse fun _ =>
          inits.findSearch? fun a => match a with
            | .spread (.readAt _ receiver) => splitReceiver receiver
            | .spread receiver => splitReceiver receiver
            | _ => none
      -- Without a spread, the claimed type, or a pool type, names the tuple;
      -- each initializer is typed at its position's contract.
      return (A :: pool).findSearch? fun L => do
        let [.list T []] := expand G L | none
        if inits.length < T.required.length then none else
        if T.rest.isNone && T.required.length + T.optional.length < inits.length then none else do
        let ps ← inits.zipIdx.mapM fun (a, k) => do
          let B ← positionTy T k
          recur Γ a B
        let e := ProgramCertificates.Evidence.node ⟨Γ,t,L⟩ .arrLit ps
        (checkTreeS G images e).bind fun _ => coerce G images aliases e A
    | .elemAt a i =>
      -- A spine read through a union of array objects splits the receiver.
      let direct := (synthesizedFirst G Γ a pool).findSearch? fun L => do
        let [.list T []] := expand G L | none
        let ea ← recur Γ a L
        (synthesizedFirst G Γ i pool).findSearch? fun I => do
          let ei ← recur Γ i I
          match expand G I with
          | [.numLit b] => do
            let k ← indexOfBits b
            match T.required[k]? with
            | some B => coerce G images aliases (.node ⟨Γ,t,B⟩ .elem [ea,ei]) A
            | none => do
              let B ← positionTy T k
              (A :: pool).findSearch? fun U =>
                if !representsClause G U .undef then none else
                let e := ProgramCertificates.Evidence.node ⟨Γ,t,B ++ U⟩ (.elemOpt U) [ea,ei]
                (checkTreeS G images e).bind fun _ => coerce G images aliases e A
          | _ =>
            match T with
            | ⟨[], [], some E, _, _⟩ =>
              (A :: pool).findSearch? fun U =>
                if !representsClause G U .undef then none else
                let e := ProgramCertificates.Evidence.node ⟨Γ,t,E ++ U⟩ (.elemAny U) [ea,ei]
                (checkTreeS G images e).bind fun _ => coerce G images aliases e A
            | _ => none
      -- A string's code unit at a numeric key: a string or `undefined`.
      let string := (stringOperands a).findSearch? fun S => do
        let ea ← recur Γ a S
        pool.findSearch? fun I => do
          if !decide (Answers G I .isNum true) then none else do
          let ei ← recur Γ i I
          (A :: pool).findSearch? fun T => do
            if expand G T != [.str] then none else do
            (A :: pool).findSearch? fun U =>
              if expand G U != [.undef] then none else
              coerce G images aliases (.node ⟨Γ,t,T ++ U⟩ (.elemStr T U) [ea,ei]) A
      return direct.orElse fun _ => string.orElse fun _ => do
        let .readAt _ receiver := a | none
        splitReceiver receiver
    | .setElem a i v =>
      return (synthesizedFirst G Γ a pool).findSearch? fun L => do
        let [.list T []] := expand G L | none
        let ea ← recur Γ a L
        (synthesizedFirst G Γ i pool).findSearch? fun I => do
          let [.numLit b] := expand G I | none
          let ei ← recur Γ i I
          let k ← indexOfBits b
          let B ← positionTy T k
          let ev ← recur Γ v B
          let e := ProgramCertificates.Evidence.node ⟨Γ,t,L⟩ .setElem [ea,ei,ev]
          (checkTreeS G images e).bind fun _ => coerce G images aliases e A
    | .lenOf a =>
      let spine := (synthesizedFirst G Γ a pool).findSearch? fun L => do
        let [.list _ []] := expand G L | none
        let ea ← recur Γ a L
        (A :: pool).findSearch? fun N =>
          if !representsClause G N .num then none else
          let e := ProgramCertificates.Evidence.node ⟨Γ,t,N⟩ .len [ea]
          (checkTreeS G images e).bind fun _ => coerce G images aliases e A
      -- A string's own `length`.
      return spine <|> (stringOperands a).findSearch? fun S => do
        let ea ← recur Γ a S
        (A :: pool).findSearch? fun N =>
          if !representsClause G N .num then none else
          let e := ProgramCertificates.Evidence.node ⟨Γ,t,N⟩ .lenStr [ea]
          (checkTreeS G images e).bind fun _ => coerce G images aliases e A
    | .merge d a b =>
      -- The accumulator and the source at their slots' types, or a pool
      -- type; the result the requested type, when every pair of their
      -- clauses merges into it, else a pool type coerced to it.
      let slot (x : Tm) := match x with | .var i => Γ[i]?.toList | _ => []
      return (slot a ++ pool).findSearch? fun R => do
        let ea ← recur Γ a R
        (slot b ++ pool).findSearch? fun S => do
          let eb ← recur Γ b S
          (A :: pool).findSearch? fun N => do
            let subs ← mergeSubsUsing G images d R S N
            coerce G images aliases (.node ⟨Γ,t,N⟩ (.merge subs) [ea,eb]) A
    | .makeKey k a =>
      -- The key and the initializer at their slots' types, or a pool type;
      -- the result the requested type, when each clause of the key's type
      -- gives one of its clauses, else a pool type coerced to it.
      let slot (x : Tm) := match x with | .var i => Γ[i]?.toList | _ => []
      -- The type the requested result holds its one key at.
      let held := (expand G A).filterMap fun c => match c with
        | .refs [(_, _, T)] [] [] [] [] _ => some T
        | .dict [] [] [] [(_, T)] [] [] [] _ => some T
        | _ => none
      return (slot k ++ pool).findSearch? fun K => do
        let ek ← recur Γ k K
        (slot a ++ held.eraseDups ++ pool).findSearch? fun B => do
          let ea ← recur Γ a B
          (A :: pool).findSearch? fun N =>
            if ComputedKey.KeyedOk G K B N then
              coerce G images aliases (.node ⟨Γ,t,N⟩ .makeKey [ek,ea]) A
            else none
    | .throw a =>
      -- A throw has every type; its operand, at a type of its own.
      let types := (match a with | .var i => Γ[i]?.toList | _ => []) ++ pool
      return types.findSearch? fun B => do
        if !(decide (SourceValues G B)) then none else do
        let ea ← recur Γ a B
        some (ProgramCertificates.Evidence.node ⟨Γ,t,A⟩ .throw [ea])
    | .ite (.test tag (.var i)) u e =>
      let some B := Γ[i]? | return none
      -- `length` through a view of the slot's object (`lenView`).
      if decide (t = lengthRead i) then
        if let [c] := expand G B then
          if let some (_, vs) := namedMembers c then
            if let some L := vs.lookup lengthKey then
              if PositiveRules.numIn G L then
                return coerce G images aliases (.node ⟨Γ,t,L⟩ (.lenView i) []) A
      if decide (Answers G B tag true) || decide (Answers G B tag false) then
        let (steps, last) := decidedChain G Γ t
        return (recur Γ last A).map fun p => steps.foldr (fun (s, q) p =>
          .node ⟨Γ,s,A⟩ (if q then .ifTrue else .ifFalse) [p]) p
      -- Split only an explicit union. A singleton whose graph clause itself
      -- mixes shapes is not made smaller by repeating this rule; its answer
      -- is unknown, the test is a Boolean, and both arms are typed.
      if (ProgramTyping.members G B).length ≤ 1 then
        return (A :: pool).findSearch? fun C => do
          if !decide ((.boolLit true) ∈ expand G C ∧ (.boolLit false) ∈ expand G C) then none else do
          let pc := ProgramCertificates.Evidence.node ⟨Γ,.test tag (.var i),C⟩ .test
            [.node ⟨Γ,.var i,B⟩ .var []]
          let pt ← recur Γ u A
          let pe ← recur Γ e A
          pure (.node ⟨Γ,t,A⟩ .ifBool [pc,pt,pe])
      return do
        let ps ← (ProgramTyping.members G B).mapM fun a => recur (Γ.set i [a]) t A
        pure (.node ⟨Γ,t,A⟩ (.unionVar i) ps)
    | .ite c t e =>
      let known := pool.findSearch? fun C => do
        let [.boolLit q] := expand G C | none
        let pc ← recur Γ c C
        let pb ← recur Γ (if q then t else e) A
        pure (.node ⟨Γ,.ite c t e,A⟩ (.ifKnown q) [pc,pb])
      let refined : SearchM G (ProgramCertificates.Evidence ι) := do
        let .var i := c | none
        let C ← Γ[i]?
        if !decide (Answers G C .isBool true) then none else do
          let T ← pool.find? fun T => decide (expand G T = [.boolLit true])
          let F ← pool.find? fun F => decide (expand G F = [.boolLit false])
          let pt ← recur (Γ.set i T) t A
          let pe ← recur (Γ.set i F) e A
          pure (.node ⟨Γ,.ite c t e,A⟩ (.ifBoolVar T F) [pt,pe])
      return known.orElse fun _ => refined.orElse fun _ => pool.findSearch? fun C => do
        if !decide (Answers G C .isBool true) then none else do
          let pc ← recur Γ c C
          let pt ← recur Γ t A
          let pe ← recur Γ e A
          pure (.node ⟨Γ,.ite c t e,A⟩ .ifBool [pc,pt,pe])
    | _ => return none

/-- Precomputed graph-level part of `vocabulary G labels`: the deduplicated
singleton labels and clause operands, reusable across a unit's main graph and
nested code requests without rescanning `G`. -/
structure VocabularyBase (ι : Type) [BEq ι] [Hashable ι] where
  headSeen : Std.HashSet (Ty ι)
  head : Array (Ty ι)
  ops : Array (Ty ι)
  baseList : List (Ty ι)

@[nospecialize] def vocabularyBase [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι)
    (labels : List ι) : VocabularyBase ι :=
  let (headSeen, head) := keepFirst {} ([] :: labels.map fun i => [i])
  let (_, ops) := keepFirst headSeen (labels.flatMap (fun i => (G i).flatMap Clause.operands))
  { headSeen, head, ops, baseList := (head ++ ops).toList }

@[nospecialize] def vocabularyFrom [DecidableEq ι] [Hashable ι] [Instantiates ι]
    (base : VocabularyBase ι) (claims : List (PointClaim ι)) (hints : List (Ty ι)) : List (Ty ι) :=
  let (_, mid) := keepFirst base.headSeen (hints ++ claims.flatMap (fun c => c.type :: c.context))
  if mid.isEmpty then base.baseList
  else
    let midSet : Std.HashSet (Ty ι) := mid.foldl (·.insert ·) {}
    (base.head ++ mid ++ base.ops.filter (!midSet.contains ·)).toList

/-- Gather graph labels, every operand of their clauses and supplied union
types. Hints may add intermediate types; they cannot change claims or bypass
evidence checking. -/
@[nospecialize] def vocabulary [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (labels : List ι)
    (claims : List (PointClaim ι)) (hints : List (Ty ι)) : List (Ty ι) :=
  vocabularyFrom (vocabularyBase G labels) claims hints

inductive Failure (ι : Type) where
  | claimCount
  | expression (label : Nat)
  | edge (source : Nat) (destination : Nat) (edgeIndex : Nat)
  | rejected
  | exhaustedExpression (label : Nat) (stop : Exhaustion ι)
  | exhaustedEdge (source destination edgeIndex : Nat) (stop : Exhaustion ι)
  /-- A return whose promised argument has type `actual`, not within the
  promise `promised`. -/
  | promise (label : Nat) (actual promised : Ty ι)
  deriving DecidableEq, Repr

/-- Whether a failure is an edge's (or there is none to report). -/
def Failure.atEdge : Option (Failure ι) → Bool
  | some (.edge ..) | some (.exhaustedEdge ..) => true
  | _ => false

/-- A node's production, threading the answered requests: a failure keeps
the answers its attempts found. -/
abbrev ProduceM {ι : Type} [BEq ι] [Hashable ι] (G : NormalGraph ι) := EStateM (Failure ι) (Answered G)

/-- A search step's whole result, in production. -/
@[inline] def searchIn [BEq ι] [Hashable ι] {G : NormalGraph ι} (x : SearchM G α) : ProduceM G (CheckResult ι α) :=
  fun s => let (r, s) := x s; .ok r s

/-- A state computation over the answers, in production. -/
@[inline] def stateIn [BEq ι] [Hashable ι] {G : NormalGraph ι} (x : StateM (Answered G) α) : ProduceM G α :=
  fun s => let (a, s) := x s; .ok a s

/-- Ordinary and observed edges share slot selection and coverage search. The
observation comes from graph dispatch, never from supplied point annotations. -/
@[nospecialize] def edgeUsing [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (claims : Array (PointClaim ι)) (Γ : List (Ty ι)) (target : Target)
    (observed : Option (Nat × BranchRefinement.Observation) := none)
    (fields : List (Nat × PropKey) := []) (optionals : List (Nat × PropKey) := [])
    (cells : HeapFacts.Facts := []) :
    SearchM G (EdgeEvidence ι) := do
  let c ← claims[target.label]?
  -- An edge out of a context no environment meets is never taken
  -- (`vacuous-edge`): the checker needs no slot evidence.
  if ControlFlow.unsatisfiable G Γ then
    return List.replicate c.context.length {}
  if let some (tested, o) := observed then
    if Γ[tested]?.isNone then failure
    -- An observation the tested type rules out: the edge is never taken.
    if (Γ[tested]?).any (fun A => BranchRefinement.impossible G A o || BranchRefinement.impossibleKey G A o) then
      return List.replicate c.context.length {}
  if let some slots := target.mapping then
    if slots.length != c.context.length then failure
  -- Each target slot with the source slot its mapping reads (the lengths
  -- agree, as just checked), the source context read by index.
  let sources := match target.mapping with
    | none => List.range c.context.length
    | some slots => slots
  let Γs := Γ.toArray
  (c.context.zip sources).mapM fun (B, s) => do
    let A ← Γs[s]?
    match observed with
    | some (tested, o) =>
      if s == tested then
        match o with
        | .boolean q =>
          -- The answer is a member of the target's type, or the target's
          -- type holds every value of the tested one.
          if BranchRefinement.booleanMember G B q then pure {} else subtypeUsing G images A B
        | .tag t q =>
          if BranchRefinement.tagMember G B t q then pure {}
          else (subtypeUsing G images (BranchRefinement.tagSlice G A t q) B).orElse fun _ =>
            -- A passed `in` test: the key is present from then on.
            if BranchRefinement.presentKey t q (BranchRefinement.promotes G (BranchRefinement.tagSlice G A t q) B)
            then some {}
            -- A passed `Array.isArray`: a record's member is a built-in array.
            else if t == .isArray && q && BranchRefinement.arraySlice G A B then some {}
            -- A type parameter's value: its meet with what the test admits.
            else if BranchRefinement.meetSlice G A B t q then some {}
            -- A tag set: the elements the test leaves.
            else if BranchRefinement.setSlice G A B t q then some {}
            -- `unknown`: the kinds the test leaves.
            else if BranchRefinement.sourceSlice G A B t q then some {}
            -- A passed `in` test dropping arms with an uninhabited optional field at `k`.
            else match t, q with
            | .hasKey k, true =>
              let S := BranchRefinement.hasKeySlice G (BranchRefinement.tagSlice G A (.hasKey k) true) k
              (subtypeUsing G images S B).orElse fun _ =>
                if BranchRefinement.promotes G S B k then some {} else none
            | _, _ => none
      else ((subtypeUsing G images A B).orElse (fun _ => match o with
        -- An object the tested value was read from keeps the labels whose
        -- field admits the observation.
        | .tag t q => (fields ++ optionals).findSearch? fun (k, f) =>
            if k == s then subtypeUsing G images (BranchRefinement.fieldSlice G A f t q) B
            else none
        | .boolean _ => none) |>.orElse fun _ =>
        -- One read through an optional key, where the observation rules out
        -- the `undefined` an absent key reads: the key is present.
        if BranchRefinement.excludesUndef o && optionals.any (fun (k, f) =>
            k == s && BranchRefinement.promotes G A B f)
        then some {} else none) |>.orElse (fun _ => match o with
        -- Read through an optional key the observation shows present: the
        -- object keeps the labels of its present slice.
        | .tag t q =>
          if BranchRefinement.excludesUndef o then optionals.findSearch? fun (k, f) =>
            if k == s then subtypeUsing G images (BranchRefinement.presentSlice G A f t q) B
            else none
          else none
        | .boolean _ => none) |>.orElse fun _ =>
        -- An object a cell fact is about keeps the labels its field's
        -- observed contents admit.
        cells.findSearch? fun fct =>
          if fct.slot == s then
            subtypeUsing G images (BranchRefinement.factSlice G A fct.field fct.contents.atomsView) B
          else none
    | none => subtypeUsing G images A B

/-- Known derivations by a key of their claims (the context's length and the
claimed type), each bucket in list order. Search only. -/
abbrev KnownIndex (ι : Type) := Std.HashMap UInt64 (List (Evidence ι))

@[nospecialize] def knownKey [Hashable ι] (j : Sequent ι) : UInt64 :=
  mixHash (hash j.context.length) (hash j.type)

@[nospecialize] def KnownIndex.of [Hashable ι] (known : List (Evidence ι)) : KnownIndex ι :=
  known.foldr (fun e m => let k := knownKey (claim e); m.insert k (e :: m.getD k [])) {}

/-- The first known derivation of `j`, read in its bucket. -/
@[nospecialize] def KnownIndex.find? [DecidableEq ι] [Hashable ι] (m : KnownIndex ι) (j : Sequent ι) :
    Option (Evidence ι) :=
  (m.getD (knownKey j) []).find? fun e => claim e == j

/-- Select effect evidence without changing the requested sequent. A precise
read/value rule may succeed when ordinary derivation search cannot. -/
@[nospecialize] def expressionEffectUsing [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (pool : List (Ty ι))
    (fuel : Nat) (j : Sequent ι) (k : HeapKnowledge.Knowledge)
    (suggestions : List (Sequent ι)) (known : KnownIndex ι)
    (codes : CodeEntry ι → Bool := fun _ => false) (aliases : List (ι × ι) := [])
    (checker : HeapExpressionRules.Checker G images := HeapExpressionRules.Checker.ordinary G images)
    (own? : Option (List (Ty ι)) := none)
    (admits? : Option (CallEffects.Effect → Tm → Bool) := none) :
    SearchM G (Option (Evidence ι) × HeapExpressionRules.StepEvidence ι × HeapKnowledge.Knowledge) := do
  -- A node's derivation is first sought among its own types: its claim and
  -- its context's, which are its operands' claims (or the types `own?`
  -- gives). The pool is consulted only where those leave a choice open. A
  -- construct signature stating a precondition is admitted where the step's
  -- knowledge establishes it.
  let admits := admits?.getD fun (eff : CallEffects.Effect) (t : Tm) =>
    PromiseCalls.preconditionHolds (HeapKnowledge.unguardedByTypes G j.context k) eff t
  let own := own?.getD (j.type :: j.context).eraseDups
  let ordinary ← (SearchM.orElse (SearchM.lift (CheckResult.fromOption (known.find? j))) fun _ =>
    (expressionWithUsing G images own suggestions aliases admits fuel j.context j.term j.type).orElse fun _ =>
      expressionWithUsing G images pool suggestions aliases admits fuel j.context j.term j.type).result
  let mut incomplete := ordinary.exhaustion
  let mut choices : List (HeapExpressionRules.StepEvidence ι) := []
  match j.term with
  | .var i =>
    if let some R := HeapExpressionRules.valuesAt G j.context k i then
      choices := [.knownValue i R]
  | .readAt fld (.var i) =>
    let cell := HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld
    choices := cell.toList.map fun C => .observedRead i C
    -- A read a live read link answers: the linked slot's value, at its type;
    -- first a slot read links leave from, so that a read of a longer path
    -- finds its next link (a path's witnesses, HOST-FAMILIES.md, "Entries").
    let onward := fun (y : Nat) => k.links.any fun g => g.cell == y && !g.alias
    for g in k.links.filter (onward ·.value) ++ k.links.filter (!onward ·.value) do
      if (HeapLinks.aliases k.links i).contains g.cell && g.field == fld && !g.alias then
        if let some B := j.context[g.value]? then
          let compared ← (subtypeUsing G images B j.type).result
          incomplete := incomplete <|> compared.exhaustion
          if let some p := compared.value then
            choices := choices ++ [.linkedRead i g.value p]
    -- Read at the fixed contract once, then try each answer the location's
    -- facts give: a nullish exclusion's, and an observed tag's.
    if let some Ref := j.context[i]? then
      let observed := cell.toList.flatMap (·.unitTags)
      let answers := (([Tag.isUndef, .isNul, .isNullish].map (·, false)) ++ [(Tag.truthy, true), (Tag.truthy, false)] ++
        observed).eraseDups.filter fun (t, q) => cell.any (·.answers t q)
      if !answers.isEmpty then
        -- The contract the read is typed at: the record's field, or a
        -- dictionary's index, with `undefined` where the key is absent.
        let contract : Option (Ty ι) := match expand G Ref with
          | [.refs fs _ vs _ _ _ _] => if HeapExpressionRules.fieldOperand (expand G Ref) fld then (Stored.views fs).lookup fld <|> vs.lookup fld else none
          -- A union of records each fixing the field: the union of their
          -- fields' types, which a read of the union gives.
          | cs@(_ :: _ :: _) =>
            if HeapExpressionRules.fieldOperand cs fld then
              (cs.foldlM (m := Option) (fun (acc : Std.HashSet ι × Array ι) c => match c with
                | PositiveNormalization.Clause.refs fs _ vs _ _ _ _ => ((Stored.views fs).lookup fld <|> vs.lookup fld).map fun (T : Ty ι) =>
                    T.foldl (fun (seen, out) l => if seen.contains l then (seen, out) else (seen.insert l, out.push l)) acc
                | _ => none) ({}, #[])).map (fun p => p.2.toList)
            else none
          | [.dict _ _ _ ds _ _ _ cs _] =>
            if HeapExpressionRules.optionalOperand (expand G Ref) fld then
              -- The graph's `undefined` row, among the labels the search knows.
              let undef := (j.type :: own ++ pool).findSome? fun T => T.find? fun l =>
                G.plain l && match G l with | [.undef] => true | _ => false
              match ((ds ++ cellViews cs).find? (HeapExpressionRules.stringIndex · fld)), undef with
              | some d, some u => some (u :: d.2).eraseDups
              | _, _ => none
            else none
          | _ => none
        if let some C := contract then
            -- A dictionary's read finds `undefined` where the key is absent:
            -- its row is searched beside the contract.
            let undefs := C.filterMap fun l => match G l with | [.undef] => some [l] | _ => none
            let searched ← (expressionWithUsing G images (C :: undefs ++ own) suggestions aliases admits fuel j.context j.term C).result
            incomplete := incomplete <|> searched.exhaustion
            if let some e := searched.value then
              for (tag, q) in answers do
                let compared ← (subtypeUsing G images (BranchRefinement.tagSlice G C tag q) j.type).result
                incomplete := incomplete <|> compared.exhaustion
                match compared.value with
                | some p => choices := choices ++ [.slicedRead tag q i e p]
                | none =>
                  if (tag == .isArray && q && BranchRefinement.arraySlice G C j.type) ||
                      BranchRefinement.sourceSlice G C j.type tag q then
                    choices := choices ++ [.slicedRead tag q i e {}]
  | .writeAt _ (.var a) (.setElem (.readAt _ (.var _)) (.var i) (.var v)) =>
    -- A write at a run-time index: the value's type below the array's
    -- element type (`IndexWrites.boundedWriteCheck`).
    if let (some R, some V) := (j.context[a]?, j.context[v]?) then
      if let some E := IndexWrites.writableElement G R then
        let compared ← (subtypeUsing G images V E).result
        incomplete := incomplete <|> compared.exhaustion
        if let some p := compared.value then
          choices := choices ++ [.boundedWrite a i v p]
  | .elemAt (.readAt f (.var a)) (.num b) =>
    if ordinary.value.isNone && f == arraySpineKey then
      if let (some R, some idx) := (j.context[a]?, indexOfBits b) then
        if IndexWrites.constLengthBound k a idx then
          if let some E := IndexWrites.readableElement G R (some idx) then
            let compared ← (subtypeUsing G images E j.type).result
            incomplete := incomplete <|> compared.exhaustion
            if let some p := compared.value then
              choices := choices ++ [.boundedRead a 0 p]
  | .elemAt (.readAt f (.var a)) (.var i) =>
    if ordinary.value.isNone && f == arraySpineKey then
      if IndexWrites.bounded k a i true then
        if let some R := j.context[a]? then
          if let some E := IndexWrites.readableElement G R none then
            let compared ← (subtypeUsing G images E j.type).result
            incomplete := incomplete <|> compared.exhaustion
            if let some p := compared.value then
              choices := choices ++ [.boundedRead a i p]
  | _ => pure ()
  if let some e := ordinary.value then
    match j.term with
    | .readAt fld (.var i) =>
      if let some Ref := j.context[i]? then
        if HeapExpressionRules.fieldOperand (expand G Ref) fld ||
            HeapExpressionRules.optionalOperand (expand G Ref) fld then
          choices := choices ++ [.typedRead i e]
    | .makeAt .. | .merge .. | .makeKey .. | .arrLit .. =>
      choices := choices ++ [.allocated e]
    | .writeAt _ (.var i) (.var v) =>
      choices := choices ++ [.written i v (HeapExpressionRules.valuesAt G j.context k v) e]
    | _ => pure ()
    choices := choices ++ [.created e,.pure e,.reading e,.ordinary e]
  let sums ← currentSummaries
  for effect in choices do
    let checked := checker.select j k effect codes sums
    incomplete := incomplete <|> checked.exhaustion
    if let some out := checked.value then
      -- Effect evidence validates this header itself; an ordinary derivation
      -- is not required for the precise read/value alternatives.
      return (ordinary.value,effect,out)
  SearchM.lift ⟨none, incomplete⟩

/-- A continuation's destinations, in the order the edges are numbered: the
checker (`GraphCode`) and the diagnostics read them here. -/
def successors : Continuation → List Target
  | .ret => []
  | .bind t | .effect t => [t]
  | .branch y n | .branchBind y n | .tagBind _ y n => [y,n]

/-- The value of each slot whose type admits a single nullish or Boolean
literal, a fact the slot's type states (`typeValues`), kept where an edge
widens the slot's type: a guard's tag reads it (ARITHMETIC.md, "Guarded
clauses"). Untrusted: each edge is checked. -/
@[nospecialize] def withTagValues (G : NormalGraph ι) (Γ : List (Ty ι)) (k : HeapKnowledge.Knowledge) :
    HeapKnowledge.Knowledge :=
  -- A slot of one label of one literal clause is read.
  let candidate := fun (i : Nat) => match Γ[i]? with
    | some [l] => match G l with
      | [.nul] | [.undef] | [.boolLit _] => true
      | _ => false
    | _ => false
  let tagged := (List.range Γ.length).filterMap fun i => if !candidate i then none else
    (HeapExpressionRules.typeValues G Γ i).bind fun V =>
      if HeapKnowledge.onlyTag V .null || HeapKnowledge.onlyTag V .undef ||
          HeapKnowledge.onlyTag V .tru || HeapKnowledge.onlyTag V .fls then some (⟨i, V, valueField⟩ : HeapFacts.Fact)
      else none
  if tagged.isEmpty then k else { k with values := tagged ++ k.values }

@[nospecialize] def edgeKnowledge (G : NormalGraph ι) (Γ : List (Ty ι)) (k0 : HeapKnowledge.Knowledge) (cont : Continuation) (index : Nat) :
    HeapKnowledge.Knowledge :=
  let k := withTagValues G Γ k0
  match cont with
  | .effect _ => HeapKnowledge.dropResult k
  | .branch _ _ => HeapKnowledge.dropResult (HeapKnowledge.promoteTruthy k 0 (index == 0))
  | .branchBind _ _ => HeapKnowledge.observeTyped G Γ k 0 (.boolean (index == 0))
  | .tagBind t _ _ => HeapKnowledge.observeTyped G Γ k 0 (.tag t (index == 0))
  | _ => k

/-- What a node's expression yields: a call at a promise signature, its
promise; a slot read, the slot's implications; a tag test read as a Boolean,
where it passes, its slot's slice, or, where the slice is the slot's whole
type, a type of the pool the test decides. Untrusted: the checker decides. -/
@[nospecialize] def nodeYields [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (pool : List (Ty ι)) (Γ : List (Ty ι))
    (implies : List (PromiseCalls.Implication ι)) (e : Evidence ι)
    (out k : HeapKnowledge.Knowledge) : StateM (Answered G) (List (PromiseCalls.Yield ι)) :=
  match PromiseCalls.promiseOf G e with
  | some (effect, a, T) =>
    if [HeapExpressionRules.ordinaryOutput k, PromiseCalls.promiseOutput effect k].any fun o =>
        out == o || out == HeapExpressionRules.withStable G Γ k o then
      pure [{ conditional := match effect.promise with | some (.guards _) => true | _ => false, target := a, type := T }]
    else pure []
  | none =>
    match (claim e).term with
    | .var i => pure (implies.filterMap fun x =>
        if x.test == i then some { conditional := true, target := x.target, type := x.type } else none)
    | .ite (.test tag (.var i)) .tru .fls => do
      let ys ← tested i tag true
      let zs ← throughFields i tag true
      let ns ← memberYields [tag] i [false]
      pure (fewestLast (ys ++ zs) ++ ns)
    | .ite (.test tag (.var i)) .fls .tru => do
      let ys ← tested i tag false
      let zs ← throughFields i tag false
      pure (fewestLast (ys ++ zs))
    | .arith .eq (.var i) (.var j) => do
      let a ← compared i j
      let b ← compared j i
      pure (a ++ b)
    | t => match PromiseCalls.memberParts t with
      | some (ts, i) => if PromiseCalls.isMemberOn ts i t then memberYields ts i [true, false] else pure []
      | none => pure []
where
  /-- A strict comparison's yields about slot `a`
  (`PromiseCalls.comparisonYield`): a membership test's, against the tags
  of `b`'s type where it answers `true` and against `b`'s singleton where it
  answers `false`; where the tags leave `a`'s whole type, `b`'s type, which
  each tag's own rule may give (a family against its singletons). -/
  compared (a b : Nat) : StateM (Answered G) (List (PromiseCalls.Yield ι)) := do
    match Γ[b]? with
    | none => pure []
    | some B =>
      let yes ← match PromiseCalls.equalityTags G B with
        | some ts => do
          let ys ← memberYields ts a [true]
          let family : List (PromiseCalls.Yield ι) := match Γ[a]? with
            | some A =>
              if A != B && !ts.isEmpty && PromiseCalls.memberSlotSlice G A ts true == A &&
                  ts.all (fun t => BranchRefinement.checkObservedSubUsing G images A B (.tag t true) {}) then
                [{ conditional := true, target := a, type := B, evidence := some {} }]
              else []
            | none => []
          pure (family ++ ys)
        | none => pure []
      let no ← match PromiseCalls.singletonTag G B with
        | some t => memberYields [t] a [false]
        | none => pure []
      pure (yes ++ no)
  /-- A membership test's yields (`PromiseCalls.memberYield`): for each
  answer, the tested slot's type and the objects' a current read link says
  its value was read from, as the answer leaves them, where it leaves less;
  each yield's type is its slice, which the empty choices relate to itself
  without a search. -/
  memberYields (ts : List Tag) (i : Nat) (answers : List Bool) : StateM (Answered G) (List (PromiseCalls.Yield ι)) := do
    let slot ← answers.filterMapM fun q => match Γ[i]? with
      | none => pure none
      | some A =>
        let sliced := PromiseCalls.memberSlotSlice G A ts q
        if sliced == A then pure none else
        pure (some { conditional := q, onFalse := !q, target := i, type := sliced, evidence := some {} })
    let fields ← (answers.flatMap fun q => k.links.map (q, ·)).filterMapM fun (q, g) =>
      if g.alias || g.optional || g.value != i then pure none else
        match Γ[g.cell]? with
        | none => pure none
        | some A => do
          -- A partly covered arm is read at a label of the pool its
          -- record restricts to (member-split): the claims name it.
          let sliced ← fieldSliceS G A g.field ts q (keepFirst {} pool.flatten).2.toList
          if sliced == A then pure none else
          pure (some { conditional := q, onFalse := !q, target := g.cell, type := sliced, evidence := some {} })
    pure (fewestLast (slot ++ fields))
  /-- The edge sets each slot an alias link relates to every yield of its
  class, in order: a slice of fewer labels last, the one the edge keeps. -/
  fewestLast (ys : List (PromiseCalls.Yield ι)) : List (PromiseCalls.Yield ι) :=
    ys.mergeSort fun a b => a.type.length ≥ b.type.length
  /-- The objects a current read link says the tested slot's value was read
  from: each at the arms whose field answers the test so. -/
  throughFields (i : Nat) (tag : Tag) (q : Bool) : StateM (Answered G) (List (PromiseCalls.Yield ι)) :=
    k.links.filterMapM fun g =>
      if g.alias || g.optional || g.value != i then pure none else
        match Γ[g.cell]? with
        | none => pure none
        | some A =>
          let sliced := BranchRefinement.fieldSlice G A g.field tag q
          if sliced == A then pure none else do
          let r ← (subtypeUsing G images sliced sliced).toState
          pure (r.value.map fun p => { conditional := true, target := g.cell, type := sliced, evidence := some p })
  tested (i : Nat) (tag : Tag) (q : Bool) : StateM (Answered G) (List (PromiseCalls.Yield ι)) :=
    match Γ[i]? with
    | some A =>
      let sliced := BranchRefinement.tagSlice G A tag q
      -- Read only where the test's slice is the slot's whole type.
      let decided := fun (_ : Unit) => (pool.filter fun B => !B.isEmpty && BranchRefinement.tagMember G B tag q).foldl
        (fun best B => match best with
          | some b => if B.length < b.length then some B else best
          | none => some B) none
      -- A passed `Array.isArray` also drops the labels of no array or of
      -- indexed dictionaries (`arraySlice`).
      let arrays := sliced.filter fun a => !(G.plain a && G.builtins.isSome &&
        (G a).all fun c => tagClause .isArray c == some false || BranchRefinement.indexedDict c)
      if tag == .isArray && q && arrays != sliced && BranchRefinement.arraySlice G A arrays then
        pure [{ conditional := true, target := i, type := arrays, evidence := some {} }]
      else
      -- `k in x` holding: a claimed type strictly promoting `k` to present on
      -- `sliced` (`presentKey`, `promotes`), excluding `sliced` itself and
      -- supertypes already weaker than `sliced` without promotion. Checked
      -- before `setSlice`, which `sliced` itself satisfies.
      let decided := fun (_ : Unit) => decided () <|> (pool.filter fun B => !B.isEmpty &&
        BranchRefinement.presentKey tag q (BranchRefinement.promotes G sliced B) &&
        !(expand G sliced).all fun c => (expand G B).any fun d => BranchRefinement.weaker d c).foldl (fun best B => match best with
          | some b => if B.length < b.length then some B else best
          | none => some B) none
      -- A tag set the test splits: a claimed type holding the elements it
      -- leaves.
      let decided := fun (_ : Unit) => decided () <|> (pool.filter fun B => !B.isEmpty &&
        BranchRefinement.setSlice G A B tag q).foldl (fun best B => match best with
          | some b => if B.length < b.length then some B else best
          | none => some B) none
      -- `unknown`'s kinds the test leaves: a claimed type holding them.
      let decided := fun (_ : Unit) => decided () <|> (pool.filter fun B => !B.isEmpty &&
        BranchRefinement.sourceSlice G A B tag q).foldl (fun best B => match best with
          | some b => if B.length < b.length then some B else best
          | none => some B) none
      match (if sliced != A then none else decided ()) with
      | some B => pure [{ conditional := true, target := i, type := B, evidence := some {} }]
      | none => do
        let r ← (subtypeUsing G images sliced sliced).toState
        pure (match r.value with
          | some p => [{ conditional := true, target := i, type := sliced, evidence := some p }]
          | none => [])
    | none => pure []

/-- What a node's test yields about each slot it speaks of, at that slot's
own slice, a slice the test leaves unchanged included: the tested slot, and
each object a current read link says its value was read from. An edge
spreads each yield over the slots the alias links relate to its target.
The producer tries bounded selections and orderings against the edge
obligations. Untrusted: the checker decides. -/
@[nospecialize] def sliceYields [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (pool : List (Ty ι)) (Γ : List (Ty ι)) (e : Evidence ι)
    (k : HeapKnowledge.Knowledge) : StateM (Answered G) (List (PromiseCalls.Yield ι)) :=
  match PromiseCalls.promiseOf G e with
  | some _ => pure []
  | none =>
    match (claim e).term with
    | .ite (.test tag (.var i)) .tru .fls => do
      return (← tagged i tag true) ++ (← membership [tag] i [false])
    | .ite (.test tag (.var i)) .fls .tru => tagged i tag false
    | t => match PromiseCalls.memberParts t with
      | some (ts, i) => if PromiseCalls.isMemberOn ts i t then membership ts i [true, false] else pure []
      | none => pure []
where
  /-- The read links whose value is slot `i`'s. -/
  reads (i : Nat) : List HeapLinks.Link :=
    k.links.filter fun g => !g.alias && !g.optional && g.value == i
  /-- A conditional yield at `j` of `sliced`, by a subtype choice of it. -/
  sliceAt (j : Nat) (sliced : Ty ι) : StateM (Answered G) (Option (PromiseCalls.Yield ι)) := do
    match Γ[j]? with
    | none => pure none
    | some _ => do
      let r ← (subtypeUsing G images sliced sliced).toState
      pure (r.value.map fun p => { conditional := true, target := j, type := sliced, evidence := some p })
  tagged (i : Nat) (tag : Tag) (q : Bool) : StateM (Answered G) (List (PromiseCalls.Yield ι)) := do
    let slot ← sliceAt i (BranchRefinement.tagSlice G (Γ[i]?.getD []) tag q)
    let fields ← (reads i).filterMapM fun g =>
      sliceAt g.cell (BranchRefinement.fieldSlice G (Γ[g.cell]?.getD []) g.field tag q)
    pure (slot.toList ++ fields)
  membership (ts : List Tag) (i : Nat) (answers : List Bool) : StateM (Answered G) (List (PromiseCalls.Yield ι)) := do
    let yieldAt := fun (j : Nat) (q : Bool) (sliced : Ty ι) =>
      match Γ[j]? with
      | some _ =>
        some ({ conditional := q, onFalse := !q, target := j, type := sliced, evidence := some {} } : PromiseCalls.Yield ι)
      | none => none
    let slots := answers.filterMap fun q => yieldAt i q (PromiseCalls.memberSlotSlice G (Γ[i]?.getD []) ts q)
    let fields ← (answers.flatMap fun q => (reads i).map (q, ·)).filterMapM fun (q, g) => do
      let sliced ← fieldSliceS G (Γ[g.cell]?.getD []) g.field ts q (keepFirst {} pool.flatten).2.toList
      pure (yieldAt g.cell q sliced)
    pure (slots ++ fields)

/-- An edge's implications in the target's slots: each the source states, at
every pair of target slots the mapping reads it from. -/
@[nospecialize] def projectImplications (xs : List (PromiseCalls.Implication ι))
    (m : PointClaims.Mapping) (width : Nat) : List (PromiseCalls.Implication ι) :=
  if xs.isEmpty then [] else
  let slots := (List.range width).map fun i => (i, PointClaims.slot m i)
  slots.flatMap fun (t, sourceTest) =>
    -- The implications testing the slot, read for each target slot.
    let tested := xs.filter fun x => x.test == sourceTest
    if tested.isEmpty then [] else
    slots.filterMap fun (a, sourceTarget) =>
      (tested.find? fun x => x.target == sourceTarget).map fun x => ⟨t, a, x.type⟩

/-- What every predecessor of a merge establishes, in the merge's slots: an
implication one of them states, at the union of the types each states or
justifies by its own type of the target slot, or by never holding `true` in
the tested slot; dropped where one justifies it no way. Where an edge's
tested slot never holds `true` (a `false` arm of `g(x) && e`), each other
slot is a candidate too, kept where the union of what the other edges hold
there leaves out a label of the merge's own claim of the slot (`target`): a
constant holding the condition's value implies what the other arms narrow. -/
def meetImplications [DecidableEq ι] (G : NormalGraph ι)
    (edges : List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping))
    (width : Nat) (target : List (Ty ι) := []) : List (PromiseCalls.Implication ι) :=
  let projected := edges.map fun (Γ, xs, m) => (Γ, m, projectImplications xs m width)
  let vacuous := fun (Γ : List (Ty ι)) (m : PointClaims.Mapping) (t : Nat) =>
    (Γ[PointClaims.slot m t]?).any (BranchRefinement.impossible G · (.boolean true))
  let stated := (projected.flatMap fun (_, _, xs) => xs.map fun x => (x.test, x.target)).eraseDups
  -- A tested slot the merge claims at both Booleans, never `true` on some
  -- edge and possibly `true` on another.
  let boolean := fun (t : Nat) => (target[t]?).any fun A =>
    !BranchRefinement.impossible G A (.boolean true) && !BranchRefinement.impossible G A (.boolean false)
  let tests := ((List.range width).filter fun t => boolean t &&
    projected.any (fun (Γ, m, _) => vacuous Γ m t) && projected.any (fun (Γ, m, _) => !vacuous Γ m t))
  let inferred := (tests.flatMap fun t => ((List.range width).filter (· != t)).map (t, ·)).filter
    (!stated.contains ·)
  let meet := fun (t, a) => do
    let types ← projected.mapM fun (Γ, m, xs) =>
      match xs.find? (fun x => x.test == t && x.target == a) with
      | some x => some x.type
      | none => if vacuous Γ m t then some [] else Γ[PointClaims.slot m a]?
    return (⟨t, a, types.flatten.eraseDups⟩ : PromiseCalls.Implication ι)
  stated.filterMap meet ++ inferred.filterMap fun (t, a) => do
    let x ← meet (t, a)
    let A ← target[a]?
    if x.type.isEmpty || A.all x.type.contains then none else some x

/-- A node's evidence at its expression's derivation and the yields chosen
for it: its edges, its handler and, at a return under a promise goal, the
promise's evidence. -/
@[nospecialize] def produceNodeAt [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (pool : List (Ty ι)) (l : Nat) (node : Node) (claims : Array (PointClaim ι))
    (stored : HeapKnowledge.Knowledge) (c : PointClaim ι) (derivation : Option (Evidence ι)) (effect : HeapExpressionRules.StepEvidence ι)
    (out : HeapKnowledge.Knowledge) (implies : List (PromiseCalls.Implication ι)) (arguments : List Nat)
    (goal : ControlFlow.Goal ι) (ys : List (PromiseCalls.Yield ι)) : ProduceM G (NodeEvidence ι) := do
  -- The output is stored in its normal form at the output's contexts where
  -- the computed output establishes it, and the node's edges read it
  -- expanded, as the checker does (`ControlFlow.outFacts`).
  let sets := HeapKnowledge.typeSets G c.context
  let outCtx : KnowledgeNormal.Ctx := HeapKnowledge.setsCtx sets 1
  let normal := KnowledgeNormal.normFast outCtx out
  -- Return guards consume singleton tags even when the input context also
  -- entails them. The output checker validates every retained value fact.
  let storedOut := { normal with values := (normal.values ++ out.values.filter fun f =>
    HeapKnowledge.onlyTag f.contents .null || HeapKnowledge.onlyTag f.contents .undef ||
    HeapKnowledge.onlyTag f.contents .tru || HeapKnowledge.onlyTag f.contents .fls).eraseDups }
  let out := KnowledgeExpand.expandLinks outCtx storedOut
  let unconditional := PromiseCalls.yieldFacts ys false
  let conditional := PromiseCalls.yieldFacts ys true
  let refine := fun Γ facts shift => PromiseCalls.refineBy G Γ facts shift
  -- An edge's refinement reaches the slots its knowledge's aliases relate.
  let pushedRefine := fun facts => PromiseCalls.refineBy G (c.type :: c.context)
    (PromiseCalls.aliasFacts out.links facts 1) 0
  let keptRefine := fun facts => PromiseCalls.refineBy G c.context
    (PromiseCalls.aliasFacts (HeapKnowledge.dropResult out).links facts 0) 0
  let target := fun (Γ : List (Ty ι)) (t : Target) (index : Nat) => (do
    let searched ← searchIn (edgeUsing G images claims Γ t)
    match searched.value with
    | some p => pure p
    | none => throw (match searched.exhaustion with
      | some stop => Failure.exhaustedEdge l t.label index stop
      | none => Failure.edge l t.label index) : ProduceM G (EdgeEvidence ι))
  let branchTarget := fun (Γ : List (Ty ι)) o (t : Target) (index : Nat) => (do
    let searched ← searchIn (edgeUsing G images claims Γ t (some (0, o)) (readFields out 0) (optionalFields out 0)
      (HeapKnowledge.aliasCells (HeapKnowledge.observeTyped G Γ out 0 o)))
    match searched.value with
    | some p => pure p
    | none => throw (match searched.exhaustion with
      | some stop => Failure.exhaustedEdge l t.label index stop
      | none => Failure.edge l t.label index) : ProduceM G (EdgeEvidence ι))
  let ps ← (match node.continuation with
    | .ret => pure []
    | .bind t => (target (pushedRefine unconditional) t 0).map (fun p => [p])
    | .effect t => (target (keptRefine unconditional) t 0).map (fun p => [p])
    | .branch y n => (target (keptRefine conditional) y 0).bind (fun py =>
        (target (keptRefine unconditional) n 1).map (fun pn => [py,pn]))
    | .branchBind y n => (branchTarget (pushedRefine conditional) (.boolean true) y 0).bind (fun py =>
        (branchTarget (pushedRefine (PromiseCalls.yieldFacts ys false true)) (.boolean false) n 1).map (fun pn => [py,pn]))
    | .tagBind t y n => (branchTarget (pushedRefine
        (PromiseCalls.yieldFacts ys (ControlFlow.truthyBoolean G t c.type))) (.tag t true) y 0).bind (fun py =>
        (branchTarget (pushedRefine unconditional) (.tag t false) n 1).map (fun pn => [py,pn])) : ProduceM G (List (EdgeEvidence ι)))
  -- A handler receives the thrown value at a type admitting every value: the
  -- type its target states for the slot it lands in, else one from the pool.
  let hd ← (match node.handler with
    | none => pure none
    | some t => do
      let landing := ((claims[t.label]?).toList.flatMap fun tc =>
        (List.range tc.context.length).filterMap fun i =>
          if PointClaims.slot t.mapping i == 0 then tc.context[i]? else none)
      let searched ← searchIn ((landing ++ pool).findSearch? fun T =>
        if ControlFlow.admitsAll G T then (edgeUsing G images claims (T :: c.context) t).map (T, ·) else none)
      match searched.value with
      | some x => pure (some x)
      | none => throw (match searched.exhaustion with
        | some stop => .exhaustedEdge l t.label (successors node.continuation).length stop
        | none => .edge l t.label (successors node.continuation).length)
    : ProduceM G (Option (Ty ι × EdgeEvidence ι)))
  -- A return under a promise goal: evidence that the argument, as the yields
  -- leave it, is within the promise.
  let within := fun (facts : List (Nat × Ty ι)) (T : Ty ι) =>
    (arguments.findSomeM? fun p => match (refine c.context facts 0)[p]? with
      | some B => do
        let r ← searchIn (subtypeUsing G images B T)
        pure (r.value.map (p, ·))
      | none => pure none : ProduceM G (Option (Nat × PositiveCertificates.SubtypeChoices ι)))
  let promise ← match node.continuation, goal with
    | .ret, .guards T _ => if BranchRefinement.impossible G c.type (.boolean true) then pure none else within conditional T
    | .ret, .asserts T _ => within unconditional T
    | _, _ => pure none
  -- Every step with a proof was built from the ordinary derivation
  -- (`expressionEffectUsing`), so the step's proof is that derivation: the
  -- node references it rather than repeating it.
  let (ordinary, sequent) : Option (ControlFlow.OrdinaryEvidence ι) × Option (Sequent ι) :=
    match derivation, effect.proof? with
    | some _, some _ => (some .effect, none)
    | some e, none => (some (.proof e), none)
    | none, some _ => (none, none)
    | none, none => (none, some ⟨c.context, node.expression, c.type⟩)
  let evidence : NodeEvidence ι := {ordinary, sequent, edges := ps, knowledge := stored, effect := some effect, output := storedOut, handler := hd}
  return { evidence with implies := implies, yields := ys, arguments := arguments, promise := promise }

@[nospecialize] def produceNode [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (pool : List (Ty ι))
    (fuel l : Nat) (node : Node) (claims : Array (PointClaim ι))
    (stored : HeapKnowledge.Knowledge) (suggestions : List (Sequent ι)) (known : KnownIndex ι)
    (codes : CodeEntry ι → Bool := fun _ => false) (aliases : List (ι × ι) := [])
    (checker : HeapExpressionRules.Checker G images := HeapExpressionRules.Checker.ordinary G images)
    (implies : List (PromiseCalls.Implication ι) := []) (arguments : List Nat := [])
    (goal : ControlFlow.Goal ι := .plain []) :
    ProduceM G (NodeEvidence ι) := do
  let some c := claims[l]? | throw .claimCount
  -- The node's rules read the stored knowledge expanded, as the checker does
  -- (`ControlFlow.entryFacts`).
  let k := KnowledgeExpand.expandLinks (KnowledgeExpand.ctxOf G c.context) stored
  let searched ← searchIn (expressionEffectUsing G images pool fuel ⟨c.context,node.expression,c.type⟩ k suggestions
    known codes aliases checker)
  let some (derivation,effect,out) := searched.value | throw (match searched.exhaustion with
    | some stop => .exhaustedExpression l stop
    | none => .expression l)
  let e := derivation.getD (.node ⟨c.context,node.expression,c.type⟩ .var [])
  let found ← stateIn (nodeYields G images pool c.context implies e out k)
  -- Every candidate is checked against the node's edge obligations. Retry
  -- only a bounded number; label counts do not order semantic precision.
  let attempt := produceNodeAt G images pool l node claims stored c derivation effect out implies arguments goal
  tryCatch (attempt found) fun err => do
    let sliced ← stateIn (sliceYields G images pool c.context e k)
    let same := fun (a b : PromiseCalls.Yield ι) =>
      a.target == b.target && a.conditional == b.conditional &&
        a.onFalse == b.onFalse && a.type == b.type
    let choices := (found ++ sliced).foldl (fun ys y =>
      if ys.any (same y) then ys else ys ++ [y]) []
    if choices.isEmpty then throw err
    let edge := match err with
      | .edge _ _ i | .exhaustedEdge _ _ i _ => (successors node.continuation)[i]?
      | _ => none
    let pushed := match node.continuation with
      | .effect _ | .branch .. => false
      | _ => true
    let links := if pushed then out.links else (HeapKnowledge.dropResult out).links
    -- Prefer a yield whose alias-expanded fact discharges a demanded slot
    -- on the failing edge. Subtyping, rather than cardinality, ranks it.
    let useful ← choices.filterM fun y => do
      let some t := edge | pure false
      let some tc := claims[t.label]? | pure false
      let facts := PromiseCalls.aliasFacts links [(y.target, y.type)] (if pushed then 1 else 0)
      tc.context.zipIdx.anyM fun (T, i) => do
        let some A := facts.lookup (PointClaims.slot t.mapping i) | pure false
        let r ← searchIn (subtypeUsing G images A T)
        pure r.value.isSome
    let ordered := useful ++ choices.filter (fun y => !useful.any (same y))
    let candidates := [choices, choices.reverse] ++
      (ordered.take 8).flatMap fun y =>
        [choices.filter (fun z => !same z y) ++ [y], [y]]
    let rec retry : List (List (PromiseCalls.Yield ι)) → ProduceM G (NodeEvidence ι)
      | [] => attempt []
      | ys :: rest => tryCatch (attempt ys) fun _ => retry rest
    retry (candidates.take 18)

/-- The implications a source node carries on its edge of `cont` numbered
`index`, and the context, refined by its yields, they are checked in. -/
def edgeImplicationsOf [DecidableEq ι] [Hashable ι] (G : NormalGraph ι) (previous : NodeEvidence ι)
    (cont : Continuation) (o : HeapKnowledge.Knowledge := ControlFlow.outFacts G previous) :
    List (PromiseCalls.Implication ι) :=
  -- `PromiseCalls.aliasImplications`, its repeats dropped by hash.
  (keepFirst {} (PromiseCalls.aliasImplicationsAll (edgeFactsOf o cont).links (match cont with
    | .effect _ | .branch _ _ => previous.implies
    | _ => PromiseCalls.edgeImplications previous.implies previous.yields true))).2.toList
where
  /-- The knowledge an edge's implications and argument slots are carried by,
  as the checker reads it (`ControlFlow.carries`), from the source's output
  as its edges read it (`ControlFlow.outFacts`). -/
  edgeFactsOf (o : HeapKnowledge.Knowledge) : Continuation → HeapKnowledge.Knowledge
    | .effect _ | .branch _ _ => HeapKnowledge.dropResult o
    | _ => o

/-- The slots of a node's edge holding the promised argument, in the source's
slots, its knowledge's aliases included. -/
def edgeArgumentsOf [DecidableEq ι] (G : NormalGraph ι) (previous : NodeEvidence ι) (node : Node)
    (o : HeapKnowledge.Knowledge := ControlFlow.outFacts G previous) : List Nat :=
  PromiseCalls.aliasSources (edgeImplicationsOf.edgeFactsOf o node.continuation).links
    (match node.continuation with
     | .effect _ | .branch _ _ => previous.arguments
     | _ => ControlFlow.pushedSources previous.arguments (ControlFlow.aliasedRead previous.arguments node.expression))

/-- An edge's argument slots in the target's: each slot whose mapping reads
one holding it. -/
def projectArguments (sources : List Nat) (m : PointClaims.Mapping) (width : Nat) : List Nat :=
  (List.range width).filter fun i => sources.contains (PointClaims.slot m i)

def edgeContextOf [DecidableEq ι] (G : NormalGraph ι) (previous : NodeEvidence ι) (cont : Continuation) (index : Nat)
    (o : HeapKnowledge.Knowledge := ControlFlow.outFacts G previous) : List (Ty ι) :=
  let Γ := (claim previous.expression).context
  let A := (claim previous.expression).type
  let facts := fun answered => PromiseCalls.yieldFacts previous.yields answered
  let pushed := fun fs => PromiseCalls.refineBy G (A :: Γ) (PromiseCalls.aliasFacts o.links fs 1) 0
  let kept := fun fs => PromiseCalls.refineBy G Γ
    (PromiseCalls.aliasFacts (HeapKnowledge.dropResult o).links fs 0) 0
  match cont with
  | .bind _ => pushed (facts false)
  | .tagBind t _ _ => pushed (facts (index == 0 && ControlFlow.truthyBoolean G t A))
  | .effect _ => kept (facts false)
  | .branch _ _ => kept (facts (index == 0))
  | .branchBind _ _ => pushed (PromiseCalls.yieldFacts previous.yields (index == 0) (index != 0))
  | .ret => Γ

/-- The slots holding the promised argument at each node: the goal's slot at
the entry, carried along every edge, a handler's included, to each slot whose
mapping reads one holding it, those every predecessor carries. Untrusted: the
checker follows each edge again. -/
@[nospecialize] def argumentSlots (P : Program) (claims : List (PointClaim ι)) (start : Nat)
    (slot : Option Nat) : List (List Nat) := Id.run do
  -- No promised argument seeds no slots: reads, pushes, edge mappings and
  -- predecessor intersections preserve the empty set; unreachable nodes
  -- also return it. Keep one entry per node without a propagation pass.
  if slot.isNone then return List.replicate P.length []
  -- `none`: not reached yet. Arrays: nodes are visited by label.
  let widths := (claims.map (·.context.length)).toArray
  let mut table : Array (Option (List Nat)) := Array.replicate P.length none
  table := table.set! start (some slot.toList)
  for _ in List.range (2 * P.length + 2) do
    let mut changed := false
    for (node, l) in P.zipIdx do
      let some here := table.getD l none | continue
      let edges := (successors node.continuation).zipIdx.map (fun (t, _) =>
          (t, match node.continuation with | .effect _ | .branch _ _ => false | _ => true)) ++
        node.handler.toList.map (fun t => (t, true))
      for (t, pushed) in edges do
        let sources := if pushed then ControlFlow.pushedSources here (ControlFlow.aliasedRead here node.expression)
          else here
        let width := widths.getD t.label 0
        let carried := match t.mapping with
          | none => (List.range width).filter sources.contains
          | some slots => ((List.range width).zip (slots ++ List.replicate (width - slots.length) 0)).filterMap
              fun (i, s) => if sources.contains s then some i else none
        let current := table.getD t.label none
        let merged := match current with
          | none => some carried
          | some old => some (old.filter carried.contains)
        if merged != current then
          table := table.set! t.label merged
          changed := true
    if !changed then break
  return table.toList.map fun x => x.getD []

/-- A candidate a search left out at a statement entry: the entry, the node
whose edge into it does not establish the candidate (the entry itself at the
graph's entry, whose assumed knowledge does not), and the candidate. -/
structure LeftOut where
  cut : Nat
  source : Nat
  fact : HeapKnowledge.IndexAtom
  deriving Repr, BEq

/-- The candidates `cs` at a statement entry, of knowledge `k`, that the edge
numbered `index` out of `previous`, the evidence of node `source`, into it at
`target` does not establish, as the checker reads that edge
(`ControlFlow.checkTargetResult`): each candidate an atom of `k`'s index facts
(`HeapKnowledge.indicesCheckWith`). An edge out of a context no environment
meets establishes every candidate. -/
@[nospecialize] def unestablished [DecidableEq ι] (G : NormalGraph ι) (previous : NodeEvidence ι) (source : Node)
    (index : Nat) (target : Target) (k : HeapKnowledge.Knowledge) (cs : List HeapKnowledge.Candidate) :
    List HeapKnowledge.Candidate :=
  let Γ := edgeContextOf G previous source.continuation index
  let unreachable := match source.continuation with
    | .tagBind tag _ _ => ControlFlow.branchUnreachable G Γ (.tag tag (index == 0))
    | .branchBind _ _ => ControlFlow.branchUnreachable G Γ (.boolean (index == 0))
    | _ => ControlFlow.unsatisfiable G Γ
  if unreachable then [] else
  let facts := edgeKnowledge G ((claim previous.expression).type :: (claim previous.expression).context)
    (ControlFlow.outFacts G previous) source.continuation index
  let a := HeapKnowledge.withTypedLinks G Γ (ControlFlow.withTypedCells G Γ k target.mapping facts)
  let cls := LinkClasses.closure a.links
  let M := Partitions.cls cls
  let gt := HeapKnowledge.GuardTagTable.ofKnowledge a
  let tags := gt.check
  let B := HeapKnowledge.bridgeOf a.links a.indices k.indices
  let m := target.mapping
  cs.filter fun
    | .index t => !(a.indices.any (fun s => HeapKnowledge.indexFollows M m s t) ||
      HeapKnowledge.linearFollows M m a.indices B t || HeapKnowledge.guardFollows M m a.links tags a.indices t ||
      HeapKnowledge.spineFollows M m a.links a.indices t || HeapKnowledge.guardBodyFollows M m a.indices t)
    | .link g => !HeapLinks.checkWith (LinkClasses.repIn cls) a.links [g] m

/-- A table by label of the first entry `xs` gives each label below `n`, as
`List.lookup` finds it. -/
def byLabel {α : Type} (n : Nat) (xs : List (Nat × α)) : Array (Option α) :=
  xs.reverse.foldl (fun acc (l, v) => if l < n then acc.set! l (some v) else acc) (Array.replicate n none)

/-- Whether an `IndexFact` contains a `.fieldRead` sub-fact. -/
def hasFieldRead : HeapKnowledge.IndexFact → Bool
  | .fieldRead .. => true
  | .either A B => hasFieldRead A || hasFieldRead B
  | .guarded _ _ _ B => hasFieldRead B
  | _ => false

/-- Hash table of non-alias, non-optional string read links `(rep c, f, rep v)`
under the alias representative map `rep`. -/
def fieldReadLinkSet (rep : Std.HashMap Nat Nat) (ls : HeapLinks.Links) :
    Std.HashSet (Nat × String × Nat) :=
  ls.foldl (init := {}) fun acc l =>
    if !l.alias && !l.optional then match l.field with
      | .str f => acc.insert (HeapLinks.repOf rep l.cell, f, HeapLinks.repOf rep l.value)
      | .sym _ => acc
    else acc

/-- O(1) syntactic/tag/link sufficiency check for an unconditional `IndexFact`
against a knowledge's index set `pSet`, optional precomputed `GuardTagTable`
`tags`, and optional representative-indexed read-link set `links`. -/
def factTrivialIn (pSet : Std.HashSet HeapKnowledge.IndexAtom)
    (tags : Option HeapKnowledge.GuardTagTable)
    (links : Option (Std.HashMap Nat Nat × Std.HashSet (Nat × String × Nat))) :
    HeapKnowledge.IndexFact → Bool
  | .either A B =>
      pSet.contains { fact := A } || pSet.contains { fact := B } ||
        factTrivialIn pSet tags links A || factTrivialIn pSet tags links B
  | .guarded s p t B =>
      (match tags with | some tg => tg.check s p t | none => false) ||
        (p.isEmpty && factTrivialIn pSet tags links B)
  | .fieldRead v c f =>
      pSet.contains { fact := .fieldRead v c f } ||
        match links with
        | some (rep, lset) => lset.contains (HeapLinks.repOf rep c, f, HeapLinks.repOf rep v)
        | none => false
  | F => pSet.contains { fact := F }

/-- O(1) syntactic/tag/link sufficiency check for an `IndexAtom` against `pSet`,
optional `GuardTagTable` `tags`, and optional read-link set `links`. -/
def atomTrivialIn (pSet : Std.HashSet HeapKnowledge.IndexAtom)
    (tags : Option HeapKnowledge.GuardTagTable)
    (links : Option (Std.HashMap Nat Nat × Std.HashSet (Nat × String × Nat)))
    (a : HeapKnowledge.IndexAtom) : Bool :=
  pSet.contains a || (a.cond.isNone && factTrivialIn pSet tags links a.fact)

/-- Insert `(score, entry)` into a descending-score list. -/
def insertByDesc {α : Type} (x : Nat × α) : List (Nat × α) → List (Nat × α)
  | [] => [x]
  | y :: ys => if x.1 ≥ y.1 then x :: y :: ys else y :: insertByDesc x ys

/-- Sort scored entries by descending score. -/
def sortByDesc {α : Type} : List (Nat × α) → List (Nat × α)
  | [] => []
  | x :: xs => insertByDesc x (sortByDesc xs)

/-- Collect whether `F` contains any guard, any non-empty path guard, and the
alias representatives of any empty-path guard slots it mentions. -/
def collectGuardNeed (rep : Std.HashMap Nat Nat) :
    HeapKnowledge.IndexFact → Bool × Bool × List Nat
  | .guarded s [] _ B =>
      let (_, hp, rs) := collectGuardNeed rep B
      (true, hp, HeapLinks.repOf rep s :: rs)
  | .guarded _ (_ :: _) _ _ => (true, true, [])
  | .either A B =>
      let (g1, p1, r1) := collectGuardNeed rep A
      let (g2, p2, r2) := collectGuardNeed rep B
      (g1 || g2, p1 || p2, r1 ++ r2)
  | _ => (false, false, [])

/-- Restrict `p.indices` before invoking `HeapKnowledge.indicesFilter` on `slow`:
drop unconditional non-contradictory `.guarded` atoms whose guard slot cannot
match any guard in `slow` (preserving `Holds` by `filter_holds`). -/
def narrowKnowledge (p : HeapKnowledge.Knowledge) (rep? : Option (Std.HashMap Nat Nat))
    (slow : List HeapKnowledge.IndexAtom) : HeapKnowledge.Knowledge :=
  let rep := rep?.getD {}
  let (hasGuarded, hasPathGuard, repList) := slow.foldl (init := (false, false, [])) fun (hg, hp, rs) a =>
    let (g, p', r) := collectGuardNeed rep a.fact
    (hg || g, hp || p', r ++ rs)
  if hasPathGuard then p
  else if !hasGuarded then
    { p with indices := p.indices.filter fun a =>
      !(a.cond.isNone && match a.fact with
        | .guarded _ _ _ B => !HeapKnowledge.impossibleFact B
        | _ => false) }
  else if rep?.isNone then p
  else
    let keepReps0 : Std.HashSet Nat := repList.foldl (·.insert ·) {}
    let sharedFields : Std.HashSet (Nat × String) := p.links.foldl (init := {}) fun acc l =>
      if !l.alias && !l.optional && keepReps0.contains (HeapLinks.repOf rep l.value) then
        match l.field with | .str f => acc.insert (HeapLinks.repOf rep l.cell, f) | .sym _ => acc
      else acc
    let keepReps := if sharedFields.isEmpty then keepReps0 else
      p.links.foldl (init := keepReps0) fun acc l =>
        if !l.alias && !l.optional then
          match l.field with
          | .str f => if sharedFields.contains (HeapLinks.repOf rep l.cell, f) then acc.insert (HeapLinks.repOf rep l.value) else acc
          | .sym _ => acc
        else acc
    { p with indices := p.indices.filter fun a =>
      !(a.cond.isNone && match a.fact with
        | .guarded s [] _ B => !HeapKnowledge.impossibleFact B && !keepReps.contains (HeapLinks.repOf rep s)
        | _ => false) }

/-- One step of fast candidate filtering against a precomputed projection tuple
`(p, pSet, tags, links)`: resolves trivial atoms in O(1) and calls
`HeapKnowledge.indicesFilter` only on the remaining candidates over a narrowed
view of `p`. -/
def filterOnePrepared (useCases : Bool)
    (cur : List HeapKnowledge.IndexAtom)
    (entry : HeapKnowledge.Knowledge × Std.HashSet HeapKnowledge.IndexAtom ×
      Option HeapKnowledge.GuardTagTable ×
      Option (Std.HashMap Nat Nat × Std.HashSet (Nat × String × Nat))) :
    List HeapKnowledge.IndexAtom :=
  if cur.isEmpty then [] else
  let (p, pSet, tags, links) := entry
  let (fast, slow) := cur.partition (atomTrivialIn pSet tags links)
  if slow.isEmpty then fast
  else
    let rep? : Option (Std.HashMap Nat Nat) := match tags, links with
      | some tg, _ => some tg.rep
      | none, some (r, _) => some r
      | none, none => none
    fast ++ HeapKnowledge.indicesFilter (narrowKnowledge p rep? slow) slow useCases

/-- Fast `HeapKnowledge.indicesFilter`: resolves atoms entailed syntactically,
by `GuardTagTable`, or by read links in O(1) and invokes
`HeapKnowledge.indicesFilter` only on the remaining candidates (skipping it
entirely when none remain). -/
def indicesFilterFast (p : HeapKnowledge.Knowledge) (cs : List HeapKnowledge.IndexAtom)
    (useCases : Bool := true) (tags? : Option HeapKnowledge.GuardTagTable := none) :
    List HeapKnowledge.IndexAtom :=
  if cs.isEmpty then [] else
  let pSet : Std.HashSet HeapKnowledge.IndexAtom := Std.HashSet.ofList p.indices
  let needTags := cs.any fun a => a.cond.isNone && match a.fact with | .guarded .. => true | _ => false
  let tags : Option HeapKnowledge.GuardTagTable :=
    if !needTags then none else some (tags?.getD (HeapKnowledge.GuardTagTable.ofKnowledge p))
  let needLinks := cs.any fun a => a.cond.isNone && hasFieldRead a.fact
  let rep := match tags with
    | some tg => tg.rep
    | none => if needLinks then HeapLinks.repMap (HeapLinks.classes p.links) else {}
  let links : Option (Std.HashMap Nat Nat × Std.HashSet (Nat × String × Nat)) :=
    if !needLinks then none else some (rep, fieldReadLinkSet rep p.links)
  filterOnePrepared useCases cs (p, pSet, tags, links)

/-- Filter `cs` across a list of prepared projections: resolves candidates
trivially entailed by every projection in O(1) (`allFast`), then orders the
projections by descending miss count on the remainder so doomed candidates are
eliminated on the earliest projections. -/
def filterPreparedAll (useCases : Bool)
    (prepared : List (HeapKnowledge.Knowledge × Std.HashSet HeapKnowledge.IndexAtom ×
      Option HeapKnowledge.GuardTagTable ×
      Option (Std.HashMap Nat Nat × Std.HashSet (Nat × String × Nat))))
    (cs : List HeapKnowledge.IndexAtom) : List HeapKnowledge.IndexAtom :=
  if cs.isEmpty then [] else
  match prepared with
  | [] => cs
  | [e] => filterOnePrepared useCases cs e
  | _ =>
    let (allFast, rest) := cs.partition fun a =>
      prepared.all fun (_, pSet, tg, links) => atomTrivialIn pSet tg links a
    if rest.isEmpty then allFast else
    let scored := prepared.map fun entry@(_, pSet, tg, links) =>
      (rest.foldl (fun n a => if atomTrivialIn pSet tg links a then n else n + 1) 0, entry)
    let ordered := (sortByDesc scored).map Prod.snd
    let keptRest := ordered.foldl (filterOnePrepared useCases) rest
    allFast ++ keptRest

/-- Fold `indicesFilterFast` across a list of knowledge projections. -/
def filterAllFast (ps : List HeapKnowledge.Knowledge) (cs : List HeapKnowledge.IndexAtom)
    (useCases : Bool := true) : List HeapKnowledge.IndexAtom :=
  if cs.isEmpty then [] else
  let needTags := cs.any fun a => a.cond.isNone && match a.fact with | .guarded .. => true | _ => false
  let needLinks := cs.any fun a => a.cond.isNone && hasFieldRead a.fact
  let prepared := ps.map fun p =>
    let pSet : Std.HashSet HeapKnowledge.IndexAtom := Std.HashSet.ofList p.indices
    let tags : Option HeapKnowledge.GuardTagTable :=
      if !needTags then none else some (HeapKnowledge.GuardTagTable.ofKnowledge p)
    let rep := match tags with
      | some tg => tg.rep
      | none => if needLinks then HeapLinks.repMap (HeapLinks.classes p.links) else {}
    let links : Option (Std.HashMap Nat Nat × Std.HashSet (Nat × String × Nat)) :=
      if !needLinks then none else some (rep, fieldReadLinkSet rep p.links)
    (p, pSet, tags, links)
  filterPreparedAll useCases prepared cs

/-- Fold `indicesFilterFast` across knowledge projections paired with their
precomputed `GuardTagTable`s. -/
def filterTaggedFast (ps : List HeapKnowledge.Knowledge) (tags : List HeapKnowledge.GuardTagTable)
    (cs : List HeapKnowledge.IndexAtom) (useCases : Bool := true) : List HeapKnowledge.IndexAtom :=
  if cs.isEmpty then [] else
  let needLinks := cs.any fun a => a.cond.isNone && hasFieldRead a.fact
  let prepared := (ps.zip tags).map fun (p, tg) =>
    let pSet : Std.HashSet HeapKnowledge.IndexAtom := Std.HashSet.ofList p.indices
    let links : Option (Std.HashMap Nat Nat × Std.HashSet (Nat × String × Nat)) :=
      if !needLinks then none else some (tg.rep, fieldReadLinkSet tg.rep p.links)
    (p, pSet, some tg, links)
  filterPreparedAll useCases prepared cs

/-- The guarded facts a merge keeps (ARITHMETIC.md, "Guarded clauses", the
join), of the knowledge `projections` its edges carry, beside `k`: each
one's guarded atoms, also restated through its read links; and a spine
separation one states of an alias of a slot another holds a tag's value in,
restated of that slot and guarded by its tag (`a === null || y !== a.q`);
each kept where every edge's knowledge entails it. Search only: each edge is
checked again. -/
def joinGuarded (projections : List HeapKnowledge.Knowledge) (k : HeapKnowledge.Knowledge) :
    List HeapKnowledge.IndexAtom :=
  let projTags := projections.map HeapKnowledge.GuardTagTable.ofKnowledge
  let projAliases := projections.map (fun p => HeapLinks.aliasesMap p.links)
  let kSet : Std.HashSet HeapKnowledge.IndexAtom := Std.HashSet.ofList k.indices
  let existingGuards : List (Nat × HeapKnowledge.GuardTag) :=
    (keepFirst {} (projections.flatMap fun p => p.indices.filterMap fun a =>
      if a.cond.isSome then none else match a.fact with
      | .guarded g [] t body => if HeapKnowledge.impossibleFact body then none else some (g, t)
      | _ => none)).2.toList
  let restated := (projections.zip projAliases).flatMap fun (p, amP) => p.indices.flatMap fun a =>
    if a.cond.isSome then [] else match a.fact with
    | .spineApart x q y r =>
      let guardsOf := fun (w : Nat) (mk : Nat → HeapKnowledge.IndexFact) =>
        (HeapLinks.aliasesOf amP w).flatMap fun z =>
          ([HeapKnowledge.GuardTag.null, .undef].filter fun g =>
            projTags.any fun tg => tg.check z [] g).map fun g =>
              ({ fact := .guarded z [] g (mk z) } : HeapKnowledge.IndexAtom)
      guardsOf x (fun z => .spineApart z q y r) ++ guardsOf y (fun z => .spineApart x q z r)
    | .element v x idx =>
      (HeapLinks.aliasesOf amP v).flatMap fun z =>
        ([HeapKnowledge.GuardTag.null, .undef].filter fun g =>
          projTags.any fun tg => tg.check z [] g).map fun g =>
            ({ fact := .guarded z [] g (.element z x idx) } : HeapKnowledge.IndexAtom)
    | .every .. | .apart .. =>
      if kSet.contains a then [] else
      a :: existingGuards.map fun (g, t) => ({ fact := .guarded g [] t a.fact } : HeapKnowledge.IndexAtom)
    | .atIndex .. | .guarded _ [] _ (.every ..) | .guarded _ [] _ (.apart ..) => [a]
    | _ => []
  let raw := (projections.flatMap fun p =>
    let guarded := p.indices.filter fun a =>
      match a.fact with
      | .guarded _ [] _ _ => !kSet.contains a
      | .guarded .. => true
      | _ => false
    if guarded.any (fun a => match a.fact with | .guarded _ (_ :: _) _ _ => true | _ => false) then
      HeapKnowledge.lowerGuards p.links guarded
    else guarded) ++ restated
  let candidates := (keepFirst {} raw).2.toList.filter fun a => !kSet.contains a
  filterTaggedFast projections projTags candidates true

/-- Propagate established postconditions along single-predecessor paths. The
entry starts at its requirement; a statement entry (a cut) at its requirement
and the candidates it keeps (`candidates`, the producer's supplied facts,
each kept where every edge into the entry establishes it); other merge
points at what every predecessor establishes. A node is checked once when its
unique predecessor is available. Search only: every edge is checked by the
independent consumer. The search's result, and the candidates it left out. -/
@[nospecialize] def produceRawUsing [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (pool : List (Ty ι))
    (fuel : Nat) (P : Program) (claims : List (PointClaim ι))
    (suggestions : List (Sequent ι) := []) (known : List (Evidence ι) := []) (start : Nat := 0)
    (requirements : List (Nat × HeapKnowledge.Knowledge) := []) (cuts : List Nat := [])
    (codes : CodeEntry ι → Bool := fun _ => false) (aliases : List (ι × ι) := [])
    (checker : HeapExpressionRules.Checker G images := HeapExpressionRules.Checker.ordinary G images)
    (goal : ControlFlow.Goal ι := .plain []) (candidates : List (Nat × List HeapKnowledge.Candidate) := []) :
    ProduceM G (Except (Failure ι) (ControlFlow.Certificate ι) × List LeftOut) := do
  if P.length != claims.length then throw .claimCount
  -- The known derivations by key, read by every node's search.
  let index := KnownIndex.of known
  -- Arrays: every pass visits nodes and their predecessors by label.
  let arguments := (argumentSlots P claims start goal.slot).toArray
  let nodes := P.toArray
  let claimed := claims.toArray
  let handlerTargets := P.filterMap fun node => node.handler.map (·.label)
  -- By label: whether a node is a cut, whether a handler targets it, and
  -- its stated requirement, read by every pass at each node still waiting.
  let isCut := byLabel P.length (cuts.map fun l => (l, ()))
  let isHandler := byLabel P.length (handlerTargets.map fun l => (l, ()))
  let stating := byLabel P.length requirements
  let incoming : Array (List (Nat × Nat × Target)) := P.zipIdx.foldl (fun acc (node,l) =>
      (successors node.continuation).zipIdx.foldl (fun acc (t,index) =>
        if t.label < acc.size then acc.modify t.label (· ++ [(l,index,t)]) else acc) acc)
    (Array.replicate P.length [])
  -- The candidates still kept at each statement entry, by label: all the
  -- producer supplies to start; at the graph's entry, those the entry's
  -- assumed knowledge entails. A search over the rounds below assumes them
  -- at their entries; then every candidate some edge into its entry does not
  -- establish leaves the entry, and the rounds run again while one leaves
  -- (STATE-AND-REFINEMENT.md, "Heap state and assertions"). A predecessor not
  -- produced is unknown and removes nothing. Candidates only leave, so at
  -- most `M + 1` passes run for `M` candidates; nodes whose input is
  -- unchanged take their earlier production (`latest`). A handler's entry
  -- keeps all its candidates, which the edges of throws into it are checked
  -- against.
  let mut kept : Array (List HeapKnowledge.Candidate) := (byLabel P.length candidates).map (·.getD [])
  let mut leftOut : List LeftOut := []
  if let some c := claimed[start]? then
    let here := kept.getD start []
    let assumed := (stating.getD start none).getD {}
    let out := here.filter fun a =>
      !KnowledgeExpand.checkIn (KnowledgeExpand.ctxOf G c.context) assumed (HeapKnowledge.withCandidates {} [a]) none
    if !out.isEmpty then
      kept := kept.set! start (here.filter (!out.contains ·))
      leftOut := (HeapKnowledge.Candidate.indices out).map fun a => ⟨start, start, a⟩
  let count := kept.foldl (fun n cs => n + cs.length) 0
  -- Each node's latest production, with the knowledge, implications and
  -- argument slots it was produced from: a later round producing the node
  -- from the same three takes its result. Every other argument of
  -- `produceNode` is the same in every round, and the answers it threads
  -- only grow. Search only: the checker checks the evidence either way.
  let mut latest : Array (Option (HeapKnowledge.Knowledge × List (PromiseCalls.Implication ι) × List Nat ×
    Except (Failure ι) (NodeEvidence ι))) := Array.replicate P.length none
  let mut outcome : Option (Failure ι) × Option (Array (Option (NodeEvidence ι))) := (none, none)
  let mut passes := 0
  for _ in List.range (count + 1) do
    passes := passes + 1
    let mut lastTable : Array (Option (NodeEvidence ι)) := Array.replicate P.length none
    -- A cut's implications: none in the first round, which schedules every
    -- node as before; then, while a round fails and leaves a cut whose
    -- entering edges all establish an implication it was not seeded with (a
    -- constant holding a guard's answer), another round with each such cut's
    -- (`meetImplications`), at most four rounds. Where these fail and some
    -- node carried an implication, at most two waiting rounds follow, the
    -- first from no seed, in which each cut also meets its entering edges
    -- once they are produced. A
    -- round that fails at a node goes on with the others, so the cuts after
    -- it are met; a successful round keeps its evidence, and a failure is the
    -- first round's, or a later round's at a node's expression where the
    -- first round's is an edge's. Within a round, a node's expression failing
    -- is reported over an edge's.
    let mut seeds : List (Nat × List (PromiseCalls.Implication ι)) := []
    -- A cut's elements atoms: likewise, those every entering edge carries.
    let mut elemSeeds : List (Nat × List HeapKnowledge.ElemAtom) := []
    let mut result : Option (Array (Option (NodeEvidence ι))) := none
    let mut failure : Option (Failure ι) := none
    let seededRounds := min (cuts.length + 1) 4
    let mut waiting := false
    let mut waitingRounds := 0
    let mut implicated := false
    for round in List.range (seededRounds + 2) do
      let mut table : Array (Option (NodeEvidence ι)) := Array.replicate P.length none
      let mut failed : Option (Failure ι) := none
      -- Whether a loop head took implications its back edge had not yet met.
      let mut guessed := false
      -- A node that failed in this round is not attempted again in it.
      let mut failedAt : Array Bool := Array.replicate P.length false
      -- A merge waits for its predecessors while some pass still makes
      -- progress; once none does, the merges still waiting (a cycle through no
      -- cut) take their stated requirements alone, as every merge did before.
      let mut force := false
      -- Per node, how many of its entering edges come from a node not produced
      -- yet in this round.
      let mut unproduced : Array Nat := incoming.map List.length
      let seeded := byLabel P.length seeds
      let elemSeeded := byLabel P.length elemSeeds
      for _ in List.range (2 * P.length + 2) do
        let mut progress := false
        for l in List.range P.length do
          if (table.getD l none).isSome || failedAt.getD l false then continue
          let some node := nodes[l]? | throw .claimCount
          let some c := claimed[l]? | throw .claimCount
          let cut := (isCut.getD l none).isSome
          let handled := (isHandler.getD l none).isSome
          -- A node the cases below leave waiting for a predecessor is passed
          -- over before anything is read for it: some edge entering it comes
          -- from a node not produced yet (every predecessor is a node).
          let blocked := unproduced.getD l 0 != 0
          let waits : Bool :=
            if waiting && l != start && cut && !handled then !force && blocked
            else if l != start && !cut then
              match incoming[l]? with
              | some [_] => blocked
              | some _ => !force && blocked
              | none => false
            else false
          if waits then continue
          let stated := (stating.getD l none).getD {}
          let stated := match kept.getD l [] with
            | [] => stated
            | here =>
              { stated with
                indices := (HeapKnowledge.Candidate.indices here ++ stated.indices).eraseDups
                links := (HeapKnowledge.Candidate.links here ++ stated.links).eraseDups }
          let required := { stated with elems := stated.elems ++ (elemSeeded.getD l none).getD [] }
          let mut k := required
          let mut implies : List (PromiseCalls.Implication ι) := (seeded.getD l none).getD []
          -- At the entry and at cuts, the argument slots every edge carries.
          let mut held := arguments.getD l []
          -- In a waiting round, a cut waits for its entering edges and also
          -- takes the implications every one establishes, as a merge does. A
          -- cut some of whose edges wait on it (a loop's head, its back edge)
          -- goes ahead, forced, alone, and takes, in the first waiting round,
          -- those the produced edges stating any establish: a guess, which the
          -- round's own edges into the cut confirm or refute; the second takes
          -- only the seeds the edges then meet. Other rounds produce each cut
          -- from its seeds alone.
          if waiting && l != start && cut && !handled then
            let preds := incoming.getD l []
            let ready := preds.all fun (pred,_,_) => (table.getD pred none).isSome
            if !ready && !force then continue
            if !ready then force := false
            let carried := preds.filterMap fun (pred,index,target) => do
              let previous ← table.getD pred none
              let source ← nodes[pred]?
              let o := ControlFlow.outFacts G previous
              pure (edgeContextOf G previous source.continuation index o,
                edgeImplicationsOf G previous source.continuation o, target.mapping)
            let stating := carried.filter fun (_, xs, _) => !xs.isEmpty
            let entering := if ready && !carried.isEmpty then meetImplications G carried c.context.length c.context
              else if waitingRounds == 0 && !stating.isEmpty then meetImplications G stating c.context.length
              else []
            if !ready && !entering.isEmpty then guessed := true
            implies := implies ++ entering.filter fun x => !implies.any fun y => y.test == x.test && y.target == x.target
          if l != start && !cut then
            match incoming[l]? with
            | some [(pred,index,target)] =>
              let some previous := table.getD pred none | continue
              let some source := nodes[pred]? | throw .claimCount
              let o := ControlFlow.outFacts G previous
              k := HeapKnowledge.project (edgeKnowledge G ((claim previous.expression).type :: (claim previous.expression).context) o source.continuation index)
                target.mapping c.context.length
              implies := projectImplications (edgeImplicationsOf G previous source.continuation o) target.mapping
                c.context.length
              held := projectArguments (edgeArgumentsOf G previous source o) target.mapping c.context.length
            | some preds =>
              -- A merge that is not a cut states no requirement of its own; it
              -- keeps what every predecessor establishes, once all are available.
              -- Cycles pass through cuts, so waiting here cannot deadlock.
              -- Whether every predecessor is produced is decided first: what a
              -- predecessor's edge carries is read only once all are, and a
              -- merge waiting for a later pass reads none of it.
              let ready := preds.all fun (pred,_,_) => (table.getD pred none).isSome && (nodes[pred]?).isSome
              if !ready && !force then continue
              if ready then
                let mut projections : List HeapKnowledge.Knowledge := []
                let mut carried : List (List (Ty ι) × List (PromiseCalls.Implication ι) × PointClaims.Mapping) := []
                let mut holding : List (List Nat) := []
                for (pred,index,target) in preds do
                  match table.getD pred none, nodes[pred]? with
                  | some previous, some source =>
                    let o := ControlFlow.outFacts G previous
                    projections := projections ++ [HeapKnowledge.project
                      (edgeKnowledge G ((claim previous.expression).type :: (claim previous.expression).context) o source.continuation index) target.mapping c.context.length]
                    carried := carried ++ [(edgeContextOf G previous source.continuation index o,
                      edgeImplicationsOf G previous source.continuation o, target.mapping)]
                    holding := holding ++ [projectArguments (edgeArgumentsOf G previous source o) target.mapping
                      c.context.length]
                  | _, _ => pure ()
                k := HeapKnowledge.meet projections
                -- A guarded candidate each predecessor entails (ARITHMETIC.md,
                -- "Guarded clauses", the join): each one's guarded atoms, also
                -- restated through its read links, kept where every edge's
                -- knowledge entails it; each edge is checked again.
                -- A spine separation one predecessor states of an alias of a
                -- slot another holds a tag's value in, restated of that slot
                -- and guarded by its tag (`a === null || y !== a.q`).
                let guarded := joinGuarded projections k
                k := { k with indices := k.indices ++ guarded }
                implies := meetImplications G carried c.context.length c.context
                held := match holding with
                  | first :: rest => first.filter fun p => rest.all (·.contains p)
                  | [] => []
            | none => pure ()
          k := ⟨(k.cells ++ required.cells).eraseDups,(k.values ++ required.values).eraseDups,
            HeapLinks.dedup (k.links ++ required.links),
            HeapSeparation.union k.separation required.separation, (k.elems ++ required.elems).eraseDups,
            (k.indices ++ required.indices).eraseDups⟩
          -- A handler target is entered by throws too, which carry no
          -- implication, and the argument slots the throwing nodes carry.
          if handled then
            implies := []
            held := held.filter (arguments.getD l []).contains
          -- A point other than a cut stores its knowledge's normal form at the
          -- point's contexts; a cut stores exactly its requirement.
          if l != start && !cut then
            k := withTagValues G c.context (KnowledgeNormal.normFast (KnowledgeExpand.ctxOf G c.context) k)
          let fresh := fun (_ : Unit) => tryCatch (Except.ok <$> produceNode G images pool fuel l node claimed k
            suggestions index codes aliases checker implies held goal) (fun e => pure (Except.error e))
          let produced ← match latest.getD l none with
            | some (k', implies', held', earlier) =>
              if k' == k && implies' == implies && held' == held then pure earlier else fresh ()
            | none => fresh ()
          latest := latest.set! l (some (k, implies, held, produced))
          match produced with
          | .ok evidence =>
            table := table.set! l (some evidence)
            for t in successors node.continuation do
              unproduced := unproduced.modify t.label (· - 1)
            progress := true
          | .error e =>
            -- The first round fails as before where no cut's implications
            -- could follow; a later one rethrows the first round's failure.
            if seeds.isEmpty && cuts.isEmpty then throw e
            -- A node's own expression failing is reported over an edge's
            -- failing before it: the edges after a failed node fail with it.
            failed := if Failure.atEdge failed && !Failure.atEdge (some e) then some e else failed <|> some e
            failedAt := failedAt.set! l true
            progress := true
        if !progress then
          if force then break else force := true
        else force := false
      lastTable := table
      -- What every edge entering each cut establishes, where all are produced.
      let met := cuts.filterMap fun l => do
        if l == start || handlerTargets.contains l then none
        let c ← claimed[l]?
        let preds := incoming.getD l []
        if preds.isEmpty then none
        let carried ← preds.mapM fun (pred,index,target) => do
          let previous ← table.getD pred none
          let source ← nodes[pred]?
          let o := ControlFlow.outFacts G previous
          pure (edgeContextOf G previous source.continuation index o,
            edgeImplicationsOf G previous source.continuation o, target.mapping)
        let xs := meetImplications G carried c.context.length c.context
        if xs.isEmpty then none else some (l, xs)
      -- What every edge entering each cut establishes of arrays' elements.
      let metElems := cuts.filterMap fun l => do
        if l == start || handlerTargets.contains l then none
        let c ← claimed[l]?
        let preds := incoming.getD l []
        if preds.isEmpty then none
        let projections ← preds.mapM fun (pred,index,target) => do
          let previous ← table.getD pred none
          let source ← nodes[pred]?
          let o := ControlFlow.outFacts G previous
          pure (HeapKnowledge.project (edgeKnowledge G ((claim previous.expression).type ::
            (claim previous.expression).context) o source.continuation index) target.mapping c.context.length)
        let es := (HeapKnowledge.meet projections).elems
        if es.isEmpty then none else some (l, es)
      if failed.isNone then
        result := some table
        failure := none
        break
      let grown := met.filter fun (l, xs) => (seeds.lookup l) != some xs
      let grownElems := metElems.filter fun (l, es) => (elemSeeds.lookup l) != some es
      -- A failure is reported as the first round met it, unless that one is
      -- an edge's and a later round, whose cuts held more implications,
      -- failed at a node's own expression: that obligation fails whatever
      -- the cuts hold, so the later report names what fails. Reporting only:
      -- acceptance is the same either way.
      if round == 0 then failure := failed
      else if Failure.atEdge failure && !Failure.atEdge failed && failed.isSome then failure := failed
      if waiting then
        -- A waiting round whose guesses failed is followed by one without them.
        waitingRounds := waitingRounds + 1
        if !guessed || waitingRounds == 2 then break
      else
        implicated := implicated || table.any fun e => match e with
          | some ev => !ev.implies.isEmpty
          | none => false
        if (grown.isEmpty && grownElems.isEmpty) || round + 1 == seededRounds then
          if implicated then waiting := true else break
      -- The first waiting round starts from no seed: its cuts meet their
      -- edges in the round itself.
      if waiting && waitingRounds == 0 then
        seeds := []
        elemSeeds := []
      else
        seeds := grown ++ seeds.filter fun (l, _) => !grown.any (·.1 == l)
        elemSeeds := grownElems ++ elemSeeds.filter fun (l, _) => !grownElems.any (·.1 == l)
    outcome := (failure, result)
    -- The candidates some produced edge into their entry does not establish.
    let final := result.getD lastTable
    let mut removed : List LeftOut := []
    let mut droppedAny := false
    for l in cuts do
      if l == start || handlerTargets.contains l then continue
      let here := kept.getD l []
      if here.isEmpty then continue
      let stated := (stating.getD l none).getD {}
      let k := match final.getD l none with
        | some e => e.knowledge
        | none =>
          { stated with
            indices := (HeapKnowledge.Candidate.indices here ++ stated.indices).eraseDups
            links := (HeapKnowledge.Candidate.links here ++ stated.links).eraseDups }
      let mut out : List HeapKnowledge.Candidate := []
      for (pred, index, target) in incoming.getD l [] do
        let some previous := final.getD pred none | continue
        let some source := nodes[pred]? | continue
        for a in unestablished G previous source index target k (here.filter (!out.contains ·)) do
          out := out ++ [a]
          droppedAny := true
          if let .index x := a then removed := removed ++ [⟨l, pred, x⟩]
      if !out.isEmpty then kept := kept.set! l (here.filter (!out.contains ·))
    if !droppedAny then break
    leftOut := leftOut ++ removed
  let leftCount := leftOut.length
  modify fun (s : Answered G) => { s with
    candidatePasses := s.candidatePasses + passes
    candidatePassesMax := max s.candidatePassesMax passes
    candidatesLeftOut := s.candidatesLeftOut + leftCount }
  match outcome with
  | (some e, _) => return (.error e, leftOut)
  | (none, none) => return (.error .rejected, leftOut)
  | (none, some table) =>
    match table.toList.mapM id with
    | some C => return (.ok C, leftOut)
    | none => return (.error .rejected, leftOut)

/-- Recover a located failed edge from the completed candidate. This includes
heap entailment; it is not limited to ordinary subtype proof construction. -/
@[nospecialize] def failedEdge [DecidableEq ι] (G : NormalGraph ι) (P : Program)
    (C : ControlFlow.Certificate ι) : Option (Failure ι) := Id.run do
  for (node,l) in P.zipIdx do
    let some c := C[l]? | return some .claimCount
    for (target,index) in (successors node.continuation).zipIdx do
      let some destination := C[target.label]? | return some .claimCount
      let Γ := edgeContextOf G c node.continuation index
      let unreachable := match node.continuation with
        | .tagBind tag _ _ => ControlFlow.branchUnreachable G Γ (.tag tag (index == 0))
        | .branchBind _ _ => ControlFlow.branchUnreachable G Γ (.boolean (index == 0))
        | _ => ControlFlow.unsatisfiable G Γ
      if unreachable then continue
      let facts := edgeKnowledge G ((claim c.expression).type :: (claim c.expression).context) (ControlFlow.outFacts G c) node.continuation index
      if !KnowledgeExpand.checkIn (KnowledgeExpand.ctxOf G (ControlFlow.entry destination))
          (HeapKnowledge.withTypedLinks G Γ
            (ControlFlow.withTypedCells G Γ destination.knowledge target.mapping facts))
          destination.knowledge target.mapping then
        return some (.edge l target.label index)
  return none

@[nospecialize] def produceUsing [DecidableEq ι] [Hashable ι] [Instantiates ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (labels : List ι)
    (fuel : Nat) (R : ControlFlow.Goal ι) (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (hints : List (Ty ι) := []) (inputs : List (Ty ι) := [])
    (suggestions : List (Sequent ι) := []) (known : List (ProgramCertificates.Evidence ι) := [])
    (requirements : List (Nat × HeapKnowledge.Knowledge) := []) (cuts : List Nat := [])
    (codes : CodeEntry ι → Bool := fun _ => false)
    (checker : HeapExpressionRules.Checker G images := HeapExpressionRules.Checker.ordinary G images)
    (aliases : List (ι × ι) := []) (answers : Answered G := {})
    (recheck : Option ((i : InstanceImageCheck G) → HeapExpressionRules.Checker G i) := none)
    (entrySeparation : HeapSeparation.Separation := {}) (entryIndices : List HeapKnowledge.IndexAtom := [])
    (candidates : List (Nat × List HeapKnowledge.Candidate) := []) (unchecked : Bool := false) :
    Except (Failure ι) (ControlFlow.Certificate ι) × Answered G × List LeftOut :=
  let promised := match R with
    | .guards T _ | .asserts T _ => [T]
    | .plain _ => []
  match timed forwardNanos fun _ => (produceRawUsing G images (vocabulary G labels claims (inputs ++ hints ++ promised)) fuel P claims suggestions known start
      requirements cuts codes aliases checker R candidates).run answers with
  | .error e answers => (.error e, answers, [])
  | .ok (.error e, leftOut) answers => (.error e, answers, leftOut)
  | .ok (.ok C, leftOut) answers => (fun r a => (r, a, leftOut)) (
    -- `unchecked`: the caller checks the certificate itself.
    if unchecked then .ok C else
    -- Where `recheck` builds the search's checker at any image check, the
    -- certificate is checked with the inclusions search established
    -- answered from their proofs (`Answered.images`).
    let checked := match recheck with
      | some f => let images' := answers.images images
        acceptResult G images' R P claims C start inputs codes (f images') answers.summaries.toList entrySeparation
          entryIndices
      | none => acceptResult G images R P claims C start inputs codes checker answers.summaries.toList entrySeparation
          entryIndices
    if checked.accepted then .ok C
    else match checked.exhaustion with
      | some stop => .error (.exhaustedExpression (stop.nodeLabel.getD start) stop)
      | none => .error ((failedEdge G P C).getD (Id.run do
          -- The first node whose own check fails: its expression, its yields,
          -- its return, or one of its edges.
          for (node, l) in P.zipIdx do
            if let some c := C[l]? then
              if !checkNodeUsing (checker := checker) (sums := answers.summaries.toList) G images R P C node c codes then
                return (unkept l node c).getD (.expression l)
          return .rejected))) answers
where
  /-- A return of a promise goal whose answer is right but whose promised
  argument is not within the promise: the argument's type as the return
  knows it. -/
  unkept (l : Nat) (node : Node) (c : NodeEvidence ι) : Option (Failure ι) := do
    let .ret := node.continuation | none
    let (T, answered, answer) ← match R with
      | .guards T _ => some (T, true, BranchRefinement.onlyBoolean G (ControlFlow.result c))
      | .asserts T _ => some (T, false, PromiseCalls.onlyUndef G (ControlFlow.result c))
      | .plain _ => none
    guard answer
    let p ← c.arguments.head?
    let A ← (PromiseCalls.refineBy G (ControlFlow.entry c) (PromiseCalls.yieldFacts c.yields answered) 0)[p]?
    pure (.promise l A T)

end Verification.CertificateProducer
