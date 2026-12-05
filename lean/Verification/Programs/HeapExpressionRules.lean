module

public import Verification.Semantics.Calculus.Purity
public import Verification.Semantics.Facts.HeapKnowledge
public import Verification.Semantics.Facts.LinkClasses
public import Verification.Semantics.Framing.IndexedStates
public import Verification.Semantics.Framing.Survival
public import Verification.Semantics.Framing.SurvivalSeparation

@[expose] public section

/-! Checked expression rules with primitive state postconditions. Ordinary evidence
retains only immutable-value facts; special rules justify stronger heap facts.
No fact is accepted as an ordinary reference type or captured as a permanent call contract. -/
namespace Verification.HeapExpressionRules
variable {ε : Verification.HeapKnowledge.EntryState}
open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower
open HeapFacts HeapKnowledge HeapObservations ProgramCertificates
open PositiveCertificates (InstanceImageCheck finiteInstanceImages)

/-- Evidence names the particular observation used. The checker binds it to
an actual source sequent, so neither the slot nor the requested result type can
be changed by an untrusted producer. -/
inductive StepEvidence (ι : Type) where
  | ordinary (proof : ProgramCertificates.Evidence ι)
  | pure (proof : ProgramCertificates.Evidence ι)
  /-- Inspections (`Purity.inspectTerm`: reads, tests, arithmetic and
  allocations of evaluated operands): the ordinary derivation, and every
  fact of the heap kept, since an inspection only extends the heap. -/
  | reading (proof : ProgramCertificates.Evidence ι)
  | created (proof : ProgramCertificates.Evidence ι)
  | typedRead (slot : Nat) (proof : ProgramCertificates.Evidence ι)
  | observedRead (slot : Nat) (contents : ValueSets.ValueSet)
  /-- A read of a location whose contents answer `tag` with `answer`: the
  ordinary read at the location's contract (`proof`), whose slice by that
  answer is below the claim (`sub`, or a slice no subtype proof is needed
  for, `Array.isArray`'s). -/
  | slicedRead (tag : Tag) (answer : Bool) (slot : Nat) (proof : ProgramCertificates.Evidence ι) (sub : PositiveCertificates.SubtypeChoices ι)
  | knownValue (slot : Nat) (contents : ValueSets.ValueSet)
  /-- A read of `slot`'s field where a read link says the field holds the
  value of `value` (HOST-FAMILIES.md, "Linked reads"): the read gives that
  value, at its type, below the claim by `sub`. -/
  | linkedRead (slot value : Nat) (sub : PositiveCertificates.SubtypeChoices ι)
  /-- The fields, their slots and their contents are read off the term and the
  state, so this carries only the ordinary derivation it stands beside. -/
  | allocated (proof : ProgramCertificates.Evidence ι)
  | written (receiver value : Nat) (contents : Option ValueSets.ValueSet) (proof : ProgramCertificates.Evidence ι)
  /-- A write `x.[] := x.[]⟦k ↦ v⟧` of the value in `value` into the spine of
  the array in `receiver` at the index in `index`, where the knowledge bounds
  that index by the spine's length (`IndexWrites`, `setElem-bounded`); `sub`
  takes the value's type to the spine's element type. The base checker
  accepts none: a layer of `Checker.ordinary` checks it. -/
  | boundedWrite (receiver index value : Nat) (sub : PositiveCertificates.SubtypeChoices ι)
  /-- A read `x.[][k]` of the spine of the non-sparse array in `receiver` at
  an index bounded strictly below the spine's length (`IndexWrites.boundedReadCheck`);
  `sub` takes the position's element type to the claimed type. The base checker
  accepts none: `Checker.boundedWrites` checks it. -/
  | boundedRead (receiver index : Nat) (sub : PositiveCertificates.SubtypeChoices ι)

/-- An expression-step checker carries the safety theorem required by graph
composition, including its output heap knowledge. -/
structure Checker [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) where
  run : Sequent ι → Knowledge → StepEvidence ι →
    (CodeEntry ι → Bool) → List (ReadSummary ι) → CheckResult ι Knowledge
  /-- Search's choice of a step for a derivation search built itself: `run`,
  or a variant taking that derivation as given. Untrusted: the final check
  runs `run`. -/
  select : Sequent ι → Knowledge → StepEvidence ι →
    (CodeEntry ι → Bool) → List (ReadSummary ι) → CheckResult ι Knowledge := run
  sound : ∀ {j k e out codes sums}, (run j k e codes sums).value = some out →
    CodesSound G codes → SummariesSound G images sums → ∀ {ε ρ n W h},
    EnvOk G j.context ρ n W → HeapKnowledge.Holds k ε ρ h →
    WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ j.term) → RootsOk W ρ →
    SafePost (excOf G) (meaning G j.type)
      (fun h' v => HeapKnowledge.Holds out ε (push v ρ) h')
      n W h (instantiate 0 ρ j.term)
  /-- **The step's normal effect** (the note, §5, Theorem "Tolerant frame":
  the effect a Frame reads): the effect of the rule that decides the step,
  `{values: any, spines: any}` where none states a narrower one. -/
  normal : Sequent ι → Knowledge → StepEvidence ι → (CodeEntry ι → Bool) → List (ReadSummary ι) →
    Footprints.Closed := fun _ _ _ _ _ => Footprints.Closed.top
  /-- Where the step's normal effect is empty, a step `run` accepts keeps
  every old location on its normal exit. -/
  normal_sound : ∀ {j k e out codes sums}, (run j k e codes sums).value = some out →
    CodesSound G codes → SummariesSound G images sums → ∀ {ε ρ n W h},
    EnvOk G j.context ρ n W → HeapKnowledge.Holds k ε ρ h →
    WorldAdm W → HeapOk n W h → RefsOk W (instantiate 0 ρ j.term) →
    normal j k e codes sums = Footprints.Closed.empty →
    SafePost (excOf G) (meaning G j.type) (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True)
      n W h (instantiate 0 ρ j.term) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn
    exact absurd hn Footprints.Closed.top_ne_empty

/-- Copy an immutable slot into the result while preserving the old slots. -/
def copyFacts (fs : Facts) (i : Nat) : Facts :=
  (fs.filter (fun f => f.slot == i)).map (fun f => {f with slot := 0}) ++ HeapFacts.shift fs

def copySlots (i j : Nat) : List Nat := if j = i then [0,j+1] else [j+1]

def copy (k : Knowledge) (i : Nat) : Knowledge :=
  ⟨copyFacts k.cells i,copyFacts k.values i,
    ⟨0,i+1,true,valueField,false⟩ :: HeapLinks.pull k.links (copySlots i),
    HeapSeparation.copy k.separation i, HeapKnowledge.shiftElems k.elems, HeapKnowledge.shiftIndices k.indices⟩

theorem copy_holds {k i ρ h} (hk : HeapKnowledge.Holds k ε ρ h) :
    HeapKnowledge.Holds (copy k i) ε (push (ρ i) ρ) h := by
  have shifted := HeapKnowledge.shift_holds (v := ρ i) hk
  refine ⟨?_,?_,?_,HeapSeparation.copy_holds hk.2.2.2.1,shifted.2.2.2.2.1,shifted.2.2.2.2.2⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      have hg := List.mem_filter.mp hg
      simpa [push,of_decide_eq_true (show decide (g.slot = i) = true from hg.2)] using hk.1 g hg.1
    · exact shifted.1 f hf
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      have hg := List.mem_filter.mp hg
      simpa [push,of_decide_eq_true (show decide (g.slot = i) = true from hg.2)] using hk.2.1 g hg.1
    · exact shifted.2.1 f hf

  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rfl
    · have hp := HeapLinks.pull_holds (pre := copySlots i) (τ := push (ρ i) ρ) hk.2.2.1 (by
        intro j v hv
        unfold copySlots at hv
        split at hv
        · rename_i hj
          rcases List.mem_cons.mp hv with rfl | hv
          · simp [push,hj]
          · have hv := List.mem_singleton.mp hv; subst v; rfl
        · have hv := List.mem_singleton.mp hv; subst v; rfl)
      exact hp g hg

/-- Every value is null, undefined, or neither. This observation alone
restricts no read; a guard can refine it through a live read link. -/
theorem nullish_partition {v : Tm} (hv : isVal v = true) :
    ∃ a ∈ [Atom.nul, .undef, .nonNullish], a.holds v := by
  by_cases hn : v = .nul
  · exact ⟨.nul, by simp, hn⟩
  by_cases hu : v = .undef
  · exact ⟨.undef, by simp, hu⟩
  exact ⟨.nonNullish, by simp, hv, hn, hu⟩

/-- The values a slot's type admits, as a value set; a type with no
primitive description still gives its nullish exclusions. -/
def typeValues (G : NormalGraph ι) (Γ : List (Ty ι)) (i : Nat) : Option ValueSets.ValueSet :=
  (Γ[i]?).map fun B => ValueSets.ofAtoms ((HeapKnowledge.typeAtoms G B).getD [.nul,.undef,.nonNullish])

theorem typeValues_sound {G : NormalGraph ι} {Γ i R ρ n W}
    (hr : typeValues G Γ i = some R) (he : EnvOk G Γ ρ n W) : R.mem (ρ i) = true := by
  unfold typeValues at hr
  cases hb : Γ[i]? with
  | none => simp [hb] at hr
  | some B =>
    simp only [hb,Option.map_some, Option.some.injEq] at hr
    cases ha : HeapKnowledge.typeAtoms G B with
    | some S =>
      simp only [ha, Option.getD_some] at hr
      subst R
      exact ValueSets.ofAtoms_holds (HeapKnowledge.typeAtoms_sound ha (he.2 i B hb))
    | none =>
      simp only [ha, Option.getD_none] at hr; subst R
      exact ValueSets.ofAtoms_holds (nullish_partition (meaning_value (he.2 i B hb)).1)

/-- What the knowledge states of a slot's value, gathered over its aliases
(`HeapKnowledge.valueBy`), met with what its type admits; the type alone
where the knowledge states nothing. -/
def valuesAt (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) (i : Nat) : Option ValueSets.ValueSet :=
  match HeapKnowledge.valueBy k (HeapLinks.aliases k.links) i, typeValues G Γ i with
  | some V, some T => some (V.meet T)
  | some V, none => some V
  | none, T => T

theorem valuesAt_sound {G : NormalGraph ι} {Γ k i R ρ n W h}
    (hr : valuesAt G Γ k i = some R) (he : EnvOk G Γ ρ n W)
    (hk : HeapKnowledge.Holds k ε ρ h) : R.mem (ρ i) = true := by
  unfold valuesAt at hr
  split at hr
  · rename_i V T hV hT
    cases hr
    rw [ValueSets.ValueSet.mem_meet, HeapKnowledge.valueBy_mem hk (HeapKnowledge.aliases_class hk.2.2.1) hV,
      typeValues_sound hT he]; rfl
  · rename_i V hV _
    cases hr
    exact HeapKnowledge.valueBy_mem hk (HeapKnowledge.aliases_class hk.2.2.1) hV
  · exact typeValues_sound hr he

/-- A primitive type's predicate is a structural view, not semantic search. -/
def includes (G : NormalGraph ι) (A : Ty ι) (R : ValueSets.ValueSet) : Bool :=
  match atoms G A with
  | some S => R.le (ValueSets.ofAtoms S)
  | none => false

theorem includes_sound {G : NormalGraph ι} {A R v} (hc : includes G A R = true)
    (hv : R.mem v = true) (n W) : meaning G A n W v := by
  unfold includes at hc
  split at hc
  · rename_i S hs
    apply (atoms_sem hs n W v).mpr
    exact ValueSets.holds_ofAtoms (HeapKnowledge.atoms_noTag hs) (ValueSets.ValueSet.le_sound hc hv)
  · contradiction

def withResult (k : Knowledge) (R : ValueSets.ValueSet) : Knowledge :=
  ⟨k.cells,⟨0,R,valueField⟩::k.values,k.links,k.separation,k.elems,k.indices⟩

theorem result_holds {k R ρ h v} (hk : HeapKnowledge.Holds k ε (push v ρ) h)
    (hr : R.mem v = true) : HeapKnowledge.Holds (withResult k R) ε (push v ρ) h := by
  refine ⟨hk.1,?_,hk.2.2⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hr
  · exact hk.2.1 f hf

/-- An ordinary typed read preserves the heap and records which cell its result
came from. This does not claim the cell had any particular contents beforehand. -/
def readLinks (k : Knowledge) (i : Nat) (fld : PropKey) (optional : Bool := false) : Knowledge :=
  let out := HeapKnowledge.shift k
  let fresh := (HeapLinks.aliases k.links i).map fun j => (⟨j+1,0,false,fld,optional⟩ : HeapLinks.Link)
  {out with links := fresh ++ out.links}

/-- The read's frame, with what the knowledge states of paths through the
field restated of the result (`HeapKnowledge.readAtoms`, the read bridge). -/
def readFrame (k : Knowledge) (i : Nat) (fld : PropKey) (optional : Bool := false) : Knowledge :=
  HeapKnowledge.withReadAtoms (readLinks k i fld optional)

/-- Reading uses a current-cell fact; its result is also an immutable value fact.
This latter fact is what permits a subsequent result-contract check to retain
precision even when the producer supplied a wider expression type. The read
link is optional, a read of the field or the `undefined` of an absent one,
unless the receiver's type states the field (`presentRead_sound`). -/
def readOutput (k : Knowledge) (i : Nat) (fld : PropKey) (R : ValueSets.ValueSet) (optional : Bool := true) : Knowledge :=
  HeapKnowledge.withReadAtoms (withResult (readLinks k i fld optional) R)

/-- A cell the knowledge states of a slot and field, gathered over its
aliases, at least as narrow as `R`: the read gives a value in `R`. -/
theorem cellHolds {k : Knowledge} {i : Nat} {fld : PropKey} {R : ValueSets.ValueSet} {ρ h}
    (hk : HeapKnowledge.Holds k ε ρ h)
    (hc : (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.le R) = true) :
    ∃ flds c oid v, ρ i = .objAt flds c oid ∧ ReadGave flds fld h v ∧ R.mem v = true := by
  obtain ⟨C, hC, hle⟩ := HeapKnowledge.any_some hc
  obtain ⟨flds, c, oid, v, he, hr, hm⟩ := HeapKnowledge.cellBy_holds hk (HeapKnowledge.aliases_class hk.2.2.1) hC
  exact ⟨flds, c, oid, v, he, hr, ValueSets.ValueSet.le_sound hle hm⟩

theorem read_sound {G : NormalGraph ι} {Γ k i fld R A ρ n W h}
    (hm : ∃ flds c oid v, ρ i = .objAt flds c oid ∧ ReadGave flds fld h v ∧ R.mem v = true) (hc : includes G A R = true)
    (_he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (readOutput k i fld R) ε (push v ρ) h') n W h
      (.readAt fld (ρ i)) := by
  obtain ⟨flds,c,oid,v,hl,hrd,hav⟩ := hm
  rw [hl] at href ⊢
  apply consequence _ _ (hrd.observed (ValueSets.ValueSet.mem_isVal hav) hw hh href)
  · intro j U u hu; subst u; exact includes_sound hc hav j U
  · intro h' u hp
    rw [hp.1]
    have hout := result_holds (HeapKnowledge.shift_holds (v := u) hk) (by simpa [hp.2] using hav)
    refine HeapKnowledge.withReadAtoms_holds ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
    intro link hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      have he := HeapLinks.aliases_eq hk.2.2.1 hj
      exact ⟨flds,c,oid,he.trans hl,by simpa [push,hp.2] using hrd⟩
    · exact hout.2.2.1 link hm

/-- A clause's first invariant bag operand, independent of callability. -/
def clauseBagOperand : PositiveNormalization.Clause α → Option (List (Stored α))
  | .refs B _ _ _ _ _ _ | .callable B _ _ _ _ => some B
  | _ => none

/-- Whether a clause states the field `fld` of a location: in its first
invariant operand, or, for a record, as a readonly view other than `length`
(a view of `length` an array meets too, whose length is no field location). -/
def clauseField (c : PositiveNormalization.Clause α) (fld : PropKey) : Bool :=
  (match clauseBagOperand c with
    | some B => B.any fun p => decide (p.1 = fld)
    | none => false) ||
  (match c with
    | .refs _ _ vs _ _ _ _ => fld != lengthKey && vs.any fun p => decide (p.1 = fld)
    | _ => false)

/-- The keys a clause states as locations: its first invariant operand's,
and, for a record, its readonly views'. -/
def clauseKeys (c : PositiveNormalization.Clause α) : List PropKey :=
  (match clauseBagOperand c with
    | some B => B.map Prod.fst
    | none => []) ++
  (match c with
    | .refs _ _ vs _ _ _ _ => vs.map Prod.fst
    | _ => [])

/-- Whether every alternative is a record stating the field `fld`, an
invariant field or a readonly view, whatever its type in each: a read of it
is then of a location of the object. -/
def fieldOperand (cs : List (PositiveNormalization.Clause α)) (fld : PropKey) : Bool :=
  !cs.isEmpty && cs.all fun c => clauseField c fld

/-- The types the clauses `cs` state for the field `fld` of a location: in
each clause's first invariant operand, and, for a record, in its readonly
views other than `length` (`clauseField`). -/
@[nospecialize] def fieldTys (cs : List (PositiveNormalization.Clause α)) (fld : PropKey) : List α :=
  cs.flatMap fun c =>
    ((clauseBagOperand c).getD []).filterMap (fun p => if p.1 = fld then some p.2.2 else none) ++
    (match c with
      | .refs _ _ vs _ _ _ _ => if fld != lengthKey then vs.filterMap (fun p => if p.1 = fld then some p.2 else none) else []
      | _ => [])

/-- What a read of a field finds in a member of one alternative stating it
(`clauseField`): the object, its location at `fld`, and that location's
stored contract, which admits only members of a type the alternatives `cs`
state for the field. -/
theorem clauseField_typed [DecidableEq ι] {G : NormalGraph ι} {C} {cs : List (PositiveNormalization.Clause (Ty ι))}
    {c : PositiveNormalization.Clause (Ty ι)} {fld n W v}
    (hm : c ∈ cs) (hb : clauseField c fld = true)
    (hc : semWithArgsWith (builtinExc G (builtinValues G)) (meaning G) (argMeaning G) C c n W v) :
    ∃ (El : Ty ι) (flds : List (PropKey × Nat)) (code : CallCode) (oid l : Nat) (c : Ctr n), v = .objAt flds code oid ∧ flds.lookup fld = some l ∧
      lookup W l = some c ∧ (∀ (j : Nat) (hj : j < n) (W' : WorldT j) (u : Val), c j hj W' u → meaning G El j W' u) ∧
      El ∈ fieldTys cs fld := by
  have inBag : ∀ {s : StorageRole} {El : Ty ι}, (fld, s, El) ∈ (clauseBagOperand c).getD [] →
      El ∈ fieldTys cs fld :=
    fun hmem => List.mem_flatMap.mpr ⟨c, hm, List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hmem, by simp⟩)⟩
  have ofBag : ∀ {B : List (Stored (Ty ι))} {s : StorageRole} {El : Ty ι}, (fld, s, El) ∈ B →
      El ∈ fieldTys cs fld →
      bagT (ReferenceConjunctions.famsOf (meaning G) B) n W v →
      ∃ (El : Ty ι) (flds : List (PropKey × Nat)) (code : CallCode) (oid l : Nat) (c : Ctr n), v = .objAt flds code oid ∧ flds.lookup fld = some l ∧
        lookup W l = some c ∧ (∀ (j : Nat) (hj : j < n) (W' : WorldT j) (u : Val), c j hj W' u → meaning G El j W' u) ∧
        El ∈ fieldTys cs fld := by
    intro B s El hmem hin hbag
    obtain ⟨flds,code,oid,hl,_,hrec⟩ := hbag
    obtain ⟨flds',l,c',oid',hproj,hfd,hlookup,hagree⟩ :=
      recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨El, hmem, rfl⟩) hrec
    cases hproj
    exact ⟨El, flds, code, oid, l, c', hl, hfd, hlookup, fun j hj W' u hu => (hagree j hj W' u).mp hu, hin⟩
  cases c with
  | refs a bs vs os ms ks =>
    simp only [clauseField, clauseBagOperand, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      List.any_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨g, s, El⟩, hmem, rfl⟩ | ⟨hlen, ⟨g, El⟩, hmem, rfl⟩
    · exact ofBag hmem (inBag (by simpa [clauseBagOperand] using hmem)) (recT_bag hc.1.1)
    · obtain ⟨flds,l,c',oid,hl,hfd,hlookup,himp⟩ :=
        viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨El, hmem, rfl⟩) hlen hc.2.1
      refine ⟨El, flds, .absent, oid, l, c', hl, hfd, hlookup, himp, ?_⟩
      exact List.mem_flatMap.mpr ⟨_, hm, List.mem_append_right _
        (by simp only [bne_iff_ne, ne_eq, hlen, not_false_eq_true, ite_true]; exact List.mem_filterMap.mpr ⟨_, hmem, by simp⟩)⟩
  | callable a bs L S ms =>
    simp only [clauseField, clauseBagOperand, Bool.or_false, List.any_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨g, s, El⟩, hmem, rfl⟩ := hb
    exact ofBag hmem (inBag (by simpa [clauseBagOperand] using hmem)) hc.1.1.1.1
  | _ => simp [clauseField, clauseBagOperand] at hb

/-- What such a read finds: the object, its location at `fld`, and that
location's stored contract, which admits only members of one of the types the
clauses state for the field. -/
theorem fieldOperand_typed [DecidableEq ι] {G : NormalGraph ι} {Ref fld n W v}
    (hr : fieldOperand (expand G Ref) fld = true) (hv : meaning G Ref n W v) :
    ∃ (El : Ty ι) (flds : List (PropKey × Nat)) (code : CallCode) (oid l : Nat) (c : Ctr n), v = .objAt flds code oid ∧ flds.lookup fld = some l ∧
      lookup W l = some c ∧ (∀ (j : Nat) (hj : j < n) (W' : WorldT j) (u : Val), c j hj W' u → meaning G El j W' u) ∧
      El ∈ fieldTys (expand G Ref) fld := by
  simp only [fieldOperand, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hr
  have hp : G.plainTy Ref = true := by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hr.1
    exact plain_of_mem_expand (c := c) hc
  obtain ⟨c,hm,hc,-⟩ := (expand_sem G Ref hp n W v).mp hv
  exact clauseField_typed hm (hr.2 c hm) hc

theorem fieldOperand_sound [DecidableEq ι] {G : NormalGraph ι} {Ref fld n W v}
    (hr : fieldOperand (expand G Ref) fld = true) (hv : meaning G Ref n W v) :
    ∃ (El : Ty ι) (flds : List (PropKey × Nat)) (code : CallCode) (oid l : Nat) (c : Ctr n), v = .objAt flds code oid ∧ flds.lookup fld = some l ∧
      lookup W l = some c ∧ ∀ (j : Nat) (hj : j < n) (W' : WorldT j) (u : Val), c j hj W' u → meaning G El j W' u := by
  obtain ⟨El, flds, code, oid, l, c, h1, h2, h3, h4, -⟩ := fieldOperand_typed hr hv
  exact ⟨El, flds, code, oid, l, c, h1, h2, h3, h4⟩

/-- The value set every type in `Els` admits only members of, where each is of
finitely many primitive predicates. -/
@[nospecialize] def fieldSets (G : NormalGraph ι) : List (Ty ι) → Option ValueSets.ValueSet
  | [] => some ValueSets.ValueSet.bot
  | El :: rest => do
    let R ← HeapKnowledge.atoms G El
    let V ← fieldSets G rest
    pure ((ValueSets.ofAtoms R).join V)

theorem fieldSets_mem {G : NormalGraph ι} : ∀ {Els : List (Ty ι)} {V : ValueSets.ValueSet} {El : Ty ι} {n W v},
    fieldSets G Els = some V → El ∈ Els → meaning G El n W v → V.mem v = true
  | [], _, _, _, _, _, _, hEl, _ => by cases hEl
  | E :: rest, V, El, n, W, v, hs, hEl, hm => by
    simp only [fieldSets, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hs
    obtain ⟨R, hR, V', hV', rfl⟩ := hs
    rcases List.mem_cons.mp hEl with rfl | hEl
    · exact ValueSets.ValueSet.mem_join_left (ValueSets.ofAtoms_holds ((HeapKnowledge.atoms_sem hR n W v).mp hm))
    · exact ValueSets.ValueSet.mem_join_right (fieldSets_mem hV' hEl hm)

/-- The value set every value stored at `fld` of an object of type `Ref` is
in, where every alternative of `Ref` states `fld` as a location and every type
stated for it is of finitely many primitive predicates. -/
@[nospecialize] def typedFieldSet (G : NormalGraph ι) (Ref : Ty ι) (fld : PropKey) : Option ValueSets.ValueSet :=
  if fieldOperand (expand G Ref) fld then fieldSets G (fieldTys (expand G Ref) fld) else none

/-- What the types of `Γ` state of the cells `wanted` names, by slot and
field (`typed-cell`, STATE-AND-REFINEMENT.md, "Facts a type states"): a read of the
field gives a value of the type its location's contract admits. -/
@[nospecialize] def typedCells (G : NormalGraph ι) (Γ : List (Ty ι)) (wanted : List (Nat × PropKey)) : Facts :=
  wanted.filterMap fun (s, fld) => do
    let Ref ← Γ[s]?
    let V ← typedFieldSet G Ref fld
    pure ⟨s, V, fld⟩

/-- A heap meeting the world at a positive level holds what the types state
of its cells: the location's contract admits only members of a type the
clause states for the field. -/
theorem typedCells_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {wanted : List (Nat × PropKey)}
    {ρ n W h} (he : EnvOk G Γ ρ (n+1) W) (hh : HeapOk (n+1) W h) :
    HeapFacts.Holds (typedCells G Γ wanted) ρ h := by
  intro f hf
  obtain ⟨⟨s, fld⟩, -, hf⟩ := List.mem_filterMap.mp hf
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hf
  obtain ⟨Ref, hRef, V, hV, rfl⟩ := hf
  unfold typedFieldSet at hV
  split at hV
  · rename_i hr
    obtain ⟨El, flds, code, oid, l, c, hl, hfd, hlookup, himp, hEl⟩ := fieldOperand_typed hr (he.2 s Ref hRef)
    obtain ⟨v, hv, hmm⟩ := hh.1.2 l c hlookup
    exact ⟨flds, code, oid, v, hl, by simpa [ReadGave, hfd] using hv,
      fieldSets_mem hV hEl (himp 0 (by omega) _ v (hmm 0 (by omega)))⟩
  · cases hV

/-- A read a cell fact answers, of a field the receiver's type states: the
object has the field's location, so the read link is present, as a typed
read's is. -/
theorem presentRead_sound [DecidableEq ι] {G : NormalGraph ι} {Γ k i fld R Ref A ρ n W h}
    (hm : ∃ flds c oid v, ρ i = .objAt flds c oid ∧ ReadGave flds fld h v ∧ R.mem v = true) (hc : includes G A R = true)
    (hi : Γ[i]? = some Ref) (hr : fieldOperand (expand G Ref) fld = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (readOutput k i fld R false) ε (push v ρ) h') n W h
      (.readAt fld (ρ i)) := by
  cases n with
  | zero => exact href
  | succ n =>
    obtain ⟨_,flds',_,_,l,_,hl',hfd,_,_⟩ := fieldOperand_sound hr (he.2 i Ref hi)
    obtain ⟨flds,c,oid,v,hl,hrd,hav⟩ := hm
    have hflds : flds = flds' := by
      have := hl.symm.trans hl'
      simp only [Tm.objAt.injEq] at this
      exact this.1
    subst hflds
    have hlv : h[l]? = some v := by simpa [ReadGave, hfd] using hrd
    rw [hl] at href ⊢
    apply consequence _ _ (hrd.observed (ValueSets.ValueSet.mem_isVal hav) hw hh href)
    · intro j U u hu; subst u; exact includes_sound hc hav j U
    · intro h' u hp
      rw [hp.1]
      have hout := result_holds (HeapKnowledge.shift_holds (v := u) hk) (by simpa [hp.2] using hav)
      refine HeapKnowledge.withReadAtoms_holds ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
      intro link hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
        have he := HeapLinks.aliases_eq hk.2.2.1 hj
        exact ⟨flds,c,oid,l,he.trans hl,hfd,by simpa [push,hp.2] using hlv⟩
      · exact hout.2.2.1 link hm

theorem typedRead_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k i fld Ref A ρ n W h}
    (ht : HasTyUsing G images Γ (.readAt fld (.var i)) A) (hi : Γ[i]? = some Ref)
    (hr : fieldOperand (expand G Ref) fld = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (readFrame k i fld) ε (push v ρ) h') n W h
      (.readAt fld (ρ i)) := by
  cases n with
  | zero => exact href
  | succ n =>
    obtain ⟨El,flds,code,oidb,l,c,hl,hfd,hlookup,himp⟩ := fieldOperand_sound hr (he.2 i Ref hi)
    obtain ⟨v,hv,hmm⟩ := hh.1.2 l c hlookup
    have hval := meaning_valOnly G El 0 _ v (himp 0 (by omega) _ v (hmm 0 (by omega)))
    have hs : Safe (excOf G) (meaning G A) (n+1) W h (.readAt fld (ρ i)) := by
      simpa [instantiate] using ht.sound (n+1) W h ρ he hw hh (by simpa [instantiate] using href)
    rw [hl] at hs ⊢
    apply one_step rfl hval (.readField hfd hv) _ hs
    have hout := HeapKnowledge.shift_holds (v := v) hk
    refine HeapKnowledge.withReadAtoms_holds ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
    intro link hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      exact ⟨flds,code,oidb,l,(HeapLinks.aliases_eq hk.2.2.1 hj).trans hl,hfd,hv⟩
    · exact hout.2.2.1 link hm

/-- A completed read whose value meets an observation belongs to every type
the observation refines its type to, at every step count. -/
theorem slice_value {G : NormalGraph ι} {C B : Ty ι} {Q : Post} {n W h v o}
    (hs : SafePost (excOf G) (meaning G C) Q n W h v) (hv : isVal v = true)
    (hsub : BranchRefinement.ObservedSub G C B o) (hq : o.holds v) :
    SafePost (excOf G) (meaning G B) Q n W h v := by
  cases n with
  | zero => exact hs
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv',ht,hpost⟩ | hth) | ⟨_,_,_,_,_,step,_,_⟩
    · exact Or.inl (Or.inl ⟨hv',hsub _ _ _ ht hq,hpost⟩)
    · exact absurd hth (val_not_thrown hv)
    · exact False.elim (value_no_step hv step)

/-- A read of a location whose contents answer a tag, typed at its
contract `C` by the ordinary rule: its result is of every type that answer
refines `C` to. The fact is about the location the read finds, so the value
it returns is one the fact describes. -/
theorem slicedRead_sound {G : NormalGraph ι} {k i fld C B ρ n W h tag q} {R : ValueSets.ValueSet} {Q : Post}
    (base : SafePost (excOf G) (meaning G C) Q n W h (.readAt fld (ρ i)))
    (hm : ∃ flds c oid v, ρ i = .objAt flds c oid ∧ ReadGave flds fld h v ∧ R.mem v = true) (hR : R.answers tag q = true)
    (hsub : BranchRefinement.ObservedSub G C B (.tag tag q))
    (hk : HeapKnowledge.Holds k ε ρ h) :
    SafePost (excOf G) (meaning G B) Q n W h (.readAt fld (ρ i)) := by
  obtain ⟨flds,c,oid,v,hl,hrd,hav⟩ := hm
  have hq := ValueSets.ValueSet.answers_sound hR hav
  have hvv : isVal v = true := ValueSets.ValueSet.mem_isVal hav
  have step : Step h (.readAt fld (ρ i)) h v := by rw [hl]; exact hrd.step
  cases n with
  | zero => exact base
  | succ n =>
    obtain ⟨hrf, base⟩ := base
    refine ⟨hrf, ?_⟩
    rcases base with (⟨hval,_,_⟩ | hth) | ⟨U,h',t',hx,hu,step',hh',hs'⟩
    · rw [hl] at hval; simp [isVal] at hval
    · exact absurd step hth.no_step
    · obtain ⟨rfl,rfl⟩ := Step_det step' step
      exact Or.inr ⟨U,h',t',hx,hu,step',hh',slice_value hs' hvv hsub hq⟩

/-- Whether a string-keyed index reaches a key. -/
def stringIndex (d : IndexKeys × α) (fld : PropKey) : Bool :=
  d.1 == .strings && match fld with | .str _ => true | .sym _ => false

/-- Whether every alternative is a plain record naming the field `fld`,
required or optional, or a dictionary whose string index reaches it: a read
of it is then of a location of the object, or, where the key is absent,
`undefined`, since such an object has no prototype. -/
def optionalOperand (cs : List (PositiveNormalization.Clause α)) (fld : PropKey) : Bool :=
  !cs.isEmpty && cs.all fun c => match c with
    | .refs a _ vs os _ _ _ => a.any (fun p => decide (p.1 = fld)) ||
      vs.any (fun p => p.1 != lengthKey && decide (p.1 = fld)) || os.any (fun o => decide (o.key = fld))
    | .dict _ _ _ ds _ _ _ cs _ => (ds ++ cellViews cs).any (stringIndex · fld)
    | _ => false

/-- What such a read finds: the object, and, where it has the key, a
location whose contract admits only values, or else no prototype. -/
theorem optionalOperand_sound [DecidableEq ι] {G : NormalGraph ι} {Ref fld n W v}
    (hr : optionalOperand (expand G Ref) fld = true) (hv : meaning G Ref (n+1) W v) :
    ∃ flds oid, v = .objAt flds .absent oid ∧
      (∀ l, flds.lookup fld = some l → ∃ c : Ctr (n+1), lookup W l = some c ∧
        ∀ (W' : WorldT 0) (u : Val), c 0 (by omega) W' u → isVal u = true) ∧
      (flds.lookup fld = none → flds.lookup CallArguments.protoField = none) := by
  simp only [optionalOperand, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hr
  have hp : G.plainTy Ref = true := by
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hr.1
    exact plain_of_mem_expand (c := c) hc
  obtain ⟨c,hm,hc,-⟩ := (expand_sem G Ref hp (n+1) W v).mp hv
  have hb := hr.2 c hm
  cases c with
  | refs a bs vs os ms ks =>
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne] at hb
    obtain ⟨⟨flds, oid, hvf, -, hrec⟩, _⟩ := hc.1
    subst hvf
    refine ⟨flds, oid, rfl, ?_, ?_⟩
    · intro l hl
      rcases hb with (⟨⟨g, s, El⟩, hmem, rfl⟩ | ⟨⟨g, El⟩, hmem, hne, rfl⟩) | ⟨o, hmem, rfl⟩
      · obtain ⟨l', c', hl', hw, -, hag⟩ := hrec g s (meaning G El)
          (ReferenceConjunctions.mem_famsOf.mpr ⟨El, hmem, rfl⟩)
        rw [hl] at hl'
        cases hl'
        exact ⟨c', hw, fun W' u hu => meaning_valOnly G El 0 W' u ((hag 0 (by omega) W' u).mp hu)⟩
      · obtain ⟨flds', loc, ctr, oid', obj, key, hw, imp⟩ :=
          viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨El, hmem, rfl⟩) hne hc.2.1
        cases obj
        rw [hl] at key
        cases key
        exact ⟨ctr, hw, fun W' u hu => meaning_valOnly G El 0 W' u (imp 0 (by omega) W' u hu)⟩
      · obtain ⟨c', hw, hsc⟩ := optT_present (List.mem_map.mpr ⟨o, hmem, rfl⟩) hc.2.2.1 hl
        exact ⟨c', hw, fun W' u hu => meaning_valOnly G o.type 0 W' u ((hsc 0 (by omega) W' u).1 hu)⟩
    · intro hl
      rcases hb with (⟨⟨g, s, El⟩, hmem, rfl⟩ | ⟨⟨g, El⟩, hmem, hne, rfl⟩) | ⟨o, hmem, rfl⟩
      · obtain ⟨l', c', hl', _⟩ := hrec g s (meaning G El)
          (ReferenceConjunctions.mem_famsOf.mpr ⟨El, hmem, rfl⟩)
        rw [hl] at hl'
        cases hl'
      · obtain ⟨flds', loc, ctr, oid', obj, key, _⟩ :=
          viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨El, hmem, rfl⟩) hne hc.2.1
        cases obj
        rw [hl] at key
        cases key
      · exact optT_no_proto (List.mem_map.mpr ⟨o, hmem, rfl⟩) hc.2.2.1 hl
  | dict a bs vs ds os ms ks cs =>
    obtain ⟨d, hd, hidx⟩ := List.any_eq_true.mp hb
    simp only [stringIndex, Bool.and_eq_true, beq_iff_eq] at hidx
    obtain ⟨hstr, hkey⟩ := hidx
    have hadm : d.1.Admits fld := by
      rw [hstr]; cases fld with
      | str _ => trivial
      | sym _ => simp at hkey
    obtain ⟨-, -, ⟨hds, hcs⟩, -⟩ := hc
    -- Each index the clause states is a view or a cell over the object:
    -- an object with no prototype whose string keys hold the index's values.
    have hview : dictViewT d.1 (meaning G d.2) (n+1) W v := by
      rcases List.mem_append.mp hd with hd | hd
      · exact hds d hd
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
        exact dictCellT_view (hcs y hy)
    obtain ⟨flds, oid, hvf, hproto, hkeys⟩ := hview
    subst hvf
    refine ⟨flds, oid, rfl, fun l hl => ?_, fun _ => hproto.1⟩
    obtain ⟨c', hw, hag⟩ := hkeys fld l hl hadm
    exact ⟨c', hw, fun W' u hu => meaning_valOnly G d.2 0 W' u (hag 0 (by omega) W' u hu)⟩
  | _ => simp at hb

/-- A read of a field that may be optional: it records a read link that also
covers the absent key, where it gave `undefined`. -/
theorem optionalRead_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k i fld Ref A ρ n W h}
    (ht : HasTyUsing G images Γ (.readAt fld (.var i)) A) (hi : Γ[i]? = some Ref)
    (hr : optionalOperand (expand G Ref) fld = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (readFrame k i fld true) ε (push v ρ) h') n W h
      (.readAt fld (ρ i)) := by
  cases n with
  | zero => exact href
  | succ n =>
    obtain ⟨flds, oid, hl, hpres, habs⟩ := optionalOperand_sound hr (he.2 i Ref hi)
    have hs : Safe (excOf G) (meaning G A) (n+1) W h (.readAt fld (ρ i)) := by
      simpa [instantiate] using ht.sound (n+1) W h ρ he hw hh (by simpa [instantiate] using href)
    rw [hl] at hs ⊢
    have out : ∀ u, HeapLinks.ReadGave flds fld h u →
        HeapKnowledge.Holds (readFrame k i fld true) ε (push u ρ) h := by
      intro u hu
      have hout := HeapKnowledge.shift_holds (v := u) hk
      refine HeapKnowledge.withReadAtoms_holds ⟨hout.1,hout.2.1,?_,hout.2.2.2⟩
      intro link hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
        simp only [Bool.false_eq_true, ite_false, ite_true]
        exact ⟨flds, .absent, oid, (HeapLinks.aliases_eq hk.2.2.1 hj).trans hl, hu⟩
      · exact hout.2.2.1 link hm
    cases hlk : flds.lookup fld with
    | some l =>
      obtain ⟨c, hc, hvals⟩ := hpres l hlk
      obtain ⟨u,hu,hmm⟩ := hh.1.2 l c hc
      have hval := hvals _ u (hmm 0 (by omega))
      apply one_step rfl hval (.readField hlk hu) _ hs
      exact out u (by simp [HeapLinks.ReadGave, hlk, hu])
    | none =>
      apply one_step rfl rfl (.readMissing hlk (habs hlk)) _ hs
      exact out .undef (by simp [HeapLinks.ReadGave, hlk, habs hlk])

theorem value_sound {G : NormalGraph ι} {Γ k i R A ρ n W h}
    (hr : valuesAt G Γ k i = some R) (hc : includes G A R = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (href : RefsOk W (ρ i)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (withResult (copy k i) R) ε (push v ρ) h') n W h (ρ i) := by
  have hv := valuesAt_sound hr he hk
  have hval : isVal (ρ i) = true := ValueSets.ValueSet.mem_isVal hv
  exact HeapObservations.value hval (includes_sound hc hv n W)
    (result_holds (copy_holds hk) hv) href

/-- A read link from `i`, or a slot an alias link equates with it, through
`fld` to `y`: the link a read records. -/
def linksField (k : Knowledge) (i y : Nat) (fld : PropKey) : Bool :=
  k.links.any fun g => (HeapLinks.aliases k.links i).contains g.cell && g.value == y &&
    !g.alias && g.field == fld

/-- A linked read's output: a copy of the linked value, whose links the copy
restates of the result, with what the knowledge states of paths through the
read field restated of the result (`HeapKnowledge.readAtoms`, the read
bridge), as a read the link does not give states. -/
def linkedOutput (k : Knowledge) (y : Nat) : Knowledge := HeapKnowledge.withReadAtoms (copy k y)

/-- **A linked read.** Where a read link says the object in `i` holds the
value of `y` at its field, the read gives that value, which has `y`'s type. -/
theorem linkedRead_sound {G : NormalGraph ι} {Γ k i y fld B A ρ n W h}
    (hl : linksField k i y fld = true) (hB : Γ[y]? = some B)
    (hsub : FamLe (meaning G B) (meaning G A))
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (.readAt fld (ρ i))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (linkedOutput k y) ε (push v ρ) h') n W h (.readAt fld (ρ i)) := by
  obtain ⟨g,hg,hm⟩ := List.any_eq_true.mp hl
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_iff_mem] at hm
  obtain ⟨⟨⟨hal,hv⟩,ha⟩,hf⟩ := hm
  have hc : ρ g.cell = ρ i := HeapLinks.aliases_eq hk.2.2.1 hal
  have hgl := hk.2.2.1 g hg
  simp only [ha, Bool.false_eq_true, ite_false] at hgl
  have hread : ∃ flds c oid, ρ i = .objAt flds c oid ∧ ReadGave flds fld h (ρ y) := by
    split at hgl
    · obtain ⟨flds,c,oid,ho,hr⟩ := hgl
      exact ⟨flds,c,oid,hc ▸ ho,hf ▸ hv ▸ hr⟩
    · obtain ⟨flds,c,oid,l,ho,hlk,hl⟩ := hgl
      exact ⟨flds,c,oid,hc ▸ ho,ReadGave.present (hf ▸ hlk) (hv ▸ hl)⟩
  obtain ⟨flds,c,oid,ho,hr⟩ := hread
  have hty := he.2 y B hB
  have hval := (meaning_value hty).1
  cases n with
  | zero => exact href
  | succ n =>
    rw [ho] at href ⊢
    exact ⟨href, .inr ⟨trunc n (Nat.le_succ n) W, h, ρ y, WExt_refl _, WorldAdm_trunc _ hw, hr.step,
      HeapOk_trunc n W h hh,
      HeapObservations.value hval (hsub _ _ _ ((meaning_adm G B).down n W _ hty))
        (HeapKnowledge.withReadAtoms_holds (copy_holds hk)) (RefsOk_trunc _ (hr.refs hh))⟩⟩

/-- **What an arbitrary expression keeps** (a call included): the knowledge
of the empty support (`Knowledge.heapFree`), past the result slot. Its facts
are the note's assertions over variables alone, which are invariant (the
note, Derivations, "The modality"), and the separation facts, which the
note's language lacks and (T3) keeps (`Footprints.heapFree_supports`). -/
def ordinaryOutput (k : Knowledge) : Knowledge := (HeapKnowledge.shift k).heapFree

/-- **What an arbitrary expression keeps holds at every heap it ends in**:
the tolerant frame at the empty support, from the heap it starts in
(`Footprints.heapFree_frame`). -/
theorem ordinaryOutput_holds {k : Knowledge} {ρ : Env} {h : Heap} (hk : HeapKnowledge.Holds k ε ρ h) (v : Tm)
    (h' : Heap) : HeapKnowledge.Holds (ordinaryOutput k) ε (push v ρ) h' :=
  Footprints.heapFree_frame (HeapKnowledge.shift_holds hk) h'

theorem ordinary_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {subtyping : BodySubtyping G} {Γ k t A ρ n W h}
    (ht : HasTyUsing G images (subtyping := subtyping) Γ t A) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (instantiate 0 ρ t)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (ordinaryOutput k) ε (push v ρ) h') n W h (instantiate 0 ρ t) :=
  of_value_property (fun _ _ h' v _ => ordinaryOutput_holds hk v h') (ht.sound n W h ρ he hw hh href)

/-- The named fields, invariant fields and readonly views, of every
record-typed slot: the locations a fresh allocation is known to differ from,
read off the context's contracts. A slot of a union of records has the fields
every one of them names. -/
def contractFields [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) : List (Nat × PropKey) :=
  Γ.zipIdx.flatMap fun (A, s) => match (expand G A).head? with
    | some c => (clauseKeys c).eraseDups.filterMap fun f =>
        if fieldOperand (expand G A) f then some (s, f) else none
    | none => []

theorem contractFields_mem [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {s f}
    (hm : (s, f) ∈ contractFields G Γ) :
    ∃ Ref, Γ[s]? = some Ref ∧ fieldOperand (expand G Ref) f = true := by
  obtain ⟨⟨A,s'⟩,hA,hsel⟩ := List.mem_flatMap.mp hm
  simp only at hsel
  split at hsel
  · obtain ⟨g,_,hg⟩ := List.mem_filterMap.mp hsel
    split at hg
    · rename_i hf
      cases hg
      exact ⟨A, List.mem_zipIdx_iff_getElem?.mp hA, hf⟩
    · cases hg
  · simp at hsel

/-- Allocation retains facts about old cells and records the fresh object: one
assertion per field whose initializer is known to hold a supported primitive
predicate (`Rs`). Its locations are fresh, so every own location of it is
separated from every contract field (`others`) of the context's `n` slots,
whatever it holds: one separation fact (`HeapSeparation.allocate`). -/
def allocOutput (k : Knowledge) (Rs : List (PropKey × ValueSets.ValueSet)) (n : Nat)
    (others : List (Nat × PropKey)) : Knowledge :=
  ⟨(Rs.map fun p => (⟨0,p.2,p.1⟩ : Fact)) ++ HeapFacts.shift k.cells, HeapFacts.shift k.values,
    (HeapKnowledge.shift k).links, HeapSeparation.allocate k.separation n others, HeapKnowledge.shiftElems k.elems,
    HeapKnowledge.shiftIndices k.indices⟩

/-- The read links a literal's allocation gives: its field `f`, initialized
by slot `i`, holds what that slot held, one slot further. -/
def freshLinks (parts : List (PropKey × Nat)) : HeapLinks.Links :=
  parts.map fun p => ⟨0, p.2 + 1, false, p.1, false⟩

/-- A literal's allocation output, with the read links of its fields and, where
the literal allocates no prototype, its own-key upper bound. -/
def allocLinked (k : Knowledge) (Rs : List (PropKey × ValueSets.ValueSet)) (n : Nat)
    (others : List (Nat × PropKey)) (parts : List (PropKey × Nat)) : Knowledge :=
  let base := allocOutput k Rs n others
  let keys := parts.map Prod.fst
  let ownVal : Facts :=
    if keys.contains CallArguments.protoField then []
    else [⟨0, ValueSets.ValueSet.ofOwnKeys keys, valueField⟩]
  { base with values := ownVal ++ base.values, links := base.links ++ freshLinks parts }

private theorem lookup_slots_none : ∀ {base : Nat} {ns : List PropKey} {k : PropKey},
    k ∉ ns → (slots base ns).lookup k = none
  | _, [], _, _ => rfl
  | base, f :: fs, k, h => by
    have hne : (k == f) = false := beq_false_of_ne (fun heq => h (heq ▸ List.mem_cons_self ..))
    simp only [slots, List.lookup, hne]
    exact lookup_slots_none (fun hm => h (List.mem_cons_of_mem _ hm))

private theorem slots_fst_mem : ∀ {base : Nat} {ns : List PropKey} {p : PropKey × Nat},
    p ∈ slots base ns → p.1 ∈ ns
  | _, [], _, h => by simp [slots] at h
  | base, f :: fs, p, h => by
    simp only [slots, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (slots_fst_mem h)

theorem slots_snd_ge : ∀ {base : Nat} {ns : List PropKey} {l : Nat},
    l ∈ (slots base ns).map Prod.snd → base ≤ l
  | _, [], _, h => by simp [slots] at h
  | base, f :: fs, l, h => by
    simp only [slots, List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ base) (slots_snd_ge h)

/-- A fresh object's field locations lie past the old heap's end; a contract
field of a slot holds a heap value, so it lies below it. -/
theorem fresh_apart_from [DecidableEq ι] {G : NormalGraph ι} {Γ ρ n W h} {ns : List PropKey} {code : CallCode} {oid base : Nat}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h) (hb : h.length ≤ base) :
    ∀ s g, (s, g) ∈ contractFields G Γ →
      HeapSeparation.Apart (push (.objAt (slots base ns) code oid) ρ) 0 none (s + 1) g := by
  intro s g hm l l' hl hl'
  obtain ⟨Ref,hidx,hfo⟩ := contractFields_mem hm
  obtain ⟨_,flds1,code0,oid0,l1,c1,hl0,hfd1,hlookup,_⟩ := fieldOperand_sound hfo (he.2 s Ref hidx)
  obtain ⟨u,hu,_⟩ := hh.1.2 l1 c1 hlookup
  have hlt : l1 < h.length := List.getElem?_eq_some_iff.mp hu |>.1
  have hge : base ≤ l := slots_snd_ge (by simpa [push, HeapSeparation.At] using hl)
  simp only [push, hl0, HeapSeparation.At, List.mem_singleton, exists_eq_left] at hl'
  have : l' = l1 := Option.some.inj (hl'.symm.trans hfd1)
  omega


theorem fresh_apart [DecidableEq ι] {G : NormalGraph ι} {Γ ρ n W h} {ns : List PropKey} {code : CallCode} {oid : Nat}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h) :
    ∀ s g, (s, g) ∈ contractFields G Γ →
      HeapSeparation.Apart (push (.objAt (slots h.length ns) code oid) ρ) 0 none (s + 1) g := by
  exact fresh_apart_from he hh (Nat.le_refl _)

/-- The slots a fresh allocation's initializers stand in, with the field each
one fills. Nothing else can frame facts: every initializer must already be a
value this state knows about. -/
def allocationParts : List PropKey → List Tm → Option (List (PropKey × Nat))
  | [], [] => some []
  | f :: fs, .var i :: as => (allocationParts fs as).map ((f, i) :: ·)
  | _, _ => none

def allocationSlots : Tm → Option (List (PropKey × Nat))
  | .makeAt _ ns inits => allocationParts ns inits
  | _ => none

/-- What the initializers are known to hold, field by field, where that is a
supported primitive predicate; a field whose initializer is not has no fact. -/
def allocationFacts (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge)
    (slots : List (PropKey × Nat)) : List (PropKey × ValueSets.ValueSet) :=
  slots.filterMap fun p => (valuesAt G Γ k p.2).map (p.1, ·)

theorem allocationParts_eq : ∀ {ns inits parts}, allocationParts ns inits = some parts →
    ns = parts.map Prod.fst ∧ inits = parts.map fun p => Tm.var p.2 := by
  intro ns
  induction ns with
  | nil => intro inits parts h; cases inits <;> simp_all [allocationParts]
  | cons f fs ih =>
    intro inits parts h
    cases inits with
    | nil => simp [allocationParts] at h
    | cons a as =>
      cases a <;> simp only [allocationParts] at h
      all_goals try simp at h
      rename_i i
      cases hr : allocationParts fs as with
      | none => rw [hr] at h; simp at h
      | some rest =>
        rw [hr] at h
        simp only [Option.some.injEq] at h
        obtain ⟨a, ha, rfl⟩ := h
        subst ha
        obtain ⟨h1,h2⟩ := ih hr
        subst h1; subst h2
        simp

theorem allocationSlots_eq {t : Tm} {parts : List (PropKey × Nat)}
    (h : allocationSlots t = some parts) :
    ∃ code, t = .makeAt code (parts.map Prod.fst) (parts.map fun p => .var p.2) := by
  unfold allocationSlots at h
  split at h
  · rename_i code ns inits
    obtain ⟨h1,h2⟩ := allocationParts_eq h
    exact ⟨code, by rw [h1, h2]⟩
  · simp at h

theorem alloc_sound [DecidableEq ι] {G : NormalGraph ι} {Γ k A ρ n W h} {code : CallCode}
    {parts : List (PropKey × Nat)}
    (hnd : (parts.map Prod.fst).Nodup)
    (hin : ∀ p ∈ parts, p.2 < Γ.length)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hs : Safe (excOf G) (meaning G A) n W h
      (.makeAt code (parts.map Prod.fst) (parts.map fun p => ρ p.2))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds
        (allocLinked k (allocationFacts G Γ k parts) Γ.length (contractFields G Γ) parts)
        ε (push v ρ) h')
      n W h (.makeAt code (parts.map Prod.fst) (parts.map fun p => ρ p.2)) := by
  have hval : ∀ p ∈ parts, isVal (ρ p.2) = true := fun p hp =>
    (meaning_value (he.2 p.2 _ (List.getElem?_eq_getElem (hin p hp)))).1
  have hvals : ∀ v ∈ parts.map (fun p => ρ p.2), isVal v = true := by
    intro v hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact hval p hp
  apply one_step rfl rfl (.makeFields hvals (by simp)) _ hs
  have hshift := HeapKnowledge.shift_holds
    (v := Tm.objAt (slots h.length (parts.map Prod.fst)) code
      (h.length + (parts.map fun p => ρ p.2).length)) hk
  -- The allocation's effect is empty: the tolerant frame at `all` keeps
  -- every fact of the entry.
  have hkx : HeapKnowledge.Holds k ε ρ (h ++ (parts.map fun p => ρ p.2) ++ [.nul]) := by
    simpa only [List.append_assoc] using
      Footprints.knowledge_frame_empty hk (Footprints.Closed.holds_empty.mpr (List.prefix_append h _))
  have hshiftx := HeapKnowledge.shift_holds
    (v := Tm.objAt (slots h.length (parts.map Prod.fst)) code
      (h.length + (parts.map fun p => ρ p.2).length)) hkx
  -- Field `p.1` of the fresh object is at its `i`-th location, which holds
  -- slot `p.2`'s value.
  have hfield : ∀ i (hi : i < parts.length),
      (slots h.length (parts.map Prod.fst)).lookup parts[i].1 = some (h.length + i) ∧
      (h ++ (parts.map fun p => ρ p.2) ++ [.nul])[h.length + i]? = some (ρ parts[i].2) := by
    intro i hi
    constructor
    · have hname : (parts.map Prod.fst)[i]'(by simpa using hi) = parts[i].1 := by simp
      rw [← hname]
      exact lookup_slots hnd (by simpa using hi)
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_eq_getElem (by simpa using hi)]
      simp
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    simp only [allocLinked, allocOutput] at hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hf
      obtain ⟨p,hp,hpq⟩ := List.mem_filterMap.mp hq
      obtain ⟨R,hR,rfl⟩ := Option.map_eq_some_iff.mp hpq
      obtain ⟨i,hi,hpi⟩ := List.mem_iff_getElem.mp hp
      have hq := valuesAt_sound hR he hk
      refine ⟨slots h.length (parts.map Prod.fst), code, h.length + (parts.map fun p => ρ p.2).length,
        ρ p.2, rfl, ReadGave.present (l := h.length + i) ?_ ?_, hq⟩
      · have hname : (parts.map Prod.fst)[i]'(by simpa using hi) = p.1 := by simp [hpi]
        rw [← hname]
        exact lookup_slots hnd (by simpa using hi)
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem?_eq_getElem (by simpa using hi)]
        simp [hpi]
    · exact hshiftx.1 f hf
  · intro f hf
    simp only [allocLinked, allocOutput] at hf
    rcases List.mem_append.mp hf with hf | hf
    · split at hf
      · cases hf
      · rename_i hnp
        simp only [List.mem_singleton] at hf
        subst hf
        have hnot : CallArguments.protoField ∉ parts.map Prod.fst := by
          simpa [List.contains_iff_mem] using hnp
        simp only [push, ValueSets.ValueSet.ofOwnKeys, ValueSets.ValueSet.mem, ValueSets.Obj.mem,
          List.all_nil, Bool.true_and, ValueSets.OwnKeys.mem, Bool.and_eq_true,
          Option.isNone_iff_eq_none, List.all_eq_true, List.contains_iff_mem]
        exact ⟨lookup_slots_none hnot, fun p hp => slots_fst_mem hp⟩
    · exact hshift.2.1 f hf
  · simp only [allocLinked, allocOutput]
    refine ⟨fun g hg => ?_, HeapSeparation.allocate_holds hk.2.2.2.1 (fresh_apart he hh),
      hshiftx.2.2.2.2.1, hshiftx.2.2.2.2.2⟩
    rcases List.mem_append.mp hg with hg | hg
    · exact hshiftx.2.2.1 g hg
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      obtain ⟨hl, hv⟩ := hfield i hi
      simp only [Bool.false_eq_true, ite_false]
      exact ⟨_, _, _, h.length + i, rfl, hl, by simpa [push] using hv⟩

/-- An object allocated past the heap's end keeps what was known of the old
heap, and its field locations are separated from every contract field of the
context's record-typed slots. -/
theorem fresh_holds [DecidableEq ι] {G : NormalGraph ι} {Γ k ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (ns : List PropKey) (vs : List Val) (code : CallCode) :
    HeapKnowledge.Holds (allocOutput k [] Γ.length (contractFields G Γ))
      ε (push (.objAt (slots h.length ns) code oid) ρ) (h ++ vs ++ [.nul]) := by
  -- The allocation's effect is empty: the tolerant frame at `all` keeps
  -- every fact of the entry.
  have hkx : HeapKnowledge.Holds k ε ρ (h ++ vs ++ [.nul]) := by
    simpa only [List.append_assoc] using
      Footprints.knowledge_frame_empty hk (Footprints.Closed.holds_empty.mpr (List.prefix_append h _))
  have hshift := HeapKnowledge.shift_holds (v := Tm.objAt (slots h.length ns) code oid) hkx
  refine ⟨?_, hshift.2.1, hshift.2.2.1, HeapSeparation.allocate_holds hk.2.2.2.1 (fresh_apart he hh),
    hshift.2.2.2.2.1, hshift.2.2.2.2.2⟩
  intro f hf
  simp only [allocOutput, List.map_nil, List.nil_append] at hf
  exact hshift.1 f hf

/-- A merge's output read links: non-optional string-field read links of `b`
(copied non-dropped keys) and of `a` (non-spine keys `b` never copies) carried
onto the freshly merged object at slot `0`. -/
@[nospecialize] def mergeLinks [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge)
    (d : List PropKey) (a b : Nat) : HeapLinks.Links :=
  let asA := HeapLinks.aliases k.links a
  let asB := HeapLinks.aliases k.links b
  let B := Γ.getD b []
  k.links.filterMap fun l =>
    if l.alias || l.optional then none
    else match l.field with
      | .str f =>
        if (asB.contains l.cell && copiedKey (.str f) && !d.contains (.str f)) ||
           (asA.contains l.cell && f != "[]" && ObjectMerge.srcNever G B d (.str f))
        then some ⟨0, l.value + 1, false, .str f, false⟩
        else none
      | .sym _ => none

/-- Rewrites a path `(s, p)` across a merge into slot `0` when its first field
is preserved from `a` or `b`, otherwise shifts `s` by `1`. -/
def mergePath (asA asB : List Nat) (okA okB : String → Bool) (s : Nat) (p : List String) : Bool × Nat :=
  match p with
  | f :: _ =>
    if (asB.contains s && okB f) || (asA.contains s && okA f) then (true, 0) else (false, s + 1)
  | [] => (false, s + 1)

/-- Rewrites a linear term across a merge: field-rooted paths preserved from
`a` or `b` re-root at slot `0`; all other current terms shift by `1`. -/
def mergeTerm (asA asB : List Nat) (okA okB : String → Bool) (t : HeapKnowledge.Term) :
    Bool × HeapKnowledge.Term :=
  if t.atEntry then (false, t)
  else
    let (moved, s') := mergePath asA asB okA okB t.slot t.path
    (moved, HeapKnowledge.Term.now t.kind s' t.path)

/-- Rewrites an index shift across a merge. -/
def mergeShift (asA asB : List Nat) (okA okB : String → Bool) (sh : HeapKnowledge.IndexShift) :
    Bool × HeapKnowledge.IndexShift :=
  let pairs := sh.terms.map fun (t, c) =>
    let (m, t') := mergeTerm asA asB okA okB t
    (m, (t', c))
  (pairs.any Prod.fst, ⟨pairs.map Prod.snd, sh.offset⟩)

/-- Rewrites a quantified body guard target across a merge. -/
def mergeTarget (asA asB : List Nat) (okA okB : String → Bool) : HeapKnowledge.ElemTarget → Bool × HeapKnowledge.ElemTarget
  | .self ep => (false, .self ep)
  | .parallel s p sh ep =>
    let (m, s') := mergePath asA asB okA okB s p
    let (ms, sh') := mergeShift asA asB okA okB sh
    (m || ms, .parallel s' p sh' ep)

/-- Rewrites a quantified body variable across a merge. -/
def mergeBound (asA asB : List Nat) (okA okB : String → Bool) : HeapKnowledge.Bound → Bool × HeapKnowledge.Bound
  | .free t => let (m, t') := mergeTerm asA asB okA okB t; (m, .free t')
  | .parallel s p sh k ep =>
    let (m, s') := mergePath asA asB okA okB s p
    let (ms, sh') := mergeShift asA asB okA okB sh
    (m || ms, .parallel s' p sh' k ep)
  | b => (false, b)

/-- Rewrites a quantified body clause across a merge. -/
def mergeBodyClause (asA asB : List Nat) (okA okB : String → Bool) :
    HeapKnowledge.BodyClause → Option (Bool × HeapKnowledge.BodyClause)
  | .clause C =>
    let mb := C.vars.any fun b => (mergeBound asA asB okA okB b).1
    (C.mapVars fun b => some (mergeBound asA asB okA okB b).2).map fun C' => (mb, .clause C')
  | .guarded t g b => do
    let (mt, t') := mergeTarget asA asB okA okB t
    let (mb, b') ← mergeBodyClause asA asB okA okB b
    pure (mt || mb, .guarded t' g b')
  | .either a b => do
    let (ma, a') ← mergeBodyClause asA asB okA okB a
    let (mb, b') ← mergeBodyClause asA asB okA okB b
    pure (ma || mb, .either a' b')

/-- Rewrites a guard path root across a merge: field-rooted paths on `b` (when
`a` never holds the field or a prototype) or `a` (when `b` never copies the
field) re-root onto slot `0`, preserving both present values and absent
(`undefined`) fields; all other roots shift by `1`. -/
def mergeGuardPath (asA asB : List Nat) (okA okBGuard : String → Bool) (s : Nat) : List String → Bool × Nat
  | f :: _ =>
    if (asB.contains s && okBGuard f) || (asA.contains s && okA f) then (true, 0) else (false, s + 1)
  | [] => (false, s + 1)

def mergeIndexBound (asA asB : List Nat) (okA okB : String → Bool) (b : HeapKnowledge.IndexBound) :
    Bool × HeapKnowledge.IndexBound :=
  match b.base with
  | none => (false, b)
  | some t =>
    let (m, t') := mergeTerm asA asB okA okB t
    (m, { b with base := some t' })

/-- Rewrites an unconditional index fact across a merge, returning `(moved, F')`
where `moved` records whether at least one path moved onto slot `0`. -/
def mergeFact (asA asB : List Nat) (okA okB okBGuard : String → Bool) : IndexFact → Option (Bool × IndexFact)
  | .linear F =>
    let pairs := F.vars.map fun t => (t, mergeTerm asA asB okA okB t)
    (F.mapVars fun t => some (mergeTerm asA asB okA okB t).2).map fun F' => (pairs.any (·.2.1), .linear F')
  | .spineApart s p o q =>
    let (m1, s') := mergePath asA asB okA okB s p
    let (m2, o') := mergePath asA asB okA okB o q
    some (m1 || m2, .spineApart s' p o' q)
  | .every s p start stop body =>
    let (ms, s') := mergePath asA asB okA okB s p
    let (msta, start') := mergeIndexBound asA asB okA okB start
    let (mst, stop') := mergeIndexBound asA asB okA okB stop
    match body.mapM (mergeBodyClause asA asB okA okB) with
    | some pairs => some (ms || msta || mst || pairs.any (·.1), .every s' p start' stop' (pairs.map (·.2)))
    | none => none
  | .guarded s p tag inner =>
    let (mg, s') := mergeGuardPath asA asB okA okBGuard s p
    (mergeFact asA asB okA okB okBGuard inner).map fun (mi, inner') => (mg || mi, .guarded s' p tag inner')
  | _ => none

/-- The index atoms preserved onto the freshly merged object at slot `0`. -/
@[nospecialize] def mergeIndices [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge)
    (d : List PropKey) (a b : Nat) : List IndexAtom :=
  let asA := HeapLinks.aliases k.links a
  let asB := HeapLinks.aliases k.links b
  let A := Γ.getD a []
  let B := Γ.getD b []
  let okB := fun f => copiedKey (.str f) && !d.contains (.str f)
  let okA := fun f => f != "[]" && ObjectMerge.srcNever G B d (.str f)
  let okBGuard := fun f => okB f && !ObjectMerge.indexKey (.str f) &&
    ObjectMerge.accNever G A (.str f) && ObjectMerge.accNever G A CallArguments.protoField
  k.indices.filterMap fun atom =>
    if atom.cond.isSome then none
    else match mergeFact asA asB okA okB okBGuard atom.fact with
      | some (true, F') => some { fact := F' }
      | _ => none

/-- A merge's output knowledge: the fresh allocation's knowledge plus read links
and field-rooted index facts preserved from `a` and `b`. -/
@[nospecialize] def mergeLinked [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge)
    (d : List PropKey) (a b : Nat) : Knowledge :=
  let base := allocOutput k [] Γ.length (contractFields G Γ)
  { base with
    links := base.links ++ mergeLinks G Γ k d a b
    indices := base.indices ++ mergeIndices G Γ k d a b }

private theorem lookup_slots_of_lookup {base : Nat} {ps : List (PropKey × Tm)} {h : Heap} {k : PropKey} {v : Tm}
    (hnd : (ps.map Prod.fst).Nodup) (hlk : ps.lookup k = some v) (hbase : base = h.length) :
    ∃ l, (slots base (ps.map Prod.fst)).lookup k = some l ∧ (h ++ ps.map Prod.snd ++ [.nul])[l]? = some v := by
  subst hbase
  have hmem : (k, v) ∈ ps := HeapKnowledge.lookup_mem' hlk
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨h.length + i, ?_, ?_⟩
  · have hname : (ps.map Prod.fst)[i]'(by simpa using hi) = k := by simp [hpi]
    rw [← hname]
    exact lookup_slots hnd (by simpa using hi)
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    simp [hpi]

private theorem heap_val_isVal {n : Nat} {W : WorldT n} {h : Heap} (hh : HeapOk n W h) {l : Nat} {v : Tm}
    (hv : h[l]? = some v) : isVal v = true := by
  have hlt : l < (entries W).length := by
    have := (List.getElem?_eq_some_iff.mp hv).1
    have hlen : h.length = (entries W).length := by simpa using hh.1.1
    omega
  obtain ⟨r, hr⟩ := roleAt_some hlt
  obtain ⟨u, hu, hsh⟩ := hh.2 l r hr
  rw [hv] at hu; cases hu
  cases r with
  | mk b o =>
    cases b with
    | field _ | cell _ | elem =>
      have hc := hsh.1
      cases v <;> simp_all [Cat, isSourceVal, isVal]
    | spine f => cases f with
      | array => obtain ⟨ls, rfl⟩ := hsh.1; rfl
      | view f N => obtain ⟨cs, rfl, _⟩ := hsh.1; rfl
    | identity => rw [hsh.1]; rfl

private theorem merge_readPath_eq [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps)
    {s : Nat} {p : List String} {w : Val}
    (hr : HeapKnowledge.readPath h (ρ s) p = some w) :
    HeapKnowledge.readPath (h ++ ps.map Prod.snd ++ [.nul])
      (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ
        (mergePath (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
          (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
          (fun f => copiedKey (.str f) && !d.contains (.str f)) s p).2) p = some w := by
  let r := Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)
  let h' := h ++ ps.map Prod.snd ++ [.nul]
  have hext : ∀ {u : Val} {q : List String} {z : Val},
      HeapKnowledge.readPath h u q = some z → HeapKnowledge.readPath h' u q = some z := fun hq => by
    have : h' = h ++ (ps.map Prod.snd ++ [.nul]) := by simp [h', List.append_assoc]
    rw [this]; exact HeapKnowledge.readPath_extend _ hq
  cases p with
  | nil =>
    simp only [mergePath, push]
    exact hext hr
  | cons f q =>
    simp only [mergePath]
    split
    · rename_i hcond
      simp only [push]
      cases hs : ρ s with
      | objAt fs cd oid =>
        rw [hs] at hr
        simp only [HeapKnowledge.readPath] at hr
        cases hlk : fs.lookup (.str f) with
        | none => simp only [hlk] at hr; cases hr
        | some l =>
          simp only [hlk] at hr
          cases hvl : h[l]? with
          | none => simp only [hvl] at hr; cases hr
          | some v =>
            simp only [hvl] at hr
            have hval : isVal v = true := heap_val_isVal hh hvl
            have hps : ps.lookup (.str f) = some v := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hcond
              rcases hcond with ⟨hmemB, hkB, hdB⟩ | ⟨hmemA, hspA, hnev⟩
              · have hsb : ρ b = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemB).symm.trans hs
                exact ObjectMerge.mergeParts_lookup_b hparts hsb hkB (by simpa using hdB) hlk hvl hval
              · have hsa : ρ a = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemA).symm.trans hs
                have hBm : meaning G (Γ.getD b []) n W (ρ b) := by
                  have hg := List.getElem?_eq_getElem hb
                  rw [List.getD_eq_getElem?_getD, hg]
                  exact he.2 b _ hg
                have hsp : PropKey.str f ≠ arraySpineKey := by
                  intro heq; simp [arraySpineKey] at heq; subst heq; simp at hspA
                exact ObjectMerge.mergeParts_lookup_a hnev hBm hparts hsa hsp hlk hvl hval
            obtain ⟨l', hl', hv'⟩ := lookup_slots_of_lookup (h := h) (ObjectMerge.mergeParts_nodup hparts) hps rfl
            simp only [HeapKnowledge.readPath, hl', hv']
            exact hext hr
      | _ => rw [hs] at hr; simp [HeapKnowledge.readPath] at hr
    · simp only [push]
      exact hext hr

private theorem merge_termValue_eq [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps) {t : HeapKnowledge.Term} {z : Int}
    (ht : HeapKnowledge.termValue ε ρ h t = some z) :
    HeapKnowledge.termValue ε
      (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
      (h ++ ps.map Prod.snd ++ [.nul])
      (mergeTerm (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
        (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f)) t).2 = some z := by
  unfold mergeTerm
  cases hae : t.atEntry
  · simp only [Bool.false_eq_true, ite_false]
    rw [HeapKnowledge.termValue_now hae] at ht
    rw [HeapKnowledge.termValue_now rfl]
    simp only [HeapKnowledge.termAt, Option.bind_eq_some_iff] at ht ⊢
    obtain ⟨w, hw, hkv⟩ := ht
    refine ⟨w, merge_readPath_eq hb he hk hh hparts hw, ?_⟩
    have : h ++ ps.map Prod.snd ++ [.nul] = h ++ (ps.map Prod.snd ++ [.nul]) := by simp [List.append_assoc]
    rw [this]
    cases hknd : t.kind with
    | value | view | strLength | bitMask _ => rw [hknd] at hkv; exact hkv
    | length => rw [hknd] at hkv; exact HeapKnowledge.lengthOf_extend _ hkv
  · simp only [ite_true]
    rw [HeapKnowledge.termValue_entry_invariant (ρ' := ρ) (h' := h) hae]
    exact ht

private theorem merge_shift_eval [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps) {sh : HeapKnowledge.IndexShift} {i j : Nat}
    (hsh : sh.eval ε ρ h i = some j) :
    (mergeShift (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
      (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
      (fun f => copiedKey (.str f) && !d.contains (.str f)) sh).2.eval ε
      (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
      (h ++ ps.map Prod.snd ++ [.nul]) i = some j := by
  let asA := HeapLinks.aliases k.links a
  let asB := HeapLinks.aliases k.links b
  let okA := fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f)
  let okB := fun f => copiedKey (.str f) && !d.contains (.str f)
  let ρ' := push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ
  let h' := h ++ ps.map Prod.snd ++ [.nul]
  let f : HeapKnowledge.Term → HeapKnowledge.Term := fun t => (mergeTerm asA asB okA okB t).2
  have hterms : (mergeShift asA asB okA okB sh).2.terms = sh.terms.map fun p => (f p.1, p.2) := by
    simp [mergeShift, f, List.map_map, Function.comp_def]
  have hdef : ∀ (ts : Linear.Form HeapKnowledge.Term),
      (ts.all fun p => (HeapKnowledge.termValue ε ρ h p.1).isSome) = true →
      ((ts.map fun p => (f p.1, p.2)).all fun p => (HeapKnowledge.termValue ε ρ' h' p.1).isSome) = true ∧
      Linear.Form.eval (HeapKnowledge.termValuation ε ρ' h') (ts.map fun p => (f p.1, p.2)) =
        Linear.Form.eval (HeapKnowledge.termValuation ε ρ h) ts := by
    intro ts
    induction ts with
    | nil => intro _; simp [Linear.Form.eval]
    | cons p ts ih =>
      intro hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hall.1
      have hz' : HeapKnowledge.termValue ε ρ' h' (f p.1) = some z :=
        merge_termValue_eq hb he hk hh hparts hz
      obtain ⟨hd, hev⟩ := ih hall.2
      refine ⟨?_, ?_⟩
      · simp [hz', hd]
      · simp [Linear.Form.eval, HeapKnowledge.termValuation, hz, hz', hev]
  simp only [HeapKnowledge.IndexShift.eval] at hsh ⊢
  split at hsh
  · rename_i hall
    obtain ⟨hd, hev⟩ := hdef sh.terms hall
    have hoff : (mergeShift asA asB okA okB sh).2.offset = sh.offset := rfl
    change (if _ : _ then _ else _) = some j
    rw [hterms, hoff, dite_eq_left, hev]
    · exact hsh
    · exact hd
  · cases hsh

private theorem mapM_mem_rev {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y', hy', ys', hys, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hy'⟩
    · obtain ⟨x', hx', hfx'⟩ := mapM_mem_rev hys y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

private theorem linearClause_holdsAt_mapVars_mp {V W : Type} {f : V → Option W}
    {val : V → Option Int} {val' : W → Option Int}
    {F : LinearClause V} {G : LinearClause W} (hm : F.mapVars f = some G)
    (hf : ∀ x ∈ F.vars, ∀ y z, f x = some y → val x = some z → val' y = some z)
    (hF : F.HoldsAt val) : G.HoldsAt val' := by
  induction F generalizing G with
  | atom F =>
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp hm
    refine ⟨fun y hy => ?_, (Linear.Fact.holds_mapVars hG fun x hx y hy => ?_).mpr hF.2⟩
    · obtain ⟨x, hx, hxy⟩ := Linear.Fact.mapVars_vars hG y hy
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
      simp [hf x hx y z hxy hz]
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
      simp [hz, hf x hx y z hy hz]
  | either A B ihA ihB =>
    simp only [LinearClause.mapVars, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨A', hA, B', hB, rfl⟩ := hm
    rcases hF with hA' | hB'
    · exact Or.inl (ihA hA (fun x hx => hf x (List.mem_append_left _ hx)) hA')
    · exact Or.inr (ihB hB (fun x hx => hf x (List.mem_append_right _ hx)) hB')

private theorem mergeBodyClause_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    {ls : List (Option Nat)} {i : Nat}
    (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps) :
    ∀ {C C' : HeapKnowledge.BodyClause} {m : Bool},
      mergeBodyClause (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
        (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f)) C = some (m, C') →
      C.HoldsAt ε ρ h ls i →
      C'.HoldsAt ε
        (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
        (h ++ ps.map Prod.snd ++ [.nul]) ls i
  | .clause F, C', m, hm, hF => by
    obtain ⟨F', hF', hpair⟩ := Option.map_eq_some_iff.mp hm
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨-, rfl⟩ := hpair
    have hext_eq : h ++ ps.map Prod.snd ++ [.nul] = h ++ (ps.map Prod.snd ++ [.nul]) := by
      simp [List.append_assoc]
    refine linearClause_holdsAt_mapVars_mp hF' (fun x _ y z hy hz => ?_) hF
    cases x with
    | free t =>
      cases hy
      exact merge_termValue_eq hb he hk hh hparts hz
    | index => cases hy; exact hz
    | elem | offset _ =>
      cases hy
      rw [hext_eq]
      exact HeapKnowledge.boundValue_extend (ps.map Prod.snd ++ [.nul]) hz
    | project k q =>
      cases hy
      rw [hext_eq]
      exact HeapKnowledge.boundValue_extend (ps.map Prod.snd ++ [.nul]) hz
    | parallel s1 p1 sh1 k1 ep1 =>
      cases hy
      simp only [mergeBound, HeapKnowledge.boundValue] at hz ⊢
      cases hsh : sh1.eval ε ρ h i with
      | none => simp [hsh] at hz
      | some j =>
        simp only [hsh] at hz
        rw [merge_shift_eval hb he hk hh hparts hsh]
        cases hrp : HeapKnowledge.readPath h (ρ s1) p1 with
        | none => simp [hrp] at hz
        | some arr =>
          simp only [hrp] at hz
          rw [merge_readPath_eq hb he hk hh hparts hrp]
          cases hea : HeapKnowledge.elementsOf arr with
          | none => simp [hea] at hz
          | some st' =>
            simp only [hea] at hz
            cases hls' : h[st']?.bind spineEntries with
            | none => simp [hls'] at hz
            | some ls' =>
              simp only [hls'] at hz
              simp only [hea, hext_eq, HeapKnowledge.spineEntries_extend _ hls']
              cases hli : ls'[j]? with
              | none => simp [hli] at hz
              | some o =>
                cases o with
                | none => simp [hli] at hz
                | some l =>
                  simp only [hli] at hz
                  obtain ⟨v, hv, ht⟩ := Option.bind_eq_some_iff.mp hz
                  exact Option.bind_eq_some_iff.mpr
                    ⟨v, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv,
                      HeapKnowledge.termValue_extend _ ht⟩
  | .guarded t g B, C', m, hm, hB => by
    simp only [mergeBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨mb, B'⟩, hB', -, rfl⟩ := hm
    have hext_eq : h ++ ps.map Prod.snd ++ [.nul] = h ++ (ps.map Prod.snd ++ [.nul]) := by
      simp [List.append_assoc]
    have hread : ∀ w, t.read ε ρ h ls i = some w →
        (mergeTarget (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
          (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
          (fun f => copiedKey (.str f) && !d.contains (.str f)) t).2.read ε
          (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
          (h ++ ps.map Prod.snd ++ [.nul]) ls i = some w := by
      intro w hw
      cases t with
      | self ep =>
        rw [hext_eq]
        exact HeapKnowledge.ElemTarget.read_extend _ hw
      | parallel s1 p1 sh1 ep1 =>
        simp only [mergeTarget, HeapKnowledge.ElemTarget.read] at hw ⊢
        cases hsh : sh1.eval ε ρ h i with
        | none => simp [hsh] at hw
        | some j =>
          simp only [hsh] at hw
          rw [merge_shift_eval hb he hk hh hparts hsh]
          cases hrp : HeapKnowledge.readPath h (ρ s1) p1 with
          | none => simp [hrp] at hw
          | some arr =>
            simp only [hrp] at hw
            rw [merge_readPath_eq hb he hk hh hparts hrp]
            cases hea : HeapKnowledge.elementsOf arr with
            | none => simp [hea] at hw
            | some st' =>
              simp only [hea] at hw
              cases hls' : h[st']?.bind spineEntries with
              | none => simp [hls'] at hw
              | some ls' =>
                simp only [hls'] at hw
                simp only [hea, hext_eq, HeapKnowledge.spineEntries_extend _ hls']
                cases hli : ls'[j]? with
                | none => simp [hli] at hw
                | some o =>
                  cases o with
                  | none => simp [hli] at hw
                  | some l =>
                    simp only [hli] at hw
                    obtain ⟨v', hv', hrg⟩ := Option.bind_eq_some_iff.mp hw
                    exact Option.bind_eq_some_iff.mpr
                      ⟨v', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv').1]; exact hv',
                        HeapKnowledge.readGuard_extend _ hrg⟩
    have hep : (mergeTarget (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
        (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f)) t).2.ownElement = t.ownElement := by
      cases t <;> rfl
    rcases hB with ⟨w, hw, hg⟩ | ⟨hp, hB⟩
    · exact .inl ⟨w, hread w hw, hg⟩
    · exact .inr ⟨fun hne => let ⟨w, hw⟩ := hp (hep ▸ hne); ⟨w, hread w hw⟩,
        mergeBodyClause_holds hb he hk hh hparts hB' hB⟩
  | .either A B, C', m, hm, hB => by
    simp only [mergeBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨ma, A'⟩, hA', ⟨mb, B'⟩, hB', -, rfl⟩ := hm
    exact hB.imp (mergeBodyClause_holds hb he hk hh hparts hA') (mergeBodyClause_holds hb he hk hh hparts hB')

private theorem merge_readGuard_eq [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (ha : a < Γ.length) (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps)
    {s : Nat} {p : List String} {w : Val}
    (hr : HeapKnowledge.readGuard h (ρ s) p = some w) :
    HeapKnowledge.readGuard (h ++ ps.map Prod.snd ++ [.nul])
      (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ
        (mergeGuardPath (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
          (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
          (fun f => copiedKey (.str f) && !d.contains (.str f) && !ObjectMerge.indexKey (.str f) &&
            ObjectMerge.accNever G (Γ.getD a []) (.str f) && ObjectMerge.accNever G (Γ.getD a []) CallArguments.protoField) s p).2) p = some w := by
  let h' := h ++ ps.map Prod.snd ++ [.nul]
  have hext : ∀ {u : Val} {q : List String} {z : Val},
      HeapKnowledge.readGuard h u q = some z → HeapKnowledge.readGuard h' u q = some z := fun hq => by
    have : h' = h ++ (ps.map Prod.snd ++ [.nul]) := by simp [h', List.append_assoc]
    rw [this]; exact HeapKnowledge.readGuard_extend _ hq
  cases p with
  | nil =>
    simp only [mergeGuardPath, push]
    exact hext hr
  | cons f q =>
    simp only [mergeGuardPath]
    split
    · rename_i hcond
      simp only [push]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hcond
      cases hs : ρ s with
      | objAt fs cd oid =>
        rw [hs] at hr
        simp only [HeapKnowledge.readGuard] at hr
        cases hlk : fs.lookup (.str f) with
        | some l =>
          simp only [hlk] at hr
          cases hvl : h[l]? with
          | none => simp only [hvl] at hr; cases hr
          | some v =>
            simp only [hvl] at hr
            have hval : isVal v = true := heap_val_isVal hh hvl
            have hps : ps.lookup (.str f) = some v := by
              rcases hcond with ⟨hmemB, ⟨⟨⟨⟨hkB, hdB⟩, _⟩, _⟩, _⟩⟩ | ⟨hmemA, hspA, hnev⟩
              · have hsb : ρ b = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemB).symm.trans hs
                exact ObjectMerge.mergeParts_lookup_b hparts hsb hkB hdB hlk hvl hval
              · have hsa : ρ a = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemA).symm.trans hs
                have hBm : meaning G (Γ.getD b []) n W (ρ b) := by
                  have hg := List.getElem?_eq_getElem hb
                  rw [List.getD_eq_getElem?_getD, hg]
                  exact he.2 b _ hg
                have hsp : PropKey.str f ≠ arraySpineKey := by
                  intro heq; simp [arraySpineKey] at heq; subst heq; simp at hspA
                exact ObjectMerge.mergeParts_lookup_a hnev hBm hparts hsa hsp hlk hvl hval
            obtain ⟨l', hl', hv'⟩ := lookup_slots_of_lookup (h := h) (ObjectMerge.mergeParts_nodup hparts) hps rfl
            simp only [HeapKnowledge.readGuard, hl', hv']
            exact hext hr
        | none =>
          simp only [hlk] at hr
          split at hr
          · rename_i hproto
            have ⟨hps_none, hproto_none⟩ : ps.lookup (.str f) = none ∧ ps.lookup CallArguments.protoField = none := by
              rcases hcond with ⟨hmemB, ⟨⟨⟨⟨_, _⟩, hni⟩, hna⟩, hnp⟩⟩ | ⟨hmemA, _, hnev⟩
              · have hsb : ρ b = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemB).symm.trans hs
                have hAm : meaning G (Γ.getD a []) n W (ρ a) := by
                  have hg := List.getElem?_eq_getElem ha
                  rw [List.getD_eq_getElem?_getD, hg]
                  exact he.2 a _ hg
                exact ⟨ObjectMerge.mergeParts_lookup_b_none hna hAm hparts hsb hni hlk,
                  ObjectMerge.mergeParts_proto_none_acc hnp hAm hparts⟩
              · have hsa : ρ a = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemA).symm.trans hs
                have hBm : meaning G (Γ.getD b []) n W (ρ b) := by
                  have hg := List.getElem?_eq_getElem hb
                  rw [List.getD_eq_getElem?_getD, hg]
                  exact he.2 b _ hg
                exact ⟨ObjectMerge.mergeParts_lookup_a_none hnev hBm hparts hsa hlk,
                  ObjectMerge.mergeParts_proto_none hparts hsa hproto⟩
            have hnotin_f : PropKey.str f ∉ ps.map Prod.fst := by
              intro hmem; obtain ⟨_, hv⟩ := ObjectMerge.lookup_isSome hmem; rw [hps_none] at hv; cases hv
            have hnotin_p : CallArguments.protoField ∉ ps.map Prod.fst := by
              intro hmem; obtain ⟨_, hv⟩ := ObjectMerge.lookup_isSome hmem; rw [hproto_none] at hv; cases hv
            simp only [HeapKnowledge.readGuard, ObjectMerge.lookup_slots_none hnotin_f,
              ObjectMerge.lookup_slots_none hnotin_p, ite_true]
            exact hext hr
          · cases hr
      | _ => rw [hs] at hr; simp [HeapKnowledge.readGuard] at hr
    · simp only [push]
      exact hext hr

private theorem mergeFact_holds [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {d : List PropKey} {a b : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {ps : List (PropKey × Tm)}
    (ha : a < Γ.length) (hb : b < Γ.length) (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hparts : mergeParts h d (ρ a) (ρ b) = some ps) :
    ∀ {F F' : IndexFact} {m : Bool},
      mergeFact (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
        (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f))
        (fun f => copiedKey (.str f) && !d.contains (.str f) && !ObjectMerge.indexKey (.str f) &&
          ObjectMerge.accNever G (Γ.getD a []) (.str f) && ObjectMerge.accNever G (Γ.getD a []) CallArguments.protoField) F = some (m, F') →
      F.HoldsAt ε ρ h →
      F'.HoldsAt ε
        (push (Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)) ρ)
        (h ++ ps.map Prod.snd ++ [.nul]) := by
  let r := Tm.objAt (slots h.length (ps.map Prod.fst)) .absent (h.length + ps.length)
  let h' := h ++ ps.map Prod.snd ++ [.nul]
  intro F
  induction F with
  | linear L =>
    intro F' m hmf hF
    simp only [mergeFact] at hmf
    obtain ⟨L', hL', hpair⟩ := Option.map_eq_some_iff.mp hmf
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨-, rfl⟩ := hpair
    have hval : ∀ x ∈ L.vars, ∀ y,
        some (mergeTerm (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
          (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
          (fun f => copiedKey (.str f) && !d.contains (.str f)) x).2 = some y →
        HeapKnowledge.termValuation ε (push r ρ) h' y = HeapKnowledge.termValuation ε ρ h x := by
      intro x hx y hy
      cases hy
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
      have htv := merge_termValue_eq hb he hk hh hparts hz
      simp only [HeapKnowledge.termValuation, hz, htv, r, h']
    refine ⟨fun y hy => ?_, (Linear.Fact.holds_mapVars hL' hval).mpr hF.2⟩
    obtain ⟨x, hx, hxy⟩ := Linear.Fact.mapVars_vars hL' y hy
    cases hxy
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
    have htv := merge_termValue_eq hb he hk hh hparts hz
    simp only [htv, Option.isSome_some]
  | spineApart s1 p1 s2 p2 =>
    intro F' m hmf hF
    simp only [mergeFact, Option.some.injEq, Prod.mk.injEq] at hmf
    obtain ⟨-, rfl⟩ := hmf
    obtain ⟨u, w, hu, hw, hne⟩ := hF
    exact ⟨u, w, merge_readPath_eq hb he hk hh hparts hu, merge_readPath_eq hb he hk hh hparts hw, hne⟩
  | every s1 p1 start stop body =>
    intro F' m hmf hF
    simp only [mergeFact] at hmf
    split at hmf
    · rename_i pairs hpairs
      simp only [Option.some.injEq, Prod.mk.injEq] at hmf
      obtain ⟨-, rfl⟩ := hmf
      obtain ⟨w, sto, ls, m0, m', hw, hsto, hls, hm0, hm', hall⟩ := hF
      have hext_eq : h ++ ps.map Prod.snd ++ [.nul] = h ++ (ps.map Prod.snd ++ [.nul]) := by
        simp [List.append_assoc]
      have hmb : ∀ (bd : HeapKnowledge.IndexBound) (z : Int), bd.eval ε ρ h = some z →
          (mergeIndexBound (HeapLinks.aliases k.links a) (HeapLinks.aliases k.links b)
            (fun f => f != "[]" && ObjectMerge.srcNever G (Γ.getD b []) d (.str f))
            (fun f => copiedKey (.str f) && !d.contains (.str f)) bd).2.eval ε
              (push r ρ) h' = some z := by
        intro bd z hbd
        cases bd with
        | mk bs off =>
          cases bs with
          | none => exact hbd
          | some t =>
            simp only [mergeIndexBound, HeapKnowledge.IndexBound.eval, Option.map_eq_some_iff] at hbd ⊢
            obtain ⟨v, hv, rfl⟩ := hbd
            exact ⟨v, merge_termValue_eq hb he hk hh hparts hv, rfl⟩
      refine ⟨w, sto, ls, m0, m', merge_readPath_eq hb he hk hh hparts hw, hsto, ?_,
        hmb start m0 hm0, hmb stop m' hm', fun i hlo hi C' hC' => ?_⟩
      · rw [hext_eq]; exact HeapKnowledge.spineEntries_extend _ hls
      · obtain ⟨⟨mb, C''⟩, hp, rfl⟩ := List.mem_map.mp hC'
        obtain ⟨C, hC, hCC'⟩ := mapM_mem_rev hpairs (mb, C'') hp
        exact mergeBodyClause_holds hb he hk hh hparts hCC' (hall i hlo hi C hC)
    · cases hmf
  | guarded s1 p1 tag inner ih =>
    intro F' m hmf hF
    simp only [mergeFact] at hmf
    obtain ⟨⟨mi, inner'⟩, hinner, hpair⟩ := Option.map_eq_some_iff.mp hmf
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨-, rfl⟩ := hpair
    obtain ⟨w, hw, hor⟩ := hF
    exact ⟨w, merge_readGuard_eq ha hb he hk hh hparts hw, hor.imp id (ih hinner)⟩
  | _ => intro F' m hmf _; simp [mergeFact] at hmf

/-- A merge of two values reads the heap and allocates a fresh object: what
was known of the heap stays known, the new object's fields are distinct from
the context's contract fields, and read links and field-rooted index facts from
`b` (for copied non-dropped keys) and `a` (for keys `b` never copies) carry onto
the merged object. -/
theorem merge_alloc_sound [DecidableEq ι] {G : NormalGraph ι} {Γ k A ρ n W h}
    {d : List PropKey} {a b : Nat}
    (ha : a < Γ.length) (hb : b < Γ.length)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hs : Safe (excOf G) (meaning G A) n W h (.merge d (ρ a) (ρ b))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (mergeLinked G Γ k d a b) ε (push v ρ) h')
      n W h (.merge d (ρ a) (ρ b)) := by
  have hva := (meaning_value (he.2 a _ (List.getElem?_eq_getElem ha))).1
  have hvb := (meaning_value (he.2 b _ (List.getElem?_eq_getElem hb))).1
  cases n with
  | zero => exact hs
  | succ p =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval,_⟩ | hr) | ⟨U,h1,t1,hx,hu,step,hh1,hs1⟩
    · simp [isVal] at hval
    · obtain ⟨v, hr, _⟩ := hr
      cases hr with
      | mergeC1 hr => rw [raises_not_val hr] at hva; contradiction
      | mergeC2 _ hr => rw [raises_not_val hr] at hvb; contradiction
    · cases step with
      | mergeC1 s => exact absurd s (value_no_step hva)
      | mergeC2 _ s => exact absurd s (value_no_step hvb)
      | mergeV _ha _hb hparts =>
        rename_i ps
        refine Or.inr ⟨U, h, _, hx, hu, .mergeV hva hvb hparts, hh1, ?_⟩
        refine one_step rfl rfl (.makeFields ?vals (by simp)) ?post hs1
        case vals =>
          intro v hv
          obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hv
          rcases mergeParts_vals hparts e hm with h1 | ⟨-, h2⟩ | ⟨u, h3⟩
          · rw [h1]; rfl
          · exact h2
          · rw [h3]; rfl
        case post =>
          have hbase := fresh_holds (k := k) (oid := h.length + (ps.map Prod.snd).length) he hk hh (ps.map Prod.fst) (ps.map Prod.snd) .absent
          refine ⟨hbase.1, hbase.2.1, ?_, hbase.2.2.2.1, hbase.2.2.2.2.1, ?_⟩
          · intro g hg
            simp only [mergeLinked, List.mem_append] at hg
            rcases hg with hg | hg
            · exact hbase.2.2.1 g hg
            · obtain ⟨l, hl, hgm⟩ := List.mem_filterMap.mp hg
              split at hgm
              · cases hgm
              · rename_i hflag
                simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hflag
                cases hlf : l.field with
                | sym _ => simp only [hlf] at hgm; cases hgm
                | str f =>
                  simp only [hlf] at hgm
                  split at hgm
                  · rename_i hcond
                    simp only [Option.some.injEq] at hgm
                    subst hgm
                    have hlg := hk.2.2.1 l hl
                    simp only [hflag.1, hflag.2, Bool.false_eq_true, ite_false] at hlg
                    obtain ⟨fs, cd, oid, loc, hcell, hlk, hvl⟩ := hlg
                    rw [hlf] at hlk
                    have hval : isVal (ρ l.value) = true := heap_val_isVal hh hvl
                    have hps : ps.lookup (.str f) = some (ρ l.value) := by
                      simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hcond
                      rcases hcond with ⟨⟨hmemB, hkB⟩, hdB⟩ | ⟨⟨hmemA, hspA⟩, hnev⟩
                      · have hsb : ρ b = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemB).symm.trans hcell
                        exact ObjectMerge.mergeParts_lookup_b hparts hsb hkB (by simpa using hdB) hlk hvl hval
                      · have hsa : ρ a = .objAt fs cd oid := (HeapLinks.aliases_eq hk.2.2.1 hmemA).symm.trans hcell
                        have hBm : meaning G (Γ.getD b []) (p + 1) W (ρ b) := by
                          have hg := List.getElem?_eq_getElem hb
                          rw [List.getD_eq_getElem?_getD, hg]
                          exact he.2 b _ hg
                        have hsp : PropKey.str f ≠ arraySpineKey := by
                          intro heq; simp [arraySpineKey] at heq; subst heq; simp at hspA
                        exact ObjectMerge.mergeParts_lookup_a hnev hBm hparts hsa hsp hlk hvl hval
                    obtain ⟨l', hl', hv'⟩ := lookup_slots_of_lookup (h := h) (ObjectMerge.mergeParts_nodup hparts) hps rfl
                    simp only [Bool.false_eq_true, ite_false]
                    exact ⟨_, _, _, l', rfl, hl', by simpa [push] using hv'⟩
                  · cases hgm
          · intro atom hatom hcond
            simp only [mergeLinked, List.mem_append] at hatom
            rcases hatom with hatom | hatom
            · exact hbase.2.2.2.2.2 atom hatom hcond
            · obtain ⟨orig, horig, hmap⟩ := List.mem_filterMap.mp hatom
              split at hmap
              · cases hmap
              · rename_i hnone
                have hnone' : orig.cond = none := by cases hc : orig.cond <;> simp_all
                split at hmap
                · rename_i F' hmf
                  simp only [Option.some.injEq] at hmap
                  subst hmap
                  have hF := hk.2.2.2.2.2 orig horig fun c hc => by rw [hnone'] at hc; cases hc
                  have hlen : (ps.map Prod.snd).length = ps.length := List.length_map ..
                  rw [hlen]
                  exact mergeFact_holds ha hb he hk hh hparts hmf hF
                · cases hmap

/-- An allocation at a computed key, of two values, allocates a fresh
object: what was known of the heap stays known, and the new object's field is
distinct from the context's contract fields, as a literal's are. -/
theorem makeKey_alloc_sound [DecidableEq ι] {G : NormalGraph ι} {Γ k A ρ n W h}
    {a b : Tm}
    (hva : isVal a = true) (hvb : isVal b = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hh : HeapOk n W h)
    (hs : Safe (excOf G) (meaning G A) n W h (.makeKey a b)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (allocOutput k [] Γ.length (contractFields G Γ)) ε (push v ρ) h')
      n W h (.makeKey a b) := by
  cases n with
  | zero => exact hs
  | succ p =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hval,_⟩ | hr) | ⟨U,h1,t1,hx,hu,step,hh1,hs1⟩
    · simp [isVal] at hval
    · obtain ⟨v, hr, _⟩ := hr
      cases hr with
      | makeKeyC1 hr => rw [raises_not_val hr] at hva; contradiction
      | makeKeyC2 _ hr => rw [raises_not_val hr] at hvb; contradiction
    · cases step with
      | makeKeyC1 s => exact absurd s (value_no_step hva)
      | makeKeyC2 _ s => exact absurd s (value_no_step hvb)
      | makeKeyV _ hf =>
        refine Or.inr ⟨U, h, _, hx, hu, .makeKeyV hvb hf, hh1, ?_⟩
        exact one_step rfl rfl (.makeFields (by simpa using hvb) (by simp))
          (fresh_holds he hk hh _ _ _) hs1

/-! ### What a write may change (ARITHMETIC.md, "Linear facts")

A write's location held, before it, a member of the field's type, so it
holds no value of a class the type excludes: a location holding such a value
is another location, and keeps its contents (`Changes`). -/

/-- Whether a clause admits an object, a number, an array spine, by its
members' shape (`semWithArgs_shape`); `top` admits each, `source` each but a
spine. -/
def clauseObj (c : PositiveNormalization.Clause α) : Bool := ![0, 1, 4, 5, 6, 8, 9, 10, 12].contains (shape c)
def clauseNum (c : PositiveNormalization.Clause α) : Bool := [5, 7].contains (shape c)
def clauseArr : PositiveNormalization.Clause α → Bool
  | .top => true
  | c => shape c == 8

/-- The change a write of a member of a clause may make, by what the
location held. -/
def clauseChanges (c : PositiveNormalization.Clause α) : Changes :=
  ⟨clauseObj c, clauseNum c, if clauseArr c then .any else .keep⟩

theorem valueShape_objAt (fs : List (PropKey × Nat)) (cd : CallCode) (o : Nat) :
    valueShape (.objAt fs cd o) ∈ [2, 3, 7, 11, 13] := by
  simp only [valueShape]
  split <;> simp_all

/-- A member of a clause is altered by the clause's change. -/
theorem clauseChanges_alters {Ξ : Fam} {X : α → Fam} {P : α → ArgFam} {C} {c : PositiveNormalization.Clause α} {n W v}
    (h : semWithArgsWith Ξ X P C c n W v) : (clauseChanges c).alters v = true := by
  by_cases ht : c = .top
  · subst ht; cases v <;> simp [clauseChanges, clauseObj, clauseNum, clauseArr, shape, Changes.alters]
  by_cases hs : c = .source
  · subst hs
    have hsv : isSourceVal v = true := h.1
    cases v <;> simp_all [clauseChanges, clauseObj, clauseNum, clauseArr, shape, Changes.alters, isSourceVal]
  have hsh := semWithArgs_shape ht hs h
  cases v
  case objAt fs cd o =>
    have hm := valueShape_objAt fs cd o
    rw [hsh] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    simp only [clauseChanges, Changes.alters, clauseObj]
    rcases hm with hm | hm | hm | hm | hm <;> simp [hm]
  case num b =>
    simp only [valueShape] at hsh
    simp [clauseChanges, Changes.alters, clauseNum, ← hsh]
  case arr ls =>
    simp only [valueShape] at hsh
    cases c <;> simp_all [clauseChanges, Changes.alters, clauseArr, shape]
  case viewSpine f b cs =>
    simp only [valueShape] at hsh
    cases c <;> simp_all [shape]
  all_goals simp [Changes.alters]

/-- The change a write of a member of a type may make. -/
def typeChanges [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Changes :=
  if G.plainTy A then ((expand G A).map clauseChanges).foldr Changes.join ⟨false, false, .keep⟩ else Changes.top

theorem foldr_join_alters {cs : List Changes} {c : Changes} {v : Val} (hc : c ∈ cs) (h : c.alters v = true) :
    (cs.foldr Changes.join ⟨false, false, .keep⟩).alters v = true := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | hm
    · exact Changes.join_alters_left h
    · exact Changes.join_alters_right (ih hm)

theorem typeChanges_alters [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι} {n W v} (hv : meaning G A n W v) :
    (typeChanges G A).alters v = true := by
  unfold typeChanges
  split
  · rename_i hp
    obtain ⟨c, hc, hcv⟩ := (expand_sem G A hp n W v).mp hv
    exact foldr_join_alters (List.mem_map_of_mem hc) (clauseChanges_alters hcv.1)
  · exact Changes.top_alters v

/-- The change a write of the field `fld` of an object of a type with the
clauses `cs` may make: what each type they state for it may (`fieldTys`). -/
def fieldChanges [DecidableEq ι] (G : NormalGraph ι) (cs : List (PositiveNormalization.Clause (Ty ι))) (fld : PropKey) : Changes :=
  if fieldOperand cs fld then ((fieldTys cs fld).map (typeChanges G)).foldr Changes.join ⟨false, false, .keep⟩
  else Changes.top

/-- **A written field's location held a value the write's change alters**:
where its object meets `Ref`, its location's contract is a field type's. -/
theorem fieldChanges_alters [DecidableEq ι] {G : NormalGraph ι} {Ref : Ty ι} {fld : PropKey} {n W h v}
    {flds : List (PropKey × Nat)} {cd : CallCode} {o l : Nat} {u : Val}
    (hv : meaning G Ref (n + 1) W v) (hh : HeapOk (n + 1) W h) (ho : v = .objAt flds cd o)
    (hl : flds.lookup fld = some l) (hu : h[l]? = some u) :
    (fieldChanges G (expand G Ref) fld).alters u = true := by
  unfold fieldChanges
  split
  · rename_i hr
    obtain ⟨El, flds', cd', o', l', c, hv', hl', hW, himp, hEl⟩ := fieldOperand_typed hr hv
    rw [ho] at hv'; cases hv'
    rw [hl] at hl'; cases hl'
    obtain ⟨u', hu', hm⟩ := hh.1.2 l c hW
    rw [hu] at hu'; cases hu'
    exact foldr_join_alters (List.mem_map_of_mem hEl) (typeChanges_alters (himp 0 (by omega) _ u (hm 0 (by omega))))
  · exact Changes.top_alters u

/-- A write of one location meets a change altering what it held, where the
change keeps no spine's length alone and grows none. -/
theorem set_changes {c : Changes} {h : Heap} {l : Nat} {u b : Val} (hu : h[l]? = some u) (ha : c.alters u = true)
    (hs : c.spine ≠ .length ∧ c.spine ≠ .grow) : c.Holds h (h.set l b) := by
  refine ⟨fun l' v hv hna => ?_, fun hl => absurd hl hs.1, fun hl => absurd hl hs.2⟩
  have hne : l ≠ l' := by
    rintro rfl; rw [hu] at hv; cases hv; rw [ha] at hna; cases hna
  rw [List.getElem?_set_ne hne]; exact hv

theorem foldr_join_spine (cs : List Changes) :
    (cs.foldr Changes.join ⟨false, false, .keep⟩).spine ≠ .length ∧
      (cs.foldr Changes.join ⟨false, false, .keep⟩).spine ≠ .grow := by
  cases cs with
  | nil => simp
  | cons d ds => simp only [List.foldr_cons, Changes.join]; split <;> simp

theorem fieldChanges_spine [DecidableEq ι] (G : NormalGraph ι) (cs : List (PositiveNormalization.Clause (Ty ι)))
    (fld : PropKey) : (fieldChanges G cs fld).spine ≠ .length ∧ (fieldChanges G cs fld).spine ≠ .grow := by
  unfold fieldChanges
  split
  · exact foldr_join_spine _
  · simp [Changes.top]

/-- Every clause of `A` states `fld` a stable key. -/
def stableField (G : NormalGraph ι) (A : Ty ι) (fld : PropKey) : Bool :=
  G.plainTy A && !(expand G A).isEmpty && (expand G A).all fun c => c.stableKeys.contains fld

theorem stableField_at {G : NormalGraph ι} {A : Ty ι} {fld : PropKey} {n W v}
    (hs : stableField G A fld = true) (hv : meaning G A n W v) :
    ∃ (flds : List (PropKey × Nat)) (oid : Nat),
      v = .objAt flds .absent oid ∧ StableAt W flds fld := by
  simp only [stableField, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨hplain, -⟩, hall⟩ := hs
  obtain ⟨c, hc, hsem, -⟩ := (expand_sem G A hplain n W v).mp hv
  exact semWithArgs_stable hsem (List.contains_iff_mem.mp (hall c hc))

/-- Whether some clause of `A` states `fld` stable and every other is `null`
or `undefined`, which owns no field: a value of `A` that is an object owns
`fld` stably. -/
def stableFieldPresent (G : NormalGraph ι) (A : Ty ι) (fld : PropKey) : Bool :=
  G.plainTy A && (expand G A).any (fun c => c.stableKeys.contains fld) &&
    (expand G A).all fun c => c.stableKeys.contains fld || c matches .nul || c matches .undef

theorem stableFieldPresent_at {G : NormalGraph ι} {A : Ty ι} {fld : PropKey} {n W v}
    (hs : stableFieldPresent G A fld = true) (hv : meaning G A n W v) :
    v = .nul ∨ v = .undef ∨ ∃ (flds : List (PropKey × Nat)) (oid : Nat),
      v = .objAt flds .absent oid ∧ StableAt W flds fld := by
  simp only [stableFieldPresent, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨hplain, -⟩, hall⟩ := hs
  obtain ⟨c, hc, hsem, -⟩ := (expand_sem G A hplain n W v).mp hv
  have hk := hall c hc
  cases c <;> simp only [Bool.or_eq_true, Bool.or_false] at hk
  all_goals first
    | exact .inl hsem
    | exact .inr (.inl hsem)
    | exact .inr (.inr (semWithArgs_stable hsem (List.contains_iff_mem.mp hk)))
    | simp [Clause.stableKeys] at hk

/-- The slots and fields of a context whose field's location a step keeps:
some clause of the slot's type states the field stable, and each other
clause states it stable or is `null` or `undefined` (`stableFieldPresent`). -/
def stableFirst (G : NormalGraph ι) (Γ : List (Ty ι)) (s : Nat) (g : String) : Bool :=
  match Γ[s]? with
  | some A => stableFieldPresent G A (.str g)
  | none => false

/-- **The keys a step keeps** (the note, (T4) "Immutable locations"): of a
slot's object, those some clause of the slot's type states stable, every
other clause being `null` or `undefined` (`stableFieldPresent`). The first
fields `stableFirst` names are its string keys. -/
def stableContext (G : NormalGraph ι) (Γ : List (Ty ι)) : Footprints.ReadContext where
  stable x k := match Γ[x]? with
    | some A => stableFieldPresent G A k
    | none => false

/-- **An admissible transition keeps the stable keys** (the note, (T4)): a
present stable key's location holds its contract's one value in both
states. -/
theorem stableContext_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} (he : EnvOk G Γ ρ s.n s.W) (ha : TolerantFrames.Admissible s s') :
    (stableContext G Γ).Holds ρ s.h s'.h := by
  refine ⟨?_, ?_, ?_⟩
  · intro x k fs cd o l v hst hx hl hv
    simp only [stableContext] at hst
    split at hst
    · rename_i A hA
      obtain hx' | hx' | ⟨flds, oid, hx', hS⟩ := stableFieldPresent_at hst (he.2 x A hA)
      · rw [hx] at hx'; cases hx'
      · rw [hx] at hx'; cases hx'
      rw [hx] at hx'
      cases hx'
      obtain ⟨c, value, hw, hc⟩ := hS.present hl
      rw [s.stable_value hw hc] at hv
      rw [← Option.some.inj hv]
      exact ha.stable_value hw hc
    · cases hst
  · intro _ _ _ _ h; cases h
  · intro _ _ _ _ _ _ _ _ _ h; cases h

/-- Whether a clause admits no typed-array view without an array spine: every
member `w` with `elementsOf w = some st` holds `spineOf w = some st`. -/
def clauseArrayOrNonObj {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .undef | .bool | .boolLit _ | .num | .numLit _ | .str | .strLit _
  | .bigint | .bigintLit _ | .symbol | .symbolLit _ | .numIn _ | .strIn _ | .int
  | .list _ _ | .pack _ _ => true
  | c => clauseField c arraySpineKey

theorem clauseArrayOrNonObj_sound [DecidableEq ι] {G : NormalGraph ι} {C} {c : PositiveNormalization.Clause (Ty ι)}
    {n W w st} (hc : clauseArrayOrNonObj c = true)
    (hsem : PositiveNormalization.semWithArgsWith (builtinExc G (builtinValues G)) (meaning G) (argMeaning G) C c n W w)
    (he : HeapKnowledge.elementsOf w = some st) : Footprints.spineOf w = some st := by
  cases c with
  | nul => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | undef => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | bool => rcases hsem with rfl | rfl <;> simp [HeapKnowledge.elementsOf] at he
  | boolLit b => rw [hsem] at he; cases b <;> simp [HeapKnowledge.elementsOf] at he
  | num => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | numLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | str => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | strLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | bigint => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | bigintLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | symbol => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | symbolLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | numIn _ => obtain ⟨_, _, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | strIn _ => obtain ⟨_, _, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | int => obtain ⟨_, rfl, -⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | list _ _ =>
    obtain ⟨⟨_, rfl, -⟩, -⟩ := hsem
    simp [HeapKnowledge.elementsOf] at he
  | pack _ _ => exact hsem.elim
  | _ =>
    simp only [clauseArrayOrNonObj] at hc
    obtain ⟨_, flds, code, oid, l, _, hw, hfd, -⟩ :=
      clauseField_typed (cs := [_]) (List.mem_singleton_self _) hc hsem
    subst hw
    simp only [HeapKnowledge.elementsOf] at he
    rw [hfd] at he
    cases he
    simp [Footprints.spineOf, Footprints.fieldsOf, hfd]

/-- Whether a type's every member with `elementsOf w = some st` holds an array
spine (`spineOf w = some st`). -/
@[nospecialize] def tyArrayOrNonObj [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all clauseArrayOrNonObj

theorem tyArrayOrNonObj_sound [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι} {n W w st}
    (ht : tyArrayOrNonObj G A = true) (hm : meaning G A n W w)
    (he : HeapKnowledge.elementsOf w = some st) : Footprints.spineOf w = some st := by
  simp only [tyArrayOrNonObj, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨c, hc, hsem, -⟩ := (expand_sem G A ht.1 n W w).mp hm
  exact clauseArrayOrNonObj_sound (ht.2 c hc) hsem he

/-- Whether a clause admits no array spine: every well-formed member `w` with
`elementsOf w = some st` holds a typed-array view spine (`roleAt W st = some (.spine (.view ..))`). -/
def clauseViewOrNonObj {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .undef | .bool | .boolLit _ | .num | .numLit _ | .str | .strLit _
  | .bigint | .bigintLit _ | .symbol | .symbolLit _ | .numIn _ | .strIn _ | .int
  | .list _ _ | .pack _ _ | .view _ _ => true
  | _ => false

theorem clauseViewOrNonObj_sound [DecidableEq ι] {G : NormalGraph ι} {C} {c : PositiveNormalization.Clause (Ty ι)}
    {n W w st} (hc : clauseViewOrNonObj c = true)
    (hsem : PositiveNormalization.semWithArgsWith (builtinExc G (builtinValues G)) (meaning G) (argMeaning G) C c n W w)
    (hr : RefsOk W w) (he : HeapKnowledge.elementsOf w = some st) :
    ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf))) := by
  cases c with
  | nul => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | undef => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | bool => rcases hsem with rfl | rfl <;> simp [HeapKnowledge.elementsOf] at he
  | boolLit b => rw [hsem] at he; cases b <;> simp [HeapKnowledge.elementsOf] at he
  | num => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | numLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | str => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | strLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | bigint => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | bigintLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | symbol => obtain ⟨_, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | symbolLit _ => rw [hsem] at he; simp [HeapKnowledge.elementsOf] at he
  | numIn _ => obtain ⟨_, _, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | strIn _ => obtain ⟨_, _, rfl⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | int => obtain ⟨_, rfl, -⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | list _ _ => obtain ⟨⟨_, rfl, -⟩, -⟩ := hsem; simp [HeapKnowledge.elementsOf] at he
  | pack _ _ => exact hsem.elim
  | view f ms =>
    obtain ⟨⟨fs, oid, s, m, rfl⟩, _⟩ := hsem
    have hv : RefOk W (.view s f m (fs.lookup arraySpineKey).isNone) :=
      hr (.view s f m (fs.lookup arraySpineKey).isNone) (by simp [refs])
    have hnone : fs.lookup arraySpineKey = none := Option.isNone_iff_eq_none.mp hv.1
    simp only [HeapKnowledge.elementsOf, hnone, Option.some.injEq] at he
    subst he
    obtain ⟨buf, o, ho⟩ := hv.2
    exact ⟨f, m, buf, o, ho⟩
  | _ => simp [clauseViewOrNonObj] at hc

/-- Whether a type's every well-formed member with `elementsOf w = some st` holds
a typed-array view spine. -/
@[nospecialize] def tyViewOrNonObj [DecidableEq ι] (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all clauseViewOrNonObj

theorem tyViewOrNonObj_sound [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι} {n W w st}
    (ht : tyViewOrNonObj G A = true) (hm : meaning G A n W w)
    (hr : RefsOk W w) (he : HeapKnowledge.elementsOf w = some st) :
    ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf))) := by
  simp only [tyViewOrNonObj, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨c, hc, hsem, -⟩ := (expand_sem G A ht.1 n W w).mp hm
  exact clauseViewOrNonObj_sound (ht.2 c hc) hsem hr he

/-! ## Type-disjoint array spine apartness

Two array objects whose spine contracts are incompatible cannot hold the same
spine location in a well-formed world at sufficient step-index budget: if one
side fixes an invariant (writable) spine contract `S₁` and the other requires
`S₂` (writable or readonly), then any depth-1 spine accepted by `S₁` must be
accepted by `S₂`. When `S₁` accepts a spine whose element contract at some
position is inhabited at depth 0 by a value excluded by `S₂`'s element type at
that position (or whose length exceeds `S₂`'s bound), the two spines differ. -/

/-- A concrete value witnessing that a primitive clause is inhabited at depth 0
in any world, requiring no heap locations. -/
def clauseWitness {α : Type} : PositiveNormalization.Clause α → Option Val
  | .nul => some .nul
  | .undef => some .undef
  | .bool => some .tru
  | .boolLit b => some (if b then .tru else .fls)
  | .num => some (.num 0)
  | .int => some (.num 0)
  | .numLit b => some (.num b)
  | .numIn (b :: _) => some (.num b)
  | .str => some (.str "")
  | .strLit s => some (.str s)
  | .strIn (s :: _) => some (.str s)
  | .bigint => some (.bigint 0)
  | .bigintLit z => some (.bigint z)
  | .symbol => some (.sym 0)
  | .symbolLit s => some (.sym s)
  | _ => none

private theorem clauseWitness_sound {G : NormalGraph ι} {c : PositiveNormalization.Clause (Ty ι)}
    {v : Val} (hw : clauseWitness c = some v) (W : WorldT 0) :
    clauseSem G c 0 W v := by
  have hinv : c.carriesInvariant = false → builtinInvariant G (builtinValues G) c 0 W v := by
    intro h; unfold builtinInvariant; cases G.builtins <;> simp [h]
  cases c with
  | nul => cases hw; exact ⟨rfl, hinv rfl⟩
  | undef => cases hw; exact ⟨rfl, hinv rfl⟩
  | bool => cases hw; exact ⟨Or.inl rfl, hinv rfl⟩
  | boolLit b => cases hw; exact ⟨rfl, hinv rfl⟩
  | num => cases hw; exact ⟨⟨0, rfl⟩, hinv rfl⟩
  | int => cases hw; exact ⟨⟨0, rfl, by decide⟩, hinv rfl⟩
  | numLit b => cases hw; exact ⟨rfl, hinv rfl⟩
  | numIn bs =>
    cases bs with
    | nil => cases hw
    | cons b bs => cases hw; exact ⟨⟨b, List.mem_cons_self .., rfl⟩, hinv rfl⟩
  | str => cases hw; exact ⟨⟨"", rfl⟩, hinv rfl⟩
  | strLit s => cases hw; exact ⟨rfl, hinv rfl⟩
  | strIn ss =>
    cases ss with
    | nil => cases hw
    | cons s ss => cases hw; exact ⟨⟨s, List.mem_cons_self .., rfl⟩, hinv rfl⟩
  | bigint => cases hw; exact ⟨⟨0, rfl⟩, hinv rfl⟩
  | bigintLit z => cases hw; exact ⟨rfl, hinv rfl⟩
  | symbol => cases hw; exact ⟨⟨0, rfl⟩, hinv rfl⟩
  | symbolLit s => cases hw; exact ⟨rfl, hinv rfl⟩
  | _ => simp [clauseWitness] at hw

/-- Whether `E₁` has a depth-0 primitive witness whose clause has an empty meet
with every clause of `E₂`: then some value meets `E₁` at depth 0 and does not
meet `E₂` at depth 0. -/
@[nospecialize] def elemWitnessExcluded (G : NormalGraph ι) (E₁ E₂ : Ty ι) : Bool :=
  G.plainTy E₁ && G.plainTy E₂ &&
    let ds := expand G E₂
    (expand G E₁).any fun c => (clauseWitness c).isSome && BranchRefinement.meetsNone [c] ds

theorem elemWitnessExcluded_sound {G : NormalGraph ι} {E₁ E₂ : Ty ι}
    (h : elemWitnessExcluded G E₁ E₂ = true) (W : WorldT 0) :
    ∃ v : Val, meaning G E₁ 0 W v ∧ ¬ meaning G E₂ 0 W v := by
  simp only [elemWitnessExcluded, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨hp1, hp2⟩, c, hc, hw, hnone⟩ := h
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hw
  refine ⟨v, (expand_sem G E₁ hp1 0 W v).mpr ⟨c, hc, clauseWitness_sound hv W⟩, fun h2 => ?_⟩
  obtain ⟨d, hd, hdv⟩ := (expand_sem G E₂ hp2 0 W v).mp h2
  have hm := (meetLists_row G _ _ _ [c] (expand G E₂) 0 W v).mpr
    ⟨⟨c, List.mem_singleton_self c, clauseWitness_sound hv W⟩, ⟨d, hd, hdv⟩⟩
  rw [BranchRefinement.meetsNone_iff.mp hnone] at hm
  obtain ⟨_, hm, _⟩ := hm
  cases hm

/-- Whether a tuple contract `t` rejects a dense spine of length `len` whose
position `idx < len` carries element contract `E₁` at depth 1. -/
@[nospecialize] def tupleRejectsAt (G : NormalGraph ι) (t : PositiveNormalization.Tuple (Ty ι))
    (idx len : Nat) (E₁ : Ty ι) : Bool :=
  decide (len < t.required.length) ||
    (t.rest.isNone && decide (t.required.length + t.optional.length < len)) ||
    match positionTy t idx with
    | some E₂ => elemWitnessExcluded G E₁ E₂
    | none => false

private theorem tupleRejectsAt_sound {G : NormalGraph ι} {t : PositiveNormalization.Tuple (Ty ι)}
    {idx len : Nat} {E₁ : Ty ι} {W' : WorldT 1} {ls : List (Option Nat)} {l : Nat}
    (hrej : tupleRejectsAt G t idx len E₁ = true) (hlen : ls.length = len)
    (hidx : ls[idx]? = some (some l)) (hl : lookup W' l = some (res (meaning G E₁)))
    (hlist : listT (tupleFams (meaning G) t) 1 W' (.arr ls)) : False := by
  obtain ⟨ls', heq, -, hmin, -, hmax, hreq, hopt, hrest, -⟩ := hlist
  cases heq
  simp only [tupleRejectsAt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hrej
  rcases hrej with (hlt | ⟨hrn, hgt⟩) | hpos
  · simp [tupleFams] at hmin; omega
  · have := hmax (by simp [tupleFams, hrn]); simp [tupleFams] at this; omega
  · cases hpt : positionTy t idx with
    | none => rw [hpt] at hpos; cases hpos
    | some E₂ =>
      rw [hpt] at hpos
      have hag : ∀ (j : Nat) (hj : j < 1) (W₀ : WorldT j) (u : Val),
          SlotContract t.readonly (res (meaning G E₁) j hj W₀ u) (meaning G E₂ j W₀ u) := by
        unfold positionTy at hpt
        cases hr : t.required[idx]? with
        | some A =>
          rw [hr] at hpt; cases hpt
          obtain ⟨l', c', hl', hW', hag⟩ := hreq idx (meaning G E₂) (by simp [tupleFams, hr])
          rw [hidx] at hl'; cases hl'; rw [hl] at hW'; cases hW'
          exact hag
        | none =>
          rw [hr] at hpt
          have hge1 : t.required.length ≤ idx := by
            have := List.getElem?_eq_none_iff.mp hr; omega
          cases ho : t.optional[idx - t.required.length]? with
          | some A =>
            rw [ho] at hpt; cases hpt
            have hadd : t.required.length + (idx - t.required.length) = idx := by omega
            obtain ⟨c', hW', hag⟩ := hopt (idx - t.required.length) (meaning G E₂) l
              (by simp [tupleFams, ho]) (by simpa [tupleFams, hadd] using hidx)
            rw [hl] at hW'; cases hW'
            exact hag
          | none =>
            rw [ho] at hpt
            by_cases hge2 : t.required.length + t.optional.length ≤ idx
            · simp only [hge2, ite_true] at hpt
              obtain ⟨E, c', htr, hW', hag⟩ := hrest idx l (by simpa [tupleFams] using hge2) hidx
              simp only [tupleFams, hpt, Option.map_some, Option.some.injEq] at htr
              subst htr; rw [hl] at hW'; cases hW'
              exact hag
            · simp only [hge2, ite_false] at hpt
              cases hpt
      obtain ⟨v₀, hv1, hv2⟩ := elemWitnessExcluded_sound hpos (ofEntries [])
      exact hv2 ((hag 0 Nat.zero_lt_one (ofEntries []) v₀).1 hv1)

/-- Whether every clause of `S₂` rejects a dense spine of length `len` whose
position `idx` has contract `E₁`. -/
@[nospecialize] def spineClausesRejectAt (G : NormalGraph ι) (S₂ : Ty ι)
    (idx len : Nat) (E₁ : Ty ι) : Bool :=
  G.plainTy S₂ && (expand G S₂).all fun
    | .list t ts => (t :: ts).any fun u => tupleRejectsAt G u idx len E₁
    | _ => false

/-- Whether an invariant spine type `S₁` admits a depth-1 dense spine that `S₂`
rejects: then `S₁` cannot imply `S₂` at depth 1. -/
@[nospecialize] def spineRefutes (G : NormalGraph ι) (S₁ S₂ : Ty ι) : Bool :=
  G.plainTy S₁ && G.plainTy S₂ &&
    (expand G S₁).any fun
      | .list t [] =>
        let r := t.required.length
        let m := r + t.optional.length
        (match t.rest with
         | some E₁ => decide (m < maxArrayLength) && spineClausesRejectAt G S₂ m (m + 1) E₁
         | none => false) ||
        (decide (r ≤ maxArrayLength) &&
          (List.range r).any fun idx => match t.required[idx]? with
            | some E₁ => spineClausesRejectAt G S₂ idx r E₁
            | none => false)
      | _ => false

private theorem listT_of_entries {G : NormalGraph ι} {t : PositiveNormalization.Tuple (Ty ι)}
    {Ts : List (Ty ι)} (hmax : Ts.length ≤ maxArrayLength)
    (hreq_len : t.required.length ≤ Ts.length)
    (hrest_len : t.rest = none → Ts.length ≤ t.required.length + t.optional.length)
    (hreq_at : ∀ (i : Nat) (A : Ty ι), t.required[i]? = some A → Ts[i]? = some A)
    (hopt_at : ∀ (i : Nat) (A : Ty ι), t.optional[i]? = some A → i + t.required.length < Ts.length →
      Ts[t.required.length + i]? = some A)
    (hrest_at : ∀ (i : Nat), t.required.length + t.optional.length ≤ i → i < Ts.length →
      ∃ E, t.rest = some E ∧ Ts[i]? = some E) :
    let W' : WorldT 1 := ofEntries (Ts.map fun T => (.elem, res (meaning G T)))
    listT (tupleFams (meaning G) t) 1 W' (.arr (elemSlots 0 Ts.length)) := by
  intro W'
  have hlu : ∀ (i : Nat) (A : Ty ι), Ts[i]? = some A → lookup W' i = some (res (meaning G A)) := by
    intro i A hi
    simp only [W', lookup, toList, entries_ofEntries, List.map_map, List.getElem?_map, hi,
      Option.map_some, Function.comp_apply]
  have hnod : none ∉ elemSlots 0 Ts.length := by
    intro hmem
    obtain ⟨_, _, h⟩ := List.mem_map.mp hmem
    cases h
  refine ⟨elemSlots 0 Ts.length, rfl, fun j _ => SpinePresence.of_dense hnod j,
    by simpa [tupleFams, elemSlots] using hreq_len,
    by simpa [elemSlots] using hmax,
    fun hr => by
      have htn : t.rest = none := by
        cases htr : t.rest <;> simp [tupleFams, htr] at hr ⊢
      simpa [tupleFams, elemSlots] using hrest_len htn,
    ?_, ?_, ?_, elemSlots_distinct 0 Ts.length⟩
  · intro i A hA
    simp only [tupleFams, List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨A₀, hA₀, rfl⟩ := hA
    have hi : i < Ts.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hA₀).1 hreq_len
    refine ⟨i, res (meaning G A₀), ?_, hlu i A₀ (hreq_at i A₀ hA₀),
      fun _ _ _ _ => SlotContract.refl _ _⟩
    simp [elemSlots_getElem?, hi]
  · intro i A l hA hl
    simp only [tupleFams, List.getElem?_map, Option.map_eq_some_iff] at hA
    obtain ⟨A₀, hA₀, rfl⟩ := hA
    simp only [tupleFams, List.length_map, elemSlots_getElem?] at hl
    split at hl
    · rename_i hlt
      simp only [Option.some.injEq, Nat.zero_add] at hl
      subst hl
      exact ⟨res (meaning G A₀), hlu _ A₀ (hopt_at i A₀ hA₀ (by omega)),
        fun _ _ _ _ => SlotContract.refl _ _⟩
    · cases hl
  · intro i l hge hl
    simp only [tupleFams, List.length_map] at hge
    simp only [elemSlots_getElem?] at hl
    split at hl
    · rename_i hlt
      simp only [Option.some.injEq, Nat.zero_add] at hl
      subst hl
      obtain ⟨E₀, htr, hTs⟩ := hrest_at i hge hlt
      exact ⟨meaning G E₀, res (meaning G E₀), by simp [tupleFams, htr], hlu i E₀ hTs,
        fun _ _ _ _ => SlotContract.refl _ _⟩
    · cases hl

private theorem spineClausesRejectAt_sound {G : NormalGraph ι} {S₂ : Ty ι}
    {idx len : Nat} {E₁ : Ty ι} {W' : WorldT 1} {ls : List (Option Nat)} {l : Nat}
    (hrej : spineClausesRejectAt G S₂ idx len E₁ = true) (hlen : ls.length = len)
    (hidx : ls[idx]? = some (some l)) (hl : lookup W' l = some (res (meaning G E₁)))
    (hS₂ : meaning G S₂ 1 W' (.arr ls)) : False := by
  simp only [spineClausesRejectAt, Bool.and_eq_true, List.all_eq_true] at hrej
  obtain ⟨c, hc, hcv, -⟩ := (expand_sem G S₂ hrej.1 1 W' (.arr ls)).mp hS₂
  have hcr := hrej.2 c hc
  cases c with
  | list t ts =>
    simp only [List.any_eq_true] at hcr
    obtain ⟨u, hu, htu⟩ := hcr
    rcases List.mem_cons.mp hu with rfl | hu
    · exact tupleRejectsAt_sound htu hlen hidx hl hcv.1
    · exact tupleRejectsAt_sound htu hlen hidx hl (hcv.2 u hu)
  | _ => simp at hcr

theorem spineRefutes_sound {G : NormalGraph ι} {S₁ S₂ : Ty ι}
    (href : spineRefutes G S₁ S₂ = true)
    (himp : ∀ (W' : WorldT 1) (v : Val), meaning G S₁ 1 W' v → meaning G S₂ 1 W' v) : False := by
  simp only [spineRefutes, Bool.and_eq_true, List.any_eq_true] at href
  obtain ⟨⟨hp1, -⟩, c, hc, hcase⟩ := href
  cases c with
  | list t ts =>
    cases ts with
    | cons _ _ => simp at hcase
    | nil =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcase
      have hinv : ∀ (W' : WorldT 1) (v : Val), builtinInvariant G (builtinValues G) (.list t []) 1 W' v := by
        intro _ _; unfold builtinInvariant; cases G.builtins <;> simp [Clause.carriesInvariant]
      rcases hcase with hrest_case | ⟨hrmax, hreq_case⟩
      · cases htr : t.rest with
        | none => rw [htr] at hrest_case; simp at hrest_case
        | some E₁ =>
          rw [htr] at hrest_case
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest_case
          obtain ⟨hmlt, hrej⟩ := hrest_case
          let Ts := t.required ++ t.optional ++ [E₁]
          let W' : WorldT 1 := ofEntries (Ts.map fun T => (.elem, res (meaning G T)))
          have hTslen : Ts.length = t.required.length + t.optional.length + 1 := by simp [Ts]; omega
          have hlist : listT (tupleFams (meaning G) t) 1 W' (.arr (elemSlots 0 Ts.length)) :=
            listT_of_entries (by omega) (by omega) (fun h => by rw [htr] at h; cases h)
              (fun i A hA => by
                have hi : i < t.required.length := (List.getElem?_eq_some_iff.mp hA).1
                simp only [Ts, List.append_assoc]
                rw [List.getElem?_append_left hi]; exact hA)
              (fun i A hA _ => by
                have hi : i < t.optional.length := (List.getElem?_eq_some_iff.mp hA).1
                simp only [Ts]
                rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (Nat.le_add_right ..)]
                simpa [Nat.add_sub_cancel_left] using hA)
              (fun i hge hlt => by
                have hi : i = t.required.length + t.optional.length := by omega
                subst hi
                refine ⟨E₁, htr, ?_⟩
                simp only [Ts]
                rw [List.getElem?_append_right (by simp)]
                simp)
          have hS₁ : meaning G S₁ 1 W' (.arr (elemSlots 0 Ts.length)) :=
            (expand_sem G S₁ hp1 1 W' _).mpr ⟨.list t [], hc, ⟨hlist, fun _ h => by cases h⟩, hinv W' _⟩
          have hS₂ := himp W' _ hS₁
          let m := t.required.length + t.optional.length
          have hidx : (elemSlots 0 Ts.length)[m]? = some (some m) := by
            rw [elemSlots_getElem?]; simp [hTslen, m]
          have hl : lookup W' m = some (res (meaning G E₁)) := by
            simp only [W', lookup, toList, entries_ofEntries, List.map_map, List.getElem?_map, Ts]
            rw [List.getElem?_append_right (by simp [m])]
            simp [m]
          exact spineClausesRejectAt_sound hrej (by simp [elemSlots, hTslen]) hidx hl hS₂
      · obtain ⟨idx, hidx_mem, hrej_case⟩ := List.any_eq_true.mp hreq_case
        have hidx_lt : idx < t.required.length := List.mem_range.mp hidx_mem
        cases hA : t.required[idx]? with
        | none => rw [hA] at hrej_case; cases hrej_case
        | some E₁ =>
          rw [hA] at hrej_case
          let Ts := t.required
          let W' : WorldT 1 := ofEntries (Ts.map fun T => (.elem, res (meaning G T)))
          have hlist : listT (tupleFams (meaning G) t) 1 W' (.arr (elemSlots 0 Ts.length)) :=
            listT_of_entries hrmax (Nat.le_refl _) (fun _ => Nat.le_add_right ..)
              (fun _ _ h => h) (fun _ _ _ h => by simp [Ts] at h; omega)
              (fun _ hge hlt => by simp [Ts] at hlt; omega)
          have hS₁ : meaning G S₁ 1 W' (.arr (elemSlots 0 Ts.length)) :=
            (expand_sem G S₁ hp1 1 W' _).mpr ⟨.list t [], hc, ⟨hlist, fun _ h => by cases h⟩, hinv W' _⟩
          have hS₂ := himp W' _ hS₁
          have hidx : (elemSlots 0 Ts.length)[idx]? = some (some idx) := by
            rw [elemSlots_getElem?]; simp [Ts, hidx_lt]
          have hl : lookup W' idx = some (res (meaning G E₁)) := by
            simp only [W', lookup, toList, entries_ofEntries, List.map_map, List.getElem?_map,
              Function.comp_apply, Ts, hA, Option.map_some]
          exact spineClausesRejectAt_sound hrej_case (by simp [elemSlots, Ts]) hidx hl hS₂
  | _ => simp at hcase

/-- What a clause states of an object's array spine (`"[]"`): impossible (no
member holds an array spine), an invariant (writable) spine type, a readonly
view spine type, or unconstrained. -/
inductive SpineInfo (ι : Type) where
  | impossible
  | invariant (S : Ty ι)
  | readonly (S : Ty ι)
  | unknown

/-- Extract what a clause says of `arraySpineKey`. -/
def clauseSpineInfo : PositiveNormalization.Clause (Ty ι) → SpineInfo ι
  | .nul | .undef | .bool | .boolLit _ | .num | .numLit _ | .str | .strLit _
  | .bigint | .bigintLit _ | .symbol | .symbolLit _ | .numIn _ | .strIn _ | .int
  | .list _ _ | .pack _ _ | .view _ _ => .impossible
  | .refs a _ vs _ _ ks _ =>
    match (Stored.views a).lookup arraySpineKey with
    | some S => .invariant S
    | none => match vs.lookup arraySpineKey with
      | some S => .readonly S
      | none => if ks.any fun K => !K.admits arraySpineKey then .impossible else .unknown
  | _ => .unknown

private theorem clauseSpineInfo_sound {G : NormalGraph ι} {c : PositiveNormalization.Clause (Ty ι)}
    {k : Nat} {W : WorldT k} {u : Val} {s : Nat}
    (hsem : clauseSem G c k W u) (hr : RefsOk W u) (hs : Footprints.spineOf u = some s) :
    match clauseSpineInfo c with
    | .impossible => False
    | .invariant S => ∃ c_s : Ctr k, lookup W s = some c_s ∧
        ∀ (j : Nat) (hj : j < k) (W' : WorldT j) (v : Val), c_s j hj W' v ↔ meaning G S j W' v
    | .readonly S => ∃ c_s : Ctr k, lookup W s = some c_s ∧
        ∀ (j : Nat) (hj : j < k) (W' : WorldT j) (v : Val), c_s j hj W' v → meaning G S j W' v
    | .unknown => True := by
  have hobj_of_spine : ∀ {v : Val}, Footprints.spineOf v = some s →
      ∃ flds cd oid, v = .objAt flds cd oid ∧ flds.lookup arraySpineKey = some s := by
    intro v hv; cases v <;> simp_all [Footprints.spineOf, Footprints.fieldsOf]
  obtain ⟨flds, cd, oid, rfl, hfl⟩ := hobj_of_spine hs
  cases c with
  | nul | undef | numLit _ | strLit _ | bigintLit _ | symbolLit _ => cases hsem.1
  | boolLit b => cases b <;> cases hsem.1
  | bool => rcases hsem.1 with h | h <;> cases h
  | num | str | bigint | symbol => obtain ⟨_, h⟩ := hsem.1; cases h
  | numIn _ | strIn _ => obtain ⟨_, _, h⟩ := hsem.1; cases h
  | int => obtain ⟨_, h, -⟩ := hsem.1; cases h
  | list _ _ => obtain ⟨_, h, -⟩ := hsem.1.1; cases h
  | pack _ _ => exact hsem.1.elim
  | view _ _ =>
    obtain ⟨fs, oid', s', m', heq⟩ := hsem.1.1
    cases heq
    have hno := HeapKnowledge.RefsOk.view_noArraySpine hr
    rw [hno] at hfl; cases hfl
  | refs a bs vs os ms ks st =>
    simp only [clauseSpineInfo]
    cases ha : (Stored.views a).lookup arraySpineKey with
    | some S =>
      obtain ⟨r, hm⟩ := Stored.mem_views.mp (PositiveRules.mem_of_lookup ha)
      obtain ⟨flds', l', c_s, oid', heq, hfl', hW, hag⟩ :=
        recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S, hm, rfl⟩) hsem.1.1.1
      cases heq; rw [hfl] at hfl'; cases hfl'
      exact ⟨c_s, hW, hag⟩
    | none =>
      cases hv : vs.lookup arraySpineKey with
      | some S =>
        obtain ⟨flds', l', c_s, oid', heq, hfl', hW, hag⟩ :=
          viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨S, PositiveRules.mem_of_lookup hv, rfl⟩)
            (by decide) hsem.1.2.1
        cases heq; rw [hfl] at hfl'; cases hfl'
        exact ⟨c_s, hW, hag⟩
      | none =>
        simp only
        cases hex : ks.any fun K => !K.admits arraySpineKey with
        | true =>
          simp only [ite_true]
          obtain ⟨K, hKm, hna⟩ := List.any_eq_true.mp hex
          have hown := hsem.1.2.2.2.2.1 K hKm
          obtain ⟨flds', oid', heq, hadm⟩ := hown
          cases heq
          have := hadm (arraySpineKey, s) (PositiveRules.mem_of_lookup hfl)
          simp [this] at hna
        | false => simp only [Bool.false_eq_true, ite_false]
  | _ => simp [clauseSpineInfo]

/-- Whether two clauses cannot share an array spine at budget ≥ 2. -/
@[nospecialize] def clausesSpineApart (G : NormalGraph ι)
    (c d : PositiveNormalization.Clause (Ty ι)) : Bool :=
  match clauseSpineInfo c, clauseSpineInfo d with
  | .impossible, _ | _, .impossible => true
  | .invariant S₁, .invariant S₂ => spineRefutes G S₁ S₂ || spineRefutes G S₂ S₁
  | .invariant S₁, .readonly S₂ => spineRefutes G S₁ S₂
  | .readonly S₁, .invariant S₂ => spineRefutes G S₂ S₁
  | _, _ => false

/-- Whether no value of `A` and value of `B` can share an array spine at
budget ≥ 2 (`typesSpineApart_sound`). -/
@[nospecialize] def typesSpineApart (G : NormalGraph ι) (A B : Ty ι) : Bool :=
  G.plainTy A && G.plainTy B &&
    (expand G A).all fun c => (expand G B).all fun d => clausesSpineApart G c d

theorem typesSpineApart_sound {G : NormalGraph ι} {A B : Ty ι}
    {k₁ k₂ n : Nat} {W : WorldT n} (hk₁ : 2 ≤ k₁) (hk₁n : k₁ ≤ n) (hk₂ : 2 ≤ k₂) (hk₂n : k₂ ≤ n)
    {u w : Val} {s t : Nat}
    (hdis : typesSpineApart G A B = true)
    (hu : meaning G A k₁ (trunc k₁ hk₁n W) u)
    (hw : meaning G B k₂ (trunc k₂ hk₂n W) w)
    (hru : RefsOk W u) (hrw : RefsOk W w)
    (hsu : Footprints.spineOf u = some s)
    (hsw : Footprints.spineOf w = some t) : s ≠ t := by
  intro hst; subst hst
  simp only [typesSpineApart, Bool.and_eq_true, List.all_eq_true] at hdis
  obtain ⟨⟨hpA, hpB⟩, hall⟩ := hdis
  obtain ⟨c, hc, hcu⟩ := (expand_sem G A hpA k₁ _ u).mp hu
  obtain ⟨d, hd, hdw⟩ := (expand_sem G B hpB k₂ _ w).mp hw
  have hcd := hall c hc d hd
  have hi1 := clauseSpineInfo_sound hcu (RefsOk_trunc hk₁n hru) hsu
  have hi2 := clauseSpineInfo_sound hdw (RefsOk_trunc hk₂n hrw) hsw
  have sameCtr : ∀ {c₁ : Ctr k₁} {c₂ : Ctr k₂},
      lookup (trunc k₁ hk₁n W) s = some c₁ → lookup (trunc k₂ hk₂n W) s = some c₂ →
      ∀ (W' : WorldT 1) (v : Val), c₁ 1 (by omega) W' v ↔ c₂ 1 (by omega) W' v := by
    intro c₁ c₂ hl1 hl2 W' v
    obtain ⟨c0, h0, rfl⟩ := lookup_trunc_inv hk₁n W s c₁ hl1
    obtain ⟨c0', h0', rfl⟩ := lookup_trunc_inv hk₂n W s c₂ hl2
    rw [h0] at h0'; cases h0'; exact Iff.rfl
  unfold clausesSpineApart at hcd
  cases hc1 : clauseSpineInfo c <;> rw [hc1] at hi1 hcd <;>
  cases hd1 : clauseSpineInfo d <;> rw [hd1] at hi2 hcd <;>
  simp only [Bool.false_eq_true, Bool.or_eq_true] at hcd
  · exact hi1
  · exact hi1
  · exact hi1
  · exact hi1
  · exact hi2
  · obtain ⟨c₁, hl1, hag1⟩ := hi1
    obtain ⟨c₂, hl2, hag2⟩ := hi2
    rcases hcd with h12 | h21
    · exact spineRefutes_sound h12 fun W' v hv =>
        (hag2 1 (by omega) W' v).mp ((sameCtr hl1 hl2 W' v).mp ((hag1 1 (by omega) W' v).mpr hv))
    · exact spineRefutes_sound h21 fun W' v hv =>
        (hag1 1 (by omega) W' v).mp ((sameCtr hl1 hl2 W' v).mpr ((hag2 1 (by omega) W' v).mpr hv))
  · obtain ⟨c₁, hl1, hag1⟩ := hi1
    obtain ⟨c₂, hl2, hag2⟩ := hi2
    exact spineRefutes_sound hcd fun W' v hv =>
      hag2 1 (by omega) W' v ((sameCtr hl1 hl2 W' v).mp ((hag1 1 (by omega) W' v).mpr hv))
  · exact hi2
  · obtain ⟨c₁, hl1, hag1⟩ := hi1
    obtain ⟨c₂, hl2, hag2⟩ := hi2
    exact spineRefutes_sound hcd fun W' v hv =>
      hag1 1 (by omega) W' v ((sameCtr hl1 hl2 W' v).mpr ((hag2 1 (by omega) W' v).mpr hv))
  · exact hi2

/-- The possible types of the value reached by reading field path `p` from a
value of one of the types `Ts`, stepping one field at a time via `fieldOperand`
and `fieldTys`. -/
@[nospecialize] def stepPathTys [DecidableEq ι] (G : NormalGraph ι) :
    List (Ty ι) → List String → Option (List (Ty ι))
  | Ts, [] => some Ts
  | Ts, f :: q =>
    if Ts.all fun A => fieldOperand (expand G A) (.str f) then
      stepPathTys G (Ts.flatMap fun A => fieldTys (expand G A) (.str f)) q
    else none

/-- The possible types of reading path `p` from slot `x` in `Γ`. -/
@[nospecialize] def pathTys [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) : Option (List (Ty ι)) :=
  match Γ[x]? with
  | some A => stepPathTys G [A] p
  | none => none

private theorem stepPathTys_sound [DecidableEq ι] {G : NormalGraph ι} {n : Nat} {W : WorldT n}
    {h : Heap} (hh : HeapOk n W h) :
    ∀ (p : List String) (k : Nat), p.length ≤ k → ∀ (hkn : k ≤ n) (Ts Us : List (Ty ι)) (v w : Val),
      stepPathTys G Ts p = some Us →
      (∃ A ∈ Ts, meaning G A k (trunc k hkn W) v) →
      HeapKnowledge.readPath h v p = some w →
      ∃ B ∈ Us, meaning G B (k - p.length) (trunc (k - p.length) (Nat.le_trans (Nat.sub_le k p.length) hkn) W) w
  | [], k, _, hkn, Ts, Us, v, w, hst, hv, hr => by
    simp only [stepPathTys, Option.some.injEq] at hst; subst hst
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hr; subst hr
    simpa using hv
  | f :: q, k, hk, hkn, Ts, Us, v, w, hst, ⟨A, hA, hvA⟩, hr => by
    simp only [stepPathTys] at hst
    split at hst
    · rename_i hall
      have hfo := List.all_eq_true.mp hall A hA
      cases k with
      | zero => simp at hk
      | succ k' =>
        obtain ⟨El, flds, code, oid, l, c, hv', hfd, hW, himp, hEl⟩ := fieldOperand_typed hfo hvA
        rw [hv'] at hr
        simp only [HeapKnowledge.readPath, hfd] at hr
        cases hlu : h[l]? with
        | none => rw [hlu] at hr; cases hr
        | some u =>
          rw [hlu] at hr
          obtain ⟨c0, hW0, rfl⟩ := lookup_trunc_inv hkn W l c hW
          obtain ⟨u', hu', hm⟩ := hh.1.2 l c0 hW0
          rw [hlu] at hu'; cases hu'
          have huEl : meaning G El k' (trunc k' (by omega) W) u :=
            himp k' (Nat.lt_succ_self k') (trunc k' (by omega) W) u (hm k' (by omega))
          have hih := stepPathTys_sound hh q k' (by simp at hk; omega) (by omega)
            (Ts.flatMap fun A => fieldTys (expand G A) (.str f)) Us u w hst
            ⟨El, List.mem_flatMap.mpr ⟨A, hA, hEl⟩, huEl⟩ hr
          have hcast : ∀ m (hm : m ≤ n), m = k' - q.length →
              ∃ B ∈ Us, meaning G B m (trunc m hm W) w := by rintro _ _ rfl; exact hih
          exact hcast _ _ (by simp)
    · cases hst

theorem pathTys_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h)
    {x : Nat} {p : List String} {Us : List (Ty ι)} {w : Val}
    (hp : p.length ≤ n) (ht : pathTys G Γ x p = some Us)
    (hr : HeapKnowledge.readPath h (ρ x) p = some w) :
    ∃ B ∈ Us, meaning G B (n - p.length) (trunc (n - p.length) (Nat.sub_le n p.length) W) w := by
  unfold pathTys at ht
  cases hΓ : Γ[x]? with
  | none => rw [hΓ] at ht; cases ht
  | some A =>
    rw [hΓ] at ht
    have hv : meaning G A n (trunc n (Nat.le_refl n) W) (ρ x) := by
      have := he.2 x A hΓ
      have hteq : trunc n (Nat.le_refl n) W = W := by
        unfold trunc
        rw [List.map_id'' (fun ⟨_, _⟩ => rfl)]
        exact ofEntries_entries W
      rwa [hteq]
    exact stepPathTys_sound hh p n hp (Nat.le_refl n) [A] Us (ρ x) w ht ⟨A, List.mem_singleton_self A, hv⟩ hr

/-- Whether reading path `p` (depth ≤ 1) from slot `x` in `Γ` always yields an
array spine (never a view spine) whenever `elementsOf` succeeds: every type
the read can have (`pathTys`) is an array or no object. -/
@[nospecialize] def arrayPathOf [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) : Bool :=
  decide (p.length ≤ 1) && match pathTys G Γ x p with
    | some Us => Us.all (tyArrayOrNonObj G)
    | none => false

theorem arrayPathOf_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT (n + 1)} {h : Heap}
    (he : EnvOk G Γ ρ (n + 1) W) (hh : HeapOk (n + 1) W h) (hρ : RootsOk W ρ) :
    ∀ x p w st, arrayPathOf G Γ x p = true → HeapKnowledge.readPath h (ρ x) p = some w →
      HeapKnowledge.elementsOf w = some st →
      Footprints.spineOf w = some st ∧ ∀ ls, h[st]?.bind spineEntries = some ls → h[st]? = some (.arr ls) := by
  intro x p w st ha hr hel
  simp only [arrayPathOf, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨hp, ha⟩ := ha
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at ha; cases ha
  | some Us =>
    rw [hT, List.all_eq_true] at ha
    obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hT hr
    have hsp := tyArrayOrNonObj_sound (ha B hB) hwB hel
    refine ⟨hsp, fun ls hls => ?_⟩
    have hsr := Footprints.slotRole_of_refs (Footprints.readPath_refs hh p (hρ x) hr)
      (k := arraySpineKey) (l := st) (by simpa [Footprints.spineOf] using hsp)
    have hrole : ∃ o, roleAt W st = some (.owned o (.spine .array)) := by
      cases hrt : roleAt W st with
      | none => rw [hrt] at hsr; cases hsr
      | some r =>
        rw [hrt] at hsr
        cases r with
        | mk b o =>
          cases b with
          | spine f => cases f with | array => exact ⟨o, rfl⟩ | view => simp [SlotRole] at hsr
          | _ => simp [SlotRole] at hsr
    obtain ⟨o, hrole⟩ := hrole
    obtain ⟨u, hu, hsh⟩ := hh.2 st _ hrole
    obtain ⟨ls', rfl⟩ := hsh.1
    rw [hu] at hls
    simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls
    subst hls
    exact hu

/-- Whether reading path `p` (depth ≤ 2) from slot `x` in `Γ` yields an object
whose key `k` is stated stable (`stableFieldPresent`). -/
@[nospecialize] def stableAtOf [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) (k : String) : Bool :=
  decide (p.length ≤ 2) && match pathTys G Γ x p with
    | some Us => !Us.isEmpty && Us.all (fun U => stableFieldPresent G U (.str k))
    | none => false

/-- A transition keeps every nested field location `stableAt` states stable. -/
def PathKept (stableAt : Nat → List String → String → Bool) (ρ : Env) (h h' : Heap) : Prop :=
  ∀ x p k v fs cd o l u, stableAt x p k = true → HeapKnowledge.readPath h (ρ x) p = some v →
    v = .objAt fs cd o → fs.lookup (.str k) = some l → h[l]? = some u → h'[l]? = some u

/-- An admissible transition from `s` with `s.n ≥ 3` keeps every nested stable
field that `stableAtOf G Γ` names (`pathTys_sound`, `stableFieldPresent_at`). -/
theorem stableAtOf_admissible [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env}
    {s s' : TolerantFrames.IndexedHeap} (hn : 3 ≤ s.n)
    (he : EnvOk G Γ ρ s.n s.W) (ha : TolerantFrames.Admissible s s') :
    PathKept (stableAtOf G Γ) ρ s.h s'.h := by
  intro x p k v fs cd o l u hst hr hobj hl hu
  simp only [stableAtOf, Bool.and_eq_true, decide_eq_true_eq] at hst
  obtain ⟨hp, hst⟩ := hst
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at hst; cases hst
  | some Us =>
    rw [hT, Bool.and_eq_true, List.all_eq_true] at hst
    have hlt : p.length ≤ s.n := by omega
    obtain ⟨B, hB, hvB⟩ := pathTys_sound he s.ok hlt hT hr
    obtain hv' | hv' | ⟨flds, oid, hv', hS⟩ := stableFieldPresent_at (hst.2 B hB) hvB
    · rw [hobj] at hv'; cases hv'
    · rw [hobj] at hv'; cases hv'
    rw [hobj] at hv'
    cases hv'
    obtain ⟨c, value, hlk_tr, hc_st⟩ := hS.present hl
    have hle_tr : s.n - p.length ≤ s.n := Nat.sub_le _ _
    have hpos_tr : 0 < s.n - p.length := by omega
    obtain ⟨c₀, hlk0, rfl⟩ := lookup_trunc_inv hle_tr s.W l c hlk_tr
    have hc0_zero : ∀ U w, c₀ 0 s.pos U w → w = value := fun U w hw =>
      hc_st 0 hpos_tr U w hw
    obtain ⟨u₀, hu₀, hm₀⟩ := s.ok.1.2 l c₀ hlk0
    rw [hu₀] at hu
    have hu_eq : u = value := hc0_zero _ u (Option.some.inj hu ▸ hm₀ 0 s.pos)
    obtain ⟨hle', hx'⟩ := ha
    have hlk' := WExt_lookup hx' (lookup_trunc hle' s.W l c₀ hlk0)
    obtain ⟨u', hu', hm'⟩ := s'.ok.1.2 l _ hlk'
    have hu'_eq : u' = value := hc0_zero _ u' (hm' 0 s'.pos)
    rw [hu', hu'_eq, ← hu_eq]

/-- **Every safe execution with budget `nw + 4` keeps both its first stable
fields and its nested stable paths** (`stableContext_holds`, `stableAtOf_admissible`). -/
theorem stablePath_frame [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ nw W h t}
    {T : Fam} {Q : Post} (he : EnvOk G Γ ρ (nw + 4) W) (hw : WorldAdm W) (hh : HeapOk (nw + 4) W h)
    (hs : SafePost (excOf G) T Q (nw + 4) W h t) :
    SafePost (excOf G) T (fun h' v => Q h' v ∧ HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h' ∧
      PathKept (stableAtOf G Γ) ρ h h') (nw + 4) W h t := by
  let s : TolerantFrames.IndexedHeap := ⟨nw + 4, W, h, by omega, hw, hh⟩
  have hrun := TolerantFrames.frame_run_top (s := s) (m := 0) (q := .empty) (α := Unit) (I := fun _ => True)
    (P := fun _ ρ h' => HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h' ∧ PathKept (stableAtOf G Γ) ρ h h')
    (C := fun _ ρ _ _ s' => HeapKnowledge.FirstKept (stableFirst G Γ) ρ h s'.h ∧ PathKept (stableAtOf G Γ) ρ h s'.h)
    (S := fun _ => [])
    (fun _ _ => Footprints.SupportDomain.Supports.of_invariant fun _ _ _ _ _ hc _ => hc)
    (fun _ _ => rfl) (Footprints.SepQuery.empty_sound _ _)
    (fun _ _ s' ha =>
      ⟨fun x g fs cd o l u hf hx hl hu => (stableContext_holds (s := s) he ha).1 x (.str g) fs cd o l u hf hx hl hu,
       stableAtOf_admissible (s := s) (by show 3 ≤ nw + 4; omega) he ha⟩)
    (fun _ _ => ⟨fun _ _ _ _ _ _ _ _ _ _ hv => hv, fun _ _ _ _ _ _ _ _ _ _ _ _ _ hv => hv⟩)
    (TolerantFrames.WorldReach.refl W) hw hh
    (SafePostExc.of_post (R := fun _ => True) (fun _ => trivial) hs)
  exact SafePostExc.post (SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2 () trivial⟩) (fun _ hq => hq.1) hrun)

/-- Whether a clause can be inhabited by an object value (not a primitive). -/
def nonPrimitiveClause : PositiveNormalization.Clause (Ty ι) → Bool
  | .nul | .undef | .bool | .boolLit _ | .num | .numLit _ | .str | .strLit _ | .bigint | .symbol => false
  | _ => true

private theorem clauseSem_nonPrimitive_of_obj {G : NormalGraph ι} {c : PositiveNormalization.Clause (Ty ι)}
    {m : Nat} {W : WorldT m} {fs : List (PropKey × Nat)} {cd : CallCode} {oid : Nat}
    (h : clauseSem G c m W (.objAt fs cd oid)) : nonPrimitiveClause c = true := by
  cases c with
  | nul => exact absurd h.1 (by simp [semWithArgsWith, nulT])
  | undef => exact absurd h.1 (by simp [semWithArgsWith, undefT])
  | bool => exact absurd h.1 (by simp [semWithArgsWith, boolT])
  | boolLit b => cases b <;> exact absurd h.1 (by simp [semWithArgsWith])
  | num => exact absurd h.1 (by simp [semWithArgsWith, numT])
  | numLit _ => exact absurd h.1 (by simp [semWithArgsWith])
  | str => exact absurd h.1 (by simp [semWithArgsWith, strT])
  | strLit _ => exact absurd h.1 (by simp [semWithArgsWith])
  | bigint => exact absurd h.1 (by simp [semWithArgsWith, bigintT])
  | symbol => exact absurd h.1 (by simp [semWithArgsWith, symbolT])
  | _ => rfl

/-- The homogeneous element type of a writable or readonly array type (including
unions with primitive types such as `T[] | null`). -/
@[nospecialize] def arrayElemType (G : NormalGraph ι) (R : Ty ι) : Option (Ty ι) :=
  match (expand G R).filter nonPrimitiveClause with
  | [.refs fs [] vs _ _ _ _] =>
    match ((Stored.views fs).lookup arraySpineKey).orElse fun _ => vs.lookup arraySpineKey with
    | some S => match expand G S with
      | [.list ⟨[], [], some E, _, _⟩ []] => some E
      | _ => none
    | none => none
  | _ => none

theorem arrayElemType_obj {G : NormalGraph ι} {R E : Ty ι} {m : Nat} {W : WorldT (m + 4)}
    {fs0 : List (PropKey × Nat)} {cd : CallCode} {oid : Nat}
    (hc : arrayElemType G R = some E) (hu : meaning G R (m + 4) W (.objAt fs0 cd oid)) :
    ∃ (flds : List (PropKey × Nat)) (l0 : Nat) (c : Ctr (m + 4)) (oid' : Nat) (S : Ty ι) (ro : Bool) (pr : ArrayPresence),
      Tm.objAt fs0 cd oid = .objAt flds .absent oid' ∧ flds.lookup arraySpineKey = some l0 ∧
      lookup W l0 = some c ∧
      (∀ (i : Nat) (hi : i < m + 4) (W' : WorldT i) (v : Val), c i hi W' v → meaning G S i W' v) ∧
      expand G S = [.list ⟨[], [], some E, ro, pr⟩ []] := by
  unfold arrayElemType at hc
  split at hc
  case h_2 => cases hc
  rename_i fs vs os ms ks st_keys hexp
  split at hc
  case h_2 => cases hc
  rename_i S hS
  split at hc
  case h_2 => cases hc
  rename_i ro pr hT
  cases hc
  have hmem_filt : PositiveNormalization.Clause.refs fs [] vs os ms ks st_keys ∈
      (expand G R).filter nonPrimitiveClause := by rw [hexp]; simp
  have hplain := plain_of_mem_expand (List.mem_filter.mp hmem_filt).1
  obtain ⟨c0, hc0_mem, hc0_sem⟩ := (expand_sem G R hplain (m + 4) W _).mp hu
  have hc0_filt : c0 ∈ (expand G R).filter nonPrimitiveClause :=
    List.mem_filter.mpr ⟨hc0_mem, clauseSem_nonPrimitive_of_obj hc0_sem⟩
  rw [hexp, List.mem_singleton] at hc0_filt
  subst hc0_filt
  have hsem := hc0_sem.1
  cases hfs : (Stored.views fs).lookup arraySpineKey with
  | some S' =>
    rw [hfs] at hS; simp only [Option.orElse_some, Option.some.injEq] at hS; subst hS
    obtain ⟨_, hm⟩ := Stored.mem_views.mp (PositiveRules.mem_of_lookup hfs)
    obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ :=
      recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S', hm, rfl⟩) hsem.1.1
    exact ⟨flds, l0, c, oid', S', ro, pr, hobj, hf, hlc, fun i hi W' v hv => (hag i hi W' v).mp hv, hT⟩
  | none =>
    rw [hfs] at hS; simp only [Option.orElse_none] at hS
    obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ :=
      viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨S, PositiveRules.mem_of_lookup hS, rfl⟩)
        (by simp [arraySpineKey, lengthKey]) hsem.2.1
    exact ⟨flds, l0, c, oid', S, ro, pr, hobj, hf, hlc, hag, hT⟩

/-- An element stored in a homogeneous array of element type `E` satisfies
`meaning G E` two levels below the array's budget. -/
theorem arrayElemType_sound {G : NormalGraph ι} {R E : Ty ι} {m : Nat} {W : WorldT (m + 4)} {h : Heap}
    {u w : Val} {st j l : Nat} {ls : List (Option Nat)}
    (hc : arrayElemType G R = some E) (hu : meaning G R (m + 4) W u) (hh : HeapOk (m + 4) W h)
    (hst : Footprints.spineOf u = some st) (hls : h[st]? = some (.arr ls))
    (hl : ls[j]? = some (some l)) (hw : h[l]? = some w) :
    meaning G E (m + 2) (trunc (m + 2) (by omega) W) w := by
  cases u with
  | objAt fs0 cd oid =>
    obtain ⟨flds, l0, c, oid', S, ro, pr, hobj, hf, hlc, hag, hT⟩ := arrayElemType_obj hc hu
    have hst0 : l0 = st := by
      rw [hobj] at hst; simp only [Footprints.spineOf, Footprints.fieldsOf] at hst
      rw [hf] at hst; cases hst; rfl
    subst hst0
    obtain ⟨v0, hv0, hvc⟩ := hh.1.2 l0 c hlc
    rw [hls] at hv0; cases hv0
    have hsp : meaning G S (m + 3) (trunc (m + 3) (by omega) W) (.arr ls) :=
      hag (m + 3) (by omega) _ _ (hvc (m + 3) (by omega))
    have hlist := ((represents_raw (show Represents G S (.list ⟨[], [], some E, ro, pr⟩ []) from hT) _ _ _) hsp).1
    obtain ⟨ls', heq, -, -, -, -, -, -, hrest, -⟩ := hlist
    cases heq
    obtain ⟨E', c', hE', hlk', hag'⟩ := hrest j l (by simp [tupleFams]) hl
    simp only [tupleFams, Option.map_some, Option.some.injEq] at hE'; subst hE'
    obtain ⟨c0, hc0, rfl⟩ := lookup_trunc_inv (by omega) W l c' hlk'
    obtain ⟨w', hw', hwc⟩ := hh.1.2 l c0 hc0
    rw [hw] at hw'; cases hw'
    exact (hag' (m + 2) (by omega) (trunc (m + 2) (by omega) W) w).1 (hwc (m + 2) (by omega))
  | _ => simp [Footprints.spineOf, Footprints.fieldsOf] at hst

/-- Whether the types of elements of bare array slot `x` are spine-apart from
every type reached along path `(y, q)`. -/
@[nospecialize] def typesElemSpinesApart [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (y : Nat) (q : List String) : Bool :=
  match Γ[x]?, pathTys G Γ y q with
  | some R, some Us => match arrayElemType G R with
    | some E => Us.all fun B => typesSpineApart G E B
    | none => false
  | _, _ => false

theorem typesElemSpinesApart_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {nw : Nat} {W : WorldT (nw + 4)} {h : Heap}
    (he : EnvOk G Γ ρ (nw + 4) W) (hh : HeapOk (nw + 4) W h) (hρ : RootsOk W ρ)
    {x y : Nat} {q : List String} {w : Val} {l : Nat}
    (hq : q.length ≤ 2)
    (hdis : typesElemSpinesApart G Γ x y q = true)
    (hmem : (Footprints.Region.elemSpines x []).mem ρ h l = true)
    (hw : HeapKnowledge.readPath h (ρ y) q = some w)
    (hsw : Footprints.spineOf w = some l) : False := by
  unfold typesElemSpinesApart at hdis
  cases hRx : Γ[x]? with
  | none => rw [hRx] at hdis; cases hdis
  | some R =>
    rw [hRx] at hdis
    cases hU : pathTys G Γ y q with
    | none => rw [hU] at hdis; cases hdis
    | some Us =>
      rw [hU] at hdis
      dsimp only at hdis
      cases hE : arrayElemType G R with
      | none => rw [hE] at hdis; cases hdis
      | some E =>
        rw [hE] at hdis
        dsimp only at hdis
        rw [List.all_eq_true] at hdis
        have hsp_arr : ∃ st ls, Footprints.spineOf (ρ x) = some st ∧ h[st]? = some (.arr ls) ∧ descriptorSpine (ρ x) = none := by
          cases hρx : ρ x with
          | objAt fs0 cd oid =>
            have hmx := he.2 x R hRx
            rw [hρx] at hmx
            obtain ⟨flds, l0, c, oid', S, ro, pr, hobj, hf, hlc, hag, hT⟩ := arrayElemType_obj hE hmx
            cases hobj
            obtain ⟨v0, hv0, hvc⟩ := hh.1.2 l0 c hlc
            have hsp : meaning G S (nw + 3) (trunc (nw + 3) (by omega) W) v0 :=
              hag (nw + 3) (by omega) _ _ (hvc (nw + 3) (by omega))
            obtain ⟨ls, rfl, -⟩ := ((represents_raw (show Represents G S (.list ⟨[], [], some E, ro, pr⟩ []) from hT) _ _ _) hsp).1
            exact ⟨l0, ls, by simp [Footprints.spineOf, Footprints.fieldsOf, hf], hv0, by simp [descriptorSpine]⟩
          | _ =>
            simp [Footprints.Region.mem, HeapKnowledge.readPath, hρx, Footprints.spineCells, Footprints.entriesAt,
              Footprints.fieldsOf, descriptorSpine] at hmem
        obtain ⟨st, ls, hst, hls, hdesc⟩ := hsp_arr
        have hcells : Footprints.spineCells h (ρ x) = ls := by
          have hlk : (Footprints.fieldsOf (ρ x)).lookup arraySpineKey = some st := by
            simpa [Footprints.spineOf] using hst
          simp [Footprints.spineCells, Footprints.entriesAt, hlk, hls, spineEntries, hdesc]
        simp only [Footprints.Region.mem, HeapKnowledge.readPath, hcells, List.any_eq_true] at hmem
        obtain ⟨o, ho, hm⟩ := hmem
        obtain ⟨j, hj, hlj⟩ := List.getElem_of_mem ho
        cases o with
        | none => cases hm
        | some c =>
          dsimp only at hm
          cases huc : h[c]? with
          | none => rw [huc] at hm; cases hm
          | some u =>
            rw [huc] at hm
            simp only [beq_iff_eq] at hm
            have huE := arrayElemType_sound hE (he.2 x R hRx) hh hst hls (by rw [List.getElem?_eq_getElem hj, hlj]) huc
            obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hU hw
            exact typesSpineApart_sound (by omega) (by omega) (by omega) (Nat.sub_le (nw + 4) q.length)
              (hdis B hB) huE hwB (hh.refs_at huc) (Footprints.readPath_refs hh q (hρ y) hw)
              (by simpa [Footprints.spineOf] using hm) hsw rfl

/-- Whether reading path `p` (depth ≤ 1) from slot `x` in `Γ` always yields a
typed-array view spine (never an array spine) whenever `elementsOf` succeeds. -/
@[nospecialize] def viewPathOf [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) : Bool :=
  decide (p.length ≤ 1) && match pathTys G Γ x p with
    | some Us => Us.all (tyViewOrNonObj G)
    | none => false

theorem viewPathOf_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT (n + 1)} {h : Heap}
    (he : EnvOk G Γ ρ (n + 1) W) (hh : HeapOk (n + 1) W h) :
    ∀ x p w st, viewPathOf G Γ x p = true → HeapKnowledge.readPath h (ρ x) p = some w →
      RefsOk W w → HeapKnowledge.elementsOf w = some st →
      ∃ f N buf o, roleAt W st = some (.owned o (.spine (.view f N buf))) := by
  intro x p w st ha hr hwr hel
  simp only [viewPathOf, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨hp, ha⟩ := ha
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at ha; cases ha
  | some Us =>
    rw [hT, List.all_eq_true] at ha
    obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hT hr
    have hwr' : RefsOk (trunc (n + 1 - p.length) (Nat.sub_le (n + 1) p.length) W) w :=
      RefsOk_trunc (Nat.sub_le (n + 1) p.length) hwr
    obtain ⟨f, N, buf, o, hrole⟩ := tyViewOrNonObj_sound (ha B hB) hwB hwr' hel
    exact ⟨f, N, buf, o, by simpa using hrole⟩

/-- Whether a clause excludes every number value. -/
def clauseNonNumber {α : Type} : PositiveNormalization.Clause α → Bool
  | .nul | .undef | .bool | .boolLit _ | .str | .strLit _ | .strIn _
  | .bigint | .bigintLit _ | .symbol | .symbolLit _
  | .refs .. | .dict .. | .arrs .. | .callable .. | .view .. | .list .. | .pack .. => true
  | _ => false

theorem clauseNonNumber_sound [DecidableEq ι] {G : NormalGraph ι} {c : PositiveNormalization.Clause (Ty ι)}
    {n W w} (hc : clauseNonNumber c = true)
    (hsem : clauseSem G c n W w) :
    ∀ b, w ≠ .num b := by
  intro b hnum
  subst hnum
  have hsem := hsem.1
  cases c with
  | nul | undef | strLit _ | bigintLit _ | symbolLit _ => cases hsem
  | boolLit v => cases v <;> cases hsem
  | bool => rcases hsem with h | h <;> cases h
  | str | bigint | symbol => obtain ⟨_, h⟩ := hsem; cases h
  | strIn _ => obtain ⟨_, _, h⟩ := hsem; cases h
  | refs _ _ _ _ _ _ _ => obtain ⟨_, _, h, _⟩ := hsem.1.1; cases h
  | dict _ _ _ _ _ _ _ _ _ => obtain ⟨_, _, h, _⟩ := hsem.1.1; cases h
  | arrs _ _ => obtain ⟨_, _, _, h, _⟩ := hsem.1.1; cases h
  | callable _ _ _ _ _ => obtain ⟨_, _, _, h, _⟩ := hsem.1.1.1.1; cases h
  | view _ _ => obtain ⟨⟨_, _, _, _, h⟩, _⟩ := hsem; cases h
  | list _ _ => obtain ⟨⟨_, h, _⟩, _⟩ := hsem; cases h
  | pack _ _ => exact hsem.elim
  | _ => simp [clauseNonNumber] at hc

/-- Whether a plain type excludes every number value. -/
@[nospecialize] def tyNonNumber (G : NormalGraph ι) (B : Ty ι) : Bool :=
  G.plainTy B && (expand G B).all clauseNonNumber

theorem tyNonNumber_sound [DecidableEq ι] {G : NormalGraph ι} {B : Ty ι} {n W w}
    (ht : tyNonNumber G B = true) (hm : meaning G B n W w) : ∀ b, w ≠ .num b := by
  simp only [tyNonNumber, Bool.and_eq_true, List.all_eq_true] at ht
  obtain ⟨c, hc, hsem⟩ := (expand_sem G B ht.1 n W w).mp hm
  exact clauseNonNumber_sound (ht.2 c hc) hsem

/-- Whether slot `v` in `Γ` has a type that excludes every number value. -/
@[nospecialize] def nonNumberSlot (G : NormalGraph ι) (Γ : List (Ty ι)) (v : Nat) : Bool :=
  match Γ[v]? with
  | some B => tyNonNumber G B
  | none => false

theorem nonNumberSlot_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n}
    (he : EnvOk G Γ ρ n W) {v : Nat} (hn : nonNumberSlot G Γ v = true) :
    ∀ b, ρ v ≠ .num b := by
  unfold nonNumberSlot at hn
  cases hΓ : Γ[v]? with
  | none => rw [hΓ] at hn; cases hn
  | some B =>
    rw [hΓ] at hn
    exact tyNonNumber_sound hn (he.2 v B hΓ)

/-- Whether the types along paths `(x, p)` and `(y, q)` guarantee their array
spines are disjoint (`typesPathSpinesApart_sound`). -/
@[nospecialize] def typesPathSpinesApart [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) (y : Nat) (q : List String) : Bool :=
  match pathTys G Γ x p, pathTys G Γ y q with
  | some Ts, some Us => Ts.all fun A => Us.all fun B => typesSpineApart G A B
  | _, _ => false

theorem typesPathSpinesApart_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hh : HeapOk n W h) (hρ : RootsOk W ρ)
    {x y : Nat} {p q : List String} {u w : Val} {s t : Nat}
    (hp : p.length + 2 ≤ n) (hq : q.length + 2 ≤ n)
    (hdis : typesPathSpinesApart G Γ x p y q = true)
    (hu : HeapKnowledge.readPath h (ρ x) p = some u)
    (hw : HeapKnowledge.readPath h (ρ y) q = some w)
    (hsu : Footprints.spineOf u = some s)
    (hsw : Footprints.spineOf w = some t) : s ≠ t := by
  unfold typesPathSpinesApart at hdis
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at hdis; cases hdis
  | some Ts =>
    rw [hT] at hdis
    cases hU : pathTys G Γ y q with
    | none => rw [hU] at hdis; cases hdis
    | some Us =>
      rw [hU] at hdis
      simp only [List.all_eq_true] at hdis
      obtain ⟨A, hA, huA⟩ := pathTys_sound he hh (by omega) hT hu
      obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hU hw
      exact typesSpineApart_sound (by omega) (Nat.sub_le n p.length) (by omega) (Nat.sub_le n q.length)
        (hdis A hA B hB) huA hwB (Footprints.readPath_refs hh p (hρ x) hu)
        (Footprints.readPath_refs hh q (hρ y) hw) hsu hsw

/-- All element-cell contract specs `(readonly, E)` of a single plain-array or
tuple reference clause (across all list clauses of its spine). Returns `none` if
the clause is not a plain array/tuple (e.g. a typed-array view) or its spine
expands to non-list/empty clauses. -/
@[nospecialize] def clauseArrayElemSpecs (G : NormalGraph ι) :
    PositiveNormalization.Clause (Ty ι) → Option (List (Bool × Ty ι))
  | .refs fs [] vs _ _ _ _ =>
    match ((Stored.views fs).lookup arraySpineKey).orElse fun _ => vs.lookup arraySpineKey with
    | some S =>
      let cs := expand G S
      if cs.isEmpty then none
      else (cs.mapM fun (c : PositiveNormalization.Clause (Ty ι)) => match c with
        | .list ⟨req, opt, rest, ro, _⟩ _ =>
          some ((req ++ opt ++ rest.toList).map (ro, ·))
        | _ => none).map List.flatten
    | none => none
  | _ => none

/-- All element-cell contract specs `(readonly, E)` across every non-primitive
clause of a plain type `R` (including unions of multiple array/tuple clauses and
primitive types such as `Dense<T[]> | T[] | null`). Returns `some []` when `R`
admits no object value. -/
@[nospecialize] def arrayElemSpecs (G : NormalGraph ι) (R : Ty ι) : Option (List (Bool × Ty ι)) :=
  if !G.plainTy R then none
  else (((expand G R).filter nonPrimitiveClause).mapM (clauseArrayElemSpecs G)).map List.flatten

/-- Whether two plain-array/tuple element-cell specs `(ro₁, E₁)` and `(ro₂, E₂)`
cannot share any element cell: either `E₁` and `E₂` are disjoint at depth 0, or
one side is writable (`ro = false`, invariant cell contract) and admits a depth-0
primitive witness that the other side excludes. -/
@[nospecialize] def elemSpecsApart [DecidableEq ι] (G : NormalGraph ι) (a b : Bool × Ty ι) : Bool :=
  BranchRefinement.typesDisjoint G a.2 b.2 ||
    (!a.1 && elemWitnessExcluded G a.2 b.2) ||
    (!b.1 && elemWitnessExcluded G b.2 a.2)

/-- Whether two types cannot share any plain-array element cell: every
non-primitive clause of `A` and every non-primitive clause of `B` is a plain
array or tuple (excluding typed-array views), and every pair of element-cell
specs from `A` and `B` is incompatible (`elemSpecsApart`). -/
@[nospecialize] def tyArrayElemDisjoint [DecidableEq ι] (G : NormalGraph ι) (A B : Ty ι) : Bool :=
  match arrayElemSpecs G A, arrayElemSpecs G B with
  | some Es₁, some Es₂ => Es₁.all fun s₁ => Es₂.all fun s₂ => elemSpecsApart G s₁ s₂
  | _, _ => false

/-- Whether the types along paths `(x, p)` and `(y, q)` guarantee their
plain-array element cells are disjoint (`typesPathCellsApart_sound`). -/
@[nospecialize] def typesPathCellsApart [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι))
    (x : Nat) (p : List String) (y : Nat) (q : List String) : Bool :=
  match pathTys G Γ x p, pathTys G Γ y q with
  | some Ts, some Us => Ts.all fun A => Us.all fun B => tyArrayElemDisjoint G A B
  | _, _ => false

private theorem mapM_option_mem {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ x ∈ xs, ∃ y ∈ ys, f x = some y
  | [], _, h, _, hx => nomatch hx
  | a :: xs, ys, h, x, hx => by
    simp only [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hxs : xs.mapM f with
      | none => simp [hfa, hxs] at h
      | some rest =>
        simp [hfa, hxs] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨b, List.mem_cons_self .., hfa⟩
        · obtain ⟨y, hy, hfy⟩ := mapM_option_mem hxs x hx'
          exact ⟨y, List.mem_cons_of_mem b hy, hfy⟩

private theorem spineCells_mem_obj {h : Heap} {u : Val} {l : Nat}
    (hm : (Footprints.spineCells h u).contains (some l) = true) :
    ∃ fs0 cd oid, u = .objAt fs0 cd oid := by
  cases u with
  | objAt fs0 cd oid => exact ⟨fs0, cd, oid, rfl⟩
  | _ =>
    simp [Footprints.spineCells, Footprints.entriesAt, Footprints.fieldsOf, descriptorSpine] at hm

private theorem listT_cell_spec {G : NormalGraph ι} {t : PositiveNormalization.Tuple (Ty ι)}
    {k nw l : Nat} {W : WorldT (nw + 4)} {h : Heap} {ls : List (Option Nat)}
    (hk : 1 ≤ k) (hkn : k ≤ nw + 4)
    (hlist : listT (tupleFams (meaning G) t) k (trunc k hkn W) (.arr ls))
    (hh : HeapOk (nw + 4) W h)
    (hm : some l ∈ ls) :
    ∃ E ∈ t.required ++ t.optional ++ t.rest.toList, ∃ (c0 : Ctr (nw + 4)) (w : Val),
      lookup W l = some c0 ∧ h[l]? = some w ∧
      meaning G E 0 (trunc 0 (by omega) W) w ∧
      ∀ (u : Val), SlotContract t.readonly (c0 0 (by omega) (trunc 0 (by omega) W) u)
        (meaning G E 0 (trunc 0 (by omega) W) u) := by
  obtain ⟨ls', heq, -, -, -, -, hreq, hopt, hrest, -⟩ := hlist
  cases heq
  obtain ⟨j, hj, hlj⟩ := List.getElem_of_mem hm
  have hlj' : ls[j]? = some (some l) := by rw [List.getElem?_eq_getElem hj, hlj]
  have finish : ∀ (E : Ty ι) (c' : Ctr k), lookup (trunc k hkn W) l = some c' →
      (∀ (i : Nat) (hi : i < k) (W' : WorldT i) (u : Val),
        SlotContract t.readonly (c' i hi W' u) (meaning G E i W' u)) →
      E ∈ t.required ++ t.optional ++ t.rest.toList →
      ∃ E' ∈ t.required ++ t.optional ++ t.rest.toList, ∃ (c0 : Ctr (nw + 4)) (w : Val),
        lookup W l = some c0 ∧ h[l]? = some w ∧
        meaning G E' 0 (trunc 0 (by omega) W) w ∧
        ∀ (u : Val), SlotContract t.readonly (c0 0 (by omega) (trunc 0 (by omega) W) u)
          (meaning G E' 0 (trunc 0 (by omega) W) u) := by
    intro E c' hlk' hag' hEmem
    obtain ⟨c0, hc0, rfl⟩ := lookup_trunc_inv hkn W l c' hlk'
    obtain ⟨w, hw, hwc⟩ := hh.1.2 l c0 hc0
    have hag0 : ∀ u, SlotContract t.readonly (c0 0 (by omega) (trunc 0 (by omega) W) u)
        (meaning G E 0 (trunc 0 (by omega) W) u) := fun u => by
      simpa using hag' 0 (by omega) (trunc 0 (by omega) W) u
    exact ⟨E, hEmem, c0, w, hc0, hw, (hag0 w).1 (hwc 0 (by omega)), hag0⟩
  by_cases h1 : j < t.required.length
  · have hA : t.required[j]? = some t.required[j] := List.getElem?_eq_getElem h1
    obtain ⟨l', c', hl', hlk', hag'⟩ := hreq j (meaning G t.required[j]) (by simp [tupleFams, hA])
    rw [hlj'] at hl'; cases hl'
    exact finish t.required[j] c' hlk' hag' (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem h1)))
  · by_cases h2 : j < t.required.length + t.optional.length
    · have ho : j - t.required.length < t.optional.length := by omega
      have hA : t.optional[j - t.required.length]? = some t.optional[j - t.required.length] :=
        List.getElem?_eq_getElem ho
      have hadd : t.required.length + (j - t.required.length) = j := by omega
      obtain ⟨c', hlk', hag'⟩ := hopt (j - t.required.length) (meaning G t.optional[j - t.required.length]) l
        (by simp [tupleFams, hA]) (by simpa [tupleFams, hadd] using hlj')
      exact finish t.optional[j - t.required.length] c' hlk' hag'
        (List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem ho)))
    · obtain ⟨E', c', hE', hlk', hag'⟩ := hrest j l (by simp [tupleFams]; omega) hlj'
      cases htr : t.rest with
      | none => simp [tupleFams, htr] at hE'
      | some E =>
        simp only [tupleFams, htr, Option.map_some, Option.some.injEq] at hE'; subst hE'
        simpa [htr] using finish E c' hlk' hag' (List.mem_append_right _ (by simp [htr]))

private theorem clauseArrayElemSpecs_cell_spec {G : NormalGraph ι} {c0 : PositiveNormalization.Clause (Ty ι)}
    {es : List (Bool × Ty ι)} {k nw l : Nat} {W : WorldT (nw + 4)} {h : Heap}
    {fs0 : List (PropKey × Nat)} {cd : CallCode} {oid : Nat}
    (hk : 2 ≤ k) (hkn : k ≤ nw + 4)
    (hc : clauseArrayElemSpecs G c0 = some es)
    (hsem0 : clauseSem G c0 k (trunc k hkn W) (.objAt fs0 cd oid))
    (hh : HeapOk (nw + 4) W h)
    (hm : (Footprints.spineCells h (.objAt fs0 cd oid)).contains (some l) = true) :
    ∃ s ∈ es, ∃ (c : Ctr (nw + 4)) (w : Val),
      lookup W l = some c ∧ h[l]? = some w ∧
      meaning G s.2 0 (trunc 0 (by omega) W) w ∧
      ∀ (u : Val), SlotContract s.1 (c 0 (by omega) (trunc 0 (by omega) W) u)
        (meaning G s.2 0 (trunc 0 (by omega) W) u) := by
  cases c0 with
  | refs fs rest vs os ms ks st_keys =>
    cases rest with
    | cons _ _ => simp [clauseArrayElemSpecs] at hc
    | nil =>
      simp only [clauseArrayElemSpecs] at hc
      split at hc
      case h_2 => cases hc
      rename_i S hS
      split at hc
      · cases hc
      · rename_i hne
        simp only [Option.map_eq_some_iff] at hc
        obtain ⟨Ess, hmap, rfl⟩ := hc
        have hplainS : G.plainTy S = true := by
          obtain ⟨cS, hcS⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hne))
          exact plain_of_mem_expand hcS
        have hsem := hsem0.1
        have hsp_ex : ∃ (flds : List (PropKey × Nat)) (l0 : Nat) (c : Ctr k) (oid' : Nat),
            Tm.objAt fs0 cd oid = .objAt flds .absent oid' ∧ flds.lookup arraySpineKey = some l0 ∧
            lookup (trunc k hkn W) l0 = some c ∧
            (∀ (i : Nat) (hi : i < k) (W' : WorldT i) (v : Val), c i hi W' v → meaning G S i W' v) := by
          cases hfs : (Stored.views fs).lookup arraySpineKey with
          | some S' =>
            rw [hfs] at hS; simp only [Option.orElse_some, Option.some.injEq] at hS; subst hS
            obtain ⟨_, hm'⟩ := Stored.mem_views.mp (PositiveRules.mem_of_lookup hfs)
            obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ :=
              recT_at (ReferenceConjunctions.mem_famsOf.mpr ⟨S', hm', rfl⟩) hsem.1.1
            exact ⟨flds, l0, c, oid', hobj, hf, hlc, fun i hi W' v hv => (hag i hi W' v).mp hv⟩
          | none =>
            rw [hfs] at hS; simp only [Option.orElse_none] at hS
            obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ :=
              viewsT_at (ReferenceConjunctions.mem_viewsOf.mpr ⟨S, PositiveRules.mem_of_lookup hS, rfl⟩)
                (by simp [arraySpineKey, lengthKey]) hsem.2.1
            exact ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩
        obtain ⟨flds, l0, c, oid', hobj, hf, hlc, hag⟩ := hsp_ex
        cases hobj
        obtain ⟨c0, hW0, rfl⟩ := lookup_trunc_inv hkn W l0 c hlc
        obtain ⟨v0, hv0, hvc⟩ := hh.1.2 l0 c0 hW0
        have hsp : meaning G S (k - 1) (trunc (k - 1) (by omega) W) v0 :=
          hag (k - 1) (by omega) (trunc (k - 1) (by omega) W) v0 (hvc (k - 1) (by omega))
        obtain ⟨cS, hcS_mem, hcS_sem⟩ := (expand_sem G S hplainS (k - 1) (trunc (k - 1) (by omega) W) v0).mp hsp
        obtain ⟨sp, hsp_mem, hsp_eq⟩ := mapM_option_mem hmap cS hcS_mem
        cases cS with
        | list t restS =>
          rcases t with ⟨req, opt, restE, ro, pr⟩
          simp only [Option.some.injEq] at hsp_eq
          subst hsp_eq
          have hlist := hcS_sem.1.1
          obtain ⟨ls, hls_eq, -⟩ := hlist
          subst hls_eq
          have hsc : Footprints.spineCells h (.objAt fs0 .absent oid) = ls := by
            simp [Footprints.spineCells, Footprints.entriesAt, Footprints.fieldsOf, descriptorSpine, hf, hv0, spineEntries]
          rw [hsc, List.contains_iff_mem] at hm
          obtain ⟨E, hE_mem, ctr, w, hlk, hw, hmE, hsc_u⟩ := listT_cell_spec (by omega) (by omega) hcS_sem.1.1 hh hm
          exact ⟨(ro, E), List.mem_flatten.mpr ⟨_, hsp_mem, List.mem_map.mpr ⟨E, hE_mem, rfl⟩⟩, ctr, w, hlk, hw, hmE, hsc_u⟩
        | _ => simp at hsp_eq
  | _ => simp [clauseArrayElemSpecs] at hc

private theorem arrayElemSpecs_cell_spec {G : NormalGraph ι} {R : Ty ι} {Es : List (Bool × Ty ι)}
    {k nw l : Nat} {W : WorldT (nw + 4)} {h : Heap} {u : Val}
    (hk : 2 ≤ k) (hkn : k ≤ nw + 4)
    (hc : arrayElemSpecs G R = some Es) (hu : meaning G R k (trunc k hkn W) u)
    (hh : HeapOk (nw + 4) W h)
    (hm : (Footprints.spineCells h u).contains (some l) = true) :
    ∃ s ∈ Es, ∃ (c : Ctr (nw + 4)) (w : Val),
      lookup W l = some c ∧ h[l]? = some w ∧
      meaning G s.2 0 (trunc 0 (by omega) W) w ∧
      ∀ (u : Val), SlotContract s.1 (c 0 (by omega) (trunc 0 (by omega) W) u)
        (meaning G s.2 0 (trunc 0 (by omega) W) u) := by
  obtain ⟨fs0, cd, oid, rfl⟩ := spineCells_mem_obj hm
  unfold arrayElemSpecs at hc
  split at hc
  · cases hc
  · rename_i hp
    have hplain : G.plainTy R = true := by cases hR : G.plainTy R <;> simp_all
    simp only [Option.map_eq_some_iff] at hc
    obtain ⟨Ess, hmap, rfl⟩ := hc
    obtain ⟨c0, hc0_mem, hc0_sem⟩ := (expand_sem G R hplain k (trunc k hkn W) _).mp hu
    have hc0_filt : c0 ∈ (expand G R).filter nonPrimitiveClause :=
      List.mem_filter.mpr ⟨hc0_mem, clauseSem_nonPrimitive_of_obj hc0_sem⟩
    obtain ⟨es, hes_mem, hce⟩ := mapM_option_mem hmap c0 hc0_filt
    obtain ⟨s, hs_mem, ctr, w, hlk, hw, hmE, hsc_u⟩ := clauseArrayElemSpecs_cell_spec hk hkn hce hc0_sem hh hm
    exact ⟨s, List.mem_flatten.mpr ⟨es, hes_mem, hs_mem⟩, ctr, w, hlk, hw, hmE, hsc_u⟩

theorem typesPathCellsApart_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {nw : Nat} {W : WorldT (nw + 4)} {h : Heap}
    (he : EnvOk G Γ ρ (nw + 4) W) (hh : HeapOk (nw + 4) W h)
    {x y l : Nat} {p q : List String} {u w : Val}
    (hp : p.length ≤ 2) (hq : q.length ≤ 2)
    (hdis : typesPathCellsApart G Γ x p y q = true)
    (hu : HeapKnowledge.readPath h (ρ x) p = some u)
    (hw : HeapKnowledge.readPath h (ρ y) q = some w)
    (hmu : (Footprints.spineCells h u).contains (some l) = true)
    (hmw : (Footprints.spineCells h w).contains (some l) = true) : False := by
  unfold typesPathCellsApart at hdis
  cases hT : pathTys G Γ x p with
  | none => rw [hT] at hdis; cases hdis
  | some Ts =>
    rw [hT] at hdis
    cases hU : pathTys G Γ y q with
    | none => rw [hU] at hdis; cases hdis
    | some Us =>
      rw [hU] at hdis
      simp only [List.all_eq_true] at hdis
      obtain ⟨A, hA, huA⟩ := pathTys_sound he hh (by omega) hT hu
      obtain ⟨B, hB, hwB⟩ := pathTys_sound he hh (by omega) hU hw
      have hab := hdis A hA B hB
      unfold tyArrayElemDisjoint at hab
      split at hab
      · rename_i Es₁ Es₂ hE₁ hE₂
        simp only [List.all_eq_true] at hab
        obtain ⟨s₁, hs₁_mem, c₁, v₁, hlk₁, hv₁, hm₁, hsc₁⟩ :=
          arrayElemSpecs_cell_spec (by omega) (Nat.sub_le _ _) hE₁ huA hh hmu
        obtain ⟨s₂, hs₂_mem, c₂, v₂, hlk₂, hv₂, hm₂, hsc₂⟩ :=
          arrayElemSpecs_cell_spec (by omega) (Nat.sub_le _ _) hE₂ hwB hh hmw
        rw [hv₁] at hv₂; cases hv₂
        rw [hlk₁] at hlk₂; cases hlk₂
        have hap := hab s₁ hs₁_mem s₂ hs₂_mem
        simp only [elemSpecsApart, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hap
        rcases hap with (hdisj | ⟨hro₁, hex₁⟩) | ⟨hro₂, hex₂⟩
        · exact BranchRefinement.typesDisjoint_sound hdisj hm₁ hm₂
        · obtain ⟨u₀, hu₁, hu₂⟩ := elemWitnessExcluded_sound hex₁ (trunc 0 (by omega) W)
          have hc : c₁ 0 (by omega) (trunc 0 (by omega) W) u₀ := by
            have := hsc₁ u₀; rw [hro₁] at this; exact this.2 rfl hu₁
          exact hu₂ ((hsc₂ u₀).1 hc)
        · obtain ⟨u₀, hu₂, hu₁⟩ := elemWitnessExcluded_sound hex₂ (trunc 0 (by omega) W)
          have hc : c₁ 0 (by omega) (trunc 0 (by omega) W) u₀ := by
            have := hsc₂ u₀; rw [hro₂] at this; exact this.2 rfl hu₂
          exact hu₁ ((hsc₁ u₀).1 hc)
      · cases hab

/-- The path `(x, p)` of an element-cell region (`cells` or `pathCells`). -/
def cellSite : Footprints.Region → Option (Nat × List String)
  | .cells x => some (x, [])
  | .pathCells x p => some (x, p)
  | _ => none

private theorem cellSite_mem {r : Footprints.Region} {x : Nat} {p : List String}
    {ρ : Env} {h : Heap} {l : Nat}
    (hs : cellSite r = some (x, p)) (hm : r.mem ρ h l = true) :
    ∃ u, HeapKnowledge.readPath h (ρ x) p = some u ∧ (Footprints.spineCells h u).contains (some l) = true := by
  cases r with
  | cells y =>
    simp only [cellSite, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨ρ y, rfl, hm⟩
  | pathCells y q =>
    simp only [cellSite, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [Footprints.Region.mem] at hm
    cases hr : HeapKnowledge.readPath h (ρ y) q with
    | none => rw [hr] at hm; cases hm
    | some u => rw [hr] at hm; exact ⟨u, rfl, hm⟩
  | _ => simp [cellSite] at hs

/-- The separation query from type-disjoint array spines at paths of depth at
most 2, bare array element spines against array spines of depth at most 2, and
type-disjoint plain-array element cells at paths of depth at most 2, sound at
any world of budget ≥ 4 (`typeSpineQuery_sound`). -/
@[nospecialize] def typeSpineQuery [DecidableEq ι] (G : NormalGraph ι) (Γ : List (Ty ι)) :
    Footprints.SepQuery :=
  ⟨fun r s =>
    let pair := fun (a b : Nat × List String) =>
      decide (a.2.length ≤ 2) && decide (b.2.length ≤ 2) && typesPathSpinesApart G Γ a.1 a.2 b.1 b.2
    let elemPair := fun (x : Nat) (b : Nat × List String) =>
      decide (b.2.length ≤ 2) && typesElemSpinesApart G Γ x b.1 b.2
    let cellPair := fun (a b : Nat × List String) =>
      decide (a.2.length ≤ 2) && decide (b.2.length ≤ 2) && typesPathCellsApart G Γ a.1 a.2 b.1 b.2
    match Footprints.spineSite r, Footprints.spineSite s with
    | some x, some y => pair x y
    | some x, none => match Footprints.selectedSpineSite s with
      | some y => pair x y
      | none => match s with
        | .elemSpines y [] => elemPair y x
        | _ => false
    | none, some y => match Footprints.selectedSpineSite r with
      | some x => pair x y
      | none => match r with
        | .elemSpines x [] => elemPair x y
        | _ => false
    | none, none => match cellSite r, cellSite s with
      | some a, some b => cellPair a b
      | _, _ => false⟩

theorem typeSpineQuery_sound [DecidableEq ι] {G : NormalGraph ι} {Γ : List (Ty ι)}
    {ρ : Env} {nw : Nat} {W : WorldT (nw + 4)} {h : Heap}
    (he : EnvOk G Γ ρ (nw + 4) W) (hh : HeapOk (nw + 4) W h) (hρ : RootsOk W ρ) :
    (typeSpineQuery G Γ).Sound ρ h := by
  intro r s l _ hd hr hs
  simp only [typeSpineQuery] at hd
  split at hd
  · rename_i x y hx hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
    obtain ⟨u, hu, hul⟩ := Footprints.spineSite_mem hx hr
    obtain ⟨w, hw, hwl⟩ := Footprints.spineSite_mem hy hs
    exact typesPathSpinesApart_sound he hh hρ (by omega) (by omega) hd.2 hu hw hul hwl rfl
  · rename_i x hx _
    split at hd
    · rename_i y hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨u, hu, hul⟩ := Footprints.spineSite_mem hx hr
      have hrole := Footprints.spineSite_role hh hρ hx hr
      obtain ⟨w, hw, hwl⟩ := Footprints.selectedSpineSite_array_mem hh hρ hrole hy hs
      exact typesPathSpinesApart_sound he hh hρ (by omega) (by omega) hd.2 hu hw hul hwl rfl
    · split at hd
      · rename_i y
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        obtain ⟨u, hu, hul⟩ := Footprints.spineSite_mem hx hr
        exact typesElemSpinesApart_sound he hh hρ hd.1 hd.2 hs hu hul
      · cases hd
  · rename_i y _ hy
    split at hd
    · rename_i x hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      have hrole := Footprints.spineSite_role hh hρ hy hs
      obtain ⟨u, hu, hul⟩ := Footprints.selectedSpineSite_array_mem hh hρ hrole hx hr
      obtain ⟨w, hw, hwl⟩ := Footprints.spineSite_mem hy hs
      exact typesPathSpinesApart_sound he hh hρ (by omega) (by omega) hd.2 hu hw hul hwl rfl
    · split at hd
      · rename_i x
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
        obtain ⟨w, hw, hwl⟩ := Footprints.spineSite_mem hy hs
        exact typesElemSpinesApart_sound he hh hρ hd.1 hd.2 hr hw hwl
      · cases hd
  · split at hd
    · rename_i a b ha hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨u, hu, hmu⟩ := cellSite_mem ha hr
      obtain ⟨w, hw, hmw⟩ := cellSite_mem hb hs
      exact typesPathCellsApart_sound he hh hd.1.1 hd.1.2 hd.2 hu hw hmu hmw
    · cases hd

/-- **A stable field's location holds its value at every exit of a run**
(`stable-first`), normal or thrown: the assertion that each first field
`stableFirst` names holds what it held at the start has the empty support
under the step's context (`stableContext`), which every admissible
transition keeps (`stableContext_holds`), so the tolerant frame at `⊤`
keeps it (`TolerantFrames.frame_run_top`). -/
theorem stableFirst_frame_exc {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ n W h t}
    {Ξ T : Fam} {Q : Post} {E : Heap → Prop} (he : EnvOk G Γ ρ n W) (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : SafePostExc Ξ T Q E n W h t) :
    SafePostExc Ξ T (fun h' v => Q h' v ∧ HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h')
      (fun h' => E h' ∧ HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h') n W h t := by
  cases n with
  | zero => exact hs
  | succ n =>
  let s : TolerantFrames.IndexedHeap := ⟨n + 1, W, h, Nat.succ_pos n, hw, hh⟩
  have hrun := TolerantFrames.frame_run_top (s := s) (m := 0) (q := .empty) (α := Unit) (I := fun _ => True)
    (P := fun _ ρ h' => HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h')
    (C := fun _ ρ _ s s' => (stableContext G Γ).Holds ρ s.h s'.h) (S := fun _ => [])
    (fun _ _ => Footprints.SupportDomain.Supports.of_invariant fun _ _ _ _ _ hc hA =>
      fun x g fs cd o l v hf hx hl hv => hc.1 x (.str g) fs cd o l v hf hx hl (hA x g fs cd o l v hf hx hl hv))
    (fun _ _ => rfl) (Footprints.SepQuery.empty_sound _ _)
    (fun _ _ s' ha => stableContext_holds (s := s) he ha)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => hv) (TolerantFrames.WorldReach.refl W) hw hh hs
  exact SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2 () trivial⟩) (fun _ hq => ⟨hq.1, hq.2 () trivial⟩) hrun

/-- `stableFirst_frame_exc` at a normal-only judgment. -/
theorem stableFirst_frame {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ n W h t}
    {T : Fam} {Q : Post} (he : EnvOk G Γ ρ n W) (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : SafePost (excOf G) T Q n W h t) :
    SafePost (excOf G) T (fun h' v => Q h' v ∧ HeapKnowledge.FirstKept (stableFirst G Γ) ρ h h') n W h t :=
  (stableFirst_frame_exc he hw hh (SafePostExc.of_post (R := fun _ => True) (fun _ => trivial) hs)).post

/-- Whether a write of field `fld` of slot `i` keeps a cell fact about
field `g` of slot `s`: a separation fact states the two apart, or `g` is
another key, whatever objects the two slots hold (`write-sibling`: a field
location has one key, the note *Tolerant frames*, (W3)). -/
def writeKeeps (k : Knowledge) (i : Nat) (fld : PropKey) (s : Nat) (g : PropKey) : Bool :=
  let M := Partitions.cls (LinkClasses.closure k.links)
  HeapSeparation.apartBy M k.separation i fld s g || g != fld

/-- A field write preserves a quantified body independent of its index where
its new value satisfies that body too. This also covers an element location
that aliases the written cell; no separation is assumed. -/
def fieldEveryBody (as : List IndexAtom) (chg : Changes) (first : Nat → String → Bool)
    (v : Nat) : BodyClause → Bool
  | .guarded _ _ _ | .either _ _ => false
  | .clause (.either _ _) => false
  | .clause (.atom F) => (F.vars.all fun b => match b with
      | .index | .offset _ | .project _ _ | .parallel _ _ _ _ _ => false
      | _ => true) && bodyKeptBy chg first (.atom F) &&
    match F.mapVars (some ∘ Bound.inst 0 v) with
    | some G => G.vars.all (fun t => termDefined as t && t.keptBy chg first) && entailsKnown as G
    | none => false

def fieldEvery (as : List IndexAtom) (chg : Changes) (first : Nat → String → Bool)
    (v : Nat) (a : IndexAtom) : Bool :=
  match a.fact with
  | .every _ [] start stop body =>
    chg.spine == .keep && start.keptBy chg first && stop.keptBy chg first && body.all (fieldEveryBody as chg first v)
  | _ => false

theorem fieldEvery_holds {as : List IndexAtom} {chg : Changes} {first : Nat → String → Bool}
    {v : Nat} {a : IndexAtom} {ρ : Env} {h : Heap} {l : Nat}
    (he : IndexHolds ε as ρ h) (hc : chg.Holds h (h.set l (ρ v)))
    (hf : FirstKept first ρ h (h.set l (ρ v))) (hlt : l < h.length)
    (ha : a.fact.HoldsAt ε ρ h) (hk : fieldEvery as chg first v a = true) :
    a.fact.HoldsAt ε ρ (h.set l (ρ v)) := by
  unfold fieldEvery at hk
  split at hk
  · rename_i s st0 st1 body hfact
    rw [hfact] at ha ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨hspine, hst0⟩, hst1⟩, hb⟩ := hk
    obtain ⟨w, sto, ls, m0, n, hw, hs, hl, hm0, hn, hall⟩ := ha
    have hl' : (h.set l (ρ v))[sto]?.bind spineEntries = some ls := by
      obtain ⟨u, hu, hue⟩ := Option.bind_eq_some_iff.mp hl
      rw [hc.1 sto u hu (by cases u <;> simp_all [spineEntries, Changes.alters])]; exact hue
    refine ⟨w, sto, ls, m0, n, hw, hs, hl', IndexBound.eval_kept hc hf hst0 hm0, IndexBound.eval_kept hc hf hst1 hn,
      fun j hlo hj B hF => ?_⟩
    have hB := List.all_eq_true.mp hb B hF
    cases B with
    | guarded _ _ _ | either _ _ => cases hB
    | clause F =>
    cases F with
    | either A B => cases hB
    | atom F =>
      simp only [fieldEveryBody, Bool.and_eq_true] at hB
      obtain ⟨⟨hno, hkept⟩, hnew⟩ := hB
      by_cases hloc : ls[j]? = some (some l)
      · split at hnew
        · rename_i G hG
          simp only [Bool.and_eq_true, List.all_eq_true] at hnew
          have hG0 : (IndexFact.linear G).HoldsAt ε ρ h :=
            ⟨fun t ht => termDefined_sound he (hnew.1 t ht).1, entailsKnown_sound he hnew.2⟩
          have hG1 := IndexFact.holdsAt_kept hc hf
            (by simp only [IndexFact.keptBy, Bool.or_eq_true]; exact .inl (List.all_eq_true.mpr fun t ht => (hnew.1 t ht).2)) hG0
          refine (factAt_mapVars hG fun y hy t ht => ?_).mp hG1
          simp only [Function.comp_apply, Option.some.injEq] at ht
          subst ht
          cases y with
          | index => have := List.all_eq_true.mp hno .index hy; contradiction
          | offset d => have := List.all_eq_true.mp hno (.offset d) hy; contradiction
          | project k p => have := List.all_eq_true.mp hno (.project k p) hy; contradiction
          | parallel s p sh k ep => have := List.all_eq_true.mp hno (.parallel s p sh k ep) hy; contradiction
          | elem => simp [Bound.inst, termValue_value, boundValue, elementInt, hloc, hlt]
          | free t => rfl
        · cases hnew
      · refine factAt_monotone (fun y m hky hy => ?_) (fun y m hgy hy => ?_) hkept (hall j hlo hj (.clause (.atom F)) hF)
        · cases y with
          | index => exact hy
          | elem =>
            simp only [boundValue, elementInt] at hy ⊢
            split at hy
            · rename_i l' hl0
              have hne : l ≠ l' := by intro hh; subst hh; exact hloc hl0
              simpa only [List.getElem?_set_ne hne] using hy
            · exact hy
          | project k p =>
            simp only [boundValue] at hy ⊢
            split at hy
            · rename_i l' hl0
              have hne : l ≠ l' := by intro hh; subst hh; exact hloc hl0
              rw [List.getElem?_set_ne hne]
              obtain ⟨u, hu, ht⟩ := Option.bind_eq_some_iff.mp hy
              exact Option.bind_eq_some_iff.mpr ⟨u, hu, termValue_kept hc firstKept_none hky ht⟩
            · cases hy
          | parallel _ _ _ _ _ | offset _ => simp [Bound.keptBy] at hky
          | free t => exact termValue_kept (ε := ε) hc hf hky hy
        · cases y with
          | index | elem | parallel _ _ _ _ _ | offset _ => simp [Bound.grownBy] at hgy
          | project _ _ | free _ => simp [Bound.grownBy, Term.grownBy, hspine] at hgy
  · cases hk

/-! ## A field's contents across a write (`weak-update`)

The tolerant frame theorem for a cell fact `y.f ∈ V`: its support is the
location `y.f`, at the change "into `V`" (the location keeps its value or
comes to hold one of `V`). A write's effect states the locations it changes
(`changed`) and, where it is known, a set `C` holding every value a changed
location may come to hold, a spine's change into a spine aside: a location
holding a spine meets `V` only where every spine does (`IntoContents`). The effect respects the support
where the two are apart (`apart`) or where `C ⊆ V` (`cellKept`); every write
the pass checks states its effect so and keeps its cell facts by
`keptCells_holds`. -/

/-- A change from `h` to `h'` that leaves each old location's value, or
replaces an array spine by an array spine, or changes a location of
`changed` to a value of `C` where `C` is known. -/
def IntoContents (changed : Nat → Prop) (C : Option ValueSets.ValueSet) (h h' : Heap) : Prop :=
  ∀ (l : Nat) (w : Tm), h[l]? = some w → h'[l]? = some w ∨
    (∃ xs ys, w = .arr xs ∧ h'[l]? = some (.arr ys)) ∨
    (changed l ∧ ∃ u, h'[l]? = some u ∧ ∀ R, C = some R → R.mem u = true)

/-- Whether a change into `C` respects a cell fact's support: the fact is
known apart from the change (`apart`), or its contents hold every value of
`C`. -/
def cellKept (apart : HeapFacts.Fact → Bool) (C : Option ValueSets.ValueSet) (f : HeapFacts.Fact) : Bool :=
  apart f || match C with
    | some R => R.le f.contents
    | none => false

/-- The cell facts a change into `C` respects, renamed past the step's
result. -/
def keptCells (apart : HeapFacts.Fact → Bool) (C : Option ValueSets.ValueSet) (cells : HeapFacts.Facts) :
    HeapFacts.Facts :=
  (cells.filter (cellKept apart C)).map fun f => { f with slot := f.slot + 1 }

/-- **Weak update** (the tolerant frame for cell facts): a cell fact whose
support a change respects holds after it. -/
theorem keptCells_holds {apart : HeapFacts.Fact → Bool} {C : Option ValueSets.ValueSet}
    {cells : HeapFacts.Facts} {changed : Nat → Prop} {ρ : Env} {h h' : Heap} {u : Tm}
    (hk : HeapFacts.Holds cells ρ h) (hc : IntoContents changed C h h')
    (hapart : ∀ f ∈ cells, apart f = true → ∀ flds c oid l, ρ f.slot = .objAt flds c oid →
      flds.lookup f.field = some l → ¬ changed l) :
    HeapFacts.Holds (keptCells apart C cells) (push u ρ) h' := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hfm, hkept⟩ := List.mem_filter.mp hf
  obtain ⟨flds, c, oid, w, hρ, hr, hm⟩ := hk f hfm
  suffices hv : ∃ v, ReadGave flds f.field h' v ∧ f.contents.mem v = true by
    obtain ⟨v, hrv, hmv⟩ := hv
    exact ⟨flds, c, oid, v, by simpa [push] using hρ, hrv, hmv⟩
  unfold ReadGave at hr
  cases hl : flds.lookup f.field with
  | none =>
    rw [hl] at hr
    exact ⟨w, by unfold ReadGave; rw [hl]; exact hr, hm⟩
  | some l =>
    rw [hl] at hr
    rcases hc l w hr with hw | ⟨xs, ys, rfl, hys⟩ | ⟨hch, u', hu', hR⟩
    · exact ⟨w, by unfold ReadGave; rw [hl]; exact hw, hm⟩
    · exact ⟨.arr ys, by unfold ReadGave; rw [hl]; exact hys, by simpa [ValueSets.ValueSet.mem] using hm⟩
    · unfold cellKept at hkept
      rcases Bool.or_eq_true_iff.mp hkept with ha | hle
      · exact absurd hch (hapart f hfm ha flds c oid l hρ hl)
      · cases hC : C with
        | none => rw [hC] at hle; cases hle
        | some R =>
          rw [hC] at hle
          exact ⟨u', by unfold ReadGave; rw [hl]; exact hu', ValueSets.ValueSet.le_sound hle (hR R hC)⟩

/-- **A field write's frame** (the note *Tolerant frames*, Frame): the
location of the key `fld` of slot `i`'s object, at any change. -/
def writeFrame (i : Nat) (fld : PropKey) : Footprints.Footprint := [(.field i fld, .any)]

/-- **A field write is within its frame**: it changes the written location
alone and keeps the heap's length. -/
theorem writeFrame_post {ρ : Env} {h : Heap} {i : Nat} {fld : PropKey} {flds : List (PropKey × Nat)}
    {c : CallCode} {oid l : Nat} (b : Val) (hl : ρ i = .objAt flds c oid) (hfd : flds.lookup fld = some l) :
    Footprints.Post (writeFrame i fld) ρ h (h.set l b) := by
  refine ⟨by simp, fun l0 v hv => ?_⟩
  by_cases h0 : l0 = l
  · subst h0
    refine ⟨b, ?_, .inr ⟨_, List.mem_singleton_self _, ?_, trivial⟩⟩
    · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hv).1]
    · simp [Footprints.Region.mem, hl, Footprints.fieldsOf, hfd]
  · exact ⟨v, by rw [List.getElem?_set_ne (Ne.symm h0)]; exact hv, .inl rfl⟩

/-- Whether a write keeps an index atom by its frame alone: the change rule
of `keptIndicesWith` does not keep it, and the write's frame respects a
support of its fact under the knowledge's query (`IndexFact.keeps`, the
note's Frame). -/
def frameKept (k : Knowledge) (i : Nat) (fld : PropKey) (chg : Changes) (first stable : Nat → String → Bool)
    (a : IndexAtom) : Bool :=
  !(a.fact.keptWith chg first || a.fact.everyKept chg first) &&
    a.fact.keeps (Footprints.knowledgeQuery k) (.ofFirst stable) (writeFrame i fld)

/-- A write keeps the cell observations it respects (`keptCells`: about
locations known distinct from the written one, or whose contents hold every
value `R` admits for the written one, `weak-update`), establishes its new
contents where the
written value is a known primitive (`R`), states that reading the field from
the receiver gives the written slot's value (a read link, `write-link`), and
retains immutable values already read into slots. An index atom is kept
where `chg` keeps it, its first locations kept by separation or
`write-sibling`, or stable (`stable`, `stable-first`), or where the write's
frame respects its support (`frameKept`). -/
def writeOutput (k : Knowledge) (i v : Nat) (fld : PropKey) (R : Option ValueSets.ValueSet)
    (chg : Changes) (stable : Nat → String → Bool) : Knowledge :=
  HeapKnowledge.withReadAtoms ⟨(R.map fun R => (HeapLinks.aliases k.links i).map (fun j => (⟨j+1,R,fld⟩ : Fact))).getD [] ++
      keptCells (fun f => writeKeeps k i fld f.slot f.field) R k.cells,
    ⟨0,{ nul := true },valueField⟩ :: HeapFacts.shift k.values,
    ⟨i+1, v+1, false, fld, false⟩ ::
      HeapLinks.pull (k.links.filter fun g => g.alias || writeKeeps k i fld g.cell g.field) (fun i => [i+1]),
    HeapSeparation.shift k.separation, [],
    HeapKnowledge.shiftIndices
      (HeapKnowledge.keptIndicesWith chg (fun s g => writeKeeps k i fld s (.str g) || stable s g)
          k.indices ++
        k.indices.filter (frameKept k i fld chg (fun s g => writeKeeps k i fld s (.str g) || stable s g) stable) ++
        k.indices.filter (fieldEvery k.indices chg (fun s g => writeKeeps k i fld s (.str g))
          (pick (HeapLinks.aliases k.links) (intSlot k.indices) v)))⟩

/-- **A kept location differs from the written one**: a separation fact
states it, or `write-sibling`: the two are slots under different keys, so
locations of different keys (`Footprints.slotRole_key`). -/
theorem writeKeeps_ne {k : Knowledge} {i : Nat} {fld g : PropKey}
    {s : Nat} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} {flds flds0 : List (PropKey × Nat)} {c c0 : CallCode}
    {oid oid0 l l0 : Nat} (hk : HeapKnowledge.Holds k ε ρ h) (hρ : RootsOk W ρ)
    (hw : writeKeeps k i fld s g = true)
    (hl : ρ i = .objAt flds c oid) (hfd : flds.lookup fld = some l)
    (hs0 : ρ s = .objAt flds0 c0 oid0) (hfd0 : flds0.lookup g = some l0) : l ≠ l0 := by
  have hM : ∀ x, ∀ y ∈ Partitions.cls (LinkClasses.closure k.links) x, ρ y = ρ x :=
    fun _ _ hy => (LinkClasses.gen_sound hk.2.2.1 (LinkClasses.mem_cls_closure.mp hy)).symm
  unfold writeKeeps at hw
  rcases Bool.or_eq_true_iff.mp hw with ha | hgf
  · exact HeapSeparation.apartBy_sound hM ha hk.2.2.2.1 hl hfd hs0 hfd0
  · intro heq
    subst heq
    have h1 := Footprints.slotRole_of_refs (hρ i) (k := fld) (by rw [hl]; exact hfd)
    have h2 := Footprints.slotRole_of_refs (hρ s) (k := g) (by rw [hs0]; exact hfd0)
    have hgf' : g ≠ fld := by simpa using hgf
    rcases hr : roleAt W l with _ | role
    · rw [hr] at h1; cases h1
    · rw [hr] at h1 h2
      cases role with
      | mk b o =>
        cases b with
        | field key => simp only [SlotRole] at h1 h2; exact hgf' (h2.1.trans h1.1.symm)
        | cell key => simp only [SlotRole] at h1 h2; exact hgf' (h2.1.trans h1.1.symm)
        | spine f => cases f <;> simp only [SlotRole] at h1 h2 <;> first | exact hgf' (h2.trans h1.symm) | exact h1.elim
        | _ => simp [SlotRole] at h1

theorem write_inv {f h a b h' t} (ha : isVal a = true) (hb : isVal b = true)
    (hs : Step h (.writeAt f a b) h' t) :
    ∃ flds c oid l, a = .objAt flds c oid ∧ flds.lookup f = some l ∧ l < h.length ∧
      h' = h.set l b ∧ t = .nul := by
  cases hs with
  | writeC1 hs => exact False.elim (value_no_step ha hs)
  | writeC2 _ hs => exact False.elim (value_no_step hb hs)
  | writeField _ hf hl => exact ⟨_,_,_,_,rfl,hf,hl,rfl,rfl⟩

/-- The ordinary typing proof guarantees a writable location. An old observation
is unnecessary: the postcondition depends only on the value being written. -/
theorem write_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k i j fld R A ρ n W h}
    (ht : HasTyUsing G images Γ (.writeAt fld (.var i) (.var j)) A) (hi : i < Γ.length) (hj : j < Γ.length)
    (hr : valuesAt G Γ k j = R)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (.writeAt fld (ρ i) (ρ j))) (hρ : RootsOk W ρ) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (writeOutput k i j fld R
        (fieldChanges G (expand G (Γ.getD i [])) fld) (stableFirst G Γ)) ε (push v ρ) h')
      n W h (.writeAt fld (ρ i) (ρ j)) := by
  have hvv : isVal (ρ j) = true :=
    (meaning_value (he.2 j Γ[j] (List.getElem?_eq_some_iff.mpr ⟨hj,rfl⟩))).1
  have hiv := (meaning_value (he.2 i Γ[i] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))).1
  have hs : Safe (excOf G) (meaning G A) n W h (.writeAt fld (ρ i) (ρ j)) := by
    simpa [instantiate] using ht.sound n W h ρ he hw hh (by simpa [instantiate] using href)
  cases n with
  | zero => exact href
  | succ n =>
    have step := hs.2
    rcases step with (⟨hbad,_⟩ | ⟨_,hr,_⟩) | ⟨U,h',t',hx,hu,step,hh',hs'⟩
    · contradiction
    · cases hr with
      | writeC1 hr => rw [raises_not_val hr] at hiv; contradiction
      | writeC2 _ hr => rw [raises_not_val hr] at hvv; contradiction
    · obtain ⟨flds,c,oid,l,hl,hfd,hlt,rfl,rfl⟩ := write_inv hiv hvv step
      -- At budget one the step ends the observed run: no heap is observed after it.
      cases n with
      | zero => exact ⟨href, .inr ⟨U, _, _, hx, hu, step, hh', hs'⟩⟩
      | succ m =>
      rw [hl] at hs ⊢
      apply one_step rfl rfl (.writeField hvv hfd hlt) _ hs
      have hindex : HeapKnowledge.IndexHolds ε (HeapKnowledge.shiftIndices (HeapKnowledge.keptIndicesWith
          (fieldChanges G (expand G (Γ.getD i [])) fld)
          (fun s g => writeKeeps k i fld s (.str g) ||
            stableFirst G Γ s g)
          k.indices ++
          k.indices.filter (frameKept k i fld (fieldChanges G (expand G (Γ.getD i [])) fld)
            (fun s g => writeKeeps k i fld s (.str g) || stableFirst G Γ s g) (stableFirst G Γ)) ++
          k.indices.filter (fieldEvery k.indices (fieldChanges G (expand G (Γ.getD i [])) fld)
            (fun s g => writeKeeps k i fld s (.str g))
            (pick (HeapLinks.aliases k.links) (intSlot k.indices) j))))
          (push .nul ρ) (h.set l (ρ j)) := by
        obtain ⟨u, hu⟩ : ∃ u, h[l]? = some u := ⟨h[l], List.getElem?_eq_getElem hlt⟩
        have hRef : meaning G (Γ.getD i []) (m + 1 + 1) W (ρ i) :=
          he.2 i (Γ.getD i []) (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
        have hc := set_changes (b := ρ j) hu (fieldChanges_alters hRef hh hl hfd hu) (fieldChanges_spine _ _ _)
        have hf : FirstKept (fun s g => writeKeeps k i fld s (.str g))
            ρ h (h.set l (ρ j)) := by
          intro s g fs cd o l0 v hfirst hs0 hl0 hv
          rw [List.getElem?_set_ne (writeKeeps_ne hk hρ hfirst hl hfd hs0 hl0)]
          exact hv
        have hstable : FirstKept (stableFirst G Γ) ρ h (h.set l (ρ j)) := by
            intro s g fs cd o l0 w hsf hs0 hl0 hw0
            unfold stableFirst at hsf
            split at hsf
            · rename_i A hA
              obtain hv0 | hv0 | ⟨flds0, oid0, hv0, hst⟩ := stableFieldPresent_at hsf (he.2 s A hA)
              · rw [hs0] at hv0; cases hv0
              · rw [hs0] at hv0; cases hv0
              rw [hs0] at hv0; cases hv0
              obtain ⟨c0, u0, hlk, hcs⟩ := hst.present hl0
              have h0 := hh.stable_value (Nat.zero_lt_succ (m + 1)) hlk hcs
              rw [hw0] at h0; cases h0
              exact hh'.stable_value (Nat.zero_lt_succ m)
                (WExt_lookup hx (lookup_trunc (Nat.le_succ (m + 1)) W l0 c0 hlk)) (hcs.restrict (Nat.le_succ (m + 1)))
            · cases hsf
        refine HeapKnowledge.shiftIndices_holds fun a ha hcond => ?_
        rcases List.mem_append.mp ha with ha | ha
        rcases List.mem_append.mp ha with ha | ha
        · exact HeapKnowledge.keptIndicesWith_holds hk.2.2.2.2.2 hc (HeapKnowledge.firstKept_or hf hstable)
            a ha hcond
        · obtain ⟨ha, hkeep⟩ := List.mem_filter.mp ha
          simp only [frameKept, Bool.and_eq_true] at hkeep
          exact Footprints.IndexFact.keeps_sound hkeep.2 (Footprints.knowledgeQuery_sound hk hh hρ)
            (writeFrame_post (ρ j) hl hfd) (Footprints.ReadContext.ofFirst_holds hstable)
            (hk.2.2.2.2.2 a ha hcond)
        · obtain ⟨ha, hkeep⟩ := List.mem_filter.mp ha
          have hv := pick_eq (fun a b hab => HeapLinks.aliases_eq hk.2.2.1 hab) (p := intSlot k.indices) j
          have hout := fieldEvery_holds hk.2.2.2.2.2 (by simpa only [hv] using hc)
            (by simpa only [hv] using hf) hlt (hk.2.2.2.2.2 a ha hcond) hkeep
          simpa only [hv] using hout
      -- A link kept by the write reads a location other than the written one.
      have hkept : HeapLinks.Holds (k.links.filter fun g => g.alias || writeKeeps k i fld g.cell g.field)
          ρ (h.set l (ρ j)) := by
        intro g hg
        obtain ⟨hg, hkg⟩ := List.mem_filter.mp hg
        have hold := hk.2.2.1 g hg
        by_cases ha : g.alias = true
        · simpa [ha] using hold
        · have hw : writeKeeps k i fld g.cell g.field = true := by simpa [ha] using hkg
          simp only [ha, ite_false, Bool.false_eq_true] at hold ⊢
          split at hold
          · rename_i hop
            simp only [hop, ite_true]
            obtain ⟨flds0, c0, oid0, hs0, hr⟩ := hold
            refine ⟨flds0, c0, oid0, hs0, ?_⟩
            unfold ReadGave at hr ⊢
            split at hr
            · rename_i l0 hfd0
              rw [List.getElem?_set_ne (writeKeeps_ne hk hρ hw hl hfd hs0 hfd0)]
              exact hr
            · exact hr
          · rename_i hop
            simp only [hop, ite_false, Bool.false_eq_true]
            obtain ⟨flds0, c0, oid0, l0, hs0, hfd0, hr⟩ := hold
            exact ⟨flds0, c0, oid0, l0, hs0, hfd0,
              by rw [List.getElem?_set_ne (writeKeeps_ne hk hρ hw hl hfd hs0 hfd0)]; exact hr⟩
      have hlinks : HeapLinks.Holds (⟨i+1, j+1, false, fld, false⟩ ::
          HeapLinks.pull (k.links.filter fun g => g.alias || writeKeeps k i fld g.cell g.field) (fun i => [i+1]))
          (push .nul ρ) (h.set l (ρ j)) := by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨flds, c, oid, l, by simpa [push] using hl, hfd, by simp [push, hlt]⟩
        · exact HeapLinks.pull_holds hkept (fun a b hb => by simp at hb; subst hb; rfl) g hg
      apply HeapKnowledge.withReadAtoms_holds
      refine ⟨?_,?_,hlinks,
        (HeapKnowledge.shift_holds (v := .nul) hk).2.2.2.1, HeapKnowledge.elemsHolds_nil _ _, hindex⟩
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · cases hR : R with
          | none => simp [hR] at hf
          | some R' =>
            rw [hR] at hf
            have hv := valuesAt_sound (hR ▸ hr) he hk
            obtain ⟨slot,hs,rfl⟩ := List.mem_map.mp (by simpa using hf)
            have heq := HeapLinks.aliases_eq hk.2.2.1 hs
            exact ⟨flds,c,oid,ρ j,heq.trans hl,ReadGave.present hfd (write_new hlt),hv⟩
        · refine keptCells_holds (changed := (· = l)) hk.1 (fun l0 w hw => ?_)
            (fun g _ hg flds0 c0 oid0 l0 hs0 hfd0 hl0 => writeKeeps_ne hk hρ hg hl hfd hs0 hfd0 hl0.symm) f hf
          by_cases hl0 : l0 = l
          · subst hl0
            exact .inr (.inr ⟨rfl, ρ j, write_new hlt, fun R' hR' => valuesAt_sound (hR' ▸ hr) he hk⟩)
          · exact .inl (by rw [List.getElem?_set_ne (Ne.symm hl0)]; exact hw)
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · rfl
        · exact (HeapKnowledge.shift_holds (v := .nul) hk).2.1 f hf

export Purity (pureTerm pure_step)

theorem pure_instantiate {G : NormalGraph ι} {Γ t ρ n W} {d : Nat}
    (hp : pureTerm t = true) (hc : checkScope (Γ.length + d) t = true)
    (he : EnvOk G Γ ρ n W) : pureTerm (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d <;>
    simp_all [pureTerm,isVal,instantiate,checkScope,Nat.add_assoc]
  case var i =>
    split
    · rfl
    · have hi : i - d < Γ.length := by omega
      have hv := (meaning_value (he.2 (i-d) Γ[i-d] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))).1
      cases h : ρ (i-d) <;> simp_all [pureTerm,isVal]

/-- Any heap predicate that survives heap extension can be framed across a
checked pure computation. -/
theorem pure_frame {T Q} : ∀ {n W h t}, Safe Ξ T n W h t → pureTerm t = true →
    (∀ h', h.IsPrefix h' → ∀ v, Q h' v) → SafePost Ξ T Q n W h t := by
  intro n; induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro W h t hs hp hq
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv,ht⟩ | hr) | ⟨U,h',t',hx,hu,step,hh,hs⟩
    · exact Or.inl (Or.inl ⟨hv,ht,hq h (List.prefix_refl h) t⟩)
    · exact Or.inl (Or.inr hr)
    · obtain ⟨hpre,hp'⟩ := pure_step step hp
      exact Or.inr ⟨U,_,t',hx,hu,step,hh,ih hs hp' fun h'' hh'' v => hq h'' (hpre.trans hh'') v⟩

/-- A variable copy records the observation justified by its current facts
or its value type, retaining the copy's equality and read links. -/
def copyValue (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) (i : Nat) : Knowledge :=
  match valuesAt G Γ k i with
  | some R => withResult (copy k i) R
  | none => copy k i

theorem copyValue_holds {G : NormalGraph ι} {Γ k i ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) :
    HeapKnowledge.Holds (copyValue G Γ k i) ε (push (ρ i) ρ) h := by
  unfold copyValue
  split
  · rename_i R hr
    exact result_holds (copy_holds hk) (valuesAt_sound hr he hk)
  · exact copy_holds hk

def pureOutput (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Tm → Knowledge
  | .var i => copyValue G Γ k i
  | .nul => withResult (HeapKnowledge.shift k) { nul := true }
  | .undef => withResult (HeapKnowledge.shift k) { undef := true }
  | .tru => withResult (HeapKnowledge.shift k) { tru := true }
  | .fls => withResult (HeapKnowledge.shift k) { fls := true }
  | _ => HeapKnowledge.shift k

theorem pure_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k t A ρ n W h}
    (ht : HasTyUsing G images Γ t A) (hp : pureTerm t = true)
    (hc : checkScope Γ.length t = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (instantiate 0 ρ t)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (pureOutput G Γ k t) ε (push v ρ) h')
      n W h (instantiate 0 ρ t) := by
  have hs := ht.sound n W h ρ he hw hh href
  have hpClosed := pure_instantiate (d := 0) hp hc he
  cases t <;> simp only [pureTerm,isVal] at hp
  case var i =>
    have hi : i < Γ.length := by simpa [checkScope] using hc
    have hv := meaning_value (he.2 i Γ[i] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))
    simpa [instantiate,pureOutput] using
      refine_value hv.1 (copyValue_holds he hk) (show Safe (excOf G) (meaning G A) n W h (ρ i) by simpa [instantiate] using hs)
  all_goals first
    | exact pure_frame hs hpClosed (fun _ hpre _ => HeapKnowledge.shift_holds
        (Footprints.knowledge_frame_empty hk (Footprints.Closed.holds_empty.mpr hpre)))
    | exact refine_value rfl (result_holds (HeapKnowledge.shift_holds hk) rfl) hs
    | exact refine_value rfl (HeapKnowledge.shift_holds hk) hs

export Purity (readTerm read_step read_value)

/-- A heap that meets an admissible world, above level zero, holds values:
every location has a contract, and a contract admits only values. -/
theorem heap_values {n W h} (hw : WorldAdm W) (hh : HeapOk (n+1) W h) :
    ∀ (l : Nat) (v : Tm), h[l]? = some v → isVal v = true := by
  intro l v hl
  have hlt : l < (toList W).length := by
    have := (List.getElem?_eq_some_iff.mp hl).1; rw [← hh.1.1]; exact this
  obtain ⟨c, hc⟩ : ∃ c, lookup W l = some c :=
    ⟨_, by simp only [lookup]; exact List.getElem?_eq_getElem hlt⟩
  obtain ⟨u, hu, hmem⟩ := hh.1.2 l c hc
  rw [hl] at hu; cases hu
  exact (hw l c hc).2 0 (by omega) _ v (hmem 0 (by omega))

theorem read_instantiate {G : NormalGraph ι} {Γ t ρ n W} {d : Nat}
    (hp : readTerm t = true) (hc : checkScope (Γ.length + d) t = true)
    (he : EnvOk G Γ ρ n W) : readTerm (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d <;>
    simp_all [readTerm,isVal,instantiate,checkScope]
  case var i =>
    split
    · rfl
    · have hi : i - d < Γ.length := by omega
      have hv := (meaning_value (he.2 (i-d) Γ[i-d] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))).1
      exact read_value hv

/-- Substituting the environment's values for the free slots keeps an
inspection: a slot becomes the value it holds. -/
theorem inspect_instantiate {G : NormalGraph ι} {Γ t ρ n W} {d : Nat}
    (hp : Purity.inspectTerm t = true) (hc : checkScope (Γ.length + d) t = true)
    (he : EnvOk G Γ ρ n W) : Purity.inspectTerm (instantiate d ρ t) = true := by
  induction t using Tm.induct generalizing d
  case var i =>
    simp only [instantiate]
    split
    · simp [Purity.inspectTerm]
    · have hi : i - d < Γ.length := by simp [checkScope] at hc; omega
      exact Purity.inspect_value
        (meaning_value (he.2 (i-d) Γ[i-d] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))).1
  all_goals
    simp only [Purity.inspect_makeAt_iff, Purity.inspect_arrLit_iff, Purity.inspectTerm,
      Purity.inspectTermList_eq_all, instantiate, instantiateArgs_eq_map, List.all_eq_true,
      List.mem_map, Bool.and_eq_true, checkScope, checkScopes_iff] at hp hc ⊢
  all_goals first
    | (simp [isVal] at hp ⊢; done)
    | (simp_all [Nat.add_assoc]; done)

/-- **Inspections keep the heap.** A read changes no location and an
allocation appends fresh ones, so the heap an inspection ends with extends the
one it starts from, and a predicate of every extension holds where it ends. -/
theorem inspect_frame {T Q} : ∀ {n W h t}, Safe Ξ T n W h t → Purity.inspectTerm t = true →
    WorldAdm W → HeapOk n W h → (∀ h' v, h.IsPrefix h' → Q h' v) → SafePost Ξ T Q n W h t := by
  intro n; induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro W h t hs hp hw hh hq
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv,ht⟩ | hr) | ⟨U,h',t',hx,hu,step,hh',hs⟩
    · exact Or.inl (Or.inl ⟨hv,ht,hq h t (List.prefix_refl h)⟩)
    · exact Or.inl (Or.inr hr)
    · obtain ⟨hpre, hp'⟩ := Purity.inspect_step step hp (heap_values hw hh)
      exact Or.inr ⟨U,h',t',hx,hu,step,hh',ih hs hp' hu hh' (fun h'' v he => hq h'' v (hpre.trans he))⟩

/-- **Every heap fact survives a step whose effect is empty**: the tolerant
frame at the support `all` (`Footprints.knowledge_frame_empty`). -/
theorem knowledge_extend {k : Knowledge} {ρ h h'} (hk : HeapKnowledge.Holds k ε ρ h)
    (hpre : h.IsPrefix h') : HeapKnowledge.Holds k ε ρ h' :=
  Footprints.knowledge_frame_empty hk (Footprints.Closed.holds_empty.mpr hpre)

theorem reading_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {Γ k t A ρ n W h}
    (ht : HasTyUsing G images Γ t A) (hp : Purity.inspectTerm t = true)
    (hc : checkScope Γ.length t = true)
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (instantiate 0 ρ t)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (HeapKnowledge.shift k) ε (push v ρ) h')
      n W h (instantiate 0 ρ t) :=
  inspect_frame (ht.sound n W h ρ he hw hh href) (inspect_instantiate (d := 0) hp (by simpa using hc) he) hw hh
    (fun _ _ hpre => knowledge_extend (HeapKnowledge.shift_holds hk) hpre)

/-- Creating graph code allocates a fresh bag without running its code or
invalidating knowledge about existing cells: its captures are slots, already
values. -/
theorem graphCreation_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    {Γ k arity E K start caps kind rest A ρ n W h}
    (ht : HasTyUsing G images Γ (.makeFn (.graph arity E K start caps kind rest comp) .nul) A) (he : EnvOk G Γ ρ n W)
    (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ (.makeFn (.graph arity E K start caps kind rest comp) .nul))) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (HeapKnowledge.shift k) ε (push v ρ) h')
      n W h (instantiate 0 ρ (.makeFn (.graph arity E K start caps kind rest comp) .nul)) := by
  have hs := ht.sound n W h ρ he hw hh href
  cases n with
  | zero => exact hs
  | succ n =>
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, _⟩ | ⟨_,hr,_⟩) | ⟨U,h',t',hx,hu,step,hh',hs'⟩
    · simp [instantiate,isVal] at hv
    · simp only [instantiate, instantiateArgs_eq_map, List.map] at hr
      cases hr with | makeArg hg _ hr => obtain ⟨rfl, rfl⟩ := singleton_get hg; cases hr
    · simp only [instantiate, instantiateArgs_eq_map, List.map] at step hs' ⊢
      obtain ⟨rfl,rfl⟩ := makeFn_step_inv rfl step
      exact Or.inr ⟨U,_,_,hx,hu,step,hh',
        refine_value rfl (HeapKnowledge.shift_holds (knowledge_extend hk
          ⟨_, (List.append_assoc h [_] [_]).symm⟩)) hs'⟩

/-- The field an operation names, read off the term rather than supplied by the
producer, so evidence cannot claim a fact about a field the program never
touched. -/
def readSlot : Tm → Option (PropKey × Nat)
  | .readAt f (.var i) => some (f, i)
  | _ => none

def writeSlots : Tm → Option (PropKey × Nat × Nat)
  | .writeAt f (.var i) (.var v) => some (f, i, v)
  | _ => none

theorem readSlot_eq {t f i} (h : readSlot t = some (f, i)) : t = .readAt f (.var i) := by
  unfold readSlot at h
  split at h <;> simp_all

/-- A merge of two slots, which allocates the object it copies into, or an
allocation at one slot's key holding the other's value. -/
def mergeSlots : Tm → Option (List PropKey × Nat × Nat)
  | .merge d (.var a) (.var b) => some (d, a, b)
  | .makeKey (.var a) (.var b) => some ([], a, b)
  | _ => none

theorem mergeSlots_eq {t d a b} (h : mergeSlots t = some (d, a, b)) :
    t = .merge d (.var a) (.var b) ∨ t = .makeKey (.var a) (.var b) := by
  unfold mergeSlots at h
  split at h <;> simp_all

/-- A spine allocated from value slots: its elements' fresh locations lie past
the heap's end, so what was known of the heap stays known. -/
def spineSlots : Tm → Option (List Nat)
  | .arrLit inits => ProgramCertificates.varSlots inits
  | _ => none

theorem spineSlots_eq {t slots} (h : spineSlots t = some slots) :
    t = .arrLit (slots.map .var) := by
  unfold spineSlots at h
  split at h
  · rw [ProgramCertificates.varSlots_eq h]
  · simp at h

/-- A spine of values takes one fresh location per element, past the heap's
end: every fact about the old heap, and every link, still holds. -/
theorem spine_alloc_sound [DecidableEq ι] {G : NormalGraph ι} {k A ρ n W h}
    {vs : List Tm} (hvals : ∀ v ∈ vs, isVal v = true)
    (hk : HeapKnowledge.Holds k ε ρ h)
    (hs : Safe (excOf G) (meaning G A) n W h (.arrLit vs)) :
    SafePost (excOf G) (meaning G A)
      (fun h' v => HeapKnowledge.Holds (HeapKnowledge.shift k) ε (push v ρ) h')
      n W h (.arrLit vs) := by
  by_cases hmax : vs.length ≤ maxArrayLength
  · exact one_step rfl rfl (.arrAlloc hvals hmax)
      (HeapKnowledge.shift_holds (knowledge_extend hk (List.prefix_append h _))) hs
  · exact one_step_throw rfl rfl (.arrAllocThrow hvals (by omega)) hs

theorem writeSlots_eq {t f i v} (h : writeSlots t = some (f, i, v)) :
    t = .writeAt f (.var i) (.var v) := by
  unfold writeSlots at h
  split at h <;> simp_all

/-- An expression's derivation checked, or, where `tree` is false, taken as
given: search selects a step for a derivation it built itself, which the
final check validates. -/
@[nospecialize] def treeChecked [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) (tree : Bool) :
    ProgramCertificates.CheckResult ι Unit :=
  if tree then checkTreeResult G images e codes sums else pure ()

@[simp] theorem treeChecked_true [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    treeChecked G images e codes sums true = checkTreeResult G images e codes sums := rfl

/-- A typed expression establishes an output only when its metadata checks pass. -/
@[nospecialize] def checkedOutput [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (metadata : Bool) (out : Knowledge)
    (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := []) (tree : Bool := true) :
    ProgramCertificates.CheckResult ι Knowledge :=
  (CheckResult.ofBool metadata).bind fun _ => (treeChecked G images e codes sums tree).map fun _ => out

theorem checkedOutput_value [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G)
    (e : ProgramCertificates.Evidence ι) (metadata : Bool) (out : Knowledge) (codes : CodeEntry ι → Bool)
    (sums : List (ReadSummary ι)) :
    (checkedOutput G images e metadata out codes sums).value =
      if metadata && checkTreeUsing G images e codes sums then some out else none := by
  rw [checkedOutput, treeChecked_true, CheckResult.value_bind_const, CheckResult.accepted_ofBool,
    CheckResult.value_map_const]
  cases metadata <;> simp [checkTreeUsing]

/-- The successful result is the guaranteed postcondition in the result-pushed
frame. Subtype comparisons retain unfinished work through the step validation. -/
@[nospecialize] def checkStepResult [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (j : Sequent ι)
    (k : Knowledge) (step : StepEvidence ι)
    (codes : CodeEntry ι → Bool := fun _ => false) (sums : List (ReadSummary ι) := []) (tree : Bool := true) :
    ProgramCertificates.CheckResult ι Knowledge :=
  match step with
  | .ordinary e =>
    checkedOutput G images e (decide (claim e = j ∧ checkScope j.context.length j.term = true))
      (ordinaryOutput k) codes sums tree
  | .pure e =>
    checkedOutput G images e (decide (claim e = j ∧ checkScope j.context.length j.term = true ∧
      pureTerm j.term = true)) (pureOutput G j.context k j.term) codes sums tree
  | .reading e =>
    checkedOutput G images e (decide (claim e = j ∧ checkScope j.context.length j.term = true ∧
      Purity.inspectTerm j.term = true)) (HeapKnowledge.shift k) codes sums tree
  | .created e =>
    (CheckResult.ofBool (decide (claim e = j ∧ checkScope j.context.length j.term = true))).bind fun _ =>
    (treeChecked G images e codes sums tree).bind fun _ =>
      CheckResult.fromOption (match j.term with
        | .makeFn (.graph _ _ _ _ _ _ _ _) .nul => some (HeapKnowledge.shift k)
        | _ => none)
  | .typedRead i e =>
    match readSlot j.term with
    | some (fld, i') =>
      (checkedOutput G images e (decide (claim e = j ∧ i' = i ∧
        (j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))) (readFrame k i fld) codes sums tree).orElse fun _ =>
        checkedOutput G images e (decide (claim e = j ∧ i' = i ∧
          (j.context[i]?).any (fun Ref => optionalOperand (expand G Ref) fld))) (readFrame k i fld true) (fun _ => false) sums tree
    | none => failure
  | .observedRead i R =>
    CheckResult.fromOption (match readSlot j.term with
      | some (fld, i') =>
        if i' = i ∧ i < j.context.length ∧
          (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.le R) ∧ includes G j.type R = true
        then some (readOutput k i fld R (!(j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))) else none
      | none => none)
  | .slicedRead tag q i e p =>
    match readSlot j.term with
    | some (fld, i') =>
      (CheckResult.ofBool (decide ((claim e).context = j.context ∧ (claim e).term = j.term ∧ i' = i ∧
        (j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld || optionalOperand (expand G Ref) fld) ∧
        (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.answers tag q)))).bind fun _ =>
      (treeChecked G images e codes sums tree).bind fun _ =>
      (BranchRefinement.checkObservedSubResult G images (claim e).type j.type (.tag tag q) p).map
        fun _ => readFrame k i fld (!(j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))
    | none => failure
  | .knownValue i R =>
    CheckResult.fromOption (if j.term = .var i ∧ i < j.context.length ∧
      valuesAt G j.context k i = some R ∧ includes G j.type R = true
      then some (withResult (copy k i) R) else none)
  | .linkedRead i y p =>
    match readSlot j.term, j.context[y]? with
    | some (fld, i'), some B =>
      (CheckResult.ofBool (decide (i' = i ∧ linksField k i y fld = true))).bind fun _ =>
        (ProgramCertificates.checkSubtypeUsing G images B j.type p).map fun _ => linkedOutput k y
    | _, _ => failure
  | .allocated e =>
    match allocationSlots j.term with
    | some slots =>
      checkedOutput G images e (decide (claim e = j ∧ checkScope j.context.length j.term = true ∧
        (slots.map Prod.fst).Nodup ∧ ∀ p ∈ slots, p.2 < j.context.length))
        (allocLinked k (allocationFacts G j.context k slots) j.context.length (contractFields G j.context) slots)
        codes sums tree
    | none =>
      match mergeSlots j.term with
      | some (d, a, b) =>
        checkedOutput G images e (decide (claim e = j ∧ a < j.context.length ∧ b < j.context.length))
          (match j.term with
           | .merge _ _ _ => mergeLinked G j.context k d a b
           | _ => allocOutput k [] j.context.length (contractFields G j.context)) codes sums tree
      | none =>
        match spineSlots j.term with
        | some slots =>
          checkedOutput G images e (decide (claim e = j ∧ ∀ i ∈ slots, i < j.context.length))
            (HeapKnowledge.shift k) codes sums tree
        | none => failure
  | .written i v R e =>
    match writeSlots j.term with
    | some (fld, i', v') =>
      checkedOutput G images e (decide (claim e = j ∧ i' = i ∧ v' = v ∧ i < j.context.length ∧
        v < j.context.length ∧ valuesAt G j.context k v = R))
        (writeOutput k i v fld R
          (fieldChanges G (expand G (j.context.getD i [])) fld) (stableFirst G j.context)) codes sums tree
    | none => failure
  | .boundedWrite .. | .boundedRead .. => failure

@[nospecialize] def checkStepUsing [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (j : Sequent ι)
    (k : Knowledge) (step : StepEvidence ι) (codes : CodeEntry ι → Bool := fun _ => false)
    (sums : List (ReadSummary ι) := []) : Option Knowledge :=
  (checkStepResult G images j k step codes sums).value

private theorem guard_conjunction (p q : Prop) [Decidable p] [Decidable q] (r : Option α) :
    (if p then if q then r else none else none) = if p ∧ q then r else none := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem option_choice (p : Prop) [Decidable p] (a : α) (b : Unit → Option α) :
    (if p then some a else none).orElse b = if p then some a else b () := by
  by_cases hp : p <;> simp [hp, Option.orElse]

/-- The postcondition projection has exactly the existing step premises. -/
theorem checkStepUsing_eq [DecidableEq ι] (G : NormalGraph ι) (images : InstanceImageCheck G) (j : Sequent ι)
    (k : Knowledge) (step : StepEvidence ι) (codes : CodeEntry ι → Bool) (sums : List (ReadSummary ι)) :
    checkStepUsing G images j k step codes sums =
  match step with
  | .ordinary e =>
    if claim e = j ∧ checkScope j.context.length j.term = true ∧ checkTreeUsing G images e codes sums = true
    then some (ordinaryOutput k) else none
  | .pure e =>
    if claim e = j ∧ checkScope j.context.length j.term = true ∧
        checkTreeUsing G images e codes sums = true ∧ pureTerm j.term = true
    then some (pureOutput G j.context k j.term) else none
  | .reading e =>
    if claim e = j ∧ checkScope j.context.length j.term = true ∧
        checkTreeUsing G images e codes sums = true ∧ Purity.inspectTerm j.term = true
    then some (HeapKnowledge.shift k) else none
  | .created e =>
    if claim e = j ∧ checkScope j.context.length j.term = true ∧ checkTreeUsing G images e codes sums = true then
      match j.term with
      | .makeFn (.graph _ _ _ _ _ _ _ _) .nul => some (HeapKnowledge.shift k)
      | _ => none
    else none
  | .typedRead i e =>
    match readSlot j.term with
    | some (fld, i') =>
      if claim e = j ∧ checkTreeUsing G images e codes sums = true ∧ i' = i ∧
          (j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld)
      then some (readFrame k i fld)
      else if claim e = j ∧ checkTreeUsing G images e (sums := sums) = true ∧ i' = i ∧
          (j.context[i]?).any (fun Ref => optionalOperand (expand G Ref) fld)
      then some (readFrame k i fld true) else none
    | none => none
  | .observedRead i R =>
    match readSlot j.term with
    | some (fld, i') =>
      if i' = i ∧ i < j.context.length ∧
          (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.le R) ∧ includes G j.type R = true
      then some (readOutput k i fld R (!(j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))) else none
    | none => none
  | .slicedRead tag q i e p =>
    match readSlot j.term with
    | some (fld, i') =>
      if (claim e).context = j.context ∧ (claim e).term = j.term ∧ checkTreeUsing G images e codes sums = true ∧ i' = i ∧
          (j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld || optionalOperand (expand G Ref) fld) ∧
          (HeapKnowledge.cellBy k (HeapLinks.aliases k.links) i fld).any (·.answers tag q) ∧
          BranchRefinement.checkObservedSubUsing G images (claim e).type j.type (.tag tag q) p = true
      then some (readFrame k i fld (!(j.context[i]?).any (fun Ref => fieldOperand (expand G Ref) fld))) else none
    | none => none
  | .knownValue i R =>
    if j.term = .var i ∧ i < j.context.length ∧
        valuesAt G j.context k i = some R ∧ includes G j.type R = true
    then some (withResult (copy k i) R) else none
  | .linkedRead i y p =>
    match readSlot j.term, j.context[y]? with
    | some (fld, i'), some B =>
      if i' = i ∧ linksField k i y fld = true ∧ PositiveCertificates.checkUsing G images B j.type p = true
      then some (linkedOutput k y) else none
    | _, _ => none
  | .allocated e =>
    match allocationSlots j.term with
    | some slots =>
      if claim e = j ∧ checkScope j.context.length j.term = true ∧ checkTreeUsing G images e codes sums = true ∧
          (slots.map Prod.fst).Nodup ∧ ∀ p ∈ slots, p.2 < j.context.length
      then some (allocLinked k (allocationFacts G j.context k slots) j.context.length
        (contractFields G j.context) slots) else none
    | none =>
      match mergeSlots j.term with
      | some (d, a, b) =>
        if claim e = j ∧ checkTreeUsing G images e codes sums = true ∧ a < j.context.length ∧ b < j.context.length
        then some (match j.term with
          | .merge _ _ _ => mergeLinked G j.context k d a b
          | _ => allocOutput k [] j.context.length (contractFields G j.context)) else none
      | none =>
        match spineSlots j.term with
        | some slots =>
          if claim e = j ∧ checkTreeUsing G images e codes sums = true ∧ ∀ i ∈ slots, i < j.context.length
          then some (HeapKnowledge.shift k) else none
        | none => none
  | .written i v R e =>
    match writeSlots j.term with
    | some (fld, i', v') =>
      if claim e = j ∧ checkTreeUsing G images e codes sums = true ∧ i' = i ∧ v' = v ∧
          i < j.context.length ∧ v < j.context.length ∧
          valuesAt G j.context k v = R
      then some (writeOutput k i v fld R
          (fieldChanges G (expand G (j.context.getD i [])) fld) (stableFirst G j.context)) else none
    | none => none
  | .boundedWrite .. | .boundedRead .. => none := by
  cases step <;> simp only [checkStepUsing, checkStepResult, checkedOutput_value,
    CheckResult.value_bind_const,
    CheckResult.accepted_ofBool,
    CheckResult.fromOption, checkTreeUsing, Bool.and_eq_true, decide_eq_true_eq]
  all_goals repeat' first
    | simp_all only [guard_conjunction, option_choice, CheckResult.value_failure,
        checkedOutput_value, CheckResult.value_bind_const, CheckResult.value_map_const,
        CheckResult.value_orElse, CheckResult.accepted_ofBool,
        BranchRefinement.checkObservedSubResult_accepted,
        ProgramCertificates.checkSubtypeUsing_accepted,
        checkTreeUsing, Bool.and_eq_true, decide_eq_true_eq, and_assoc, and_left_comm, and_comm]
    | split
  all_goals (try simp_all) <;> congr

theorem checkStep_sound [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G} {j k e out}
    {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)} (hc : checkStepUsing G images j k e codes sums = some out)
    (hcodes : CodesSound G codes := by exact Verification.ProgramCertificates.codesSound_none _)
    (hsums : SummariesSound G images sums := by exact Verification.ProgramCertificates.summariesSound_none _ _)
    {ρ n W h}
    (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h) (href : RefsOk W (instantiate 0 ρ j.term))
    (hρ : (∃ i v R q, e = .written i v R q) → RootsOk W ρ) :
    SafePost (excOf G) (meaning G j.type)
      (fun h' v => HeapKnowledge.Holds out ε (push v ρ) h')
      n W h (instantiate 0 ρ j.term) := by
  cases e with
  | ordinary e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨hj,_,ht⟩ := hp
      have typed := checkTreeUsing_sound e ht hcodes hsums
      rw [hj] at typed
      cases hc
      exact ordinary_sound typed he hk hw hh href
    · contradiction
  | pure e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨hj,scope,ht,hpure⟩ := hp
      have typed := checkTreeUsing_sound e ht hcodes hsums
      rw [hj] at typed
      cases hc
      exact pure_sound typed hpure scope he hk hw hh href
    · contradiction
  | reading e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨hj,scope,ht,hread⟩ := hp
      have typed := checkTreeUsing_sound e ht hcodes hsums
      rw [hj] at typed
      cases hc
      exact reading_sound typed hread scope he hk hw hh href
    · contradiction
  | created e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨hj,_,ht⟩ := hp
      have typed := checkTreeUsing_sound e ht hcodes hsums
      rw [hj] at typed
      split at hc
      · rename_i arity E K start caps kind rest hb
        cases hc
        rw [hb] at typed href ⊢
        exact graphCreation_sound typed he hk hw hh href
      · contradiction
    · contradiction
  | typedRead i e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' hslot
      split at hc
      · rename_i hp
        obtain ⟨hj,ht,rfl,hr⟩ := hp
        have term := readSlot_eq hslot
        cases hi : j.context[i']? with
        | none => simp [hi] at hr
        | some Ref =>
          have hrep : fieldOperand (expand G Ref) fld = true := by simpa [hi] using hr
          have typed := checkTreeUsing_sound e ht hcodes hsums
          rw [hj,term] at typed
          cases hc
          rw [term] at href ⊢
          simpa [instantiate] using typedRead_sound typed hi hrep he hk hw hh (by simpa [instantiate] using href)
      · split at hc
        · rename_i hp
          obtain ⟨hj,ht,rfl,hr⟩ := hp
          have term := readSlot_eq hslot
          cases hi : j.context[i']? with
          | none => simp [hi] at hr
          | some Ref =>
            have hrep : optionalOperand (expand G Ref) fld = true := by simpa [hi] using hr
            have typed := checkTreeUsing_sound e ht (hsums := hsums)
            rw [hj,term] at typed
            cases hc
            rw [term] at href ⊢
            simpa [instantiate] using optionalRead_sound typed hi hrep he hk hw hh (by simpa [instantiate] using href)
        · contradiction
    · contradiction
  | observedRead i R =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' hslot
      split at hc
      · rename_i hp
        obtain ⟨rfl,_,hcell,hi⟩ := hp
        have hm := cellHolds hk hcell
        have term := readSlot_eq hslot
        cases hc
        rw [term] at href ⊢
        cases hr : j.context[i']? with
        | some Ref =>
          by_cases hfo : fieldOperand (expand G Ref) fld = true
          · simpa [instantiate, hr, hfo] using presentRead_sound hm hi hr hfo he hk hw hh (by simpa [instantiate] using href)
          · simpa [instantiate, hr, hfo] using read_sound hm hi he hk hw hh (by simpa [instantiate] using href)
        | none => simpa [instantiate, hr] using read_sound hm hi he hk hw hh (by simpa [instantiate] using href)
      · contradiction
    · contradiction
  | slicedRead tag q i e p =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' hslot
      split at hc
      · rename_i hp
        obtain ⟨hctx,hterm,ht,rfl,hr,hf,hsub⟩ := hp
        have term := readSlot_eq hslot
        cases hi : j.context[i']? with
        | none => simp [hi] at hr
        | some Ref =>
          have hrep : fieldOperand (expand G Ref) fld = true ∨ optionalOperand (expand G Ref) fld = true := by
            simpa [hi] using hr
          obtain ⟨C, hC, hfc⟩ := HeapKnowledge.any_some hf
          have hm := HeapKnowledge.cellBy_holds hk (HeapKnowledge.aliases_class hk.2.2.1) hC
          have typed := checkTreeUsing_sound e ht hcodes hsums
          have hj : claim e = ⟨j.context,j.term,(claim e).type⟩ := by
            cases hce : claim e; simp_all
          rw [hj,term] at typed
          cases hc
          rw [term] at href ⊢
          simp only [hi, Option.any_some]
          by_cases hfo : fieldOperand (expand G Ref) fld = true
          · have hs := slicedRead_sound (typedRead_sound typed hi hfo he hk hw hh (by simpa [instantiate] using href)) hm hfc
              (BranchRefinement.checkObservedSub_sound hsub) hk
            simpa [instantiate, hfo] using hs
          · have hopt := hrep.resolve_left hfo
            have hs := slicedRead_sound (optionalRead_sound typed hi hopt he hk hw hh (by simpa [instantiate] using href)) hm hfc
              (BranchRefinement.checkObservedSub_sound hsub) hk
            simpa [instantiate, hfo] using hs
      · contradiction
    · contradiction
  | knownValue i R =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i hp
      obtain ⟨ht,_,hr,hi⟩ := hp
      cases hc
      rw [ht] at href ⊢
      simpa [instantiate] using value_sound hr hi he hk (by simpa [instantiate] using href)
    · contradiction
  | linkedRead i y p =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' B hslot hB
      split at hc
      · rename_i hp
        obtain ⟨rfl,hl,hs⟩ := hp
        cases hc
        rw [readSlot_eq hslot] at href ⊢
        simpa [instantiate] using
          linkedRead_sound hl hB (PositiveCertificates.acceptedUsing hs) he hk hw hh (by simpa [instantiate] using href)
      · contradiction
    · contradiction
  | allocated e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i slots hslots
      split at hc
      · rename_i hp
        obtain ⟨hj,_,ht,hnd,hin⟩ := hp
        have typed := checkTreeUsing_sound e ht hcodes hsums
        rw [hj] at typed
        obtain ⟨code, term⟩ := allocationSlots_eq hslots
        cases hc
        rw [term] at typed href ⊢
        have hs := typed.sound n W h ρ he hw hh href
        cases code
        all_goals
          simp only [instantiate, instantiateArgs_eq_map, List.map_map,
            Function.comp_def] at hs ⊢
        all_goals exact alloc_sound hnd hin he hk hh hs
      · contradiction
    · split at hc
      · rename_i d a b hmerge
        split at hc
        · rename_i hp
          obtain ⟨hj,ht,ha,hb⟩ := hp
          have typed := checkTreeUsing_sound e ht hcodes hsums
          rw [hj] at typed
          have hva := (meaning_value (he.2 a _ (List.getElem?_eq_getElem ha))).1
          have hvb := (meaning_value (he.2 b _ (List.getElem?_eq_getElem hb))).1
          cases hc
          rcases mergeSlots_eq hmerge with term | term
          · rw [term] at typed href ⊢
            have hs := typed.sound n W h ρ he hw hh href
            simp only [instantiate] at hs ⊢
            exact merge_alloc_sound ha hb he hk hh hs
          · rw [term] at typed href ⊢
            have hs := typed.sound n W h ρ he hw hh href
            simp only [instantiate] at hs ⊢
            exact makeKey_alloc_sound hva hvb he hk hh hs
        · contradiction
      · split at hc
        · rename_i slots hspine
          split at hc
          · rename_i hp
            obtain ⟨hj,ht,hin⟩ := hp
            have typed := checkTreeUsing_sound e ht hcodes hsums
            rw [hj] at typed
            have term := spineSlots_eq hspine
            cases hc
            rw [term] at typed href ⊢
            have hs := typed.sound n W h ρ he hw hh href
            simp only [instantiate, instantiateArgs_eq_map, List.map_map, Function.comp_def] at hs ⊢
            refine spine_alloc_sound ?_ hk hs
            intro v hv
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
            exact (meaning_value (he.2 i _ (List.getElem?_eq_getElem (hin i hi)))).1
          · contradiction
        · contradiction
  | written i v R e =>
    simp only [checkStepUsing_eq] at hc
    split at hc
    · rename_i fld i' v' hslots
      split at hc
      · rename_i hp
        obtain ⟨hj,ht,rfl,rfl,hi,hv,hr⟩ := hp
        have term := writeSlots_eq hslots
        have typed := checkTreeUsing_sound e ht hcodes hsums
        rw [hj] at typed
        rw [term] at typed
        cases hc
        rw [term] at href ⊢
        simpa [instantiate] using write_sound typed hi hv hr he hk hw hh (by simpa [instantiate] using href)
          (hρ ⟨_, _, _, _, rfl⟩)
      · contradiction
    · contradiction
  | boundedWrite | boundedRead =>
    simp only [checkStepUsing_eq] at hc
    cases hc

/-! ### Stable links (HOST-FAMILIES.md, "Stable links")

A step's context keeps the stable keys of the slots' objects
(`stableContext`): an admissible transition keeps their contents (the note,
(T4) "Immutable locations"). A fact whose support in that context (the
note, §5, "Supports of the atoms": a field the condition keeps is left out
of the reads) `⊤` respects, the effect bounding every admissible transition,
holds through every step: the tolerant frame keeps it from the step's first
state to its normal exit (`TolerantFrames.frame_run_top`). These are the
cell facts and read links whose support in the context is empty
(`FactKind.supportIn`), and the index facts whose produced support in the
context is (`IndexFact.keeps`). -/

/-- The read links a step keeps through its every effect: those whose
support in the step's context `⊤` respects with no separation evidence. -/
def stableLinks (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : HeapLinks.Links :=
  k.links.filter fun g =>
    Footprints.respects .empty ((Footprints.FactKind.link g).supportIn (stableContext G Γ))
      Footprints.Closed.top.fp

/-- The cell facts a step keeps through its every effect: those whose
support in the step's context `⊤` respects with no separation evidence. -/
def stableCells (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Facts :=
  k.cells.filter fun f =>
    Footprints.respects .empty ((Footprints.FactKind.cell f).supportIn (stableContext G Γ))
      Footprints.Closed.top.fp

/-- The index facts a step keeps through its every effect: those whose
produced support in the step's context (`IndexFact.support?`) `⊤` respects
with no separation evidence (`IndexFact.keeps`). -/
def stableIndices (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : List IndexAtom :=
  k.indices.filter fun a => a.fact.keeps .empty (stableContext G Γ) Footprints.Closed.top.fp

/-- A step's output with the input's stable links, stable cell facts and
stable index facts, past the result slot, each once. -/
def withStable (G : NormalGraph ι) (Γ : List (Ty ι)) (k out : Knowledge) : Knowledge :=
  let outLinks := Std.HashSet.ofList out.links
  let outIndices := Std.HashSet.ofList out.indices
  { out with
    cells := out.cells ++
      (HeapFacts.shift (stableCells G Γ k)).filter fun f => !out.cells.contains f
    links := out.links ++
      (HeapLinks.pull (stableLinks G Γ k) (fun i => [i+1])).filter fun g => !outLinks.contains g
    indices := out.indices ++
      (mapIndices (fun i => some (i+1)) (stableIndices G Γ k)).filter fun a => !outIndices.contains a }

/-- The stable cell facts and read links, as fact kinds. -/
def stableKinds (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : List Footprints.FactKind :=
  (stableCells G Γ k).map .cell ++ (stableLinks G Γ k).map .link

/-- A stable fact kind's support in the step's context `⊤` respects, and it
is a fact of the knowledge. -/
private theorem stableKinds_mem {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {F : Footprints.FactKind} (hF : F ∈ stableKinds G Γ k) :
    Footprints.respects .empty (F.supportIn (stableContext G Γ)) Footprints.Closed.top.fp = true ∧
      ((∃ f ∈ k.cells, F = .cell f) ∨ (∃ g ∈ k.links, F = .link g)) := by
  rcases List.mem_append.mp hF with hF | hF
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF
    obtain ⟨hm, hr⟩ := List.mem_filter.mp hf
    exact ⟨hr, .inl ⟨f, hm, rfl⟩⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hF
    obtain ⟨hm, hr⟩ := List.mem_filter.mp hg
    exact ⟨hr, .inr ⟨g, hm, rfl⟩⟩

/-- **Stable facts survive every step.** Whatever a step's postcondition,
its input's stable links, stable cell facts and stable index facts hold of
every heap it returns in: each has a support in the step's context that
`⊤` respects, and every admissible transition keeps the context
(`stableContext_holds`, `TolerantFrames.frame_run_top`). -/
theorem withStable_sound {G : NormalGraph ι} {Γ : List (Ty ι)} {k out : Knowledge} {ρ n W h t} {T : Fam}
    (he : EnvOk G Γ ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) (hw : WorldAdm W) (hh : HeapOk n W h)
    (hs : SafePost (excOf G) T (fun h' v => HeapKnowledge.Holds out ε (push v ρ) h') n W h t) :
    SafePost (excOf G) T (fun h' v => HeapKnowledge.Holds (withStable G Γ k out) ε (push v ρ) h') n W h t := by
  cases n with
  | zero => exact hs
  | succ n =>
  let s : TolerantFrames.IndexedHeap := ⟨n + 1, W, h, Nat.succ_pos n, hw, hh⟩
  have hctx : ∀ s', TolerantFrames.Admissible s s' → (stableContext G Γ).Holds ρ s.h s'.h :=
    fun _ ha => stableContext_holds (s := s) he ha
  have hkinds := TolerantFrames.frame_run_top (s := s) (m := 0) (q := .empty)
    (I := fun F => F ∈ stableKinds G Γ k) (P := fun F => F.Holds)
    (C := fun _ ρ _ s s' => (stableContext G Γ).Holds ρ s.h s'.h)
    (S := fun F => F.supportIn (stableContext G Γ))
    (fun F _ => (Footprints.FactKind.supportsIn _ F).pullback TolerantFrames.indexed)
    (fun F hF => (stableKinds_mem hF).1)
    (Footprints.SepQuery.empty_sound _ _) (fun _ _ s' ha => hctx s' ha)
    (fun F hF => by
      rcases (stableKinds_mem hF).2 with ⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩
      · intro f' hf'; rw [List.mem_singleton.mp hf']; exact hk.1 f hf
      · intro g' hg'; rw [List.mem_singleton.mp hg']; exact hk.2.2.1 g hg)
    (TolerantFrames.WorldReach.refl W) hw hh (SafePostExc.of_post (fun _ => trivial) hs)
  have hidx := TolerantFrames.frame_run_top (s := s) (m := 0) (q := .empty)
    (I := fun a => a ∈ stableIndices G Γ k ∧ ∀ b, a.cond = some b → tagHolds .truthy (ρ b) = !a.negated)
    (P := fun a ρ h => a.fact.HoldsAt ε ρ h)
    (C := fun _ ρ _ s s' => (stableContext G Γ).Holds ρ s.h s'.h)
    (S := fun a => (a.fact.support? (stableContext G Γ)).getD [])
    (fun a ha => by
      have hkeep := (List.mem_filter.mp ha.1).2
      unfold IndexFact.keeps at hkeep
      split at hkeep
      · rename_i S hS
        rw [hS]
        exact (Footprints.IndexFact.support?_supports _ _ hS).pullback TolerantFrames.indexed
      · cases hkeep)
    (fun a ha => by
      have hkeep := (List.mem_filter.mp ha.1).2
      unfold IndexFact.keeps at hkeep
      split at hkeep
      · rename_i S hS
        rw [hS]
        exact hkeep
      · cases hkeep)
    (Footprints.SepQuery.empty_sound _ _) (fun _ _ s' ha => hctx s' ha)
    (fun a ha => hk.2.2.2.2.2 a (List.mem_filter.mp ha.1).1 ha.2)
    (TolerantFrames.WorldReach.refl W) hw hh hkinds
  replace hidx := hidx.post
  refine consequence (fun _ _ _ h => h) (fun h' v hq => ?_) hidx
  obtain ⟨⟨hout, hall⟩, hI⟩ := hq
  have hcells : HeapFacts.Holds (stableCells G Γ k) ρ h' := fun f hf =>
    hall (.cell f) (List.mem_append_left _ (List.mem_map_of_mem hf)) f (List.mem_singleton_self _)
  have hS : HeapLinks.Holds (stableLinks G Γ k) ρ h' := fun g hg =>
    hall (.link g) (List.mem_append_right _ (List.mem_map_of_mem hg)) g (List.mem_singleton_self _)
  have hpull := HeapLinks.pull_holds (pre := fun i => [i+1]) (τ := push v ρ) hS
    (fun i j hj => by simp at hj; subst hj; rfl)
  have hshift := HeapFacts.shift_holds (v := v) hcells
  have hidx' : IndexHolds ε (stableIndices G Γ k) ρ h' := fun a ha hc => hI a ⟨ha, hc⟩
  have hmap := mapIndices_holds (f := fun i => some (i+1)) (ρ' := push v ρ)
    (fun s t hst => by simp only [Option.some.injEq] at hst; subst hst; rfl) hidx'
  refine ⟨fun f hf => ?_, hout.2.1, fun g hg => ?_, hout.2.2.2.1, hout.2.2.2.2.1, fun a ha => ?_⟩
  · rcases List.mem_append.mp hf with hf | hf
    · exact hout.1 f hf
    · exact hshift f (List.mem_filter.mp hf).1
  · rcases List.mem_append.mp hg with hg | hg
    · exact hout.2.2.1 g hg
    · exact hpull g (List.mem_filter.mp hg).1
  · rcases List.mem_append.mp ha with ha | ha
    · exact hout.2.2.2.2.2 a ha
    · exact hmap a (List.mem_filter.mp ha).1

/-- A checker whose every step also keeps its input's stable links and
stable cell facts. -/
@[nospecialize] def Checker.keepingStable [DecidableEq ι] {G : NormalGraph ι} {images : InstanceImageCheck G}
    (base : Checker G images) : Checker G images where
  run := fun j k e codes sums => (base.run j k e codes sums).map (withStable G j.context k)
  select := fun j k e codes sums => (base.select j k e codes sums).map (withStable G j.context k)
  sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hρ
    simp only [CheckResult.map, Option.map_eq_some_iff] at hc
    obtain ⟨out0, h0, rfl⟩ := hc
    exact withStable_sound he hk hw hh (base.sound h0 hcodes hsums he hk hw hh href hρ)
  normal := base.normal
  normal_sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hn
    simp only [CheckResult.map, Option.map_eq_some_iff] at hc
    obtain ⟨out0, h0, -⟩ := hc
    exact base.normal_sound h0 hcodes hsums he hk hw hh href hn

/-! ### The base rules' normal effect -/

section BaseNormal
variable {ι : Type} [DecidableEq ι]

/-- An inspection's normal exit is within `{values: keep, spines: keep}`
(`inspect_frame`): reads, tests, arithmetic and
allocations of evaluated operands. -/
theorem inspection_keeps {Ξ T : Fam} {n W h t} (hs : Safe Ξ T n W h t) (hp : Purity.inspectTerm t = true)
    (hw : WorldAdm W) (hh : HeapOk n W h) :
    SafePost Ξ T (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True) n W h t :=
  inspect_frame hs hp hw hh fun _ _ hpre => ⟨Footprints.Closed.holds_empty.mpr hpre, trivial⟩

/-- The step's normal exit is within `{values: keep, spines: keep}` from `h`. -/
def KeepsPost (G : NormalGraph ι) (j : Sequent ι) (ρ : Env) (n : Nat) (W : WorldT n) (h : Heap) : Prop :=
  SafePost (excOf G) (meaning G j.type) (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True) n W h
    (instantiate 0 ρ j.term)

/-! ## Term shapes -/

/-- A pure term is an inspection. -/
theorem pure_inspect : ∀ {t : Tm}, Purity.pureTerm t = true → Purity.inspectTerm t = true := by
  intro t
  induction t using Tm.induct with
  | var => intro; rfl
  | _ =>
    intro hp
    first
      | (simp only [Purity.pureTerm, Purity.inspectTerm, Bool.and_eq_true] at hp ⊢; simp_all; done)
      | exact Purity.inspect_value (by simpa [Purity.pureTerm] using hp)

omit [DecidableEq ι] in
/-- A slot of the context holds a value, an inspection. -/
theorem slot_inspect {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env} {n : Nat} {W : WorldT n} {i : Nat}
    (he : EnvOk G Γ ρ n W) (hi : i < Γ.length) : Purity.inspectTerm (ρ i) = true :=
  Purity.inspect_value (meaning_value (he.2 i Γ[i] (List.getElem?_eq_getElem hi))).1

theorem slot_lt_of_any {Γ : List α} {i : Nat} {p : α → Bool} (h : (Γ[i]?).any p = true) : i < Γ.length := by
  cases hg : Γ[i]? with
  | none => rw [hg] at h; cases h
  | some _ => exact (List.getElem?_eq_some_iff.mp hg).1

/-- **Creating a graph closure only extends the heap**: one step allocating
its two frames, to a value. -/
theorem created_keeps {Ξ T : Fam} {n : Nat} {W : WorldT n} {h : Heap} {ρ : Env} {arity E K start caps kind rest}
    (hs : Safe Ξ T n W h (instantiate 0 ρ (.makeFn (.graph arity E K start caps kind rest comp) .nul))) :
    SafePost Ξ T (fun h' _ => Footprints.Closed.empty.Holds h h' ∧ True) n W h
      (instantiate 0 ρ (.makeFn (.graph arity E K start caps kind rest comp) .nul)) := by
  cases n with
  | zero => exact hs
  | succ n =>
    refine ⟨hs.1, ?_⟩
    rcases hs.2 with (⟨hv, _⟩ | ⟨_, hr, _⟩) | ⟨U, h', t', hx, hu, step, hh', hs'⟩
    · simp [instantiate, isVal] at hv
    · simp only [instantiate, instantiateArgs_eq_map, List.map] at hr
      cases hr with | makeArg hg _ hr => obtain ⟨rfl, rfl⟩ := singleton_get hg; cases hr
    · simp only [instantiate, instantiateArgs_eq_map, List.map] at step hs' ⊢
      obtain ⟨rfl, rfl⟩ := makeFn_step_inv rfl step
      exact Or.inr ⟨U, _, _, hx, hu, step, hh',
        refine_value rfl ⟨Footprints.Closed.holds_empty.mpr ⟨[.nul, .nul], by simp⟩, trivial⟩ hs'⟩

/-- **The base rule of a step other than a call or a write fixes the term's
shape**: the instantiated term is an inspection, or the term creates a graph
closure. -/
theorem base_shape {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι} {k out : HeapKnowledge.Knowledge}
    {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hc : checkStepUsing G images j k e codes sums = some out) (hord : ∀ p, e ≠ .ordinary p)
    (hwr : ∀ i v R q, e ≠ .written i v R q)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h) :
    Purity.inspectTerm (instantiate 0 ρ j.term) = true ∨
      ∃ arity E K start caps kind rest comp, j.term = .makeFn (.graph arity E K start caps kind rest comp) .nul := by
  have read : ∀ fld i, j.term = .readAt fld (.var i) → Purity.inspectTerm (ρ i) = true →
      Purity.inspectTerm (instantiate 0 ρ j.term) = true := fun fld i ht hi => by
    rw [ht]; simpa [instantiate, Purity.inspectTerm] using hi
  rw [checkStepUsing_eq] at hc
  cases e with
  | ordinary p => exact absurd rfl (hord p)
  | written i v R q => exact absurd rfl (hwr i v R q)
  | boundedWrite | boundedRead => simp at hc
  | pure e =>
    simp only at hc
    split at hc
    · rename_i hq
      exact .inl (inspect_instantiate (d := 0) (pure_inspect hq.2.2.2) (by simpa using hq.2.1) he)
    · cases hc
  | reading e =>
    simp only at hc
    split at hc
    · rename_i hq
      exact .inl (inspect_instantiate (d := 0) hq.2.2.2 (by simpa using hq.2.1) he)
    · cases hc
  | created e =>
    simp only at hc
    split at hc
    · split at hc
      · rename_i heq; exact .inr ⟨_, _, _, _, _, _, _, _, heq⟩
      · cases hc
    · cases hc
  | typedRead i e =>
    simp only at hc
    split at hc
    · rename_i fld i' hr
      have ht := readSlot_eq hr
      split at hc
      · rename_i hq
        obtain ⟨-, -, rfl, hany⟩ := hq
        exact .inl (read fld i' ht (slot_inspect he (slot_lt_of_any hany)))
      · split at hc
        · rename_i hq
          obtain ⟨-, -, rfl, hany⟩ := hq
          exact .inl (read fld i' ht (slot_inspect he (slot_lt_of_any hany)))
        · cases hc
    · cases hc
  | observedRead i R =>
    simp only at hc
    split at hc
    · rename_i fld i' hr
      split at hc
      · rename_i hq
        obtain ⟨rfl, hi, -⟩ := hq
        exact .inl (read fld i' (readSlot_eq hr) (slot_inspect he hi))
      · cases hc
    · cases hc
  | slicedRead tag q i e p =>
    simp only at hc
    split at hc
    · rename_i fld i' hr
      split at hc
      · rename_i hq
        obtain ⟨-, -, -, rfl, hany, -⟩ := hq
        exact .inl (read fld i' (readSlot_eq hr) (slot_inspect he (slot_lt_of_any hany)))
      · cases hc
    · cases hc
  | knownValue i R =>
    simp only at hc
    split at hc
    · rename_i hq
      obtain ⟨ht, hi, -⟩ := hq
      exact .inl (by rw [ht]; simpa [instantiate] using slot_inspect he hi)
    · cases hc
  | linkedRead i y p =>
    simp only at hc
    split at hc
    · rename_i fld i' B hr hB
      split at hc
      · rename_i hq
        obtain ⟨rfl, hl, -⟩ := hq
        obtain ⟨g, hg, hm⟩ := List.any_eq_true.mp hl
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_iff_mem] at hm
        obtain ⟨⟨⟨hal, -⟩, ha⟩, -⟩ := hm
        have hcell : ρ g.cell = ρ i' := HeapLinks.aliases_eq hk.2.2.1 hal
        have hgl := hk.2.2.1 g hg
        simp only [ha, Bool.false_eq_true, ite_false] at hgl
        have hobj : ∃ flds c oid, ρ i' = .objAt flds c oid := by
          split at hgl
          · obtain ⟨flds, c, oid, ho, -⟩ := hgl; exact ⟨flds, c, oid, hcell ▸ ho⟩
          · obtain ⟨flds, c, oid, -, ho, -⟩ := hgl; exact ⟨flds, c, oid, hcell ▸ ho⟩
        obtain ⟨flds, c, oid, ho⟩ := hobj
        exact .inl (read fld i' (readSlot_eq hr) (by rw [ho]; rfl))
      · cases hc
    · cases hc
  | allocated e =>
    simp only at hc
    split at hc
    · rename_i slots hs
      split at hc
      · rename_i hq
        obtain ⟨code, ht⟩ := allocationSlots_eq hs
        refine .inl (inspect_instantiate (d := 0) ?_ (by simpa using hq.2.1) he)
        rw [ht]; simp [Purity.inspectTermList_eq_all, Purity.inspectTerm]
      · cases hc
    · split at hc
      · rename_i d a b hm
        split at hc
        · rename_i hq
          obtain ⟨-, -, ha, hb⟩ := hq
          rcases mergeSlots_eq hm with ht | ht <;> rw [ht] <;>
            simp [instantiate, Purity.inspectTerm, slot_inspect he ha, slot_inspect he hb]
        · cases hc
      · split at hc
        · rename_i slots hs
          split at hc
          · rename_i hq
            obtain ⟨-, -, hin⟩ := hq
            refine .inl ?_
            rw [spineSlots_eq hs]
            simp only [instantiate, instantiateArgs_eq_map, Purity.inspect_arrLit_iff, List.map_map,
              List.all_eq_true, List.mem_map]
            rintro _ ⟨i, hi, rfl⟩
            have hv := (meaning_value (he.2 i _ (List.getElem?_eq_getElem (hin i hi)))).1
            simp only [Function.comp, instantiate, Nat.not_lt_zero, ite_false, Nat.sub_zero]
            exact Purity.inspect_value hv
          · cases hc
        · cases hc

/-- **The base rule of a step other than a call or a write keeps the heap on
its normal exit.** -/
theorem base_keeps {G : NormalGraph ι} {images : InstanceImageCheck G} {j : Sequent ι} {k out : HeapKnowledge.Knowledge}
    {e : StepEvidence ι} {codes : CodeEntry ι → Bool} {sums : List (ReadSummary ι)}
    (hc : checkStepUsing G images j k e codes sums = some out) (hord : ∀ p, e ≠ .ordinary p)
    (hwr : ∀ i v R q, e ≠ .written i v R q) (hcodes : CodesSound G codes) (hsums : SummariesSound G images sums)
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} (he : EnvOk G j.context ρ n W) (hk : HeapKnowledge.Holds k ε ρ h)
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ j.term)) : KeepsPost G j ρ n W h := by
  have hs := erase (checkStep_sound hc hcodes hsums he hk hw hh href
    fun ⟨i, v, R, q, hq⟩ => absurd hq (hwr i v R q))
  rcases base_shape hc hord hwr he hk with hi | ⟨_, _, _, _, _, _, _, _, ht⟩
  · exact inspection_keeps hs hi hw hh
  · unfold KeepsPost; rw [ht] at hs ⊢; exact created_keeps hs

/-- **The normal effect of a step's base rule** (the note, §5, Theorem
"Tolerant frame": the effect a Frame reads): an ordinary step and a write
may change any location; every other base rule fixes an inspection or a
closure's creation (`base_shape`), whose normal exit keeps every old
location (`base_keeps`). -/
def stepsNormal (e : StepEvidence ι) : Footprints.Closed :=
  match e with
  | .ordinary _ | .written .. | .boundedWrite .. | .boundedRead .. => .top
  | _ => .empty

omit [DecidableEq ι] in
/-- A step's base rule of empty normal effect is neither an ordinary step nor
a write. -/
theorem stepsNormal_empty {e : StepEvidence ι} (hn : stepsNormal e = Footprints.Closed.empty) :
    (∀ p, e ≠ .ordinary p) ∧ ∀ i v R q, e ≠ .written i v R q := by
  cases e <;> first
    | exact absurd hn Footprints.Closed.top_ne_empty
    | exact ⟨fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

end BaseNormal

/-- The steps' own rules, without the stable links every step keeps. -/
@[nospecialize] def Checker.steps [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) : Checker G images where
  run := fun j k e codes sums => checkStepResult G images j k e codes sums
  select := fun j k e codes sums => checkStepResult G images j k e codes sums (tree := false)
  sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hρ
    exact checkStep_sound hc hcodes hsums he hk hw hh href fun _ => hρ
  normal := fun _ _ e _ _ => stepsNormal e
  normal_sound := by
    intro j k e out codes sums hc hcodes hsums ε ρ n W h he hk hw hh href hn
    obtain ⟨hord, hwr⟩ := stepsNormal_empty hn
    exact base_keeps hc hord hwr hcodes hsums he hk hw hh href


/-- Descriptor-aware ordinary expressions use the same heap-forgetting rule
as ordinary calls. Other effect rules retain their existing checks. A read
summary's comparisons are the ordinary checker's, which the body's rule
admits (`ordinary`). -/
@[nospecialize] def Checker.subtypingSteps [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (subtyping : BodySubtyping G)
    (ordinary : ∀ {A B p}, PositiveCertificates.checkUsing G images A B p = true → subtyping.check A B p = true) :
    Checker G images where
  run := fun j k step codes sums => match step with
    | .ordinary e =>
      (CheckResult.ofBool (decide (claim e = j ∧ checkScope j.context.length j.term = true) &&
        checkTreeWith G images subtyping.check e codes sums)).bind fun _ => pure (ordinaryOutput k)
    | step => checkStepResult G images j k step codes sums
  sound := by
    intro j k step out codes sums checked hcodes hsums ε ρ n W h he hk hw hh href hρ
    cases step with
    | ordinary e =>
      simp only [CheckResult.value_bind_const, CheckResult.accepted_ofBool] at checked
      change (if decide (claim e = j ∧ checkScope j.context.length j.term = true) &&
        checkTreeWith G images subtyping.check e codes sums then some (ordinaryOutput k) else none) = some out at checked
      split at checked
      · rename_i tests
        simp only [Bool.and_eq_true, decide_eq_true_eq] at tests
        cases checked
        have typed := checkTreeWith_sound subtyping e tests.2 hcodes hsums ordinary
        rw [tests.1.1] at typed
        exact ordinary_sound typed he hk hw hh href
      · cases checked
    | _ => exact checkStep_sound checked hcodes hsums he hk hw hh href fun _ => hρ
  normal := fun _ _ e _ _ => stepsNormal e
  normal_sound := by
    intro j k step out codes sums checked hcodes hsums ε ρ n W h he hk hw hh href hn
    obtain ⟨hord, hwr⟩ := stepsNormal_empty hn
    cases step with
    | ordinary e => exact absurd rfl (hord e)
    | _ => exact base_keeps checked hord hwr hcodes hsums he hk hw hh href

end Verification.HeapExpressionRules
