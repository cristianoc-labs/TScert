module

public import Verification.Semantics.Facts.HeapSeparation
public import Verification.Semantics.Footprints.IndexFacts
public import Verification.Programs.BranchRefinement

@[expose] public section

/-! Primitive heap and immutable-value facts for expression postconditions. Facts
are execution-state assertions, not extra world contracts or source type labels. -/
namespace Verification.HeapKnowledge

variable {ε : EntryState}
open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower HeapFacts

/-- An elements atom: every present element of the array the slot `slot`
holds satisfies `pred` (`CallEffects.ElemsAt`), where the slot `cond`, if
stated, holds a truthy value, or a falsy one where `negated`. -/
structure ElemAtom where
  slot : Nat
  pred : CallEffects.ElemPred
  cond : Option Nat := none
  negated : Bool := false
  deriving DecidableEq, Repr, Hashable


/-- An index atom: its fact, where the slot `cond`, if stated, holds a truthy
value, or a falsy one where `negated`, as an elements atom's condition. -/
structure IndexAtom where
  fact : IndexFact
  cond : Option Nat := none
  negated : Bool := false
  deriving DecidableEq, Repr, Hashable

/-- A candidate fact at a statement entry: an index atom or a read link.
Kept where every incoming edge establishes it, left out otherwise; acceptance
does not require it. -/
inductive Candidate where
  | index (a : IndexAtom)
  | link (g : HeapLinks.Link)
  deriving DecidableEq, Repr, Hashable

/-- The index atoms among candidates. -/
def Candidate.indices (cs : List Candidate) : List IndexAtom :=
  cs.filterMap fun | .index a => some a | .link _ => none

/-- The links among candidates. -/
def Candidate.links (cs : List Candidate) : HeapLinks.Links :=
  cs.filterMap fun | .link g => some g | .index _ => none

/-- A candidate renamed by a partial map, where it maps every slot the candidate names. -/
def Candidate.mapM (f : Nat → Option Nat) : Candidate → Option Candidate
  | .index a => do pure (.index { a with fact := ← a.fact.mapM f, cond := ← a.cond.mapM f })
  | .link g => do pure (.link { g with cell := ← f g.cell, value := ← f g.value })

structure Knowledge where
  cells : Facts := []
  values : Facts := []
  links : HeapLinks.Links := []
  /-- Which locations differ (`HeapSeparation`), addressed by level. -/
  separation : HeapSeparation.Separation := {}
  /-- The elements facts (`ElemAtom`). -/
  elems : List ElemAtom := []
  /-- The index facts (`IndexAtom`). -/
  indices : List IndexAtom := []
  deriving DecidableEq, Repr

/-- A knowledge with candidates added: their index atoms and their links. -/
def withCandidates (k : Knowledge) (cs : List Candidate) : Knowledge :=
  { k with indices := k.indices ++ Candidate.indices cs, links := k.links ++ Candidate.links cs }

def ValueHolds (facts : Facts) (ρ : Env) : Prop :=
  ∀ f ∈ facts, f.contents.mem (ρ f.slot) = true

def ElemsHolds (as : List ElemAtom) (ρ : Env) (h : Heap) : Prop :=
  ∀ a ∈ as, (∀ b, a.cond = some b → tagHolds .truthy (ρ b) = !a.negated) → CallEffects.ElemsAt a.pred (ρ a.slot) h

def IndexHolds (ε : EntryState) (as : List IndexAtom) (ρ : Env) (h : Heap) : Prop :=
  ∀ a ∈ as, (∀ b, a.cond = some b → tagHolds .truthy (ρ b) = !a.negated) → a.fact.HoldsAt ε ρ h

def Holds (k : Knowledge) (ε : EntryState) (ρ : Env) (h : Heap) : Prop :=
  HeapFacts.Holds k.cells ρ h ∧ ValueHolds k.values ρ ∧ HeapLinks.Holds k.links ρ h ∧
    HeapSeparation.Holds k.separation ρ ∧ ElemsHolds k.elems ρ h ∧ IndexHolds ε k.indices ρ h

/-- A knowledge's facts hold where those of the knowledge with candidates added hold. -/
theorem holds_of_withCandidates {k : Knowledge} {cs : List Candidate} {ρ : Env} {h : Heap}
    (hk : Holds (withCandidates k cs) ε ρ h) : Holds k ε ρ h :=
  ⟨hk.1, hk.2.1, fun g hg => hk.2.2.1 g (List.mem_append_left _ hg),
   hk.2.2.2.1, hk.2.2.2.2.1, fun a ha => hk.2.2.2.2.2 a (List.mem_append_left _ ha)⟩

/-- The knowledge read at the entry state itself: each index fact without
entry terms (`IndexFact.toNow`). -/
def Knowledge.toNow (k : Knowledge) : Knowledge :=
  { k with indices := k.indices.map fun a => { a with fact := a.fact.toNow } }

/-- **At the entry state, knowledge holds as its restatement without entry
terms does** (`IndexFact.holdsAt_toNow`). -/
theorem holds_toNow {k : Knowledge} {ρ : Env} {h : Heap} (hρ : ε.env = ρ) (hh : ε.heap = h) :
    Holds k.toNow ε ρ h ↔ Holds k ε ρ h := by
  simp only [Holds, Knowledge.toNow, IndexHolds, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))))
  exact forall_congr' fun a => imp_congr_right fun _ => imp_congr_right fun _ => IndexFact.holdsAt_toNow hρ hh

theorem elemsHolds_nil (ρ h) : ElemsHolds [] ρ h := by simp [ElemsHolds]

theorem indexHolds_nil (ρ h) : IndexHolds ε [] ρ h := by simp [IndexHolds]

theorem indexHolds_extend {as : List IndexAtom} {ρ h} (vs : List Val) (he : IndexHolds ε as ρ h) :
    IndexHolds ε as ρ (h ++ vs) := fun a ha hc => IndexFact.holdsAt_extend vs (he a ha hc)

/-- An atom renamed by a partial map, where it maps every slot the atom names. -/
def mapIndex (f : Nat → Option Nat) (a : IndexAtom) : Option IndexAtom :=
  match a.fact.mapM f, a.cond with
  | some F, none => some { a with fact := F }
  | some F, some c => (f c).map fun c' => { a with fact := F, cond := some c' }
  | none, _ => none

/-- Atoms renamed by a partial map, kept where every slot maps. -/
def mapIndices (f : Nat → Option Nat) (as : List IndexAtom) : List IndexAtom :=
  as.filterMap (mapIndex f)

/-- Renaming keeps the atoms where each renamed slot holds its source slot's value. -/
theorem mapIndices_holds {as : List IndexAtom} {f : Nat → Option Nat} {ρ ρ' : Env} {h : Heap}
    (hf : ∀ s t, f s = some t → ρ' t = ρ s) (he : IndexHolds ε as ρ h) :
    IndexHolds ε (mapIndices f as) ρ' h := by
  intro a ha hc
  obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
  unfold mapIndex at hab
  split at hab
  · rename_i F hF hcb
    cases hab
    exact (IndexFact.holdsAt_mapM hF (fun s _ t ht => hf s t ht)).mpr (he b hb (by simp [hcb]))
  · rename_i F c hF hcb
    simp only [Option.map_eq_some_iff] at hab
    obtain ⟨t, ht, rfl⟩ := hab
    refine (IndexFact.holdsAt_mapM hF (fun s _ t ht => hf s t ht)).mpr (he b hb ?_)
    intro d hd
    rw [hcb] at hd
    cases hd
    rw [← hf c t ht]
    exact hc t rfl
  · cases hab

theorem empty (ρ h) : Holds {} ε ρ h :=
  ⟨holds_nil ρ h,by simp [ValueHolds],by simp [HeapLinks.Holds],HeapSeparation.empty_holds ρ,elemsHolds_nil ρ h,
    indexHolds_nil ρ h⟩

/-- A heap extension keeps an elements fact: the spine and every element
location lie in the old heap. -/
theorem elemsAt_extend {R : CallEffects.ElemPred} {r : Tm} {h : Heap} (vs : List Val)
    (he : CallEffects.ElemsAt R r h) : CallEffects.ElemsAt R r (h ++ vs) := by
  obtain ⟨s, ls, hs, hl, hall⟩ := he
  refine ⟨s, ls, hs, ?_, fun l hm => ?_⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hl).1]; exact hl
  · obtain ⟨v, hv, hr⟩ := hall l hm
    exact ⟨v, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]; exact hv, hr⟩

theorem elemsHolds_extend {as : List ElemAtom} {ρ h} (vs : List Val) (he : ElemsHolds as ρ h) :
    ElemsHolds as ρ (h ++ vs) := fun a ha hc => elemsAt_extend vs (he a ha hc)

/-- Atoms about slots past the pushed one. -/
def shiftElems (as : List ElemAtom) : List ElemAtom :=
  as.map fun a => { a with slot := a.slot + 1, cond := a.cond.map (· + 1) }

theorem shiftElems_holds {as : List ElemAtom} {ρ h v} (he : ElemsHolds as ρ h) :
    ElemsHolds (shiftElems as) (push v ρ) h := by
  intro a ha hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact he b hb fun c hc' => hc (c + 1) (by simp [hc'])

/-- Atoms about slots below the dropped slot 0, restated one lower. -/
def dropElems (as : List ElemAtom) : List ElemAtom :=
  (as.filter fun a => 0 < a.slot && a.cond.all (0 < ·)).map fun a =>
    { a with slot := a.slot - 1, cond := a.cond.map (· - 1) }

theorem dropElems_holds {as : List ElemAtom} {ρ h v} (he : ElemsHolds as (push v ρ) h) :
    ElemsHolds (dropElems as) ρ h := by
  intro a ha hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨hb, hp⟩ := List.mem_filter.mp hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at hp
  have hs : push v ρ b.slot = ρ (b.slot - 1) := by
    obtain ⟨i, hi⟩ : ∃ i, b.slot = i + 1 := ⟨b.slot - 1, by omega⟩
    rw [hi]; rfl
  have := he b hb fun c hc' => by
    have hc0 := hp.2 c hc'
    obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
    exact hc i (by simp [hc'])
  simpa [hs] using this

/-- A fresh allocation of several locations preserves every assertion about
existing cells and aliases. -/
theorem alloc_frames {k ρ h} (vs : List Val) (hk : Holds k ε ρ h) : Holds k ε ρ (h ++ vs) := by
  refine ⟨?_, hk.2.1, HeapLinks.alloc_frames vs hk.2.2.1, hk.2.2.2.1, elemsHolds_extend vs hk.2.2.2.2.1,
    indexHolds_extend vs hk.2.2.2.2.2⟩
  intro f hf
  obtain ⟨flds,c,oid,u,he,hr,hm⟩ := hk.1 f hf
  exact ⟨flds,c,oid,u,he,hr.alloc_frames vs,hm⟩

/-- What every one of several states establishes: a fact about a slot and
field each of them states, holding what any of them says it holds; the first's
links that appear verbatim in all the others; the separation pairs every
state justifies (`HeapSeparation.meet`). Used by the producer at a merge
that is not a cut, where no requirement is stated; every edge is still
checked, and each state's fact covers the union. Each join is widened
(`ValueSet.widen`), so a merge keeps at most 8 clauses per object. -/
def meet : List Knowledge → Knowledge
  | [] => {}
  | k :: ks =>
    let joined := fun (pick : Knowledge → Facts) =>
      (pick k).filterMap fun f =>
        let others := ks.map fun o => (pick o).filter fun g => g.slot == f.slot && g.field == f.field
        if others.all (!·.isEmpty) then
          some { f with contents := others.flatten.foldl (fun V g => if V = g.contents then V else (V.join g.contents).widen) f.contents }
        else none
    ⟨(joined (·.cells)).eraseDups, (joined (·.values)).eraseDups,
     let others := ks.map fun o => (Std.HashSet.ofList o.links : Std.HashSet HeapLinks.Link)
     k.links.filter (fun g => others.all (·.contains g)),
     HeapSeparation.meet (k.separation :: ks.map (·.separation)),
     k.elems.filter fun a => ks.all (·.elems.contains a),
     k.indices.filter fun a => ks.all (·.indices.contains a)⟩

/-- Whether a target atom follows from a source atom on an edge mapping `m`:
the source's slot holds the mapped target slot's value (`M`), its predicate
is within the target's, and its condition is none or the mapped one's. -/
def elemFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (s t : ElemAtom) : Bool :=
  (M (PointClaims.slot m t.slot)).contains s.slot && s.pred.le t.pred &&
    match s.cond, t.cond with
    | none, _ => true
    | some c, some c' => (M (PointClaims.slot m c')).contains c && s.negated == t.negated
    | some _, none => false

def elemsCheckBy (M : Nat → List Nat) (a b : List ElemAtom) (m : PointClaims.Mapping) : Bool :=
  b.all fun t => a.any fun s => elemFollows M m s t

theorem elemsCheckBy_sound {M : Nat → List Nat} {a b : List ElemAtom} {m ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hc : elemsCheckBy M a b m = true) (ha : ElemsHolds a ρ h) :
    ElemsHolds b (PointClaims.mapEnv m ρ) h := by
  intro t ht hcond
  obtain ⟨s, hs, hf⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc t ht)
  simp only [elemFollows, Bool.and_eq_true, List.contains_iff_mem] at hf
  obtain ⟨⟨hslot, hle⟩, hcd⟩ := hf
  have hsv : ρ s.slot = PointClaims.mapEnv m ρ t.slot := hM _ _ hslot
  have hsc : ∀ c, s.cond = some c → tagHolds .truthy (ρ c) = !s.negated := by
    intro c hc
    rw [hc] at hcd
    cases htc : t.cond with
    | none => rw [htc] at hcd; cases hcd
    | some c' =>
      rw [htc] at hcd
      simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcd
      rw [hM _ _ hcd.1, hcd.2]
      exact hcond c' htc
  have := ha s hs hsc
  rw [hsv] at this
  exact this.mono hle

/-- Whether a target term is a source one of the same kind and path, its slot
mapped to a slot whose value the source slot holds (`M`). -/
def termFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (s t : Term) : Bool :=
  s.kind == t.kind && s.path == t.path && s.atEntry == t.atEntry &&
    (if t.atEntry then s.slot == t.slot else (M (PointClaims.slot m t.slot)).contains s.slot)

theorem termFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {s t : Term} (hf : termFollows M m s t = true) :
    termValue ε ρ h s = termValue ε (PointClaims.mapEnv m ρ) h t := by
  obtain ⟨k, x, p, a⟩ := s
  obtain ⟨k', y, p', a'⟩ := t
  simp only [termFollows, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hx⟩ := hf
  cases a
  · simp only [Bool.false_eq_true, ite_false] at hx
    simp only [termValue, termAt, Bool.false_eq_true, ite_false, PointClaims.mapEnv,
      hM _ _ (List.contains_iff_mem.mp hx)]
  · simp only [ite_true, beq_iff_eq] at hx
    subst hx
    exact termValue_entry_invariant rfl

/-- Whether a target linear form is a source one, term by term (`termFollows`). -/
def termsFollow (M : Nat → List Nat) (m : PointClaims.Mapping) : Linear.Form Term → Linear.Form Term → Bool
  | [], [] => true
  | (x, c) :: t, (y, c') :: t' => c == c' && termFollows M m x y && termsFollow M m t t'
  | _, _ => false

def formFollows (M : Nat → List Nat) (m : PointClaims.Mapping) : Linear.Fact Term → Linear.Fact Term → Bool
  | .le F d, .le F' d' => d == d' && termsFollow M m F F'
  | .ne F d, .ne F' d' => d == d' && termsFollow M m F F'
  | _, _ => false

theorem termsFollow_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) :
    ∀ {F F' : Linear.Form Term}, termsFollow M m F F' = true →
      Linear.Form.eval (termValuation ε (PointClaims.mapEnv m ρ) h) F' = Linear.Form.eval (termValuation ε ρ h) F ∧
      ∀ y ∈ F'.map (·.1), ∃ x ∈ F.map (·.1), termValue ε ρ h x = termValue ε (PointClaims.mapEnv m ρ) h y := by
  intro F
  induction F with
  | nil => intro F' h; cases F' with
    | nil => exact ⟨rfl, by simp⟩
    | cons _ _ => simp [termsFollow] at h
  | cons p t ih =>
    intro F' hf
    obtain ⟨x, c⟩ := p
    cases F' with
    | nil => simp [termsFollow] at hf
    | cons q t' =>
      obtain ⟨y, c'⟩ := q
      simp only [termsFollow, Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨rfl, hx⟩, ht⟩ := hf
      obtain ⟨he, hv⟩ := ih ht
      have hxy := termFollows_sound (ε := ε) (h := h) hM hx
      refine ⟨?_, ?_⟩
      · simp only [Linear.Form.eval, he, termValuation, ← hxy]
      · intro z hz
        simp only [List.map_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨x, by simp, hxy⟩
        · obtain ⟨w, hw, hwz⟩ := hv z hz
          exact ⟨w, by simp [hw], hwz⟩

theorem formFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    {F F' : Linear.Fact Term} (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hf : formFollows M m F F' = true) :
    (F'.Holds (termValuation ε (PointClaims.mapEnv m ρ) h) ↔ F.Holds (termValuation ε ρ h)) ∧
      ∀ y ∈ F'.vars, ∃ x ∈ F.vars, termValue ε ρ h x = termValue ε (PointClaims.mapEnv m ρ) h y := by
  cases F <;> cases F' <;> simp only [formFollows, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at hf
  all_goals
    obtain ⟨rfl, ht⟩ := hf
    obtain ⟨he, hv⟩ := termsFollow_sound (h := h) hM ht
    exact ⟨by simp only [Linear.Fact.Holds, he], hv⟩

/-- Whether a target index shift is a source one under alias classes `M` and mapping `m`. -/
def shiftFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (sh sh' : IndexShift) : Bool :=
  sh.offset == sh'.offset && termsFollow M m sh.terms sh'.terms

theorem shiftFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {sh sh' : IndexShift} (hf : shiftFollows M m sh sh' = true) {i : Nat} :
    sh.eval ε ρ h i = sh'.eval ε (PointClaims.mapEnv m ρ) h i := by
  obtain ⟨ts, off⟩ := sh
  obtain ⟨ts', off'⟩ := sh'
  simp only [shiftFollows, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨rfl, ht⟩ := hf
  have haux : ∀ {F F' : Linear.Form Term}, termsFollow M m F F' = true →
      (F.all fun p => (termValue ε ρ h p.1).isSome) =
        (F'.all fun p => (termValue ε (PointClaims.mapEnv m ρ) h p.1).isSome) ∧
      Linear.Form.eval (termValuation ε ρ h) F =
        Linear.Form.eval (termValuation ε (PointClaims.mapEnv m ρ) h) F' := by
    intro F
    induction F with
    | nil => intro F' h'; cases F' <;> simp_all [termsFollow, Linear.Form.eval]
    | cons p rest ih =>
      intro F' h'
      obtain ⟨x, c⟩ := p
      cases F' with
      | nil => simp [termsFollow] at h'
      | cons q rest' =>
        obtain ⟨y, c'⟩ := q
        simp only [termsFollow, Bool.and_eq_true, beq_iff_eq] at h'
        obtain ⟨⟨rfl, hpx⟩, hr⟩ := h'
        have hv := termFollows_sound (ε := ε) (h := h) hM hpx
        obtain ⟨ha, he⟩ := ih hr
        simp only [List.all_cons, Linear.Form.eval, termValuation, hv, ha, he, and_self]
  obtain ⟨ha, he⟩ := haux ht
  simp only [IndexShift.eval, ha, he]

/-- Whether a target body variable is a source one: the index, the element,
an offset, a projection, a parallel-array projection, or a term `termFollows` relates. -/
def boundFollows (M : Nat → List Nat) (m : PointClaims.Mapping) : Bound → Bound → Bool
  | .index, .index => true
  | .elem, .elem => true
  | .offset d, .offset d' => d == d'
  | .project k p, .project k' p' => k == k' && p == p'
  | .parallel s p sh k ep, .parallel s' p' sh' k' ep' =>
    (M (PointClaims.slot m s')).contains s && p == p' && shiftFollows M m sh sh' && k == k' && ep == ep'
  | .free t, .free t' => termFollows M m t t'
  | _, _ => false

theorem boundFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {ls : List (Option Nat)} {i : Nat} {x y : Bound}
    (hf : boundFollows M m x y = true) : boundValue ε ρ h ls i x = boundValue ε (PointClaims.mapEnv m ρ) h ls i y := by
  cases x <;> cases y <;> simp only [boundFollows, Bool.false_eq_true] at hf
  · rfl
  · rfl
  · simp only [beq_iff_eq] at hf; subst hf; rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    rfl
  · simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hf
    obtain ⟨⟨⟨⟨hs, rfl⟩, hsh⟩, rfl⟩, rfl⟩ := hf
    simp only [boundValue, PointClaims.mapEnv, hM _ _ hs, shiftFollows_sound (ε := ε) hM hsh]
  · exact termFollows_sound (ε := ε) hM hf

theorem lookup_mem' {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: t, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      subst h
      have := LawfulBEq.eq_of_beq he
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem' h)

/-- Whether a target body fact is a source one: its variables, renamed to
the source's in order, give the source fact, each pair related by
`boundFollows`. -/
def bodyFactFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (F F' : LinearClause Bound) : Bool :=
  let ps := F'.vars.zip F.vars
  ps.all (fun (y, x) => boundFollows M m x y) && F'.mapVars (fun y => ps.lookup y) == some F

/-- Whether a target element guard target follows from a source one. -/
def elemTargetFollows (M : Nat → List Nat) (m : PointClaims.Mapping) : ElemTarget → ElemTarget → Bool
  | .self ep, .self ep' => ep == ep'
  | .parallel s p sh ep, .parallel s' p' sh' ep' =>
    (M (PointClaims.slot m s')).contains s && p == p' && shiftFollows M m sh sh' && ep == ep'
  | _, _ => false

theorem elemTargetFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {ls : List (Option Nat)} {i : Nat} {t t' : ElemTarget}
    (hf : elemTargetFollows M m t t' = true) :
    t.read ε ρ h ls i = t'.read ε (PointClaims.mapEnv m ρ) h ls i := by
  cases t <;> cases t' <;> simp only [elemTargetFollows, Bool.false_eq_true] at hf
  · simp only [beq_iff_eq] at hf; subst hf; rfl
  · simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hf
    obtain ⟨⟨⟨hs, rfl⟩, hsh⟩, rfl⟩ := hf
    simp only [ElemTarget.read, PointClaims.mapEnv, hM _ _ hs, shiftFollows_sound (ε := ε) hM hsh]

/-- Whether a target body clause follows from a source body clause. -/
def bodyClauseFollows (M : Nat → List Nat) (m : PointClaims.Mapping) : BodyClause → BodyClause → Bool
  | .clause F, .clause F' => bodyFactFollows M m F F'
  | .guarded t g B, .guarded t' g' B' =>
    elemTargetFollows M m t t' && g == g' && bodyClauseFollows M m B B'
  | .either A B, .either A' B' =>
    bodyClauseFollows M m A A' && bodyClauseFollows M m B B'
  | _, _ => false

theorem bodyClauseFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {ls : List (Option Nat)} {i : Nat} :
    ∀ {B B' : BodyClause}, bodyClauseFollows M m B B' = true →
      B.HoldsAt ε ρ h ls i → B'.HoldsAt ε (PointClaims.mapEnv m ρ) h ls i
  | .clause F, .clause F', hm, hF => by
    simp only [bodyClauseFollows, bodyFactFollows, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hm
    obtain ⟨hps, hmap⟩ := hm
    refine (LinearClause.holdsAt_mapVars hmap fun y _ x hx => ?_).mp hF
    exact boundFollows_sound hM (hps _ (lookup_mem' hx))
  | .guarded t g B, .guarded t' g' B', hm, hB => by
    simp only [bodyClauseFollows, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨ht, rfl⟩, hB'⟩ := hm
    have hep : t'.ownElement = t.ownElement := by
      cases t <;> cases t' <;> simp_all [elemTargetFollows, ElemTarget.ownElement]
    have htr := elemTargetFollows_sound (ε := ε) (h := h) (ls := ls) (i := i) hM ht
    rcases hB with ⟨w, hw, hg⟩ | ⟨hp, hb⟩
    · exact .inl ⟨w, htr.symm.trans hw, hg⟩
    · exact .inr ⟨fun hne => let ⟨w, hw⟩ := hp (hep ▸ hne); ⟨w, htr.symm.trans hw⟩,
        bodyClauseFollows_sound hM hB' hb⟩
  | .either A B, .either A' B', hm, hB => by
    simp only [bodyClauseFollows, Bool.and_eq_true] at hm
    exact hB.imp (bodyClauseFollows_sound hM hm.1) (bodyClauseFollows_sound hM hm.2)
  | .clause _, .guarded _ _ _, hm, _ | .guarded _ _ _, .clause _, hm, _
  | .clause _, .either _ _, hm, _ | .either _ _, .clause _, hm, _
  | .guarded _ _ _, .either _ _, hm, _ | .either _ _, .guarded _ _ _, hm, _ => by
    simp [bodyClauseFollows] at hm

def indexBoundFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (b b' : IndexBound) : Bool :=
  b.offset == b'.offset && match b.base, b'.base with
    | none, none => true
    | some t, some t' => termFollows M m t t'
    | _, _ => false

theorem indexBoundFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {b b' : IndexBound} (hf : indexBoundFollows M m b b' = true) :
    b'.eval ε (PointClaims.mapEnv m ρ) h = b.eval ε ρ h := by
  simp only [indexBoundFollows, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨hoff, hbase⟩ := hf
  cases b with
  | mk bs o =>
    cases b' with
    | mk bs' o' =>
      simp only at hoff hbase; subst hoff
      cases bs <;> cases bs'
      · rfl
      · cases hbase
      · cases hbase
      · simp only [IndexBound.eval, termFollows_sound hM hbase]

/-- Whether a target fact follows from a source fact on an edge mapping `m`:
each slot of the source's holds the value of the mapped target slot (`M`). -/
def factFollows (M : Nat → List Nat) (m : PointClaims.Mapping) : IndexFact → IndexFact → Bool
  | .index k, .index k' => (M (PointClaims.slot m k')).contains k
  | .length x n, .length x' n' =>
    (M (PointClaims.slot m x')).contains x && (M (PointClaims.slot m n')).contains n
  | .bound x k st, .bound x' k' st' =>
    (M (PointClaims.slot m x')).contains x && (M (PointClaims.slot m k')).contains k && (st || !st')
  | .int k, .int k' => (M (PointClaims.slot m k')).contains k
  | .pastSafe k, .pastSafe k' => (M (PointClaims.slot m k')).contains k
  | .linear F, .linear F' => formFollows M m F F'
  | .element v x k, .element v' x' k' =>
    (M (PointClaims.slot m v')).contains v && (M (PointClaims.slot m x')).contains x &&
      shiftFollows M m k k'
  | .fieldRead v o fld, .fieldRead v' o' fld' =>
    fld == fld' && (M (PointClaims.slot m v')).contains v && (M (PointClaims.slot m o')).contains o
  | .every s p st0 st1 b, .every s' p' st0' st1' b' =>
    (M (PointClaims.slot m s')).contains s && p == p' &&
      indexBoundFollows M m st0 st0' && indexBoundFollows M m st1 st1' &&
      b'.all fun F' => b.any fun F => bodyClauseFollows M m F F'
  | .atIndex s p idx g b, .atIndex s' p' idx' g' b' =>
    (M (PointClaims.slot m s')).contains s && p == p' && shiftFollows M m idx idx' &&
      (g == g' || g.isNone) && bodyFactFollows M m b b'
  | .apart a p b q, .apart a' p' b' q' =>
    (M (PointClaims.slot m a')).contains a && p == p' && (M (PointClaims.slot m b')).contains b && q == q' ||
      (M (PointClaims.slot m a')).contains b && p' == q && (M (PointClaims.slot m b')).contains a && q' == p
  | .spineApart a p b q, .spineApart a' p' b' q' =>
    (M (PointClaims.slot m a')).contains a && p == p' && (M (PointClaims.slot m b')).contains b && q == q' ||
      (M (PointClaims.slot m a')).contains b && p' == q && (M (PointClaims.slot m b')).contains a && q' == p
  | .elemSpineApart a p b q, .elemSpineApart a' p' b' q' =>
    (M (PointClaims.slot m a')).contains a && p == p' && (M (PointClaims.slot m b')).contains b && q == q'
  | .bufferApart a p b q, .bufferApart a' p' b' q' =>
    (M (PointClaims.slot m a')).contains a && p == p' && (M (PointClaims.slot m b')).contains b && q == q' ||
      (M (PointClaims.slot m a')).contains b && p' == q && (M (PointClaims.slot m b')).contains a && q' == p
  | .same a b, .same a' b' =>
    (M (PointClaims.slot m a')).contains a && (M (PointClaims.slot m b')).contains b ||
      (M (PointClaims.slot m a')).contains b && (M (PointClaims.slot m b')).contains a
  | .guarded s p g B, .guarded s' p' g' B' =>
    (M (PointClaims.slot m s')).contains s && p == p' && g == g' && factFollows M m B B'
  | .either A B, .either A' B' =>
    (factFollows M m A A' && factFollows M m B B') ||
      (factFollows M m A B' && factFollows M m B A')
  | _, _ => false

/-- A quantified fact holds at an edge's target where the source's holds:
its array, its bound and its body's terms, renamed by the edge, denote the
same (`factFollows`). -/
theorem every_follows {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {s s' : Nat} {p : List String} {st0 st0' st1 st1' : IndexBound}
    {b b' : List BodyClause} (hs : (M (PointClaims.slot m s')).contains s = true)
    (hst0 : indexBoundFollows M m st0 st0' = true) (hst1 : indexBoundFollows M m st1 st1' = true)
    (hb : b'.all (fun F' => b.any fun F => bodyClauseFollows M m F F') = true)
    (hF : (IndexFact.every s p st0 st1 b).HoldsAt ε ρ h) :
    (IndexFact.every s' p st0' st1' b').HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  obtain ⟨w, sto, ls, m0, n, hw, hsto, hls, hm0, hn, hall⟩ := hF
  have hs' : PointClaims.mapEnv m ρ s' = ρ s := (hM _ _ (List.contains_iff_mem.mp hs)).symm
  refine ⟨w, sto, ls, m0, n, by rw [hs']; exact hw, hsto, hls,
    by rw [indexBoundFollows_sound hM hst0]; exact hm0,
    by rw [indexBoundFollows_sound hM hst1]; exact hn,
    fun i hlo hi F' hF' => ?_⟩
  obtain ⟨F, hF, hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb F' hF')
  exact bodyClauseFollows_sound hM hm (hall i hlo hi F hF)

theorem atIndex_follows {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {s s' : Nat} {p : List String} {idx idx' : IndexShift}
    {g g' : Option GuardTag} {b b' : LinearClause Bound}
    (hs : (M (PointClaims.slot m s')).contains s = true) (hidx : shiftFollows M m idx idx' = true)
    (hg : (g == g' || g.isNone) = true) (hb : bodyFactFollows M m b b' = true)
    (hF : (IndexFact.atIndex s p idx g b).HoldsAt ε ρ h) :
    (IndexFact.atIndex s' p idx' g' b').HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  obtain ⟨w, sto, ls, i, hw, hsto, hls, hi, hlt, hrest⟩ := hF
  have hs' : PointClaims.mapEnv m ρ s' = ρ s := (hM _ _ (List.contains_iff_mem.mp hs)).symm
  simp only [bodyFactFollows, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hb
  obtain ⟨hps, hmap⟩ := hb
  have hbody : b.HoldsAt (boundValue ε ρ h ls i) → b'.HoldsAt (boundValue ε (PointClaims.mapEnv m ρ) h ls i) := fun hB => by
    refine (LinearClause.holdsAt_mapVars hmap fun y _ x hx => ?_).mp hB
    exact boundFollows_sound hM (hps _ (lookup_mem' hx))
  refine ⟨w, sto, ls, i, by rw [hs']; exact hw, hsto, hls, by rw [← shiftFollows_sound hM hidx]; exact hi, hlt, ?_⟩
  cases g with
  | none =>
    cases g' with
    | none => exact hbody hrest
    | some _ => exact .inr (.inr (hbody hrest))
  | some tg =>
    simp only [Bool.or_eq_true, beq_iff_eq, Option.isNone_some, Bool.false_eq_true, or_false] at hg
    subst hg
    exact hrest.imp id (Or.imp id hbody)

theorem factFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {s t : IndexFact} {ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hf : factFollows M m s t = true) (hs : s.HoldsAt ε ρ h) :
    t.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  induction s generalizing t with
  | guarded s0 p0 g0 B ih =>
    cases t <;> simp only [factFollows, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, reduceCtorEq] at hf
    rename_i s1 p1 g1 B'
    obtain ⟨⟨⟨hm, rfl⟩, rfl⟩, hB⟩ := hf
    obtain ⟨v, hv, hor⟩ := hs
    refine ⟨v, by simpa only [PointClaims.mapEnv, hM _ _ hm] using hv, ?_⟩
    exact hor.imp id (ih hB)
  | either A B ihA ihB =>
    cases t <;> simp only [factFollows, Bool.or_eq_true, Bool.and_eq_true, reduceCtorEq] at hf
    rcases hf with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact hs.imp (ihA hA) (ihB hB)
    · exact hs.elim (fun h => .inr (ihA hA h)) (fun h => .inl (ihB hB h))
  | _ => ?_
  all_goals cases t <;> simp only [factFollows, Bool.and_eq_true, List.contains_iff_mem, reduceCtorEq] at hf
  · rename_i k k'
    simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ hf] using hs
  · rename_i x n x' n'
    simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ hf.1, hM _ _ hf.2] using hs
  · rename_i x k st x' k' st'
    obtain ⟨⟨hx, hk⟩, hst⟩ := hf
    obtain ⟨s, ls, b, i, hs', hl, hb, hi, hle⟩ := hs
    refine ⟨s, ls, b, i, by simpa only [PointClaims.mapEnv, hM _ _ hx] using hs', hl,
      by simpa only [PointClaims.mapEnv, hM _ _ hk] using hb, hi, ?_⟩
    cases st <;> cases st' <;> simp_all <;> omega
  · rename_i k k'
    simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ hf] using hs
  · rename_i k k'
    simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ hf] using hs
  · rename_i F F'
    obtain ⟨hh, hv⟩ := formFollows_sound (h := h) hM hf
    refine ⟨fun y hy => ?_, hh.mpr hs.2⟩
    obtain ⟨x, hx, hxy⟩ := hv y hy
    have := hs.1 x hx
    rw [hxy] at this
    exact this
  · rename_i v x k v' x' k'
    obtain ⟨⟨hv, hx⟩, hk⟩ := hf
    simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ hv, hM _ _ hx,
      ← shiftFollows_sound (ε := ε) hM hk] using hs
  · rename_i v o fld v' o' fld'
    simp only [beq_iff_eq] at hf
    obtain ⟨⟨rfl, hv⟩, ho⟩ := hf
    simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ hv, hM _ _ ho] using hs
  · rename_i s0 p0 st0 st1 b s1 p1 st0' st1' b'
    obtain ⟨⟨⟨⟨hs0, hp⟩, hst0⟩, hst1⟩, hb⟩ := hf
    simp only [beq_iff_eq] at hp
    subst hp
    exact every_follows hM (List.contains_iff_mem.mpr hs0) hst0 hst1 hb hs
  · rename_i s0 p0 idx g b s1 p1 idx' g' b'
    obtain ⟨⟨⟨⟨hs0, hp⟩, hidx⟩, hg⟩, hb⟩ := hf
    simp only [beq_iff_eq] at hp
    subst hp
    exact atIndex_follows hM (List.contains_iff_mem.mpr hs0) hidx hg hb hs
  · rename_i a p b q a' p' b' q'
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hf
    rcases hf with ⟨⟨⟨ha, rfl⟩, hb⟩, rfl⟩ | ⟨⟨⟨ha, rfl⟩, hb⟩, rfl⟩
    · simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ ha, hM _ _ hb] using hs
    · simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ ha, hM _ _ hb] using
        PathRegionsApart.symm hs
  · rename_i a p b q a' p' b' q'
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hf
    rcases hf with ⟨⟨⟨ha, rfl⟩, hb⟩, rfl⟩ | ⟨⟨⟨ha, rfl⟩, hb⟩, rfl⟩
    · simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ ha, hM _ _ hb] using hs
    · simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ ha, hM _ _ hb] using
        PathSpinesApart.symm hs
  · rename_i a p b q a' p' b' q'
    simp only [beq_iff_eq] at hf
    obtain ⟨⟨⟨ha, rfl⟩, hb⟩, rfl⟩ := hf
    simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ ha, hM _ _ hb] using hs
  · rename_i a p b q a' p' b' q'
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hf
    rcases hf with ⟨⟨⟨ha, rfl⟩, hb⟩, rfl⟩ | ⟨⟨⟨ha, rfl⟩, hb⟩, rfl⟩
    · simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ ha, hM _ _ hb] using hs
    · simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ ha, hM _ _ hb] using
        PathBuffersApart.symm hs
  · rename_i a b a' b'
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hf
    rcases hf with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ ha, hM _ _ hb] using hs
    · simpa only [IndexFact.HoldsAt, PointClaims.mapEnv, hM _ _ ha, hM _ _ hb] using hs.symm

/-- Whether a source atom's condition holds wherever a target's does: the
source is unconditional, or conditional on a slot of the class of the
target's condition slot (`M`), at the same answer. -/
def condFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (s t : IndexAtom) : Bool :=
  match s.cond, t.cond with
  | none, _ => true
  | some c, some c' => (M (PointClaims.slot m c')).contains c && s.negated == t.negated
  | some _, none => false

/-- A source atom whose condition `condFollows` the target's holds wherever
the target's condition does. -/
theorem condFollows_cond {M : Nat → List Nat} {m : PointClaims.Mapping} {s t : IndexAtom} {ρ : Env}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hcd : condFollows M m s t = true)
    (hcond : ∀ c, t.cond = some c → tagHolds .truthy (PointClaims.mapEnv m ρ c) = !t.negated) :
    ∀ c, s.cond = some c → tagHolds .truthy (ρ c) = !s.negated := by
  intro c hc
  unfold condFollows at hcd
  rw [hc] at hcd
  cases htc : t.cond with
  | none => rw [htc] at hcd; cases hcd
  | some c' =>
    rw [htc] at hcd
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcd
    rw [hM _ _ hcd.1, hcd.2]
    exact hcond c' htc

/-- Whether a target atom follows from a source atom: its fact follows, and its
condition is none or the mapped one's, at the same answer. -/
def indexFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (s t : IndexAtom) : Bool :=
  factFollows M m s.fact t.fact && condFollows M m s t

/-- A spine's length lies between `0` and `maxArrayLength`. -/
def lengthRange (t : Term) : List (Linear.Fact Term) :=
  [.le [(t, -1)] 0, .le [(t, 1)] (maxArrayLength : Int)]

/-- A typed array's length, and a string's, lies between `0` and
`2^53 - 1`, a safe integer. -/
def viewRange (t : Term) : List (Linear.Fact Term) :=
  [.le [(t, -1)] 0, .le [(t, 1)] (2 ^ 53 - 1)]

/-- A safe integer lies between `-(2^53 - 1)` and `2^53 - 1`. -/
def valueRange (t : Term) : List (Linear.Fact Term) :=
  [.le [(t, -1)] (2 ^ 53 - 1), .le [(t, 1)] (2 ^ 53 - 1)]

/-- The range of a masked 32-bit integer `0 ≤ t ≤ m`. -/
def bitMaskRange (t : Term) (m : Nat) : List (Linear.Fact Term) :=
  if m < 2 ^ 31 then [.le [(t, -1)] 0, .le [(t, 1)] (m : Int)] else []

/-- The range a term's kind gives it: a length's, a typed-array length's, a
string's length's, or a bitmask's, none of a value, whose range the entailment
reads apart (`valueRanges`). -/
def termRange (t : Term) : List (Linear.Fact Term) :=
  match t.kind with
  | .length => lengthRange t
  | .view | .strLength => viewRange t
  | .bitMask m => bitMaskRange t m
  | .value => []

/-- The linear facts a fact states: a linear fact itself, with the range of
each length and typed-array length it names; a length atom `length(x, n)` as the
equality of `n`'s value with `x`'s length, with its range. -/
def factLinear : IndexFact → List (Linear.Fact Term)
  | .linear F => F :: F.vars.flatMap termRange
  | .length x n => .le [(.value n, 1), (.length x, -1)] 0 :: .le [(.value n, -1), (.length x, 1)] 0 :: lengthRange (.length x)
  | _ => []

/-- The linear facts the unconditional atoms state. -/
def linearRaw (as : List IndexAtom) : List (Linear.Fact Term) :=
  as.flatMap fun a => if a.cond.isNone then factLinear a.fact else []

/-- The linear facts the unconditional atoms state, each once. -/
def linearFacts (as : List IndexAtom) : List (Linear.Fact Term) :=
  (linearRaw as).eraseDups

/-- `linearFacts` deduplicated by hashing (`Linear.dedupHash_eq`). -/
def linearFactsHash (as : List IndexAtom) : List (Linear.Fact Term) :=
  Linear.dedupHash (linearRaw as)

@[csimp] theorem linearFacts_eq_hash : @linearFacts = @linearFactsHash := by
  funext as; simp only [linearFacts, linearFactsHash, Linear.dedupHash_eq]

/-- Whether an unconditional atom states that the slot `s` holds a safe integer. -/
def intSlot (as : List IndexAtom) (s : Nat) : Bool :=
  as.any fun a => a.cond.isNone && match a.fact with
    | .int k => k == s
    | .length _ n => n == s
    | .linear F => F.vars.contains (.value s)
    | _ => false

/-- Whether an index fact is syntactically unsatisfiable (`0 ≤ d` with `d < 0`,
`0 ≠ 0`, or a disjunction of unsatisfiable facts). -/
def impossibleFact : IndexFact → Bool
  | .linear (.le [] d) => decide (d < 0)
  | .linear (.ne [] 0) => true
  | .either a b => impossibleFact a && impossibleFact b
  | _ => false

theorem impossibleFact_sound {F : IndexFact} {ρ : Env} {h : Heap}
    (hi : impossibleFact F = true) : ¬ F.HoldsAt ε ρ h := by
  induction F with
  | linear L =>
    cases L with
    | le fs d =>
      cases fs with
      | nil =>
        simp only [impossibleFact, decide_eq_true_eq] at hi
        intro hF; have := hF.2; simp [Linear.Fact.Holds, Linear.Form.eval] at this; omega
      | cons _ _ => simp [impossibleFact] at hi
    | ne fs d =>
      cases fs with
      | nil =>
        cases d with
        | ofNat n =>
          cases n with
          | zero => intro hF; have := hF.2; simp [Linear.Fact.Holds, Linear.Form.eval] at this
          | succ _ => cases hi
        | negSucc _ => cases hi
      | cons _ _ => cases hi
  | either a b iha ihb =>
    simp only [impossibleFact, Bool.and_eq_true] at hi
    intro hF; exact hF.elim (iha hi.1) (ihb hi.2)
  | _ => cases hi

/-- The slot guard tags an unconditional index fact directly witnesses: an
impossible-body guard (`guarded s [] g B` with `impossibleFact B`) witnesses `g`
on slot `s`, and any fact whose satisfaction requires slot `s` to denote a number,
string, array, typed array, or object witnesses `.notNull` and `.notUndef`. -/
def atomGuardTags : IndexFact → List (Nat × GuardTag)
  | .guarded s [] g B => if impossibleFact B then [(s, g)] else []
  | .linear F => (F.vars.filter (!·.atEntry)).flatMap fun tm => [(tm.slot, .notNull), (tm.slot, .notUndef)]
  | .length x _ | .bound x _ _ | .int x | .index x | .pastSafe x
  | .fieldRead _ x _ | .every x _ _ _ _ | .atIndex x _ _ _ _ | .element _ x _ =>
    [(x, .notNull), (x, .notUndef)]
  | _ => []

/-- Allocation-free membership check for `atomGuardTags`. -/
def atomHasGuardTag : IndexFact → Nat → GuardTag → Bool
  | .guarded x [] g B, s, t => x == s && g == t && impossibleFact B
  | .linear F, s, .notNull | .linear F, s, .notUndef =>
    F.vars.any fun tm => !tm.atEntry && tm.slot == s
  | .length x _, s, .notNull | .length x _, s, .notUndef
  | .bound x _ _, s, .notNull | .bound x _ _, s, .notUndef
  | .int x, s, .notNull | .int x, s, .notUndef
  | .index x, s, .notNull | .index x, s, .notUndef
  | .pastSafe x, s, .notNull | .pastSafe x, s, .notUndef
  | .fieldRead _ x _, s, .notNull | .fieldRead _ x _, s, .notUndef
  | .every x _ _ _ _, s, .notNull | .every x _ _ _ _, s, .notUndef
  | .atIndex x _ _ _ _, s, .notNull | .atIndex x _ _ _ _, s, .notUndef
  | .element _ x _, s, .notNull | .element _ x _, s, .notUndef => x == s
  | _, _, _ => false

/-- Whether an index fact can witness a guard tag for any slot (an O(1)
filter for `PromiseCalls.intAtoms`). -/
def atomMayHaveGuardTag : IndexFact → Bool
  | .guarded _ [] _ B => impossibleFact B
  | .linear _ | .length _ _ | .bound _ _ _ | .int _ | .index _ | .pastSafe _
  | .fieldRead _ _ _ | .every _ _ _ _ _ | .atIndex _ _ _ _ _ | .element _ _ _ => true
  | _ => false

theorem atomMayHaveGuardTag_of_has {F : IndexFact} {s : Nat} {t : GuardTag}
    (h : atomHasGuardTag F s t = true) : atomMayHaveGuardTag F = true := by
  cases F with
  | guarded x p g B =>
    cases p with
    | nil =>
      simp only [atomHasGuardTag, Bool.and_eq_true] at h
      exact h.2
    | cons _ _ => simp [atomHasGuardTag] at h
  | linear _ | length _ _ | bound _ _ _ | int _ | index _ | pastSafe _
  | fieldRead _ _ _ | every _ _ _ _ _ | atIndex _ _ _ _ _ | element _ _ _ => rfl
  | either _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ =>
    simp [atomHasGuardTag] at h

/-- Whether an unconditional atom in `as` witnesses `t.holds (ρ s)`. -/
def slotGuardTag (as : List IndexAtom) (s : Nat) (t : GuardTag) : Bool :=
  as.any fun a => a.cond.isNone && atomHasGuardTag a.fact s t

private theorem termAt_ne_nullish {ρ : Env} {h : Heap} {t : Term}
    (hs : (termAt ρ h t).isSome) : ρ t.slot ≠ .nul ∧ ρ t.slot ≠ .undef := by
  unfold termAt at hs
  cases hp : t.path with
  | nil =>
    rw [hp] at hs
    simp only [readPath, Option.bind_some] at hs
    cases hk : t.kind <;> cases hv : ρ t.slot <;>
      simp [hk, hv, kindValue, intValue, lengthOf, Footprints.spineOf, Footprints.fieldsOf,
        viewLengthOf, strLengthOf, bitMaskOf] at hs ⊢
  | cons f rest =>
    rw [hp] at hs
    cases hv : ρ t.slot <;> simp [hv, readPath] at hs ⊢

private theorem readPath_elementsOf_ne_nullish {h : Heap} {v w : Val} {p : List String} {st : Nat}
    (hp : readPath h v p = some w) (he : elementsOf w = some st) : v ≠ .nul ∧ v ≠ .undef := by
  cases p with
  | nil =>
    simp only [readPath, Option.some.injEq] at hp; subst hp
    cases v <;> simp [elementsOf] at he ⊢
  | cons f rest =>
    cases v <;> simp [readPath] at hp ⊢

theorem atomGuardTags_sound {F : IndexFact} {s : Nat} {t : GuardTag} {ρ : Env} {h : Heap}
    (hF : F.HoldsAt ε ρ h) (hm : (s, t) ∈ atomGuardTags F) : t.holds (ρ s) := by
  cases F with
  | guarded x p g B =>
    cases p with
    | nil =>
      simp only [atomGuardTags] at hm
      split at hm
      · rename_i himp
        simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        obtain ⟨v, hv, hor⟩ := hF
        simp only [readGuard, Option.some.injEq] at hv; subst hv
        exact hor.elim id fun hB => (impossibleFact_sound himp hB).elim
      · cases hm
    | cons _ _ => simp [atomGuardTags] at hm
  | linear L =>
    simp only [atomGuardTags, List.mem_flatMap, List.mem_filter, Bool.not_eq_true',
      List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨tm, ⟨htm, hat⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hm
    · have htv := hF.1 tm htm
      simp only [termValue, hat, Bool.false_eq_true, ite_false] at htv
      exact (termAt_ne_nullish htv).1
    · have htv := hF.1 tm htm
      simp only [termValue, hat, Bool.false_eq_true, ite_false] at htv
      exact (termAt_ne_nullish htv).2
  | length x n =>
    simp only [atomGuardTags, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨_, _, hsp, -⟩ := hF
    have hne : ρ x ≠ .nul ∧ ρ x ≠ .undef := by
      cases hv : ρ x <;> simp [hv, Footprints.spineOf, Footprints.fieldsOf] at hsp ⊢
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne.1
    · exact hne.2
  | bound x k st =>
    simp only [atomGuardTags, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨_, _, _, _, hsp, -⟩ := hF
    have hne : ρ x ≠ .nul ∧ ρ x ≠ .undef := by
      cases hv : ρ x <;> simp [hv, Footprints.spineOf, Footprints.fieldsOf] at hsp ⊢
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne.1
    · exact hne.2
  | int x =>
    simp only [atomGuardTags, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    have hne : ρ x ≠ .nul ∧ ρ x ≠ .undef := by
      cases hv : ρ x <;> simp [hv, IndexFact.HoldsAt, intValue] at hF ⊢
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne.1
    · exact hne.2
  | index x =>
    simp only [atomGuardTags, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨_, _, hv, -⟩ := hF
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [GuardTag.holds, hv]
  | pastSafe x =>
    simp only [atomGuardTags, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [GuardTag.holds, IndexFact.HoldsAt] at hF ⊢ <;> simp [hF]
  | fieldRead v o fld =>
    simp only [atomGuardTags, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    have hne : ρ o ≠ .nul ∧ ρ o ≠ .undef := by
      cases hv : ρ o <;> simp [hv, IndexFact.HoldsAt, readPath] at hF ⊢
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne.1
    · exact hne.2
  | every x p start stop body =>
    simp only [atomGuardTags, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨w, st, _, _, _, hp, he, -⟩ := hF
    have hne := readPath_elementsOf_ne_nullish hp he
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne.1
    · exact hne.2
  | atIndex x p idx g body =>
    simp only [atomGuardTags, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨w, st, _, _, hp, he, -⟩ := hF
    have hne := readPath_elementsOf_ne_nullish hp he
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne.1
    · exact hne.2
  | element v x idx =>
    simp only [atomGuardTags, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨st, _, _, he, -⟩ := hF
    have hne := readPath_elementsOf_ne_nullish (h := h) (p := []) rfl he
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne.1
    · exact hne.2
  | either _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ =>
    simp [atomGuardTags] at hm

theorem atomHasGuardTag_mem {F : IndexFact} {s : Nat} {t : GuardTag}
    (hm : atomHasGuardTag F s t = true) : (s, t) ∈ atomGuardTags F := by
  cases F with
  | guarded x p g B =>
    cases p with
    | nil =>
      simp only [atomHasGuardTag, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨rfl, rfl⟩, himp⟩ := hm
      simp [atomGuardTags, himp]
    | cons _ _ => simp [atomHasGuardTag] at hm
  | linear L =>
    cases t with
    | notNull | notUndef =>
      simp only [atomHasGuardTag, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨tm, htm, hat, rfl⟩ := hm
      simp only [atomGuardTags, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨tm, ⟨htm, hat⟩, by simp⟩
    | _ => simp [atomHasGuardTag] at hm
  | length x _ | bound x _ _ | int x | index x | pastSafe x
  | fieldRead _ x _ | every x _ _ _ _ | atIndex x _ _ _ _ | element _ x _ =>
    cases t with
    | notNull | notUndef =>
      simp only [atomHasGuardTag, beq_iff_eq] at hm
      subst hm; simp [atomGuardTags]
    | _ => simp [atomHasGuardTag] at hm
  | either _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ =>
    simp [atomHasGuardTag] at hm

theorem slotGuardTag_sound {as : List IndexAtom} {s : Nat} {t : GuardTag} {ρ : Env} {h : Heap}
    (ha : IndexHolds ε as ρ h) (ht : slotGuardTag as s t = true) : t.holds (ρ s) := by
  simp only [slotGuardTag, List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at ht
  obtain ⟨a, haa, hcond, hm⟩ := ht
  exact atomGuardTags_sound (ha a haa fun b hb => by rw [hcond] at hb; cases hb) (atomHasGuardTag_mem hm)

/-- A non-empty guard path witnessed directly by an impossible-body guarded fact
(`guarded s p g B` with `!p.isEmpty` and `impossibleFact B`). -/
def atomPathGuardTag : IndexFact → Option (Nat × List String × GuardTag)
  | .guarded s p g B => if !p.isEmpty && impossibleFact B then some (s, p, g) else none
  | _ => none

theorem atomPathGuardTag_sound {F : IndexFact} {s : Nat} {p : List String} {t : GuardTag} {ρ : Env} {h : Heap}
    (hF : F.HoldsAt ε ρ h) (hm : atomPathGuardTag F = some (s, p, t)) :
    ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v := by
  cases F with
  | guarded x q g B =>
    simp only [atomPathGuardTag] at hm
    split at hm
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      obtain ⟨v, hv, hor⟩ := hF
      exact ⟨v, hv, hor.elim id fun hB => (impossibleFact_sound (Bool.and_eq_true_iff.mp hc).2 hB).elim⟩
    · cases hm
  | _ => simp [atomPathGuardTag] at hm

/-- Whether an unconditional atom states that a term denotes an integer: a
linear fact names it; a slot's value, where an atom states the slot a safe
integer (`intSlot`); a slot's length, where a length atom names it. -/
def termDefined (as : List IndexAtom) (t : Term) : Bool :=
  (!t.atEntry && t.path.isEmpty && match t.kind with
    | .value => intSlot as t.slot
    | .bitMask m => decide (m < 2 ^ 31) && intSlot as t.slot
    | .length => as.any fun a => a.cond.isNone && match a.fact with
      | .length y _ => y == t.slot
      | _ => false
    | .view | .strLength => false) ||
  as.any fun a => a.cond.isNone && match a.fact with
    | .linear F => F.vars.contains t
    | _ => false

theorem intValue_length {ls : List (Option Nat)} (hm : ls.length ≤ maxArrayLength) :
    intValue (.num (bitsOfNat ls.length)) = some (ls.length : Int) :=
  intValue_num ⟨by simp [maxArrayLength] at hm ⊢; omega, .inl ⟨by omega, by simp⟩⟩

theorem lengthRange_holds {ρ h} {t : Term} (hk : t.kind = .length) (hx : (termValue ε ρ h t).isSome) :
    ∀ F ∈ lengthRange t, F.Holds (termValuation ε ρ h) := by
  obtain ⟨H, v, n, hkv, hn⟩ := termValue_kind hx
  rw [hk] at hkv
  obtain ⟨s, ls, -, -, rfl, hm⟩ := lengthOf_spine (h := H) (v := v) hkv
  have hv : termValuation ε ρ h t = ls.length := by simp [termValuation, hn]
  have hm' : (ls.length : Int) ≤ (maxArrayLength : Int) := by exact_mod_cast hm
  intro F hF
  simp only [lengthRange, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;> simp only [Linear.Fact.Holds, Linear.Form.eval, hv] <;> omega

theorem viewRange_holds {ρ h} {t : Term} (hk : t.kind = .view) (hx : (termValue ε ρ h t).isSome) :
    ∀ F ∈ viewRange t, F.Holds (termValuation ε ρ h) := by
  obtain ⟨H, v, n, hkv, hn⟩ := termValue_kind hx
  rw [hk] at hkv
  obtain ⟨h0, h1⟩ := viewLengthOf_range (v := v) hkv
  have hv : termValuation ε ρ h t = n := by simp [termValuation, hn]
  intro F hF
  simp only [viewRange, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;> simp only [Linear.Fact.Holds, Linear.Form.eval, hv] <;> omega

theorem strRange_holds {ρ h} {t : Term} (hk : t.kind = .strLength) (hx : (termValue ε ρ h t).isSome) :
    ∀ F ∈ viewRange t, F.Holds (termValuation ε ρ h) := by
  obtain ⟨H, v, n, hkv, hn⟩ := termValue_kind hx
  rw [hk] at hkv
  obtain ⟨h0, h1⟩ := strLengthOf_range (v := v) hkv
  have hv : termValuation ε ρ h t = n := by simp [termValuation, hn]
  intro F hF
  simp only [viewRange, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;> simp only [Linear.Fact.Holds, Linear.Form.eval, hv] <;> omega

theorem valueRange_holds {ρ h} {t : Term} (hk : t.kind = .value) (hx : (termValue ε ρ h t).isSome) :
    ∀ F ∈ valueRange t, F.Holds (termValuation ε ρ h) := by
  obtain ⟨H, v, n, hkv, hn⟩ := termValue_kind hx
  rw [hk] at hkv
  obtain ⟨b, -, hs, -⟩ := intValue_safe hkv
  have hv : termValuation ε ρ h t = n := by simp [termValuation, hn]
  intro F hF
  simp only [valueRange, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;> simp only [Linear.Fact.Holds, Linear.Form.eval, hv] <;> omega

theorem bitMaskRange_holds {ρ h} {t : Term} {m : Nat} (hk : t.kind = .bitMask m) (hx : (termValue ε ρ h t).isSome) :
    ∀ F ∈ bitMaskRange t m, F.Holds (termValuation ε ρ h) := by
  obtain ⟨H, v, n, hkv, hn⟩ := termValue_kind hx
  rw [hk] at hkv
  obtain ⟨h0, h1, hm⟩ := bitMaskOf_range (v := v) hkv
  have hv : termValuation ε ρ h t = n := by simp [termValuation, hn]
  intro F hF
  simp only [bitMaskRange, hm, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;> simp only [Linear.Fact.Holds, Linear.Form.eval, hv] <;> omega

theorem termRange_holds {ρ h} {t : Term} (hx : (termValue ε ρ h t).isSome) :
    ∀ F ∈ termRange t, F.Holds (termValuation ε ρ h) := by
  unfold termRange
  split
  · exact lengthRange_holds (by assumption) hx
  · exact viewRange_holds (by assumption) hx
  · exact strRange_holds (by assumption) hx
  · exact bitMaskRange_holds (by assumption) hx
  · simp

theorem factLinear_holds {f : IndexFact} {ρ h} (hf : f.HoldsAt ε ρ h) :
    ∀ F ∈ factLinear f, F.Holds (termValuation ε ρ h) := by
  intro F hF
  cases f with
  | linear G =>
    simp only [factLinear, List.mem_cons, List.mem_flatMap] at hF
    rcases hF with rfl | ⟨t, ht, hF⟩
    · exact hf.2
    · exact termRange_holds (hf.1 _ ht) F hF
  | length x n =>
    obtain ⟨s, ls, hs, hl, hnv, hm⟩ := hf
    have hlen : termValue ε ρ h (.length x) = some (ls.length : Int) := lengthOf_of_spine hs hl hm
    have hval : termValue ε ρ h (.value n) = some (ls.length : Int) := by
      simp only [termValue_value, hnv, intValue_length hm]
    have v1 : termValuation ε ρ h (.length x) = ls.length := by simp [termValuation, hlen]
    have v2 : termValuation ε ρ h (.value n) = ls.length := by simp [termValuation, hval]
    simp only [factLinear, List.mem_cons] at hF
    rcases hF with rfl | rfl | hF
    · simp only [Linear.Fact.Holds, Linear.Form.eval, v1, v2]; omega
    · simp only [Linear.Fact.Holds, Linear.Form.eval, v1, v2]; omega
    · exact lengthRange_holds rfl (by rw [hlen]; rfl) F hF
  | index _ | bound _ _ _ | int _ | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => simp [factLinear] at hF

theorem linearFacts_holds {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    ∀ F ∈ linearFacts as, F.Holds (termValuation ε ρ h) := by
  intro F hF
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hF)
  split at hm
  · rename_i hn
    exact factLinear_holds (he a ha fun b hb => by rw [Option.isNone_iff_eq_none.mp hn] at hb; cases hb) F hm
  · cases hm

theorem linearRaw_holds {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    ∀ F ∈ linearRaw as, F.Holds (termValuation ε ρ h) :=
  fun F hF => linearFacts_holds he F (List.mem_eraseDups.mpr hF)

theorem intSlot_sound {as : List IndexAtom} {ρ h s} (he : IndexHolds ε as ρ h) (hs : intSlot as s = true) :
    (intValue (ρ s)).isSome := by
  obtain ⟨a, ha, hm⟩ := List.any_eq_true.mp hs
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
  obtain ⟨hn, hf⟩ := hm
  have hat := he a ha fun b hb => by rw [hn] at hb; cases hb
  cases hfa : a.fact with
  | int k => rw [hfa] at hf hat; simp only [beq_iff_eq] at hf; subst hf; exact hat
  | length x n =>
    rw [hfa] at hf hat; simp only [beq_iff_eq] at hf; subst hf
    obtain ⟨_, ls, -, -, hnv, hm⟩ := hat
    rw [hnv, intValue_length hm]; rfl
  | linear G => rw [hfa] at hf hat; exact hat.1 (.value s) (List.contains_iff_mem.mp hf)
  | index _ | bound _ _ _ | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => rw [hfa] at hf; cases hf

theorem termDefined_sound {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) {t : Term}
    (ht : termDefined as t = true) : (termValue ε ρ h t).isSome := by
  unfold termDefined at ht
  rcases Bool.or_eq_true_iff.mp ht with ht | ht
  · obtain ⟨k, s, p, a⟩ := t
    simp only at ht
    cases a
    case true => simp at ht
    simp only [Bool.not_false, Bool.true_and] at ht
    cases p with
    | cons _ _ => simp at ht
    | nil =>
    simp only [List.isEmpty_nil, Bool.true_and] at ht
    cases k with
    | value => exact intSlot_sound he ht
    | bitMask m =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨hm, hi⟩ := ht
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (intSlot_sound he hi)
      obtain ⟨b, hb, -⟩ := intValue_safe hz
      simp only [termValue_nil, kindValue, bitMaskOf, hb, hm, ite_true, Option.isSome_some]
    | length =>
      obtain ⟨a, ha, hm⟩ := List.any_eq_true.mp ht
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
      obtain ⟨hn, hf⟩ := hm
      have hat := he a ha fun b hb => by rw [hn] at hb; cases hb
      cases hfa : a.fact with
      | length y n =>
        rw [hfa] at hf hat; simp only [beq_iff_eq] at hf; subst hf
        obtain ⟨s, ls, hs, hl, -, hm⟩ := hat
        simp only [termValue_nil, kindValue, lengthOf_of_spine hs hl hm, Option.isSome_some]
      | linear _ | index _ | bound _ _ _ | int _ | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => rw [hfa] at hf; cases hf
    | view | strLength => cases ht
  · obtain ⟨a, ha, hm⟩ := List.any_eq_true.mp ht
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
    obtain ⟨hn, hf⟩ := hm
    have hat := he a ha fun b hb => by rw [hn] at hb; cases hb
    cases hfa : a.fact with
    | linear G => rw [hfa] at hf hat; exact hat.1 t (List.contains_iff_mem.mp hf)
    | index _ | length _ _ | bound _ _ _ | int _ | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => rw [hfa] at hf; cases hf

/-- The terms the unconditional atoms state defined: each term of a linear
fact, a safe integer's slot's value, a length atom's length and value. -/
def definedTerms (as : List IndexAtom) : List Term :=
  as.flatMap fun a => if a.cond.isNone then match a.fact with
    | .linear F => F.vars
    | .int k => [.value k]
    | .length x n => [.length x, .value n]
    | _ => [] else []

theorem definedTerms_sound {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) {t : Term}
    (ht : t ∈ definedTerms as) : (termValue ε ρ h t).isSome := by
  obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp ht
  split at hm
  · rename_i hn
    have hat := he a ha fun b hb => by rw [Option.isNone_iff_eq_none.mp hn] at hb; cases hb
    cases hfa : a.fact with
    | linear G => rw [hfa] at hm hat; exact hat.1 t hm
    | int k => rw [hfa] at hm hat; simp only [List.mem_singleton] at hm; subst hm; exact hat
    | length x n =>
      rw [hfa] at hm hat
      obtain ⟨s, ls, hs, hl, hnv, hmx⟩ := hat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · simp only [termValue_length, lengthOf_of_spine hs hl hmx, Option.isSome_some]
      · simp only [termValue_value, hnv, intValue_length hmx, Option.isSome_some]
    | index _ | bound _ _ _ | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => rw [hfa] at hm; cases hm
  · cases hm

/-- The safe-integer range of each value term the unconditional atoms state
defined (`definedTerms`): the facts an entailment reads where the linear facts
alone entail no goal (`entailsKnown`). -/
def valueRanges (as : List IndexAtom) : List (Linear.Fact Term) :=
  ((definedTerms as).filter (·.kind == .value)).eraseDups.flatMap valueRange

/-- `valueRanges` deduplicated by hashing (`Linear.dedupHash_eq`). -/
def valueRangesHash (as : List IndexAtom) : List (Linear.Fact Term) :=
  (Linear.dedupHash ((definedTerms as).filter (·.kind == .value))).flatMap valueRange

@[csimp] theorem valueRanges_eq_hash : @valueRanges = @valueRangesHash := by
  funext as; simp only [valueRanges, valueRangesHash, Linear.dedupHash_eq]

/-- `valueRanges` with the terms not made unique: the same facts, each as often
as its term is stated defined. -/
def rangesRaw (as : List IndexAtom) : List (Linear.Fact Term) :=
  ((definedTerms as).filter (·.kind == .value)).flatMap valueRange

theorem valueRanges_holds {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    ∀ F ∈ valueRanges as, F.Holds (termValuation ε ρ h) := by
  intro F hF
  obtain ⟨t, ht, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨ht, hk⟩ := List.mem_filter.mp (List.mem_eraseDups.mp ht)
  exact valueRange_holds (by simpa using hk) (definedTerms_sound he ht) F hF

theorem rangesRaw_holds {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    ∀ F ∈ rangesRaw as, F.Holds (termValuation ε ρ h) := by
  intro F hF
  obtain ⟨t, ht, hF⟩ := List.mem_flatMap.mp hF
  exact valueRanges_holds he F (List.mem_flatMap.mpr ⟨t, List.mem_eraseDups.mpr ht, hF⟩)

/-- The atoms' linear facts, then the range of each safe integer they name,
prepared once for every query against them (`Linear.Known`). -/
def knownOf (as : List IndexAtom) : Linear.Known Term :=
  Linear.Known.build (linearRaw as) (rangesRaw as)

theorem knownOf_holds {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    (knownOf as).Holds (termValuation ε ρ h) :=
  Linear.Known.build_holds (linearRaw_holds he) (rangesRaw_holds he)

/-- Whether the atoms' linear facts entail a goal, alone or with the range of
each safe integer they name. -/
@[inline] def entailsKnown (as : List IndexAtom) (goal : Linear.Fact Term) : Bool :=
  (knownOf as).entails goal

theorem entailsKnown_sound {as : List IndexAtom} {ρ h} {goal : Linear.Fact Term} (he : IndexHolds ε as ρ h)
    (hg : entailsKnown as goal = true) : goal.Holds (termValuation ε ρ h) :=
  Linear.Known.entails_sound (knownOf_holds he) hg

/-- The first slot of `M z` meeting `p`, or `z`. -/
def pick (M : Nat → List Nat) (p : Nat → Bool) (z : Nat) : Nat := ((M z).find? p).getD z

theorem pick_eq {M : Nat → List Nat} {p : Nat → Bool} {ρ : Env} (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (z : Nat) :
    ρ (pick M p z) = ρ z := by
  unfold pick
  cases hf : (M z).find? p with
  | none => rfl
  | some x => exact hM _ _ (List.mem_of_find?_eq_some hf)

/-- The source slot standing for target slot `y`: one of its class the
source states a safe integer, where there is one. -/
def pickSlot (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom) (y : Nat) : Nat :=
  pick M (intSlot a) (PointClaims.slot m y)

theorem pickSlot_eq {M : Nat → List Nat} {m : PointClaims.Mapping} {a : List IndexAtom} {ρ : Env}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (y : Nat) : ρ (pickSlot M m a y) = PointClaims.mapEnv m ρ y :=
  pick_eq hM _

/-- The source term standing for a target term: of the same kind and path, at
a slot of the class of the mapped slot whose term the source states defined,
where there is one. -/
def pickTerm (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom) (t : Term) : Term :=
  t.mapM' fun s => pick M (fun x => termDefined a (.now t.kind x t.path)) (PointClaims.slot m s)

theorem pickTerm_eq {M : Nat → List Nat} {m : PointClaims.Mapping} {a : List IndexAtom} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (t : Term) :
    termValue ε ρ h (pickTerm M m a t) = termValue ε (PointClaims.mapEnv m ρ) h t := by
  exact termValue_mapM' fun _ => by rw [pick_eq hM]; rfl

/-- Whether the source's facts `K` (`knownOf a`) bound slot `k` by the length
of the spine of `x`'s class (`M`): `k` stated a safe integer, the facts
entailing `0 ≤ k` and `k ≤ maxArrayLength - 1`, and, for a slot of the class
whose length is defined, `k ≤ length` (`k < length` where `strict`). -/
def lengthBoundIn (K : Linear.Known Term) (M : List Nat) (a : List IndexAtom) (k : Nat) (strict : Bool) : Bool :=
  intSlot a k && K.entails (.le [(.value k, -1)] 0) &&
    K.entails (.le [(.value k, 1)] ((maxArrayLength : Int) - 1)) &&
    M.any fun y => termDefined a (.length y) &&
      K.entails (.le [(.value k, 1), (.length y, -1)] (if strict then -1 else 0))

/-- `lengthBoundIn` over the source's own facts. -/
@[inline] def lengthBound (M : List Nat) (a : List IndexAtom) (k : Nat) (strict : Bool) : Bool :=
  lengthBoundIn (knownOf a) M a k strict

theorem lengthBoundIn_sound {K : Linear.Known Term} {M : List Nat} {a : List IndexAtom} {k : Nat} {strict : Bool}
    {ρ h} {v : Val} (hK : K.Holds (termValuation ε ρ h))
    (hM : ∀ y ∈ M, ρ y = v) (hc : lengthBoundIn K M a k strict = true) (ha : IndexHolds ε a ρ h) :
    ∃ s ls b idx, Footprints.spineOf v = some s ∧ h[s]? = some (.arr ls) ∧ ρ k = .num b ∧
      indexOfBits b = some idx ∧ idx + (if strict then 1 else 0) ≤ ls.length := by
  simp only [lengthBoundIn, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hi, e1⟩, e3⟩, hany⟩ := hc
  obtain ⟨y, hy, hm⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true] at hm
  obtain ⟨hd, e2⟩ := hm
  have f1 := Linear.Known.entails_sound hK e1
  have f2 := Linear.Known.entails_sound hK e2
  have f3 := Linear.Known.entails_sound hK e3
  simp only [Linear.Fact.Holds, Linear.Form.eval] at f1 f2 f3
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (termDefined_sound ha hd)
  obtain ⟨s, ls, hs, hl, rfl, -⟩ := lengthOf_spine hn
  have hvn : termValuation ε ρ h (.length y) = ls.length := by simp [termValuation, hn]
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (intSlot_sound ha hi)
  obtain ⟨b, hb, hsafe⟩ := intValue_safe hj
  have hvi : termValuation ε ρ h (.value k) = j := by simp [termValuation, termValue_value, hj]
  rw [hvi, hvn] at f2; rw [hvi] at f1 f3
  have hm : ((maxArrayLength : Nat) : Int) = 4294967295 := rfl
  refine ⟨s, ls, b, j.toNat, by rw [← hM y hy]; exact hs, hl, hb,
    SafeIntegers.indexOfBits_safe hsafe (by omega) (by omega), by cases strict <;> simp at f2 ⊢ <;> omega⟩

theorem lengthBound_sound {M : List Nat} {a : List IndexAtom} {k : Nat} {strict : Bool} {ρ h} {v : Val}
    (hM : ∀ y ∈ M, ρ y = v) (hc : lengthBound M a k strict = true) (ha : IndexHolds ε a ρ h) :
    ∃ s ls b idx, Footprints.spineOf v = some s ∧ h[s]? = some (.arr ls) ∧ ρ k = .num b ∧
      indexOfBits b = some idx ∧ idx + (if strict then 1 else 0) ≤ ls.length :=
  lengthBoundIn_sound (knownOf_holds ha) hM hc ha

/-- The linear facts of the atoms conditional on slot `c` at the answer `neg`. -/
def condFacts (as : List IndexAtom) (c : Nat) (neg : Bool) : List (Linear.Fact Term) :=
  as.filterMap fun a => if a.cond == some c && a.negated == neg then match a.fact with
    | .linear F => some F
    | _ => none else none

theorem condFacts_holds {as : List IndexAtom} {c : Nat} {neg : Bool} {ρ h} (he : IndexHolds ε as ρ h)
    (hc : tagHolds .truthy (ρ c) = !neg) : ∀ F ∈ condFacts as c neg, F.Holds (termValuation ε ρ h) := by
  intro F hF
  obtain ⟨a, ha, hm⟩ := List.mem_filterMap.mp hF
  split at hm
  · rename_i hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    have hat := he a ha fun c' hc' => by rw [hk.1] at hc'; cases hc'; rw [hk.2]; exact hc
    cases hfa : a.fact with
    | linear G => rw [hfa] at hm hat; cases hm; exact hat.2
    | index _ | length _ _ | bound _ _ _ | int _ | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => rw [hfa] at hm; cases hm
  · cases hm

/-! ## Read bridges

A read link states that a slot holds what reading a field from another
slot's object gave in the current heap (`HeapLinks.Holds`). A term rooted at
the read value is then the term rooted at the object, the field put before
its path: both denote the same integer, or neither denotes one. A check
restates terms by these links so that a fact over a path is entailed by
facts over the slots holding its reads, and conversely (ARITHMETIC.md,
"Linear facts"). -/

/-- **The read bridge.** Where a current read link (not an alias) gives `v`
as the read of the string-keyed field `f` from `c`'s object, the term of any
kind and path `p` rooted at `v` denotes what the term rooted at `c` with path
`f :: p` denotes. A read through an optional key that found none gave
`undefined`, of which no term denotes an integer, as none does of the path
through the absent key. -/
theorem readBridge {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {g : HeapLinks.Link} (hg : g ∈ ls) (ha : g.alias = false) {f : String}
    (hf : g.field = .str f) (k : Term.Kind) (p : List String) :
    termValue ε ρ h (HeapKnowledge.Term.now k g.cell (f :: p)) = termValue ε ρ h (HeapKnowledge.Term.now k g.value p) := by
  have := hl g hg
  simp only [ha, Bool.false_eq_true, ite_false] at this
  cases ho : g.optional
  · simp only [ho, Bool.false_eq_true, ite_false] at this
    obtain ⟨flds, c, oid, l, he, hlk, hv⟩ := this
    rw [hf] at hlk
    simp only [termValue, termAt, Bool.false_eq_true, ite_false, he, readPath_cons hlk hv]
  · simp only [ho, ite_true] at this
    obtain ⟨flds, c, oid, he, hr⟩ := this
    rw [hf] at hr
    unfold HeapFacts.ReadGave at hr
    cases hlk : flds.lookup (.str f) with
    | some l =>
      rw [hlk] at hr
      simp only [termValue, termAt, Bool.false_eq_true, ite_false, he, readPath_cons hlk hr]
    | none =>
      rw [hlk] at hr
      have hnone : readPath h (ρ g.cell) (f :: p) = none := by simp [he, readPath, hlk]
      simp only [termValue, termAt, Bool.false_eq_true, ite_false, hnone, Option.bind_none, hr.2]
      cases p with
      | nil => cases k <;> simp [readPath, kindValue, intValue, lengthOf, viewLengthOf, strLengthOf, bitMaskOf,
          Footprints.spineOf, Footprints.fieldsOf]
      | cons q p => simp [readPath]

/-- The read links a bridge follows, as `(cell, field, value)`: the reads of
string-keyed fields that are no aliases. -/
def bridgeReads (ls : HeapLinks.Links) : List (Nat × String × Nat) :=
  ls.filterMap fun g => if g.alias then none else match g.field with
    | .str f => some (g.cell, f, g.value)
    | .sym _ => none

theorem bridgeReads_term {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {c v : Nat} {f : String} (hm : (c, f, v) ∈ bridgeReads ls) (k : Term.Kind) (p : List String) :
    termValue ε ρ h (HeapKnowledge.Term.now k c (f :: p)) = termValue ε ρ h (HeapKnowledge.Term.now k v p) := by
  obtain ⟨g, hg, hgm⟩ := List.mem_filterMap.mp hm
  split at hgm
  · cases hgm
  · rename_i ha
    split at hgm
    · rename_i f' hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hgm
      obtain ⟨rfl, rfl, rfl⟩ := hgm
      exact readBridge hl hg (by simpa using ha) hf' k p
    · cases hgm

/-- A path through a read link's field reads what the rest of the path reads
from the linked value. -/
theorem bridgeReads_path {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {c v : Nat} {f : String} (hm : (c, f, v) ∈ bridgeReads ls) {p : List String} {w : Val}
    (hw : readPath h (ρ c) (f :: p) = some w) : readPath h (ρ v) p = some w := by
  obtain ⟨g, hg, hgm⟩ := List.mem_filterMap.mp hm
  split at hgm
  · cases hgm
  · rename_i ha
    split at hgm
    · rename_i f' hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hgm
      obtain ⟨rfl, rfl, rfl⟩ := hgm
      have := hl g hg
      simp only [ha, Bool.false_eq_true, ite_false] at this
      cases ho : g.optional
      · simp only [ho, Bool.false_eq_true, ite_false] at this
        obtain ⟨flds, cd, oid, l, he, hlk, hv⟩ := this
        rw [hf'] at hlk
        rw [he, readPath_cons hlk hv] at hw
        exact hw
      · simp only [ho, ite_true] at this
        obtain ⟨flds, cd, oid, he, hr⟩ := this
        rw [hf'] at hr
        unfold HeapFacts.ReadGave at hr
        cases hlk : flds.lookup (.str f') with
        | some l =>
          rw [hlk] at hr
          rw [he, readPath_cons hlk hr] at hw
          exact hw
        | none => rw [he] at hw; simp only [readPath, hlk] at hw; cases hw
    · cases hgm

/-- A term restated by read links toward its root: its slot taken to a slot
of its class (`r`); where a read gives the slot's value as field `f` read from
slot `c`, the term rooted at `c` with `f` before its path, at most `n`
times. -/
def liftTerm (r : Nat → Nat) (reads : List (Nat × String × Nat)) : Nat → Term → Term
  | 0, t => t.mapM' r
  | n + 1, t => if t.atEntry then t else match reads.find? (fun g => r g.2.2 == r t.slot) with
    | some (c, f, _) => liftTerm r reads n (HeapKnowledge.Term.now t.kind c (f :: t.path))
    | none => t.mapM' r

theorem liftTerm_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {r : Nat → Nat} (hr : ∀ x, ρ (r x) = ρ x) :
    ∀ n t, termValue ε ρ h (liftTerm r (bridgeReads ls) n t) = termValue ε ρ h t := by
  intro n
  induction n with
  | zero =>
    intro t; simp only [liftTerm]
    exact termValue_mapM' fun _ => hr _
  | succ n ih =>
    intro t
    simp only [liftTerm]
    split
    · rfl
    rename_i he
    split
    · rename_i c f v hfind
      have hm := List.mem_of_find?_eq_some hfind
      have hrv : r v = r t.slot := by simpa using List.find?_some hfind
      rw [ih, bridgeReads_term hl hm]
      exact termValue_now_slot (by rw [← hr v, hrv, hr]) (by simpa using he)
    · exact termValue_mapM' fun _ => hr _

/-- A term lowered along read links `(c, f, v)` as far as they go,
normalizing through alias representatives `r`. When two objects share a
read value (`a.f = v` and `b.g = v`), lowering maps both `a.f` and `b.g`
to `r v` before `liftTerm` lifts `r v` to one canonical path. -/
def lowerTermAll (r : Nat → Nat) (reads : List (Nat × String × Nat)) : Nat → Term → Term
  | 0, t => t.mapM' r
  | n + 1, t => if t.atEntry then t else match t.path with
    | f :: p =>
      let rs := r t.slot
      match reads.find? (fun g => g.2.1 == f && r g.1 == rs) with
      | some (_, _, v) => lowerTermAll r reads n (HeapKnowledge.Term.now t.kind v p)
      | none => t.mapM' r
    | [] => t.mapM' r

theorem lowerTermAll_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {r : Nat → Nat} (hr : ∀ x, ρ (r x) = ρ x) :
    ∀ n t, termValue ε ρ h (lowerTermAll r (bridgeReads ls) n t) = termValue ε ρ h t := by
  intro n
  induction n with
  | zero =>
    intro t; simp only [lowerTermAll]
    exact termValue_mapM' fun _ => hr _
  | succ n ih =>
    intro t
    simp only [lowerTermAll]
    split
    · rfl
    · rename_i he
      cases hp : t.path with
      | nil => simp only; exact termValue_mapM' fun _ => hr _
      | cons f p =>
        simp only
        split
        · rename_i c f' v hfind
          have hm := List.mem_of_find?_eq_some hfind
          have hgf := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hgf
          obtain ⟨rfl, hrc⟩ := hgf
          rw [ih, ← bridgeReads_term hl hm, ← hp]
          exact termValue_now_slot (by rw [← hr c, hrc, hr]) (by simpa using he)
        · exact termValue_mapM' fun _ => hr _

/-- Hash map indexing read links `(c, f, v)` by `r v ↦ (c, f)` (first link in
`reads` wins, via reverse fold) for `O(1)` lift steps. -/
def liftReadMap (r : Nat → Nat) (reads : List (Nat × String × Nat)) : Std.HashMap Nat (Nat × String) :=
  reads.reverse.foldl (fun m (c, f, v) => m.insert (r v) (c, f)) {}

/-- Hash map indexing read links `(c, f, v)` by `(r c, f) ↦ v` (first link in
`reads` wins, via reverse fold) for `O(1)` lower steps. -/
def lowerReadMap (r : Nat → Nat) (reads : List (Nat × String × Nat)) : Std.HashMap (Nat × String) Nat :=
  reads.reverse.foldl (fun m (c, f, v) => m.insert (r c, f) v) {}

theorem liftReadMap_mem {r : Nat → Nat} {reads : List (Nat × String × Nat)} {k c : Nat} {f : String}
    (h : (liftReadMap r reads)[k]? = some (c, f)) :
    ∃ v, (c, f, v) ∈ reads ∧ r v = k := by
  have hstep : ∀ (xs : List (Nat × String × Nat)) (m : Std.HashMap Nat (Nat × String)),
      (∀ x ∈ xs, x ∈ reads) →
      (∀ {k c f}, m[k]? = some (c, f) → ∃ v, (c, f, v) ∈ reads ∧ r v = k) →
      ∀ {k c f}, (xs.foldl (fun m (c, f, v) => m.insert (r v) (c, f)) m)[k]? = some (c, f) →
        ∃ v, (c, f, v) ∈ reads ∧ r v = k := by
    intro xs
    induction xs with
    | nil => intro m _ hm k c f h; exact hm h
    | cons x xs ih =>
      intro m hsub hm
      rcases x with ⟨c0, f0, v0⟩
      apply ih _ (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
      intro k c f h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v0, hsub _ (List.mem_cons_self ..), by simpa using heq⟩
      · exact hm h
  exact hstep reads.reverse {} (fun y hy => List.mem_reverse.mp hy) (by intro k c f h; simp at h) h

theorem lowerReadMap_mem {r : Nat → Nat} {reads : List (Nat × String × Nat)} {k v : Nat} {f : String}
    (h : (lowerReadMap r reads)[(k, f)]? = some v) :
    ∃ c, (c, f, v) ∈ reads ∧ r c = k := by
  have hstep : ∀ (xs : List (Nat × String × Nat)) (m : Std.HashMap (Nat × String) Nat),
      (∀ x ∈ xs, x ∈ reads) →
      (∀ {k f v}, m[(k, f)]? = some v → ∃ c, (c, f, v) ∈ reads ∧ r c = k) →
      ∀ {k f v}, (xs.foldl (fun m (c, f, v) => m.insert (r c, f) v) m)[(k, f)]? = some v →
        ∃ c, (c, f, v) ∈ reads ∧ r c = k := by
    intro xs
    induction xs with
    | nil => intro m _ hm k f v h; exact hm h
    | cons x xs ih =>
      intro m hsub hm
      rcases x with ⟨c0, f0, v0⟩
      apply ih _ (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
      intro k f v h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i heq
        simp only [Option.some.injEq] at h
        subst h
        simp only [beq_iff_eq, Prod.mk.injEq] at heq
        obtain ⟨hrc, rfl⟩ := heq
        exact ⟨c0, hsub _ (List.mem_cons_self ..), hrc⟩
      · exact hm h
  exact hstep reads.reverse {} (fun y hy => List.mem_reverse.mp hy) (by intro k f v h; simp at h) h

/-- Hash-indexed `liftTerm` using a precomputed `liftReadMap`. -/
def liftTermMap (r : Nat → Nat) (lm : Std.HashMap Nat (Nat × String)) : Nat → Term → Term
  | 0, t => t.mapM' r
  | n + 1, t => if t.atEntry then t else match lm[r t.slot]? with
    | some (c, f) => liftTermMap r lm n (HeapKnowledge.Term.now t.kind c (f :: t.path))
    | none => t.mapM' r

theorem liftTermMap_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {r : Nat → Nat} (hr : ∀ x, ρ (r x) = ρ x) :
    ∀ n t, termValue ε ρ h (liftTermMap r (liftReadMap r (bridgeReads ls)) n t) = termValue ε ρ h t := by
  intro n
  induction n with
  | zero =>
    intro t; simp only [liftTermMap]
    exact termValue_mapM' fun _ => hr _
  | succ n ih =>
    intro t
    simp only [liftTermMap]
    split
    · rfl
    rename_i he
    split
    · rename_i c f hfind
      obtain ⟨v, hm, hrv⟩ := liftReadMap_mem hfind
      rw [ih, bridgeReads_term hl hm]
      exact termValue_now_slot (by rw [← hr v, hrv, hr]) (by simpa using he)
    · exact termValue_mapM' fun _ => hr _

/-- Hash-indexed `lowerTermAll` using a precomputed `lowerReadMap`. -/
def lowerTermAllMap (r : Nat → Nat) (dm : Std.HashMap (Nat × String) Nat) : Nat → Term → Term
  | 0, t => t.mapM' r
  | n + 1, t => if t.atEntry then t else match t.path with
    | f :: p => match dm[(r t.slot, f)]? with
      | some v => lowerTermAllMap r dm n (HeapKnowledge.Term.now t.kind v p)
      | none => t.mapM' r
    | [] => t.mapM' r

theorem lowerTermAllMap_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {r : Nat → Nat} (hr : ∀ x, ρ (r x) = ρ x) :
    ∀ n t, termValue ε ρ h (lowerTermAllMap r (lowerReadMap r (bridgeReads ls)) n t) = termValue ε ρ h t := by
  intro n
  induction n with
  | zero =>
    intro t; simp only [lowerTermAllMap]
    exact termValue_mapM' fun _ => hr _
  | succ n ih =>
    intro t
    simp only [lowerTermAllMap]
    split
    · rfl
    · rename_i he
      cases hp : t.path with
      | nil => simp only; exact termValue_mapM' fun _ => hr _
      | cons f p =>
        simp only
        split
        · rename_i v hfind
          obtain ⟨c, hm, hrc⟩ := lowerReadMap_mem hfind
          rw [ih, ← bridgeReads_term hl hm, ← hp]
          exact termValue_now_slot (by rw [← hr c, hrc, hr]) (by simpa using he)
        · exact termValue_mapM' fun _ => hr _

/-- A term restated through a read of slot `0` (`reads`): rooted at the
read's value where it is rooted at the read object with the read field first. -/
def lowerTerm (reads : List (Nat × String × Nat)) (t : Term) : Term :=
  if t.atEntry then t else match t.path with
  | f :: p => match reads.find? (fun g => g.1 == t.slot && g.2.1 == f) with
    | some g => (HeapKnowledge.Term.now t.kind g.2.2 p)
    | none => t
  | [] => t

theorem lowerTerm_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) (t : Term) :
    termValue ε ρ h (lowerTerm reads t) = termValue ε ρ h t := by
  obtain ⟨k, s, p, a⟩ := t
  cases a
  case true => rfl
  cases p with
  | nil => rfl
  | cons f p =>
    simp only [lowerTerm, Bool.false_eq_true, ite_false]
    split
    · rename_i g hg
      have hm := hr _ (List.mem_of_find?_eq_some hg)
      have hgf := List.find?_some hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hgf
      obtain ⟨c, f', v⟩ := g
      simp only at hgf ⊢
      obtain ⟨rfl, rfl⟩ := hgf
      exact (bridgeReads_term hl hm k p).symm
    · rfl

/-- An array's root restated alike: the read's value and the path's rest. -/
def lowerRoot (reads : List (Nat × String × Nat)) (s : Nat) (p : List String) : Nat × List String :=
  match p with
  | f :: q => match reads.find? (fun g => g.1 == s && g.2.1 == f) with
    | some g => (g.2.2, q)
    | none => (s, p)
  | [] => (s, p)

theorem lowerRoot_path {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) {s : Nat} {p : List String}
    {w : Val} (hw : readPath h (ρ s) p = some w) :
    readPath h (ρ (lowerRoot reads s p).1) (lowerRoot reads s p).2 = some w := by
  cases p with
  | nil => exact hw
  | cons f q =>
    simp only [lowerRoot]
    split
    · rename_i g hg
      have hm := hr _ (List.mem_of_find?_eq_some hg)
      have hgf := List.find?_some hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hgf
      obtain ⟨c, f', v⟩ := g
      simp only at hgf ⊢
      obtain ⟨rfl, rfl⟩ := hgf
      exact bridgeReads_path hl hm hw
    · exact hw

theorem bridgeReads_readGuard {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {c v : Nat} {f : String} (hm : (c, f, v) ∈ bridgeReads ls) {p : List String} {w : Val}
    (hw : readGuard h (ρ c) (f :: p) = some w) : readGuard h (ρ v) p = some w := by
  obtain ⟨g, hg, hgm⟩ := List.mem_filterMap.mp hm
  split at hgm
  · cases hgm
  · rename_i ha
    split at hgm
    · rename_i f' hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hgm
      obtain ⟨rfl, rfl, rfl⟩ := hgm
      have := hl g hg
      simp only [ha, Bool.false_eq_true, ite_false] at this
      cases ho : g.optional
      · simp only [ho, Bool.false_eq_true, ite_false] at this
        obtain ⟨flds, cd, oid, l, he, hlk, hv⟩ := this
        rw [hf'] at hlk
        rw [he] at hw
        simpa [readGuard, hlk, hv] using hw
      · simp only [ho, ite_true] at this
        obtain ⟨flds, cd, oid, he, hr⟩ := this
        rw [hf'] at hr
        unfold HeapFacts.ReadGave at hr
        cases hlk : flds.lookup (.str f') with
        | some l =>
          rw [hlk] at hr
          rw [he] at hw
          simpa [readGuard, hlk, hr] using hw
        | none =>
          rw [hlk] at hr
          rw [he] at hw
          simpa [readGuard, hlk, hr.1, hr.2] using hw
    · cases hgm

theorem lowerRoot_readGuard {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) {s : Nat} {p : List String}
    {w : Val} (hw : readGuard h (ρ s) p = some w) :
    readGuard h (ρ (lowerRoot reads s p).1) (lowerRoot reads s p).2 = some w := by
  cases p with
  | nil => exact hw
  | cons f q =>
    simp only [lowerRoot]
    split
    · rename_i g hg
      have hm := hr _ (List.mem_of_find?_eq_some hg)
      have hgf := List.find?_some hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hgf
      obtain ⟨c, f', v⟩ := g
      simp only at hgf ⊢
      obtain ⟨rfl, rfl⟩ := hgf
      exact bridgeReads_readGuard hl hm hw
    · exact hw

/-- An index shift restated through `reads`. -/
def lowerShift (reads : List (Nat × String × Nat)) (sh : IndexShift) : IndexShift :=
  ⟨sh.terms.map fun p => (lowerTerm reads p.1, p.2), sh.offset⟩

theorem lowerShift_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) (sh : IndexShift) {i : Nat} :
    (lowerShift reads sh).eval ε ρ h i = sh.eval ε ρ h i := by
  obtain ⟨ts, off⟩ := sh
  have haux : ∀ F : Linear.Form Term,
      ((F.map fun p => (lowerTerm reads p.1, p.2)).all fun p => (termValue ε ρ h p.1).isSome) =
        (F.all fun p => (termValue ε ρ h p.1).isSome) ∧
      Linear.Form.eval (termValuation ε ρ h) (F.map fun p => (lowerTerm reads p.1, p.2)) =
        Linear.Form.eval (termValuation ε ρ h) F := by
    intro F
    induction F with
    | nil => simp [Linear.Form.eval]
    | cons p rest ih =>
      simp only [List.map_cons, List.all_cons, Linear.Form.eval, termValuation,
        lowerTerm_eq (ε := ε) hl hr p.1, ih.1, ih.2, and_self]
  obtain ⟨ha, he⟩ := haux ts
  simp only [lowerShift, IndexShift.eval, ha, he]

/-- A body variable restated alike. -/
def lowerBound (reads : List (Nat × String × Nat)) : Bound → Bound
  | .parallel s p sh k ep => let (s', p') := lowerRoot reads s p; .parallel s' p' (lowerShift reads sh) k ep
  | .free t => .free (lowerTerm reads t)
  | b => b

/-- An element guard target restated alike. -/
def lowerTarget (reads : List (Nat × String × Nat)) : ElemTarget → ElemTarget
  | .self ep => .self ep
  | .parallel s p sh ep => let (s', p') := lowerRoot reads s p; .parallel s' p' (lowerShift reads sh) ep

/-- A fact with each variable renamed by a total map. -/
def renameFact {V W : Type} (g : V → W) : Linear.Fact V → Linear.Fact W
  | .le F d => .le (F.map fun (x, c) => (g x, c)) d
  | .ne F d => .ne (F.map fun (x, c) => (g x, c)) d

theorem form_mapVars_total {V W : Type} (g : V → W) :
    ∀ F : Linear.Form V, Linear.Form.mapVars (some ∘ g) F = some (F.map fun (x, c) => (g x, c))
  | [] => rfl
  | (x, c) :: t => by simp [Linear.Form.mapVars, form_mapVars_total g t]

theorem renameFact_mapVars {V W : Type} (g : V → W) (F : Linear.Fact V) :
    F.mapVars (some ∘ g) = some (renameFact g F) := by
  cases F <;> simp [Linear.Fact.mapVars, renameFact, form_mapVars_total]

def renameClause {V W : Type} (g : V → W) : LinearClause V → LinearClause W
  | .atom F => .atom (renameFact g F)
  | .either A B => .either (renameClause g A) (renameClause g B)

theorem renameClause_mapVars {V W : Type} (g : V → W) (F : LinearClause V) :
    F.mapVars (some ∘ g) = some (renameClause g F) := by
  induction F with
  | atom F => simp [LinearClause.mapVars, renameClause, renameFact_mapVars]
  | either A B ihA ihB => simp [LinearClause.mapVars, renameClause, ihA, ihB]

/-- A body clause restated through `reads`. -/
def lowerBodyClause (reads : List (Nat × String × Nat)) : BodyClause → BodyClause
  | .clause F => .clause (renameClause (lowerBound reads) F)
  | .guarded t g b => .guarded (lowerTarget reads t) g (lowerBodyClause reads b)
  | .either a b => .either (lowerBodyClause reads a) (lowerBodyClause reads b)

theorem lowerBodyClause_holds {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) {ls' : List (Option Nat)} {i : Nat} :
    ∀ {B : BodyClause}, B.HoldsAt ε ρ h ls' i → (lowerBodyClause reads B).HoldsAt ε ρ h ls' i
  | .clause F, hF => by
    have hF' : F.HoldsAt (fun x => boundValue ε ρ h ls' i (lowerBound reads x)) := by
      refine LinearClause.holdsAt_extend (fun x _ m hm => ?_) hF
      cases x with
      | index | elem | offset _ | project _ _ => exact hm
      | parallel s p sh k ep =>
        simp only [lowerBound, boundValue, lowerShift_eq hl hr sh] at hm ⊢
        cases hsh : sh.eval ε ρ h i with
        | none => simp [hsh] at hm
        | some j =>
          simp only [hsh] at hm ⊢
          cases hp : readPath h (ρ s) p with
          | none => simp [hp] at hm
          | some a =>
            simp only [hp] at hm
            rw [lowerRoot_path hl hr hp]; exact hm
      | free t =>
        simp only [lowerBound, boundValue] at hm ⊢
        rw [lowerTerm_eq (ε := ε) hl hr t]; exact hm
    exact (LinearClause.holdsAt_mapVars (renameClause_mapVars (lowerBound reads) F) fun x _ y hy => by
      simp only [Function.comp_apply, Option.some.injEq] at hy; subst hy; rfl).mpr hF'
  | .guarded t g b, hB => by
    have hread : ∀ w, t.read ε ρ h ls' i = some w → (lowerTarget reads t).read ε ρ h ls' i = some w := by
      intro w hw
      cases t with
      | self ep => exact hw
      | parallel s p sh ep =>
        simp only [lowerTarget, ElemTarget.read, lowerShift_eq hl hr sh] at hw ⊢
        cases hsh : sh.eval ε ρ h i with
        | none => simp [hsh] at hw
        | some j =>
          simp only [hsh] at hw ⊢
          cases hp : readPath h (ρ s) p with
          | none => simp [hp] at hw
          | some a =>
            simp only [hp] at hw
            rw [lowerRoot_path hl hr hp]; exact hw
    have hown : (lowerTarget reads t).ownElement = t.ownElement := by cases t <;> rfl
    rcases hB with ⟨w, hw, hg⟩ | ⟨hp, hb⟩
    · exact .inl ⟨w, hread w hw, hg⟩
    · exact .inr ⟨fun hne => let ⟨w, hw⟩ := hp (hown ▸ hne); ⟨w, hread w hw⟩,
        lowerBodyClause_holds hl hr hb⟩
  | .either _ _, hB => hB.imp (lowerBodyClause_holds hl hr) (lowerBodyClause_holds hl hr)

/-- The plain read links: a slot's value read as field `f` of slot `c`. -/
def plainReads (ls : HeapLinks.Links) : List (Nat × String × Nat) :=
  ls.filterMap fun g => if g.alias || g.optional then none else match g.field with
    | .str f => some (g.cell, f, g.value)
    | .sym _ => none

theorem plainReads_bridge {ls : HeapLinks.Links} {g : Nat × String × Nat}
    (hg : g ∈ plainReads ls) : g ∈ bridgeReads ls := by
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp hg
  refine List.mem_filterMap.mpr ⟨r, hr, ?_⟩
  split at he
  · cases he
  · rename_i h
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    simpa only [h.1, Bool.false_eq_true, ite_false] using he

/-- A plain link witnesses a field location in both directions. -/
theorem plainReads_path {ls : HeapLinks.Links} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) {c v : Nat} {f : String}
    (hm : (c, f, v) ∈ plainReads ls) (p : List String) :
    readPath h (ρ c) (f :: p) = readPath h (ρ v) p := by
  obtain ⟨g, hg, hgm⟩ := List.mem_filterMap.mp hm
  split at hgm
  · cases hgm
  · rename_i hao
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hao
    split at hgm
    · rename_i f' hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hgm
      obtain ⟨rfl, rfl, rfl⟩ := hgm
      have hlink := hl g hg
      simp only [hao.1, hao.2, Bool.false_eq_true, ite_false] at hlink
      obtain ⟨flds, cd, oid, l, he, hloc, hv⟩ := hlink
      rw [hf'] at hloc
      rw [he, readPath_cons hloc hv]
    · cases hgm

theorem lowerRequiredRoot_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) (s : Nat) (p : List String) :
    readPath h (ρ (lowerRoot (plainReads ls) s p).1) (lowerRoot (plainReads ls) s p).2 =
      readPath h (ρ s) p := by
  cases p with
  | nil => rfl
  | cons f p =>
    simp only [lowerRoot]
    split
    · rename_i g hg
      have hmem := List.mem_of_find?_eq_some hg
      have hmatch := List.find?_some hg
      obtain ⟨c, f', v⟩ := g
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      obtain ⟨rfl, rfl⟩ := hmatch
      exact (plainReads_path hl hmem p).symm
    · rfl

theorem lowerRequiredBody_iff {ls : HeapLinks.Links} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) {entries : List (Option Nat)} {i : Nat} :
    ∀ B : BodyClause, (lowerBodyClause (plainReads ls) B).HoldsAt ε ρ h entries i ↔
      B.HoldsAt ε ρ h entries i
  | .clause F => by
    refine LinearClause.holdsAt_mapVars (renameClause_mapVars (lowerBound (plainReads ls)) F)
      (fun x _ y hy => ?_)
    simp only [Function.comp_apply, Option.some.injEq] at hy
    subst y
    cases x with
    | free t => exact lowerTerm_eq hl (fun _ hg => plainReads_bridge hg) t
    | parallel s p sh k ep =>
      simp only [lowerBound, boundValue, lowerRequiredRoot_eq hl, lowerShift_eq hl (fun _ hg => plainReads_bridge hg) sh]
    | _ => rfl
  | .guarded t g b => by
    have heq : (lowerTarget (plainReads ls) t).read ε ρ h entries i = t.read ε ρ h entries i := by
      cases t with
      | self _ => rfl
      | parallel s p sh ep =>
        simp only [lowerTarget, ElemTarget.read, lowerRequiredRoot_eq hl,
          lowerShift_eq hl (fun _ hg => plainReads_bridge hg) sh]
    have hown : (lowerTarget (plainReads ls) t).ownElement = t.ownElement := by cases t <;> rfl
    simp only [lowerBodyClause, BodyClause.HoldsAt, heq, hown, lowerRequiredBody_iff hl b]
  | .either a b =>
    or_congr (lowerRequiredBody_iff hl a) (lowerRequiredBody_iff hl b)

def lowerIndexBound (reads : List (Nat × String × Nat)) (b : IndexBound) : IndexBound :=
  { b with base := b.base.map (lowerTerm reads) }

theorem lowerIndexBound_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) (b : IndexBound) :
    (lowerIndexBound reads b).eval ε ρ h = b.eval ε ρ h := by
  cases b with
  | mk base offset =>
    cases base with
    | none => rfl
    | some t => simp only [lowerIndexBound, IndexBound.eval, Option.map_some, lowerTerm_eq hl hr]

/-- Lower the array, bounds, and body of a quantified fact through the same read links. -/
def lowerEveryAt (reads : List (Nat × String × Nat)) (s : Nat) (p : List String)
    (start stop : IndexBound) (body : List BodyClause) : IndexFact :=
  let root := lowerRoot reads s p
  .every root.1 root.2 (lowerIndexBound reads start) (lowerIndexBound reads stop) (body.map (lowerBodyClause reads))

/-- Restate a quantified fact through required field reads. All accesses in the
body use the same read links as the array and bounds. -/
def lowerRequiredEvery (ls : HeapLinks.Links) : IndexFact → IndexFact
  | .every s p st0 st1 body => lowerEveryAt (plainReads ls) s p st0 st1 body
  | .guarded s p g B => .guarded s p g (lowerRequiredEvery ls B)
  | .either A B => .either (lowerRequiredEvery ls A) (lowerRequiredEvery ls B)
  | F => F

theorem lowerRequiredEvery_iff {ls : HeapLinks.Links} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) (F : IndexFact) :
    (lowerRequiredEvery ls F).HoldsAt ε ρ h ↔ F.HoldsAt ε ρ h := by
  induction F with
  | every s p st0 st1 body =>
    simp only [lowerRequiredEvery, lowerEveryAt, IndexFact.HoldsAt, lowerRequiredRoot_eq hl,
      lowerIndexBound_eq hl (fun _ hg => plainReads_bridge hg)]
    constructor
    · rintro ⟨w, sp, entries, m0, n, hw, hs, he, hm0, hn, hb⟩
      exact ⟨w, sp, entries, m0, n, hw, hs, he, hm0, hn, fun i hlo hi B hB =>
        (lowerRequiredBody_iff hl B).mp (hb i hlo hi _ (List.mem_map_of_mem hB))⟩
    · rintro ⟨w, sp, entries, m0, n, hw, hs, he, hm0, hn, hb⟩
      refine ⟨w, sp, entries, m0, n, hw, hs, he, hm0, hn, fun i hlo hi B hB => ?_⟩
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
      exact (lowerRequiredBody_iff hl A).mpr (hb i hlo hi A hA)
  | guarded s p t B ih => simp only [lowerRequiredEvery, IndexFact.HoldsAt, ih]
  | either A B ha hb => simp only [lowerRequiredEvery, IndexFact.HoldsAt, ha, hb]
  | _ => rfl

/-- A fact restated through required field reads along chains of them: at
most `n` rounds of `lowerRequiredEvery`, up to the first round that changes
nothing. -/
def lowerRequired (ls : HeapLinks.Links) : Nat → IndexFact → IndexFact
  | 0, F => F
  | n + 1, F => let F' := lowerRequiredEvery ls F; if F' == F then F else lowerRequired ls n F'

theorem lowerRequired_iff {ls : HeapLinks.Links} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) : ∀ n F, (lowerRequired ls n F).HoldsAt ε ρ h ↔ F.HoldsAt ε ρ h
  | 0, _ => Iff.rfl
  | n + 1, F => by
    simp only [lowerRequired]
    split
    · exact Iff.rfl
    · rw [lowerRequired_iff hl n, lowerRequiredEvery_iff hl]

/-- Goals read at the knowledge's slots (mapping `m`) and restated through
required field reads (`lowerRequired`), each at most once per read link;
none where the restatement changes no goal. -/
def requiredGoals (ls : HeapLinks.Links) (m : PointClaims.Mapping) (b : List IndexAtom) :
    Option (List IndexAtom) :=
  let n := (plainReads ls).length
  if n == 0 then none else
  let lowered := b.map fun t => let F := t.fact.map (PointClaims.slot m); (F, lowerRequired ls n F, t)
  if lowered.any (fun g => g.2.1 != g.1) then
    some (lowered.map fun g => { fact := g.2.1, cond := g.2.2.cond.map (PointClaims.slot m), negated := g.2.2.negated })
  else none

/-- **Goals through required reads.** A goal holds where its restatement
through required field reads holds: each such read gives the same value from
the field's location and from the slot it was read into. -/
theorem requiredGoals_holds {ls : HeapLinks.Links} {m : PointClaims.Mapping} {b b' : List IndexAtom}
    {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h) (hb : requiredGoals ls m b = some b')
    (hh : IndexHolds ε b' ρ h) : IndexHolds ε b (PointClaims.mapEnv m ρ) h := by
  intro t ht hcond
  simp only [requiredGoals] at hb
  split at hb
  · cases hb
  split at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    have h' := hh _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩) (fun c hc => by
      obtain ⟨c0, hc0, rfl⟩ := Option.map_eq_some_iff.mp hc
      exact hcond c0 hc0)
    have h'' := (lowerRequired_iff hl _ _).mp h'
    exact (IndexFact.holdsAt_map (f := PointClaims.slot m) (ρ' := ρ) (fun _ _ => rfl)).mp h''
  · cases hb

/-- A quantified fact restated through a read of slot `0`, where the read
restates its array, its bound or a body term. -/
def readEvery (reads : List (Nat × String × Nat)) (a : IndexAtom) : Option IndexAtom :=
  match a.fact with
  | .every s p st0 st1 body =>
    if lowerRoot reads s p != (s, p) || lowerIndexBound reads st0 != st0 ||
        lowerIndexBound reads st1 != st1 || body.map (lowerBodyClause reads) != body then
      some { a with fact := lowerEveryAt reads s p st0 st1 body }
    else none
  | _ => none

theorem readEvery_holds {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) {a b : IndexAtom}
    (hab : readEvery reads a = some b) (ha : a.fact.HoldsAt ε ρ h) : b.fact.HoldsAt ε ρ h := by
  unfold readEvery at hab
  split at hab
  · rename_i s p st0 st1 body hfa
    split at hab
    · simp only [Option.some.injEq] at hab
      subst hab
      rw [hfa] at ha
      obtain ⟨w, sto, ls', m0, n, hw, hsto, hls, hm0, hn, hall⟩ := ha
      refine ⟨w, sto, ls', m0, n, lowerRoot_path hl hr hw, hsto, hls,
        by rw [lowerIndexBound_eq hl hr]; exact hm0,
        by rw [lowerIndexBound_eq hl hr]; exact hn,
        fun i hlo hi F' hF' => ?_⟩
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hF'
      exact lowerBodyClause_holds hl hr (hall i hlo hi F hF)
    · cases hab
  · cases hab

/-- Whether an index fact is or contains an `atIndex` fact. -/
def IndexFact.hasAtIndex : IndexFact → Bool
  | .atIndex .. => true
  | .either A B => A.hasAtIndex || B.hasAtIndex
  | _ => false

/-- Lower an indexed-element fact, a linear fact, or a disjunction of such facts
through read links: an indexed-element fact's array path, index term and free
body terms, and a linear fact's terms, lowered toward the ends of their paths;
a disjunction disjunct by disjunct. -/
def lowerAtIndexFact (reads : List (Nat × String × Nat)) : IndexFact → Option IndexFact
  | .atIndex s p idx g body =>
    let root := lowerRoot reads s p
    let idx' := lowerShift reads idx
    let body' := renameClause (lowerBound reads) body
    if root != (s, p) || idx' != idx || body' != body then
      some (.atIndex root.1 root.2 idx' g body')
    else none
  | .linear F =>
    if F.vars.any (fun t => lowerTerm reads t != t) then
      some (.linear (renameFact (lowerTerm reads) F))
    else none
  | .either A B =>
    match lowerAtIndexFact reads A, lowerAtIndexFact reads B with
    | some A', some B' => some (.either A' B')
    | some A', none => some (.either A' B)
    | none, some B' => some (.either A B')
    | none, none => none
  | _ => none

theorem lowerAtIndexFact_holds {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) :
    ∀ {F F' : IndexFact}, lowerAtIndexFact reads F = some F' → F.HoldsAt ε ρ h → F'.HoldsAt ε ρ h := by
  intro F
  induction F with
  | atIndex s p idx g body =>
    intro F' hab ha
    simp only [lowerAtIndexFact] at hab
    split at hab
    · simp only [Option.some.injEq] at hab; subst hab
      obtain ⟨w, sto, ls', i, hw, hsto, hls, hi, hlt, hrest⟩ := ha
      have hbody : body.HoldsAt (boundValue ε ρ h ls' i) →
          (renameClause (lowerBound reads) body).HoldsAt (boundValue ε ρ h ls' i) :=
        lowerBodyClause_holds (B := .clause body) hl hr
      refine ⟨w, sto, ls', i, lowerRoot_path hl hr hw, hsto, hls, by rw [lowerShift_eq hl hr]; exact hi, hlt, ?_⟩
      cases g with
      | none => exact hbody hrest
      | some _ => exact hrest.imp id (Or.imp id hbody)
    · cases hab
  | linear F =>
    intro F' hab ha
    simp only [lowerAtIndexFact] at hab
    split at hab
    · simp only [Option.some.injEq] at hab; subst hab
      exact (IndexFact.holdsAt_linear_mapVars (renameFact_mapVars (lowerTerm reads) F) fun x _ y hy => by
        cases hy; exact lowerTerm_eq hl hr x).mpr ha
    · cases hab
  | either A B ihA ihB =>
    intro F' hab ha
    simp only [lowerAtIndexFact] at hab
    cases hA : lowerAtIndexFact reads A <;> cases hB : lowerAtIndexFact reads B <;>
      simp only [hA, hB, Option.some.injEq] at hab
    · cases hab
    · subst hab; exact ha.imp id (ihB hB)
    · subst hab; exact ha.imp (ihA hA) id
    · subst hab; exact ha.imp (ihA hA) (ihB hB)
  | _ => intro F' hab; simp [lowerAtIndexFact] at hab

/-- An indexed-element fact or a disjunction restated through read links
(`lowerAtIndexFact`). -/
def readAtIndex (reads : List (Nat × String × Nat)) (a : IndexAtom) : Option IndexAtom :=
  (lowerAtIndexFact reads a.fact).map fun f => { a with fact := f }

theorem readAtIndex_holds {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) {a b : IndexAtom}
    (hab : readAtIndex reads a = some b) (ha : a.fact.HoldsAt ε ρ h) : b.fact.HoldsAt ε ρ h := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hab
  exact lowerAtIndexFact_holds hl hr hf ha

/-- A guarded fact restated through read links: its guard path and inner body
(nested guards, linear facts, and quantified facts) lowered toward the ends of
their paths. -/
def lowerGuardedFact (reads : List (Nat × String × Nat)) : IndexFact → Option IndexFact
  | .guarded s p t B =>
    let root := lowerRoot reads s p
    let B' := lowerGuardedFact reads B
    if root != (s, p) || B'.isSome then some (.guarded root.1 root.2 t (B'.getD B)) else none
  | .linear F =>
    if F.vars.any (fun t => lowerTerm reads t != t) then
      some (.linear (renameFact (lowerTerm reads) F))
    else none
  | .every s p st0 st1 body =>
    let root := lowerRoot reads s p
    let st0' := lowerIndexBound reads st0
    let st1' := lowerIndexBound reads st1
    let body' := body.map (lowerBodyClause reads)
    if root != (s, p) || st0' != st0 || st1' != st1 || body' != body then
      some (.every root.1 root.2 st0' st1' body')
    else none
  | _ => none

theorem lowerGuardedFact_holds {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) :
    ∀ {F F' : IndexFact}, lowerGuardedFact reads F = some F' → F.HoldsAt ε ρ h → F'.HoldsAt ε ρ h := by
  intro F
  induction F with
  | guarded s p t B ih =>
    intro F' hab ha
    simp only [lowerGuardedFact] at hab
    split at hab
    · simp only [Option.some.injEq] at hab; subst hab
      obtain ⟨w, hw, hor⟩ := ha
      refine ⟨w, lowerRoot_readGuard hl hr hw, ?_⟩
      cases hB : lowerGuardedFact reads B with
      | none => exact hor
      | some B' => exact hor.imp id (ih hB)
    · cases hab
  | linear F =>
    intro F' hab ha
    simp only [lowerGuardedFact] at hab
    split at hab
    · simp only [Option.some.injEq] at hab; subst hab
      exact (IndexFact.holdsAt_linear_mapVars (renameFact_mapVars (lowerTerm reads) F) fun x _ y hy => by
        cases hy; exact lowerTerm_eq hl hr x).mpr ha
    · cases hab
  | every s p st0 st1 body =>
    intro F' hab ha
    simp only [lowerGuardedFact] at hab
    split at hab
    · simp only [Option.some.injEq] at hab; subst hab
      obtain ⟨w, sto, ls', m0, n, hw, hsto, hls, hm0, hn, hall⟩ := ha
      refine ⟨w, sto, ls', m0, n, lowerRoot_path hl hr hw, hsto, hls,
        by rw [lowerIndexBound_eq hl hr]; exact hm0,
        by rw [lowerIndexBound_eq hl hr]; exact hn,
        fun i hlo hi C' hC' => ?_⟩
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      exact lowerBodyClause_holds hl hr (hall i hlo hi C hC)
    · cases hab
  | _ => intro F' hab; simp [lowerGuardedFact] at hab

/-- A guarded atom restated through read links (`lowerGuardedFact`). -/
def readGuarded (reads : List (Nat × String × Nat)) (a : IndexAtom) : Option IndexAtom :=
  (lowerGuardedFact reads a.fact).map fun f => { a with fact := f }

/-- **The read rule's bridge.** Where a read link gives slot `0` as the field
`f` read from slot `c`, each linear atom naming a term rooted at `c` whose path
starts with `f` is restated with that term rooted at slot `0`, its path the
rest (`readBridge`): what the knowledge states of the path, it states of the
read's value; a quantified fact's array, bound and body terms alike
(`readEvery`), a guarded fact's guard path and body alike (`readGuarded`), and
an indexed-element fact's alike (`readAtIndex`). -/
def readAtoms (ls : HeapLinks.Links) (as : List IndexAtom) : List IndexAtom :=
  let reads := (bridgeReads ls).filter (·.2.2 == 0)
  if reads.isEmpty then [] else
  as.filterMap fun a => match a.fact with
    | .linear F => if F.vars.any (fun t => lowerTerm reads t != t) then
        (F.mapVars (some ∘ lowerTerm reads)).map fun F' => { a with fact := .linear F' } else none
    | .every .. => readEvery reads a
    | .guarded .. => readGuarded reads a
    | .atIndex .. | .either .. => readAtIndex reads a
    | _ => none

theorem readAtoms_holds {ls : HeapLinks.Links} {as : List IndexAtom} {ρ h}
    (hl : HeapLinks.Holds ls ρ h) (he : IndexHolds ε as ρ h) : IndexHolds ε (readAtoms ls as) ρ h := by
  have hr : ∀ g ∈ (bridgeReads ls).filter (·.2.2 == 0), g ∈ bridgeReads ls := fun g hg => (List.mem_filter.mp hg).1
  simp only [readAtoms]
  split
  · intro a ha; cases ha
  · intro a ha hc
    obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
    split at hab
    · rename_i F hF
      split at hab
      · obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp hab
        have hbF := he b hb hc
        rw [hF] at hbF
        exact (IndexFact.holdsAt_linear_mapVars hF' fun x _ y hy => by
          cases hy; exact lowerTerm_eq hl hr x).mpr hbF
      · cases hab
    · have hc' : ∀ c, b.cond = some c → tagHolds .truthy (ρ c) = !b.negated := by
        unfold readEvery at hab
        split at hab
        · split at hab
          · simp only [Option.some.injEq] at hab; subst hab; exact hc
          · cases hab
        · cases hab
      exact readEvery_holds hl hr hab (he b hb hc')
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hab
      exact lowerGuardedFact_holds hl hr hf (he b hb hc)
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hab
      exact lowerAtIndexFact_holds hl hr hf (he b hb hc)
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hab
      exact lowerAtIndexFact_holds hl hr hf (he b hb hc)
    · cases hab

def liftReadTerm (ls : HeapLinks.Links) (t : Term) : Term :=
  if t.path.isEmpty && t.kind == .value then liftTerm id (bridgeReads ls) 1 t else t

theorem liftReadTerm_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h) (t : Term) :
    termValue ε ρ h (liftReadTerm ls t) = termValue ε ρ h t := by
  unfold liftReadTerm; split
  · exact liftTerm_eq (r := id) hl (fun _ => rfl) 1 t
  · rfl

/-- A body variable with its free term lifted through one known field read. -/
def liftReadBound (ls : HeapLinks.Links) : Bound → Bound
  | .free t => .free (liftReadTerm ls t)
  | b => b

def liftReadIndexBound (ls : HeapLinks.Links) (b : IndexBound) : IndexBound :=
  { b with base := b.base.map (liftReadTerm ls) }

theorem liftReadIndexBound_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h) (b : IndexBound) :
    (liftReadIndexBound ls b).eval ε ρ h = b.eval ε ρ h := by
  cases b with
  | mk base offset =>
    cases base with
    | none => rfl
    | some t => simp only [liftReadIndexBound, IndexBound.eval, Option.map_some, liftReadTerm_eq hl]

/-- An index shift with its terms lifted through one known field read. -/
def liftReadShift (ls : HeapLinks.Links) (sh : IndexShift) : IndexShift :=
  ⟨sh.terms.map fun (t, c) => (liftReadTerm ls t, c), sh.offset⟩

theorem liftReadShift_eval {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    (sh : IndexShift) (i : Nat) : (liftReadShift ls sh).eval ε ρ h i = sh.eval ε ρ h i := by
  have hterms : ∀ ts : Linear.Form Term,
      ((ts.map fun (t, c) => (liftReadTerm ls t, c)).all fun p => (termValue ε ρ h p.1).isSome) =
        (ts.all fun p => (termValue ε ρ h p.1).isSome) ∧
      Linear.Form.eval (termValuation ε ρ h) (ts.map fun (t, c) => (liftReadTerm ls t, c)) =
        Linear.Form.eval (termValuation ε ρ h) ts := by
    intro ts
    induction ts with
    | nil => simp [Linear.Form.eval]
    | cons hd tl ih =>
      simp only [List.map_cons, List.all_cons, Linear.Form.eval, termValuation, liftReadTerm_eq hl hd.1, ih.1, ih.2,
        and_self]
  obtain ⟨hd, hev⟩ := hterms sh.terms
  simp only [liftReadShift, IndexShift.eval, hd, hev]

/-- Restate linear value terms, indexed-element facts, disjunctions and interval
bounds through one known field read, including the link established by a field
write. Existing paths stay as they are. -/
def liftEveryFact (ls : HeapLinks.Links) : IndexFact → IndexFact
  | .every s p start stop body => .every s p (liftReadIndexBound ls start) (liftReadIndexBound ls stop) body
  | .atIndex s p idx g body =>
    .atIndex s p (liftReadShift ls idx) g (renameClause (liftReadBound ls) body)
  | .linear F => .linear (renameFact (liftReadTerm ls) F)
  | .either A B => .either (liftEveryFact ls A) (liftEveryFact ls B)
  | F => F

theorem liftEveryFact_holds {ls : HeapLinks.Links} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) : ∀ {F : IndexFact}, F.HoldsAt ε ρ h → (liftEveryFact ls F).HoldsAt ε ρ h := by
  intro F
  induction F with
  | every s p st0 st1 body =>
    intro ⟨w, sto, elems, m0, n, hw, hs, he, hm0, hn, hall⟩
    exact ⟨w, sto, elems, m0, n, hw, hs, he,
      (liftReadIndexBound_eq hl st0).trans hm0, (liftReadIndexBound_eq hl st1).trans hn, hall⟩
  | atIndex s p idx g body =>
    intro ⟨w, sto, elems, i, hw, hs, he, hi, hlt, hrest⟩
    have hbody : body.HoldsAt (boundValue ε ρ h elems i) →
        (renameClause (liftReadBound ls) body).HoldsAt (boundValue ε ρ h elems i) := fun hB => by
      refine (LinearClause.holdsAt_mapVars (renameClause_mapVars (liftReadBound ls) body) fun x _ y hy => ?_).mpr hB
      simp only [Function.comp_apply, Option.some.injEq] at hy
      subst hy
      cases x with
      | free t => exact liftReadTerm_eq (ε := ε) hl t
      | _ => rfl
    refine ⟨w, sto, elems, i, hw, hs, he, (liftReadShift_eval hl idx 0).trans hi, hlt, ?_⟩
    cases g with
    | none => exact hbody hrest
    | some _ => exact hrest.imp id (Or.imp id hbody)
  | linear F =>
    intro ha
    exact (IndexFact.holdsAt_linear_mapVars (renameFact_mapVars (liftReadTerm ls) F)
      (fun x _ y hy => by cases hy; exact liftReadTerm_eq hl x)).mpr ha
  | either A B ihA ihB =>
    intro ha
    exact ha.imp ihA ihB
  | index _ | length _ _ | bound _ _ _ | int _ | pastSafe _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ =>
    exact id

def liftEvery (ls : HeapLinks.Links) (a : IndexAtom) : IndexAtom :=
  { a with fact := liftEveryFact ls a.fact }

@[simp] theorem liftEvery_cond (ls : HeapLinks.Links) (a : IndexAtom) : (liftEvery ls a).cond = a.cond := rfl

@[simp] theorem liftEvery_negated (ls : HeapLinks.Links) (a : IndexAtom) : (liftEvery ls a).negated = a.negated := rfl

theorem liftEvery_holds {ls : HeapLinks.Links} {ρ : Env} {h : Heap} {a : IndexAtom}
    (hl : HeapLinks.Holds ls ρ h) (ha : a.fact.HoldsAt ε ρ h) : (liftEvery ls a).fact.HoldsAt ε ρ h :=
  liftEveryFact_holds hl ha

def liftedEvery (ls : HeapLinks.Links) (as : List IndexAtom) : List IndexAtom :=
  (as.filter fun a => match a.fact with
    | .every .. | .atIndex .. | .linear .. => liftEvery ls a != a
    | .either .. => a.fact.hasAtIndex && liftEvery ls a != a
    | _ => false).map (liftEvery ls)

theorem liftedEvery_holds {ls : HeapLinks.Links} {as : List IndexAtom} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) (ha : IndexHolds ε as ρ h) : IndexHolds ε (liftedEvery ls as) ρ h := by
  intro a hm hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
  exact liftEvery_holds hl (ha b (List.mem_filter.mp hb).1 (by simpa only [liftEvery_cond, liftEvery_negated] using hc))

/-- A knowledge with its read atoms (`readAtoms`) added. -/
def withReadAtoms (k : Knowledge) : Knowledge := { k with indices := k.indices ++ readAtoms k.links k.indices ++ liftedEvery k.links k.indices }

theorem withReadAtoms_holds {k : Knowledge} {ρ h} (hk : Holds k ε ρ h) : Holds (withReadAtoms k) ε ρ h :=
  ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha =>
    (List.mem_append.mp ha).elim
      (fun ha => (List.mem_append.mp ha).elim (hk.2.2.2.2.2 a) (readAtoms_holds hk.2.2.1 hk.2.2.2.2.2 a))
      (liftedEvery_holds hk.2.2.1 hk.2.2.2.2.2 a)⟩

/-- A term restated by read links toward the end of its path, field by
field (`lowerTerm`), at most `n` times: where a read link gives slot `v` as
field `f` read from slot `c`, the term rooted at `c` with path `f :: p` is
the term rooted at `v` with path `p`. Each restatement shortens the path, so
`n` the path's length restates it as far as the links reach. -/
def lowerStar (reads : List (Nat × String × Nat)) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => let t' := lowerTerm reads t; if t' == t then t else lowerStar reads n t'

theorem lowerStar_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) :
    ∀ n t, termValue ε ρ h (lowerStar reads n t) = termValue ε ρ h t := by
  intro n
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    simp only [lowerStar]
    split
    · rfl
    · rw [ih]; exact lowerTerm_eq hl hr t

/-- A term restated by every read link toward the end of its path
(`lowerStar`, as far as the links reach). -/
def lowerByLinks (reads : List (Nat × String × Nat)) (t : Term) : Term := lowerStar reads t.path.length t

/-- Lower a spine separation (or a guarded spine separation) through read links:
each array path lowered toward its end (`lowerRoot`). -/
def lowerSpineApartFact (reads : List (Nat × String × Nat)) : IndexFact → Option IndexFact
  | .spineApart a p b q =>
    let ra := lowerRoot reads a p
    let rb := lowerRoot reads b q
    if ra != (a, p) || rb != (b, q) then
      some (.spineApart ra.1 ra.2 rb.1 rb.2)
    else none
  | .guarded s p t B =>
    (lowerSpineApartFact reads B).map (.guarded s p t)
  | _ => none

theorem lowerSpineApartFact_holds {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) :
    ∀ {F G : IndexFact}, lowerSpineApartFact reads F = some G → F.HoldsAt ε ρ h → G.HoldsAt ε ρ h
  | .spineApart a p b q, G, hfg, hF => by
    simp only [lowerSpineApartFact] at hfg
    split at hfg
    · cases hfg
      obtain ⟨va, vb, hva, hvb, hne⟩ := hF
      exact ⟨va, vb, lowerRoot_path hl hr hva, lowerRoot_path hl hr hvb, hne⟩
    · cases hfg
  | .guarded s p t B, G, hfg, hF => by
    simp only [lowerSpineApartFact] at hfg
    obtain ⟨B', hB', rfl⟩ := Option.map_eq_some_iff.mp hfg
    obtain ⟨v, hv, hor⟩ := hF
    exact ⟨v, hv, hor.imp id (lowerSpineApartFact_holds hl hr hB')⟩
  | .index _, _, hfg, _ | .length _ _, _, hfg, _ | .bound _ _ _, _, hfg, _
  | .int _, _, hfg, _ | .pastSafe _, _, hfg, _ | .linear _, _, hfg, _
  | .either _ _, _, hfg, _ | .element _ _ _, _, hfg, _ | .every _ _ _ _ _, _, hfg, _
  | .atIndex _ _ _ _ _, _, hfg, _ | .apart _ _ _ _, _, hfg, _ | .elemSpineApart _ _ _ _, _, hfg, _ | .bufferApart _ _ _ _, _, hfg, _ | .same _ _, _, hfg, _ => by
    simp [lowerSpineApartFact] at hfg

/-- **Facts read modulo the read links.** Each linear atom naming a term
some read link restates (`lowerByLinks`) is restated with every term so
restated; a quantified atom's array, bound and body through one read
(`readEvery`); a spine separation or guarded spine separation through one
read (`lowerSpineApartFact`): what the knowledge states of a path it states of
the value a link holds for it, whenever the fact entered the knowledge. -/
def lowerAtoms (ls : HeapLinks.Links) (as : List IndexAtom) : List IndexAtom :=
  let reads := bridgeReads ls
  if reads.isEmpty then [] else
  as.filterMap fun a => match a.fact with
    | .linear F => if F.vars.any (fun t => lowerByLinks reads t != t) then
        some { a with fact := .linear (renameFact (lowerByLinks reads) F) } else none
    | .every .. => readEvery reads a
    | .guarded .. => (readGuarded reads a).orElse fun _ =>
        (lowerSpineApartFact reads a.fact).map fun f => { a with fact := f }
    | .atIndex .. | .either .. => readAtIndex reads a
    | .spineApart .. => (lowerSpineApartFact reads a.fact).map fun f => { a with fact := f }
    | _ => none

theorem lowerAtoms_holds {ls : HeapLinks.Links} {as : List IndexAtom} {ρ h}
    (hl : HeapLinks.Holds ls ρ h) (he : IndexHolds ε as ρ h) : IndexHolds ε (lowerAtoms ls as) ρ h := by
  have hr : ∀ g ∈ bridgeReads ls, g ∈ bridgeReads ls := fun _ hg => hg
  simp only [lowerAtoms]
  split
  · intro a ha; cases ha
  · intro a ha hc
    obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
    split at hab
    · rename_i F hF
      split at hab
      · cases hab
        have hbF := he b hb hc
        rw [hF] at hbF
        exact (IndexFact.holdsAt_linear_mapVars (renameFact_mapVars (lowerByLinks (bridgeReads ls)) F)
          fun x _ y hy => by cases hy; exact lowerStar_eq hl hr _ x).mpr hbF
      · cases hab
    · have hc' : ∀ c, b.cond = some c → tagHolds .truthy (ρ c) = !b.negated := by
        unfold readEvery at hab
        split at hab
        · split at hab
          · simp only [Option.some.injEq] at hab; subst hab; exact hc
          · cases hab
        · cases hab
      exact readEvery_holds hl hr hab (he b hb hc')
    · cases hrg : readGuarded (bridgeReads ls) b with
      | some a' =>
        simp only [hrg, Option.orElse_some, Option.some.injEq] at hab
        subst hab
        obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hrg
        exact lowerGuardedFact_holds hl hr hf (he b hb hc)
      | none =>
        simp only [hrg, Option.orElse_none] at hab
        obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hab
        exact lowerSpineApartFact_holds hl hr hf (he b hb hc)
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hab
      exact lowerAtIndexFact_holds hl hr hf (he b hb hc)
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hab
      exact lowerAtIndexFact_holds hl hr hf (he b hb hc)
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp hab
      exact lowerSpineApartFact_holds hl hr hf (he b hb hc)
    · cases hab

/-- Whether a linear atom names a term with a nonempty path. -/
def namesPath (a : IndexAtom) : Bool :=
  match a.fact with
  | .linear F => F.vars.any fun t => !t.path.isEmpty
  | _ => false

/-- The restatement a check of target atoms `bs` against source atoms `as`
uses: by the source's read links (`liftTerm`), each slot first taken to its
alias class's representative, where some atom names a path and some read
link is followed; none otherwise. -/
def bridgeOf (ls : HeapLinks.Links) (as bs : List IndexAtom) : Option (Term → Term) :=
  let reads := bridgeReads ls
  if !reads.isEmpty && (as.any namesPath || bs.any namesPath) then
    let rm := HeapLinks.repMap (HeapLinks.classes ls)
    let r := HeapLinks.repOf rm
    let lm := liftReadMap r reads
    let dm := lowerReadMap r reads
    let n := reads.length
    some fun t => liftTermMap r lm n (lowerTermAllMap r dm n t)
  else none

theorem bridgeOf_eq {ls : HeapLinks.Links} {as bs : List IndexAtom} {c : Term → Term} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) (hc : bridgeOf ls as bs = some c) (t : Term) :
    termValue ε ρ h (c t) = termValue ε ρ h t := by
  simp only [bridgeOf] at hc
  split at hc
  · cases hc
    have hr := HeapLinks.repOf_eq (HeapLinks.classes_one hl)
    exact (liftTermMap_eq hl hr _ _).trans (lowerTermAllMap_eq hl hr _ _)
  · cases hc

/-- The known facts restated by a bridge. -/
def bridgeFacts (c : Term → Term) (known : List (Linear.Fact Term)) : List (Linear.Fact Term) :=
  known.filterMap (·.mapVars (some ∘ c))

theorem bridgeFacts_holds {c : Term → Term} {known : List (Linear.Fact Term)} {ρ : Env} {h : Heap}
    (hc : ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t) (hk : ∀ G ∈ known, G.Holds (termValuation ε ρ h)) :
    ∀ G ∈ bridgeFacts c known, G.Holds (termValuation ε ρ h) := by
  intro G hG
  obtain ⟨G₀, hG₀, hm⟩ := List.mem_filterMap.mp hG
  refine (Linear.Fact.holds_mapVars hm fun x _ y hy => ?_).mpr (hk G₀ hG₀)
  cases hy
  simp only [termValuation, hc]

/-- Whether the source states a term defined, itself or a term the bridge
restates to it. -/
def bridgedDefined (c : Term → Term) (a : List IndexAtom) (t : Term) : Bool :=
  termDefined a t || ((definedTerms a).map c).contains t

theorem bridgedDefined_sound {c : Term → Term} {a : List IndexAtom} {t : Term} {ρ : Env} {h : Heap}
    (hc : ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t) (ha : IndexHolds ε a ρ h) (hd : bridgedDefined c a t = true) :
    (termValue ε ρ h t).isSome := by
  rcases Bool.or_eq_true_iff.mp hd with hd | hd
  · exact termDefined_sound ha hd
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hd)
    rw [hc]
    exact definedTerms_sound ha hu

/-- Hash set of all terms defined in `a` and their `c`-images, for `O(1)`
definedness checks across multiple candidates. -/
def bridgedDefinedSet (c : Term → Term) (a : List IndexAtom) : Std.HashSet Term :=
  (definedTerms a).foldl (fun s u => (s.insert u).insert (c u)) {}

/-- Extend a precomputed `bridgedDefinedSet` with terms from extra atoms. -/
def bridgedDefinedSetExtend (c : Term → Term) (s : Std.HashSet Term) (extra : List IndexAtom) : Std.HashSet Term :=
  (definedTerms extra).foldl (fun s u => (s.insert u).insert (c u)) s

theorem bridgedDefinedSetExtend_sound {c : Term → Term} {s : Std.HashSet Term} {extra : List IndexAtom}
    {ρ : Env} {h : Heap}
    (hc : ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t)
    (hs : ∀ t, s.contains t = true → (termValue ε ρ h t).isSome)
    (ha : IndexHolds ε extra ρ h) :
    ∀ t, (bridgedDefinedSetExtend c s extra).contains t = true → (termValue ε ρ h t).isSome := by
  have hstep : ∀ (xs : List Term) (m : Std.HashSet Term),
      (∀ u ∈ xs, (termValue ε ρ h u).isSome) →
      (∀ t, m.contains t = true → (termValue ε ρ h t).isSome) →
      ∀ t, (xs.foldl (fun s u => (s.insert u).insert (c u)) m).contains t = true →
        (termValue ε ρ h t).isSome := by
    intro xs
    induction xs with
    | nil => intro m _ hm t ht; exact hm t ht
    | cons u xs ih =>
      intro m hxs hm
      apply ih _ (fun v hv => hxs v (List.mem_cons_of_mem _ hv))
      intro t ht
      rw [Std.HashSet.contains_insert] at ht
      rcases Bool.or_eq_true_iff.mp ht with heq | ht
      · have heq : c u = t := by simpa using heq
        rw [← heq, hc]
        exact hxs u (List.mem_cons_self ..)
      · rw [Std.HashSet.contains_insert] at ht
        rcases Bool.or_eq_true_iff.mp ht with heq | ht
        · have heq : u = t := by simpa using heq
          rw [← heq]
          exact hxs u (List.mem_cons_self ..)
        · exact hm t ht
  exact hstep (definedTerms extra) s (fun u hu => definedTerms_sound ha hu) hs

theorem bridgedDefinedSet_sound {c : Term → Term} {a : List IndexAtom} {ρ : Env} {h : Heap}
    (hc : ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t) (ha : IndexHolds ε a ρ h) :
    ∀ t, (bridgedDefinedSet c a).contains t = true → (termValue ε ρ h t).isSome :=
  bridgedDefinedSetExtend_sound hc (by intro t ht; simp at ht) ha

/-- `lengthBound` with each term restated by a bridge: the restated index
and length defined, the restated facts entailing the same bounds. -/
def lengthBoundVia (c : Term → Term) (M : List Nat) (a : List IndexAtom) (k : Nat) (strict : Bool) : Bool :=
  let K := Linear.Known.build (bridgeFacts c (linearRaw a)) (bridgeFacts c (rangesRaw a))
  let i := c (.value k)
  bridgedDefined c a i && K.entails (.le [(i, -1)] 0) && K.entails (.le [(i, 1)] ((maxArrayLength : Int) - 1)) &&
    M.any fun y =>
      let n := c (.length y)
      bridgedDefined c a n && K.entails (.le [(i, 1), (n, -1)] (if strict then -1 else 0))

theorem lengthBoundVia_sound {c : Term → Term} {M : List Nat} {a : List IndexAtom} {k : Nat} {strict : Bool}
    {ρ h} {v : Val} (hc : ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t)
    (hM : ∀ y ∈ M, ρ y = v) (hb : lengthBoundVia c M a k strict = true) (ha : IndexHolds ε a ρ h) :
    ∃ s ls b idx, Footprints.spineOf v = some s ∧ h[s]? = some (.arr ls) ∧ ρ k = .num b ∧
      indexOfBits b = some idx ∧ idx + (if strict then 1 else 0) ≤ ls.length := by
  simp only [lengthBoundVia, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨hi, e1⟩, e3⟩, hany⟩ := hb
  obtain ⟨y, hy, hm⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true] at hm
  obtain ⟨hd, e2⟩ := hm
  have hK := Linear.Known.build_holds (bridgeFacts_holds hc (linearRaw_holds ha))
    (bridgeFacts_holds hc (rangesRaw_holds ha))
  have f1 := Linear.Known.entails_sound hK e1
  have f2 := Linear.Known.entails_sound hK e2
  have f3 := Linear.Known.entails_sound hK e3
  simp only [Linear.Fact.Holds, Linear.Form.eval] at f1 f2 f3
  have hdn := bridgedDefined_sound hc ha hd
  rw [hc] at hdn
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hdn
  simp only [termValue_length] at hn
  obtain ⟨s, ls, hs, hl, rfl, -⟩ := lengthOf_spine hn
  have hvn : termValuation ε ρ h (c (.length y)) = ls.length := by simp [termValuation, hc, hn]
  have hdi := bridgedDefined_sound hc ha hi
  rw [hc] at hdi
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hdi
  simp only [termValue_value] at hj
  obtain ⟨b, hb, hsafe⟩ := intValue_safe hj
  have hvi : termValuation ε ρ h (c (.value k)) = j := by simp [termValuation, hc, termValue_value, hj]
  rw [hvi, hvn] at f2; rw [hvi] at f1 f3
  have hm : ((maxArrayLength : Nat) : Int) = 4294967295 := rfl
  refine ⟨s, ls, b, j.toNat, by rw [← hM y hy]; exact hs, hl, hb,
    SafeIntegers.indexOfBits_safe hsafe (by omega) (by omega), by cases strict <;> simp at f2 ⊢ <;> omega⟩

/-- Whether the facts `known`, prepared as `K` with the ranges of `a`'s safe
integers, entail a target linear fact, each target term renamed to a source
term the source states defined (`pickTerm`); with a bridge, each term of the
target and of `known` restated by it, a restated target term defined where
the source states one restated to it defined. -/
def linearEntailed (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom)
    (B : Option (Term → Term)) (K : Linear.Known Term) (known : List (Linear.Fact Term)) (F : Linear.Fact Term) : Bool :=
  match B with
  | none => match F.mapVars (fun t => some (pickTerm M m a t)) with
    | some F' => F'.vars.all (termDefined a) && K.entails F'
    | none => false
  | some c => match F.mapVars (fun t => some (c (pickTerm M m a t))) with
    | some F' => F'.vars.all (bridgedDefined c a) &&
        Linear.entailsWith (bridgeFacts c known) (bridgeFacts c (rangesRaw a)) F'
    | none => false

def IndexBound.defined (a : List IndexAtom) (b : IndexBound) : Bool :=
  match b.base with
  | none => true
  | some t => termDefined a t

theorem IndexBound.defined_sound {a : List IndexAtom} {b : IndexBound} {ρ : Env} {h : Heap}
    (ha : IndexHolds ε a ρ h) (hd : b.defined a = true) : (b.eval ε ρ h).isSome := by
  cases b with
  | mk base offset =>
    cases base with
    | none => rfl
    | some t =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (termDefined_sound ha hd)
      simp [eval, hv]

def IndexBound.pick (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom) (b : IndexBound) : IndexBound :=
  { b with base := b.base.map (pickTerm M m a) }

theorem IndexBound.pick_eq {M : Nat → List Nat} {m : PointClaims.Mapping} {a : List IndexAtom} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (b : IndexBound) :
    (b.pick M m a).eval ε ρ h = b.eval ε (PointClaims.mapEnv m ρ) h := by
  cases b with
  | mk base offset =>
    cases base with
    | none => rfl
    | some t => simp only [pick, eval, Option.map_some, pickTerm_eq hM]

/-- A quantified atom witnesses its array's element spine, independently of
its bounds and body. -/
def elementsKnown (M : Nat → List Nat) (m : PointClaims.Mapping) (as : List IndexAtom)
    (s : Nat) (p : List String) : Bool :=
  as.any fun a => a.cond.isNone && match a.fact with
    | .every x q _ _ _ => (M (PointClaims.slot m s)).contains x && q == p
    | _ => false

theorem elementsKnown_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {as : List IndexAtom}
    {s : Nat} {p : List String} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (ha : IndexHolds ε as ρ h)
    (hk : elementsKnown M m as s p = true) :
    ∃ w sto ls, readPath h (PointClaims.mapEnv m ρ s) p = some w ∧
      elementsOf w = some sto ∧ h[sto]?.bind spineEntries = some ls := by
  obtain ⟨a, hm, ha0⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true] at ha0
  obtain ⟨hc, hf⟩ := ha0
  have hF := ha a hm (fun c hc' => by
    rw [Option.isNone_iff_eq_none.mp hc] at hc'; cases hc')
  split at hf
  · rename_i x q st0 st1 body hfact
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hf
    obtain ⟨hx, rfl⟩ := hf
    rw [hfact] at hF
    obtain ⟨w, sto, ls, _, _, hp, hs, hl, _⟩ := hF
    exact ⟨w, sto, ls, by simpa [PointClaims.mapEnv, hM _ _ hx] using hp, hs, hl⟩
  · cases hf

/-- Whether a target atom follows from the source's linear facts, prepared as
`K` (`knownOf a`): an unconditional `int` or `bound` atom they give; a linear
atom they entail, unconditional from the unconditional facts, conditional on
a slot from those with the facts conditional on a source slot of its class
at the same answer. -/
def linearFollowsIn (K : Linear.Known Term) (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom)
    (B : Option (Term → Term)) (t : IndexAtom) : Bool :=
  match t.fact with
  | .linear F => match t.cond with
    | none => linearEntailed M m a B K (linearRaw a) F
    | some c' => (M (PointClaims.slot m c')).any fun c =>
        let known := linearRaw a ++ condFacts a c t.negated
        linearEntailed M m a B (Linear.Known.build known (rangesRaw a)) known F
  | .every s p start stop _ =>
      let lo := start.pick M m a
      let hi := stop.pick M m a
      let len := HeapKnowledge.Term.now .length s p
      lo.defined a && hi.defined a &&
        ((stop == IndexBound.ofTerm len &&
            (linearEntailed M m a B K (linearRaw a) (.le [(len, 1)] 0) ||
             linearEntailed M m a B K (linearRaw a) (stop.leFact start))) ||
         ((elementsKnown M m a s p || termDefined a (pickTerm M m a len)) &&
            (linearEntailed M m a B K (linearRaw a) (stop.leFact .zero) ||
             linearEntailed M m a B K (linearRaw a) (stop.leFact start))))
  | .bound x k st =>
      t.cond.isNone && (lengthBoundIn K (M (PointClaims.slot m x)) a (pickSlot M m a k) st ||
        match B with
        | some c => lengthBoundVia c (M (PointClaims.slot m x)) a (pickSlot M m a k) st
        | none => false)
  | .int k => t.cond.isNone && (intSlot a (pickSlot M m a k) ||
      match B with
      | some c => bridgedDefined c a (c (.value (pickSlot M m a k)))
      | none => false)
  | _ => false

/-- `linearFollowsIn` over the source's own facts. -/
def linearFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom)
    (B : Option (Term → Term)) (t : IndexAtom) : Bool :=
  linearFollowsIn (knownOf a) M m a B t

theorem linearEntailed_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {a : List IndexAtom}
    {B : Option (Term → Term)} {known : List (Linear.Fact Term)} {F : Linear.Fact Term} {ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hB : ∀ c, B = some c → ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t)
    {K : Linear.Known Term} (hf : linearEntailed M m a B K known F = true) (ha : IndexHolds ε a ρ h)
    (hK : K.Holds (termValuation ε ρ h)) (hk : ∀ G ∈ known, G.Holds (termValuation ε ρ h)) :
    (IndexFact.linear F).HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  unfold linearEntailed at hf
  split at hf
  · split at hf
    · rename_i F' hF'
      simp only [Bool.and_eq_true, List.all_eq_true] at hf
      obtain ⟨hv, he⟩ := hf
      have hv' : ∀ x ∈ F.vars, ∀ y, (fun t => some (pickTerm M m a t)) x = some y →
          termValuation ε ρ h y = termValuation ε (PointClaims.mapEnv m ρ) h x := by
        intro x _ y hy; cases hy; simp only [termValuation, pickTerm_eq hM]
      refine ⟨fun x hx => ?_, (Linear.Fact.holds_mapVars hF' hv').mp
        (Linear.Known.entails_sound hK he)⟩
      obtain ⟨y, hy, hxy⟩ := Linear.Fact.mapVars_vars_fwd hF' x hx
      cases hxy
      have := termDefined_sound ha (hv _ hy)
      rw [pickTerm_eq hM] at this
      exact this
    · cases hf
  · rename_i c
    have hc := hB c rfl
    split at hf
    · rename_i F' hF'
      simp only [Bool.and_eq_true, List.all_eq_true] at hf
      obtain ⟨hv, he⟩ := hf
      have hv' : ∀ x ∈ F.vars, ∀ y, (fun t => some (c (pickTerm M m a t))) x = some y →
          termValuation ε ρ h y = termValuation ε (PointClaims.mapEnv m ρ) h x := by
        intro x _ y hy; cases hy; simp only [termValuation, hc, pickTerm_eq hM]
      refine ⟨fun x hx => ?_, (Linear.Fact.holds_mapVars hF' hv').mp
        (Linear.entailsWith_sound he (bridgeFacts_holds hc hk) (bridgeFacts_holds hc (rangesRaw_holds ha)))⟩
      obtain ⟨y, hy, hxy⟩ := Linear.Fact.mapVars_vars_fwd hF' x hx
      cases hxy
      have hd := bridgedDefined_sound hc ha (hv _ hy)
      rw [hc, pickTerm_eq hM] at hd
      exact hd
    · cases hf

theorem linearFollowsIn_sound {K : Linear.Known Term} {M : Nat → List Nat} {m : PointClaims.Mapping} {a : List IndexAtom}
    {B : Option (Term → Term)} {t : IndexAtom} {ρ h} (hK : K.Holds (termValuation ε ρ h))
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hB : ∀ c, B = some c → ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t)
    (hf : linearFollowsIn K M m a B t = true) (ha : IndexHolds ε a ρ h)
    (hcond : ∀ c, t.cond = some c → tagHolds .truthy (PointClaims.mapEnv m ρ c) = !t.negated) :
    t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  unfold linearFollowsIn at hf
  cases ht : t.fact with
  | int k =>
    rw [ht] at hf
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
    rcases hf.2 with hi | hi
    · have := intSlot_sound ha hi
      rw [pickSlot_eq hM] at this
      exact this
    · cases hBv : B with
      | none => rw [hBv] at hi; cases hi
      | some c =>
        rw [hBv] at hi
        have hc := hB c hBv
        have := bridgedDefined_sound hc ha hi
        rw [hc, termValue_value, pickSlot_eq hM] at this
        exact this
  | linear F =>
    rw [ht] at hf
    simp only at hf
    split at hf
    · exact linearEntailed_sound hM hB hf ha hK (linearRaw_holds ha)
    · rename_i c' hc'
      obtain ⟨c, hc, hf⟩ := List.any_eq_true.mp hf
      have hcv : tagHolds .truthy (ρ c) = !t.negated := by
        rw [hM _ _ hc]; exact hcond c' hc'
      have hkn : ∀ G ∈ linearRaw a ++ condFacts a c t.negated, G.Holds (termValuation ε ρ h) := by
        intro G hG
        rcases List.mem_append.mp hG with hG | hG
        · exact linearRaw_holds ha G hG
        · exact condFacts_holds ha hcv G hG
      exact linearEntailed_sound hM hB hf ha (Linear.Known.build_holds hkn (rangesRaw_holds ha)) hkn
  | bound x k st =>
    rw [ht] at hf
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
    obtain ⟨s, ls, b, idx, hs, hl, hb, hidx, hle⟩ : ∃ s ls b idx, Footprints.spineOf (PointClaims.mapEnv m ρ x) = some s ∧
        h[s]? = some (.arr ls) ∧ ρ (pickSlot M m a k) = .num b ∧ indexOfBits b = some idx ∧
        idx + (if st then 1 else 0) ≤ ls.length := by
      rcases hf.2 with hb | hb
      · exact lengthBoundIn_sound hK (v := PointClaims.mapEnv m ρ x) (fun y hy => hM _ y hy) hb ha
      · cases hBv : B with
        | none => rw [hBv] at hb; cases hb
        | some c =>
          rw [hBv] at hb
          exact lengthBoundVia_sound (hB c hBv) (v := PointClaims.mapEnv m ρ x) (fun y hy => hM _ y hy) hb ha
    rw [pickSlot_eq hM] at hb
    exact ⟨s, ls, b, idx, hs, hl, hb, hidx, hle⟩
  | every s p start stop body =>
    rw [ht] at hf
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
    obtain ⟨⟨hlo, hhi⟩, hcase⟩ := hf
    obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.mp (IndexBound.defined_sound ha hlo)
    obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp (IndexBound.defined_sound ha hhi)
    rw [IndexBound.pick_eq hM] at hm0 hn0
    rcases hcase with ⟨rfl, hle | hle⟩ | ⟨harr, hle | hle⟩
    · have hlin := linearEntailed_sound hM hB hle ha hK (linearRaw_holds ha)
      have hd := hlin.1 (HeapKnowledge.Term.now .length s p) (by simp [Linear.Fact.vars])
      obtain ⟨w, n, hw, hn, hterm⟩ := termValue_isSome hd rfl
      obtain ⟨sto, ls, hsto, hls, rfl, -⟩ := lengthOf_spine hn
      have hlen0 := hlin.2
      simp only [Linear.Fact.Holds, Linear.Form.eval, termValuation, hterm, Option.getD_some, Int.one_mul, Int.add_zero] at hlen0
      simp only [IndexBound.ofTerm, IndexBound.eval, hterm, Option.map_some, Int.add_zero, Option.some.injEq] at hn0
      subst hn0
      exact ⟨w, sto, ls, m0, ls.length, hw, elementsOf_spine hsto, by rw [hls]; rfl, hm0,
        by simp [IndexBound.ofTerm, IndexBound.eval, hterm], fun i _ hi => by omega⟩
    · have hlin := linearEntailed_sound hM hB hle ha hK (linearRaw_holds ha)
      have hn' : (termValue ε (PointClaims.mapEnv m ρ) h (HeapKnowledge.Term.now .length s p)).isSome := by
        simp only [IndexBound.ofTerm, IndexBound.eval, Option.map_eq_some_iff] at hn0
        obtain ⟨v, hv, -⟩ := hn0; simp [hv]
      obtain ⟨w, n, hw, hn, hterm⟩ := termValue_isSome hn' rfl
      obtain ⟨sto, ls, hsto, hls, rfl, -⟩ := lengthOf_spine hn
      have hle' := IndexBound.leFact_sound hn0 hm0 hlin.2
      exact ⟨w, sto, ls, m0, n0, hw, elementsOf_spine hsto, by rw [hls]; rfl, hm0, hn0, fun i h1 h2 => by omega⟩
    · obtain ⟨w, sto, ls, hp, hs, hl⟩ : ∃ w sto ls, readPath h (PointClaims.mapEnv m ρ s) p = some w ∧
          elementsOf w = some sto ∧ h[sto]?.bind spineEntries = some ls := by
        rcases harr with hk | hlen
        · exact elementsKnown_sound hM ha hk
        · have hd := termDefined_sound ha hlen
          rw [pickTerm_eq hM] at hd
          obtain ⟨w, _, hp, hk, _⟩ := termValue_isSome hd rfl
          obtain ⟨sto, ls, hs, hl, _, _⟩ := lengthOf_spine hk
          exact ⟨w, sto, ls, hp, elementsOf_spine hs, by rw [hl]; rfl⟩
      have hlin := linearEntailed_sound hM hB hle ha hK (linearRaw_holds ha)
      have hle' := IndexBound.leFact_sound hn0 (a := stop) (b := .zero) (mb := 0) rfl hlin.2
      exact ⟨w, sto, ls, m0, n0, hp, hs, hl, hm0, hn0, fun i _ hi => by omega⟩
    · obtain ⟨w, sto, ls, hp, hs, hl⟩ : ∃ w sto ls, readPath h (PointClaims.mapEnv m ρ s) p = some w ∧
          elementsOf w = some sto ∧ h[sto]?.bind spineEntries = some ls := by
        rcases harr with hk | hlen
        · exact elementsKnown_sound hM ha hk
        · have hd := termDefined_sound ha hlen
          rw [pickTerm_eq hM] at hd
          obtain ⟨w, _, hp, hk, _⟩ := termValue_isSome hd rfl
          obtain ⟨sto, ls, hs, hl, _, _⟩ := lengthOf_spine hk
          exact ⟨w, sto, ls, hp, elementsOf_spine hs, by rw [hl]; rfl⟩
      have hlin := linearEntailed_sound hM hB hle ha hK (linearRaw_holds ha)
      have hle' := IndexBound.leFact_sound hn0 hm0 hlin.2
      exact ⟨w, sto, ls, m0, n0, hp, hs, hl, hm0, hn0, fun i h1 h2 => by omega⟩
  | index _ | length _ _ | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => rw [ht] at hf; cases hf

theorem linearFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {a : List IndexAtom}
    {B : Option (Term → Term)} {t : IndexAtom} {ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hB : ∀ c, B = some c → ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t)
    (hf : linearFollows M m a B t = true) (ha : IndexHolds ε a ρ h)
    (hcond : ∀ c, t.cond = some c → tagHolds .truthy (PointClaims.mapEnv m ρ c) = !t.negated) :
    t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h :=
  linearFollowsIn_sound (knownOf_holds ha) hM hB hf ha hcond

/-- The linear facts known where a target atom's condition holds: the
source's facts `K` for an unconditional target; for one conditional on slot
`c'`, the source's unconditional linear facts with those conditional on a
slot `c` of `c'`'s class at the same answer (`condFacts`), as
`linearFollowsIn` reads them. Whether those of some such `c` entail `goal`. -/
def entailsUnder (K : Linear.Known Term) (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom)
    (t : IndexAtom) (goal : Linear.Fact Term) : Bool :=
  match t.cond with
  | none => K.entails goal
  | some c' => (M (PointClaims.slot m c')).any fun c =>
      (Linear.Known.build (linearRaw a ++ condFacts a c t.negated) (rangesRaw a)).entails goal

theorem entailsUnder_sound {K : Linear.Known Term} {M : Nat → List Nat} {m : PointClaims.Mapping}
    {a : List IndexAtom} {t : IndexAtom} {goal : Linear.Fact Term} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hK : K.Holds (termValuation ε ρ h)) (ha : IndexHolds ε a ρ h)
    (hcond : ∀ c, t.cond = some c → tagHolds .truthy (PointClaims.mapEnv m ρ c) = !t.negated)
    (he : entailsUnder K M m a t goal = true) : goal.Holds (termValuation ε ρ h) := by
  unfold entailsUnder at he
  split at he
  · exact Linear.Known.entails_sound hK he
  · rename_i c' hc'
    obtain ⟨c, hc, he⟩ := List.any_eq_true.mp he
    have hcv : tagHolds .truthy (ρ c) = !t.negated := by
      rw [hM _ _ hc]; exact hcond c' hc'
    have hkn : ∀ G ∈ linearRaw a ++ condFacts a c t.negated, G.Holds (termValuation ε ρ h) := by
      intro G hG
      rcases List.mem_append.mp hG with hG | hG
      · exact linearRaw_holds ha G hG
      · exact condFacts_holds ha hcv G hG
    exact Linear.Known.entails_sound (Linear.Known.build_holds hkn (rangesRaw_holds ha)) he

/-- **Interval weakening** of a quantified fact: a target `every(s', p, lo', hi', φ)`
follows from a source `every(x, p, lo, hi, φ')` over the array of `s'`'s class
(`M`), whose condition holds wherever the target's does (`condFollows`) and
whose body gives each of the target's (`bodyClauseFollows`), where the
source's facts state `lo'` and `hi'` defined and, where the target's condition
holds, entail `lo ≤ lo'` and `hi' ≤ hi` (`entailsUnder`): every index in
`[lo', hi')` lies in `[lo, hi)`. Equal bounds are its instance. -/
def everySubinterval (K : Linear.Known Term) (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom)
    (t : IndexAtom) : Bool :=
  match t.fact with
  | .every s' p start' stop' body' =>
    let lo' := start'.pick M m a
    let hi' := stop'.pick M m a
    lo'.defined a && hi'.defined a && a.any fun src => condFollows M m src t && match src.fact with
      | .every x q start stop b => (M (PointClaims.slot m s')).contains x && q == p &&
          body'.all (fun F' => b.any fun F => bodyClauseFollows M m F F') &&
          entailsUnder K M m a t (start.leFact lo') &&
          entailsUnder K M m a t (hi'.leFact stop)
      | _ => false
  | _ => false

theorem everySubinterval_sound {K : Linear.Known Term} {M : Nat → List Nat} {m : PointClaims.Mapping}
    {a : List IndexAtom} {t : IndexAtom} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hK : K.Holds (termValuation ε ρ h)) (ha : IndexHolds ε a ρ h)
    (hcond : ∀ c, t.cond = some c → tagHolds .truthy (PointClaims.mapEnv m ρ c) = !t.negated)
    (hf : everySubinterval K M m a t = true) : t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  unfold everySubinterval at hf
  split at hf
  · rename_i s' p start' stop' body' hfact
    rw [hfact]
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨hloDef, hhiDef⟩, hany⟩ := hf
    obtain ⟨src, hsrc, hm⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true] at hm
    obtain ⟨hcd, hm⟩ := hm
    have hS := ha src hsrc (condFollows_cond hM hcd hcond)
    split at hm
    · rename_i x q start stop b hsf
      rw [hsf] at hS
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨⟨⟨hx, rfl⟩, hb⟩, hentLo⟩, hentHi⟩ := hm
      obtain ⟨w, sto, ls, m0, n0, hw, hsto, hls, hm0, hn0, hall⟩ := hS
      obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp (IndexBound.defined_sound ha hloDef)
      obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp (IndexBound.defined_sound ha hhiDef)
      have hleLo := IndexBound.leFact_sound hm0 hm' (entailsUnder_sound hM hK ha hcond hentLo)
      have hleHi := IndexBound.leFact_sound hn' hn0 (entailsUnder_sound hM hK ha hcond hentHi)
      have hs' : PointClaims.mapEnv m ρ s' = ρ x := (hM _ _ (List.contains_iff_mem.mp hx)).symm
      refine ⟨w, sto, ls, m', n', by rw [hs']; exact hw, hsto, hls,
        by rw [← IndexBound.pick_eq hM]; exact hm',
        by rw [← IndexBound.pick_eq hM]; exact hn',
        fun i hlo hi F' hF' => ?_⟩
      obtain ⟨F, hF, hbf⟩ := List.any_eq_true.mp (hb F' hF')
      exact bodyClauseFollows_sound hM hbf (hall i (by omega) (by omega) F hF)
    · cases hm
  · cases hf

/-- Interpret each element guard relative to the array binding its index. -/
def absoluteElemTarget (s : Nat) (p : List String) : ElemTarget → ElemTarget
  | .self ep => .parallel s p .zero ep
  | t@(.parallel ..) => t

private theorem absoluteElemTarget_read {ρ : Env} {h : Heap} {s : Nat} {p : List String}
    {w : Val} {sto : Nat} {ls : List (Option Nat)}
    (hp : readPath h (ρ s) p = some w) (hs : elementsOf w = some sto)
    (hl : h[sto]?.bind spineEntries = some ls) (i : Nat) (t : ElemTarget) :
    (absoluteElemTarget s p t).read ε ρ h ls i = t.read ε ρ h ls i := by
  cases t with
  | self ep => simp [absoluteElemTarget, ElemTarget.read, hp, hs, hl]
  | parallel _ _ _ _ => rfl

/-- A linear body with no possible integer valuation cannot discharge a guard. -/
def impossibleLinearBody : LinearClause Bound → Bool
  | .atom (.le [] bound) => bound < 0
  | .atom (.ne [] bound) => bound == 0
  | .atom _ => false
  | .either a b => impossibleLinearBody a && impossibleLinearBody b

private theorem impossibleLinearBody_sound {val : Bound → Option Int} :
    ∀ {b : LinearClause Bound}, impossibleLinearBody b = true → b.HoldsAt val → False
  | .atom (.le [] bound), hc, hb => by
    have hc' : bound < 0 := of_decide_eq_true hc
    have hb' : 0 ≤ bound := hb.2
    omega
  | .atom (.ne [] bound), hc, hb => by
    have hc' : bound = 0 := beq_iff_eq.mp hc
    exact hb.2 hc'.symm
  | .atom (.le (_ :: _) _), hc, _ | .atom (.ne (_ :: _) _), hc, _ => by cases hc
  | .either a b, hc, hb => by
    obtain ⟨ha, hb'⟩ := Bool.and_eq_true_iff.mp hc
    exact hb.elim (impossibleLinearBody_sound ha) (impossibleLinearBody_sound hb')

/-- A body clause with no satisfying interpretation (`⊥`, or `⊥ ∨ ⊥`). -/
def impossibleBody : BodyClause → Bool
  | .clause c => impossibleLinearBody c
  | .guarded .. => false
  | .either a b => impossibleBody a && impossibleBody b

theorem impossibleBody_sound {ε : EntryState} {ρ : Env} {h : Heap} {ls : List (Option Nat)} {i : Nat} :
    ∀ {b : BodyClause}, impossibleBody b = true → b.HoldsAt ε ρ h ls i → False
  | .clause _, hc, hb => impossibleLinearBody_sound hc hb
  | .guarded .., hc, _ => by cases hc
  | .either _ _, hc, hb => by
    obtain ⟨ha, hb'⟩ := Bool.and_eq_true_iff.mp hc
    exact hb.elim (impossibleBody_sound ha) (impossibleBody_sound hb')

/-- A quantified guard witnesses its element read where it holds through its
tag, or where its read is one that can fail (`ElemTarget.ownElement`), since
its continuation then also needs the read. It fixes the tag when its
continuation is impossible. -/
def elementGuardReadFollows (M : Nat → List Nat) (m : PointClaims.Mapping)
    (s s' : Nat) (p p' : List String) (source : BodyClause) (target : ElemTarget)
    (want : Option GuardTag) : Bool :=
  match source with
  | .guarded t g b =>
    elemTargetFollows M m (absoluteElemTarget s p t) (absoluteElemTarget s' p' target) &&
      match want with
      | none => !t.ownElement || impossibleBody b
      | some tag => g == tag && impossibleBody b
  | .clause _ | .either _ _ => false

private theorem elementGuardReadFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x)
    {s s' sto sto' i : Nat} {p p' : List String} {w w' : Val} {ls ls' : List (Option Nat)}
    (hp : readPath h (ρ s) p = some w) (hs : elementsOf w = some sto)
    (hl : h[sto]?.bind spineEntries = some ls)
    (hp' : readPath h (PointClaims.mapEnv m ρ s') p' = some w') (hs' : elementsOf w' = some sto')
    (hl' : h[sto']?.bind spineEntries = some ls')
    {b : BodyClause} {target : ElemTarget} {want : Option GuardTag}
    (hf : elementGuardReadFollows M m s s' p p' b target want = true)
    (hb : b.HoldsAt ε ρ h ls i) :
    ∃ v, target.read ε (PointClaims.mapEnv m ρ) h ls' i = some v ∧ ∀ g, want = some g → g.holds v := by
  cases b with
  | clause _ | either _ _ => cases hf
  | guarded source tag body =>
    obtain ⟨he, hg⟩ := Bool.and_eq_true_iff.mp hf
    have hr := elemTargetFollows_sound (ε := ε) (h := h) (ls := ls) (i := i) hM he
    rw [absoluteElemTarget_read hp hs hl] at hr
    have hsp : (absoluteElemTarget s' p' target).read ε (PointClaims.mapEnv m ρ) h ls i =
        (absoluteElemTarget s' p' target).read ε (PointClaims.mapEnv m ρ) h ls' i := by
      cases target <;> rfl
    rw [hsp, absoluteElemTarget_read hp' hs' hl'] at hr
    rcases hb with ⟨v, hv, htag⟩ | ⟨hread, hbody⟩
    · refine ⟨v, hr.symm.trans hv, fun g hg' => ?_⟩
      rw [hg'] at hg
      obtain ⟨htagEq, _⟩ := Bool.and_eq_true_iff.mp hg
      rw [← beq_iff_eq.mp htagEq]
      exact htag
    · cases want with
      | some g =>
        obtain ⟨_, hfalse⟩ := Bool.and_eq_true_iff.mp hg
        exact (impossibleBody_sound hfalse hbody).elim
      | none =>
        rcases Bool.or_eq_true_iff.mp hg with hown | hfalse
        · obtain ⟨v, hv⟩ := hread (by simpa using hown)
          exact ⟨v, hr.symm.trans hv, fun _ h => by cases h⟩
        · exact (impossibleBody_sound hfalse hbody).elim

/-- A guard is established by its tag, or by an established continuation
where its read evaluates: always for the quantified array's own element
(`ElemTarget.ownElement`), otherwise by a witnessed read. -/
def bodyFromGuards (check : ElemTarget → Option GuardTag → Bool) : BodyClause → Bool
  | .clause _ => false
  | .guarded t g b => check t (some g) || ((t.ownElement || check t none) && bodyFromGuards check b)
  | .either a b => bodyFromGuards check a || bodyFromGuards check b

private theorem bodyFromGuards_sound {check : ElemTarget → Option GuardTag → Bool} {ρ : Env} {h : Heap}
    {ls : List (Option Nat)} {i : Nat}
    (hc : ∀ t want, check t want = true →
      ∃ v, t.read ε ρ h ls i = some v ∧ ∀ g, want = some g → g.holds v) :
    ∀ {b : BodyClause}, bodyFromGuards check b = true → b.HoldsAt ε ρ h ls i
  | .clause _, hf => by cases hf
  | .guarded t g _, hf => by
    rcases Bool.or_eq_true_iff.mp hf with hg | hb
    · obtain ⟨v, hv, htag⟩ := hc t (some g) hg
      exact .inl ⟨v, hv, htag g rfl⟩
    · obtain ⟨hr, hb⟩ := Bool.and_eq_true_iff.mp hb
      refine .inr ⟨fun hown => ?_, bodyFromGuards_sound hc hb⟩
      rw [hown, Bool.false_or] at hr
      obtain ⟨v, hv, _⟩ := hc t none hr
      exact ⟨v, hv⟩
  | .either _ _, hf =>
    (Bool.or_eq_true_iff.mp hf).imp (bodyFromGuards_sound hc) (bodyFromGuards_sound hc)

/-- A target guarded body holds where the same element test is known for an
interval covering its domain. Its array must itself have an element spine. -/
def everyGuards (K : Linear.Known Term) (M : Nat → List Nat) (m : PointClaims.Mapping)
    (a : List IndexAtom) (t : IndexAtom) : Bool :=
  match t.fact with
  | .every s' p' start' stop' body' =>
    let lo := start'.pick M m a
    let hi := stop'.pick M m a
    let len := pickTerm M m a (Term.now .length s' p')
    lo.defined a && hi.defined a && (termDefined a len || elementsKnown M m a s' p') &&
      body'.all (bodyFromGuards fun target want =>
        a.any fun src => condFollows M m src t && match src.fact with
          | .every s p start stop body =>
            body.any (fun b => elementGuardReadFollows M m s s' p p' b target want) &&
              entailsUnder K M m a t (start.leFact lo) &&
              entailsUnder K M m a t (hi.leFact stop)
          | _ => false)
  | _ => false

private theorem everyGuards_sound {K : Linear.Known Term} {M : Nat → List Nat} {m : PointClaims.Mapping}
    {a : List IndexAtom} {t : IndexAtom} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hK : K.Holds (termValuation ε ρ h)) (ha : IndexHolds ε a ρ h)
    (hcond : ∀ c, t.cond = some c → tagHolds .truthy (PointClaims.mapEnv m ρ c) = !t.negated)
    (hf : everyGuards K M m a t = true) : t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  unfold everyGuards at hf
  split at hf
  · rename_i s' p' start' stop' body' hfact
    rw [hfact]
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
    obtain ⟨⟨⟨hdLo, hdHi⟩, harray⟩, hbody⟩ := hf
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp (IndexBound.defined_sound ha hdLo)
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp (IndexBound.defined_sound ha hdHi)
    obtain ⟨w', sto', ls', hp', hs', hl'⟩ :
        ∃ w sto ls, readPath h (PointClaims.mapEnv m ρ s') p' = some w ∧
          elementsOf w = some sto ∧ h[sto]?.bind spineEntries = some ls := by
      rcases harray with hlen | hknown
      · have hlen := termDefined_sound ha hlen
        rw [pickTerm_eq hM] at hlen
        obtain ⟨w, _, hp, hk, _⟩ := termValue_isSome hlen rfl
        obtain ⟨sto, ls, hs, hl, _, _⟩ := lengthOf_spine hk
        exact ⟨w, sto, ls, hp, elementsOf_spine hs, by rw [hl]; rfl⟩
      · exact elementsKnown_sound hM ha hknown
    refine ⟨w', sto', ls', m', n', hp', hs', hl',
      by rw [← IndexBound.pick_eq hM]; exact hm',
      by rw [← IndexBound.pick_eq hM]; exact hn', ?_⟩
    intro i hlo hi b' hb'
    refine bodyFromGuards_sound (fun target want hguard => ?_) (List.all_eq_true.mp hbody b' hb')
    obtain ⟨src, hsrc, hf⟩ := List.any_eq_true.mp hguard
    obtain ⟨hc, hf⟩ := Bool.and_eq_true_iff.mp hf
    have hsrc := ha src hsrc (condFollows_cond hM hc hcond)
    split at hf
    · rename_i s p start stop body hsf
      rw [hsf] at hsrc
      obtain ⟨w, sto, ls, m0, n0, hp, hs, hl, hm0, hn0, hall⟩ := hsrc
      obtain ⟨⟨hb, hentLo⟩, hentHi⟩ := Bool.and_eq_true_iff.mp hf |>.imp Bool.and_eq_true_iff.mp id
      obtain ⟨b, hb, hguard⟩ := List.any_eq_true.mp hb
      have hleLo := IndexBound.leFact_sound hm0 hm' (entailsUnder_sound hM hK ha hcond hentLo)
      have hleHi := IndexBound.leFact_sound hn' hn0 (entailsUnder_sound hM hK ha hcond hentHi)
      exact elementGuardReadFollows_sound hM hp hs hl hp' hs' hl' hguard (hall i (by omega) (by omega) b hb)
    · cases hf
  · cases hf

/-- A quantified fact over an empty domain (`hi ≤ lo` or `hi ≤ 0`) holds
vacuously whenever its array spine and both bounds denote. -/
def everyEmpty (K : Linear.Known Term) (M : Nat → List Nat) (m : PointClaims.Mapping)
    (a : List IndexAtom) (t : IndexAtom) : Bool :=
  match t.fact with
  | .every s' p' start' stop' _ =>
    let lo := start'.pick M m a
    let hi := stop'.pick M m a
    let len := pickTerm M m a (Term.now .length s' p')
    lo.defined a && hi.defined a && (termDefined a len || elementsKnown M m a s' p') &&
      (entailsUnder K M m a t (hi.leFact lo) || (lo != .zero && entailsUnder K M m a t (hi.leFact .zero)))
  | _ => false

private theorem everyEmpty_sound {K : Linear.Known Term} {M : Nat → List Nat} {m : PointClaims.Mapping}
    {a : List IndexAtom} {t : IndexAtom} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hK : K.Holds (termValuation ε ρ h)) (ha : IndexHolds ε a ρ h)
    (hcond : ∀ c, t.cond = some c → tagHolds .truthy (PointClaims.mapEnv m ρ c) = !t.negated)
    (hf : everyEmpty K M m a t = true) : t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  unfold everyEmpty at hf
  split at hf
  · rename_i s' p' start' stop' body' hfact
    rw [hfact]
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
    obtain ⟨⟨⟨hdLo, hdHi⟩, harray⟩, hempty⟩ := hf
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp (IndexBound.defined_sound ha hdLo)
    obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp (IndexBound.defined_sound ha hdHi)
    obtain ⟨w', sto', ls', hp', hs', hl'⟩ :
        ∃ w sto ls, readPath h (PointClaims.mapEnv m ρ s') p' = some w ∧
          elementsOf w = some sto ∧ h[sto]?.bind spineEntries = some ls := by
      rcases harray with hlen | hknown
      · have hlen := termDefined_sound ha hlen
        rw [pickTerm_eq hM] at hlen
        obtain ⟨w, _, hp, hk, _⟩ := termValue_isSome hlen rfl
        obtain ⟨sto, ls, hs, hl, _, _⟩ := lengthOf_spine hk
        exact ⟨w, sto, ls, hp, elementsOf_spine hs, by rw [hl]; rfl⟩
      · exact elementsKnown_sound hM ha hknown
    refine ⟨w', sto', ls', m', n', hp', hs', hl',
      by rw [← IndexBound.pick_eq hM]; exact hm',
      by rw [← IndexBound.pick_eq hM]; exact hn', fun i hlo hi => ?_⟩
    rcases hempty with h1 | h2
    · have := IndexBound.leFact_sound hn' hm' (entailsUnder_sound hM hK ha hcond h1); omega
    · have := IndexBound.leFact_sound hn' (b := .zero) (mb := 0) rfl (entailsUnder_sound hM hK ha hcond h2.2); omega
  · cases hf

/-- A quantified fact follows from a stronger covering interval, from guards
established throughout its domain, or vacuously when its domain is empty. -/
def everyEntailed (K : Linear.Known Term) (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom)
    (t : IndexAtom) : Bool :=
  everySubinterval K M m a t || everyGuards K M m a t || everyEmpty K M m a t

theorem everyEntailed_sound {K : Linear.Known Term} {M : Nat → List Nat} {m : PointClaims.Mapping}
    {a : List IndexAtom} {t : IndexAtom} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hK : K.Holds (termValuation ε ρ h)) (ha : IndexHolds ε a ρ h)
    (hcond : ∀ c, t.cond = some c → tagHolds .truthy (PointClaims.mapEnv m ρ c) = !t.negated)
    (hf : everyEntailed K M m a t = true) : t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  rcases Bool.or_eq_true_iff.mp hf with h1 | h3
  · exact (Bool.or_eq_true_iff.mp h1).elim (everySubinterval_sound hM hK ha hcond) (everyGuards_sound hM hK ha hcond)
  · exact everyEmpty_sound hM hK ha hcond h3

/-! ## Guarded facts (ARITHMETIC.md, "Guarded clauses")

A guarded fact holds where its guard's path reads its tag's value or its
body holds. A read link restates a guard's path toward its root, as the read
bridge restates a term: a path read from a link's value is the path read
from its cell with the link's field before it, the link optional or not
(`ReadGave` reads an absent key as `undefined`). -/

/-- The read links a guard's path follows, as `(cell, field, value)`: the
reads of string-keyed fields, optional ones included. -/
def guardReads (ls : HeapLinks.Links) : List (Nat × String × Nat) :=
  ls.filterMap fun g => if g.alias then none else match g.field with
    | .str f => some (g.cell, f, g.value)
    | .sym _ => none

theorem guardReads_read {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {c v : Nat} {f : String} (hm : (c, f, v) ∈ guardReads ls) (p : List String) :
    readGuard h (ρ c) (f :: p) = readGuard h (ρ v) p := by
  obtain ⟨g, hg, hgm⟩ := List.mem_filterMap.mp hm
  split at hgm
  · cases hgm
  · rename_i ha
    split at hgm
    · rename_i f' hf'
      simp only [Option.some.injEq, Prod.mk.injEq] at hgm
      obtain ⟨rfl, rfl, rfl⟩ := hgm
      have hlg := hl g hg
      have ha' : g.alias = false := by simpa using ha
      simp only [ha', Bool.false_eq_true, ite_false] at hlg
      cases ho : g.optional
      · simp only [ho, Bool.false_eq_true, ite_false] at hlg
        obtain ⟨flds, cd, oid, l, he, hlk, hv⟩ := hlg
        rw [hf'] at hlk
        rw [he]
        simp only [readGuard, hlk, hv]
      · simp only [ho, ite_true] at hlg
        obtain ⟨flds, cd, oid, he, hr⟩ := hlg
        rw [he]
        unfold HeapFacts.ReadGave at hr
        rw [hf'] at hr
        cases hlk : flds.lookup (.str f') with
        | some l => rw [hlk] at hr; simp only [readGuard, hlk, hr]
        | none => rw [hlk] at hr; simp only [readGuard, hlk, hr.1, hr.2, ite_true]
    · cases hgm

/-- A guard's path restated by read links toward its root (`liftTerm`): its
slot taken to a slot of its class (`r`); where a read gives the slot's value
as field `f` read from slot `c`, the path from `c` with `f` before it, at
most `n` times. -/
def liftGuard (r : Nat → Nat) (reads : List (Nat × String × Nat)) : Nat → Nat → List String → Nat × List String
  | 0, s, p => (r s, p)
  | n + 1, s, p => match reads.find? (fun g => r g.2.2 == r s) with
    | some (c, f, _) => liftGuard r reads n c (f :: p)
    | none => (r s, p)

theorem liftGuard_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {r : Nat → Nat} (hr : ∀ x, ρ (r x) = ρ x) :
    ∀ n s p, readGuard h (ρ (liftGuard r (guardReads ls) n s p).1) (liftGuard r (guardReads ls) n s p).2 =
      readGuard h (ρ s) p := by
  intro n
  induction n with
  | zero => intro s p; simp only [liftGuard, hr]
  | succ n ih =>
    intro s p
    simp only [liftGuard]
    split
    · rename_i c f v hfind
      have hm := List.mem_of_find?_eq_some hfind
      have hrv : r v = r s := by simpa using List.find?_some hfind
      rw [ih, guardReads_read hl hm]
      rw [← hr v, hrv, hr]
    · simp only [hr]

/-- A guard's path restated by read links toward its end: where a read link
of a slot of `s`'s class (`r`) gives the field `f` its path starts with as
slot `v`, the path's rest from `v`, at most `n` times. -/
def lowerGuard (reads : List (Nat × String × Nat)) (r : Nat → Nat) : Nat → Nat → List String → Nat × List String
  | 0, s, p => (s, p)
  | _ + 1, s, [] => (s, [])
  | n + 1, s, f :: q =>
    let rs := r s
    match reads.find? (fun g => g.2.1 == f && r g.1 == rs) with
    | some (_, _, v) => lowerGuard reads r n v q
    | none => (s, f :: q)

theorem lowerGuard_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {r : Nat → Nat} (hr : ∀ x, ρ (r x) = ρ x) :
    ∀ n s p, readGuard h (ρ (lowerGuard (guardReads ls) r n s p).1)
      (lowerGuard (guardReads ls) r n s p).2 = readGuard h (ρ s) p := by
  intro n
  induction n with
  | zero => intro s p; rfl
  | succ n ih =>
    intro s p
    cases p with
    | nil => rfl
    | cons f q =>
      simp only [lowerGuard]
      split
      · rename_i c f' v hfind
        have hm := List.mem_of_find?_eq_some hfind
        have hc := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hrc⟩ := hc
        have heq : ρ c = ρ s := by rw [← hr c, hrc, hr]
        rw [ih, ← guardReads_read hl hm q, heq]
      · rfl

/-- Hash-indexed `liftGuard` using a precomputed `liftReadMap`. -/
def liftGuardMap (r : Nat → Nat) (lm : Std.HashMap Nat (Nat × String)) :
    Nat → Nat → List String → Nat × List String
  | 0, s, p => (r s, p)
  | n + 1, s, p => match lm[r s]? with
    | some (c, f) => liftGuardMap r lm n c (f :: p)
    | none => (r s, p)

theorem liftGuardMap_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {r : Nat → Nat} (hr : ∀ x, ρ (r x) = ρ x) :
    ∀ n s p,
      readGuard h (ρ (liftGuardMap r (liftReadMap r (guardReads ls)) n s p).1)
        (liftGuardMap r (liftReadMap r (guardReads ls)) n s p).2 = readGuard h (ρ s) p := by
  intro n
  induction n with
  | zero => intro s p; simp only [liftGuardMap, hr]
  | succ n ih =>
    intro s p
    simp only [liftGuardMap]
    split
    · rename_i c f hfind
      obtain ⟨v, hm, hrv⟩ := liftReadMap_mem hfind
      rw [ih, guardReads_read hl hm]
      rw [← hr v, hrv, hr]
    · simp only [hr]

/-- Hash-indexed `lowerGuard` using a precomputed `lowerReadMap`. -/
def lowerGuardMap (dm : Std.HashMap (Nat × String) Nat) (r : Nat → Nat) :
    Nat → Nat → List String → Nat × List String
  | 0, s, p => (s, p)
  | _ + 1, s, [] => (s, [])
  | n + 1, s, f :: q => match dm[(r s, f)]? with
    | some v => lowerGuardMap dm r n v q
    | none => (s, f :: q)

theorem lowerGuardMap_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {r : Nat → Nat} (hr : ∀ x, ρ (r x) = ρ x) :
    ∀ n s p,
      readGuard h (ρ (lowerGuardMap (lowerReadMap r (guardReads ls)) r n s p).1)
        (lowerGuardMap (lowerReadMap r (guardReads ls)) r n s p).2 = readGuard h (ρ s) p := by
  intro n
  induction n with
  | zero => intro s p; rfl
  | succ n ih =>
    intro s p
    cases p with
    | nil => rfl
    | cons f q =>
      simp only [lowerGuardMap]
      split
      · rename_i v hfind
        obtain ⟨c, hm, hrc⟩ := lowerReadMap_mem hfind
        have heq : ρ c = ρ s := by rw [← hr c, hrc, hr]
        rw [ih, ← guardReads_read hl hm q, heq]
      · rfl

/-- The left sides of the sum rule's disjunctions on slot `k`: where `k`
holds no double `2^53`, each holds. -/
def pastLefts (as : List IndexAtom) (k : Nat) : List IndexAtom :=
  as.filterMap fun a => match a.cond, a.fact with
    | none, .either A (.pastSafe k') => if k' == k then some { fact := A } else none
    | _, _ => none

theorem pastLefts_holds {as : List IndexAtom} {ρ h k} (he : IndexHolds ε as ρ h)
    (hk : ¬ (IndexFact.pastSafe k).HoldsAt ε ρ h) : IndexHolds ε (pastLefts as k) ρ h := by
  intro b hb _
  obtain ⟨a, ha, hm⟩ := List.mem_filterMap.mp hb
  split at hm
  · rename_i A k' hcn hf
    split at hm
    · rename_i hkk
      cases hm
      have hat := he a ha (fun c hc => by rw [hcn] at hc; cases hc)
      rw [hf] at hat
      simp only [beq_iff_eq] at hkk
      subst hkk
      exact hat.resolve_right hk
    · cases hm
  · cases hm

/-- The left sides of the sum rule's disjunctions (`IndexFact.pastSafe` on
the right) whose slot the atoms state a safe integer: the right side, the
double `2^53`, is no safe integer (`pastClash`). -/
def releasePast (as : List IndexAtom) : List IndexAtom :=
  as.filterMap fun a => match a.cond, a.fact with
    | none, .either A (.pastSafe k) => if intSlot as k then some { fact := A } else none
    | _, _ => none

theorem releasePast_holds {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    IndexHolds ε (releasePast as) ρ h := by
  intro b hb _
  obtain ⟨a, ha, hm⟩ := List.mem_filterMap.mp hb
  split at hm
  · rename_i A k hcn hf
    split at hm
    · rename_i hk
      cases hm
      have hat := he a ha (fun c hc => by rw [hcn] at hc; cases hc)
      rw [hf] at hat
      rcases hat with hA | hB
      · exact hA
      · have hi := intSlot_sound he hk
        simp only [IndexFact.HoldsAt] at hB
        rw [hB] at hi
        simp [intValue, SafeIntegers.safeIntOfBits_pastSafe] at hi
    · cases hm
  · cases hm

/-- The bodies of every unconditional guarded atom in `as` whose guard has tag
`t` at a path `lg` restates to the same target as `(s, p)`. -/
def sameGuardBodies (lg : Nat → List String → Nat × List String) (as : List IndexAtom)
    (s : Nat) (p : List String) (t : GuardTag) : List IndexAtom :=
  let goal := lg s p
  as.filterMap fun a => match a.cond, a.fact with
    | none, .guarded s' p' t' B' => if t' == t && lg s' p' == goal then some { fact := B' } else none
    | _, _ => none

theorem sameGuardBodies_mem {lg : Nat → List String → Nat × List String} {as : List IndexAtom}
    {s : Nat} {p : List String} {t : GuardTag} {ρ h}
    (hlg : ∀ s p, readGuard h (ρ (lg s p).1) (lg s p).2 = readGuard h (ρ s) p)
    (ha : IndexHolds ε as ρ h) {b : IndexAtom} (hb : b ∈ sameGuardBodies lg as s p t) :
    ∃ v, readGuard h (ρ s) p = some v ∧ (t.holds v ∨ b.fact.HoldsAt ε ρ h) := by
  simp only [sameGuardBodies, List.mem_filterMap] at hb
  obtain ⟨a, haa, hm⟩ := hb
  split at hm
  · rename_i s' p' t' B' hcond hfa
    split at hm
    · rename_i hmatch
      cases hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      obtain ⟨rfl, hpath⟩ := hmatch
      have hat := ha a haa fun c hc => by rw [hcond] at hc; cases hc
      rw [hfa] at hat
      obtain ⟨v, hv, hor⟩ := hat
      exact ⟨v, by rw [← hlg s p, ← hpath, hlg]; exact hv, hor⟩
    · cases hm
  · cases hm

/-- Precomputed per-guard bodies and lazy extended linear/definedness caches
for one normalized guard key `(lg s p, t)`. -/
structure SameGuardEntry where
  bodies : List IndexAtom
  bodySet : Std.HashSet IndexFact
  known : Thunk (Linear.Known Term)
  defSet : Thunk (Std.HashSet Term)

/-- Precomputed linear, definedness, unconditional-fact, and per-guard caches
passed into `guardEntailsIn` so repeated candidates on one atom list run in
`O(1)` per guard and share `Linear.Known.add` work per distinct guard key. -/
structure GuardLinearCache where
  known : Thunk (Linear.Known Term)
  defSet : Thunk (Std.HashSet Term)
  uncondSet : Option (Std.HashSet IndexFact) := none
  sameMap : Option (Std.HashMap ((Nat × List String) × GuardTag) SameGuardEntry) := none

def GuardLinearCache.insertGuarded (lg : Nat → List String → Nat × List String)
    (m : Std.HashMap ((Nat × List String) × GuardTag) (List IndexAtom)) (a : IndexAtom) :
    Std.HashMap ((Nat × List String) × GuardTag) (List IndexAtom) :=
  if a.cond.isNone then match a.fact with
  | .guarded s p t B =>
    let key := (lg s p, t)
    m.insert key ({ fact := B } :: m.getD key [])
  | _ => m
  else m

def GuardLinearCache.build (lt : Term → Term) (lg : Nat → List String → Nat × List String)
    (known : Thunk (Linear.Known Term)) (defSet : Thunk (Std.HashSet Term))
    (as : List IndexAtom) : GuardLinearCache :=
  let uncondSet := as.foldl (fun s a => if a.cond.isNone then s.insert a.fact else s) {}
  let rawSame : Std.HashMap ((Nat × List String) × GuardTag) (List IndexAtom) :=
    as.reverse.foldl (GuardLinearCache.insertGuarded lg) {}
  let sameMap := rawSame.map fun _ bodies =>
    let bodySet := bodies.foldl (fun s a => s.insert a.fact) {}
    let sameK := Thunk.mk fun _ => (bodies.flatMap fun a => bridgeFacts lt (factLinear a.fact)).foldl Linear.Known.add known.get
    let sameD := Thunk.mk fun _ => bridgedDefinedSetExtend lt defSet.get bodies
    { bodies, bodySet, known := sameK, defSet := sameD }
  { known, defSet, uncondSet := some uncondSet, sameMap := some sameMap }

def GuardLinearCache.Valid (ε : EntryState) (ρ : Env) (h : Heap) (c : GuardLinearCache) : Prop :=
  c.known.get.Holds (termValuation ε ρ h) ∧
  (∀ t, c.defSet.get.contains t = true → (termValue ε ρ h t).isSome) ∧
  (∀ us, c.uncondSet = some us → ∀ F, us.contains F = true → F.HoldsAt ε ρ h) ∧
  (∀ sm, c.sameMap = some sm → ∀ (k : (Nat × List String) × GuardTag) (entry : SameGuardEntry), sm[k]? = some entry →
    (∀ b ∈ entry.bodies, ∃ v, readGuard h (ρ k.1.1) k.1.2 = some v ∧ (k.2.holds v ∨ b.fact.HoldsAt ε ρ h)) ∧
    ((∀ b ∈ entry.bodies, b.fact.HoldsAt ε ρ h) →
      entry.known.get.Holds (termValuation ε ρ h) ∧
      (∀ t, entry.defSet.get.contains t = true → (termValue ε ρ h t).isSome) ∧
      (∀ F, entry.bodySet.contains F = true → F.HoldsAt ε ρ h)))

theorem GuardLinearCache.build_valid {lt : Term → Term} {lg : Nat → List String → Nat × List String}
    {known : Thunk (Linear.Known Term)} {defSet : Thunk (Std.HashSet Term)} {as : List IndexAtom}
    {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hlg : ∀ s p, readGuard h (ρ (lg s p).1) (lg s p).2 = readGuard h (ρ s) p)
    (hK : known.get.Holds (termValuation ε ρ h))
    (hD : ∀ t, defSet.get.contains t = true → (termValue ε ρ h t).isSome)
    (ha : IndexHolds ε as ρ h) :
    (GuardLinearCache.build lt lg known defSet as).Valid ε ρ h := by
  have huncond : ∀ F, (as.foldl (fun (s : Std.HashSet IndexFact) a => if a.cond.isNone then s.insert a.fact else s) {}).contains F = true →
      F.HoldsAt ε ρ h := by
    have hstep : ∀ (xs : List IndexAtom) (s : Std.HashSet IndexFact),
        (∀ a ∈ xs, a ∈ as) →
        (∀ F, s.contains F = true → F.HoldsAt ε ρ h) →
        ∀ F, (xs.foldl (fun s a => if a.cond.isNone then s.insert a.fact else s) s).contains F = true → F.HoldsAt ε ρ h := by
      intro xs
      induction xs with
      | nil => intro s _ hs F hF; exact hs F hF
      | cons a xs ih =>
        intro s hsub hs
        apply ih _ (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
        intro F hF
        cases hc : a.cond with
        | some _ => simp only [hc, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hF; exact hs F hF
        | none =>
          simp only [hc, Option.isNone_none, ↓reduceIte] at hF
          rw [Std.HashSet.contains_insert] at hF
          rcases Bool.or_eq_true_iff.mp hF with heq | hF
          · have heq : a.fact = F := beq_iff_eq.mp heq
            rw [← heq]
            exact ha a (hsub a (List.mem_cons_self ..)) (fun _ h => by rw [hc] at h; cases h)
          · exact hs F hF
    exact hstep as {} (fun _ h => h) (by intro F hF; simp at hF)
  have hraw : ∀ (k : (Nat × List String) × GuardTag) (bodies : List IndexAtom),
      (as.reverse.foldl (GuardLinearCache.insertGuarded lg) {})[k]? = some bodies →
      ∀ b ∈ bodies, ∃ v, readGuard h (ρ k.1.1) k.1.2 = some v ∧ (k.2.holds v ∨ b.fact.HoldsAt ε ρ h) := by
    have hstep : ∀ (xs : List IndexAtom) (m : Std.HashMap ((Nat × List String) × GuardTag) (List IndexAtom)),
        (∀ a ∈ xs, a ∈ as) →
        (∀ (k : (Nat × List String) × GuardTag) (bodies : List IndexAtom), m[k]? = some bodies →
          ∀ b ∈ bodies, ∃ v, readGuard h (ρ k.1.1) k.1.2 = some v ∧ (k.2.holds v ∨ b.fact.HoldsAt ε ρ h)) →
        ∀ (k : (Nat × List String) × GuardTag) (bodies : List IndexAtom), (xs.foldl (GuardLinearCache.insertGuarded lg) m)[k]? = some bodies →
          ∀ b ∈ bodies, ∃ v, readGuard h (ρ k.1.1) k.1.2 = some v ∧ (k.2.holds v ∨ b.fact.HoldsAt ε ρ h) := by
      intro xs
      induction xs with
      | nil => intro m _ hm k bodies h; exact hm k bodies h
      | cons a xs ih =>
        intro m hsub hm
        apply ih _ (fun b hb => hsub b (List.mem_cons_of_mem _ hb))
        intro k bodies h b hb
        unfold GuardLinearCache.insertGuarded at h
        cases hc : a.cond with
        | some _ =>
          simp only [hc, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
          exact hm k bodies h b hb
        | none =>
          simp only [hc, Option.isNone_none, ↓reduceIte] at h
          cases hfa : a.fact with
          | guarded s p t B =>
            rw [hfa] at h; dsimp only at h
            rw [Std.HashMap.getElem?_insert] at h
            split at h
            · rename_i heq
              simp only [Option.some.injEq] at h
              subst h
              have heq : (lg s p, t) = k := beq_iff_eq.mp heq
              rcases List.mem_cons.mp hb with rfl | hb
              · have hat := ha a (hsub a (List.mem_cons_self ..)) (fun _ hc' => by rw [hc] at hc'; cases hc')
                rw [hfa] at hat
                obtain ⟨v, hv, hor⟩ := hat
                rw [← heq]
                exact ⟨v, by rw [hlg s p]; exact hv, hor⟩
              · rw [Std.HashMap.getD_eq_getD_getElem?] at hb
                cases hm0 : m[(lg s p, t)]? with
                | none => rw [hm0] at hb; cases hb
                | some bs0 =>
                  rw [hm0] at hb
                  rw [heq] at hm0
                  exact hm k bs0 hm0 b hb
            · exact hm k bodies h b hb
          | _ => rw [hfa] at h; exact hm k bodies h b hb
    exact hstep as.reverse {} (fun a h => List.mem_reverse.mp h) (by intro k bodies h; simp at h)
  have hbodySet : ∀ (bodies : List IndexAtom) (hall : ∀ b ∈ bodies, b.fact.HoldsAt ε ρ h) F,
      (bodies.foldl (fun (s : Std.HashSet IndexFact) a => s.insert a.fact) {}).contains F = true →
      F.HoldsAt ε ρ h := by
    intro bodies hall
    have hstep : ∀ (xs : List IndexAtom) (s : Std.HashSet IndexFact),
        (∀ b ∈ xs, b.fact.HoldsAt ε ρ h) →
        (∀ F, s.contains F = true → F.HoldsAt ε ρ h) →
        ∀ F, (xs.foldl (fun s a => s.insert a.fact) s).contains F = true → F.HoldsAt ε ρ h := by
      intro xs
      induction xs with
      | nil => intro s _ hs F hF; exact hs F hF
      | cons a xs ih =>
        intro s hxs hs
        apply ih _ (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
        intro F hF
        rw [Std.HashSet.contains_insert] at hF
        rcases Bool.or_eq_true_iff.mp hF with heq | hF
        · have heq : a.fact = F := beq_iff_eq.mp heq
          rw [← heq]; exact hxs a (List.mem_cons_self ..)
        · exact hs F hF
    exact hstep bodies {} hall (by intro F hF; simp at hF)
  refine ⟨hK, hD, ?_, ?_⟩
  · intro us hus F hF
    simp only [GuardLinearCache.build, Option.some.injEq] at hus
    subst hus
    exact huncond F hF
  · intro sm hsm k entry hent
    simp only [GuardLinearCache.build, Option.some.injEq] at hsm
    subst hsm
    rw [Std.HashMap.getElem?_map] at hent
    cases hrawK : (as.reverse.foldl (GuardLinearCache.insertGuarded lg) {})[k]? with
    | none => rw [hrawK] at hent; cases hent
    | some bodies =>
      rw [hrawK] at hent
      simp only [Option.map_some, Option.some.injEq] at hent
      subst hent
      refine ⟨hraw k bodies hrawK, fun hall => ⟨fun G hG => ?_,
        bridgedDefinedSetExtend_sound hlt hD (fun b hb _ => hall b hb), hbodySet bodies hall⟩⟩
      rcases Linear.Known.mem_foldl_add hG with hG | hG
      · exact hK G hG
      · obtain ⟨a, ham, hG'⟩ := List.mem_flatMap.mp hG
        exact bridgeFacts_holds hlt (factLinear_holds (hall a ham)) G hG'

/-- Whether atoms `as` entail a fact, its terms and guard paths restated by
`lt` and `lg`: a linear fact as `linearEntailed` reads one; a guarded fact
where unconditional atoms state guards of the same tag at paths restated alike,
and the body follows from the atoms together with all those atoms' bodies; or
where its guard's path is defined (restated by `ld` to a slot alone, or known
to hold the complementary tag by `tags`), and its body follows; or where `tags`
states the guard's path, or its restatement, reads the tag's value. -/
def guardEntailsIn (lt : Term → Term) (lg ld : Nat → List String → Nat × List String)
    (tags : Nat → List String → GuardTag → Bool) (base : List IndexAtom → IndexFact → Bool)
    (K : Option GuardLinearCache) :
    List IndexAtom → IndexFact → Bool
  | as, .either A B => guardEntailsIn lt lg ld tags base K as A || guardEntailsIn lt lg ld tags base K as B ||
      match B with
      | .pastSafe k => guardEntailsIn lt lg ld tags base none (as ++ pastLefts as k) A && pastLefts as k != []
      | _ => false
  | as, .linear F =>
    match K with
    | some cache => match F.mapVars (some ∘ lt) with
        | some F' => F'.vars.all (cache.defSet.get.contains ·) && cache.known.get.entails F'
        | none => false
    | none =>
        (as.any fun a => a.cond.isNone && a.fact == .linear F) ||
        match F.mapVars (some ∘ lt) with
        | some F' => F'.vars.all (bridgedDefined lt as) &&
            Linear.entailsWith (bridgeFacts lt (linearRaw as)) (bridgeFacts lt (rangesRaw as)) F'
        | none => false
  | as, .guarded s p t B =>
    let defGuard := (ld s p).2.isEmpty || tags s p t.complement || tags (ld s p).1 (ld s p).2 t.complement
    tags s p t || tags (ld s p).1 (ld s p).2 t ||
    (defGuard && match K.bind (·.uncondSet) with
      | some us => us.contains B
      | none => as.any (fun a => a.cond.isNone && a.fact == B)) ||
    match K.bind (·.sameMap) with
    | some sm =>
      match sm[(lg s p, t)]? with
      | none => defGuard && guardEntailsIn lt lg ld tags base K as B
      | some entry =>
        if entry.bodies.isEmpty then defGuard && guardEntailsIn lt lg ld tags base K as B
        else
          entry.bodySet.contains B ||
          guardEntailsIn lt lg ld tags base (some { known := entry.known, defSet := entry.defSet }) (as ++ entry.bodies) B
    | none =>
      let same := sameGuardBodies lg as s p t
      match same with
      | [] => defGuard && guardEntailsIn lt lg ld tags base K as B
      | _ :: _ =>
        same.any (fun a => a.fact == B) ||
        let K' := K.map fun cache =>
          { known := Thunk.mk fun _ => (same.flatMap fun a => bridgeFacts lt (factLinear a.fact)).foldl Linear.Known.add cache.known.get,
            defSet := Thunk.mk fun _ => bridgedDefinedSetExtend lt cache.defSet.get same }
        guardEntailsIn lt lg ld tags base K' (as ++ same) B
  | as, .int k => intSlot as k
  | as, .pastSafe k => as.any fun a => a.cond.isNone && a.fact == .pastSafe k
  | as, F => base as F

def guardEntails (lt : Term → Term) (lg ld : Nat → List String → Nat × List String)
    (tags : Nat → List String → GuardTag → Bool) (base : List IndexAtom → IndexFact → Bool)
    (as : List IndexAtom) (F : IndexFact) : Bool :=
  guardEntailsIn lt lg ld tags base none as F

theorem guardEntailsIn_sound {lt : Term → Term} {lg ld : Nat → List String → Nat × List String}
    {tags : Nat → List String → GuardTag → Bool} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hlg : ∀ s p, readGuard h (ρ (lg s p).1) (lg s p).2 = readGuard h (ρ s) p)
    (hld : ∀ s p, readGuard h (ρ (ld s p).1) (ld s p).2 = readGuard h (ρ s) p)
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v)
    {base : List IndexAtom → IndexFact → Bool}
    (hbase : ∀ as F, base as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h) :
    ∀ (F : IndexFact) (K : Option GuardLinearCache) (as : List IndexAtom),
      (∀ cache, K = some cache → cache.Valid ε ρ h) →
      guardEntailsIn lt lg ld tags base K as F = true → IndexHolds ε as ρ h →
      F.HoldsAt ε ρ h := by
  intro F
  induction F with
  | either A B ihA ihB =>
    intro K as hK hf ha
    simp only [guardEntailsIn] at hf
    rcases Bool.or_eq_true_iff.mp hf with hf | hP
    · rcases Bool.or_eq_true_iff.mp hf with hA | hB
      · exact .inl (ihA K as hK hA ha)
      · exact .inr (ihB K as hK hB ha)
    · split at hP
      · rename_i k
        obtain ⟨hA, -⟩ := Bool.and_eq_true_iff.mp hP
        by_cases hk : (IndexFact.pastSafe k).HoldsAt ε ρ h
        · exact .inr hk
        · refine .inl (ihA none _ (fun _ h => by cases h) hA fun b hb hc => ?_)
          rcases List.mem_append.mp hb with hb | hb
          · exact ha b hb hc
          · exact pastLefts_holds ha hk b hb hc
      · cases hP
  | linear F =>
    intro K as hK hf ha
    simp only [guardEntailsIn] at hf
    have hv' : ∀ x ∈ F.vars, ∀ y, (some ∘ lt) x = some y → termValuation ε ρ h y = termValuation ε ρ h x := by
      intro x _ y hy; cases hy; simp only [termValuation, hlt]
    cases hKe : K with
    | some cache =>
      rw [hKe] at hf
      dsimp only at hf
      split at hf
      · rename_i F' hF'
        simp only [Bool.and_eq_true, List.all_eq_true] at hf
        have hV := hK cache hKe
        refine ⟨fun x hx => ?_, (Linear.Fact.holds_mapVars hF' hv').mp (Linear.Known.entails_sound hV.1 hf.2)⟩
        obtain ⟨y, hy, hxy⟩ := Linear.Fact.mapVars_vars_fwd hF' x hx
        cases hxy
        have hd := hV.2.1 _ (hf.1 _ hy)
        rw [hlt] at hd
        exact hd
      · cases hf
    | none =>
      rw [hKe] at hf
      dsimp only at hf
      rcases Bool.or_eq_true_iff.mp hf with hmem | hf
      · obtain ⟨a, haa, hm⟩ := List.any_eq_true.mp hmem
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hm
        have hat := ha a haa fun b hb => by rw [hm.1] at hb; cases hb
        rw [hm.2] at hat
        exact hat
      · split at hf
        · rename_i F' hF'
          simp only [Bool.and_eq_true, List.all_eq_true] at hf
          have hF'Holds := Linear.entailsWith_sound hf.2 (bridgeFacts_holds hlt (linearRaw_holds ha))
            (bridgeFacts_holds hlt (rangesRaw_holds ha))
          refine ⟨fun x hx => ?_, (Linear.Fact.holds_mapVars hF' hv').mp hF'Holds⟩
          obtain ⟨y, hy, hxy⟩ := Linear.Fact.mapVars_vars_fwd hF' x hx
          cases hxy
          have hd := bridgedDefined_sound hlt ha (hf.1 _ hy)
          rw [hlt] at hd
          exact hd
        · cases hf
  | guarded s p t B ih =>
    intro K as hK hf ha
    have hdef : ((ld s p).2.isEmpty || tags s p t.complement || tags (ld s p).1 (ld s p).2 t.complement) = true →
        ∃ v, readGuard h (ρ s) p = some v := by
      intro hd
      simp only [Bool.or_eq_true, List.isEmpty_iff] at hd
      rcases hd with (hp | hc) | hcl
      · exact ⟨ρ (ld s p).1, by rw [← hld s p, hp]; rfl⟩
      · obtain ⟨v, hv, _⟩ := htags s p t.complement hc; exact ⟨v, hv⟩
      · obtain ⟨v, hv, _⟩ := htags _ _ t.complement hcl; exact ⟨v, by rw [← hld s p]; exact hv⟩
    simp only [guardEntailsIn] at hf
    rcases Bool.or_eq_true_iff.mp hf with hf | hrel
    · rcases Bool.or_eq_true_iff.mp hf with ht | hmem
      · rcases Bool.or_eq_true_iff.mp ht with ht | htl
        · obtain ⟨v, hv, htv⟩ := htags s p t ht
          exact ⟨v, hv, .inl htv⟩
        · obtain ⟨v, hv, htv⟩ := htags _ _ t htl
          exact ⟨v, by rw [← hld s p]; exact hv, .inl htv⟩
      · rcases Bool.and_eq_true_iff.mp hmem with ⟨hp, hmem⟩
        obtain ⟨v, hv⟩ := hdef hp
        split at hmem
        · rename_i us hus
          cases hKe : K with
          | none => rw [hKe] at hus; cases hus
          | some cache =>
            rw [hKe] at hus
            have hB := (hK cache hKe).2.2.1 us hus B hmem
            exact ⟨v, hv, .inr hB⟩
        · obtain ⟨a, haa, hm⟩ := List.any_eq_true.mp hmem
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hm
          have hat := ha a haa fun b hb => by rw [hm.1] at hb; cases hb
          rw [hm.2] at hat
          exact ⟨v, hv, .inr hat⟩
    · split at hrel
      · rename_i sm hsm
        cases hKe : K with
        | none => rw [hKe] at hsm; cases hsm
        | some cache =>
          rw [hKe] at hsm
          have hV := hK cache hKe
          split at hrel
          · rcases Bool.and_eq_true_iff.mp hrel with ⟨hd, hB⟩
            obtain ⟨v, hv⟩ := hdef hd
            exact ⟨v, hv, .inr (ih K as hK hB ha)⟩
          · rename_i entry hent
            have ⟨hmemAll, hentValid⟩ := hV.2.2.2 sm hsm (lg s p, t) entry hent
            split at hrel
            · rcases Bool.and_eq_true_iff.mp hrel with ⟨hd, hB⟩
              obtain ⟨v, hv⟩ := hdef hd
              exact ⟨v, hv, .inr (ih K as hK hB ha)⟩
            · rename_i hne
              cases hbd : entry.bodies with
              | nil => simp [hbd] at hne
              | cons a0 as0 =>
                have hmem0 : a0 ∈ entry.bodies := by rw [hbd]; exact List.mem_cons_self ..
                obtain ⟨v, hv, _⟩ := hmemAll a0 hmem0
                rw [hlg s p] at hv
                by_cases htv : t.holds v
                · exact ⟨v, hv, .inl htv⟩
                · have hall : ∀ a ∈ entry.bodies, a.fact.HoldsAt ε ρ h := fun a ha' => by
                    obtain ⟨v', hv', hor'⟩ := hmemAll a ha'
                    rw [hlg s p, hv] at hv'; cases hv'
                    exact hor'.resolve_left htv
                  have ⟨hKe', hDe', hBe'⟩ := hentValid hall
                  rcases Bool.or_eq_true_iff.mp hrel with hhit | hrec
                  · exact ⟨v, hv, .inr (hBe' B hhit)⟩
                  · refine ⟨v, hv, .inr (ih _ (as ++ entry.bodies) ?_ hrec fun b hb hc => ?_)⟩
                    · intro c' hc'; cases hc'
                      exact ⟨hKe', hDe', fun _ h => by simp at h, fun _ h => by simp at h⟩
                    · rcases List.mem_append.mp hb with hb | hb
                      · exact ha b hb hc
                      · exact hall b hb
      · generalize hsm : sameGuardBodies lg as s p t = same at hrel
        cases same with
        | nil =>
          rcases Bool.and_eq_true_iff.mp hrel with ⟨hd, hB⟩
          obtain ⟨v, hv⟩ := hdef hd
          exact ⟨v, hv, .inr (ih K as hK hB ha)⟩
        | cons a0 as0 =>
          have hmem0 : a0 ∈ sameGuardBodies lg as s p t := by rw [hsm]; exact List.mem_cons_self
          obtain ⟨v, hv, _⟩ := sameGuardBodies_mem hlg ha hmem0
          by_cases htv : t.holds v
          · exact ⟨v, hv, .inl htv⟩
          · have hall : ∀ a ∈ a0 :: as0, a.fact.HoldsAt ε ρ h := fun a ha' => by
              have hma : a ∈ sameGuardBodies lg as s p t := by rw [hsm]; exact ha'
              obtain ⟨v', hv', hor'⟩ := sameGuardBodies_mem hlg ha hma
              rw [hv] at hv'; cases hv'
              exact hor'.resolve_left htv
            simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hrel
            rcases hrel with ⟨a, ham, rfl⟩ | hrec
            · exact ⟨v, hv, .inr (hall a ham)⟩
            · refine ⟨v, hv, .inr (ih _ (as ++ a0 :: as0) ?_ hrec fun b hb hc => ?_)⟩
              · intro c' hc'
                obtain ⟨cache, rfl, hmk⟩ := Option.map_eq_some_iff.mp hc'
                subst hmk
                have hV := hK cache rfl
                refine ⟨fun G hG => ?_, bridgedDefinedSetExtend_sound hlt hV.2.1 (fun b hb _ => hall b hb),
                  fun _ h => by simp at h, fun _ h => by simp at h⟩
                rcases Linear.Known.mem_foldl_add hG with hG | hG
                · exact hV.1 G hG
                · obtain ⟨a, ham, hG'⟩ := List.mem_flatMap.mp hG
                  exact bridgeFacts_holds hlt (factLinear_holds (hall a ham)) G hG'
              · rcases List.mem_append.mp hb with hb | hb
                · exact ha b hb hc
                · exact hall b hb
  | int k =>
    intro _ as _ hf ha
    exact intSlot_sound ha hf
  | pastSafe k =>
    intro _ as _ hf ha
    obtain ⟨a, haa, hm⟩ := List.any_eq_true.mp hf
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hm
    have hat := ha a haa fun b hb => by rw [hm.1] at hb; cases hb
    rw [hm.2] at hat
    exact hat
  | index _ | length _ _ | bound _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ =>
    intro _ as _ hf; exact hbase as _ (by simpa [guardEntailsIn] using hf)

theorem guardEntails_sound {lt : Term → Term} {lg ld : Nat → List String → Nat × List String}
    {tags : Nat → List String → GuardTag → Bool} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hlg : ∀ s p, readGuard h (ρ (lg s p).1) (lg s p).2 = readGuard h (ρ s) p)
    (hld : ∀ s p, readGuard h (ρ (ld s p).1) (ld s p).2 = readGuard h (ρ s) p)
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v)
    {base : List IndexAtom → IndexFact → Bool}
    (hbase : ∀ as F, base as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h) :
    ∀ (F : IndexFact) (as : List IndexAtom), guardEntails lt lg ld tags base as F = true → IndexHolds ε as ρ h →
      F.HoldsAt ε ρ h :=
  fun F as hf ha => guardEntailsIn_sound hlt hlg hld htags hbase F none as (fun _ h => by cases h) hf ha

/-- Whether an unconditional atom states that a slot holds the double `2^53`
while the atoms state it a safe integer: no heap meets them both. -/
def pastClash (as : List IndexAtom) : Bool :=
  as.any fun a => a.cond.isNone && match a.fact with
    | .pastSafe k => intSlot as k
    | _ => false

theorem pastClash_sound {as : List IndexAtom} {ρ h} (hc : pastClash as = true) (ha : IndexHolds ε as ρ h) : False := by
  obtain ⟨a, haa, hm⟩ := List.any_eq_true.mp hc
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
  obtain ⟨hn, hm⟩ := hm
  have hat := ha a haa fun b hb => by rw [hn] at hb; cases hb
  split at hm
  · rename_i k hfa
    rw [hfa] at hat
    have hi := intSlot_sound ha hm
    simp only [IndexFact.HoldsAt] at hat
    rw [hat] at hi
    simp [intValue, SafeIntegers.safeIntOfBits_pastSafe] at hi
  · cases hm

/-- The unconditional disjunctions in `as` (excluding `pastSafe` alternatives)
sharing a slot with `F` (all of them where `F` names no slot). -/
def eithersOf (as : List IndexAtom) (F : IndexFact) : List IndexAtom :=
  let all := as.filter fun a => a.cond.isNone && match a.fact with
    | .either _ (.pastSafe _) => false
    | .either _ _ => true
    | _ => false
  if all.isEmpty then [] else
  let fs := F.slots
  if fs.isEmpty then all else
  all.filter fun a => a.fact.slots.any fs.contains

theorem eithersOf_sub {as : List IndexAtom} {F : IndexFact} {a : IndexAtom} (h : a ∈ eithersOf as F) : a ∈ as := by
  unfold eithersOf at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · exact (List.mem_filter.mp h).1
    · exact (List.mem_filter.mp (List.mem_filter.mp h).1).1

private theorem eval_negForm {v : Term → Int} :
    ∀ (form : Linear.Form Term), Linear.Form.eval v (form.map fun (t, c) => (t, -c)) = -Linear.Form.eval v form
  | [] => by simp [Linear.Form.eval]
  | (t, c) :: rest => by
    simp only [List.map_cons, Linear.Form.eval, eval_negForm rest]
    have hmul : (-c) * v t = -(c * v t) := Int.neg_mul c (v t)
    omega

/-- Whether an arm `C` of a disjunction contradicts `as`: for a linear
inequality or disequality, by checking its targeted negation over `as`
(avoiding a whole-store contradiction search); otherwise by checking
contradiction or `pastClash` over `as ++ [C]`. -/
def armContradicts (check : List IndexAtom → IndexFact → Bool) (as : List IndexAtom) : IndexFact → Bool
  | .linear (.le form d) => check as (.linear (.le (form.map fun (t, c) => (t, -c)) (-d - 1)))
  | .linear (.ne form d) =>
    check as (.linear (.le form d)) && check as (.linear (.le (form.map fun (t, c) => (t, -c)) (-d)))
  | C => check (as ++ [{ fact := C }]) (.linear (.le [] (-1))) || pastClash (as ++ [{ fact := C }])

theorem armContradicts_sound {check : List IndexAtom → IndexFact → Bool} {ρ : Env} {h : Heap}
    (hcheck : ∀ as F, check as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h)
    {as : List IndexAtom} {C : IndexFact} (hc : armContradicts check as C = true)
    (ha : IndexHolds ε as ρ h) (hC : C.HoldsAt ε ρ h) : False := by
  cases C with
  | linear L =>
    cases L with
    | le form d =>
      have hneg := (hcheck as _ hc ha).2
      simp only [Linear.Fact.Holds, eval_negForm] at hneg
      have hpos : Linear.Form.eval (termValuation ε ρ h) form ≤ d := hC.2
      omega
    | ne form d =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      have hle1 : Linear.Form.eval (termValuation ε ρ h) form ≤ d := (hcheck as _ h1 ha).2
      have hle2 := (hcheck as _ h2 ha).2
      simp only [Linear.Fact.Holds, eval_negForm] at hle2
      have hne : Linear.Form.eval (termValuation ε ρ h) form ≠ d := hC.2
      omega
  | index _ | length _ _ | bound _ _ _ | int _ | pastSafe _ | either _ _ | guarded _ _ _ _
  | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ =>
    have hext : IndexHolds ε (as ++ [{ fact := _ }]) ρ h := fun b hb hbcond =>
      (List.mem_append.mp hb).elim (fun hb => ha b hb hbcond)
        (fun hb => by simp only [List.mem_singleton] at hb; subst hb; exact hC)
    rcases Bool.or_eq_true_iff.mp hc with hc | hp
    · have bad := (hcheck _ (.linear (.le [] (-1))) hc hext).2
      simp [Linear.Fact.Holds, Linear.Form.eval] at bad
    · exact pastClash_sound hp hext

/-- Sequential case splitting over a queue `rem` of disjunctions in `as`:
each step splits the head disjunction `a = A ∨ B`, checking each arm by
targeted contradiction (`armContradicts`), direct entailment of `F`, or
further splitting over `rest`. -/
def caseEntailsAux (check : List IndexAtom → IndexFact → Bool) :
    Nat → List IndexAtom → List IndexAtom → IndexFact → Bool
  | 0, _, _, _ => false
  | _, _, [], _ => false
  | n + 1, as, a :: rest, F =>
    match a.cond, a.fact with
    | none, .either A B =>
      let armOk (C : IndexFact) : Bool :=
        armContradicts check as C ||
        let as' := as ++ [{ fact := C }]
        check as' F ||
        let rC := match C with | .either _ _ => ({ fact := C } : IndexAtom) :: rest | _ => rest
        caseEntailsAux check n as' rC F
      armOk A && armOk B
    | _, _ => false

theorem caseEntailsAux_sound {check : List IndexAtom → IndexFact → Bool} {ρ : Env} {h : Heap}
    (hcheck : ∀ as F, check as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h) :
    ∀ n as rem F, (∀ a ∈ rem, a ∈ as) → caseEntailsAux check n as rem F = true →
      IndexHolds ε as ρ h → F.HoldsAt ε ρ h := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hf; simp [caseEntailsAux] at hf
  | succ n ih =>
    intro as rem F hsub hf ha
    cases rem with
    | nil => simp [caseEntailsAux] at hf
    | cons a rest =>
      simp only [caseEntailsAux] at hf
      split at hf
      · rename_i A B hc he
        obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hf
        have hab := ha a (hsub a (List.mem_cons_self ..)) (fun b hb => by rw [hc] at hb; cases hb)
        rw [he] at hab
        have solveArm : ∀ C : IndexFact, C.HoldsAt ε ρ h →
            (armContradicts check as C || (check (as ++ [{ fact := C }]) F ||
              caseEntailsAux check n (as ++ [{ fact := C }])
                (match C with | .either _ _ => ({ fact := C } : IndexAtom) :: rest | _ => rest) F)) = true →
            F.HoldsAt ε ρ h := by
          intro C hC hok
          have hext : IndexHolds ε (as ++ [{ fact := C }]) ρ h := fun b hb hbcond =>
            (List.mem_append.mp hb).elim (fun hb => ha b hb hbcond)
              (fun hb => by simp only [List.mem_singleton] at hb; subst hb; exact hC)
          rcases Bool.or_eq_true_iff.mp hok with hcon | h1
          · exact (armContradicts_sound hcheck hcon ha hC).elim
          · rcases Bool.or_eq_true_iff.mp h1 with hdir | hrec
            · exact hcheck _ F hdir hext
            · refine ih _ _ F ?_ hrec hext
              intro b hb
              split at hb
              · rcases List.mem_cons.mp hb with rfl | hb
                · exact List.mem_append_right _ (List.mem_singleton_self _)
                · exact List.mem_append_left _ (hsub b (List.mem_cons_of_mem _ hb))
              · exact List.mem_append_left _ (hsub b (List.mem_cons_of_mem _ hb))
        rcases hab with hA' | hB'
        · exact solveArm A hA' hA
        · exact solveArm B hB' hB
      · cases hf

/-- Disjunction monotonicity (`A' ∨ B' ⊢ A ∨ B` when `A' ⊢ A` and `B' ⊢ B`),
applied once at the top of `caseEntails` so `caseEntailsAux` does not repeat
the scan over `as` at every split branch. -/
def eitherMono (check : List IndexAtom → IndexFact → Bool) (as : List IndexAtom) : IndexFact → Bool
  | .either A B =>
    as.any fun a => a.cond.isNone && match a.fact with
      | .either A' B' =>
        let asA := as ++ [{ fact := A' }]
        let asB := as ++ [{ fact := B' }]
        (check asA A || eitherMono check asA A) &&
        (check asB B || eitherMono check asB B)
      | _ => false
  | _ => false

theorem eitherMono_sound {check : List IndexAtom → IndexFact → Bool} {ρ : Env} {h : Heap}
    (hcheck : ∀ as F, check as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h) :
    ∀ F as, eitherMono check as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h := by
  intro F
  induction F with
  | either A B ihA ihB =>
    intro as hf ha
    simp only [eitherMono] at hf
    obtain ⟨a, haa, hm⟩ := List.any_eq_true.mp hf
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
    obtain ⟨hcond, hm⟩ := hm
    split at hm
    · rename_i A' B' hfa
      obtain ⟨hA, hB⟩ := Bool.and_eq_true_iff.mp hm
      have hat := ha a haa fun b hb => by rw [hcond] at hb; cases hb
      rw [hfa] at hat
      rcases hat with hA' | hB'
      · have hext : IndexHolds ε (as ++ [{ fact := A' }]) ρ h := fun b hb hc =>
          (List.mem_append.mp hb).elim (fun hb => ha b hb hc)
            (fun hb => by simp only [List.mem_singleton] at hb; subst hb; exact hA')
        exact .inl ((Bool.or_eq_true_iff.mp hA).elim (fun h1 => hcheck _ A h1 hext) (fun h2 => ihA _ h2 hext))
      · have hext : IndexHolds ε (as ++ [{ fact := B' }]) ρ h := fun b hb hc =>
          (List.mem_append.mp hb).elim (fun hb => ha b hb hc)
            (fun hb => by simp only [List.mem_singleton] at hb; subst hb; exact hB')
        exact .inr ((Bool.or_eq_true_iff.mp hB).elim (fun h1 => hcheck _ B h1 hext) (fun h2 => ihB _ h2 hext))
    · cases hm
  | _ => intro _ hf; simp [eitherMono] at hf

/-- Entailment by finite case splitting. Both arms of an unconditional
 disjunction must entail the target. Exhausting the fuel refuses the split. -/
def caseEntails (check : List IndexAtom → IndexFact → Bool) (n : Nat) (as : List IndexAtom) (F : IndexFact) : Bool :=
  check as F || eitherMono check as F || check as (.linear (.le [] (-1))) || pastClash as || caseEntailsAux check n as (eithersOf as F) F

theorem caseEntails_sound {check : List IndexAtom → IndexFact → Bool} {ρ : Env} {h : Heap}
    (hcheck : ∀ as F, check as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h) :
    ∀ n as F, caseEntails check n as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h := by
  intro n as F hf ha
  unfold caseEntails at hf
  rcases Bool.or_eq_true_iff.mp hf with h0 | haux
  · rcases Bool.or_eq_true_iff.mp h0 with h1 | hp
    · rcases Bool.or_eq_true_iff.mp h1 with h2 | hcon
      · rcases Bool.or_eq_true_iff.mp h2 with hdir | hmono
        · exact hcheck as F hdir ha
        · exact eitherMono_sound hcheck F as hmono ha
      · have bad := (hcheck as (.linear (.le [] (-1))) hcon ha).2
        simp [Linear.Fact.Holds, Linear.Form.eval] at bad
    · exact (pastClash_sound hp ha).elim
  · exact caseEntailsAux_sound hcheck n as (eithersOf as F) F (fun _ h => eithersOf_sub h) haux ha

/-- Two regions apart hold different spines. -/
theorem regionsApart_spines {h : Heap} {u w : Val} (ha : RegionsApart h u w) :
    ∀ s t, Footprints.spineOf u = some s → Footprints.spineOf w = some t → s ≠ t := by
  intro s t hs ht
  obtain ⟨sa, xs, sb, ys, hu, hw, hne⟩ := ha
  have hsa : sa = some s := by
    rcases hu with ⟨-, rfl⟩ | ⟨st, hst, hst', -⟩
    · simp [Footprints.spineOf, Footprints.fieldsOf] at hs
    · rw [hs] at hst'; cases hst'; exact hst
  have hsb : sb = some t := by
    rcases hw with ⟨-, rfl⟩ | ⟨st, hst, hst', -⟩
    · simp [Footprints.spineOf, Footprints.fieldsOf] at ht
    · rw [ht] at hst'; cases hst'; exact hst
  exact hne s (.inl hsa) t (.inl hsb)

/-- The sites that read what the path `p` from slot `x` reads, through the
source's read links: the path itself, and for a first field `f` that a
non-optional read link from a slot of `x`'s class reads into slot `y`, the
sites of the rest from `y`. -/
def pathSites (M : Nat → List Nat) (ls : HeapLinks.Links) : Nat → List String → List (Nat × List String)
  | x, [] => [(x, [])]
  | x, f :: p => (x, f :: p) :: ls.flatMap fun g =>
      if !g.alias && !g.optional && (M x).contains g.cell && g.field == .str f then pathSites M ls g.value p else []

/-- **Every site of a path reads what the path reads.** -/
theorem pathSites_read {M : Nat → List Nat} {ls : HeapLinks.Links} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h) :
    ∀ (p : List String) (x : Nat) {z : Nat} {r : List String}, (z, r) ∈ pathSites M ls x p →
      readPath h (ρ z) r = readPath h (ρ x) p := by
  intro p
  induction p with
  | nil => intro x z r hm; simp only [pathSites, List.mem_singleton, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl⟩ := hm; rfl
  | cons f p ih =>
    intro x z r hm
    simp only [pathSites, List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨g, hg, hm⟩
    · rfl
    · split at hm
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem] at hc
        obtain ⟨⟨⟨hal, hop⟩, hcell⟩, hfield⟩ := hc
        rw [ih g.value hm]
        have hh := hl g hg
        simp only [hal, hop, Bool.false_eq_true, ite_false] at hh
        obtain ⟨flds, c, oid, l, hobj, hlook, hv⟩ := hh
        rw [← hM _ _ hcell, hobj, readPath_cons (by rw [← hfield]; exact hlook) hv]
      · cases hm

/-- Two lists of sites share a site: the same path from slots of one class. -/
def sitesMeet (M : Nat → List Nat) (X Y : List (Nat × List String)) : Bool :=
  X.any fun z => Y.any fun w => z.2 == w.2 && (M z.1).contains w.1

theorem sitesMeet_read {M : Nat → List Nat} {ls : HeapLinks.Links} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h) {x y : Nat} {p q : List String}
    (hs : sitesMeet M (pathSites M ls x p) (pathSites M ls y q) = true) :
    readPath h (ρ x) p = readPath h (ρ y) q := by
  obtain ⟨⟨z, r⟩, hz, hm⟩ := List.any_eq_true.mp hs
  obtain ⟨⟨w, r'⟩, hw, hm⟩ := List.any_eq_true.mp hm
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hm
  obtain ⟨rfl, hc⟩ := hm
  rw [← pathSites_read hM hl p x hz, ← pathSites_read hM hl q y hw, hM _ _ hc]

/-- The two sites an unconditional atom states the spines of apart: a region
fact's slots, or a spine separation's paths. -/
def spineSites : IndexFact → Option ((Nat × List String) × (Nat × List String))
  | .apart u p w q => some ((u, p), (w, q))
  | .spineApart u p w q => some ((u, p), (w, q))
  | _ => none

theorem spineSites_holds {F : IndexFact} {u w : Nat} {p q : List String} {ρ h}
    (hs : spineSites F = some ((u, p), (w, q))) (hF : F.HoldsAt ε ρ h) : PathSpinesApart h (ρ u) p (ρ w) q := by
  cases F <;> simp only [spineSites, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hs
  · obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hs
    obtain ⟨u0, w0, hu0, hw0, hreg⟩ := hF
    exact ⟨u0, w0, hu0, hw0, regionsApart_spines hreg⟩
  · obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hs
    exact hF

/-- Whether an unconditional spine separation, a target atom, follows from an
unconditional source atom stating two spines apart (`spineSites`) whose sites
the target's paths share through the source's read links (`pathSites`,
`store-apart-links`). -/
def spineFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (ls : HeapLinks.Links)
    (a : List IndexAtom) (t : IndexAtom) : Bool :=
  t.cond.isNone && match t.fact with
  | .spineApart x p y q =>
    let X := pathSites M ls (PointClaims.slot m x) p
    let Y := pathSites M ls (PointClaims.slot m y) q
    a.any fun s => s.cond.isNone && match spineSites s.fact with
      | some ((u, p'), (w, q')) =>
        let U := pathSites M ls u p'
        let W := pathSites M ls w q'
        sitesMeet M X U && sitesMeet M Y W || sitesMeet M X W && sitesMeet M Y U
      | none => false
  | _ => false

theorem spineFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ls : HeapLinks.Links}
    {a : List IndexAtom} {t : IndexAtom} {ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h)
    (hf : spineFollows M m ls a t = true) (ha : IndexHolds ε a ρ h) :
    t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  simp only [spineFollows, Bool.and_eq_true] at hf
  obtain ⟨-, hf⟩ := hf
  split at hf
  case h_2 => cases hf
  rename_i x p y q hfact
  rw [hfact]
  obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp hf
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
  obtain ⟨hn, hm⟩ := hm
  have hat := ha s hs fun b hb => by rw [hn] at hb; cases hb
  split at hm
  · rename_i u p' w q' hsf
    obtain ⟨u', w', hu, hw, hne⟩ := spineSites_holds hsf hat
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hm
    show PathSpinesApart h (ρ (PointClaims.slot m x)) p (ρ (PointClaims.slot m y)) q
    rcases hm with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨u', w', (sitesMeet_read hM hl hx).trans hu, (sitesMeet_read hM hl hy).trans hw, hne⟩
    · exact ⟨w', u', (sitesMeet_read hM hl hx).trans hw, (sitesMeet_read hM hl hy).trans hu,
        fun s t hs ht he => hne t s ht hs he.symm⟩
  · cases hm

/-- Whether a `fieldRead v o fld` fact holds by a non-optional read link in `ls`. -/
def fieldReadFollows (M : Nat → List Nat) (ls : HeapLinks.Links) : IndexFact → Bool
  | .fieldRead v o fld => ls.any fun g => !g.alias && !g.optional && g.field == .str fld &&
      (M o).contains g.cell && (M v).contains g.value
  | _ => false

theorem fieldReadFollows_sound {M : Nat → List Nat} {ls : HeapLinks.Links} {F : IndexFact} {ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h)
    (hf : fieldReadFollows M ls F = true) : F.HoldsAt ε ρ h := by
  cases F with
  | fieldRead v o fld =>
    obtain ⟨g, hg, hm⟩ := List.any_eq_true.mp hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem] at hm
    obtain ⟨⟨⟨⟨ha, ho⟩, hfld⟩, hcell⟩, hval⟩ := hm
    have hlg := hl g hg
    simp only [ha, ho, Bool.false_eq_true, ite_false] at hlg
    obtain ⟨flds, cd, oid, l, hobj, hlk, hlv⟩ := hlg
    rw [hfld] at hlk
    simp only [IndexFact.HoldsAt]
    rw [← hM o g.cell hcell, ← hM v g.value hval, hobj]
    simp [readPath, hlk, hlv]
  | _ => simp [fieldReadFollows] at hf

/-- A fact follows from the atoms, read at their own slots: an unconditional
atom it follows from (`factFollows`), a spine separation the atoms state
at sites its paths share (`spineFollows`), or a field read a link states
(`fieldReadFollows`). -/
def baseFollows (M : Nat → List Nat) (ls : HeapLinks.Links) (as : List IndexAtom) (F : IndexFact) : Bool :=
  as.any (fun s => s.cond.isNone && factFollows M none s.fact F) || spineFollows M none ls as { fact := F } ||
    fieldReadFollows M ls F ||
    match F with | .every .. => everyEntailed (knownOf as) M none as { fact := F } | _ => false

/-- `baseFollows` reusing a precomputed `Linear.Known Term` (`baseK`) for the
first `baseLen` atoms of `as` and incrementally adding any suffix atoms. -/
def baseFollowsIn (M : Nat → List Nat) (ls : HeapLinks.Links) (baseLen : Nat)
    (baseK : Thunk (Linear.Known Term)) (as : List IndexAtom) (F : IndexFact) : Bool :=
  as.any (fun s => s.cond.isNone && factFollows M none s.fact F) || spineFollows M none ls as { fact := F } ||
    fieldReadFollows M ls F ||
    match F with
    | .every .. =>
      let K := (as.drop baseLen).foldl (fun acc a =>
        if a.cond.isNone then (factLinear a.fact).foldl Linear.Known.add acc else acc) baseK.get
      everyEntailed K M none as { fact := F }
    | _ => false

theorem baseFollowsIn_sound {M : Nat → List Nat} {ls : HeapLinks.Links} {baseLen : Nat}
    {baseK : Thunk (Linear.Known Term)} {as : List IndexAtom} {F : IndexFact} {ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h)
    (hK : baseK.get.Holds (termValuation ε ρ h))
    (hf : baseFollowsIn M ls baseLen baseK as F = true) (ha : IndexHolds ε as ρ h) : F.HoldsAt ε ρ h := by
  rcases Bool.or_eq_true_iff.mp hf with hf | hev
  · rcases Bool.or_eq_true_iff.mp hf with hf | hf
    · rcases Bool.or_eq_true_iff.mp hf with hf | hf
      · obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp hf
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
        exact factFollows_sound (m := none) hM hm.2 (ha s hs fun b hb => by rw [hm.1] at hb; cases hb)
      · exact spineFollows_sound (m := none) hM hl hf ha
    · exact fieldReadFollows_sound hM hl hf
  · cases F with
    | every _ _ _ _ _ =>
      have hK' : ((as.drop baseLen).foldl (fun acc a =>
          if a.cond.isNone then (factLinear a.fact).foldl Linear.Known.add acc else acc) baseK.get).Holds
          (termValuation ε ρ h) := by
        have step : ∀ (xs : List IndexAtom) (acc : Linear.Known Term),
            (∀ a ∈ xs, a ∈ as) → acc.Holds (termValuation ε ρ h) →
            (xs.foldl (fun acc a =>
              if a.cond.isNone then (factLinear a.fact).foldl Linear.Known.add acc else acc) acc).Holds
              (termValuation ε ρ h) := by
          intro xs
          induction xs with
          | nil => intro acc _ hacc; exact hacc
          | cons a xs ih =>
            intro acc hsub hacc
            refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_
            dsimp only
            split
            · rename_i hnone
              have hF := ha a (hsub a List.mem_cons_self) fun b hb => by
                rw [Option.isNone_iff_eq_none.mp hnone] at hb; cases hb
              intro G hG
              rcases Linear.Known.mem_foldl_add hG with hG | hG
              · exact hacc G hG
              · exact factLinear_holds hF G hG
            · exact hacc
        exact step (as.drop baseLen) baseK.get (fun _ hx => List.mem_of_mem_drop hx) hK
      exact everyEntailed_sound (m := none) hM hK' ha (fun _ hc => by cases hc) hev
    | _ => cases hev

theorem baseFollows_sound {M : Nat → List Nat} {ls : HeapLinks.Links} {as : List IndexAtom} {F : IndexFact} {ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h)
    (hf : baseFollows M ls as F = true) (ha : IndexHolds ε as ρ h) : F.HoldsAt ε ρ h := by
  rcases Bool.or_eq_true_iff.mp hf with hf | hev
  · rcases Bool.or_eq_true_iff.mp hf with hf | hf
    · rcases Bool.or_eq_true_iff.mp hf with hf | hf
      · obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp hf
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
        exact factFollows_sound (m := none) hM hm.2 (ha s hs fun b hb => by rw [hm.1] at hb; cases hb)
      · exact spineFollows_sound (m := none) hM hl hf ha
    · exact fieldReadFollows_sound hM hl hf
  · cases F with
    | every _ _ _ _ _ => exact everyEntailed_sound (m := none) hM (knownOf_holds ha) ha (fun _ hc => by cases hc) hev
    | _ => cases hev

/-- Unwraps any guards of a fact whose complementary guard holds under
`tags` (directly or lowered through `ld`), recursing beneath remaining guards. -/
def releaseFact (tags : Nat → List String → GuardTag → Bool)
    (ld : Nat → List String → Nat × List String) : IndexFact → Option IndexFact
  | .guarded s p t B =>
    if tags s p t.complement || tags (ld s p).1 (ld s p).2 t.complement then
      some ((releaseFact tags ld B).getD B)
    else
      (releaseFact tags ld B).map (.guarded s p t)
  | _ => none

theorem releaseFact_holds {tags : Nat → List String → GuardTag → Bool}
    {ld : Nat → List String → Nat × List String} {ρ : Env} {h : Heap}
    (hld : ∀ s p, readGuard h (ρ (ld s p).1) (ld s p).2 = readGuard h (ρ s) p)
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v) :
    ∀ {F G : IndexFact}, releaseFact tags ld F = some G → F.HoldsAt ε ρ h → G.HoldsAt ε ρ h := by
  intro F
  induction F with
  | guarded s p t B ih =>
    intro G hG hF
    simp only [releaseFact] at hG
    split at hG
    · rename_i htc
      simp only [Option.some.injEq] at hG
      obtain ⟨v, hv, hor⟩ := hF
      have hcomp : ∃ w, readGuard h (ρ s) p = some w ∧ t.complement.holds w := by
        rcases Bool.or_eq_true_iff.mp htc with ht1 | ht2
        · exact htags s p t.complement ht1
        · obtain ⟨w, hw, htw⟩ := htags _ _ t.complement ht2
          exact ⟨w, by rw [← hld s p]; exact hw, htw⟩
      obtain ⟨w, hw, htw⟩ := hcomp
      rw [hv] at hw; cases hw
      have hB : B.HoldsAt ε ρ h := hor.resolve_left (GuardTag.complement_not_holds htw)
      cases hr : releaseFact tags ld B with
      | none => rw [hr] at hG; subst hG; exact hB
      | some B' => rw [hr] at hG; subst hG; exact ih hr hB
    · obtain ⟨B', hB', rfl⟩ := Option.map_eq_some_iff.mp hG
      obtain ⟨v, hv, hor⟩ := hF
      exact ⟨v, hv, hor.imp id (ih hB')⟩
  | _ => intro G hG; simp [releaseFact] at hG

/-- The bodies of guarded atoms whose guard's complement holds under `tags`. -/
def releaseGuarded (tags : Nat → List String → GuardTag → Bool)
    (ld : Nat → List String → Nat × List String) (as : List IndexAtom) : List IndexAtom :=
  as.filterMap fun a => (releaseFact tags ld a.fact).map fun G => { a with fact := G }

theorem releaseGuarded_holds {tags : Nat → List String → GuardTag → Bool}
    {ld : Nat → List String → Nat × List String} {as : List IndexAtom} {ρ : Env} {h : Heap}
    (hld : ∀ s p, readGuard h (ρ (ld s p).1) (ld s p).2 = readGuard h (ρ s) p)
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v)
    (ha : IndexHolds ε as ρ h) : IndexHolds ε (releaseGuarded tags ld as) ρ h := by
  intro b hb hc
  obtain ⟨a, haa, hbm⟩ := List.mem_filterMap.mp hb
  obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp hbm
  exact releaseFact_holds hld htags hG (ha a haa hc)

/-- A body variable with its free term lifted by `lt`. -/
def liftBound (lt : Term → Term) : Bound → Bound
  | .free t => .free (lt t)
  | b => b

/-- Whether two terms are entailed equal under the read bridge `lt`: equal
after lifting, or both defined with both inequalities entailed. -/
def entailsTermEq (lt : Term → Term) (as : List IndexAtom) (a b : Term) : Bool :=
  let la := lt a
  let lb := lt b
  la == lb ||
    (bridgedDefined lt as la && bridgedDefined lt as lb &&
      Linear.entailsWith (bridgeFacts lt (linearRaw as)) (bridgeFacts lt (rangesRaw as)) (.le [(la, 1), (lb, -1)] 0) &&
      Linear.entailsWith (bridgeFacts lt (linearRaw as)) (bridgeFacts lt (rangesRaw as)) (.le [(lb, 1), (la, -1)] 0))

theorem entailsTermEq_sound {lt : Term → Term} {as : List IndexAtom} {a b : Term} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t) (ha : IndexHolds ε as ρ h)
    (heq : entailsTermEq lt as a b = true) : termValue ε ρ h a = termValue ε ρ h b := by
  unfold entailsTermEq at heq
  rcases Bool.or_eq_true_iff.mp heq with hsyn | hlin
  · rw [← hlt a, ← hlt b, beq_iff_eq.mp hsyn]
  · simp only [Bool.and_eq_true] at hlin
    obtain ⟨⟨⟨hda, hdb⟩, h1⟩, h2⟩ := hlin
    obtain ⟨na, hna⟩ := Option.isSome_iff_exists.mp (bridgedDefined_sound hlt ha hda)
    obtain ⟨nb, hnb⟩ := Option.isSome_iff_exists.mp (bridgedDefined_sound hlt ha hdb)
    have f1 := Linear.entailsWith_sound h1 (bridgeFacts_holds hlt (linearRaw_holds ha))
      (bridgeFacts_holds hlt (rangesRaw_holds ha))
    have f2 := Linear.entailsWith_sound h2 (bridgeFacts_holds hlt (linearRaw_holds ha))
      (bridgeFacts_holds hlt (rangesRaw_holds ha))
    simp only [Linear.Fact.Holds, Linear.Form.eval, termValuation, hna, hnb, Option.getD_some] at f1 f2
    rw [← hlt a, ← hlt b, hna, hnb]; congr; omega

/-- Instantiate a body variable at a read `r = a[j]` of an array element. -/
def instBoundAt (r j : Nat) : Bound → Option Term
  | .index => some (.value j)
  | .elem => some (.value r)
  | .project k q => some (.now k r q)
  | .free t => some t
  | .offset _ | .parallel _ _ _ _ _ => none

/-- Order on body variables for linear entailment over `Bound`. -/
def boundRank : Bound → Nat
  | .index => 0
  | .elem => 1
  | .offset _ => 2
  | .project _ _ => 3
  | .free _ => 4
  | .parallel _ _ _ _ _ => 5

def formBefore : Linear.Form Term → Linear.Form Term → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | (t1, c1) :: r1, (t2, c2) :: r2 =>
    decide (t1 < t2) || (t1 == t2 && (decide (c1 < c2) || (c1 == c2 && formBefore r1 r2)))

def shiftBefore (a b : IndexShift) : Bool :=
  decide (a.offset < b.offset) || (a.offset == b.offset && formBefore a.terms b.terms)

def boundBefore (a b : Bound) : Bool :=
  match a, b with
  | .offset d1, .offset d2 => decide (d1 < d2)
  | .project k1 p1, .project k2 p2 => decide (Term.now k1 0 p1 < Term.now k2 0 p2)
  | .free t1, .free t2 => decide (t1 < t2)
  | .parallel s1 p1 sh1 k1 ep1, .parallel s2 p2 sh2 k2 ep2 =>
      decide (Term.now .value s1 p1 < Term.now .value s2 p2) ||
      (Term.now .value s1 p1 == Term.now .value s2 p2 &&
        (shiftBefore sh1 sh2 || (sh1 == sh2 && decide (Term.now k1 0 ep1 < Term.now k2 0 ep2))))
  | a, b => decide (boundRank a < boundRank b)

local instance : LT Bound := ⟨fun a b => boundBefore a b = true⟩
local instance : DecidableRel (α := Bound) (· < ·) := fun a b => inferInstanceAs (Decidable (boundBefore a b = true))

/-- Whether a bound variable requires the indexed element itself to be present
and non-nullish (a number, string, array, typed array, or object). -/
def boundRequiresNonNullish : Bound → Bool
  | .elem | .project _ _ => true
  | _ => false

/-- Whether every disjunct of a linear body clause references a bound requiring
the indexed element itself to be present and non-nullish. -/
def clauseRequiresNonNullish : LinearClause Bound → Bool
  | .atom F => F.vars.any boundRequiresNonNullish
  | .either A B => clauseRequiresNonNullish A && clauseRequiresNonNullish B

private theorem clauseRequiresNonNullish_sound {elemLs : List (Option Nat)} {i : Nat} {ρ : Env} {h : Heap}
    {C : LinearClause Bound} (hreq : clauseRequiresNonNullish C = true)
    (hC : C.HoldsAt (boundValue ε ρ h elemLs i)) :
    ∃ l v, elemLs[i]? = some (some l) ∧ h[l]? = some v ∧ v ≠ .nul ∧ v ≠ .undef := by
  induction C with
  | atom F =>
    simp only [clauseRequiresNonNullish, List.any_eq_true] at hreq
    obtain ⟨b, hb, hbn⟩ := hreq
    have hsome := hC.1 b hb
    cases b with
    | elem =>
      simp only [boundValue, elementInt] at hsome
      cases hli : elemLs[i]? with
      | none => simp [hli] at hsome
      | some o =>
        cases o with
        | none => simp [hli] at hsome
        | some l =>
          simp only [hli] at hsome
          cases hvl : h[l]? with
          | none => simp [hvl] at hsome
          | some v =>
            simp only [hvl, Option.bind_some] at hsome
            exact ⟨l, v, rfl, hvl, by cases v <;> simp [intValue] at hsome ⊢⟩
    | project k p =>
      simp only [boundValue] at hsome
      cases hli : elemLs[i]? with
      | none => simp [hli] at hsome
      | some o =>
        cases o with
        | none => simp [hli] at hsome
        | some l =>
          simp only [hli] at hsome
          cases hvl : h[l]? with
          | none => simp [hvl] at hsome
          | some v =>
            simp only [hvl, Option.bind_some, termValue, Bool.false_eq_true, ite_false] at hsome
            exact ⟨l, v, rfl, hvl, termAt_ne_nullish (ρ := fun _ => v) (t := Term.now k 0 p) hsome⟩
    | _ => simp [boundRequiresNonNullish] at hbn
  | either A B ihA ihB =>
    simp only [clauseRequiresNonNullish, Bool.and_eq_true] at hreq
    exact hC.elim (ihA hreq.1) (ihB hreq.2)

private theorem eval_form_append_hk {V : Term → Int} (F G : Linear.Form Term) :
    Linear.Form.eval V (F ++ G) = Linear.Form.eval V F + Linear.Form.eval V G := by
  induction F with
  | nil => simp [Linear.Form.eval]
  | cons p ps ih => simp only [List.cons_append, Linear.Form.eval, ih]; omega

private theorem eval_form_neg_hk {V : Term → Int} (F : Linear.Form Term) :
    Linear.Form.eval V (F.map fun p => (p.1, -p.2)) = -Linear.Form.eval V F := by
  induction F with
  | nil => simp [Linear.Form.eval]
  | cons p ps ih => simp only [List.map_cons, Linear.Form.eval, ih, Int.neg_mul]; omega

private theorem eval_form_lt {lt : Term → Term} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t) (F : Linear.Form Term) :
    ((F.map fun p => (lt p.1, p.2)).all fun p => (termValue ε ρ h p.1).isSome) =
      (F.all fun p => (termValue ε ρ h p.1).isSome) ∧
    Linear.Form.eval (termValuation ε ρ h) (F.map fun p => (lt p.1, p.2)) =
      Linear.Form.eval (termValuation ε ρ h) F := by
  induction F with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.map_cons, List.all_cons, Linear.Form.eval, termValuation, hlt, ih.1, ih.2, and_self]

/-- Linear upper bounds `idx < s.p.length` implied by unconditional `atIndex`
atoms whose array's `.length` term is defined in `defSet`. -/
def atIndexBounds (lt : Term → Term) (defSet : Std.HashSet Term) (as : List IndexAtom) :
    List (Linear.Fact Term) :=
  as.filterMap fun a =>
    if a.cond.isNone then
      match a.fact with
      | .atIndex s p idx _ _ =>
        let llen := lt (.now .length s p)
        if defSet.contains llen then
          let lidx := idx.terms.map fun (t, c) => (lt t, c)
          some (.le (lidx ++ [(llen, -1)]) (-1 - idx.offset))
        else none
      | _ => none
    else none

theorem atIndexBounds_holds {lt : Term → Term} {defSet : Std.HashSet Term}
    {as : List IndexAtom} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hD : ∀ t, defSet.contains t = true → (termValue ε ρ h t).isSome)
    (ha : IndexHolds ε as ρ h) :
    ∀ F ∈ atIndexBounds lt defSet as, F.Holds (termValuation ε ρ h) := by
  intro F hF
  obtain ⟨a, haa, hm⟩ := List.mem_filterMap.mp hF
  split at hm
  · rename_i hnone
    have hat := ha a haa fun c hc => by rw [Option.isNone_iff_eq_none.mp hnone] at hc; cases hc
    cases hfa : a.fact with
    | atIndex s p idx guard body =>
      rw [hfa] at hm hat
      dsimp only at hm
      split at hm
      · rename_i hdef
        simp only [Option.some.injEq] at hm; subst hm
        obtain ⟨w, sto, elemLs, i, hw, hsto, hls, hi, hltLen, _⟩ := hat
        obtain ⟨zl, hzl⟩ := Option.isSome_iff_exists.mp (hD _ hdef)
        have hzl0 : termValue ε ρ h (.now .length s p) = some zl := (hlt (.now .length s p)).symm.trans hzl
        simp only [termValue, termAt, Bool.false_eq_true, ite_false, hw, Option.bind_some, kindValue] at hzl0
        obtain ⟨s0, ls0, hs0, hls0, rfl, -⟩ := lengthOf_spine hzl0
        have hstEq : sto = s0 := Option.some.inj (hsto.symm.trans (elementsOf_spine hs0))
        subst hstEq
        rw [hls0] at hls
        simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls
        subst hls
        simp only [IndexShift.eval] at hi
        split at hi
        · split at hi
          · rename_i hge0
            simp only [Option.some.injEq] at hi
            have hiInt : (i : Int) = Linear.Form.eval (termValuation ε ρ h) idx.terms + idx.offset := by
              rw [← hi]; omega
            simp only [Linear.Fact.Holds, eval_form_append_hk, (eval_form_lt hlt idx.terms).2,
              Linear.Form.eval, termValuation, hzl, Option.getD_some]
            omega
          · cases hi
        · cases hi
      · cases hm
    | _ => rw [hfa] at hm; cases hm
  · cases hm

/-- Incrementally extend a precomputed bridged `Linear.Known Term` (`K0`, valid for
the first `baseLen` atoms) with any linear/range/atIndex-bound facts in `as.drop baseLen`. -/
def extendBridgedKnown (lt : Term → Term) (baseLen : Nat) (D0 : Thunk (Std.HashSet Term))
    (K0 : Thunk (Linear.Known Term)) (as : List IndexAtom) : Linear.Known Term :=
  let extra := as.drop baseLen
  if extra.isEmpty then K0.get
  else
    let fs := bridgeFacts lt (linearRaw extra)
    let rs := bridgeFacts lt (rangesRaw extra)
    let bs := atIndexBounds lt D0.get extra
    if fs.isEmpty && rs.isEmpty && bs.isEmpty then K0.get
    else (fs ++ rs ++ bs).foldl Linear.Known.add K0.get

theorem extendBridgedKnown_holds {lt : Term → Term} {baseLen : Nat}
    {D0 : Thunk (Std.HashSet Term)} {K0 : Thunk (Linear.Known Term)}
    {as : List IndexAtom} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hD0 : ∀ t, D0.get.contains t = true → (termValue ε ρ h t).isSome)
    (hK0 : K0.get.Holds (termValuation ε ρ h)) (ha : IndexHolds ε as ρ h) :
    (extendBridgedKnown lt baseLen D0 K0 as).Holds (termValuation ε ρ h) := by
  unfold extendBridgedKnown
  dsimp only
  split
  · exact hK0
  · split
    · exact hK0
    · intro G hG
      have hdrop : IndexHolds ε (as.drop baseLen) ρ h :=
        fun a hmem hc => ha a (List.mem_of_mem_drop hmem) hc
      rcases Linear.Known.mem_foldl_add hG with hG | hG
      · exact hK0 G hG
      · rcases List.mem_append.mp hG with hG | hG
        · rcases List.mem_append.mp hG with hG | hG
          · exact bridgeFacts_holds hlt (linearRaw_holds hdrop) G hG
          · exact bridgeFacts_holds hlt (rangesRaw_holds hdrop) G hG
        · exact atIndexBounds_holds hlt hD0 hdrop G hG

/-- Check bridged definedness using a precomputed `defSet` (`D0`, valid for the
first `baseLen` atoms) plus the small suffix `as.drop baseLen`. -/
def extendBridgedDef (lt : Term → Term) (baseLen : Nat) (D0 : Thunk (Std.HashSet Term))
    (as : List IndexAtom) (t : Term) : Bool :=
  D0.get.contains t || bridgedDefined lt (as.drop baseLen) t

theorem extendBridgedDef_sound {lt : Term → Term} {baseLen : Nat} {D0 : Thunk (Std.HashSet Term)}
    {as : List IndexAtom} {t : Term} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hD0 : ∀ t, D0.get.contains t = true → (termValue ε ρ h t).isSome)
    (ha : IndexHolds ε as ρ h) (hd : extendBridgedDef lt baseLen D0 as t = true) :
    (termValue ε ρ h t).isSome := by
  rcases Bool.or_eq_true_iff.mp hd with h1 | h2
  · exact hD0 t h1
  · exact bridgedDefined_sound hlt (fun a hmem hc => ha a (List.mem_of_mem_drop hmem) hc) h2

/-- Whether two index shifts denote the same integer under a precomputed
definedness predicate `defFn` and lazy `Linear.Known Term` `K`. -/
def entailsShiftEqIn (lt : Term → Term) (defFn : Term → Bool) (K : Thunk (Linear.Known Term))
    (a b : IndexShift) : Bool :=
  let la := a.terms.map fun (t, c) => (lt t, c)
  let lb := b.terms.map fun (t, c) => (lt t, c)
  (la == lb && a.offset == b.offset) ||
    (la.all (fun p => defFn p.1) &&
     lb.all (fun p => defFn p.1) &&
     K.get.entails (.le (la ++ lb.map fun p => (p.1, -p.2)) (b.offset - a.offset)) &&
     K.get.entails (.le (lb ++ la.map fun p => (p.1, -p.2)) (a.offset - b.offset)))

theorem entailsShiftEqIn_sound {lt : Term → Term} {defFn : Term → Bool} {K : Thunk (Linear.Known Term)}
    {a b : IndexShift} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hD : ∀ t, defFn t = true → (termValue ε ρ h t).isSome)
    (hK : K.get.Holds (termValuation ε ρ h))
    (heq : entailsShiftEqIn lt defFn K a b = true) {i : Nat} :
    a.eval ε ρ h i = b.eval ε ρ h i := by
  unfold entailsShiftEqIn at heq
  have haL := eval_form_lt hlt a.terms
  have hbL := eval_form_lt hlt b.terms
  rcases Bool.or_eq_true_iff.mp heq with hsyn | hlin
  · simp only [Bool.and_eq_true, beq_iff_eq] at hsyn
    obtain ⟨hts, hoff⟩ := hsyn
    simp only [IndexShift.eval, ← haL.1, ← haL.2, ← hbL.1, ← hbL.2, hts, hoff]
  · simp only [Bool.and_eq_true, List.all_eq_true] at hlin
    obtain ⟨⟨⟨hda, hdb⟩, h1⟩, h2⟩ := hlin
    have hda' : (a.terms.all fun p => (termValue ε ρ h p.1).isSome) = true := by
      rw [← haL.1]
      exact List.all_eq_true.mpr fun p hp => hD p.1 (hda p hp)
    have hdb' : (b.terms.all fun p => (termValue ε ρ h p.1).isSome) = true := by
      rw [← hbL.1]
      exact List.all_eq_true.mpr fun p hp => hD p.1 (hdb p hp)
    have f1 := Linear.Known.entails_sound hK h1
    have f2 := Linear.Known.entails_sound hK h2
    simp only [Linear.Fact.Holds, eval_form_append_hk, eval_form_neg_hk, haL.2, hbL.2] at f1 f2
    have hsum : (i : Int) + Linear.Form.eval (termValuation ε ρ h) a.terms + a.offset =
        (i : Int) + Linear.Form.eval (termValuation ε ρ h) b.terms + b.offset := by omega
    simp only [IndexShift.eval, hda', hdb', ite_true, hsum]

/-- Whether a linear fact is refuted by `K` after lifting its terms by `lt`. -/
def linearArmRefuted (lt : Term → Term) (K : Linear.Known Term) : IndexFact → Bool
  | .linear (.le form d) =>
    let lform := form.map fun (t, c) => (lt t, c)
    K.entails (.le (lform.map fun (t, c) => (t, -c)) (-d - 1))
  | .linear (.ne form d) =>
    let lform := form.map fun (t, c) => (lt t, c)
    K.entails (.le lform d) && K.entails (.le (lform.map fun (t, c) => (t, -c)) (-d))
  | _ => false

theorem linearArmRefuted_sound {lt : Term → Term} {K : Linear.Known Term} {F : IndexFact} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hK : K.Holds (termValuation ε ρ h))
    (href : linearArmRefuted lt K F = true) (hF : F.HoldsAt ε ρ h) : False := by
  cases F with
  | linear L =>
    cases L with
    | le form d =>
      simp only [linearArmRefuted] at href
      have hneg := Linear.Known.entails_sound hK href
      simp only [Linear.Fact.Holds, eval_form_neg_hk, (eval_form_lt hlt form).2] at hneg
      have hpos : Linear.Form.eval (termValuation ε ρ h) form ≤ d := hF.2
      omega
    | ne form d =>
      simp only [linearArmRefuted, Bool.and_eq_true] at href
      have h1 := Linear.Known.entails_sound hK href.1
      have h2 := Linear.Known.entails_sound hK href.2
      simp only [Linear.Fact.Holds, eval_form_neg_hk, (eval_form_lt hlt form).2] at h1 h2
      have hne : Linear.Form.eval (termValuation ε ρ h) form ≠ d := hF.2
      omega
  | _ => simp [linearArmRefuted] at href

/-- Whether a fact can participate in `atIndexFollowsIn` (`atIndex`, `guarded`,
`every`, `element`). Used to avoid running linear refutation on unrelated
disjunctions such as `pastSafe` or pure-linear `either` atoms. -/
def isAtIndexRelated : IndexFact → Bool
  | .atIndex .. | .guarded .. | .every .. | .element .. => true
  | _ => false

/-- Surviving `atIndex`-related arms of unconditional disjunctions in `as` whose
other arm is linearly refuted by `K` (after lifting terms by `lt`). -/
def releaseLinearEithers (lt : Term → Term) (K : Thunk (Linear.Known Term)) (as : List IndexAtom) :
    List IndexAtom :=
  if !as.any (fun a => a.cond.isNone && match a.fact with
      | .either (.linear _) B => isAtIndexRelated B
      | .either A (.linear _) => isAtIndexRelated A
      | _ => false) then []
  else
    let k := K.get
    as.flatMap fun a =>
      if a.cond.isNone then
        match a.fact with
        | .either A B =>
          (if isAtIndexRelated B && linearArmRefuted lt k A then [{ fact := B }] else []) ++
          (if isAtIndexRelated A && linearArmRefuted lt k B then [{ fact := A }] else [])
        | _ => []
      else []

theorem releaseLinearEithers_holds {lt : Term → Term} {K : Thunk (Linear.Known Term)}
    {as : List IndexAtom} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hK : K.get.Holds (termValuation ε ρ h))
    (ha : IndexHolds ε as ρ h) : IndexHolds ε (releaseLinearEithers lt K as) ρ h := by
  intro b hb _
  unfold releaseLinearEithers at hb
  dsimp only at hb
  split at hb
  · cases hb
  · obtain ⟨a, haa, hm⟩ := List.mem_flatMap.mp hb
    split at hm
    · rename_i hnone
      have hat := ha a haa fun c hc => by rw [Option.isNone_iff_eq_none.mp hnone] at hc; cases hc
      cases hfa : a.fact with
      | either A B =>
        rw [hfa] at hm hat
        rcases List.mem_append.mp hm with h1 | h2
        · split at h1
          · rename_i href
            simp only [List.mem_singleton] at h1; subst h1
            exact hat.resolve_left (linearArmRefuted_sound hlt hK (Bool.and_eq_true_iff.mp href).2)
          · cases h1
        · split at h2
          · rename_i href
            simp only [List.mem_singleton] at h2; subst h2
            exact hat.resolve_right (linearArmRefuted_sound hlt hK (Bool.and_eq_true_iff.mp href).2)
          · cases h2
      | _ => rw [hfa] at hm; cases hm
    · cases hm

/-- Whether a lifted body clause `lbody` follows from a lifted source body
clause `lbody'`, using a precomputed `Linear.Known Bound` (`bK`) and definedness
predicate (`defFn`). -/
def bodyClauseEntailsIn (defFn : Term → Bool) (bK : Thunk (Linear.Known Bound))
    (lbody' lbody : LinearClause Bound) : Bool :=
  lbody' == lbody || match lbody', lbody with
  | .atom F', .atom F =>
    F.vars.all (fun v => F'.vars.contains v || match v with
      | .index => true
      | .free t => defFn t
      | _ => false) &&
    (bK.get.add F').entails F
  | _, _ => false

theorem bodyClauseEntailsIn_sound {defFn : Term → Bool} {bK : Thunk (Linear.Known Bound)}
    {lbody' lbody : LinearClause Bound} {elemLs : List (Option Nat)} {i : Nat} {ρ : Env} {h : Heap}
    (hD : ∀ t, defFn t = true → (termValue ε ρ h t).isSome)
    (hbK : bK.get.Holds (fun x => (boundValue ε ρ h elemLs i x).getD 0))
    (he : bodyClauseEntailsIn defFn bK lbody' lbody = true)
    (h' : lbody'.HoldsAt (boundValue ε ρ h elemLs i)) :
    lbody.HoldsAt (boundValue ε ρ h elemLs i) := by
  unfold bodyClauseEntailsIn at he
  rcases Bool.or_eq_true_iff.mp he with hsyn | hlin
  · exact (beq_iff_eq.mp hsyn) ▸ h'
  · cases lbody' with
    | either _ _ => simp at hlin
    | atom F' =>
      cases lbody with
      | either _ _ => simp at hlin
      | atom F =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hlin
        obtain ⟨hdef, hent⟩ := hlin
        have hadd : (bK.get.add F').Holds (fun x => (boundValue ε ρ h elemLs i x).getD 0) := by
          intro G hG
          rcases Linear.Known.mem_foldl_add (l := [F']) (K := bK.get) hG with hG | hG
          · exact hbK G hG
          · simp only [List.mem_singleton] at hG; subst hG; exact h'.2
        refine ⟨fun v hv => ?_, Linear.Known.entails_sound hadd hent⟩
        rcases Bool.or_eq_true_iff.mp (hdef v hv) with hmem | hkind
        · exact h'.1 v (List.contains_iff_mem.mp hmem)
        · cases v with
          | index => rfl
          | free t => exact hD t hkind
          | elem | offset _ | project _ _ | parallel _ _ _ _ _ => cases hkind

/-- Whether a quantified body clause, read at one index, gives an `atIndex`
fact with guard `guard` and lifted body `lbody`, using `bodyClauseEntailsIn`. -/
def everyBodyGivesAtIndexIn (lt : Term → Term) (defFn : Term → Bool) (bK : Thunk (Linear.Known Bound))
    (guard : Option GuardTag) (lbody : LinearClause Bound) : BodyClause → Bool
  | .clause F' => bodyClauseEntailsIn defFn bK (renameClause (liftBound lt) F') lbody
  | .guarded (.self []) g inner =>
    guard == some g && (impossibleBody inner || everyBodyGivesAtIndexIn lt defFn bK guard lbody inner)
  | .guarded .. => false
  | .either A B => everyBodyGivesAtIndexIn lt defFn bK guard lbody A && everyBodyGivesAtIndexIn lt defFn bK guard lbody B

theorem everyBodyGivesAtIndexIn_sound {lt : Term → Term} {defFn : Term → Bool} {bK : Thunk (Linear.Known Bound)}
    {ρ : Env} {h : Heap} {ls : List (Option Nat)} {i : Nat} {guard : Option GuardTag} {body : LinearClause Bound}
    (hD : ∀ t, defFn t = true → (termValue ε ρ h t).isSome)
    (hbK : bK.get.Holds (fun x => (boundValue ε ρ h ls i x).getD 0))
    (hlift : ∀ C : LinearClause Bound,
      (renameClause (liftBound lt) C).HoldsAt (boundValue ε ρ h ls i) ↔ C.HoldsAt (boundValue ε ρ h ls i)) :
    ∀ {B : BodyClause}, everyBodyGivesAtIndexIn lt defFn bK guard (renameClause (liftBound lt) body) B = true →
      B.HoldsAt ε ρ h ls i →
      match guard with
      | some g => (∃ l v, ls[i]? = some (some l) ∧ h[l]? = some v ∧ g.holds v) ∨
          (ls[i]? = some none ∧ g.holds .undef) ∨ body.HoldsAt (boundValue ε ρ h ls i)
      | none => body.HoldsAt (boundValue ε ρ h ls i) := by
  intro B
  induction B with
  | clause F' =>
    intro hf hB
    simp only [everyBodyGivesAtIndexIn] at hf
    have hb : body.HoldsAt (boundValue ε ρ h ls i) :=
      (hlift body).mp (bodyClauseEntailsIn_sound hD hbK hf ((hlift F').mpr hB))
    cases guard with
    | none => exact hb
    | some _ => exact .inr (.inr hb)
  | guarded tgt g inner ih =>
    intro hf hB
    cases tgt with
    | parallel _ _ _ _ => simp [everyBodyGivesAtIndexIn] at hf
    | self ep =>
      cases ep with
      | cons _ _ => simp [everyBodyGivesAtIndexIn] at hf
      | nil =>
        simp only [everyBodyGivesAtIndexIn, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hf
        obtain ⟨rfl, hcase⟩ := hf
        rcases hB with ⟨v, hv, hgv⟩ | ⟨-, hinner⟩
        · simp only [ElemTarget.read] at hv
          split at hv
          · rename_i l hli
            obtain ⟨u, hu, hrg⟩ := Option.bind_eq_some_iff.mp hv
            simp only [readGuard, Option.some.injEq] at hrg; subst hrg
            exact .inl ⟨l, u, hli, hu, hgv⟩
          · cases hv
        · rcases hcase with himp | hmatch
          · exact (impossibleBody_sound himp hinner).elim
          · exact ih hmatch hinner
  | either A B ihA ihB =>
    intro hf hB
    simp only [everyBodyGivesAtIndexIn, Bool.and_eq_true] at hf
    exact hB.elim (ihA hf.1) (ihB hf.2)

/-- Incrementally extend a precomputed `Linear.Known Bound` (`bK0`, valid for the
first `baseLen` atoms) with any bridged linear/range facts in `as.drop baseLen`. -/
def extendBoundKnown (lt : Term → Term) (baseLen : Nat) (bK0 : Thunk (Linear.Known Bound))
    (as : List IndexAtom) : Linear.Known Bound :=
  let extra := as.drop baseLen
  if extra.isEmpty then bK0.get
  else
    let fs := (bridgeFacts lt (linearRaw extra)).map (renameFact Bound.free)
    let rs := (bridgeFacts lt (rangesRaw extra)).map (renameFact Bound.free)
    if fs.isEmpty && rs.isEmpty then bK0.get
    else (fs ++ rs).foldl Linear.Known.add bK0.get

theorem extendBoundKnown_holds {lt : Term → Term} {baseLen : Nat} {bK0 : Thunk (Linear.Known Bound)}
    {as : List IndexAtom} {elemLs : List (Option Nat)} {i : Nat} {ρ : Env} {h : Heap}
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hbK0 : bK0.get.Holds (fun x => (boundValue ε ρ h elemLs i x).getD 0)) (ha : IndexHolds ε as ρ h) :
    (extendBoundKnown lt baseLen bK0 as).Holds (fun x => (boundValue ε ρ h elemLs i x).getD 0) := by
  unfold extendBoundKnown
  dsimp only
  split
  · exact hbK0
  · split
    · exact hbK0
    · intro G hG
      have hdrop : IndexHolds ε (as.drop baseLen) ρ h :=
        fun a hmem hc => ha a (List.mem_of_mem_drop hmem) hc
      rcases Linear.Known.mem_foldl_add hG with hG | hG
      · exact hbK0 G hG
      · rcases List.mem_append.mp hG with hG | hG
        · obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG
          exact (Linear.Fact.holds_mapVars (renameFact_mapVars Bound.free G0) fun x _ y hy => by
            cases hy; rfl).mpr (bridgeFacts_holds hlt (linearRaw_holds hdrop) G0 hG0)
        · obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG
          exact (Linear.Fact.holds_mapVars (renameFact_mapVars Bound.free G0) fun x _ y hy => by
            cases hy; rfl).mpr (bridgeFacts_holds hlt (rangesRaw_holds hdrop) G0 hG0)

/-- Whether an `atIndex` fact follows from the atoms of `as`, reusing a
precomputed bridged `Linear.Known Term` (`K0`), `Linear.Known Bound` (`bK0`),
and definedness set (`D0`) for the first `baseLen` atoms of `as`, extending
incrementally for suffix atoms and checking cheap site and guard compatibility
before any linear query. -/
def atIndexFollowsIn (M : Nat → List Nat) (ls : HeapLinks.Links)
    (lt : Term → Term) (lg ld : Nat → List String → Nat × List String)
    (tags : Nat → List String → GuardTag → Bool)
    (baseLen : Nat) (D0 : Thunk (Std.HashSet Term)) (K0 : Thunk (Linear.Known Term))
    (bK0 : Thunk (Linear.Known Bound))
    (base0 : List IndexAtom → IndexFact → Bool) (as : List IndexAtom) : IndexFact → Bool
  | .atIndex s p idx guard body =>
    let S := pathSites M ls s p
    let lbody := renameClause (liftBound lt) body
    let defFn := extendBridgedDef lt baseLen D0 as
    let K := Thunk.mk fun _ => extendBridgedKnown lt baseLen D0 K0 as
    let bK := Thunk.mk fun _ => extendBoundKnown lt baseLen bK0 as
    as.any fun a => a.cond.isNone && match a.fact with
      | .atIndex s' p' idx' guard' body' =>
        let guardNonNull := guard'.isNone && (guard == some .notNull || guard == some .notUndef) &&
          clauseRequiresNonNullish body'
        let guardCompat := guard' == guard || guard'.isNone
        (guardNonNull || guardCompat) &&
          sitesMeet M S (pathSites M ls s' p') &&
          entailsShiftEqIn lt defFn K idx' idx &&
          (guardNonNull || bodyClauseEntailsIn defFn bK (renameClause (liftBound lt) body') lbody)
      | .element r x jIdx =>
        match jIdx.asSlot? with
        | none => false
        | some j =>
          sitesMeet M S (pathSites M ls x []) && entailsShiftEqIn lt defFn K (.ofSlot j) idx &&
            match body.mapVars (instBoundAt r j) with
            | some inst =>
              let target := match guard with | some g => .guarded r [] g inst.toIndexFact | none => inst.toIndexFact
              let subCache : GuardLinearCache :=
                GuardLinearCache.mk K (Thunk.mk fun _ => bridgedDefinedSetExtend lt D0.get (as.drop baseLen)) none none
              guardEntailsIn lt lg ld tags base0 (some subCache) as target
            | none => false
      | .every s' p' start stop everyBody =>
        sitesMeet M S (pathSites M ls s' p') &&
          let lidx := idx.terms.map fun (t, c) => (lt t, c)
          let lstart : IndexBound := { start with base := start.base.map lt }
          let lstop : IndexBound := { stop with base := stop.base.map lt }
          let llen := lt (.now .length s' p')
          lidx.all (fun q => defFn q.1) && defFn llen &&
            K.get.entails (.le (lidx.map fun q => (q.1, -q.2)) idx.offset) &&
            K.get.entails (.le (lstart.form ++ lidx.map fun q => (q.1, -q.2)) (idx.offset - start.offset)) &&
            K.get.entails (.le (lidx ++ lstop.form.map fun q => (q.1, -q.2)) (stop.offset - idx.offset - 1)) &&
            K.get.entails (.le (lidx ++ [(llen, -1)]) (-1 - idx.offset)) &&
            everyBody.any (everyBodyGivesAtIndexIn lt defFn bK guard lbody)
      | _ => false
  | _ => false

theorem atIndexFollowsIn_sound {M : Nat → List Nat} {ls : HeapLinks.Links}
    {lt : Term → Term} {lg ld : Nat → List String → Nat × List String}
    {tags : Nat → List String → GuardTag → Bool}
    {baseLen : Nat} {D0 : Thunk (Std.HashSet Term)} {K0 : Thunk (Linear.Known Term)}
    {bK0 : Thunk (Linear.Known Bound)}
    {base0 : List IndexAtom → IndexFact → Bool} {as : List IndexAtom} {F : IndexFact} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h)
    (hlt : ∀ t, termValue ε ρ h (lt t) = termValue ε ρ h t)
    (hlg : ∀ s p, readGuard h (ρ (lg s p).1) (lg s p).2 = readGuard h (ρ s) p)
    (hld : ∀ s p, readGuard h (ρ (ld s p).1) (ld s p).2 = readGuard h (ρ s) p)
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v)
    (hD0 : ∀ t, D0.get.contains t = true → (termValue ε ρ h t).isSome)
    (hK0 : K0.get.Holds (termValuation ε ρ h))
    (hbK0 : ∀ elemLs i, bK0.get.Holds (fun x => (boundValue ε ρ h elemLs i x).getD 0))
    (hbase0 : ∀ as' G, base0 as' G = true → IndexHolds ε as' ρ h → G.HoldsAt ε ρ h)
    (hf : atIndexFollowsIn M ls lt lg ld tags baseLen D0 K0 bK0 base0 as F = true) (ha : IndexHolds ε as ρ h) :
    F.HoldsAt ε ρ h := by
  cases F with
  | atIndex s p idx guard body =>
    simp only [atIndexFollowsIn] at hf
    obtain ⟨a, haa, hm⟩ := List.any_eq_true.mp hf
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
    obtain ⟨hcond, hm⟩ := hm
    have hat := ha a haa fun b hb => by rw [hcond] at hb; cases hb
    have hK : (Thunk.mk fun _ => extendBridgedKnown lt baseLen D0 K0 as).get.Holds (termValuation ε ρ h) :=
      extendBridgedKnown_holds hlt hD0 hK0 ha
    have hD : ∀ t, extendBridgedDef lt baseLen D0 as t = true → (termValue ε ρ h t).isSome :=
      fun t hd => extendBridgedDef_sound hlt hD0 ha hd
    have hbK : ∀ (elemLs : List (Option Nat)) (i : Nat),
        (Thunk.mk fun _ => extendBoundKnown lt baseLen bK0 as).get.Holds
          (fun x => (boundValue ε ρ h elemLs i x).getD 0) := fun elemLs i =>
      extendBoundKnown_holds hlt (hbK0 elemLs i) ha
    have hliftBody : ∀ (elemLs : List (Option Nat)) (i : Nat) (C : LinearClause Bound),
        (renameClause (liftBound lt) C).HoldsAt (boundValue ε ρ h elemLs i) ↔
          C.HoldsAt (boundValue ε ρ h elemLs i) := fun elemLs i C =>
      LinearClause.holdsAt_mapVars (renameClause_mapVars (liftBound lt) C) fun x _ y hy => by
        simp only [Function.comp_apply, Option.some.injEq] at hy; subst hy
        cases x with
        | free t => exact hlt t
        | _ => rfl
    cases hfa : a.fact with
    | atIndex s' p' idx' guard' body' =>
      rw [hfa] at hm hat
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hm
      obtain ⟨⟨⟨hguardAny, hsites⟩, hidxEq⟩, hbodyOrNN⟩ := hm
      obtain ⟨w, sto, elemLs, i, hw, hsto, hls, hi, hltLen, hrest⟩ := hat
      have hw' : readPath h (ρ s) p = some w := (sitesMeet_read hM hl hsites).trans hw
      have hi' : idx.eval ε ρ h 0 = some i := (entailsShiftEqIn_sound hlt hD hK hidxEq).symm.trans hi
      refine ⟨w, sto, elemLs, i, hw', hsto, hls, hi', hltLen, ?_⟩
      rcases hbodyOrNN with ⟨⟨hgnone, hg⟩, hreq⟩ | hbodyEq
      · cases guard' with
        | some _ => simp at hgnone
        | none =>
          obtain ⟨l, v, hli, hvl, hnn, hnu⟩ := clauseRequiresNonNullish_sound hreq hrest
          simp only [beq_iff_eq] at hg
          rcases hg with rfl | rfl
          · exact .inl ⟨l, v, hli, hvl, hnn⟩
          · exact .inl ⟨l, v, hli, hvl, hnu⟩
      · have hbodyImp : body'.HoldsAt (boundValue ε ρ h elemLs i) → body.HoldsAt (boundValue ε ρ h elemLs i) := fun hB =>
          (hliftBody elemLs i body).mp (bodyClauseEntailsIn_sound hD (hbK elemLs i) hbodyEq ((hliftBody elemLs i body').mpr hB))
        rcases hguardAny with ⟨⟨hgnone, hg⟩, hreq⟩ | hguard
        · cases guard' with
          | some _ => simp at hgnone
          | none =>
            obtain ⟨l, v, hli, hvl, hnn, hnu⟩ := clauseRequiresNonNullish_sound hreq hrest
            simp only [beq_iff_eq] at hg
            rcases hg with rfl | rfl
            · exact .inl ⟨l, v, hli, hvl, hnn⟩
            · exact .inl ⟨l, v, hli, hvl, hnu⟩
        · cases guard' with
          | none =>
            cases guard with
            | none => exact hbodyImp hrest
            | some _ => exact .inr (.inr (hbodyImp hrest))
          | some tg =>
            simp only [beq_iff_eq, Option.isNone_some, Bool.false_eq_true, or_false] at hguard
            subst hguard
            exact hrest.imp id (Or.imp id hbodyImp)
    | element r x jIdx =>
      rw [hfa] at hm hat
      cases hjs : jIdx.asSlot? with
      | none => simp [hjs] at hm
      | some j =>
      simp only [hjs, Bool.and_eq_true] at hm
      obtain ⟨⟨hsites, hidxEq⟩, hinst⟩ := hm
      obtain ⟨sto, elemLs, i, hsto, hls, hj, hltLen, hpres, hhole⟩ := hat
      have hw' : readPath h (ρ s) p = some (ρ x) := sitesMeet_read hM hl hsites
      have hjv : termValue ε ρ h (.value j) = some (i : Int) := by
        simp only [termValue_value]; exact (IndexShift.eval_asSlot? hjs).mp hj
      have hjOf : (IndexShift.ofSlot j).eval ε ρ h 0 = some i :=
        (IndexShift.eval_ofSlot (ε := ε) (ρ := ρ) (h := h) (k := j) (i := i)).mpr
          ((IndexShift.eval_asSlot? hjs).mp hj)
      have hi' : idx.eval ε ρ h 0 = some i := (entailsShiftEqIn_sound hlt hD hK hidxEq).symm.trans hjOf
      split at hinst
      · rename_i inst hmap
        have hdrop : IndexHolds ε (as.drop baseLen) ρ h :=
          fun b hmem hc => ha b (List.mem_of_mem_drop hmem) hc
        have hsubValid : ∀ c, some (GuardLinearCache.mk (Thunk.mk fun _ => extendBridgedKnown lt baseLen D0 K0 as)
            (Thunk.mk fun _ => bridgedDefinedSetExtend lt D0.get (as.drop baseLen)) none none) = some c →
            c.Valid ε ρ h := by
          intro c hc; cases hc
          exact ⟨hK, bridgedDefinedSetExtend_sound hlt hD0 hdrop, fun _ h => by simp at h, fun _ h => by simp at h⟩
        have hg := guardEntailsIn_sound hlt hlg hld htags hbase0 _ _ as hsubValid hinst ha
        have hval : ∀ C : LinearClause Term, body.mapVars (instBoundAt r j) = some C →
            C.toIndexFact.HoldsAt ε ρ h → body.HoldsAt (boundValue ε ρ h elemLs i) := by
          intro C hC hCh
          refine (LinearClause.holdsAt_mapVars hC fun v _ t ht => ?_).mp (LinearClause.toIndexFact_holds.mp hCh)
          cases v with
          | index => cases ht; exact hjv
          | elem =>
            cases ht; simp only [termValue_value, boundValue, elementInt]
            cases hli : elemLs[i]? with
            | none => simp at hli; omega
            | some o =>
              cases o with
              | none => rw [hhole hli]; rfl
              | some l => simp only [hpres l hli, Option.bind_some]
          | project kind q =>
            cases ht; simp only [boundValue]
            cases hli : elemLs[i]? with
            | none => simp at hli; omega
            | some o =>
              cases o with
              | none =>
                simp only [termValue, termAt, Bool.false_eq_true, ite_false, hhole hli]
                cases kind <;> cases q <;> rfl
              | some l => simp only [hpres l hli, Option.bind_some, termValue, termAt, Bool.false_eq_true, ite_false]
          | free t' => cases ht; rfl
          | offset _ | parallel _ _ _ _ _ => simp [instBoundAt] at ht
        refine ⟨ρ x, sto, elemLs, i, hw', hsto, hls, hi', hltLen, ?_⟩
        cases guard with
        | none => exact hval inst hmap hg
        | some tg =>
          obtain ⟨v, hv, hor⟩ := hg
          simp only [readGuard, Option.some.injEq] at hv
          subst hv
          rcases hor with htag | hB
          · cases hli : elemLs[i]? with
            | none => simp at hli; omega
            | some o =>
              cases o with
              | none =>
                have hru := hhole hli
                rw [hru] at htag
                exact .inr (.inl ⟨rfl, htag⟩)
              | some l =>
                exact .inl ⟨l, ρ r, rfl, hpres l hli, htag⟩
          · exact .inr (.inr (hval inst hmap hB))
      · cases hinst
    | every s' p' start stop everyBody =>
      rw [hfa] at hm hat
      simp only [Bool.and_eq_true, List.all_eq_true] at hm
      obtain ⟨hsites, ⟨⟨⟨⟨⟨⟨hdi, hdl⟩, hge0⟩, hgeStart⟩, hltStop⟩, hltLenF⟩, hmem⟩⟩ := hm
      obtain ⟨w, sto, elemLs, m0, n, hw, hsto, hls, hm0, hn, hall⟩ := hat
      have hw' : readPath h (ρ s) p = some w := (sitesMeet_read hM hl hsites).trans hw
      have haL := eval_form_lt hlt idx.terms
      have hidxDef : (idx.terms.all fun p => (termValue ε ρ h p.1).isSome) = true := by
        rw [← haL.1]
        exact List.all_eq_true.mpr fun p hp => hD p.1 (hdi p hp)
      obtain ⟨zl, hzl⟩ := Option.isSome_iff_exists.mp (hD _ hdl)
      have hzl0 : termValue ε ρ h (.now .length s' p') = some zl := (hlt (.now .length s' p')).symm.trans hzl
      have f0 := Linear.Known.entails_sound hK hge0
      have fLo := Linear.Known.entails_sound hK hgeStart
      have f1 := Linear.Known.entails_sound hK hltStop
      have f2 := Linear.Known.entails_sound hK hltLenF
      have hliftEval : ∀ (b : IndexBound) (z : Int), b.eval ε ρ h = some z →
          ({ b with base := b.base.map lt } : IndexBound).eval ε ρ h = some z := by
        intro b z hb
        cases b with
        | mk bs off =>
          cases bs with
          | none => exact hb
          | some t => simp only [IndexBound.eval, Option.map_some, hlt] at hb ⊢; exact hb
      have hlo := IndexBound.eval_form (hliftEval start m0 hm0)
      have hhi := IndexBound.eval_form (hliftEval stop n hn)
      dsimp only at hlo hhi
      simp only [Linear.Fact.Holds, eval_form_append_hk, eval_form_neg_hk, haL.2] at f0 fLo f1
      simp only [Linear.Fact.Holds, eval_form_append_hk, haL.2, Linear.Form.eval, termValuation, hzl,
        Option.getD_some] at f2
      let zi : Int := Linear.Form.eval (termValuation ε ρ h) idx.terms + idx.offset
      have hzi0 : idx.eval ε ρ h 0 = some zi.toNat := by
        simp only [IndexShift.eval, hidxDef, ite_true, Int.natCast_zero, Int.zero_add]
        have hpos : (0 : Int) ≤ Linear.Form.eval (termValuation ε ρ h) idx.terms + idx.offset := by omega
        simp only [hpos, ↓reduceIte, zi]
      simp only [termValue, termAt, Bool.false_eq_true, ite_false, hw, Option.bind_some, kindValue] at hzl0
      obtain ⟨s0, ls0, hs0, hls0, rfl, -⟩ := lengthOf_spine hzl0
      have hstEq : sto = s0 := Option.some.inj (hsto.symm.trans (elementsOf_spine hs0))
      subst hstEq
      rw [hls0] at hls
      simp only [Option.bind_some, spineEntries, Option.some.injEq] at hls
      subst hls
      have hziNat : (zi.toNat : Int) = zi := by omega
      obtain ⟨B', hB', hFeq⟩ := List.any_eq_true.mp hmem
      have hBi := hall zi.toNat (by omega) (by omega) B' hB'
      refine ⟨w, sto, ls0, zi.toNat, hw', hsto, by rw [hls0]; rfl, hzi0, by omega, ?_⟩
      exact everyBodyGivesAtIndexIn_sound hD (hbK ls0 zi.toNat) (hliftBody ls0 zi.toNat) hFeq hBi
    | _ => rw [hfa] at hm; simp at hm
  | _ => simp [atIndexFollowsIn] at hf

/-- Precomputed complementary guard pairs `(s, p, t, pos, neg)` in `as` where
both `t` (positive) and `t.complement` appear as unconditional guards at the
same `lg`-restated path, deduplicated by `(lg s p, t)`. Empty in one scan when
no negative-tag guard appears in `as`. -/
def compGuardPairs (lg : Nat → List String → Nat × List String) (as : List IndexAtom) :
    List (Nat × List String × GuardTag × List IndexAtom × List IndexAtom) :=
  let negKeys := as.filterMap fun a => match a.cond, a.fact with
    | none, .guarded s p t _ => if !t.isPositive then some (lg s p, t.complement) else none
    | _, _ => none
  if negKeys.isEmpty then [] else
  let rec go (seen : List ((Nat × List String) × GuardTag)) :
      List IndexAtom → List (Nat × List String × GuardTag × List IndexAtom × List IndexAtom)
    | [] => []
    | a :: rest => match a.cond, a.fact with
      | none, .guarded s p t _ =>
        let key := (lg s p, t)
        if t.isPositive && negKeys.contains key && !seen.contains key then
          let pos := sameGuardBodies lg as s p t
          let neg := sameGuardBodies lg as s p t.complement
          if !pos.isEmpty && !neg.isEmpty then
            (s, p, t, pos, neg) :: go (key :: seen) rest
          else go (key :: seen) rest
        else go seen rest
      | _, _ => go seen rest
  go [] as

theorem compGuardPairs_mem {lg : Nat → List String → Nat × List String} {as : List IndexAtom}
    {s : Nat} {p : List String} {t : GuardTag} {pos neg : List IndexAtom}
    (hm : (s, p, t, pos, neg) ∈ compGuardPairs lg as) :
    (∃ a ∈ as, a.cond = none ∧ ∃ B0, a.fact = .guarded s p t B0) ∧
    pos = sameGuardBodies lg as s p t ∧ neg = sameGuardBodies lg as s p t.complement := by
  unfold compGuardPairs at hm
  dsimp only at hm
  split at hm
  · cases hm
  · have hgo : ∀ (negKeys seen : List ((Nat × List String) × GuardTag)) (xs : List IndexAtom),
        (∀ x ∈ xs, x ∈ as) → (s, p, t, pos, neg) ∈ compGuardPairs.go lg as negKeys seen xs →
        (∃ a ∈ as, a.cond = none ∧ ∃ B0, a.fact = .guarded s p t B0) ∧
        pos = sameGuardBodies lg as s p t ∧ neg = sameGuardBodies lg as s p t.complement := by
      intro negKeys seen xs
      induction xs generalizing seen with
      | nil => intro _ h; cases h
      | cons a rest ih =>
        intro hsub h
        simp only [compGuardPairs.go] at h
        split at h
        · rename_i s' p' t' B0 hcond hfa
          split at h
          · split at h
            · rcases List.mem_cons.mp h with heq | hrest
              · simp only [Prod.mk.injEq] at heq
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
                exact ⟨⟨a, hsub a (List.mem_cons_self ..), hcond, B0, hfa⟩, rfl, rfl⟩
              · exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest
            · exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h
          · exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h
        · exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) h
    exact hgo _ [] as (fun _ h => h) hm

/-- Precomputed read/guard bridges, released atoms, and deduplicated
complementary guard pairs shared across target atoms in `indicesCheckWith`. -/
structure GuardPrep where
  lt : Term → Term
  lg : Nat → List String → Nat × List String
  ld : Nat → List String → Nat × List String
  aug : List IndexAtom
  compPairs : Thunk (List (Nat × List String × GuardTag × List IndexAtom × List IndexAtom))
  known : Thunk (Linear.Known Term)
  boundKnown : Thunk (Linear.Known Bound)
  defSet : Thunk (Std.HashSet Term)
  cache : Thunk GuardLinearCache
  rawKnown : Thunk (Linear.Known Term)
  unsat : Thunk Bool
  eithers : Thunk (List IndexAtom)

def guardPrep (ls : HeapLinks.Links) (tags : Nat → List String → GuardTag → Bool)
    (a : List IndexAtom) : GuardPrep :=
  let rm := HeapLinks.repMap (HeapLinks.classes ls)
  let r := HeapLinks.repOf rm
  let reads := bridgeReads ls
  let greads := guardReads ls
  let lm := liftReadMap r reads
  let dm := lowerReadMap r reads
  let lgm := liftReadMap r greads
  let dgm := lowerReadMap r greads
  let rn := reads.length
  let gn := greads.length
  let lt := fun t => liftTermMap r lm rn (lowerTermAllMap r dm rn t)
  let lg := liftGuardMap r lgm gn
  let ld := lowerGuardMap dgm r gn
  let past := if a.any (fun x => x.cond.isNone && match x.fact with | .either _ (.pastSafe _) => true | _ => false)
    then releasePast a else []
  let guarded := if a.any (fun x => match x.fact with | .guarded .. => true | _ => false)
    then (releaseGuarded tags ld a).filter (!a.contains ·) else []
  let aug := a ++ past ++ guarded
  let compPairs := Thunk.mk fun _ => compGuardPairs lg aug
  let defSet := Thunk.mk fun _ => bridgedDefinedSet lt aug
  let known := Thunk.mk fun _ => Linear.Known.build (bridgeFacts lt (linearRaw aug) ++ atIndexBounds lt defSet.get aug) (bridgeFacts lt (rangesRaw aug))
  let boundKnown := Thunk.mk fun _ => Linear.Known.build
    ((bridgeFacts lt (linearRaw aug)).map (renameFact Bound.free))
    ((bridgeFacts lt (rangesRaw aug)).map (renameFact Bound.free))
  let cache := Thunk.mk fun _ => GuardLinearCache.build lt lg known defSet aug
  let rawKnown := Thunk.mk fun _ => knownOf aug
  let unsat := Thunk.mk fun _ => known.get.entails (.le [] (-1)) || pastClash aug
  let eithers := Thunk.mk fun _ => aug.filter fun x => x.cond.isNone && match x.fact with
    | .either _ (.pastSafe _) => false
    | .either _ _ => true
    | _ => false
  { lt, lg, ld, aug, compPairs, known, boundKnown, defSet, cache, rawKnown, unsat, eithers }

/-- Complementary-guard elimination using the precomputed deduplicated pairs
`compGuardPairs lg as`: every value read at the guard's path fails either `t`
or `t.complement`, so if both body sets entail `F`, `F` holds. -/
def complementaryGuardElim
    (pairs : List (Nat × List String × GuardTag × List IndexAtom × List IndexAtom))
    (check : List IndexAtom → IndexFact → Bool) (as : List IndexAtom) (F : IndexFact) : Bool :=
  pairs.any fun (_, _, _, pos, neg) => check (as ++ pos) F && check (as ++ neg) F

theorem complementaryGuardElim_sound {lg : Nat → List String → Nat × List String}
    {check : List IndexAtom → IndexFact → Bool} {ρ : Env} {h : Heap}
    (hlg : ∀ s p, readGuard h (ρ (lg s p).1) (lg s p).2 = readGuard h (ρ s) p)
    (hcheck : ∀ as F, check as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h)
    {as : List IndexAtom} {F : IndexFact}
    (hf : complementaryGuardElim (compGuardPairs lg as) check as F = true) (ha : IndexHolds ε as ρ h) :
    F.HoldsAt ε ρ h := by
  simp only [complementaryGuardElim, List.any_eq_true, Bool.and_eq_true] at hf
  obtain ⟨⟨s, p, t, pos, neg⟩, hmem, hpos, hneg⟩ := hf
  obtain ⟨⟨a, haa, hcond, B0, hfa⟩, rfl, rfl⟩ := compGuardPairs_mem hmem
  have hat := ha a haa fun c hc => by rw [hcond] at hc; cases hc
  rw [hfa] at hat
  obtain ⟨v, hv, -⟩ := hat
  by_cases htv : t.holds v
  · have hnotc : ¬ t.complement.holds v := by
      cases t <;> simp_all [GuardTag.complement, GuardTag.holds]
    have hext : IndexHolds ε (as ++ sameGuardBodies lg as s p t.complement) ρ h := by
      intro b hb hbc
      rcases List.mem_append.mp hb with hb | hb
      · exact ha b hb hbc
      · obtain ⟨v', hv', hor⟩ := sameGuardBodies_mem hlg ha hb
        rw [hv] at hv'; cases hv'
        exact hor.resolve_left hnotc
    exact hcheck _ F hneg hext
  · have hext : IndexHolds ε (as ++ sameGuardBodies lg as s p t) ρ h := by
      intro b hb hbc
      rcases List.mem_append.mp hb with hb | hb
      · exact ha b hb hbc
      · obtain ⟨v', hv', hor⟩ := sameGuardBodies_mem hlg ha hb
        rw [hv] at hv'; cases hv'
        exact hor.resolve_left htv
    exact hcheck _ F hpos hext

/-- Peels leading guards of `F` (assuming their complements via `sameGuardBodies`)
and applies `complementaryGuardElim` to the inner fact when at least one guard was peeled. -/
def peelComplementaryElim (lg : Nat → List String → Nat × List String)
    (check : List IndexAtom → IndexFact → Bool) (as : List IndexAtom) : IndexFact → Bool
  | .guarded s p t B =>
    let same := sameGuardBodies lg as s p t
    if same.isEmpty then false
    else
      let as' := as ++ same
      complementaryGuardElim (compGuardPairs lg as') check as' B ||
        peelComplementaryElim lg check as' B
  | _ => false

theorem peelComplementaryElim_sound {lg : Nat → List String → Nat × List String}
    {check : List IndexAtom → IndexFact → Bool} {ρ : Env} {h : Heap}
    (hlg : ∀ s p, readGuard h (ρ (lg s p).1) (lg s p).2 = readGuard h (ρ s) p)
    (hcheck : ∀ as F, check as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h) :
    ∀ (F : IndexFact) (as : List IndexAtom),
      peelComplementaryElim lg check as F = true → IndexHolds ε as ρ h →
      F.HoldsAt ε ρ h := by
  intro F
  induction F with
  | guarded s p t B ih =>
    intro as hf ha
    simp only [peelComplementaryElim] at hf
    split at hf
    · cases hf
    · rename_i hne
      have hne' : sameGuardBodies lg as s p t ≠ [] := by
        intro hem; rw [hem] at hne; exact hne rfl
      cases hsame : sameGuardBodies lg as s p t with
      | nil => exact absurd hsame hne'
      | cons a0 rest =>
        obtain ⟨v, hv, -⟩ := sameGuardBodies_mem hlg ha (hsame ▸ List.mem_cons_self)
        refine ⟨v, hv, ?_⟩
        by_cases htv : t.holds v
        · exact Or.inl htv
        · refine Or.inr ?_
          have hext : IndexHolds ε (as ++ sameGuardBodies lg as s p t) ρ h := by
            intro b hb hbc
            rcases List.mem_append.mp hb with hb | hb
            · exact ha b hb hbc
            · obtain ⟨v', hv', hor⟩ := sameGuardBodies_mem hlg ha hb
              rw [hv] at hv'; cases hv'
              exact hor.resolve_left htv
          rcases Bool.or_eq_true_iff.mp hf with hcomp | hrec
          · exact complementaryGuardElim_sound hlg hcheck hcomp hext
          · exact ih _ hrec hext
  | _ => intro as hf; simp [peelComplementaryElim] at hf

def guardFollowsWith (gp : GuardPrep) (M : Nat → List Nat) (m : PointClaims.Mapping) (ls : HeapLinks.Links)
    (tags : Nat → List String → GuardTag → Bool) (a : List IndexAtom) (t : IndexAtom)
    (useExtra : Bool := true) : Bool :=
  t.cond.isNone && match t.fact with
  | .guarded .. | .either .. | .linear .. | .atIndex .. | .spineApart .. =>
    match t.fact.mapM (fun y => some (pickSlot M m a y)) with
    | some F =>
      let base0 := baseFollowsIn M ls gp.aug.length gp.rawKnown
      let base := fun as F => base0 as F || atIndexFollowsIn M ls gp.lt gp.lg gp.ld tags gp.aug.length gp.defSet gp.known gp.boundKnown base0 as F
      let check := fun as F =>
        let cache : GuardLinearCache :=
          if as.length == gp.aug.length then gp.cache.get
          else GuardLinearCache.mk
            (Thunk.mk fun _ => extendBridgedKnown gp.lt gp.aug.length gp.defSet gp.known as)
            (Thunk.mk fun _ => bridgedDefinedSetExtend gp.lt gp.defSet.get (as.drop gp.aug.length))
            none none
        guardEntailsIn gp.lt gp.lg gp.ld tags base (some cache) as F
      let eithers :=
        let all := gp.eithers.get
        if all.isEmpty then [] else
        let fs := F.slots
        if fs.isEmpty then all else all.filter fun x => x.fact.slots.any fs.contains
      guardEntailsIn gp.lt gp.lg gp.ld tags base (some gp.cache.get) gp.aug F ||
        (useExtra && eitherMono check gp.aug F) ||
        gp.unsat.get ||
        (!eithers.isEmpty && caseEntailsAux check 8 gp.aug eithers F) ||
        (useExtra && complementaryGuardElim gp.compPairs.get check gp.aug F) ||
        (useExtra && peelComplementaryElim gp.lg check gp.aug F)
    | none => false
  | _ => false

/-- Whether a guarded target atom, unconditional, follows: its fact renamed
into the source's slots (`pickSlot`), entailed by the source's atoms with its
terms and guard paths restated by the source's read links (`lowerTermAll`,
`liftTerm`, `liftGuard`), a fact of any other kind by the source's atoms
(`baseFollows`, `atIndexFollowsIn`). -/
def guardFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (ls : HeapLinks.Links)
    (tags : Nat → List String → GuardTag → Bool) (a : List IndexAtom) (t : IndexAtom)
    (useExtra : Bool := true) : Bool :=
  guardFollowsWith (guardPrep ls tags a) M m ls tags a t useExtra

theorem guardPrep_aug_holds {ls : HeapLinks.Links} {tags : Nat → List String → GuardTag → Bool}
    {a : List IndexAtom} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v)
    (ha : IndexHolds ε a ρ h) : IndexHolds ε (guardPrep ls tags a).aug ρ h := by
  intro b hb hc
  simp only [guardPrep] at hb
  rcases List.mem_append.mp hb with hb | hb
  · rcases List.mem_append.mp hb with hb | hb
    · exact ha b hb hc
    · split at hb
      · exact releasePast_holds ha b hb hc
      · cases hb
  · split at hb
    · exact releaseGuarded_holds (lowerGuardMap_eq hl (HeapLinks.repOf_eq (HeapLinks.classes_one hl)) _) htags ha b
        (List.mem_filter.mp hb).1 hc
    · cases hb

theorem guardFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {ls : HeapLinks.Links}
    {tags : Nat → List String → GuardTag → Bool} {a : List IndexAtom} {t : IndexAtom} {useExtra : Bool} {ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h)
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v)
    (hf : guardFollows M m ls tags a t useExtra = true) (ha : IndexHolds ε a ρ h) :
    t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  simp only [guardFollows, guardFollowsWith, Bool.and_eq_true] at hf
  obtain ⟨-, hf⟩ := hf
  cases htf : t.fact with
  | guarded _ _ _ _ | either _ _ | linear _ | atIndex _ _ _ _ _ | spineApart _ _ _ _ =>
    rw [htf] at hf
    dsimp only at hf
    split at hf
    · rename_i F hF
      have hr := HeapLinks.repOf_eq (HeapLinks.classes_one hl)
      have hlt : ∀ u, termValue ε ρ h ((guardPrep ls tags a).lt u) = termValue ε ρ h u :=
        fun u => (liftTermMap_eq hl hr _ _).trans (lowerTermAllMap_eq hl hr _ _)
      have hlg : ∀ s p, readGuard h (ρ ((guardPrep ls tags a).lg s p).1) ((guardPrep ls tags a).lg s p).2 =
          readGuard h (ρ s) p := liftGuardMap_eq hl hr _
      have hld : ∀ s p, readGuard h (ρ ((guardPrep ls tags a).ld s p).1) ((guardPrep ls tags a).ld s p).2 =
          readGuard h (ρ s) p := lowerGuardMap_eq hl hr _
      have haug := guardPrep_aug_holds hl htags ha
      have hrawK : (guardPrep ls tags a).rawKnown.get.Holds (termValuation ε ρ h) := knownOf_holds haug
      have hDgp : ∀ t, (guardPrep ls tags a).defSet.get.contains t = true → (termValue ε ρ h t).isSome :=
        bridgedDefinedSet_sound hlt haug
      have hKgp : (guardPrep ls tags a).known.get.Holds (termValuation ε ρ h) :=
        Linear.Known.build_holds
          (fun G hG => (List.mem_append.mp hG).elim (bridgeFacts_holds hlt (linearRaw_holds haug) G) (atIndexBounds_holds hlt hDgp haug G))
          (bridgeFacts_holds hlt (rangesRaw_holds haug))
      have hbKgp : ∀ (elemLs : List (Option Nat)) (i : Nat),
          (guardPrep ls tags a).boundKnown.get.Holds (fun x => (boundValue ε ρ h elemLs i x).getD 0) := fun elemLs i =>
        Linear.Known.build_holds
          (fun G hG => by
            obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG
            exact (Linear.Fact.holds_mapVars (renameFact_mapVars Bound.free G0) fun x _ y hy => by
              cases hy; rfl).mpr (bridgeFacts_holds hlt (linearRaw_holds haug) G0 hG0))
          (fun G hG => by
            obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG
            exact (Linear.Fact.holds_mapVars (renameFact_mapVars Bound.free G0) fun x _ y hy => by
              cases hy; rfl).mpr (bridgeFacts_holds hlt (rangesRaw_holds haug) G0 hG0))
      have hbase0 : ∀ as F, baseFollowsIn M ls (guardPrep ls tags a).aug.length (guardPrep ls tags a).rawKnown as F = true →
          IndexHolds ε as ρ h → F.HoldsAt ε ρ h :=
        fun as F h1 ha' => baseFollowsIn_sound hM hl hrawK h1 ha'
      have hbase : ∀ as F, (baseFollowsIn M ls (guardPrep ls tags a).aug.length (guardPrep ls tags a).rawKnown as F ||
          atIndexFollowsIn M ls (guardPrep ls tags a).lt (guardPrep ls tags a).lg (guardPrep ls tags a).ld tags
            (guardPrep ls tags a).aug.length (guardPrep ls tags a).defSet (guardPrep ls tags a).known (guardPrep ls tags a).boundKnown
            (baseFollowsIn M ls (guardPrep ls tags a).aug.length (guardPrep ls tags a).rawKnown) as F) = true →
          IndexHolds ε as ρ h → F.HoldsAt ε ρ h := fun as F hb ha' =>
        (Bool.or_eq_true_iff.mp hb).elim (fun h1 => hbase0 as F h1 ha')
          (fun h2 => atIndexFollowsIn_sound hM hl hlt hlg hld htags hDgp hKgp hbKgp hbase0 h2 ha')
      have hcheck : ∀ as F,
          guardEntailsIn (guardPrep ls tags a).lt (guardPrep ls tags a).lg (guardPrep ls tags a).ld tags
            (fun as F => baseFollowsIn M ls (guardPrep ls tags a).aug.length (guardPrep ls tags a).rawKnown as F ||
              atIndexFollowsIn M ls (guardPrep ls tags a).lt (guardPrep ls tags a).lg (guardPrep ls tags a).ld tags
                (guardPrep ls tags a).aug.length (guardPrep ls tags a).defSet (guardPrep ls tags a).known (guardPrep ls tags a).boundKnown
                (baseFollowsIn M ls (guardPrep ls tags a).aug.length (guardPrep ls tags a).rawKnown) as F)
            (some (if as.length == (guardPrep ls tags a).aug.length then (guardPrep ls tags a).cache.get
              else GuardLinearCache.mk
                (Thunk.mk fun _ => extendBridgedKnown (guardPrep ls tags a).lt (guardPrep ls tags a).aug.length (guardPrep ls tags a).defSet (guardPrep ls tags a).known as)
                (Thunk.mk fun _ => bridgedDefinedSetExtend (guardPrep ls tags a).lt (guardPrep ls tags a).defSet.get (as.drop (guardPrep ls tags a).aug.length))
                none none)) as F = true →
          IndexHolds ε as ρ h → F.HoldsAt ε ρ h := fun as F hF ha' => by
        refine guardEntailsIn_sound hlt hlg hld htags hbase F _ as (fun c hc => ?_) hF ha'
        cases hc
        split
        · exact GuardLinearCache.build_valid hlt hlg hKgp hDgp haug
        · have hdrop : IndexHolds ε (as.drop (guardPrep ls tags a).aug.length) ρ h :=
            fun b hmem hc' => ha' b (List.mem_of_mem_drop hmem) hc'
          exact ⟨extendBridgedKnown_holds hlt hDgp hKgp ha', bridgedDefinedSetExtend_sound hlt hDgp hdrop,
            fun _ h => by simp at h, fun _ h => by simp at h⟩
      have hF' : F.HoldsAt ε ρ h := by
        rcases Bool.or_eq_true_iff.mp hf with hf | hpeel
        · rcases Bool.or_eq_true_iff.mp hf with hf | hcomp
          · rcases Bool.or_eq_true_iff.mp hf with hf | hcase
            · rcases Bool.or_eq_true_iff.mp hf with hf | huns
              · rcases Bool.or_eq_true_iff.mp hf with htop | hmono
                · exact guardEntailsIn_sound hlt hlg hld htags hbase F (some (guardPrep ls tags a).cache.get) (guardPrep ls tags a).aug
                    (fun c hc => by cases hc; exact GuardLinearCache.build_valid hlt hlg hKgp hDgp haug) htop haug
                · exact eitherMono_sound hcheck F (guardPrep ls tags a).aug (Bool.and_eq_true_iff.mp hmono).2 haug
              · rcases Bool.or_eq_true_iff.mp huns with hle | hpc
                · have bad := Linear.Known.entails_sound hKgp hle
                  simp [Linear.Fact.Holds, Linear.Form.eval] at bad
                · exact (pastClash_sound hpc haug).elim
            · exact caseEntailsAux_sound hcheck
                8 (guardPrep ls tags a).aug _ F (fun _ h => by
                  split at h
                  · cases h
                  · split at h
                    · exact (List.mem_filter.mp h).1
                    · exact (List.mem_filter.mp (List.mem_filter.mp h).1).1) (Bool.and_eq_true_iff.mp hcase).2 haug
          · exact complementaryGuardElim_sound hlg hcheck (Bool.and_eq_true_iff.mp hcomp).2 haug
        · exact peelComplementaryElim_sound hlg hcheck F _ (Bool.and_eq_true_iff.mp hpeel).2 haug
      exact (IndexFact.holdsAt_mapM hF fun s _ y hy => by cases hy; exact pickSlot_eq hM s).mp hF'
    · cases hf
  | _ => rw [htf] at hf; cases hf

/-- A guarded target whose guard reads its slot's own value (path `[]`, a
read that always gives the value) follows from an unconditional source atom
its body follows from (`factFollows`). -/
def guardBodyFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (a : List IndexAtom) (t : IndexAtom) : Bool :=
  t.cond.isNone && match t.fact with
  | .guarded _ [] _ B => a.any fun s => s.cond.isNone && factFollows M m s.fact B
  | _ => false

theorem guardBodyFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {a : List IndexAtom}
    {t : IndexAtom} {ρ h} (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x)
    (hf : guardBodyFollows M m a t = true) (ha : IndexHolds ε a ρ h) :
    t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  simp only [guardBodyFollows, Bool.and_eq_true] at hf
  obtain ⟨-, hf⟩ := hf
  split at hf
  · rename_i g tag B hfa
    rw [hfa]
    obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp hf
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
    obtain ⟨hn, hm⟩ := hm
    exact ⟨_, rfl, Or.inr (factFollows_sound hM hm (ha s hs fun c hc => by rw [hn] at hc; cases hc))⟩
  · cases hf

/-- Whether a target `same x y` atom follows directly from alias equality (`M`)
between the mapped slots `m x` and `m y`. -/
def sameFollows (M : Nat → List Nat) (m : PointClaims.Mapping) (t : IndexAtom) : Bool :=
  match t.fact, t.cond with
  | .same x y, none =>
    let x' := PointClaims.slot m x
    let y' := PointClaims.slot m y
    x' == y' || (M x').contains y'
  | _, _ => false

theorem sameFollows_sound {M : Nat → List Nat} {m : PointClaims.Mapping} {t : IndexAtom} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hf : sameFollows M m t = true) :
    t.fact.HoldsAt ε (PointClaims.mapEnv m ρ) h := by
  unfold sameFollows at hf
  split at hf
  · rename_i x y hfact _
    rw [hfact]
    simp only [IndexFact.HoldsAt, PointClaims.mapEnv, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hf ⊢
    rcases hf with h | h
    · rw [h]
    · exact (hM _ _ h).symm
  · cases hf

/-- Whether each target atom follows from a source atom or from the source's
linear facts, with the source's read links `ls` as the bridge (`bridgeOf`),
or, guarded, from the source's guarded atoms (`guardFollows`), `tags` stating
which guard paths read a tag's value, or from an atom its body follows from
(`guardBodyFollows`), or, for a quantified fact, by prefix weakening or
known element guards (`everyEntailed`), or, for slot equality, from alias links
(`sameFollows`). -/
def indicesCheckDirect (tags : Nat → List String → GuardTag → Bool) (M : Nat → List Nat) (ls : HeapLinks.Links)
    (a b : List IndexAtom) (m : PointClaims.Mapping) : Bool :=
  let B := Thunk.mk fun _ => bridgeOf ls a b
  let K := Thunk.mk fun _ => knownOf a
  let G := Thunk.mk fun _ => guardPrep ls tags a
  b.all fun t => a.any (fun s => indexFollows M m s t) ||
    (match t.fact with | .linear .. | .every .. | .bound .. | .int .. => linearFollowsIn K.get M m a B.get t | _ => false) ||
    (t.cond.isNone && match t.fact with | .guarded .. | .either .. | .linear .. | .atIndex .. | .spineApart .. => guardFollowsWith G.get M m ls tags a t | _ => false) ||
    spineFollows M m ls a t || guardBodyFollows M m a t ||
    (match t.fact with | .every .. => everyEntailed K.get M m a t | _ => false) || sameFollows M m t

/-- Whether the goals follow (`indicesCheckDirect`), or their restatement
through required field reads does (`requiredGoals`). -/
def indicesCheckWith (tags : Nat → List String → GuardTag → Bool) (M : Nat → List Nat) (ls : HeapLinks.Links)
    (a b : List IndexAtom) (m : PointClaims.Mapping) : Bool :=
  indicesCheckDirect tags M ls a b m || match requiredGoals ls m b with
    | some b' => indicesCheckDirect tags M ls a b' none
    | none => false

/-- Whether every value in a value set satisfies a guard tag (including the empty set). -/
def onlyTag (V : ValueSets.ValueSet) : GuardTag → Bool
  | .null => V == { nul := true } || V == {}
  | .undef => V == { undef := true } || V == {}
  | .tru => V == { tru := true } || V == {}
  | .fls => V == { fls := true } || V == {}
  | .notNull => !V.nul
  | .notUndef => !V.undef
  | .notTru => !V.tru
  | .notFls => !V.fls

theorem onlyTag_mem {V : ValueSets.ValueSet} {t : GuardTag} {v : Val} (ho : onlyTag V t = true)
    (hv : V.mem v = true) : t.holds v := by
  cases t with
  | null | undef | tru | fls =>
    simp only [onlyTag, Bool.or_eq_true, beq_iff_eq] at ho
    rcases ho with rfl | rfl <;>
      cases v <;> simp_all [ValueSets.ValueSet.mem, ValueSets.Obj.mem, ValueSets.Lit.mem, ValueSets.Lit.none, GuardTag.holds]
  | notNull | notUndef | notTru | notFls =>
    simp only [onlyTag, Bool.not_eq_true'] at ho
    cases v <;> simp_all [ValueSets.ValueSet.mem, GuardTag.holds]

/-- A guard read of one field through a read the object gave (`ReadGave`). -/
theorem readGuard_readGave {fs : List (PropKey × Nat)} {cd : CallCode} {o : Nat} {f : String} {h : Heap} {v : Val}
    (hr : HeapFacts.ReadGave fs (.str f) h v) (p : List String) :
    readGuard h (.objAt fs cd o) (f :: p) = readGuard h v p := by
  unfold HeapFacts.ReadGave at hr
  cases hlk : fs.lookup (.str f) with
  | some l => rw [hlk] at hr; simp only [readGuard, hlk, hr]
  | none => rw [hlk] at hr; simp only [readGuard, hlk, hr.1, hr.2, ite_true]

/-- Precomputed hash-indexed guard-tag lookup table for a `Knowledge` state.
Being a multi-field structure, `GuardTagTable.ofKnowledge k` is evaluated once
at the binding site (never eta-expanded across queries) so repeated tag checks
run in `O(1)`. -/
structure GuardTagTable where
  rep : Std.HashMap Nat Nat
  valByRep : Std.HashMap Nat (List ValueSets.ValueSet)
  cellByRep : Std.HashMap (Nat × String) (List ValueSets.ValueSet)
  tagByRep : Std.HashMap Nat (List GuardTag) := {}
  pathTagByRep : Std.HashMap (Nat × List String) (List GuardTag) := {}

def GuardTagTable.ofKnowledge (k : Knowledge) : GuardTagTable :=
  let rep := HeapLinks.repMap (HeapLinks.classes k.links)
  let valByRep : Std.HashMap Nat (List ValueSets.ValueSet) :=
    k.values.foldl (fun m f =>
      let key := HeapLinks.repOf rep f.slot
      m.insert key (f.contents :: m.getD key [])) {}
  let cellByRep : Std.HashMap (Nat × String) (List ValueSets.ValueSet) :=
    k.cells.foldl (fun m f => match f.field with
      | .str g =>
        let key := (HeapLinks.repOf rep f.slot, g)
        m.insert key (f.contents :: m.getD key [])
      | .sym _ => m) {}
  let tagByRep : Std.HashMap Nat (List GuardTag) :=
    k.indices.foldl (fun m a =>
      if a.cond.isNone then
        (atomGuardTags a.fact).foldl (fun m' p =>
          let key := HeapLinks.repOf rep p.1
          m'.insert key (p.2 :: m'.getD key [])) m
      else m) {}
  let pathTagByRep : Std.HashMap (Nat × List String) (List GuardTag) :=
    k.indices.foldl (fun m a =>
      if a.cond.isNone then
        match atomPathGuardTag a.fact with
        | some (x, p, g) =>
          let key := (HeapLinks.repOf rep x, p)
          m.insert key (g :: m.getD key [])
        | none => m
      else m) {}
  { rep, valByRep, cellByRep, tagByRep, pathTagByRep }

def GuardTagTable.check (gt : GuardTagTable) (s : Nat) (p : List String) (t : GuardTag) : Bool :=
  match p with
  | [] => (gt.valByRep.getD (HeapLinks.repOf gt.rep s) []).any (onlyTag · t) ||
      (gt.tagByRep.getD (HeapLinks.repOf gt.rep s) []).contains t
  | [g] =>
    (gt.cellByRep.getD (HeapLinks.repOf gt.rep s, g) []).any (onlyTag · t) ||
    (t.holdsUndef && (gt.valByRep.getD (HeapLinks.repOf gt.rep s) []).any (·.omitsKey (.str g))) ||
    (gt.pathTagByRep.getD (HeapLinks.repOf gt.rep s, [g]) []).contains t
  | _ => (gt.pathTagByRep.getD (HeapLinks.repOf gt.rep s, p) []).contains t

theorem GuardTagTable.check_sound {k : Knowledge} {ρ : Env} {h : Heap} (hk : Holds k ε ρ h) :
    ∀ s p t, (GuardTagTable.ofKnowledge k).check s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v := by
  intro s p t ht
  have hr : ∀ x, ρ (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x) = ρ x :=
    HeapLinks.repOf_eq (HeapLinks.classes_one hk.2.2.1)
  have hpathTag : ∀ {q : List String},
      ((k.indices.foldl (fun (m : Std.HashMap (Nat × List String) (List GuardTag)) a =>
        if a.cond.isNone then
          match atomPathGuardTag a.fact with
          | some (x, p', g') =>
            let key := (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x, p')
            m.insert key (g' :: m.getD key [])
          | none => m
        else m) {}).getD (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) s, q) []).contains t = true →
      ∃ v, readGuard h (ρ s) q = some v ∧ t.holds v := by
    intro q hpt
    have hstep : ∀ (xs : List IndexAtom) (m : Std.HashMap (Nat × List String) (List GuardTag)),
        (∀ a ∈ xs, a ∈ k.indices) →
        (∀ {rs q' ts tg}, m[(rs, q')]? = some ts → tg ∈ ts →
          ∃ x, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x = rs ∧
            ∃ v, readGuard h (ρ x) q' = some v ∧ tg.holds v) →
        ∀ {rs q' ts tg}, (xs.foldl (fun (m : Std.HashMap (Nat × List String) (List GuardTag)) a =>
          if a.cond.isNone then
            match atomPathGuardTag a.fact with
            | some (x, p', g') =>
              let key := (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x, p')
              m.insert key (g' :: m.getD key [])
            | none => m
          else m) m)[(rs, q')]? = some ts →
          tg ∈ ts → ∃ x, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x = rs ∧
            ∃ v, readGuard h (ρ x) q' = some v ∧ tg.holds v := by
      intro xs
      induction xs with
      | nil => intro m _ hm rs q' ts tg h htg; exact hm h htg
      | cons a0 xs ih =>
        intro m hsub hm
        dsimp only [List.foldl_cons]
        apply ih _ (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
        intro rs q' ts tg h htg
        by_cases hcond : a0.cond.isNone = true
        · simp only [hcond, ite_true] at h
          cases hat : atomPathGuardTag a0.fact with
          | none => rw [hat] at h; exact hm h htg
          | some xpg =>
            obtain ⟨x, p', g'⟩ := xpg
            rw [hat] at h
            dsimp only at h
            rw [Std.HashMap.getElem?_insert] at h
            split at h
            · rename_i heq
              simp only [Option.some.injEq] at h; subst h
              simp only [beq_iff_eq, Prod.mk.injEq] at heq
              obtain ⟨heq, rfl⟩ := heq
              rcases List.mem_cons.mp htg with rfl | htg
              · have hnone : a0.cond = none := Option.isNone_iff_eq_none.mp hcond
                exact ⟨x, heq, atomPathGuardTag_sound
                  (hk.2.2.2.2.2 a0 (hsub a0 (List.mem_cons_self ..)) (fun b hb => by rw [hnone] at hb; cases hb)) hat⟩
              · rw [Std.HashMap.getD_eq_getD_getElem?] at htg
                cases hm0 : m[(HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x, p')]? with
                | none => rw [hm0] at htg; cases htg
                | some ts0 => rw [hm0] at htg; rw [heq] at hm0; exact hm hm0 htg
            · exact hm h htg
        · simp only [hcond, Bool.false_eq_true, ite_false] at h; exact hm h htg
    rw [Std.HashMap.getD_eq_getD_getElem?] at hpt
    cases hm : (k.indices.foldl (fun (m : Std.HashMap (Nat × List String) (List GuardTag)) a =>
        if a.cond.isNone then
          match atomPathGuardTag a.fact with
          | some (x, p', g') =>
            let key := (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x, p')
            m.insert key (g' :: m.getD key [])
          | none => m
        else m) {})[(HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) s, q)]? with
    | none => rw [hm] at hpt; simp at hpt
    | some ts =>
      rw [hm] at hpt
      obtain ⟨x, heq, v, hv, htv⟩ := hstep k.indices {} (fun _ h => h) (by intro rs q' ts tg h; simp at h) hm (List.contains_iff_mem.mp hpt)
      have hxs : ρ x = ρ s := by rw [← hr x, heq, hr]
      rw [hxs] at hv
      exact ⟨v, hv, htv⟩
  have hvalMap : ∀ {rs : Nat} {vs : List ValueSets.ValueSet} {c : ValueSets.ValueSet},
      (k.values.foldl (fun (m : Std.HashMap Nat (List ValueSets.ValueSet)) f =>
        let key := HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot
        m.insert key (f.contents :: m.getD key [])) {})[rs]? = some vs →
      c ∈ vs → ∃ f ∈ k.values, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot = rs ∧ f.contents = c := by
    have hstep : ∀ (xs : List HeapFacts.Fact) (m : Std.HashMap Nat (List ValueSets.ValueSet)),
        (∀ f ∈ xs, f ∈ k.values) →
        (∀ {rs vs c}, m[rs]? = some vs → c ∈ vs →
          ∃ f ∈ k.values, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot = rs ∧ f.contents = c) →
        ∀ {rs vs c}, (xs.foldl (fun (m : Std.HashMap Nat (List ValueSets.ValueSet)) f =>
          let key := HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot
          m.insert key (f.contents :: m.getD key [])) m)[rs]? = some vs →
          c ∈ vs → ∃ f ∈ k.values, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot = rs ∧ f.contents = c := by
      intro xs
      induction xs with
      | nil => intro m _ hm rs vs c h hc; exact hm h hc
      | cons f0 xs ih =>
        intro m hsub hm
        apply ih _ (fun f hf => hsub f (List.mem_cons_of_mem _ hf))
        intro rs vs c h hc
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i heq
          simp only [Option.some.injEq] at h
          subst h
          have heq : HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f0.slot = rs := by simpa using heq
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨f0, hsub f0 (List.mem_cons_self ..), heq, rfl⟩
          · rw [Std.HashMap.getD_eq_getD_getElem?] at hc
            cases hm0 : m[HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f0.slot]? with
            | none => rw [hm0] at hc; cases hc
            | some vs0 =>
              rw [hm0] at hc
              rw [heq] at hm0
              exact hm hm0 hc
        · exact hm h hc
    exact fun {rs vs c} => hstep k.values {} (fun _ h => h) (by intro rs vs c h; simp at h)
  match p, ht with
  | [], ht =>
    unfold GuardTagTable.check GuardTagTable.ofKnowledge at ht
    dsimp only at ht
    rcases Bool.or_eq_true_iff.mp ht with ht | ht
    · rw [Std.HashMap.getD_eq_getD_getElem?] at ht
      cases hm : (k.values.foldl (fun (m : Std.HashMap Nat (List ValueSets.ValueSet)) f =>
          let key := HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot
          m.insert key (f.contents :: m.getD key [])) {})[HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) s]? with
      | none => rw [hm] at ht; simp at ht
      | some vs =>
        rw [hm] at ht
        obtain ⟨c, hc, ho⟩ := List.any_eq_true.mp ht
        obtain ⟨f, hf, heq, rfl⟩ := hvalMap hm hc
        have hv := hk.2.1 f hf
        have hfs : ρ f.slot = ρ s := by rw [← hr f.slot, heq, hr]
        rw [hfs] at hv
        exact ⟨ρ s, rfl, onlyTag_mem ho hv⟩
    · have htagMap : ∀ {rs : Nat} {ts : List GuardTag} {tg : GuardTag},
          (k.indices.foldl (fun (m : Std.HashMap Nat (List GuardTag)) a =>
            if a.cond.isNone then
              (atomGuardTags a.fact).foldl (fun m' p =>
                let key := HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) p.1
                m'.insert key (p.2 :: m'.getD key [])) m
            else m) {})[rs]? = some ts →
          tg ∈ ts → ∃ x, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x = rs ∧ tg.holds (ρ x) := by
        have hinner : ∀ (ps : List (Nat × GuardTag)) (m : Std.HashMap Nat (List GuardTag)),
            (∀ p ∈ ps, p.2.holds (ρ p.1)) →
            (∀ {rs ts tg}, m[rs]? = some ts → tg ∈ ts →
              ∃ x, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x = rs ∧ tg.holds (ρ x)) →
            ∀ {rs ts tg}, (ps.foldl (fun (m' : Std.HashMap Nat (List GuardTag)) p =>
              let key := HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) p.1
              m'.insert key (p.2 :: m'.getD key [])) m)[rs]? = some ts →
              tg ∈ ts → ∃ x, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x = rs ∧ tg.holds (ρ x) := by
          intro ps
          induction ps with
          | nil => intro m _ hm rs ts tg h htg; exact hm h htg
          | cons p0 ps ih =>
            intro m hp hm
            apply ih _ (fun p hpm => hp p (List.mem_cons_of_mem _ hpm))
            intro rs ts tg h htg
            rw [Std.HashMap.getElem?_insert] at h
            split at h
            · rename_i heq
              simp only [Option.some.injEq] at h; subst h
              have heq : HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) p0.1 = rs := by simpa using heq
              rcases List.mem_cons.mp htg with rfl | htg
              · exact ⟨p0.1, heq, hp p0 (List.mem_cons_self ..)⟩
              · rw [Std.HashMap.getD_eq_getD_getElem?] at htg
                cases hm0 : m[HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) p0.1]? with
                | none => rw [hm0] at htg; cases htg
                | some ts0 => rw [hm0] at htg; rw [heq] at hm0; exact hm hm0 htg
            · exact hm h htg
        have houter : ∀ (xs : List IndexAtom) (m : Std.HashMap Nat (List GuardTag)),
            (∀ a ∈ xs, a ∈ k.indices) →
            (∀ {rs ts tg}, m[rs]? = some ts → tg ∈ ts →
              ∃ x, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x = rs ∧ tg.holds (ρ x)) →
            ∀ {rs ts tg}, (xs.foldl (fun (m : Std.HashMap Nat (List GuardTag)) a =>
              if a.cond.isNone then
                (atomGuardTags a.fact).foldl (fun m' p =>
                  let key := HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) p.1
                  m'.insert key (p.2 :: m'.getD key [])) m
              else m) m)[rs]? = some ts →
              tg ∈ ts → ∃ x, HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) x = rs ∧ tg.holds (ρ x) := by
          intro xs
          induction xs with
          | nil => intro m _ hm rs ts tg h htg; exact hm h htg
          | cons a0 xs ih =>
            intro m hsub hm
            dsimp only [List.foldl_cons]
            apply ih _ (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
            by_cases hcond : a0.cond.isNone = true
            · simp only [hcond, ite_true]
              have hnone : a0.cond = none := Option.isNone_iff_eq_none.mp hcond
              exact hinner _ m (fun p hp => atomGuardTags_sound
                (hk.2.2.2.2.2 a0 (hsub a0 (List.mem_cons_self ..)) (fun b hb => by rw [hnone] at hb; cases hb)) hp) hm
            · simp only [hcond]; exact hm
        exact fun {rs ts tg} => houter k.indices {} (fun _ h => h) (by intro rs ts tg h; simp at h)
      rw [Std.HashMap.getD_eq_getD_getElem?] at ht
      cases hm : (k.indices.foldl (fun (m : Std.HashMap Nat (List GuardTag)) a =>
          if a.cond.isNone then
            (atomGuardTags a.fact).foldl (fun m' p =>
              let key := HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) p.1
              m'.insert key (p.2 :: m'.getD key [])) m
          else m) {})[HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) s]? with
      | none => rw [hm] at ht; simp at ht
      | some ts =>
        rw [hm] at ht
        obtain ⟨x, heq, htx⟩ := htagMap hm (List.contains_iff_mem.mp ht)
        have hxs : ρ x = ρ s := by rw [← hr x, heq, hr]
        rw [hxs] at htx
        exact ⟨ρ s, rfl, htx⟩
  | [g], ht =>
    unfold GuardTagTable.check GuardTagTable.ofKnowledge at ht
    dsimp only at ht
    rcases Bool.or_eq_true_iff.mp ht with ht | hpt
    · rcases Bool.or_eq_true_iff.mp ht with ht | ht
      · have hcellMap : ∀ {rs : Nat} {g' : String} {vs : List ValueSets.ValueSet} {c : ValueSets.ValueSet},
            (k.cells.foldl (fun (m : Std.HashMap (Nat × String) (List ValueSets.ValueSet)) f => match f.field with
              | .str g0 =>
                let key := (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot, g0)
                m.insert key (f.contents :: m.getD key [])
              | .sym _ => m) {})[(rs, g')]? = some vs →
            c ∈ vs → ∃ f ∈ k.cells, f.field = .str g' ∧ HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot = rs ∧ f.contents = c := by
          have hstep : ∀ (xs : List HeapFacts.Fact) (m : Std.HashMap (Nat × String) (List ValueSets.ValueSet)),
              (∀ f ∈ xs, f ∈ k.cells) →
              (∀ {rs g' vs c}, m[(rs, g')]? = some vs → c ∈ vs →
                ∃ f ∈ k.cells, f.field = .str g' ∧ HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot = rs ∧ f.contents = c) →
              ∀ {rs g' vs c}, (xs.foldl (fun (m : Std.HashMap (Nat × String) (List ValueSets.ValueSet)) f => match f.field with
                | .str g0 =>
                  let key := (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot, g0)
                  m.insert key (f.contents :: m.getD key [])
                | .sym _ => m) m)[(rs, g')]? = some vs →
                c ∈ vs → ∃ f ∈ k.cells, f.field = .str g' ∧ HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot = rs ∧ f.contents = c := by
            intro xs
            induction xs with
            | nil => intro m _ hm rs g' vs c h hc; exact hm h hc
            | cons f0 xs ih =>
              intro m hsub hm
              apply ih _ (fun f hf => hsub f (List.mem_cons_of_mem _ hf))
              cases hfld : f0.field with
              | sym _ =>
                intro rs g' vs c h hc
                dsimp only at h; rw [hfld] at h
                exact hm h hc
              | str g0 =>
                intro rs g' vs c h hc
                dsimp only at h; rw [hfld] at h; dsimp only at h
                rw [Std.HashMap.getElem?_insert] at h
                split at h
                · rename_i heq
                  simp only [Option.some.injEq] at h
                  subst h
                  simp only [beq_iff_eq, Prod.mk.injEq] at heq
                  obtain ⟨heq, rfl⟩ := heq
                  rcases List.mem_cons.mp hc with rfl | hc
                  · exact ⟨f0, hsub f0 (List.mem_cons_self ..), hfld, heq, rfl⟩
                  · rw [Std.HashMap.getD_eq_getD_getElem?] at hc
                    cases hm0 : m[(HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f0.slot, g0)]? with
                    | none => rw [hm0] at hc; cases hc
                    | some vs0 =>
                      rw [hm0] at hc
                      rw [heq] at hm0
                      exact hm hm0 hc
                · exact hm h hc
          exact fun {rs g' vs c} => hstep k.cells {} (fun _ h => h) (by intro rs g' vs c h; simp at h)
        rw [Std.HashMap.getD_eq_getD_getElem?] at ht
        cases hm : (k.cells.foldl (fun (m : Std.HashMap (Nat × String) (List ValueSets.ValueSet)) f => match f.field with
            | .str g0 =>
              let key := (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot, g0)
              m.insert key (f.contents :: m.getD key [])
            | .sym _ => m) {})[(HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) s, g)]? with
        | none => rw [hm] at ht; simp at ht
        | some vs =>
          rw [hm] at ht
          obtain ⟨c, hc, ho⟩ := List.any_eq_true.mp ht
          obtain ⟨f, hf, hfld, heq, rfl⟩ := hcellMap hm hc
          obtain ⟨flds, cd, oid, v, he, hrg, hv⟩ := hk.1 f hf
          have hfs : ρ f.slot = ρ s := by rw [← hr f.slot, heq, hr]
          rw [hfs] at he
          rw [hfld] at hrg
          exact ⟨v, by rw [he, readGuard_readGave hrg []]; rfl, onlyTag_mem ho hv⟩
      · obtain ⟨htu, ht⟩ := Bool.and_eq_true_iff.mp ht
        rw [Std.HashMap.getD_eq_getD_getElem?] at ht
        cases hm : (k.values.foldl (fun (m : Std.HashMap Nat (List ValueSets.ValueSet)) f =>
            let key := HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot
            m.insert key (f.contents :: m.getD key [])) {})[HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) s]? with
        | none => rw [hm] at ht; simp at ht
        | some vs =>
          rw [hm] at ht
          obtain ⟨c, hc, ho⟩ := List.any_eq_true.mp ht
          obtain ⟨f, hf, heq, rfl⟩ := hvalMap hm hc
          have hv := hk.2.1 f hf
          have hfs : ρ f.slot = ρ s := by rw [← hr f.slot, heq, hr]
          rw [hfs] at hv
          obtain ⟨fs, cd, oid, he, hlk, hproto⟩ := ValueSets.ValueSet.omitsKey_sound ho hv
          exact ⟨.undef, by simp [readGuard, he, hlk, hproto], GuardTag.holds_undef htu⟩
    · exact hpathTag hpt
  | _ :: _ :: _, ht =>
    unfold GuardTagTable.check GuardTagTable.ofKnowledge at ht
    exact hpathTag ht

/-- Which guard paths a knowledge states satisfy a guard tag: lightweight
single-shot check (for repeated checks on one `Knowledge`, precompute
`GuardTagTable.ofKnowledge`). -/
def guardTags (k : Knowledge) (s : Nat) (p : List String) (t : GuardTag) : Bool :=
  let r := HeapLinks.rep (HeapLinks.classes k.links)
  let rs := r s
  match p with
  | [] =>
    (k.values.any fun f => onlyTag f.contents t && r f.slot == rs) ||
    (k.indices.any fun a => a.cond.isNone && (atomGuardTags a.fact).any fun (x, g) => g == t && r x == rs)
  | [g] =>
    (k.cells.any fun f => f.field == .str g && onlyTag f.contents t && r f.slot == rs) ||
    (t.holdsUndef && k.values.any fun f => f.contents.omitsKey (.str g) && r f.slot == rs) ||
    (k.indices.any fun a => a.cond.isNone && match atomPathGuardTag a.fact with
      | some (x, q, g') => q == [g] && g' == t && r x == rs
      | none => false)
  | _ =>
    k.indices.any fun a => a.cond.isNone && match atomPathGuardTag a.fact with
      | some (x, q, g') => q == p && g' == t && r x == rs
      | none => false

theorem guardTags_sound {k : Knowledge} {ρ : Env} {h : Heap} (hk : Holds k ε ρ h) :
    ∀ s p t, guardTags k s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v := by
  intro s p t ht
  have hr : ∀ x, ρ (HeapLinks.rep (HeapLinks.classes k.links) x) = ρ x :=
    HeapLinks.rep_eq (HeapLinks.classes_one hk.2.2.1)
  have hpath : ∀ {q : List String},
      (k.indices.any fun a => a.cond.isNone && match atomPathGuardTag a.fact with
        | some (x, q', g') => q' == q && g' == t && HeapLinks.rep (HeapLinks.classes k.links) x == HeapLinks.rep (HeapLinks.classes k.links) s
        | none => false) = true →
      ∃ v, readGuard h (ρ s) q = some v ∧ t.holds v := by
    intro q hp
    obtain ⟨a, ha, hm⟩ := List.any_eq_true.mp hp
    obtain ⟨hcond, hm⟩ := Bool.and_eq_true_iff.mp hm
    cases hat : atomPathGuardTag a.fact with
    | none => rw [hat] at hm; cases hm
    | some xpg =>
      obtain ⟨x, q', g'⟩ := xpg
      rw [hat] at hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨⟨rfl, rfl⟩, heq⟩ := hm
      have hnone : a.cond = none := Option.isNone_iff_eq_none.mp hcond
      obtain ⟨v, hv, htv⟩ := atomPathGuardTag_sound (hk.2.2.2.2.2 a ha fun b hb => by rw [hnone] at hb; cases hb) hat
      have hxs : ρ x = ρ s := by rw [← hr x, heq, hr]
      rw [hxs] at hv
      exact ⟨v, hv, htv⟩
  match p, ht with
  | [], ht =>
    simp only [guardTags, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨f, hf, ho, heq⟩ | ⟨a, ha, hcond, ⟨x, g⟩, hmem, rfl, heq⟩
    · have hv := hk.2.1 f hf
      have hfs : ρ f.slot = ρ s := by rw [← hr f.slot, heq, hr]
      rw [hfs] at hv
      exact ⟨ρ s, rfl, onlyTag_mem ho hv⟩
    · have hnone : a.cond = none := Option.isNone_iff_eq_none.mp hcond
      have htx := atomGuardTags_sound (hk.2.2.2.2.2 a ha fun b hb => by rw [hnone] at hb; cases hb) hmem
      have hxs : ρ x = ρ s := by rw [← hr x, heq, hr]
      rw [hxs] at htx
      exact ⟨ρ s, rfl, htx⟩
  | [g], ht =>
    unfold guardTags at ht
    dsimp only at ht
    rcases Bool.or_eq_true_iff.mp ht with ht | hpt
    · simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨f, hf, ⟨hg, ho⟩, heq⟩ | ⟨htu, f, hf, ho, heq⟩
      · obtain ⟨flds, cd, oid, v, he, hrg, hv⟩ := hk.1 f hf
        have hfs : ρ f.slot = ρ s := by rw [← hr f.slot, heq, hr]
        rw [hfs] at he
        rw [hg] at hrg
        exact ⟨v, by rw [he, readGuard_readGave hrg []]; rfl, onlyTag_mem ho hv⟩
      · have hv := hk.2.1 f hf
        have hfs : ρ f.slot = ρ s := by rw [← hr f.slot, heq, hr]
        rw [hfs] at hv
        obtain ⟨fs, cd, oid, he, hlk, hproto⟩ := ValueSets.ValueSet.omitsKey_sound ho hv
        exact ⟨.undef, by simp [readGuard, he, hlk, hproto], GuardTag.holds_undef htu⟩
    · exact hpath hpt
  | _ :: _ :: _, ht =>
    unfold guardTags at ht
    exact hpath ht

/-- Discharges guarded index atoms in `k` whose guard's complement holds under
`GuardTagTable.ofKnowledge k`. -/
def dischargeGuards (k : Knowledge) : Knowledge :=
  if !k.indices.any (fun a => match a.fact with | .guarded .. => true | _ => false) then k
  else
    let gt := GuardTagTable.ofKnowledge k
    let r := HeapLinks.repOf gt.rep
    let greads := guardReads k.links
    let dgm := lowerReadMap r greads
    let ld := lowerGuardMap dgm r greads.length
    let released := releaseGuarded gt.check ld k.indices
    let idxSet : Std.HashSet IndexAtom := Std.HashSet.ofList k.indices
    { k with indices := k.indices ++ released.filter (!idxSet.contains ·) }

theorem dischargeGuards_holds {k : Knowledge} {ρ : Env} {h : Heap} (hk : Holds k ε ρ h) :
    Holds (dischargeGuards k) ε ρ h := by
  unfold dischargeGuards
  split
  · exact hk
  · refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha hc => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hk.2.2.2.2.2 a ha hc
    · exact releaseGuarded_holds (lowerGuardMap_eq hk.2.2.1 (HeapLinks.repOf_eq (HeapLinks.classes_one hk.2.2.1)) _)
        (GuardTagTable.check_sound hk) hk.2.2.2.2.2 a (List.mem_filter.mp ha).1 hc

/-- A fact restated through a read of field `f` of slot `c` into slot `v`:
each guard's path and each term rooted at `c` starting with `f`, rooted at
`v` with the rest. A candidate a check decides (`guardedMeet`). -/
def IndexFact.lowerRead (c : Nat) (f : String) (v : Nat) : IndexFact → IndexFact
  | .linear F => .linear ((F.mapVars fun t => some (match t.path with
      | g :: q => if t.slot == c && g == f && !t.atEntry then (HeapKnowledge.Term.now t.kind v q) else t
      | [] => t)).getD F)
  | .guarded s p t B => match p with
    | g :: q => if s == c && g == f then .guarded v q t (B.lowerRead c f v) else .guarded s p t (B.lowerRead c f v)
    | [] => .guarded s p t (B.lowerRead c f v)
  | F => F

/-- The guarded atoms, each also restated through each read link of its
guard's first field (`IndexFact.lowerRead`). -/
def lowerGuards (ls : HeapLinks.Links) (as : List IndexAtom) : List IndexAtom :=
  let greads := guardReads ls
  as.flatMap fun a => match a.fact with
    | .guarded s (f :: _) _ _ => a :: greads.filterMap fun (c, g, v) =>
        if c == s && g == f then some { a with fact := a.fact.lowerRead c f v } else none
    | .guarded .. => [a]
    | _ => []

/-- `indicesCheckWith` with no guard path known to read a tag. -/
def indicesCheckBy (M : Nat → List Nat) (ls : HeapLinks.Links) (a b : List IndexAtom) (m : PointClaims.Mapping) : Bool :=
  indicesCheckWith (fun _ _ _ => false) M ls a b m

theorem indicesCheckDirect_sound {tags : Nat → List String → GuardTag → Bool} {M : Nat → List Nat}
    {ls : HeapLinks.Links} {a b : List IndexAtom} {m ρ h}
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v)
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h) (hc : indicesCheckDirect tags M ls a b m = true)
    (ha : IndexHolds ε a ρ h) :
    IndexHolds ε b (PointClaims.mapEnv m ρ) h := by
  intro t ht hcond
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc t ht) with hc' | hsm
  case inr => exact sameFollows_sound hM hsm
  rcases Bool.or_eq_true_iff.mp hc' with hc' | hev
  case inr =>
    cases htf : t.fact <;> rw [htf] at hev <;> simp at hev
    rw [← htf]; exact everyEntailed_sound hM (knownOf_holds ha) ha hcond hev
  rcases Bool.or_eq_true_iff.mp hc' with hc' | hgb
  case inr => exact guardBodyFollows_sound hM hgb ha
  rcases Bool.or_eq_true_iff.mp hc' with hc' | hst
  case inr => exact spineFollows_sound hM hl hst ha
  rcases Bool.or_eq_true_iff.mp hc' with hc' | hg
  case inr =>
    obtain ⟨-, hg⟩ := Bool.and_eq_true_iff.mp hg
    cases htf : t.fact <;> rw [htf] at hg <;> simp at hg
    all_goals rw [← htf]; exact guardFollows_sound hM hl htags hg ha
  rcases Bool.or_eq_true_iff.mp hc' with hc' | hlin
  case inr =>
    cases htf : t.fact <;> rw [htf] at hlin <;> simp at hlin
    all_goals rw [← htf]; exact linearFollowsIn_sound (knownOf_holds ha) hM (fun c hc => bridgeOf_eq hl hc) hlin ha hcond
  obtain ⟨s, hs, hf⟩ := List.any_eq_true.mp hc'
  simp only [indexFollows, Bool.and_eq_true] at hf
  obtain ⟨hfact, hcd⟩ := hf
  exact factFollows_sound hM hfact (ha s hs (condFollows_cond hM hcd hcond))

theorem indicesCheckWith_sound {tags : Nat → List String → GuardTag → Bool} {M : Nat → List Nat}
    {ls : HeapLinks.Links} {a b : List IndexAtom} {m ρ h}
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v)
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h) (hc : indicesCheckWith tags M ls a b m = true)
    (ha : IndexHolds ε a ρ h) :
    IndexHolds ε b (PointClaims.mapEnv m ρ) h := by
  unfold indicesCheckWith at hc
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · exact indicesCheckDirect_sound htags hM hl hc ha
  · split at hc
    · rename_i b' hb
      exact requiredGoals_holds hl hb (indicesCheckDirect_sound htags hM hl hc ha)
    · cases hc

def IndexFact.ctorTag : IndexFact → Nat
  | .index _ => 0
  | .length _ _ => 1
  | .bound _ _ _ => 2
  | .int _ => 3
  | .pastSafe _ => 4
  | .linear _ => 5
  | .element _ _ _ => 6
  | .fieldRead _ _ _ => 7
  | .every _ _ _ _ _ => 8
  | .atIndex _ _ _ _ _ => 9
  | .apart _ _ _ _ => 10
  | .spineApart _ _ _ _ => 11
  | .elemSpineApart _ _ _ _ => 12
  | .same _ _ => 13
  | .guarded _ _ _ _ => 14
  | .either _ _ => 15
  | .bufferApart _ _ _ _ => 16

def bucketBy {α β : Type} [BEq β] [Hashable β] (key : α → β) (xs : List α) : Std.HashMap β (List α) :=
  xs.foldl (fun m x => let k := key x; m.insert k (x :: m.getD k [])) {}

private theorem bucketBy_mem {α β : Type} [BEq β] [LawfulBEq β] [Hashable β]
    {key : α → β} {xs : List α} {k : β} {x : α} (hx : x ∈ (bucketBy key xs).getD k []) : x ∈ xs := by
  have hstep : ∀ (ys : List α) (m : Std.HashMap β (List α)),
      (∀ y ∈ ys, y ∈ xs) →
      (∀ {k' x'}, x' ∈ m.getD k' [] → x' ∈ xs) →
      ∀ {k' x'}, x' ∈ (ys.foldl (fun m y => let ky := key y; m.insert ky (y :: m.getD ky [])) m).getD k' [] →
      x' ∈ xs := by
    intro ys
    induction ys with
    | nil => intro m _ hm k' x' hx'; exact hm hx'
    | cons y ys ih =>
      intro m hsub hm
      apply ih _ (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
      intro k' x' hx'
      rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert] at hx'
      split at hx'
      · simp only [Option.getD_some] at hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact hsub _ (List.mem_cons_self ..)
        · exact hm hx'
      · rw [← Std.HashMap.getD_eq_getD_getElem?] at hx'
        exact hm hx'
  exact hstep xs {} (fun _ h => h) (by intro k' x' h; simp [Std.HashMap.getD_eq_getD_getElem?] at h) hx

def directGuard (tags : Nat → List String → GuardTag → Bool) (pickS : Nat → Nat)
    (aSet : Std.HashSet IndexAtom) : IndexFact → Bool
  | .guarded s p tag B =>
    tags (pickS s) p tag || (p.isEmpty && (aSet.contains { fact := B } || directGuard tags pickS aSet B))
  | _ => false

private theorem directGuard_sound {tags : Nat → List String → GuardTag → Bool} {pickS : Nat → Nat}
    {a : List IndexAtom} {ρ : Env} {h : Heap}
    (htags : ∀ s p t, tags s p t = true → ∃ v, readGuard h (ρ s) p = some v ∧ t.holds v)
    (hpick : ∀ s, ρ (pickS s) = ρ s) (ha : IndexHolds ε a ρ h) :
    ∀ {F : IndexFact}, directGuard tags pickS (Std.HashSet.ofList a) F = true → F.HoldsAt ε ρ h
  | .guarded s p tag B, hdg => by
    unfold directGuard at hdg
    rcases Bool.or_eq_true_iff.mp hdg with htg | hrest
    · obtain ⟨v, hrg, htv⟩ := htags _ _ _ htg
      rw [hpick s] at hrg
      exact ⟨v, hrg, Or.inl htv⟩
    · obtain ⟨hp, hb⟩ := Bool.and_eq_true_iff.mp hrest
      rw [List.isEmpty_iff.mp hp]
      rcases Bool.or_eq_true_iff.mp hb with hmem | hrec
      · have hB := ha { fact := B } (List.contains_iff_mem.mp ((Std.HashSet.mem_ofList).mp (Std.HashSet.contains_iff_mem.mp hmem))) (fun _ h => by cases h)
        exact ⟨ρ s, rfl, Or.inr hB⟩
      · exact ⟨ρ s, rfl, Or.inr (directGuard_sound htags hpick ha hrec)⟩
  | .index _, h => by cases h
  | .length _ _, h => by cases h
  | .bound _ _ _, h => by cases h
  | .int _, h => by cases h
  | .pastSafe _, h => by cases h
  | .linear _, h => by cases h
  | .element _ _ _, h => by cases h
  | .fieldRead _ _ _, h => by cases h
  | .every _ _ _ _ _, h => by cases h
  | .atIndex _ _ _ _ _, h => by cases h
  | .apart _ _ _ _, h => by cases h
  | .spineApart _ _ _ _, h => by cases h
  | .elemSpineApart _ _ _ _, h => by cases h
  | .bufferApart _ _ _ _, h => by cases h
  | .same _ _, h => by cases h
  | .either _ _, h => by cases h

def guardBodyFact (M : Nat → List Nat) (aUncondByTag : Thunk (Std.HashMap Nat (List IndexAtom))) : IndexFact → Bool
  | .guarded _ [] _ B =>
    (aUncondByTag.get.getD B.ctorTag []).any (fun s => factFollows M none s.fact B) ||
    guardBodyFact M aUncondByTag B
  | _ => false

private theorem guardBodyFact_sound {M : Nat → List Nat} {a : List IndexAtom} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (ha : IndexHolds ε a ρ h) :
    ∀ {F : IndexFact}, guardBodyFact M (Thunk.mk fun _ => bucketBy (fun s => s.fact.ctorTag) (a.filter fun s => s.cond.isNone)) F = true →
      F.HoldsAt ε ρ h
  | .guarded _ [] _ B, hgb => by
    unfold guardBodyFact at hgb
    rcases Bool.or_eq_true_iff.mp hgb with hany | hrec
    · obtain ⟨s, hs, hf⟩ := List.any_eq_true.mp hany
      have hs' := List.mem_filter.mp (bucketBy_mem hs)
      have hnone : s.cond = none := Option.isNone_iff_eq_none.mp hs'.2
      exact ⟨_, rfl, Or.inr (factFollows_sound (m := none) hM hf (ha s hs'.1 fun c hc => by rw [hnone] at hc; cases hc))⟩
    · exact ⟨_, rfl, Or.inr (guardBodyFact_sound hM ha hrec)⟩
  | .guarded _ (_ :: _) _ _, h => by cases h
  | .index _, h => by cases h
  | .length _ _, h => by cases h
  | .bound _ _ _, h => by cases h
  | .int _, h => by cases h
  | .pastSafe _, h => by cases h
  | .linear _, h => by cases h
  | .element _ _ _, h => by cases h
  | .fieldRead _ _ _, h => by cases h
  | .every _ _ _ _ _, h => by cases h
  | .atIndex _ _ _ _ _, h => by cases h
  | .apart _ _ _ _, h => by cases h
  | .spineApart _ _ _ _, h => by cases h
  | .elemSpineApart _ _ _ _, h => by cases h
  | .bufferApart _ _ _ _, h => by cases h
  | .same _ _, h => by cases h
  | .either _ _, h => by cases h

def baseFollowsFast (M : Nat → List Nat) (ls : HeapLinks.Links) (baseLen : Nat)
    (baseByTag : Thunk (Std.HashMap Nat (List IndexAtom)))
    (baseK : Thunk (Linear.Known Term)) (as : List IndexAtom) (F : IndexFact) : Bool :=
  (baseByTag.get.getD F.ctorTag []).any (fun s => factFollows M none s.fact F) ||
  (as.length > baseLen && (as.drop baseLen).any (fun s => s.cond.isNone && factFollows M none s.fact F)) ||
  spineFollows M none ls as { fact := F } ||
  fieldReadFollows M ls F ||
  match F with
  | .every .. =>
    let K := (as.drop baseLen).foldl (fun acc a =>
      if a.cond.isNone then (factLinear a.fact).foldl Linear.Known.add acc else acc) baseK.get
    everyEntailed K M none as { fact := F }
  | _ => false

private theorem baseFollowsFast_sound {M : Nat → List Nat} {ls : HeapLinks.Links} {baseLen : Nat}
    {baseByTag : Thunk (Std.HashMap Nat (List IndexAtom))} {baseK : Thunk (Linear.Known Term)}
    {as : List IndexAtom} {F : IndexFact} {ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h)
    (hTag : ∀ k s, s ∈ baseByTag.get.getD k [] → s.fact.HoldsAt ε ρ h)
    (hK : baseK.get.Holds (termValuation ε ρ h))
    (hf : baseFollowsFast M ls baseLen baseByTag baseK as F = true) (ha : IndexHolds ε as ρ h) : F.HoldsAt ε ρ h := by
  rcases Bool.or_eq_true_iff.mp hf with hf | hev
  · rcases Bool.or_eq_true_iff.mp hf with hf | hf
    · rcases Bool.or_eq_true_iff.mp hf with hf | hf
      · rcases Bool.or_eq_true_iff.mp hf with hf | hf
        · obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp hf
          exact factFollows_sound (m := none) hM hm (hTag _ s hs)
        · obtain ⟨_, hf⟩ := Bool.and_eq_true_iff.mp hf
          obtain ⟨s, hs, hm⟩ := List.any_eq_true.mp hf
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hm
          exact factFollows_sound (m := none) hM hm.2 (ha s (List.mem_of_mem_drop hs) fun b hb => by rw [hm.1] at hb; cases hb)
      · exact spineFollows_sound (m := none) hM hl hf ha
    · exact fieldReadFollows_sound hM hl hf
  · cases F with
    | every _ _ _ _ _ =>
      have hK' : ((as.drop baseLen).foldl (fun acc a =>
          if a.cond.isNone then (factLinear a.fact).foldl Linear.Known.add acc else acc) baseK.get).Holds
          (termValuation ε ρ h) := by
        have step : ∀ (xs : List IndexAtom) (acc : Linear.Known Term),
            (∀ a ∈ xs, a ∈ as) → acc.Holds (termValuation ε ρ h) →
            (xs.foldl (fun acc a =>
              if a.cond.isNone then (factLinear a.fact).foldl Linear.Known.add acc else acc) acc).Holds
              (termValuation ε ρ h) := by
          intro xs
          induction xs with
          | nil => intro acc _ hacc; exact hacc
          | cons a xs ih =>
            intro acc hsub hacc
            refine ih _ (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_
            dsimp only
            split
            · rename_i hnone
              have hF := ha a (hsub a List.mem_cons_self) fun b hb => by
                rw [Option.isNone_iff_eq_none.mp hnone] at hb; cases hb
              intro G hG
              rcases Linear.Known.mem_foldl_add hG with hG | hG
              · exact hacc G hG
              · exact factLinear_holds hF G hG
            · exact hacc
        exact step (as.drop baseLen) baseK.get (fun _ hx => List.mem_of_mem_drop hx) hK
      exact everyEntailed_sound (m := none) hM hK' ha (fun _ hc => by cases hc) hev
    | _ => cases hev

/-- Filter candidate atoms to those entailed by `k`, hoisting per-knowledge
precomputations (alias classes, read bridges, guarded linear context) across
all candidates. -/
def indicesFilter (k : Knowledge) (cs : List IndexAtom) (useCases : Bool := true) : List IndexAtom :=
  if cs.isEmpty then [] else
  let a := k.indices
  let aSet : Std.HashSet IndexAtom := Std.HashSet.ofList a
  let intSet : Std.HashSet Nat := a.foldl (fun acc x =>
    if x.cond.isNone then
      match x.fact with
      | .int s | .length _ s => acc.insert s
      | .linear F => F.vars.foldl (fun acc v => match v with | .value s => acc.insert s | _ => acc) acc
      | _ => acc
    else acc) {}
  let aByTag := Thunk.mk fun _ => bucketBy (fun s => s.fact.ctorTag) a
  let aGuardedByKey := Thunk.mk fun _ => bucketBy
    (fun s => match s.fact with | .guarded _ p tag _ => (p, tag) | _ => ([], .tru))
    (a.filter fun s => match s.fact with | .guarded .. => true | _ => false)
  let aUncondByTag := Thunk.mk fun _ => bucketBy (fun s => s.fact.ctorTag) (a.filter fun s => s.cond.isNone)
  let ls := k.links
  let am := HeapLinks.aliasesMap ls
  let M := HeapLinks.aliasesOf am
  let pickS := fun (y : Nat) => pick M (fun x => intSet.contains x) y
  let gt := GuardTagTable.ofKnowledge k
  let tags := gt.check
  let K := Thunk.mk fun _ => knownOf a
  let B := Thunk.mk fun _ => bridgeOf ls a cs
  let r := HeapLinks.repOf gt.rep
  let reads := bridgeReads ls
  let greads := guardReads ls
  let lm := liftReadMap r reads
  let lgm := liftReadMap r greads
  let dgm := lowerReadMap r greads
  let lt := liftTermMap r lm reads.length
  let lg := liftGuardMap r lgm greads.length
  let ld := lowerGuardMap dgm r greads.length
  let a' := a ++ releasePast a
  let a'UncondByTag := if a'.length == a.length then aUncondByTag
    else Thunk.mk fun _ => bucketBy (fun s => s.fact.ctorTag) (a'.filter fun s => s.cond.isNone)
  let rawK := if a'.length == a.length then K else Thunk.mk fun _ => knownOf a'
  let K' := Thunk.mk fun _ => Linear.Known.build (bridgeFacts lt (linearRaw a')) (bridgeFacts lt (rangesRaw a'))
  let defSet := Thunk.mk fun _ => bridgedDefinedSet lt a'
  let topCache := Thunk.mk fun _ => GuardLinearCache.build lt lg K' defSet a'
  let unsat := Thunk.mk fun _ => K'.get.entails (.le [] (-1)) || pastClash a'
  let eithersAll := Thunk.mk fun _ => a'.filter fun x => x.cond.isNone && match x.fact with
    | .either _ (.pastSafe _) => false
    | .either _ _ => true
    | _ => false
  let bK' := Thunk.mk fun _ => Linear.Known.build
    ((bridgeFacts lt (linearRaw a')).map (renameFact Bound.free))
    ((bridgeFacts lt (rangesRaw a')).map (renameFact Bound.free))
  let base0 := baseFollowsFast M ls a'.length a'UncondByTag rawK
  let aRel := Thunk.mk fun _ => a' ++ releaseLinearEithers lt K' a'
  let KRel := Thunk.mk fun _ => extendBridgedKnown lt a'.length defSet K' aRel.get
  let defRel := Thunk.mk fun _ => bridgedDefinedSetExtend lt defSet.get (aRel.get.drop a'.length)
  let bKRel := Thunk.mk fun _ => extendBoundKnown lt a'.length bK' aRel.get
  let baseTop := fun as F =>
    base0 as F || atIndexFollowsIn M ls lt lg ld tags aRel.get.length defRel KRel bKRel base0 as F
  let check := fun (as : List IndexAtom) (F : IndexFact) =>
    let cache : GuardLinearCache :=
      if as.length == a'.length then topCache.get
      else GuardLinearCache.mk
        (Thunk.mk fun _ => extendBridgedKnown lt a'.length defSet K' as)
        (Thunk.mk fun _ => bridgedDefinedSetExtend lt defSet.get (as.drop a'.length))
        none none
    guardEntailsIn lt lg ld tags base0 (some cache) as F
  let checkTop := fun (F : IndexFact) =>
    guardEntailsIn lt lg ld tags base0 (some topCache.get) a' F
  let checkAtIndex := fun (F : IndexFact) =>
    guardEntailsIn lt lg ld tags baseTop (some topCache.get) aRel.get F
  let solveF := fun (F : IndexFact) =>
    checkTop F || unsat.get ||
      (useCases &&
      let all := eithersAll.get
      if all.isEmpty then false else
      let fs := F.slots
      let es := if fs.isEmpty then all else all.filter fun x => x.fact.slots.any fs.contains
      !es.isEmpty && caseEntailsAux check 8 a' es F)
  let directHit := fun (t : IndexAtom) =>
    aSet.contains t || (t.cond.isNone && directGuard tags pickS aSet t.fact)
  let indexHit := fun (t : IndexAtom) =>
    let bucket := match t.fact with
      | .guarded _ p tag _ => aGuardedByKey.get.getD (p, tag) []
      | _ => aByTag.get.getD t.fact.ctorTag []
    bucket.any (fun s => indexFollows M none s t)
  let guardBodyHit := fun (t : IndexAtom) =>
    t.cond.isNone && guardBodyFact M aUncondByTag t.fact
  let gFollows := fun (t : IndexAtom) =>
    t.cond.isNone && match t.fact with
    | .guarded .. | .either .. | .linear .. =>
      match t.fact.mapM (fun y => some (pickS y)) with
      | some F => solveF F
      | none => false
    | .atIndex .. =>
      match t.fact.mapM (fun y => some (pickS y)) with
      | some F => checkAtIndex F || unsat.get
      | none => false
    | _ => false
  cs.filter fun t => directHit t || indexHit t || guardBodyHit t ||
    (match t.fact with | .linear .. | .every .. | .bound .. | .int .. => linearFollowsIn K.get M none a B.get t | _ => false) ||
    gFollows t ||
    spineFollows M none ls a t ||
    (match t.fact with | .every .. => everyEntailed K.get M none a t | _ => false)

theorem indicesFilter_sub {k : Knowledge} {cs : List IndexAtom} {useCases : Bool} {t : IndexAtom}
    (ht : t ∈ indicesFilter k cs useCases) : t ∈ cs := by
  unfold indicesFilter at ht
  split at ht
  · cases ht
  · exact (List.mem_filter.mp ht).1

theorem indicesFilter_holds {k : Knowledge} {cs : List IndexAtom} {useCases : Bool} {ρ : Env} {h : Heap}
    (hk : Holds k ε ρ h) : IndexHolds ε (indicesFilter k cs useCases) ρ h := by
  unfold indicesFilter
  split
  · intro _ h; cases h
  · intro t ht hcond
    have hpred := (List.mem_filter.mp ht).2
    have ha := hk.2.2.2.2.2
    have hl := hk.2.2.1
    have hM : ∀ x, ∀ y ∈ HeapLinks.aliasesOf (HeapLinks.aliasesMap k.links) x, ρ y = ρ x :=
      fun _ _ hy => HeapLinks.aliasesOf_eq hl hy
    have htags := GuardTagTable.check_sound hk
    have hmap : PointClaims.mapEnv none ρ = ρ := rfl
    rcases Bool.or_eq_true_iff.mp hpred with hpred | hev
    case inr =>
      cases htf : t.fact <;> rw [htf] at hev <;> simp at hev
      rw [← htf]; exact hmap ▸ everyEntailed_sound hM (knownOf_holds ha) ha hcond hev
    rcases Bool.or_eq_true_iff.mp hpred with hpred | hst
    case inr => exact hmap ▸ spineFollows_sound hM hl hst ha
    rcases Bool.or_eq_true_iff.mp hpred with hpred | hgf
    case inr =>
      have hr : ∀ x, ρ (HeapLinks.repOf (GuardTagTable.ofKnowledge k).rep x) = ρ x :=
        HeapLinks.repOf_eq (HeapLinks.classes_one hl)
      have hlt := liftTermMap_eq (ε := ε) hl hr (bridgeReads k.links).length
      have hlg := liftGuardMap_eq hl hr (guardReads k.links).length
      have hld := lowerGuardMap_eq hl hr (guardReads k.links).length
      have ha' : IndexHolds ε (k.indices ++ releasePast k.indices) ρ h := fun b hb hc =>
        (List.mem_append.mp hb).elim (fun hb => ha b hb hc) (fun hb => releasePast_holds ha b hb hc)
      let r := HeapLinks.repOf (GuardTagTable.ofKnowledge k).rep
      let lt := liftTermMap r (liftReadMap r (bridgeReads k.links)) (bridgeReads k.links).length
      let lg := liftGuardMap r (liftReadMap r (guardReads k.links)) (guardReads k.links).length
      let ld := lowerGuardMap (lowerReadMap r (guardReads k.links)) r (guardReads k.links).length
      have hK' : (Linear.Known.build (bridgeFacts lt (linearRaw (k.indices ++ releasePast k.indices)))
          (bridgeFacts lt (rangesRaw (k.indices ++ releasePast k.indices)))).Holds (termValuation ε ρ h) :=
        Linear.Known.build_holds (bridgeFacts_holds hlt (linearRaw_holds ha')) (bridgeFacts_holds hlt (rangesRaw_holds ha'))
      have hD' : ∀ t, (bridgedDefinedSet lt (k.indices ++ releasePast k.indices)).contains t = true → (termValue ε ρ h t).isSome :=
        bridgedDefinedSet_sound hlt ha'
      have hrawK : (if (k.indices ++ releasePast k.indices).length == k.indices.length then Thunk.mk (fun _ => knownOf k.indices) else Thunk.mk fun _ => knownOf (k.indices ++ releasePast k.indices)).get.Holds (termValuation ε ρ h) := by
        split
        · exact knownOf_holds ha
        · exact knownOf_holds ha'
      have hTag' : ∀ tag s, s ∈ (if (k.indices ++ releasePast k.indices).length == k.indices.length
          then Thunk.mk fun _ => bucketBy (fun s => s.fact.ctorTag) (k.indices.filter fun s => s.cond.isNone)
          else Thunk.mk fun _ => bucketBy (fun s => s.fact.ctorTag) ((k.indices ++ releasePast k.indices).filter fun s => s.cond.isNone)).get.getD tag [] →
          s.fact.HoldsAt ε ρ h := by
        intro tag s hs
        split at hs
        · have hs' := List.mem_filter.mp (bucketBy_mem hs)
          have hnone : s.cond = none := Option.isNone_iff_eq_none.mp hs'.2
          exact ha s hs'.1 fun c hc => by rw [hnone] at hc; cases hc
        · have hs' := List.mem_filter.mp (bucketBy_mem hs)
          have hnone : s.cond = none := Option.isNone_iff_eq_none.mp hs'.2
          exact ha' s hs'.1 fun c hc => by rw [hnone] at hc; cases hc
      let K'Thunk : Thunk (Linear.Known Term) := Thunk.mk fun _ =>
        Linear.Known.build (bridgeFacts lt (linearRaw (k.indices ++ releasePast k.indices)))
          (bridgeFacts lt (rangesRaw (k.indices ++ releasePast k.indices)))
      let defSetThunk : Thunk (Std.HashSet Term) := Thunk.mk fun _ =>
        bridgedDefinedSet lt (k.indices ++ releasePast k.indices)
      let topCacheThunk : Thunk GuardLinearCache := Thunk.mk fun _ =>
        GuardLinearCache.build lt lg K'Thunk defSetThunk (k.indices ++ releasePast k.indices)
      let base0Fn : List IndexAtom → IndexFact → Bool :=
        baseFollowsFast (HeapLinks.aliasesOf (HeapLinks.aliasesMap k.links)) k.links (k.indices ++ releasePast k.indices).length
          (if (k.indices ++ releasePast k.indices).length == k.indices.length
            then Thunk.mk fun _ => bucketBy (fun s => s.fact.ctorTag) (k.indices.filter fun s => s.cond.isNone)
            else Thunk.mk fun _ => bucketBy (fun s => s.fact.ctorTag) ((k.indices ++ releasePast k.indices).filter fun s => s.cond.isNone))
          (if (k.indices ++ releasePast k.indices).length == k.indices.length then Thunk.mk (fun _ => knownOf k.indices) else Thunk.mk fun _ => knownOf (k.indices ++ releasePast k.indices))
      let bK'Thunk : Thunk (Linear.Known Bound) := Thunk.mk fun _ =>
        Linear.Known.build ((bridgeFacts lt (linearRaw (k.indices ++ releasePast k.indices))).map (renameFact Bound.free))
          ((bridgeFacts lt (rangesRaw (k.indices ++ releasePast k.indices))).map (renameFact Bound.free))
      let aRelThunk : Thunk (List IndexAtom) := Thunk.mk fun _ =>
        (k.indices ++ releasePast k.indices) ++ releaseLinearEithers lt K'Thunk (k.indices ++ releasePast k.indices)
      let KRelThunk : Thunk (Linear.Known Term) := Thunk.mk fun _ =>
        extendBridgedKnown lt (k.indices ++ releasePast k.indices).length defSetThunk K'Thunk aRelThunk.get
      let defRelThunk : Thunk (Std.HashSet Term) := Thunk.mk fun _ =>
        bridgedDefinedSetExtend lt defSetThunk.get (aRelThunk.get.drop (k.indices ++ releasePast k.indices).length)
      let bKRelThunk : Thunk (Linear.Known Bound) := Thunk.mk fun _ =>
        extendBoundKnown lt (k.indices ++ releasePast k.indices).length bK'Thunk aRelThunk.get
      let baseTopFn : List IndexAtom → IndexFact → Bool := fun as F =>
        base0Fn as F ||
        atIndexFollowsIn (HeapLinks.aliasesOf (HeapLinks.aliasesMap k.links)) k.links lt lg ld
          (GuardTagTable.ofKnowledge k).check aRelThunk.get.length defRelThunk KRelThunk bKRelThunk base0Fn as F
      have haRel : IndexHolds ε aRelThunk.get ρ h := fun b hb hc =>
        (List.mem_append.mp hb).elim (fun hb => ha' b hb hc)
          (fun hb => releaseLinearEithers_holds (K := K'Thunk) hlt hK' ha' b hb hc)
      have hKRel : KRelThunk.get.Holds (termValuation ε ρ h) :=
        extendBridgedKnown_holds (D0 := defSetThunk) (K0 := K'Thunk) hlt hD' hK' haRel
      have hdefRel : ∀ t, defRelThunk.get.contains t = true → (termValue ε ρ h t).isSome :=
        bridgedDefinedSetExtend_sound hlt hD' (fun b hmem hc => haRel b (List.mem_of_mem_drop hmem) hc)
      have hbK' : ∀ (elemLs : List (Option Nat)) (i : Nat),
          bK'Thunk.get.Holds (fun x => (boundValue ε ρ h elemLs i x).getD 0) := fun elemLs i =>
        Linear.Known.build_holds
          (fun G hG => by
            obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG
            exact (Linear.Fact.holds_mapVars (renameFact_mapVars Bound.free G0) fun x _ y hy => by
              cases hy; rfl).mpr (bridgeFacts_holds hlt (linearRaw_holds ha') G0 hG0))
          (fun G hG => by
            obtain ⟨G0, hG0, rfl⟩ := List.mem_map.mp hG
            exact (Linear.Fact.holds_mapVars (renameFact_mapVars Bound.free G0) fun x _ y hy => by
              cases hy; rfl).mpr (bridgeFacts_holds hlt (rangesRaw_holds ha') G0 hG0))
      have hbKRel : ∀ (elemLs : List (Option Nat)) (i : Nat),
          bKRelThunk.get.Holds (fun x => (boundValue ε ρ h elemLs i x).getD 0) := fun elemLs i =>
        extendBoundKnown_holds (bK0 := bK'Thunk) hlt (hbK' elemLs i) haRel
      have hbase0 : ∀ as F, base0Fn as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h :=
        fun _ _ hb ha0 => baseFollowsFast_sound hM hl hTag' hrawK hb ha0
      have hbaseTop : ∀ as F, baseTopFn as F = true → IndexHolds ε as ρ h → F.HoldsAt ε ρ h := fun as F hb ha0 =>
        (Bool.or_eq_true_iff.mp hb).elim
          (fun h1 => hbase0 as F h1 ha0)
          (fun h2 => atIndexFollowsIn_sound (D0 := defRelThunk) (K0 := KRelThunk) (bK0 := bKRelThunk)
            hM hl hlt hlg hld htags hdefRel hKRel hbKRel hbase0 h2 ha0)
      have checkAtIndex_sound : ∀ (F : IndexFact),
          (guardEntailsIn lt lg ld (GuardTagTable.ofKnowledge k).check baseTopFn
            (some topCacheThunk.get) aRelThunk.get F ||
          (Thunk.mk fun _ => K'Thunk.get.entails (.le [] (-1)) || pastClash (k.indices ++ releasePast k.indices)).get) = true →
          F.HoldsAt ε ρ h := by
        intro F hok
        rcases Bool.or_eq_true_iff.mp hok with htop | huns
        · exact guardEntailsIn_sound hlt hlg hld htags hbaseTop F _ _
            (fun c hc => by cases hc; exact GuardLinearCache.build_valid hlt hlg hK' hD' ha') htop haRel
        · rcases Bool.or_eq_true_iff.mp huns with hle | hpc
          · have bad := Linear.Known.entails_sound hK' hle
            simp [Linear.Fact.Holds, Linear.Form.eval] at bad
          · exact (pastClash_sound hpc ha').elim
      have solveF_sound : ∀ (F : IndexFact),
          (guardEntailsIn lt lg ld
            (GuardTagTable.ofKnowledge k).check base0Fn
            (some topCacheThunk.get)
            (k.indices ++ releasePast k.indices) F ||
          (Thunk.mk fun _ => K'Thunk.get.entails (.le [] (-1)) || pastClash (k.indices ++ releasePast k.indices)).get ||
          (useCases &&
            let all := (Thunk.mk fun _ => (k.indices ++ releasePast k.indices).filter fun x => x.cond.isNone && match x.fact with
              | .either _ (.pastSafe _) => false
              | .either _ _ => true
              | _ => false).get
            if all.isEmpty then false else
            let fs := F.slots
            let es := if fs.isEmpty then all else all.filter fun x => x.fact.slots.any fs.contains
            !es.isEmpty && caseEntailsAux (fun as G =>
              let cache : GuardLinearCache :=
                if as.length == (k.indices ++ releasePast k.indices).length then topCacheThunk.get
                else GuardLinearCache.mk
                  (Thunk.mk fun _ => extendBridgedKnown lt (k.indices ++ releasePast k.indices).length defSetThunk K'Thunk as)
                  (Thunk.mk fun _ => bridgedDefinedSetExtend lt defSetThunk.get (as.drop (k.indices ++ releasePast k.indices).length))
                  none none
              guardEntailsIn lt lg ld (GuardTagTable.ofKnowledge k).check base0Fn (some cache) as G)
              8 (k.indices ++ releasePast k.indices) es F)) = true →
          F.HoldsAt ε ρ h := by
        intro F hok
        rcases Bool.or_eq_true_iff.mp hok with hok | haux
        · rcases Bool.or_eq_true_iff.mp hok with htop | huns
          · exact guardEntailsIn_sound hlt hlg hld htags hbase0 F _ _
              (fun c hc => by cases hc; exact GuardLinearCache.build_valid hlt hlg hK' hD' ha') htop ha'
          · rcases Bool.or_eq_true_iff.mp huns with hle | hpc
            · have bad := Linear.Known.entails_sound hK' hle
              simp [Linear.Fact.Holds, Linear.Form.eval] at bad
            · exact (pastClash_sound hpc ha').elim
        · have haux := (Bool.and_eq_true_iff.mp haux).2
          dsimp only at haux
          split at haux
          · cases haux
          · refine caseEntailsAux_sound
              (fun as G hG ha0 => guardEntailsIn_sound hlt hlg hld htags hbase0 G _ as (fun c hc => ?_) hG ha0)
              8 _ _ F (fun _ h => by
                split at h
                · exact (List.mem_filter.mp h).1
                · exact (List.mem_filter.mp (List.mem_filter.mp h).1).1) (Bool.and_eq_true_iff.mp haux).2 ha'
            cases hc
            split
            · exact GuardLinearCache.build_valid hlt hlg hK' hD' ha'
            · have hdrop : IndexHolds ε (as.drop (k.indices ++ releasePast k.indices).length) ρ h :=
                fun b hmem hc' => ha0 b (List.mem_of_mem_drop hmem) hc'
              exact ⟨extendBridgedKnown_holds hlt hD' hK' ha0, bridgedDefinedSetExtend_sound hlt hD' hdrop,
                fun _ h => by simp at h, fun _ h => by simp at h⟩
      simp only [Bool.and_eq_true] at hgf
      obtain ⟨-, hgf⟩ := hgf
      cases htf : t.fact with
      | guarded _ _ _ _ | either _ _ | linear _ =>
        rw [htf] at hgf; dsimp only at hgf
        split at hgf
        · rename_i F hF
          exact (IndexFact.holdsAt_mapM hF fun s _ y hy => by cases hy; exact pick_eq hM s).mp (solveF_sound F hgf)
        · cases hgf
      | atIndex _ _ _ _ _ =>
        rw [htf] at hgf; dsimp only at hgf
        split at hgf
        · rename_i F hF
          exact (IndexFact.holdsAt_mapM hF fun s _ y hy => by cases hy; exact pick_eq hM s).mp (checkAtIndex_sound F hgf)
        · cases hgf
      | _ => rw [htf] at hgf; cases hgf
    rcases Bool.or_eq_true_iff.mp hpred with hpred | hlin
    case inr =>
      cases htf : t.fact <;> rw [htf] at hlin <;> simp at hlin
      all_goals rw [← htf]; exact hmap ▸ linearFollowsIn_sound (knownOf_holds ha) hM (fun _ hc => bridgeOf_eq hl hc) hlin ha hcond
    rcases Bool.or_eq_true_iff.mp hpred with hpred | hgb
    case inr =>
      simp only [Bool.and_eq_true] at hgb
      exact guardBodyFact_sound hM ha hgb.2
    rcases Bool.or_eq_true_iff.mp hpred with hdh | hih
    case inl =>
      rcases Bool.or_eq_true_iff.mp hdh with hmem | hth
      · exact ha t (List.contains_iff_mem.mp ((Std.HashSet.mem_ofList).mp (Std.HashSet.contains_iff_mem.mp hmem))) hcond
      · simp only [Bool.and_eq_true] at hth
        exact directGuard_sound htags (fun s => pick_eq hM s) ha hth.2
    have hmemA : ∃ s ∈ k.indices, indexFollows (HeapLinks.aliasesOf (HeapLinks.aliasesMap k.links)) none s t = true := by
      dsimp only at hih
      cases htf : t.fact with
      | guarded _ p tag _ =>
        rw [htf] at hih; dsimp only at hih
        obtain ⟨s, hs, hf⟩ := List.any_eq_true.mp hih
        exact ⟨s, (List.mem_filter.mp (bucketBy_mem hs)).1, hf⟩
      | _ =>
        rw [htf] at hih; dsimp only at hih
        obtain ⟨s, hs, hf⟩ := List.any_eq_true.mp hih
        exact ⟨s, bucketBy_mem hs, hf⟩
    obtain ⟨s, hs, hf⟩ := hmemA
    simp only [indexFollows, Bool.and_eq_true] at hf
    obtain ⟨hfact, hcd⟩ := hf
    exact hmap ▸ factFollows_sound hM hfact (ha s hs (condFollows_cond hM hcd hcond))

theorem indicesCheckBy_sound {M : Nat → List Nat} {ls : HeapLinks.Links} {a b : List IndexAtom} {m ρ h}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hl : HeapLinks.Holds ls ρ h) (hc : indicesCheckBy M ls a b m = true)
    (ha : IndexHolds ε a ρ h) :
    IndexHolds ε b (PointClaims.mapEnv m ρ) h :=
  indicesCheckWith_sound (fun _ _ _ hf => by cases hf) hM hl hc ha

/-- Atoms about slots past the pushed one. -/
def shiftIndices (as : List IndexAtom) : List IndexAtom := mapIndices (fun i => some (i + 1)) as

theorem shiftIndices_holds {as : List IndexAtom} {ρ h v} (he : IndexHolds ε as ρ h) :
    IndexHolds ε (shiftIndices as) (push v ρ) h :=
  mapIndices_holds (fun s t hst => by cases hst; rfl) he

/-- Whether a fact reads the environment alone: `index`, `int`, and a linear
fact of values. -/
def IndexFact.envOnly : IndexFact → Bool
  | .index _ | .int _ | .pastSafe _ | .same _ _ => true
  | .linear F => F.vars.all Term.envOnly
  | .length _ _ | .bound _ _ _ | .element _ _ _ | .fieldRead _ _ _ | .every _ _ _ _ _ | .atIndex _ _ _ _ _ | .apart _ _ _ _ | .elemSpineApart _ _ _ _ | .bufferApart _ _ _ _ => false
  | .either A B => A.envOnly && B.envOnly
  | .guarded _ p _ B => p.isEmpty && B.envOnly
  | .spineApart _ p _ q => p.isEmpty && q.isEmpty

/-- The atoms whose facts read the environment alone, of the empty support
(`Footprints.IndexFact.support?_envOnly`). -/
def envIndices (as : List IndexAtom) : List IndexAtom := as.filter (·.fact.envOnly)

/-- The atoms a change keeps (`IndexFact.keptBy`), the facts reading no heap
among them. -/
def keptIndices (c : Changes) (first : Nat → String → Bool) (as : List IndexAtom) : List IndexAtom :=
  as.filter (fun a => a.fact.keptBy c first || a.fact.everyKept c first)

theorem keptIndices_holds {c : Changes} {first : Nat → String → Bool} {as : List IndexAtom} {ρ h h'}
    (he : IndexHolds ε as ρ h) (hc : c.Holds h h') (hf : FirstKept first ρ h h') :
    IndexHolds ε (keptIndices c first as) ρ h' := by
  intro a ha hcd
  obtain ⟨ha, hk⟩ := List.mem_filter.mp ha
  exact (Bool.or_eq_true_iff.mp hk).elim
    (fun hk => IndexFact.holdsAt_kept hc hf hk (he a ha hcd))
    (fun hk => IndexFact.everyKept_sound hc hf hk (he a ha hcd))

/-- The atoms a change keeps, a typed array's length read through a field
among them (`IndexFact.keptWith`). -/
def keptIndicesWith (c : Changes) (first : Nat → String → Bool) (as : List IndexAtom) : List IndexAtom :=
  as.filter (fun a => a.fact.keptWith c first || a.fact.everyKept c first)

theorem keptIndicesWith_holds {c : Changes} {first : Nat → String → Bool} {as : List IndexAtom} {ρ h h'}
    (he : IndexHolds ε as ρ h) (hc : c.Holds h h') (hf : FirstKept first ρ h h') :
    IndexHolds ε (keptIndicesWith c first as) ρ h' := by
  intro a ha hcd
  obtain ⟨ha, hk⟩ := List.mem_filter.mp ha
  exact (Bool.or_eq_true_iff.mp hk).elim
    (fun hk => IndexFact.holdsAt_keptWith hc hf hk (he a ha hcd))
    (fun hk => IndexFact.everyKept_sound hc hf hk (he a ha hcd))

/-- Nothing is kept by `first` where it names no location. -/
theorem firstKept_none {ρ : Env} {h h' : Heap} : FirstKept (fun _ _ => false) ρ h h' := by
  intro _ _ _ _ _ _ _ hf; cases hf

/-- Two kept-location predicates keep their union. -/
theorem firstKept_or {a b : Nat → String → Bool} {ρ : Env} {h h' : Heap}
    (ha : FirstKept a ρ h h') (hb : FirstKept b ρ h h') :
    FirstKept (fun s g => a s g || b s g) ρ h h' := by
  intro s g fs cd o l v hf
  rcases Bool.or_eq_true_iff.mp hf with hf | hf
  · exact ha s g fs cd o l v hf
  · exact hb s g fs cd o l v hf

/-- The terms the linear facts of the atoms name, conditional ones included. -/
def linearTerms (as : List IndexAtom) : List Term :=
  ((linearFacts as).flatMap (·.vars) ++ as.flatMap fun a => match a.fact with
    | .linear F => F.vars
    | _ => []).eraseDups

/-- `linearTerms` deduplicated by hashing (`Linear.dedupHash_eq`). -/
def linearTermsHash (as : List IndexAtom) : List Term :=
  Linear.dedupHash ((linearFacts as).flatMap (·.vars) ++ as.flatMap fun a => match a.fact with
    | .linear F => F.vars
    | _ => [])

@[csimp] theorem linearTerms_eq_hash : @linearTerms = @linearTermsHash := by
  funext as; simp only [linearTerms, linearTermsHash, Linear.dedupHash_eq]

/-- The atoms with the terms of the slots of `drop` eliminated from the
linear facts with the strict bounds their inequalities give
(`Linear.strengthen`, `Linear.eliminateAll`): from the unconditional ones, and from
those with each condition's atoms, the derived facts naming none of them,
each of whose terms an atom states defined, appended under the condition
they were derived under. -/
def eliminateLinear (drop : List Nat) (as : List IndexAtom) : List IndexAtom :=
  -- No linear or length atom names a slot of `drop`: no term of `linearTerms` does.
  if !as.any (fun a => match a.fact with
    | .linear F => F.vars.any fun t => t.slots.any drop.contains
    | .length x n => drop.contains x || drop.contains n
    | _ => false) then as else
  let used := (linearTerms as).filter fun t => t.slots.any drop.contains
  if used.isEmpty then as else
  -- Each derived fact is tested against the facts it was derived from
  -- through a hash set of them.
  let keep := fun (known : Std.HashSet (Linear.Fact Term)) (F : Linear.Fact Term) =>
    !known.contains F && F.vars.all (fun t => !t.slots.any drop.contains && termDefined as t)
  let groups := (as.filterMap fun a => match a.cond, a.fact with
    | some c, .linear _ => if drop.contains c then none else some (c, a.negated)
    | _, _ => none).eraseDups
  as ++ ((Linear.eliminateAll (Linear.strengthen (linearFacts as)) used).filter
      (keep (Std.HashSet.ofList (linearFacts as)))).map (fun F => ⟨.linear F, none, false⟩) ++
    groups.flatMap fun (c, neg) =>
      let known := linearFacts as ++ condFacts as c neg
      ((Linear.eliminateAll (Linear.strengthen known) used).filter (keep (Std.HashSet.ofList known))).map
        fun F => ⟨.linear F, some c, neg⟩

theorem eliminateLinear_holds {drop : List Nat} {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    IndexHolds ε (eliminateLinear drop as) ρ h := by
  simp only [eliminateLinear]
  split
  · exact he
  split
  · exact he
  · intro a ha hc
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact he a ha hc
      · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hF, hk⟩ := List.mem_filter.mp hF
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hk
        exact ⟨fun x hx => termDefined_sound he (hk.2 x hx).2,
          Linear.eliminateAll_sound (Linear.strengthen_holds (linearFacts_holds he)) F hF⟩
    · obtain ⟨⟨c, neg⟩, -, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hF, hk⟩ := List.mem_filter.mp hF
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hk
      have hcv := hc c rfl
      refine ⟨fun x hx => termDefined_sound he (hk.2 x hx).2, ?_⟩
      refine Linear.eliminateAll_sound (Linear.strengthen_holds (fun G hG => ?_)) F hF
      rcases List.mem_append.mp hG with hG | hG
      · exact linearFacts_holds he G hG
      · exact condFacts_holds he hcv G hG

/-- Eliminate dropped slots from linear arms of unconditional `.either` facts
whose opposite arm names no dropped slot, using the unconditional linear facts
of `as` connected to the dropped terms. -/
def eliminateEithers (drop : List Nat) (as : List IndexAtom) : List IndexAtom :=
  let hasDrop (t : Term) : Bool := t.slots.any drop.contains
  let armDropped (X other : IndexFact) : Bool := match X with
    | .linear F => F.vars.any hasDrop && !other.slots.any drop.contains
    | _ => false
  let hasDroppedEither := as.any fun a => a.cond.isNone && match a.fact with
    | .either A B => armDropped A B || armDropped B A
    | _ => false
  if !hasDroppedEither then [] else
  let lin := linearFacts as
  let linSet := Std.HashSet.ofList lin
  let elimArm (F : Linear.Fact Term) : List (Linear.Fact Term) :=
    let used := (F.vars.filter hasDrop).eraseDups
    if used.isEmpty then [] else
    let rel := Linear.relevantTo lin used
    (Linear.eliminateAll (F :: rel) used).filter fun G =>
      !linSet.contains G && G.vars.all fun t => !hasDrop t && (F.vars.contains t || termDefined as t)
  as.flatMap fun a => match a with
    | ⟨.either A B, none, _⟩ =>
      (match A with
        | .linear F =>
          if F.vars.any hasDrop && !B.slots.any drop.contains then
            (elimArm F).map fun G => { fact := .either (.linear G) B }
          else []
        | _ => []) ++
      (match B with
        | .linear F =>
          if F.vars.any hasDrop && !A.slots.any drop.contains then
            (elimArm F).map fun G => { fact := .either A (.linear G) }
          else []
        | _ => [])
    | _ => []

theorem eliminateEithers_holds {drop : List Nat} {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    IndexHolds ε (eliminateEithers drop as) ρ h := by
  intro a ha _
  unfold eliminateEithers at ha
  dsimp only at ha
  split at ha
  · cases ha
  · obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp ha
    cases b with
    | mk bf bc bn =>
      cases bc with
      | some _ => cases bf <;> simp at hm
      | none =>
        have hbf := he _ hb (fun _ hc => by cases hc)
        cases bf with
        | either A B =>
          rcases List.mem_append.mp hm with hm | hm
          · cases A with
            | linear F =>
              simp only at hm
              split at hm
              · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hm
                split at hG
                · cases hG
                · obtain ⟨hGe, hGk⟩ := List.mem_filter.mp hG
                  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hGk
                  rcases hbf with hF | hB
                  · left
                    refine ⟨fun t ht => match Bool.or_eq_true _ _ |>.mp (hGk.2 t ht).2 with
                      | .inl hFt => hF.1 t (by simpa using hFt)
                      | .inr htd => termDefined_sound he htd, ?_⟩
                    refine Linear.eliminateAll_sound (fun M hM => ?_) G hGe
                    rcases List.mem_cons.mp hM with rfl | hM
                    · exact hF.2
                    · exact linearFacts_holds he M (Linear.relevantTo_mem hM)
                  · exact .inr hB
              · cases hm
            | _ => cases hm
          · cases B with
            | linear F =>
              simp only at hm
              split at hm
              · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hm
                split at hG
                · cases hG
                · obtain ⟨hGe, hGk⟩ := List.mem_filter.mp hG
                  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hGk
                  rcases hbf with hA | hF
                  · exact .inl hA
                  · right
                    refine ⟨fun t ht => match Bool.or_eq_true _ _ |>.mp (hGk.2 t ht).2 with
                      | .inl hFt => hF.1 t (by simpa using hFt)
                      | .inr htd => termDefined_sound he htd, ?_⟩
                    refine Linear.eliminateAll_sound (fun M hM => ?_) G hGe
                    rcases List.mem_cons.mp hM with rfl | hM
                    · exact hF.2
                    · exact linearFacts_holds he M (Linear.relevantTo_mem hM)
              · cases hm
            | _ => cases hm
        | _ => simp at hm

def formCoeffSum [DecidableEq V] (x : V) : Linear.Form V → Int
  | [] => 0
  | (y, c) :: tl => (if y == x then c else 0) + formCoeffSum x tl

private theorem form_eval_split [DecidableEq V] (v : V → Int) (x : V) :
    ∀ (f : Linear.Form V),
      Linear.Form.eval v f = formCoeffSum x f * v x + Linear.Form.eval v (f.filter fun p => p.1 != x)
  | [] => by simp [Linear.Form.eval, formCoeffSum]
  | (y, c) :: tl => by
    have ih := form_eval_split v x tl
    simp only [Linear.Form.eval, formCoeffSum, List.filter_cons]
    by_cases h : y = x
    · subst h
      simp only [beq_self_eq_true, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih, Int.add_mul]
      omega
    · have h1 : (y == x) = false := beq_false_of_ne h
      have h2 : (y != x) = true := bne_iff_ne.mpr h
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Int.zero_add, Linear.Form.eval, ih]
      omega

/-- Extract a linear equality `value d + eval rest = b` over kept terms from
unconditional linear facts in `as`. -/
def dropLinearEq (drop : List Nat) (as : List IndexAtom) (d : Nat) : Option (Linear.Form Term × Int) :=
  as.findSome? fun a => if a.cond.isNone then match a.fact with
    | .linear (.le F b) =>
      if formCoeffSum (.value d) F == 1 then
        let rest := F.filter fun p => p.1 != .value d
        if rest.all fun p => !p.1.slots.any drop.contains then
          let negF := Linear.normalize (F.scale (-1))
          if as.any fun a2 => a2.cond.isNone && match a2.fact with
            | .linear (.le F2 b2) => Linear.normalize F2 == negF && b2 == -b
            | _ => false
          then some (rest, b)
          else none
        else none
      else none
    | _ => none
    else none

private theorem dropLinearEq_sound {drop : List Nat} {as : List IndexAtom} {d : Nat}
    {rest : Linear.Form Term} {b : Int} {ρ : Env} {h : Heap}
    (he : IndexHolds ε as ρ h) (hd : dropLinearEq drop as d = some (rest, b)) :
    (∀ p ∈ rest, (termValue ε ρ h p.1).isSome) ∧
      termValuation ε ρ h (.value d) = b - Linear.Form.eval (termValuation ε ρ h) rest := by
  simp only [dropLinearEq, List.findSome?_eq_some_iff] at hd
  obtain ⟨l1, a, l2, has_eq, hmatch, _⟩ := hd
  have ha_mem : a ∈ as := by rw [has_eq]; exact List.mem_append_right _ List.mem_cons_self
  cases hcond : a.cond with
  | some _ => simp [hcond] at hmatch
  | none =>
    simp only [hcond, Option.isNone_none, ↓reduceIte] at hmatch
    have h1 := he a ha_mem (by rw [hcond]; intro _ hc; cases hc)
    cases hfact : a.fact with
    | linear lf =>
      simp only [hfact] at hmatch h1
      cases lf with
      | ne _ _ => simp at hmatch
      | le F b0 =>
        simp only at hmatch
        split at hmatch
        · rename_i hcoeff
          split at hmatch
          · split at hmatch
            · rename_i hany
              simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
              obtain ⟨rfl, rfl⟩ := hmatch
              obtain ⟨a2, ha2_mem, ha2⟩ := List.any_eq_true.mp hany
              simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ha2
              obtain ⟨hcond2, ha2⟩ := ha2
              have h2 := he a2 ha2_mem (by rw [hcond2]; intro _ hc; cases hc)
              cases hfact2 : a2.fact with
              | linear lf2 =>
                simp only [hfact2] at ha2 h2
                cases lf2 with
                | ne _ _ => simp at ha2
                | le F2 b2 =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at ha2
                  obtain ⟨hnorm, hb2⟩ := ha2
                  refine ⟨fun p hp => h1.1 p.1 (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, rfl⟩), ?_⟩
                  have hev1 : Linear.Form.eval (termValuation ε ρ h) F ≤ b0 := h1.2
                  have hev2 : Linear.Form.eval (termValuation ε ρ h) F2 ≤ b2 := h2.2
                  have heq2 : Linear.Form.eval (termValuation ε ρ h) F2 = -(Linear.Form.eval (termValuation ε ρ h) F) := by
                    rw [← Linear.eval_normalize, hnorm, Linear.eval_normalize, Linear.Form.eval_scale]
                    omega
                  have hsplit := form_eval_split (termValuation ε ρ h) (.value d) F
                  have hc1 : formCoeffSum (.value d) F = 1 := beq_iff_eq.mp hcoeff
                  rw [hc1] at hsplit
                  omega
              | _ => simp [hfact2] at ha2
            · cases hmatch
          · cases hmatch
        · cases hmatch
    | _ => simp [hfact] at hmatch

/-- Substitute dropped-slot linear equalities into an `IndexShift`. -/
def substShift (eqs : List (Nat × Linear.Form Term × Int)) (jIdx : IndexShift) : IndexShift :=
  jIdx.terms.foldl (fun (acc : IndexShift) (t, c) =>
    if !t.atEntry && t.kind == .value && t.path.isEmpty then
      match eqs.find? (·.1 == t.slot) with
      | some (_, rest, b) => ⟨acc.terms ++ rest.scale (-c), acc.offset + c * b⟩
      | none => ⟨acc.terms ++ [(t, c)], acc.offset⟩
    else ⟨acc.terms ++ [(t, c)], acc.offset⟩) ⟨[], jIdx.offset⟩

private theorem substShift_eval {eqs : List (Nat × Linear.Form Term × Int)} {jIdx : IndexShift}
    {ρ : Env} {h : Heap} {n : Nat}
    (heqs : ∀ d rest b, (d, rest, b) ∈ eqs →
      (∀ p ∈ rest, (termValue ε ρ h p.1).isSome) ∧
        termValuation ε ρ h (.value d) = b - Linear.Form.eval (termValuation ε ρ h) rest)
    (heval : jIdx.eval ε ρ h 0 = some n) :
    (substShift eqs jIdx).eval ε ρ h 0 = some n := by
  unfold IndexShift.eval at heval
  split at heval
  · rename_i hall
    have hall' : ∀ p ∈ jIdx.terms, (termValue ε ρ h p.1).isSome := List.all_eq_true.mp hall
    suffices ∀ (ts : Linear.Form Term) (acc : IndexShift),
        (∀ p ∈ ts, (termValue ε ρ h p.1).isSome) →
        (∀ p ∈ acc.terms, (termValue ε ρ h p.1).isSome) →
        let out := ts.foldl (fun (acc : IndexShift) (t, c) =>
          if !t.atEntry && t.kind == .value && t.path.isEmpty then
            match eqs.find? (·.1 == t.slot) with
            | some (_, rest, b) => ⟨acc.terms ++ rest.scale (-c), acc.offset + c * b⟩
            | none => ⟨acc.terms ++ [(t, c)], acc.offset⟩
          else ⟨acc.terms ++ [(t, c)], acc.offset⟩) acc
        (∀ p ∈ out.terms, (termValue ε ρ h p.1).isSome) ∧
          Linear.Form.eval (termValuation ε ρ h) out.terms + out.offset =
            Linear.Form.eval (termValuation ε ρ h) acc.terms + acc.offset +
              Linear.Form.eval (termValuation ε ρ h) ts by
      obtain ⟨hdef, hsum⟩ := this jIdx.terms ⟨[], jIdx.offset⟩ hall' (fun _ hp => by cases hp)
      have hall_out : (substShift eqs jIdx).terms.all (fun p => (termValue ε ρ h p.1).isSome) = true :=
        List.all_eq_true.mpr hdef
      unfold IndexShift.eval
      simp only [hall_out, ↓reduceIte]
      simp only [Linear.Form.eval, Int.zero_add] at hsum
      have hidx : ((0 : Nat) : Int) + Linear.Form.eval (termValuation ε ρ h) (substShift eqs jIdx).terms +
          (substShift eqs jIdx).offset =
          ((0 : Nat) : Int) + Linear.Form.eval (termValuation ε ρ h) jIdx.terms + jIdx.offset := by
        have hsum' : Linear.Form.eval (termValuation ε ρ h) (substShift eqs jIdx).terms +
            (substShift eqs jIdx).offset =
            jIdx.offset + Linear.Form.eval (termValuation ε ρ h) jIdx.terms := hsum
        omega
      dsimp only at heval ⊢
      rw [hidx]
      exact heval
    intro ts
    induction ts with
    | nil =>
      intro acc _ hacc
      exact ⟨hacc, by simp [Linear.Form.eval]⟩
    | cons p tl ih =>
      intro acc hts hacc
      obtain ⟨t, c⟩ := p
      have ht_def : (termValue ε ρ h t).isSome := hts (t, c) List.mem_cons_self
      have htl_def : ∀ q ∈ tl, (termValue ε ρ h q.1).isSome := fun q hq => hts q (List.mem_cons_of_mem _ hq)
      simp only [List.foldl_cons, Linear.Form.eval]
      split
      · rename_i hplain
        cases hfind : eqs.find? (·.1 == t.slot) with
        | none =>
          obtain ⟨hdef, hsum⟩ := ih ⟨acc.terms ++ [(t, c)], acc.offset⟩ htl_def (fun q hq => by
            rcases List.mem_append.mp hq with hq | hq
            · exact hacc q hq
            · simp only [List.mem_singleton] at hq; subst hq; exact ht_def)
          refine ⟨hdef, ?_⟩
          rw [hsum, Linear.Form.eval_append]
          simp only [Linear.Form.eval]; omega
        | some entry =>
          obtain ⟨d, rest, b⟩ := entry
          have hmem := List.mem_of_find?_eq_some hfind
          have hd_eq : d = t.slot := by simpa using List.find?_some hfind
          obtain ⟨hrest_def, hval_d⟩ := heqs d rest b hmem
          have ht_eq : t = Term.value d := by
            obtain ⟨k0, s0, p0, a0⟩ := t
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at hplain
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hplain
            simp only at hd_eq; subst hd_eq; rfl
          obtain ⟨hdef, hsum⟩ := ih ⟨acc.terms ++ rest.scale (-c), acc.offset + c * b⟩ htl_def (fun q hq => by
            rcases List.mem_append.mp hq with hq | hq
            · exact hacc q hq
            · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
              exact hrest_def r hr)
          refine ⟨hdef, ?_⟩
          dsimp only at hsum ⊢
          rw [hsum, Linear.Form.eval_append, Linear.Form.eval_scale, ht_eq, hval_d]
          have hmul : (-c) * Linear.Form.eval (termValuation ε ρ h) rest + c * b =
              c * (b - Linear.Form.eval (termValuation ε ρ h) rest) := by
            rw [Int.mul_sub, Int.neg_mul]; omega
          omega
      · obtain ⟨hdef, hsum⟩ := ih ⟨acc.terms ++ [(t, c)], acc.offset⟩ htl_def (fun q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact hacc q hq
          · simp only [List.mem_singleton] at hq; subst hq; exact ht_def)
        refine ⟨hdef, ?_⟩
        rw [hsum, Linear.Form.eval_append]
        simp only [Linear.Form.eval]; omega
  · cases heval

/-- Restate unconditional `element r x jIdx` atoms whose index mentions a
dropped slot by substituting known linear equalities for dropped slots. -/
def restateElements (drop : List Nat) (as : List IndexAtom) : List IndexAtom :=
  if !as.any (fun a => a.cond.isNone && match a.fact with
    | .element r x jIdx => !drop.contains r && !drop.contains x && jIdx.slots.any drop.contains
    | _ => false) then [] else
  let eqs := drop.filterMap fun d => (dropLinearEq drop as d).map fun (rest, b) => (d, rest, b)
  if eqs.isEmpty then [] else
  as.filterMap fun a => if a.cond.isNone then match a.fact with
    | .element r x jIdx =>
      if !drop.contains r && !drop.contains x && jIdx.slots.any drop.contains then
        let jIdx' := substShift eqs jIdx
        if !jIdx'.slots.any drop.contains then some { fact := .element r x jIdx' } else none
      else none
    | _ => none
    else none

theorem restateElements_holds {drop : List Nat} {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    IndexHolds ε (restateElements drop as) ρ h := by
  intro a ha hc
  unfold restateElements at ha
  dsimp only at ha
  split at ha
  · cases ha
  · split at ha
    · cases ha
    · obtain ⟨b, hb, hm⟩ := List.mem_filterMap.mp ha
      cases hbc : b.cond with
      | some _ => simp [hbc] at hm
      | none =>
        simp only [hbc, Option.isNone_none, ↓reduceIte] at hm
        have hbf := he b hb (by rw [hbc]; intro _ hc'; cases hc')
        cases hfact : b.fact <;> simp only [hfact] at hm hbf <;> try { cases hm }
        rename_i r x jIdx
        split at hm
        · split at hm
          · simp only [Option.some.injEq] at hm
            subst hm
            obtain ⟨sto, ls, j0, hs, hl, hj, hlt, hpres, hhole⟩ := hbf
            refine ⟨sto, ls, j0, hs, hl, ?_, hlt, hpres, hhole⟩
            refine substShift_eval (fun d rest bd hmem => ?_) hj
            obtain ⟨d0, _, hmap⟩ := List.mem_filterMap.mp hmem
            obtain ⟨⟨r0, b0⟩, hdeq, hpair⟩ := Option.map_eq_some_iff.mp hmap
            simp only [Prod.mk.injEq] at hpair
            obtain ⟨rfl, rfl, rfl⟩ := hpair
            exact dropLinearEq_sound he hdeq
          · cases hm
        · cases hm

/-- The atoms with the terms of the slots of `drop` eliminated
(`eliminateLinear`, `eliminateEithers`, and `restateElements`), after the sum
rule's disjunctions it decides are released (`releasePast`). -/
def eliminateIndices (drop : List Nat) (as : List IndexAtom) : List IndexAtom :=
  let base := as ++ if drop.any (fun d => as.any fun a => a.fact == .pastSafe d ||
    match a.fact with | .either _ (.pastSafe k) => k == d | _ => false) then releasePast as else []
  eliminateLinear drop base ++ eliminateEithers drop base ++ restateElements drop base

theorem eliminateIndices_holds {drop : List Nat} {as : List IndexAtom} {ρ h} (he : IndexHolds ε as ρ h) :
    IndexHolds ε (eliminateIndices drop as) ρ h := by
  have hbase : IndexHolds ε (as ++ if drop.any (fun d => as.any fun a => a.fact == .pastSafe d ||
      match a.fact with | .either _ (.pastSafe k) => k == d | _ => false) then releasePast as else []) ρ h := by
    intro a ha hc
    rcases List.mem_append.mp ha with ha | ha
    · exact he a ha hc
    · split at ha
      · exact releasePast_holds he a ha hc
      · cases ha
  intro a ha hc
  unfold eliminateIndices at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact eliminateLinear_holds hbase a ha hc
    · exact eliminateEithers_holds hbase a ha hc
  · exact restateElements_holds hbase a ha hc

/-- The linear facts, each with its terms defined, an atom's fact states: a
linear fact itself, and a length atom `length(x, n)` as the equality of `n`'s
value with `x`'s length. -/
def atomLinear : IndexFact → List (Linear.Fact Term)
  | .linear F => [F]
  | .length x n => [.le [(.value n, 1), (.length x, -1)] 0, .le [(.value n, -1), (.length x, 1)] 0]
  | _ => []

theorem atomLinear_holds {f : IndexFact} {ρ h} (hf : f.HoldsAt ε ρ h) :
    ∀ F ∈ atomLinear f, (IndexFact.linear F).HoldsAt ε ρ h := by
  intro F hF
  cases f with
  | linear G => simp only [atomLinear, List.mem_singleton] at hF; subst hF; exact hf
  | length x n =>
    obtain ⟨s, ls, hs, hl, hnv, hm⟩ := hf
    have hlen : termValue ε ρ h (.length x) = some (ls.length : Int) := lengthOf_of_spine hs hl hm
    have hval : termValue ε ρ h (.value n) = some (ls.length : Int) := by
      simp only [termValue_value, hnv, intValue_length hm]
    have v1 : termValuation ε ρ h (.length x) = ls.length := by simp [termValuation, hlen]
    have v2 : termValuation ε ρ h (.value n) = ls.length := by simp [termValuation, hval]
    have hdef : ∀ t ∈ [Term.value n, Term.length x], (termValue ε ρ h t).isSome := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hval]; rfl
      · rw [hlen]; rfl
    simp only [atomLinear, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · exact ⟨fun t ht => hdef t (by simpa [Linear.Fact.vars] using ht),
        by simp only [Linear.Fact.Holds, Linear.Form.eval, v1, v2]; omega⟩
    · exact ⟨fun t ht => hdef t (by simpa [Linear.Fact.vars, or_comm] using ht),
        by simp only [Linear.Fact.Holds, Linear.Form.eval, v1, v2]; omega⟩
  | index _ | bound _ _ _ | int _ | pastSafe _ | either _ _ | guarded _ _ _ _ | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => simp [atomLinear] at hF

/-- A term rooted at a dropped slot restated by reads toward a kept root:
while its root is dropped, where a read gives the root's value as field `f`
read from slot `c`, the term rooted at `c` with `f` before its path, at most
`n` reads; as far as the reads reach, a term whose root no read gives left
rooted there for the elimination that follows. -/
def liftDropped (dropped : Nat → Bool) (reads : List (Nat × String × Nat)) : Nat → Term → Option Term
  | 0, t => some t
  | n + 1, t => if dropped t.slot && !t.atEntry then match reads.find? (·.2.2 == t.slot) with
      | some (c, f, _) => liftDropped dropped reads n (HeapKnowledge.Term.now t.kind c (f :: t.path))
      | none => some t
    else some t

theorem liftDropped_eq {ls : HeapLinks.Links} {dropped : Nat → Bool} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ bridgeReads ls) :
    ∀ n t t', liftDropped dropped reads n t = some t' → termValue ε ρ h t' = termValue ε ρ h t := by
  intro n
  induction n with
  | zero => intro t t' ht; simp only [liftDropped, Option.some.injEq] at ht; subst ht; rfl
  | succ n ih =>
    intro t t' ht
    simp only [liftDropped] at ht
    split at ht
    · rename_i hcond
      have hne : t.atEntry = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; exact hcond.2
      split at ht
      · rename_i c f v hfind
        have hm := hr _ (List.mem_of_find?_eq_some hfind)
        have hv : v = t.slot := by simpa using List.find?_some hfind
        rw [ih _ _ ht, bridgeReads_term hl hm, hv]
        obtain ⟨k0, s0, p0, a0⟩ := t
        simp only at hne; subst hne; rfl
      · cases ht; rfl
    · cases ht; rfl

/-- The linear facts of atoms naming a term rooted at a dropped slot,
restated where reads give that slot's value as fields read in turn from a
kept slot (`liftDropped`, `readBridge`); each under its atom's condition. -/
def restateReads (ls : HeapLinks.Links) (dropped : Nat → Bool) (as : List IndexAtom) : List IndexAtom :=
  let reads := (bridgeReads ls).filter fun g => dropped g.2.2
  if reads.isEmpty then [] else
  as.flatMap fun a => (atomLinear a.fact).filterMap fun F =>
    if F.vars.any (dropped ·.slot) then
      (F.mapVars (liftDropped dropped reads reads.length)).map fun F' => { a with fact := .linear F' }
    else none

theorem restateReads_holds {ls : HeapLinks.Links} {dropped : Nat → Bool} {as : List IndexAtom} {ρ h}
    (hl : HeapLinks.Holds ls ρ h) (he : IndexHolds ε as ρ h) : IndexHolds ε (restateReads ls dropped as) ρ h := by
  simp only [restateReads]
  split
  · intro a ha; cases ha
  · intro a ha hc
    obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨F, hF, hab⟩ := List.mem_filterMap.mp ha
    split at hab
    · obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp hab
      have hbF := atomLinear_holds (he b hb hc) F hF
      exact (IndexFact.holdsAt_linear_mapVars hF' fun x _ y hy =>
        liftDropped_eq hl (fun g hg => (List.mem_filter.mp hg).1) _ x y hy).mpr hbF
    · cases hab

/-- A path rooted at a dropped slot restated by plain reads toward a kept
root: while its root is dropped, where a read gives the root's value as
field `f` of slot `c`, the path rooted at `c` with `f` before it. -/
def liftPath (dropped : Nat → Bool) (reads : List (Nat × String × Nat)) : Nat → Nat × List String →
    Option (Nat × List String)
  | 0, (s, p) => if dropped s then none else some (s, p)
  | n + 1, (s, p) => if dropped s then match reads.find? (·.2.2 == s) with
      | some (c, f, _) => liftPath dropped reads n (c, f :: p)
      | none => none
    else some (s, p)

theorem liftPath_eq {ls : HeapLinks.Links} {dropped : Nat → Bool} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) {reads : List (Nat × String × Nat)} (hr : ∀ g ∈ reads, g ∈ plainReads ls) :
    ∀ n s p s' p', liftPath dropped reads n (s, p) = some (s', p') → readPath h (ρ s') p' = readPath h (ρ s) p := by
  intro n
  induction n with
  | zero => intro s p s' p' ht; simp only [liftPath] at ht; split at ht <;> simp_all
  | succ n ih =>
    intro s p s' p' ht
    simp only [liftPath] at ht
    split at ht
    · split at ht
      · rename_i c f v hfind
        have hm := hr _ (List.mem_of_find?_eq_some hfind)
        have hv : v = s := by simpa using List.find?_some hfind
        subst hv
        rw [ih _ _ _ _ ht]
        exact plainReads_path hl hm p
      · cases ht
    · cases ht; rfl

/-- Abstract a term relative to an element slot `r` (with its known length
slots `lenSlots` and bitmask slots `maskSlots`), lifting all other dropped slots
through `breads`. -/
def abstractAtElem (r : Nat) (lenSlots : List Nat) (maskSlots : List (Nat × Nat))
    (dropped : Nat → Bool) (breads : List (Nat × String × Nat)) (t : Term) : Option Bound :=
  if !t.atEntry && t.slot == r then
    match t.kind, t.path with
    | .value, [] => some .elem
    | k, p => some (.project k p)
  else if !t.atEntry && t.kind == .value && t.path.isEmpty && lenSlots.contains t.slot then
    some (.project .length [])
  else if !t.atEntry && t.kind == .value && t.path.isEmpty && (maskSlots.lookup t.slot).isSome then
    (maskSlots.lookup t.slot).map fun m => .project (.bitMask m) []
  else
    (liftDropped dropped breads breads.length t).map .free

theorem abstractAtElem_eq {ls : HeapLinks.Links} {dropped : Nat → Bool}
    {breads : List (Nat × String × Nat)} {r : Nat} {lenSlots : List Nat}
    {maskSlots : List (Nat × Nat)}
    {elemLs : List (Option Nat)} {i : Nat} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) (hbr : ∀ g ∈ breads, g ∈ bridgeReads ls)
    (hlt : i < elemLs.length)
    (hpres : ∀ l, elemLs[i]? = some (some l) → h[l]? = some (ρ r))
    (hhole : elemLs[i]? = some none → ρ r = .undef)
    (hlen : ∀ n ∈ lenSlots, termValue ε ρ h (.value n) = termValue ε ρ h (.length r))
    (hmask : ∀ s m, maskSlots.lookup s = some m → termValue ε ρ h (.value s) = termValue ε ρ h (.now (.bitMask m) r []))
    {t : Term} {b : Bound} (hab : abstractAtElem r lenSlots maskSlots dropped breads t = some b) :
    boundValue ε ρ h elemLs i b = termValue ε ρ h t := by
  have hproj : ∀ k p, boundValue ε ρ h elemLs i (.project k p) = termValue ε ρ h (.now k r p) := by
    intro k p
    simp only [boundValue]
    cases hli : elemLs[i]? with
    | none => simp at hli; omega
    | some o =>
      cases o with
      | none =>
        simp only [termValue, termAt, Bool.false_eq_true, ite_false, hhole hli]
        cases k <;> cases p <;> rfl
      | some l =>
        simp only [hpres l hli, Option.bind_some, termValue, termAt, Bool.false_eq_true, ite_false]
  unfold abstractAtElem at hab
  split at hab
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    obtain ⟨hne, hsr⟩ := hcond
    obtain ⟨k, s, p, ae⟩ := t
    simp only at hne hsr; subst hne; subst hsr
    cases k with
    | value =>
      cases p with
      | nil =>
        simp only [Option.some.injEq] at hab; subst hab
        simp only [boundValue, elementInt, termValue, termAt, Bool.false_eq_true, ite_false, readPath, Option.bind_some,
          kindValue]
        cases hli : elemLs[i]? with
        | none => simp at hli; omega
        | some o =>
          cases o with
          | none => rw [hhole hli]; rfl
          | some l => simp only [hpres l hli, Option.bind_some]
      | cons f q =>
        simp only [Option.some.injEq] at hab; subst hab
        exact hproj .value (f :: q)
    | length | view | strLength | bitMask _ =>
      simp only [Option.some.injEq] at hab; subst hab
      exact hproj _ p
  · split at hab
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff, List.contains_iff_mem] at hcond
      obtain ⟨⟨⟨hne, hk⟩, hp⟩, hmem⟩ := hcond
      cases hab
      obtain ⟨k, s, p, ae⟩ := t
      simp only at hne hk hp hmem; subst hne; subst hk; subst hp
      rw [hproj .length []]
      exact (hlen s hmem).symm
    · split at hab
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at hcond
        obtain ⟨⟨⟨hne, hk⟩, hp⟩, _⟩ := hcond
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hab
        obtain ⟨k, s, p, ae⟩ := t
        simp only at hne hk hp hm; subst hne; subst hk; subst hp
        rw [hproj (.bitMask m) []]
        exact (hmask s m hm).symm
      · obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp hab
        exact liftDropped_eq hl hbr _ t t' ht'

/-- Match an unconditional linear inequality `ms - (r & mask) ≤ 0` on slot `r`. -/
def matchMaskLe (r : Nat) : IndexFact → Option (Nat × Nat)
  | .linear (.le [(t1, 1), (t2, -1)] 0) =>
    if !t1.atEntry && t1.kind == .value && t1.path.isEmpty &&
       !t2.atEntry && t2.path.isEmpty && t2.slot == r then
      match t2.kind with
      | .bitMask mask => some (t1.slot, mask)
      | _ => none
    else none
  | _ => none

def Bound.isDirectProj : Bound → Bool
  | .elem | .project _ [] => true
  | _ => false

/-- Match an unconditional `atIndex s p idx none (bd - ms <= 0)` linking a direct
element projection `bd` to a dropped integer slot `ms`. -/
def matchAtIndexSlotEq (dropped : Nat → Bool) : IndexFact → Option (Nat × List String × IndexShift × Bound × Nat)
  | .atIndex s p idx none (.atom (.le [(bd, 1), (.free t, -1)] 0)) =>
    if !t.atEntry && t.kind == .value && t.path.isEmpty && dropped t.slot && bd.isDirectProj then
      some (s, p, idx, bd, t.slot)
    else none
  | _ => none

/-- Lift every term of an `IndexShift` past dropped slots via `liftDropped`. -/
def liftDroppedShift (dropped : Nat → Bool) (reads : List (Nat × String × Nat)) (n : Nat) (sh : IndexShift) : Option IndexShift := do
  let ts ← sh.terms.mapM fun (t, c) => (liftDropped dropped reads n t).map (·, c)
  pure ⟨ts, sh.offset⟩

theorem liftDroppedShift_eval {ls : HeapLinks.Links} {dropped : Nat → Bool} {reads : List (Nat × String × Nat)}
    {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h) (hr : ∀ g ∈ reads, g ∈ bridgeReads ls)
    {n : Nat} {sh sh' : IndexShift} (hsh : liftDroppedShift dropped reads n sh = some sh') (i : Nat) :
    sh'.eval ε ρ h i = sh.eval ε ρ h i := by
  simp only [liftDroppedShift, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hsh
  obtain ⟨ts', hts', rfl⟩ := hsh
  have hpair : ∀ {a b : Linear.Form Term},
      a.mapM (fun (t, c) => (liftDropped dropped reads n t).map (·, c)) = some b →
      (b.all fun p => (termValue ε ρ h p.1).isSome) = (a.all fun p => (termValue ε ρ h p.1).isSome) ∧
      Linear.Form.eval (termValuation ε ρ h) b = Linear.Form.eval (termValuation ε ρ h) a := by
    intro a
    induction a with
    | nil =>
      intro b h0
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h0; subst h0
      simp [Linear.Form.eval]
    | cons hd tl ih =>
      intro b h0
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h0
      obtain ⟨_, ⟨t', ht', rfl⟩, tl', htl', rfl⟩ := h0
      obtain ⟨h1, h2⟩ := ih htl'
      simp only [List.all_cons, Linear.Form.eval, termValuation, liftDropped_eq hl hr n hd.1 t' ht', h1, h2, and_self]
  obtain ⟨h1, h2⟩ := hpair hts'
  simp only [IndexShift.eval, h1, h2]

/-- Indexed-element facts restated across dropped slots: existing `atIndex`
atoms naming a dropped slot lifted through reads, and linear (or singly guarded
linear) atoms mentioning a dropped element slot `r` (`element r x j`) restated
as `atIndex` over `x`'s lifted path and `j`'s lifted index. -/
def restateAtIndex (ls : HeapLinks.Links) (dropped : Nat → Bool) (as : List IndexAtom) : List IndexAtom :=
  let preads := (plainReads ls).filter fun g => dropped g.2.2
  let breads := (bridgeReads ls).filter fun g => dropped g.2.2
  let lifted : List IndexAtom :=
    if preads.isEmpty && breads.isEmpty then [] else
    as.filterMap fun a => if a.cond.isNone then match a.fact with
      | .atIndex s p idx g body =>
        if dropped s || idx.slots.any dropped || body.vars.any (fun b => b.slots.any dropped) then do
          let (s', p') ← liftPath dropped preads preads.length (s, p)
          let idx' ← liftDroppedShift dropped breads breads.length idx
          let body' ← body.mapVars fun
            | .free t => (liftDropped dropped breads breads.length t).map .free
            | b => some b
          pure { fact := .atIndex s' p' idx' g body' }
        else none
      | _ => none
      else none
  let elems := as.filterMap fun a => if a.cond.isNone then match a.fact with
    | .element r x jIdx => if dropped r then some (r, x, jIdx) else none
    | _ => none
    else none
  let introduced : List IndexAtom :=
    if elems.isEmpty then [] else
    elems.flatMap fun (r, x, jIdx) =>
      match liftPath dropped preads preads.length (x, []), liftDroppedShift dropped breads breads.length jIdx with
      | some (x', p'), some idx' =>
        let lenSlots := as.filterMap fun a => if a.cond.isNone then match a.fact with
          | .length r' n => if r' == r then some n else none
          | _ => none
          else none
        let maskSlots : List (Nat × Nat) := as.filterMap fun a => if a.cond.isNone then
          match matchMaskLe r a.fact with
          | some (ms, mask) =>
            if as.any (fun b => b.cond.isNone &&
                b.fact == .linear (.le [(.value ms, -1), (.now (.bitMask mask) r [], 1)] 0))
            then some (ms, mask) else none
          | none => none
          else none
        let mentionsR (t : Term) : Bool :=
          (!t.atEntry && t.slot == r) ||
            (!t.atEntry && t.kind == .value && t.path.isEmpty &&
              (lenSlots.contains t.slot || (maskSlots.lookup t.slot).isSome))
        let maskLinks : List IndexAtom := maskSlots.flatMap fun (ms, mask) =>
          if ms != r then
            [{ fact := .atIndex x' p' idx' none (.atom (.le [(.project (.bitMask mask) [], 1), (.free (.value ms), -1)] 0)) },
             { fact := .atIndex x' p' idx' none (.atom (.le [(.free (.value ms), 1), (.project (.bitMask mask) [], -1)] 0)) }]
          else []
        let facts := as.filterMap fun a => if a.cond.isNone then match a.fact with
          | .linear F =>
            if F.vars.any mentionsR then
              (F.mapVars (abstractAtElem r lenSlots maskSlots dropped breads)).map fun F' =>
                { fact := .atIndex x' p' idx' none (.atom F') }
            else none
          | .guarded s [] g (.linear F) =>
            if s == r && F.vars.any mentionsR then
              (F.mapVars (abstractAtElem r lenSlots maskSlots dropped breads)).map fun F' =>
                { fact := .atIndex x' p' idx' (some g) (.atom F') }
            else none
          | _ => none
          else none
        maskLinks ++ facts
      | _, _ => []
  let liftedElems : List IndexAtom :=
    if preads.isEmpty then [] else
    as.flatMap fun a => if a.cond.isNone then match a.fact with
      | .element r x j =>
        if dropped x && !dropped r && intSlot as r then
          match liftPath dropped preads preads.length (x, []), liftDroppedShift dropped breads breads.length j with
          | some (x', p'), some idx' =>
            [{ fact := .atIndex x' p' idx' none (.atom (.le [(.elem, 1), (.free (.value r), -1)] 0)) },
             { fact := .atIndex x' p' idx' none (.atom (.le [(.free (.value r), 1), (.elem, -1)] 0)) }]
          | _, _ => []
        else []
      | _ => []
      else []
  let substLinks : List IndexAtom :=
    as.flatMap fun a => if a.cond.isNone then
      match matchAtIndexSlotEq dropped a.fact with
      | some (s, p, idx, bd, ms) =>
        if !dropped s && !idx.slots.any dropped &&
           as.any (fun b => b.cond.isNone &&
             b.fact == .atIndex s p idx none (.atom (.le [(.free (.value ms), 1), (bd, -1)] 0))) then
          as.filterMap fun bf => match bf.fact with
            | .linear F =>
              if !(bf.cond.any dropped) && F.vars.contains (.value ms) then
                (F.mapVars fun t =>
                  if t == .value ms then some bd
                  else if t.slots.any dropped then none
                  else some (.free t)).map fun F' =>
                    { fact := .atIndex s p idx none (.atom F'), cond := bf.cond, negated := bf.negated }
              else none
            | _ => none
        else []
      | none => []
      else []
  lifted ++ introduced ++ liftedElems ++ substLinks

theorem restateAtIndex_holds {ls : HeapLinks.Links} {dropped : Nat → Bool} {as : List IndexAtom} {ρ h}
    (hl : HeapLinks.Holds ls ρ h) (he : IndexHolds ε as ρ h) : IndexHolds ε (restateAtIndex ls dropped as) ρ h := by
  intro a ha hcondA
  simp only [restateAtIndex, List.mem_append] at ha
  have hpr : ∀ g ∈ (plainReads ls).filter (fun g => dropped g.2.2), g ∈ plainReads ls :=
    fun g hg => (List.mem_filter.mp hg).1
  have hbr : ∀ g ∈ (bridgeReads ls).filter (fun g => dropped g.2.2), g ∈ bridgeReads ls :=
    fun g hg => (List.mem_filter.mp hg).1
  rcases ha with ((ha | ha) | ha) | ha
  · split at ha
    · cases ha
    · obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
      split at hab
      · rename_i hcn
        have hbh := he b hb fun c hc => by rw [Option.isNone_iff_eq_none.mp hcn] at hc; cases hc
        split at hab
        · rename_i s p idx g body hf
          split at hab
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hab
            obtain ⟨⟨s', p'⟩, hsp, idx', hidx, body', hbody, rfl⟩ := hab
            rw [hf] at hbh
            obtain ⟨w, sto, elemLs, i, hw, hsto, hls, hi, hlt, hrest⟩ := hbh
            have hB : body.HoldsAt (boundValue ε ρ h elemLs i) → body'.HoldsAt (boundValue ε ρ h elemLs i) := fun h0 => by
              refine (LinearClause.holdsAt_mapVars hbody fun x _ y hy => ?_).mpr h0
              cases x with
              | free t =>
                obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp hy
                exact liftDropped_eq hl hbr _ t t' ht'
              | index | elem | offset _ | project _ _ | parallel _ _ _ _ _ => cases hy; rfl
            refine ⟨w, sto, elemLs, i, ?_, hsto, hls, ?_, hlt, ?_⟩
            · rw [liftPath_eq hl hpr _ _ _ _ _ hsp]; exact hw
            · rw [liftDroppedShift_eval hl hbr hidx]; exact hi
            · cases g with
              | none => exact hB hrest
              | some _ => exact hrest.imp id (Or.imp id hB)
          · cases hab
        · cases hab
      · cases hab
  · split at ha
    · cases ha
    · obtain ⟨⟨r0, x0, j0⟩, hmem, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨be, hbe, hbem⟩ := List.mem_filterMap.mp hmem
      split at hbem
      · rename_i hcen
        split at hbem
        · rename_i r x jIdx hfe
          split at hbem
          · simp only [Option.some.injEq, Prod.mk.injEq] at hbem
            obtain ⟨rfl, rfl, rfl⟩ := hbem
            have hel := he be hbe fun c hc => by rw [Option.isNone_iff_eq_none.mp hcen] at hc; cases hc
            rw [hfe] at hel
            obtain ⟨sto, elemLs, i, hsto, hls, hj, hlt, hpres, hhole⟩ := hel
            have hlen : ∀ n ∈ as.filterMap (fun a => if a.cond.isNone then match a.fact with
                | .length r' n => if r' == r then some n else none
                | _ => none
                else none), termValue ε ρ h (.value n) = termValue ε ρ h (.length r) := by
              intro n hn
              obtain ⟨bl, hbl, hblm⟩ := List.mem_filterMap.mp hn
              split at hblm
              · rename_i hcl
                split at hblm
                · rename_i r' n' hfl
                  split at hblm
                  · rename_i hrr
                    simp only [Option.some.injEq] at hblm; subst hblm
                    rw [beq_iff_eq] at hrr; subst hrr
                    have hll := he bl hbl fun c hc => by rw [Option.isNone_iff_eq_none.mp hcl] at hc; cases hc
                    rw [hfl] at hll
                    obtain ⟨s0, ls0, hs0, hls0, hnv, hm0⟩ := hll
                    have hrl : termValue ε ρ h (.length r') = some (ls0.length : Int) := lengthOf_of_spine hs0 hls0 hm0
                    rw [hrl]
                    simp only [termValue_value, hnv, intValue_length hm0]
                  · cases hblm
                · cases hblm
              · cases hblm
            have hmaskMem : ∀ s m, (s, m) ∈ as.filterMap (fun a => if a.cond.isNone then
                match matchMaskLe r a.fact with
                | some (ms, mask) =>
                  if as.any (fun b => b.cond.isNone &&
                      b.fact == .linear (.le [(.value ms, -1), (.now (.bitMask mask) r [], 1)] 0))
                  then some (ms, mask) else none
                | none => none
                else none) →
                ∃ z, termValue ε ρ h (.value s) = some z ∧ termValue ε ρ h (.now (.bitMask m) r []) = some z := by
              intro s m hmem
              obtain ⟨b1, hb1, hb1m⟩ := List.mem_filterMap.mp hmem
              split at hb1m
              · rename_i hc1
                cases hm1 : matchMaskLe r b1.fact with
                | none => simp [hm1] at hb1m
                | some q1 =>
                  obtain ⟨ms, mask⟩ := q1
                  simp only [hm1] at hb1m
                  split at hb1m
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hb1m
                    obtain ⟨rfl, rfl⟩ := hb1m
                    have hf1 : b1.fact = .linear (.le [(.value ms, 1), (.now (.bitMask mask) r [], -1)] 0) := by
                      unfold matchMaskLe at hm1
                      split at hm1
                      · rename_i t1 t2 hf1'
                        split at hm1
                        · rename_i hts
                          cases ht2k : t2.kind <;> rw [ht2k] at hm1 <;> simp at hm1
                          rename_i mask'
                          obtain ⟨rfl, rfl⟩ := hm1
                          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at hts
                          obtain ⟨⟨⟨⟨⟨ht1e, ht1k⟩, ht1p⟩, ht2e⟩, ht2p⟩, ht2s⟩ := hts
                          have ht1_eq : t1 = .value t1.slot := by
                            cases t1; simp only at ht1e ht1k ht1p; subst ht1e; subst ht1k; subst ht1p; rfl
                          have ht2_eq : t2 = .now (.bitMask mask') r [] := by
                            cases t2; simp only at ht2e ht2p ht2s ht2k; subst ht2e; subst ht2p; subst ht2s; subst ht2k; rfl
                          rw [hf1', ht2_eq]
                          conv => lhs; rw [ht1_eq]
                        · cases hm1
                      · cases hm1
                    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
                    obtain ⟨b2, hb2, hc2, hf2⟩ := hcond
                    have h1 := he b1 hb1 fun c hc => by rw [Option.isNone_iff_eq_none.mp hc1] at hc; cases hc
                    have h2 := he b2 hb2 fun c hc => by rw [Option.isNone_iff_eq_none.mp hc2] at hc; cases hc
                    rw [hf1] at h1; rw [hf2] at h2
                    obtain ⟨z1, hz1⟩ := Option.isSome_iff_exists.mp (h1.1 (.value ms) (by simp [Linear.Fact.vars]))
                    obtain ⟨z2, hz2⟩ := Option.isSome_iff_exists.mp (h1.1 (.now (.bitMask mask) r []) (by simp [Linear.Fact.vars]))
                    have hl1 := h1.2
                    have hl2 := h2.2
                    simp only [Linear.Fact.Holds, Linear.Form.eval, termValuation, hz1, hz2, Option.getD_some] at hl1 hl2
                    exact ⟨z1, hz1, by rw [hz2]; congr 1; omega⟩
                  · cases hb1m
              · cases hb1m
            have hmask : ∀ s m, (as.filterMap (fun a => if a.cond.isNone then
                match matchMaskLe r a.fact with
                | some (ms, mask) =>
                  if as.any (fun b => b.cond.isNone &&
                      b.fact == .linear (.le [(.value ms, -1), (.now (.bitMask mask) r [], 1)] 0))
                  then some (ms, mask) else none
                | none => none
                else none)).lookup s = some m →
                termValue ε ρ h (.value s) = termValue ε ρ h (.now (.bitMask m) r []) := by
              intro s m hlk
              have hmem : (s, m) ∈ as.filterMap (fun a => if a.cond.isNone then
                  match matchMaskLe r a.fact with
                  | some (ms, mask) =>
                    if as.any (fun b => b.cond.isNone &&
                        b.fact == .linear (.le [(.value ms, -1), (.now (.bitMask mask) r [], 1)] 0))
                    then some (ms, mask) else none
                  | none => none
                  else none) := by
                clear hlen hmaskMem
                generalize as.filterMap _ = ps at hlk ⊢
                induction ps with
                | nil => simp at hlk
                | cons p ps ih =>
                  simp only [List.lookup] at hlk
                  split at hlk
                  · rename_i heq; simp only [Option.some.injEq] at hlk; subst hlk
                    have : s = p.1 := beq_iff_eq.mp heq
                    subst this; exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih hlk)
              obtain ⟨z, hz1, hz2⟩ := hmaskMem s m hmem
              rw [hz1, hz2]
            split at ha
            · rename_i x' p' idx' hxp hidx
              have hji : idx'.eval ε ρ h 0 = some i := by
                rw [liftDroppedShift_eval hl hbr hidx]; exact hj
              have hread : readPath h (ρ x') p' = some (ρ x) := by
                rw [liftPath_eq hl hpr _ _ _ _ _ hxp]; rfl
              rcases List.mem_append.mp ha with hml | ha
              · obtain ⟨⟨ms, mask⟩, hmsm, hml⟩ := List.mem_flatMap.mp hml
                split at hml
                · obtain ⟨z, hz1, hz2⟩ := hmaskMem ms mask hmsm
                  have hproj : boundValue ε ρ h elemLs i (.project (.bitMask mask) []) = some z := by
                    simp only [boundValue]
                    cases hli : elemLs[i]? with
                    | none => exact absurd (List.getElem?_eq_none_iff.mp hli) (by omega)
                    | some o =>
                      cases o with
                      | none =>
                        have hru := hhole hli
                        simp [termValue, termAt, readPath, kindValue, bitMaskOf, hru] at hz2
                      | some l =>
                        simp only [hpres l hli, Option.bind_some]
                        simpa [Term.now, termValue, termAt, readPath] using hz2
                  have hfree : boundValue ε ρ h elemLs i (.free (.value ms)) = some z := by
                    simpa [boundValue] using hz1
                  rcases List.mem_cons.mp hml with rfl | hml
                  · refine ⟨ρ x, sto, elemLs, i, hread, hsto, hls, hji, hlt, fun y hy => ?_,
                      by simp only [Linear.Fact.Holds, Linear.Form.eval, hproj, hfree, Option.getD_some]; omega⟩
                    simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
                    rcases hy with rfl | rfl <;> simp [hproj, hfree]
                  · simp only [List.mem_singleton] at hml; subst hml
                    refine ⟨ρ x, sto, elemLs, i, hread, hsto, hls, hji, hlt, fun y hy => ?_,
                      by simp only [Linear.Fact.Holds, Linear.Form.eval, hproj, hfree, Option.getD_some]; omega⟩
                    simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
                    rcases hy with rfl | rfl <;> simp [hproj, hfree]
                · cases hml
              · obtain ⟨ba, hba, hab⟩ := List.mem_filterMap.mp ha
                split at hab
                · rename_i hca
                  have hbah := he ba hba fun c hc => by rw [Option.isNone_iff_eq_none.mp hca] at hc; cases hc
                  split at hab
                  · rename_i F hfa
                    split at hab
                    · obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp hab
                      rw [hfa] at hbah
                      refine ⟨ρ x, sto, elemLs, i, hread, hsto, hls, hji, hlt, ?_⟩
                      refine ⟨fun y hy => ?_, (Linear.Fact.holds_mapVars hF' fun t _ b hb => ?_).mpr hbah.2⟩
                      · obtain ⟨t, ht, htb⟩ := Linear.Fact.mapVars_vars hF' y hy
                        rw [abstractAtElem_eq hl hbr hlt hpres hhole hlen hmask htb]
                        exact hbah.1 t ht
                      · simp only [abstractAtElem_eq hl hbr hlt hpres hhole hlen hmask hb, termValuation]
                    · cases hab
                  · rename_i s g F hfa
                    split at hab
                    · rename_i hcond
                      obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp hab
                      have hsr : s = r := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).1
                      subst hsr
                      rw [hfa] at hbah
                      obtain ⟨v, hv, hor⟩ := hbah
                      simp only [readGuard, Option.some.injEq] at hv; subst hv
                      refine ⟨ρ x, sto, elemLs, i, hread, hsto, hls, hji, hlt, ?_⟩
                      rcases hor with htag | hlin
                      · cases hli : elemLs[i]? with
                        | none => simp at hli; omega
                        | some o =>
                          cases o with
                          | none =>
                            have hru := hhole hli
                            rw [hru] at htag
                            exact .inr (.inl ⟨rfl, htag⟩)
                          | some l =>
                            exact .inl ⟨l, ρ s, rfl, hpres l hli, htag⟩
                      · refine .inr (.inr ⟨fun y hy => ?_, (Linear.Fact.holds_mapVars hF' fun t _ b hb => ?_).mpr hlin.2⟩)
                        · obtain ⟨t, ht, htb⟩ := Linear.Fact.mapVars_vars hF' y hy
                          rw [abstractAtElem_eq hl hbr hlt hpres hhole hlen hmask htb]
                          exact hlin.1 t ht
                        · simp only [abstractAtElem_eq hl hbr hlt hpres hhole hlen hmask hb, termValuation]
                    · cases hab
                  · cases hab
                · cases hab
            · cases ha
          · cases hbem
        · cases hbem
      · cases hbem
  · split at ha
    · cases ha
    · obtain ⟨be, hbe, ha⟩ := List.mem_flatMap.mp ha
      split at ha
      · rename_i hcen
        split at ha
        · rename_i r x j hfe
          split at ha
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            have hint := hcond.2
            have hel := he be hbe fun c hc => by rw [Option.isNone_iff_eq_none.mp hcen] at hc; cases hc
            rw [hfe] at hel
            obtain ⟨sto, elemLs, i, hsto, hls, hj, hlt, hpres, hhole⟩ := hel
            obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (intSlot_sound he hint)
            have helem : boundValue ε ρ h elemLs i .elem = some z := by
              simp only [boundValue, elementInt]
              cases hli : elemLs[i]? with
              | none => exact absurd (List.getElem?_eq_none_iff.mp hli) (by omega)
              | some o =>
                cases o with
                | none =>
                  have hru := hhole hli
                  rw [hru] at hz; simp [intValue] at hz
                | some l =>
                  simp only [hpres l hli, Option.bind_some, hz]
            have hfree : boundValue ε ρ h elemLs i (.free (.value r)) = some z := by
              simpa [boundValue, termValue_value] using hz
            split at ha
            · rename_i x' p' idx' hxp hidx
              have hji : idx'.eval ε ρ h 0 = some i := by
                rw [liftDroppedShift_eval hl hbr hidx]; exact hj
              have hread : readPath h (ρ x') p' = some (ρ x) := by
                rw [liftPath_eq hl hpr _ _ _ _ _ hxp]; rfl
              rcases List.mem_cons.mp ha with rfl | ha
              · refine ⟨ρ x, sto, elemLs, i, hread, hsto, hls, hji, hlt, fun y hy => ?_,
                  by simp only [Linear.Fact.Holds, Linear.Form.eval, helem, hfree, Option.getD_some]; omega⟩
                simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl <;> simp [helem, hfree]
              · simp only [List.mem_singleton] at ha; subst ha
                refine ⟨ρ x, sto, elemLs, i, hread, hsto, hls, hji, hlt, fun y hy => ?_,
                  by simp only [Linear.Fact.Holds, Linear.Form.eval, helem, hfree, Option.getD_some]; omega⟩
                simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | rfl <;> simp [helem, hfree]
            · cases ha
          · cases ha
        · cases ha
      · cases ha
  · obtain ⟨b1, hb1, ha⟩ := List.mem_flatMap.mp ha
    split at ha
    · rename_i hc1
      cases hm1 : matchAtIndexSlotEq dropped b1.fact with
      | none => simp [hm1] at ha
      | some q =>
        obtain ⟨s, p, idx, bd, ms⟩ := q
        simp only [hm1] at ha
        split at ha
        · rename_i hcond
          simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨_, _⟩, b2, hb2, hc2, hf2⟩ := hcond
          have hf1 : b1.fact = .atIndex s p idx none (.atom (.le [(bd, 1), (.free (.value ms), -1)] 0)) := by
            unfold matchAtIndexSlotEq at hm1
            split at hm1
            · rename_i s' p' idx' bd' t' hfeq
              split at hm1
              · rename_i hts
                simp only [Option.some.injEq, Prod.mk.injEq] at hm1
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm1
                simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at hts
                obtain ⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, _⟩, _⟩ := hts
                have ht_eq : t' = .value t'.slot := by
                  cases t'; simp only at ht1 ht2 ht3; subst ht1; subst ht2; subst ht3; rfl
                rw [hfeq]; conv => lhs; rw [ht_eq]
              · cases hm1
            · cases hm1
          have h1 := he b1 hb1 fun c hc => by rw [Option.isNone_iff_eq_none.mp hc1] at hc; cases hc
          have h2 := he b2 hb2 fun c hc => by rw [Option.isNone_iff_eq_none.mp hc2] at hc; cases hc
          rw [hf1] at h1; rw [hf2] at h2
          obtain ⟨w, sto, elemLs, i, hw, hsto, hls, hi, hlt, hbd1⟩ := h1
          obtain ⟨w2, sto2, elemLs2, i2, hw2, hsto2, hls2, hi2, _, hbd2⟩ := h2
          rw [hw] at hw2; cases hw2
          rw [hsto] at hsto2; cases hsto2
          rw [hls] at hls2; cases hls2
          rw [hi] at hi2; cases hi2
          obtain ⟨z1, hz1⟩ := Option.isSome_iff_exists.mp (hbd1.1 bd (by simp [Linear.Fact.vars]))
          obtain ⟨z2, hz2⟩ := Option.isSome_iff_exists.mp (hbd1.1 (.free (.value ms)) (by simp [Linear.Fact.vars]))
          have hle1 := hbd1.2
          have hle2 := hbd2.2
          simp only [Linear.Fact.Holds, Linear.Form.eval, hz1, hz2, Option.getD_some] at hle1 hle2
          have hbdEq : boundValue ε ρ h elemLs i bd = termValue ε ρ h (.value ms) := by
            rw [hz1]; simpa [boundValue] using (show some z1 = some z2 by congr 1; omega).trans hz2.symm
          obtain ⟨bf, hbf, ha⟩ := List.mem_filterMap.mp ha
          split at ha
          · rename_i F hff
            split at ha
            · obtain ⟨F', hF', rfl⟩ := Option.map_eq_some_iff.mp ha
              have hfh := he bf hbf hcondA
              rw [hff] at hfh
              have hmap : ∀ t b, (if t == .value ms then some bd else if t.slots.any dropped then none else some (.free t)) = some b →
                  boundValue ε ρ h elemLs i b = termValue ε ρ h t := by
                intro t b htb
                split at htb
                · rename_i heq; cases htb; rw [beq_iff_eq.mp heq]; exact hbdEq
                · split at htb
                  · cases htb
                  · cases htb; rfl
              refine ⟨w, sto, elemLs, i, hw, hsto, hls, hi, hlt, fun y hy => ?_,
                (Linear.Fact.holds_mapVars hF' fun t _ b hb => by simp only [hmap t b hb, termValuation]).mpr hfh.2⟩
              obtain ⟨t, ht, htb⟩ := Linear.Fact.mapVars_vars hF' y hy
              rw [hmap t y htb]
              exact hfh.1 t ht
            · cases ha
          · cases ha
        · cases ha
    · cases ha

/-- Lift an element guard target past dropped slots via `liftPath` and `liftDroppedShift`. -/
def liftDroppedTarget (dropped : Nat → Bool) (preads breads : List (Nat × String × Nat)) :
    ElemTarget → Option ElemTarget
  | .self ep => some (.self ep)
  | .parallel s p sh ep => do
    let (s', p') ← liftPath dropped preads preads.length (s, p)
    let sh' ← liftDroppedShift dropped breads breads.length sh
    pure (.parallel s' p' sh' ep)

/-- Lift a quantified body variable past dropped slots via `liftPath`, `liftDroppedShift`,
and `liftDropped`. -/
def liftDroppedBound (dropped : Nat → Bool) (preads breads : List (Nat × String × Nat)) :
    Bound → Option Bound
  | .parallel s p sh k ep => do
    let (s', p') ← liftPath dropped preads preads.length (s, p)
    let sh' ← liftDroppedShift dropped breads breads.length sh
    pure (.parallel s' p' sh' k ep)
  | .free t => (liftDropped dropped breads breads.length t).map .free
  | b => some b

/-- Lift a quantified body clause past dropped slots. -/
def liftDroppedBodyClause (dropped : Nat → Bool) (preads breads : List (Nat × String × Nat)) :
    BodyClause → Option BodyClause
  | .clause c => (c.mapVars (liftDroppedBound dropped preads breads)).map .clause
  | .guarded t g b => do
    let t' ← liftDroppedTarget dropped preads breads t
    let b' ← liftDroppedBodyClause dropped preads breads b
    pure (.guarded t' g b')
  | .either a b => do
    let a' ← liftDroppedBodyClause dropped preads breads a
    let b' ← liftDroppedBodyClause dropped preads breads b
    pure (.either a' b')

/-- Lift an interval bound's term past dropped slots via `liftDropped`. -/
def liftDroppedIndexBound (dropped : Nat → Bool) (breads : List (Nat × String × Nat)) (b : IndexBound) :
    Option IndexBound :=
  match b.base with
  | none => some b
  | some t => (liftDropped dropped breads breads.length t).map fun t' => { b with base := some t' }

theorem liftDroppedIndexBound_eval {ls : HeapLinks.Links} {dropped : Nat → Bool}
    {breads : List (Nat × String × Nat)} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) (hb : ∀ g ∈ breads, g ∈ bridgeReads ls)
    {b b' : IndexBound} (hbb : liftDroppedIndexBound dropped breads b = some b') :
    b'.eval ε ρ h = b.eval ε ρ h := by
  obtain ⟨base, off⟩ := b
  cases base with
  | none => simp only [liftDroppedIndexBound, Option.some.injEq] at hbb; subst hbb; rfl
  | some t =>
    simp only [liftDroppedIndexBound, Option.map_eq_some_iff] at hbb
    obtain ⟨t', ht', rfl⟩ := hbb
    simp only [IndexBound.eval, liftDropped_eq hl hb _ t t' ht']

theorem liftDroppedTarget_read {ls : HeapLinks.Links} {dropped : Nat → Bool}
    {preads breads : List (Nat × String × Nat)} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) (hp : ∀ g ∈ preads, g ∈ plainReads ls)
    (hb : ∀ g ∈ breads, g ∈ bridgeReads ls) {entries : List (Option Nat)} {i : Nat}
    {t t' : ElemTarget} (ht : liftDroppedTarget dropped preads breads t = some t') :
    t'.read ε ρ h entries i = t.read ε ρ h entries i ∧ t'.ownElement = t.ownElement := by
  cases t with
  | self ep => cases ht; exact ⟨rfl, rfl⟩
  | parallel s p sh ep =>
    simp only [liftDroppedTarget, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ht
    obtain ⟨⟨s', p'⟩, hsp, sh', hsh, rfl⟩ := ht
    simp only [ElemTarget.read, ElemTarget.ownElement, liftPath_eq hl hp _ _ _ _ _ hsp,
      liftDroppedShift_eval hl hb hsh i, and_self]

theorem liftDroppedBound_eq {ls : HeapLinks.Links} {dropped : Nat → Bool}
    {preads breads : List (Nat × String × Nat)} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) (hp : ∀ g ∈ preads, g ∈ plainReads ls)
    (hb : ∀ g ∈ breads, g ∈ bridgeReads ls) {entries : List (Option Nat)} {i : Nat}
    {x y : Bound} (hxy : liftDroppedBound dropped preads breads x = some y) :
    boundValue ε ρ h entries i y = boundValue ε ρ h entries i x := by
  cases x with
  | parallel s p sh k ep =>
    simp only [liftDroppedBound, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hxy
    obtain ⟨⟨s', p'⟩, hsp, sh', hsh, rfl⟩ := hxy
    simp only [boundValue, liftPath_eq hl hp _ _ _ _ _ hsp, liftDroppedShift_eval hl hb hsh i]
  | free t =>
    obtain ⟨t', ht', rfl⟩ := Option.map_eq_some_iff.mp hxy
    simp only [boundValue, liftDropped_eq hl hb _ t t' ht']
  | index | elem | offset _ | project _ _ => cases hxy; rfl

theorem liftDroppedBodyClause_holds {ls : HeapLinks.Links} {dropped : Nat → Bool}
    {preads breads : List (Nat × String × Nat)} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls ρ h) (hp : ∀ g ∈ preads, g ∈ plainReads ls)
    (hb : ∀ g ∈ breads, g ∈ bridgeReads ls) {entries : List (Option Nat)} {i : Nat} :
    ∀ {B B' : BodyClause}, liftDroppedBodyClause dropped preads breads B = some B' →
      B.HoldsAt ε ρ h entries i → B'.HoldsAt ε ρ h entries i
  | .clause c, _, hB, hH => by
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hB
    exact (LinearClause.holdsAt_mapVars hc' fun x _ y hy => liftDroppedBound_eq hl hp hb hy).mpr hH
  | .guarded t g b, _, hB, hH => by
    simp only [liftDroppedBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hB
    obtain ⟨t', ht', b', hb', rfl⟩ := hB
    obtain ⟨hread, hown⟩ := liftDroppedTarget_read hl hp hb (entries := entries) (i := i) ht'
    rcases hH with ⟨w, hw, hg⟩ | ⟨hpres, hbh⟩
    · exact .inl ⟨w, hread.symm ▸ hw, hg⟩
    · exact .inr ⟨fun hne => let ⟨w, hw⟩ := hpres (hown ▸ hne); ⟨w, hread.symm ▸ hw⟩,
        liftDroppedBodyClause_holds hl hp hb hb' hbh⟩
  | .either a b, _, hB, hH => by
    simp only [liftDroppedBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hB
    obtain ⟨a', ha', b', hb', rfl⟩ := hB
    exact hH.imp (liftDroppedBodyClause_holds hl hp hb ha') (liftDroppedBodyClause_holds hl hp hb hb')

/-- Quantified facts naming a dropped slot, restated where reads give each
dropped slot's value as fields read from a kept slot (`liftPath` / `liftDropped`). -/
def restateEvery (ls : HeapLinks.Links) (dropped : Nat → Bool) (as : List IndexAtom) : List IndexAtom :=
  let preads := (plainReads ls).filter fun g => dropped g.2.2
  let breads := (bridgeReads ls).filter fun g => dropped g.2.2
  if preads.isEmpty && breads.isEmpty then [] else
  as.filterMap fun a => if a.cond.isNone then match a.fact with
    | .every s p start stop body =>
      if a.fact.slots.any dropped then do
        let (s', p') ← liftPath dropped preads preads.length (s, p)
        let start' ← liftDroppedIndexBound dropped breads start
        let stop' ← liftDroppedIndexBound dropped breads stop
        let body' ← body.mapM (liftDroppedBodyClause dropped preads breads)
        pure { fact := .every s' p' start' stop' body' }
      else none
    | _ => none
    else none

theorem restateEvery_holds {ls : HeapLinks.Links} {dropped : Nat → Bool} {as : List IndexAtom} {ρ h}
    (hl : HeapLinks.Holds ls ρ h) (he : IndexHolds ε as ρ h) : IndexHolds ε (restateEvery ls dropped as) ρ h := by
  intro a ha _
  unfold restateEvery at ha
  dsimp only at ha
  split at ha
  · cases ha
  · obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
    have hpr : ∀ g ∈ (plainReads ls).filter (fun g => dropped g.2.2), g ∈ plainReads ls :=
      fun g hg => (List.mem_filter.mp hg).1
    have hbr : ∀ g ∈ (bridgeReads ls).filter (fun g => dropped g.2.2), g ∈ bridgeReads ls :=
      fun g hg => (List.mem_filter.mp hg).1
    split at hab
    · rename_i hn
      have hbh := he b hb fun c hc => by rw [Option.isNone_iff_eq_none.mp hn] at hc; cases hc
      split at hab
      · rename_i s p start stop body hfa
        split at hab
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hab
          obtain ⟨⟨s', p'⟩, hsp, start', hstart, stop', hstop, body', hbody, rfl⟩ := hab
          rw [hfa] at hbh
          obtain ⟨w, sto, ls', m, n, hw, hsto, hls, hm0, hn0, hall⟩ := hbh
          refine ⟨w, sto, ls', m, n, ?_, hsto, hls, ?_, ?_, fun i hlo hi B' hB' => ?_⟩
          · rw [liftPath_eq hl hpr _ _ _ _ _ hsp]; exact hw
          · rw [liftDroppedIndexBound_eval hl hbr hstart]; exact hm0
          · rw [liftDroppedIndexBound_eval hl hbr hstop]; exact hn0
          · have hmem : ∀ {xs ys : List BodyClause}, xs.mapM (liftDroppedBodyClause dropped
                ((plainReads ls).filter fun g => dropped g.2.2) ((bridgeReads ls).filter fun g => dropped g.2.2)) = some ys →
                ∀ y ∈ ys, ∃ x ∈ xs, liftDroppedBodyClause dropped
                  ((plainReads ls).filter fun g => dropped g.2.2) ((bridgeReads ls).filter fun g => dropped g.2.2) x = some y := by
              intro xs
              induction xs with
              | nil => intro ys h; cases h; intro y hy; cases hy
              | cons hd tl ih =>
                intro ys h y hy
                simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
                obtain ⟨hd', hhd, tl', htl, rfl⟩ := h
                rcases List.mem_cons.mp hy with rfl | hy
                · exact ⟨hd, List.mem_cons_self, hhd⟩
                · obtain ⟨x, hx, hxy⟩ := ih htl y hy
                  exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩
            obtain ⟨B, hB, hBB'⟩ := hmem hbody B' hB'
            exact liftDroppedBodyClause_holds hl hpr hbr hBB' (hall i hlo hi B hB)
        · cases hab
      · cases hab
    · cases hab

/-- The spine separations, indexed-element facts, and quantified facts of
unconditional atoms naming a dropped slot, restated where plain reads give the
slot's value as fields read in turn from a kept slot (`liftPath`): a region
fact's slots hold different spines (`regionsApart_spines`), an element read's
linear facts become `atIndex` (`restateAtIndex`), and quantified facts lift
through `restateEvery`. -/
def restateSpines (ls : HeapLinks.Links) (dropped : Nat → Bool) (as : List IndexAtom) : List IndexAtom :=
  let reads := (plainReads ls).filter fun g => dropped g.2.2
  let spines :=
    if reads.isEmpty then [] else
    let lift (a b : Nat × List String) : Option IndexAtom :=
      if dropped a.1 || dropped b.1 then do
        let (x, p) ← liftPath dropped reads reads.length a
        let (y, q) ← liftPath dropped reads reads.length b
        pure { fact := .spineApart x p y q }
      else none
    as.filterMap fun a => if a.cond.isNone then match a.fact with
      | .apart u p w q => lift (u, p) (w, q)
      | .spineApart u p w q => lift (u, p) (w, q)
      | _ => none
      else none
  spines ++ restateAtIndex ls dropped as ++ restateEvery ls dropped as

theorem restateSpines_holds {ls : HeapLinks.Links} {dropped : Nat → Bool} {as : List IndexAtom} {ρ h}
    (hl : HeapLinks.Holds ls ρ h) (he : IndexHolds ε as ρ h) : IndexHolds ε (restateSpines ls dropped as) ρ h := by
  intro a ha hc
  simp only [restateSpines, List.mem_append] at ha
  rcases ha with (ha | ha) | ha
  · split at ha
    · cases ha
    · obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
      have hreads : ∀ g ∈ (plainReads ls).filter (fun g => dropped g.2.2), g ∈ plainReads ls :=
        fun g hg => (List.mem_filter.mp hg).1
      have lift : ∀ (u w : Nat) (p q : List String), PathSpinesApart h (ρ u) p (ρ w) q →
          ∀ c, (if dropped (u, p).1 || dropped (w, q).1 then do
            let (x, p) ← liftPath dropped ((plainReads ls).filter fun g => dropped g.2.2)
              ((plainReads ls).filter fun g => dropped g.2.2).length (u, p)
            let (y, q) ← liftPath dropped ((plainReads ls).filter fun g => dropped g.2.2)
              ((plainReads ls).filter fun g => dropped g.2.2).length (w, q)
            pure ({ fact := .spineApart x p y q } : IndexAtom)
            else none) = some c → c.fact.HoldsAt ε ρ h := by
        intro u w p q hap c hc
        split at hc
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc
          obtain ⟨⟨x, p'⟩, hx, ⟨y, q'⟩, hy, rfl⟩ := hc
          obtain ⟨u', w', hu, hw, hne⟩ := hap
          refine ⟨u', w', ?_, ?_, hne⟩
          · rw [liftPath_eq hl hreads _ _ _ _ _ hx]; exact hu
          · rw [liftPath_eq hl hreads _ _ _ _ _ hy]; exact hw
        · cases hc
      split at hab
      · rename_i hn
        have hbh := he b hb fun c hc => by rw [Option.isNone_iff_eq_none.mp hn] at hc; cases hc
        split at hab
        · rename_i u p w q hf
          rw [hf] at hbh
          obtain ⟨u0, w0, hu0, hw0, hreg⟩ := hbh
          exact lift u w p q ⟨u0, w0, hu0, hw0, regionsApart_spines hreg⟩ a hab
        · rename_i u p w q hf
          rw [hf] at hbh
          exact lift u w p q hbh a hab
        · cases hab
      · cases hab
  · exact restateAtIndex_holds hl he a ha hc
  · exact restateEvery_holds hl he a ha hc

/-- Atoms about slots below the dropped slot 0, restated one lower; an atom
naming slot 0 is first restated on a slot the links relate to it. -/
def dropIndices (ls : HeapLinks.Links) (as : List IndexAtom) : List IndexAtom :=
  let as := eliminateIndices [0] (as ++ restateReads ls (· == 0) as ++ restateSpines ls (· == 0) as)
  let restated := match HeapLinks.neighbors ls 0 with
    | y :: _ => as ++ mapIndices (fun i => some (if i = 0 then y else i)) as
    | [] => as
  mapIndices (fun i => if i = 0 then none else some (i - 1)) restated

theorem dropIndices_holds {ls : HeapLinks.Links} {as : List IndexAtom} {ρ h v}
    (hl : HeapLinks.Holds ls (push v ρ) h) (he : IndexHolds ε as (push v ρ) h) :
    IndexHolds ε (dropIndices ls as) ρ h := by
  have he := eliminateIndices_holds (drop := [0]) (as := as ++ restateReads ls (· == 0) as ++ restateSpines ls (· == 0) as)
    fun a ha => (List.mem_append.mp ha).elim
      (fun ha => (List.mem_append.mp ha).elim (he a) (restateReads_holds hl he a)) (restateSpines_holds hl he a)
  unfold dropIndices
  generalize eliminateIndices [0] (as ++ restateReads ls (· == 0) as ++ restateSpines ls (· == 0) as) = as at he ⊢
  have hr : IndexHolds ε (match HeapLinks.neighbors ls 0 with
      | y :: _ => as ++ mapIndices (fun i => some (if i = 0 then y else i)) as
      | [] => as) (push v ρ) h := by
    split
    · rename_i y _ hn
      have hy : push v ρ y = push v ρ 0 := HeapLinks.neighbors_eq hl (by rw [hn]; simp)
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact he a ha
      · exact mapIndices_holds (fun s t hst => by
          cases hst; split
          · rename_i hs; rw [hs]; exact hy
          · rfl) he a ha
    · exact he
  refine mapIndices_holds (fun s t hst => ?_) hr
  split at hst
  · cases hst
  · cases hst
    obtain ⟨i, rfl⟩ : ∃ i, s = i + 1 := ⟨s - 1, by omega⟩
    rfl

/-- The atoms conditional on the observed slot's class, at the observed answer,
made unconditional. -/
def promoteIndices (ls : HeapLinks.Links) (as : List IndexAtom) (slot : Nat) (q : Bool) : List IndexAtom :=
  as ++ (as.filter fun a => a.negated == !q &&
    a.cond.any fun c => (HeapLinks.aliases ls slot).contains c).map ({ · with cond := none })

theorem promoteIndices_holds {ls : HeapLinks.Links} {as : List IndexAtom} {slot : Nat} {q : Bool} {ρ h}
    (hl : HeapLinks.Holds ls ρ h) (he : IndexHolds ε as ρ h) (ht : tagHolds .truthy (ρ slot) = q) :
    IndexHolds ε (promoteIndices ls as slot q) ρ h := by
  intro a ha hc
  rcases List.mem_append.mp ha with ha | ha
  · exact he a ha hc
  · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨b, ⟨hb, hneg, hcb⟩, rfl⟩ := ha
    refine he b hb fun c hc' => ?_
    rw [hc'] at hcb
    simp only [Option.any_some, List.contains_iff_mem] at hcb
    rw [HeapLinks.aliases_eq hl hcb, ht, hneg]
    cases q <;> rfl

def check (a b : Knowledge) (m : PointClaims.Mapping) : Bool :=
  HeapFacts.check a.cells b.cells m && (HeapFacts.check a.values b.values m &&
    (HeapLinks.check a.links b.links m && (HeapSeparation.check a.separation b.separation m &&
      (elemsCheckBy (fun x => [x]) a.elems b.elems m && indicesCheckBy (fun x => [x]) a.links a.indices b.indices m))))

theorem check_sound {a b m ρ h} (hc : check a b m = true) (ha : Holds a ε ρ h) :
    Holds b ε (PointClaims.mapEnv m ρ) h := by
  simp only [check,Bool.and_eq_true] at hc
  refine ⟨HeapFacts.check_sound hc.1 ha.1,?_,HeapLinks.check_sound hc.2.2.1 ha.2.2.1,
    HeapSeparation.check_sound hc.2.2.2.1 ha.2.2.2.1,
    elemsCheckBy_sound (fun x y hy => by rw [List.mem_singleton.mp hy]) hc.2.2.2.2.1 ha.2.2.2.2.1,
    indicesCheckBy_sound (fun x y hy => by rw [List.mem_singleton.mp hy]) ha.2.2.1 hc.2.2.2.2.2 ha.2.2.2.2.2⟩
  intro f hf
  obtain ⟨g,hg,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc.2.1 f hf)
  simp only [Bool.and_eq_true,beq_iff_eq] at hc
  simpa [PointClaims.mapEnv,hc.1] using ValueSets.ValueSet.le_sound hc.2 (ha.2.1 g hg)

def shift (k : Knowledge) : Knowledge :=
  ⟨HeapFacts.shift k.cells,HeapFacts.shift k.values,HeapLinks.pull k.links (fun i => [i+1]),
    HeapSeparation.shift k.separation, shiftElems k.elems, shiftIndices k.indices⟩

theorem shift_holds {k ρ h v} (hk : Holds k ε ρ h) : Holds (shift k) ε (push v ρ) h := by
  refine ⟨HeapFacts.shift_holds hk.1,?_,?_,HeapSeparation.shift_holds hk.2.2.2.1,shiftElems_holds hk.2.2.2.2.1,
    shiftIndices_holds hk.2.2.2.2.2⟩
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact hk.2.1 g hg
  · apply HeapLinks.pull_holds (pre := fun i => [i+1]) hk.2.2.1
    intro i j hj
    have hj := List.mem_singleton.mp hj
    subst j
    rfl
/-- Effect-only continuations discard the result slot. Facts about it cannot
be transferred into the old environment. -/
def dropFacts (fs : Facts) : Facts :=
  (fs.filter fun f => 0 < f.slot).map fun f => {f with slot := f.slot - 1}

/-- The facts on slot 0 restated on each of its aliases: what the facts of
its class keep when the slot is dropped. -/
def aliasZero (ls : HeapLinks.Links) (fs : Facts) : Facts :=
  fs ++ (fs.filter (·.slot == 0)).flatMap fun f => (HeapLinks.aliases ls 0).map fun y => { f with slot := y }

def dropResult (k : Knowledge) : Knowledge :=
  ⟨dropFacts (aliasZero k.links k.cells),dropFacts (aliasZero k.links k.values),
    HeapLinks.pull (HeapLinks.bridge k.links (· == 0)) (fun i => if i = 0 then [] else [i-1]),
    HeapSeparation.drop (match HeapLinks.neighbors k.links 0 with
      | y :: _ => HeapSeparation.restate k.separation 0 y
      | [] => k.separation), dropElems k.elems, dropIndices k.links k.indices⟩

theorem aliasZero_mem {ls : HeapLinks.Links} {fs : Facts} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {g : Fact} (hg : g ∈ aliasZero ls fs) : ∃ f ∈ fs, ρ g.slot = ρ f.slot ∧ g.contents = f.contents ∧ g.field = f.field := by
  rcases List.mem_append.mp hg with hg | hg
  · exact ⟨g, hg, rfl, rfl, rfl⟩
  · obtain ⟨f, hf, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
    have h0 : f.slot = 0 := by simpa using (List.mem_filter.mp hf).2
    exact ⟨f, (List.mem_filter.mp hf).1, by rw [h0]; exact HeapLinks.aliases_eq hl hy, rfl, rfl⟩

theorem dropResult_holds {k ρ h v} (hk : Holds k ε (push v ρ) h) :
    Holds (dropResult k) ε ρ h := by
  constructor
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have hg := List.mem_filter.mp hg
    have hp : 0 < g.slot := of_decide_eq_true hg.2
    have he : push v ρ g.slot = ρ (g.slot - 1) := by
      cases hs : g.slot with
      | zero => omega
      | succ i => rfl
    obtain ⟨f, hf, hs, hc, hfl⟩ := aliasZero_mem hk.2.2.1 hg.1
    obtain ⟨flds, c, oid, u, hl, hr, hm⟩ := hk.1 f hf
    exact ⟨flds, c, oid, u, by rw [← he, hs]; exact hl, by rw [hfl]; exact hr, by rw [hc]; exact hm⟩
  · constructor
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      have hg := List.mem_filter.mp hg
      have hp : 0 < g.slot := of_decide_eq_true hg.2
      have he : push v ρ g.slot = ρ (g.slot - 1) := by
        cases hs : g.slot with
        | zero => omega
        | succ i => rfl
      obtain ⟨f, hf, hs, hc, -⟩ := aliasZero_mem hk.2.2.1 hg.1
      have := hk.2.1 f hf
      rw [← hs, ← hc, he] at this
      exact this
    have hs : HeapSeparation.Holds (match HeapLinks.neighbors k.links 0 with
        | y :: _ => HeapSeparation.restate k.separation 0 y
        | [] => k.separation) (push v ρ) := by
      split
      · rename_i y _ hn
        exact HeapSeparation.restate_holds (HeapLinks.neighbors_eq hk.2.2.1 (by rw [hn]; simp)) hk.2.2.2.1
      · exact hk.2.2.2.1
    refine ⟨?_, HeapSeparation.drop_holds hs, dropElems_holds hk.2.2.2.2.1,
      dropIndices_holds hk.2.2.1 hk.2.2.2.2.2⟩
    · apply HeapLinks.pull_holds (pre := fun i => if i = 0 then [] else [i-1]) (HeapLinks.bridge_holds hk.2.2.1)
      intro i j hj
      split at hj
      · simp at hj
      · have hj := List.mem_singleton.mp hj
        subst j
        cases i with
        | zero => contradiction
        | succ i => rfl

/-- Project facts along an executable slot map. All runtime aliases selected by
that map are retained, and target slots the map takes from one source slot
are related by alias links (`mapped-alias`); a target slot takes the facts
of every alias of its source slot, so a class keeps its facts when the slot
holding them is not selected. -/
def projectFacts (ls : HeapLinks.Links) (facts : Facts) (m : PointClaims.Mapping) (count : Nat) : Facts :=
  (List.range count).flatMap fun i =>
    let ms := HeapLinks.aliases ls (PointClaims.slot m i)
    (facts.filter fun f => ms.contains f.slot).map fun f => { f with slot := i }

def project (k : Knowledge) (m : PointClaims.Mapping) (count : Nat) : Knowledge :=
  -- The target slots each source slot is mapped to, in increasing order.
  let preimages : Std.HashMap Nat (List Nat) := (List.range count).foldr
    (fun j acc => acc.alter (PointClaims.slot m j) fun js => some (j :: js.getD [])) ∅
  -- Every pair of a group, since `HeapLinks.aliases` reads direct links.
  let pairs : List Nat → HeapLinks.Links := fun js =>
    js.zipIdx.flatMap fun (j, n) => (js.drop (n+1)).map fun r => { cell := j, value := r, alias := true }
  let shared : HeapLinks.Links := preimages.fold (fun acc _ js => match js with
    | _ :: _ :: _ => pairs js ++ acc
    | _ => acc) []
  -- The target slots whose source slots lie in one alias class, each linked
  -- to the first of them: the class keeps its equalities where a chain of
  -- dropped slots joined them, which `bridge`, one dropped slot at a time,
  -- does not span.
  let classLinks : HeapLinks.Links := (HeapLinks.classes k.links).flatMap fun c =>
    match (List.range count).filter fun j => c.contains (PointClaims.slot m j) with
    | first :: rest => rest.map fun r => { cell := first, value := r, alias := true }
    | [] => []
  ⟨projectFacts k.links k.cells m count,projectFacts k.links k.values m count,
    HeapLinks.pull (HeapLinks.bridge (HeapLinks.aliasReads k.links) fun i => (preimages.getD i []).isEmpty)
      (fun i => preimages.getD i []) ++ shared ++ classLinks,
    HeapSeparation.project (HeapLinks.aliases k.links) k.separation m count,
    -- Each target slot takes the atoms of every alias of its source slot,
    -- a condition restated at the first target slot holding it.
    (List.range count).flatMap fun i =>
      let ms := HeapLinks.aliases k.links (PointClaims.slot m i)
      (k.elems.filter fun a => ms.contains a.slot).filterMap fun a => match a.cond with
        | none => some { a with slot := i }
        | some c => ((List.range count).find? fun j =>
            (HeapLinks.aliases k.links (PointClaims.slot m j)).contains c).map fun j =>
              { a with slot := i, cond := some j },
    -- Each slot an index atom names, its condition's included, restated at the
    -- first target slot holding its value.
    -- A slot no target slot holds is first eliminated from the linear facts.
    -- By source slot, the first target slot whose source's aliases hold it.
    let first : Std.HashMap Nat Nat := (List.range count).foldl (fun acc j =>
      (HeapLinks.aliases k.links (PointClaims.slot m j)).foldl (fun acc a =>
        if acc.contains a then acc else acc.insert a j) acc) ∅
    let target := fun s => first.get? s
    let dropped := (linearTerms k.indices).map Term.slot |>.eraseDups.filter fun s => (target s).isNone
    -- A term rooted at a dropped slot is first restated through a read from a
    -- kept slot, where a read link gives one (`restateReads`).
    let indices := k.indices ++ restateReads k.links (fun s => (target s).isNone) k.indices ++
      restateSpines k.links (fun s => (target s).isNone) k.indices
    mapIndices target (eliminateIndices dropped indices)⟩

/-! ## Queries by class

What a knowledge states of a slot's value, or of the read of a field from
it, gathered from every slot `M` gives as holding the slot's value: the
classes of a closure, or a slot's aliases in links that state every pair of
a class. -/

theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

/-- The meet of a nonempty list of value sets. -/
def meetSome : List ValueSets.ValueSet → Option ValueSets.ValueSet
  | [] => none
  | V :: Vs => some (Vs.foldl (fun V W => if V = W then V else V.meet W) V)

theorem meetSome_mem {l : List ValueSets.ValueSet} {V : ValueSets.ValueSet} {v : Tm}
    (h : meetSome l = some V) (hl : ∀ x ∈ l, x.mem v = true) : V.mem v = true := by
  cases l with
  | nil => cases h
  | cons W Ws =>
    cases h
    have hw := hl W (List.mem_cons_self ..)
    have hws : ∀ x ∈ Ws, x.mem v = true := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    clear hl
    induction Ws generalizing W with
    | nil => exact hw
    | cons a Ws ih =>
      simp only [List.foldl_cons]
      refine ih _ ?_ fun x hx => hws x (List.mem_cons_of_mem _ hx)
      split
      · exact hw
      · rw [ValueSets.ValueSet.mem_meet, hw, hws a (List.mem_cons_self ..)]; rfl

/-- The parts of a meet each about the one read from one object: the meet
holds of that read's value. -/
theorem meetSome_read {l : List ValueSets.ValueSet} {V : ValueSets.ValueSet} {o : Tm} {f : PropKey} {h : Heap}
    (hV : meetSome l = some V)
    (hl : ∀ x ∈ l, ∃ flds c oid u, o = .objAt flds c oid ∧ ReadGave flds f h u ∧ x.mem u = true) :
    ∃ flds c oid u, o = .objAt flds c oid ∧ ReadGave flds f h u ∧ V.mem u = true := by
  cases l with
  | nil => cases hV
  | cons W Ws =>
    obtain ⟨flds, c, oid, u, he, hr, -⟩ := hl W (List.mem_cons_self ..)
    refine ⟨flds, c, oid, u, he, hr, meetSome_mem hV fun x hx => ?_⟩
    obtain ⟨flds', c', oid', u', he', hr', hm'⟩ := hl x hx
    rw [he] at he'
    cases he'
    rw [ReadGave.unique hr hr']
    exact hm'

/-- What a knowledge states of the value of slot `s`: the value facts on
the slots `M s`, and the cell facts of each read into them from the slots
of its receiver. -/
def valueBy (a : Knowledge) (M : Nat → List Nat) (s : Nat) : Option ValueSets.ValueSet :=
  let ms := M s
  -- Each receiver and field once: reads restated on every pair of slots of
  -- two classes give one cell.
  let reads := ((a.links.filter fun g => !g.alias && ms.contains g.value).map fun g =>
    ((M g.cell).foldl min g.cell, g.field)).eraseDups
  meetSome ((a.values.filter fun F => ms.contains F.slot).map (·.contents) ++
    reads.flatMap fun (c, f) =>
      let rs := M c
      (a.cells.filter fun F => rs.contains F.slot && F.field == f).map (·.contents) ++
      if a.values.any fun F => rs.contains F.slot && F.contents.omitsKey f then [{ undef := true }] else [])

/-- What a knowledge states of the read of field `f` from slot `s`'s object:
the cell facts on the slots `M s`, the value facts of each read of `f` from
them, and `undefined` where a value fact on `M s` states a plain object
omitting `f`. -/
def cellBy (a : Knowledge) (M : Nat → List Nat) (s : Nat) (f : PropKey) : Option ValueSets.ValueSet :=
  let ms := M s
  -- Each read value's class once, by its least slot.
  let dests := ((a.links.filter fun g => !g.alias && g.field == f && ms.contains g.cell).map fun g =>
    (M g.value).foldl min g.value).eraseDups
  let omitted : List ValueSets.ValueSet :=
    if a.values.any fun F => ms.contains F.slot && F.contents.omitsKey f then [{ undef := true }] else []
  meetSome ((a.cells.filter fun F => ms.contains F.slot && F.field == f).map (·.contents) ++
    dests.flatMap (fun d =>
      let ds := M d
      (a.values.filter fun F => ds.contains F.slot).map (·.contents)) ++
    omitted)

/-- The value a link reads, as a `ReadGave`. -/
theorem link_readGave {g : HeapLinks.Link} {ρ : Env} {h : Heap} (ha : g.alias = false)
    (hh : HeapLinks.Holds [g] ρ h) :
    ∃ flds c oid, ρ g.cell = .objAt flds c oid ∧ ReadGave flds g.field h (ρ g.value) := by
  have := hh g (List.mem_singleton_self g)
  simp only [ha, Bool.false_eq_true, ite_false] at this
  cases ho : g.optional
  · simp only [ho, Bool.false_eq_true, ite_false] at this
    obtain ⟨flds, c, oid, l, he, hl, hv⟩ := this
    exact ⟨flds, c, oid, he, ReadGave.present hl hv⟩
  · simpa [ho] using this

section queries
variable {a : Knowledge} {M : Nat → List Nat} {ρ : Env} {h : Heap}

/-- The least of a slot and slots holding its value holds its value. -/
theorem foldl_min_eq (x : Nat) : ∀ (l : List Nat) (d : Nat), ρ d = ρ x → (∀ y ∈ l, ρ y = ρ x) →
    ρ (l.foldl min d) = ρ x := by
  intro l
  induction l with
  | nil => intro d hd _; exact hd
  | cons y l ih =>
    intro d hd hl
    simp only [List.foldl_cons]
    refine ih _ ?_ fun z hz => hl z (List.mem_cons_of_mem _ hz)
    rcases Nat.le_total d y with hdy | hyd
    · rw [Nat.min_eq_left hdy]; exact hd
    · rw [Nat.min_eq_right hyd]; exact hl y (List.mem_cons_self ..)

theorem valueBy_mem (ha : Holds a ε ρ h) (hs : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {s : Nat} {V : ValueSets.ValueSet}
    (hV : valueBy a M s = some V) : V.mem (ρ s) = true := by
  refine meetSome_mem hV fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hF, hm⟩ := List.mem_filter.mp hF
    rw [← hs s F.slot (List.contains_iff_mem.mp hm)]
    exact ha.2.1 F hF
  · obtain ⟨cf, hcf, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨g, hg, hcf⟩ := List.mem_map.mp (List.mem_eraseDups.mp hcf)
    subst hcf
    obtain ⟨hg, hgs⟩ := List.mem_filter.mp hg
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hgs
    obtain ⟨flds', c', oid', he', hr'⟩ := link_readGave hgs.1 fun x hx => by
      rw [List.mem_singleton.mp hx]; exact ha.2.2.1 g hg
    -- The least slot of the receiver's class holds the receiver's value.
    have hmin : ρ ((M g.cell).foldl min g.cell) = ρ g.cell :=
      foldl_min_eq g.cell _ _ rfl fun y hy => hs g.cell y hy
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hF, hk⟩ := List.mem_filter.mp hF
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hk
      obtain ⟨flds, c, oid, u, he, hr, hm⟩ := ha.1 F hF
      rw [hs _ F.slot hk.1, hmin, he'] at he
      cases he
      rw [hk.2] at hr
      rw [← hs s g.value hgs.2, ← ReadGave.unique hr hr']
      exact hm
    · split at hx
      · rename_i hom
        simp only [List.mem_singleton] at hx
        subst hx
        obtain ⟨F, hF, hk⟩ := List.any_eq_true.mp hom
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hk
        have hv := ha.2.1 F hF
        rw [hs _ F.slot hk.1, hmin] at hv
        obtain ⟨flds, c, oid, he, hlk, hproto⟩ := ValueSets.ValueSet.omitsKey_sound hk.2 hv
        rw [he'] at he
        cases he
        have hr : ReadGave flds' g.field h .undef := by simp [ReadGave, hlk, hproto]
        rw [← hs s g.value hgs.2, ← ReadGave.unique hr hr']
        rfl
      · cases hx

theorem cellBy_holds (ha : Holds a ε ρ h) (hs : ∀ x, ∀ y ∈ M x, ρ y = ρ x) {s : Nat} {f : PropKey}
    {V : ValueSets.ValueSet} (hV : cellBy a M s f = some V) :
    ∃ flds c oid u, ρ s = .objAt flds c oid ∧ ReadGave flds f h u ∧ V.mem u = true := by
  refine meetSome_read hV fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hF, hk⟩ := List.mem_filter.mp hF
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hk
      obtain ⟨flds, c, oid, u, he, hr, hm⟩ := ha.1 F hF
      rw [hs s F.slot hk.1] at he
      rw [hk.2] at hr
      exact ⟨flds, c, oid, u, he, hr, hm⟩
    · obtain ⟨d, hd, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hd)
      obtain ⟨hg, hgs⟩ := List.mem_filter.mp hg
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem] at hgs
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hF, hk⟩ := List.mem_filter.mp hF
      simp only [List.contains_iff_mem] at hk
      obtain ⟨flds, c, oid, he, hr⟩ := link_readGave hgs.1.1 fun x hx => by
        rw [List.mem_singleton.mp hx]; exact ha.2.2.1 g hg
      rw [hs s g.cell hgs.2] at he
      rw [hgs.1.2] at hr
      refine ⟨flds, c, oid, ρ g.value, he, hr, ?_⟩
      have hmin : ρ ((M g.value).foldl min g.value) = ρ g.value :=
        foldl_min_eq g.value _ _ rfl fun y hy => hs g.value y hy
      rw [← hmin, ← hs _ F.slot hk]
      exact ha.2.1 F hF
  · split at hx
    · rename_i hom
      simp only [List.mem_singleton] at hx
      subst hx
      obtain ⟨F, hF, hk⟩ := List.any_eq_true.mp hom
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hk
      have hv := ha.2.1 F hF
      rw [hs s F.slot hk.1] at hv
      obtain ⟨flds, c, oid, he, hlk, hproto⟩ := ValueSets.ValueSet.omitsKey_sound hk.2 hv
      exact ⟨flds, c, oid, .undef, he, by simp [ReadGave, hlk, hproto], rfl⟩
    · cases hx

/-- A slot's aliases hold its value. -/
theorem aliases_class (hl : HeapLinks.Holds a.links ρ h) :
    ∀ x, ∀ y ∈ HeapLinks.aliases a.links x, ρ y = ρ x :=
  fun _ _ hy => HeapLinks.aliases_eq hl hy

end queries

/-- Each cell fact on every alias of its slot: the cells a reader of cells by
slot needs where facts are stored once per class. -/
def aliasCells (k : Knowledge) : Facts :=
  k.cells.flatMap fun F => (HeapLinks.aliases k.links F.slot).map fun y => { F with slot := y }

theorem aliasCells_holds {k : Knowledge} {ρ h} (hk : Holds k ε ρ h) : HeapFacts.Holds (aliasCells k) ρ h := by
  intro F hF
  obtain ⟨G, hG, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hF
  obtain ⟨flds, c, oid, u, he, hr, hm⟩ := hk.1 G hG
  exact ⟨flds, c, oid, u, by rw [HeapLinks.aliases_eq hk.2.2.1 hy]; exact he, hr, hm⟩

/-- Every live property-read link transfers the observed result predicate,
including observations admitting undefined. -/
def linkFacts (k : Knowledge) (slot : Nat) (R : ValueSets.ValueSet) : Facts :=
  (k.links.filter (fun g => !g.alias && g.value == slot)).map
    (fun g => ⟨g.cell,R,g.field⟩)

theorem linkFacts_holds {k slot R ρ h} (hk : Holds k ε ρ h) (hv : R.mem (ρ slot) = true) :
    HeapFacts.Holds (linkFacts k slot R) ρ h := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have hg := List.mem_filter.mp hg
  have hg2 := hg.2
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hg2
  have hl := hk.2.2.1 g hg.1
  simp only [hg2.1,Bool.false_eq_true,ite_false] at hl
  cases ho : g.optional
  · simp only [ho,Bool.false_eq_true,ite_false] at hl
    obtain ⟨flds,c,oid,l,hl,hfd,hh⟩ := hl
    exact ⟨flds,c,oid,ρ g.value,hl,ReadGave.present hfd hh,by simpa [hg2.2] using hv⟩
  · simp only [ho,ite_true] at hl
    obtain ⟨flds,c,oid,hl,hr⟩ := hl
    exact ⟨flds,c,oid,ρ g.value,hl,hr,by simpa [hg2.2] using hv⟩

/-- An observed Boolean outcome refines cells only through current read links.
The ordinary value fact is useful even when no cell link exists. -/
def observeBoolean (k : Knowledge) (slot : Nat) (q : Bool) : Knowledge :=
  let R : ValueSets.ValueSet := if q then { tru := true } else { fls := true }
  ⟨linkFacts k slot R ++ k.cells,⟨slot,R,valueField⟩ :: k.values,k.links,k.separation,
    k.elems ++ (k.elems.filter fun a => a.negated == !q &&
      a.cond.any fun c => (HeapLinks.aliases k.links slot).contains c).map ({ · with cond := none }),
    promoteIndices k.links k.indices slot q⟩

theorem observeBoolean_holds {k slot q ρ h} (hk : Holds k ε ρ h)
    (hq : ρ slot = if q then .tru else .fls) : Holds (observeBoolean k slot q) ε ρ h := by
  have hv : (if q then ({ tru := true } : ValueSets.ValueSet) else { fls := true }).mem (ρ slot) = true := by
    cases q <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hq ⊢ <;> rw [hq] <;> rfl
  have ht : tagHolds .truthy (ρ slot) = q := by cases q <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hq <;> rw [hq] <;> rfl
  refine ⟨?_,?_,hk.2.2.1,hk.2.2.2.1,?_,promoteIndices_holds hk.2.2.1 hk.2.2.2.2.2 ht⟩
  rotate_left 2
  · intro a ha hc
    rcases List.mem_append.mp ha with ha | ha
    · exact hk.2.2.2.2.1 a ha hc
    · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at ha
      obtain ⟨b, ⟨hb, hneg, hcb⟩, rfl⟩ := ha
      refine hk.2.2.2.2.1 b hb fun c hc' => ?_
      rw [hc'] at hcb
      simp only [Option.any_some, List.contains_iff_mem] at hcb
      rw [HeapLinks.aliases_eq hk.2.2.1 hcb, hneg, hq]
      cases q <;> rfl
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact linkFacts_holds hk hv f hf
    · exact hk.1 f hf
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hv
    · exact hk.2.1 f hf

/-- A tag narrows a saved primitive predicate, and its still-live read links transfer
that observation to the heap. No link means no assertion about a mutable cell. -/
def observeTag (k : Knowledge) (slot : Nat) (tag : Tag) (q : Bool) : Knowledge :=
  match valueBy k (HeapLinks.aliases k.links) slot with
  | none => k
  | some V =>
    let R := V.meet (ValueSets.ofTag tag q)
    ⟨linkFacts k slot R ++ k.cells,⟨slot,R,valueField⟩ :: k.values,k.links,k.separation,k.elems,k.indices⟩

theorem observeTag_holds {k slot tag q ρ h} (hk : Holds k ε ρ h)
    (hq' : tagHolds tag (ρ slot) = q ∨ protoFree tag (ρ slot) = false) :
    Holds (observeTag k slot tag q) ε ρ h := by
  unfold observeTag
  split
  · exact hk
  · rename_i V hV
    have hv : V.mem (ρ slot) = true := valueBy_mem hk (aliases_class hk.2.2.1) hV
    have hR : (V.meet (ValueSets.ofTag tag q)).mem (ρ slot) = true := by
      rw [ValueSets.ValueSet.mem_meet, hv, ValueSets.ofTag_holds (ValueSets.ValueSet.mem_isVal hv) hq']; rfl
    refine ⟨?_,?_,hk.2.2⟩
    · intro f' hf'
      rcases List.mem_append.mp hf' with hf' | hf'
      · exact linkFacts_holds hk hR f' hf'
      · exact hk.1 f' hf'
    · intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | hf'
      · exact hR
      · exact hk.2.1 f' hf'

/-- A truthy answer of the slot `slot` makes the atoms conditional on it
unconditional. -/
def promoteTruthy (k : Knowledge) (slot : Nat) (q : Bool) : Knowledge :=
  { k with
    elems := (k.elems ++ (k.elems.filter fun a => a.negated == !q &&
      a.cond.any fun c => (HeapLinks.aliases k.links slot).contains c).map ({ · with cond := none }))
    indices := promoteIndices k.links k.indices slot q }

theorem promoteTruthy_holds {k slot q ρ h} (hk : Holds k ε ρ h) (ht : tagHolds .truthy (ρ slot) = q) :
    Holds (promoteTruthy k slot q) ε ρ h := by
  refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, ?_, promoteIndices_holds hk.2.2.1 hk.2.2.2.2.2 ht⟩
  intro a ha hc
  rcases List.mem_append.mp ha with ha | ha
  · exact hk.2.2.2.2.1 a ha hc
  · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨b, ⟨hb, hneg, hcb⟩, rfl⟩ := ha
    refine hk.2.2.2.2.1 b hb fun c hc' => ?_
    rw [hc'] at hcb
    simp only [Option.any_some, List.contains_iff_mem] at hcb
    rw [HeapLinks.aliases_eq hk.2.2.1 hcb, ht, hneg]
    cases q <;> rfl

/-- Whether an observation excludes a guard's tag of the observed value: a
failed `null`, `undefined` or nullish test, a passing test for a negated tag,
or a truthy answer. -/
def excludesTag : BranchRefinement.Observation → GuardTag → Bool
  | .boolean true, .fls | .boolean false, .tru => true
  | .boolean true, .notTru | .boolean false, .notFls => true
  | .tag .isNul false, .null | .tag .isNul true, .notNull => true
  | .tag .isUndef false, .undef | .tag .isUndef true, .notUndef => true
  | .tag .isNullish false, .null | .tag .isNullish false, .undef => true
  | .tag .truthy true, .null | .tag .truthy true, .undef | .tag .truthy true, .fls => true
  | .tag .truthy false, .tru => true
  | .tag (.boolEq true) false, .tru | .tag (.boolEq false) false, .fls => true
  | .tag (.boolEq true) true, .fls | .tag (.boolEq false) true, .tru => true
  | .tag (.boolEq true) true, .notTru | .tag (.boolEq false) true, .notFls => true
  | _, _ => false

theorem excludesTag_ne {o : BranchRefinement.Observation} {v : Val} {t : GuardTag}
    (he : excludesTag o t = true) (ho : o.holds v) : ¬ t.holds v := by
  rcases o with q | ⟨tag, q⟩
  · cases q <;> cases t <;> simp_all [excludesTag, BranchRefinement.Observation.holds, GuardTag.holds]
  · cases tag with
    | boolEq b =>
      cases b <;> cases q <;> cases t <;> simp only [excludesTag, Bool.false_eq_true] at he
      all_goals cases v <;> simp_all [BranchRefinement.Observation.holds, tagHolds, protoFree, GuardTag.holds]
    | _ =>
      cases q <;> cases t <;> simp only [excludesTag, Bool.false_eq_true] at he
      all_goals cases v <;> simp_all [BranchRefinement.Observation.holds, tagHolds, protoFree, GuardTag.holds]

/-- Whether a guard's path from `s` reads a value of `slot`'s class: `s` is
of the class, or the path follows read links to a slot of it. -/
def readsClass (ls : HeapLinks.Links) (slot : Nat) : Nat → List String → Bool
  | s, [] => (HeapLinks.aliases ls slot).contains s
  | s, f :: rest => (guardReads ls).any fun g => g.1 == s && g.2.1 == f && readsClass ls slot g.2.2 rest

theorem readsClass_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    {slot : Nat} : ∀ {s : Nat} {p : List String} {v : Val}, readsClass ls slot s p = true →
    readGuard h (ρ s) p = some v → v = ρ slot
  | s, [], v, hr, hv => by
    simp only [readsClass, List.contains_iff_mem] at hr
    simp only [readGuard, Option.some.injEq] at hv
    rw [← hv]
    exact HeapLinks.aliases_eq hl hr
  | s, f :: rest, v, hr, hv => by
    simp only [readsClass] at hr
    obtain ⟨⟨c, f', w⟩, hg, hm⟩ := List.any_eq_true.mp hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨rfl, rfl⟩, hrest⟩ := hm
    rw [guardReads_read hl hg rest] at hv
    exact readsClass_eq hl hrest hv

/-- **Guard elimination** (`guard-eliminate`): the bodies of the guarded
atoms whose guard reads the observed slot's value, where the observation
excludes the guard's tag: a guard of a slot of the observed slot's class, or
of one field a read link gives as a slot of that class. -/
def unguardIndices (ls : HeapLinks.Links) (as : List IndexAtom) (slot : Nat) (o : BranchRefinement.Observation) :
    List IndexAtom :=
  as.filterMap fun a => match a.fact with
    | .guarded s p t B =>
      if excludesTag o t && readsClass ls slot s p then some { a with fact := B } else none
    | _ => none

theorem unguardIndices_holds {ls : HeapLinks.Links} {as : List IndexAtom} {slot : Nat}
    {o : BranchRefinement.Observation} {ρ h} (hl : HeapLinks.Holds ls ρ h) (he : IndexHolds ε as ρ h)
    (ho : o.holds (ρ slot)) : IndexHolds ε (unguardIndices ls as slot o) ρ h := by
  intro a ha hc
  obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
  split at hab
  · rename_i s p t B hfb
    split at hab
    · rename_i hcond
      cases hab
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hex, hpath⟩ := hcond
      have hbt := he b hb hc
      rw [hfb] at hbt
      obtain ⟨v, hv, hor⟩ := hbt
      have hvs : v = ρ slot := readsClass_eq hl hpath hv
      rcases hor with heq | hB
      · exact absurd (hvs ▸ heq) (excludesTag_ne hex ho)
      · exact hB
    · cases hab
  · cases hab

/-- **A literal equality's facts** (`num-equal`): a tag test of a value
against a number that is the safe integer `i` states, of each slot of the
tested slot's class known to hold a safe integer, `x = i` on its passing
answer and `x ≠ i` on its failing one. -/
def numEqIndices (ls : HeapLinks.Links) (as : List IndexAtom) (slot : Nat) :
    BranchRefinement.Observation → List IndexAtom
  | .tag (.numEq b) q =>
    match SafeIntegers.safeIntOfBits b with
    | some i =>
      ((HeapLinks.aliases ls slot).filter (intSlot as)).flatMap fun x =>
        if q then [⟨.linear (valueFact (.le [(x, 1)] i)), none, false⟩,
            ⟨.linear (valueFact (.le [(x, -1)] (-i))), none, false⟩]
        else [⟨.linear (valueFact (.ne [(x, 1)] i)), none, false⟩]
    | none => []
  | _ => []

theorem numEqIndices_holds {ls : HeapLinks.Links} {as : List IndexAtom} {slot : Nat}
    {o : BranchRefinement.Observation} {ρ h} (hl : HeapLinks.Holds ls ρ h)
    (he : IndexHolds ε as ρ h) (ho : o.holds (ρ slot)) : IndexHolds ε (numEqIndices ls as slot o) ρ h := by
  intro a ha _
  unfold numEqIndices at ha
  split at ha
  · rename_i b q
    split at ha
    · rename_i i hi
      obtain ⟨x, hxm, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨hxa, hs⟩ := List.mem_filter.mp hxm
      have hρ : ρ x = ρ slot := HeapLinks.aliases_eq hl hxa
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (intSlot_sound he hs)
      obtain ⟨y, hy, hsafe⟩ := intValue_safe hj
      have hb := SafeIntegers.safeIntOfBits_sound hi
      have htag : numberEqual y b = q := by
        rw [← hρ, hy] at ho
        rcases ho with ho | ho
        · simpa [tagHolds] using ho
        · simp [protoFree] at ho
      have hv : valuation ρ x = j := by simp [valuation, hj]
      have hvars : ∀ (c : Int) (d : Int) (ne : Bool), ∀ z ∈ (if ne then Linear.Fact.ne [(x, c)] d
          else Linear.Fact.le [(x, c)] d).vars, (intValue (ρ z)).isSome := by
        intro c d ne z hz
        cases ne <;> simp [Linear.Fact.vars] at hz <;> subst hz <;> simp [hj]
      cases q with
      | true =>
        have hij := SafeIntegers.numberEqual_safe hsafe hb htag
        simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact IndexFact.holdsAt_valueFact.mpr ⟨hvars 1 i false, by
            show Linear.Form.eval _ _ ≤ _; simp [Linear.Form.eval, hv]; omega⟩
        · exact IndexFact.holdsAt_valueFact.mpr ⟨hvars (-1) (-i) false, by
            show Linear.Form.eval _ _ ≤ _; simp [Linear.Form.eval, hv]; omega⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        have hne : j ≠ i := fun he' => by
          subst he'
          rw [SafeIntegers.numberEqual_of_safe hsafe hb] at htag
          cases htag
        exact IndexFact.holdsAt_valueFact.mpr ⟨hvars 1 i true, by
          show Linear.Form.eval _ _ ≠ _; simp [Linear.Form.eval, hv]; omega⟩
    · cases ha
  · cases ha

/-- **A string equality or truthiness observation's length facts**: where a slot
in the tested class already has a defined `strLength` term in `as`, equality
against a literal `s` fixes `strLength x = |s|` (on `true`), inequality against
`""` or a truthy answer states `1 ≤ strLength x`, and a falsy answer states
`strLength x = 0`. -/
def strEqIndices (ls : HeapLinks.Links) (as : List IndexAtom) (slot : Nat) :
    BranchRefinement.Observation → List IndexAtom
  | .tag (.strEq s) q =>
    if q then
      if (utf16Units s).length ≤ maxStringLength then
        let L : Int := (utf16Units s).length
        ((HeapLinks.aliases ls slot).filter fun x => termDefined as (.strLength x)).flatMap fun x =>
          [⟨.linear (.le [(.strLength x, 1)] L), none, false⟩,
           ⟨.linear (.le [(.strLength x, -1)] (-L)), none, false⟩]
      else []
    else if s == "" then
      ((HeapLinks.aliases ls slot).filter fun x => termDefined as (.strLength x)).map fun x =>
        ⟨.linear (.le [(.strLength x, -1)] (-1)), none, false⟩
    else []
  | .tag .truthy q =>
    ((HeapLinks.aliases ls slot).filter fun x => termDefined as (.strLength x)).flatMap fun x =>
      if q then [⟨.linear (.le [(.strLength x, -1)] (-1)), none, false⟩]
      else [⟨.linear (.le [(.strLength x, 1)] 0), none, false⟩,
            ⟨.linear (.le [(.strLength x, -1)] 0), none, false⟩]
  | _ => []

theorem strEqIndices_holds {ls : HeapLinks.Links} {as : List IndexAtom} {slot : Nat}
    {o : BranchRefinement.Observation} {ρ h} (hl : HeapLinks.Holds ls ρ h)
    (he : IndexHolds ε as ρ h) (ho : o.holds (ρ slot)) : IndexHolds ε (strEqIndices ls as slot o) ρ h := by
  have strOf : ∀ x, x ∈ HeapLinks.aliases ls slot → termDefined as (.strLength x) = true →
      ∃ str, ρ x = .str str ∧ ρ slot = .str str ∧ (utf16Units str).length ≤ maxStringLength ∧
        termValue ε ρ h (.strLength x) = some ((utf16Units str).length : Int) := by
    intro x hxa hdef
    have hρ : ρ x = ρ slot := HeapLinks.aliases_eq hl hxa
    have hsome := termDefined_sound he hdef
    rw [termValue_strLength] at hsome
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsome
    cases hx : ρ x with
    | str str =>
      rw [hx] at hn
      simp only [strLengthOf] at hn
      split at hn
      · rename_i hmax
        cases hn
        exact ⟨str, rfl, hρ.symm.trans hx, hmax, by simp [termValue_strLength, hx, strLengthOf, hmax]⟩
      · cases hn
    | _ => rw [hx] at hn; simp [strLengthOf] at hn
  intro a ha _
  unfold strEqIndices at ha
  split at ha
  · rename_i s q
    split at ha
    · rename_i hq
      subst hq
      split at ha
      · rename_i hmax
        obtain ⟨x, hxm, ha⟩ := List.mem_flatMap.mp ha
        obtain ⟨hxa, hdef⟩ := List.mem_filter.mp hxm
        obtain ⟨str, _, hslot, _, htv⟩ := strOf x hxa hdef
        rw [hslot] at ho
        have htag : (s == str) = true := by
          rcases ho with ho | ho
          · simpa [tagHolds] using ho
          · simp [protoFree] at ho
        have hseq : str = s := (beq_iff_eq.mp htag).symm
        subst hseq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · refine ⟨fun t ht => by simp [Linear.Fact.vars] at ht; subst ht; simp [htv], ?_⟩
          show Linear.Form.eval _ _ ≤ _
          simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega
        · refine ⟨fun t ht => by simp [Linear.Fact.vars] at ht; subst ht; simp [htv], ?_⟩
          show Linear.Form.eval _ _ ≤ _
          simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega
      · cases ha
    · rename_i hq
      have hqf : q = false := by cases q <;> simp_all
      subst hqf
      split at ha
      · rename_i hse
        have hseq : s = "" := beq_iff_eq.mp hse
        subst hseq
        obtain ⟨x, hxm, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hxa, hdef⟩ := List.mem_filter.mp hxm
        obtain ⟨str, _, hslot, _, htv⟩ := strOf x hxa hdef
        rw [hslot] at ho
        have hne : str ≠ "" := by
          rcases ho with ho | ho
          · simp [tagHolds] at ho; exact ho
          · simp [protoFree] at ho
        have hpos := utf16Units_length_pos hne
        refine ⟨fun t ht => by simp [Linear.Fact.vars] at ht; subst ht; simp [htv], ?_⟩
        show Linear.Form.eval _ _ ≤ _
        simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega
      · cases ha
  · rename_i q
    obtain ⟨x, hxm, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨hxa, hdef⟩ := List.mem_filter.mp hxm
    obtain ⟨str, _, hslot, _, htv⟩ := strOf x hxa hdef
    rw [hslot] at ho
    have htag : (str != "") = q := by
      rcases ho with ho | ho
      · simpa [tagHolds] using ho
      · simp [protoFree] at ho
    cases q with
    | true =>
      simp only [ite_true, List.mem_singleton] at ha
      subst ha
      have hne : str ≠ "" := bne_iff_ne.mp htag
      have hpos := utf16Units_length_pos hne
      refine ⟨fun t ht => by simp [Linear.Fact.vars] at ht; subst ht; simp [htv], ?_⟩
      show Linear.Form.eval _ _ ≤ _
      simp only [Linear.Form.eval, termValuation, htv, Option.getD_some]; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at ha
      have hseq : str = "" := by
        cases h : str == "" <;> simp_all [bne]
      subst hseq
      have h0 : (utf16Units "").length = 0 := rfl
      rcases ha with rfl | rfl
      · refine ⟨fun t ht => by simp [Linear.Fact.vars] at ht; subst ht; simp [htv], ?_⟩
        show Linear.Form.eval _ _ ≤ _
        simp only [Linear.Form.eval, termValuation, htv, Option.getD_some, h0]; omega
      · refine ⟨fun t ht => by simp [Linear.Fact.vars] at ht; subst ht; simp [htv], ?_⟩
        show Linear.Form.eval _ _ ≤ _
        simp only [Linear.Form.eval, termValuation, htv, Option.getD_some, h0]; omega
  · cases ha

/-- Guard tags an observation establishes of the observed value. -/
def observedGuardTags : BranchRefinement.Observation → List GuardTag
  | .tag .isNul false => [.notNull]
  | .tag .isNul true => [.null]
  | .tag .isUndef false => [.notUndef]
  | .tag .isUndef true => [.undef]
  | .tag .isNullish false => [.notNull, .notUndef]
  | .tag .truthy true => [.notNull, .notUndef, .notFls]
  | .tag (.boolEq true) true | .boolean true => [.tru]
  | .tag (.boolEq false) true | .boolean false => [.fls]
  | .tag (.boolEq true) false => [.notTru]
  | .tag (.boolEq false) false => [.notFls]
  | _ => []

theorem observedGuardTags_holds {o : BranchRefinement.Observation} {v : Val} {g : GuardTag}
    (ho : o.holds v) (hg : g ∈ observedGuardTags o) : g.holds v := by
  cases o with
  | boolean q =>
    cases q <;> simp only [observedGuardTags, List.mem_singleton] at hg <;> subst hg <;>
      simpa [BranchRefinement.Observation.holds, GuardTag.holds] using ho
  | tag tag q =>
    cases tag with
    | boolEq b =>
      cases b <;> cases q <;> simp only [observedGuardTags, List.mem_singleton] at hg <;> subst hg <;>
        cases v <;> simp_all [BranchRefinement.Observation.holds, tagHolds, protoFree, GuardTag.holds]
    | _ =>
      cases q <;> simp only [observedGuardTags, List.mem_cons, List.not_mem_nil, or_false] at hg
      all_goals rcases hg with rfl | rfl | rfl <;>
        cases v <;> simp_all [BranchRefinement.Observation.holds, tagHolds, protoFree, GuardTag.holds]

/-- Index atoms an observation adds for nullish/tag checks: for each element
read `element r x idx` whose result aliases the observed slot, `atIndex x [] idx
(some g) false` so the element's tag survives dropping the temporary `r`; and for
explicit nullish exclusions (`!== null`, `!== undefined`, `!= null`), an
impossible-body slot guard `guarded x [] g false` on each alias `x`. -/
def tagGuardIndices (ls : HeapLinks.Links) (as : List IndexAtom) (slot : Nat) (o : BranchRefinement.Observation) :
    List IndexAtom :=
  let gs := observedGuardTags o
  if gs.isEmpty then [] else
  let cls := HeapLinks.aliases ls slot
  let elemTags := as.flatMap fun a => if a.cond.isNone then match a.fact with
    | .element r x idx =>
      if cls.contains r then
        gs.map fun g => ({ fact := .atIndex x [] idx (some g) (.atom (.le [] (-1))) } : IndexAtom)
      else []
    | _ => []
    else []
  let slotTags := match o with
    | .tag .isNul false | .tag .isUndef false | .tag .isNullish false =>
      cls.flatMap fun x => gs.map fun g => ({ fact := .guarded x [] g (.linear (.le [] (-1))) } : IndexAtom)
    | _ => []
  elemTags ++ slotTags

theorem tagGuardIndices_holds {ls : HeapLinks.Links} {as : List IndexAtom} {slot : Nat}
    {o : BranchRefinement.Observation} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h)
    (he : IndexHolds ε as ρ h) (ho : o.holds (ρ slot)) :
    IndexHolds ε (tagGuardIndices ls as slot o) ρ h := by
  intro a ha _
  unfold tagGuardIndices at ha
  by_cases hgs : (observedGuardTags o).isEmpty = true
  · simp only [hgs, ite_true] at ha; cases ha
  · simp only [hgs] at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨b, hba, ha⟩ := List.mem_flatMap.mp ha
      by_cases hcond : b.cond.isNone = true
      · simp only [hcond, ite_true] at ha
        have hnone : b.cond = none := Option.isNone_iff_eq_none.mp hcond
        have hbh := he b hba fun c hc => by rw [hnone] at hc; cases hc
        cases hfb : b.fact with
        | element r x idx =>
          rw [hfb] at ha hbh
          by_cases hcls : (HeapLinks.aliases ls slot).contains r = true
          · simp only [hcls, ite_true] at ha
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
            obtain ⟨sto, elemLs, i, hsto, hls, hi, hlt, hpres, hhole⟩ := hbh
            have hrr : ρ r = ρ slot := HeapLinks.aliases_eq hl (List.contains_iff_mem.mp hcls)
            have hgv : g.holds (ρ r) := hrr ▸ observedGuardTags_holds ho hg
            refine ⟨ρ x, sto, elemLs, i, rfl, hsto, hls, hi, hlt, ?_⟩
            cases hli : elemLs[i]? with
            | none => exact absurd (List.getElem?_eq_none_iff.mp hli) (by omega)
            | some opt =>
              cases opt with
              | some l => exact .inl ⟨l, ρ r, rfl, hpres l hli, hgv⟩
              | none => exact .inr (.inl ⟨rfl, hhole hli ▸ hgv⟩)
          · simp only [hcls] at ha; cases ha
        | _ => rw [hfb] at ha; cases ha
      · simp only [hcond] at ha; cases ha
    · have hslot : a ∈ (HeapLinks.aliases ls slot).flatMap fun x =>
          (observedGuardTags o).map fun g => ({ fact := .guarded x [] g (.linear (.le [] (-1))) } : IndexAtom) := by
        cases o with
        | boolean _ => cases ha
        | tag tag q =>
          cases tag <;> cases q <;> first | exact ha | cases ha
      obtain ⟨x, hx, ha⟩ := List.mem_flatMap.mp hslot
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      have hxs : ρ x = ρ slot := HeapLinks.aliases_eq hl hx
      exact ⟨ρ x, rfl, .inl (hxs ▸ observedGuardTags_holds ho hg)⟩

def observeCore (k : Knowledge) (slot : Nat) : BranchRefinement.Observation → Knowledge
  | .boolean q => observeBoolean k slot q
  | .tag t q => if t == .truthy then promoteTruthy (observeTag k slot t q) slot q else observeTag k slot t q

/-- An observation's knowledge, with the bodies of the guards it eliminates
(`unguardIndices`), numeric literal equalities (`numEqIndices`), string
equality/truthiness length bounds (`strEqIndices`), and element/slot tag guards
(`tagGuardIndices`). -/
def observe (k : Knowledge) (slot : Nat) (o : BranchRefinement.Observation) : Knowledge :=
  let k' := observeCore k slot o
  { k' with indices := k'.indices ++ unguardIndices k'.links k'.indices slot o ++
      numEqIndices k'.links k'.indices slot o ++ strEqIndices k'.links k'.indices slot o ++
      tagGuardIndices k'.links k'.indices slot o }

theorem observeCore_holds {k slot o ρ h} (hk : Holds k ε ρ h)
    (ho : o.holds (ρ slot)) : Holds (observeCore k slot o) ε ρ h := by
  cases o with
  | boolean q => exact observeBoolean_holds hk ho
  | tag t q =>
    simp only [observeCore]
    split
    · rename_i htq
      simp only [beq_iff_eq] at htq
      subst htq
      have ht : tagHolds .truthy (ρ slot) = q := by
        rcases ho with ho | ho
        · exact ho
        · simp [protoFree] at ho
      exact promoteTruthy_holds (observeTag_holds hk ho) ht
    · exact observeTag_holds hk ho

theorem observe_holds {k slot o ρ h} (hk : Holds k ε ρ h)
    (ho : o.holds (ρ slot)) : Holds (observe k slot o) ε ρ h := by
  have hk' := observeCore_holds hk ho
  refine ⟨hk'.1, hk'.2.1, hk'.2.2.1, hk'.2.2.2.1, hk'.2.2.2.2.1, fun a ha => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact hk'.2.2.2.2.2 a ha
        · exact unguardIndices_holds hk'.2.2.1 hk'.2.2.2.2.2 ho a ha
      · exact numEqIndices_holds hk'.2.2.1 hk'.2.2.2.2.2 ho a ha
    · exact strEqIndices_holds hk'.2.2.1 hk'.2.2.2.2.2 ho a ha
  · exact tagGuardIndices_holds hk'.2.2.1 hk'.2.2.2.2.2 ho a ha

/-- A finite predicate vocabulary exactly interprets supported primitive clauses. -/
def primitive : List (Clause (Ty ι)) → Option (List Atom)
  | [] => some []
  | .nul :: cs => (primitive cs).map ([.nul] ++ ·)
  | .undef :: cs => (primitive cs).map ([.undef] ++ ·)
  | .bool :: cs => (primitive cs).map ([.tru,.fls] ++ ·)
  | .boolLit b :: cs => (primitive cs).map ([if b then .tru else .fls] ++ ·)
  | .num :: cs => (primitive cs).map ([.num] ++ ·)
  | .numLit b :: cs => (primitive cs).map ([.numLit b] ++ ·)
  | .str :: cs => (primitive cs).map ([.str] ++ ·)
  | .strLit s :: cs => (primitive cs).map ([.strLit s] ++ ·)
  | .numIn bs :: cs => (primitive cs).map (bs.map .numLit ++ ·)
  | .strIn ss :: cs => (primitive cs).map (ss.map .strLit ++ ·)
  | _ => none

/-- A type's members as atoms, when it is of clause rows. -/
def atoms (G : NormalGraph ι) (A : Ty ι) : Option (List Atom) :=
  if G.plainTy A then primitive (expand G A) else none

/-- `atoms`, deciding once that the type is of clause rows: `expand` would
decide it again. The compiler runs it in place of `atoms` (`atoms_eq_once`). -/
def atomsOnce (G : NormalGraph ι) (A : Ty ι) : Option (List Atom) :=
  if G.plainTy A then primitive (clausesOf G A) else none

@[csimp] theorem atoms_eq_once : @atoms = @atomsOnce := by
  funext ι G A
  unfold atoms atomsOnce
  split
  · next h => rw [expand_of_plain h]
  · rfl

theorem primitive_sem {G : NormalGraph ι} {C} {cs R} (hc : primitive cs = some R) (n W v) :
    semListWith (excOf G) (meaning G) (argMeaning G) C cs n W v ↔ ∃ a ∈ R, a.holds v := by
  induction cs generalizing R with
  | nil => simp [primitive] at hc; subst R; simp [semListWith, setSem]
  | cons c cs ih =>
    cases c <;> simp only [primitive] at hc
    all_goals try contradiction
    all_goals
      cases hr : primitive cs with
      | none => simp [hr] at hc
      | some rs =>
        simp only [hr,Option.map_some,Option.some.injEq] at hc
        subst R
        have hi := ih hr
        simp only [semListWith, setSem, List.mem_cons, exists_eq_or_imp] at hi ⊢
        rw [hi]
        simp [semWithArgsWith, nulT, undefT, boolT, numT, strT, Atom.holds, apply_ite, or_assoc]
        all_goals try (split <;> simp_all [Atom.holds])
        all_goals try (
          constructor
          · rintro (⟨b, hb, rfl⟩ | ⟨a, ha, hh⟩)
            · exact ⟨_, .inl ⟨b, hb, rfl⟩, rfl⟩
            · exact ⟨a, .inr ha, hh⟩
          · rintro ⟨a, (⟨b, hb, rfl⟩ | ha), hh⟩
            · exact .inl ⟨b, hb, hh⟩
            · exact .inr ⟨a, ha, hh⟩)

/-- The built-ins asks nothing of primitive clauses. -/
theorem primitive_plain : ∀ {cs : List (Clause (Ty ι))} {R}, primitive cs = some R →
    ∀ c ∈ cs, c.carriesInvariant = false
  | [], _, _ => by simp
  | c :: cs, R, hc => by
    intro d hd
    cases c <;> simp only [primitive] at hc
    all_goals try contradiction
    all_goals
      cases hr : primitive cs with
      | none => simp [hr] at hc
      | some rs =>
        rcases List.mem_cons.mp hd with rfl | hd
        · rfl
        · exact primitive_plain hr d hd

theorem atoms_sem {G : NormalGraph ι} {A R} (h : atoms G A = some R) (n W v) :
    meaning G A n W v ↔ ∃ a ∈ R, a.holds v := by
  unfold atoms at h
  split at h
  · rw [expand_sem G A (by assumption), setSem_row_plain (primitive_plain h)]
    exact primitive_sem h n W v
  · cases h

/-- The atoms a tag's answer leaves a value of `A` among: a string
equality's `true`, the one string; else, where a primitive predicate states
it, the answer's slice of `A`. -/
def observedAtoms (G : NormalGraph ι) (A : Ty ι) (tag : Tag) (q : Bool) : Option (List Atom) :=
  match tag, q with
  | .strEq s, true => some [.strLit s]
  | _, _ => atoms G (BranchRefinement.tagSlice G A tag q)

theorem observedAtoms_sound {G : NormalGraph ι} {A : Ty ι} {tag q R n W v}
    (h : observedAtoms G A tag q = some R) (hm : meaning G A n W v)
    (ho : (BranchRefinement.Observation.tag tag q).holds v) : ∃ a ∈ R, a.holds v := by
  unfold observedAtoms at h
  split at h
  · rename_i s
    cases h
    have hv := (meaning_value hm).1
    simp only [BranchRefinement.Observation.holds, protoFree, Bool.true_eq_false, or_false] at ho
    cases v <;> simp [tagHolds] at ho
    subst ho
    exact ⟨.strLit _, by simp, rfl⟩
  · exact (atoms_sem h n W v).mp (BranchRefinement.tagSlice_sound hm ho)

/-- The strongest supported nullish exclusion implied by a value type. -/
def nullishAtoms (G : NormalGraph ι) (A : Ty ι) : Option (List Atom) :=
  if G.plainTy A then
    let nn := (expand G A).all (fun c => tagClause .isNul c == some false)
    let nu := (expand G A).all (fun c => tagClause .isUndef c == some false)
    if nn && nu then some [.nonNullish]
    else if nu then some [.defined]
    else if nn then some [.nonNull]
    else none
  else none

theorem nullishAtoms_sound {G : NormalGraph ι} {A R n W v}
    (hr : nullishAtoms G A = some R) (hv : meaning G A n W v) :
    ∃ a ∈ R, a.holds v := by
  unfold nullishAtoms at hr
  split at hr
  · rename_i hp
    have hn : (expand G A).all (fun c => tagClause .isNul c == some false) = true → v ≠ .nul := by
      intro h he
      have hq : Answers G A .isNul false := ⟨hp, by simpa only [List.all_eq_true, beq_iff_eq] using h⟩
      have := answers_sound hq hv
      rw [he] at this; simp [tagHolds] at this
    have hu : (expand G A).all (fun c => tagClause .isUndef c == some false) = true → v ≠ .undef := by
      intro h he
      have hq : Answers G A .isUndef false := ⟨hp, by simpa only [List.all_eq_true, beq_iff_eq] using h⟩
      have := answers_sound hq hv
      rw [he] at this; simp [tagHolds] at this
    dsimp only at hr
    split at hr
    · rename_i hb; cases hr
      simp only [Bool.and_eq_true] at hb
      exact ⟨.nonNullish, by simp, (meaning_value hv).1, hn hb.1, hu hb.2⟩
    · split at hr
      · rename_i h; cases hr
        exact ⟨.defined, by simp, (meaning_value hv).1, hu h⟩
      · split at hr
        · rename_i h; cases hr
          exact ⟨.nonNull, by simp, (meaning_value hv).1, hn h⟩
        · cases hr
  · cases hr

/-- **The values a type admits**, as atoms: its finitely many primitive
predicates where it is of them (`atoms`), else the nullish values it
excludes (`nullishAtoms`). -/
def typeAtoms (G : NormalGraph ι) (A : Ty ι) : Option (List Atom) :=
  (atoms G A).orElse fun _ => nullishAtoms G A

theorem typeAtoms_sound {G : NormalGraph ι} {A R n W v} (hr : typeAtoms G A = some R)
    (hv : meaning G A n W v) : ∃ a ∈ R, a.holds v := by
  unfold typeAtoms at hr
  cases ha : atoms G A with
  | some S =>
    rw [ha] at hr; cases hr
    exact (atoms_sem ha n W v).mp hv
  | none =>
    rw [ha] at hr
    exact nullishAtoms_sound hr hv

/-- Each slot's type as the value set it admits (`typeAtoms`): each computed
when first read, once. -/
def typeSets (G : NormalGraph ι) (Γ : List (Ty ι)) : Array (Thunk (Option ValueSets.ValueSet)) :=
  Γ.toArray.map fun A => Thunk.mk fun _ => (typeAtoms G A).map ValueSets.ofAtoms

/-- The contexts read from computed type sets, slot `i` at index `i - shift`
(below `shift`, none). Kept out of line, so the sets are computed once by
the caller and only read here. -/
@[noinline] def setsCtx (ts : Array (Thunk (Option ValueSets.ValueSet))) (shift : Nat) :
    Nat → Option ValueSets.ValueSet :=
  fun i => if i < shift then none else (ts[i - shift]?).bind (·.get)

theorem typeSets_get (G : NormalGraph ι) (Γ : List (Ty ι)) (i : Nat) :
    ((typeSets G Γ)[i]?).bind (·.get) = (Γ[i]?).bind fun A => (typeAtoms G A).map ValueSets.ofAtoms := by
  simp only [typeSets, Array.getElem?_map, List.getElem?_toArray]
  cases Γ[i]? <;> rfl

theorem typeSets_mem {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ n W} (he : EnvOk G Γ ρ n W) {i : Nat}
    {C : ValueSets.ValueSet} (h : ((typeSets G Γ)[i]?).bind (·.get) = some C) : C.mem (ρ i) = true := by
  rw [typeSets_get] at h
  cases hA : Γ[i]? with
  | none => rw [hA] at h; cases h
  | some A =>
    rw [hA] at h
    obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ValueSets.ofAtoms_holds (typeAtoms_sound hR (he.2 i A hA))

/-- What every live read link states of its cell where its value's slot has
a type denoting finitely many primitive predicates (`link-fact`,
STATE-AND-REFINEMENT.md, "A call that keeps the heap"): reading the field gives that
value, so it meets one of them. -/
def typedLinkFacts (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Facts :=
  let sets := typeSets G Γ
  linkFactsBy (setsCtx sets 0) k
where
  /-- With each slot's type set read through `t`, each computed once. -/
  linkFactsBy (t : Nat → Option ValueSets.ValueSet) (k : Knowledge) : Facts :=
    k.links.filterMap fun g => if g.alias then none else (t g.value).map fun R => ⟨g.cell, R, g.field⟩

/-- The knowledge with its read links' typed facts (`typedLinkFacts`). -/
def withTypedLinks (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Knowledge :=
  { k with cells := typedLinkFacts G Γ k ++ k.cells }

theorem withTypedLinks_holds {G : NormalGraph ι} {Γ k ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) : Holds (withTypedLinks G Γ k) ε ρ h := by
  refine ⟨fun f hf => ?_, hk.2.1, hk.2.2⟩
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨g, hg, hf⟩ := List.mem_filterMap.mp hf
    split at hf
    · cases hf
    · rename_i ha
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hf
      have hv := typeSets_mem he (by simpa [setsCtx] using hR)
      exact linkFacts_holds hk hv _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp [ha]⟩, rfl⟩)
  · exact hk.1 f hf

/-- A tag observation combines the saved predicate with the tested value's
ordinary type. This retains facts such as a falsy object-or-undefined being
undefined, whose broad saved nullish predicate alone is insufficient. -/
@[nospecialize] def observeTyped (G : NormalGraph ι) (Γ : List (Ty ι))
    (k : Knowledge) (slot : Nat) (o : BranchRefinement.Observation) : Knowledge :=
  let out := observe (withTypedLinks G Γ k) slot o
  match o, Γ[slot]? with
  | .tag tag q, some A =>
    match observedAtoms G A tag q with
    | some R =>
      let V := (ValueSets.ofAtoms R).meet (ValueSets.ofTag tag q)
      ⟨linkFacts k slot V ++ out.cells, ⟨slot, V, valueField⟩ :: out.values,
        out.links, out.separation, out.elems, out.indices⟩
    -- Otherwise the answer itself is a fact of the slot and of every cell the
    -- value was read from (a separate fact: all of a cell's facts hold). A
    -- slice of objects a test leaves, `x` truthy where `x` is an object or
    -- undefined, also has values neither null nor undefined.
    | none =>
      let out : Knowledge := ⟨linkFacts k slot (ValueSets.ofTag tag q) ++ out.cells,
        ⟨slot, ValueSets.ofTag tag q, valueField⟩ :: out.values, out.links,
        out.separation, out.elems, out.indices⟩
      if G.plainTy (BranchRefinement.tagSlice G A tag q) && (expand G (BranchRefinement.tagSlice G A tag q)).all
          (fun c => tagClause .isNullish c == some false) then
        ⟨linkFacts k slot (ValueSets.ofAtom .nonNullish) ++ out.cells,
          ⟨slot,ValueSets.ofAtom .nonNullish,valueField⟩ :: out.values, out.links, out.separation, out.elems, out.indices⟩
      else out
  | _, _ => out

theorem observeTyped_holds {G : NormalGraph ι} {Γ k slot o ρ n W h}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) (ho : o.holds (ρ slot)) :
    Holds (observeTyped G Γ k slot o) ε ρ h := by
  have hout := observe_holds (withTypedLinks_holds he hk) ho
  unfold observeTyped
  split
  · rename_i tag q A hi
    have htag : (ValueSets.ofTag tag q).mem (ρ slot) = true :=
      ValueSets.ofTag_holds (meaning_value (he.2 slot A hi)).1 ho
    split
    · rename_i R hr
      have hv : ((ValueSets.ofAtoms R).meet (ValueSets.ofTag tag q)).mem (ρ slot) = true := by
        rw [ValueSets.ValueSet.mem_meet, ValueSets.ofAtoms_holds (observedAtoms_sound hr (he.2 slot A hi) ho), htag]
        rfl
      refine ⟨?_, ?_, hout.2.2⟩
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact linkFacts_holds hk hv f hf
        · exact hout.1 f hf
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · exact hv
        · exact hout.2.1 f hf
    · have hout : Holds ⟨linkFacts k slot (ValueSets.ofTag tag q) ++ (observe (withTypedLinks G Γ k) slot (.tag tag q)).cells,
          ⟨slot, ValueSets.ofTag tag q, valueField⟩ :: (observe (withTypedLinks G Γ k) slot (.tag tag q)).values,
          (observe (withTypedLinks G Γ k) slot (.tag tag q)).links,
          (observe (withTypedLinks G Γ k) slot (.tag tag q)).separation,
          (observe (withTypedLinks G Γ k) slot (.tag tag q)).elems,
          (observe (withTypedLinks G Γ k) slot (.tag tag q)).indices⟩ ε ρ h := by
        refine ⟨?_, ?_, hout.2.2⟩
        · intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact linkFacts_holds hk htag f hf
          · exact hout.1 f hf
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact htag
          · exact hout.2.1 f hf
      dsimp only
      by_cases hn : (G.plainTy (BranchRefinement.tagSlice G A tag q) && (expand G (BranchRefinement.tagSlice G A tag q)).all
          (fun c => tagClause .isNullish c == some false)) = true
      · rw [ite_eq_left hn]
        have hm := BranchRefinement.tagSlice_sound (he.2 slot A hi) ho
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hn
        have hq := answers_sound (show Answers G _ .isNullish false from ⟨hn.1, hn.2⟩) hm
        have hval := (meaning_value hm).1
        have hv : (ValueSets.ofAtom .nonNullish).mem (ρ slot) = true := by
          refine ValueSets.ofAtom_holds ⟨hval, ?_, ?_⟩
          · intro h; rw [h] at hq; simp [tagHolds] at hq
          · intro h; rw [h] at hq; simp [tagHolds] at hq
        refine ⟨?_, ?_, hout.2.2⟩
        · intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact linkFacts_holds hk hv f hf
          · exact hout.1 f hf
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · exact hv
          · exact hout.2.1 f hf
      · rw [ite_eq_right hn]; exact hout
  · exact hout

/-- A type's atoms answer no tag: they are primitive predicates. -/
theorem primitive_noTag : ∀ {cs : List (Clause (Ty ι))} {R}, primitive cs = some R → R.all (!·.isTag) = true
  | [], _, h => by simp [primitive] at h; subst h; rfl
  | c :: cs, R, h => by
    cases c <;> simp only [primitive] at h
    all_goals try contradiction
    all_goals
      cases hr : primitive cs with
      | none => simp [hr] at h
      | some rs =>
        simp only [hr, Option.map_some, Option.some.injEq] at h
        subst h
        have := primitive_noTag hr
        simp only [List.all_append, this, Bool.and_true]
        try (rename_i b; cases b)
        all_goals simp [Atom.isTag]

theorem atoms_noTag {G : NormalGraph ι} {A R} (h : atoms G A = some R) : R.all (!·.isTag) = true := by
  unfold atoms at h
  split at h
  · exact primitive_noTag h
  · cases h


/-! ## Reading a quantified fact at an element (ARITHMETIC.md, "Quantified clauses") -/

/-- A checked read of the same array at an index a fixed offset away. -/
def offsetSlot (as : List IndexAtom) (cls : List Nat) (k d : Nat) : Option Nat := do
  let a ← as.find? fun a => a.cond.isNone && match a.fact with
    | .element _ x jIdx =>
      cls.contains x &&
        entailsKnown as (.le (jIdx.terms ++ [(.value k, -1)]) ((d : Int) - jIdx.offset)) &&
        entailsKnown as (.le (jIdx.terms.scale (-1) ++ [(.value k, 1)]) (jIdx.offset - (d : Int)))
    | _ => false
  match a.fact with
  | .element r _ _ => some r
  | _ => none

theorem offsetSlot_value {as : List IndexAtom} {cls : List Nat} {k d r x sto i : Nat}
    {ls : List (Option Nat)} {ρ : Env} {h : Heap}
    (ha : IndexHolds ε as ρ h) (hcls : ∀ y ∈ cls, ρ y = ρ x)
    (hsto : elementsOf (ρ x) = some sto) (hls : h[sto]?.bind spineEntries = some ls)
    (hki : intValue (ρ k) = some (i : Int)) (hm : offsetSlot as cls k d = some r) :
    termValue ε ρ h (.value r) = elementInt h ls (i + d) := by
  simp only [offsetSlot, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
  obtain ⟨a, hfind, hm⟩ := hm
  have hc := List.find?_some hfind
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  obtain ⟨hcond, hc⟩ := hc
  have he := ha a (List.mem_of_find?_eq_some hfind) (fun b hb => by rw [hcond] at hb; cases hb)
  cases hf : a.fact <;> simp only [hf] at hm hc he <;> try { cases hm }
  rename_i r' x' jIdx
  simp only [Option.some.injEq] at hm
  subst hm
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
  obtain ⟨⟨hs, hlo⟩, hhi⟩ := hc
  obtain ⟨sto', ls', j0, hs', hl', hj, hlt, hpres, hhole⟩ := he
  rw [hcls x' hs, hsto] at hs'
  cases hs'
  rw [hls] at hl'
  cases hl'
  unfold IndexShift.eval at hj
  split at hj
  · dsimp only at hj
    split at hj
    · rename_i hnn
      simp only [Option.some.injEq] at hj
      have lo := entailsKnown_sound ha hlo
      have hi := entailsKnown_sound ha hhi
      simp only [Linear.Fact.Holds, Linear.Form.eval_append, Linear.Form.eval_scale,
        Linear.Form.eval, termValuation, termValue_value, hki, Option.getD_some] at lo hi
      have heq : j0 = i + d := by omega
      subst heq
      simp only [termValue_value, elementInt]
      cases hli : ls[i + d]? with
      | none => simp at hli; omega
      | some o =>
        cases o with
        | none => rw [hhole hli]; rfl
        | some l => simp only [hpres l hli, Option.bind_some]
    · cases hj
  · cases hj

/-- Whether the links `ls` read path `p` from slot `s` into slot `x`. -/
def readsPath (ls : HeapLinks.Links) : Nat → List String → Nat → Bool
  | s, [], x => (HeapLinks.aliases ls x).contains s
  | s, f :: p, x => (bridgeReads ls).any fun (c, g, v) =>
      (HeapLinks.aliases ls c).contains s && g == f && readsPath ls v p x

theorem readsPath_eq {ls : HeapLinks.Links} {ρ : Env} {h : Heap} (hl : HeapLinks.Holds ls ρ h) :
    ∀ {s x : Nat} {p : List String}, readsPath ls s p x = true →
      ∀ {w : Val}, readPath h (ρ s) p = some w → w = ρ x
  | s, x, [], hr, w, hw => by
    simp only [readsPath, List.contains_iff_mem] at hr
    simp only [readPath, Option.some.injEq] at hw
    rw [← hw]; exact HeapLinks.aliases_eq hl hr
  | s, x, f :: p, hr, w, hw => by
    obtain ⟨⟨c, g, v⟩, hbr, hm⟩ := List.any_eq_true.mp hr
    simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hm
    obtain ⟨⟨hs, rfl⟩, hrest⟩ := hm
    rw [HeapLinks.aliases_eq hl hs] at hw
    exact readsPath_eq hl hrest (bridgeReads_path hl hbr hw)

/-- Add a term `t` (with coefficient 1) to an affine index shift: represents `t + sh`. -/
def _root_.Verification.HeapKnowledge.IndexShift.addTerm (t : Term) (sh : IndexShift) : IndexShift :=
  ⟨(t, 1) :: sh.terms, sh.offset⟩

theorem IndexShift.eval_addTerm {ε : EntryState} {ρ : Env} {h : Heap} {t : Term} {sh : IndexShift} {i : Nat}
    (ht : termValue ε ρ h t = some (i : Int)) :
    (sh.addTerm t).eval ε ρ h 0 = sh.eval ε ρ h i := by
  simp only [IndexShift.addTerm, IndexShift.eval, List.all_cons, ht, Option.isSome_some, Bool.true_and,
    Linear.Form.eval, termValuation, Option.getD_some, Int.natCast_zero, Int.zero_add, Int.one_mul]

/-- Whether two affine index expressions `a` and `b` denote the same integer
under `K`, with every term in `a` and `b` defined in `as` or admitted by `extraDef`. -/
def shiftEqWith (extraDef : Term → Bool) (K : Linear.Known Term) (as : List IndexAtom) (a b : IndexShift) : Bool :=
  a == b || (
    a.terms.all (fun p => extraDef p.1 || termDefined as p.1) &&
    b.terms.all (fun p => extraDef p.1 || termDefined as p.1) &&
    K.entails (.le (a.terms ++ b.terms.map fun p => (p.1, -p.2)) (b.offset - a.offset)) &&
    K.entails (.le (b.terms ++ a.terms.map fun p => (p.1, -p.2)) (a.offset - b.offset)))

private theorem eval_form_append {V : Type} (v : V → Int) (F G : Linear.Form V) :
    Linear.Form.eval v (F ++ G) = Linear.Form.eval v F + Linear.Form.eval v G := by
  induction F with
  | nil => simp [Linear.Form.eval]
  | cons p t ih => simp only [List.cons_append, Linear.Form.eval, ih]; omega

private theorem eval_form_neg {V : Type} (v : V → Int) (F : Linear.Form V) :
    Linear.Form.eval v (F.map fun p => (p.1, -p.2)) = -(Linear.Form.eval v F) := by
  induction F with
  | nil => simp [Linear.Form.eval]
  | cons p t ih =>
    simp only [List.map_cons, Linear.Form.eval, ih]
    have : -p.2 * v p.1 = -(p.2 * v p.1) := Int.neg_mul p.2 (v p.1)
    omega

theorem shiftEqWith_eval {extraDef : Term → Bool} {K : Linear.Known Term} {as : List IndexAtom}
    {a b : IndexShift} {ρ : Env} {h : Heap}
    (hK : K.Holds (termValuation ε ρ h)) (ha : IndexHolds ε as ρ h)
    (hex : ∀ t, extraDef t = true → (termValue ε ρ h t).isSome)
    (heq : shiftEqWith extraDef K as a b = true) {i : Nat} :
    a.eval ε ρ h i = b.eval ε ρ h i := by
  unfold shiftEqWith at heq
  rcases Bool.or_eq_true_iff.mp heq with hsyn | hlin
  · rw [beq_iff_eq.mp hsyn]
  · simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hlin
    obtain ⟨⟨⟨hda, hdb⟩, h1⟩, h2⟩ := hlin
    have hda' : (a.terms.all fun p => (termValue ε ρ h p.1).isSome) = true :=
      List.all_eq_true.mpr fun p hp => (hda p hp).elim (hex p.1) (termDefined_sound ha)
    have hdb' : (b.terms.all fun p => (termValue ε ρ h p.1).isSome) = true :=
      List.all_eq_true.mpr fun p hp => (hdb p hp).elim (hex p.1) (termDefined_sound ha)
    have f1 := Linear.Known.entails_sound hK h1
    have f2 := Linear.Known.entails_sound hK h2
    simp only [Linear.Fact.Holds, eval_form_append, eval_form_neg] at f1 f2
    have hval : Linear.Form.eval (termValuation ε ρ h) a.terms + a.offset =
        Linear.Form.eval (termValuation ε ρ h) b.terms + b.offset := by omega
    simp only [IndexShift.eval, hda', hdb', ite_true]
    have hsum : (i : Int) + Linear.Form.eval (termValuation ε ρ h) a.terms + a.offset =
        (i : Int) + Linear.Form.eval (termValuation ε ρ h) b.terms + b.offset := by omega
    simp only [hsum]

/-- A checked read of a parallel array `(s', p')` at an affine index equal to `idx`. -/
def parallelSlotAt (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom)
    (extraDef : Term → Bool) (s' : Nat) (p' : List String) (idx : IndexShift) : Option Nat := do
  let a ← as.find? fun a => a.cond.isNone && match a.fact with
    | .element _ y j => readsPath ls s' p' y && shiftEqWith extraDef K as j idx
    | _ => false
  match a.fact with
  | .element r' _ _ => some r'
  | _ => none

theorem parallelSlotAt_read {K : Linear.Known Term} {ls : HeapLinks.Links} {as : List IndexAtom}
    {extraDef : Term → Bool} {s' r' : Nat} {p' : List String} {idx : IndexShift}
    {ρ : Env} {h : Heap} (hK : K.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls ρ h)
    (ha : IndexHolds ε as ρ h) (hex : ∀ t, extraDef t = true → (termValue ε ρ h t).isSome)
    (hm : parallelSlotAt K ls as extraDef s' p' idx = some r') :
    ∃ j : Nat, idx.eval ε ρ h 0 = some j ∧
      ∀ {a : Val} {st : Nat} {ls' : List (Option Nat)},
        readPath h (ρ s') p' = some a → elementsOf a = some st → h[st]?.bind spineEntries = some ls' →
        j < ls'.length ∧ (∀ l, ls'[j]? = some (some l) → h[l]? = some (ρ r')) ∧
        (ls'[j]? = some none → ρ r' = .undef) := by
  simp only [parallelSlotAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
  obtain ⟨at_, hfind, hm⟩ := hm
  have hc := List.find?_some hfind
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  obtain ⟨hcond, hc⟩ := hc
  have he := ha at_ (List.mem_of_find?_eq_some hfind) (fun b hb => by rw [hcond] at hb; cases hb)
  cases hf : at_.fact <;> simp only [hf] at hm hc he <;> try { cases hm }
  rename_i r0 y jIdx
  simp only [Option.some.injEq] at hm; subst hm
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hpath, hjeq⟩ := hc
  obtain ⟨sto0, ls0, j0, hs0, hl0, hj0, hlt, hpres, hhole⟩ := he
  have hjIdx : idx.eval ε ρ h 0 = some j0 := (shiftEqWith_eval hK ha hex hjeq).symm.trans hj0
  refine ⟨j0, hjIdx, fun hrp hsto hls' => ?_⟩
  have hya : _ = ρ y := readsPath_eq hl hpath hrp
  rw [← hya, hsto] at hs0; cases hs0
  rw [hls'] at hl0; cases hl0
  exact ⟨hlt, hpres, hhole⟩

/-- A checked read of a parallel array `(s', p')` at an index equal to `k + sh`. -/
def parallelSlot (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom) (s' : Nat) (p' : List String)
    (k : Nat) (sh : IndexShift := .zero) : Option Nat :=
  parallelSlotAt K ls as (· == .value k) s' p' (sh.addTerm (.value k))

theorem parallelSlot_read {K : Linear.Known Term} {ls : HeapLinks.Links} {as : List IndexAtom} {s' k r' i : Nat} {p' : List String}
    {sh : IndexShift} {ρ : Env} {h : Heap} (hK : K.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls ρ h) (ha : IndexHolds ε as ρ h)
    (hki : intValue (ρ k) = some (i : Int)) (hm : parallelSlot K ls as s' p' k sh = some r') :
    ∃ j : Nat, sh.eval ε ρ h i = some j ∧
      ∀ {a : Val} {st : Nat} {ls' : List (Option Nat)},
        readPath h (ρ s') p' = some a → elementsOf a = some st → h[st]?.bind spineEntries = some ls' →
        j < ls'.length ∧ (∀ l, ls'[j]? = some (some l) → h[l]? = some (ρ r')) ∧
        (ls'[j]? = some none → ρ r' = .undef) := by
  obtain ⟨j, hj, hread⟩ := parallelSlotAt_read hK hl ha
    (fun t ht => by rw [beq_iff_eq.mp ht]; simp [hki]) hm
  rw [IndexShift.eval_addTerm (by simpa using hki)] at hj
  exact ⟨j, hj, hread⟩

theorem parallelSlot_read0 {K : Linear.Known Term} {ls : HeapLinks.Links} {as : List IndexAtom} {s' k r' i : Nat}
    {p' : List String} {ρ : Env} {h : Heap} (hK : K.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls ρ h)
    (ha : IndexHolds ε as ρ h) (hki : intValue (ρ k) = some (i : Int)) (hm : parallelSlot K ls as s' p' k = some r')
    {a : Val} {st : Nat} {ls' : List (Option Nat)}
    (hrp : readPath h (ρ s') p' = some a) (hea : elementsOf a = some st) (hls' : h[st]?.bind spineEntries = some ls') :
    i < ls'.length ∧ (∀ l, ls'[i]? = some (some l) → h[l]? = some (ρ r')) ∧ (ls'[i]? = some none → ρ r' = .undef) := by
  obtain ⟨j, hj, hread⟩ := parallelSlot_read (sh := .zero) hK hl ha hki hm
  simp only [IndexShift.eval_zero, Option.some.injEq] at hj
  subst hj
  exact hread hrp hea hls'

def boundInstance (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom) (cls : List Nat) (k r : Nat) : Bound → Option Term
  | .offset d => (offsetSlot as cls k d).map Term.value
  | .parallel s' p' sh kind ep => (parallelSlot K ls as s' p' k sh).map fun r' => Term.now kind r' ep
  | b => some (b.inst k r)

/-- Instantiate a body clause at element read `(r, k)`, returning an `IndexFact`
where every parallel array reference resolves to an element read at `k + sh`. -/
def instantiateBodyClause (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom) (cls : List Nat) (r k : Nat) :
    BodyClause → Option IndexFact
  | .clause F => (F.mapVars (boundInstance K ls as cls k r)).map LinearClause.toIndexFact
  | .guarded (.self ep) tag b => (instantiateBodyClause K ls as cls r k b).map (.guarded r ep tag)
  | .guarded (.parallel s' p' sh ep) tag b => do
      let r' ← parallelSlot K ls as s' p' k sh
      let b' ← instantiateBodyClause K ls as cls r k b
      pure (.guarded r' ep tag b')
  | .either a b => do
      let a' ← instantiateBodyClause K ls as cls r k a
      let b' ← instantiateBodyClause K ls as cls r k b
      pure (.either a' b')

/-- Whether linear knowledge `K` refutes a linear fact `F`: for `c·x ≤ d`,
entails `-c·x ≤ -(d + 1)`; for `c·x ≠ d`, entails `c·x ≤ d` and `-c·x ≤ -d`. -/
def refutesLinear (K : Linear.Known Term) : Linear.Fact Term → Bool
  | .le form d => K.entails (.le (form.scale (-1)) (-(d + 1)))
  | .ne form d => K.entails (.le form d) && K.entails (.le (form.scale (-1)) (-d))

theorem refutesLinear_sound {K : Linear.Known Term} {v : Term → Int} {F : Linear.Fact Term}
    (hK : K.Holds v) (hr : refutesLinear K F = true) (hF : F.Holds v) : False := by
  cases F with
  | le form d =>
    have h1 := Linear.Known.entails_sound hK hr
    simp only [Linear.Fact.Holds, Linear.Form.eval_scale] at h1 hF
    omega
  | ne form d =>
    simp only [refutesLinear, Bool.and_eq_true] at hr
    have h1 := Linear.Known.entails_sound hK hr.1
    have h2 := Linear.Known.entails_sound hK hr.2
    simp only [Linear.Fact.Holds, Linear.Form.eval_scale] at h1 h2 hF
    omega

/-- Match an unconditional `atIndex` constant upper bound `b ≤ c`. -/
def matchAtIndexConstLe : IndexFact → Option (Nat × List String × IndexShift × Bound × Int)
  | .atIndex s p idx none (.atom (.le [(b, 1)] c)) => some (s, p, idx, b, c)
  | _ => none

/-- Match an unconditional `atIndex` constant lower bound `-b ≤ -c` (i.e. `c ≤ b`). -/
def matchAtIndexConstGe : IndexFact → Option (Nat × List String × IndexShift × Bound × Int)
  | .atIndex s p idx none (.atom (.le [(b, -1)] negc)) => some (s, p, idx, b, -negc)
  | _ => none

/-- Match an unconditional `atIndex` term upper bound `b - rhs ≤ 0`. -/
def matchAtIndexTermLe : IndexFact → Option (Nat × List String × IndexShift × Bound × Term)
  | .atIndex s p idx none (.atom (.le [(b, 1), (.free rhs, -1)] 0)) => some (s, p, idx, b, rhs)
  | _ => none

/-- Match an unconditional `atIndex` term lower bound `rhs - b ≤ 0`. -/
def matchAtIndexTermGe : IndexFact → Option (Nat × List String × IndexShift × Bound × Term)
  | .atIndex s p idx none (.atom (.le [(.free rhs, 1), (b, -1)] 0)) => some (s, p, idx, b, rhs)
  | _ => none

/-- Whether an index shift, read at `0`, is the integer the slot `k` holds:
a single alias of `k`, or entailed equal to it under `K`. -/
def shiftIsSlot (M : Nat → List Nat) (K : Linear.Known Term) (as : List IndexAtom) (k : Nat)
    (sh : IndexShift) : Bool :=
  (match sh.asSlot? with | some j => (M k).contains j | none => false) ||
  (sh.terms.all (fun q => termDefined as q.1) &&
    K.entails (.le (sh.terms ++ [(.value k, -1)]) (-sh.offset)) &&
    K.entails (.le ((.value k, 1) :: sh.terms.map fun q => (q.1, -q.2)) sh.offset))

theorem shiftIsSlot_sound {M : Nat → List Nat} {K : Linear.Known Term} {as : List IndexAtom} {k i j : Nat}
    {sh : IndexShift} {ρ : Env} {h : Heap}
    (hM : ∀ x, ∀ y ∈ M x, ρ y = ρ x) (hK : K.Holds (termValuation ε ρ h))
    (hki : intValue (ρ k) = some (i : Int)) (hm : shiftIsSlot M K as k sh = true)
    (hj : sh.eval ε ρ h 0 = some j) : j = i := by
  unfold shiftIsSlot at hm
  rcases Bool.or_eq_true_iff.mp hm with hm | hm
  · cases hs : sh.asSlot? with
    | none => rw [hs] at hm; cases hm
    | some j' =>
      rw [hs] at hm
      have hv := (IndexShift.eval_asSlot? hs).mp hj
      rw [hM k j' (List.contains_iff_mem.mp hm), hki] at hv
      exact_mod_cast (Option.some.inj hv).symm
  · simp only [Bool.and_eq_true] at hm
    obtain ⟨⟨-, h1⟩, h2⟩ := hm
    have f1 := Linear.Known.entails_sound hK h1
    have f2 := Linear.Known.entails_sound hK h2
    have hev := IndexShift.eval_eq hj
    simp only [Linear.Fact.Holds, eval_form_append_hk, eval_form_neg_hk, Linear.Form.eval, termValuation,
      termValue_value, hki, Option.getD_some] at f1 f2
    omega

/-- Resolve a direct element projection `kd` of `(s, p)[k]` to an integer
constant `c` from two unconditional `atIndex` constant bounds in `as`. -/
def atIndexConst (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom)
    (s : Nat) (p : List String) (k : Nat) (kd : Term.Kind) : Option Int :=
  let M := HeapLinks.aliases ls
  let S := pathSites M ls s p
  let matchesIdx := shiftIsSlot M K as k
  let matchesBound (b : Bound) : Bool :=
    b == .project kd [] || (kd == .value && b == .elem)
  as.findSome? fun a1 =>
    if a1.cond.isSome then none
    else match matchAtIndexConstLe a1.fact with
      | some (s1, p1, idx1, b1, c) =>
        if sitesMeet M S (pathSites M ls s1 p1) && matchesBound b1 && matchesIdx idx1 &&
            as.any (fun a2 => a2.cond.isNone && match matchAtIndexConstGe a2.fact with
              | some (s2, p2, idx2, b2, c2) =>
                sitesMeet M S (pathSites M ls s2 p2) && b2 == b1 && c2 == c && matchesIdx idx2
              | none => false)
        then some c else none
      | none => none

/-- Resolve a direct element projection `kd` of `(s, p)[k]` to a term `rhs`
from two unconditional `atIndex` term bounds in `as`. -/
def atIndexTerm (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom)
    (s : Nat) (p : List String) (k : Nat) (kd : Term.Kind) : Option Term :=
  let M := HeapLinks.aliases ls
  let S := pathSites M ls s p
  let matchesIdx := shiftIsSlot M K as k
  let matchesBound (b : Bound) : Bool :=
    b == .project kd [] || (kd == .value && b == .elem)
  as.findSome? fun a1 =>
    if a1.cond.isSome then none
    else match matchAtIndexTermLe a1.fact with
      | some (s1, p1, idx1, b1, rhs) =>
        if sitesMeet M S (pathSites M ls s1 p1) && matchesBound b1 && matchesIdx idx1 &&
            as.any (fun a2 => a2.cond.isNone && match matchAtIndexTermGe a2.fact with
              | some (s2, p2, idx2, b2, rhs2) =>
                sitesMeet M S (pathSites M ls s2 p2) && b2 == b1 && rhs2 == rhs && matchesIdx idx2
              | none => false)
        then some rhs else none
      | none => none

/-- Resolve a direct element projection `kd` (at empty element path `[]`) of
`(s, p)[k]` from two unconditional `atIndex` bounds in `as` equating it either
with an integer constant `c` (`Sum.inr c`) or with a term `rhs` (`Sum.inl rhs`). -/
def atIndexTermOrConst (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom)
    (s : Nat) (p : List String) (k : Nat) (kd : Term.Kind) : Option (Term ⊕ Int) :=
  match atIndexConst K ls as s p k kd with
  | some c => some (.inr c)
  | none => (atIndexTerm K ls as s p k kd).map .inl

/-- Instantiate a bound variable at index `k` of `(s, p)` using any element
reads (`parallelSlot`) or `atIndex` equalities (`atIndexTermOrConst`) in `as`. -/
def boundAtK (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom)
    (s : Nat) (p : List String) (k : Nat) : Bound → Option (Term ⊕ Int)
  | .index => some (.inl (.value k))
  | .elem =>
    match parallelSlot K ls as s p k with
    | some r => some (.inl (.value r))
    | none => atIndexTermOrConst K ls as s p k .value
  | .offset _ => none
  | .project kd ep =>
    match parallelSlot K ls as s p k with
    | some r => some (.inl (Term.now kd r ep))
    | none => if ep.isEmpty then atIndexTermOrConst K ls as s p k kd else none
  | .parallel s' p' sh kd ep =>
    if !sh.isZero then none else
    match parallelSlot K ls as s' p' k with
    | some r' => some (.inl (Term.now kd r' ep))
    | none => if ep.isEmpty then atIndexTermOrConst K ls as s' p' k kd else none
  | .free t => some (.inl t)

/-- Instantiate a body clause at index `k` of `(s, p)` without requiring a
runtime read of `(s, p)[k]` or of a pure element-tag target (`atIndex`), and
discharging disjuncts refuted by `K` (`refutesLinear`). -/
def instantiateBodyAtK (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom)
    (s : Nat) (p : List String) (k : Nat) : BodyClause → Option IndexFact
  | .clause F => (F.mapVarsOrConst (boundAtK K ls as s p k)).map LinearClause.toIndexFact
  | .guarded target tag b =>
    if impossibleBody b then
      match target with
      | .self [] => some (.atIndex s p (.ofSlot k) (some tag) (.atom (.le [] (-1))))
      | .parallel s' p' sh [] =>
        if sh.isZero then some (.atIndex s' p' (.ofSlot k) (some tag) (.atom (.le [] (-1)))) else none
      | _ => none
    else
      match target with
      | .self ep => do
          let r ← parallelSlot K ls as s p k
          let b' ← instantiateBodyAtK K ls as s p k b
          pure (.guarded r ep tag b')
      | .parallel s' p' sh ep =>
        if sh.isZero then do
          let r' ← parallelSlot K ls as s' p' k
          let b' ← instantiateBodyAtK K ls as s p k b
          pure (.guarded r' ep tag b')
        else none
  | .either a b =>
    match instantiateBodyAtK K ls as s p k a, instantiateBodyAtK K ls as s p k b with
    | some (.linear F), some b' => if refutesLinear K F then some b' else some (.either (.linear F) b')
    | some a', some (.linear F) => if refutesLinear K F then some a' else some (.either a' (.linear F))
    | some a', some b' => some (.either a' b')
    | _, _ => none

/-- Whether a body clause holds a disjunction of body clauses (`.either`),
at its top or beneath its guards. -/
def BodyClause.hasEither : BodyClause → Bool
  | .clause _ => false
  | .guarded _ _ b => b.hasEither
  | .either _ _ => true

/-- Instantiate disjunctive quantified clauses over `[start, stop)` at an index
`k` with `0 ≤ k`, `start ≤ k` and `k < stop`, without requiring a runtime read
of the root array at `k`. -/
def instantiateEveryAtK (K : Thunk (Linear.Known Term)) (ls : HeapLinks.Links) (as : List IndexAtom) (k : Nat) :
    IndexAtom → List IndexAtom
  | ⟨.every s p start stop body, none, _⟩ =>
    if intSlot as k && start.defined as && stop.defined as && body.any BodyClause.hasEither then
      let kB := IndexBound.ofTerm (.value k)
      if K.get.entails (.le [(.value k, -1)] 0) && K.get.entails (start.leFact kB) &&
          K.get.entails (kB.leFact stop 1) then
        body.filterMap fun B => (instantiateBodyAtK K.get ls as s p k B).map fun F => { fact := F }
      else []
    else []
  | _ => []

/-- Whether an unconditional `atIndex` fact in `as` proves that `(s', p')[k]`
is a present element satisfying `tag` (where `tag` does not hold of `undefined`). -/
def atIndexTag (K : Linear.Known Term) (ls : HeapLinks.Links) (as : List IndexAtom)
    (s' : Nat) (p' : List String) (k : Nat) (tag : GuardTag) : Bool :=
  !tag.holdsUndef &&
  let M := HeapLinks.aliases ls
  let S' := pathSites M ls s' p'
  as.any fun a => a.cond.isNone && match a.fact with
    | .atIndex s p idx (some g) body =>
      g == tag && impossibleLinearBody body &&
      sitesMeet M S' (pathSites M ls s p) &&
      shiftIsSlot M K as k idx
    | _ => false

/-- The facts a read of the element at the index the slot `k` holds, its
value in the slot `r`, states of a quantified fact over an array whose path
resolves to the read array `x`: each body clause with the index read as `k`
and the element as `r`, where `0 ≤ k < stop` (`every-read`). -/
def instantiateEvery (K : Thunk (Linear.Known Term)) (ls : HeapLinks.Links) (as : List IndexAtom) (cls : List Nat) (r x k : Nat) :
    IndexAtom → List IndexAtom
  | ⟨.every s p start stop body, none, _⟩ =>
    if readsPath ls s p x && intSlot as k && start.defined as && stop.defined as then
      let kB := IndexBound.ofTerm (.value k)
      if K.get.entails (start.leFact kB) && K.get.entails (kB.leFact stop 1) then
        body.filterMap fun B => (instantiateBodyClause K.get ls as cls r k B).map fun F => { fact := F }
      else []
    else []
  | _ => []

/-- Whether `k.values` excludes `t` for slot `r` (or one of its aliases). -/
def valExcludesTag (k : Knowledge) (r : Nat) (t : GuardTag) : Bool :=
  let rCls := HeapLinks.aliases k.links r
  k.values.any fun f => rCls.contains f.slot && onlyTag f.contents t.complement

theorem valExcludesTag_ne {k : Knowledge} {r : Nat} {t : GuardTag} {ρ : Env} {h : Heap}
    (hk : Holds k ε ρ h) (he : valExcludesTag k r t = true) : ¬ t.holds (ρ r) := by
  simp only [valExcludesTag, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem] at he
  obtain ⟨f, hf, hmem, hno⟩ := he
  have hv := hk.2.1 f hf
  rw [HeapLinks.aliases_eq hk.2.2.1 hmem] at hv
  exact GuardTag.complement_not_holds (onlyTag_mem hno hv)

/-- Instantiate an indexed-element fact (or a disjunction containing one) at an
element read `element r x i` when `s ∈ cls` and `idx = i`. -/
def instAtIndexFact (K : Thunk (Linear.Known Term)) (k : Knowledge) (cls kCls : List Nat) (r i : Nat) : IndexFact → Option IndexFact
  | .atIndex s [] idx guard body =>
    if !cls.contains s then none else
    let idxEq :=
      (idx.asSlot?.any kCls.contains) ||
      shiftEqWith (fun _ => false) K.get k.indices idx (.ofSlot i)
    if idxEq then
      (body.mapVars (boundInstance K.get k.links k.indices cls i r)).map fun G =>
        match guard with
        | none => G.toIndexFact
        | some g => if valExcludesTag k r g then G.toIndexFact else .guarded r [] g G.toIndexFact
    else none
  | .either A B =>
    match instAtIndexFact K k cls kCls r i A, instAtIndexFact K k cls kCls r i B with
    | some A', some B' => some (.either A' B')
    | some A', none => some (.either A' B)
    | none, some B' => some (.either A B')
    | none, none => none
  | _ => none

/-- The fact a read of the element at index `i`, its value in `r`, states of an
indexed-element fact (or disjunction containing one) over an array of the read
array's class `cls` when `idx` equals `i`. -/
def instantiateAtIndex (K : Thunk (Linear.Known Term)) (k : Knowledge) (cls kCls : List Nat) (r i : Nat) : IndexAtom → List IndexAtom
  | ⟨fact, none, _⟩ => match instAtIndexFact K k cls kCls r i fact with
    | some F' => [{ fact := F' }]
    | none => []
  | _ => []

/-- Hash-based deduplication dropping elements already in `seen` (`O(n)`). -/
def dedupNew {α : Type} [BEq α] [Hashable α] (seen : Std.HashSet α) (xs : List α) : List α :=
  (xs.foldl (fun (st : Std.HashSet α × List α) x =>
    if st.1.contains x then st else (st.1.insert x, x :: st.2)) (seen, [])).2.reverse

theorem dedupNew_sub {α : Type} [BEq α] [Hashable α] {seen : Std.HashSet α} {xs : List α} {a : α}
    (ha : a ∈ dedupNew seen xs) : a ∈ xs := by
  have hstep : ∀ (ys : List α) (s : Std.HashSet α) (acc : List α),
      (∀ x ∈ acc, x ∈ xs) → (∀ y ∈ ys, y ∈ xs) →
      ∀ x ∈ (ys.foldl (fun (st : Std.HashSet α × List α) y =>
        if st.1.contains y then st else (st.1.insert y, y :: st.2)) (s, acc)).2, x ∈ xs := by
    intro ys
    induction ys with
    | nil => intro s acc hacc _ x hx; exact hacc x hx
    | cons y ys ih =>
      intro s acc hacc hys
      simp only [List.foldl_cons]
      split
      · exact ih s acc hacc (fun z hz => hys z (List.mem_cons_of_mem _ hz))
      · exact ih _ (y :: acc) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hys z (List.mem_cons_self ..)
          · exact hacc z hz) (fun z hz => hys z (List.mem_cons_of_mem _ hz))
  unfold dedupNew at ha
  exact hstep xs seen [] (fun _ h => by cases h) (fun _ h => h) a (List.mem_reverse.mp ha)

/-- The facts each element read (bare or guarded by a slot tag) the atoms state
instantiates (`instantiateEvery`, `instantiateAtIndex`). -/
def elementFacts (k : Knowledge) : List IndexAtom :=
  let everys := k.indices.filter fun a => a.cond.isNone && match a.fact with | .every .. => true | _ => false
  let atIdxs := k.indices.filter fun a => a.cond.isNone && a.fact.hasAtIndex
  if everys.isEmpty && atIdxs.isEmpty then [] else
  let elems := k.indices.filterMap fun a => match a with
    | ⟨.element r x idx, none, _⟩ => idx.asSlot?.map fun i => (r, x, i)
    | _ => none
  let guardedElems := k.indices.filterMap fun a => match a with
    | ⟨.guarded g [] tag (.element r x idx), none, _⟩ => idx.asSlot?.map fun i => (g, tag, r, x, i)
    | _ => none
  if elems.isEmpty && guardedElems.isEmpty then [] else
  let am := HeapLinks.aliasesMap k.links
  let K := Thunk.mk fun _ => Linear.Known.build (linearRaw k.indices) []
  elems.flatMap (fun (r, x, i) =>
    let cls := HeapLinks.aliasesOf am x
    let kCls := if atIdxs.isEmpty then [] else HeapLinks.aliasesOf am i
    everys.flatMap (instantiateEvery K k.links k.indices cls r x i) ++
    everys.flatMap (instantiateEveryAtK K k.links k.indices i) ++
    atIdxs.flatMap (instantiateAtIndex K k cls kCls r i)) ++
  guardedElems.flatMap fun (g, tag, r, x, i) =>
    let cls := HeapLinks.aliasesOf am x
    (everys.flatMap (instantiateEvery K k.links k.indices cls r x i)).map fun a =>
      { fact := match a.fact with
        | .guarded g' [] tag' _ => if g' == g && tag' == tag then a.fact else .guarded g [] tag a.fact
        | _ => .guarded g [] tag a.fact }

/-- Knowledge with its element reads' instances added. -/
def elementInstances (k : Knowledge) : Knowledge :=
  let ef := dedupNew (Std.HashSet.ofList k.indices) (elementFacts k)
  if ef.isEmpty then k else { k with indices := k.indices ++ ef }

private theorem linearClause_holdsAt_mapVars_imp {V W : Type} {f : V → Option W}
    {val : V → Option Int} {val' : W → Option Int}
    {F : LinearClause V} {G : LinearClause W} (hm : F.mapVars f = some G)
    (hf : ∀ x ∈ F.vars, ∀ y n, f x = some y → val x = some n → val' y = some n)
    (hF : F.HoldsAt val) : G.HoldsAt val' := by
  induction F generalizing G with
  | atom F =>
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp hm
    refine (factAt_mapVars hG (val := val) (val' := val') ?_).mpr hF
    intro x hx y hy
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
    rw [hn]; exact hf x hx y n hy hn
  | either A B ihA ihB =>
    simp only [LinearClause.mapVars, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨A', hA, B', hB, rfl⟩ := hm
    exact hF.imp (ihA hA fun x hx => hf x (List.mem_append_left _ hx))
      (ihB hB fun x hx => hf x (List.mem_append_right _ hx))

theorem instantiateBodyClause_holds {K : Linear.Known Term} {ls_links : HeapLinks.Links} {as : List IndexAtom} {cls : List Nat}
    {r x k sto i : Nat} {ls : List (Option Nat)} {ρ : Env} {h : Heap}
    (hK : K.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls_links ρ h) (ha : IndexHolds ε as ρ h)
    (hcls : ∀ y ∈ cls, ρ y = ρ x) (hsto : elementsOf (ρ x) = some sto)
    (hls : h[sto]?.bind spineEntries = some ls) (hki : intValue (ρ k) = some (i : Int))
    (hlt : i < ls.length) (hpres : ∀ l, ls[i]? = some (some l) → h[l]? = some (ρ r))
    (hhole : ls[i]? = some none → ρ r = .undef) :
    ∀ {B : BodyClause} {G : IndexFact},
      instantiateBodyClause K ls_links as cls r k B = some G →
      B.HoldsAt ε ρ h ls i → G.HoldsAt ε ρ h
  | .clause F, G, hinst, hB => by
    obtain ⟨G', hmG, rfl⟩ := Option.map_eq_some_iff.mp hinst
    refine LinearClause.toIndexFact_holds.mpr (linearClause_holdsAt_mapVars_imp hmG (fun y _ t n ht hn => ?_) hB)
    cases y with
    | offset d =>
      obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp ht
      rw [offsetSlot_value ha hcls hsto hls hki hr]; exact hn
    | index =>
      simp only [boundInstance, Option.some.injEq] at ht; subst ht
      simp only [Bound.inst, termValue_value, hki]
      simpa [boundValue] using hn
    | elem =>
      simp only [boundInstance, Option.some.injEq] at ht; subst ht
      simp only [Bound.inst, termValue_value]
      simp only [boundValue, elementInt] at hn
      cases hli : ls[i]? with
      | none => simp at hli; omega
      | some o =>
        cases o with
        | none => simp [hli] at hn
        | some l => simp only [hli, hpres l hli, Option.bind_some] at hn; exact hn
    | project kind path =>
      simp only [boundInstance, Option.some.injEq] at ht; subst ht
      simp only [Bound.inst, termValue, termAt, Bool.false_eq_true, ite_false]
      simp only [boundValue] at hn
      cases hli : ls[i]? with
      | none => simp at hli; omega
      | some o =>
        cases o with
        | none => simp [hli] at hn
        | some l =>
          simp only [hli, hpres l hli, Option.bind_some] at hn
          exact hn
    | parallel s' p' sh kind ep =>
      obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp ht
      obtain ⟨j, hsh, hread'⟩ := parallelSlot_read hK hl ha hki hr'
      simp only [boundValue, hsh] at hn
      cases hrp : readPath h (ρ s') p' with
      | none => simp [hrp] at hn
      | some a =>
        cases hea : elementsOf a with
        | none => simp [hrp, hea] at hn
        | some st' =>
          cases hls' : h[st']?.bind spineEntries with
          | none => simp [hrp, hea, hls'] at hn
          | some ls' =>
            obtain ⟨hlt', hpres', hhole'⟩ := hread' hrp hea hls'
            simp only [hrp, hea, hls'] at hn
            cases hli : ls'[j]? with
            | none => simp at hli; omega
            | some o =>
              cases o with
              | none => simp [hli] at hn
              | some l =>
                simp only [hli, hpres' l hli, Option.bind_some] at hn
                simpa [termValue, termAt, Bool.false_eq_true, ite_false] using hn
    | free t => cases ht; exact hn
  | .guarded (.self ep) tag b, G, hinst, hB => by
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hinst
    have hself : ∀ w, (ElemTarget.self ep).read ε ρ h ls i = some w → readGuard h (ρ r) ep = some w := by
      intro w hw
      simp only [ElemTarget.read] at hw
      cases hli : ls[i]? with
      | none => simp [hli] at hw
      | some o =>
        cases o with
        | none => simp [hli] at hw
        | some l =>
          simp only [hli] at hw
          obtain ⟨v, hv, hrg⟩ := Option.bind_eq_some_iff.mp hw
          have hveq : v = ρ r := Option.some.inj (hv.symm.trans (hpres l hli))
          subst hveq
          exact hrg
    rcases hB with ⟨w, hw, htag⟩ | ⟨hpath, hb⟩
    · exact ⟨w, hself w hw, .inl htag⟩
    · have hbH := instantiateBodyClause_holds hK hl ha hcls hsto hls hki hlt hpres hhole hb' hb
      cases ep with
      | nil => exact ⟨ρ r, rfl, .inr hbH⟩
      | cons f p =>
        obtain ⟨w, hw⟩ := hpath rfl
        exact ⟨w, hself w hw, .inr hbH⟩
  | .guarded (.parallel s' p' sh ep) tag b, G, hinst, hB => by
    simp only [instantiateBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hinst
    obtain ⟨r', hr', b', hb', rfl⟩ := hinst
    obtain ⟨j, hsh, hread'⟩ := parallelSlot_read hK hl ha hki hr'
    have hpar : ∀ w, (ElemTarget.parallel s' p' sh ep).read ε ρ h ls i = some w → readGuard h (ρ r') ep = some w := by
      intro w hw
      simp only [ElemTarget.read, hsh] at hw
      cases hrp : readPath h (ρ s') p' with
      | none => simp [hrp] at hw
      | some a =>
        simp only [hrp] at hw
        cases hea : elementsOf a with
        | none => simp [hea] at hw
        | some st' =>
          simp only [hea] at hw
          cases hls' : h[st']?.bind spineEntries with
          | none => simp [hls'] at hw
          | some ls' =>
            simp only [hls'] at hw
            obtain ⟨-, hpres', -⟩ := hread' hrp hea hls'
            cases hli : ls'[j]? with
            | none => simp [hli] at hw
            | some o =>
              cases o with
              | none => simp [hli] at hw
              | some l =>
                simp only [hli] at hw
                obtain ⟨v, hv, hrg⟩ := Option.bind_eq_some_iff.mp hw
                have hveq : v = ρ r' := Option.some.inj (hv.symm.trans (hpres' l hli))
                subst hveq
                exact hrg
    rcases hB with ⟨w, hw, htag⟩ | ⟨hpath, hb⟩
    · exact ⟨w, hpar w hw, .inl htag⟩
    · have hbH := instantiateBodyClause_holds hK hl ha hcls hsto hls hki hlt hpres hhole hb' hb
      obtain ⟨w, hw⟩ := hpath rfl
      exact ⟨w, hpar w hw, .inr hbH⟩
  | .either a b, G, hinst, hB => by
    simp only [instantiateBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hinst
    obtain ⟨a', ha', b', hb', rfl⟩ := hinst
    exact hB.imp
      (instantiateBodyClause_holds hK hl ha hcls hsto hls hki hlt hpres hhole ha')
      (instantiateBodyClause_holds hK hl ha hcls hsto hls hki hlt hpres hhole hb')

private theorem matchAtIndexConstLe_inv {F : IndexFact} {s : Nat} {p : List String} {idx : IndexShift} {b : Bound} {c : Int}
    (h : matchAtIndexConstLe F = some (s, p, idx, b, c)) :
    F = .atIndex s p idx none (.atom (.le [(b, 1)] c)) := by
  unfold matchAtIndexConstLe at h
  split at h <;> cases h; rfl

private theorem matchAtIndexConstGe_inv {F : IndexFact} {s : Nat} {p : List String} {idx : IndexShift} {b : Bound} {c : Int}
    (h : matchAtIndexConstGe F = some (s, p, idx, b, c)) :
    ∃ negc, F = .atIndex s p idx none (.atom (.le [(b, -1)] negc)) ∧ c = -negc := by
  unfold matchAtIndexConstGe at h
  split at h
  · rename_i s0 p0 idx0 b0 negc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨negc, rfl, rfl⟩
  · cases h

private theorem matchAtIndexTermLe_inv {F : IndexFact} {s : Nat} {p : List String} {idx : IndexShift} {b : Bound} {rhs : Term}
    (h : matchAtIndexTermLe F = some (s, p, idx, b, rhs)) :
    F = .atIndex s p idx none (.atom (.le [(b, 1), (.free rhs, -1)] 0)) := by
  unfold matchAtIndexTermLe at h
  split at h <;> cases h; rfl

private theorem matchAtIndexTermGe_inv {F : IndexFact} {s : Nat} {p : List String} {idx : IndexShift} {b : Bound} {rhs : Term}
    (h : matchAtIndexTermGe F = some (s, p, idx, b, rhs)) :
    F = .atIndex s p idx none (.atom (.le [(.free rhs, 1), (b, -1)] 0)) := by
  unfold matchAtIndexTermGe at h
  split at h <;> cases h; rfl

private theorem boundValue_project_eq_elem {ε : EntryState} {ρ : Env} {h : Heap} {ls : List (Option Nat)} {i : Nat}
    {kd : Term.Kind} {b : Bound} (hb : (b == .project kd [] || (kd == .value && b == .elem)) = true) :
    boundValue ε ρ h ls i b = boundValue ε ρ h ls i (.project kd []) := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  rcases hb with rfl | ⟨rfl, rfl⟩
  · rfl
  · simp only [boundValue, elementInt]
    cases hli : ls[i]? with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some l =>
        cases h[l]? with
        | none => rfl
        | some v => simp [termValue, termAt, readPath, kindValue]

/-- `atIndexTermOrConst` is sound: if it resolves `(s, p)[k]`'s `kd` projection
to `Sum.inr c`, then `boundValue` equals `some c`; if to `Sum.inl rhs`, then
`boundValue` equals `termValue ε ρ h rhs` (and is defined). -/
theorem atIndexTermOrConst_read {K : Linear.Known Term} {ls_links : HeapLinks.Links} {as : List IndexAtom}
    {s k sto i : Nat} {p : List String} {kd : Term.Kind} {res : Term ⊕ Int}
    {w0 : Val} {ls : List (Option Nat)} {ρ : Env} {h : Heap}
    (hK : K.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls_links ρ h) (ha : IndexHolds ε as ρ h)
    (hwp : readPath h (ρ s) p = some w0) (hsto : elementsOf w0 = some sto)
    (hls : h[sto]?.bind spineEntries = some ls) (hki : intValue (ρ k) = some (i : Int))
    (hres : atIndexTermOrConst K ls_links as s p k kd = some res) :
    match res with
    | .inr c => boundValue ε ρ h ls i (.project kd []) = some c
    | .inl rhs => ∃ z, termValue ε ρ h rhs = some z ∧ boundValue ε ρ h ls i (.project kd []) = some z := by
  have hM : ∀ x, ∀ y ∈ HeapLinks.aliases ls_links x, ρ y = ρ x := fun _ _ hy => HeapLinks.aliases_eq hl hy
  have hidx_eq : ∀ {idxT : IndexShift} {j : Nat},
      shiftIsSlot (HeapLinks.aliases ls_links) K as k idxT = true →
      idxT.eval ε ρ h 0 = some j → j = i := fun hm hj => shiftIsSlot_sound hM hK hki hm hj
  unfold atIndexTermOrConst at hres
  cases hbc : atIndexConst K ls_links as s p k kd with
  | some c0 =>
    rw [hbc] at hres
    cases hres
    unfold atIndexConst at hbc
    dsimp only at hbc
    obtain ⟨_, a1, _, hsp1, hm1, -⟩ := List.findSome?_eq_some_iff.mp hbc
    have ha1 : a1 ∈ as := hsp1 ▸ List.mem_append_right _ (List.mem_cons_self ..)
    split at hm1
    · cases hm1
    rename_i hc1
    cases hml1 : matchAtIndexConstLe a1.fact with
    | none => rw [hml1] at hm1; cases hm1
    | some v1 =>
      obtain ⟨s1, p1, idx1, b1, c⟩ := v1
      simp only [hml1] at hm1
      split at hm1
      · rename_i hcond
        cases hm1
        simp only [Bool.and_eq_true, List.any_eq_true] at hcond
        obtain ⟨⟨⟨hs1, hb1⟩, hi1⟩, a2, ha2, hc2, hm2⟩ := hcond
        cases hml2 : matchAtIndexConstGe a2.fact with
        | none => rw [hml2] at hm2; cases hm2
        | some v2 =>
          obtain ⟨s2, p2, idx2, b2, c2⟩ := v2
          simp only [hml2] at hm2
          simp only [Bool.and_eq_true, beq_iff_eq] at hm2
          obtain ⟨⟨⟨hs2, rfl⟩, rfl⟩, hi2⟩ := hm2
          have hf1 := ha a1 ha1 fun _ h => by simp only [Option.isSome_iff_exists] at hc1; exact absurd ⟨_, h⟩ hc1
          have hf2 := ha a2 ha2 fun _ h => by rw [Option.isNone_iff_eq_none.mp hc2] at h; cases h
          rw [matchAtIndexConstLe_inv hml1] at hf1
          obtain ⟨negc, hfeq2, hc_eq⟩ := matchAtIndexConstGe_inv hml2
          rw [hfeq2] at hf2
          obtain ⟨w1, sto1, ls1, j1, hwp1, hsto1, hls1, hj1, _, hbody1⟩ := hf1
          obtain ⟨w2, sto2, ls2, j2, hwp2, hsto2, hls2, hj2, _, hbody2⟩ := hf2
          have hji1 : j1 = i := hidx_eq hi1 hj1
          have hji2 : j2 = i := hidx_eq hi2 hj2
          subst hji1; subst hji2
          have hw1 : w1 = w0 := Option.some.inj (hwp1.symm.trans ((sitesMeet_read hM hl hs1).symm.trans hwp))
          have hw2 : w2 = w0 := Option.some.inj (hwp2.symm.trans ((sitesMeet_read hM hl hs2).symm.trans hwp))
          subst hw1; subst hw2
          rw [hsto] at hsto1 hsto2; cases hsto1; cases hsto2
          rw [hls] at hls1 hls2; cases hls1; cases hls2
          dsimp only at hbody1 hbody2
          obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (hbody1.1 b2 (by simp [Linear.Fact.vars]))
          have hl1 := hbody1.2
          have hl2 := hbody2.2
          simp only [Linear.Fact.Holds, Linear.Form.eval, hz, Option.getD_some] at hl1 hl2
          have hzeq : z = -negc := by omega
          subst hzeq
          dsimp only
          rw [← boundValue_project_eq_elem hb1, hz, hc_eq]
      · cases hm1
  | none =>
    rw [hbc] at hres
    obtain ⟨rhs0, hbt, rfl⟩ := Option.map_eq_some_iff.mp hres
    unfold atIndexTerm at hbt
    dsimp only at hbt
    obtain ⟨_, a1, _, hsp1, hm1, -⟩ := List.findSome?_eq_some_iff.mp hbt
    have ha1 : a1 ∈ as := hsp1 ▸ List.mem_append_right _ (List.mem_cons_self ..)
    split at hm1
    · cases hm1
    rename_i hc1
    cases hml1 : matchAtIndexTermLe a1.fact with
    | none => rw [hml1] at hm1; cases hm1
    | some v1 =>
      obtain ⟨s1, p1, idx1, b1, rhs⟩ := v1
      simp only [hml1] at hm1
      split at hm1
      · rename_i hcond
        cases hm1
        simp only [Bool.and_eq_true, List.any_eq_true] at hcond
        obtain ⟨⟨⟨hs1, hb1⟩, hi1⟩, a2, ha2, hc2, hm2⟩ := hcond
        cases hml2 : matchAtIndexTermGe a2.fact with
        | none => rw [hml2] at hm2; cases hm2
        | some v2 =>
          obtain ⟨s2, p2, idx2, b2, rhs2⟩ := v2
          simp only [hml2] at hm2
          simp only [Bool.and_eq_true, beq_iff_eq] at hm2
          obtain ⟨⟨⟨hs2, rfl⟩, rfl⟩, hi2⟩ := hm2
          have hf1 := ha a1 ha1 fun _ h => by simp only [Option.isSome_iff_exists] at hc1; exact absurd ⟨_, h⟩ hc1
          have hf2 := ha a2 ha2 fun _ h => by rw [Option.isNone_iff_eq_none.mp hc2] at h; cases h
          rw [matchAtIndexTermLe_inv hml1] at hf1
          rw [matchAtIndexTermGe_inv hml2] at hf2
          obtain ⟨w1, sto1, ls1, j1, hwp1, hsto1, hls1, hj1, _, hbody1⟩ := hf1
          obtain ⟨w2, sto2, ls2, j2, hwp2, hsto2, hls2, hj2, _, hbody2⟩ := hf2
          have hji1 : j1 = i := hidx_eq hi1 hj1
          have hji2 : j2 = i := hidx_eq hi2 hj2
          subst hji1; subst hji2
          have hw1 : w1 = w0 := Option.some.inj (hwp1.symm.trans ((sitesMeet_read hM hl hs1).symm.trans hwp))
          have hw2 : w2 = w0 := Option.some.inj (hwp2.symm.trans ((sitesMeet_read hM hl hs2).symm.trans hwp))
          subst hw1; subst hw2
          rw [hsto] at hsto1 hsto2; cases hsto1; cases hsto2
          rw [hls] at hls1 hls2; cases hls1; cases hls2
          dsimp only at hbody1 hbody2
          obtain ⟨zb, hzb⟩ := Option.isSome_iff_exists.mp (hbody1.1 b2 (by simp [Linear.Fact.vars]))
          obtain ⟨zr, hzr⟩ := Option.isSome_iff_exists.mp (hbody1.1 (.free rhs2) (by simp [Linear.Fact.vars]))
          have hl1 := hbody1.2
          have hl2 := hbody2.2
          simp only [Linear.Fact.Holds, Linear.Form.eval, hzb, hzr, Option.getD_some] at hl1 hl2
          have hzeq : zb = zr := by omega
          subst hzeq
          exact ⟨zb, hzr, by rw [← boundValue_project_eq_elem hb1, hzb]⟩
      · cases hm1

/-- If `atIndexTermOrConst` resolves `(s, p)[k]`'s `kd` projection, then
`(s, p)` reads a value with a live spine in `h`. -/
theorem atIndexTermOrConst_spine {K : Linear.Known Term} {ls_links : HeapLinks.Links} {as : List IndexAtom}
    {s k : Nat} {p : List String} {kd : Term.Kind} {res : Term ⊕ Int} {ρ : Env} {h : Heap}
    (hl : HeapLinks.Holds ls_links ρ h) (ha : IndexHolds ε as ρ h)
    (hres : atIndexTermOrConst K ls_links as s p k kd = some res) :
    ∃ w0 st ls, readPath h (ρ s) p = some w0 ∧ elementsOf w0 = some st ∧ h[st]?.bind spineEntries = some ls := by
  have hM : ∀ x, ∀ y ∈ HeapLinks.aliases ls_links x, ρ y = ρ x := fun _ _ hy => HeapLinks.aliases_eq hl hy
  unfold atIndexTermOrConst at hres
  cases hbc : atIndexConst K ls_links as s p k kd with
  | some c0 =>
    unfold atIndexConst at hbc; dsimp only at hbc
    obtain ⟨_, a1, _, hsp1, hm1, -⟩ := List.findSome?_eq_some_iff.mp hbc
    have ha1 : a1 ∈ as := hsp1 ▸ List.mem_append_right _ (List.mem_cons_self ..)
    split at hm1
    · cases hm1
    rename_i hc1
    cases hml1 : matchAtIndexConstLe a1.fact with
    | none => rw [hml1] at hm1; cases hm1
    | some v1 =>
      obtain ⟨s1, p1, idx1, b1, c⟩ := v1
      simp only [hml1] at hm1
      split at hm1
      · rename_i hcond
        have hs1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).1).1
        have hf1 := ha a1 ha1 fun _ h => by simp only [Option.isSome_iff_exists] at hc1; exact absurd ⟨_, h⟩ hc1
        rw [matchAtIndexConstLe_inv hml1] at hf1
        obtain ⟨w1, st1, ls1, _, hwp1, hsto1, hls1, -⟩ := hf1
        exact ⟨w1, st1, ls1, (sitesMeet_read hM hl hs1).trans hwp1, hsto1, hls1⟩
      · cases hm1
  | none =>
    rw [hbc] at hres
    obtain ⟨rhs0, hbt, -⟩ := Option.map_eq_some_iff.mp hres
    unfold atIndexTerm at hbt; dsimp only at hbt
    obtain ⟨_, a1, _, hsp1, hm1, -⟩ := List.findSome?_eq_some_iff.mp hbt
    have ha1 : a1 ∈ as := hsp1 ▸ List.mem_append_right _ (List.mem_cons_self ..)
    split at hm1
    · cases hm1
    rename_i hc1
    cases hml1 : matchAtIndexTermLe a1.fact with
    | none => rw [hml1] at hm1; cases hm1
    | some v1 =>
      obtain ⟨s1, p1, idx1, b1, rhs⟩ := v1
      simp only [hml1] at hm1
      split at hm1
      · rename_i hcond
        have hs1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcond).1).1).1
        have hf1 := ha a1 ha1 fun _ h => by simp only [Option.isSome_iff_exists] at hc1; exact absurd ⟨_, h⟩ hc1
        rw [matchAtIndexTermLe_inv hml1] at hf1
        obtain ⟨w1, st1, ls1, _, hwp1, hsto1, hls1, -⟩ := hf1
        exact ⟨w1, st1, ls1, (sitesMeet_read hM hl hs1).trans hwp1, hsto1, hls1⟩
      · cases hm1

private theorem linearClause_holdsAt_mapVarsOrConst_imp {f : V → Option (W ⊕ Int)}
    {val : V → Option Int} {val' : W → Option Int} {F : LinearClause V} {G : LinearClause W}
    (hm : F.mapVarsOrConst f = some G)
    (hf : ∀ x ∈ F.vars, ∀ n, val x = some n →
      (∀ y, f x = some (.inl y) → val' y = some n) ∧
      (∀ v, f x = some (.inr v) → n = v))
    (hF : F.HoldsAt val) : G.HoldsAt val' := by
  induction F generalizing G with
  | atom F =>
    obtain ⟨G, hG, rfl⟩ := Option.map_eq_some_iff.mp hm
    refine (LinearClause.factAt_mapVarsOrConst hG (val := val) (val' := val') ?_).mpr hF
    intro x hx
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hF.1 x hx)
    have hfx := hf x hx n hn
    exact ⟨fun y hy => by rw [hn, hfx.1 y hy], fun v hv => by rw [hn, hfx.2 v hv]⟩
  | either A B ihA ihB =>
    simp only [LinearClause.mapVarsOrConst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨A', hA, B', hB, rfl⟩ := hm
    exact hF.imp (ihA hA fun x hx => hf x (List.mem_append_left _ hx))
      (ihB hB fun x hx => hf x (List.mem_append_right _ hx))

theorem instantiateBodyAtK_holds {K : Linear.Known Term} {ls_links : HeapLinks.Links} {as : List IndexAtom}
    {s k sto i : Nat} {p : List String} {w0 : Val} {ls : List (Option Nat)} {ρ : Env} {h : Heap}
    (hK : K.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls_links ρ h) (ha : IndexHolds ε as ρ h)
    (hwp : readPath h (ρ s) p = some w0) (hsto : elementsOf w0 = some sto)
    (hls : h[sto]?.bind spineEntries = some ls) (hki : intValue (ρ k) = some (i : Int)) :
    ∀ {B : BodyClause} {G : IndexFact},
      instantiateBodyAtK K ls_links as s p k B = some G →
      B.HoldsAt ε ρ h ls i → G.HoldsAt ε ρ h
  | .clause F, G, hinst, hB => by
    obtain ⟨G', hmG, rfl⟩ := Option.map_eq_some_iff.mp hinst
    refine LinearClause.toIndexFact_holds.mpr (linearClause_holdsAt_mapVarsOrConst_imp hmG (fun y _ n hn => ?_) hB)
    cases y with
    | index =>
      refine ⟨fun t ht => ?_, fun v hv => by simp [boundAtK] at hv⟩
      simp only [boundAtK, Option.some.injEq, Sum.inl.injEq] at ht; subst ht
      simp only [boundValue, Option.some.injEq] at hn; subst hn
      exact hki
    | elem =>
      have hproj_elem : boundValue ε ρ h ls i (.project .value []) = some n := by
        rw [← boundValue_project_eq_elem (b := .elem) (kd := .value) (by decide)]; exact hn
      cases hp : parallelSlot K ls_links as s p k with
      | some r =>
        obtain ⟨-, hpres, -⟩ := parallelSlot_read0 hK hl ha hki hp hwp hsto hls
        refine ⟨fun t ht => ?_, fun v hv => by simp [boundAtK, hp] at hv⟩
        simp only [boundAtK, hp, Option.some.injEq, Sum.inl.injEq] at ht; subst ht
        simp only [boundValue, elementInt] at hn
        split at hn
        · rename_i l hli
          obtain ⟨v, hv, hi⟩ := Option.bind_eq_some_iff.mp hn
          have hveq : v = ρ r := Option.some.inj (hv.symm.trans (hpres l hli))
          subst hveq; exact hi
        · cases hn
      | none =>
        refine ⟨fun t ht => ?_, fun v hv => ?_⟩
        · simp only [boundAtK, hp] at ht
          obtain ⟨z, hz, hzb⟩ := atIndexTermOrConst_read hK hl ha hwp hsto hls hki ht
          rw [hproj_elem] at hzb; cases hzb; exact hz
        · simp only [boundAtK, hp] at hv
          have hvb := atIndexTermOrConst_read hK hl ha hwp hsto hls hki hv
          rw [hproj_elem] at hvb; exact Option.some.inj hvb
    | offset _ => exact ⟨fun _ ht => by simp [boundAtK] at ht, fun _ hv => by simp [boundAtK] at hv⟩
    | project kd ep =>
      cases hp : parallelSlot K ls_links as s p k with
      | some r =>
        obtain ⟨-, hpres, -⟩ := parallelSlot_read0 hK hl ha hki hp hwp hsto hls
        refine ⟨fun t ht => ?_, fun v hv => by simp [boundAtK, hp] at hv⟩
        simp only [boundAtK, hp, Option.some.injEq, Sum.inl.injEq] at ht; subst ht
        simp only [boundValue] at hn
        split at hn
        · rename_i l hli
          obtain ⟨v, hv, htv⟩ := Option.bind_eq_some_iff.mp hn
          have hveq : v = ρ r := Option.some.inj (hv.symm.trans (hpres l hli))
          subst hveq; exact htv
        · cases hn
      | none =>
        cases ep with
        | cons _ _ => exact ⟨fun _ ht => by simp [boundAtK, hp] at ht, fun _ hv => by simp [boundAtK, hp] at hv⟩
        | nil =>
          refine ⟨fun t ht => ?_, fun v hv => ?_⟩
          · simp only [boundAtK, hp, List.isEmpty_nil, ite_true] at ht
            obtain ⟨z, hz, hzb⟩ := atIndexTermOrConst_read hK hl ha hwp hsto hls hki ht
            rw [hn] at hzb; cases hzb; exact hz
          · simp only [boundAtK, hp, List.isEmpty_nil, ite_true] at hv
            have hvb := atIndexTermOrConst_read hK hl ha hwp hsto hls hki hv
            rw [hn] at hvb; exact Option.some.inj hvb
    | parallel s' p' sh kd ep =>
      cases hz : sh.isZero
      · exact ⟨fun _ ht => by simp [boundAtK, hz] at ht, fun _ hv => by simp [boundAtK, hz] at hv⟩
      have hsh := IndexShift.eq_zero_of_isZero hz
      subst hsh
      simp only [boundValue, IndexShift.eval_zero] at hn
      cases hrp : readPath h (ρ s') p' with
      | none => simp [hrp] at hn
      | some a =>
        simp only [hrp] at hn
        cases hea : elementsOf a with
        | none => simp [hea] at hn
        | some st' =>
          simp only [hea] at hn
          cases hls' : h[st']?.bind spineEntries with
          | none => simp [hls'] at hn
          | some ls' =>
            simp only [hls'] at hn
            cases hp : parallelSlot K ls_links as s' p' k with
            | some r' =>
              obtain ⟨-, hpres', -⟩ := parallelSlot_read0 hK hl ha hki hp hrp hea hls'
              refine ⟨fun t ht => ?_, fun v hv => by simp [boundAtK, hp] at hv⟩
              simp only [boundAtK, hp, IndexShift.isZero_zero, Bool.not_true, Bool.false_eq_true, ite_false,
                Option.some.injEq, Sum.inl.injEq] at ht; subst ht
              split at hn
              · rename_i l hli
                obtain ⟨v, hv, htv⟩ := Option.bind_eq_some_iff.mp hn
                have hveq : v = ρ r' := Option.some.inj (hv.symm.trans (hpres' l hli))
                subst hveq; exact htv
              · cases hn
            | none =>
              cases ep with
              | cons _ _ => exact ⟨fun _ ht => by simp [boundAtK, hp] at ht, fun _ hv => by simp [boundAtK, hp] at hv⟩
              | nil =>
                have hn' : boundValue ε ρ h ls' i (.project kd []) = some n := hn
                refine ⟨fun t ht => ?_, fun v hv => ?_⟩
                · simp only [boundAtK, hp, IndexShift.isZero_zero, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true] at ht
                  obtain ⟨z, hz, hzb⟩ := atIndexTermOrConst_read hK hl ha hrp hea hls' hki ht
                  rw [hn'] at hzb; cases hzb; exact hz
                · simp only [boundAtK, hp, IndexShift.isZero_zero, Bool.not_true, Bool.false_eq_true, ite_false, List.isEmpty_nil, ite_true] at hv
                  have hvb := atIndexTermOrConst_read hK hl ha hrp hea hls' hki hv
                  rw [hn'] at hvb; exact Option.some.inj hvb
    | free t' =>
      refine ⟨fun t ht => ?_, fun v hv => by simp [boundAtK] at hv⟩
      simp only [boundAtK, Option.some.injEq, Sum.inl.injEq] at ht; subst ht; exact hn
  | .guarded target tag b, G, hinst, hB => by
    have hkOf : (IndexShift.ofSlot k).eval ε ρ h 0 = some i := IndexShift.eval_ofSlot.mpr hki
    simp only [instantiateBodyAtK] at hinst
    split at hinst
    · rename_i himp
      have htg : ∃ w, target.read ε ρ h ls i = some w ∧ tag.holds w := by
        rcases hB with h1 | ⟨_, hb⟩
        · exact h1
        · exact (impossibleBody_sound himp hb).elim
      obtain ⟨w, hw, htag⟩ := htg
      cases target with
      | self ep =>
        cases ep with
        | cons _ _ => cases hinst
        | nil =>
          simp only [Option.some.injEq] at hinst; subst hinst
          simp only [ElemTarget.read] at hw
          split at hw
          · rename_i l hli
            obtain ⟨v, hv, hrg⟩ := Option.bind_eq_some_iff.mp hw
            simp only [readGuard, Option.some.injEq] at hrg; subst hrg
            have hlt : i < ls.length := (List.getElem?_eq_some_iff.mp hli).1
            exact ⟨w0, sto, ls, i, hwp, hsto, hls, hkOf, hlt, .inl ⟨l, v, hli, hv, htag⟩⟩
          · cases hw
      | parallel s' p' sh ep =>
        cases ep with
        | cons _ _ => cases hinst
        | nil =>
          cases hz : sh.isZero
          · simp [hz] at hinst
          have hsh := IndexShift.eq_zero_of_isZero hz
          subst hsh
          simp only [IndexShift.isZero_zero, ite_true, Option.some.injEq] at hinst; subst hinst
          simp only [ElemTarget.read, IndexShift.eval_zero] at hw
          cases hrp : readPath h (ρ s') p' with
          | none => simp [hrp] at hw
          | some a =>
            simp only [hrp] at hw
            cases hea : elementsOf a with
            | none => simp [hea] at hw
            | some st' =>
              simp only [hea] at hw
              cases hls' : h[st']?.bind spineEntries with
              | none => simp [hls'] at hw
              | some ls' =>
                simp only [hls'] at hw
                split at hw
                · rename_i l hli
                  obtain ⟨v, hv, hrg⟩ := Option.bind_eq_some_iff.mp hw
                  simp only [readGuard, Option.some.injEq] at hrg; subst hrg
                  have hlt : i < ls'.length := (List.getElem?_eq_some_iff.mp hli).1
                  exact ⟨a, st', ls', i, hrp, hea, hls', hkOf, hlt, .inl ⟨l, v, hli, hv, htag⟩⟩
                · cases hw
    · cases target with
      | self ep =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hinst
        obtain ⟨r, hr, b', hb', rfl⟩ := hinst
        obtain ⟨-, hpres, -⟩ := parallelSlot_read0 hK hl ha hki hr hwp hsto hls
        have hself : ∀ w, (ElemTarget.self ep).read ε ρ h ls i = some w → readGuard h (ρ r) ep = some w := by
          intro w hw
          simp only [ElemTarget.read] at hw
          split at hw
          · rename_i l hli
            obtain ⟨v, hv, hrg⟩ := Option.bind_eq_some_iff.mp hw
            have hveq : v = ρ r := Option.some.inj (hv.symm.trans (hpres l hli))
            subst hveq; exact hrg
          · cases hw
        rcases hB with ⟨w, hw, htag⟩ | ⟨hpath, hb⟩
        · exact ⟨w, hself w hw, .inl htag⟩
        · have hbH := instantiateBodyAtK_holds hK hl ha hwp hsto hls hki hb' hb
          cases ep with
          | nil => exact ⟨ρ r, rfl, .inr hbH⟩
          | cons _ _ => obtain ⟨w, hw⟩ := hpath rfl; exact ⟨w, hself w hw, .inr hbH⟩
      | parallel s' p' sh ep =>
        cases hz : sh.isZero
        · simp [hz] at hinst
        have hsh := IndexShift.eq_zero_of_isZero hz
        subst hsh
        simp only [IndexShift.isZero_zero, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hinst
        obtain ⟨r', hr', b', hb', rfl⟩ := hinst
        have hpar : ∀ w, (ElemTarget.parallel s' p' .zero ep).read ε ρ h ls i = some w → readGuard h (ρ r') ep = some w := by
          intro w hw
          simp only [ElemTarget.read, IndexShift.eval_zero] at hw
          cases hrp : readPath h (ρ s') p' with
          | none => simp [hrp] at hw
          | some a =>
            simp only [hrp] at hw
            cases hea : elementsOf a with
            | none => simp [hea] at hw
            | some st' =>
              simp only [hea] at hw
              cases hls' : h[st']?.bind spineEntries with
              | none => simp [hls'] at hw
              | some ls' =>
                simp only [hls'] at hw
                obtain ⟨-, hpres', -⟩ := parallelSlot_read0 hK hl ha hki hr' hrp hea hls'
                split at hw
                · rename_i l hli
                  obtain ⟨v, hv, hrg⟩ := Option.bind_eq_some_iff.mp hw
                  have hveq : v = ρ r' := Option.some.inj (hv.symm.trans (hpres' l hli))
                  subst hveq; exact hrg
                · cases hw
        rcases hB with ⟨w, hw, htag⟩ | ⟨hpath, hb⟩
        · exact ⟨w, hpar w hw, .inl htag⟩
        · have hbH := instantiateBodyAtK_holds hK hl ha hwp hsto hls hki hb' hb
          obtain ⟨w, hw⟩ := hpath rfl
          exact ⟨w, hpar w hw, .inr hbH⟩
  | .either a b, G, hinst, hB => by
    simp only [instantiateBodyAtK] at hinst
    cases ha' : instantiateBodyAtK K ls_links as s p k a <;>
    cases hb' : instantiateBodyAtK K ls_links as s p k b <;>
      simp only [ha', hb'] at hinst
    · cases hinst
    · cases hinst
    · cases hinst
    · rename_i A' B'
      have hAB : A'.HoldsAt ε ρ h ∨ B'.HoldsAt ε ρ h :=
        hB.imp (instantiateBodyAtK_holds hK hl ha hwp hsto hls hki ha')
          (instantiateBodyAtK_holds hK hl ha hwp hsto hls hki hb')
      cases A' with
      | linear F =>
        simp only at hinst
        split at hinst
        · rename_i href
          simp only [Option.some.injEq] at hinst; subst hinst
          exact hAB.resolve_left fun hF => refutesLinear_sound hK href hF.2
        · simp only [Option.some.injEq] at hinst; subst hinst; exact hAB
      | _ =>
        cases B' with
        | linear F =>
          simp only at hinst
          split at hinst
          · rename_i href
            simp only [Option.some.injEq] at hinst; subst hinst
            exact hAB.resolve_right fun hF => refutesLinear_sound hK href hF.2
          · simp only [Option.some.injEq] at hinst; subst hinst; exact hAB
        | _ => simp only [Option.some.injEq] at hinst; subst hinst; exact hAB

theorem instantiateEveryAtK_holds {K : Thunk (Linear.Known Term)} {ls_links : HeapLinks.Links}
    {as : List IndexAtom} {k : Nat} {ρ : Env} {h : Heap}
    (hK : K.get.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls_links ρ h) (ha : IndexHolds ε as ρ h)
    {a : IndexAtom} (hm : a ∈ as) : IndexHolds ε (instantiateEveryAtK K ls_links as k a) ρ h := by
  intro c hc _
  match a, hm, hc with
  | ⟨.every s p start stop body, none, ng⟩, hm, hc =>
    simp only [instantiateEveryAtK] at hc
    split at hc
    · rename_i hpre
      split at hc
      · rename_i hent
        simp only [Bool.and_eq_true] at hpre hent
        obtain ⟨⟨⟨hki0, -⟩, -⟩, -⟩ := hpre
        obtain ⟨⟨e0, e1⟩, e2⟩ := hent
        obtain ⟨B, hB, hG⟩ := List.mem_filterMap.mp hc
        obtain ⟨G, hmG, rfl⟩ := Option.map_eq_some_iff.mp hG
        have hat := ha _ hm (fun b hb => by cases hb)
        obtain ⟨w, sto, ls, m0, n, hw, hsto, hls, hm0, hn, hall⟩ := hat
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (intSlot_sound ha hki0)
        have f0 := Linear.Known.entails_sound hK e0
        simp only [Linear.Fact.Holds, Linear.Form.eval, termValuation, termValue_value, hz,
          Option.getD_some] at f0
        have hkEval : (IndexBound.ofTerm (.value k)).eval ε ρ h = some z := by
          simp [IndexBound.ofTerm, IndexBound.eval, termValue_value, hz]
        have f1 := IndexBound.leFact_sound hm0 hkEval (Linear.Known.entails_sound hK e1)
        have f2 := IndexBound.leFact_sound hkEval hn (Linear.Known.entails_sound hK e2)
        have hzNat : intValue (ρ k) = some (z.toNat : Int) := by
          rw [hz]; congr; omega
        exact instantiateBodyAtK_holds hK hl ha hw hsto hls hzNat hmG
          (hall z.toNat (by omega) (by omega) B hB)
      · cases hc
    · cases hc
  | ⟨.every _ _ _ _ _, some _, _⟩, _, hc => simp [instantiateEveryAtK] at hc
  | ⟨.index _, _, _⟩, _, hc | ⟨.length _ _, _, _⟩, _, hc | ⟨.bound _ _ _, _, _⟩, _, hc
  | ⟨.int _, _, _⟩, _, hc | ⟨.pastSafe _, _, _⟩, _, hc | ⟨.linear _, _, _⟩, _, hc
  | ⟨.guarded _ _ _ _, _, _⟩, _, hc | ⟨.either _ _, _, _⟩, _, hc
  | ⟨.element _ _ _, _, _⟩, _, hc | ⟨.fieldRead _ _ _, _, _⟩, _, hc | ⟨.atIndex _ _ _ _ _, _, _⟩, _, hc
  | ⟨.apart _ _ _ _, _, _⟩, _, hc | ⟨.spineApart _ _ _ _, _, _⟩, _, hc | ⟨.elemSpineApart _ _ _ _, _, _⟩, _, hc | ⟨.bufferApart _ _ _ _, _, _⟩, _, hc
  | ⟨.same _ _, _, _⟩, _, hc =>
    simp [instantiateEveryAtK] at hc

theorem atIndexTag_read {K : Linear.Known Term} {ls : HeapLinks.Links} {as : List IndexAtom}
    {s' k i : Nat} {p' : List String} {tag : GuardTag} {ρ : Env} {h : Heap}
    (hK : K.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls ρ h) (ha : IndexHolds ε as ρ h)
    (hki : intValue (ρ k) = some (i : Int)) (hm : atIndexTag K ls as s' p' k tag = true)
    {ls0 : List (Option Nat)} :
    ∃ v, (ElemTarget.parallel s' p' .zero []).read ε ρ h ls0 i = some v ∧ tag.holds v := by
  simp only [atIndexTag, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hm
  obtain ⟨hnu, a, haMem, hcond, hf⟩ := hm
  have hnotu := GuardTag.not_holds_undef hnu
  have hat := ha a haMem (fun b hb => by rw [Option.isNone_iff_eq_none.mp hcond] at hb; cases hb)
  cases hfa : a.fact with
  | atIndex s p idx g body =>
    rw [hfa] at hf hat
    cases g with
    | none => simp at hf
    | some g =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hf
      obtain ⟨⟨⟨rfl, himp⟩, hpath⟩, hidx⟩ := hf
      obtain ⟨w, sto, ls', n, hw, hsto, hls', hn, hlt, hrest⟩ := hat
      have hwp : readPath h (ρ s') p' = some w :=
        (sitesMeet_read (fun _ _ h => HeapLinks.aliases_eq hl h) hl hpath).trans hw
      have hneq : n = i := shiftIsSlot_sound (fun _ _ h => HeapLinks.aliases_eq hl h) hK hki hidx hn
      subst hneq
      rcases hrest with ⟨l, v, hli, hlv, hgv⟩ | ⟨_, hgu⟩ | hB
      · exact ⟨v, by simp [ElemTarget.read, hwp, hsto, hls', hli, hlv, readGuard], hgv⟩
      · exact (hnotu hgu).elim
      · exact (impossibleLinearBody_sound himp hB).elim
  | _ => rw [hfa] at hf; cases hf

theorem instantiateEvery_holds {K : Thunk (Linear.Known Term)} {ls_links : HeapLinks.Links} {as : List IndexAtom} {cls : List Nat}
    {r x k : Nat} {kIdx : IndexShift} {ρ : Env} {h : Heap}
    (hK : K.get.Holds (termValuation ε ρ h)) (hl : HeapLinks.Holds ls_links ρ h) (ha : IndexHolds ε as ρ h)
    (hcls : ∀ y ∈ cls, ρ y = ρ x) (hks : kIdx.asSlot? = some k) (he : (IndexFact.element r x kIdx).HoldsAt ε ρ h)
    {a : IndexAtom} (hm : a ∈ as) : IndexHolds ε (instantiateEvery K ls_links as cls r x k a) ρ h := by
  obtain ⟨sto, ls, i, hsto, hls, hk, hlt, hpres, hhole⟩ := he
  have hki : intValue (ρ k) = some (i : Int) := (IndexShift.eval_asSlot? hks).mp hk
  intro c hc _
  match a, hm, hc with
  | ⟨.every s p start stop body, none, ng⟩, hm, hc =>
    simp only [instantiateEvery] at hc
    split at hc
    · rename_i hpre
      split at hc
      · rename_i hent
        simp only [Bool.and_eq_true] at hpre hent
        obtain ⟨⟨⟨hpath, -⟩, -⟩, -⟩ := hpre
        obtain ⟨e0, e1⟩ := hent
        obtain ⟨B, hB, hG⟩ := List.mem_filterMap.mp hc
        obtain ⟨G, hmG, rfl⟩ := Option.map_eq_some_iff.mp hG
        have hat := ha _ hm (fun b hb => by cases hb)
        obtain ⟨w, sto', ls', m0, n, hw, hsto', hls', hm0, hn, hall⟩ := hat
        have hwx : w = ρ x := readsPath_eq hl hpath hw
        subst hwx
        rw [hsto] at hsto'; cases hsto'
        rw [hls] at hls'; cases hls'
        have hkEval : (IndexBound.ofTerm (.value k)).eval ε ρ h = some (i : Int) := by
          simp [IndexBound.ofTerm, IndexBound.eval, termValue_value, hki]
        have f0 := IndexBound.leFact_sound hm0 hkEval (Linear.Known.entails_sound hK e0)
        have f1 := IndexBound.leFact_sound hkEval hn (Linear.Known.entails_sound hK e1)
        exact instantiateBodyClause_holds hK hl ha hcls hsto hls hki hlt hpres hhole hmG (hall i (by omega) (by omega) B hB)
      · cases hc
    · cases hc
  | ⟨.every _ _ _ _ _, some _, _⟩, _, hc => simp [instantiateEvery] at hc
  | ⟨.index _, _, _⟩, _, hc | ⟨.length _ _, _, _⟩, _, hc | ⟨.bound _ _ _, _, _⟩, _, hc
  | ⟨.int _, _, _⟩, _, hc | ⟨.pastSafe _, _, _⟩, _, hc | ⟨.linear _, _, _⟩, _, hc
  | ⟨.guarded _ _ _ _, _, _⟩, _, hc | ⟨.either _ _, _, _⟩, _, hc
  | ⟨.element _ _ _, _, _⟩, _, hc | ⟨.fieldRead _ _ _, _, _⟩, _, hc | ⟨.atIndex _ _ _ _ _, _, _⟩, _, hc
  | ⟨.apart _ _ _ _, _, _⟩, _, hc | ⟨.spineApart _ _ _ _, _, _⟩, _, hc | ⟨.elemSpineApart _ _ _ _, _, _⟩, _, hc | ⟨.bufferApart _ _ _ _, _, _⟩, _, hc | ⟨.same _ _, _, _⟩, _, hc => simp [instantiateEvery] at hc

theorem instAtIndexFact_holds {K : Thunk (Linear.Known Term)} {k : Knowledge} {cls kCls : List Nat} {r x i : Nat}
    {iIdx : IndexShift} {ρ : Env} {h : Heap}
    (hK : K.get.Holds (termValuation ε ρ h)) (hk : Holds k ε ρ h) (hcls : ∀ y ∈ cls, ρ y = ρ x) (hkCls : ∀ y ∈ kCls, ρ y = ρ i)
    (his : iIdx.asSlot? = some i) (he : (IndexFact.element r x iIdx).HoldsAt ε ρ h) :
    ∀ {F F' : IndexFact}, instAtIndexFact K k cls kCls r i F = some F' → F.HoldsAt ε ρ h → F'.HoldsAt ε ρ h := by
  obtain ⟨sto, ls, idxNat, hsto, hls, hi, hlt, hpres, hhole⟩ := he
  have ha := hk.2.2.2.2.2
  have hki : intValue (ρ i) = some (idxNat : Int) := (IndexShift.eval_asSlot? his).mp hi
  intro F
  induction F with
  | atIndex s path idx guard body =>
    intro F' hc hat
    cases path with
    | cons _ _ => simp [instAtIndexFact] at hc
    | nil =>
      simp only [instAtIndexFact] at hc
      split at hc
      · cases hc
      · rename_i hns
        have hs : s ∈ cls := List.contains_iff_mem.mp (by simpa using hns)
        split at hc
        · rename_i hidxEq
          obtain ⟨w, sto', ls', n, hw, hsto', hls', hn, hlt', hrest⟩ := hat
          have hρs : ρ s = ρ x := hcls s hs
          simp only [readPath, Option.some.injEq] at hw
          subst hw
          rw [hρs, hsto] at hsto'
          cases hsto'
          rw [hls] at hls'
          cases hls'
          have hneq : n = idxNat := by
            rcases Bool.or_eq_true_iff.mp hidxEq with hsyn | hlin
            · cases hjs : idx.asSlot? with
              | none => simp [hjs] at hsyn
              | some j =>
                simp only [hjs, Option.any_some, List.contains_iff_mem] at hsyn
                have hρj : ρ j = ρ i := hkCls j hsyn
                have hnj := (IndexShift.eval_asSlot? hjs).mp hn
                rw [hρj, hki, Option.some.injEq] at hnj
                omega
            · have hsh := shiftEqWith_eval hK ha (fun _ h => by cases h) hlin (i := 0)
              rw [hn, (IndexShift.eval_ofSlot (ε := ε) (ρ := ρ) (h := h) (k := i) (i := idxNat)).mpr hki] at hsh
              exact Option.some.inj hsh
          subst hneq
          obtain ⟨G, hmG, rfl⟩ := Option.map_eq_some_iff.mp hc
          have hBody : body.HoldsAt (boundValue ε ρ h ls n) → G.toIndexFact.HoldsAt ε ρ h := fun hB =>
            instantiateBodyClause_holds (B := .clause body) hK hk.2.2.1 ha hcls hsto hls hki hlt hpres hhole
              (by simp [instantiateBodyClause, hmG]) hB
          cases guard with
          | none => exact hBody hrest
          | some g =>
            have hguard : g.holds (ρ r) ∨ G.toIndexFact.HoldsAt ε ρ h := by
              rcases hrest with ⟨l, v, hli, hlv, hgv⟩ | ⟨hli, hgu⟩ | hB
              · left; have := hpres l hli; rw [hlv] at this; exact (Option.some.inj this) ▸ hgv
              · left; rw [hhole hli]; exact hgu
              · right; exact hBody hB
            dsimp only
            split
            · rename_i hex
              exact hguard.resolve_left (valExcludesTag_ne hk hex)
            · exact ⟨ρ r, rfl, hguard⟩
        · cases hc
  | either A B ihA ihB =>
    intro F' hc hat
    simp only [instAtIndexFact] at hc
    cases hA : instAtIndexFact K k cls kCls r i A <;> cases hB : instAtIndexFact K k cls kCls r i B <;>
      simp only [hA, hB, Option.some.injEq] at hc
    · cases hc
    · subst hc; exact hat.imp id (ihB hB)
    · subst hc; exact hat.imp (ihA hA) id
    · subst hc; exact hat.imp (ihA hA) (ihB hB)
  | _ => intro F' hc; simp [instAtIndexFact] at hc

theorem instantiateAtIndex_holds {K : Thunk (Linear.Known Term)} {k : Knowledge} {cls kCls : List Nat} {r x i : Nat}
    {iIdx : IndexShift} {ρ : Env} {h : Heap}
    (hK : K.get.Holds (termValuation ε ρ h)) (hk : Holds k ε ρ h) (hcls : ∀ y ∈ cls, ρ y = ρ x) (hkCls : ∀ y ∈ kCls, ρ y = ρ i)
    (his : iIdx.asSlot? = some i) (he : (IndexFact.element r x iIdx).HoldsAt ε ρ h)
    {a : IndexAtom} (hm : a ∈ k.indices) : IndexHolds ε (instantiateAtIndex K k cls kCls r i a) ρ h := by
  intro c hc _
  rcases a with ⟨fact, cond, ng⟩
  cases cond with
  | some _ => simp [instantiateAtIndex] at hc
  | none =>
    simp only [instantiateAtIndex] at hc
    cases hinst : instAtIndexFact K k cls kCls r i fact with
    | none => simp [hinst] at hc
    | some F' =>
      simp only [hinst, List.mem_singleton] at hc
      subst hc
      exact instAtIndexFact_holds hK hk hcls hkCls his he hinst (hk.2.2.2.2.2 _ hm (fun _ h0 => by cases h0))

theorem elementInstances_holds {k : Knowledge} {ρ : Env} {h : Heap} (hk : Holds k ε ρ h) :
    Holds (elementInstances k) ε ρ h := by
  unfold elementInstances
  dsimp only
  split
  · exact hk
  · refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha hc => ?_⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hk.2.2.2.2.2 a ha hc
    · have ha' := dedupNew_sub ha
      unfold elementFacts at ha'
      simp only [HeapLinks.aliasesOf_eq_aliases] at ha'
      split at ha'
      · cases ha'
      · split at ha'
        · cases ha'
        · rcases List.mem_append.mp ha' with ha' | ha'
          · obtain ⟨⟨r, x, i⟩, he, hm⟩ := List.mem_flatMap.mp ha'
            obtain ⟨e, hem, hme⟩ := List.mem_filterMap.mp he
            match e, hem, hme with
            | ⟨.element r' x' iIdx, none, _⟩, hem, hme =>
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hme
              obtain ⟨i', his, rfl, rfl, rfl⟩ := hme
              have hel := hk.2.2.2.2.2 _ hem (fun b hb => by cases hb)
              rcases List.mem_append.mp hm with hm | hm
              · rcases List.mem_append.mp hm with hm | hm
                · obtain ⟨c, hcm, hm⟩ := List.mem_flatMap.mp hm
                  exact instantiateEvery_holds (K := Thunk.mk fun _ => Linear.Known.build (linearRaw k.indices) [])
                    (Linear.Known.build_holds (linearRaw_holds hk.2.2.2.2.2) (by simp)) hk.2.2.1 hk.2.2.2.2.2
                    (fun y hy => HeapLinks.aliases_eq hk.2.2.1 hy) his hel (List.mem_filter.mp hcm).1 a hm hc
                · obtain ⟨c, hcm, hm⟩ := List.mem_flatMap.mp hm
                  exact instantiateEveryAtK_holds (K := Thunk.mk fun _ => Linear.Known.build (linearRaw k.indices) [])
                    (Linear.Known.build_holds (linearRaw_holds hk.2.2.2.2.2) (by simp)) hk.2.2.1 hk.2.2.2.2.2
                    (List.mem_filter.mp hcm).1 a hm hc
              · obtain ⟨c, hcm, hm⟩ := List.mem_flatMap.mp hm
                have hne : (k.indices.filter fun a => a.cond.isNone && a.fact.hasAtIndex).isEmpty = false := by
                  cases hne' : (k.indices.filter fun a => a.cond.isNone && a.fact.hasAtIndex).isEmpty
                  · rfl
                  · rw [List.isEmpty_iff.mp hne'] at hcm; cases hcm
                simp only [hne, Bool.false_eq_true, ite_false] at hm
                exact instantiateAtIndex_holds (K := Thunk.mk fun _ => Linear.Known.build (linearRaw k.indices) [])
                  (Linear.Known.build_holds (linearRaw_holds hk.2.2.2.2.2) (by simp)) hk
                  (fun y hy => HeapLinks.aliases_eq hk.2.2.1 hy)
                  (fun y hy => HeapLinks.aliases_eq hk.2.2.1 hy) his hel (List.mem_filter.mp hcm).1 a hm hc
            | ⟨.element _ _ _, some _, _⟩, _, hme => cases hme
            | ⟨.index _, _, _⟩, _, hme | ⟨.length _ _, _, _⟩, _, hme | ⟨.bound _ _ _, _, _⟩, _, hme
            | ⟨.int _, _, _⟩, _, hme | ⟨.pastSafe _, _, _⟩, _, hme | ⟨.linear _, _, _⟩, _, hme
            | ⟨.guarded _ _ _ _, _, _⟩, _, hme | ⟨.either _ _, _, _⟩, _, hme | ⟨.fieldRead _ _ _, _, _⟩, _, hme
            | ⟨.apart _ _ _ _, _, _⟩, _, hme | ⟨.spineApart _ _ _ _, _, _⟩, _, hme | ⟨.elemSpineApart _ _ _ _, _, _⟩, _, hme | ⟨.bufferApart _ _ _ _, _, _⟩, _, hme | ⟨.every _ _ _ _ _, _, _⟩, _, hme
            | ⟨.atIndex _ _ _ _ _, _, _⟩, _, hme | ⟨.same _ _, _, _⟩, _, hme => cases hme
          · obtain ⟨⟨g, tag, r, x, i⟩, hge, hm⟩ := List.mem_flatMap.mp ha'
            obtain ⟨⟨ef, ec, en⟩, hem, hme⟩ := List.mem_filterMap.mp hge
            cases ec with
            | some _ => simp only at hme; cases hme
            | none =>
              cases ef with
              | guarded g0 p0 tag0 bf =>
                cases p0 with
                | cons _ _ => simp only at hme; cases hme
                | nil =>
                  cases bf with
                  | element r0 x0 iIdx =>
                    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hme
                    obtain ⟨i0, his, rfl, rfl, rfl, rfl, rfl⟩ := hme
                    have hgu := hk.2.2.2.2.2 _ hem (fun b hb => by cases hb)
                    obtain ⟨v, hv, hor⟩ := hgu
                    simp only [readGuard, Option.some.injEq] at hv; subst hv
                    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hm
                    obtain ⟨⟨cf, cc, cn⟩, hcm, ha0m⟩ := List.mem_flatMap.mp ha0
                    have ha0_cond : a0.cond = none := by
                      cases cc with
                      | some _ => simp [instantiateEvery] at ha0m
                      | none =>
                        cases cf <;> simp only [instantiateEvery] at ha0m
                        all_goals try cases ha0m
                        split at ha0m
                        · split at ha0m
                          · obtain ⟨_, _, hmap⟩ := List.mem_filterMap.mp ha0m
                            obtain ⟨_, _, hEq⟩ := Option.map_eq_some_iff.mp hmap
                            cases hEq; rfl
                          · cases ha0m
                        · cases ha0m
                    have hinst : (IndexFact.element r0 x0 iIdx).HoldsAt ε ρ h → a0.fact.HoldsAt ε ρ h := fun hel =>
                      instantiateEvery_holds (K := Thunk.mk fun _ => Linear.Known.build (linearRaw k.indices) [])
                        (Linear.Known.build_holds (linearRaw_holds hk.2.2.2.2.2) (by simp)) hk.2.2.1 hk.2.2.2.2.2
                        (fun y hy => HeapLinks.aliases_eq hk.2.2.1 hy) his hel (List.mem_filter.mp hcm).1 a0 ha0m
                        (fun b hb => by rw [ha0_cond] at hb; cases hb)
                    cases hfa0 : a0.fact with
                    | guarded g' p' tag' B =>
                      cases p' with
                      | nil =>
                        simp only
                        split
                        · rename_i heq
                          simp only [Bool.and_eq_true, beq_iff_eq] at heq
                          obtain ⟨rfl, rfl⟩ := heq
                          rcases hor with htg | hel
                          · exact ⟨ρ g', rfl, .inl htg⟩
                          · exact hfa0 ▸ hinst hel
                        · exact ⟨ρ g0, rfl, hor.imp id fun hel => hfa0 ▸ hinst hel⟩
                      | cons _ _ => exact ⟨ρ g0, rfl, hor.imp id fun hel => hfa0 ▸ hinst hel⟩
                    | _ => exact ⟨ρ g0, rfl, hor.imp id fun hel => hfa0 ▸ hinst hel⟩
                  | _ => simp only at hme; cases hme
              | _ => simp only at hme; cases hme


/-- Whether a linear fact (or disjunction of linear facts) contradicts a prepared
linear context `K`, checked by its targeted negation over `F`'s variables rather
than a whole-store contradiction search. -/
def contradictsIn (K : Linear.Known Term) : IndexFact → Bool
  | .linear (.le form d) => K.entails (.le (form.map fun (t, c) => (t, -c)) (-d - 1))
  | .linear (.ne form d) =>
    K.entails (.le form d) && K.entails (.le (form.map fun (t, c) => (t, -c)) (-d))
  | .either A B => contradictsIn K A && contradictsIn K B
  | _ => false

theorem contradictsIn_sound {K : Linear.Known Term} {F : IndexFact} {ρ : Env} {h : Heap}
    (hK : K.Holds (termValuation ε ρ h)) (hc : contradictsIn K F = true) (hF : F.HoldsAt ε ρ h) : False := by
  induction F with
  | linear L =>
    cases L with
    | le form d =>
      have hneg := Linear.Known.entails_sound hK hc
      simp only [Linear.Fact.Holds, eval_negForm] at hneg
      have hpos : Linear.Form.eval (termValuation ε ρ h) form ≤ d := hF.2
      omega
    | ne form d =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
      have hle1 : Linear.Form.eval (termValuation ε ρ h) form ≤ d := Linear.Known.entails_sound hK h1
      have hle2 := Linear.Known.entails_sound hK h2
      simp only [Linear.Fact.Holds, eval_negForm] at hle2
      have hne : Linear.Form.eval (termValuation ε ρ h) form ≠ d := hF.2
      omega
  | either A B iha ihb =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    exact hF.elim (iha h1) (ihb h2)
  | index _ | length _ _ | bound _ _ _ | int _ | pastSafe _ | guarded _ _ _ _
  | element _ _ _ | fieldRead _ _ _ | every _ _ _ _ | atIndex _ _ _ _ _ | apart _ _ _ _ | spineApart _ _ _ _ | elemSpineApart _ _ _ _ | bufferApart _ _ _ _ | same _ _ => simp [contradictsIn] at hc

/-- Rename the terms of a linear or disjunctive linear fact by `c`. -/
def mapFactTerms (c : Term → Term) : IndexFact → IndexFact
  | .linear L => .linear (renameFact c L)
  | .either A B => .either (mapFactTerms c A) (mapFactTerms c B)
  | F => F

theorem mapFactTerms_holds {c : Term → Term} {ρ : Env} {h : Heap}
    (hc : ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t) :
    ∀ {F : IndexFact}, F.HoldsAt ε ρ h → (mapFactTerms c F).HoldsAt ε ρ h
  | .linear L, hF =>
    (IndexFact.holdsAt_linear_mapVars (renameFact_mapVars c L) fun x _ y hy => by
      cases hy; exact hc x).mpr hF
  | .either A B, hF => hF.imp (mapFactTerms_holds hc) (mapFactTerms_holds hc)
  | .index _, hF | .length _ _, hF | .bound _ _ _, hF | .int _, hF | .pastSafe _, hF
  | .guarded _ _ _ _, hF | .element _ _ _, hF | .fieldRead _ _ _, hF | .every _ _ _ _ _, hF
  | .atIndex _ _ _ _ _, hF | .apart _ _ _ _, hF | .spineApart _ _ _ _, hF
  | .elemSpineApart _ _ _ _, hF | .bufferApart _ _ _ _, hF | .same _ _, hF => hF

/-- Whether an index fact is of a shape `contradictsIn` can refute. -/
def mayRefuteByLinear : IndexFact → Bool
  | .linear _ => true
  | .either A B => mayRefuteByLinear A && mayRefuteByLinear B
  | _ => false

/-- Whether every variable of a linear/disjunctive fact occurs in `K`'s variable index. -/
def allVarsIn (K : Linear.Known Term) : IndexFact → Bool
  | .linear L => L.vars.all (K.byVar.contains ·)
  | .either A B => allVarsIn K A && allVarsIn K B
  | _ => false

/-- Whether `K.direct` already witnesses `F` (so refutation need not run Fourier–Motzkin). -/
def directIn (K : Linear.Known Term) : IndexFact → Bool
  | .linear L => K.direct L
  | .either A B => directIn K A || directIn K B
  | _ => false

/-- Collect the unconditional linear facts and all terms they mention in a single
pass, so guarded-body refutation skips building `Linear.Known` when no guarded
body overlaps the held linear terms (or every such body is already held). -/
def linearFactAndTermSets (as : List IndexAtom) : Std.HashSet (Linear.Fact Term) × Std.HashSet Term :=
  as.foldl (fun (fs, ts) a =>
    if a.cond.isNone then
      match a.fact with
      | .linear F => (fs.insert F, F.vars.foldl (·.insert ·) ts)
      | .length x n =>
        let f1 : Linear.Fact Term := .le [(.value n, 1), (.length x, -1)] 0
        let f2 : Linear.Fact Term := .le [(.value n, -1), (.length x, 1)] 0
        ((fs.insert f1).insert f2, (ts.insert (.value n)).insert (.length x))
      | _ => (fs, ts)
    else (fs, ts)) ({}, {})

/-- Whether a linear/disjunctive body is not already held verbatim in `fs` and
every one of its variables occurs in `ts`. -/
def candidateLinearBody (fs : Std.HashSet (Linear.Fact Term)) (ts : Std.HashSet Term) : IndexFact → Bool
  | .linear L => !fs.contains L && L.vars.all (ts.contains ·)
  | .either A B => candidateLinearBody fs ts A && candidateLinearBody fs ts B
  | _ => false

/-- Filter `as` for unconditional guarded atoms whose body, under term bridge `c`,
is contradicted by `K` (skipping atoms already in `already` or directly held in `K`). -/
def refuteGuardedWithBridge (c : Term → Term) (K : Linear.Known Term)
    (already : Std.HashSet (Nat × List String × GuardTag)) (as : List IndexAtom) : List IndexAtom :=
  as.filterMap fun a => match a with
    | ⟨.guarded s p g B, none, _⟩ =>
      if !impossibleFact B && !already.contains (s, p, g) && mayRefuteByLinear B then
        let B' := mapFactTerms c B
        if !directIn K B' && allVarsIn K B' && contradictsIn K B' then
          some { fact := .guarded s p g (.linear (.le [] (-1))) }
        else none
      else none
    | _ => none

private theorem refuteGuardedWithBridge_holds {c : Term → Term} {K : Linear.Known Term}
    {already : Std.HashSet (Nat × List String × GuardTag)} {as : List IndexAtom} {ρ : Env} {h : Heap}
    (hc : ∀ t, termValue ε ρ h (c t) = termValue ε ρ h t)
    (hK : K.Holds (termValuation ε ρ h)) (ha : IndexHolds ε as ρ h) :
    IndexHolds ε (refuteGuardedWithBridge c K already as) ρ h := by
  intro b hb _
  obtain ⟨a, haa, hab⟩ := List.mem_filterMap.mp hb
  cases a with
  | mk af ac an =>
    cases ac with
    | some _ => cases af <;> simp at hab
    | none =>
      cases af with
      | guarded s p g B =>
        dsimp only at hab
        split at hab
        · split at hab
          · rename_i hchk
            simp only [Option.some.injEq] at hab; subst hab
            obtain ⟨v, hv, hor⟩ := ha _ haa (fun _ hc' => by cases hc')
            exact ⟨v, hv, .inl (hor.elim id fun hB => False.elim
              (contradictsIn_sound hK (Bool.and_eq_true_iff.mp hchk).2 (mapFactTerms_holds hc hB)))⟩
          · cases hab
        · cases hab
      | _ => simp at hab

/-- Discharges unconditional guarded facts `guarded s p g B` whose body `B` is
refuted by the held linear facts of `as`, producing `guarded s p g (0 ≤ -1)` so
every downstream guard-tag consumer reads `g` on `s.p` in `O(1)`. Skips building
`Linear.Known` whenever no guarded body's variables all occur in `as`'s linear
facts (or every such body is already held verbatim). -/
def refuteGuardedBodies (as : List IndexAtom) : List IndexAtom :=
  if !as.any (fun a => a.cond.isNone && match a.fact with
      | .guarded _ _ _ B => !impossibleFact B && mayRefuteByLinear B
      | _ => false) then []
  else
    let (fs, ts) := linearFactAndTermSets as
    if fs.isEmpty then []
    else
      if !as.any (fun a => match a with
          | ⟨.guarded _ _ _ B, none, _⟩ => !impossibleFact B && candidateLinearBody fs ts B
          | _ => false) then []
      else
        let already : Std.HashSet (Nat × List String × GuardTag) :=
          as.foldl (fun acc a => match a with
            | ⟨.guarded s p g B, none, _⟩ => if impossibleFact B then acc.insert (s, p, g) else acc
            | _ => acc) {}
        refuteGuardedWithBridge id (Linear.Known.build (linearRaw as) []) already as

theorem refuteGuardedBodies_holds {as : List IndexAtom} {ρ : Env} {h : Heap}
    (ha : IndexHolds ε as ρ h) :
    IndexHolds ε (refuteGuardedBodies as) ρ h := by
  unfold refuteGuardedBodies
  split
  · exact indexHolds_nil ρ h
  · dsimp only
    split
    · exact indexHolds_nil ρ h
    · split
      · exact indexHolds_nil ρ h
      · exact refuteGuardedWithBridge_holds (fun _ => rfl)
          (Linear.Known.build_holds (linearRaw_holds ha) (by simp)) ha

/-- An alternative whose other arm contradicts the prepared linear facts `K`. -/
def releaseEitherIn (K : Linear.Known Term) (a : IndexAtom) : List IndexAtom :=
  match a with
  | ⟨.either A B, none, _⟩ =>
    (if contradictsIn K B then [{ fact := A }] else []) ++
    (if contradictsIn K A then [{ fact := B }] else [])
  | _ => []

theorem releaseEitherIn_holds {as : List IndexAtom} {K : Linear.Known Term} {a : IndexAtom} {ρ : Env} {h : Heap}
    (hK : K.Holds (termValuation ε ρ h)) (ha : IndexHolds ε as ρ h) (hm : a ∈ as) :
    IndexHolds ε (releaseEitherIn K a) ρ h := by
  match a with
  | ⟨.either A B, none, ng⟩ =>
    have hor := ha _ hm (fun b hb => by cases hb)
    intro b hb _
    simp only [releaseEitherIn, List.mem_append] at hb
    rcases hb with hb | hb
    · split at hb
      · rename_i hc
        simp only [List.mem_singleton] at hb; subst hb
        exact hor.resolve_right (fun hB => contradictsIn_sound hK hc hB)
      · cases hb
    · split at hb
      · rename_i hc
        simp only [List.mem_singleton] at hb; subst hb
        exact hor.resolve_left (fun hA => contradictsIn_sound hK hc hA)
      · cases hb
  | ⟨.either _ _, some _, _⟩ => simp [releaseEitherIn, IndexHolds]
  | ⟨.index _, _, _⟩ | ⟨.length _ _, _, _⟩ | ⟨.bound _ _ _, _, _⟩
  | ⟨.int _, _, _⟩ | ⟨.pastSafe _, _, _⟩ | ⟨.linear _, _, _⟩ | ⟨.guarded _ _ _ _, _, _⟩
  | ⟨.element _ _ _, _, _⟩ | ⟨.fieldRead _ _ _, _, _⟩ | ⟨.every _ _ _ _ _, _, _⟩ | ⟨.atIndex _ _ _ _ _, _, _⟩ | ⟨.apart _ _ _ _, _, _⟩ | ⟨.elemSpineApart _ _ _ _, _, _⟩ | ⟨.bufferApart _ _ _ _, _, _⟩
  | ⟨.spineApart _ _ _ _, _, _⟩ | ⟨.same _ _, _, _⟩ => simp [releaseEitherIn, IndexHolds]

/-- An alternative whose other arm contradicts the known linear facts. -/
def releaseEither (as : List IndexAtom) (a : IndexAtom) : List IndexAtom :=
  releaseEitherIn (Linear.Known.build (linearRaw as) (rangesRaw as)) a

theorem releaseEither_holds {as : List IndexAtom} {a : IndexAtom} {ρ : Env} {h : Heap}
    (ha : IndexHolds ε as ρ h) (hm : a ∈ as) : IndexHolds ε (releaseEither as a) ρ h :=
  releaseEitherIn_holds (Linear.Known.build_holds (linearRaw_holds ha) (rangesRaw_holds ha)) ha hm

/-- Whether a value set excludes values satisfying the guard tag. -/
def noTag (V : ValueSets.ValueSet) (t : GuardTag) : Bool :=
  onlyTag V t.complement

theorem noTag_ne {V : ValueSets.ValueSet} {t : GuardTag} {v : Val}
    (h : noTag V t = true) (hm : V.mem v = true) : ¬ t.holds v :=
  GuardTag.complement_not_holds (onlyTag_mem h hm)

/-- Whether precomputed `gr` and equivalence-class representative `rep` place
`readGuard h (ρ s) p` in a slot whose value fact excludes `t`. -/
def guardExcludedIn (gr : List (Nat × String × Nat)) (rep : Nat → Nat)
    (excl : GuardTag → List Nat) : Nat → List String → GuardTag → Bool
  | s, [], t => (excl t).contains (rep s)
  | s, f :: rest, t => gr.any fun g => g.1 == s && g.2.1 == f && guardExcludedIn gr rep excl g.2.2 rest t

theorem guardExcludedIn_ne {k : Knowledge} {ρ : Env} {h : Heap} (hk : Holds k ε ρ h)
    {rep : Nat → Nat} (hrep : ∀ s, ρ (rep s) = ρ s)
    {excl : GuardTag → List Nat}
    (hexcl : ∀ t r, r ∈ excl t → ∃ f ∈ k.values, noTag f.contents t = true ∧ rep f.slot = r) :
    ∀ {s : Nat} {p : List String} {t : GuardTag} {v : Val},
      guardExcludedIn (guardReads k.links) rep excl s p t = true →
      readGuard h (ρ s) p = some v → ¬ t.holds v
  | s, [], t, v, he, hv => by
    simp only [guardExcludedIn, List.contains_iff_mem] at he
    obtain ⟨f, hf, hnt, hrf⟩ := hexcl t (rep s) he
    simp only [readGuard, Option.some.injEq] at hv
    have hveq : v = ρ f.slot := by
      rw [← hv, ← hrep s, ← hrf, hrep f.slot]
    rw [hveq]
    exact noTag_ne hnt (hk.2.1 f hf)
  | s, f :: rest, t, v, he, hv => by
    simp only [guardExcludedIn] at he
    obtain ⟨⟨c, f', w⟩, hg, hm⟩ := List.any_eq_true.mp he
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨rfl, rfl⟩, hrest⟩ := hm
    rw [guardReads_read hk.2.2.1 hg rest] at hv
    exact guardExcludedIn_ne hk hrep hexcl hrest hv

/-- Guarded facts whose leading guards are already excluded by `k`'s value facts,
stripped recursively (`guard-eliminate`). -/
def releaseGuardedIn (gr : List (Nat × String × Nat)) (rep : Nat → Nat)
    (excl : GuardTag → List Nat) : IndexAtom → List IndexAtom
  | ⟨.guarded s p t B, none, _⟩ =>
    if guardExcludedIn gr rep excl s p t then
      let b : IndexAtom := { fact := B }
      b :: releaseGuardedIn gr rep excl b
    else []
  | _ => []

theorem releaseGuardedIn_holds {k : Knowledge} {ρ : Env} {h : Heap} (hk : Holds k ε ρ h)
    {rep : Nat → Nat} (hrep : ∀ s, ρ (rep s) = ρ s)
    {excl : GuardTag → List Nat}
    (hexcl : ∀ t r, r ∈ excl t → ∃ f ∈ k.values, noTag f.contents t = true ∧ rep f.slot = r) :
    ∀ (a : IndexAtom), a.cond = none → a.fact.HoldsAt ε ρ h →
      IndexHolds ε (releaseGuardedIn (guardReads k.links) rep excl a) ρ h
  | ⟨.guarded s p t B, none, _⟩, _, hat => by
    simp only [releaseGuardedIn]
    split
    · rename_i hex
      obtain ⟨v, hv, hor⟩ := hat
      have hB : B.HoldsAt ε ρ h := hor.resolve_left (guardExcludedIn_ne hk hrep hexcl hex hv)
      intro b hb hc
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hB
      · exact releaseGuardedIn_holds hk hrep hexcl { fact := B } rfl hB b hb hc
    · intro b hb; cases hb
  | ⟨.guarded _ _ _ _, some _, _⟩, h, _ => by cases h
  | ⟨.index _, _, _⟩, _, _ | ⟨.length _ _, _, _⟩, _, _ | ⟨.bound _ _ _, _, _⟩, _, _
  | ⟨.int _, _, _⟩, _, _ | ⟨.pastSafe _, _, _⟩, _, _ | ⟨.linear _, _, _⟩, _, _
  | ⟨.either _ _, _, _⟩, _, _ | ⟨.element _ _ _, _, _⟩, _, _ | ⟨.fieldRead _ _ _, _, _⟩, _, _
  | ⟨.every _ _ _ _ _, _, _⟩, _, _ | ⟨.atIndex _ _ _ _ _, _, _⟩, _, _
  | ⟨.apart _ _ _ _, _, _⟩, _, _ | ⟨.spineApart _ _ _ _, _, _⟩, _, _ | ⟨.elemSpineApart _ _ _ _, _, _⟩, _, _ | ⟨.bufferApart _ _ _ _, _, _⟩, _, _ | ⟨.same _ _, _, _⟩, _, _ =>
    fun b hb _ => by simp [releaseGuardedIn] at hb

def unguardedInstances (k : Knowledge) : Knowledge :=
  if k.values.isEmpty || !k.indices.any (fun a => a.cond.isNone && match a.fact with | .guarded .. => true | _ => false) then k else
  let gr := guardReads k.links
  let rm := HeapLinks.repMap (HeapLinks.classes k.links)
  let rep := HeapLinks.repOf rm
  let exclOf := fun (t : GuardTag) =>
    (k.values.filterMap fun f => if noTag f.contents t then some (rep f.slot) else none).eraseDups
  let exNull := exclOf .null
  let exUndef := exclOf .undef
  let exTru := exclOf .tru
  let exFls := exclOf .fls
  let exNotNull := exclOf .notNull
  let exNotUndef := exclOf .notUndef
  let exNotTru := exclOf .notTru
  let exNotFls := exclOf .notFls
  let excl : GuardTag → List Nat := fun
    | .null => exNull
    | .undef => exUndef
    | .tru => exTru
    | .fls => exFls
    | .notNull => exNotNull
    | .notUndef => exNotUndef
    | .notTru => exNotTru
    | .notFls => exNotFls
  let u := dedupNew (Std.HashSet.ofList k.indices) (k.indices.flatMap (releaseGuardedIn gr rep excl))
  if u.isEmpty then k else { k with indices := k.indices ++ u }

theorem unguardedInstances_holds {k : Knowledge} {ρ : Env} {h : Heap} (hk : Holds k ε ρ h) :
    Holds (unguardedInstances k) ε ρ h := by
  unfold unguardedInstances
  split
  · exact hk
  · dsimp only
    split
    · exact hk
    · refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha hc => ?_⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact hk.2.2.2.2.2 a ha hc
      · have ha' := dedupNew_sub ha
        obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp ha'
        have hrep := HeapLinks.repOf_eq (HeapLinks.classes_one hk.2.2.1)
        have hexcl : ∀ t r, r ∈ (match t with
            | .null => (k.values.filterMap fun (f : HeapFacts.Fact) => if noTag f.contents .null then some (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot) else none).eraseDups
            | .undef => (k.values.filterMap fun (f : HeapFacts.Fact) => if noTag f.contents .undef then some (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot) else none).eraseDups
            | .tru => (k.values.filterMap fun (f : HeapFacts.Fact) => if noTag f.contents .tru then some (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot) else none).eraseDups
            | .fls => (k.values.filterMap fun (f : HeapFacts.Fact) => if noTag f.contents .fls then some (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot) else none).eraseDups
            | .notNull => (k.values.filterMap fun (f : HeapFacts.Fact) => if noTag f.contents .notNull then some (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot) else none).eraseDups
            | .notUndef => (k.values.filterMap fun (f : HeapFacts.Fact) => if noTag f.contents .notUndef then some (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot) else none).eraseDups
            | .notTru => (k.values.filterMap fun (f : HeapFacts.Fact) => if noTag f.contents .notTru then some (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot) else none).eraseDups
            | .notFls => (k.values.filterMap fun (f : HeapFacts.Fact) => if noTag f.contents .notFls then some (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot) else none).eraseDups) →
            ∃ f ∈ k.values, noTag f.contents t = true ∧ HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes k.links)) f.slot = r := by
          intro t r hr
          cases t <;> (
            have hr' := List.mem_eraseDups.mp hr
            obtain ⟨f, hf, hfm⟩ := List.mem_filterMap.mp hr'
            split at hfm
            · rename_i hnt; simp only [Option.some.injEq] at hfm; exact ⟨f, hf, hnt, hfm⟩
            · cases hfm)
        cases hbc : b.cond with
        | none => exact releaseGuardedIn_holds hk hrep hexcl b hbc (hk.2.2.2.2.2 b hb (by rw [hbc]; intro _ hc'; cases hc')) a hm hc
        | some _ => cases b with | mk bf bc bn => simp only at hbc; subst hbc; cases bf <;> simp [releaseGuardedIn] at hm

/-- The runtime tag test and answer that excludes a guard tag: `null` (`isNul = false`),
`undefined` (`isUndef = false`), Boolean (`isBool = false`), or their negations. -/
def tagOfGuard : GuardTag → Option (Tag × Bool)
  | .null => some (.isNul, false)
  | .undef => some (.isUndef, false)
  | .tru => some (.isBool, false)
  | .fls => some (.isBool, false)
  | .notNull => some (.isNul, true)
  | .notUndef => some (.isUndef, true)
  | .notTru | .notFls => none

/-- Whether a plain type excludes values satisfying the guard tag. -/
@[nospecialize] def typeExcludes (G : NormalGraph ι) (A : Ty ι) (t : GuardTag) : Bool :=
  match tagOfGuard t with
  | none => false
  | some (tag, ans) => G.plainTy A && (expand G A).all fun c => tagClause tag c == some ans

theorem typeExcludes_ne {G : NormalGraph ι} {A : Ty ι} {t : GuardTag} {v : Val} {n : Nat} {W : WorldT n}
    (hex : typeExcludes G A t = true) (hv : meaning G A n W v) : ¬ t.holds v := by
  cases t with
  | notTru | notFls => simp [typeExcludes, tagOfGuard] at hex
  | null | undef | tru | fls | notNull | notUndef =>
    simp only [typeExcludes, tagOfGuard, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hex
    have hq := answers_sound (show Answers G A _ _ from ⟨hex.1, hex.2⟩) hv
    cases v <;> simp_all [GuardTag.holds, tagHolds]

/-- Guarded facts on bare slots whose leading guard is excluded by the slot's
type in `Γ`, stripped recursively. -/
@[nospecialize] def releaseTypedGuarded (G : NormalGraph ι) (Γ : List (Ty ι)) : IndexAtom → List IndexAtom
  | ⟨.guarded s [] t B, none, _⟩ =>
    match Γ[s]? with
    | some A =>
      if typeExcludes G A t then
        let b : IndexAtom := { fact := B }
        b :: releaseTypedGuarded G Γ b
      else []
    | none => []
  | _ => []

theorem releaseTypedGuarded_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) :
    ∀ (a : IndexAtom), a.cond = none → a.fact.HoldsAt ε ρ h →
      IndexHolds ε (releaseTypedGuarded G Γ a) ρ h
  | ⟨.guarded s [] t B, none, _⟩, _, hat => by
    simp only [releaseTypedGuarded]
    cases hA : Γ[s]? with
    | none => intro b hb; cases hb
    | some A =>
      simp only
      split
      · rename_i hex
        obtain ⟨v, hv, hor⟩ := hat
        simp only [readGuard, Option.some.injEq] at hv
        have hne : ¬ t.holds v := hv ▸ typeExcludes_ne hex (he.2 s A hA)
        have hB : B.HoldsAt ε ρ h := hor.resolve_left hne
        intro b hb hc
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hB
        · exact releaseTypedGuarded_holds he { fact := B } rfl hB b hb hc
      · intro b hb; cases hb
  | ⟨.guarded _ (_ :: _) _ _, none, _⟩, _, _ => fun b hb _ => by simp [releaseTypedGuarded] at hb
  | ⟨.guarded _ _ _ _, some _, _⟩, h, _ => by cases h
  | ⟨.index _, _, _⟩, _, _ | ⟨.length _ _, _, _⟩, _, _ | ⟨.bound _ _ _, _, _⟩, _, _
  | ⟨.int _, _, _⟩, _, _ | ⟨.pastSafe _, _, _⟩, _, _ | ⟨.linear _, _, _⟩, _, _
  | ⟨.either _ _, _, _⟩, _, _ | ⟨.element _ _ _, _, _⟩, _, _ | ⟨.fieldRead _ _ _, _, _⟩, _, _
  | ⟨.every _ _ _ _ _, _, _⟩, _, _ | ⟨.atIndex _ _ _ _ _, _, _⟩, _, _
  | ⟨.apart _ _ _ _, _, _⟩, _, _ | ⟨.spineApart _ _ _ _, _, _⟩, _, _ | ⟨.elemSpineApart _ _ _ _, _, _⟩, _, _ | ⟨.bufferApart _ _ _ _, _, _⟩, _, _ | ⟨.same _ _, _, _⟩, _, _ =>
    fun b hb _ => by simp [releaseTypedGuarded] at hb

/-- Whether a clause holds no safe integer. -/
def clauseExcludesInt : Clause (Ty ι) → Bool
  | .numLit b => (SafeIntegers.safeIntOfBits b).isNone
  | .numIn bs => bs.all fun b => (SafeIntegers.safeIntOfBits b).isNone
  | c => tagClause .isNum c == some false

/-- Whether a plain type holds no safe integer. -/
@[nospecialize] def typeExcludesInt (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all clauseExcludesInt

theorem clauseExcludesInt_sound {G : NormalGraph ι} {c : Clause (Ty ι)} {n : Nat} {W : WorldT n} {v : Val}
    (hc : clauseExcludesInt c = true) (hv : clauseSem G c n W v) : (intValue v).isSome = false := by
  have h1 := hv.1
  cases c with
  | numLit b =>
    simp only [clauseExcludesInt, Option.isNone_iff_eq_none] at hc
    have : v = .num b := by simpa [semWithArgsWith] using h1
    subst this; simp [intValue, hc]
  | numIn bs =>
    simp only [clauseExcludesInt, List.all_eq_true, Option.isNone_iff_eq_none] at hc
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ bs, v = .num b := by simpa [semWithArgsWith] using h1
    simp [intValue, hc b hb]
  | _ =>
    have hq := tagClause_sound (beq_iff_eq.mp (by simpa [clauseExcludesInt] using hc)) h1
    cases v <;> simp_all [tagHolds, intValue]

theorem typeExcludesInt_sound {G : NormalGraph ι} {A : Ty ι} {v : Val} {n : Nat} {W : WorldT n}
    (hex : typeExcludesInt G A = true) (hv : meaning G A n W v) : (intValue v).isSome = false := by
  simp only [typeExcludesInt, Bool.and_eq_true, List.all_eq_true] at hex
  obtain ⟨c, hcm, hsem⟩ := (expand_sem G A hex.1 n W v).mp hv
  exact clauseExcludesInt_sound (hex.2 c hcm) hsem

/-- Whether a clause excludes the double `2^53` (`pastSafeBits`). -/
def clauseExcludesPastSafe : Clause (Ty ι) → Bool
  | .int => true
  | .numLit b => b != SafeIntegers.pastSafeBits
  | .numIn bs => bs.all (· != SafeIntegers.pastSafeBits)
  | c => tagClause .isNum c == some false

/-- Whether a plain type excludes the double `2^53` (`pastSafeBits`). -/
@[nospecialize] def typeExcludesPastSafe (G : NormalGraph ι) (A : Ty ι) : Bool :=
  G.plainTy A && (expand G A).all clauseExcludesPastSafe

theorem clauseExcludesPastSafe_sound {G : NormalGraph ι} {c : Clause (Ty ι)} {n : Nat} {W : WorldT n} {v : Val}
    (hc : clauseExcludesPastSafe c = true) (hv : clauseSem G c n W v) : v ≠ .num SafeIntegers.pastSafeBits := by
  have h1 := hv.1
  cases c with
  | int =>
    obtain ⟨b, rfl, hb⟩ : ∃ b, v = .num b ∧ SafeIntegers.safeIntOfBits b ≠ none := by
      simpa [semWithArgsWith, PositiveNormalization.intT] using h1
    intro heq; injection heq with hbe; subst hbe
    exact hb SafeIntegers.safeIntOfBits_pastSafe
  | numLit b =>
    simp only [clauseExcludesPastSafe, bne_iff_ne] at hc
    have : v = .num b := by simpa [semWithArgsWith] using h1
    subst this; intro heq; injection heq with hbe; exact hc hbe
  | numIn bs =>
    simp only [clauseExcludesPastSafe, List.all_eq_true, bne_iff_ne] at hc
    obtain ⟨b, hb, rfl⟩ : ∃ b ∈ bs, v = .num b := by simpa [semWithArgsWith] using h1
    intro heq; injection heq with hbe; exact hc b hb hbe
  | _ =>
    have hq := tagClause_sound (beq_iff_eq.mp (by simpa [clauseExcludesPastSafe] using hc)) h1
    cases v <;> simp_all [tagHolds]

theorem typeExcludesPastSafe_sound {G : NormalGraph ι} {A : Ty ι} {v : Val} {n : Nat} {W : WorldT n}
    (hex : typeExcludesPastSafe G A = true) (hv : meaning G A n W v) : v ≠ .num SafeIntegers.pastSafeBits := by
  simp only [typeExcludesPastSafe, Bool.and_eq_true, List.all_eq_true] at hex
  obtain ⟨c, hcm, hsem⟩ := (expand_sem G A hex.1 n W v).mp hv
  exact clauseExcludesPastSafe_sound (hex.2 c hcm) hsem

/-- The finite list of safe integers a numeric literal or tag-set clause holds. -/
def clauseFiniteInts : Clause (Ty ι) → Option (List Int)
  | .numLit b => (SafeIntegers.safeIntOfBits b).map fun i => [i]
  | .numIn bs => bs.mapM SafeIntegers.safeIntOfBits
  | _ => none

/-- The finite list of safe integers a plain type of numeric literals holds. -/
@[nospecialize] def typeFiniteInts (G : NormalGraph ι) (A : Ty ι) : Option (List Int) :=
  if G.plainTy A then ((expand G A).mapM clauseFiniteInts).map List.flatten else none

private theorem mapM_safeIntOfBits_mem : ∀ {bs : List UInt64} {is : List Int} {b : UInt64},
    bs.mapM SafeIntegers.safeIntOfBits = some is → b ∈ bs → ∃ i ∈ is, SafeIntegers.safeIntOfBits b = some i
  | [], _, _, _, hb => by cases hb
  | x :: xs, is, b, hm, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨i, hi, rest, hrest, rfl⟩ := hm
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨i, List.mem_cons_self, hi⟩
    · obtain ⟨j, hj, hbj⟩ := mapM_safeIntOfBits_mem hrest hb
      exact ⟨j, List.mem_cons_of_mem _ hj, hbj⟩

private theorem mapM_clauseFiniteInts_mem : ∀ {cs : List (Clause (Ty ι))} {iss : List (List Int)} {c : Clause (Ty ι)},
    cs.mapM clauseFiniteInts = some iss → c ∈ cs → ∃ is ∈ iss, clauseFiniteInts c = some is
  | [], _, _, _, hc => by cases hc
  | x :: xs, iss, c, hm, hc => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hm
    obtain ⟨is0, his0, rest, hrest, rfl⟩ := hm
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨is0, List.mem_cons_self, his0⟩
    · obtain ⟨is', his', hci⟩ := mapM_clauseFiniteInts_mem hrest hc
      exact ⟨is', List.mem_cons_of_mem _ his', hci⟩

theorem typeFiniteInts_sound {G : NormalGraph ι} {A : Ty ι} {S : List Int} {v : Val} {n : Nat} {W : WorldT n}
    (hf : typeFiniteInts G A = some S) (hv : meaning G A n W v) : ∃ i ∈ S, intValue v = some i := by
  unfold typeFiniteInts at hf
  split at hf
  · rename_i hp
    obtain ⟨iss, hiss, rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨c, hcm, hsem⟩ := (expand_sem G A hp n W v).mp hv
    obtain ⟨is, his, hci⟩ := mapM_clauseFiniteInts_mem hiss hcm
    cases c with
    | numLit b =>
      simp only [clauseFiniteInts, Option.map_eq_some_iff] at hci
      obtain ⟨i, hi, rfl⟩ := hci
      have : v = .num b := by simpa [semWithArgsWith] using hsem.1
      subst this
      exact ⟨i, List.mem_flatten.mpr ⟨[i], his, List.mem_singleton_self i⟩,
        intValue_num (SafeIntegers.safeIntOfBits_sound hi)⟩
    | numIn bs =>
      simp only [clauseFiniteInts] at hci
      obtain ⟨b, hb, rfl⟩ : ∃ b ∈ bs, v = .num b := by simpa [semWithArgsWith] using hsem.1
      obtain ⟨i, hi, hbi⟩ := mapM_safeIntOfBits_mem hci hb
      exact ⟨i, List.mem_flatten.mpr ⟨is, his, hi⟩,
        intValue_num (SafeIntegers.safeIntOfBits_sound hbi)⟩
    | _ => simp [clauseFiniteInts] at hci
  · cases hf

private theorem foldl_min_le : ∀ (l : List Int) (init x : Int), (x = init ∨ x ∈ l) → l.foldl min init ≤ x
  | [], init, x, hx => by
    rcases hx with rfl | hx
    · exact Int.le_refl _
    · cases hx
  | y :: ys, init, x, hx => by
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact Int.le_trans (foldl_min_le ys (min x y) (min x y) (.inl rfl)) (Int.min_le_left x y)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Int.le_trans (foldl_min_le ys (min init x) (min init x) (.inl rfl)) (Int.min_le_right init x)
      · exact foldl_min_le ys (min init y) x (.inr hx)

private theorem le_foldl_max : ∀ (l : List Int) (init x : Int), (x = init ∨ x ∈ l) → x ≤ l.foldl max init
  | [], init, x, hx => by
    rcases hx with rfl | hx
    · exact Int.le_refl _
    · cases hx
  | y :: ys, init, x, hx => by
    simp only [List.foldl_cons]
    rcases hx with rfl | hx
    · exact Int.le_trans (Int.le_max_left x y) (le_foldl_max ys (max x y) (max x y) (.inl rfl))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Int.le_trans (Int.le_max_right init x) (le_foldl_max ys (max init x) (max init x) (.inl rfl))
      · exact le_foldl_max ys (max init y) x (.inr hx)

/-- Per-slot type facts extracted from `(G, Γ)` for refuting `.either` arms,
factored out of `G` so graph reassignment checks stay definitional without
unfolding linear or hash-set operations. -/
structure TypeOracle where
  excludesInt : Nat → Bool
  excludesPastSafe : Nat → Bool
  excludesGuard : Nat → GuardTag → Bool
  finiteInts : Nat → Option (List Int)

/-- Soundness of a `TypeOracle` at an environment `ρ`. -/
structure TypeOracleOk (O : TypeOracle) (ρ : Env) : Prop where
  int : ∀ s, O.excludesInt s = true → (intValue (ρ s)).isSome = false
  pastSafe : ∀ s, O.excludesPastSafe s = true → ρ s ≠ .num SafeIntegers.pastSafeBits
  guard : ∀ s tag, O.excludesGuard s tag = true → ¬ tag.holds (ρ s)
  finite : ∀ s S, O.finiteInts s = some S → ∃ i ∈ S, intValue (ρ s) = some i

/-- The empty type oracle, answering no exclusion or finite-integer queries. -/
def TypeOracle.empty : TypeOracle where
  excludesInt _ := false
  excludesPastSafe _ := false
  excludesGuard _ _ := false
  finiteInts _ := none

theorem TypeOracle.empty_ok (ρ : Env) : TypeOracleOk TypeOracle.empty ρ where
  int _ h := by cases h
  pastSafe _ h := by cases h
  guard _ _ h := by cases h
  finite _ _ h := by cases h

@[nospecialize] def typeOracleOf (G : NormalGraph ι) (Γ : List (Ty ι)) : TypeOracle where
  excludesInt s := (Γ[s]?).any (typeExcludesInt G)
  excludesPastSafe s := (Γ[s]?).any (typeExcludesPastSafe G)
  excludesGuard s tag := (Γ[s]?).any (typeExcludes G · tag)
  finiteInts s := (Γ[s]?).bind (typeFiniteInts G)

theorem typeOracleOf_ok {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env} {n : Nat} {W : WorldT n}
    (he : EnvOk G Γ ρ n W) : TypeOracleOk (typeOracleOf G Γ) ρ where
  int s hs := by
    simp only [typeOracleOf] at hs
    cases hA : Γ[s]? with
    | none => simp [hA] at hs
    | some A => rw [hA, Option.any_some] at hs; exact typeExcludesInt_sound hs (he.2 s A hA)
  pastSafe s hs := by
    simp only [typeOracleOf] at hs
    cases hA : Γ[s]? with
    | none => simp [hA] at hs
    | some A => rw [hA, Option.any_some] at hs; exact typeExcludesPastSafe_sound hs (he.2 s A hA)
  guard s tag hs := by
    simp only [typeOracleOf] at hs
    cases hA : Γ[s]? with
    | none => simp [hA] at hs
    | some A => rw [hA, Option.any_some] at hs; exact typeExcludes_ne hs (he.2 s A hA)
  finite s S hs := by
    simp only [typeOracleOf] at hs
    cases hA : Γ[s]? with
    | none => simp [hA] at hs
    | some A => rw [hA, Option.bind_some] at hs; exact typeFiniteInts_sound hs (he.2 s A hA)

/-- Linear facts implied by finite safe-integer literal types in `O` for `slots`:
bounds `lo ≤ s ≤ hi` (or `0 ≤ -1` when uninhabited), plus disequalities `s ≠ k`
for each candidate value `k ∈ cands` excluded by `O.finiteInts s`. -/
def typeLinearFacts (O : TypeOracle) (slots : List Nat) (cands : List Int) : List (Linear.Fact Term) :=
  slots.flatMap fun s => match O.finiteInts s with
    | none => []
    | some [] => [.le [] (-1)]
    | some (i0 :: rest) =>
      let lo := rest.foldl min i0
      let hi := rest.foldl max i0
      let S := i0 :: rest
      [.le [(.value s, 1)] hi, .le [(.value s, -1)] (-lo)] ++
        cands.filterMap fun k => if !S.contains k then some (.ne [(.value s, 1)] k) else none

theorem typeLinearFacts_holds {O : TypeOracle} {slots : List Nat} {cands : List Int}
    {ρ : Env} {h : Heap} (hO : TypeOracleOk O ρ) :
    ∀ F ∈ typeLinearFacts O slots cands, F.Holds (termValuation ε ρ h) := by
  intro F hF
  obtain ⟨s, -, hF⟩ := List.mem_flatMap.mp hF
  cases hS : O.finiteInts s with
  | none => simp [hS] at hF
  | some S =>
    simp only [hS] at hF
    obtain ⟨i, hi, hiv⟩ := hO.finite s S hS
    cases S with
    | nil => cases hi
    | cons i0 rest =>
      simp only at hF
      have hval : termValuation ε ρ h (.value s) = i := by simp [termValuation, termValue_value, hiv]
      rcases List.mem_append.mp hF with hF | hF
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
        rcases hF with rfl | rfl
        · have hhi := le_foldl_max rest i0 i (List.mem_cons.mp hi)
          show Linear.Form.eval _ _ ≤ _
          simp only [Linear.Form.eval, hval]; omega
        · have hlo := foldl_min_le rest i0 i (List.mem_cons.mp hi)
          show Linear.Form.eval _ _ ≤ _
          simp only [Linear.Form.eval, hval]; omega
      · obtain ⟨k, -, hk⟩ := List.mem_filterMap.mp hF
        split at hk
        · rename_i hnot
          simp only [Option.some.injEq] at hk; subst hk
          have hne : i ≠ k := fun heq => by
            subst heq
            simp only [Bool.not_eq_true'] at hnot
            exact Bool.false_ne_true (hnot ▸ List.contains_iff_mem.mpr hi)
          show Linear.Form.eval _ _ ≠ _
          simp only [Linear.Form.eval, hval]; omega
        · cases hk

/-- Whether a fact is contradicted by `K` or by the per-slot type oracle `O`. -/
def contradictsInOracle (O : TypeOracle) (K : Linear.Known Term) : IndexFact → Bool
  | .linear L =>
    (L.vars.any fun t =>
      !t.atEntry && t.kind == .value && t.path.isEmpty && O.excludesInt t.slot) ||
    contradictsIn K (.linear L)
  | .int s => O.excludesInt s
  | .pastSafe s => O.excludesPastSafe s
  | .guarded s [] tag B => O.excludesGuard s tag && contradictsInOracle O K B
  | .either A B => contradictsInOracle O K A && contradictsInOracle O K B
  | _ => false

theorem contradictsInOracle_sound {O : TypeOracle} {K : Linear.Known Term} {ρ : Env} {h : Heap}
    (hO : TypeOracleOk O ρ) (hK : K.Holds (termValuation ε ρ h)) :
    ∀ {F : IndexFact}, contradictsInOracle O K F = true → F.HoldsAt ε ρ h → False
  | .linear L, hc, hF => by
    simp only [contradictsInOracle, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · obtain ⟨t, ht, hbad⟩ := List.any_eq_true.mp hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at hbad
      obtain ⟨⟨⟨hat, hkind⟩, hpath⟩, hty⟩ := hbad
      have his := hF.1 t ht
      have htv : termValue ε ρ h t = intValue (ρ t.slot) := by
        obtain ⟨k, s, p, a⟩ := t
        simp only at hat hkind hpath
        subst hat; subst hkind; subst hpath
        rfl
      rw [htv, hO.int t.slot hty] at his
      cases his
    · exact contradictsIn_sound hK hc hF
  | .int s, hc, hF => by
    simp only [contradictsInOracle] at hc
    simp only [IndexFact.HoldsAt, hO.int s hc] at hF
    cases hF
  | .pastSafe s, hc, hF => by
    simp only [contradictsInOracle] at hc
    exact hO.pastSafe s hc hF
  | .guarded s [] tag B, hc, hF => by
    simp only [contradictsInOracle, Bool.and_eq_true] at hc
    obtain ⟨v, hv, hor⟩ := hF
    simp only [readGuard, Option.some.injEq] at hv
    have hne : ¬ tag.holds v := hv ▸ hO.guard s tag hc.1
    exact contradictsInOracle_sound hO hK hc.2 (hor.resolve_left hne)
  | .either A B, hc, hF => by
    simp only [contradictsInOracle, Bool.and_eq_true] at hc
    rcases hF with hA | hB
    · exact contradictsInOracle_sound hO hK hc.1 hA
    · exact contradictsInOracle_sound hO hK hc.2 hB
  | .guarded _ (_ :: _) _ _, hc, _ | .index _, hc, _ | .length _ _, hc, _ | .bound _ _ _, hc, _
  | .element _ _ _, hc, _ | .fieldRead _ _ _, hc, _ | .every _ _ _ _ _, hc, _
  | .atIndex _ _ _ _ _, hc, _ | .apart _ _ _ _, hc, _ | .spineApart _ _ _ _, hc, _
  | .elemSpineApart _ _ _ _, hc, _ | .bufferApart _ _ _ _, hc, _ | .same _ _, hc, _ => by
    simp [contradictsInOracle] at hc

/-- Whether a conjunction of two or more linear arms contradicts `K`, checked
over the facts of `K` connected to the arms' variables. -/
def armsContradict (K : Linear.Known Term) (arms : List (Linear.Fact Term)) : Bool :=
  match arms with
  | [] | [_] => false
  | _ =>
    let near := Linear.relevantTo K.facts.toList (arms.flatMap Linear.Fact.vars)
    Linear.entails (near ++ arms) (.le [] (-1))

theorem armsContradict_sound {K : Linear.Known Term} {arms : List (Linear.Fact Term)} {v : Term → Int}
    (hK : K.Holds v) (hc : armsContradict K arms = true) (ha : ∀ L ∈ arms, L.Holds v) : False := by
  cases arms with
  | nil => simp [armsContradict] at hc
  | cons a rest =>
    cases rest with
    | nil => simp [armsContradict] at hc
    | cons b more =>
      simp only [armsContradict] at hc
      have hbot := Linear.entails_sound hc (v := v) (fun F hF => by
        rcases List.mem_append.mp hF with hF | hF
        · exact hK F (Array.mem_toList_iff.mp (Linear.relevantTo_mem hF))
        · exact ha F hF)
      simp only [Linear.Fact.Holds, Linear.Form.eval] at hbot
      omega

/-- Whether a single-variable linear fact on bare slot `s` holds when `s` has value `val`. -/
def singleVarHolds (s : Nat) (val : Int) : Linear.Fact Term → Bool
  | .le [(t, c)] d => if !t.atEntry && t.kind == .value && t.path.isEmpty && t.slot == s then decide (c * val ≤ d) else true
  | .ne [(t, c)] d => if !t.atEntry && t.kind == .value && t.path.isEmpty && t.slot == s then decide (c * val ≠ d) else true
  | _ => true

theorem singleVarHolds_sound {s : Nat} {val : Int} {L : Linear.Fact Term} {ρ : Env} {h : Heap}
    (hv : intValue (ρ s) = some val) (hL : L.Holds (termValuation ε ρ h)) : singleVarHolds s val L = true := by
  cases L with
  | le f d =>
    cases f with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        obtain ⟨t, c⟩ := p
        simp only [singleVarHolds]
        split
        · rename_i ht
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at ht
          obtain ⟨⟨⟨hat, hkind⟩, hpath⟩, hslot⟩ := ht
          have htv : termValuation ε ρ h t = val := by
            obtain ⟨k, s', p', a'⟩ := t
            simp only at hat hkind hpath hslot
            subst hat; subst hkind; subst hpath; subst hslot
            show (intValue (ρ s')).getD 0 = val
            simp [hv]
          simp only [Linear.Fact.Holds, Linear.Form.eval, htv] at hL
          simp only [decide_eq_true_eq]; omega
        · rfl
  | ne f d =>
    cases f with
    | nil => rfl
    | cons p rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        obtain ⟨t, c⟩ := p
        simp only [singleVarHolds]
        split
        · rename_i ht
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.isEmpty_iff] at ht
          obtain ⟨⟨⟨hat, hkind⟩, hpath⟩, hslot⟩ := ht
          have htv : termValuation ε ρ h t = val := by
            obtain ⟨k, s', p', a'⟩ := t
            simp only at hat hkind hpath hslot
            subst hat; subst hkind; subst hpath; subst hslot
            show (intValue (ρ s')).getD 0 = val
            simp [hv]
          simp only [Linear.Fact.Holds, Linear.Form.eval, htv] at hL
          simp only [decide_eq_true_eq]; omega
        · rfl

/-- Whether some slot mentioned in `arms` has a finite safe-integer type in `O`
none of whose members satisfies the single-slot linear constraints in `arms`. -/
def finiteIntsContradict (O : TypeOracle) (arms : List (Linear.Fact Term)) : Bool :=
  let slots := (arms.flatMap fun L => L.vars.filterMap fun t =>
    if !t.atEntry && t.kind == .value && t.path.isEmpty then some t.slot else none).eraseDups
  slots.any fun s => match O.finiteInts s with
    | none => false
    | some S => S.all fun val => !(arms.all (singleVarHolds s val))

theorem finiteIntsContradict_sound {O : TypeOracle} {arms : List (Linear.Fact Term)}
    {ρ : Env} {h : Heap} (hO : TypeOracleOk O ρ) (hc : finiteIntsContradict O arms = true)
    (ha : ∀ L ∈ arms, L.Holds (termValuation ε ρ h)) : False := by
  unfold finiteIntsContradict at hc
  obtain ⟨s, -, hs⟩ := List.any_eq_true.mp hc
  cases hS : O.finiteInts s with
  | none => simp [hS] at hs
  | some S =>
    simp only [hS] at hs
    obtain ⟨val, hvalS, hval⟩ := hO.finite s S hS
    have hbad := List.all_eq_true.mp hs val hvalS
    have hgood : arms.all (singleVarHolds s val) = true :=
      List.all_eq_true.mpr fun L hL => singleVarHolds_sound hval (ha L hL)
    rw [hgood] at hbad; cases hbad

/-- The `(target, linearArm)` pairs extracted from unconditional `.either` atoms. -/
def eitherLinearPairs (eithers : List IndexAtom) : List (IndexFact × Linear.Fact Term) :=
  eithers.flatMap fun a => match a with
    | ⟨.either A B, none, _⟩ =>
      (match A with | .linear L => [(B, L)] | _ => []) ++
      (match B with | .linear L => [(A, L)] | _ => [])
    | _ => []

theorem eitherLinearPairs_holds {as eithers : List IndexAtom} {ρ : Env} {h : Heap}
    (ha : IndexHolds ε as ρ h) (hsub : ∀ b ∈ eithers, b ∈ as)
    {P : IndexFact} {L : Linear.Fact Term} (hp : (P, L) ∈ eitherLinearPairs eithers)
    (hnotP : ¬ P.HoldsAt ε ρ h) : L.Holds (termValuation ε ρ h) := by
  obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hp
  cases b with
  | mk bf bc bn =>
    cases bc with
    | some _ => cases bf <;> simp at hm
    | none =>
      cases bf with
      | either A B =>
        have hor := ha _ (hsub _ hb) (fun _ hc => by cases hc)
        rcases List.mem_append.mp hm with hm | hm
        · cases A with
          | linear L' =>
            simp only [List.mem_singleton, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            exact (hor.resolve_right hnotP).2
          | _ => cases hm
        · cases B with
          | linear L' =>
            simp only [List.mem_singleton, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            exact (hor.resolve_left hnotP).2
          | _ => cases hm
      | _ => simp at hm

/-- Candidate integer values named by single-slot linear arms in `eithers`,
for generating targeted disequalities from finite literal types in `Γ`. -/
def eitherCandInts (eithers : List IndexAtom) : List Int :=
  let ofFact : IndexFact → List Int
    | .linear (.le [(t, c)] d) | .linear (.ne [(t, c)] d) =>
      if !t.atEntry && t.kind == .value && t.path.isEmpty && c != 0 && d % c == 0 then [d / c] else []
    | _ => []
  (eithers.flatMap fun a => match a.fact with
    | .either A B => ofFact A ++ ofFact B
    | _ => []).eraseDups

/-- Release every unconditional `.either` in `eithers` whose opposite arm lies in `contra`. -/
def releaseByContra (contra : List IndexFact) (eithers : List IndexAtom) : List IndexAtom :=
  if contra.isEmpty then [] else
  eithers.flatMap fun a => match a with
    | ⟨.either A B, none, _⟩ =>
      (if contra.contains B then [{ fact := A }] else []) ++
      (if contra.contains A then [{ fact := B }] else [])
    | _ => []

private theorem releaseByContra_holds {contra : List IndexFact} {as eithers : List IndexAtom} {ρ : Env} {h : Heap}
    (hcontra : ∀ F ∈ contra, ¬ F.HoldsAt ε ρ h) (ha : IndexHolds ε as ρ h) (hsub : ∀ b ∈ eithers, b ∈ as) :
    IndexHolds ε (releaseByContra contra eithers) ρ h := by
  intro a hm _
  unfold releaseByContra at hm
  split at hm
  · cases hm
  · obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hm
    cases b with
    | mk bf bc bn =>
      cases bc with
      | some _ => cases bf <;> simp at hm
      | none =>
        cases bf with
        | either A B =>
          have hor := ha _ (hsub _ hb) (fun _ hc => by cases hc)
          rcases List.mem_append.mp hm with hm | hm
          · split at hm
            · rename_i hc
              simp only [List.mem_singleton] at hm; subst hm
              exact hor.resolve_right (hcontra B (List.contains_iff_mem.mp hc))
            · cases hm
          · split at hm
            · rename_i hc
              simp only [List.mem_singleton] at hm; subst hm
              exact hor.resolve_left (hcontra A (List.contains_iff_mem.mp hc))
            · cases hm
        | _ => simp at hm

/-- Release every surviving arm `P` not already in `skip` whose linear opposite
arms in `eithers` jointly satisfy `refutes`. -/
def releaseGrouped (skip : List IndexAtom) (refutes : List (Linear.Fact Term) → Bool)
    (eithers : List IndexAtom) : List IndexAtom :=
  let pairs := eitherLinearPairs eithers
  let targets := (pairs.map Prod.fst).eraseDups
  targets.filterMap fun P =>
    if skip.any (fun a => a.fact == P) then none else
    let arms := pairs.filterMap fun (Q, L) => if Q == P then some L else none
    if refutes arms then some { fact := P } else none

private theorem releaseGrouped_holds {skip : List IndexAtom} {refutes : List (Linear.Fact Term) → Bool}
    {as eithers : List IndexAtom} {ρ : Env} {h : Heap}
    (href : ∀ arms, refutes arms = true → (∀ L ∈ arms, L.Holds (termValuation ε ρ h)) → False)
    (ha : IndexHolds ε as ρ h) (hsub : ∀ b ∈ eithers, b ∈ as) :
    IndexHolds ε (releaseGrouped skip refutes eithers) ρ h := by
  intro a hm _
  unfold releaseGrouped at hm
  dsimp only at hm
  obtain ⟨P, -, hm⟩ := List.mem_filterMap.mp hm
  split at hm
  · cases hm
  · split at hm
    · rename_i hct
      simp only [Option.some.injEq] at hm; subst hm
      exact Classical.byContradiction fun hnotP =>
        href _ hct fun L hL => by
          obtain ⟨⟨Q, L'⟩, hqp, hfm⟩ := List.mem_filterMap.mp hL
          split at hfm
          · rename_i hq
            simp only [beq_iff_eq] at hq; subst hq
            simp only [Option.some.injEq] at hfm; subst hfm
            exact eitherLinearPairs_holds ha hsub hqp hnotP
          · cases hfm
    · cases hm

/-- Linear knowledge augmented with finite literal-type bounds and disequalities
from `O` over the slots relevant to `eithers` and `K`. -/
def withTypeLinear (O : TypeOracle) (K : Linear.Known Term) (eithers : List IndexAtom) : Linear.Known Term :=
  let eSlots := (eithers.flatMap fun a => a.fact.slots).eraseDups
  let kSlots := (K.facts.toList.flatMap fun F => F.vars.filterMap fun t =>
    if !t.atEntry && t.kind == .value && t.path.isEmpty then some t.slot else none).eraseDups
  let slots := (eSlots ++ kSlots).eraseDups
  let singletons := slots.filterMap fun s => match O.finiteInts s with
    | some [i] => some i
    | _ => none
  let cands := (eitherCandInts eithers ++ singletons).eraseDups
  let tFacts := typeLinearFacts O slots cands
  if tFacts.isEmpty then K else tFacts.foldl Linear.Known.add K

theorem withTypeLinear_holds {O : TypeOracle} {K : Linear.Known Term}
    {eithers : List IndexAtom} {ρ : Env} {h : Heap}
    (hO : TypeOracleOk O ρ) (hK : K.Holds (termValuation ε ρ h)) :
    (withTypeLinear O K eithers).Holds (termValuation ε ρ h) := by
  unfold withTypeLinear
  dsimp only
  split
  · exact hK
  · intro F hF
    rcases Linear.Known.mem_foldl_add hF with hF | hF
    · exact hK F hF
    · exact typeLinearFacts_holds hO F hF

/-- Release every unconditional `.either` in `eithers` whose opposite arm (or
conjunction of linear opposite arms sharing the same surviving arm) is
contradicted by `K` together with the type oracle `O`. -/
def releaseEithersInOracle (O : TypeOracle) (K : Linear.Known Term) (eithers : List IndexAtom) : List IndexAtom :=
  let Kt := withTypeLinear O K eithers
  let arms := (eithers.flatMap fun a => match a.fact with
    | .either A B => [A, B]
    | _ => []).eraseDups
  let contra := if arms.isEmpty then [] else arms.filter (contradictsInOracle O Kt)
  let single := releaseByContra contra eithers
  single ++ releaseGrouped single (fun pArms => armsContradict Kt pArms || finiteIntsContradict O pArms) eithers

theorem releaseEithersInOracle_holds {O : TypeOracle} {K : Linear.Known Term}
    {as eithers : List IndexAtom} {ρ : Env} {h : Heap}
    (hO : TypeOracleOk O ρ) (hK : K.Holds (termValuation ε ρ h))
    (ha : IndexHolds ε as ρ h) (hsub : ∀ b ∈ eithers, b ∈ as) :
    IndexHolds ε (releaseEithersInOracle O K eithers) ρ h := by
  intro a hm hc
  unfold releaseEithersInOracle at hm
  dsimp only at hm
  have hKt := withTypeLinear_holds (eithers := eithers) hO hK
  generalize withTypeLinear O K eithers = Kt at hKt hm
  rcases List.mem_append.mp hm with hm | hm
  · refine releaseByContra_holds (fun F hF => ?_) ha hsub a hm hc
    split at hF
    · cases hF
    · exact fun hhold => contradictsInOracle_sound hO hKt (List.mem_filter.mp hF).2 hhold
  · refine releaseGrouped_holds (fun _ hct harms => ?_) ha hsub a hm hc
    rcases Bool.or_eq_true_iff.mp hct with hct | hct
    · exact armsContradict_sound hKt hct harms
    · exact finiteIntsContradict_sound hO hct harms

/-- Release every unconditional `.either` in `eithers` whose opposite arm
(or conjunction of linear opposite arms sharing the same surviving arm) is
contradicted by `K`. -/
def releaseEithersIn (K : Linear.Known Term) (eithers : List IndexAtom) : List IndexAtom :=
  releaseEithersInOracle TypeOracle.empty K eithers

theorem releaseEithersIn_holds {K : Linear.Known Term} {as eithers : List IndexAtom} {ρ : Env} {h : Heap}
    (hK : K.Holds (termValuation ε ρ h)) (ha : IndexHolds ε as ρ h) (hsub : ∀ b ∈ eithers, b ∈ as) :
    IndexHolds ε (releaseEithersIn K eithers) ρ h :=
  releaseEithersInOracle_holds (TypeOracle.empty_ok ρ) hK ha hsub

/-- Whether a fact has a shape `contradictsInOracle` can refute. -/
def mayRefuteByOracle : IndexFact → Bool
  | .linear _ | .int _ | .pastSafe _ => true
  | .guarded _ [] _ B => mayRefuteByOracle B
  | .either A B => mayRefuteByOracle A && mayRefuteByOracle B
  | _ => false

/-- Targeted version of `contradictsInOracle` for guarded bodies: skips linear
entailment when a linear body is directly satisfied or mentions a variable
absent from `K`. -/
def contradictsInOracleGuarded (O : TypeOracle) (K : Linear.Known Term) : IndexFact → Bool
  | .linear L =>
    (L.vars.any fun t =>
      !t.atEntry && t.kind == .value && t.path.isEmpty && O.excludesInt t.slot) ||
    (!K.direct L && L.vars.all (K.byVar.contains ·) && contradictsIn K (.linear L))
  | .int s => O.excludesInt s
  | .pastSafe s => O.excludesPastSafe s
  | .guarded s [] tag B => O.excludesGuard s tag && contradictsInOracleGuarded O K B
  | .either A B => contradictsInOracleGuarded O K A && contradictsInOracleGuarded O K B
  | _ => false

theorem contradictsInOracleGuarded_sound {O : TypeOracle} {K : Linear.Known Term} {ρ : Env} {h : Heap}
    (hO : TypeOracleOk O ρ) (hK : K.Holds (termValuation ε ρ h)) :
    ∀ {F : IndexFact}, contradictsInOracleGuarded O K F = true → F.HoldsAt ε ρ h → False
  | .linear L, hc, hF => by
    simp only [contradictsInOracleGuarded, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact contradictsInOracle_sound hO hK (by simp [contradictsInOracle, hc]) hF
    · exact contradictsIn_sound hK (Bool.and_eq_true_iff.mp hc).2 hF
  | .int s, hc, hF => contradictsInOracle_sound hO hK (by simpa [contradictsInOracle, contradictsInOracleGuarded] using hc) hF
  | .pastSafe s, hc, hF => contradictsInOracle_sound hO hK (by simpa [contradictsInOracle, contradictsInOracleGuarded] using hc) hF
  | .guarded s [] tag B, hc, hF => by
    simp only [contradictsInOracleGuarded, Bool.and_eq_true] at hc
    obtain ⟨v, hv, hor⟩ := hF
    simp only [readGuard, Option.some.injEq] at hv
    exact contradictsInOracleGuarded_sound hO hK hc.2 (hor.resolve_left (hv ▸ hO.guard s tag hc.1))
  | .either A B, hc, hF => by
    simp only [contradictsInOracleGuarded, Bool.and_eq_true] at hc
    exact hF.elim (contradictsInOracleGuarded_sound hO hK hc.1) (contradictsInOracleGuarded_sound hO hK hc.2)
  | .guarded _ (_ :: _) _ _, hc, _ | .index _, hc, _ | .length _ _, hc, _ | .bound _ _ _, hc, _
  | .element _ _ _, hc, _ | .fieldRead _ _ _, hc, _ | .every _ _ _ _ _, hc, _
  | .atIndex _ _ _ _ _, hc, _ | .apart _ _ _ _, hc, _ | .spineApart _ _ _ _, hc, _
  | .elemSpineApart _ _ _ _, hc, _ | .bufferApart _ _ _ _, hc, _ | .same _ _, hc, _ => by
    simp [contradictsInOracleGuarded] at hc

/-- Discharge every unconditional `.guarded s p g B` in `guardeds` whose body
`B` is contradicted by `O` and `K` (directly or modulo links in `ls`), emitting
`guarded s p g (0 ≤ -1)`. -/
def releaseGuardedBodiesInOracle (O : TypeOracle) (K : Linear.Known Term) (ls : HeapLinks.Links)
    (guardeds : List IndexAtom) : List IndexAtom :=
  let Kt := withTypeLinear O K guardeds
  let bridged : Thunk ((Term → Term) × Linear.Known Term) := Thunk.mk fun _ =>
    let rm := HeapLinks.repMap (HeapLinks.classes ls)
    let r := HeapLinks.repOf rm
    let reads := bridgeReads ls
    let lm := liftReadMap r reads
    let dm := lowerReadMap r reads
    let rn := reads.length
    let lt := fun t => liftTermMap r lm rn (lowerTermAllMap r dm rn t)
    (lt, Linear.Known.build (bridgeFacts lt Kt.facts.toList) [])
  guardeds.filterMap fun a => match a with
    | ⟨.guarded s p g B, none, _⟩ =>
      if contradictsInOracleGuarded O Kt B ||
         (!ls.isEmpty && mayRefuteByLinear B &&
           let (lt, Klt) := bridged.get
           let B' := mapFactTerms lt B
           !directIn Klt B' && allVarsIn Klt B' && contradictsIn Klt B') then
        some { fact := .guarded s p g (.linear (.le [] (-1))) }
      else none
    | _ => none

theorem releaseGuardedBodiesInOracle_holds {O : TypeOracle} {K : Linear.Known Term}
    {ls : HeapLinks.Links} {as guardeds : List IndexAtom} {ρ : Env} {h : Heap}
    (hO : TypeOracleOk O ρ) (hK : K.Holds (termValuation ε ρ h))
    (hl : HeapLinks.Holds ls ρ h) (ha : IndexHolds ε as ρ h) (hsub : ∀ b ∈ guardeds, b ∈ as) :
    IndexHolds ε (releaseGuardedBodiesInOracle O K ls guardeds) ρ h := by
  intro a hm _
  unfold releaseGuardedBodiesInOracle at hm
  dsimp only at hm
  have hKt := withTypeLinear_holds (eithers := guardeds) hO hK
  obtain ⟨b, hb, hbm⟩ := List.mem_filterMap.mp hm
  cases b with
  | mk bf bc bn =>
    cases bc with
    | some _ => cases bf <;> simp at hbm
    | none =>
      cases bf with
      | guarded s p g B =>
        simp only at hbm
        split at hbm
        · rename_i hdis
          simp only [Option.some.injEq] at hbm; subst hbm
          obtain ⟨v, hv, hor⟩ := ha _ (hsub _ hb) (fun _ hc => by cases hc)
          refine ⟨v, hv, .inl (hor.elim id fun hB => False.elim ?_)⟩
          rcases Bool.or_eq_true_iff.mp hdis with h1 | h2
          · exact contradictsInOracleGuarded_sound hO hKt h1 hB
          · have hcontra := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h2).2).2
            have hr := HeapLinks.repOf_eq (HeapLinks.classes_one hl)
            have hlt : ∀ u, termValue ε ρ h (liftTermMap (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes ls)))
                (liftReadMap (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes ls))) (bridgeReads ls))
                (bridgeReads ls).length
                (lowerTermAllMap (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes ls)))
                  (lowerReadMap (HeapLinks.repOf (HeapLinks.repMap (HeapLinks.classes ls))) (bridgeReads ls))
                  (bridgeReads ls).length u)) = termValue ε ρ h u :=
              fun u => (liftTermMap_eq hl hr _ _).trans (lowerTermAllMap_eq hl hr _ _)
            have hKtList : ∀ F ∈ (withTypeLinear O K guardeds).facts.toList, F.Holds (termValuation ε ρ h) :=
              fun F hF => hKt F (Array.mem_toList_iff.mp hF)
            exact contradictsIn_sound
              (Linear.Known.build_holds (bridgeFacts_holds hlt hKtList) (by simp))
              hcontra (mapFactTerms_holds hlt hB)
        · cases hbm
      | _ => simp at hbm

/-- Whether the type oracle `O` mentions any constraint relevant to refuting `F`. -/
def oracleRelevantTo (O : TypeOracle) : IndexFact → Bool
  | .linear L => L.vars.any fun t =>
      !t.atEntry && t.kind == .value && t.path.isEmpty && (O.excludesInt t.slot || (O.finiteInts t.slot).isSome)
  | .int s => O.excludesInt s
  | .pastSafe s => O.excludesPastSafe s
  | .guarded s [] tag B => O.excludesGuard s tag && oracleRelevantTo O B
  | .either A B => oracleRelevantTo O A && oracleRelevantTo O B
  | _ => false

/-- Unconditional guarded atoms in `k` whose body may be refuted by `O` or by
the linear facts currently held in `k`. -/
def guardedRefutationCandidates (O : TypeOracle) (k : Knowledge) : List IndexAtom :=
  if !k.indices.any (fun a => a.cond.isNone && match a.fact with
      | .guarded _ _ _ B => !impossibleFact B && mayRefuteByOracle B
      | _ => false) then []
  else
    let (fs, ts) := linearFactAndTermSets k.indices
    let reads : Thunk (List (Nat × String × Nat)) := Thunk.mk fun _ => bridgeReads k.links
    k.indices.filter fun a => a.cond.isNone && match a.fact with
      | .guarded _ _ _ B =>
        !impossibleFact B && mayRefuteByOracle B &&
        (oracleRelevantTo O B ||
          (!fs.isEmpty && (candidateLinearBody fs ts B ||
            (!k.links.isEmpty && mayRefuteByLinear B &&
              candidateLinearBody fs ts (mapFactTerms (lowerByLinks reads.get) B)))))
      | _ => false

private theorem guardedRefutationCandidates_sub {O : TypeOracle} {k : Knowledge} :
    ∀ b ∈ guardedRefutationCandidates O k, b ∈ k.indices := by
  intro b hb
  unfold guardedRefutationCandidates at hb
  split at hb
  · cases hb
  · exact (List.mem_filter.mp hb).1

def releaseEithersApply (O : TypeOracle) (k : Knowledge)
    (kSet : Std.HashSet IndexAtom) (eithers guardeds : List IndexAtom) : Knowledge :=
  if eithers.isEmpty && guardeds.isEmpty then k else
  let K := Linear.Known.build (linearRaw k.indices) []
  let relEithers := if eithers.isEmpty then [] else releaseEithersInOracle O K eithers
  let relGuardeds := if guardeds.isEmpty then [] else releaseGuardedBodiesInOracle O K k.links guardeds
  let released := relEithers ++ relGuardeds
  if released.isEmpty then k else
  let lowered := dedupNew kSet (released ++ lowerAtoms k.links released)
  if lowered.isEmpty then k else
  let k1 := { k with indices := k.indices ++ lowered }
  let k2 := if !relGuardeds.isEmpty then dischargeGuards k1 else k1
  if lowered.any (fun a => a.cond.isNone && match a.fact with | .atIndex .. | .every .. => true | _ => false) ||
     k2.indices.length > k1.indices.length then
    elementInstances k2
  else k2

private theorem releaseEithersApply_holds {O : TypeOracle} {k : Knowledge}
    {kSet : Std.HashSet IndexAtom} {eithers guardeds : List IndexAtom}
    {ρ : Env} {h : Heap} (hO : TypeOracleOk O ρ) (hk : Holds k ε ρ h)
    (hsubE : ∀ b ∈ eithers, b ∈ k.indices) (hsubG : ∀ b ∈ guardeds, b ∈ k.indices) :
    Holds (releaseEithersApply O k kSet eithers guardeds) ε ρ h := by
  unfold releaseEithersApply
  split
  · exact hk
  · dsimp only
    have hK : (Linear.Known.build (linearRaw k.indices) []).Holds (termValuation ε ρ h) :=
      Linear.Known.build_holds (linearRaw_holds hk.2.2.2.2.2) (by simp)
    have hrelE : IndexHolds ε (if eithers.isEmpty then []
        else releaseEithersInOracle O (Linear.Known.build (linearRaw k.indices) []) eithers) ρ h := by
      split
      · exact indexHolds_nil ρ h
      · exact releaseEithersInOracle_holds hO hK hk.2.2.2.2.2 hsubE
    have hrelG : IndexHolds ε (if guardeds.isEmpty then []
        else releaseGuardedBodiesInOracle O (Linear.Known.build (linearRaw k.indices) []) k.links guardeds) ρ h := by
      split
      · exact indexHolds_nil ρ h
      · exact releaseGuardedBodiesInOracle_holds hO hK hk.2.2.1 hk.2.2.2.2.2 hsubG
    have hrel : IndexHolds ε ((if eithers.isEmpty then []
          else releaseEithersInOracle O (Linear.Known.build (linearRaw k.indices) []) eithers) ++
        (if guardeds.isEmpty then []
          else releaseGuardedBodiesInOracle O (Linear.Known.build (linearRaw k.indices) []) k.links guardeds)) ρ h :=
      fun a ha hc => (List.mem_append.mp ha).elim (fun h => hrelE a h hc) (fun h => hrelG a h hc)
    generalize (if eithers.isEmpty then []
        else releaseEithersInOracle O (Linear.Known.build (linearRaw k.indices) []) eithers) = relE at hrel ⊢
    generalize (if guardeds.isEmpty then []
        else releaseGuardedBodiesInOracle O (Linear.Known.build (linearRaw k.indices) []) k.links guardeds) = relG at hrel ⊢
    split
    · exact hk
    · split
      · exact hk
      · have hk1 : Holds { k with indices := k.indices ++ dedupNew kSet ((relE ++ relG) ++ lowerAtoms k.links (relE ++ relG)) } ε ρ h := by
          refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha hc => ?_⟩
          rcases List.mem_append.mp ha with ha | ha
          · exact hk.2.2.2.2.2 a ha hc
          · have ha' := dedupNew_sub ha
            rcases List.mem_append.mp ha' with ha' | ha'
            · exact hrel a ha' hc
            · exact lowerAtoms_holds hk.2.2.1 hrel a ha' hc
        split
        · split
          · exact elementInstances_holds (dischargeGuards_holds hk1)
          · exact dischargeGuards_holds hk1
        · split
          · exact elementInstances_holds hk1
          · exact hk1

/-- Release every unconditional `.either` in `k` whose opposite arm (or
conjunction of linear opposite arms sharing the same surviving arm) is
contradicted by `k`'s linear facts together with the type oracle `O`, and
discharge every unconditional `.guarded s p g B` whose body `B` is so
contradicted. -/
def releaseEithersStepOracle (O : TypeOracle) (k : Knowledge) : Knowledge :=
  let hasEither := k.indices.any fun a => a.cond.isNone && match a.fact with | .either .. => true | _ => false
  let candG := guardedRefutationCandidates O k
  if !hasEither && candG.isEmpty then k else
  let kSet := Std.HashSet.ofList k.indices
  let eithers := if !hasEither then [] else k.indices.filter fun a => a.cond.isNone && match a.fact with
    | .either A B => !kSet.contains { fact := A } && !kSet.contains { fact := B }
    | _ => false
  let guardeds := candG.filter fun a => match a.fact with
    | .guarded s p g _ => !kSet.contains { fact := .guarded s p g (.linear (.le [] (-1))) }
    | _ => false
  releaseEithersApply O k kSet eithers guardeds

theorem releaseEithersStepOracle_holds {O : TypeOracle} {k : Knowledge}
    {ρ : Env} {h : Heap} (hO : TypeOracleOk O ρ) (hk : Holds k ε ρ h) :
    Holds (releaseEithersStepOracle O k) ε ρ h := by
  unfold releaseEithersStepOracle
  dsimp only
  split
  · exact hk
  · exact releaseEithersApply_holds hO hk
      (fun b hb => by split at hb <;> first | cases hb | exact (List.mem_filter.mp hb).1)
      (fun b hb => guardedRefutationCandidates_sub b (List.mem_filter.mp hb).1)

def releaseEithersStep (k : Knowledge) : Knowledge :=
  releaseEithersStepOracle TypeOracle.empty k

theorem releaseEithersStep_holds {k : Knowledge} {ρ : Env} {h : Heap} (hk : Holds k ε ρ h) :
    Holds (releaseEithersStep k) ε ρ h :=
  releaseEithersStepOracle_holds (TypeOracle.empty_ok ρ) hk

@[nospecialize] def releaseEithersStepTyped (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Knowledge :=
  releaseEithersStepOracle (typeOracleOf G Γ) k

theorem releaseEithersStepTyped_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge}
    {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap} (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) :
    Holds (releaseEithersStepTyped G Γ k) ε ρ h :=
  releaseEithersStepOracle_holds (typeOracleOf_ok he) hk

/-- Knowledge with every unconditional guarded fact whose guard slot's type
in `Γ` excludes the guard tag released, and every unconditional `.either`
whose opposite arm is contradicted by `Γ` and linear facts released. -/
@[nospecialize] def unguardedByTypes (G : NormalGraph ι) (Γ : List (Ty ι)) (k : Knowledge) : Knowledge :=
  let k1 :=
    if !k.indices.any (fun a => a.cond.isNone && match a.fact with | .guarded _ [] _ _ => true | _ => false) then k else
    let u := (k.indices.flatMap (releaseTypedGuarded G Γ)).eraseDups.filter (!k.indices.contains ·)
    if u.isEmpty then k else { k with indices := k.indices ++ u }
  releaseEithersStepTyped G Γ k1

theorem unguardedByTypes_holds {G : NormalGraph ι} {Γ : List (Ty ι)} {k : Knowledge} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) : Holds (unguardedByTypes G Γ k) ε ρ h := by
  unfold unguardedByTypes
  refine releaseEithersStepTyped_holds he ?_
  dsimp only
  split
  · exact hk
  · split
    · exact hk
    · refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha hc => ?_⟩
      rcases List.mem_append.mp ha with ha | ha
      · exact hk.2.2.2.2.2 a ha hc
      · have ha' := List.mem_eraseDups.mp (List.mem_filter.mp ha).1
        obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp ha'
        cases hbc : b.cond with
        | none => exact releaseTypedGuarded_holds he b hbc (hk.2.2.2.2.2 b hb (by rw [hbc]; intro _ hc'; cases hc')) a hm hc
        | some _ => cases b with | mk bf bc bn => simp only at hbc; subst hbc; cases bf <;> simp [releaseTypedGuarded] at hm

def withElementsOracle (O : TypeOracle) (k : Knowledge) : Knowledge :=
  releaseEithersStepOracle O (unguardedInstances (elementInstances k))

theorem withElementsOracle_holds {O : TypeOracle} {k : Knowledge}
    {ρ : Env} {h : Heap} (hO : TypeOracleOk O ρ) (hk : Holds k ε ρ h) :
    Holds (withElementsOracle O k) ε ρ h :=
  releaseEithersStepOracle_holds hO (unguardedInstances_holds (elementInstances_holds hk))

def withElements (k : Knowledge) : Knowledge :=
  withElementsOracle TypeOracle.empty k

theorem withElements_holds {k : Knowledge} {ρ : Env} {h : Heap} (hk : Holds k ε ρ h) :
    Holds (withElements k) ε ρ h :=
  withElementsOracle_holds (TypeOracle.empty_ok ρ) hk

/-- Incremental element instantiation and either-release when `k` extends a
knowledge whose index/link counts were `baseIndices` and `baseLinks`. When
`recheck` is true (a refined type oracle is active), existing `.either` facts
are also rechecked even when no new index atoms were added. -/
def withElementsAfterOracle (O : TypeOracle) (recheck : Bool) (baseIndices baseLinks : Nat) (k : Knowledge) : Knowledge :=
  if k.links.length > baseLinks then withElementsOracle O k
  else
    let k := unguardedInstances k
    if k.indices.length ≤ baseIndices then
      if recheck then releaseEithersStepOracle O k else k
    else
      let added := k.indices.drop baseIndices
      let hasLin := added.any fun a => a.cond.isNone && match a.fact with
        | .linear .. | .length .. | .bound .. | .int .. => true | _ => false
      let hasElem := added.any fun a => a.cond.isNone && match a.fact with
        | .element .. | .every .. | .atIndex .. => true | _ => false
      let hasEither := added.any fun a => a.cond.isNone && match a.fact with
        | .either .. => true
        | .guarded _ _ _ B => !impossibleFact B && mayRefuteByOracle B
        | _ => false
      let k1 := if hasLin || hasElem then unguardedInstances (elementInstances k) else k
      let k1HasLinOrEither := (k1.indices.drop k.indices.length).any fun a => a.cond.isNone && match a.fact with
        | .linear .. | .length .. | .bound .. | .int .. | .either .. => true
        | .guarded _ _ _ B => !impossibleFact B && mayRefuteByOracle B
        | _ => false
      if recheck || hasLin || hasEither || k1HasLinOrEither then
        releaseEithersStepOracle O k1
      else k1

theorem withElementsAfterOracle_holds {O : TypeOracle} {recheck : Bool}
    {baseIndices baseLinks : Nat} {k : Knowledge} {ρ : Env} {h : Heap}
    (hO : TypeOracleOk O ρ) (hk : Holds k ε ρ h) :
    Holds (withElementsAfterOracle O recheck baseIndices baseLinks k) ε ρ h := by
  unfold withElementsAfterOracle
  split
  · exact withElementsOracle_holds hO hk
  · have hku := unguardedInstances_holds hk
    generalize unguardedInstances k = ku at hku ⊢
    dsimp only
    split
    · split
      · exact releaseEithersStepOracle_holds hO hku
      · exact hku
    · split
      · split
        · exact releaseEithersStepOracle_holds hO (unguardedInstances_holds (elementInstances_holds hku))
        · exact unguardedInstances_holds (elementInstances_holds hku)
      · split
        · exact releaseEithersStepOracle_holds hO hku
        · exact hku

def withElementsAfter (baseIndices baseLinks : Nat) (k : Knowledge) : Knowledge :=
  withElementsAfterOracle TypeOracle.empty false baseIndices baseLinks k

theorem withElementsAfter_holds {baseIndices baseLinks : Nat} {k : Knowledge} {ρ : Env} {h : Heap}
    (hk : Holds k ε ρ h) : Holds (withElementsAfter baseIndices baseLinks k) ε ρ h :=
  withElementsAfterOracle_holds (TypeOracle.empty_ok ρ) hk

@[nospecialize] def withElementsAfterTyped (G : NormalGraph ι) (Γ : List (Ty ι))
    (baseIndices baseLinks : Nat) (k : Knowledge) : Knowledge :=
  let O := typeOracleOf G Γ
  let cls0 := HeapLinks.aliases k.links 0
  let recheck :=
    cls0.any (fun s => (O.finiteInts s).isSome || O.excludesPastSafe s) ||
    k.indices.any fun a => a.cond.isNone && match a.fact with
      | .either (.guarded ..) _ | .either _ (.guarded ..) => true
      | .either A B =>
        (A.slots ++ B.slots).any fun s =>
          (O.finiteInts s).isSome || O.excludesPastSafe s ||
          (cls0.contains s && O.excludesInt s)
      | _ => false
  withElementsAfterOracle O recheck baseIndices baseLinks k

theorem withElementsAfterTyped_holds {G : NormalGraph ι} {Γ : List (Ty ι)}
    {baseIndices baseLinks : Nat} {k : Knowledge} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (he : EnvOk G Γ ρ n W) (hk : Holds k ε ρ h) :
    Holds (withElementsAfterTyped G Γ baseIndices baseLinks k) ε ρ h :=
  withElementsAfterOracle_holds (typeOracleOf_ok he) hk

end Verification.HeapKnowledge
