module

public import Verification.Semantics.Facts.KnowledgeNormal

@[expose] public section

/-! The expansion of heap knowledge (heap-knowledge draft, §6.2): what the
normal form leaves implicit, restated for readers that look a fact up by its
slot. Each value fact holds on every slot of its class, restricted to that
slot's context; each cell fact on every slot of its receiver's class; behind
each read link, the value facts of its value as cell facts; each link and
each atomic separation pair between every two slots of its classes. -/
namespace Verification.KnowledgeExpand
variable {ε : Verification.HeapKnowledge.EntryState}
open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower HeapFacts HeapKnowledge ValueSets
  KnowledgeNormal SeparationNormal CanonicalLists

/-- The context of each slot of an environment typed by `Γ`: the values its
type admits, where the type is of finitely many primitive predicates. -/
@[macro_inline] def ctxOf {ι : Type} (G : NormalGraph ι) (Γ : List (Ty ι)) : Ctx :=
  let sets := HeapKnowledge.typeSets G Γ
  HeapKnowledge.setsCtx sets 0

theorem ctxOf_ok {ι : Type} {G : NormalGraph ι} {Γ : List (Ty ι)} {ρ n W} (he : EnvOk G Γ ρ n W) :
    CtxOk (ctxOf G Γ) ρ := by
  intro i C hC
  simp only [ctxOf, HeapKnowledge.setsCtx, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hC
  exact HeapKnowledge.typeSets_mem he hC

section
variable (ctx : Ctx) (k : Knowledge) (cs : Partitions.Partition)

/-- The slots of `x`'s alias class, in the knowledge's closure `cs`. -/
def members (x : Nat) : List Nat := Partitions.cls cs x

/-- The context of `x`'s class in the closure `cs`: the meet of its slots'
contexts, where any has one (`KnowledgeNormal.classCtx`, in any order). -/
def classCtxIn (x : Nat) : Option ValueSet :=
  match (Partitions.cls cs x).filterMap ctx with
  | [] => none
  | C :: Cs => some (meetAll C Cs)

/-- A value set restricted to a context, where there is one. -/
def restrict (C : Option ValueSet) (V : ValueSet) : ValueSet :=
  match C with
  | none => V
  | some C => V.meet C

def links : HeapLinks.Links :=
  (LinkClasses.slots k.links).filterMap (fun x =>
    let r := LinkClasses.least x (members cs x)
    if r = x then none else some ⟨r, x, true, valueField, false⟩) ++
  k.links.flatMap fun g => if g.alias then [] else
    (members cs g.cell).flatMap fun c => (members cs g.value).map fun v => ⟨c, v, false, g.field, g.optional⟩

end

section sound
variable {ctx : Ctx} {k : Knowledge} {ρ : Env} {h : Heap}

theorem members_eq (hl : HeapLinks.Holds k.links ρ h) {x y : Nat} (hy : y ∈ members (LinkClasses.closure k.links) x) :
    ρ y = ρ x :=
  (LinkClasses.gen_sound hl (LinkClasses.mem_cls_closure.mp hy)).symm

theorem classCtxIn_mem {cs : Partitions.Partition} (hc : CtxOk ctx ρ) {x : Nat}
    (hs : ∀ y ∈ Partitions.cls cs x, ρ y = ρ x) {C : ValueSet} (h : classCtxIn ctx cs x = some C) :
    C.mem (ρ x) = true := by
  have each : ∀ D ∈ (Partitions.cls cs x).filterMap ctx, D.mem (ρ x) = true := by
    intro D hD
    obtain ⟨y, hy, hyD⟩ := List.mem_filterMap.mp hD
    rw [← hs y hy]
    exact hc y D hyD
  unfold classCtxIn at h
  split at h
  · cases h
  · rename_i C' Cs e
    cases h
    rw [e] at each
    exact mem_meetAll.mpr ⟨each C' (List.mem_cons_self ..), fun x hx => each x (List.mem_cons_of_mem _ hx)⟩

theorem restrict_mem {o : Option ValueSet} {v : Tm} (ho : ∀ C, o = some C → C.mem v = true) {V : ValueSet}
    (hv : V.mem v = true) : (restrict o V).mem v = true := by
  unfold restrict
  split
  · exact hv
  · rename_i C
    rw [ValueSet.mem_meet, hv, ho C rfl]; rfl

theorem links_holds (hk : HeapKnowledge.Holds k ε ρ h) : HeapLinks.Holds (links k (LinkClasses.closure k.links)) ρ h := by
  have hl := hk.2.2.1
  intro L hL
  rcases List.mem_append.mp hL with hL | hL
  · obtain ⟨x, _, hL⟩ := List.mem_filterMap.mp hL
    simp only at hL
    split at hL
    · cases hL
    · rename_i hne
      cases hL
      simp only [ite_true]
      have hr : LinkClasses.least x (members (LinkClasses.closure k.links) x) ∈
          members (LinkClasses.closure k.links) x :=
        (LinkClasses.least_mem (l := members (LinkClasses.closure k.links) x)).elim
          (fun e => absurd e hne) id
      exact members_eq hl hr
  · obtain ⟨g, hg, hL⟩ := List.mem_flatMap.mp hL
    split at hL
    · cases hL
    · rename_i ha
      obtain ⟨c, hcm, hL⟩ := List.mem_flatMap.mp hL
      obtain ⟨v, hvm, rfl⟩ := List.mem_map.mp hL
      have hgl := hl g hg
      simp only [ha, Bool.false_eq_true, ite_false] at hgl ⊢
      rw [members_eq hl hcm, members_eq hl hvm]
      exact hgl

/-- **A guard the context refutes.** Each guarded atom `x === t || B` whose
guard reads the slot `x` itself, where the context of `x`'s class in the
closure `cs` (`classCtxIn`) holds no value equal to the tag's, restated as
its body `B`, under the atom's own condition: no value the context admits
reads the tag, so the body holds. -/
def released (ctx : Ctx) (cs : Partitions.Partition) (as : List IndexAtom) : List IndexAtom :=
  as.filterMap fun a => match a.fact with
    | .guarded s [] t B => match classCtxIn ctx cs s with
      | some C => if onlyTag C t.complement then some { a with fact := B } else none
      | none => none
    | _ => none

theorem released_holds {ctx : Ctx} {cs : Partitions.Partition} {as : List IndexAtom} {ρ : Env} {h : Heap}
    (hc : CtxOk ctx ρ) (hs : ∀ x, ∀ y ∈ Partitions.cls cs x, ρ y = ρ x) (he : IndexHolds ε as ρ h) :
    IndexHolds ε (released ctx cs as) ρ h := by
  intro a ha hcond
  obtain ⟨b, hb, hab⟩ := List.mem_filterMap.mp ha
  split at hab
  · rename_i s t B hfact
    split at hab
    · rename_i C hC
      split at hab
      · rename_i hmem
        cases hab
        have hbF := he b hb hcond
        rw [hfact] at hbF
        obtain ⟨v, hv, hor⟩ := hbF
        simp only [readGuard, Option.some.injEq] at hv
        subst hv
        rcases hor with htag | hB
        · exact absurd htag (GuardTag.complement_not_holds (onlyTag_mem hmem (classCtxIn_mem hc (hs s) hC)))
        · exact hB
      · cases hab
    · cases hab
  · cases hab

/-- What readers need of a knowledge whose facts are stored once per class:
its value facts restricted to their classes' contexts, and each read's value
class's context as a value fact; behind each stored read link
the value facts of its value as cell facts; each class's slots linked to its
least slot, and reads and separation pairs restated on every slot of their
classes. Facts are gathered by class
where they are read (`HeapKnowledge.valueBy`, `HeapKnowledge.cellBy`). -/
def expandLinks (ctx : Ctx) (k : Knowledge) : Knowledge :=
  let cs := LinkClasses.closure k.links
  let ls := links k cs
  let vs := (k.values.map fun F => { F with contents := restrict (classCtxIn ctx cs F.slot) F.contents }) ++
    (k.links.filter fun g => !g.alias).filterMap fun g =>
      (classCtxIn ctx cs g.value).map fun C => ⟨g.value, C, valueField⟩
  let cells := k.cells ++ vs.flatMap (fun F => linkFacts ⟨[], [], k.links, {}, [], []⟩ F.slot F.contents)
  let rel := released ctx cs k.indices
  let readVals : Std.HashSet Nat := (HeapKnowledge.bridgeReads ls).foldl (fun s g => s.insert g.2.2) {}
  let restated := HeapKnowledge.restateReads ls readVals.contains (k.indices ++ rel)
  let base := k.indices ++ rel ++ HeapKnowledge.lowerAtoms ls (k.indices ++ rel) ++ restated
  let ref := HeapKnowledge.refuteGuardedBodies base
  let extra :=
    if ref.isEmpty then []
    else
      let k0 : Knowledge := ⟨cells, vs, ls, k.separation, k.elems, base ++ ref⟩
      let k1 := HeapKnowledge.dischargeGuards k0
      let added := k1.indices.drop base.length
      let rel2 := released ctx cs (k1.indices.drop k0.indices.length)
      if rel2.isEmpty then added else added ++ rel2
  ⟨cells, vs, ls, k.separation, k.elems,
    k.indices ++ rel ++ HeapKnowledge.lowerAtoms ls (k.indices ++ rel) ++ (restated ++ extra)⟩

theorem expandLinks_holds {ctx : Ctx} {k : Knowledge} {ρ : Env} {h : Heap} (hc : CtxOk ctx ρ)
    (hk : HeapKnowledge.Holds k ε ρ h) : HeapKnowledge.Holds (expandLinks ctx k) ε ρ h := by
  unfold expandLinks
  dsimp only
  have hs : ∀ x, ∀ y ∈ Partitions.cls (LinkClasses.closure k.links) x, ρ y = ρ x :=
    fun _ _ hy => members_eq hk.2.2.1 hy
  let cs := LinkClasses.closure k.links
  let ls := links k cs
  let vs : Facts := (k.values.map fun F => { F with contents := restrict (classCtxIn ctx cs F.slot) F.contents }) ++
    (k.links.filter fun g => !g.alias).filterMap fun g =>
      (classCtxIn ctx cs g.value).map fun C => ⟨g.value, C, valueField⟩
  have hv : ValueHolds vs ρ := by
    intro F hF
    rcases List.mem_append.mp hF with hF | hF
    · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
      exact restrict_mem (fun _ hC => classCtxIn_mem hc (hs G.slot) hC) (hk.2.1 G hG)
    · obtain ⟨g, -, hF⟩ := List.mem_filterMap.mp hF
      obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hF
      exact classCtxIn_mem hc (hs g.value) hC
  have hl : HeapLinks.Holds ls ρ h := links_holds hk
  have hrel := released_holds (ε := ε) hc hs hk.2.2.2.2.2
  have hall : HeapKnowledge.IndexHolds ε (k.indices ++ released ctx cs k.indices) ρ h :=
    fun a ha hcond => (List.mem_append.mp ha).elim (fun ha => hk.2.2.2.2.2 a ha hcond) (fun ha => hrel a ha hcond)
  let readVals : Std.HashSet Nat := (HeapKnowledge.bridgeReads ls).foldl (fun s g => s.insert g.2.2) {}
  let restated := HeapKnowledge.restateReads ls readVals.contains (k.indices ++ released ctx cs k.indices)
  let base := k.indices ++ released ctx cs k.indices ++ HeapKnowledge.lowerAtoms ls (k.indices ++ released ctx cs k.indices) ++ restated
  have hrestated : HeapKnowledge.IndexHolds ε restated ρ h :=
    HeapKnowledge.restateReads_holds hl hall
  have hbase : HeapKnowledge.IndexHolds ε base ρ h :=
    fun a ha hcond => (List.mem_append.mp ha).elim
      (fun ha => (List.mem_append.mp ha).elim (fun ha => hall a ha hcond)
        (fun ha => HeapKnowledge.lowerAtoms_holds hl hall a ha hcond))
      (fun ha => hrestated a ha hcond)
  have hcells : HeapFacts.Holds (k.cells ++ vs.flatMap (fun F => linkFacts ⟨[], [], k.links, {}, [], []⟩ F.slot F.contents)) ρ h := by
    intro F hF
    rcases List.mem_append.mp hF with hF | hF
    · exact hk.1 F hF
    · obtain ⟨V, hV, hF⟩ := List.mem_flatMap.mp hF
      have hk' : HeapKnowledge.Holds ⟨[], [], k.links, {}, [], []⟩ ε ρ h :=
        ⟨holds_nil ρ h, by simp [ValueHolds], hk.2.2.1, HeapSeparation.empty_holds ρ, elemsHolds_nil ρ h,
          indexHolds_nil ρ h⟩
      exact linkFacts_holds hk' (hv V hV) F hF
  have hextra : HeapKnowledge.IndexHolds ε
      (if (HeapKnowledge.refuteGuardedBodies base).isEmpty then []
       else
         let k0 : Knowledge := ⟨k.cells ++ vs.flatMap (fun F => linkFacts ⟨[], [], k.links, {}, [], []⟩ F.slot F.contents),
           vs, ls, k.separation, k.elems, base ++ HeapKnowledge.refuteGuardedBodies base⟩
         let k1 := HeapKnowledge.dischargeGuards k0
         let added := k1.indices.drop base.length
         let rel2 := released ctx cs (k1.indices.drop k0.indices.length)
         if rel2.isEmpty then added else added ++ rel2) ρ h := by
    split
    · exact indexHolds_nil ρ h
    · have hk0 : HeapKnowledge.Holds
          ⟨k.cells ++ vs.flatMap (fun F => linkFacts ⟨[], [], k.links, {}, [], []⟩ F.slot F.contents), vs, ls,
            k.separation, k.elems, base ++ HeapKnowledge.refuteGuardedBodies base⟩ ε ρ h :=
        ⟨hcells, hv, hl, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha hcond => (List.mem_append.mp ha).elim
          (fun ha => hbase a ha hcond) (fun ha => HeapKnowledge.refuteGuardedBodies_holds hbase a ha hcond)⟩
      have hk1 := HeapKnowledge.dischargeGuards_holds hk0
      dsimp only
      split
      · exact fun a ha hcond => hk1.2.2.2.2.2 a (List.mem_of_mem_drop ha) hcond
      · intro a ha hcond
        rcases List.mem_append.mp ha with ha | ha
        · exact hk1.2.2.2.2.2 a (List.mem_of_mem_drop ha) hcond
        · exact released_holds (ε := ε) hc hs
            (fun b hb hbc => hk1.2.2.2.2.2 b (List.mem_of_mem_drop hb) hbc) a ha hcond
  refine ⟨hcells, hv, hl, hk.2.2.2.1, hk.2.2.2.2.1, fun a ha hcond => ?_⟩
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact hall a ha hcond
    · exact HeapKnowledge.lowerAtoms_holds hl hall a ha hcond
  · rcases List.mem_append.mp ha with ha | ha
    · exact hrestated a ha hcond
    · exact hextra a ha hcond

end sound

/-! ## The check against a stored normal form -/

/-- Each target fact is justified by what the source states of its mapped
slot's class (`HeapKnowledge.cellBy`, `HeapKnowledge.valueBy`), a value read through the target class's
context: a normal form states a class's facts once, met, and a value fact
only at its context. Links are compared by the source's classes, and
separation against the source's pairs on every two slots of their classes. -/
def cellsCheck (a : Knowledge) (cs : Partitions.Partition) (target : Facts) (m : PointClaims.Mapping) : Bool :=
  target.all fun f => match HeapKnowledge.cellBy a (Partitions.cls cs) (PointClaims.slot m f.slot) f.field with
    | some V => V.le f.contents
    | none => false

def valuesCheck (ctx : Ctx) (a : Knowledge) (cs : Partitions.Partition) (b : Knowledge) (m : PointClaims.Mapping) : Bool :=
  let cb := LinkClasses.closure b.links
  b.values.all fun f => match HeapKnowledge.valueBy a (Partitions.cls cs) (PointClaims.slot m f.slot) with
    | some V => (restrict (classCtxIn ctx cb f.slot) V).le f.contents
    | none => false

def checkIn (ctx : Ctx) (a b : Knowledge) (m : PointClaims.Mapping) : Bool :=
  let cs := LinkClasses.closure a.links
  cellsCheck a cs b.cells m && (valuesCheck ctx a cs b m &&
  (HeapLinks.checkWith (LinkClasses.repIn cs) a.links b.links m &&
    (HeapSeparation.checkWithTable (SeparationNormal.levelTable (LinkClasses.repIn cs) a.separation.depth)
      a.separation b.separation m && (HeapKnowledge.elemsCheckBy (Partitions.cls cs) a.elems b.elems m &&
        (b.indices.isEmpty ||
          let gt := HeapKnowledge.GuardTagTable.ofKnowledge a
          HeapKnowledge.indicesCheckWith gt.check (Partitions.cls cs) a.links a.indices b.indices m)))))

theorem checkIn_sound {ctx a b m ρ h} (hc : checkIn ctx a b m = true)
    (hctx : CtxOk ctx (PointClaims.mapEnv m ρ)) (ha : HeapKnowledge.Holds a ε ρ h) :
    HeapKnowledge.Holds b ε (PointClaims.mapEnv m ρ) h := by
  have hs : ∀ x, ∀ y ∈ Partitions.cls (LinkClasses.closure a.links) x, ρ y = ρ x :=
    fun _ _ hy => members_eq ha.2.2.1 hy
  simp only [checkIn, cellsCheck, valuesCheck, Bool.and_eq_true] at hc
  have hl := HeapLinks.checkWith_sound (fun x => (LinkClasses.gen_sound ha.2.2.1 (LinkClasses.rep_gen _ x)).symm) hc.2.2.1 ha.2.2.1
  have hrn : ∀ ℓ, ℓ < a.separation.depth →
      SeparationNormal.levelRep (LinkClasses.repIn (LinkClasses.closure a.links)) a.separation.depth ℓ <
        a.separation.depth ∧
      ρ (a.separation.depth - 1 -
        SeparationNormal.levelRep (LinkClasses.repIn (LinkClasses.closure a.links)) a.separation.depth ℓ) =
        ρ (a.separation.depth - 1 - ℓ) := by
    intro ℓ hℓ
    have hle := (LinkClasses.least_le (d := a.separation.depth - 1 - ℓ)
      (l := Partitions.cls (LinkClasses.closure a.links) (a.separation.depth - 1 - ℓ))).1
    simp only [SeparationNormal.levelRep, hℓ, ite_true, LinkClasses.repIn]
    refine ⟨by omega, ?_⟩
    have e : a.separation.depth - 1 - (a.separation.depth - 1 -
        LinkClasses.least (a.separation.depth - 1 - ℓ)
          (Partitions.cls (LinkClasses.closure a.links) (a.separation.depth - 1 - ℓ))) =
        LinkClasses.least (a.separation.depth - 1 - ℓ)
          (Partitions.cls (LinkClasses.closure a.links) (a.separation.depth - 1 - ℓ)) := by omega
    rw [e]
    exact (LinkClasses.gen_sound ha.2.2.1 (LinkClasses.rep_gen a.links _)).symm
  have hrn' : ∀ ℓ, ℓ < a.separation.depth →
      (SeparationNormal.levelTable (LinkClasses.repIn (LinkClasses.closure a.links)) a.separation.depth).getD ℓ ℓ <
        a.separation.depth ∧
      ρ (a.separation.depth - 1 -
        (SeparationNormal.levelTable (LinkClasses.repIn (LinkClasses.closure a.links)) a.separation.depth).getD ℓ ℓ) =
        ρ (a.separation.depth - 1 - ℓ) := fun ℓ hℓ => by
    rw [SeparationNormal.levelTable_eq]; exact hrn ℓ hℓ
  refine ⟨?_, ?_, hl, HeapSeparation.checkBy_sound hrn' hc.2.2.2.1 ha.2.2.2.1,
    HeapKnowledge.elemsCheckBy_sound hs hc.2.2.2.2.1 ha.2.2.2.2.1, ?_⟩
  · intro f hf
    have hf := List.all_eq_true.mp hc.1 f hf
    split at hf
    · rename_i V hV
      obtain ⟨flds, c, oid, u, he, hr, hm⟩ := HeapKnowledge.cellBy_holds ha hs hV
      exact ⟨flds, c, oid, u, by simpa [PointClaims.mapEnv] using he, hr, ValueSet.le_sound hf hm⟩
    · cases hf
  · intro f hf
    have hf := List.all_eq_true.mp hc.2.1 f hf
    split at hf
    · rename_i V hV
      have hv : V.mem (PointClaims.mapEnv m ρ f.slot) = true := by
        simpa [PointClaims.mapEnv] using HeapKnowledge.valueBy_mem ha hs hV
      have hsb : ∀ y ∈ Partitions.cls (LinkClasses.closure b.links) f.slot,
          PointClaims.mapEnv m ρ y = PointClaims.mapEnv m ρ f.slot :=
        fun _ hy => (LinkClasses.gen_sound hl (LinkClasses.mem_cls_closure.mp hy)).symm
      exact ValueSet.le_sound hf (restrict_mem (fun _ hC => classCtxIn_mem hctx hsb hC) hv)
    · cases hf
  · rcases Bool.or_eq_true_iff.mp hc.2.2.2.2.2 with hemp | hidx
    · rw [List.isEmpty_iff.mp hemp]; intro _ h; cases h
    · exact HeapKnowledge.indicesCheckWith_sound (HeapKnowledge.GuardTagTable.check_sound ha) hs ha.2.2.1 hidx ha.2.2.2.2.2

end Verification.KnowledgeExpand
