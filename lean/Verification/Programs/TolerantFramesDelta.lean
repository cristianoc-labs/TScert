module

public import Verification.Programs.TolerantFramesMaterialize

@[expose] public section

/-! # Tolerant frames: a step's delta on the named state

After a step, the pass folds the rule's output back into its store
(`SinglePass.applyDelta`): the handed facts the output lost are removed, the
output's facts not among the handed ones added, renamed from the pushed slots
to names, and a linear fact over a read's name restated over the read's path.
This module proves that, where the store's facts hold after the step at the
valuation naming the result, the output holds at the pushed slots and the
renaming sends each slot to a name holding its value, every fact of the
resulting store holds; and that the state after a preserving step or a copy
holds (`StateHolds`) at the pushed environment. -/
namespace Verification.TolerantFrames
variable {ε : Verification.HeapKnowledge.EntryState}
open Verification Footprints HeapObservations
open Verification.SinglePass (Atom Store State)

/-! ## `applyDelta` in three loops -/

/-- A handed fact's image over the pushed slots. -/
def deltaImage (shift : Bool) (a : Atom) : Atom := if shift then (a.rename fun i => some (i + 1)).getD a else a

/-- `applyDelta`'s first loop: each handed fact whose image the output lost
removed. -/
def deltaRemove (s : Store) (pairs : List (Atom × Atom)) (out : HeapKnowledge.Knowledge) (shift : Bool) : Store :=
  Id.run do
  let outSet : Std.HashSet Atom := (SinglePass.atomsOf out).foldl (·.insert ·) {}
  let mut s := s
  for (a, b) in pairs do
    if !outSet.contains (deltaImage shift b) then s := s.remove a
  return s

/-- `applyDelta`'s second loop: each output fact not among the images added,
renamed by `back`; and the index facts added. -/
def deltaAdd (s : Store) (pairs : List (Atom × Atom)) (out : HeapKnowledge.Knowledge) (shift : Bool)
    (back : Nat → Option Nat) : Store × List HeapKnowledge.IndexAtom := Id.run do
  let inSet : Std.HashSet Atom := pairs.foldl (fun acc (_, b) => acc.insert (deltaImage shift b)) {}
  let mut s := s
  let mut added : List HeapKnowledge.IndexAtom := []
  for o in SinglePass.atomsOf out do
    if !inSet.contains o then
      if let some a := o.rename back then
        let trivial := match a with | .link g => g.alias && g.cell == g.value | _ => false
        if !trivial then s := s.add a
        if let .index x := a then added := x :: added
  return (s, added)

/-- `applyDelta`'s third loop: each added linear or singly guarded linear fact
over an element read's projection (or length) also as `atIndex`. -/
def deltaRestate (s : Store) (added : List HeapKnowledge.IndexAtom) : Store := Id.run do
  let mut s := s
  for x in added do
    for v in x.fact.slots do
      s := SinglePass.restateAddedAtIndex s x v
  return s

/-- `applyDelta` is its three loops in order. -/
theorem applyDelta_eq (s : Store) (pairs : List (Atom × Atom)) (out : HeapKnowledge.Knowledge) (shift : Bool)
    (back : Nat → Option Nat) : SinglePass.applyDelta s pairs out shift back =
      deltaRestate (deltaAdd (deltaRemove s pairs out shift) pairs out shift back).1
        (deltaAdd (deltaRemove s pairs out shift) pairs out shift back).2 := rfl

/-- `forIn_inv` before a continuation. -/
theorem forIn_inv_bind {α β γ : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β)) (P : β → Prop)
    (k : β → Id γ) (R : γ → Prop) (h0 : P init) (hf : ∀ a ∈ l, ∀ b, P b → P (f a b).value)
    (hk : ∀ b, P b → R (k b)) : R (forIn l init f >>= k) :=
  hk _ (forIn_inv l init f P h0 hf)

/-! ## Each loop keeps the store's facts holding -/

/-- **The removal loop keeps only facts the store held.** -/
theorem deltaRemove_sub {s : Store} {pairs : List (Atom × Atom)} {out : HeapKnowledge.Knowledge}
    {shift : Bool} : ∀ x ∈ storeAll (deltaRemove s pairs out shift), x ∈ storeAll s := by
  unfold deltaRemove
  simp only [Id.run]
  refine forIn_inv_bind (R := fun (t : Store) => ∀ x ∈ storeAll t, x ∈ storeAll s) pairs s _
    (fun t => ∀ x ∈ storeAll t, x ∈ storeAll s) _ (fun _ h => h) ?_ (fun _ h => h)
  intro ab _ t ht
  split
  · intro x hx
    apply ht
    unfold Store.remove at hx
    dsimp only at hx
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (keys_erase _ _ _ hx)
      · refine vals_foldl (fun x => x ∈ storeAll t) _ (fun m n hm y hy => ?_) _ _
          (fun y hy => List.mem_append_right _ hy) x hx
        rcases vals_insert _ _ _ _ hy with hy | hy
        · exact hm y (findD_vals _ _ _ (List.mem_of_mem_erase hy))
        · exact hm y hy
    · exact hx
  · exact ht

/-- The removal loop keeps the store's facts holding. -/
theorem deltaRemove_ok {s : Store} {pairs : List (Atom × Atom)} {out : HeapKnowledge.Knowledge}
    {shift : Bool} {η : Env} {h : Heap} (hs : StoreOk ε s η h) : StoreOk ε (deltaRemove s pairs out shift) η h :=
  fun x hx => hs x (deltaRemove_sub x hx)

/-- **The addition loop adds holding facts**: each output fact holds at the
pushed slots `ρ'`, and `back` sends each slot to a name holding its value;
the index facts it records hold too. -/
theorem deltaAdd_ok {s : Store} {pairs : List (Atom × Atom)} {out : HeapKnowledge.Knowledge}
    {shift : Bool} {back : Nat → Option Nat} {η ρ' : Env} {h : Heap} (hs : StoreOk ε s η h)
    (hout : ∀ o ∈ SinglePass.atomsOf out, AtomHolds ε o ρ' h) (hback : ∀ i x, back i = some x → η x = ρ' i) :
    StoreOk ε (deltaAdd s pairs out shift back).1 η h ∧
      HeapKnowledge.IndexHolds ε (deltaAdd s pairs out shift back).2 η h := by
  unfold deltaAdd
  simp only [Id.run]
  refine forIn_inv_bind (R := fun (r : Store × List HeapKnowledge.IndexAtom) =>
      StoreOk ε r.1 η h ∧ HeapKnowledge.IndexHolds ε r.2 η h) (SinglePass.atomsOf out) (s, []) _
    (fun r => StoreOk ε r.1 η h ∧ HeapKnowledge.IndexHolds ε r.2 η h) _ ⟨hs, HeapKnowledge.indexHolds_nil η h⟩ ?_
    (fun _ h => h)
  intro o ho r ⟨hr, hi⟩
  have hidx : ∀ x a, AtomHolds ε a η h → a = .index x → HeapKnowledge.IndexHolds ε (x :: r.2) η h := by
    intro x a ha hax y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · subst hax; exact ha y (List.mem_singleton_self _)
    · exact hi y hy
  split
  · split
    · rename_i a hra
      have ha : AtomHolds ε a η h := atomHolds_rename (η := ρ') (ρ := η) (fun i x hx => hback i x hx) hra (hout o ho)
      have hadd := add_ok hr ha
      cases a with
      | index x => exact ⟨hadd, hidx x _ ha rfl⟩
      | link g =>
        by_cases ht : (g.alias && g.cell == g.value) = true
        · simp only [ht, Bool.not_true, Bool.false_eq_true, ite_false]
          exact ⟨hr, hi⟩
        · simp only [Bool.not_eq_true] at ht
          simp only [ht, Bool.not_false, ite_true]
          exact ⟨hadd, hi⟩
      | cell _ | value _ | elem _ | sep _ => exact ⟨hadd, hi⟩
    · exact ⟨hr, hi⟩
  · exact ⟨hr, hi⟩

theorem restateAddedAtIndex_ok {s : Store} {x : HeapKnowledge.IndexAtom} {v : Nat} {η : Env} {h : Heap}
    (hs : StoreOk ε s η h) (hx : HeapKnowledge.IndexHolds ε [x] η h) :
    StoreOk ε (SinglePass.restateAddedAtIndex s x v) η h := by
  unfold SinglePass.restateAddedAtIndex
  simp only [Id.run]
  split
  · split
    · split
      · exact hs
      · have hatoms : HeapKnowledge.IndexHolds ε (x :: (s.about v).filterMap fun b => match b with
            | .index a => if a.cond.isNone then match a.fact with
                | .atIndex _ _ _ none _ => some a
                | _ => none
              else none
            | _ => none) η h := by
          intro y hy hc
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx _ (List.mem_singleton_self _) hc
          · obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
            split at hby
            · split at hby
              · split at hby
                · cases hby; exact hs _ (about_storeAll hb) y (List.mem_singleton_self _) hc
                · cases hby
              · cases hby
            · cases hby
        have hy := HeapKnowledge.restateAtIndex_holds (ls := []) (dropped := (· == v)) (fun _ hg => by cases hg) hatoms
        exact forIn_inv_bind (R := fun t => StoreOk ε t η h) _ s _ (fun t => StoreOk ε t η h) _ hs
          (fun y hyl z hz => add_ok hz fun a ha hc => by simp only [List.mem_singleton] at ha; subst ha; exact hy a hyl hc)
          (fun _ h => h)
    · exact hs
  · have hlin : StoreOk ε (Id.run do
      let mut s := s
      for r in v :: (s.about v).filterMap fun b => match b with
        | .index ⟨.length r n, none, _⟩ => if n == v then some r else none
        | .index ⟨F, none, _⟩ => SinglePass.maskSourceOf v F
        | _ => none do
        let elems := (s.about r).filterMap fun b => match b with
          | .index a => if a.cond.isNone then match a.fact with
              | .element r' _ _ => if r' == r then some a else none
              | _ => none
            else none
          | _ => none
        if !elems.isEmpty then
          let lens := (s.about r).filterMap fun b => match b with
            | .index a => if a.cond.isNone then match a.fact with
                | .length r' _ => if r' == r then some a else none
                | _ => none
              else none
            | _ => none
          let masks := (s.about r).filterMap fun b => match b with
            | .index a => if a.cond.isNone then match a.fact with
                | .linear L =>
                  if L.vars.any (fun t => match t.kind with | .bitMask _ => true | _ => false) then some a else none
                | _ => none
              else none
            | _ => none
          if SinglePass.mentionsElemProj r lens masks x.fact then
            let arrReads := elems.flatMap fun a => match a.fact with
              | .element _ arr _ => (s.about arr).filterMap fun b => match b with
                  | .link g => if !g.alias && g.value == arr then some g else none
                  | _ => none
              | _ => []
            let dropped : Nat → Bool := fun w =>
              w == r ||
              lens.any (fun a => match a.fact with | .length _ n => n == w | _ => false) ||
              masks.any (fun a => match HeapKnowledge.matchMaskLe r a.fact with | some (ms, _) => ms == w | none => false) ||
              arrReads.any (·.value == w)
            for y in HeapKnowledge.restateAtIndex arrReads dropped (elems ++ lens ++ masks ++ [x]) do
              s := s.add (.index y)
      let atEqs := (s.about v).filterMap fun b => match b with
        | .index a => if a.cond.isNone then match a.fact with
            | .atIndex _ _ _ none _ => some a
            | _ => none
          else none
        | _ => none
      if !atEqs.isEmpty then
        for y in HeapKnowledge.restateAtIndex [] (· == v) (x :: atEqs) do
          s := s.add (.index y)
      return s) η h := by
      simp only [Id.run]
      refine forIn_inv_bind (R := fun (t : Store) => StoreOk ε t η h) _ s _ (fun t => StoreOk ε t η h) _ hs ?_ ?_
      · intro r _ w hw
        split
        · split
          · have hlinks : HeapLinks.Holds (((w.about r).filterMap fun b => match b with
                | .index a => if a.cond.isNone then match a.fact with
                    | .element r' _ _ => if r' == r then some a else none
                    | _ => none
                  else none
                | _ => none).flatMap fun a => match a.fact with
                | .element _ arr _ => (w.about arr).filterMap fun b => match b with
                    | .link g => if !g.alias && g.value == arr then some g else none
                    | _ => none
                | _ => []) η h := by
              intro g hg
              obtain ⟨a, -, hg⟩ := List.mem_flatMap.mp hg
              split at hg
              · obtain ⟨b, hb, hbg⟩ := List.mem_filterMap.mp hg
                split at hbg
                · split at hbg
                  · cases hbg; exact hw _ (about_storeAll hb) g (List.mem_singleton_self _)
                  · cases hbg
                · cases hbg
              · cases hg
            have hatoms : HeapKnowledge.IndexHolds ε (((w.about r).filterMap fun b => match b with
                | .index a => if a.cond.isNone then match a.fact with
                    | .element r' _ _ => if r' == r then some a else none
                    | _ => none
                  else none
                | _ => none) ++ ((w.about r).filterMap fun b => match b with
                | .index a => if a.cond.isNone then match a.fact with
                    | .length r' _ => if r' == r then some a else none
                    | _ => none
                  else none
                | _ => none) ++ ((w.about r).filterMap fun b => match b with
                | .index a => if a.cond.isNone then match a.fact with
                    | .linear L =>
                      if L.vars.any (fun t => match t.kind with | .bitMask _ => true | _ => false) then some a else none
                    | _ => none
                  else none
                | _ => none) ++ [x]) η h := by
              intro y hy hc
              rcases List.mem_append.mp hy with hy | hy
              · rcases List.mem_append.mp hy with hy | hy
                · rcases List.mem_append.mp hy with hy | hy
                  · obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
                    split at hby
                    · split at hby
                      · split at hby
                        · split at hby
                          · cases hby; exact hw _ (about_storeAll hb) y (List.mem_singleton_self _) hc
                          · cases hby
                        · cases hby
                      · cases hby
                    · cases hby
                  · obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
                    split at hby
                    · split at hby
                      · split at hby
                        · split at hby
                          · cases hby; exact hw _ (about_storeAll hb) y (List.mem_singleton_self _) hc
                          · cases hby
                        · cases hby
                      · cases hby
                    · cases hby
                · obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
                  split at hby
                  · split at hby
                    · split at hby
                      · split at hby
                        · cases hby; exact hw _ (about_storeAll hb) y (List.mem_singleton_self _) hc
                        · cases hby
                      · cases hby
                    · cases hby
                  · cases hby
              · exact hx y hy hc
            have hy := fun d => HeapKnowledge.restateAtIndex_holds (dropped := d) hlinks hatoms
            refine forIn_inv _ _ _ (fun t => StoreOk ε t η h) hw ?_
            intro y hyl z hz
            exact add_ok hz fun a ha hc => by simp only [List.mem_singleton] at ha; subst ha; exact hy _ a hyl hc
          · exact hw
        · exact hw
      · intro s1 hs1
        split
        · have hatoms : HeapKnowledge.IndexHolds ε (x :: (s1.about v).filterMap fun b => match b with
              | .index a => if a.cond.isNone then match a.fact with
                  | .atIndex _ _ _ none _ => some a
                  | _ => none
                else none
              | _ => none) η h := by
            intro y hy hc
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hx _ (List.mem_singleton_self _) hc
            · obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
              split at hby
              · split at hby
                · split at hby
                  · cases hby; exact hs1 _ (about_storeAll hb) y (List.mem_singleton_self _) hc
                  · cases hby
                · cases hby
              · cases hby
          have hy := HeapKnowledge.restateAtIndex_holds (ls := []) (dropped := (· == v)) (fun _ hg => by cases hg) hatoms
          exact forIn_inv_bind (R := fun t => StoreOk ε t η h) _ s1 _ (fun t => StoreOk ε t η h) _ hs1
            (fun y hyl z hz => add_ok hz fun a ha hc => by simp only [List.mem_singleton] at ha; subst ha; exact hy a hyl hc)
            (fun _ h => h)
        · exact hs1
    split
    · exact hlin
    · exact hlin
    · -- element
      rename_i r arr _ _
      split
      · exact hs
      · split
        · exact hs
        · split
          · exact hs
          · have hlinks : HeapLinks.Holds ((s.about arr).filterMap fun b => match b with
                | .link g => if !g.alias && g.value == arr then some g else none
                | _ => none) η h := by
              intro g hg
              obtain ⟨b, hb, hbg⟩ := List.mem_filterMap.mp hg
              split at hbg
              · split at hbg
                · cases hbg; exact hs _ (about_storeAll hb) g (List.mem_singleton_self _)
                · cases hbg
              · cases hbg
            have hatoms : HeapKnowledge.IndexHolds ε (x :: (s.about r).filterMap fun b => match b with
                | .index a => if a.cond.isNone then match a.fact with
                    | .int r' => if r' == r then some a else none
                    | _ => none
                  else none
                | _ => none) η h := by
              intro y hy hc
              rcases List.mem_cons.mp hy with rfl | hy
              · exact hx _ (List.mem_singleton_self _) hc
              · obtain ⟨b, hb, hby⟩ := List.mem_filterMap.mp hy
                split at hby
                · split at hby
                  · split at hby
                    · split at hby
                      · cases hby; exact hs _ (about_storeAll hb) y (List.mem_singleton_self _) hc
                      · cases hby
                    · cases hby
                  · cases hby
                · cases hby
            have hy := fun d => HeapKnowledge.restateAtIndex_holds (dropped := d) hlinks hatoms
            exact forIn_inv_bind (R := fun t => StoreOk ε t η h) _ s _ (fun t => StoreOk ε t η h) _ hs
              (fun y hyl z hz => add_ok hz fun a ha hc => by simp only [List.mem_singleton] at ha; subst ha; exact hy _ a hyl hc)
              (fun _ h => h)
    · exact hs

theorem deltaRestate_ok {s : Store} {added : List HeapKnowledge.IndexAtom} {η : Env} {h : Heap}
    (hs : StoreOk ε s η h) (hadd : HeapKnowledge.IndexHolds ε added η h) : StoreOk ε (deltaRestate s added) η h := by
  unfold deltaRestate
  simp only [Id.run]
  refine forIn_inv_bind (R := fun (t : Store) => StoreOk ε t η h) added s _ (fun t => StoreOk ε t η h) _ hs ?_
    (fun _ h => h)
  intro x hx t ht
  have hx1 : HeapKnowledge.IndexHolds ε [x] η h := fun y hy hc => by
    simp only [List.mem_singleton] at hy; subst hy; exact hadd y hx hc
  show StoreOk ε (forIn (m := Id) x.fact.slots t _) η h
  exact forIn_inv _ _ _ (fun t => StoreOk ε t η h) ht fun v _ u hu =>
    restateAddedAtIndex_ok hu hx1

/-- **A step's delta keeps the store's facts holding**: where the facts the
removal loop keeps hold at `η`, the output holds at the pushed slots `ρ'`
and `back` sends each slot to a name holding its value. -/
theorem applyDelta_ok {s : Store} {pairs : List (Atom × Atom)} {out : HeapKnowledge.Knowledge}
    {shift : Bool} {back : Nat → Option Nat} {η ρ' : Env} {h : Heap}
    (hrem : StoreOk ε (deltaRemove s pairs out shift) η h) (hout : HeapKnowledge.Holds out ε ρ' h)
    (hback : ∀ i x, back i = some x → η x = ρ' i) :
    StoreOk ε (SinglePass.applyDelta s pairs out shift back) η h := by
  rw [applyDelta_eq]
  obtain ⟨h1, h2⟩ := deltaAdd_ok (pairs := pairs) (shift := shift) hrem (atomsOf_holds hout) hback
  exact deltaRestate_ok h1 h2

/-- **(Preserving) A step's delta keeps the store's facts holding** where
every fact of the store holds after the step. -/
theorem applyDelta_preserving {s : Store} {pairs : List (Atom × Atom)}
    {out : HeapKnowledge.Knowledge} {shift : Bool} {back : Nat → Option Nat} {η ρ' : Env} {h : Heap}
    (hs : StoreOk ε s η h) (hout : HeapKnowledge.Holds out ε ρ' h) (hback : ∀ i x, back i = some x → η x = ρ' i) :
    StoreOk ε (SinglePass.applyDelta s pairs out shift back) η h :=
  applyDelta_ok (deltaRemove_ok hs) hout hback

/-! ## The renaming back to names -/

/-- The pass's renaming of a step's output from the pushed slots to names
(`SinglePass.lean` lines 1316–1317, 1331–1332): slot 0 the result's name, a
slot the table's inverse gives its name, else the slot's name. -/
def passBack (table : Std.HashMap Nat Nat) (names : List Nat) (result : Nat) : Nat → Option Nat :=
  let inverse : Std.HashMap Nat Nat := table.fold (fun acc nm s => acc.insert s nm) {}
  fun i => if i == 0 then some result else (inverse.get? (i - 1)).orElse fun _ => names[i - 1]?

theorem inverse_foldl {table : Std.HashMap Nat Nat} :
    ∀ (l : List (Nat × Nat)) (m : Std.HashMap Nat Nat), (∀ j x, m.get? j = some x → table.get? x = some j) →
      (∀ p ∈ l, table.get? p.1 = some p.2) →
      ∀ j x, (l.foldl (fun acc b => acc.insert b.2 b.1) m).get? j = some x → table.get? x = some j
  | [], _, hm, _ => hm
  | p :: l, m, hm, hl => inverse_foldl l _ (fun j x hj => by
      rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at hj
      split at hj
      · rename_i he
        simp only [beq_iff_eq] at he
        cases hj; subst he; exact hl p (List.mem_cons_self ..)
      · exact hm j x (by rw [Std.HashMap.get?_eq_getElem?]; exact hj))
    fun q hq => hl q (List.mem_cons_of_mem _ hq)

/-- The table's inverse sends a slot to a name the table sends to it. -/
theorem inverse_get {table : Std.HashMap Nat Nat} {j x : Nat}
    (hj : (table.fold (fun acc nm s => acc.insert s nm) ({} : Std.HashMap Nat Nat)).get? j = some x) :
    table.get? x = some j := by
  rw [Std.HashMap.fold_eq_foldl_toList] at hj
  refine inverse_foldl _ _ (fun j x h => by simp at h) (fun p hp => ?_) j x hj
  rw [Std.HashMap.get?_eq_getElem?]
  exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp

/-- **The pass's renaming sends each pushed slot to a name holding its
value**, the result's name holding `v` and the slots' names their values. -/
theorem passBack_ok {names : List Nat} {want : Std.HashSet Nat} {whole : Bool} {r : Nat} {v : Tm} {ρ η η' : Env}
    (hs : SlotsNamed names ρ η) (h0 : η' r = v) (hagree : ∀ x ∈ names, η' x = η x) :
    ∀ i x, passBack (SinglePass.slotTable names want whole) names r i = some x → η' x = push v ρ i := by
  intro i x hb
  simp only [passBack] at hb
  cases i with
  | zero => simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hb; subst hb; exact h0
  | succ j =>
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ite_false, Nat.add_sub_cancel] at hb
    have hn : names[j]? = some x := by
      cases hi : (Std.HashMap.fold (fun acc nm s => acc.insert s nm) ({} : Std.HashMap Nat Nat)
          (SinglePass.slotTable names want whole)).get? j with
      | none => rw [hi] at hb; simpa using hb
      | some y =>
        rw [hi] at hb
        simp only [Option.orElse_some, Option.some.injEq] at hb; subst hb
        exact slotTable_get (inverse_get hi)
    rw [hagree x (List.mem_of_getElem? hn)]
    exact (hs j x hn).symm

/-! ## The state after a step -/

section After
variable {ι : Type}
open ProgramTyping PositiveGraphs

/-- Implications hold along an admissible transition: each type's meaning is
admissible. -/
theorem impliesOk_admissible {G : NormalGraph ι} {I : List (PromiseCalls.Implication ι)} {η : Env}
    {s s' : IndexedHeap} (ha : Admissible s s') (hI : PromiseCalls.ImpliesOk G I η s.n s.W) :
    PromiseCalls.ImpliesOk G I η s'.n s'.W := by
  obtain ⟨hle, hx⟩ := ha
  intro y hy ht
  exact (ProgramTyping.meaning_adm G y.type).transfer (hI y hy ht) s'.n hle s'.W hx

/-- **The state after a step holds** at the pushed environment: given the
state's valuation `η` before the step, a valuation `η'` after it agreeing
with `η` on every name the slots, the fresh names, the start names and the
implications mention and naming the result `r` with the value `v`, where the
store's facts the removal loop keeps hold at `η'` after the step and the
rule's output at the pushed slots, the pushed state holds. -/
theorem stateHolds_after {G : NormalGraph ι} {st : State} {I : List (PromiseCalls.Implication ι)}
    {start : List Nat} {ρ η η' : Env} {m : Nat} {s s' : IndexedHeap} {r : Nat} {v : Tm}
    {pairs : List (Atom × Atom)} {out : HeapKnowledge.Knowledge} {want : Std.HashSet Nat} {whole : Bool}
    (hn : SlotsNamed st.names ρ η) (hI : PromiseCalls.ImpliesOk G I η s.n s.W) (hF : ∀ x ∈ st.fresh, FreshAt m (η x))
    (hst : ∀ q x, start[q]? = some x → η x = ε.env q) (ha : Admissible s s')
    (h0 : η' r = v) (hagree : ∀ x ∈ st.names, η' x = η x) (hfa : ∀ x ∈ st.fresh, η' x = η x)
    (hsa : ∀ (q x : Nat), start[q]? = some x → η' x = η x) (hia : ∀ y ∈ I, η' y.test = η y.test ∧ η' y.target = η y.target)
    (hrem : StoreOk ε (deltaRemove st.store pairs out true) η' s'.h) (hout : HeapKnowledge.Holds out ε (push v ρ) s'.h) :
    StateHolds G ⟨r :: st.names, SinglePass.applyDelta st.store pairs out true
        (passBack (SinglePass.slotTable st.names want whole) st.names r), st.fresh⟩
      I start ε (push v ρ) m s' := by
  refine ⟨η', fun i x hx => ?_, applyDelta_ok hrem hout (passBack_ok hn h0 hagree), ?_, ?_, ?_⟩
  · cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact h0.symm
    | succ j =>
      simp only [List.getElem?_cons_succ] at hx
      rw [hagree x (List.mem_of_getElem? hx)]; exact hn j x hx
  · intro y hy ht
    obtain ⟨e1, e2⟩ := hia y hy
    rw [e2]; rw [e1] at ht
    exact impliesOk_admissible ha hI y hy ht
  · intro x hx; rw [hfa x hx]; exact hF x hx
  · intro q x hq; rw [hsa q x hq]; exact hst q x hq

/-- The result's name is new: no slot, fresh name, start name or
implication mentions it. -/
def ResultFresh (st : State) (I : List (PromiseCalls.Implication ι)) (start : List Nat) (r : Nat) : Prop :=
  r ∉ st.names ∧ r ∉ st.fresh ∧ r ∉ start ∧ ∀ y ∈ I, y.test ≠ r ∧ y.target ≠ r

/-- **The state after a step of empty normal effect whose result takes a fresh
name** (`SinglePass.checkedStep`): the frame's facts at `Env.set η r v` (`named_keep_box`) and
the rule's output at the pushed slots
give the pushed state. -/
theorem stateHolds_fresh_result {G : NormalGraph ι} {st : State}
    {I : List (PromiseCalls.Implication ι)} {start : List Nat} {ρ η : Env} {m : Nat} {s s' : IndexedHeap}
    {r : Nat} {v : Tm} {pairs : List (Atom × Atom)} {out : HeapKnowledge.Knowledge} {want : Std.HashSet Nat}
    {whole : Bool} (hn : SlotsNamed st.names ρ η) (hI : PromiseCalls.ImpliesOk G I η s.n s.W)
    (hF : ∀ x ∈ st.fresh, FreshAt m (η x)) (hst : ∀ q x, start[q]? = some x → η x = ε.env q)
    (ha : Admissible s s') (hr : ResultFresh st I start r)
    (hS : Named ε (storeAll st.store) (Env.set η r v) ρ m s') (hout : HeapKnowledge.Holds out ε (push v ρ) s'.h) :
    StateHolds G ⟨r :: st.names, SinglePass.applyDelta st.store pairs out true
        (passBack (SinglePass.slotTable st.names want whole) st.names r), st.fresh⟩
      I start ε (push v ρ) m s' := by
  obtain ⟨hrn, hrf, hrs, hri⟩ := hr
  have ne : ∀ {x}, x ≠ r → Env.set η r v x = η x := fun hx => by simp [Env.set, hx]
  exact stateHolds_after hn hI hF hst ha (by simp [Env.set])
    (fun x hx => ne fun e => hrn (e ▸ hx)) (fun x hx => ne fun e => hrf (e ▸ hx))
    (fun q x hq => ne fun e => hrs (e ▸ List.mem_of_getElem? hq))
    (fun y hy => ⟨ne (hri y hy).1, ne (hri y hy).2⟩) (deltaRemove_ok hS) hout

/-- **The state after a read of a slot of empty normal effect**: the result
keeps the slot's name `x`, whose value `v` it is; every name keeps its value. -/
theorem stateHolds_reused_name {G : NormalGraph ι} {st : State}
    {I : List (PromiseCalls.Implication ι)} {start : List Nat} {ρ η : Env} {m : Nat} {s s' : IndexedHeap}
    {i x : Nat} {pairs : List (Atom × Atom)} {out : HeapKnowledge.Knowledge} {want : Std.HashSet Nat}
    {whole : Bool} (hn : SlotsNamed st.names ρ η) (hI : PromiseCalls.ImpliesOk G I η s.n s.W)
    (hF : ∀ x ∈ st.fresh, FreshAt m (η x)) (hst : ∀ q x, start[q]? = some x → η x = ε.env q)
    (ha : Admissible s s') (hx : st.names[i]? = some x)
    (hS : Named ε (storeAll st.store) η ρ m s') (hout : HeapKnowledge.Holds out ε (push (ρ i) ρ) s'.h) :
    StateHolds G ⟨x :: st.names, SinglePass.applyDelta st.store pairs out true
        (passBack (SinglePass.slotTable st.names want whole) st.names x), st.fresh⟩
      I start ε (push (ρ i) ρ) m s' :=
  stateHolds_after hn hI hF hst ha (hn i x hx).symm (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => ⟨rfl, rfl⟩) (deltaRemove_ok hS) hout

/-- **A copy (lines 1203–1220) keeps the state**: the result is slot `i`'s
value, named as it; the store and the heap are unchanged. -/
theorem stateHolds_copy {G : NormalGraph ι} {st : State} {I : List (PromiseCalls.Implication ι)}
    {start : List Nat} {ρ : Env} {m : Nat} {s : IndexedHeap} {i x : Nat} (hx : st.names[i]? = some x)
    (hS : StateHolds G st I start ε ρ m s) :
    StateHolds G { st with names := x :: st.names } I start ε (push (ρ i) ρ) m s := by
  obtain ⟨η, hn, hst, hI, hF, hs⟩ := hS
  refine ⟨η, fun k y hy => ?_, hst, hI, hF, hs⟩
  cases k with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy; exact hn i _ hx
  | succ j => simp only [List.getElem?_cons_succ] at hy; exact hn j y hy

end After

/-! ## The writing case -/

theorem mapM_mem_fwd {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' → ∀ a ∈ l, ∃ b ∈ l', g a = some b
  | [], _, _, a, ha => by cases ha
  | a :: l, l', h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, cs, hcs, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨c, List.mem_cons_self .., hc⟩
    · obtain ⟨b, hb, hg⟩ := mapM_mem_fwd hcs x hx
      exact ⟨b, List.mem_cons_of_mem _ hb, hg⟩

/-- **A renamed fact holding gives the fact**: where `f` maps a name to a
slot, the slot holds the name's value. -/
theorem atomHolds_rename_rev {a b : Atom} {f : Nat → Option Nat} {η ρ : Env} {h : Heap}
    (hf : ∀ x i, f x = some i → ρ i = η x) (hr : a.rename f = some b) (hb : AtomHolds ε b ρ h) :
    AtomHolds ε a η h := by
  cases a with
  | cell x =>
    simp only [Atom.rename, Option.map_eq_some_iff] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    intro g hg; simp only [List.mem_singleton] at hg; rw [hg]
    have := hb _ (List.mem_singleton_self _)
    simpa only [hf _ _ hs] using this
  | value x =>
    simp only [Atom.rename, Option.map_eq_some_iff] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    intro g hg; simp only [List.mem_singleton] at hg; rw [hg]
    have := hb _ (List.mem_singleton_self _)
    simpa only [hf _ _ hs] using this
  | link g =>
    simp only [Atom.rename, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨c, hc, v, hv, rfl⟩ := hr
    intro g' hg; simp only [List.mem_singleton] at hg; rw [hg]
    have := hb _ (List.mem_singleton_self _)
    simpa only [hf _ _ hc, hf _ _ hv] using this
  | elem e =>
    simp only [Atom.rename, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨s, hs, c, hc, rfl⟩ := hr
    intro e' he hcond; simp only [List.mem_singleton] at he; subst he
    have := hb _ (List.mem_singleton_self _) (fun b' hb' => by
      cases hcb : e'.cond with
      | none =>
        rw [hcb] at hc
        have hc0 : c = none := (Option.some.inj hc).symm
        subst hc0; cases hb'
      | some b =>
        rw [hcb] at hc
        cases hfb : f b with
        | none => rw [Option.mapM_some, hfb] at hc; simp at hc
        | some b'' =>
          rw [Option.mapM_some, hfb] at hc
          have hc' : c = some b'' := (Option.some.inj hc).symm
          subst hc'
          simp only [Option.some.injEq] at hb'; subst hb'
          rw [hf _ _ hfb]; exact hcond b hcb)
    simpa only [hf _ _ hs] using this
  | index x =>
    simp only [Atom.rename, Option.map_eq_some_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    intro x' hx' hc
    simp only [List.mem_singleton] at hx'; subst hx'
    unfold HeapKnowledge.mapIndex at hy
    split at hy
    · rename_i F hF hcn
      cases hy
      exact (HeapKnowledge.IndexFact.holdsAt_mapM hF (fun s _ t ht => hf s t ht)).mp
        (hb _ (List.mem_singleton_self _) (fun b hb' => by simp only at hb'; rw [hcn] at hb'; cases hb'))
    · rename_i F c hF hcn
      simp only [Option.map_eq_some_iff] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      refine (HeapKnowledge.IndexFact.holdsAt_mapM hF (fun s _ t ht => hf s t ht)).mp (hb _ (List.mem_singleton_self _) ?_)
      intro d hd
      cases hd
      rw [hf c _ ht]; exact hc c hcn
    · cases hy
  | sep x =>
    simp only [Atom.rename, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨s, hs, ps, hps, rfl⟩ := hr
    intro p hp g hg
    obtain ⟨q, hq, hqp⟩ := mapM_mem_fwd hps p hp
    simp only [Option.map_eq_some_iff] at hqp
    obtain ⟨t, ht, rfl⟩ := hqp
    exact (hb _ hq g hg).congr (hf _ _ hs).symm (hf _ _ ht).symm

/-- **A fact the removal loop removes leaves the store**: each fact the
loop keeps is the store's and none of the handed facts whose image the output
lost (proved for a well-formed store: `removedLeave`). -/
def RemovedLeave (s : Store) (pairs : List (Atom × Atom)) (out : HeapKnowledge.Knowledge) (shift : Bool) : Prop :=
  ∀ x ∈ storeAll (deltaRemove s pairs out shift),
    x ∈ storeAll s ∧ ∀ ab ∈ pairs, deltaImage shift ab.2 ∉ SinglePass.atomsOf out → x ≠ ab.1

/-- A total renaming renames every fact. -/
theorem rename_succ_total (b : Atom) : ∃ c, b.rename (fun i => some (i + 1)) = some c := by
  cases b with
  | index x =>
    obtain ⟨G, hG⟩ := HeapKnowledge.IndexFact.mapM_total (· + 1) x.fact
    have hG' : x.fact.mapM (fun i => some (i + 1)) = some G := hG
    simp only [Atom.rename, HeapKnowledge.mapIndex, hG']
    cases x.cond <;> simp
  | cell _ | value _ | link _ => exact ⟨_, rfl⟩
  | elem e => cases hc : e.cond <;> simp [Atom.rename, hc]
  | sep x =>
    have : ∀ (l : List (Nat × List PropKey)), ∃ l', l.mapM (fun (p, fs) => (some (p + 1)).map (·, fs)) = some l' := by
      intro l
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons p l ih => obtain ⟨l', hl⟩ := ih; exact ⟨_, by rw [List.mapM_cons, hl]; rfl⟩
    obtain ⟨l', hl⟩ := this x.partners
    exact ⟨_, by simp only [Atom.rename]; rw [hl]; rfl⟩

end Verification.TolerantFrames
