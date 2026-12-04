module

public import Verification.Semantics.Worlds.KindsWrites
public import Verification.Semantics.Worlds.StorageRoles
public import Verification.Types.Types

@[expose] public section

/-!
# Role-bearing storage capabilities

A **storage capability** is what a type grants over one own key of an object:
the key, and the pairs of a role and a contents type its location may have
(`Capability`). Its meaning (`Capability.Holds`) is that the key denotes a
location of the object whose world entry has one of those roles with a
contract agreeing with the paired type. The role is the one the world
recorded when the location was allocated: a capability exposes it and cannot
change it.

A family of pairs lets one capability range over roles. The three
constructions of the calculus's one object allocation are capabilities that
differ in their role: an object literal's property is a field
(`Capability.field`), a binding cell's is a cell (`Capability.binding`), an
array's spine slot is an array spine (`Capability.arraySpine`). Each holds of
the object its allocation makes (`Capability.holds_alloc`), a lookup exposes
the target's role (`Capability.Holds.role`), a write of contents of that
role's shape and type keeps the heap well-formed (`Capability.At.write`), and
two capabilities over one key of one object share a role
(`Capability.Holds.common`): a binding capability is no field capability
(`Capability.binding_not_field`).
-/
namespace Verification.Kinds

/-- A semantic type over kinded worlds: a family of approximations indexed by
a budget and judged against a world at that budget. -/
abbrev Fam := (k : Nat) → WorldT k → Val → Prop

/-- A semantic type restricts to a contract at any level. -/
def res {k : Nat} (T : Fam) : Ctr k := fun j _ W' v => T j W' v

/-- **A storage capability**: a key and the permitted pairs of a role and a
contents type. -/
structure Capability where
  key : PropKey
  permits : Role → Fam → Prop

namespace Capability

/-- The capability's meaning at a location: the world gives it a permitted
role, with a contract agreeing with the paired type at every lower budget. -/
def At (cap : Capability) {k : Nat} (W : WorldT k) (l : Nat) : Prop :=
  ∃ (r : Role) (c : Ctr k) (T : Fam), roleAt W l = some r ∧ lookup W l = some c ∧
    cap.permits r T ∧ ∀ (j : Nat) (hj : j < k) (W' : WorldT j) (u : Val), c j hj W' u ↔ T j W' u

/-- **The capability's meaning** over an object's field map: its key denotes
a location with a permitted role and its contract. -/
def Holds (cap : Capability) {k : Nat} (W : WorldT k) (flds : List (PropKey × Nat)) : Prop :=
  ∃ l, flds.lookup cap.key = some l ∧ cap.At W l

/-- Extension keeps a capability's meaning. -/
theorem At.mono {cap : Capability} {k : Nat} {W W' : WorldT k} (hx : WExt W W') {l : Nat}
    (h : cap.At W l) : cap.At W' l :=
  let ⟨r, c, T, hr, hl, hp, hc⟩ := h
  ⟨r, c, T, WExt_roleAt hx hr, WExt_lookup hx hl, hp, hc⟩

/-- Truncation keeps a capability's meaning. -/
theorem At.trunc {cap : Capability} {k j : Nat} (hj : j ≤ k) {W : WorldT k} {l : Nat}
    (h : cap.At W l) : cap.At (trunc j hj W) l :=
  let ⟨r, c, T, hr, hl, hp, hc⟩ := h
  ⟨r, _, T, by simpa using hr, lookup_trunc hj W l c hl, hp,
    fun i hi W' u => hc i (Nat.lt_of_lt_of_le hi hj) W' u⟩

theorem Holds.mono {cap : Capability} {k : Nat} {W W' : WorldT k} (hx : WExt W W')
    {flds : List (PropKey × Nat)} (h : cap.Holds W flds) : cap.Holds W' flds :=
  let ⟨l, hl, ha⟩ := h; ⟨l, hl, ha.mono hx⟩

theorem Holds.trunc {cap : Capability} {k j : Nat} (hj : j ≤ k) {W : WorldT k}
    {flds : List (PropKey × Nat)} (h : cap.Holds W flds) : cap.Holds (Verification.trunc j hj W) flds :=
  let ⟨l, hl, ha⟩ := h; ⟨l, hl, ha.trunc hj⟩

/-- **Lookup exposes the target's role**: the key's location, its role in the
world and a type the capability pairs with that role. -/
theorem Holds.role {cap : Capability} {k : Nat} {W : WorldT k} {flds : List (PropKey × Nat)}
    (h : cap.Holds W flds) :
    ∃ l r T, flds.lookup cap.key = some l ∧ roleAt W l = some r ∧ cap.permits r T :=
  let ⟨l, hl, r, _, T, hr, _, hp, _⟩ := h; ⟨l, r, T, hl, hr, hp⟩

/-- **Two capabilities over one key of one object share a role.** -/
theorem Holds.common {a b : Capability} {k : Nat} {W : WorldT k} {flds : List (PropKey × Nat)}
    (hk : a.key = b.key) (ha : a.Holds W flds) (hb : b.Holds W flds) :
    ∃ r A B, a.permits r A ∧ b.permits r B := by
  obtain ⟨l, r, A, hl, hr, hp⟩ := ha.role
  obtain ⟨l', r', B, hl', hr', hp'⟩ := hb.role
  rw [hk, hl'] at hl; cases hl
  rw [hr'] at hr; cases hr
  exact ⟨r, A, B, hp, hp'⟩

/-- `a` grants no more than `b`: the same key, and every pair `a` permits
`b` permits. -/
def le (a b : Capability) : Prop := a.key = b.key ∧ ∀ r T, a.permits r T → b.permits r T

theorem Holds.weaken {a b : Capability} (hle : a.le b) {k : Nat} {W : WorldT k}
    {flds : List (PropKey × Nat)} (h : a.Holds W flds) : b.Holds W flds :=
  let ⟨l, hl, r, c, T, hr, hc, hp, hag⟩ := h
  ⟨l, hle.1 ▸ hl, r, c, T, hr, hc, hle.2 r T hp, hag⟩

/-- **A write through a capability keeps the heap well-formed**: the contents
have the shape of the target's role and meet each type the capability pairs
with that role, at every lower budget. -/
theorem At.write {cap : Capability} {n : Nat} {W : WorldT n} {h : Heap} {l : Nat} {v : Val}
    (hok : HeapOk n W h) (hat : cap.At W l)
    (hv : ∀ r T, roleAt W l = some r → cap.permits r T →
      Shape W r v ∧ ∀ (j : Nat) (hj : j < n), T j (Verification.trunc j (Nat.le_of_lt hj) W) v) :
    HeapOk n W (h.set l v) := by
  obtain ⟨r, c, T, hr, hl, hp, hc⟩ := hat
  obtain ⟨hs, ht⟩ := hv r T hr hp
  exact write_sound n W h l c r v hok hl hr (fun j hj => (hc j hj _ v).mpr (ht j hj)) hs

/-! ## The constructions -/

/-- An ordinary property of type `A`: a field location. -/
def field (f : PropKey) (A : Fam) : Capability := ⟨f, fun r T => r.base = .field f ∧ T = A⟩

/-- A binding's storage of type `A`: a cell, under the binding wrapper's
key. -/
def binding (A : Fam) : Capability := ⟨valueField, fun r T => r.base = .cell valueField ∧ T = A⟩

/-- An array's spine, of the spine type `A`. -/
def arraySpine (A : Fam) : Capability := ⟨arraySpineKey, fun r T => r.base = .spine .array ∧ T = A⟩

theorem objectEntries_snd {k : Nat} {rs : List Role} {cs : List (Ctr k)}
    (h : rs.length = cs.length) : (objectEntries rs cs).map Prod.snd = cs ++ [idCtr] := by
  simp [objectEntries, List.map_snd_zip, h]

/-- **Allocation establishes a capability.** In the world an object
allocation extends by the entries its rule chose (`objectEntries`: the `i`-th
named field the role `rs[i]` and the contract of the type `As[i]`), a
capability over the `i`-th key permitting that role with that type holds of
the allocated object's field map. -/
theorem holds_alloc {k : Nat} (W : WorldT k) {ns : List PropKey} {rs : List Role} {As : List Fam}
    (hnd : ns.Nodup) (hrs : rs.length = ns.length) (hAs : As.length = ns.length)
    {i : Nat} (hi : i < ns.length) {cap : Capability} (hk : cap.key = ns[i])
    (hp : cap.permits (rs[i]'(by omega)) (As[i]'(by omega))) :
    cap.Holds (appendWs W (objectEntries rs (As.map res))) (slots (entries W).length ns) := by
  refine ⟨(entries W).length + i, by rw [hk]; exact lookup_slots hnd hi,
    rs[i]'(by omega), res (As[i]'(by omega)), As[i]'(by omega), ?_, ?_, hp, fun _ _ _ _ => Iff.rfl⟩
  · rw [roleAt_appendWs', objectEntries_fst (by simp; omega),
      List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
  · rw [lookup_appendWs_ge, objectEntries_snd (by simp; omega),
      List.getElem?_append_left (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp

/-- **An object literal's property is a field**: the allocation of
`{value: v}` with the role `field` establishes the field capability. -/
theorem field_holds_literal {k : Nat} (W : WorldT k) (A : Fam) :
    (field valueField A).Holds (appendWs W (objectEntries [.field valueField] [res A]))
      [(valueField, (entries W).length)] :=
  holds_alloc W (ns := [valueField]) (rs := [.field valueField]) (As := [A])  (by simp) rfl rfl
    (i := 0) (by simp) rfl ⟨rfl, rfl⟩

/-- **A binding cell's storage is a cell**: the same allocation with the role
`cell` establishes the binding capability. -/
theorem binding_holds_cell {k : Nat} (W : WorldT k) (A : Fam) :
    (binding A).Holds (appendWs W (objectEntries [.cell valueField] [res A]))
      [(valueField, (entries W).length)] :=
  holds_alloc W (ns := [valueField]) (rs := [.cell valueField]) (As := [A])  (by simp) rfl rfl
    (i := 0) (by simp) rfl ⟨rfl, rfl⟩

/-- **An array's spine slot is an array spine.** -/
theorem arraySpine_holds_array {k : Nat} (W : WorldT k) (A : Fam) :
    (arraySpine A).Holds (appendWs W (objectEntries [.spine .array] [res A]))
      [(arraySpineKey, (entries W).length)] :=
  holds_alloc W (ns := [arraySpineKey]) (rs := [.spine .array]) (As := [A])  (by simp) rfl rfl
    (i := 0) (by simp) rfl ⟨rfl, rfl⟩

/-- A field write's target is a field location, a binding write's a cell. -/
theorem field_role {f : PropKey} {A : Fam} {k : Nat} {W : WorldT k} {flds : List (PropKey × Nat)}
    (h : (field f A).Holds W flds) : ∃ l o, flds.lookup f = some l ∧ roleAt W l = some ⟨.field f, o⟩ := by
  obtain ⟨l, r, T, hl, hr, hb, -⟩ := h.role
  exact ⟨l, r.owner, hl, by rwa [show r = ⟨.field f, r.owner⟩ by cases r; simp_all] at hr⟩

theorem binding_role {A : Fam} {k : Nat} {W : WorldT k} {flds : List (PropKey × Nat)}
    (h : (binding A).Holds W flds) : ∃ l o, flds.lookup valueField = some l ∧ roleAt W l = some ⟨.cell valueField, o⟩ := by
  obtain ⟨l, r, T, hl, hr, hb, -⟩ := h.role
  exact ⟨l, r.owner, hl, by rwa [show r = ⟨.cell valueField, r.owner⟩ by cases r; simp_all] at hr⟩

/-! ## The meaning of a storage role

A type's storage position states a role tag (`StorageRole`); its meaning is
the capability permitting the roles the tag names, each with the position's
contents type. -/

end Capability

namespace Capability

/-- **The capability a storage position states**: its key, and each role its
tag names paired with its contents type. -/
def ofRole (s : StorageRole) (k : PropKey) (A : Fam) : Capability :=
  ⟨k, fun r T => s.permits r ∧ T = A⟩

/-- The constructions are within the capabilities of their tags: a tag names
a field or a cell of every key, the construction the one of its own key. -/
theorem field_le_ofRole (f : PropKey) (A : Fam) : (field f A).le (ofRole .field f A) :=
  ⟨rfl, fun _ _ ⟨hr, hT⟩ => ⟨⟨f, hr⟩, hT⟩⟩
theorem binding_le_ofRole (A : Fam) : (binding A).le (ofRole .cell valueField A) :=
  ⟨rfl, fun _ _ ⟨hr, hT⟩ => ⟨⟨valueField, hr⟩, hT⟩⟩
theorem ofRole_arraySpine (A : Fam) : ofRole .arraySpine arraySpineKey A = arraySpine A := rfl

/-- **A storage position's lookup exposes a role its tag names.** -/
theorem ofRole_role {s : StorageRole} {key : PropKey} {A : Fam} {k : Nat} {W : WorldT k}
    {flds : List (PropKey × Nat)} (h : (ofRole s key A).Holds W flds) :
    ∃ l r, flds.lookup key = some l ∧ roleAt W l = some r ∧ s.permits r := by
  obtain ⟨l, r, T, hl, hr, hp, -⟩ := h.role
  exact ⟨l, r, hl, hr, hp⟩

/-- **One key of one object has one tag**: two storage positions over the
same key that both hold state the same role tag. -/
theorem ofRole_exclusive {s s' : StorageRole} {key : PropKey} {A B : Fam} {k : Nat}
    {W : WorldT k} {flds : List (PropKey × Nat)}
    (h : (ofRole s key A).Holds W flds) (h' : (ofRole s' key B).Holds W flds) : s = s' := by
  obtain ⟨r, _, _, ⟨hs, -⟩, ⟨hs', -⟩⟩ := Holds.common (a := ofRole s key A) (b := ofRole s' key B) rfl h h'
  exact StorageRole.permits_unique hs hs'

/-- **Inclusion keeps the tag**: a storage position grants no more than
another only with the same key, the same tag and the same contents type. -/
theorem ofRole_le {s s' : StorageRole} {k k' : PropKey} {A B : Fam}
    (h : (ofRole s k A).le (ofRole s' k' B)) : k = k' ∧ s = s' ∧ A = B := by
  obtain ⟨r, hr⟩ := s.inhabited
  obtain ⟨hs', hAB⟩ := h.2 r A ⟨hr, rfl⟩
  exact ⟨h.1, StorageRole.permits_unique hr hs', hAB⟩

/-- **Allocation establishes each storage position whose tag names the role
the allocation chose**: the `i`-th key of an object allocated with roles `rs`
and types `As`. -/
theorem ofRole_holds_alloc {k : Nat} (W : WorldT k) {ns : List PropKey} {rs : List Role}
    {As : List Fam} (hnd : ns.Nodup) (hrs : rs.length = ns.length)
    (hAs : As.length = ns.length) {i : Nat} (hi : i < ns.length) {s : StorageRole}
    (hs : s.permits (rs[i]'(by omega))) :
    (ofRole s ns[i] (As[i]'(by omega))).Holds (appendWs W (objectEntries rs (As.map res)))
      (slots (entries W).length ns) :=
  holds_alloc W  hnd hrs hAs hi rfl ⟨hs, rfl⟩

/-- **A binding capability cannot be read as a field capability**: of one
object, at any world, not both hold (an instance of `ofRole_exclusive`). -/
theorem binding_not_field {A B : Fam} {k : Nat} {W : WorldT k} {flds : List (PropKey × Nat)}
    (hb : (binding A).Holds W flds) : ¬ (field valueField B).Holds W flds := fun hf =>
  nomatch ofRole_exclusive (s := .cell) (s' := .field) (hb.weaken (binding_le_ofRole A))
    (hf.weaken (field_le_ofRole valueField B))

/-- No inclusion takes a binding capability to a field capability (an
instance of `ofRole_le`). -/
theorem binding_not_le_field (A B : Fam) : ¬ (binding A).le (field valueField B) := fun h => by
  obtain ⟨hr, -⟩ := h.2 (.cell valueField) A ⟨rfl, rfl⟩
  cases hr

/-- `a` grants no more than `b` below the budget `k`: the same key, and each
pair `a` permits `b` permits with a contents type agreeing below `k`. This
is inclusion up to the semantic equivalence covering proves. -/
def leBelow (k : Nat) (a b : Capability) : Prop :=
  a.key = b.key ∧ ∀ r T, a.permits r T → ∃ T', b.permits r T' ∧
    ∀ (j : Nat), j < k → ∀ (W : WorldT j) (v : Val), T j W v ↔ T' j W v

/-- **Inclusion up to agreement keeps a capability's meaning.** -/
theorem Holds.weakenBelow {a b : Capability} {k : Nat} {W : WorldT k} {flds : List (PropKey × Nat)}
    (hle : leBelow k a b) (h : a.Holds W flds) : b.Holds W flds :=
  let ⟨l, hl, r, c, T, hr, hc, hp, hag⟩ := h
  let ⟨T', hp', hTT⟩ := hle.2 r T hp
  ⟨l, hle.1 ▸ hl, r, c, T', hr, hc, hp', fun j hj W' u => (hag j hj W' u).trans (hTT j hj W' u)⟩

/-- **Inclusion of storage positions up to agreement**: one position grants
no more than another below `k` exactly when they state the same key and the
same tag, and their contents types agree below `k`. The literal equality of
`ofRole_le` is its instance at equal types. -/
theorem ofRole_leBelow_iff {s s' : StorageRole} {key key' : PropKey} {A B : Fam} {k : Nat} :
    (ofRole s key A).leBelow k (ofRole s' key' B) ↔
      key = key' ∧ s = s' ∧ ∀ (j : Nat), j < k → ∀ (W : WorldT j) (v : Val), A j W v ↔ B j W v := by
  constructor
  · rintro ⟨hk, h⟩
    obtain ⟨r, hr⟩ := s.inhabited
    obtain ⟨T', ⟨hs', rfl⟩, hag⟩ := h r A ⟨hr, rfl⟩
    exact ⟨hk, StorageRole.permits_unique hr hs', hag⟩
  · rintro ⟨hk, rfl, hag⟩
    exact ⟨hk, fun r T ⟨hs, hT⟩ => ⟨B, ⟨hs, rfl⟩, by subst hT; exact hag⟩⟩

/-- A binding's storage and an ordinary property are distinct tags, so of
one object at most one holds over a key (`binding_not_field`), and neither
grants the other. -/
theorem cell_ne_field : StorageRole.cell ≠ StorageRole.field := by decide

end Capability

/-! ## Concrete allocation roles

An allocation's claim states each storage position's role as a tag; the
world entry the allocation appends records the tag's role where the
allocated contents are of its category (`StorageRole.concrete`). -/

/-- **The contents a tag's location holds**, by category: a source value
under a field or a cell, a spine under a spine slot. -/
def _root_.Verification.StorageRole.Holds : StorageRole → Val → Prop
  | .field, v | .cell, v => isSourceVal v = true
  | .arraySpine, v => ∃ ls, v = .arr ls

/-- **The role an allocation records** for a location whose position
states the tag `s`, allocated holding `v`: the tag's role; none where `v` is
not of the tag's category. -/
def _root_.Verification.StorageRole.concrete : StorageRole → PropKey → Val → Option Role
  | .field, k, v => if isSourceVal v = true then some (.field k) else none
  | .cell, k, v => if isSourceVal v = true then some (.cell k) else none
  | .arraySpine, _, .arr _ => some (.spine .array)
  | _, _, _ => none

/-- **Tag to role**: the recorded role is one the tag names, of the key it
was recorded at. -/
theorem _root_.Verification.StorageRole.concrete_permits {s : StorageRole} {k : PropKey} {v : Val} {r : Role}
    (h : s.concrete k v = some r) : s.permits r := by
  unfold StorageRole.concrete at h
  split at h
  · split at h <;> cases h; exact ⟨k, rfl⟩
  · split at h <;> cases h; exact ⟨k, rfl⟩
  · cases h; rfl
  · cases h

/-- **A recorded role has the key it was recorded at**, where it is a field
or a cell. -/
theorem _root_.Verification.StorageRole.concrete_key {s : StorageRole} {k : PropKey} {v : Val} {r : Role}
    (h : s.concrete k v = some r) : r.key? = some k ∨ r = .spine .array := by
  unfold StorageRole.concrete at h
  split at h
  · split at h <;> cases h; exact .inl rfl
  · split at h <;> cases h; exact .inl rfl
  · cases h; exact .inr rfl
  · cases h

/-- **Initializer shape**: the allocated contents have the recorded role's
category. -/
theorem _root_.Verification.StorageRole.concrete_cat {s : StorageRole} {k : PropKey} {v : Val} {r : Role}
    (h : s.concrete k v = some r) : Cat r v := by
  unfold StorageRole.concrete at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · split at h
    · cases h; assumption
    · cases h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- **A recorded role is no view spine.** -/
theorem _root_.Verification.StorageRole.concrete_plain {s : StorageRole} {k : PropKey} {v : Val} {r : Role}
    (h : s.concrete k v = some r) : ∀ f N buf, r.base ≠ .spine (.view f N buf) := by
  intro f N buf hr
  unfold StorageRole.concrete at h
  split at h
  · split at h <;> cases h; simp at hr
  · split at h <;> cases h; simp at hr
  · cases h; simp at hr
  · cases h

/-- Contents of the tag's category determine a recorded role. -/
theorem _root_.Verification.StorageRole.concrete_of_holds {s : StorageRole} {k : PropKey} {v : Val}
    (h : s.Holds v) : ∃ r, s.concrete k v = some r := by
  cases s with
  | field => exact ⟨.field k, by simp [StorageRole.concrete, show isSourceVal v = true from h]⟩
  | cell => exact ⟨.cell k, by simp [StorageRole.concrete, show isSourceVal v = true from h]⟩
  | arraySpine => obtain ⟨ls, rfl⟩ := h; exact ⟨_, rfl⟩

/-- **A write's payload category.** Contents of a tag's category have the
category of every role the tag names. -/
theorem _root_.Verification.StorageRole.cat_of_holds {s : StorageRole} {r : Role} {v : Val}
    (hp : s.permits r) (h : s.Holds v) : Cat r v := by
  cases s with
  | field => simp only [StorageRole.permits] at hp; obtain ⟨k, hk⟩ := hp; simp [Cat, hk, show isSourceVal v = true from h]
  | cell => simp only [StorageRole.permits] at hp; obtain ⟨k, hk⟩ := hp; simp [Cat, hk, show isSourceVal v = true from h]
  | arraySpine => simp only [StorageRole.permits] at hp; simp [Cat, hp]; exact h

/-- **A write through a storage position** has the category of the role the
world records at the position's location. -/
theorem _root_.Verification.RoleIn.cat {s : StorageRole} {k : Nat} {W : WorldT k} {l : Nat} {v : Val}
    (hr : RoleIn s W l) (h : s.Holds v) :
    ∀ r, roleAt W l = some r → Cat r v := by
  intro r hl
  obtain ⟨r', hr', hp⟩ := hr
  rw [hl] at hr'; cases hr'
  exact StorageRole.cat_of_holds hp h

/-- **Key fit** of a tag: an array spine under `[]`, a field or a cell under
every other key. -/
def _root_.Verification.StorageRole.fitsKey (s : StorageRole) (key : PropKey) : Bool :=
  if key = arraySpineKey then s == .arraySpine
  else s == .field || s == .cell

/-- An ordinary property fits every key but the spine slot's. -/
theorem _root_.Verification.StorageRole.fitsKey_field {key : PropKey} (h1 : key ≠ arraySpineKey) :
    StorageRole.field.fitsKey key = true := by
  simp [StorageRole.fitsKey, h1]

/-- **A tag fitting its key gives the role it records at the key the slot's
role.** -/
theorem _root_.Verification.StorageRole.slotRole_of_fitsKey {s : StorageRole} {key : PropKey} {v : Val}
    {r : Role} (hf : s.fitsKey key = true) (hc : s.concrete key v = some r) : SlotRole key (some r) := by
  unfold StorageRole.fitsKey at hf
  by_cases h1 : key = arraySpineKey
  · rw [ite_eq_left h1] at hf
    have hs : s = .arraySpine := by simpa using hf
    subst hs
    have hp := StorageRole.concrete_permits hc
    simp only [StorageRole.permits] at hp
    cases r with
    | mk b o => simp only at hp; subst hp; exact h1
  · rw [ite_eq_right h1] at hf
    have hs : s = .field ∨ s = .cell := by simpa using hf
    rcases hs with rfl | rfl <;>
      (simp only [StorageRole.concrete] at hc
       split at hc
       · cases hc; exact ⟨rfl, h1⟩
       · cases hc)

/-- **The roles an allocation records**, one per position: each tag's
concrete role at its key and its contents (`StorageRole.concrete`); none
where a contents is not of its tag's category. -/
def concreteRoles : List StorageRole → List PropKey → List Val → Option (List Role)
  | s :: ss, k :: ks, v :: vs => do
      let r ← s.concrete k v
      let rs ← concreteRoles ss ks vs
      pure (r :: rs)
  | [], [], [] => some []
  | _, _, _ => none

theorem concreteRoles_spec : ∀ {ss : List StorageRole} {ks : List PropKey} {vs : List Val} {rs : List Role},
    concreteRoles ss ks vs = some rs →
      ss.length = vs.length ∧ ks.length = vs.length ∧ rs.length = ss.length ∧
        ∀ (i : Nat) (s : StorageRole) (k : PropKey) (v : Val), ss[i]? = some s → ks[i]? = some k →
          vs[i]? = some v → ∃ r, rs[i]? = some r ∧ s.concrete k v = some r
  | [], [], [], rs, h => by
    simp [concreteRoles] at h; subst h; exact ⟨rfl, rfl, rfl, fun i s k v hs => by simp at hs⟩
  | [], [], _ :: _, _, h => by simp [concreteRoles] at h
  | [], _ :: _, _, _, h => by simp [concreteRoles] at h
  | _ :: _, [], _, _, h => by simp [concreteRoles] at h
  | _ :: _, _ :: _, [], _, h => by simp [concreteRoles] at h
  | s :: ss, k :: ks, v :: vs, rs, h => by
    simp only [concreteRoles, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨r, hr, rs', hrs', rfl⟩ := h
    obtain ⟨h1, h1', h2, h3⟩ := concreteRoles_spec hrs'
    refine ⟨by simp [h1], by simp [h1'], by simp [h2], fun i s' k' v' hs hk hv => ?_⟩
    cases i with
    | zero => simp at hs hk hv; subst hs hk hv; exact ⟨r, rfl, hr⟩
    | succ i => simpa using h3 i s' k' v' (by simpa using hs) (by simpa using hk) (by simpa using hv)

/-- **Recorded roles are no view spines.** -/
theorem concreteRoles_plain {ss : List StorageRole} {ks : List PropKey} {vs : List Val} {rs : List Role}
    (h : concreteRoles ss ks vs = some rs) : ∀ r ∈ rs, ∀ f N buf, r.base ≠ .spine (.view f N buf) := by
  intro r hr f N buf
  obtain ⟨hl, hkl, hrl, hall⟩ := concreteRoles_spec h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨s, hs⟩ : ∃ s, ss[i]? = some s := ⟨ss[i], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨k, hk⟩ : ∃ k, ks[i]? = some k := ⟨ks[i], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨v, hv⟩ : ∃ v, vs[i]? = some v := ⟨vs[i], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨r', hr', hc⟩ := hall i s k v hs hk hv
  rw [List.getElem?_eq_getElem hi] at hr'; cases hr'
  exact StorageRole.concrete_plain hc f N buf

/-- Contents each of its tag's category determine the recorded roles. -/
theorem concreteRoles_of_holds : ∀ {ss : List StorageRole} {ks : List PropKey} {vs : List Val},
    ss.length = vs.length → ks.length = vs.length →
      (∀ (i : Nat) (s : StorageRole) (v : Val), ss[i]? = some s → vs[i]? = some v → s.Holds v) →
      ∃ rs, concreteRoles ss ks vs = some rs
  | [], [], [], _, _, _ => ⟨[], rfl⟩
  | [], _, _ :: _, h, _, _ => by simp at h
  | _ :: _, _, [], h, _, _ => by simp at h
  | _, [], _ :: _, _, h, _ => by simp at h
  | _, _ :: _, [], _, h, _ => by simp at h
  | s :: ss, k :: ks, v :: vs, hl, hk, h => by
    obtain ⟨r, hr⟩ := StorageRole.concrete_of_holds (k := k) (h 0 s v rfl rfl)
    obtain ⟨rs, hrs⟩ := concreteRoles_of_holds (ss := ss) (ks := ks) (vs := vs) (by simpa using hl)
      (by simpa using hk) (fun i s' v' hs hv => h (i + 1) s' v' (by simpa using hs) (by simpa using hv))
    exact ⟨r :: rs, by simp [concreteRoles, hr, hrs]⟩

/-- **An allocation at concrete roles keeps kinds.** An object allocated
with keys `ns`, each position's tag `ss[i]` fitting its key and its
initializer of the tag's category, records for each key the role its tag,
the key and its contents choose (`StorageRole.concrete`), and the extended
heap is well-formed in its structural part and the object's references are
valid. -/
theorem concrete_shaped {k : Nat} {W : WorldT k} {h : Heap} {c : CallCode} {ns : List PropKey}
    {vs : List Tm} {ss : List StorageRole} {rs : List Role} (cs : List (Ctr k))
    (hlen : h.length = (entries W).length) (hsh : Shaped W h)
    (hss : ss.length = ns.length) (hcs : cs.length = ns.length) (hns : ns.length = vs.length)
    (hrs : concreteRoles ss ns vs = some rs)
    (href : RefsOk W (.makeAt c ns vs))
    (hfits : ∀ (i : Nat) (s : StorageRole), ss[i]? = some s → ∀ key : PropKey, ns[i]? = some key → s.fitsKey key = true) :
    Shaped (appendWs W (objectEntries rs cs)) (h ++ vs ++ [.nul]) ∧
      RefsOk (appendWs W (objectEntries rs cs)) (.objAt (slots h.length ns) c (h.length + vs.length)) := by
  obtain ⟨_, _, hrl', hri⟩ := concreteRoles_spec hrs
  have hrl : rs.length = ns.length := by omega
  have hat : ∀ i (hi : i < ns.length), ∃ s, ss[i]? = some s ∧
      s.concrete ns[i] (vs[i]'(by omega)) = some (rs[i]'(by omega)) := by
    intro i hi
    obtain ⟨r, hr, hc⟩ := hri i (ss[i]'(by omega)) ns[i] (vs[i]'(by omega)) (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
    rw [List.getElem?_eq_getElem (by omega)] at hr
    cases hr
    exact ⟨_, List.getElem?_eq_getElem _, hc⟩
  refine makeFields_shaped rs cs hlen hsh hrl hcs hns href
    (fun i hi => by
      obtain ⟨s, hs, hc⟩ := hat i hi
      exact StorageRole.slotRole_of_fitsKey (hfits i s hs _ (List.getElem?_eq_getElem hi)) hc)
    (fun i hi => by
      obtain ⟨s, hs, hc⟩ := hat i hi
      exact StorageRole.concrete_cat hc)

end Verification.Kinds
