module

public import Verification.Semantics.Exits.ContractExits

@[expose] public section

/-! # Callable contracts

The callable type's contract of a signature, read through its specification
per completion (`Exits.exitPostW`, the note's Call on both exits): the
native-contract condition at the signature's precondition and result, its
normal and exceptional exits instantiated at each call. The signature's
effect and the native-contract condition are in `EffectSignatures`. -/
namespace Verification.CallEffects
open HeapObservations

/-! ## Bounded effect-polymorphic contracts (`PolyEffect`) -/

mutual
/-- All non-inert heap-bearing values syntactically held in a term (identical to
`Reach.vals Reach.allC Reach.Realm.all true true`). -/
def tmVals : Tm → List Val
  | .objAt fs .absent i => [.objAt fs .absent i]
  | .objAt fs (.view s f n) i => [.objAt fs (.view s f n) i]
  | .objAt fs (.bound t r pre) i =>
      .objAt fs (.bound t r pre) i :: (tmVals t ++ tmVals r ++ tmValsArgs pre)
  | .objAt fs (.graph ar E K st caps k rest comp) i =>
      .objAt fs (.graph ar E K st caps k rest comp) i :: (tmValsArgs E ++ tmValsArgs caps)
  | .arr ls => [.arr ls]
  | .viewSpine f buf cs => [.viewSpine f buf cs]
  | .invoke f r args => tmVals f ++ tmVals r ++ tmValsArgs args
  | .construct f args => tmVals f ++ tmValsArgs args
  | .letE a b => tmVals a ++ tmVals b
  | .makeAt .absent _ xs => tmValsArgs xs
  | .makeAt (.view s f n) _ xs => .objAt [] (.view s f n) 0 :: tmValsArgs xs
  | .makeAt (.bound t r pre) _ xs => (tmVals t ++ tmVals r ++ tmValsArgs pre) ++ tmValsArgs xs
  | .makeAt (.graph _ E _ _ caps _ _ _) _ xs => (tmValsArgs E ++ tmValsArgs caps) ++ tmValsArgs xs
  | .readAt _ a => tmVals a
  | .indexAt a b => tmVals a ++ tmVals b
  | .writeAt _ a b => tmVals a ++ tmVals b
  | .test _ a => tmVals a
  | .ite c a b => tmVals c ++ tmVals a ++ tmVals b
  | .arith _ a b => tmVals a ++ tmVals b
  | .arrLit xs => tmValsArgs xs
  | .elemAt a i => tmVals a ++ tmVals i
  | .setElem a i v => tmVals a ++ tmVals i ++ tmVals v
  | .lenOf a => tmVals a
  | .spread a => tmVals a
  | .throw a => tmVals a
  | .merge _ a b => tmVals a ++ tmVals b
  | .makeKey k a => tmVals k ++ tmVals a
  | .goto E _ _ L d _ => tmValsArgs E ++ tmValsArgs L ++ tmVals d
  | .frame E _ t L d _ _ _ => (tmValsArgs E ++ tmValsArgs L ++ tmVals d) ++ tmVals t
  | _ => []
termination_by structural t => t

def tmValsArgs : List Tm → List Val
  | [] => []
  | x :: xs => tmVals x ++ tmValsArgs xs
termination_by structural xs => xs
end

/-- Direct heap location step from a single value (`fieldsOf.lookup`, view spine,
or array spine element cell; identical to `Reach.next`). -/
def valDirectLoc (v : Val) (l : Nat) : Prop :=
  (∃ fs c i k, v = .objAt fs c i ∧ fs.lookup k = some l) ∨
  (∃ fs f n i, v = .objAt fs (.view l f n) i) ∨
  (∃ ls, v = .arr ls ∧ some l ∈ ls) ∨
  (∃ f buf cs, v = .viewSpine f buf cs ∧ l ∈ cs)

/-- A value holds no direct heap reference (including through closure captures
and bound functions) into `Priv` (equivalent to `Confinement.NoPriv`). -/
def NoPrivRef (Priv : Nat → Prop) (v : Val) : Prop :=
  ∀ x ∈ tmVals v, ∀ l, valDirectLoc x l → ¬ Priv l

/-- Every allocated location outside `Priv` holds a value with `NoPrivRef Priv`
(equivalent to `Confinement.ClosedOut`). -/
def ClosedOutRef (h : Heap) (Priv : Nat → Prop) : Prop :=
  ∀ m, m < h.length → ¬ Priv m → ∀ v, h[m]? = some v → NoPrivRef Priv v

/-- A semantic callback effect `I : Val → List Val → Heap → Heap → Prop` is
anchored against a callback value `cb` when for every `ClosedOutRef` private
location set `Priv` unreachable from `cb` and from the callback's call receiver
and arguments (`NoPrivRef Priv`), any `I`-transition preserves every location
of `Priv` and maintains `ClosedOutRef h' Priv`. -/
def Anchored (I : Val → List Val → Heap → Heap → Prop) (cb : Val) : Prop :=
  ∀ (Priv : Nat → Prop), NoPrivRef Priv cb →
    ∀ r_cb args_cb, NoPrivRef Priv r_cb → (∀ a ∈ args_cb, NoPrivRef Priv a) →
      ∀ h h', (∀ l, Priv l → l < h.length) → ClosedOutRef h Priv → I r_cb args_cb h h' →
        (∀ l, Priv l → h'[l]? = h[l]?) ∧ ClosedOutRef h' Priv

/-- Two heaps `h₀` and `h` assign the exact same bound `spec.bnd` to every
`h₀`-old location (`Same` of the paper's `Bound` rule). -/
def EffectSpec.Same (spec : EffectSpec) (wp : WorldPreds) (ρ : Env) (h₀ h : Heap) : Prop :=
  h₀.length ≤ h.length ∧ ∀ l, l < h₀.length → spec.bnd wp ρ h l = spec.bnd wp ρ h₀ l

/-- Every value stored in `h` references only locations `< h.length` (automatically
satisfied by every `HeapOk` heap). -/
def HeapScoped (h : Heap) : Prop :=
  ∀ m, m < h.length → ∀ v, h[m]? = some v →
    ∀ x ∈ tmVals v, ∀ l, valDirectLoc x l → l < h.length

/-- One non-callback step inside a polymorphic callable with entry heap `h₀`,
own effect `own`, already-allocated own-step locations `owned`, and caller-private
disjointness predicate `noLeak` (e.g. `NoPrivRef Priv callee`): `h₁` is
well-scoped, the heap grows, every `h₀`-old location changes within
`own.bnd wp ρ h₀ l`, every `h₁`-old location outside `owned` that `own`
keeps at `h₀` is unchanged, and `ClosedOutRef` is preserved for every
caller-private set `Priv ⊆ [0, h₀.length)` satisfying `noLeak Priv` whose
complement (outside `wp.modLoc`) is kept by `own`. -/
def EffectSpec.OwnStep (own : EffectSpec) (wp : WorldPreds) (ρ : Env)
    (h₀ : Heap) (owned owned' : Nat → Prop) (h₁ h₂ : Heap)
    (noLeak : (Nat → Prop) → Prop := fun _ => False) : Prop :=
  HeapScoped h₁ ∧
  h₁.length ≤ h₂.length ∧
  (∀ l v, l < h₀.length → h₁[l]? = some v →
    ∃ v', h₂[l]? = some v' ∧ (own.bnd wp ρ h₀ l).Holds h₀.length v v') ∧
  (∀ l, l < h₁.length → (l < h₀.length → own.bnd wp ρ h₀ l = .keep) →
    own.dflt = .keep → own.hasModState = false → ¬ owned l → h₂[l]? = h₁[l]?) ∧
  (∀ l, owned l → owned' l) ∧
  (∀ l, owned' l → owned l ∨ (h₁.length ≤ l ∧ l < h₂.length)) ∧
  (own.dflt = .keep → own.hasModState = false → ∀ l, h₁.length ≤ l → l < h₂.length → owned' l) ∧
  (∀ (Priv Extra : Nat → Prop),
    (∀ l, Priv l → l < h₀.length) →
    (∀ l, Extra l → h₀.length ≤ l ∧ l < h₁.length) →
    (∀ l, l < h₀.length → ¬ Priv l → wp.modLoc l = false → (own.bnd wp ρ h₀ l).le .scalar = true) →
    noLeak Priv →
    ClosedOutRef h₁ (fun l => Priv l ∨ owned l ∨ Extra l) →
    ClosedOutRef h₂ (fun l => Priv l ∨ owned' l ∨ Extra l))

/-- A finite interleaved run from `h₀` to `h` tracking the set `owned` of fresh
locations allocated by own-steps, where each step is either an `OwnStep` of
`own` (relative to `h₀`, `owned`, and `noLeak`) or a callback step `I k r_cb args_cb`. -/
inductive InterleavedAt (own : EffectSpec) (I : Nat → Val → List Val → Heap → Heap → Prop) (nVars : Nat)
    (wp : WorldPreds) (ρ : Env) (h₀ : Heap)
    (noLeak : (Nat → Prop) → Prop := fun _ => False) : (Nat → Prop) → Heap → Prop where
  | refl : InterleavedAt own I nVars wp ρ h₀ noLeak (fun _ => False) h₀
  | ownStep {owned owned' h₁ h₂} : InterleavedAt own I nVars wp ρ h₀ noLeak owned h₁ →
      own.OwnStep wp ρ h₀ owned owned' h₁ h₂ noLeak →
      InterleavedAt own I nVars wp ρ h₀ noLeak owned' h₂
  | cbStep {owned k r_cb args_cb h₁ h₂} : InterleavedAt own I nVars wp ρ h₀ noLeak owned h₁ →
      k < nVars → I k r_cb args_cb h₁ h₂ →
      InterleavedAt own I nVars wp ρ h₀ noLeak owned h₂

/-- Existential projection of `InterleavedAt` forgetting the own-step allocation set. -/
def Interleaved (own : EffectSpec) (I : Nat → Val → List Val → Heap → Heap → Prop) (nVars : Nat)
    (wp : WorldPreds) (ρ : Env) (h₀ h : Heap)
    (noLeak : (Nat → Prop) → Prop := fun _ => False) : Prop :=
  ∃ owned, InterleavedAt own I nVars wp ρ h₀ noLeak owned h

/-- A scoped (non-escaping) callback argument: either satisfies the ordinary
parameter contract `A` (including `undefined`/`null` when `A` admits them), or
is a callable object (`.objAt fs cc oid`, `cc ≠ .absent`) at an inhabited `A`
whose safety is governed by `PolyPromiseWith`'s callback premise rather than
unconditional `Promise`. -/
def ScopedArg (A : Fam) (n : Nat) (W : WorldT n) (v : Val) : Prop :=
  A n W v ∨ ((∃ u, A n W u) ∧ Scoped 0 v ∧ ∃ fs cc oid, v = .objAt fs cc oid ∧ cc ≠ .absent)

theorem ScopedArg.mono {A B : Fam} {n : Nat} {W : WorldT n} {v : Val}
    (h : ∀ u, A n W u → B n W u) (ha : ScopedArg A n W v) : ScopedArg B n W v :=
  ha.imp (h v) (fun ⟨⟨u, hu⟩, hobj⟩ => ⟨⟨u, h u hu⟩, hobj⟩)

theorem ScopedArg.congr {A B : Fam} {n : Nat} (h : Agree A B n) {j : Nat} (hj : j < n)
    (U : WorldT j) (v : Val) : ScopedArg A j U v ↔ ScopedArg B j U v :=
  ⟨ScopedArg.mono (fun u hu => (h j hj U u).mp hu),
   ScopedArg.mono (fun u hu => (h j hj U u).mpr hu)⟩

theorem ScopedArg.adm {A : Fam} (ha : Adm A) : Adm (ScopedArg A) :=
  ⟨fun n W v h => h.imp (ha.down n W v) (fun ⟨⟨u, hu⟩, hobj⟩ => ⟨⟨u, ha.down n W u hu⟩, hobj⟩),
   fun n W W' hx v h => h.imp (ha.mono n W W' hx v) (fun ⟨⟨u, hu⟩, hobj⟩ => ⟨⟨u, ha.mono n W W' hx u hu⟩, hobj⟩)⟩

theorem ScopedArg.of_val {A : Fam} {n : Nat} {W : WorldT n} {v : Val} (h : A n W v) :
    ScopedArg A n W v := .inl h

/-- Argument-list contract for a signature `eff`: reduces identically to
`ArgsShort As` unless `eff.poly` has a `nonEscaping = true` callback, in which
case those callback argument positions require `ScopedArg` rather than
unconditional `Promise`. -/
def PolyArgsShort (eff : Effect) (As : List Fam) : ArgFam :=
  match eff.poly with
  | none => ArgsShort As
  | some pe =>
    if pe.callbacks.any (·.nonEscaping) then
      fun n W args =>
        args.length ≤ As.length ∧
        (∀ i (hi : i < args.length),
          match As[i]? with
          | none => True
          | some A =>
            if pe.callbacks.any (fun c => c.param == i && c.nonEscaping) then
              ScopedArg A n W args[i]
            else A n W args[i]) ∧
        (∀ A ∈ As.drop args.length, A n W .undef)
    else ArgsShort As

theorem PolyArgsShort.eq_none {eff : Effect} (h : eff.poly = none) (As : List Fam) :
    PolyArgsShort eff As = ArgsShort As := by
  simp [PolyArgsShort, h]

theorem PolyArgsShort.of_argsShort (eff : Effect) {As : List Fam} {n : Nat} {W : WorldT n}
    {args : List Val} (ha : ArgsShort As n W args) : PolyArgsShort eff As n W args := by
  unfold PolyArgsShort
  cases hp : eff.poly with
  | none => exact ha
  | some pe =>
    dsimp only
    split
    · refine ⟨ha.1, fun i hi => ?_, ha.2.2⟩
      have hltA : i < As.length := Nat.lt_of_lt_of_le hi ha.1
      have hgetA : As[i]? = some As[i] := List.getElem?_eq_getElem hltA
      rw [hgetA]
      dsimp only
      have hgetT : (As.take args.length)[i]? = some As[i] := by
        rw [List.getElem?_take_of_lt hi, hgetA]
      have hm : As[i] n W args[i] := ArgsT_getElem? ha.2.1 hgetT (List.getElem?_eq_getElem hi)
      split
      · exact .inl hm
      · exact hm
    · exact ha

theorem PolyArgsShort.congr (eff : Effect) {As Bs : List Fam} {n : Nat}
    (h : ArgsAgree n As Bs) {j : Nat} (hj : j < n) (U : WorldT j) (args : List Val) :
    PolyArgsShort eff As j U args ↔ PolyArgsShort eff Bs j U args := by
  have hlen : As.length = Bs.length := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have hget : ∀ (i : Nat) A B, As[i]? = some A → Bs[i]? = some B → Agree A B n := by
    clear hlen
    intro i
    induction h generalizing i with
    | nil => intro A B hA; simp at hA
    | cons h1 _ ih =>
      cases i with
      | zero => intro A B hA hB; simp at hA hB; subst hA hB; exact h1
      | succ i => intro A B hA hB; exact ih i A B hA hB
  unfold PolyArgsShort
  cases eff.poly with
  | none => exact ArgsShort_congr h hj U args
  | some pe =>
    dsimp only
    split
    · constructor <;> rintro ⟨hl, hi, hd⟩
      · refine ⟨hlen ▸ hl, fun i hit => ?_, fun B hB => ?_⟩
        · have hltB : i < Bs.length := Nat.lt_of_lt_of_le hit (hlen ▸ hl)
          have hltA : i < As.length := hlen ▸ hltB
          have hA : As[i]? = some As[i] := List.getElem?_eq_getElem hltA
          have hB : Bs[i]? = some Bs[i] := List.getElem?_eq_getElem hltB
          have hag := hget i As[i] Bs[i] hA hB
          have h1 := hi i hit
          rw [hA] at h1; rw [hB]
          dsimp only at h1 ⊢
          by_cases hsc : pe.callbacks.any (fun c => c.param == i && c.nonEscaping) = true
          · simp only [hsc, ite_true] at h1 ⊢
            exact (ScopedArg.congr hag hj U args[i]).mp h1
          · simp only [hsc] at h1 ⊢
            exact (hag j hj U args[i]).mp h1
        · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hB
          rw [List.getElem?_drop] at hk
          have hltB : args.length + k < Bs.length := (List.getElem?_eq_some_iff.mp hk).1
          have hltA : args.length + k < As.length := hlen ▸ hltB
          have hA : As[args.length + k]? = some As[args.length + k] := List.getElem?_eq_getElem hltA
          have hag := hget (args.length + k) As[args.length + k] B hA hk
          have hmemA : As[args.length + k] ∈ As.drop args.length :=
            List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_drop]; exact hA⟩
          exact (hag j hj U .undef).mp (hd _ hmemA)
      · refine ⟨hlen.symm ▸ hl, fun i hit => ?_, fun A hA => ?_⟩
        · have hltA : i < As.length := Nat.lt_of_lt_of_le hit (hlen.symm ▸ hl)
          have hltB : i < Bs.length := hlen ▸ hltA
          have hA : As[i]? = some As[i] := List.getElem?_eq_getElem hltA
          have hB : Bs[i]? = some Bs[i] := List.getElem?_eq_getElem hltB
          have hag := hget i As[i] Bs[i] hA hB
          have h1 := hi i hit
          rw [hB] at h1; rw [hA]
          dsimp only at h1 ⊢
          by_cases hsc : pe.callbacks.any (fun c => c.param == i && c.nonEscaping) = true
          · simp only [hsc, ite_true] at h1 ⊢
            exact (ScopedArg.congr hag hj U args[i]).mpr h1
          · simp only [hsc] at h1 ⊢
            exact (hag j hj U args[i]).mpr h1
        · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hA
          rw [List.getElem?_drop] at hk
          have hltA : args.length + k < As.length := (List.getElem?_eq_some_iff.mp hk).1
          have hltB : args.length + k < Bs.length := hlen ▸ hltA
          have hB : Bs[args.length + k]? = some Bs[args.length + k] := List.getElem?_eq_getElem hltB
          have hag := hget (args.length + k) A Bs[args.length + k] hk hB
          have hmemB : Bs[args.length + k] ∈ Bs.drop args.length :=
            List.mem_iff_getElem?.mpr ⟨k, by rw [List.getElem?_drop]; exact hB⟩
          exact (hag j hj U .undef).mpr (hd _ hmemB)
    · exact ArgsShort_congr h hj U args

/-- A callback-parameter signature relation: relates a callback parameter index
(or type) to its extracted contract `(Rc_cb, Acc_cb, R_cb)`. -/
abbrev CbSigMap := Nat → Fam → ArgFam → Fam → Prop

/-- Two callback-parameter signature maps agree below budget `n`. -/
def CbAgree (C₁ C₂ : CbSigMap) (n : Nat) : Prop :=
  ∀ i,
    (∀ rc₁ acc₁ res₁, C₁ i rc₁ acc₁ res₁ → ∃ rc₂ acc₂ res₂, C₂ i rc₂ acc₂ res₂ ∧ Agree rc₁ rc₂ n ∧
      (∀ m, m < n → ∀ V args, acc₁ m V args ↔ acc₂ m V args) ∧ Agree res₁ res₂ n) ∧
    (∀ rc₂ acc₂ res₂, C₂ i rc₂ acc₂ res₂ → ∃ rc₁ acc₁ res₁, C₁ i rc₁ acc₁ res₁ ∧ Agree rc₁ rc₂ n ∧
      (∀ m, m < n → ∀ V args, acc₁ m V args ↔ acc₂ m V args) ∧ Agree res₁ res₂ n)

theorem CbAgree.refl (C : CbSigMap) (n : Nat) : CbAgree C C n :=
  fun _ => ⟨fun rc acc res h => ⟨rc, acc, res, h, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩,
            fun rc acc res h => ⟨rc, acc, res, h, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩⟩

theorem CbAgree.symm {C₁ C₂ : CbSigMap} {n : Nat} (h : CbAgree C₁ C₂ n) : CbAgree C₂ C₁ n :=
  fun i => ⟨fun rc acc res h2 => let ⟨rc1, acc1, res1, h1, ha, hb, hr⟩ := (h i).2 rc acc res h2;
              ⟨rc1, acc1, res1, h1, fun m hm V u => (ha m hm V u).symm, fun m hm V args => (hb m hm V args).symm,
                fun m hm V u => (hr m hm V u).symm⟩,
            fun rc acc res h1 => let ⟨rc2, acc2, res2, h2, ha, hb, hr⟩ := (h i).1 rc acc res h1;
              ⟨rc2, acc2, res2, h2, fun m hm V u => (ha m hm V u).symm, fun m hm V args => (hb m hm V args).symm,
                fun m hm V u => (hr m hm V u).symm⟩⟩

/-- Caller-private disjointness premise for a polymorphic callable's own steps:
when `pe.ownConfined = true`, `NoPrivRef P v`; when `false`, `False` (own steps
do not promise `ClosedOutRef` for caller-private sets). -/
def PolyEffect.noLeakOf (pe : PolyEffect) (v : Val) (P : Nat → Prop) : Prop :=
  if pe.ownConfined then NoPrivRef P v else False

/-- Callback-effect contract for a polymorphic signature `e` (`e.poly = some pe`).
When `cbSig` provides no valid contract for some `c ∈ pe.callbacks`, the outer
quantifier over `cbSigs` degrades vacuously to `True`. -/
def PolyPromiseWith (Ξ : Fam) (effect : Effect) (pe : PolyEffect) (Acc : ArgFam) (Rc R : Fam)
    (cbSig : CbSigMap) (k : Nat) (W : WorldT k) (v : Val) : Prop :=
  ∀ (cbSigs : Nat → Fam × ArgFam × Fam),
    (∀ c ∈ pe.callbacks, cbSig c.param (cbSigs c.param).1 (cbSigs c.param).2.1 (cbSigs c.param).2.2) →
    ∀ (j : Nat) (hj : j < k) (U : WorldT j), WExt (trunc j (Nat.le_of_lt hj) W) U →
      WorldAdm U → ∀ (heap : Heap), HeapOk j U heap → RefsOk U v →
        ∀ r, isVal r = true → Rc j U r → RefsOk U r →
        ∀ args, CallArguments.Values args → (∀ a ∈ args, RefsOk U a) → Acc j U args →
          effect.Requires r args heap →
          ∀ (I : Nat → Val → List Val → Heap → Heap → Prop),
            (∀ c ∈ pe.callbacks, Anchored (I c.effectVar) (args.getD c.param .undef)) →
            (∀ idx B, pe.bounds[idx]? = some B →
              ∀ r_cb args_cb h h',
                Interleaved pe.own I pe.bounds.length (WorldPreds.ofWorld U) (callEnv r args) heap h (pe.noLeakOf v) →
                B.Same (WorldPreds.ofWorld U) (callEnv r args) heap h →
                I idx r_cb args_cb h h' → B.Holds (WorldPreds.ofWorld U) (callEnv r args) h h') →
            (∀ c ∈ pe.callbacks,
              let cb := args.getD c.param .undef
              cb ≠ .undef → cb ≠ .nul →
              ∀ (m : Nat) (hm : m < j) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) U) V →
                WorldAdm V → ∀ (h : Heap), HeapOk m V h → RefsOk V cb →
                  Interleaved pe.own I pe.bounds.length (WorldPreds.ofWorld U) (callEnv r args) heap h (pe.noLeakOf v) →
                  (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (WorldPreds.ofWorld U) (callEnv r args) heap h) →
                  ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m V r_cb → RefsOk V r_cb →
                  ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
                    (cbSigs c.param).2.1 m V args_cb →
                    c.PreHolds args r_cb args_cb h →
                    ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
                      SafePostExcV Ξ (cbSigs c.param).2.2
                        (fun _ _ h' _ => I c.effectVar r_cb args_cb h h')
                        (fun _ _ _ _ => True) m V h res_cb) →
            ∃ result, CallArguments.Invoke ⟨v, r, args⟩ result ∧
              SafePostExcV Ξ (effect.result R (effect.promised args))
                (fun k' V' h' u => effect.exitPostW .normal r args U heap k' V' h' u ∧
                  Interleaved pe.own I pe.bounds.length (WorldPreds.ofWorld U) (callEnv r args) heap h' (pe.noLeakOf v))
                (effect.exitPostW .exceptional r args U heap) j U heap result

/-- **The arrow equation** (the note's Call on both exits): for an ordinary
(`effect.poly = none`) signature, the native-contract condition at its
precondition, result, and per-completion exits; for an effect-polymorphic
signature (`effect.poly = some pe`), `PolyPromiseWith` quantified over anchored
callback effects meeting `pe.bounds`. -/
def PromiseWith (Ξ : Fam) (effect : Effect) (Acc : ArgFam) (Rc R : Fam) (k : Nat) (W : WorldT k)
    (v : Val) (cbSig : CbSigMap := fun _ _ _ _ => False) : Prop :=
  match effect.poly with
  | none =>
      NativeContract Ξ Acc Rc effect.Requires (fun _ args => effect.result R (effect.promised args))
        (fun r args _ U heap => effect.exitPostW .normal r args U heap)
        (fun r args _ U heap => effect.exitPostW .exceptional r args U heap) k W v
  | some pe =>
      PolyPromiseWith Ξ effect pe Acc Rc R cbSig k W v

/-- A heap effect's signature is an ordinary arrow once its postcondition is
forgotten. A promise's, precondition's, or polymorphic effect's is not. -/
theorem PromiseWith.erase {effect Acc Rc R k W v cbSig} (hp : effect.plain = true)
    (h : PromiseWith Ξ effect Acc Rc R k W v cbSig) : Promise Ξ Acc Rc R k W v := by
  have hpoly : effect.poly = none := Effect.plain_poly hp
  simp only [PromiseWith, hpoly] at h
  intro j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha
  obtain ⟨result, hi, hs⟩ := h j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha
    (Effect.requires_none (Effect.plain_requires hp) (Effect.plain_pre hp) r args heap)
  dsimp only at hs
  rw [Effect.result_plain hp] at hs
  exact ⟨result, hi, SafePostW.erase (SafePostExcV.post hs)⟩

theorem PromiseWith.down {effect Acc Rc R n W v cbSig}
    (h : PromiseWith Ξ effect Acc Rc R (n + 1) W v cbSig) :
    PromiseWith Ξ effect Acc Rc R n (trunc n (Nat.le_succ n) W) v cbSig := by
  unfold PromiseWith at h ⊢
  cases hp : effect.poly with
  | none =>
    simp only [hp] at h ⊢
    intro j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq
    exact h j (by omega) U (by rwa [trunc_trunc] at hx) hu heap hh hvr r hrv hr hrr args hv har ha hq
  | some pe =>
    simp only [hp] at h ⊢
    intro cbSigs hcb j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq I hanch hinst hcbOk
    exact h cbSigs hcb j (by omega) U (by rwa [trunc_trunc] at hx) hu heap hh hvr r hrv hr hrr args hv har ha hq I hanch hinst hcbOk

theorem PromiseWith.mono {effect Acc Rc R n W W' v cbSig} (hx : WExt W W')
    (h : PromiseWith Ξ effect Acc Rc R n W v cbSig) : PromiseWith Ξ effect Acc Rc R n W' v cbSig := by
  unfold PromiseWith at h ⊢
  cases hp : effect.poly with
  | none =>
    simp only [hp] at h ⊢
    intro j hj U hy hu heap hh hvr r hrv hr hrr args hv har ha hq
    exact h j hj U (WExt_trans (WExt_trunc (Nat.le_of_lt hj) hx) hy) hu heap hh hvr r hrv hr hrr args hv har ha hq
  | some pe =>
    simp only [hp] at h ⊢
    intro cbSigs hcb j hj U hy hu heap hh hvr r hrv hr hrr args hv har ha hq I hanch hinst hcbOk
    exact h cbSigs hcb j hj U (WExt_trans (WExt_trunc (Nat.le_of_lt hj) hx) hy) hu heap hh hvr r hrv hr hrr args hv har ha hq I hanch hinst hcbOk

/-- **Effect coverage** (the note's rule of consequence on both exits): the
source's specification entails the target's at every call and completion
(`Exits.Entails`), what the result meets implies the target's at every result
operand, the target's precondition implies the source's, and their polymorphic
effect annotations match (preventing a quantified function from escaping into
an unquantified arrow). -/
def Effect.Covers (source target : Effect) : Prop :=
  (∀ c r args s s' v, RootsOk s.W (callEnv r args) → source.exitPost c r args s s' v →
    target.exitPost c r args s s' v) ∧
  (∀ R args k W u, source.result R (source.promised args) k W u → target.result R (target.promised args) k W u) ∧
  (∀ r args heap, target.Requires r args heap → source.Requires r args heap) ∧
  source.poly = target.poly

/-- A precondition implying another's: none, or a predicate at most the
other's. -/
def requiresCovers : Option ElemPred → Option ElemPred → Bool
  | none, _ => true
  | some a, some b => b.le a
  | some _, none => false

/-- A precondition on the call's values implying another's: each fact of the
other's is one of this one's. -/
def preCovers (a b : List HeapKnowledge.IndexFact) : Bool := a.all b.contains

theorem requiresCovers_sound {a b : Effect} (h : requiresCovers a.requires b.requires = true)
    (hp : preCovers a.pre b.pre = true) {r args heap}
    (hb : b.Requires r args heap) : a.Requires r args heap := by
  refine ⟨fun R hR => ?_, fun F hF => hb.2 F (List.contains_iff_mem.mp (List.all_eq_true.mp hp F hF))⟩
  rw [hR] at h
  cases hq : b.requires with
  | none => rw [hq] at h; cases h
  | some R' => rw [hq] at h; exact (hb.1 R' hq).mono h

/-! ## Coverage of schemas -/

/-- **Frame inclusion** (the note's effect order on frames): every entry of
`Φ` lies in one of `Ψ`'s (`Footprint.le`, under intrinsic region categories),
or `Ψ`'s class entries let every location change (`⊤` within `Ψ`). -/
def frameIncluded (Φ Ψ : Footprints.Footprint) : Bool :=
  Footprints.Footprint.le Footprints.intrinsicClasses Φ Ψ ||
    Footprints.Footprint.le Footprints.intrinsicClasses Parity.topEffect Ψ

/-- **An included frame's actions are actions of the including one**, at a
state whose intrinsic category bounds hold. -/
theorem frameIncluded_sound {Φ Ψ : Footprints.Footprint} (h : frameIncluded Φ Ψ = true) {η : Env}
    {s s' : TolerantFrames.IndexedHeap} (hc : Footprints.ClassOk Footprints.intrinsicClasses η s.h)
    (ha : Parity.EffectAction Φ η s s') : Parity.EffectAction Ψ η s s' := by
  have mono : ∀ {Φ' : Footprints.Footprint}, Footprints.Footprint.le Footprints.intrinsicClasses Φ' Ψ = true →
      Parity.EffectAction Φ' η s s' → Parity.EffectAction Ψ η s s' :=
    fun hle ha' => ⟨ha'.1, Footprints.Post.mono hle hc ha'.2⟩
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact mono h ha
  · exact mono h (Parity.EffectAction.top ha.1)

/-- **One postcondition implies another** (sufficient): the same
postcondition, or the receiver's elements where the result holds a value at
a predicate at most the other's (`ElemPred.le`). -/
def postImplies : Parity.FormulaSchema → Parity.FormulaSchema → Bool
  | .operation (.elementsWhen x v y R), .operation (.elementsWhen x' v' y' R') =>
    x == x' && v == v' && y == y' && R.le R'
  | F, G => F == G

/-- **An implied postcondition holds where the implying one does**
(proved), at every instantiation and two-state interpretation. -/
theorem postImplies_sound {F G : Parity.FormulaSchema} (h : postImplies F G = true)
    {ι : CallInstantiation} {arena : Parity.AssertionArena} {st : Parity.TwoState}
    (hF : Parity.Holds arena st (instantiateFormula ι F)) :
    Parity.Holds arena st (instantiateFormula ι G) := by
  unfold postImplies at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hle⟩ := h
    exact fun hv => (hF hv).mono hle
  · simp only [beq_iff_eq] at h
    subst h; exact hF

/-- **One exit schema covers another**: its frame is included in the
other's (`frameIncluded`) and each postcondition of the other is implied by
one of its own (`postImplies`). -/
def ExitSchema.covers (a b : ExitSchema) : Bool :=
  frameIncluded a.frame b.frame && b.ensures.all fun G => a.ensures.any (postImplies · G)

/-- **One specification covers another** (the note's rule of consequence on
both exits, sufficient): both state canonical transports, and each exit
covers the other's (`ExitSchema.covers`). -/
def Exits.covers (x y : Exits ExitSchema) : Bool :=
  x.canonicalTransports && y.canonicalTransports && x.normal.covers y.normal &&
    x.exceptional.covers y.exceptional

/-- **Coverage is entailment** (proved): a specification covering another
entails it at every call and completion (`Exits.Entails`). -/
theorem Exits.covers_entails {x y : Exits ExitSchema} (h : x.covers y = true) : x.Entails y := by
  simp only [Exits.covers, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hxc, hyc⟩, hn⟩, he⟩ := h
  intro c r args s s' v hr hx
  have hc : (x.get c).covers (y.get c) = true := by cases c <;> assumption
  simp only [ExitSchema.covers, Bool.and_eq_true] at hc
  have hN : max (args.length + 1) x.slots ≤ max (args.length + 1) (max x.slots y.slots) := by omega
  have hN' : max (args.length + 1) y.slots ≤ max (args.length + 1) (max x.slots y.slots) := by omega
  have hxN := (instantiate_completion hxc (c := c) (r := r) (v := v) (m := s.h.length) (s := s) (s' := s') hN).mpr hx
  refine (instantiate_completion hyc (c := c) (r := r) (v := v) (m := s.h.length) (s := s) (s' := s') hN').mp ?_
  obtain ⟨hfr, hens⟩ := hxN
  refine ⟨frameIncluded_sound hc.1 (Footprints.intrinsicClasses_ok s.ok hr) hfr, fun F hF => ?_⟩
  obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hF
  obtain ⟨F, hF', himp⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc.2 G hG)
  exact postImplies_sound himp (hens _ (List.mem_map_of_mem hF'))

/-- Whether `a`'s closed specification (or its normal frame lifted with default
`keep`) covers `b`'s optional closed specification. -/
def Effect.specCovers (a b : Effect) : Bool :=
  match b.spec with
  | none => true
  | some sp₂ => a.specWf && sp₂.wf && a.effectiveSpec.covers sp₂

theorem Effect.specCovers_sound_heapOnly {a b : Effect} (h : a.specCovers b = true)
    {r : Tm} {args : List Tm} {s s' : TolerantFrames.IndexedHeap} {v : Tm}
    (hr : RootsOk s.W (callEnv r args)) (ha : a.exitPostHeapOnly .normal r args s s' v) :
    b.specHolds (WorldPreds.ofWorld s.W) r args s.h s'.h := by
  intro sp₂ hsp₂
  simp only [Effect.specCovers, hsp₂, Bool.and_eq_true] at h
  obtain ⟨⟨hwfa, hwfb⟩, hcov⟩ := h
  cases hspa : a.spec with
  | some sp₁ =>
    simp only [Effect.specWf, Effect.effectiveSpec, hspa] at hwfa hcov
    exact EffectSpec.covers_sound s.ok hr (WorldPreds.fieldOk_ofWorld s.W) hwfa hwfb hcov (ha.2 rfl sp₁ hspa)
  | none =>
    simp only [Effect.effectiveSpec, hspa] at hcov
    have hwf1 : (EffectSpec.ofFootprint a.exits.normal.frame).wf = true := by
      simp [EffectSpec.ofFootprint, EffectSpec.wf, EffectRegion.wf]
    have hholds : (EffectSpec.ofFootprint a.exits.normal.frame).Holds (WorldPreds.ofWorld s.W) (callEnv r args) s.h s'.h :=
      (EffectSpec.holds_base_keep_iff a.exits.normal.frame (WorldPreds.ofWorld s.W) (callEnv r args) s.h s'.h).mpr
        (Exits.exitPost_frame ha.1)
    exact EffectSpec.covers_sound s.ok hr (WorldPreds.fieldOk_ofWorld s.W) hwf1 hwfb hcov hholds

theorem Effect.specCovers_sound {a b : Effect} (h : a.specCovers b = true)
    {r : Tm} {args : List Tm} {s s' : TolerantFrames.IndexedHeap} {v : Tm}
    (hr : RootsOk s.W (callEnv r args)) (ha : a.exitPost .normal r args s s' v) :
    b.specHolds (WorldPreds.ofWorld s.W) r args s.h s'.h :=
  Effect.specCovers_sound_heapOnly h hr ⟨ha.1, ha.2.1⟩

/-- Whether one signature covers another: its schema covers the other's
(`Exits.covers`), its closed `EffectSpec` covers the other's (`Effect.specCovers`),
the same promise, a weaker precondition, matching `poly`, and `preservesClosedPublic`
entailment. -/
def Effect.covers (a b : Effect) : Bool :=
  a.schema.covers b.schema && a.specCovers b && a.promise == b.promise &&
    requiresCovers a.requires b.requires && preCovers a.pre b.pre && a.poly == b.poly &&
    (!b.preservesClosedPublic || a.preservesClosedPublic) &&
    (!b.publicResult || a.publicResult)

theorem Effect.covers_sound {a b : Effect} (h : a.covers b = true) : a.Covers b := by
  simp only [Effect.covers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hx, hsp⟩, hp⟩, hrq⟩, hpre⟩, hpoly⟩, hpcp⟩, hpr⟩ := h
  simp only [beq_iff_eq] at hp hpoly
  refine ⟨fun c r args s s' v hr ha => ⟨Exits.covers_entails hx c r args s s' v hr ha.1, fun hc => ?_, fun hc hb => ?_, fun hc hb => ?_⟩,
    fun R args k W u hu => by simpa [Effect.result, Effect.promised, hp] using hu,
    fun r args heap hq => requiresCovers_sound hrq hpre hq, hpoly⟩
  · subst hc
    exact Effect.specCovers_sound hsp hr ha
  · subst hc
    rcases hpcp with hbf | hat
    · rw [hbf] at hb; cases hb
    · exact ha.2.2.1 rfl hat
  · subst hc
    rcases hpr with hbf | hat
    · rw [hbf] at hb; cases hb
    · exact ha.2.2.2 rfl hat

/-- Whether binding `n` actuals of a signature keeps what it guarantees and
the bound signature covers `b`. -/
def Effect.bindCovers (n : Nat) (a b : Effect) : Bool := a.keeps n && (a.drop n).covers b

theorem Effect.bindCovers_keeps {n : Nat} {a b : Effect} (h : a.bindCovers n b = true) : a.keeps n = true := by
  simp only [Effect.bindCovers, Bool.and_eq_true] at h; exact h.1

theorem Effect.bindCovers_covers {n : Nat} {a b : Effect} (h : a.bindCovers n b = true) :
    (a.drop n).covers b = true := by
  simp only [Effect.bindCovers, Bool.and_eq_true] at h; exact h.2

theorem Effect.Covers.refl (e : Effect) : e.Covers e :=
  ⟨fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ h => h, rfl⟩

/-- Two executions' results combine as the results of their operands do. -/
theorem Effect.cross_result (e : Effect) {B C D : Fam} {a : Tm} {n}
    (h : CrossCompatUpTo n B C D) : CrossCompatUpTo n (e.result B a) (e.result C a) (e.result D a) := by
  intro j hj W W' heap hok hok' u hb hc
  unfold Effect.result at hb hc ⊢
  match hp : e.promise with
  | none => rw [hp] at hb hc; exact h j hj W W' heap hok hok' u hb hc
  | some (.guards _) =>
    rw [hp] at hb hc
    rcases hb with ⟨rfl, hb⟩ | rfl
    · rcases hc with ⟨-, hc⟩ | hc
      · exact .inl ⟨rfl, h j hj W W' heap hok hok' a hb hc⟩
      · cases hc
    · exact .inr rfl
  | some (.asserts _) =>
    rw [hp] at hb hc
    exact ⟨hb.1, h j hj W W' heap hok hok' a hb.2 hc.2⟩

/-- Contravariant weakening of callback contracts: for each callback
parameter `i`, any target contract `(rc₂, acc₂, res₂)` is covered by some source
contract `(rc₁, acc₁, res₁)` with `rc₁ ⊆ rc₂`, `acc₁ ⊆ acc₂`, and `res₂ ⊆ res₁`
below `k`. -/
def CbSub (C₁ C₂ : CbSigMap) (k : Nat) : Prop :=
  ∀ i rc₂ acc₂ res₂, C₂ i rc₂ acc₂ res₂ →
    ∃ rc₁ acc₁ res₁, C₁ i rc₁ acc₁ res₁ ∧
      (∀ m, m < k → ∀ V r, rc₁ m V r → rc₂ m V r) ∧
      (∀ m, m < k → ∀ V args, acc₁ m V args → acc₂ m V args) ∧
      (∀ m, m < k → ∀ V u, res₂ m V u → res₁ m V u)

theorem CbSub.refl (C : CbSigMap) (k : Nat) : CbSub C C k :=
  fun _ rc acc res h => ⟨rc, acc, res, h, fun _ _ _ _ hr => hr, fun _ _ _ _ ha => ha, fun _ _ _ _ hu => hu⟩

theorem CbSub.of_agree {C₁ C₂ : CbSigMap} {k : Nat} (h : CbAgree C₁ C₂ k) : CbSub C₁ C₂ k :=
  fun i rc₂ acc₂ res₂ h2 =>
    let ⟨rc₁, acc₁, res₁, h1, hr, ha, hres⟩ := (h i).2 rc₂ acc₂ res₂ h2
    ⟨rc₁, acc₁, res₁, h1, fun m hm V r => (hr m hm V r).mp,
      fun m hm V args => (ha m hm V args).mp, fun m hm V u => (hres m hm V u).mpr⟩

theorem PromiseWith.weakenWith' {Ξ Ξ' : Fam} {effect effect' Acc Acc' Rc Rc' R T k W v}
    {cbSig cbSig' : CbSigMap}
    (he : effect.Covers effect')
    (hexc : ∀ j, j < k → ∀ U u, Ξ j U u → Ξ' j U u)
    (hrecv : ∀ j, j < k → ∀ U r, Rc' j U r → Rc j U r)
    (hacc : ∀ j, j < k → ∀ U args, Acc' j U args → Acc j U args)
    (hres : ∀ j, j < k → ∀ U u, R j U u → T j U u)
    (hcb : ∀ pe, effect.poly = some pe → ∀ c ∈ pe.callbacks,
      ∀ rc₂ acc₂ res₂, cbSig' c.param rc₂ acc₂ res₂ → ∃ rc₁ acc₁ res₁, cbSig c.param rc₁ acc₁ res₁ ∧
        (∀ m, m < k → ∀ V r, rc₁ m V r → rc₂ m V r) ∧
        (∀ m, m < k → ∀ V args, acc₁ m V args → acc₂ m V args) ∧
        (∀ m, m < k → ∀ V u, res₂ m V u → res₁ m V u))
    (h : PromiseWith Ξ effect Acc Rc R k W v cbSig)
    (hexcBack : ∀ pe, effect.poly = some pe → ∀ j, j < k → ∀ U u, Ξ' j U u → Ξ j U u := by
      intro _ _ _ _ _ _ hx; exact hx) :
    PromiseWith Ξ' effect' Acc' Rc' T k W v cbSig' := by
  unfold PromiseWith at h ⊢
  cases hp : effect.poly with
  | none =>
    have hp' : effect'.poly = none := he.2.2.2.symm.trans hp
    simp only [hp] at h; simp only [hp']
    intro j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq
    obtain ⟨result, hi, hs⟩ :=
      h j hj U hx hu heap hh hvr r hrv (hrecv j hj U r hr) hrr args hv har (hacc j hj U args ha) (he.2.2.1 r args heap hq)
    exact ⟨result, hi, SafePostExcV.consequence_below' (fun m hm => hexc m (by omega))
      (fun m hm U' u hu => he.2.1 T args m U' u
        (Effect.result_mono effect (hres m (by omega) U') (hres m (by omega) U') hu))
      (fun _ _ _ _ _ hp h1 h2 h3 h4 h5 h6 => he.1 .normal r args _ _ _ (callEnv_rootsOk hrr har) (hp h1 h2 h3 h4 h5 h6))
      (fun _ _ _ _ _ hp h1 h2 h3 h4 h5 h6 => he.1 .exceptional r args _ _ _ (callEnv_rootsOk hrr har) (hp h1 h2 h3 h4 h5 h6)) hs⟩
  | some pe =>
    have hp' : effect'.poly = some pe := he.2.2.2.symm.trans hp
    simp only [hp] at h; simp only [hp']
    intro cbSigs' hcb' j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq I hanch hinst hcbOk
    classical
    have hpick : ∀ i, ∃ p : Fam × ArgFam × Fam,
        ((∃ c ∈ pe.callbacks, c.param = i) → cbSig' i (cbSigs' i).1 (cbSigs' i).2.1 (cbSigs' i).2.2 →
          cbSig i p.1 p.2.1 p.2.2 ∧
          (∀ m, m < k → ∀ V r, p.1 m V r → (cbSigs' i).1 m V r) ∧
          (∀ m, m < k → ∀ V args, p.2.1 m V args → (cbSigs' i).2.1 m V args) ∧
          (∀ m, m < k → ∀ V u, (cbSigs' i).2.2 m V u → p.2.2 m V u)) := fun i => by
      by_cases hci : (∃ c ∈ pe.callbacks, c.param = i) ∧ cbSig' i (cbSigs' i).1 (cbSigs' i).2.1 (cbSigs' i).2.2
      · obtain ⟨⟨c, hc, rfl⟩, hci'⟩ := hci
        obtain ⟨rc₁, acc₁, res₁, h1, hr1, ha1, hres1⟩ := hcb pe hp c hc _ _ _ hci'
        exact ⟨(rc₁, acc₁, res₁), fun _ _ => ⟨h1, hr1, ha1, hres1⟩⟩
      · exact ⟨cbSigs' i, fun h1 h2 => absurd ⟨h1, h2⟩ hci⟩
    let cbSigs : Nat → Fam × ArgFam × Fam := fun i => Classical.choose (hpick i)
    have hcbSigs : ∀ c ∈ pe.callbacks, cbSig c.param (cbSigs c.param).1 (cbSigs c.param).2.1 (cbSigs c.param).2.2 :=
      fun c hc => (Classical.choose_spec (hpick c.param) ⟨c, hc, rfl⟩ (hcb' c hc)).1
    have hcbOk₁ : ∀ c ∈ pe.callbacks,
        let cb := args.getD c.param .undef
        cb ≠ .undef → cb ≠ .nul →
        ∀ (m : Nat) (hm : m < j) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) U) V →
          WorldAdm V → ∀ (h : Heap), HeapOk m V h → RefsOk V cb →
            Interleaved pe.own I pe.bounds.length (WorldPreds.ofWorld U) (callEnv r args) heap h (pe.noLeakOf v) →
            (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (WorldPreds.ofWorld U) (callEnv r args) heap h) →
            ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m V r_cb → RefsOk V r_cb →
            ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
              (cbSigs c.param).2.1 m V args_cb →
              c.PreHolds args r_cb args_cb h →
              ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
                SafePostExcV Ξ (cbSigs c.param).2.2
                  (fun _ _ h' _ => I c.effectVar r_cb args_cb h h') (fun _ _ _ _ => True) m V h res_cb := by
      intro c hc cb hnu hnn m hm V hV hVadm h hokV hcbRef hint hsame r_cb hrcv hr_cb hrr_cb args_cb hacv haar_cb ha_cb hpre
      have hspec := Classical.choose_spec (hpick c.param) ⟨c, hc, rfl⟩ (hcb' c hc)
      obtain ⟨res_cb, hinv_cb, hsafe_cb⟩ := hcbOk c hc hnu hnn m hm V hV hVadm h hokV hcbRef hint hsame
        r_cb hrcv (hspec.2.1 m (by omega) V r_cb hr_cb) hrr_cb
        args_cb hacv haar_cb (hspec.2.2.1 m (by omega) V args_cb ha_cb) hpre
      exact ⟨res_cb, hinv_cb, SafePostExcV.consequence_below'
        (fun m' hm' U' u => hexcBack pe hp m' (by omega) U' u)
        (fun m' hm' U' u => hspec.2.2.2 m' (by omega) U' u)
        (fun _ _ _ _ _ hp => hp) (fun _ _ _ _ _ hp => hp) hsafe_cb⟩
    obtain ⟨result, hi, hs⟩ :=
      h cbSigs hcbSigs j hj U hx hu heap hh hvr r hrv (hrecv j hj U r hr) hrr
        args hv har (hacc j hj U args ha) (he.2.2.1 r args heap hq) I hanch hinst hcbOk₁
    exact ⟨result, hi, SafePostExcV.consequence_below' (fun m hm => hexc m (by omega))
      (fun m hm U' u hu => he.2.1 T args m U' u
        (Effect.result_mono effect (hres m (by omega) U') (hres m (by omega) U') hu))
      (fun _ _ _ _ _ hp => ⟨fun h1 h2 h3 h4 h5 h6 =>
        he.1 .normal r args _ _ _ (callEnv_rootsOk hrr har) (hp.1 h1 h2 h3 h4 h5 h6), hp.2⟩)
      (fun _ _ _ _ _ hp h1 h2 h3 h4 h5 h6 => he.1 .exceptional r args _ _ _ (callEnv_rootsOk hrr har) (hp h1 h2 h3 h4 h5 h6)) hs⟩

theorem PromiseWith.weaken' {Ξ Ξ' : Fam} {effect effect' Acc Acc' Rc Rc' R T k W v} {cbSig : CbSigMap}
    (he : effect.Covers effect')
    (hexc : ∀ j, j < k → ∀ U u, Ξ j U u → Ξ' j U u)
    (hrecv : ∀ j, j < k → ∀ U r, Rc' j U r → Rc j U r)
    (hacc : ∀ j, j < k → ∀ U args, Acc' j U args → Acc j U args)
    (hres : ∀ j, j < k → ∀ U u, R j U u → T j U u)
    (h : PromiseWith Ξ effect Acc Rc R k W v cbSig)
    (hexcBack : ∀ pe, effect.poly = some pe → ∀ j, j < k → ∀ U u, Ξ' j U u → Ξ j U u := by
      intro _ _ _ _ _ _ hx; exact hx) :
    PromiseWith Ξ' effect' Acc' Rc' T k W v cbSig :=
  h.weakenWith' he hexc hrecv hacc hres (fun _ _ c _ => CbSub.refl _ _ c.param) hexcBack

theorem PromiseWith.weaken {Ξ : Fam} {effect effect' Acc Acc' Rc Rc' R T k W v} {cbSig : CbSigMap}
    (he : effect.Covers effect')
    (hrecv : ∀ j, j < k → ∀ U r, Rc' j U r → Rc j U r)
    (hacc : ∀ j, j < k → ∀ U args, Acc' j U args → Acc j U args)
    (hres : ∀ j, j < k → ∀ U u, R j U u → T j U u)
    (h : PromiseWith Ξ effect Acc Rc R k W v cbSig) : PromiseWith Ξ effect' Acc' Rc' T k W v cbSig :=
  h.weaken' he (fun _ _ _ _ h => h) hrecv hacc hres (fun _ _ _ _ _ _ h => h)

/-- Receiver restriction may depend on the calling world, without changing effects. -/
theorem PromiseWith.weaken_recv {effect : Effect} {Acc : ArgFam} {Rc Rc' R : Fam}
    {k W v} {cbSig : CbSigMap}
    (hrecv : ∀ j (hj : j < k) (U : WorldT j), WExt (trunc j (Nat.le_of_lt hj) W) U →
      ∀ r, Rc' j U r → Rc j U r)
    (h : PromiseWith Ξ effect Acc Rc R k W v cbSig) : PromiseWith Ξ effect Acc Rc' R k W v cbSig := by
  unfold PromiseWith at h ⊢
  cases hp : effect.poly with
  | none =>
    simp only [hp] at h ⊢
    intro j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq
    exact h j hj U hx hu heap hh hvr r hrv (hrecv j hj U hx r hr) hrr args hv har ha hq
  | some pe =>
    simp only [hp] at h ⊢
    intro cbSigs hcb j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq I hanch hinst hcbOk
    exact h cbSigs hcb j hj U hx hu heap hh hvr r hrv (hrecv j hj U hx r hr) hrr args hv har ha hq I hanch hinst hcbOk

theorem PromiseWith.congrWith {Ξ Ξ' : Fam} {effect Acc Acc' Rc Rc' R T n W v}
    {cbSig cbSig' : CbSigMap}
    (hexc : Agree Ξ Ξ' n)
    (hrecv : Agree Rc Rc' n)
    (hacc : ∀ j, j < n → ∀ U args, Acc j U args ↔ Acc' j U args)
    (hres : Agree R T n)
    (hcb : CbAgree cbSig cbSig' n) :
    PromiseWith Ξ effect Acc Rc R n W v cbSig ↔ PromiseWith Ξ' effect Acc' Rc' T n W v cbSig' := by
  constructor <;> intro h
  · exact h.weakenWith' (Effect.Covers.refl _)
      (fun j hj U u => (hexc j hj U u).mp)
      (fun j hj U r => (hrecv j hj U r).mpr)
      (fun j hj U args => (hacc j hj U args).mpr)
      (fun j hj U u => (hres j hj U u).mp)
      (fun _ _ c _ => CbSub.of_agree hcb c.param)
      (fun _ _ j hj U u => (hexc j hj U u).mpr)
  · exact h.weakenWith' (Effect.Covers.refl _)
      (fun j hj U u => (hexc j hj U u).mpr)
      (fun j hj U r => (hrecv j hj U r).mp)
      (fun j hj U args => (hacc j hj U args).mp)
      (fun j hj U u => (hres j hj U u).mpr)
      (fun _ _ c _ => CbSub.of_agree hcb.symm c.param)
      (fun _ _ j hj U u => (hexc j hj U u).mp)

theorem PromiseWith.congr {Ξ Ξ' : Fam} {effect Acc Acc' Rc Rc' R T n W v} {cbSig : CbSigMap}
    (hexc : Agree Ξ Ξ' n)
    (hrecv : Agree Rc Rc' n)
    (hacc : ∀ j, j < n → ∀ U args, Acc j U args ↔ Acc' j U args)
    (hres : Agree R T n) :
    PromiseWith Ξ effect Acc Rc R n W v cbSig ↔ PromiseWith Ξ' effect Acc' Rc' T n W v cbSig :=
  PromiseWith.congrWith hexc hrecv hacc hres (CbAgree.refl _ _)

/-! ### Construct signatures -/

/-- The promise of one construct signature, independent of argument-list
syntax: the construction condition at the signature's precondition, result
and specification per completion (`Exits.exitPostW`), the receiver
`undefined`. -/
def ConstructPromise (Ξ : Fam) (effect : Effect) (P : ArgFam) (R : Fam) (k : Nat) (W : WorldT k)
    (v : Val) : Prop :=
  NativeConstruct Ξ P (effect.Requires .undef) (fun args => effect.result R (effect.promised args))
    (fun r args _ U heap => effect.exitPostW .normal r args U heap)
    (fun r args _ U heap => effect.exitPostW .exceptional r args U heap) k W v

theorem ConstructPromise.down {effect P R n W v}
    (h : ConstructPromise Ξ effect P R (n + 1) W v) :
    ConstructPromise Ξ effect P R n (trunc n (Nat.le_succ n) W) v := by
  intro j hj U hx hu heap hh hvr args hv har ha hq
  exact h j (by omega) U (by rwa [trunc_trunc] at hx) hu heap hh hvr args hv har ha hq

theorem ConstructPromise.mono {effect P R n W W' v} (hx : WExt W W')
    (h : ConstructPromise Ξ effect P R n W v) : ConstructPromise Ξ effect P R n W' v := by
  intro j hj U hy hu heap hh hvr args hv har ha hq
  exact h j hj U (WExt_trans (WExt_trunc (Nat.le_of_lt hj) hx) hy) hu heap hh hvr args hv har ha hq

theorem ConstructPromise.weaken' {Ξ Ξ' : Fam} {effect effect' P P' R T k W v}
    (he : effect.Covers effect')
    (hexc : ∀ j, j < k → ∀ U u, Ξ j U u → Ξ' j U u)
    (hacc : ∀ j, j < k → ∀ U args, P' j U args → P j U args)
    (hres : ∀ j, j < k → ∀ U u, R j U u → T j U u)
    (h : ConstructPromise Ξ effect P R k W v) : ConstructPromise Ξ' effect' P' T k W v := by
  intro j hj U hx hu heap hh hvr args hv har ha hq
  obtain ⟨result, hc, hs⟩ := h j hj U hx hu heap hh hvr args hv har (hacc j hj U args ha) (he.2.2.1 .undef args heap hq)
  exact ⟨result, hc, SafePostExcV.consequence_below' (fun m hm => hexc m (by omega))
    (fun m hm U' u hu => he.2.1 T args m U' u
      (Effect.result_mono effect (hres m (by omega) U') (hres m (by omega) U') hu))
    (fun _ _ _ _ _ hp h1 h2 h3 h4 h5 h6 => he.1 .normal .undef args _ _ _ (callEnv_rootsOk (by simp [RefsOk, refs]) har) (hp h1 h2 h3 h4 h5 h6))
    (fun _ _ _ _ _ hp h1 h2 h3 h4 h5 h6 => he.1 .exceptional .undef args _ _ _ (callEnv_rootsOk (by simp [RefsOk, refs]) har) (hp h1 h2 h3 h4 h5 h6)) hs⟩

theorem ConstructPromise.congr {Ξ Ξ' : Fam} {effect P P' R T n W v}
    (hexc : Agree Ξ Ξ' n)
    (hacc : ∀ j, j < n → ∀ U args, P j U args ↔ P' j U args)
    (hres : Agree R T n) :
    ConstructPromise Ξ effect P R n W v ↔ ConstructPromise Ξ' effect P' T n W v := by
  constructor <;> intro h
  · exact h.weaken' (Effect.Covers.refl _)
      (fun j hj U u => (hexc j hj U u).mp)
      (fun j hj U args => (hacc j hj U args).mpr)
      (fun j hj U u => (hres j hj U u).mp)
  · exact h.weaken' (Effect.Covers.refl _)
      (fun j hj U u => (hexc j hj U u).mpr)
      (fun j hj U args => (hacc j hj U args).mp)
      (fun j hj U u => (hres j hj U u).mpr)

/-- A plain signature's promise gives a safe construction once its
postcondition is forgotten. -/
theorem ConstructPromise.erase {effect P R k W v} (hp : effect.plain = true)
    (h : ConstructPromise Ξ effect P R k W v) :
    ∀ (j : Nat) (hj : j < k) (U : WorldT j),
      WExt (trunc j (Nat.le_of_lt hj) W) U → WorldAdm U → ∀ (heap : Heap), HeapOk j U heap →
        RefsOk U v → ∀ args, CallArguments.Values args → (∀ a ∈ args, RefsOk U a) → P j U args →
          ∃ result, ConstructsTo v args result ∧ Safe Ξ R j U heap result := by
  intro j hj U hx hu heap hh hvr args hv har ha
  obtain ⟨result, hc, hs⟩ := h j hj U hx hu heap hh hvr args hv har ha
    (Effect.requires_none (Effect.plain_requires hp) (Effect.plain_pre hp) .undef args heap)
  dsimp only at hs
  rw [Effect.result_plain hp] at hs
  exact ⟨result, hc, SafePostW.erase (SafePostExcV.post hs)⟩

/-- **Construct signatures.** Values meeting every signature `(parameters,
result)` under `new`, each with its effect (`ConstructPromise`). The code is
construct-only, so a plain call cannot run it, and no code without
`[[Construct]]` is one. As for call signatures, the promise is about the term
after the step, which is what lets the signature's variance be used only
below the current level. -/
def ctorsT (Ξ : Fam) (L : List (MethodArrow Fam)) : Fam := fun k W v =>
  Constructible v ∧ ∀ p ∈ L, ConstructPromise Ξ p.effect (ArgsT p.arguments) p.result k W v

theorem ctorsT_adm (L : List (MethodArrow Fam)) : Adm (ctorsT Ξ L) :=
  ⟨fun _ _ _ h => ⟨h.1, fun p hp => (h.2 p hp).down⟩,
   fun _ _ _ hx _ h => ⟨h.1, fun p hp => (h.2 p hp).mono hx⟩⟩

/-- A variadic construct signature: its fixed parameters, then, as one
argument pack, the rest. -/
abbrev CtorRestSignature := Contract Unit (List Fam × ArgFam) Fam

/-- **Variadic construct signatures** `(parameters, rest, result)`: as
`ctorsT`, for the lists `CtorRest` admits. -/
def ctorRestsT (Ξ : Fam) (S : List CtorRestSignature) : Fam := fun k W v =>
  Constructible v ∧ ∀ s ∈ S,
    ConstructPromise Ξ s.effect (CtorRest s.arguments.1 s.arguments.2) s.result k W v

theorem ctorRestsT_adm (S : List CtorRestSignature) : Adm (ctorRestsT Ξ S) :=
  ⟨fun _ _ _ h => ⟨h.1, fun p hp => (h.2 p hp).down⟩,
   fun _ _ _ hx _ h => ⟨h.1, fun p hp => (h.2 p hp).mono hx⟩⟩

theorem ctorRestsT_append (S T : List CtorRestSignature) (k : Nat) (W : WorldT k) (v : Val) :
    ctorRestsT Ξ (S ++ T) k W v ↔ ctorRestsT Ξ S k W v ∧ ctorRestsT Ξ T k W v := by
  simp only [ctorRestsT, List.mem_append, or_imp, forall_and]
  constructor
  · rintro ⟨hc, hl, hm⟩; exact ⟨⟨hc, hl⟩, hc, hm⟩
  · rintro ⟨⟨hc, hl⟩, -, hm⟩; exact ⟨hc, hl, hm⟩

theorem ctorsT_select {L n W v p} (hf : ctorsT Ξ L n W v) (hp : p ∈ L) : ctorsT Ξ [p] n W v :=
  ⟨hf.1, fun q hq => by cases List.mem_singleton.mp hq; exact hf.2 p hp⟩

theorem ctorsT_append (L M : List (MethodArrow Fam)) (k : Nat) (W : WorldT k) (v : Val) :
    ctorsT Ξ (L ++ M) k W v ↔ ctorsT Ξ L k W v ∧ ctorsT Ξ M k W v := by
  simp only [ctorsT, List.mem_append, or_imp, forall_and]
  constructor
  · rintro ⟨hc, hl, hm⟩; exact ⟨⟨hc, hl⟩, hc, hm⟩
  · rintro ⟨⟨hc, hl⟩, -, hm⟩; exact ⟨hc, hl, hm⟩

theorem ctorsT_congr {Ξ Ξ' : Fam} {α : Type} (l : List α) (f g : α → MethodArrow Fam) {n : Nat}
    (hΞ : Agree Ξ Ξ' n)
    (h : ∀ x ∈ l, (f x).effect = (g x).effect ∧ ArgsAgree n (f x).arguments (g x).arguments ∧
      Agree (f x).result (g x).result n)
    (W : WorldT n) (v : Val) : ctorsT Ξ (l.map f) n W v ↔ ctorsT Ξ' (l.map g) n W v := by
  unfold ctorsT
  refine and_congr Iff.rfl ⟨fun hs p hp => ?_, fun hs p hp => ?_⟩ <;>
    obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hp
  · have hp := hs (f x) (List.mem_map_of_mem hm)
    rw [(h x hm).1] at hp
    exact (ConstructPromise.congr hΞ (fun j hj U args => ArgsT_congr (h x hm).2.1 hj U args)
      (h x hm).2.2).mp hp
  · have hp := hs (g x) (List.mem_map_of_mem hm)
    rw [← (h x hm).1] at hp
    exact (ConstructPromise.congr hΞ (fun j hj U args => ArgsT_congr (h x hm).2.1 hj U args)
      (h x hm).2.2).mpr hp

theorem ctorRestsT_congr {Ξ Ξ' : Fam} {α : Type} (l : List α) (f g : α → CtorRestSignature) {n : Nat}
    (hΞ : Agree Ξ Ξ' n)
    (h : ∀ x ∈ l, (f x).effect = (g x).effect ∧ ArgsAgree n (f x).arguments.1 (g x).arguments.1 ∧
      Agree (f x).arguments.2 (g x).arguments.2 n ∧ Agree (f x).result (g x).result n)
    (W : WorldT n) (v : Val) : ctorRestsT Ξ (l.map f) n W v ↔ ctorRestsT Ξ' (l.map g) n W v := by
  unfold ctorRestsT
  have hacc : ∀ x ∈ l, ∀ j, j < n → ∀ U args,
      CtorRest (f x).arguments.1 (f x).arguments.2 j U args ↔
        CtorRest (g x).arguments.1 (g x).arguments.2 j U args := by
    intro x hm j hj U args
    have hl := ArgsAgree_length (h x hm).2.1
    unfold CtorRest
    rw [hl]
    exact and_congr Iff.rfl (and_congr (ArgsT_congr (h x hm).2.1 hj U _) ((h x hm).2.2.1 j hj U _))
  refine and_congr Iff.rfl ⟨fun hs p hp => ?_, fun hs p hp => ?_⟩ <;>
    obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hp
  · have hp := hs (f x) (List.mem_map_of_mem hm)
    rw [(h x hm).1] at hp
    exact (ConstructPromise.congr hΞ (hacc x hm) (h x hm).2.2.2).mp hp
  · have hp := hs (g x) (List.mem_map_of_mem hm)
    rw [← (h x hm).1] at hp
    exact (ConstructPromise.congr hΞ (hacc x hm) (h x hm).2.2.2).mpr hp

/-- **Two signatures of one value conjoin their guarantees at one exit**:
the two derivations of one invocation take the same steps, and the second's
guarantees, independent of the exit world where its exits read the exit
through its heap alone (`Exits.exitHeapOnly`, `Exits.independent`),
hold at the first's worlds (`SafePostExcV.cross_independent`), on a normal
return and on a throw. The second's precondition is the first's
(`Effect.sameResult`); the result families combine as `CrossCompatUpTo`
states. -/
theorem PromiseWith.conj {effect other Acc Rc B C D k W v} {cbSig cbSig' : CbSigMap}
    (hs : effect.sameResult other = true) (hind : other.schema.exitHeapOnly = true)
    (hb : PromiseWith Ξ effect Acc Rc B k W v cbSig)
    (hc : PromiseWith Ξ other Acc Rc C k W v cbSig')
    (hcross : ∀ n, n < k → CrossCompatUpTo n B C D) :
    NativeContract Ξ Acc Rc effect.Requires (fun _ args => effect.result D (effect.promised args))
      (fun r args _ U heap k' W' h' v' => effect.exitPostW .normal r args U heap k' W' h' v' ∧
        other.exitPostHeapOnlyW .normal r args U heap k' W' h' v')
      (fun r args _ U heap k' W' h' v' => effect.exitPostW .exceptional r args U heap k' W' h' v' ∧
        other.exitPostHeapOnlyW .exceptional r args U heap k' W' h' v') k W v := by
  obtain ⟨hr2, hp2, hrq2, hpre2, hpa, hpb⟩ := Effect.sameResult_same hs
  simp only [PromiseWith, hpa] at hb
  simp only [PromiseWith, hpb] at hc
  intro j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq
  have hq' : other.Requires r args heap :=
    ⟨fun R hR => hq.1 R (by rw [← hrq2]; exact hR), fun F hF => hq.2 F (by rw [← hpre2]; exact hF)⟩
  obtain ⟨b, hib, hsb⟩ := hb j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq
  obtain ⟨c, hic, hsc⟩ := hc j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq'
  cases CallArguments.invoke_deterministic hib hic
  refine ⟨b, hib, ?_⟩
  dsimp only at hsb hsc ⊢
  rw [hr2, hp2] at hsc
  have hsc' := SafePostExcV.weaken
    (fun _ _ _ _ hp => Effect.exitPostW_to_heapOnly hp)
    (fun _ _ _ _ hp => Effect.exitPostW_to_heapOnly hp) hsc
  cases j with
  | zero => exact hsb
  | succ i =>
    exact SafePostExcV.cross_independent ⟨i + 1, U, heap, Nat.succ_pos _, hu, hh⟩
      (Effect.cross_result effect (hcross (i + 1) hj))
      (Effect.exitPostHeapOnlyW_independent (Exits.exitHeapOnly_get hind .normal) r args _)
      (Effect.exitPostHeapOnlyW_independent (Exits.exitHeapOnly_get hind .exceptional) r args _) hsb hsc'

/-- **Whether the conjunction of two signatures covers a third** (the
note's rule Conj, then consequence): the conjunction of their schemas
(`Exits.meet`) covers the third's (`Exits.covers`), either covers its optional
closed `EffectSpec`, with the same promise, no polymorphic effect,
`preservesClosedPublic` supplied by `a`, and the third's precondition implies theirs. -/
def Effect.meetCovers (a b q : Effect) : Bool :=
  b.schema.exitHeapOnly && a.schema.canonicalTransports && b.schema.canonicalTransports &&
  (a.schema.meet b.schema).covers q.schema && (a.specCovers q || b.specCovers q) &&
  a.promise == q.promise &&
    requiresCovers a.requires q.requires && preCovers a.pre q.pre &&
    (!q.preservesClosedPublic || a.preservesClosedPublic) &&
    (!q.publicResult || a.publicResult) && q.poly.isNone

/-- **Combining two signatures of one value**: both guarantees at one exit
(`PromiseWith.conj`) are the conjunction of their schemas
(`Exits.exitPost_meet`), which entails a signature it covers
(`Effect.meetCovers`, `Exits.covers_entails`). -/
theorem PromiseWith.combine {effect other target Acc Rc B C D k W v} {cbSig cbSig' cbSig'' : CbSigMap}
    (hs : effect.sameResult other = true)
    (hm : Effect.meetCovers effect other target = true)
    (hb : PromiseWith Ξ effect Acc Rc B k W v cbSig)
    (hc : PromiseWith Ξ other Acc Rc C k W v cbSig')
    (hcross : ∀ n, n < k → CrossCompatUpTo n B C D) :
    PromiseWith Ξ target Acc Rc D k W v cbSig'' := by
  simp only [Effect.meetCovers, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, Option.isNone_iff_eq_none] at hm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hind, hca⟩, hcb⟩, hcov⟩, hsp⟩, hp⟩, hrq⟩, hpre⟩, hpcp⟩, hpr⟩, hqt⟩ := hm
  simp only [PromiseWith, hqt]
  intro j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha hq
  obtain ⟨res, hi, hsafe⟩ :=
    PromiseWith.conj hs hind hb hc hcross j hj U hx hu heap hh hvr r hrv hr hrr args hv har ha
      (requiresCovers_sound hrq hpre hq)
  refine ⟨res, hi, ?_⟩
  dsimp only at hsafe ⊢
  have hres : target.result D (target.promised args) = effect.result D (effect.promised args) := by
    simp [Effect.result, Effect.promised, hp]
  rw [hres]
  have hent := Exits.covers_entails hcov
  have hmeet := @Exits.exitPost_meet _ _ hca hcb
  refine SafePostExcV.weaken
    (fun _ _ _ _ hp h1 h2 h3 h4 h5 h6 => ⟨hent _ _ _ _ _ _ (callEnv_rootsOk hrr har)
      (hmeet.mpr ⟨(hp.1 h1 h2 h3 h4 h5 h6).1, (hp.2 h1 h2 h3 h4 h5 h6).1⟩), fun _ => ?_, fun _ htp => ?_, fun _ htr => ?_⟩)
    (fun _ _ _ _ hp h1 h2 h3 h4 h5 h6 => ⟨hent _ _ _ _ _ _ (callEnv_rootsOk hrr har)
      (hmeet.mpr ⟨(hp.1 h1 h2 h3 h4 h5 h6).1, (hp.2 h1 h2 h3 h4 h5 h6).1⟩), (fun hc => by cases hc), (fun hc => by cases hc), (fun hc => by cases hc)⟩)
    hsafe
  · rcases hsp with hspA | hspB
    · exact Effect.specCovers_sound hspA (callEnv_rootsOk hrr har) (hp.1 h1 h2 h3 h4 h5 h6)
    · exact Effect.specCovers_sound_heapOnly hspB (callEnv_rootsOk hrr har) (hp.2 h1 h2 h3 h4 h5 h6)
  · rcases hpcp with htf | hea
    · rw [htf] at htp; cases htp
    · exact (hp.1 h1 h2 h3 h4 h5 h6).2.2.1 rfl hea
  · rcases hpr with htf | hea
    · rw [htf] at htr; cases htr
    · exact (hp.1 h1 h2 h3 h4 h5 h6).2.2.2 rfl hea

/-- Binding saves a receiver and argument prefix, then forwards without
changing the heap. This generic rule covers fixed and variadic signatures;
only the argument-admission premise differs. The callee's effect is retained
at the heap where the forwarded call actually starts; a promise, about an
actual past the saved prefix, is about the same actual of the bound call. -/
theorem PromiseWith.bound {effect : Effect} {Acc Rest : ArgFam} {Rt R Rc : Fam}
    {k : Nat} {W : WorldT k} {fs : List (PropKey × Nat)} {tv rv : Val} {pre : List Tm}
    {cbSig cbSig' : CbSigMap}
    (hkeeps : effect.keeps pre.length = true)
    (ht : PromiseWith Ξ effect Acc Rt R k W tv cbSig)
    (hRt : Adm Rt) (hRest : Adm Rest)
    (hrv : isVal rv = true) (hr : Rt k W rv) (hp : CallArguments.Values pre)
    (hprefix : ∀ j (hj : j < k) U, WExt (trunc j (Nat.le_of_lt hj) W) U →
      ∀ args, Rest j U args → Acc j U (pre ++ args)) :
    PromiseWith Ξ (effect.drop pre.length) Rest Rc R k W (.objAt fs (.bound tv rv pre) oid) cbSig' := by
  have hpoly : effect.poly = none := Effect.keeps_poly hkeeps
  simp only [PromiseWith, hpoly, Effect.drop] at ht ⊢
  intro j hj U hx hu heap hh hvr r hv _ _ args hargs har ha _
  refine ⟨_, .bound hv hargs, ?_⟩
  have hobj : RefsOk U tv ∧ RefsOk U rv ∧ ∀ a ∈ pre, RefsOk U a := by
    refine ⟨fun x hx => hvr x ?_, fun x hx => hvr x ?_, fun a ha x hx => hvr x ?_⟩ <;>
      simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]
    · exact .inr (.inl (.inl hx))
    · exact .inr (.inl (.inr hx))
    · exact .inr (.inr ⟨a, ha, hx⟩)
  have hinv : RefsOk U (.invoke tv rv (pre ++ args)) :=
    RefsOk_invoke.mpr ⟨hobj.1, hobj.2.1, fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact hobj.2.2 a ha
      · exact har a ha⟩
  cases j with
  | zero => exact hinv
  | succ i =>
    have hi : i < k := by omega
    have hxU : WExt (trunc i (Nat.le_of_lt hi) W) (trunc i (Nat.le_succ i) U) := by
      have hx' := WExt_trunc (Nat.le_succ i) hx
      rwa [trunc_trunc] at hx'
    have hu' := WorldAdm_trunc (Nat.le_succ i) hu
    have hh' := HeapOk_trunc i U heap hh
    have hr' := hRt.mono i _ _ hxU rv (hRt.down_le k i (Nat.le_of_lt hi) W rv hr)
    have ha' := hRest.down i U args ha
    have hall : CallArguments.Values (pre ++ args) := by
      intro a hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hp a hm
      · exact hargs a hm
    have hall' : ∀ a ∈ pre ++ args, RefsOk (trunc i (Nat.le_succ i) U) a := fun a ha =>
      RefsOk_trunc _ ((RefsOk_invoke.mp hinv).2.2 a ha)
    obtain ⟨res, hinv', hsafe⟩ := ht i hi _ hxU hu' heap hh' (RefsOk_trunc _ hobj.1) rv hrv hr'
      (RefsOk_trunc _ hobj.2.1) (pre ++ args) hall hall' (hprefix i hi _ hxU args ha')
      (Effect.requires_none (Effect.keeps_requires hkeeps) (Effect.keeps_pre hkeeps) rv (pre ++ args) heap)
    dsimp only at hsafe ⊢
    change SafePostExcV Ξ ((effect.drop pre.length).result R ((effect.drop pre.length).promised args))
      (fun k' V' after v => (effect.drop pre.length).exitPostW .normal r args U heap k' V' after v)
      (fun k' V' after v => (effect.drop pre.length).exitPostW .exceptional r args U heap k' V' after v)
      (i + 1) U heap (.invoke tv rv (pre ++ args))
    rw [Effect.result_drop, Effect.promised_drop hkeeps]
    refine ⟨hinv, .inr ⟨_, heap, res, WExt_refl _, hu', hinv'.step heap, hh', ?_⟩⟩
    cases i with
    | zero => exact hsafe
    | succ p =>
      -- The target is entered one step after the bound call, at the same
      -- heap: the bound signature's exits follow from the target's at the
      -- forwarded call (`Effect.drop_exits`), read from the bound call's
      -- entry, from which the target's is admissible (`Exits.exitPost_entry`).
      have back : ∀ c (m : Nat) (V : WorldT m) (h' : Heap) (v : Tm),
          effect.exitPostW c rv (pre ++ args) (trunc (p + 1) (Nat.le_succ (p + 1)) U) heap m V h' v →
          (effect.drop pre.length).exitPostW c r args U heap m V h' v := by
        intro c m V h' v hq h1 h2 h3 h4 h5 h6
        let s0 : TolerantFrames.IndexedHeap := ⟨p + 1, _, heap, Nat.succ_pos _, hu', hh'⟩
        have hq' := hq s0.pos s0.adm s0.ok h4 h5 h6
        have hdrop := Effect.drop_exits (r := r) (callEnv_rootsOk (RefsOk_trunc _ hobj.2.1) hall') hq'
        exact ⟨Exits.exitPost_entry (s := s0) (Effect.drop_arenaFree _ effect c) ⟨Nat.le_succ _, WExt_refl _⟩ rfl hdrop.1,
          (fun _ _ hsp => by simp [Effect.drop] at hsp),
          (fun _ hpcp => by rw [Effect.drop_preservesClosedPublic] at hpcp; cases hpcp),
          fun _ hpr => by simp [Effect.drop] at hpr⟩
      exact SafePostExcV.weaken (back .normal) (back .exceptional) hsafe

/-- **A call at a signature's exits from the invocation's entry** (the
note's Call, `invoke_exits_exact`): a value meeting a non-polymorphic signature,
invoked at value actuals meeting its input contract and precondition, is safe
at the signature's specification at those actuals from the invocation's world
truncated by its step and its heap. -/
theorem call_exits_exact {effect : Effect} {P : ArgFam} {Rc R : Fam} {cbSig : CbSigMap}
    (hpoly : effect.poly = none)
    (hP : Adm P) (hRc : Adm Rc) {n : Nat} {W : WorldT (n + 1)} {heap f r vs}
    (hf : PromiseWith Ξ effect P Rc R (n + 1) W f cbSig) (hr : Rc (n + 1) W r)
    (hrv : isVal r = true) (hv : CallArguments.Values vs) (ha : P (n + 1) W vs)
    (hw : WorldAdm W) (hh : HeapOk (n + 1) W heap) (hq : effect.Requires r vs heap)
    (href : RefsOk W (.invoke f r vs)) :
    SafePostExcV Ξ (effect.result R (effect.promised vs))
      (effect.exitPostW .normal r vs (trunc n (Nat.le_succ n) W) heap)
      (effect.exitPostW .exceptional r vs (trunc n (Nat.le_succ n) W) heap) (n + 1) W heap (.invoke f r vs) := by
  simp only [PromiseWith, hpoly] at hf
  exact invoke_exits_exact hf hw hh hrv (hRc.down n W r hr) hv (hP.transfer ha n (Nat.le_succ n) _ (WExt_refl _)) hq href

/-- **A call at a signature's exits** (the note's Call, `invoke_exits`): a
value meeting a non-polymorphic signature, invoked at value actuals meeting its
input contract and precondition, is safe at the signature's specification at
those actuals, from an invocation entry held from the call's (`HeldEntry`). -/
theorem call_exits {effect : Effect} {P : ArgFam} {Rc R : Fam} {cbSig : CbSigMap}
    (hpoly : effect.poly = none)
    (hP : Adm P) (hRc : Adm Rc) {n W heap f r vs}
    (hf : PromiseWith Ξ effect P Rc R n W f cbSig) (hr : Rc n W r)
    (hrv : isVal r = true) (hv : CallArguments.Values vs) (ha : P n W vs)
    (hw : WorldAdm W) (hh : HeapOk n W heap) (hq : effect.Requires r vs heap)
    (href : RefsOk W (.invoke f r vs)) :
    SafePostExcV Ξ (effect.result R (effect.promised vs)) (effect.fromEntry .normal r vs (HeldEntry W heap))
      (effect.fromEntry .exceptional r vs (HeldEntry W heap)) n W heap (.invoke f r vs) := by
  simp only [PromiseWith, hpoly] at hf
  cases n with
  | zero => exact href
  | succ n =>
    exact invoke_exits hf hw hh hrv (hRc.down n W r hr) hv (hP.transfer ha n (Nat.le_succ n) _ (WExt_refl _)) hq href

/-- Application consumes a non-polymorphic qualified signature, without
inspecting the callee's implementation. Its entry heap is after actual
evaluation; its postconditions are its exits read at its heaps (`call_exits`,
`Effect.heldPosts_call`). -/
theorem call_safe_exc {effect : Effect} {P : ArgFam} {Rc R : Fam} {cbSig : CbSigMap}
    (hpoly : effect.poly = none)
    (hP : Adm P) (hRc : Adm Rc) {n W heap f r vs}
    (hf : PromiseWith Ξ effect P Rc R n W f cbSig) (hr : Rc n W r)
    (hrv : isVal r = true) (hv : CallArguments.Values vs) (ha : P n W vs)
    (hw : WorldAdm W) (hh : HeapOk n W heap) (hq : effect.Requires r vs heap)
    (href : RefsOk W (.invoke f r vs)) :
    SafePostExc Ξ (effect.result R (effect.promised vs)) (effect.callPost (WorldPreds.ofWorld W) r vs heap) (effect.callExc r vs heap)
      n W heap (.invoke f r vs) :=
  Effect.heldPosts_call (pad := []) (by simp) (.inl rfl) hw hh
    (SafePostExcV.weaken (R' := effect.heldExc _ _ W heap) (fun _ _ _ _ hp => by simpa using hp)
      (fun _ _ _ _ hp => .inl (by simpa using hp)) (call_exits hpoly hP hRc hf hr hrv hv ha hw hh hq href))

theorem call_safe {effect : Effect} {P : ArgFam} {Rc R : Fam} {cbSig : CbSigMap}
    (hpoly : effect.poly = none)
    (hP : Adm P) (hRc : Adm Rc) {n W heap f r vs}
    (hf : PromiseWith Ξ effect P Rc R n W f cbSig) (hr : Rc n W r)
    (hrv : isVal r = true) (hv : CallArguments.Values vs) (ha : P n W vs)
    (hw : WorldAdm W) (hh : HeapOk n W heap) (hq : effect.Requires r vs heap)
    (href : RefsOk W (.invoke f r vs)) :
    SafePost Ξ (effect.result R (effect.promised vs)) (effect.callPost (WorldPreds.ofWorld W) r vs heap) n W heap (.invoke f r vs) :=
  (call_safe_exc hpoly hP hRc hf hr hrv hv ha hw hh hq href).post

/-- Trailing `undefined` actuals change no precondition: a construction's
positions past its actuals hold `undefined` either way (`callEnv_pad`). -/
theorem Effect.requires_pad {e : Effect} {r : Tm} {args pad : List Tm} {h : Heap}
    (hpad : ∀ a ∈ pad, a = .undef) (hq : e.Requires r args h) : e.Requires r (args ++ pad) h := by
  refine ⟨hq.1, fun F hF => ?_⟩
  rw [callEnv_pad r args hpad]
  exact hq.2 F hF

/-- **A construction at a signature's exits from the construction's
entry** (the note's Call): a class value meeting a construct signature
stating no promise, constructed at value actuals meeting its input contract
and precondition, is safe at the signature's specification at the actuals
followed by the `undefined` of the positions it omits, the receiver
`undefined`, from the construction's world truncated by its step and its
heap. -/
theorem construct_exits_exact {effect : Effect} (hpr : effect.promise = none) {P : ArgFam} {R : Fam}
    (hP : Adm P) {n : Nat} {W : WorldT (n + 1)} {heap v vs pad}
    (hf : ConstructPromise Ξ effect P R (n + 1) W v) (hv : CallArguments.Values vs)
    (hpad : ∀ a ∈ pad, a = .undef) (ha : P (n + 1) W (vs ++ pad))
    (hw : WorldAdm W) (hh : HeapOk (n + 1) W heap) (hq : effect.Requires .undef vs heap)
    (href : RefsOk W (.construct v vs)) :
    SafePostExcV Ξ R (effect.exitPostW .normal .undef (vs ++ pad) (trunc n (Nat.le_succ n) W) heap)
      (effect.exitPostW .exceptional .undef (vs ++ pad) (trunc n (Nat.le_succ n) W) heap) (n + 1) W heap
      (.construct v vs) := by
  obtain ⟨hvr, har⟩ := RefsOk_construct.mp href
  let U := trunc n (Nat.le_succ n) W
  have hvp : CallArguments.Values (vs ++ pad) := by
    intro a h
    rcases List.mem_append.mp h with h | h
    · exact hv a h
    · rw [hpad a h]; rfl
  obtain ⟨result, ⟨fs, c, enter, oid, rfl, hc, rfl⟩, hs⟩ := hf n (Nat.lt_succ_self n) U (WExt_refl _)
    (WorldAdm_trunc _ hw) heap (HeapOk_trunc n W heap hh) (RefsOk_trunc _ hvr) _ hvp
    (fun a ha => by
      rcases List.mem_append.mp ha with ha | ha
      · exact RefsOk_trunc _ (har a ha)
      · rw [hpad a ha]; exact RefsOk_undef)
    (hP.transfer ha n (Nat.le_succ n) U (WExt_refl _))
    (Effect.requires_pad hpad hq)
  dsimp only at hs
  rw [CallArguments.construction_pad hc _ _ hpad, Effect.result_none hpr] at hs
  exact ⟨href, .inr ⟨U, heap, _, WExt_refl _, WorldAdm_trunc _ hw,
    CallArguments.construction_step hc hv heap, HeapOk_trunc n W heap hh, hs⟩⟩

/-- **A construction at a signature's exits** from an invocation entry held
from the construction's (`construct_exits_exact`, `HeldEntry`). -/
theorem construct_exits {effect : Effect} (hpr : effect.promise = none) {P : ArgFam} {R : Fam}
    (hP : Adm P) {n W heap v vs pad}
    (hf : ConstructPromise Ξ effect P R n W v) (hv : CallArguments.Values vs)
    (hpad : ∀ a ∈ pad, a = .undef) (ha : P n W (vs ++ pad))
    (hw : WorldAdm W) (hh : HeapOk n W heap) (hq : effect.Requires .undef vs heap)
    (href : RefsOk W (.construct v vs)) :
    SafePostExcV Ξ R (effect.fromEntry .normal .undef (vs ++ pad) (HeldEntry W heap))
      (effect.fromEntry .exceptional .undef (vs ++ pad) (HeldEntry W heap)) n W heap (.construct v vs) := by
  cases n with
  | zero => exact href
  | succ n =>
    obtain ⟨hvr, har⟩ := RefsOk_construct.mp href
    have hvp : CallArguments.Values (vs ++ pad) := by
      intro a h
      rcases List.mem_append.mp h with h | h
      · exact hv a h
      · rw [hpad a h]; rfl
    obtain ⟨_, ⟨_, c, _, _, rfl, hc, rfl⟩, -⟩ := hf n (Nat.lt_succ_self n) _ (WExt_refl _)
      (WorldAdm_trunc _ hw) heap (HeapOk_trunc n W heap hh) (RefsOk_trunc _ hvr) _ hvp
      (fun a ha => by
        rcases List.mem_append.mp ha with ha | ha
        · exact RefsOk_trunc _ (har a ha)
        · rw [hpad a ha]; exact RefsOk_undef)
      (hP.transfer ha n (Nat.le_succ n) _ (WExt_refl _))
      (Effect.requires_pad hpad hq)
    obtain ⟨hnv, hnr⟩ := Step.inert (CallArguments.construction_step hc hv heap)
    exact SafePostExcV.effect_fromEntry_of_exact hw hh hnv hnr (construct_exits_exact hpr hP hf hv hpad ha hw hh hq href)

/-- An operational invariant that only appends fresh locations supplies
the normal-return preservation postcondition, supplementing ordinary safety.
The safety proof supplies the same worlds and result contract at every step. -/
theorem prefix_safe {P : Tm → Prop} {R : Fam}
    (hstep : ∀ {h t h' t'}, P t → Step h t h' t' → h.IsPrefix h' ∧ P t') :
    ∀ {n W heap t}, P t → Safe Ξ R n W heap t →
      SafePost Ξ R (fun h' _ => Footprints.Closed.empty.Holds heap h') n W heap t := by
  intro n
  induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro W heap t hp hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, ht⟩ | hth) | ⟨U, h', t', hx, hu, step, hh, hs⟩
    · exact .inl (.inl ⟨hv, ht, Footprints.Closed.holds_empty.mpr ⟨[], by simp⟩⟩)
    · exact .inl (.inr hth)
    · obtain ⟨hprefix, hp'⟩ := hstep hp step
      exact .inr ⟨U, h', t', hx, hu, step, hh,
        HeapObservations.weaken (fun _ _ hpost => Footprints.Closed.holds_empty.mpr
          (hprefix.trans (Footprints.Closed.holds_empty.mp hpost)))
          (ih hp' hs)⟩

/-- The same invariant bounds the heap a throw leaves: every step keeps the
heap a prefix, so a raise does too. -/
theorem prefix_safe_exc {P : Tm → Prop} {R : Fam}
    (hstep : ∀ {h t h' t'}, P t → Step h t h' t' → h.IsPrefix h' ∧ P t') :
    ∀ {n W heap t}, P t → Safe Ξ R n W heap t →
      SafePostExc Ξ R (fun h' _ => Footprints.Closed.empty.Holds heap h')
        (fun h' => Footprints.Closed.empty.Holds heap h') n W heap t := by
  intro n W heap t hp hs
  have hpost := prefix_safe hstep hp hs
  suffices ∀ {n W h t}, P t → heap.IsPrefix h → SafePost Ξ R (fun h' _ => Footprints.Closed.empty.Holds heap h') n W h t →
      SafePostExc Ξ R (fun h' _ => Footprints.Closed.empty.Holds heap h')
        (fun h' => Footprints.Closed.empty.Holds heap h') n W h t from this hp (List.prefix_refl _) hpost
  intro n
  induction n with
  | zero => intros; assumption
  | succ n ih =>
    intro W h t hp hpre hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (hv | hr) | ⟨U, h', t', hx, hu, step, hh, hs⟩
    · exact .inl (.inl hv)
    · exact .inl (.inr ⟨hr, Footprints.Closed.holds_empty.mpr hpre⟩)
    · obtain ⟨hprefix, hp'⟩ := hstep hp step
      exact .inr ⟨U, h', t', hx, hu, step, hh, ih hp' (hpre.trans hprefix) hs⟩

theorem pure_safe_exc {R : Fam} {n W heap t}
    (hp : Purity.PureRun t) (hs : Safe Ξ R n W heap t) :
    SafePostExc Ξ R (fun h' _ => Footprints.Closed.empty.Holds heap h')
      (fun h' => Footprints.Closed.empty.Holds heap h') n W heap t :=
  prefix_safe_exc Purity.CollectingRun.step (.pure hp) hs

def callsT (Ξ : Fam) (L : List (Arrow Fam)) : Fam := fun k W v =>
  Invocable v ∧ ∀ s ∈ L, PromiseWith Ξ s.effect (PolyArgsShort s.effect s.arguments) s.receiver s.result k W v

/-- Fixed-arity callable signatures with callback contracts `C` (extracted
from each parameter's type for polymorphic signatures). Reduces to `callsT`
whenever `C` is empty or every signature has `effect.poly = none`. -/
def callsTWith {α : Type} (Ξ : Fam) (L : List (Arrow α)) (X : α → Fam)
    (C : α → Fam → ArgFam → Fam → Prop) : Fam := fun k W v =>
  Invocable v ∧ ∀ s ∈ L,
    PromiseWith Ξ s.effect (PolyArgsShort s.effect (s.arguments.map X)) (X s.receiver) (X s.result) k W v
      (fun i rc acc res => ∃ a, s.arguments[i]? = some a ∧ C a rc acc res)

theorem callsTWith_adm {α : Type} (L : List (Arrow α)) (X : α → Fam) (C : α → Fam → ArgFam → Fam → Prop) :
    Adm (callsTWith Ξ L X C) :=
  ⟨fun _ _ _ h => ⟨h.1, fun s hs => (h.2 s hs).down⟩,
   fun _ _ _ hx _ h => ⟨h.1, fun s hs => (h.2 s hs).mono hx⟩⟩

theorem callsTWith_append {α : Type} (L M : List (Arrow α)) (X : α → Fam) (C : α → Fam → ArgFam → Fam → Prop)
    (n W v) : callsTWith Ξ (L ++ M) X C n W v ↔ callsTWith Ξ L X C n W v ∧ callsTWith Ξ M X C n W v := by
  simp only [callsTWith, List.mem_append, or_imp, forall_and]
  constructor
  · rintro ⟨hi, hl, hm⟩; exact ⟨⟨hi, hl⟩, hi, hm⟩
  · rintro ⟨⟨hi, hl⟩, -, hm⟩; exact ⟨hi, hl, hm⟩

private theorem forall_mem_congr {β : Type} {P Q : β → Prop} {xs : List β}
    (h : ∀ x ∈ xs, P x ↔ Q x) : (∀ x ∈ xs, P x) ↔ (∀ x ∈ xs, Q x) :=
  ⟨fun hp x hx => (h x hx).mp (hp x hx), fun hq x hx => (h x hx).mpr (hq x hx)⟩

theorem callsTWith_congr {Ξ Ξ' : Fam} {α : Type} (L : List (Arrow α))
    (X Y : α → Fam) (C₁ C₂ : α → Fam → ArgFam → Fam → Prop) {n : Nat}
    (hexc : Agree Ξ Ξ' n)
    (hX : ∀ a, Agree (X a) (Y a) n)
    (hC : ∀ a,
      (∀ rc₁ acc₁ res₁, C₁ a rc₁ acc₁ res₁ → ∃ rc₂ acc₂ res₂, C₂ a rc₂ acc₂ res₂ ∧ Agree rc₁ rc₂ n ∧
        (∀ m, m < n → ∀ V args, acc₁ m V args ↔ acc₂ m V args) ∧ Agree res₁ res₂ n) ∧
      (∀ rc₂ acc₂ res₂, C₂ a rc₂ acc₂ res₂ → ∃ rc₁ acc₁ res₁, C₁ a rc₁ acc₁ res₁ ∧ Agree rc₁ rc₂ n ∧
        (∀ m, m < n → ∀ V args, acc₁ m V args ↔ acc₂ m V args) ∧ Agree res₁ res₂ n))
    (W : WorldT n) (v : Val) : callsTWith Ξ L X C₁ n W v ↔ callsTWith Ξ' L Y C₂ n W v := by
  unfold callsTWith
  refine and_congr Iff.rfl (forall_mem_congr fun s _ => ?_)
  have hargs : ArgsAgree n (s.arguments.map X) (s.arguments.map Y) := by
    induction s.arguments with
    | nil => exact .nil
    | cons a as ih => exact .cons (hX a) ih
  have hcb : CbAgree (fun i rc acc res => ∃ a, s.arguments[i]? = some a ∧ C₁ a rc acc res)
                     (fun i rc acc res => ∃ a, s.arguments[i]? = some a ∧ C₂ a rc acc res) n := by
    intro i
    constructor
    · rintro rc₁ acc₁ res₁ ⟨a, ha, hc1⟩
      obtain ⟨rc₂, acc₂, res₂, hc2, hr, hacc, hres⟩ := (hC a).1 rc₁ acc₁ res₁ hc1
      exact ⟨rc₂, acc₂, res₂, ⟨a, ha, hc2⟩, hr, hacc, hres⟩
    · rintro rc₂ acc₂ res₂ ⟨a, ha, hc2⟩
      obtain ⟨rc₁, acc₁, res₁, hc1, hr, hacc, hres⟩ := (hC a).2 rc₂ acc₂ res₂ hc2
      exact ⟨rc₁, acc₁, res₁, ⟨a, ha, hc1⟩, hr, hacc, hres⟩
  exact PromiseWith.congrWith hexc (hX s.receiver) (fun j hj U args => PolyArgsShort.congr s.effect hargs hj U args) (hX s.result) hcb

theorem callsTWith_eq_callsT_of_none {α : Type} {L : List (Arrow α)} {X : α → Fam}
    {C : α → Fam → ArgFam → Fam → Prop} (h : ∀ s ∈ L, s.effect.poly = none) :
    callsTWith Ξ L X C = callsT Ξ (L.map (Arrow.map X)) := by
  funext k W v
  apply propext
  unfold callsTWith callsT
  refine and_congr Iff.rfl ⟨fun hs p hp => ?_, fun hs s hsL => ?_⟩
  · obtain ⟨s, hsL, rfl⟩ := List.mem_map.mp hp
    have h1 := hs s hsL
    have hp0 := h s hsL
    simpa [Arrow.map, Contract.map, PromiseWith, PolyArgsShort, hp0] using h1
  · have h1 := hs (s.map X) (List.mem_map_of_mem hsL)
    have hp0 := h s hsL
    simpa [Arrow.map, Contract.map, PromiseWith, PolyArgsShort, hp0] using h1

theorem callsTWith_eq_callsT_of_false {α : Type} (L : List (Arrow α)) (X : α → Fam) :
    callsTWith Ξ L X (fun _ _ _ _ => False) = callsT Ξ (L.map (Arrow.map X)) := by
  funext k W v
  apply propext
  unfold callsTWith callsT
  refine and_congr Iff.rfl ⟨fun hs p hp => ?_, fun hs s hsL => ?_⟩
  · obtain ⟨s, hsL, rfl⟩ := List.mem_map.mp hp
    have h1 := hs s hsL
    have hcb : (fun (i : Nat) (rc : Fam) (acc : ArgFam) (res : Fam) => ∃ a, s.arguments[i]? = some a ∧ False) = (fun _ _ _ _ => False) := by
      funext _ _ _ _; exact propext ⟨fun ⟨_, _, hf⟩ => hf, False.elim⟩
    simpa [Arrow.map, Contract.map, hcb] using h1
  · have h1 := hs (s.map X) (List.mem_map_of_mem hsL)
    have hcb : (fun (i : Nat) (rc : Fam) (acc : ArgFam) (res : Fam) => ∃ a, s.arguments[i]? = some a ∧ False) = (fun _ _ _ _ => False) := by
      funext _ _ _ _; exact propext ⟨fun ⟨_, _, hf⟩ => hf, False.elim⟩
    simpa [Arrow.map, Contract.map, hcb] using h1

/-- Assemble an intersection from its individual qualified signatures. -/
theorem callsT_of_signatures {L : List (Arrow Fam)} {n W v}
    (hi : Invocable v) (hs : ∀ p ∈ L, callsT Ξ [p] n W v) : callsT Ξ L n W v :=
  ⟨hi, fun p hp => (hs p hp).2 p (List.mem_singleton_self _)⟩

theorem callsT_adm (L : List (Arrow Fam)) : Adm (callsT Ξ L) :=
  ⟨fun _ _ _ h => ⟨h.1, fun s hs => (h.2 s hs).down⟩,
   fun _ _ _ hx _ h => ⟨h.1, fun s hs => (h.2 s hs).mono hx⟩⟩

theorem callsT_erase {L : List (Arrow Fam)} {n W v} (hp : ∀ s ∈ L, s.effect.plain = true)
    (h : callsT Ξ L n W v) : Verification.callsT Ξ (L.map Arrow.plain) n W v := by
  refine ⟨h.1, ?_⟩
  intro p hm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
  have h1 := h.2 s hs
  rw [PolyArgsShort.eq_none (Effect.plain_poly (hp s hs))] at h1
  exact h1.erase (hp s hs)

theorem callsT_select {L n W v p} (hf : callsT Ξ L n W v) (hp : p ∈ L) :
    callsT Ξ [p] n W v := by
  refine ⟨hf.1, ?_⟩
  intro q hq
  cases List.mem_singleton.mp hq
  exact hf.2 p hp

/-- A bound fixed signature keeps its effect, with the saved prefix removed
from its domain. -/
theorem callsT_bound {effect : Effect} {Rt R Rc : Fam} {Ps Ds : List Fam}
    {k : Nat} {W : WorldT k} {fs : List (PropKey × Nat)} {tv rv : Val} {pre : List Tm}
    (hRt : Adm Rt) (hPs : ∀ A ∈ Ps, Adm A) (hDs : ∀ A ∈ Ds, Adm A)
    (hkeeps : effect.keeps pre.length = true)
    (ht : callsT Ξ [⟨Rt, Ps ++ Ds, R, effect⟩] k W tv)
    (hrv : isVal rv = true) (hsr : Scoped 0 rv) (hr : Rt k W rv)
    (hp : ArgsT Ps k W pre) (hv : CallArguments.Values pre) (hsp : ∀ a ∈ pre, Scoped 0 a) :
    callsT Ξ [⟨Rc, Ds, R, effect.drop pre.length⟩] k W (.objAt fs (.bound tv rv pre) oid) := by
  refine ⟨⟨fs, _, _, rfl, rfl, ?_⟩, ?_⟩
  · simp only [Scoped, scopedArgs_iff]
    exact ⟨ht.1.scoped, hsr, hsp⟩
  · intro p hm
    cases List.mem_singleton.mp hm
    have hpoly : effect.poly = none := by
      simp only [Effect.keeps, Bool.and_eq_true, Option.isNone_iff_eq_none] at hkeeps
      exact hkeeps.1.2
    have hdropPoly : (effect.drop pre.length).poly = none := by
      simp [Effect.drop]
    have h1 := ht.2 _ (List.mem_singleton_self _)
    rw [PolyArgsShort.eq_none hpoly] at h1
    rw [PolyArgsShort.eq_none hdropPoly]
    exact h1.bound hkeeps hRt
      (Adm.of_transfer (fun ha j hj U hx => ArgsShort_transfer hDs ha j hj U hx)) hrv hr hv
      (fun j hj U hx args ha => ArgsShort_prefix (ArgsT_transfer hPs hp j (Nat.le_of_lt hj) U hx) ha)

theorem callsT_congr {Ξ Ξ' : Fam} {α : Type} (l : List α) (f g : α → Arrow Fam) {n : Nat}
    (hexc : Agree Ξ Ξ' n)
    (he : ∀ x ∈ l, (f x).effect = (g x).effect)
    (h : ∀ x ∈ l, Agree (f x).receiver (g x).receiver n ∧
      ArgsAgree n (f x).arguments (g x).arguments ∧ Agree (f x).result (g x).result n)
    (W : WorldT n) (v : Val) : callsT Ξ (l.map f) n W v ↔ callsT Ξ' (l.map g) n W v := by
  unfold callsT
  refine and_congr Iff.rfl ⟨fun hs p hp => ?_, fun hs p hp => ?_⟩
  · obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hp
    rw [← he x hm]
    exact (PromiseWith.congr hexc (h x hm).1
      (fun j hj U args => PolyArgsShort.congr (f x).effect (h x hm).2.1 hj U args)
      (h x hm).2.2).mp (hs (f x) (List.mem_map_of_mem hm))
  · obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hp
    rw [he x hm]
    exact (PromiseWith.congr hexc (h x hm).1
      (fun j hj U args => PolyArgsShort.congr (g x).effect (h x hm).2.1 hj U args)
      (h x hm).2.2).mpr (hs (g x) (List.mem_map_of_mem hm))

/-- Fixed arguments are value families, whereas the rest is an argument-list
family. Both are operands of the same effect-qualified contract. -/
abbrev RestSignature := Contract Fam (List Fam × ArgFam) Fam

def restsT (Ξ : Fam) (L : List RestSignature) : Fam := fun k W v =>
  Invocable v ∧ ∀ s ∈ L,
    PromiseWith Ξ s.effect (ArgsRest s.arguments.1 s.arguments.2) s.receiver s.result k W v

/-- Assemble an intersection from its individual qualified signatures. -/
theorem restsT_of_signatures {L : List (RestSignature)} {n W v}
    (hi : Invocable v) (hs : ∀ p ∈ L, restsT Ξ [p] n W v) : restsT Ξ L n W v :=
  ⟨hi, fun p hp => (hs p hp).2 p (List.mem_singleton_self _)⟩

theorem restsT_select {L n W v p} (hf : restsT Ξ L n W v) (hp : p ∈ L) :
    restsT Ξ [p] n W v := by
  refine ⟨hf.1, ?_⟩
  intro q hq
  cases List.mem_singleton.mp hq
  exact hf.2 p hp

theorem restsT_adm (L : List RestSignature) : Adm (restsT Ξ L) :=
  ⟨fun _ _ _ h => ⟨h.1, fun s hs => (h.2 s hs).down⟩,
   fun _ _ _ hx _ h => ⟨h.1, fun s hs => (h.2 s hs).mono hx⟩⟩

theorem restsT_erase {L : List RestSignature} {n W v} (hp : ∀ s ∈ L, s.effect.plain = true)
    (h : restsT Ξ L n W v) :
    Verification.restsT Ξ (L.map fun s => (s.receiver, s.arguments.1, s.arguments.2, s.result)) n W v := by
  refine ⟨h.1, ?_⟩
  intro p hm
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
  exact (h.2 s hs).erase (hp s hs)

/-- Binding a variadic signature retains the same effect. A saved prefix
extending into the rest requires a contract closed under prepending those
saved values, exactly as for ordinary variadic binding. -/
theorem restsT_bound {effect : Effect} {Rt R Rc : Fam} {E : ArgFam} {Ps : List Fam}
    {k : Nat} {W : WorldT k} {fs : List (PropKey × Nat)} {tv rv : Val} {pre : List Tm}
    (hRt : Adm Rt) (hPs : ∀ A ∈ Ps, Adm A) (hE : Adm E)
    (hkeeps : effect.keeps pre.length = true)
    (ht : restsT Ξ [⟨Rt, (Ps, E), R, effect⟩] k W tv)
    (hrv : isVal rv = true) (hsr : Scoped 0 rv) (hr : Rt k W rv)
    (hp : ArgsT (Ps.take pre.length) k W (pre.take Ps.length))
    (hext : ∀ j (hj : j ≤ k) U, WExt (trunc j hj W) U →
      ∀ ys, E j U ys → E j U (pre.drop Ps.length ++ ys))
    (hv : CallArguments.Values pre) (hsp : ∀ a ∈ pre, Scoped 0 a) :
    restsT Ξ [⟨Rc, (Ps.drop pre.length, E), R, effect.drop pre.length⟩] k W (.objAt fs (.bound tv rv pre) oid) := by
  refine ⟨⟨fs, _, _, rfl, rfl, ?_⟩, ?_⟩
  · simp only [Scoped, scopedArgs_iff]
    exact ⟨ht.1.scoped, hsr, hsp⟩
  · intro p hm
    cases List.mem_singleton.mp hm
    exact (ht.2 _ (List.mem_singleton_self _)).bound hkeeps hRt
      (Adm.of_transfer (fun ha j hj U hx =>
        ArgsRest_transfer (fun A hm => hPs A (List.mem_of_mem_drop hm)) hE ha j hj U hx))
      hrv hr hv (fun j hj U hx args ha => ArgsRest_prefix
        (ArgsT_transfer (fun A hm => hPs A (List.mem_of_mem_take hm)) hp j (Nat.le_of_lt hj) U hx)
        (hext j (Nat.le_of_lt hj) U hx) ha)

/-- Conjunction and overload normalization preserve every signature's effect. -/
theorem callsT_append (L M : List (Arrow Fam)) (n W v) :
    callsT Ξ (L ++ M) n W v ↔ callsT Ξ L n W v ∧ callsT Ξ M n W v := by
  simp only [callsT, List.mem_append, or_imp, forall_and]
  exact ⟨fun ⟨hc, hl, hm⟩ => ⟨⟨hc, hl⟩, hc, hm⟩, fun ⟨⟨hc, hl⟩, _, hm⟩ => ⟨hc, hl, hm⟩⟩

theorem restsT_append (L M : List RestSignature) (n W v) :
    restsT Ξ (L ++ M) n W v ↔ restsT Ξ L n W v ∧ restsT Ξ M n W v := by
  simp only [restsT, List.mem_append, or_imp, forall_and]
  exact ⟨fun ⟨hc, hl, hm⟩ => ⟨⟨hc, hl⟩, hc, hm⟩, fun ⟨⟨hc, hl⟩, _, hm⟩ => ⟨hc, hl, hm⟩⟩

theorem restsT_congr {Ξ Ξ' : Fam} {α : Type} (l : List α) (f g : α → RestSignature) {n : Nat}
    (hexc : Agree Ξ Ξ' n)
    (he : ∀ x ∈ l, (f x).effect = (g x).effect)
    (h : ∀ x ∈ l, Agree (f x).receiver (g x).receiver n ∧
      ArgsAgree n (f x).arguments.1 (g x).arguments.1 ∧
      Agree (f x).arguments.2 (g x).arguments.2 n ∧ Agree (f x).result (g x).result n)
    (W : WorldT n) (v : Val) : restsT Ξ (l.map f) n W v ↔ restsT Ξ' (l.map g) n W v := by
  have args : ∀ x ∈ l, ∀ j, j < n → ∀ U vs,
      ArgsRest (f x).arguments.1 (f x).arguments.2 j U vs ↔
      ArgsRest (g x).arguments.1 (g x).arguments.2 j U vs := by
    intro x hx j hj U vs
    have hl := ArgsAgree_length (h x hx).2.1
    unfold ArgsRest
    rw [hl]
    exact and_congr (ArgsShort_congr (h x hx).2.1 hj U _) ((h x hx).2.2.1 j hj U _)
  unfold restsT
  refine and_congr Iff.rfl ⟨fun hs p hp => ?_, fun hs p hp => ?_⟩
  · obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hp
    rw [← he x hm]
    exact (PromiseWith.congr hexc (h x hm).1 (args x hm) (h x hm).2.2.2).mp
      (hs (f x) (List.mem_map_of_mem hm))
  · obtain ⟨x, hm, rfl⟩ := List.mem_map.mp hp
    rw [he x hm]
    exact (PromiseWith.congr hexc (h x hm).1 (args x hm) (h x hm).2.2.2).mpr
      (hs (g x) (List.mem_map_of_mem hm))

end Verification.CallEffects
