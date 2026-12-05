module

public import Verification.Programs.PolyCalls

@[expose] public section

/-! # Proved Scoped Callbacks (`Callback-Inv` & `Callback-Pre`)

Verified non-escaping callback tracking (`checkNonEscaping`), callback
precondition checking at direct and forwarded invocations (`callbackPreCheckOk`,
`checkForwardPre`), and call-site invariant/precondition verification
(`checkScopedFactsAtCall`) for inline scoped closures.

## Semantic model: `maskVal` / `maskScoped`

A scoped (`nonEscaping`) callback parameter or locally allocated scoped inline
closure is never observed by ordinary steps (only tested for nullishness /
truthiness, copied to another local slot, invoked directly via `CbCallNode`,
or passed/wrapped at a `CallInst` whose callee parameter has `nonEscaping = true`).
On every CFG node `l`, `SinglePass` tracks facts and types on the masked
environment `maskScoped (g.scopedSlots.at l) ρ`, which replaces every callable
object in a scoped slot with the diverging callable `loopFnAt oid`. Because
`loopFnAt oid` inhabits every plain `.arrs` type (`loopFnAt_meaning`), holds no
heap references (`maskVal_refsOk`, `maskVal_noPriv`, `maskVal_directOldPublic`),
and agrees with the real value on all safe nullish/primitive tags
(`maskVal_tagHoldsIn`), all `SinglePass` typing, framing, and `LocalConfinement`
invariants lift directly to `maskScoped`.
-/
namespace Verification.ScopedCallbacks

open ProgramTyping PositiveRules PositiveGraphs PositiveNormalization Tower
open HeapFacts HeapKnowledge HeapObservations ProgramCertificates PointClaims ControlFlow CertificateProducer
open PositiveCertificates (InstanceImageCheck)
open CallEffects Confinement LocalConfinement PolyCalls

/-! ## Section 1: Diverging mask `loopFnAt` & `maskScoped` -/

section Mask

/-- A diverging graph callable with empty fields, empty captures, and identity `oid`.
Because every invocation loops indefinitely without reading or writing the heap,
it satisfies every `PromiseWith` / `PolyPromiseWith` signature and holds no heap
references. -/
def loopFnAt (oid : Nat) : Val :=
  .objAt [] (.graph 0 [.num 0] [(.effect ⟨0, none⟩, none)] 0 [] .call false none) oid

private theorem loopFnAt_goto_safe {Ξ T : Fam} {Q : WPost} {R : WExcV} {oid : Nat}
    {r : Val} {h : Heap} :
    ∀ (n : Nat) (W : WorldT n), WorldAdm W → HeapOk n W h → RefsOk W r → RefsOk W (loopFnAt oid) →
      SafePostExcV Ξ T Q R n W h
        (.goto [.num 0] [(.effect ⟨0, none⟩, none)] 0 [r, loopFnAt oid] .nul none) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W hW hok hrefR hrefLoop
    have hrefGoto : RefsOk W (.goto [.num 0] [(.effect ⟨0, none⟩, none)] 0 [r, loopFnAt oid] .nul none) := by
      intro ref hmem
      simp only [refs, refsArgs, List.append_nil, List.nil_append, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact hrefR ref hmem
      · exact hrefLoop ref hmem
    cases n with
    | zero => exact hrefGoto
    | succ n1 =>
      refine ⟨hrefGoto, .inr ?_⟩
      let U1 := trunc n1 (Nat.le_succ n1) W
      have hU1adm : WorldAdm U1 := WorldAdm_trunc _ hW
      have hU1ok : HeapOk n1 U1 h := HeapOk_trunc n1 W h hok
      have hstep1 : Step h
          (.goto [.num 0] [(.effect ⟨0, none⟩, none)] 0 [r, loopFnAt oid] .nul none) h
          (.frame [.num 0] [(.effect ⟨0, none⟩, none)] (.num 0) [r, loopFnAt oid] .nul (.effect ⟨0, none⟩) none none) := by
        simpa [instantiate] using
          (Step.gotoEnter (E := [.num 0]) (K := [(.effect ⟨0, none⟩, none)]) (l := 0)
            (e := .num 0) (k := .effect ⟨0, none⟩) (x := none) (L := [r, loopFnAt oid]) (d := .nul)
            (comp := none) rfl rfl)
      refine ⟨U1, h, _, WExt_refl _, hU1adm, hstep1, hU1ok, ?_⟩
      have hrefR1 : RefsOk U1 r := RefsOk_trunc _ hrefR
      have hrefLoop1 : RefsOk U1 (loopFnAt oid) := RefsOk_trunc _ hrefLoop
      have hrefFrame : RefsOk U1
          (.frame [.num 0] [(.effect ⟨0, none⟩, none)] (.num 0) [r, loopFnAt oid] .nul (.effect ⟨0, none⟩) none none) := by
        intro ref hmem
        simp only [refs, refsArgs, List.append_nil, List.nil_append, List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · exact hrefR1 ref hmem
        · exact hrefLoop1 ref hmem
      cases n1 with
      | zero => exact hrefFrame
      | succ n2 =>
        refine ⟨hrefFrame, .inr ?_⟩
        let U2 := trunc n2 (Nat.le_succ n2) U1
        have hU2adm : WorldAdm U2 := WorldAdm_trunc _ hU1adm
        have hU2ok : HeapOk n2 U2 h := HeapOk_trunc n2 U1 h hU1ok
        have hstep2 : Step h
            (.frame [.num 0] [(.effect ⟨0, none⟩, none)] (.num 0) [r, loopFnAt oid] .nul (.effect ⟨0, none⟩) none none) h
            (.goto [.num 0] [(.effect ⟨0, none⟩, none)] 0 [r, loopFnAt oid] .nul none) := by
          have h0 := Step.frameEffect (h := h) (E := [.num 0]) (K := [(.effect ⟨0, none⟩, none)])
            (v := .num 0) (L := [r, loopFnAt oid]) (d := .nul) (l := ⟨0, none⟩) (x := none) (comp := none)
            (by simp [isVal])
          simpa [envMap] using h0
        refine ⟨U2, h, _, WExt_refl _, hU2adm, hstep2, hU2ok, ?_⟩
        exact ih n2 (by omega) U2 hU2adm hU2ok (RefsOk_trunc _ hrefR1) (RefsOk_trunc _ hrefLoop1)

/-- `loopFnAt oid` is `Invocable`. -/
theorem loopFnAt_invocable (oid : Nat) : Invocable (loopFnAt oid) :=
  ⟨[], _, oid, rfl, rfl, by simp [loopFnAt, Scoped, ScopedArgs]⟩

/-- `loopFnAt oid` satisfies `PromiseWith` for any signature, effect, and callback-signature map. -/
theorem loopFnAt_promiseWith {Ξ : Fam} {e : CallEffects.Effect} {Acc : ArgFam} {Rc R : Fam}
    {cbSig : CallEffects.CbSigMap} {oid n : Nat} {W : WorldT n} :
    CallEffects.PromiseWith Ξ e Acc Rc R n W (loopFnAt oid) cbSig := by
  unfold CallEffects.PromiseWith
  cases hpe : e.poly with
  | none =>
    intro m hm U _ hUadm h hok hloopRef r hrVal _ hrRef args haVal _ _ _
    refine ⟨CallArguments.graphEntry 0 [.num 0] [(.effect ⟨0, none⟩, none)] 0 [] (loopFnAt oid) false none r args,
      .graph hrVal haVal rfl, ?_⟩
    simpa [CallArguments.graphEntry, CallArguments.parameters] using
      loopFnAt_goto_safe (oid := oid) m U hUadm hok hrRef hloopRef
  | some pe =>
    intro cbSigs _ m hm U _ hUadm h hok hloopRef r hrVal _ hrRef args haVal _ _ _ _ _ _ _
    refine ⟨CallArguments.graphEntry 0 [.num 0] [(.effect ⟨0, none⟩, none)] 0 [] (loopFnAt oid) false none r args,
      .graph hrVal haVal rfl, ?_⟩
    simpa [CallArguments.graphEntry, CallArguments.parameters] using
      loopFnAt_goto_safe (oid := oid) m U hUadm hok hrRef hloopRef

/-- `loopFnAt oid` inhabits `meaning G S` whenever `hasArrsClause G S = true`. -/
theorem loopFnAt_meaning {ι : Type} [DecidableEq ι] {G : NormalGraph ι} {S : Ty ι}
    (harr : PolyCalls.hasArrsClause G S = true) (oid n : Nat) (W : WorldT n) :
    meaning G S n W (loopFnAt oid) := by
  simp only [PolyCalls.hasArrsClause, List.any_eq_true, Bool.and_eq_true] at harr
  obtain ⟨i, hiS, hplain, c, hcG, hcarr⟩ := harr
  cases c with
  | arrs L S' =>
    refine ⟨i, hiS, ?_⟩
    change normalDenote G i n W (loopFnAt oid)
    rw [show normalDenote G i n W (loopFnAt oid) ↔ setSem (clauseSem G) (G.clauses i) n W (loopFnAt oid) from
      mixed_unfold_plain G.env hplain n W (loopFnAt oid)]
    refine ⟨.arrs L S', hcG, ⟨⟨loopFnAt_invocable oid, fun _ _ => loopFnAt_promiseWith⟩,
      ⟨loopFnAt_invocable oid, fun _ _ => loopFnAt_promiseWith⟩⟩, ?_⟩
    unfold builtinInvariant
    cases G.builtins <;> simp [Clause.carriesInvariant]
  | _ => cases hcarr

/-- Replace any callable object value (`.objAt _ cc oid` with `cc ≠ .absent`)
with `loopFnAt oid`; leave non-callable values (`undefined`, `null`, primitives,
plain objects) unchanged. -/
def maskVal : Val → Val
  | .objAt fs .absent oid => .objAt fs .absent oid
  | .objAt _ _ oid => loopFnAt oid
  | v => v

/-- Mask every slot in `S` via `maskVal`; leave all other slots unchanged. -/
def maskScoped (S : List Nat) (ρ : Env) : Env :=
  fun x => if S.contains x then maskVal (ρ x) else ρ x

theorem maskScoped_not_mem {S : List Nat} {ρ : Env} {x : Nat} (hx : S.contains x = false) :
    maskScoped S ρ x = ρ x := by
  simp only [maskScoped, hx, Bool.false_eq_true, ↓reduceIte]

theorem maskScoped_nil (ρ : Env) : maskScoped [] ρ = ρ := by
  funext x; simp [maskScoped]

theorem maskVal_isVal {v : Val} (hv : isVal v = true) : isVal (maskVal v) = true := by
  cases v with
  | objAt fs cc oid =>
    cases cc <;> simp [maskVal, loopFnAt, isVal]
  | _ => exact hv

theorem maskVal_scoped {v : Val} (hs : Scoped 0 v) : Scoped 0 (maskVal v) := by
  cases v with
  | objAt fs cc oid =>
    cases cc with
    | absent => exact hs
    | _ => simp [maskVal, loopFnAt, Scoped, ScopedArgs]
  | _ => exact hs

theorem maskVal_refsOk {n : Nat} {W : WorldT n} {v : Val} (hr : RefsOk W v) :
    RefsOk W (maskVal v) := by
  cases v with
  | objAt fs cc oid =>
    cases cc with
    | absent => exact hr
    | _ =>
      intro ref hmem
      simp only [maskVal, loopFnAt, refs, refsArgs, objRefs, List.append_nil, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      apply hr (.ident oid)
      simp [refs, objRefs]
  | _ => exact hr

theorem rootsOk_maskScoped {n : Nat} {W : WorldT n} {S : List Nat} {ρ : Env}
    (hρ : RootsOk W ρ) : RootsOk W (maskScoped S ρ) := by
  intro x
  simp only [maskScoped]
  split
  · exact maskVal_refsOk (hρ x)
  · exact hρ x

theorem maskVal_noPriv {Priv : Nat → Prop} {v : Val} (hnp : Confinement.NoPriv Priv v) :
    Confinement.NoPriv Priv (maskVal v) := by
  cases v with
  | objAt fs cc oid =>
    cases cc with
    | absent => exact hnp
    | _ =>
      refine (PolyCalls.noPrivRef_iff_noPriv (by simp [maskVal, loopFnAt, isVal])).mp ?_
      intro x hx l hdl
      simp only [maskVal, loopFnAt, CallEffects.tmVals, CallEffects.tmValsArgs,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      simp [CallEffects.valDirectLoc] at hdl
  | _ => exact hnp

theorem maskVal_directOldPublic {k₀ : Nat} {W₀ : WorldT k₀} {h₀ : Heap} {v : Val}
    (hdp : ModuleOwnership.DirectOldPublic W₀ h₀ v) :
    ModuleOwnership.DirectOldPublic W₀ h₀ (maskVal v) := by
  cases v with
  | objAt fs cc oid =>
    cases cc with
    | absent => exact hdp
    | _ =>
      exact ⟨by simp [maskVal, loopFnAt, Footprints.fieldsOf],
             by simp [maskVal, loopFnAt, HeapKnowledge.descriptorSpine],
             by simp [maskVal, loopFnAt, spineEntries]⟩
  | _ => exact hdp

theorem maskVal_ne_undef_iff {v : Val} : maskVal v ≠ .undef ↔ v ≠ .undef := by
  cases v with
  | objAt fs cc oid => cases cc <;> simp [maskVal, loopFnAt]
  | _ => rfl

theorem maskVal_ne_nul_iff {v : Val} : maskVal v ≠ .nul ↔ v ≠ .nul := by
  cases v with
  | objAt fs cc oid => cases cc <;> simp [maskVal, loopFnAt]
  | _ => rfl

/-- Tags whose `tagHoldsIn` result is invariant under `maskVal` (all nullish,
truthiness, and primitive-type/literal tests). -/
def tagSafeForMask : Tag → Bool
  | .isNul | .isUndef | .isNullish | .truthy | .isBool | .isNum | .numEq _
  | .isStr | .strEq _ | .boolEq _ | .bigintEq _ | .isBigint | .isSymbol => true
  | _ => false

theorem maskVal_tagHoldsIn {h : Heap} {t : Tag} {v : Val} (hs : tagSafeForMask t = true) :
    tagHoldsIn h t (maskVal v) = tagHoldsIn h t v := by
  cases v with
  | objAt fs cc oid =>
    cases cc with
    | absent => rfl
    | _ =>
      cases t <;> simp [tagSafeForMask] at hs
      all_goals simp [maskVal, tagHoldsIn, tagHolds, loopFnAt]
  | _ => rfl

/-- Semantic invariant on scoped slots at CFG node `l`: every slot in
`st.at l` holds a scoped value (`isVal = true`, `Scoped 0`). -/
def ScopedSlotsAt (st : ScopedTable) (l : Nat) (ρ : Env) : Prop :=
  ∀ x ∈ st.at l, isVal (ρ x) = true ∧ Scoped 0 (ρ x)

/-- Convert a `ScopedArg` at a plain `.arrs` type into `meaning G T n W (maskVal v)`. -/
theorem maskVal_meaning_of_scopedArg {ι : Type} [DecidableEq ι] {G : NormalGraph ι} {T : Ty ι}
    {n : Nat} {W : WorldT n} {v : Val}
    (harr : PolyCalls.hasArrsClause G T = true)
    (hsa : CallEffects.ScopedArg (meaning G T) n W v) :
    meaning G T n W (maskVal v) := by
  rcases hsa with hmem | ⟨_, _, fs, cc, oid, rfl, hne⟩
  · cases v with
    | objAt fs cc oid =>
      cases cc with
      | absent => exact hmem
      | _ => exact loopFnAt_meaning harr oid n W
    | _ => exact hmem
  · cases cc with
    | absent => exact absurd rfl hne
    | _ => exact loopFnAt_meaning harr oid n W

/-- `ScopedArg` always provides `isVal v = true ∧ Scoped 0 v`. -/
theorem scopedArg_val_scoped {ι : Type} [DecidableEq ι] {G : NormalGraph ι} {T : Ty ι}
    {n : Nat} {W : WorldT n} {v : Val}
    (hsa : CallEffects.ScopedArg (meaning G T) n W v) :
    isVal v = true ∧ Scoped 0 v := by
  rcases hsa with hmem | ⟨_, hsc, fs, cc, oid, rfl, _⟩
  · exact meaning_value hmem
  · exact ⟨by simp [isVal], hsc⟩

/-- Lift `LocalConfinement.ConfinedWith` from real `ρ` to `maskScoped S ρ` when
`S` is disjoint from `owned`, `ownedArr`, `ownedSpines`. -/
theorem confinedWith_maskScoped {conf : LocalConfinement.Table} {widthFn : Nat → Nat}
    {l : Nat} {S : List Nat} {ρ : Env} {h₀_len : Nat} {h : Heap} {Priv : Nat → Prop}
    (hdisj_o : (conf.at l).owned.all (!S.contains ·) = true)
    (hdisj_a : (conf.at l).ownedArr.all (!S.contains ·) = true)
    (hdisj_s : (conf.at l).ownedSpines.all (!S.contains ·) = true)
    (hcf : LocalConfinement.ConfinedWith conf widthFn l ρ h₀_len h Priv) :
    LocalConfinement.ConfinedWith conf widthFn l (maskScoped S ρ) h₀_len h Priv := by
  obtain ⟨hbd, hcl, hof, hoa, hos, hhl⟩ := hcf
  have hnot_o : ∀ x ∈ (conf.at l).owned, maskScoped S ρ x = ρ x := fun x hx =>
    maskScoped_not_mem (Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp hdisj_o x hx))
  have hnot_a : ∀ x ∈ (conf.at l).ownedArr, maskScoped S ρ x = ρ x := fun x hx =>
    maskScoped_not_mem (Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp hdisj_a x hx))
  have hnot_s : ∀ x ∈ (conf.at l).ownedSpines, maskScoped S ρ x = ρ x := fun x hx =>
    maskScoped_not_mem (Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp hdisj_s x hx))
  refine ⟨hbd, hcl, ?_, ?_, ?_, ?_⟩
  · intro x hx loc hloc
    rw [hnot_o x hx] at hloc
    exact hof x hx loc hloc
  · intro x hx
    rw [hnot_a x hx]
    exact hoa x hx
  · intro x hx
    rw [hnot_s x hx]
    exact hos x hx
  · intro y hy hnh
    simp only [maskScoped]
    split
    · exact maskVal_noPriv (hhl y hy hnh)
    · exact hhl y hy hnh

/-- Lift `LocalConfinement.OldPublicAt` from real `ρ` to `maskScoped S ρ` when
`S` is disjoint from `freshFields`. -/
theorem oldPublicAt_maskScoped {k₀ : Nat} {conf : LocalConfinement.Table} {l : Nat}
    {S : List Nat} {ρ : Env} {W₀ : WorldT k₀} {h₀ h : Heap}
    (hdisj_f : (conf.at l).freshFields.all (!S.contains ·) = true)
    (hold : LocalConfinement.OldPublicAt conf l ρ W₀ h₀ h) :
    LocalConfinement.OldPublicAt conf l (maskScoped S ρ) W₀ h₀ h := by
  obtain ⟨hpub, hff⟩ := hold
  refine ⟨fun hne => ?_, fun x hx fk loc hfl => ?_⟩
  · obtain ⟨hcl, hdir⟩ := hpub hne
    refine ⟨hcl, fun x hx => ?_⟩
    simp only [maskScoped]
    split
    · exact maskVal_directOldPublic (hdir x hx)
    · exact hdir x hx
  · have hns : S.contains x = false :=
      Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp hdisj_f x hx)
    rw [maskScoped_not_mem hns] at hfl
    exact hff x hx fk loc hfl

theorem directPublicAt_maskScoped {k₀ : Nat} {conf : LocalConfinement.Table} {l : Nat}
    {S : List Nat} {ρ : Env} {W₀ : WorldT k₀} {h₀ : Heap}
    (hdir : LocalConfinement.DirectPublicAt conf l ρ W₀ h₀) :
    LocalConfinement.DirectPublicAt conf l (maskScoped S ρ) W₀ h₀ := by
  intro hne
  obtain ⟨hcl, hd⟩ := hdir hne
  refine ⟨hcl, fun x hx => ?_⟩
  simp only [maskScoped]
  split
  · exact maskVal_directOldPublic (hd x hx)
  · exact hd x hx

/-- An inert type (`LocalConfinement.inertTy`) never contains `.objAt`, so if
`maskVal v` inhabits an inert type then `v = maskVal v` and `v` is inert. -/
theorem inertTy_maskVal {ι : Type} [DecidableEq ι] {G : NormalGraph ι} {A : Ty ι}
    {n : Nat} {W : WorldT n} {v : Val}
    (hi : LocalConfinement.inertTy G A = true) (hv : meaning G A n W (maskVal v)) :
    TolerantFrames.Reach.Inert TolerantFrames.Reach.allC v ∧ v = maskVal v := by
  have hnot_obj : ∀ {fs cc oid}, ¬ meaning G A n W (.objAt fs cc oid) := by
    intro fs cc oid hm
    simp only [LocalConfinement.inertTy, Bool.and_eq_true, List.all_eq_true] at hi
    obtain ⟨hplain, hall⟩ := hi
    obtain ⟨c, hcm, hsem⟩ := (PositiveRules.expand_sem G A hplain n W (.objAt fs cc oid)).mp hm
    have hc := hall c hcm
    replace hsem := hsem.1
    cases c <;> simp only [LocalConfinement.inertClause, reduceCtorEq] at hc
    case nul => simp [PositiveNormalization.semWithArgsWith, nulT] at hsem
    case bool => simp [PositiveNormalization.semWithArgsWith, boolT] at hsem
    case boolLit b => cases b <;> simp [PositiveNormalization.semWithArgsWith] at hsem
    case num => simp [PositiveNormalization.semWithArgsWith, numT] at hsem
    case numLit _ => simp [PositiveNormalization.semWithArgsWith] at hsem
    case undef => simp [PositiveNormalization.semWithArgsWith, undefT] at hsem
    case str => simp [PositiveNormalization.semWithArgsWith, strT] at hsem
    case strLit _ => simp [PositiveNormalization.semWithArgsWith] at hsem
    case bigint => simp [PositiveNormalization.semWithArgsWith, bigintT] at hsem
    case symbol => simp [PositiveNormalization.semWithArgsWith, symbolT] at hsem
    case bigintLit _ => simp [PositiveNormalization.semWithArgsWith] at hsem
    case symbolLit _ => simp [PositiveNormalization.semWithArgsWith] at hsem
    case numIn _ => simp [PositiveNormalization.semWithArgsWith] at hsem
    case strIn _ => simp [PositiveNormalization.semWithArgsWith] at hsem
    case int => simp [PositiveNormalization.semWithArgsWith, PositiveNormalization.intT] at hsem
  cases v with
  | objAt fs cc oid =>
    cases cc with
    | absent => exact False.elim (hnot_obj hv)
    | bound _ _ _ | graph _ _ _ _ _ _ _ _ | view _ _ _ => exact False.elim (hnot_obj hv)
  | _ => exact ⟨LocalConfinement.inertTy_sound hi hv, rfl⟩

/-- `SafePostExcV` for a scoped closure allocation (`isScopedMake G c node = true`):
evaluates in 1 step (`Step.makeFields`) to a fresh closure `v` whose masked image
`maskVal v = loopFnAt oid` inhabits `meaning G c.type`, extending the heap as a prefix. -/
theorem isScopedMake_step_safe {ι : Type} [DecidableEq ι] {G : NormalGraph ι}
    {c : PointClaim ι} {node : Node} {ρ : Env} {n : Nat} {W : WorldT n} {h : Heap}
    (hmk : PolyCalls.isScopedMake G c node = true)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hw : WorldAdm W) (hh : HeapOk n W h)
    (href : RefsOk W (instantiate 0 ρ node.expression)) :
    SafePostExcV (excOf G) (fun k U v => isVal v = true ∧ Scoped 0 v ∧ meaning G c.type k U (maskVal v))
      (fun _ _ h' _ => h.IsPrefix h')
      (fun _ _ _ _ => False) n W h (instantiate 0 ρ node.expression) := by
  unfold PolyCalls.isScopedMake at hmk
  cases hex : node.expression with
  | makeAt cc ns xs =>
    cases cc with
    | graph ar E K st caps kd rst comp =>
      cases kd with
      | call =>
        cases rst with
        | false =>
          rw [hex] at hmk href
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            bne_iff_ne, Bool.or_eq_true] at hmk
          obtain ⟨⟨⟨⟨hlen_ns, hno_sp⟩, hxs_nu⟩, _⟩, harrs⟩ := hmk
          have hxs_inst : instantiateArgs 0 ρ xs = xs := by
            have hgen : ∀ ys : List Tm, (∀ x ∈ ys, x = .nul ∨ x = .undef) → instantiateArgs 0 ρ ys = ys := by
              intro ys hys
              induction ys with
              | nil => rfl
              | cons x rest ih =>
                have hx := hys x (by simp)
                have hr := ih (fun y hy => hys y (List.mem_cons_of_mem _ hy))
                rcases hx with rfl | rfl <;>
                  simp only [instantiateArgs, instantiate, hr]
            exact hgen xs hxs_nu
          have hxs_val : ∀ x ∈ xs, isVal x = true := fun x hx => by
            rcases hxs_nu x hx with rfl | rfl <;> rfl
          have hxs_src : ∀ x ∈ xs, isSourceVal x = true := fun x hx => by
            rcases hxs_nu x hx with rfl | rfl <;> rfl
          have hinst_eq : instantiate 0 ρ (.makeAt (.graph ar E K st caps .call false comp) ns xs) =
              .makeAt (.graph ar E K st (instantiateArgs 0 ρ caps) .call false comp) ns xs := by
            simp only [instantiate, hxs_inst]
          cases n with
          | zero => exact href
          | succ n' =>
            rw [hinst_eq] at href ⊢
            refine ⟨href, .inr ?_⟩
            let W' := trunc n' (Nat.le_succ n') W
            have hW'_adm : WorldAdm W' := WorldAdm_trunc _ hw
            have hW'_ok : HeapOk n' W' h := HeapOk_trunc _ W h hh
            have href' : RefsOk W' (.makeAt (.graph ar E K st (instantiateArgs 0 ρ caps) .call false comp) ns xs) :=
              RefsOk_trunc _ href
            let vCtr : Ctr n' := fun _ _ _ u => isVal u = true
            have hvCtr_adm : CtrAdm vCtr := ⟨fun _ _ _ _ _ _ hv => hv, fun _ _ _ _ hv => hv⟩
            let es : List (Role × Ctr n') :=
              Kinds.objectEntries (ns.map .field) (List.replicate ns.length vCtr)
            let U : WorldT n' := appendWs W' es
            have hxt : WExt W' U := WExt_appendWs W' es
            have hadmE : ∀ e ∈ es, CtrAdm e.2 := by
              intro e he
              simp only [es, Kinds.objectEntries] at he
              rw [List.zip_append (by simp)] at he
              rcases List.mem_append.mp he with h1 | h2
              · have := (List.of_mem_zip h1).2
                rw [List.mem_replicate] at this
                rw [this.2]; exact hvCtr_adm
              · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at h2
                rw [h2]; exact Kinds.idCtr_adm
            have hcanE : ∀ e ∈ es, ∀ f N buf, e.1.base = .spine (.view f N buf) → CanonicalView e.2 f N buf := by
              intro e he f N buf hbase
              simp only [es, Kinds.objectEntries] at he
              rw [List.zip_append (by simp)] at he
              rcases List.mem_append.mp he with h1 | h2
              · have hmem1 := (List.of_mem_zip h1).1
                obtain ⟨k, _, hk⟩ := List.mem_map.mp hmem1
                rw [← hk] at hbase; cases hbase
              · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at h2
                rw [h2] at hbase; cases hbase
            have hU_adm : WorldAdm U := WorldAdm_appendWs hW'_adm hadmE hcanE
            obtain ⟨hshU, hobjRef⟩ := Kinds.objectLiteral_shaped
              (c := .graph ar E K st (instantiateArgs 0 ρ caps) .call false comp)
              (ns := ns) (vs := xs) (List.replicate ns.length vCtr)
              (by simpa using hW'_ok.1.1) hW'_ok.2 (by simp) hlen_ns href' hno_sp hxs_src
            have hU_ok : HeapOk n' U (h ++ xs ++ [.nul]) := by
              have hme := HeapMeets_appendWs (es := es) (vs := xs ++ [.nul]) hW'_ok.1 hW'_adm hadmE
                (by simp [es, Kinds.objectEntries, hlen_ns])
                (fun i ctr u hc hu j hj => by
                  have hsnd : es.map Prod.snd = List.replicate ns.length vCtr ++ [Kinds.idCtr] := by
                    simp only [es, Kinds.objectEntries]
                    rw [List.zip_append (by simp), List.map_append,
                        List.map_snd_zip (by simp)]
                    simp
                  rw [hsnd] at hc
                  by_cases hi : i < ns.length
                  · rw [List.getElem?_append_left (by simp [hi])] at hc
                    rw [List.getElem?_append_left (by omega)] at hu
                    simp only [List.getElem?_replicate, hi, ↓reduceIte, Option.some.injEq] at hc
                    subst hc
                    exact hxs_val u (List.mem_of_getElem? hu)
                  · rw [List.getElem?_append_right (by simp; omega)] at hc
                    rw [List.getElem?_append_right (by omega)] at hu
                    have hi0 : i - ns.length = 0 := by
                      have hlt := (List.getElem?_eq_some_iff.mp hu).1
                      simp at hlt; omega
                    simp only [List.length_replicate, hi0, List.getElem?_cons_zero, Option.some.injEq] at hc
                    rw [show i - xs.length = 0 by omega] at hu
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
                    subst hc hu; rfl)
              exact ⟨by rw [List.append_assoc]; exact hme, hshU⟩
            have hstep : Step h (.makeAt (.graph ar E K st (instantiateArgs 0 ρ caps) .call false comp) ns xs)
                (h ++ xs ++ [.nul])
                (.objAt (slots h.length ns) (.graph ar E K st (instantiateArgs 0 ρ caps) .call false comp) (h.length + xs.length)) :=
              .makeFields hxs_val hlen_ns
            have hsc_val : Scoped 0 (.objAt (slots h.length ns) (.graph ar E K st (instantiateArgs 0 ρ caps) .call false comp) (h.length + xs.length)) := by
              have hsc_inst := TolerantFrames.Reach.instantiate_scoped hscoped
                (.makeAt (.graph ar E K st caps .call false comp) ns xs) 0
              rw [hinst_eq] at hsc_inst
              simpa [Scoped] using hsc_inst.1
            have hmean : meaning G c.type n' U
                (maskVal (.objAt (slots h.length ns) (.graph ar E K st (instantiateArgs 0 ρ caps) .call false comp) (h.length + xs.length))) := by
              simp only [maskVal]
              exact loopFnAt_meaning harrs (h.length + xs.length) n' U
            refine ⟨U, h ++ xs ++ [.nul],
              .objAt (slots h.length ns) (.graph ar E K st (instantiateArgs 0 ρ caps) .call false comp) (h.length + xs.length),
              hxt, hU_adm, hstep, hU_ok, ?_⟩
            cases n' with
            | zero => exact hobjRef
            | succ n'' =>
              refine ⟨hobjRef, .inl (.inl ⟨rfl, ⟨rfl, hsc_val, hmean⟩, ?_⟩)⟩
              exact ⟨xs ++ [.nul], by rw [List.append_assoc]⟩
        | true => rw [hex] at hmk; cases hmk
      | _ => rw [hex] at hmk; cases hmk
    | _ => rw [hex] at hmk; cases hmk
  | _ => rw [hex] at hmk; cases hmk

end Mask

/-! ## Section 2: Re-rooting `IndexFact`s (`Callback-Pre`) -/

section Reroot

/-- Re-root a quantified bound variable along `root : slot ↦ (newSlot, fieldPrefix)`. -/
def rerootBound (root : Nat → Option (Nat × List String)) : HeapKnowledge.Bound → Option HeapKnowledge.Bound
  | .index => some .index
  | .elem => some .elem
  | .offset d => some (.offset d)
  | .project k p => some (.project k p)
  | .parallel s p sh k ep => do
    let (s', pre) ← root s
    pure (.parallel s' (pre ++ p) (← sh.reroot root root) k ep)
  | .free t => (t.reroot root root).map .free

/-- Re-root a quantified element-guard target along `root`. -/
def rerootElemTarget (root : Nat → Option (Nat × List String)) : HeapKnowledge.ElemTarget → Option HeapKnowledge.ElemTarget
  | .self ep => some (.self ep)
  | .parallel s p sh ep => do
    let (s', pre) ← root s
    pure (.parallel s' (pre ++ p) (← sh.reroot root root) ep)

/-- Re-root a quantified body clause along `root`. -/
def rerootBodyClause (root : Nat → Option (Nat × List String)) : HeapKnowledge.BodyClause → Option HeapKnowledge.BodyClause
  | .clause c => (c.mapVars (rerootBound root)).map .clause
  | .guarded t g b => do pure (.guarded (← rerootElemTarget root t) g (← rerootBodyClause root b))
  | .either a b => do pure (.either (← rerootBodyClause root a) (← rerootBodyClause root b))

/-- Re-root an `IndexFact` along `root : slot ↦ (newSlot, fieldPrefix)` (rule
`Callback-Pre`): terms, guarded paths, quantified arrays, and separation paths
prepend `fieldPrefix`; slot-only facts require an empty prefix. -/
def rerootFact (root : Nat → Option (Nat × List String)) : HeapKnowledge.IndexFact → Option HeapKnowledge.IndexFact
  | .index k => do let (s, p) ← root k; if p.isEmpty then pure (.index s) else none
  | .length x n => do
    let (x', px) ← root x; let (n', pn) ← root n
    if px.isEmpty && pn.isEmpty then pure (.length x' n') else none
  | .bound x k st => do
    let (x', px) ← root x; let (k', pk) ← root k
    if px.isEmpty && pk.isEmpty then pure (.bound x' k' st) else none
  | .int k => do let (s, p) ← root k; if p.isEmpty then pure (.int s) else none
  | .pastSafe k => do let (s, p) ← root k; if p.isEmpty then pure (.pastSafe s) else none
  | .linear F => (F.mapVars (HeapKnowledge.Term.reroot root root)).map .linear
  | .either A B => do pure (.either (← rerootFact root A) (← rerootFact root B))
  | .guarded s p t B => do
    let (s', pre) ← root s
    pure (.guarded s' (pre ++ p) t (← rerootFact root B))
  | .element v x k => do
    let (v', pv) ← root v; let (x', px) ← root x
    if pv.isEmpty && px.isEmpty then pure (.element v' x' (← k.reroot root root)) else none
  | .fieldRead v o fld => do
    let (v', pv) ← root v; let (o', po) ← root o
    if pv.isEmpty && po.isEmpty then pure (.fieldRead v' o' fld) else none
  | .every s p start stop body => do
    let (s', pre) ← root s
    pure (.every s' (pre ++ p) (← start.reroot root root) (← stop.reroot root root)
      (← body.mapM (rerootBodyClause root)))
  | .atIndex s p idx guard body => do
    let (s', pre) ← root s
    pure (.atIndex s' (pre ++ p) (← idx.reroot root root) guard (← body.mapVars (rerootBound root)))
  | .apart a p b q => do
    let (a', pa) ← root a; let (b', pb) ← root b
    pure (.apart a' (pa ++ p) b' (pb ++ q))
  | .spineApart a p b q => do
    let (a', pa) ← root a; let (b', pb) ← root b
    pure (.spineApart a' (pa ++ p) b' (pb ++ q))
  | .elemSpineApart a p b q => do
    let (a', pa) ← root a; let (b', pb) ← root b
    pure (.elemSpineApart a' (pa ++ p) b' (pb ++ q))
  | .bufferApart a p b q => do
    let (a', pa) ← root a; let (b', pb) ← root b
    pure (.bufferApart a' (pa ++ p) b' (pb ++ q))
  | .same a b => do
    let (a', pa) ← root a; let (b', pb) ← root b
    if pa.isEmpty && pb.isEmpty then pure (.same a' b') else none

theorem readPath_append {h : Heap} :
    ∀ {p q : List String} {u v : Val},
      HeapKnowledge.readPath h u p = some v →
      HeapKnowledge.readPath h u (p ++ q) = HeapKnowledge.readPath h v q
  | [], _, _, _, hp => by simp only [HeapKnowledge.readPath, Option.some.injEq] at hp; subst hp; rfl
  | f :: p, q, u, v, hp => by
    cases u with
    | objAt fs c oid =>
      simp only [List.cons_append, HeapKnowledge.readPath] at hp ⊢
      cases hl : fs.lookup (.str f) with
      | none => simp only [hl] at hp; cases hp
      | some l =>
        simp only [hl] at hp ⊢
        cases hv : h[l]? with
        | none => simp only [hv] at hp; cases hp
        | some w =>
          simp only [hv] at hp ⊢
          exact readPath_append hp
    | _ => simp [HeapKnowledge.readPath] at hp

theorem readGuard_append {h : Heap} :
    ∀ {p q : List String} {u v : Val},
      HeapKnowledge.readPath h u p = some v →
      HeapKnowledge.readGuard h u (p ++ q) = HeapKnowledge.readGuard h v q
  | [], _, _, _, hp => by simp only [HeapKnowledge.readPath, Option.some.injEq] at hp; subst hp; rfl
  | f :: p, q, u, v, hp => by
    cases u with
    | objAt fs c oid =>
      simp only [List.cons_append, HeapKnowledge.readPath, HeapKnowledge.readGuard] at hp ⊢
      cases hl : fs.lookup (.str f) with
      | none => simp only [hl] at hp; cases hp
      | some l =>
        simp only [hl] at hp ⊢
        cases hv : h[l]? with
        | none => simp only [hv] at hp; cases hp
        | some w =>
          simp only [hv] at hp ⊢
          exact readGuard_append hp
    | _ => simp [HeapKnowledge.readPath] at hp

private theorem termValue_reroot {root : Nat → Option (Nat × List String)} {ρ ρ' : Env} {h : Heap}
    (hroot : ∀ s s' p, root s = some (s', p) → HeapKnowledge.readPath h (ρ' s') p = some (ρ s))
    {t t' : HeapKnowledge.Term} (hr : t.reroot root root = some t') :
    HeapKnowledge.termValue ⟨ρ', h⟩ ρ' h t' = HeapKnowledge.termValue ⟨ρ, h⟩ ρ h t := by
  unfold HeapKnowledge.Term.reroot at hr
  simp only [Option.map_eq_some_iff] at hr
  obtain ⟨⟨s', pre⟩, hrt, rfl⟩ := hr
  have hrt' : root t.slot = some (s', pre) := by cases t.atEntry <;> simpa using hrt
  have hp := hroot t.slot s' pre hrt'
  cases ha : t.atEntry <;> simp only [HeapKnowledge.termValue, ha, Bool.false_eq_true, ↓reduceIte,
    HeapKnowledge.termAt, readPath_append hp]

private theorem form_mapVars_reroot {root : Nat → Option (Nat × List String)} {ρ ρ' : Env} {h : Heap}
    (hroot : ∀ s s' p, root s = some (s', p) → HeapKnowledge.readPath h (ρ' s') p = some (ρ s)) :
    ∀ {F F' : Linear.Form HeapKnowledge.Term},
      F.mapM (fun p => (p.1.reroot root root).map (·, p.2)) = some F' →
      Linear.Form.eval (HeapKnowledge.termValuation ⟨ρ', h⟩ ρ' h) F' =
        Linear.Form.eval (HeapKnowledge.termValuation ⟨ρ, h⟩ ρ h) F ∧
      (∀ t' ∈ F'.map (·.1), ∃ t ∈ F.map (·.1),
        HeapKnowledge.termValue ⟨ρ', h⟩ ρ' h t' = HeapKnowledge.termValue ⟨ρ, h⟩ ρ h t) ∧
      (F'.all fun p => (HeapKnowledge.termValue ⟨ρ', h⟩ ρ' h p.1).isSome) =
        (F.all fun p => (HeapKnowledge.termValue ⟨ρ, h⟩ ρ h p.1).isSome) := by
  intro F
  induction F with
  | nil =>
    intro F' hF
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hF
    subst hF; exact ⟨rfl, by simp, rfl⟩
  | cons p rest ih =>
    intro F' hF
    obtain ⟨t, c⟩ := p
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hF
    obtain ⟨⟨t', c'⟩, ⟨t'', htr, htc⟩, rest', hrest, rfl⟩ := hF
    cases htc
    obtain ⟨he, hv, hall⟩ := ih hrest
    have htv := termValue_reroot hroot htr
    refine ⟨?_, ?_, ?_⟩
    · simp only [Linear.Form.eval, HeapKnowledge.termValuation, htv, he]
    · intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨t, by simp, htv⟩
      · obtain ⟨y, hy, hyx⟩ := hv x hx
        exact ⟨y, by simp [hy], hyx⟩
    · simp only [List.all_cons, htv, hall]

private theorem indexShift_reroot {root : Nat → Option (Nat × List String)} {ρ ρ' : Env} {h : Heap}
    (hroot : ∀ s s' p, root s = some (s', p) → HeapKnowledge.readPath h (ρ' s') p = some (ρ s))
    {sh sh' : HeapKnowledge.IndexShift} (hr : sh.reroot root root = some sh') {i : Nat} :
    sh'.eval ⟨ρ', h⟩ ρ' h i = sh.eval ⟨ρ, h⟩ ρ h i := by
  unfold HeapKnowledge.IndexShift.reroot at hr
  simp only [Option.map_eq_some_iff] at hr
  obtain ⟨ts', hts', rfl⟩ := hr
  obtain ⟨he, _, hall⟩ := form_mapVars_reroot hroot hts'
  simp only [HeapKnowledge.IndexShift.eval, he, hall]

private theorem indexBound_reroot {root : Nat → Option (Nat × List String)} {ρ ρ' : Env} {h : Heap}
    (hroot : ∀ s s' p, root s = some (s', p) → HeapKnowledge.readPath h (ρ' s') p = some (ρ s))
    {b b' : HeapKnowledge.IndexBound} (hr : b.reroot root root = some b') :
    b'.eval ⟨ρ', h⟩ ρ' h = b.eval ⟨ρ, h⟩ ρ h := by
  cases hb : b.base with
  | none =>
    simp only [HeapKnowledge.IndexBound.reroot, hb, Option.some.injEq] at hr
    subst hr; simp [HeapKnowledge.IndexBound.eval, hb]
  | some t =>
    simp only [HeapKnowledge.IndexBound.reroot, hb, Option.map_eq_some_iff] at hr
    obtain ⟨t', ht', rfl⟩ := hr
    simp only [HeapKnowledge.IndexBound.eval, hb, termValue_reroot hroot ht']

private theorem rerootBound_sound {root : Nat → Option (Nat × List String)} {ρ ρ' : Env} {h : Heap}
    (hroot : ∀ s s' p, root s = some (s', p) → HeapKnowledge.readPath h (ρ' s') p = some (ρ s))
    {ls : List (Option Nat)} {i : Nat} {b b' : HeapKnowledge.Bound}
    (hr : rerootBound root b = some b') :
    HeapKnowledge.boundValue ⟨ρ', h⟩ ρ' h ls i b' = HeapKnowledge.boundValue ⟨ρ, h⟩ ρ h ls i b := by
  cases b with
  | index | elem | offset _ | project _ _ =>
    simp only [rerootBound, Option.some.injEq] at hr; subst hr; rfl
  | parallel s p sh k ep =>
    simp only [rerootBound, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨s', pre⟩, hrs, sh', hsh, rfl⟩ := hr
    have hp := hroot s s' pre hrs
    simp only [HeapKnowledge.boundValue, readPath_append hp, indexShift_reroot hroot hsh,
      HeapKnowledge.termValue, Bool.false_eq_true, ↓reduceIte]
  | free t =>
    simp only [rerootBound, Option.map_eq_some_iff] at hr
    obtain ⟨t', ht', rfl⟩ := hr
    exact termValue_reroot hroot ht'

private theorem rerootElemTarget_sound {root : Nat → Option (Nat × List String)} {ρ ρ' : Env} {h : Heap}
    (hroot : ∀ s s' p, root s = some (s', p) → HeapKnowledge.readPath h (ρ' s') p = some (ρ s))
    {ls : List (Option Nat)} {i : Nat} {t t' : HeapKnowledge.ElemTarget}
    (hr : rerootElemTarget root t = some t') :
    t'.read ⟨ρ', h⟩ ρ' h ls i = t.read ⟨ρ, h⟩ ρ h ls i := by
  cases t with
  | self ep =>
    simp only [rerootElemTarget, Option.some.injEq] at hr; subst hr; rfl
  | parallel s p sh ep =>
    simp only [rerootElemTarget, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨s', pre⟩, hrs, sh', hsh, rfl⟩ := hr
    have hp := hroot s s' pre hrs
    simp only [HeapKnowledge.ElemTarget.read, readPath_append hp, indexShift_reroot hroot hsh]

private theorem rerootElemTarget_ownElement {root : Nat → Option (Nat × List String)}
    {t t' : HeapKnowledge.ElemTarget} (hr : rerootElemTarget root t = some t') :
    t'.ownElement = t.ownElement := by
  cases t with
  | self ep =>
    simp only [rerootElemTarget, Option.some.injEq] at hr; subst hr; rfl
  | parallel s p sh ep =>
    simp only [rerootElemTarget, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨s', pre⟩, _, sh', _, rfl⟩ := hr
    rfl

private theorem linearFact_mapVars_sound {α β : Type} {f : α → Option β} {vA : α → Option Int}
    {vB : β → Option Int} (hv : ∀ a b, f a = some b → vB b = vA a)
    {F : Linear.Fact α} {F' : Linear.Fact β} (hm : F.mapVars f = some F') :
    ((∀ b ∈ F'.vars, (vB b).isSome) ∧ F'.Holds (fun b => (vB b).getD 0)) ↔
    ((∀ a ∈ F.vars, (vA a).isSome) ∧ F.Holds (fun a => (vA a).getD 0)) := by
  have hform : ∀ {xs : Linear.Form α} {ys : Linear.Form β},
      Linear.Form.mapVars f xs = some ys →
      Linear.Form.eval (fun b => (vB b).getD 0) ys = Linear.Form.eval (fun a => (vA a).getD 0) xs ∧
      ((∀ b ∈ ys.map (·.1), (vB b).isSome) ↔ (∀ a ∈ xs.map (·.1), (vA a).isSome)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys hy
      simp only [Linear.Form.mapVars, Option.some.injEq] at hy; subst hy
      exact ⟨rfl, by simp⟩
    | cons p rest ih =>
      intro ys hy
      obtain ⟨a, c⟩ := p
      simp only [Linear.Form.mapVars, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hy
      obtain ⟨b, hfb, rest', hrest, rfl⟩ := hy
      obtain ⟨he, ha⟩ := ih hrest
      have hba := hv a b hfb
      refine ⟨by simp only [Linear.Form.eval, hba, he], ?_⟩
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp, hba, ha]
  cases F with
  | le xs d =>
    simp only [Linear.Fact.mapVars, Option.map_eq_some_iff] at hm
    obtain ⟨ys, hys, rfl⟩ := hm
    obtain ⟨he, ha⟩ := hform hys
    change ((∀ b ∈ ys.map (·.1), (vB b).isSome) ∧ Linear.Form.eval (fun b => (vB b).getD 0) ys ≤ d) ↔
           ((∀ a ∈ xs.map (·.1), (vA a).isSome) ∧ Linear.Form.eval (fun a => (vA a).getD 0) xs ≤ d)
    rw [he, ha]
  | ne xs d =>
    simp only [Linear.Fact.mapVars, Option.map_eq_some_iff] at hm
    obtain ⟨ys, hys, rfl⟩ := hm
    obtain ⟨he, ha⟩ := hform hys
    change ((∀ b ∈ ys.map (·.1), (vB b).isSome) ∧ Linear.Form.eval (fun b => (vB b).getD 0) ys ≠ d) ↔
           ((∀ a ∈ xs.map (·.1), (vA a).isSome) ∧ Linear.Form.eval (fun a => (vA a).getD 0) xs ≠ d)
    rw [he, ha]

private theorem linearClause_mapVars_sound {α β : Type} {f : α → Option β} {vA : α → Option Int}
    {vB : β → Option Int} (hv : ∀ a b, f a = some b → vB b = vA a) :
    ∀ {C : HeapKnowledge.LinearClause α} {C' : HeapKnowledge.LinearClause β},
      C.mapVars f = some C' →
      (C'.HoldsAt vB ↔ C.HoldsAt vA) := by
  intro C
  induction C with
  | atom F =>
    intro C' hm
    simp only [HeapKnowledge.LinearClause.mapVars, Option.map_eq_some_iff] at hm
    obtain ⟨F', hF', rfl⟩ := hm
    exact linearFact_mapVars_sound hv hF'
  | either A B ihA ihB =>
    intro C' hm
    simp only [HeapKnowledge.LinearClause.mapVars, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hm
    obtain ⟨A', hA', B', hB', rfl⟩ := hm
    exact or_congr (ihA hA') (ihB hB')

private theorem rerootBodyClause_sound {root : Nat → Option (Nat × List String)} {ρ ρ' : Env} {h : Heap}
    (hroot : ∀ s s' p, root s = some (s', p) → HeapKnowledge.readPath h (ρ' s') p = some (ρ s))
    {ls : List (Option Nat)} {i : Nat} :
    ∀ {B B' : HeapKnowledge.BodyClause},
      rerootBodyClause root B = some B' →
      (B'.HoldsAt ⟨ρ', h⟩ ρ' h ls i ↔ B.HoldsAt ⟨ρ, h⟩ ρ h ls i) := by
  intro B
  induction B with
  | clause C =>
    intro B' hr
    simp only [rerootBodyClause, Option.map_eq_some_iff] at hr
    obtain ⟨C', hC', rfl⟩ := hr
    exact linearClause_mapVars_sound (fun _ _ hrb => rerootBound_sound hroot hrb) hC'
  | guarded t g b ih =>
    intro B' hr
    simp only [rerootBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨t', ht', b', hb', rfl⟩ := hr
    simp only [HeapKnowledge.BodyClause.HoldsAt, rerootElemTarget_sound hroot ht',
      rerootElemTarget_ownElement ht', ih hb']
  | either a b iha ihb =>
    intro B' hr
    simp only [rerootBodyClause, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨a', ha', b', hb', rfl⟩ := hr
    exact or_congr (iha ha') (ihb hb')

/-- **Soundness of `rerootFact`**: whenever `root s = some (s', p)` implies
`readPath h (ρ' s') p = some (ρ s)`, a re-rooted fact holds at `(⟨ρ', h⟩, ρ', h)`
iff the original fact holds at `(⟨ρ, h⟩, ρ, h)`. -/
theorem rerootFact_sound {root : Nat → Option (Nat × List String)} {ρ ρ' : Env} {h : Heap}
    (hroot : ∀ s s' p, root s = some (s', p) → HeapKnowledge.readPath h (ρ' s') p = some (ρ s)) :
    ∀ {F F' : HeapKnowledge.IndexFact},
      rerootFact root F = some F' →
      (F'.HoldsAt ⟨ρ', h⟩ ρ' h ↔ F.HoldsAt ⟨ρ, h⟩ ρ h) := by
  have hnil : ∀ s s', root s = some (s', []) → ρ' s' = ρ s := fun s s' hr => by
    have hp := hroot s s' [] hr
    simp only [HeapKnowledge.readPath, Option.some.injEq] at hp
    exact hp
  intro F
  induction F with
  | index k =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
    obtain ⟨⟨s', p⟩, hrk, hif⟩ := hr
    split at hif
    · rename_i hp
      have hp' : p = [] := List.isEmpty_iff.mp hp; subst hp'
      cases hif; simp only [HeapKnowledge.IndexFact.HoldsAt, hnil k s' hrk]
    · cases hif
  | length x n =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
    obtain ⟨⟨x', px⟩, hrx, ⟨n', pn⟩, hrn, hif⟩ := hr
    split at hif
    · rename_i hp
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
      obtain ⟨rfl, rfl⟩ := hp; cases hif
      simp only [HeapKnowledge.IndexFact.HoldsAt, hnil x x' hrx, hnil n n' hrn]
    · cases hif
  | bound x k st =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
    obtain ⟨⟨x', px⟩, hrx, ⟨k', pk⟩, hrk, hif⟩ := hr
    split at hif
    · rename_i hp
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
      obtain ⟨rfl, rfl⟩ := hp; cases hif
      simp only [HeapKnowledge.IndexFact.HoldsAt, hnil x x' hrx, hnil k k' hrk]
    · cases hif
  | int k =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
    obtain ⟨⟨s', p⟩, hrk, hif⟩ := hr
    split at hif
    · rename_i hp
      have hp' : p = [] := List.isEmpty_iff.mp hp; subst hp'
      cases hif; simp only [HeapKnowledge.IndexFact.HoldsAt, hnil k s' hrk]
    · cases hif
  | pastSafe k =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
    obtain ⟨⟨s', p⟩, hrk, hif⟩ := hr
    split at hif
    · rename_i hp
      have hp' : p = [] := List.isEmpty_iff.mp hp; subst hp'
      cases hif; simp only [HeapKnowledge.IndexFact.HoldsAt, hnil k s' hrk]
    · cases hif
  | linear L =>
    intro F' hr
    simp only [rerootFact, Option.map_eq_some_iff] at hr
    obtain ⟨L', hL', rfl⟩ := hr
    exact linearFact_mapVars_sound (fun _ _ ht => termValue_reroot hroot ht) hL'
  | either A B ihA ihB =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨A', hA', B', hB', rfl⟩ := hr
    exact or_congr (ihA hA') (ihB hB')
  | guarded s p t B ih =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨s', pre⟩, hrs, B', hB', rfl⟩ := hr
    have hp := hroot s s' pre hrs
    simp only [HeapKnowledge.IndexFact.HoldsAt, readGuard_append hp, ih hB']
  | element v x k =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
    obtain ⟨⟨v', pv⟩, hrv, ⟨x', px⟩, hrx, hif⟩ := hr
    split at hif
    · rename_i hp
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
      obtain ⟨rfl, rfl⟩ := hp
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at hif
      obtain ⟨k', hk', rfl⟩ := hif
      simp only [HeapKnowledge.IndexFact.HoldsAt, hnil v v' hrv, hnil x x' hrx,
        indexShift_reroot hroot hk']
    · cases hif
  | fieldRead v o fld =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
    obtain ⟨⟨v', pv⟩, hrv, ⟨o', po⟩, hro, hif⟩ := hr
    split at hif
    · rename_i hp
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
      obtain ⟨rfl, rfl⟩ := hp; cases hif
      simp only [HeapKnowledge.IndexFact.HoldsAt, hnil v v' hrv, hnil o o' hro]
    · cases hif
  | every s p start stop body =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨s', pre⟩, hrs, st', hst', sp', hsp', bd', hbd', rfl⟩ := hr
    have hp := hroot s s' pre hrs
    have hbody_iff : ∀ ls i, (∀ B' ∈ bd', B'.HoldsAt ⟨ρ', h⟩ ρ' h ls i) ↔
        (∀ B ∈ body, B.HoldsAt ⟨ρ, h⟩ ρ h ls i) := by
      intro ls i
      clear hrs hst' hsp' hp
      induction body generalizing bd' with
      | nil =>
        simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hbd'
        subst hbd'; simp
      | cons b rest ihb =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at hbd'
        obtain ⟨b', hb', rest', hrest', rfl⟩ := hbd'
        simp only [List.mem_cons, forall_eq_or_imp, rerootBodyClause_sound hroot hb', ihb rest' hrest']
    simp only [HeapKnowledge.IndexFact.HoldsAt, readPath_append hp,
      indexBound_reroot hroot hst', indexBound_reroot hroot hsp', hbody_iff]
  | atIndex s p idx guard body =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨s', pre⟩, hrs, idx', hidx', bd', hbd', rfl⟩ := hr
    have hp := hroot s s' pre hrs
    have hcl : ∀ ls i, bd'.HoldsAt (HeapKnowledge.boundValue ⟨ρ', h⟩ ρ' h ls i) ↔
        body.HoldsAt (HeapKnowledge.boundValue ⟨ρ, h⟩ ρ h ls i) := fun ls i =>
      linearClause_mapVars_sound (fun _ _ hrb => rerootBound_sound hroot hrb) hbd'
    simp only [HeapKnowledge.IndexFact.HoldsAt, readPath_append hp, indexShift_reroot hroot hidx']
    cases guard <;> simp only [hcl]
  | apart a p b q =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨a', pa⟩, hra, ⟨b', pb⟩, hrb, rfl⟩ := hr
    simp only [HeapKnowledge.IndexFact.HoldsAt, HeapKnowledge.PathRegionsApart,
      readPath_append (hroot a a' pa hra), readPath_append (hroot b b' pb hrb)]
  | spineApart a p b q =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨a', pa⟩, hra, ⟨b', pb⟩, hrb, rfl⟩ := hr
    simp only [HeapKnowledge.IndexFact.HoldsAt, HeapKnowledge.PathSpinesApart,
      readPath_append (hroot a a' pa hra), readPath_append (hroot b b' pb hrb)]
  | elemSpineApart a p b q =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨a', pa⟩, hra, ⟨b', pb⟩, hrb, rfl⟩ := hr
    simp only [HeapKnowledge.IndexFact.HoldsAt, HeapKnowledge.PathElemSpinesApart,
      readPath_append (hroot a a' pa hra), readPath_append (hroot b b' pb hrb)]
  | bufferApart a p b q =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨⟨a', pa⟩, hra, ⟨b', pb⟩, hrb, rfl⟩ := hr
    simp only [HeapKnowledge.IndexFact.HoldsAt, HeapKnowledge.PathBuffersApart,
      readPath_append (hroot a a' pa hra), readPath_append (hroot b b' pb hrb)]
  | same a b =>
    intro F' hr
    simp only [rerootFact, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hr
    obtain ⟨⟨a', pa⟩, hra, ⟨b', pb⟩, hrb, hif⟩ := hr
    split at hif
    · rename_i hp
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
      obtain ⟨rfl, rfl⟩ := hp; cases hif
      simp only [HeapKnowledge.IndexFact.HoldsAt, hnil a a' hra, hnil b b' hrb]
    · cases hif

end Reroot

/-! ## Section 3: Non-escaping callback check (`checkNonEscaping`) -/

section NonEscaping

mutual
/-- Whether term `t` (at binder depth `d`) syntactically mentions any slot in `S`. -/
def tmMentionsAny (S : List Nat) (d : Nat) : Tm → Bool
  | .var i => d ≤ i && S.contains (i - d)
  | .nul | .undef | .tru | .fls | .num _ | .str _ | .bigint _ | .sym _ => false
  | .objAt _ .absent _ => false
  | .objAt _ (.view _ _ _) _ => false
  | .objAt _ (.bound t r pre) _ =>
      tmMentionsAny S d t || tmMentionsAny S d r || tmMentionsAnyList S d pre
  | .objAt _ (.graph _ _ _ _ caps _ _ _) _ => tmMentionsAnyList S d caps
  | .makeAt .absent _ xs => tmMentionsAnyList S d xs
  | .makeAt (.view _ _ _) _ xs => tmMentionsAnyList S d xs
  | .makeAt (.bound t r pre) _ xs =>
      tmMentionsAny S d t || tmMentionsAny S d r || tmMentionsAnyList S d pre || tmMentionsAnyList S d xs
  | .makeAt (.graph _ _ _ _ caps _ _ _) _ xs =>
      tmMentionsAnyList S d caps || tmMentionsAnyList S d xs
  | .arr _ | .viewSpine _ _ _ => false
  | .invoke f r args =>
      tmMentionsAny S d f || tmMentionsAny S d r || tmMentionsAnyList S d args
  | .construct f args => tmMentionsAny S d f || tmMentionsAnyList S d args
  | .letE a b => tmMentionsAny S d a || tmMentionsAny S (d + 1) b
  | .readAt _ a | .test _ a | .lenOf a | .spread a | .throw a => tmMentionsAny S d a
  | .indexAt a b | .writeAt _ a b | .arith _ a b | .elemAt a b | .merge _ a b | .makeKey a b =>
      tmMentionsAny S d a || tmMentionsAny S d b
  | .ite c a b | .setElem c a b =>
      tmMentionsAny S d c || tmMentionsAny S d a || tmMentionsAny S d b
  | .arrLit xs => tmMentionsAnyList S d xs
  | .goto _ _ _ L d' _ => tmMentionsAnyList S d L || tmMentionsAny S d d'
  | .frame _ _ t L d' _ _ _ => tmMentionsAny S d t || tmMentionsAnyList S d L || tmMentionsAny S d d'
termination_by structural t => t

def tmMentionsAnyList (S : List Nat) (d : Nat) : List Tm → Bool
  | [] => false
  | t :: ts => tmMentionsAny S d t || tmMentionsAnyList S d ts
termination_by structural ts => ts
end

mutual
/-- If `tmMentionsAny S d t = false` and `ρ₁`, `ρ₂` agree outside `S`, then
`instantiate d ρ₁ t = instantiate d ρ₂ t`. -/
theorem instantiate_eq_of_not_mentions {S : List Nat} {ρ₁ ρ₂ : Env}
    (hagree : ∀ x, S.contains x = false → ρ₁ x = ρ₂ x) :
    ∀ {d : Nat} (t : Tm), tmMentionsAny S d t = false →
      instantiate d ρ₁ t = instantiate d ρ₂ t
  | d, .var i, hm => by
    simp only [tmMentionsAny, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at hm
    simp only [instantiate]
    split
    · rfl
    · rename_i hge
      exact hagree (i - d) (hm.elim (fun hlt => absurd hlt hge) id)
  | _, .nul, _ | _, .undef, _ | _, .tru, _ | _, .fls, _
  | _, .num _, _ | _, .str _, _ | _, .bigint _, _ | _, .sym _, _
  | _, .arr _, _ | _, .viewSpine _ _ _, _
  | _, .objAt _ .absent _, _ | _, .objAt _ (.view _ _ _) _, _ => rfl
  | d, .objAt _ (.bound t r pre) _, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiate_eq_of_not_mentions hagree t hm.1.1,
      instantiate_eq_of_not_mentions hagree r hm.1.2,
      instantiateArgs_eq_of_not_mentions hagree pre hm.2]
  | d, .objAt _ (.graph _ _ _ _ caps _ _ _) _, hm => by
    simp only [tmMentionsAny] at hm
    simp only [instantiate, instantiateArgs_eq_of_not_mentions hagree caps hm]
  | d, .makeAt .absent ns xs, hm => by
    simp only [tmMentionsAny] at hm
    simp only [instantiate, instantiateArgs_eq_of_not_mentions hagree xs hm]
  | d, .makeAt (.view _ _ _) ns xs, hm => by
    simp only [tmMentionsAny] at hm
    simp only [instantiate, instantiateArgs_eq_of_not_mentions hagree xs hm]
  | d, .makeAt (.bound t r pre) ns xs, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiate_eq_of_not_mentions hagree t hm.1.1.1,
      instantiate_eq_of_not_mentions hagree r hm.1.1.2,
      instantiateArgs_eq_of_not_mentions hagree pre hm.1.2,
      instantiateArgs_eq_of_not_mentions hagree xs hm.2]
  | d, .makeAt (.graph _ _ _ _ caps _ _ _) ns xs, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiateArgs_eq_of_not_mentions hagree caps hm.1,
      instantiateArgs_eq_of_not_mentions hagree xs hm.2]
  | d, .invoke f r args, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiate_eq_of_not_mentions hagree f hm.1.1,
      instantiate_eq_of_not_mentions hagree r hm.1.2,
      instantiateArgs_eq_of_not_mentions hagree args hm.2]
  | d, .construct f args, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiate_eq_of_not_mentions hagree f hm.1,
      instantiateArgs_eq_of_not_mentions hagree args hm.2]
  | d, .letE a b, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiate_eq_of_not_mentions hagree a hm.1,
      instantiate_eq_of_not_mentions hagree b hm.2]
  | d, .readAt _ a, hm | d, .test _ a, hm | d, .lenOf a, hm
  | d, .spread a, hm | d, .throw a, hm => by
    simp only [tmMentionsAny] at hm
    simp only [instantiate, instantiate_eq_of_not_mentions hagree a hm]
  | d, .indexAt a b, hm | d, .writeAt _ a b, hm | d, .arith _ a b, hm
  | d, .elemAt a b, hm | d, .merge _ a b, hm | d, .makeKey a b, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiate_eq_of_not_mentions hagree a hm.1,
      instantiate_eq_of_not_mentions hagree b hm.2]
  | d, .ite c a b, hm | d, .setElem c a b, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiate_eq_of_not_mentions hagree c hm.1.1,
      instantiate_eq_of_not_mentions hagree a hm.1.2,
      instantiate_eq_of_not_mentions hagree b hm.2]
  | d, .arrLit xs, hm => by
    simp only [tmMentionsAny] at hm
    simp only [instantiate, instantiateArgs_eq_of_not_mentions hagree xs hm]
  | d, .goto _ _ _ L d' _, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiateArgs_eq_of_not_mentions hagree L hm.1,
      instantiate_eq_of_not_mentions hagree d' hm.2]
  | d, .frame _ _ t L d' _ _ _, hm => by
    simp only [tmMentionsAny, Bool.or_eq_false_iff] at hm
    simp only [instantiate,
      instantiate_eq_of_not_mentions hagree t hm.1.1,
      instantiateArgs_eq_of_not_mentions hagree L hm.1.2,
      instantiate_eq_of_not_mentions hagree d' hm.2]
termination_by _ t _ => sizeOf t

theorem instantiateArgs_eq_of_not_mentions {S : List Nat} {ρ₁ ρ₂ : Env}
    (hagree : ∀ x, S.contains x = false → ρ₁ x = ρ₂ x) :
    ∀ {d : Nat} (ts : List Tm), tmMentionsAnyList S d ts = false →
      instantiateArgs d ρ₁ ts = instantiateArgs d ρ₂ ts
  | _, [], _ => rfl
  | d, t :: ts, hm => by
    simp only [tmMentionsAnyList, Bool.or_eq_false_iff] at hm
    simp only [instantiateArgs,
      instantiate_eq_of_not_mentions hagree t hm.1,
      instantiateArgs_eq_of_not_mentions hagree ts hm.2]
termination_by _ ts _ => sizeOf ts
end

/-- Whether an `EffectRegion` mentions no slot in `S`. -/
def effectRegionMentionsNone (S : List Nat) : CallEffects.EffectRegion → Bool
  | .modState => true
  | .fields => true
  | .base (.viewBuffer x _) => !S.contains x
  | .base r => match Confinement.regionRootOf r with
      | some x => !S.contains x
      | none => true
  | .reach x _ => !S.contains x

/-- Whether an `EffectSpec` mentions no slot in `S`. -/
def specMentionsNone (S : List Nat) (sp : CallEffects.EffectSpec) : Bool :=
  sp.entries.all fun (R, _) => effectRegionMentionsNone S R

theorem effectRegion_mem_congr {S : List Nat} {ρ₁ ρ₂ : Env}
    (hagree : ∀ x, S.contains x = false → ρ₁ x = ρ₂ x)
    {R : CallEffects.EffectRegion} (hR : effectRegionMentionsNone S R = true)
    (wp : CallEffects.WorldPreds) (h : Heap) (loc : Nat) :
    R.mem wp ρ₁ h loc = R.mem wp ρ₂ h loc := by
  cases R with
  | modState => rfl
  | fields => rfl
  | reach x acc =>
    simp only [effectRegionMentionsNone, Bool.not_eq_true'] at hR
    simp only [CallEffects.EffectRegion.mem, CallEffects.reachMem, hagree x hR]
  | base r =>
    cases r with
    | field x _ | fields x | cells x | path x _ _ | pathFields x _ | pathCells x _ | spine x _ | elemSpines x _ =>
      simp only [effectRegionMentionsNone, Confinement.regionRootOf, Bool.not_eq_true'] at hR
      simp only [CallEffects.EffectRegion.mem, Footprints.Region.mem, hagree x hR]
    | viewBuffer x _ =>
      simp only [effectRegionMentionsNone, Bool.not_eq_true'] at hR
      simp only [CallEffects.EffectRegion.mem, Footprints.Region.mem, hagree x hR]
    | cls _ | allFields | all => rfl

theorem specMentionsNone_bnd_eq {S : List Nat} {ρ₁ ρ₂ : Env}
    (hagree : ∀ x, S.contains x = false → ρ₁ x = ρ₂ x)
    {sp : CallEffects.EffectSpec} (hsp : specMentionsNone S sp = true)
    (wp : CallEffects.WorldPreds) (h : Heap) (loc : Nat) :
    sp.bnd wp ρ₁ h loc = sp.bnd wp ρ₂ h loc := by
  unfold CallEffects.EffectSpec.bnd CallEffects.EffectSpec.cov
  congr 1; congr 1
  apply List.filter_congr
  intro ⟨R, c⟩ hmem
  exact effectRegion_mem_congr hagree (List.all_eq_true.mp hsp (R, c) hmem) wp h loc

theorem specMentionsNone_holds_iff {S : List Nat} {ρ₁ ρ₂ : Env}
    (hagree : ∀ x, S.contains x = false → ρ₁ x = ρ₂ x)
    {sp : CallEffects.EffectSpec} (hsp : specMentionsNone S sp = true)
    (wp : CallEffects.WorldPreds) (h h' : Heap) :
    sp.Holds wp ρ₁ h h' ↔ sp.Holds wp ρ₂ h h' := by
  unfold CallEffects.EffectSpec.Holds
  refine and_congr Iff.rfl (forall_congr' fun l => forall_congr' fun v => imp_congr_right fun _ => ?_)
  simp only [specMentionsNone_bnd_eq hagree hsp wp h l]

/-- Check that the start node's scoped-slot list matches `sp.scopedEntrySlots`
(empty when `g.selfPoly = none`), lies in bounds, and every scoped entry slot
has a plain `.arrs` type (`hasArrsClause`). -/
def checkScopedStart {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (g : PolyCalls.Goal)
    (start : Nat) (startCtx : List (Ty ι))
    (entryIndices : List HeapKnowledge.IndexAtom := [])
    (ens : List HeapKnowledge.IndexFact := [])
    (goalSlot : Option Nat := none) : Bool :=
  let S := g.scopedSlots.at start
  let expected := match g.selfPoly with
    | some sp => sp.scopedEntrySlots
    | none => []
  S.all (fun x => x < startCtx.length && PolyCalls.hasArrsClause G (startCtx.getD x [])) &&
  expected.all (fun x => S.contains x) &&
  S.all (fun x => expected.contains x) &&
  entryIndices.all (fun a =>
    a.fact.slots.all (!S.contains ·) &&
    a.fact.entrySlots.all (!S.contains ·) &&
    a.cond.all (!S.contains ·)) &&
  ens.all (fun F =>
    F.slots.all (fun s => s == 0 || !S.contains (s - 1)) &&
    F.entrySlots.all (!S.contains ·)) &&
  goalSlot.all (!S.contains ·)

theorem checkScopedStart_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (g : PolyCalls.Goal) (start : Nat) (startCtx : List (Ty ι))
    (entryIndices : List HeapKnowledge.IndexAtom := [])
    (ens : List HeapKnowledge.IndexFact := [])
    (goalSlot : Option Nat := none) :
    checkScopedStart (reassign G η) g start startCtx entryIndices ens goalSlot =
      checkScopedStart G g start startCtx entryIndices ens goalSlot := rfl

/-- Exact edge propagation check for `ScopedTable`: slot `y < nextWidth` is in
`S'` iff its pre-image under `t.mapping` (after pushing the result if `pushed`)
was scoped (`resScoped` for slot 0 when `pushed`, `S` otherwise). -/
def checkScopedEdge (S S' : List Nat) (t : ControlFlow.Target) (pushed : Bool)
    (resScoped : Bool) (nextWidth : Nat) : Bool :=
  S'.all (· < nextWidth) &&
  (List.range nextWidth).all fun y =>
    let src := PointClaims.slot t.mapping y
    S'.contains y ==
      (if pushed then (if src == 0 then resScoped else S.contains (src - 1)) else S.contains src)

theorem maskScoped_edge_pushed {S S' : List Nat} {t : ControlFlow.Target} {resScoped : Bool}
    {nextWidth : Nat} (he : checkScopedEdge S S' t true resScoped nextWidth = true)
    (ρ : Env) (v : Val) {y : Nat} (hy : y < nextWidth) :
    maskScoped S' (PointClaims.mapEnv t.mapping (push v ρ)) y =
      PointClaims.mapEnv t.mapping (push (if resScoped then maskVal v else v) (maskScoped S ρ)) y := by
  simp only [checkScopedEdge, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at he
  have h1 := he.2 y hy
  simp only [maskScoped, PointClaims.mapEnv, h1]
  cases hsrc : PointClaims.slot t.mapping y with
  | zero =>
    cases resScoped <;> simp [push]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, push]
    unfold maskScoped
    cases hs : S.contains k <;> simp

theorem maskScoped_edge_unpushed {S S' : List Nat} {t : ControlFlow.Target} {resScoped : Bool}
    {nextWidth : Nat} (he : checkScopedEdge S S' t false resScoped nextWidth = true)
    (ρ : Env) {y : Nat} (hy : y < nextWidth) :
    maskScoped S' (PointClaims.mapEnv t.mapping ρ) y =
      PointClaims.mapEnv t.mapping (maskScoped S ρ) y := by
  simp only [checkScopedEdge, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at he
  have h1 := he.2 y hy
  simp only [maskScoped, PointClaims.mapEnv, h1]
  cases S.contains (PointClaims.slot t.mapping y) <;> simp

theorem scopedSlotsAt_edge_pushed {st : ScopedTable} {l : Nat} {t : ControlFlow.Target}
    {resScoped : Bool} {nextWidth : Nat}
    (he : checkScopedEdge (st.at l) (st.at t.label) t true resScoped nextWidth = true)
    {ρ : Env} {v : Val} (hS : ScopedSlotsAt st l ρ)
    (hv : resScoped = true → isVal v = true ∧ Scoped 0 v) :
    ScopedSlotsAt st t.label (PointClaims.mapEnv t.mapping (push v ρ)) := by
  intro y hy
  simp only [checkScopedEdge, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, beq_iff_eq] at he
  have hlt : y < nextWidth := he.1 y hy
  have h1 := he.2 y hlt
  have hyc : (st.at t.label).contains y = true := List.contains_iff_mem.mpr hy
  rw [hyc] at h1
  simp only [PointClaims.mapEnv]
  cases hsrc : PointClaims.slot t.mapping y with
  | zero =>
    rw [hsrc] at h1
    simp only [↓reduceIte] at h1
    exact hv h1.symm
  | succ k =>
    rw [hsrc] at h1
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
    exact hS k (List.contains_iff_mem.mp h1.symm)

theorem scopedSlotsAt_edge_unpushed {st : ScopedTable} {l : Nat} {t : ControlFlow.Target}
    {resScoped : Bool} {nextWidth : Nat}
    (he : checkScopedEdge (st.at l) (st.at t.label) t false resScoped nextWidth = true)
    {ρ : Env} (hS : ScopedSlotsAt st l ρ) :
    ScopedSlotsAt st t.label (PointClaims.mapEnv t.mapping ρ) := by
  intro y hy
  simp only [checkScopedEdge, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, beq_iff_eq] at he
  have hlt : y < nextWidth := he.1 y hy
  have h1 := he.2 y hlt
  have hyc : (st.at t.label).contains y = true := List.contains_iff_mem.mpr hy
  rw [hyc] at h1
  exact hS (PointClaims.slot t.mapping y) (List.contains_iff_mem.mp h1.symm)

/-- Check all normal and exceptional outgoing edges of `node` under `checkScopedEdge`,
plus return/tag safety when `resScoped = true`. -/
def checkScopedCont {ι : Type} (claims : List (PointClaim ι)) (st : ScopedTable) (l : Nat)
    (node : Node) (resScoped : Bool) : Bool :=
  let S := st.at l
  let edgeOk (t : ControlFlow.Target) (pushed resSc : Bool) : Bool :=
    match claims[t.label]? with
    | some c' => checkScopedEdge S (st.at t.label) t pushed resSc c'.context.length
    | none => false
  let normOk := match node.continuation with
    | .ret => !resScoped
    | .bind next => edgeOk next true resScoped
    | .effect next => edgeOk next false false
    | .branch yes no => !resScoped && edgeOk yes false false && edgeOk no false false
    | .branchBind yes no => !resScoped && edgeOk yes true false && edgeOk no true false
    | .tagBind tag yes no =>
        (!resScoped || tagSafeForMask tag) && edgeOk yes true resScoped && edgeOk no true resScoped
  let throwOk := match node.handler with
    | none => true
    | some t => edgeOk t true false
  normOk && throwOk

/-- Whether every arrow clause of `S` carries the ordinary effect (`Effect.ordinary`),
so calling a `nonEscaping` callback parameter at `CbCallNode` cannot assume a stronger
frame, promise, or fresh-result postcondition than `hcbOk` establishes. -/
def cbArrowIsOrdinary {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (S : Ty ι) : Bool :=
  S.all fun i => G.plain i && (G.clauses i).all fun cl =>
    match cl with
    | .undef | .nul => true
    | .arrs [a] [] | .callable _ _ [a] [] _ => a.effect == CallEffects.Effect.ordinary
    | _ => false

theorem cbArrowIsOrdinary_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (S : Ty ι) :
    cbArrowIsOrdinary (reassign G η) S = cbArrowIsOrdinary G S := rfl

/-- Check non-escape and scoped-slot discipline at a single visited CFG node `l`.
Returns `some resScoped` when the node is admitted, or `none` on violation. -/
def checkScopedExpr {ι : Type} [DecidableEq ι] (G : NormalGraph ι) (g : PolyCalls.Goal)
    (l : Nat) (c : PointClaim ι) (node : Node)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (stepEffect : Option (HeapExpressionRules.StepEvidence ι)) : Option Bool :=
  let S := g.scopedSlots.at l
  let isMk := (g.scopedMkNodes.find? (·.1 == l)).isSome
  if !tmMentionsAny S 0 node.expression then
    if isMk then
      if stepEffect.isNone && PolyCalls.isScopedMake G c node then some true else none
    else if stepEffect.isSome || (match node.expression with | .makeAt .. => false | _ => true) then
      some false
    else none
  else
    match node.expression with
    | .var s => if S.contains s then some true else none
    | .test tag (.var s) => if S.contains s && tagSafeForMask tag then some false else none
    | .invoke (.var fnSlot) recv argTms =>
        if (g.callInsts.find? (fun (ci : PolyCalls.CallInst) => ci.node == l)).isSome then
          if !S.contains fnSlot && !tmMentionsAny S 0 recv &&
             (match stepEffect with
              | some (.ordinary d1) => (ExpressionEffects.selectedEffect d1).any (·.poly.isSome)
              | _ => false) then
            match deriv.bind ExpressionEffects.selectedEffect with
            | some eff =>
              match eff.poly with
              | some calleePe =>
                let argsOk := argTms.zipIdx.all fun (a, i) =>
                  !tmMentionsAny S 0 a ||
                  match a with
                  | .var _ => calleePe.callbacks.any fun cb => cb.param == i && cb.nonEscaping
                  | _ => false
                let preOk := eff.pre.all fun F =>
                  (F.slots ++ F.entrySlots).all fun pos =>
                    pos == 0 || match argTms[pos - 1]? with
                      | some t => !tmMentionsAny S 0 t
                      | none => true
                if argsOk && preOk then some false else none
              | none => none
            | none => none
          else none
        else if (match g.selfPoly with | some sp => (sp.cbNodes.find? (fun (cn : PolyCalls.CbCallNode) => cn.node == l)).isSome | none => false) then
          if !tmMentionsAny S 0 recv && !tmMentionsAnyList S 0 argTms &&
             cbArrowIsOrdinary G (c.context.getD fnSlot []) &&
             (match deriv with
              | some d2 => (ProgramCertificates.claim d2).type == c.type &&
                ExpressionEffects.selectedEffect d2 == some CallEffects.Effect.ordinary &&
                (PromiseCalls.promiseOf G d2).isNone
              | none => false) &&
             (match stepEffect with
              | some (.ordinary d1) =>
                ExpressionEffects.selectedEffect d1 == some CallEffects.Effect.ordinary &&
                (PromiseCalls.promiseOf G d1).isNone
              | _ => false)
          then some false else none
        else none
    | .makeAt (.graph _ _ _ _ _ .call false _) _ _ =>
        if isMk && stepEffect.isNone && PolyCalls.isScopedMake G c node then some true else none
    | _ => none

/-- Full per-node non-escape check: slot bounds, confinement disjointness,
effect-spec disjointness, expression discipline, and continuation edges. -/
def checkScopedNode {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (claims : List (PointClaim ι)) (g : PolyCalls.Goal) (conf : LocalConfinement.Table)
    (l : Nat) (c : PointClaim ι) (node : Node)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (stepEffect : Option (HeapExpressionRules.StepEvidence ι)) : Bool :=
  let S := g.scopedSlots.at l
  let nc := conf.at l
  let slotsOk :=
    S.all (· < c.context.length) &&
    nc.owned.all (!S.contains ·) &&
    nc.ownedArr.all (!S.contains ·) &&
    nc.ownedSpines.all (!S.contains ·) &&
    nc.freshFields.all (!S.contains ·)
  let ciSpecOk := match g.callInsts.find? (·.node == l) with
    | some ci => specMentionsNone S ci.resultSpec
    | none => true
  let cbSpecOk := match g.selfPoly with
    | some sp =>
      (match sp.cbNodes.find? (·.node == l) with
       | some cbNode =>
         match sp.pe.bounds[cbNode.cbVar]?.bind (PolyCalls.mapEffectSpec (PolyCalls.selfNodeSlot sp l)) with
         | some bAt => specMentionsNone S bAt
         | none => true
       | none => true)
    | none => true
  if !slotsOk || !ciSpecOk || !cbSpecOk then false
  else
    match checkScopedExpr G g l c node deriv stepEffect with
    | some resScoped => checkScopedCont claims g.scopedSlots l node resScoped
    | none => false

theorem checkScopedExpr_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (g : PolyCalls.Goal) (l : Nat) (c : PointClaim ι) (node : Node)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (stepEffect : Option (HeapExpressionRules.StepEvidence ι)) :
    checkScopedExpr (reassign G η) g l c node deriv stepEffect =
      checkScopedExpr G g l c node deriv stepEffect := by
  unfold checkScopedExpr
  have hprom1 : (match deriv with
      | some d2 => (ProgramCertificates.claim d2).type == c.type &&
        ExpressionEffects.selectedEffect d2 == some CallEffects.Effect.ordinary &&
        (PromiseCalls.promiseOf (reassign G η) d2).isNone
      | none => false) =
      (match deriv with
      | some d2 => (ProgramCertificates.claim d2).type == c.type &&
        ExpressionEffects.selectedEffect d2 == some CallEffects.Effect.ordinary &&
        (PromiseCalls.promiseOf G d2).isNone
      | none => false) := by
    cases deriv with
    | none => rfl
    | some d2 => dsimp only; rw [Parametricity.promiseOf_reassign]
  simp only [hprom1]; rfl

theorem checkScopedNode_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (claims : List (PointClaim ι)) (g : PolyCalls.Goal)
    (conf : LocalConfinement.Table) (l : Nat) (c : PointClaim ι) (node : Node)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (stepEffect : Option (HeapExpressionRules.StepEvidence ι)) :
    checkScopedNode (reassign G η) claims g conf l c node deriv stepEffect =
      checkScopedNode G claims g conf l c node deriv stepEffect := by
  unfold checkScopedNode
  simp only [checkScopedExpr_reassign]

end NonEscaping

/-! ## Section 4: Callback Precondition Checks (`callbackPreCheckOk` & `checkForwardPre`) -/

section CallbackPreCheck

/-- Upper bound on all slot indices occurring in a `Knowledge` state (used to
allocate fresh virtual slots for literal numeric callback arguments). -/
def maxSlotInKnowledge (k : HeapKnowledge.Knowledge) : Nat :=
  let m1 := k.indices.foldl (fun acc a =>
    let mf := a.fact.slots.foldl max acc
    match a.cond with | some c => max mf c | none => mf) 0
  k.links.foldl (fun acc l => max (max acc l.cell) l.value) m1

/-- Source slot assigned to target position `pos` when checking a callback
precondition of arity `cbArity` at node `l` (`width`, `base := max width (maxSlot + 1)`). -/
def cbPreSrcSlot (sp : PolyCalls.SelfPoly) (l base cbArity : Nat)
    (recv : Tm) (argTms : List Tm) (pos : Nat) : Nat :=
  if pos == 0 then
    match recv with
    | .var rSlot => rSlot
    | _ => base + pos
  else if pos ≤ cbArity then
    match argTms[pos - 1]? with
    | some (.var aSlot) => aSlot
    | _ => base + pos
  else
    match PolyCalls.selfNodeSlot sp l (pos - cbArity) with
    | some oSlot => oSlot
    | none => base + pos

/-- Whether target position `pos` has a sound binding at node `l` (either a
non-scoped in-bounds variable slot or a numeric literal with valid `intValue`). -/
def cbPrePosOk (sp : PolyCalls.SelfPoly) (S : List Nat) (l width cbArity : Nat)
    (recv : Tm) (argTms : List Tm) (pos : Nat) : Bool :=
  if pos == 0 then
    match recv with
    | .var rSlot => rSlot < width && !S.contains rSlot
    | _ => false
  else if pos ≤ cbArity then
    match argTms[pos - 1]? with
    | some (.var aSlot) => aSlot < width && !S.contains aSlot
    | some (.num b) => (HeapKnowledge.intValue (.num b)).isSome
    | _ => false
  else
    match PolyCalls.selfNodeSlot sp l (pos - cbArity) with
    | some oSlot => oSlot < width && !S.contains oSlot
    | none => false

/-- Synthetic equality atoms `v == z` for a literal numeric actual at position `pos`. -/
def cbPreLitAtoms (base cbArity : Nat) (argTms : List Tm) (pos : Nat) :
    List HeapKnowledge.IndexAtom :=
  if pos != 0 && pos ≤ cbArity then
    match argTms[pos - 1]? with
    | some (.num b) =>
      match HeapKnowledge.intValue (.num b) with
      | some z =>
        let v := base + pos
        [⟨.int v, none, false⟩,
         ⟨.linear (.le [(.value v, 1)] z), none, false⟩,
         ⟨.linear (.le [(.value v, -1)] (-z)), none, false⟩]
      | none => []
    | _ => []
  else []

/-- Check `@callbackRequires` preconditions at a direct invocation `CbCallNode`
inside a polymorphic HOF, using `HeapKnowledge.indicesCheckWith`. Handles both
variable actuals (`.var s`) and numeric literal actuals (`.num b`, via virtual
slots above `max width (maxSlotInKnowledge stepK + 1)`). -/
def callbackPreCheckOk {ι : Type} (sp : PolyCalls.SelfPoly) (S : List Nat) (l : Nat)
    (c : PointClaim ι) (node : Node) (stepK : HeapKnowledge.Knowledge) : Bool :=
  match sp.cbNodes.find? (·.node == l), node.expression with
  | some cbNode, .invoke (.var _) recv argTms =>
    let matching := sp.pe.callbacks.filter (·.effectVar == cbNode.cbVar)
    matching.all fun cb =>
      match cb.callbackPre with
      | none => true
      | some (cbArity, rawFacts) =>
        if rawFacts.isEmpty then true
        else if !rawFacts.all (fun F => F.entrySlots.isEmpty) then false
        else
          let width := c.context.length
          let base := max width (maxSlotInKnowledge stepK + 1)
          let maxTargetSlot := rawFacts.foldl (fun acc F => F.slots.foldl max acc) 0
          let positions := List.range (maxTargetSlot + 1)
          let mapping := positions.map (cbPreSrcSlot sp l base cbArity recv argTms)
          let litAtoms := positions.flatMap (cbPreLitAtoms base cbArity argTms)
          let usedSlotsOk := rawFacts.all fun F => F.slots.all fun pos =>
            pos < mapping.length && cbPrePosOk sp S l width cbArity recv argTms pos
          let targetAtoms := rawFacts.map fun F => (⟨F, none, false⟩ : HeapKnowledge.IndexAtom)
          let cleanLinks := stepK.links.filter fun lk =>
            lk.cell < base && lk.value < base && !S.contains lk.cell && !S.contains lk.value
          let cleanIndices := stepK.indices.filter fun a =>
            a.fact.entrySlots.isEmpty &&
            a.fact.slots.all (fun s => s < base && !S.contains s) &&
            a.cond.all (fun s => s < base && !S.contains s)
          usedSlotsOk &&
            HeapKnowledge.indicesCheckWith (fun _ _ _ => false)
              (HeapLinks.aliases cleanLinks) cleanLinks (cleanIndices ++ litAtoms) targetAtoms (some mapping)
  | _, _ => true

private theorem parameters_len_sc (ar : Nat) (args : List Val) :
    (CallArguments.parameters ar args).length = ar := by
  induction ar generalizing args with
  | zero => rfl
  | succ a' ih => cases args <;> simp [CallArguments.parameters, ih]

private theorem findSome?_mem_of_eq_some {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x rest ih =>
    simp only [List.findSome?_cons] at h
    cases hfx : f x with
    | some y =>
      rw [hfx] at h; cases h
      exact ⟨x, List.mem_cons_self .., hfx⟩
    | none =>
      rw [hfx] at h
      obtain ⟨a, ha, hfa⟩ := ih h
      exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

private theorem parameters_getD_eq {ar : Nat} {args : List Val} {j : Nat} (hj : j < ar) :
    (CallArguments.parameters ar args).getD j .undef = args.getD j .undef := by
  induction ar generalizing args j with
  | zero => omega
  | succ ar' ih =>
    cases j with
    | zero => cases args <;> rfl
    | succ j' =>
      cases args with
      | nil =>
        simp only [CallArguments.parameters, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_nil, Option.getD_none]
        exact ih (args := []) (by omega)
      | cons a rest =>
        simp only [CallArguments.parameters, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        exact ih (args := rest) (by omega)

private theorem callbackPreEnv_zero (ar : Nat) (outer : List Tm) (r_cb : Tm) (args_cb : List Tm) :
    CallEffects.callbackPreEnv ar outer r_cb args_cb 0 = r_cb := rfl

private theorem callbackPreEnv_param {ar : Nat} {outer : List Tm} {r_cb : Tm} {args_cb : List Tm}
    {s : Nat} (h1 : 1 ≤ s) (h2 : s ≤ ar) :
    CallEffects.callbackPreEnv ar outer r_cb args_cb s = args_cb.getD (s - 1) .undef := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  have hplen := parameters_len_sc ar args_cb
  simp only [CallEffects.callbackPreEnv, envOf, List.getD_eq_getElem?_getD, List.cons_append,
    List.getElem?_cons_succ, Nat.add_sub_cancel]
  rw [List.getElem?_append_left (by omega)]
  have hget := parameters_getD_eq (ar := ar) (args := args_cb) (j := j) (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < (CallArguments.parameters ar args_cb).length)] using hget

private theorem callbackPreEnv_outer {ar : Nat} {outer : List Tm} {r_cb : Tm} {args_cb : List Tm}
    {s : Nat} (hgt : ar < s) :
    CallEffects.callbackPreEnv ar outer r_cb args_cb s = outer.getD (s - ar - 1) .undef := by
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  have hplen := parameters_len_sc ar args_cb
  simp only [CallEffects.callbackPreEnv, envOf, List.getD_eq_getElem?_getD, List.cons_append,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by omega), hplen]
  have hsub : j - ar = j + 1 - ar - 1 := by omega
  rw [hsub]

private theorem indexFact_holdsAt_congr_noEntry {ε₁ ε₂ : HeapKnowledge.EntryState} {ρ₁ ρ₂ : Env} {h : Heap}
    {F : HeapKnowledge.IndexFact}
    (hne : F.entrySlots = [])
    (hagree : ∀ s ∈ F.slots, ρ₁ s = ρ₂ s) :
    F.HoldsAt ε₁ ρ₁ h ↔ F.HoldsAt ε₂ ρ₂ h := by
  obtain ⟨F', hF'⟩ := HeapKnowledge.IndexFact.mapM_total id F
  have h1 : F'.HoldsAt ε₁ ρ₁ h ↔ F.HoldsAt ε₁ ρ₁ h :=
    HeapKnowledge.IndexFact.holdsAt_mapM hF' (fun s _ t ht => by cases ht; rfl)
  have h2 : F'.HoldsAt ε₁ ρ₂ h ↔ F.HoldsAt ε₁ ρ₁ h :=
    HeapKnowledge.IndexFact.holdsAt_mapM hF' (fun s hs t ht => by cases ht; exact (hagree s hs).symm)
  have h3 : F'.HoldsAt ε₁ ρ₂ h ↔ F.HoldsAt ε₁ ρ₂ h :=
    HeapKnowledge.IndexFact.holdsAt_mapM hF' (fun s _ t ht => by cases ht; rfl)
  have h_env : F.HoldsAt ε₁ ρ₁ h ↔ F.HoldsAt ε₁ ρ₂ h := h2.symm.trans h3
  rw [h_env]
  exact HeapKnowledge.IndexFact.holdsAt_entry hne ε₂

private theorem cleanLinks_holds_ext {S : List Nat} {base : Nat} {ls : HeapLinks.Links}
    {ρ ρ_ext : Env} {h : Heap}
    (hl : HeapLinks.Holds ls (maskScoped S ρ) h)
    (hext : ∀ s, s < base → S.contains s = false → ρ_ext s = ρ s) :
    HeapLinks.Holds (ls.filter fun lk => lk.cell < base && lk.value < base && !S.contains lk.cell && !S.contains lk.value)
      ρ_ext h := by
  intro g hg
  obtain ⟨hg_in, hpred⟩ := List.mem_filter.mp hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hpred
  obtain ⟨⟨⟨hc_lt, hv_lt⟩, hc_ns⟩, hv_ns⟩ := hpred
  have hbase := hl g hg_in
  rw [maskScoped_not_mem hc_ns, maskScoped_not_mem hv_ns] at hbase
  rw [hext g.cell hc_lt hc_ns, hext g.value hv_lt hv_ns]
  exact hbase

private theorem cleanIndices_holds_ext {S : List Nat} {base : Nat} {ε ε' : HeapKnowledge.EntryState}
    {as : List HeapKnowledge.IndexAtom} {ρ ρ_ext : Env} {h : Heap}
    (ha : HeapKnowledge.IndexHolds ε as (maskScoped S ρ) h)
    (hext : ∀ s, s < base → S.contains s = false → ρ_ext s = ρ s) :
    HeapKnowledge.IndexHolds ε'
      (as.filter fun a => a.fact.entrySlots.isEmpty &&
        a.fact.slots.all (fun s => s < base && !S.contains s) &&
        a.cond.all (fun s => s < base && !S.contains s)) ρ_ext h := by
  intro a hmem hcond
  obtain ⟨ha_in, hpred⟩ := List.mem_filter.mp hmem
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, Option.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at hpred
  obtain ⟨⟨hne, hslots⟩, hcd⟩ := hpred
  have horig := ha a ha_in (fun b hb => by
    obtain ⟨hb_lt, hb_ns⟩ := hcd b hb
    rw [maskScoped_not_mem hb_ns, ← hext b hb_lt hb_ns]
    exact hcond b hb)
  exact (indexFact_holdsAt_congr_noEntry hne (fun s hs => by
    obtain ⟨hs_lt, hs_ns⟩ := hslots s hs
    rw [maskScoped_not_mem hs_ns, hext s hs_lt hs_ns])).mp horig

/-- **Soundness of `callbackPreCheckOk`**: when `callbackPreCheckOk = true` at a
direct callback invocation `CbCallNode`, every matching `cb ∈ sp.pe.callbacks`
has its `@callbackRequires` precondition satisfied (`sp.cbPreHolds`). -/
theorem callbackPreCheckOk_sound {ι : Type} {sp : PolyCalls.SelfPoly} {S : List Nat} {l : Nat}
    {c : PointClaim ι} {node : Node} {stepK : HeapKnowledge.Knowledge} {cbNode : PolyCalls.CbCallNode}
    {fnSlot : Nat} {recv : Tm} {argTms : List Tm}
    {ε : HeapKnowledge.EntryState} {ρ env_outer : Env} {h : Heap}
    (hfind : sp.cbNodes.find? (·.node == l) = some cbNode)
    (hexpr : node.expression = .invoke (.var fnSlot) recv argTms)
    (hchk : callbackPreCheckOk sp S l c node stepK = true)
    (hk : HeapKnowledge.Holds stepK ε (maskScoped S ρ) h)
    (hlinks : ∀ p s, PolyCalls.selfNodeSlot sp l (p + 1) = some s → ρ s = env_outer (p + 1)) :
    ∀ cb ∈ sp.pe.callbacks, cb.effectVar = cbNode.cbVar →
      PolyCalls.cbPreHoldsEnv cb env_outer (instantiate 0 ρ recv) (argTms.map (instantiate 0 ρ)) h := by
  unfold callbackPreCheckOk at hchk
  rw [hfind, hexpr] at hchk
  dsimp only at hchk
  intro cb hcb hev
  have hcb_ok := List.all_eq_true.mp hchk cb (List.mem_filter.mpr ⟨hcb, beq_iff_eq.mpr hev⟩)
  unfold PolyCalls.cbPreHoldsEnv
  cases hpre : cb.callbackPre with
  | none => trivial
  | some pair =>
    rcases pair with ⟨cbArity, rawFacts⟩
    rw [hpre] at hcb_ok
    dsimp only at hcb_ok
    cases hemp : rawFacts.isEmpty with
    | true =>
      have hnil := List.isEmpty_iff.mp hemp
      intro F hF; rw [hnil] at hF; cases hF
    | false =>
      rw [hemp] at hcb_ok
      simp only [Bool.false_eq_true, ↓reduceIte] at hcb_ok
      cases hne_all : rawFacts.all (fun F => F.entrySlots.isEmpty) with
      | false => rw [hne_all] at hcb_ok; cases hcb_ok
      | true =>
        rw [hne_all] at hcb_ok
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcb_ok
        obtain ⟨hused, hind⟩ := hcb_ok
        let width := c.context.length
        let base := max width (maxSlotInKnowledge stepK + 1)
        let maxTargetSlot := rawFacts.foldl (fun acc F => F.slots.foldl max acc) 0
        let positions := List.range (maxTargetSlot + 1)
        let mapping := positions.map (cbPreSrcSlot sp l base cbArity recv argTms)
        let litAtoms := positions.flatMap (cbPreLitAtoms base cbArity argTms)
        let r_cb := instantiate 0 ρ recv
        let args_cb := argTms.map (instantiate 0 ρ)
        let cbEnv := PolyCalls.callbackPreEnvOf cbArity env_outer r_cb args_cb
        let ρ_ext : Env := fun x =>
          if x < base then ρ x
          else
            let pos := x - base
            if pos == 0 then r_cb
            else if pos ≤ cbArity then
              match argTms[pos - 1]? with
              | some (.num b) => .num b
              | _ => .undef
            else .undef
        have hext_lt : ∀ s, s < base → S.contains s = false → ρ_ext s = ρ s := fun s hs _ => by
          simp only [ρ_ext, hs, ↓reduceIte]
        have hcl_links := cleanLinks_holds_ext hk.2.2.1 hext_lt
        have hcl_ind := cleanIndices_holds_ext (ε' := ⟨ρ_ext, h⟩) hk.2.2.2.2.2 hext_lt
        have hlit_holds : HeapKnowledge.IndexHolds ⟨ρ_ext, h⟩ litAtoms ρ_ext h := by
          intro a ha _
          obtain ⟨pos, _, ha_in⟩ := List.mem_flatMap.mp ha
          unfold cbPreLitAtoms at ha_in
          split at ha_in
          · rename_i hpos
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpos
            cases harg : argTms[pos - 1]? with
            | none => rw [harg] at ha_in; cases ha_in
            | some tm =>
              rw [harg] at ha_in
              cases tm with
              | num b =>
                cases hz : HeapKnowledge.intValue (.num b) with
                | none => simp only [hz] at ha_in; cases ha_in
                | some z =>
                  simp only [hz] at ha_in
                  have hval_v : ρ_ext (base + pos) = .num b := by
                    simp only [ρ_ext, show ¬ (base + pos < base) by omega, ↓reduceIte,
                      Nat.add_sub_cancel_left, beq_false_of_ne hpos.1, Bool.false_eq_true,
                      hpos.2, harg]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_in
                  rcases ha_in with rfl | rfl | rfl
                  · simp [HeapKnowledge.IndexFact.HoldsAt, hval_v, hz]
                  · refine ⟨fun t ht => ?_, ?_⟩
                    · simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons,
                        List.not_mem_nil, or_false] at ht
                      subst ht; simp [HeapKnowledge.termValue_value, hval_v, hz]
                    · simp [Linear.Fact.Holds, Linear.Form.eval, HeapKnowledge.termValuation,
                        HeapKnowledge.termValue_value, hval_v, hz]
                  · refine ⟨fun t ht => ?_, ?_⟩
                    · simp only [Linear.Fact.vars, List.map_cons, List.map_nil, List.mem_cons,
                        List.not_mem_nil, or_false] at ht
                      subst ht; simp [HeapKnowledge.termValue_value, hval_v, hz]
                    · simp [Linear.Fact.Holds, Linear.Form.eval, HeapKnowledge.termValuation,
                        HeapKnowledge.termValue_value, hval_v, hz]
              | _ => cases ha_in
          · cases ha_in
        have hall_src : HeapKnowledge.IndexHolds ⟨ρ_ext, h⟩
            ((stepK.indices.filter fun a => a.fact.entrySlots.isEmpty &&
              a.fact.slots.all (fun s => s < base && !S.contains s) &&
              a.cond.all (fun s => s < base && !S.contains s)) ++ litAtoms) ρ_ext h := fun a ha hcd => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact hcl_ind a h1 hcd
          · exact hlit_holds a h2 hcd
        have hM : ∀ x, ∀ y ∈ HeapLinks.aliases (stepK.links.filter fun lk =>
            lk.cell < base && lk.value < base && !S.contains lk.cell && !S.contains lk.value) x,
            ρ_ext y = ρ_ext x :=
          fun x y hy => HeapLinks.aliases_eq hcl_links hy
        have hres := HeapKnowledge.indicesCheckWith_sound (ε := ⟨ρ_ext, h⟩)
          (htags := fun _ _ _ h => by cases h) hM hcl_links hind hall_src
        intro F hF
        have hF_atom : (⟨F, none, false⟩ : HeapKnowledge.IndexAtom) ∈
            rawFacts.map (fun F => (⟨F, none, false⟩ : HeapKnowledge.IndexAtom)) :=
          List.mem_map.mpr ⟨F, hF, rfl⟩
        have hholds_map := hres ⟨F, none, false⟩ hF_atom (fun _ h => by cases h)
        have hF_ne : F.entrySlots = [] := List.isEmpty_iff.mp (List.all_eq_true.mp hne_all F hF)
        refine (indexFact_holdsAt_congr_noEntry hF_ne (fun pos hpos => ?_)).mp hholds_map
        have hpu := List.all_eq_true.mp (List.all_eq_true.mp hused F hF) pos hpos
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpu
        obtain ⟨hpos_lt, hpos_ok⟩ := hpu
        have hpos_range : pos < maxTargetSlot + 1 := by simpa [mapping, positions] using hpos_lt
        have hslot_eq : PointClaims.slot (some mapping) pos = cbPreSrcSlot sp l base cbArity recv argTms pos := by
          simp only [PointClaims.slot, mapping, positions,
            List.getElem?_map, List.getElem?_range hpos_range, Option.map_some, Option.getD_some]
        change ρ_ext (PointClaims.slot (some mapping) pos) = cbEnv pos
        rw [hslot_eq]
        unfold cbPrePosOk at hpos_ok
        unfold cbPreSrcSlot
        by_cases hp0 : pos = 0
        · subst hp0
          simp only [beq_self_eq_true, ↓reduceIte] at hpos_ok ⊢
          cases hrv : recv with
          | var rSlot =>
            simp only [hrv] at hpos_ok ⊢
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos_ok
            have hlt_b : rSlot < base := Nat.lt_of_lt_of_le hpos_ok.1 (Nat.le_max_left _ _)
            simp [ρ_ext, hlt_b, cbEnv, PolyCalls.callbackPreEnvOf, r_cb, hrv, instantiate]
          | _ => simp only [hrv] at hpos_ok; cases hpos_ok
        · have hp0_b : (pos == 0) = false := beq_false_of_ne hp0
          simp only [hp0_b, Bool.false_eq_true, ↓reduceIte] at hpos_ok ⊢
          by_cases hle : pos ≤ cbArity
          · simp only [hle, ↓reduceIte] at hpos_ok ⊢
            have hcb_pos : cbEnv pos = args_cb.getD (pos - 1) .undef := by
              simp only [cbEnv, PolyCalls.callbackPreEnvOf, hp0_b, Bool.false_eq_true, ↓reduceIte, hle]
            rw [hcb_pos]
            cases harg : argTms[pos - 1]? with
            | none => simp only [harg] at hpos_ok; cases hpos_ok
            | some tm =>
              simp only [harg] at hpos_ok ⊢
              have hargs_get : args_cb.getD (pos - 1) .undef = instantiate 0 ρ tm := by
                simp only [args_cb, List.getD_eq_getElem?_getD, List.getElem?_map, harg, Option.map_some,
                  Option.getD_some]
              rw [hargs_get]
              cases tm with
              | var aSlot =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos_ok
                have hlt_b : aSlot < base := Nat.lt_of_lt_of_le hpos_ok.1 (Nat.le_max_left _ _)
                simp only [ρ_ext, hlt_b, ↓reduceIte, instantiate, Nat.not_lt_zero, Nat.sub_zero]
              | num b =>
                simp only [ρ_ext, show ¬ (base + pos < base) by omega, ↓reduceIte,
                  Nat.add_sub_cancel_left, hp0_b, Bool.false_eq_true, hle, harg, instantiate]
              | _ => cases hpos_ok
          · simp only [hle, ↓reduceIte] at hpos_ok ⊢
            cases hsn : PolyCalls.selfNodeSlot sp l (pos - cbArity) with
            | none => simp only [hsn] at hpos_ok; cases hpos_ok
            | some oSlot =>
              simp only [hsn] at hpos_ok ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos_ok
              have hlt_b : oSlot < base := Nat.lt_of_lt_of_le hpos_ok.1 (Nat.le_max_left _ _)
              simp only [ρ_ext, hlt_b, ↓reduceIte, cbEnv, PolyCalls.callbackPreEnvOf, hp0_b,
                Bool.false_eq_true, hle]
              have hsub : pos - cbArity = (pos - cbArity - 1) + 1 := by omega
              rw [hsub] at hsn ⊢
              exact hlinks (pos - cbArity - 1) oSlot hsn

/-- Helper slot resolver for `checkForwardPre`. -/
def forwardPreSlot (sp : PolyCalls.SelfPoly) (l : Nat) (argTms : List Tm)
    (outArity inArity : Nat) (S : List Nat) (pos : Nat) : Option Nat :=
  if pos == 0 then some 0
  else if pos ≤ outArity then
    if pos ≤ inArity then some pos else none
  else
    let pOut := pos - outArity - 1
    let es := if sp.receiverless then pOut else pOut + 1
    argTms.zipIdx.findSome? fun (a, pIn) =>
      match a with
      | .var s => if !S.contains s && (sp.links.at l).links.contains (s, es) then some (inArity + 1 + pIn) else none
      | _ => none

/-- Check that forwarding an outer callback `outerVar` at `CallInst` to a callee
callback `cbCallee` preserves every `@callbackRequires` precondition of `outerVar`:
each outer precondition must follow purely from `cbCallee.callbackPre` via
`indicesCheckWith` with empty tags/links (so it holds at every future heap `h₁`). -/
def checkForwardPre (sp : PolyCalls.SelfPoly) (l : Nat) (argTms : List Tm)
    (outerVar : Nat) (cbCallee : CallEffects.CallbackParamSpec) (S : List Nat) : Bool :=
  let outerCbs := sp.pe.callbacks.filter (·.effectVar == outerVar)
  outerCbs.all fun cbOut =>
    match cbOut.callbackPre with
    | none => true
    | some (outArity, outFacts) =>
      if outFacts.isEmpty then true
      else
        match cbCallee.callbackPre with
        | none => false
        | some (inArity, inFacts) =>
          if !outFacts.all (·.entrySlots.isEmpty) || !inFacts.all (·.entrySlots.isEmpty) then false
          else
            let maxOutSlot := outFacts.foldl (fun acc F => F.slots.foldl max acc) 0
            let mapping := (List.range (maxOutSlot + 1)).map fun pos =>
              (forwardPreSlot sp l argTms outArity inArity S pos).getD 0
            let usedOk := outFacts.all fun F => F.slots.all fun pos =>
              pos < mapping.length && (forwardPreSlot sp l argTms outArity inArity S pos).isSome
            usedOk &&
              HeapKnowledge.indicesCheckWith (fun _ _ _ => false) (fun x => [x]) []
                (inFacts.map fun F => ⟨F, none, false⟩)
                (outFacts.map fun F => ⟨F, none, false⟩) (some mapping)

/-- **Soundness of `checkForwardPre`**: transfers `cbCallee.PreHolds` at any
future heap `h₁` to `sp.cbPreHolds` for `outerVar`. -/
theorem checkForwardPre_sound {sp : PolyCalls.SelfPoly} {l : Nat} {argTms : List Tm} {outerVar : Nat}
    {cbCallee : CallEffects.CallbackParamSpec} {S : List Nat}
    {ρ env_outer : Env} {r_cb : Val} {args_cb : List Val} {h₁ : Heap}
    (hchk : checkForwardPre sp l argTms outerVar cbCallee S = true)
    (hlinks_env : ∀ pOut s,
      (s, if sp.receiverless then pOut else pOut + 1) ∈ (sp.links.at l).links →
      ρ s = env_outer (pOut + 1))
    (hpre_in : cbCallee.PreHolds (argTms.map (instantiate 0 ρ)) r_cb args_cb h₁) :
    ∀ cbOut ∈ sp.pe.callbacks, cbOut.effectVar = outerVar →
      PolyCalls.cbPreHoldsEnv cbOut env_outer r_cb args_cb h₁ := by
  unfold checkForwardPre at hchk
  intro cbOut hcbOut hev
  have h1 := List.all_eq_true.mp hchk cbOut (List.mem_filter.mpr ⟨hcbOut, beq_iff_eq.mpr hev⟩)
  unfold PolyCalls.cbPreHoldsEnv
  cases hpo : cbOut.callbackPre with
  | none => trivial
  | some pairOut =>
    rcases pairOut with ⟨outArity, outFacts⟩
    rw [hpo] at h1
    dsimp only at h1
    cases hemp : outFacts.isEmpty with
    | true =>
      have hnil := List.isEmpty_iff.mp hemp
      intro F hF; rw [hnil] at hF; cases hF
    | false =>
      rw [hemp] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      cases hpi : cbCallee.callbackPre with
      | none => rw [hpi] at h1; cases h1
      | some pairIn =>
        rcases pairIn with ⟨inArity, inFacts⟩
        rw [hpi] at h1
        dsimp only at h1
        cases hne_o : outFacts.all (·.entrySlots.isEmpty) with
        | false => rw [hne_o] at h1; cases h1
        | true =>
          cases hne_i : inFacts.all (·.entrySlots.isEmpty) with
          | false => rw [hne_o, hne_i] at h1; cases h1
          | true =>
            rw [hne_o, hne_i] at h1
            simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1
            obtain ⟨hused, hind⟩ := h1
            let maxOutSlot := outFacts.foldl (fun acc F => F.slots.foldl max acc) 0
            let mapping := (List.range (maxOutSlot + 1)).map fun pos =>
              (forwardPreSlot sp l argTms outArity inArity S pos).getD 0
            let inEnv := CallEffects.callbackPreEnv inArity (argTms.map (instantiate 0 ρ)) r_cb args_cb
            let outEnv := PolyCalls.callbackPreEnvOf outArity env_outer r_cb args_cb
            have hin_holds : HeapKnowledge.IndexHolds ⟨inEnv, h₁⟩
                (inFacts.map fun F => ⟨F, none, false⟩) inEnv h₁ := by
              intro a ha _
              obtain ⟨Fi, hFi, rfl⟩ := List.mem_map.mp ha
              unfold CallEffects.CallbackParamSpec.PreHolds at hpre_in
              rw [hpi] at hpre_in
              exact hpre_in Fi hFi
            have hres := HeapKnowledge.indicesCheckWith_sound (ε := ⟨inEnv, h₁⟩)
              (htags := fun _ _ _ h => by cases h)
              (hM := fun x y hy => by simp only [List.mem_singleton] at hy; subst hy; rfl)
              (hl := fun _ hg => by cases hg) hind hin_holds
            intro F hF
            have hholds_map := hres ⟨F, none, false⟩ (List.mem_map.mpr ⟨F, hF, rfl⟩) (fun _ h => by cases h)
            have hF_ne : F.entrySlots = [] := List.isEmpty_iff.mp (List.all_eq_true.mp hne_o F hF)
            refine (indexFact_holdsAt_congr_noEntry hF_ne (fun pos hpos => ?_)).mp hholds_map
            have hpu := List.all_eq_true.mp (List.all_eq_true.mp hused F hF) pos hpos
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpu
            obtain ⟨hpos_lt, hpos_some⟩ := hpu
            have hpos_range : pos < maxOutSlot + 1 := by simpa [mapping] using hpos_lt
            have hslot_eq : PointClaims.slot (some mapping) pos =
                (forwardPreSlot sp l argTms outArity inArity S pos).getD 0 := by
              simp only [PointClaims.slot, mapping, List.getElem?_map,
                List.getElem?_range hpos_range, Option.map_some, Option.getD_some]
            change inEnv (PointClaims.slot (some mapping) pos) = outEnv pos
            rw [hslot_eq]
            cases hf : forwardPreSlot sp l argTms outArity inArity S pos with
            | none => rw [hf] at hpos_some; cases hpos_some
            | some inPos =>
              simp only [Option.getD_some]
              unfold forwardPreSlot at hf
              by_cases hp0 : pos = 0
              · subst hp0; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hf
                subst hf; rfl
              · have hp0_b : (pos == 0) = false := beq_false_of_ne hp0
                simp only [hp0_b, Bool.false_eq_true, ↓reduceIte] at hf
                by_cases hle : pos ≤ outArity
                · simp only [hle, ↓reduceIte] at hf
                  split at hf
                  · rename_i hle_in
                    cases hf
                    rw [show inEnv pos = args_cb.getD (pos - 1) .undef from callbackPreEnv_param (by omega) hle_in]
                    simp only [outEnv, PolyCalls.callbackPreEnvOf, hp0_b, Bool.false_eq_true, ↓reduceIte, hle]
                  · cases hf
                · simp only [hle, ↓reduceIte] at hf
                  obtain ⟨pair, hmem_zi, hmatch⟩ := findSome?_mem_of_eq_some hf
                  rcases pair with ⟨a, pIn⟩
                  cases a with
                  | var s =>
                    dsimp only at hmatch
                    cases hcond : (!S.contains s && (sp.links.at l).links.contains (s, if sp.receiverless then pos - outArity - 1 else pos - outArity - 1 + 1)) with
                    | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hmatch; cases hmatch
                    | true =>
                      simp only [hcond, ↓reduceIte, Option.some.injEq] at hmatch
                      subst hmatch
                      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
                      have hget_a : argTms[pIn]? = some (.var s) := by
                        obtain ⟨idx, hidx, heq_pair⟩ := List.getElem_of_mem hmem_zi
                        simp only [List.length_zipIdx] at hidx
                        rw [List.getElem_zipIdx] at heq_pair
                        simp only [Nat.zero_add, Prod.mk.injEq] at heq_pair
                        obtain ⟨ha_eq, rfl⟩ := heq_pair
                        rw [List.getElem?_eq_getElem hidx, ha_eq]
                      have hin_eq : inEnv (inArity + 1 + pIn) = ρ s := by
                        rw [show inEnv (inArity + 1 + pIn) = (argTms.map (instantiate 0 ρ)).getD (inArity + 1 + pIn - inArity - 1) .undef from
                          callbackPreEnv_outer (by omega)]
                        simp only [show inArity + 1 + pIn - inArity - 1 = pIn by omega,
                          List.getD_eq_getElem?_getD, List.getElem?_map, hget_a,
                          Option.map_some, Option.getD_some]
                        rfl
                      have hout_eq : outEnv pos = env_outer (pos - outArity - 1 + 1) := by
                        simp only [outEnv, PolyCalls.callbackPreEnvOf, hp0_b, Bool.false_eq_true, ↓reduceIte, hle]
                        congr 1; omega
                      rw [hin_eq, hout_eq]
                      exact hlinks_env (pos - outArity - 1) s hcond.2
                  | _ => cases hmatch

end CallbackPreCheck

/-! ## Section 5: Call-site `Callback-Inv` & `Callback-Pre` Verification (`checkScopedFactsAtCall`) -/

section ScopedFactsAtCall

/-- Whether `stepK` establishes a direct field read `x_next = x_cur.f` (via
`stepK.links` or an unguarded `.fieldRead` fact in `stepK.indices`), up to
alias links in `stepK.links`, AND `framed` keeps `[(Region.field x_cur (.str f), .keep)]`. -/
def checkKeptStep (framed : List Confinement.FrameSpec) (stepK : HeapKnowledge.Knowledge)
    (S : List Nat) (xCur : Nat) (f : String) (xNext : Nat) : Bool :=
  !S.contains xCur && !S.contains xNext &&
  let aliasesOf (x : Nat) := HeapLinks.aliases stepK.links x
  let hasLink := stepK.links.any fun lk =>
    !lk.alias && !lk.optional && lk.field == .str f &&
    !S.contains lk.cell && !S.contains lk.value &&
    (aliasesOf xCur).contains lk.cell && (aliasesOf xNext).contains lk.value &&
    Confinement.FrameSpec.coversUnion framed stepK [(Footprints.Region.field lk.cell (.str f), .keep)]
  let hasFact := stepK.indices.any fun a =>
    a.cond.isNone &&
    match a.fact with
    | .fieldRead v c fld =>
      fld == f && !S.contains c && !S.contains v &&
      (aliasesOf xCur).contains c && (aliasesOf xNext).contains v &&
      Confinement.FrameSpec.coversUnion framed stepK [(Footprints.Region.field c (.str f), .keep)]
    | _ => false
  hasLink || hasFact

/-- Verify a chain of kept field reads from `capSlot` along `path` to `actualSlot`,
with explicit intermediate witness slots `midSlots` (`midSlots.length = path.length`). -/
def checkKeptChain (framed : List Confinement.FrameSpec) (stepK : HeapKnowledge.Knowledge)
    (S : List Nat) (curSlot : Nat) : List (String × Nat) → Nat → Bool
  | [], target =>
    !S.contains curSlot && !S.contains target &&
    (HeapLinks.aliases stepK.links curSlot).contains target
  | (f, nextSlot) :: rest, target =>
    checkKeptStep framed stepK S curSlot f nextSlot &&
    checkKeptChain framed stepK S nextSlot rest target

theorem checkKeptStep_sound {framed : List Confinement.FrameSpec} {stepK : HeapKnowledge.Knowledge}
    {S : List Nat} {xCur : Nat} {f : String} {xNext : Nat}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {h h₁ : Heap}
    (hchk : checkKeptStep framed stepK S xCur f xNext = true)
    (hk : HeapKnowledge.Holds stepK ε (maskScoped S ρ) h)
    (hfr : ∀ fs ∈ framed, fs.SupportedIn stepK (maskScoped S ρ) h h₁) :
    HeapKnowledge.readPath h₁ (ρ xCur) [f] = some (ρ xNext) := by
  unfold checkKeptStep at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hchk
  obtain ⟨⟨hns_cur, hns_nxt⟩, hlink | hfact⟩ := hchk
  · obtain ⟨lk, hlk_mem, hlk_ok⟩ := List.any_eq_true.mp hlink
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_iff_mem] at hlk_ok
    obtain ⟨⟨⟨⟨⟨⟨⟨hnalias, hnopt⟩, hfld⟩, hns_c⟩, hns_v⟩, hal_c⟩, hal_v⟩, hcov⟩ := hlk_ok
    have hc_eq : ρ lk.cell = ρ xCur := by
      have h1 := HeapLinks.aliases_eq hk.2.2.1 hal_c
      rwa [maskScoped_not_mem hns_c, maskScoped_not_mem hns_cur] at h1
    have hv_eq : ρ lk.value = ρ xNext := by
      have h1 := HeapLinks.aliases_eq hk.2.2.1 hal_v
      rwa [maskScoped_not_mem hns_v, maskScoped_not_mem hns_nxt] at h1
    have hl_holds := hk.2.2.1 lk hlk_mem
    simp only [hnalias, hnopt, Bool.false_eq_true, ↓reduceIte, hfld,
      maskScoped_not_mem hns_c, maskScoped_not_mem hns_v] at hl_holds
    obtain ⟨fs, cc, oid, loc, hobj, hlu, hget⟩ := hl_holds
    have hsup := Confinement.FrameSpec.coversUnion_supported hfr hcov (Footprints.SepQuery.empty_sound _ _)
    have hmem : (Footprints.Region.field lk.cell (.str f)).mem (maskScoped S ρ) h loc = true := by
      simp only [Footprints.Region.mem, maskScoped_not_mem hns_c, hobj, Footprints.fieldsOf, hlu,
        beq_self_eq_true]
    obtain ⟨v', hv', hch⟩ := hsup (Footprints.Region.field lk.cell (.str f), .keep)
      (List.mem_singleton_self _) loc (ρ lk.value) hmem hget
    simp only [Footprints.Change.Holds] at hch
    subst hch
    rw [← hc_eq, ← hv_eq, hobj]
    simp only [HeapKnowledge.readPath, hlu, hv']
  · obtain ⟨a, ha_mem, ha_ok⟩ := List.any_eq_true.mp hfact
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ha_ok
    obtain ⟨hcond_none, hmatch⟩ := ha_ok
    cases hfa : a.fact with
    | fieldRead v c fld =>
      rw [hfa] at hmatch
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_iff_mem] at hmatch
      obtain ⟨⟨⟨⟨⟨rfl, hns_c⟩, hns_v⟩, hal_c⟩, hal_v⟩, hcov⟩ := hmatch
      have hc_eq : ρ c = ρ xCur := by
        have h1 := HeapLinks.aliases_eq hk.2.2.1 hal_c
        rwa [maskScoped_not_mem hns_c, maskScoped_not_mem hns_cur] at h1
      have hv_eq : ρ v = ρ xNext := by
        have h1 := HeapLinks.aliases_eq hk.2.2.1 hal_v
        rwa [maskScoped_not_mem hns_v, maskScoped_not_mem hns_nxt] at h1
      have hfr_holds := hk.2.2.2.2.2 a ha_mem (fun _ hb => by rw [hcond_none] at hb; cases hb)
      rw [hfa] at hfr_holds
      simp only [HeapKnowledge.IndexFact.HoldsAt, maskScoped_not_mem hns_c, maskScoped_not_mem hns_v] at hfr_holds
      cases hobj : ρ c with
      | objAt fs cc oid =>
        rw [hobj] at hfr_holds
        simp only [HeapKnowledge.readPath] at hfr_holds
        cases hlu : fs.lookup (.str fld) with
        | none => simp only [hlu] at hfr_holds; cases hfr_holds
        | some loc =>
          simp only [hlu] at hfr_holds
          cases hget : h[loc]? with
          | none => simp only [hget] at hfr_holds; cases hfr_holds
          | some w =>
            simp only [hget, Option.some.injEq] at hfr_holds
            subst hfr_holds
            have hsup := Confinement.FrameSpec.coversUnion_supported hfr hcov (Footprints.SepQuery.empty_sound _ _)
            have hmem : (Footprints.Region.field c (.str fld)).mem (maskScoped S ρ) h loc = true := by
              simp only [Footprints.Region.mem, maskScoped_not_mem hns_c, hobj, Footprints.fieldsOf, hlu,
                beq_self_eq_true]
            obtain ⟨v', hv', hch⟩ := hsup (Footprints.Region.field c (.str fld), .keep)
              (List.mem_singleton_self _) loc (ρ v) hmem hget
            simp only [Footprints.Change.Holds] at hch
            subst hch
            rw [← hc_eq, ← hv_eq, hobj]
            simp only [HeapKnowledge.readPath, hlu, hv']
      | _ => rw [hobj] at hfr_holds; simp [HeapKnowledge.readPath] at hfr_holds
    | _ => rw [hfa] at hmatch; cases hmatch

theorem checkKeptChain_sound {framed : List Confinement.FrameSpec} {stepK : HeapKnowledge.Knowledge}
    {S : List Nat} {curSlot target : Nat} {ε : HeapKnowledge.EntryState} {ρ : Env} {h h₁ : Heap}
    (hk : HeapKnowledge.Holds stepK ε (maskScoped S ρ) h)
    (hfr : ∀ fs ∈ framed, fs.SupportedIn stepK (maskScoped S ρ) h h₁) :
    ∀ (chain : List (String × Nat)),
      checkKeptChain framed stepK S curSlot chain target = true →
      HeapKnowledge.readPath h₁ (ρ curSlot) (chain.map Prod.fst) = some (ρ target) := by
  intro chain
  induction chain generalizing curSlot with
  | nil =>
    intro hchk
    simp only [checkKeptChain, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hchk
    obtain ⟨⟨hns_c, hns_t⟩, hal⟩ := hchk
    have heq := HeapLinks.aliases_eq hk.2.2.1 hal
    rw [maskScoped_not_mem hns_c, maskScoped_not_mem hns_t] at heq
    simp only [List.map_nil, HeapKnowledge.readPath, heq]
  | cons step rest ih =>
    intro hchk
    obtain ⟨f, nextSlot⟩ := step
    simp only [checkKeptChain, Bool.and_eq_true] at hchk
    have hstep := checkKeptStep_sound hchk.1 hk hfr
    have hrest := ih hchk.2
    simp only [List.map_cons]
    have happ := readPath_append (q := rest.map Prod.fst) hstep
    simpa only [List.cons_append, List.nil_append, hrest] using happ

/-- Find a kept field-read chain from some capture slot `capIdx` (returning
`(capIdx, chain)`) to `actualSlot` up to `fuel` steps, using `stepK` and `framed`. -/
def findKeptChain (framed : List Confinement.FrameSpec) (stepK : HeapKnowledge.Knowledge)
    (S : List Nat) (capSlots : List Nat) (fuel : Nat) (curSlot : Nat)
    (acc : List (String × Nat)) : Option (Nat × List (String × Nat)) :=
  let aliasesOf (x : Nat) := HeapLinks.aliases stepK.links x
  match capSlots.zipIdx.findSome? fun (cs, idx) =>
      if !S.contains cs && !S.contains curSlot && (aliasesOf cs).contains curSlot then some idx else none with
  | some idx => some (idx, acc)
  | none =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let linkParents := stepK.links.filterMap fun lk =>
        if !lk.alias && !lk.optional && !S.contains lk.cell && !S.contains lk.value &&
            (aliasesOf curSlot).contains lk.value then
          match lk.field with
          | .str f =>
            if Confinement.FrameSpec.coversUnion framed stepK [(Footprints.Region.field lk.cell (.str f), .keep)] then
              some (lk.cell, f)
            else none
          | .sym _ => none
        else none
      let factParents := stepK.indices.filterMap fun a =>
        if a.cond.isSome then none else
        match a.fact with
        | .fieldRead v c f =>
          if !S.contains c && !S.contains v && (aliasesOf curSlot).contains v &&
              Confinement.FrameSpec.coversUnion framed stepK [(Footprints.Region.field c (.str f), .keep)] then
            some (c, f)
          else none
        | _ => none
      (linkParents ++ factParents).findSome? fun (parentSlot, f) =>
        findKeptChain framed stepK S capSlots fuel' parentSlot ((f, curSlot) :: acc)

/-- Empty `ReadContext` whose condition is trivially `True`. -/
def emptyReadContext : Footprints.ReadContext := Footprints.ReadContext.ofFirst (fun _ _ => false)

theorem emptyReadContext_holds (ρ : Env) (h h' : Heap) : emptyReadContext.Holds ρ h h' := by
  unfold Footprints.ReadContext.Holds emptyReadContext Footprints.ReadContext.ofFirst
  exact ⟨fun _ k _ _ _ _ _ hk => by cases k <;> simp at hk, fun _ _ _ _ hk => by simp at hk,
    fun _ _ _ _ _ _ _ _ _ hk => by cases hk⟩

/-- Helper slot remapper from caller slots to inline closure capture slots. -/
def scopedRemapCap (stepK : HeapKnowledge.Knowledge) (S : List Nat)
    (capSlots : List Nat) (arity : Nat) (x : Nat) : Option Nat :=
  if S.contains x then none
  else capSlots.zipIdx.findSome? fun (cs, idx) =>
    if !S.contains cs && (HeapLinks.aliases stepK.links cs).contains x then some (1 + arity + idx) else none

/-- Check that a single closure entry atom `a ∈ pce.entryFacts` is justified at
`l_call` by either **Rule 1 (`Callback-Inv`)** or **Rule 2 (`Callback-Pre`)**. -/
def checkOneScopedEntryFact (framed : List Confinement.FrameSpec) (stepK : HeapKnowledge.Knowledge)
    (S : List Nat) (argTms : List Tm) (cb : CallEffects.CallbackParamSpec)
    (capSlots : List Nat) (arity : Nat) (a : HeapKnowledge.IndexAtom) : Bool :=
  if !a.fact.entrySlots.isEmpty then false
  else
    let remapCap := scopedRemapCap stepK S capSlots arity
    let rerootInvSlot (s : Nat) : Option (Nat × List String) :=
      if S.contains s then none
      else match findKeptChain framed stepK S capSlots 8 s [] with
        | some (capIdx, chain) =>
          match capSlots[capIdx]? with
          | some capSlot =>
            if checkKeptChain framed stepK S capSlot chain s then
              some (1 + arity + capIdx, chain.map Prod.fst)
            else none
          | none => none
        | none => none
    -- Rule 1 (`Callback-Inv`): caller fact in `stepK.indices` whose support is
    -- covered by `framed` and whose slots map to `capSlots` (directly / by alias
    -- or, for unconditional facts, along a kept field chain from a capture slot).
    let byInv := stepK.indices.any fun aC =>
      aC.fact.entrySlots.isEmpty &&
      aC.negated == a.negated &&
      aC.fact.slots.all (!S.contains ·) &&
      aC.cond.all (!S.contains ·) &&
      ((match aC.fact.mapM remapCap, aC.cond.mapM remapCap with
        | some F', some c' => F' == a.fact && c' == a.cond
        | _, _ => false) ||
       (aC.cond.isNone && a.cond.isNone && rerootFact rerootInvSlot aC.fact == some a.fact)) &&
      match aC.fact.support? emptyReadContext with
      | some sup => Confinement.FrameSpec.coversUnion framed stepK sup
      | none => false
    if byInv then true
    else
      -- Rule 2 (`Callback-Pre`): `cb.callbackPre` clause re-rooted along kept
      -- field paths from `capSlots` to caller outer actuals.
      if a.cond.isSome then false
      else match cb.callbackPre with
      | none => false
      | some (cbArity, preFacts) =>
        let resolveOuter (m : Nat) : Option (Nat × List String) :=
          match argTms[m]? with
          | some (.var actualSlot) =>
            if S.contains actualSlot then none
            else match findKeptChain framed stepK S capSlots 8 actualSlot [] with
              | some (capIdx, chain) =>
                match capSlots[capIdx]? with
                | some capSlot =>
                  if checkKeptChain framed stepK S capSlot chain actualSlot then
                    some (1 + arity + capIdx, chain.map Prod.fst)
                  else none
                | none => none
              | none => none
          | _ => none
        let root (s : Nat) : Option (Nat × List String) :=
          if 1 ≤ s && s ≤ cbArity then
            if s ≤ arity then some (s, []) else none
          else if s > cbArity then
            resolveOuter (s - cbArity - 1)
          else none
        preFacts.any fun F =>
          F.entrySlots.isEmpty &&
          rerootFact root F == some a.fact

/-- Check all `pce.entryFacts` for a scoped inline closure passed as `cb` at `l_call`. -/
def checkScopedFactsAtCall (framed : List Confinement.FrameSpec) (stepK : HeapKnowledge.Knowledge)
    (S : List Nat) (argTms : List Tm) (cb : CallEffects.CallbackParamSpec)
    (capSlots : List Nat) (arity : Nat) (entryFacts : List HeapKnowledge.IndexAtom) : Bool :=
  entryFacts.isEmpty ||
    (cb.nonEscaping && entryFacts.all (checkOneScopedEntryFact framed stepK S argTms cb capSlots arity))

/-- **Soundness of `checkScopedFactsAtCall`** (Rules `Callback-Inv` and
`Callback-Pre`): every atom in `entryFacts` holds on the closure's entry
environment `envOf (r_cb :: parameters arity args_cb ++ (caps ++ [self])) .nul`
at every intermediate heap `h₁` during the HOF call! -/
theorem checkScopedFactsAtCall_sound {framed : List Confinement.FrameSpec} {stepK : HeapKnowledge.Knowledge}
    {S : List Nat} {argTms : List Tm} {cb : CallEffects.CallbackParamSpec}
    {capSlots : List Nat} {arity : Nat} {entryFacts : List HeapKnowledge.IndexAtom}
    {ε : HeapKnowledge.EntryState} {ρ : Env} {h h₁ : Heap}
    {r_cb self : Val} {args_cb : List Val}
    (hchk : checkScopedFactsAtCall framed stepK S argTms cb capSlots arity entryFacts = true)
    (hk : HeapKnowledge.Holds stepK ε (maskScoped S ρ) h)
    (hfr : ∀ fs ∈ framed, fs.SupportedIn stepK (maskScoped S ρ) h h₁)
    (hpre : cb.PreHolds (argTms.map (instantiate 0 ρ)) r_cb args_cb h₁) :
    let ρ_entry := envOf (r_cb :: CallArguments.parameters arity args_cb ++ (capSlots.map ρ ++ [self])) .nul
    HeapKnowledge.IndexHolds ⟨ρ_entry, h₁⟩ entryFacts ρ_entry h₁ := by
  intro ρ_entry
  unfold checkScopedFactsAtCall at hchk
  rcases Bool.or_eq_true _ _ |>.mp hchk with hemp | hnon
  · have hnil := List.isEmpty_iff.mp hemp
    intro a ha; rw [hnil] at ha; cases ha
  · simp only [Bool.and_eq_true] at hnon
    obtain ⟨_, hall⟩ := hnon
    -- Helper: capture slot value in `ρ_entry`
    have hcap_env : ∀ (idx : Nat) (cs : Nat), capSlots[idx]? = some cs →
        ρ_entry (1 + arity + idx) = ρ cs := by
      intro idx cs hget
      have hi : idx < capSlots.length := (List.getElem?_eq_some_iff.mp hget).1
      have hplen := parameters_len_sc arity args_cb
      simp only [ρ_entry, envOf, List.getD_eq_getElem?_getD, List.cons_append]
      rw [show 1 + arity + idx = (arity + idx) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by omega),
        show arity + idx - (CallArguments.parameters arity args_cb).length = idx by omega,
        List.getElem?_append_left (by simp [hi]), List.getElem?_map, hget, Option.map_some, Option.getD_some]
    intro a ha hcond
    have h1 := List.all_eq_true.mp hall a ha
    unfold checkOneScopedEntryFact at h1
    cases hne_a : a.fact.entrySlots.isEmpty with
    | false => rw [hne_a] at h1; cases h1
    | true =>
      rw [hne_a] at h1
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
      -- Split on `byInv`
      split at h1
      · -- Rule 1 (`Callback-Inv`)
        rename_i hbyInv
        obtain ⟨aC, haC_mem, haC_ok⟩ := List.any_eq_true.mp hbyInv
        simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, List.all_eq_true,
          Option.all_eq_true, Bool.not_eq_true'] at haC_ok
        obtain ⟨⟨⟨⟨⟨haC_ne, hneg_eq⟩, _⟩, _⟩, hmap_or⟩, hsup_ok⟩ := haC_ok
        simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hmap_or
        cases hsup : aC.fact.support? emptyReadContext with
        | none => rw [hsup] at hsup_ok; cases hsup_ok
        | some sup =>
          rw [hsup] at hsup_ok
          have hsup_h1 := Confinement.FrameSpec.coversUnion_supported hfr hsup_ok (Footprints.SepQuery.empty_sound _ _)
          rcases hmap_or with hmap_eq | ⟨⟨haC_none, ha_none⟩, hreroot⟩
          · -- Direct / alias slot remap (`scopedRemapCap`)
            have hremap_eq : ∀ x t,
                scopedRemapCap stepK S capSlots arity x = some t →
                ρ_entry t = maskScoped S ρ x := by
              intro x t hrm
              unfold scopedRemapCap at hrm
              split at hrm
              · cases hrm
              · obtain ⟨pair, hmem_zi, hmatch⟩ := findSome?_mem_of_eq_some hrm
                rcases pair with ⟨cs, idx⟩
                dsimp only at hmatch
                split at hmatch
                · rename_i hc_ok
                  cases hmatch
                  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc_ok
                  have hget_cs : capSlots[idx]? = some cs := by
                    obtain ⟨i, hi, heq_p⟩ := List.getElem_of_mem hmem_zi
                    simp only [List.length_zipIdx] at hi
                    rw [List.getElem_zipIdx] at heq_p
                    simp only [Nat.zero_add, Prod.mk.injEq] at heq_p
                    obtain ⟨hcs_eq, rfl⟩ := heq_p
                    rw [List.getElem?_eq_getElem hi, hcs_eq]
                  have hal : maskScoped S ρ x = maskScoped S ρ cs := HeapLinks.aliases_eq hk.2.2.1 hc_ok.2
                  rw [hcap_env idx cs hget_cs, ← maskScoped_not_mem (ρ := ρ) hc_ok.1, hal]
                · cases hmatch
            cases hmf : aC.fact.mapM (scopedRemapCap stepK S capSlots arity) with
            | none => simp only [hmf] at hmap_eq; cases hmap_eq
            | some F' =>
              cases hmc : aC.cond.mapM (scopedRemapCap stepK S capSlots arity) with
              | none => simp only [hmf, hmc] at hmap_eq; cases hmap_eq
              | some c' =>
                simp only [hmf, hmc] at hmap_eq
                simp only [Bool.and_eq_true, beq_iff_eq] at hmap_eq
                obtain ⟨hFeq, hceq⟩ := hmap_eq
                have hcond_c : ∀ b, aC.cond = some b → tagHolds .truthy (maskScoped S ρ b) = !aC.negated := by
                  intro b hb
                  rw [hb] at hmc
                  cases hrb : scopedRemapCap stepK S capSlots arity b with
                  | none => simp [hrb] at hmc
                  | some b' =>
                    simp only [Option.mapM, Option.map_eq_map, hrb, Option.map_some, Option.some.injEq] at hmc
                    rw [← hremap_eq b b' hrb, hneg_eq]
                    exact hcond b' (hceq.symm.trans hmc.symm)
                have hholds_h : aC.fact.HoldsAt ε (maskScoped S ρ) h :=
                  hk.2.2.2.2.2 aC haC_mem hcond_c
                have hholds_h1 : aC.fact.HoldsAt ε (maskScoped S ρ) h₁ :=
                  (Footprints.IndexFact.support?_supports (ε := ε) emptyReadContext aC.fact hsup)
                    (maskScoped S ρ) 0 h h₁ trivial (emptyReadContext_holds _ _ _) hholds_h hsup_h1
                have hholds_entry : F'.HoldsAt ε ρ_entry h₁ :=
                  (HeapKnowledge.IndexFact.holdsAt_mapM hmf
                    (fun s _ t ht => hremap_eq s t ht)).mpr hholds_h1
                rw [hFeq] at hholds_entry
                exact (indexFact_holdsAt_congr_noEntry (List.isEmpty_iff.mp hne_a) (fun _ _ => rfl)).mp hholds_entry
          · -- Kept-field-chain rerooting (`findKeptChain` + `checkKeptChain` + `rerootFact`)
            have hholds_h : aC.fact.HoldsAt ε (maskScoped S ρ) h :=
              hk.2.2.2.2.2 aC haC_mem (fun _ hb => by rw [haC_none] at hb; cases hb)
            have hholds_h1 : aC.fact.HoldsAt ε (maskScoped S ρ) h₁ :=
              (Footprints.IndexFact.support?_supports (ε := ε) emptyReadContext aC.fact hsup)
                (maskScoped S ρ) 0 h h₁ trivial (emptyReadContext_holds _ _ _) hholds_h hsup_h1
            have hholds_h1' : aC.fact.HoldsAt ⟨maskScoped S ρ, h₁⟩ (maskScoped S ρ) h₁ :=
              (indexFact_holdsAt_congr_noEntry haC_ne (fun _ _ => rfl)).mp hholds_h1
            refine (rerootFact_sound (ρ := maskScoped S ρ) (ρ' := ρ_entry) (h := h₁) ?_ hreroot).mpr hholds_h1'
            intro s s' p hrt
            cases hs_in : S.contains s with
            | true => simp only [hs_in, ↓reduceIte] at hrt; cases hrt
            | false =>
              simp only [hs_in, Bool.false_eq_true, ↓reduceIte] at hrt
              cases hfc : findKeptChain framed stepK S capSlots 8 s [] with
              | none => simp only [hfc] at hrt; cases hrt
              | some pairC =>
                rcases pairC with ⟨capIdx, chain⟩
                simp only [hfc] at hrt
                cases hcs : capSlots[capIdx]? with
                | none => simp only [hcs] at hrt; cases hrt
                | some capSlot =>
                  simp only [hcs] at hrt
                  split at hrt
                  · rename_i hchain_ok
                    cases hrt
                    rw [hcap_env capIdx capSlot hcs, maskScoped_not_mem (ρ := ρ) hs_in]
                    exact checkKeptChain_sound hk hfr chain hchain_ok
                  · cases hrt
      · -- Rule 2 (`Callback-Pre`)
        cases hca : a.cond with
        | some _ => rw [hca] at h1; cases h1
        | none =>
          rw [hca] at h1
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1
          cases hcbpre : cb.callbackPre with
          | none => rw [hcbpre] at h1; cases h1
          | some pair =>
            rcases pair with ⟨cbArity, preFacts⟩
            rw [hcbpre] at h1
            dsimp only at h1
            obtain ⟨F, hF_mem, hF_ok⟩ := List.any_eq_true.mp h1
            simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hF_ok
            obtain ⟨_, hreroot⟩ := hF_ok
            let preEnv := CallEffects.callbackPreEnv cbArity (argTms.map (instantiate 0 ρ)) r_cb args_cb
            have hF_holds : F.HoldsAt ⟨preEnv, h₁⟩ preEnv h₁ := by
              unfold CallEffects.CallbackParamSpec.PreHolds at hpre
              rw [hcbpre] at hpre
              exact hpre F hF_mem
            refine (rerootFact_sound (ρ := preEnv) (ρ' := ρ_entry) (h := h₁) ?_ hreroot).mpr hF_holds
            intro s s' p hrt
            split at hrt
            · rename_i hrange
              simp only [decide_eq_true_eq] at hrange
              split at hrt
              · rename_i hle_ar
                cases hrt
                simp only [HeapKnowledge.readPath, Option.some.injEq]
                have hplen := parameters_len_sc arity args_cb
                have hpe_s : preEnv s = args_cb.getD (s - 1) .undef :=
                  callbackPreEnv_param hrange.1 hrange.2
                have hre_s : ρ_entry s = args_cb.getD (s - 1) .undef := by
                  simp only [ρ_entry, envOf, List.getD_eq_getElem?_getD, List.cons_append]
                  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
                  simp only [List.getElem?_cons_succ, Nat.add_sub_cancel]
                  rw [List.getElem?_append_left (by omega)]
                  have h1' := parameters_getD_eq (ar := arity) (args := args_cb) (j := j) (by omega)
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < (CallArguments.parameters arity args_cb).length)] using h1'
                rw [hpe_s, hre_s]
              · cases hrt
            · split at hrt
              · rename_i hgt
                cases harg : argTms[s - cbArity - 1]? with
                | none => simp only [harg] at hrt; cases hrt
                | some tm =>
                  simp only [harg] at hrt
                  cases tm with
                  | var actualSlot =>
                    cases hs_act : S.contains actualSlot with
                    | true => simp only [hs_act, ↓reduceIte] at hrt; cases hrt
                    | false =>
                      simp only [hs_act, Bool.false_eq_true, ↓reduceIte] at hrt
                      cases hfc : findKeptChain framed stepK S capSlots 8 actualSlot [] with
                      | none => simp only [hfc] at hrt; cases hrt
                      | some pairC =>
                        rcases pairC with ⟨capIdx, chain⟩
                        simp only [hfc] at hrt
                        cases hcs : capSlots[capIdx]? with
                        | none => simp only [hcs] at hrt; cases hrt
                        | some capSlot =>
                          simp only [hcs] at hrt
                          split at hrt
                          · rename_i hchain_ok
                            cases hrt
                            rw [hcap_env capIdx capSlot hcs]
                            have hpe_outer : preEnv s = ρ actualSlot := by
                              rw [show preEnv s = (argTms.map (instantiate 0 ρ)).getD (s - cbArity - 1) .undef from
                                callbackPreEnv_outer (by omega)]
                              simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                                harg, Option.map_some, Option.getD_some, instantiate, Nat.not_lt_zero,
                                Nat.sub_zero, ↓reduceIte]
                            rw [hpe_outer]
                            exact checkKeptChain_sound hk hfr chain hchain_ok
                          · cases hrt
                  | _ => cases hrt
              · cases hrt

/-- Untrusted proposer for scoped inline closure entry facts (`Callback-Inv` +
`Callback-Pre`) at call site `l_call`, given the observed `stepK` and `framed`
at `l_call`. Every proposed fact is independently re-verified by
`checkScopedFactsAtCall`. -/
def proposeScopedEntryFacts (framed : List Confinement.FrameSpec) (stepK : HeapKnowledge.Knowledge)
    (S : List Nat) (argTms : List Tm) (cb : CallEffects.CallbackParamSpec)
    (capSlots : List Nat) (arity : Nat) : List HeapKnowledge.IndexAtom :=
  if !cb.nonEscaping then []
  else
    let aliasesOf (x : Nat) := HeapLinks.aliases stepK.links x
    let remapCap (x : Nat) : Option Nat :=
      if S.contains x then none
      else capSlots.zipIdx.findSome? fun (cs, idx) =>
        if !S.contains cs && (aliasesOf cs).contains x then some (1 + arity + idx) else none
    let rerootInvSlot (s : Nat) : Option (Nat × List String) :=
      if S.contains s then none
      else match findKeptChain framed stepK S capSlots 8 s [] with
        | some (capIdx, chain) =>
          match capSlots[capIdx]? with
          | some capSlot =>
            if checkKeptChain framed stepK S capSlot chain s then
              some (1 + arity + capIdx, chain.map Prod.fst)
            else none
          | none => none
        | none => none
    let invFacts := stepK.indices.flatMap fun aC =>
      if !aC.fact.entrySlots.isEmpty || !aC.fact.slots.all (!S.contains ·) || !aC.cond.all (!S.contains ·) then []
      else
        match aC.fact.support? emptyReadContext with
        | some sup =>
          if Confinement.FrameSpec.coversUnion framed stepK sup then
            let direct := match aC.fact.mapM remapCap, aC.cond.mapM remapCap with
              | some F', some c' => [{ aC with fact := F', cond := c' }]
              | _, _ => []
            let rerooted := if aC.cond.isNone then
                match rerootFact rerootInvSlot aC.fact with
                | some F' => [{ aC with fact := F', cond := none }]
                | none => []
              else []
            direct ++ rerooted
          else []
        | none => []
    let preFacts := match cb.callbackPre with
      | none => []
      | some (cbArity, rawFacts) =>
        let resolveOuter (m : Nat) : Option (Nat × List String) :=
          match argTms[m]? with
          | some (.var actualSlot) =>
            if S.contains actualSlot then none
            else match findKeptChain framed stepK S capSlots 8 actualSlot [] with
              | some (capIdx, chain) =>
                match capSlots[capIdx]? with
                | some capSlot =>
                  if checkKeptChain framed stepK S capSlot chain actualSlot then
                    some (1 + arity + capIdx, chain.map Prod.fst)
                  else none
                | none => none
              | none => none
          | _ => none
        let root (s : Nat) : Option (Nat × List String) :=
          if 1 ≤ s && s ≤ cbArity then
            if s ≤ arity then some (s, []) else none
          else if s > cbArity then
            resolveOuter (s - cbArity - 1)
          else none
        rawFacts.filterMap fun F =>
          if !F.entrySlots.isEmpty then none
          else (rerootFact root F).map fun F' => ⟨F', none, false⟩
    (invFacts ++ preFacts).eraseDups

end ScopedFactsAtCall

/-! ## Section 6: Untrusted `ScopedTable` & `nonEscaping` Proposers + Combined Walk Check -/

section WalkCheck

/-- Compute the exact `ScopedTable` for a CFG given the start scoped slots
`startSlots` and the scoped closure allocation nodes `scopedMkNodes`.
Uses a fixed-point forward dataflow over the CFG. -/
def proposeScopedTable {ι : Type} (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (startSlots : List Nat) (scopedMkNodes : List Nat) : PolyCalls.ScopedTable := Id.run do
  let nodes := P.toArray
  let cls := claims.toArray
  let n := nodes.size
  let mut tbl : Array (Option (List Nat)) := Array.replicate n none
  let mut dirty : Array Bool := Array.replicate n false
  if start < n then
    tbl := tbl.set! start (some startSlots.eraseDups)
    dirty := dirty.set! start true
  let maxIters := n * 4 + 4
  for _ in List.range maxIters do
    let mut changed := false
    for l in List.range n do
      if dirty.getD l false then
        dirty := dirty.set! l false
        match tbl.getD l none, nodes[l]? with
        | some S, some node =>
          let resScoped :=
            scopedMkNodes.contains l ||
            match node.expression with
            | .var s => S.contains s
            | _ => false
          let edges : List (ControlFlow.Target × Bool × Bool) :=
            (match node.continuation with
             | .ret => []
             | .bind next => [(next, true, resScoped)]
             | .effect next => [(next, false, false)]
             | .branch yes no => [(yes, false, false), (no, false, false)]
             | .branchBind yes no => [(yes, true, false), (no, true, false)]
             | .tagBind _ yes no => [(yes, true, resScoped), (no, true, resScoped)]) ++
            (match node.handler with | none => [] | some t => [(t, true, false)])
          for (t, pushed, resSc) in edges do
            if let some c' := cls[t.label]? then
              let nextW := c'.context.length
              let S' := (List.range nextW).filter fun y =>
                let src := PointClaims.slot t.mapping y
                if pushed then (if src == 0 then resSc else S.contains (src - 1)) else S.contains src
              match tbl.getD t.label none with
              | none =>
                tbl := tbl.set! t.label (some S')
                dirty := dirty.set! t.label true
                changed := true
              | some prev =>
                let merged := (prev ++ S').eraseDups
                if merged.length > prev.length then
                  tbl := tbl.set! t.label (some merged)
                  dirty := dirty.set! t.label true
                  changed := true
        | _, _ => pure ()
    if !changed then break
  return ⟨tbl.map (·.getD [])⟩

/-- Fast syntactic pre-check for `PassProposals`: whether callback parameter
at entry slot `entrySlot` can be safely marked `nonEscaping = true` in `P`
(no syntactic escape: only var copies, safe tags, direct invokes, or passing
as a call argument / inline closure capture). Exact soundness is always
re-verified by `checkScopedNode`. -/
def proposeNonEscaping {ι : Type} (P : Program) (claims : List (PointClaim ι))
    (start : Nat) (entrySlot : Nat) : Bool :=
  let mkNodes := (List.range P.length).filter fun l =>
    match P[l]? with
    | some nd => match nd.expression with
      | .makeAt (.graph _ _ _ _ _ .call false _) _ _ => true
      | _ => false
    | none => false
  let st := proposeScopedTable P claims start [entrySlot] mkNodes
  (List.range P.length).all fun l =>
    match P[l]?, st.slots[l]? with
    | some node, some S =>
      if S.isEmpty then true
      else
        let exprOk :=
          if !tmMentionsAny S 0 node.expression then true
          else match node.expression with
            | .var s => S.contains s
            | .test tag (.var s) => S.contains s && tagSafeForMask tag
            | .invoke (.var fnSlot) recv argTms =>
                if S.contains fnSlot then
                  !tmMentionsAny S 0 recv && !tmMentionsAnyList S 0 argTms
                else
                  !tmMentionsAny S 0 recv &&
                  argTms.all fun a => !tmMentionsAny S 0 a || match a with | .var _ => true | _ => false
            | .makeAt (.graph _ _ _ _ _ .call false _) _ _ => true
            | _ => false
        let resScoped :=
          mkNodes.contains l ||
          match node.expression with
          | .var s => S.contains s
          | _ => false
        let retOk := match node.continuation with
          | .ret => !resScoped
          | .tagBind tag _ _ => !resScoped || tagSafeForMask tag
          | .branch _ _ | .branchBind _ _ => !resScoped
          | _ => true
        exprOk && retOk
    | _, _ => true

/-- Per-node combined scoped-callback check (Sections 3–5):
1. Non-escape & `ScopedTable` discipline (`checkScopedNode`).
2. When `node.expression` mentions a scoped slot, `LocalConfinement` does not
   rely on an erased call effect (`confinedCallNormal`, `oldPublicCallNormal`,
   `modOutsideNodes`, or `specKeepsOldPublic` of `modCallSpec`).
3. `@callbackRequires` check at direct `CbCallNode`s (`callbackPreCheckOk`).
4. At every `CallInst`: `checkForwardPre` for forwarded outer callbacks,
   capture non-escape compatibility (`capSlots` non-scoped, except `capCbIdx`
   when `capNonEscaping = true`), and `checkScopedFactsAtCall` for scoped inline
   closure `entryFacts` (both `.closed` and `.joinInline`). -/
def checkGoalScopedNode {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (claims : List (PointClaim ι)) (polyCodes : List (PolyCalls.PolyCodeEntry ι))
    (g : PolyCalls.Goal) (conf : LocalConfinement.Table) (l : Nat) (node : Node)
    (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (stepEffect : Option (HeapExpressionRules.StepEvidence ι)) : Bool :=
  let S := g.scopedSlots.at l
  let neOk := checkScopedNode G claims g conf l c node deriv stepEffect
  let confDisjOk :=
    if !tmMentionsAny S 0 node.expression then true
    else
      let nc := conf.at l
      !LocalConfinement.confinedCallNormal G images codes sums c node stepK deriv nc &&
      !LocalConfinement.oldPublicCallNormal G images codes sums c node stepK deriv nc &&
      conf.modOutsideNodes.all (·.1 != l) &&
      (LocalConfinement.modCallSpec G images codes sums c node stepK deriv).all
        (!LocalConfinement.specKeepsOldPublic nc.owned nc.ownedArr nc.freshFields ·)
  let preOk := match g.selfPoly with
    | some sp => callbackPreCheckOk sp S l c node stepK
    | none => true
  let ciOk := match g.callInsts.find? (·.node == l), node.expression with
    | some ci, .invoke (.var _) _ argTms =>
      match deriv.bind ExpressionEffects.selectedEffect with
      | some eff =>
        match eff.poly with
        | some calleePe =>
          let framed := g.framedAt (some conf) l
          ci.insts.zipIdx.all fun (ik, k) =>
            let cbs := calleePe.callbacks.filter (·.effectVar == k)
            match ik with
            | .empty => true
            | .forwardVar outerVar _ _ =>
              match g.selfPoly with
              | some sp => cbs.all fun cb => checkForwardPre sp l argTms outerVar cb S
              | none => false
            | .closed _ cbSlot polyCodeIdx =>
              match polyCodes[polyCodeIdx]?, (g.closures.at l).find? (·.1 == cbSlot) with
              | some pce, some (_, orig) =>
                orig.capSlots.all (!S.contains ·) &&
                cbs.all fun cb => checkScopedFactsAtCall framed stepK S argTms cb orig.capSlots pce.entry.arity pce.entryFacts
              | _, _ => false
            | .joinInline outerVar _ cbSlot polyCodeIdx _ =>
              let outerPreEmpty := match g.selfPoly with
                | some sp => (sp.pe.callbacks.filter (·.effectVar == outerVar)).all (·.callbackPre.isNone)
                | none => false
              outerPreEmpty &&
              match polyCodes[polyCodeIdx]?, (g.closures.at l).find? (·.1 == cbSlot) with
              | some pce, some (_, orig) =>
                let capOk := match pce.kind with
                  | .wrapper _ capCbIdx _ capNonEscaping =>
                    orig.capSlots.zipIdx.all fun (cs, i) => !S.contains cs || (i == capCbIdx && capNonEscaping)
                  | _ => false
                capOk &&
                cbs.all fun cb => checkScopedFactsAtCall framed stepK S argTms cb orig.capSlots pce.entry.arity pce.entryFacts
              | _, _ => false
        | none => false
      | none => false
    | none, _ => true
    | some _, _ => false
  neOk && confDisjOk && preOk && ciOk

theorem checkGoalScopedNode_reassign {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (η : MixedAssignment ι) (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ProgramCertificates.ReadSummary ι)) (claims : List (PointClaim ι))
    (polyCodes : List (PolyCalls.PolyCodeEntry ι)) (g : PolyCalls.Goal)
    (conf : LocalConfinement.Table) (l : Nat) (node : Node) (c : PointClaim ι)
    (stepK : HeapKnowledge.Knowledge) (deriv : Option (ProgramCertificates.Evidence ι))
    (stepEffect : Option (HeapExpressionRules.StepEvidence ι)) :
    checkGoalScopedNode (reassign G η) (images.reassign η) codes sums claims polyCodes g conf l node c stepK deriv stepEffect =
      checkGoalScopedNode G images codes sums claims polyCodes g conf l node c stepK deriv stepEffect := by
  unfold checkGoalScopedNode
  simp only [checkScopedNode_reassign, LocalConfinement.confinedCallNormal_reassign,
    LocalConfinement.oldPublicCallNormal_reassign, LocalConfinement.modCallSpec_reassign]

/-- Diagnostic message when `checkGoalScopedNode` refuses node `l`. -/
def diagnoseScopedNode {ι : Type} [DecidableEq ι] (G : NormalGraph ι)
    (images : InstanceImageCheck G) (codes : CodeEntry ι → Bool)
    (sums : List (ProgramCertificates.ReadSummary ι))
    (claims : List (PointClaim ι)) (polyCodes : List (PolyCalls.PolyCodeEntry ι))
    (g : PolyCalls.Goal) (conf : LocalConfinement.Table) (l : Nat) (node : Node)
    (c : PointClaim ι) (stepK : HeapKnowledge.Knowledge)
    (deriv : Option (ProgramCertificates.Evidence ι))
    (stepEffect : Option (HeapExpressionRules.StepEvidence ι)) : String :=
  let S := g.scopedSlots.at l
  if !checkScopedNode G claims g conf l c node deriv stepEffect then
    s!"poly effect at node {l}: scoped callback escape or edge mismatch (scoped slots {S})"
  else if !(match g.selfPoly with | some sp => callbackPreCheckOk sp S l c node stepK | none => true) then
    s!"poly effect at node {l}: @callbackRequires precondition not established"
  else if !checkGoalScopedNode G images codes sums claims polyCodes g conf l node c stepK deriv stepEffect then
    s!"poly effect at node {l}: scoped callback call-site invariant/precondition check failed"
  else
    s!"poly effect at node {l}: scoped callback check ok"

/-- Whether every slot referenced by `k` (including level-addressed separation
facts) is in-bounds (`< width`) and outside the scoped slot list `S`. -/
def knowledgeDisjointFrom (width : Nat) (S : List Nat) (k : HeapKnowledge.Knowledge) : Bool :=
  let d := k.separation.depth
  k.separation.facts.all (fun f =>
    let s := d - 1 - f.slot
    f.slot < d && s < width && !S.contains s &&
    f.partners.all fun (p, _) =>
      let ps := d - 1 - p
      p < d && ps < width && !S.contains ps) &&
  k.cells.all (fun f => f.slot < width && !S.contains f.slot) &&
  k.values.all (fun f => f.slot < width && !S.contains f.slot) &&
  k.links.all (fun g => g.cell < width && !S.contains g.cell && g.value < width && !S.contains g.value) &&
  k.elems.all (fun e => e.slot < width && !S.contains e.slot && e.cond.all (fun b => b < width && !S.contains b)) &&
  k.indices.all (fun a => a.fact.slots.all (fun s => s < width && !S.contains s) &&
    a.cond.all (fun b => b < width && !S.contains b))

theorem knowledgeDisjointFrom_holds_congr {width : Nat} {S : List Nat} {k : HeapKnowledge.Knowledge}
    {ε : HeapKnowledge.EntryState} {ρ₁ ρ₂ : Env} {h : Heap}
    (hdisj : knowledgeDisjointFrom width S k = true)
    (hagree : ∀ x, x < width → S.contains x = false → ρ₂ x = ρ₁ x)
    (hk : HeapKnowledge.Holds k ε ρ₁ h) :
    HeapKnowledge.Holds k ε ρ₂ h := by
  simp only [knowledgeDisjointFrom, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at hdisj
  obtain ⟨⟨⟨⟨⟨hsep, hcells⟩, hvals⟩, hlinks⟩, helems⟩, hidx⟩ := hdisj
  obtain ⟨hc, hv, hl, hs, he, hi⟩ := hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have ⟨hlt, hnm⟩ := hcells f hf
    rw [hagree f.slot hlt hnm]; exact hc f hf
  · intro f hf
    have ⟨hlt, hnm⟩ := hvals f hf
    rw [hagree f.slot hlt hnm]; exact hv f hf
  · intro g hg
    have ⟨⟨⟨hclt, hcnm⟩, hvlt⟩, hvnm⟩ := hlinks g hg
    rw [hagree g.cell hclt hcnm, hagree g.value hvlt hvnm]
    exact hl g hg
  · intro a ha
    have ⟨⟨⟨hslot_lt, hsw⟩, hsnm⟩, hparts⟩ := hsep a ha
    have ⟨_, hsp⟩ := hs a ha
    refine ⟨hslot_lt, fun p hp => ?_⟩
    have ⟨⟨hplt, hpw⟩, hpnm⟩ := hparts p hp
    have ⟨_, hap⟩ := hsp p hp
    refine ⟨hplt, fun g hg l l' hAt1 hAt2 => ?_⟩
    rw [hagree (k.separation.depth - 1 - a.slot) hsw hsnm] at hAt1
    rw [hagree (k.separation.depth - 1 - p.1) hpw hpnm] at hAt2
    exact hap g hg l l' hAt1 hAt2
  · intro a ha hcond
    have ⟨⟨hslt, hsnm⟩, hco⟩ := helems a ha
    rw [hagree a.slot hslt hsnm]
    refine he a ha fun b hb => ?_
    have hco' : b < width ∧ S.contains b = false := by simpa [hb] using hco
    rw [← hagree b hco'.1 hco'.2]; exact hcond b hb
  · intro a ha hcond
    have ⟨hslots, hco⟩ := hidx a ha
    have h1 := hi a ha fun b hb => by
      have hco' : b < width ∧ S.contains b = false := by simpa [hb] using hco
      rw [← hagree b hco'.1 hco'.2]; exact hcond b hb
    exact (HeapKnowledge.IndexFact.holdsAt_congr (fun s hs =>
      let ⟨hlt, hnm⟩ := hslots s hs
      (hagree s hlt hnm).symm)).mp h1

/-- Whether every written assertion `(l, k)` in `assertions` is disjoint from
the scoped slots at `l` (or there are no scoped slots/closures at all). -/
def assertionsDisjointFrom {ι : Type} (claims : List (PointClaim ι)) (g : PolyCalls.Goal)
    (assertions : List (Nat × HeapKnowledge.Knowledge)) : Bool :=
  (g.scopedSlots.slots.all (·.isEmpty) && g.scopedMkNodes.isEmpty) ||
  assertions.all fun (l, k) =>
    knowledgeDisjointFrom ((claims[l]?).map (·.context.length) |>.getD 0) (g.scopedSlots.at l) k

end WalkCheck

end Verification.ScopedCallbacks


