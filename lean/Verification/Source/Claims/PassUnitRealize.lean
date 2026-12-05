module

public import Verification.Source.Claims.PassUnitLink
public import Verification.Semantics.Safety.ComponentTags
import all Verification.Source.SourceRequests
import all Verification.Source.Claims.FragmentFront

@[expose] public section

/-! # The single pass's unit theorem: realizing a file's interfaces

A unit's acceptance assumes, through `EnvOk` of its inputs, values for its
module slots. This module defines the environment that discharges them (the
module's functions as graph code closures, `ModuleCode`, at every depth of
unfolding, `approx`), proves that a closure whose code meets its signatures
meets its arrow wherever its captures meet theirs below the budget
(`closure_meets_below`), that a safe unit request is graph code at its
signature (`unitSpec_of_requestSafe`), and that over a set of units closed
under their links every unfolding meets its interface at every budget
(`approx_meets`), so that each closed unit's inputs are met by the module's
environment (`approx_envOk`). The definitions and the residue are presented in
docs/SINGLE-PASS-THEOREM.md, section 4. -/

namespace Verification.SourceClaimJson.PassUnit
variable {ε : Verification.HeapKnowledge.EntryState}
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore

/-! ## The module's environment -/

/-- What a module slot of a unit's frame holds: the value of a module
function of the file (a unit, linked), or values from outside the file's
functions (an import, a host value, a module constant or cell the
initialization binds), one per depth of unfolding: an import's value is its
own module's environment at that depth. -/
inductive Slot (U : Type) where
  | linked (u : U)
  | outside (v : Nat → Tm)

/-- **A module function's code**: its graph code (arity, node lists, start,
kind), the object it is (fields and identity), per capture, in frame order
after its receiver and parameters, its type and what it holds, and the
separation of its frames. -/
structure ModuleCode (ι U : Type) where
  arity : Nat
  exprs : List Tm
  conts : List (ControlFlow.Continuation × Option ControlFlow.Target)
  start : Nat
  kind : Invoke
  fields : List (PropKey × Nat)
  oid : Nat
  captures : List (Ty ι)
  slots : List (Slot U)
  /-- The separation its calls' frames assume: its module cells' apart
  (`moduleCellSeparation`), at the frame's depth. -/
  sep : HeapSeparation.Separation := {}
  /-- The module-confined entry seed its calls' frames assume (`ConfinedEntry`). -/
  confined : EffectSpecCheck.ConfinedEntry := {}
  /-- The component whose code it is: the ghost tag of its frames. -/
  comp : ComponentTag

/-- What a slot holds at depth `i`, with each linked function's value given
by `f`. -/
def Slot.valueAt {U : Type} (f : U → Tm) (i : Nat) : Slot U → Tm
  | .linked u => f u
  | .outside v => v i

/-- The closure of a module function's code over the captured values `vs`,
its frames tagged with its component. -/
def ModuleCode.closure {ι U : Type} (c : ModuleCode ι U) (vs : List Tm) : Tm :=
  .objAt c.fields (.graph c.arity c.exprs c.conts c.start vs c.kind false c.comp) c.oid

/-- The captured values of a function's closure at depth `i + 1`, its linked
functions given by `f` (the depth-`i` environment). -/
def ModuleCode.captured {ι U : Type} (c : ModuleCode ι U) (f : U → Tm) (i : Nat) : List Tm :=
  c.slots.map (Slot.valueAt f i)

/-- **The module's environment, unfolded `n` times**: each function's
closure, whose linked captures hold the other functions' closures unfolded
once less, and whose outside captures hold their values at that depth; at depth `0` the
linked captures hold `null`. A run of at most `n` steps calls through at most
`n` closures, so the depth-`n` environment is the one a budget-`n` run sees. -/
def approxEnv {ι U : Type} (code : U → ModuleCode ι U) : Nat → U → Tm
  | 0 => fun _ => .nul
  | n + 1 => fun u => (code u).closure ((code u).captured (approxEnv code n) n)

/-- The value of each module function at depth `n`: its closure over the
environment one depth below. -/
def approx {ι U : Type} (code : U → ModuleCode ι U) (n : Nat) (u : U) : Tm :=
  approxEnv code (n + 1) u

/-- Every outside value is a closed value, at every depth. -/
def OutsideValues {ι U : Type} (code : U → ModuleCode ι U) : Prop :=
  ∀ u v, Slot.outside v ∈ (code u).slots → ∀ i, isVal (v i) = true ∧ Scoped 0 (v i)

theorem closure_scoped {ι U : Type} (c : ModuleCode ι U) {vs : List Tm} (h : ∀ v ∈ vs, Scoped 0 v) :
    Scoped 0 (c.closure vs) := by
  simpa [ModuleCode.closure, Scoped] using h

theorem captured_values {ι U : Type} {code : U → ModuleCode ι U} (ho : OutsideValues code) {f : U → Tm}
    (hf : ∀ d, isVal (f d) = true ∧ Scoped 0 (f d)) (u : U) (i : Nat) :
    ∀ v ∈ (code u).captured f i, isVal v = true ∧ Scoped 0 v := by
  intro v hv
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hv
  cases s with
  | linked d => exact hf d
  | outside v => exact ho u v hs i

theorem approxEnv_value {ι U : Type} {code : U → ModuleCode ι U} (ho : OutsideValues code) :
    ∀ n u, isVal (approxEnv code n u) = true ∧ Scoped 0 (approxEnv code n u) := by
  intro n
  induction n with
  | zero => intro u; exact ⟨rfl, by simp [approxEnv, Scoped]⟩
  | succ n ih =>
    intro u
    exact ⟨rfl, closure_scoped _ fun v hv => (captured_values ho ih u n v hv).2⟩

theorem captured_get {ι U : Type} {c : ModuleCode ι U} {f : U → Tm} {i k : Nat} {s : Slot U}
    (hs : c.slots[k]? = some s) : (c.captured f i)[k]? = some (s.valueAt f i) := by
  simp only [ModuleCode.captured, List.getElem?_map, hs, Option.map_some]

/-! ## Stable unfoldings -/

/-- **An acyclic module of constant outside values**, ranked by `ht`: each
linked slot of a function names a function of smaller height, and each
outside slot holds one value at every depth (an audited realm value). -/
def StableLayout {ι U : Type} (code : U → ModuleCode ι U) (ht : U → Nat) : Prop :=
  ∀ u s, s ∈ (code u).slots → (∃ u', s = .linked u' ∧ ht u' < ht u) ∨ ∃ c, s = .outside fun _ => c

/-- **One unfolding past the height** (`approx_stable`, the framed
acceptance draft's "Initialization"): in an acyclic module whose outside
slots are constant in the depth, a function's closure is the same at every
depth from its height on. With no linked slot (height `0`) it is the same
at every depth. -/
theorem approx_stable {ι U : Type} {code : U → ModuleCode ι U} {ht : U → Nat} (hs : StableLayout code ht) :
    ∀ u n k, ht u ≤ n → ht u ≤ k → approx code n u = approx code k u := by
  suffices h : ∀ m u, ht u ≤ m → ∀ n k, ht u ≤ n → ht u ≤ k → approx code n u = approx code k u from
    fun u => h (ht u) u (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro u hu n k _ _
    simp only [approx, approxEnv]
    congr 1
    unfold ModuleCode.captured
    apply List.map_congr_left
    intro s hm
    rcases hs u s hm with ⟨u', rfl, hlt⟩ | ⟨c, rfl⟩
    · omega
    · rfl
  | succ m ih =>
    intro u hu n k hn hk
    simp only [approx, approxEnv]
    congr 1
    unfold ModuleCode.captured
    apply List.map_congr_left
    intro s hm
    rcases hs u s hm with ⟨u', rfl, hlt⟩ | ⟨c, rfl⟩
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact ih u' (by omega) n' k' (by omega) (by omega)
    · rfl

section
variable {ι : Type}

/-! ## Helpers for polymorphic module rows -/

private theorem tmValsArgs_mem_of_mem {vs : List Tm} {u : Tm} (hu : u ∈ vs) {x : Val} (hx : x ∈ CallEffects.tmVals u) :
    x ∈ CallEffects.tmValsArgs vs := by
  induction vs with
  | nil => cases hu
  | cons a rest ih =>
    simp only [CallEffects.tmValsArgs, List.mem_append]
    rcases List.mem_cons.mp hu with rfl | hu
    · exact .inl hx
    · exact .inr (ih hu)

private theorem noPrivRef_closure_capture {P : Nat → Prop} {fs : List (PropKey × Nat)}
    {arity start : Nat} {E : List Tm} {K : List (ControlFlow.Continuation × Option ControlFlow.Target)}
    {vs : List Tm} {kind : Invoke} {rest : Bool} {comp : ComponentTag} {oid : Nat}
    (h : CallEffects.NoPrivRef P (.objAt fs (.graph arity E K start vs kind rest comp) oid)) :
    ∀ u ∈ vs, CallEffects.NoPrivRef P u := by
  intro u hu x hx l hl
  exact h x (by
    simp only [CallEffects.tmVals, List.mem_cons, List.mem_append]
    exact .inr (.inr (tmValsArgs_mem_of_mem hu hx))) l hl

private theorem interleavedAt_mono_noLeak {own : CallEffects.EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat} {wp : CallEffects.WorldPreds}
    {ρ : Env} {h₀ : Heap} {nl₁ nl₂ : (Nat → Prop) → Prop}
    (hsub : ∀ P, nl₁ P → nl₂ P) {owned : Nat → Prop} {h : Heap}
    (hi : CallEffects.InterleavedAt own I nVars wp ρ h₀ nl₂ owned h) :
    CallEffects.InterleavedAt own I nVars wp ρ h₀ nl₁ owned h := by
  induction hi with
  | refl => exact .refl
  | ownStep _ hst ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hst
    exact ih.ownStep ⟨h1, h2, h3, h4, h5, h6, h7,
      fun P E hP hE hcov hnl => h8 P E hP hE hcov (hsub P hnl)⟩
  | cbStep _ hk hI ih => exact ih.cbStep hk hI

private theorem parameters_len (n : Nat) (xs : List Tm) : (CallArguments.parameters n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [CallArguments.parameters, ih]

private theorem interleaved_mono_noLeak {own : CallEffects.EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat} {wp : CallEffects.WorldPreds}
    {ρ : Env} {h₀ h : Heap} {nl₁ nl₂ : (Nat → Prop) → Prop}
    (hsub : ∀ P, nl₁ P → nl₂ P)
    (hi : CallEffects.Interleaved own I nVars wp ρ h₀ h nl₂) :
    CallEffects.Interleaved own I nVars wp ρ h₀ h nl₁ :=
  let ⟨owned, h1⟩ := hi; ⟨owned, interleavedAt_mono_noLeak hsub h1⟩

private theorem interleavedAt_congr {own : CallEffects.EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {wp₁ wp₂ : CallEffects.WorldPreds} {ρ₁ ρ₂ : Env} {h₀ : Heap}
    {nl : (Nat → Prop) → Prop}
    (hbnd : ∀ l, l < h₀.length → own.bnd wp₁ ρ₁ h₀ l = own.bnd wp₂ ρ₂ h₀ l)
    (hmod : ∀ l, l < h₀.length → wp₁.modLoc l = wp₂.modLoc l)
    {owned : Nat → Prop} {h : Heap}
    (hi : CallEffects.InterleavedAt own I nVars wp₁ ρ₁ h₀ nl owned h) :
    CallEffects.InterleavedAt own I nVars wp₂ ρ₂ h₀ nl owned h := by
  induction hi with
  | refl => exact .refl
  | ownStep _ hst ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hst
    refine ih.ownStep ⟨h1, h2, ?_, ?_, h5, h6, h7, ?_⟩
    · intro l v hlt hv; rw [← hbnd l hlt]; exact h3 l v hlt hv
    · intro l hlt hkp hd hms hno
      exact h4 l hlt (fun h0 => by rw [hbnd l h0]; exact hkp h0) hd hms hno
    · intro P E hP hE hcov hnl
      exact h8 P E hP hE (fun l h0 hnp hm => by rw [hbnd l h0]; exact hcov l h0 hnp (by rw [← hmod l h0]; exact hm)) hnl
  | cbStep _ hk hI ih => exact ih.cbStep hk hI

private theorem interleaved_congr {own : CallEffects.EffectSpec}
    {I : Nat → Val → List Val → Heap → Heap → Prop} {nVars : Nat}
    {wp₁ wp₂ : CallEffects.WorldPreds} {ρ₁ ρ₂ : Env} {h₀ h : Heap}
    {nl : (Nat → Prop) → Prop}
    (hbnd : ∀ l, l < h₀.length → own.bnd wp₁ ρ₁ h₀ l = own.bnd wp₂ ρ₂ h₀ l)
    (hmod : ∀ l, l < h₀.length → wp₁.modLoc l = wp₂.modLoc l)
    (hi : CallEffects.Interleaved own I nVars wp₁ ρ₁ h₀ h nl) :
    CallEffects.Interleaved own I nVars wp₂ ρ₂ h₀ h nl :=
  let ⟨owned, h1⟩ := hi; ⟨owned, interleavedAt_congr hbnd hmod h1⟩

private theorem effectRegion_mem_of_env_eq {r : CallEffects.EffectRegion} {wp : CallEffects.WorldPreds} {n : Nat}
    {ρ₁ ρ₂ : Env} {h : Heap} {l : Nat}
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

private theorem effectSpec_bnd_of_env {spec : CallEffects.EffectSpec} {wp : CallEffects.WorldPreds} {n : Nat}
    {ρ₁ ρ₂ : Env} {h : Heap} (hb : spec.belowRow n = true) (heq : ∀ x ≤ n, ρ₁ x = ρ₂ x) (l : Nat) :
    spec.bnd wp ρ₁ h l = spec.bnd wp ρ₂ h l := by
  unfold CallEffects.EffectSpec.bnd CallEffects.EffectSpec.cov
  congr 2
  apply List.filter_congr
  intro e hm
  exact effectRegion_mem_of_env_eq (List.all_eq_true.mp hb e hm) heq

private theorem effectRegion_mem_pastReceiver {r r' : CallEffects.EffectRegion} {wp : CallEffects.WorldPreds} {n : Nat}
    {ρ₁ ρ₂ : Env} {h : Heap} {l : Nat}
    (hb : r.belowRow n = true)
    (hp : r.renameM (fun p => if p = 0 then none else some (p - 1)) = some r')
    (heq : ∀ x, 1 ≤ x → x ≤ n → ρ₁ x = ρ₂ x) :
    r.mem wp ρ₁ h l = r.mem wp ρ₂ h l := by
  cases r with
  | base br =>
    cases br with
    | cls _ | all | allFields => rfl
    | field x _ | fields x | cells x | viewBuffer x _ | path x _ _ | pathFields x _ | pathCells x _ | spine x _ | elemSpines x _ =>
      have hx : x ≤ n := by simpa [CallEffects.EffectRegion.belowRow] using hb
      have hne0 : x ≠ 0 := by
        intro h0; subst h0
        simp [CallEffects.EffectRegion.renameM, CallEffects.renameBaseRegionM] at hp
      simp [CallEffects.EffectRegion.mem, Footprints.Region.mem, heq x (by omega) hx]
  | reach x acc =>
    have hx : x ≤ n := by simpa [CallEffects.EffectRegion.belowRow] using hb
    have hne0 : x ≠ 0 := by
      intro h0; subst h0
      simp [CallEffects.EffectRegion.renameM] at hp
    simp [CallEffects.EffectRegion.mem, CallEffects.reachMem, heq x (by omega) hx]
  | modState | fields => rfl

private theorem effectSpec_bnd_pastReceiver {spec : CallEffects.EffectSpec} {wp : CallEffects.WorldPreds} {n : Nat}
    {ρ₁ ρ₂ : Env} {h : Heap} (hb : spec.belowRow n = true)
    (hp : (EffectJson.effectSpecPastReceiver spec).isSome = true)
    (heq : ∀ x, 1 ≤ x → x ≤ n → ρ₁ x = ρ₂ x) (l : Nat) :
    spec.bnd wp ρ₁ h l = spec.bnd wp ρ₂ h l := by
  obtain ⟨sp', hsp'⟩ := Option.isSome_iff_exists.mp hp
  simp only [EffectJson.effectSpecPastReceiver, Option.map_eq_some_iff] at hsp'
  obtain ⟨es', hes', -⟩ := hsp'
  unfold CallEffects.EffectSpec.bnd CallEffects.EffectSpec.cov
  congr 2
  apply List.filter_congr
  intro e hm
  have hmem : ∃ y ∈ es', ((e.1.renameM fun p => if p = 0 then none else some (p - 1)).map (·, e.2)) = some y := by
    clear hb heq
    generalize hse : spec.entries = es at hm hes'
    clear hse
    induction es generalizing es' with
    | nil => cases hm
    | cons a rest ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hes'
      obtain ⟨y, hy, rest', hrest', rfl⟩ := hes'
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨y, List.mem_cons_self, hy⟩
      · obtain ⟨y', hy', hfy'⟩ := ih rest' hm' hrest'
        exact ⟨y', List.mem_cons_of_mem _ hy', hfy'⟩
  obtain ⟨y, _, hy⟩ := hmem
  simp only [Option.map_eq_some_iff] at hy
  obtain ⟨r', hr', _⟩ := hy
  exact effectRegion_mem_pastReceiver (List.all_eq_true.mp hb e hm) hr' heq

private theorem safePostExcV_grow {Ξ T : Fam} {Q : HeapObservations.WPost} {R : HeapObservations.WExcV} {b : Nat} :
    ∀ {n W h t}, b ≤ h.length → HeapObservations.SafePostExcV Ξ T Q R n W h t →
      HeapObservations.SafePostExcV Ξ T (fun k U h' v => Q k U h' v ∧ b ≤ h'.length)
        (fun k U h' e => R k U h' e ∧ b ≤ h'.length) n W h t := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hs; exact hs
  | succ n ih =>
    intro W h t hb hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hrf, ?_⟩
    rcases hs with (⟨hv, hT, hQ⟩ | ⟨v, hraise, hsc, hΞ, hR⟩) | ⟨U, h', t', hx, hu, step, hh, hs⟩
    · exact .inl (.inl ⟨hv, hT, hQ, hb⟩)
    · exact .inl (.inr ⟨v, hraise, hsc, hΞ, hR, hb⟩)
    · exact .inr ⟨U, h', t', hx, hu, step, hh, ih (Nat.le_trans hb (Footprints.step_length_le step)) hs⟩

/-! ## A module row's specification -/

/-- **A module function's code at one of its signatures** (`RowSpec`): code
of `arity`, collecting no rest, whose effect is one module code realizes
(`Effect.belowRow`: below its arity, a postcondition over the result, the
receiver and its parameters admitted), safe, run at every component, from
every frame meeting the signature's, its precondition and the separation
`sep`, at the signature's result and its specification on both exits
(`Exits.exitPostW`), or, for an effect-polymorphic row (`row.effect.poly = some pe`),
the corresponding `Interleaved` polymorphic contract. -/
def RowSpec (G : NormalGraph ι) (arity : Nat) (E : List Tm)
    (K : List (ControlFlow.Continuation × Option ControlFlow.Target)) (start : Nat)
    (Cs : List (Ty ι)) (row : CallEffects.Arrow (Ty ι)) (sep : HeapSeparation.Separation)
    (ce : EffectSpecCheck.ConfinedEntry := {}) : Prop :=
  arity ≤ row.arguments.length ∧ row.effect.belowRow arity = true ∧
  match row.effect.poly with
  | none =>
    ∀ n W h L comp, EnvOk G (codeFrame arity row Cs none) (envOf L .nul) n W → WorldAdm W →
      HeapOk n W h → RefsOk W (.goto E K start L .nul comp) → CallArguments.Values L →
      PreAt row.effect (none : Option (Ty ι)) L h → HeapSeparation.Holds sep (envOf L .nul) →
      ce.HoldsAlways h W (envOf L .nul) →
      ∀ r args, FrameValues arity (none : Option (Ty ι)) L r args →
        HeapObservations.SafePostExcV (excOf G)
          (row.effect.result (meaning G row.result) (framePromised row.effect (frameOffset (none : Option (Ty ι))) L))
          (row.effect.exitPostW .normal r args W h) (row.effect.exitPostW .exceptional r args W h)
          n W h (.goto E K start L .nul comp)
  | some pe =>
    ∀ (cbSigs : Nat → Fam × ArgFam × Fam),
      (∀ c ∈ pe.callbacks, cbSigOf G (meaning G) (row.arguments.getD c.param [])
        (cbSigs c.param).1 (cbSigs c.param).2.1 (cbSigs c.param).2.2) →
      ∀ n W h L comp,
        PolyCalls.ScopedEnvOk G ((pe.callbacks.filter (·.nonEscaping)).map (·.param + 1))
          (codeFrame arity row Cs none) (envOf L .nul) n W → WorldAdm W →
        HeapOk n W h → RefsOk W (.goto E K start L .nul comp) → CallArguments.Values L →
        PreAt row.effect (none : Option (Ty ι)) L h → HeapSeparation.Holds sep (envOf L .nul) →
        ce.Holds h W (envOf L .nul) →
        ∀ r args vs, L = r :: CallArguments.parameters arity args ++ vs →
          ∀ (I : Nat → Val → List Val → Heap → Heap → Prop),
            (∀ c ∈ pe.callbacks, CallEffects.Anchored (I c.effectVar) (args.getD c.param .undef)) →
            (∀ idx B, pe.bounds[idx]? = some B →
              ∀ r_cb args_cb h₁ h₂,
                CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv r args) h h₁
                  (fun P => pe.ownConfined = true ∧ ∀ j, j < Cs.length → CallEffects.NoPrivRef P (vs.getD j .nul)) →
                B.Same (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv r args) h h₁ →
                I idx r_cb args_cb h₁ h₂ → B.Holds (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv r args) h₁ h₂) →
            (∀ c ∈ pe.callbacks,
              let cb := args.getD c.param .undef
              cb ≠ .undef → cb ≠ .nul →
              ∀ (m : Nat) (hm : m < n) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) W) V →
                WorldAdm V → ∀ (h₁ : Heap), HeapOk m V h₁ → RefsOk V cb →
                  CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv r args) h h₁
                    (fun P => pe.ownConfined = true ∧ ∀ j, j < Cs.length → CallEffects.NoPrivRef P (vs.getD j .nul)) →
                  (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv r args) h h₁) →
                  ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m V r_cb → RefsOk V r_cb →
                  ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
                    (cbSigs c.param).2.1 m V args_cb →
                    c.PreHolds args r_cb args_cb h₁ →
                    ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
                      HeapObservations.SafePostExcV (excOf G) (cbSigs c.param).2.2
                        (fun _ _ h₂ _ => I c.effectVar r_cb args_cb h₁ h₂)
                        (fun _ _ _ _ => True) m V h₁ res_cb) →
            HeapObservations.SafePostExcV (excOf G)
              (row.effect.result (meaning G row.result) (framePromised row.effect (frameOffset (none : Option (Ty ι))) L))
              (fun k' V' h' u => row.effect.exitPostW .normal r args W h k' V' h' u ∧
                CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv r args) h h'
                  (fun P => pe.ownConfined = true ∧ ∀ j, j < Cs.length → CallEffects.NoPrivRef P (vs.getD j .nul)))
              (row.effect.exitPostW .exceptional r args W h) n W h (.goto E K start L .nul comp)

/-- **Graph code at a signature is module code at it** (proved). -/
theorem rowSpec_of_graphCodeSpec {G : NormalGraph ι} {arity E K start Cs row}
    (hs : GraphCodeSpec G arity E K start Cs row) : RowSpec G arity E K start Cs row {} {} := by
  refine ⟨hs.1, hs.2.1, ?_⟩
  rw [hs.2.2.1]
  exact fun n W h L comp he hw hh hgo hv hpre _ _ r args hf => hs.2.2.2.2 n W h L comp he hw hh hgo hv hpre r args hf

/-- A promise's results meet a plain result admitting them (proved). -/
theorem promiseAdmits_result [DecidableEq ι] {G : NormalGraph ι} {R T : Ty ι} {π : CallEffects.TypePromise}
    (h : promiseAdmits G R π = true) (a : Tm) :
    ∀ k W u, π.result (meaning G T) a k W u → meaning G R k W u := by
  intro k W u hu
  cases π with
  | guards q =>
    simp only [promiseAdmits, Bool.and_eq_true] at h
    rcases hu with ⟨rfl, -⟩ | rfl
    · simpa using BranchRefinement.booleanMember_sound h.1 k W
    · simpa using BranchRefinement.booleanMember_sound h.2 k W
  | asserts q =>
    obtain ⟨rfl, -⟩ := hu
    exact PromiseCalls.admitsUndef_sound h k W

/-- Dropping a promise keeps an effect one module code realizes (proved). -/
theorem belowRow_promise_none {e : CallEffects.Effect} {n : Nat} (h : e.belowRow n = true) :
    ({ e with promise := none } : CallEffects.Effect).belowRow n = true := by
  simp only [CallEffects.Effect.belowRow, CallEffects.Effect.entryBelow, CallEffects.Effect.promiseBelow,
    Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨trivial, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- **A promise row's code meets its plain row** (proved): code meeting a
signature stating the promise `π` as a module row meets, at the same
separation, the plain row beside it (`promisePlain`) whose result admits
the promise's results. -/
theorem rowSpec_plain_of_promise [DecidableEq ι] {G : NormalGraph ι} {arity E K start Cs}
    {p : CallEffects.Arrow (Ty ι)} {sep : HeapSeparation.Separation} {ce : EffectSpecCheck.ConfinedEntry}
    {π : CallEffects.TypePromise} {R : Ty ι}
    (hp : p.effect.promise = some π) (hR : promiseAdmits G R π = true)
    (hs : RowSpec G arity E K start Cs p sep ce) : RowSpec G arity E K start Cs (promisePlain p R) sep ce := by
  refine ⟨hs.1, belowRow_promise_none hs.2.1, ?_⟩
  have hbody := hs.2.2
  have hres : ∀ a, p.effect.result (meaning G p.result) a = π.result (meaning G p.result) a := by
    intro a; simp [CallEffects.Effect.result, hp]
  change match p.effect.poly with | none => _ | some pe => _
  cases hpoly : p.effect.poly with
  | none =>
    rw [hpoly] at hbody
    intro n W h L comp he hw hh hgo hv hpre hsep hce r args hf
    have hrun := hbody n W h L comp he hw hh hgo hv hpre hsep hce r args hf
    rw [hres] at hrun
    show HeapObservations.SafePostExcV (excOf G) (meaning G R) (p.effect.exitPostW .normal r args W h)
      (p.effect.exitPostW .exceptional r args W h) n W h _
    exact HeapObservations.SafePostExcV.mono_result (fun j W' u hu => promiseAdmits_result hR _ j W' u hu) hrun
  | some pe =>
    rw [hpoly] at hbody
    intro cbSigs hcb n W h L comp he hw hh hgo hv hpre hsep hce r args vs hL I hanch hbd hcbOk
    have hrun := hbody cbSigs hcb n W h L comp he hw hh hgo hv hpre hsep hce r args vs hL I hanch hbd hcbOk
    rw [hres] at hrun
    show HeapObservations.SafePostExcV (excOf G) (meaning G R) _ _ n W h _
    exact HeapObservations.SafePostExcV.mono_result (fun j W' u hu => promiseAdmits_result hR _ j W' u hu) hrun

/-- **Invoking a non-polymorphic module row's code from a frame at the call's own level** (proved). -/
theorem row_invoke_at {G : NormalGraph ι} {arity E K start Cs row vs sep ce} {comp : ComponentTag}
    (hs : RowSpec G arity E K start Cs row sep ce) (hpoly : row.effect.poly = none)
    {j : Nat} {U : WorldT j}
    (hvs : EnvOk G Cs (envOf vs .nul) j U) (hvalues : CallArguments.Values vs)
    (hu : WorldAdm U) {heap : Heap} (hh : HeapOk j U heap) {r : Tm} (hr : meaning G row.receiver j U r)
    {args : List Tm} (ha : ArgsShort (row.arguments.map (meaning G)) j U args)
    (hq : ∀ F ∈ row.effect.pre, F.HoldsAt ⟨CallEffects.callEnv r args, heap⟩ (CallEffects.callEnv r args) heap)
    (hsep : HeapSeparation.Holds sep (envOf (r :: CallArguments.parameters arity args ++ vs) .nul))
    (hce : ce.HoldsAlways heap U (envOf (r :: CallArguments.parameters arity args ++ vs) .nul))
    (hgo : RefsOk U (.goto E K start (r :: CallArguments.parameters arity args ++ vs) .nul comp)) :
    HeapObservations.SafePostExcV (excOf G) (row.effect.result (meaning G row.result) (row.effect.promised args))
      (row.effect.exitPostW .normal r args U heap) (row.effect.exitPostW .exceptional r args U heap) j U heap
      (.goto E K start (r :: CallArguments.parameters arity args ++ vs) .nul comp) := by
  have hx : WExt (trunc j (Nat.le_refl j) U) U := by rw [trunc_id]; exact WExt_refl U
  have hb := CallEffects.Effect.belowRow_entry hs.2.1
  have hbody := hs.2.2; rw [hpoly] at hbody
  have hsafe := hbody j U heap _ comp (frame_envOk hs.1 hvs (Nat.le_refl j) hx hr ha) hu hh hgo (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (meaning_value hr).1
    · rcases List.mem_append.mp hv with hv | hv
      · exact CallArguments.parameters_property (P := fun v => isVal v = true) rfl
          (ArgsT_values (fun A hA => by obtain ⟨a, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hA); exact meaning_valOnly G a) ha.2.1) v hv
      · exact hvalues v hv)
    (fun _ F hF => (CallEffects.Effect.pre_frame hb (F := F) hF r args vs .nul heap).mp (hq F hF))
    hsep hce r args ⟨[], vs, rfl, rfl⟩
  have hp := framePromised_params hb [r] args vs
  simp only [List.length_singleton, List.singleton_append] at hp
  have hp' : framePromised row.effect 1 (r :: CallArguments.parameters arity args ++ vs) =
      row.effect.promised args := hp
  rw [show frameOffset (none : Option (Ty ι)) = 1 from rfl, hp'] at hsafe
  exact hsafe

/-- Build `ScopedEnvOk` for a polymorphic row's entry frame from `PolyArgsShort`. -/
private theorem frame_scopedEnvOk {G : NormalGraph ι} {arity : Nat} {row : CallEffects.Arrow (Ty ι)}
    {Cs : List (Ty ι)} {vs : List Tm} {pe : CallEffects.PolyEffect}
    {j : Nat} {U : WorldT j} {r : Tm} {args : List Tm}
    (harity : arity ≤ row.arguments.length) (hpoly : row.effect.poly = some pe)
    (hvs : EnvOk G Cs (envOf vs .nul) j U)
    (hr : meaning G row.receiver j U r)
    (ha : CallEffects.PolyArgsShort row.effect (row.arguments.map (meaning G)) j U args) :
    PolyCalls.ScopedEnvOk G ((pe.callbacks.filter (·.nonEscaping)).map (·.param + 1))
      (codeFrame arity row Cs none) (envOf (r :: CallArguments.parameters arity args ++ vs) .nul) j U := by
  have hx : WExt (trunc j (Nat.le_refl j) U) U := by rw [trunc_id]; exact WExt_refl U
  unfold CallEffects.PolyArgsShort at ha
  rw [hpoly] at ha
  dsimp only at ha
  by_cases hne : pe.callbacks.any (·.nonEscaping) = true
  · simp only [hne, ↓reduceIte] at ha
    have hpar_len : ∀ k (xs : List Tm), (CallArguments.parameters k xs).length = k := by
      intro k; induction k with
      | zero => intro xs; rfl
      | succ k ih => intro xs; cases xs <;> simp [CallArguments.parameters, ih]
    have hpar_get : ∀ k (xs : List Tm) i, i < k → (CallArguments.parameters k xs)[i]? = some (xs.getD i .undef) := by
      intro k; induction k with
      | zero => intro _ _ hi; omega
      | succ k ih =>
        intro xs i hi
        cases xs with
        | nil =>
          cases i with
          | zero => rfl
          | succ i => simp only [CallArguments.parameters, List.getElem?_cons_succ]; exact ih [] i (by omega)
        | cons x xs =>
          cases i with
          | zero => rfl
          | succ i => simp only [CallArguments.parameters, List.getElem?_cons_succ]; exact ih xs i (by omega)
    have hargs_sc : ∀ i (hi : i < args.length), Scoped 0 args[i] := by
      intro i hi
      have hltA : i < row.arguments.length := by have := ha.1; simp at this; omega
      have h1 := ha.2.1 i hi
      rw [List.getElem?_map, List.getElem?_eq_getElem hltA] at h1
      simp only [Option.map_some] at h1
      by_cases hsc : pe.callbacks.any (fun c => c.param == i && c.nonEscaping) = true
      · simp only [hsc, ↓reduceIte] at h1
        rcases h1 with hm | ⟨_, hsc0, _⟩
        · exact (meaning_value hm).2
        · exact hsc0
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h1
        exact (meaning_value h1).2
    refine ⟨fun x => ?_, fun x T hT => ?_⟩
    · cases x with
      | zero => exact (meaning_value hr).2
      | succ k =>
        simp only [envOf, List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hk : k < arity
        · rw [List.getElem?_append_left (by rw [hpar_len]; exact hk), hpar_get arity args k hk, Option.getD_some]
          by_cases hka : k < args.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka, Option.getD_some]
            exact hargs_sc k hka
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            trivial
        · rw [List.getElem?_append_right (by rw [hpar_len]; omega), hpar_len]
          exact hvs.1 (k - arity)
    · cases x with
      | zero =>
        simp only [codeFrame, bodyFrame, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hT
        subst hT
        have hnot : (((pe.callbacks.filter (·.nonEscaping)).map (·.param + 1)).contains 0) = false := by
          simp
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, envOf, List.cons_append, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, Option.getD_some]
        exact hr
      | succ k =>
        simp only [codeFrame, bodyFrame, List.cons_append, List.getElem?_cons_succ] at hT
        simp only [envOf, List.cons_append, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hk : k < arity
        · rw [List.getElem?_append_left (by rw [List.length_take, Nat.min_eq_left harity]; exact hk),
            List.getElem?_take_of_lt hk] at hT
          rw [List.getElem?_append_left (by rw [hpar_len]; exact hk), hpar_get arity args k hk, Option.getD_some]
          have hltA : k < row.arguments.length := Nat.lt_of_lt_of_le hk harity
          have hmem : ((pe.callbacks.filter (·.nonEscaping)).map (·.param + 1)).contains (k + 1) =
              pe.callbacks.any (fun c => c.param == k && c.nonEscaping) := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.contains_iff_mem, List.mem_map, List.mem_filter,
              List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            constructor
            · rintro ⟨c, ⟨hc, hne'⟩, heq⟩; exact ⟨c, hc, by omega, hne'⟩
            · rintro ⟨c, hc, hpk, hne'⟩; exact ⟨c, ⟨hc, hne'⟩, by omega⟩
          rw [hmem]
          by_cases hka : k < args.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka, Option.getD_some]
            have h1 := ha.2.1 k hka
            rw [List.getElem?_map, hT] at h1
            exact h1
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
            have hmemDrop : meaning G T ∈ (row.arguments.map (meaning G)).drop args.length := by
              refine List.mem_iff_getElem?.mpr ⟨k - args.length, ?_⟩
              rw [List.getElem?_drop, List.getElem?_map, show args.length + (k - args.length) = k by omega, hT]; rfl
            have hu := ha.2.2 _ hmemDrop
            split
            · exact Or.inl hu
            · exact hu
        · rw [List.getElem?_append_right (by rw [List.length_take, Nat.min_eq_left harity]; omega),
            List.length_take, Nat.min_eq_left harity] at hT
          rw [List.getElem?_append_right (by rw [hpar_len]; omega), hpar_len]
          have hv := hvs.2 (k - arity) T hT
          split
          · exact Or.inl hv
          · exact hv
  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at ha
    exact PolyCalls.ScopedEnvOk.of_envOk (frame_envOk harity hvs (Nat.le_refl j) hx hr ha)

/-- **Invoking a polymorphic module row's code from a frame at the call's own level** (proved). -/
theorem row_invoke_at_poly {G : NormalGraph ι} {arity E K start Cs row vs sep ce} {comp : ComponentTag}
    {pe : CallEffects.PolyEffect}
    (hs : RowSpec G arity E K start Cs row sep ce) (hpoly : row.effect.poly = some pe)
    {cbSigs : Nat → Fam × ArgFam × Fam}
    (hcb : ∀ c ∈ pe.callbacks, cbSigOf G (meaning G) (row.arguments.getD c.param [])
      (cbSigs c.param).1 (cbSigs c.param).2.1 (cbSigs c.param).2.2)
    {j : Nat} {U : WorldT j}
    (hvs : EnvOk G Cs (envOf vs .nul) j U) (hvalues : CallArguments.Values vs)
    (hu : WorldAdm U) {heap : Heap} (hh : HeapOk j U heap) {r : Tm} (hr : meaning G row.receiver j U r)
    {args : List Tm} (hargVals : CallArguments.Values args)
    (ha : CallEffects.PolyArgsShort row.effect (row.arguments.map (meaning G)) j U args)
    (hq : ∀ F ∈ row.effect.pre, F.HoldsAt ⟨CallEffects.callEnv r args, heap⟩ (CallEffects.callEnv r args) heap)
    (hsep : HeapSeparation.Holds sep (envOf (r :: CallArguments.parameters arity args ++ vs) .nul))
    (hce : ce.Holds heap U (envOf (r :: CallArguments.parameters arity args ++ vs) .nul))
    (hgo : RefsOk U (.goto E K start (r :: CallArguments.parameters arity args ++ vs) .nul comp))
    {I : Nat → Val → List Val → Heap → Heap → Prop}
    (hanch : ∀ c ∈ pe.callbacks, CallEffects.Anchored (I c.effectVar) (args.getD c.param .undef))
    (hbd : ∀ idx B, pe.bounds[idx]? = some B →
      ∀ r_cb args_cb h₁ h₂,
        CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) heap h₁
          (fun P => pe.ownConfined = true ∧ ∀ k, k < Cs.length → CallEffects.NoPrivRef P (vs.getD k .nul)) →
        B.Same (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) heap h₁ →
        I idx r_cb args_cb h₁ h₂ → B.Holds (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) h₁ h₂)
    (hcbOk : ∀ c ∈ pe.callbacks,
      let cb := args.getD c.param .undef
      cb ≠ .undef → cb ≠ .nul →
      ∀ (m : Nat) (hm : m < j) (V : WorldT m), WExt (trunc m (Nat.le_of_lt hm) U) V →
        WorldAdm V → ∀ (h₁ : Heap), HeapOk m V h₁ → RefsOk V cb →
          CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) heap h₁
            (fun P => pe.ownConfined = true ∧ ∀ k, k < Cs.length → CallEffects.NoPrivRef P (vs.getD k .nul)) →
          (∀ B, pe.bounds[c.effectVar]? = some B → B.Same (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) heap h₁) →
          ∀ r_cb, isVal r_cb = true → (cbSigs c.param).1 m V r_cb → RefsOk V r_cb →
          ∀ args_cb, CallArguments.Values args_cb → (∀ a ∈ args_cb, RefsOk V a) →
            (cbSigs c.param).2.1 m V args_cb →
            c.PreHolds args r_cb args_cb h₁ →
            ∃ res_cb, CallArguments.Invoke ⟨cb, r_cb, args_cb⟩ res_cb ∧
              HeapObservations.SafePostExcV (excOf G) (cbSigs c.param).2.2
                (fun _ _ h₂ _ => I c.effectVar r_cb args_cb h₁ h₂)
                (fun _ _ _ _ => True) m V h₁ res_cb) :
    HeapObservations.SafePostExcV (excOf G) (row.effect.result (meaning G row.result) (row.effect.promised args))
      (fun k' V' h' u => row.effect.exitPostW .normal r args U heap k' V' h' u ∧
        CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) heap h'
          (fun P => pe.ownConfined = true ∧ ∀ k, k < Cs.length → CallEffects.NoPrivRef P (vs.getD k .nul)))
      (row.effect.exitPostW .exceptional r args U heap) j U heap
      (.goto E K start (r :: CallArguments.parameters arity args ++ vs) .nul comp) := by
  have hb := CallEffects.Effect.belowRow_entry hs.2.1
  have hbody := hs.2.2; rw [hpoly] at hbody
  have hsafe := hbody cbSigs hcb j U heap _ comp (frame_scopedEnvOk hs.1 hpoly hvs hr ha) hu hh hgo (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (meaning_value hr).1
    · rcases List.mem_append.mp hv with hv | hv
      · exact CallArguments.parameters_property (P := fun v => isVal v = true) rfl hargVals v hv
      · exact hvalues v hv)
    (fun _ F hF => (CallEffects.Effect.pre_frame hb (F := F) hF r args vs .nul heap).mp (hq F hF))
    hsep hce r args vs rfl I hanch hbd hcbOk
  have hp := framePromised_params hb [r] args vs
  simp only [List.length_singleton, List.singleton_append] at hp
  have hp' : framePromised row.effect 1 (r :: CallArguments.parameters arity args ++ vs) =
      row.effect.promised args := hp
  rw [show frameOffset (none : Option (Ty ι)) = 1 from rfl, hp'] at hsafe
  exact hsafe

/-- **The signatures a module function's code offers** (`RowOffers`): each
row of its clause (`offerRows`) at the separation `sep` and confined entry `ce`. -/
def RowOffers (G : NormalGraph ι) (arity : Nat) (E : List Tm)
    (K : List (ControlFlow.Continuation × Option ControlFlow.Target)) (start : Nat)
    (Cs : List (Ty ι)) (L : List (CallEffects.Arrow (Ty ι))) (S : List (CallEffects.RestArrow (Ty ι)))
    (sep : HeapSeparation.Separation) (ce : EffectSpecCheck.ConfinedEntry := {}) : Prop :=
  ∀ p ∈ offerRows L S, RowSpec G arity E K start Cs p sep ce

/-! ## A closure meets its arrow -/

/-- **A closure meets its arrow from captures meeting theirs below the
budget** (proved). -/
theorem closure_meets_below {G : NormalGraph ι} {arity E K start Cs vs} {kind : Invoke} {comp : ComponentTag}
    {F : Ty ι} {L : List (CallEffects.Arrow (Ty ι))} {S : List (CallEffects.RestArrow (Ty ι))} (fs : List (PropKey × Nat)) {oid : Nat}
    {sep : HeapSeparation.Separation} {ce : EffectSpecCheck.ConfinedEntry}
    (hr : Represents G F (.arrs L S)) (hk : KindOffers G kind L S)
    (ho : RowOffers G arity E K start Cs L S sep ce)
    (hlen : Cs.length ≤ vs.length) (hsc : ∀ v ∈ vs, Scoped 0 v) (hvalues : CallArguments.Values vs)
    (hsep : ∀ r args more, HeapSeparation.Holds sep (envOf (r :: CallArguments.parameters arity args ++ (vs ++ more)) .nul))
    {n : Nat} (W : WorldT n)
    (hce : ∀ j (hj : j < n) (U : WorldT j) heap r args more, WExt (trunc j (Nat.le_of_lt hj) W) U → HeapOk j U heap →
      ce.Holds heap U (envOf (r :: CallArguments.parameters arity args ++ (vs ++ more)) .nul))
    (hcaps : ∀ j (hj : j < n) (U : WorldT j), WExt (trunc j (Nat.le_of_lt hj) W) U → EnvOk G Cs (envOf vs .nul) j U) :
    meaning G F n W (.objAt fs (.graph arity E K start vs kind false comp) oid) := by
  obtain ⟨hkind, hrows⟩ := hk
  have hbL : ∀ p ∈ L, KindBinds G kind p.receiver :=
    fun p hp => kindOffers_binds (hrows p (List.mem_append_left _ hp))
  have hbS : ∀ s ∈ S, KindBinds G kind s.receiver :=
    fun s hs => kindOffers_binds (hrows _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)))
  have hself : Scoped 0 (.objAt fs (.graph arity E K start vs kind false comp) oid) := by simpa [Scoped] using hsc
  have hnoLeak_sub : ∀ (pe : CallEffects.PolyEffect) (P : Nat → Prop),
      pe.noLeakOf (.objAt fs (.graph arity E K start vs kind false comp) oid) P →
      pe.ownConfined = true ∧ ∀ k, k < Cs.length → CallEffects.NoPrivRef P ((vs ++ [Tm.objAt fs (.graph arity E K start vs kind false comp) oid]).getD k .nul) := by
    intro pe P hP
    cases hoc : pe.ownConfined with
    | false => simp [CallEffects.PolyEffect.noLeakOf, hoc] at hP
    | true =>
      simp only [CallEffects.PolyEffect.noLeakOf, hoc, ↓reduceIte] at hP
      refine ⟨rfl, fun k hk => ?_⟩
      have hkv : k < vs.length := Nat.lt_of_lt_of_le hk hlen
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hkv, List.getElem?_eq_getElem hkv, Option.getD_some]
      exact noPrivRef_closure_capture hP vs[k] (List.getElem_mem hkv)
  apply (represents_back hr n W _)
  refine ⟨⟨⟨fs, _, _, rfl, callable_of_kind hkind, hself⟩, ?_⟩, ⟨⟨fs, _, _, rfl, callable_of_kind hkind, hself⟩, ?_⟩⟩
  · intro p hp
    have hspec := ho p (List.mem_append_left _ hp)
    cases hpoly : p.effect.poly with
    | none =>
      simp only [CallEffects.PromiseWith, hpoly]
      intro j hj U hx hu heap hh hvr r hrv hrr hrref args hvals har ha hreq
      rw [CallEffects.PolyArgsShort.eq_none hpoly] at ha
      have henv := (hcaps j hj U hx).withSelf hlen hself
      exact ⟨_, .graph hrv hvals (hbL p hp j U r hrr),
        row_invoke_at hspec hpoly henv
          (Values.withSelf hvalues rfl) hu hh hrr ha (fun F hF => hreq.2 F hF) (hsep r args _)
          ⟨hce j hj U heap r args _ hx hh,
           fun {k} hkj W' h' hW' hok' =>
             hce k (Nat.lt_of_le_of_lt hkj hj) W' h' r args _
               (WExt_trans (by simpa [trunc_trunc] using WExt_trunc hkj hx) hW') hok'⟩
          (goto_entry_refs (graph_code_refs hvr).1 (fun a ha => by
            rcases List.mem_append.mp ha with ha | ha
            · exact (graph_code_refs hvr).2 a ha
            · rw [List.mem_singleton.mp ha]; exact hvr) hrref har)⟩
    | some pe =>
      simp only [CallEffects.PromiseWith, CallEffects.PolyPromiseWith, hpoly]
      intro cbSigs hcb j hj U hx hu heap hh hvr r hrv hrr hrref args hvals har ha hreq I hanch hbd hcbOk
      have henv := (hcaps j hj U hx).withSelf hlen hself
      have hcb' : ∀ c ∈ pe.callbacks, cbSigOf G (meaning G) (p.arguments.getD c.param [])
          (cbSigs c.param).1 (cbSigs c.param).2.1 (cbSigs c.param).2.2 := by
        intro c hc
        obtain ⟨a, ha_eq, hcs⟩ := hcb c hc
        simpa [List.getD_eq_getElem?_getD, ha_eq] using hcs
      have hsafe := row_invoke_at_poly (comp := comp) hspec hpoly hcb' henv
        (Values.withSelf hvalues rfl) hu hh hrr hvals ha (fun F hF => hreq.2 F hF) (hsep r args _) (hce j hj U heap r args _ hx hh)
        (goto_entry_refs (graph_code_refs hvr).1 (fun a ha => by
          rcases List.mem_append.mp ha with ha | ha
          · exact (graph_code_refs hvr).2 a ha
          · rw [List.mem_singleton.mp ha]; exact hvr) hrref har)
        hanch
        (fun idx B hB r_c args_c h₁ h₂ hint hsame hI =>
          hbd idx B hB r_c args_c h₁ h₂ (interleaved_mono_noLeak (hnoLeak_sub pe) hint) hsame hI)
        (fun c hc hne_u hne_n m hm V hW' hadm' h₁ hok₁ hcbR hint hsame r_c hr_v hr_s hr_r args_c ha_v ha_r ha_s hpre_c =>
          hcbOk c hc hne_u hne_n m hm V hW' hadm' h₁ hok₁ hcbR (interleaved_mono_noLeak (hnoLeak_sub pe) hint) hsame
            r_c hr_v hr_s hr_r args_c ha_v ha_r ha_s hpre_c)
      exact ⟨_, .graph hrv hvals (hbL p hp j U r hrr),
        HeapObservations.SafePostExcV.weaken
          (fun _ _ _ _ ⟨h1, h2⟩ => ⟨h1, interleaved_mono_noLeak (hnoLeak_sub pe) h2⟩)
          (fun _ _ _ _ h => h) hsafe⟩
  · intro q hq
    obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hq
    have hspec := ho _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hsm, rfl⟩))
    cases hpoly : s.effect.poly with
    | none =>
      simp only [CallEffects.RestArrow.mapWith, CallEffects.Contract.map, CallEffects.PromiseWith, hpoly]
      intro j hj U hx hu heap hh hvr r hrv hrr hrref args hvals har ha hreq
      have hle : arity ≤ s.arguments.1.length := hspec.1
      have hrow : s.fixed.effect.belowRow arity = true := hspec.2.1
      have hbelow := CallEffects.Effect.belowRow_entry hrow
      have henv := (hcaps j hj U hx).withSelf hlen hself
      have hp : CallArguments.parameters arity (args.take s.arguments.1.length) =
          CallArguments.parameters arity args := by
        rw [← CallArguments.parameters_take arity (args.take _), List.take_take,
          Nat.min_eq_left hle, CallArguments.parameters_take]
      have hsafe := row_invoke_at (comp := comp) hspec hpoly henv (Values.withSelf hvalues rfl) hu hh
        (args := args.take s.arguments.1.length) hrr
        (by simpa [CallEffects.RestArrow.fixed] using ha.1)
        (fun F hF => (CallEffects.Effect.pre_take hbelow hle (F := F) hF r args heap).mpr
          (hreq.2 F (by simpa [CallEffects.RestArrow.fixed] using hF)))
        (by rw [hp]; exact hsep r args _)
        (by
          rw [hp]
          exact ⟨hce j hj U heap r args _ hx hh,
            fun {k} hkj W' h' hW' hok' =>
              hce k (Nat.lt_of_le_of_lt hkj hj) W' h' r args _
                (WExt_trans (by simpa [trunc_trunc] using WExt_trunc hkj hx) hW') hok'⟩)
        (goto_entry_refs (graph_code_refs hvr).1 (fun a ha => by
          rcases List.mem_append.mp ha with ha | ha
          · exact (graph_code_refs hvr).2 a ha
          · rw [List.mem_singleton.mp ha]; exact hvr) hrref (fun a ha => har a (List.mem_of_mem_take ha)))
      have hpr : s.fixed.effect.promised (args.take s.arguments.1.length) = s.fixed.effect.promised args :=
        CallEffects.Effect.promised_take hbelow hle args
      rw [hp, hpr] at hsafe
      exact ⟨_, .graph hrv hvals (hbS s hsm j U r hrr), CallEffects.Effect.safe_exits_take hrow hle hu hh hsafe⟩
    | some pe =>
      simp only [CallEffects.RestArrow.mapWith, CallEffects.Contract.map, CallEffects.PromiseWith,
        CallEffects.PolyPromiseWith, hpoly]
      intro cbSigs hcb j hj U hx hu heap hh hvr r hrv hrr hrref args hvals har ha hreq I hanch hbd hcbOk
      have hle : arity ≤ s.arguments.1.length := hspec.1
      have hrow : s.fixed.effect.belowRow arity = true := hspec.2.1
      have hbelow := CallEffects.Effect.belowRow_entry hrow
      have hpb : pe.belowRow arity = true := by
        have h1 := hrow
        simp only [CallEffects.Effect.belowRow, CallEffects.Effect.polyBelow, CallEffects.RestArrow.fixed,
          hpoly, Bool.and_eq_true] at h1
        exact h1.2
      simp only [CallEffects.PolyEffect.belowRow, Bool.and_eq_true] at hpb
      have hce_take : ∀ i ≤ arity, CallEffects.callEnv r (args.take s.arguments.1.length) i = CallEffects.callEnv r args i := by
        intro i hi
        cases i with
        | zero => rfl
        | succ k =>
          simp only [CallEffects.callEnv, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega : k < s.arguments.1.length)]
      have hown_bnd : ∀ l, pe.own.bnd (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r (args.take s.arguments.1.length)) heap l =
          pe.own.bnd (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) heap l :=
        effectSpec_bnd_of_env hpb.1.1 hce_take
      have hB_bnd : ∀ B ∈ pe.bounds, ∀ h_x l,
          B.bnd (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r (args.take s.arguments.1.length)) h_x l =
          B.bnd (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) h_x l :=
        fun B hBm _ => effectSpec_bnd_of_env (List.all_eq_true.mp hpb.1.2 B hBm) hce_take
      have henv := (hcaps j hj U hx).withSelf hlen hself
      have hp : CallArguments.parameters arity (args.take s.arguments.1.length) =
          CallArguments.parameters arity args := by
        rw [← CallArguments.parameters_take arity (args.take _), List.take_take,
          Nat.min_eq_left hle, CallArguments.parameters_take]
      have hsafe := row_invoke_at_poly (comp := comp) hspec hpoly
        (cbSigs := cbSigs) (fun c hc => False.elim (hcb c hc))
        henv (Values.withSelf hvalues rfl) hu hh
        (args := args.take s.arguments.1.length) hrr
        (fun a ha' => hvals a (List.mem_of_mem_take ha'))
        (CallEffects.PolyArgsShort.of_argsShort s.fixed.effect (by simpa [CallEffects.RestArrow.fixed] using ha.1))
        (fun F hF => (CallEffects.Effect.pre_take hbelow hle (F := F) hF r args heap).mpr
          (hreq.2 F (by simpa [CallEffects.RestArrow.fixed] using hF)))
        (by rw [hp]; exact hsep r args _)
        (by rw [hp]; exact hce j hj U heap r args _ hx hh)
        (goto_entry_refs (graph_code_refs hvr).1 (fun a ha => by
          rcases List.mem_append.mp ha with ha | ha
          · exact (graph_code_refs hvr).2 a ha
          · rw [List.mem_singleton.mp ha]; exact hvr) hrref (fun a ha => har a (List.mem_of_mem_take ha)))
        (fun c hc => False.elim (hcb c hc))
        (fun idx B hB r_c args_c h₁ h₂ hint hsame hI => by
          have hBm := List.mem_of_getElem? hB
          have hint' := interleaved_mono_noLeak (hnoLeak_sub pe) (interleaved_congr (fun l _ => hown_bnd l) (fun _ _ => rfl) hint)
          have hsame' : B.Same (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) heap h₁ :=
            ⟨hsame.1, fun l hl => by rw [← hB_bnd B hBm h₁ l, ← hB_bnd B hBm heap l]; exact hsame.2 l hl⟩
          have hbh := hbd idx B hB r_c args_c h₁ h₂ hint' hsame' hI
          refine ⟨hbh.1, fun l v hv => ?_⟩
          obtain ⟨v', hv', hch⟩ := hbh.2 l v hv
          rw [← hB_bnd B hBm h₁ l] at hch
          exact ⟨v', hv', hch⟩)
        (fun c hc => False.elim (hcb c hc))
      have hpr : s.fixed.effect.promised (args.take s.arguments.1.length) = s.fixed.effect.promised args :=
        CallEffects.Effect.promised_take hbelow hle args
      rw [hp, hpr] at hsafe
      have hsafe' : HeapObservations.SafePostExcV (excOf G)
          (s.fixed.effect.result (meaning G s.fixed.result) (s.fixed.effect.promised args))
          (fun k' V' h' u => s.fixed.effect.exitPostW .normal r (args.take s.arguments.1.length) U heap k' V' h' u ∧
            CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld U) (CallEffects.callEnv r args) heap h'
              (pe.noLeakOf (.objAt fs (.graph arity E K start vs kind false comp) oid)))
          (s.fixed.effect.exitPostW .exceptional r (args.take s.arguments.1.length) U heap) j U heap
          (.goto E K start (r :: CallArguments.parameters arity args ++ (vs ++ [.objAt fs (.graph arity E K start vs kind false comp) oid])) .nul comp) :=
        HeapObservations.SafePostExcV.weaken
          (fun _ _ _ _ ⟨h1, h2⟩ => ⟨h1, interleaved_mono_noLeak (hnoLeak_sub pe) (interleaved_congr (fun l _ => hown_bnd l) (fun _ _ => rfl) h2)⟩)
          (fun _ _ _ _ h => h) hsafe
      exact ⟨_, .graph hrv hvals (hbS s hsm j U r hrr),
        CallEffects.SafePostExcV.weaken_reached hu hh
          (by rintro s' s'' val rfl hW rfl - ⟨h1, h2⟩; cases eq_of_heq hW
              exact ⟨(CallEffects.Effect.exitPostW_iff _ _ _ _ s' s'' val).mpr
                (CallEffects.Effect.exitPost_take hrow hle ((CallEffects.Effect.exitPostW_iff _ _ _ _ s' s'' val).mp h1)), h2⟩)
          (by rintro s' s'' val rfl hW rfl - hp; cases eq_of_heq hW
              exact (CallEffects.Effect.exitPostW_iff _ _ _ _ s' s'' val).mpr
                (CallEffects.Effect.exitPost_take hrow hle ((CallEffects.Effect.exitPostW_iff _ _ _ _ s' s'' val).mp hp)))
          hsafe'⟩

theorem reassign_env (G : NormalGraph ι) : reassign G G.env = G := by
  cases G; rfl

end

/-! ## A safe unit request is graph code at its signature -/

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- **A request's regional check establishes a signature's stated regional
frame**: its regional bound matches the signature's normal frame (with each
region shifted past the receiver where `receiverless`), no fresh result is
claimed, and the signature's exceptional exit is either unbounded (`topEffect`)
or bounded by the same regional frame when the request's statement bounds
throws. -/
def RegionalBound (r : SourceRequest σ ι) (e : CallEffects.Effect) (receiverless : Bool) : Prop :=
  ∃ Φ qregs regs,
    r.regional = some (Φ, qregs) ∧
    r.poly = none ∧
    e.spec = none ∧
    e.poly = none ∧
    e.schema.normal.freshResult = false ∧
    e.schema.normal.freshRegionResult = false ∧
    e.schema.normal.freshObjectResult = false ∧
    (if receiverless then regs.mapM Footprints.ArgumentSpineRegion.pastReceiver = some qregs else regs = qregs) ∧
    e.schema.normal.frame = Φ.fp ++ regs.map Footprints.ArgumentSpineRegion.entry ∧
    (e.schema.exceptional.frame = Parity.topEffect ∨
      (r.stated.any (·.onThrow) = true ∧
        e.schema.exceptional.frame = Φ.fp ++ regs.map Footprints.ArgumentSpineRegion.entry))

/-- **A request's `EffectSpecCheck` establishes a signature's closed `EffectSpec`**:
its `effectSpec` matches the signature's `spec` (shifted past the receiver where
`receiverless`), no fresh result is claimed (fresh region and fresh object are
guarded by `r.freshRegion` and `r.freshObj`), and both exit class bounds are `⊤`. -/
def SpecBound (r : SourceRequest σ ι) (e : CallEffects.Effect) (receiverless : Bool) : Prop :=
  ∃ qsp qot esp,
    r.effectSpec = some (qsp, qot) ∧
    r.poly = none ∧
    e.spec = some esp ∧
    e.poly = none ∧
    e.schema.normal.freshResult = false ∧
    (e.schema.normal.freshRegionResult = true → r.freshRegion = true) ∧
    (e.schema.normal.freshObjectResult = true → r.freshObj = true) ∧
    (if receiverless then EffectJson.effectSpecPastReceiver esp = some qsp else esp = qsp) ∧
    (exitBounds e).normal = .top ∧
    (exitBounds e).exceptional = .top

/-- **A request's polymorphic check establishes a signature's `PolyEffect`**:
its `poly` matches the signature's `poly`, its receiver flag and capture count
match the row's frame, no closed `spec` or fresh result is claimed, both exit
class bounds are `⊤`, and when `receiverless`, `pe.own` and every bound omit
slot `0`. -/
def PolyBound (r : SourceRequest σ ι) (e : CallEffects.Effect) (receiverless : Bool) (capturesLen : Nat) : Prop :=
  ∃ pe,
    r.poly = some pe ∧
    e.poly = some pe ∧
    r.receiver = !receiverless ∧
    r.siblings.length = capturesLen ∧
    e.spec = none ∧
    e.schema.normal.freshResult = false ∧
    e.schema.normal.freshRegionResult = false ∧
    e.schema.normal.freshObjectResult = false ∧
    e.preservesPublic = false ∧
    (exitBounds e).normal = .top ∧
    (exitBounds e).exceptional = .top ∧
    (receiverless = true →
      (EffectJson.effectSpecPastReceiver pe.own).isSome = true ∧
      pe.bounds.all (fun B => (EffectJson.effectSpecPastReceiver B).isSome) = true)

/-- **A unit request is a code's**: unqualified, its inputs the code's frame
(receiver, parameters, then the captures), its program the code's node
lists, its start and goal the code's, the code's precondition as its entry
facts, the signature's postcondition as its own (a function declaring
`this` reads each call position at the input slot of the same number), and
its run's bound (`RunBound.ofRequest`), regional check (`RegionalBound`),
closed effect specification (`SpecBound`), or polymorphic check (`PolyBound`)
the code's. Its entry separation is the separation of the code's frames
(`rowSpec_of_requestSafe`). -/
structure UnitIsCode (r : SourceRequest σ ι) (c : CodeEntry ι) : Prop where
  unqualified : r.qualification = none
  inputs : r.inputs = codeFrame c.arity c.row c.captures c.spine
  exprs : c.exprs = r.program.map (·.expression)
  conts : c.conts = r.program.map fun n => (n.continuation, n.handler)
  start : r.start = c.start
  goal : r.goal = c.goal
  indices : r.entryIndices = GraphCode.codeEntryIndices c
  «ensures» : r.ensures = c.row.effect.schema.normal.facts
  bound :
    (RunBound.ofRequest r.footprint r.onThrow r.fresh = (exitBounds c.row.effect, c.row.effect.schema.normal.freshResult) ∧
      r.poly = none ∧ c.row.effect.spec = none ∧ c.row.effect.poly = none ∧
      (c.row.effect.schema.normal.freshRegionResult = true → r.freshRegion = true) ∧
      (c.row.effect.schema.normal.freshObjectResult = true → r.freshObj = true)) ∨
    RegionalBound r c.row.effect false ∨
    SpecBound r c.row.effect false ∨
    PolyBound r c.row.effect false c.captures.length
  preservesPublic : c.row.effect.preservesPublic = true → r.preservesPublic = true ∧ r.siblings.length = c.captures.length

omit [Labels ι] [StoreView σ ι] in
/-- **The bound a code's run is given**: the bounds of its signature's
exits and its fresh flag, given only where they are not `⊤` on both exits
without a fresh result. -/
theorem codeRunBound_some {c : CodeEntry ι} {Φ Ψ : Footprints.Closed} {fresh : Bool}
    (h : codeRunBound c = some (⟨Φ, Ψ⟩, fresh)) :
    (⟨Φ, Ψ⟩ : CallEffects.Exits Footprints.Closed) = exitBounds c.row.effect ∧ fresh = c.row.effect.schema.normal.freshResult ∧
      ¬((exitBounds c.row.effect).normal = .top ∧ (exitBounds c.row.effect).exceptional = .top ∧
        c.row.effect.schema.normal.freshResult = false) := by
  unfold codeRunBound runBounds at h
  split at h
  · cases h
  · rename_i hc
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hb, hf⟩ := h
    refine ⟨hb.symm, hf.symm, fun ⟨h1, h2, h3⟩ => hc ?_⟩
    simp [h1, h2, h3]

end

/-- Two postconditions of one run hold together, the throw's kept: its
execution is deterministic (proved). -/
theorem safePostExc_and {Ξ T : Fam} {Q Q' : HeapObservations.Post} {R : Heap → Prop} :
    ∀ {n W W' h t}, HeapObservations.SafePostExc Ξ T Q R n W h t → HeapObservations.SafePost Ξ T Q' n W' h t →
      HeapObservations.SafePostExc Ξ T (fun h' u => Q h' u ∧ Q' h' u) R n W h t := by
  intro n; induction n with
  | zero => intro _ _ _ _ hq _; exact hq
  | succ n ih =>
    intro W W' h t hq hr
    obtain ⟨hrf, hq⟩ := hq
    refine ⟨hrf, ?_⟩
    rcases hq with (⟨hv, ht, hq⟩ | ⟨hth, hR⟩) | ⟨U, h1, t1, hx, hu, st1, hh1, hq1⟩
    · rcases hr.2 with (⟨_, _, hr⟩ | hth') | ⟨_, _, _, _, _, st2, _, _⟩
      · exact .inl (.inl ⟨hv, ht, hq, hr⟩)
      · exact absurd hth' (val_not_thrown hv)
      · exact absurd st2 (value_no_step hv)
    · exact .inl (.inr ⟨hth, hR⟩)
    · rcases hr.2 with (⟨hv', _, _⟩ | hth') | ⟨U2, h2, t2, _, _, st2, _, hr2⟩
      · exact absurd st1 (value_no_step hv')
      · exact absurd st1 hth'.no_step
      · obtain ⟨rfl, rfl⟩ := Step_det st1 st2
        exact .inr ⟨U, h1, t1, hx, hu, st1, hh1, ih hq1 hr2⟩

theorem safePostExc_and_right {Ξ T : Fam} {Q Q' : HeapObservations.Post} {R R' : Heap → Prop} :
    ∀ {n W W' h t}, HeapObservations.SafePostExc Ξ T Q R n W h t →
      HeapObservations.SafePostExc Ξ T Q' R' n W' h t →
      HeapObservations.SafePostExc Ξ T (fun h' u => Q h' u ∧ Q' h' u) R n W h t := by
  intro n; induction n with
  | zero => intro _ _ _ _ hq _; exact hq
  | succ n ih =>
    intro W W' h t hq hr
    obtain ⟨hrf, hq⟩ := hq
    refine ⟨hrf, ?_⟩
    rcases hq with (⟨hv, ht, hq⟩ | ⟨hth, hR⟩) | ⟨U, h1, t1, hx, hu, st1, hh1, hq1⟩
    · rcases hr.2 with (⟨_, _, hr⟩ | ⟨hth', _⟩) | ⟨_, _, _, _, _, st2, _, _⟩
      · exact .inl (.inl ⟨hv, ht, hq, hr⟩)
      · exact absurd hth' (val_not_thrown hv)
      · exact absurd st2 (value_no_step hv)
    · exact .inl (.inr ⟨hth, hR⟩)
    · rcases hr.2 with (⟨hv', _, _⟩ | ⟨hth', _⟩) | ⟨U2, h2, t2, _, _, st2, _, hr2⟩
      · exact absurd st1 (value_no_step hv')
      · exact absurd st1 hth'.no_step
      · obtain ⟨rfl, rfl⟩ := Step_det st1 st2
        exact .inr ⟨U, h1, t1, hx, hu, st1, hh1, ih hq1 hr2⟩

theorem safePostExcV_and_exc {Ξ T : Fam} {Qv : HeapObservations.WPost} {Rv : HeapObservations.WExcV}
    {Qe : HeapObservations.Post} {Re : Heap → Prop} :
    ∀ {n W W' h t}, HeapObservations.SafePostExcV Ξ T Qv Rv n W h t →
      HeapObservations.SafePostExc Ξ T Qe Re n W' h t →
      HeapObservations.SafePostExcV Ξ T
        (fun k V h' u => Qv k V h' u ∧ Qe h' u)
        (fun k V h' v => Rv k V h' v ∧ Re h') n W h t := by
  intro n; induction n with
  | zero => intro _ _ _ _ hv _; exact hv
  | succ n ih =>
    intro W W' h t hv he
    obtain ⟨hrf, hv⟩ := hv
    refine ⟨hrf, ?_⟩
    rcases hv with (⟨hval, ht, hqv⟩ | ⟨v, hraise, hsc, hξ, hrv⟩) | ⟨U, h1, t1, hx, hu, st1, hh1, hv1⟩
    · rcases he.2 with (⟨_, _, hqe⟩ | ⟨hth', _⟩) | ⟨_, _, _, _, _, st2, _, _⟩
      · exact .inl (.inl ⟨hval, ht, hqv, hqe⟩)
      · exact absurd hth' (val_not_thrown hval)
      · exact absurd st2 (value_no_step hval)
    · rcases he.2 with (⟨hval', _, _⟩ | ⟨_, hre⟩) | ⟨_, _, _, _, _, st2, _, _⟩
      · rw [raises_not_val hraise] at hval'; cases hval'
      · exact .inl (.inr ⟨v, hraise, hsc, hξ, hrv, hre⟩)
      · exact absurd st2 (raises_no_step hraise)
    · rcases he.2 with (⟨hval', _, _⟩ | ⟨hth', _⟩) | ⟨U2, h2, t2, _, _, st2, _, he1⟩
      · exact absurd st1 (value_no_step hval')
      · exact absurd st1 hth'.no_step
      · obtain ⟨rfl, rfl⟩ := Step_det st1 st2
        exact .inr ⟨U, h1, t1, hx, hu, st1, hh1, ih hv1 he1⟩

private theorem parameters_length : ∀ (arity : Nat) (args : List Tm),
    (CallArguments.parameters arity args).length = arity
  | 0, _ => rfl
  | n + 1, [] => by simp [CallArguments.parameters, parameters_length n []]
  | n + 1, _ :: args => by simp [CallArguments.parameters, parameters_length n args]

private theorem directIn_callParams {Cl : Nat → Prop} :
    ∀ {arity : Nat} {args : List Tm},
      (∀ a ∈ args, ModuleOwnership.DirectIn Cl a) →
      ∀ i, i < arity → ModuleOwnership.DirectIn Cl ((CallArguments.parameters arity args).getD i .nul)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, [], _, 0, _ => by simp [CallArguments.parameters]; exact ModuleOwnership.DirectIn.of_inert ⟨fun a => by cases a <;> rfl, rfl⟩
  | n + 1, [], hargs, i + 1, hi => by
    simpa [CallArguments.parameters] using directIn_callParams (arity := n) hargs i (Nat.lt_of_succ_lt_succ hi)
  | _ + 1, a :: _, hargs, 0, _ => by
    simpa [CallArguments.parameters] using hargs a List.mem_cons_self
  | n + 1, _ :: args, hargs, i + 1, hi => by
    simpa [CallArguments.parameters] using
      directIn_callParams (arity := n) (fun x hx => hargs x (List.mem_cons_of_mem _ hx)) i (Nat.lt_of_succ_lt_succ hi)

private theorem directIn_frame_args {Cl : Nat → Prop} {arity : Nat} {recv : Tm} {args vs : List Tm}
    (hrecv : ModuleOwnership.DirectIn Cl recv)
    (hargs : ∀ a ∈ args, ModuleOwnership.DirectIn Cl a) :
    ∀ i, i < 1 + arity →
      ModuleOwnership.DirectIn Cl (envOf (recv :: CallArguments.parameters arity args ++ vs) .nul i) := by
  intro i hi
  cases i with
  | zero => simpa [envOf] using hrecv
  | succ j =>
    have hj : j < arity := by omega
    have hlen : j < (CallArguments.parameters arity args).length := by
      rw [parameters_length]; exact hj
    have h1 := directIn_callParams hargs j hj
    simpa [envOf, List.getD_eq_getElem?_getD, List.getElem?_append, hlen] using h1

section
variable {ι : Type}

/-- **A code safe from its frame, within its bound and meeting its
postcondition, is module code at its signature** (proved): a code meeting
the row conditions (`rowConditions`) and collecting no rest, whose graph is
safe at every assignment from its frame and the separation `sep`, within its
bound where it has one, returning a fresh array region where its signature
states one, and, where its signature states a postcondition, returns with
the postcondition's facts true of the result and its entry frame, meets its
signature as a module row (`RowSpec`) at `sep`. -/
theorem rowSpec_of_clauses {G : NormalGraph ι} {c : CodeEntry ι} {sep : HeapSeparation.Separation}
    {ce : EffectSpecCheck.ConfinedEntry}
    (hcond : rowConditions c = true) (hspine : c.spine = none)
    (hspNone : c.row.effect.spec = none)
    (hpoly : c.row.effect.poly = none)
    (hsafeG : ∀ η n W h ρ, EntryHolds (reassign G η) (codeFrame c.arity c.row c.captures c.spine) sep
      (GraphCode.codeEntryIndices c) ρ n W h →
      (∀ node ∈ GraphCode.program c.exprs c.conts, RefsOk W node.expression) → (∀ i, RefsOk W (ρ i)) →
      SafeGraph (excOf (reassign G η)) (GraphCode.program c.exprs c.conts)
        (GoalHolds (reassign G η) c.goal (c.goal.argument ρ)) n W h (.at c.start ρ))
    (hboundG : ∀ Φ Ψ fresh, codeRunBound c = some (⟨Φ, Ψ⟩, fresh) → ∀ η n W h L d,
      EntryHolds (reassign G η) (codeFrame c.arity c.row c.captures c.spine) sep (GraphCode.codeEntryIndices c)
        (envOf L d) n W h → RefsOk W (.goto c.exprs c.conts c.start L d none) →
        (∀ v ∈ L, isVal v = true) → isVal d = true →
      HeapObservations.SafePostExc (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (fun h' v => Φ.Holds h h' ∧ (fresh = true → Footprints.FreshAt h.length v))
        (fun h' => Ψ ≠ .top → Ψ.Holds h h') n W h (.goto c.exprs c.conts c.start L d none))
    (hfrRegG : c.row.effect.schema.normal.freshRegionResult = true → ∀ η n W h L d,
      EntryHolds (reassign G η) (codeFrame c.arity c.row c.captures c.spine) sep (GraphCode.codeEntryIndices c)
        (envOf L d) n W h → ce.HoldsAlways h W (envOf L d) → RefsOk W (.goto c.exprs c.conts c.start L d none) →
      HeapObservations.SafePostExc (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (fun h' v => Footprints.FreshRegionAt h.length h' v)
        (fun _ => True) n W h (.goto c.exprs c.conts c.start L d none))
    (hfrObjG : c.row.effect.schema.normal.freshObjectResult = true → ∀ η n W h L d,
      EntryHolds (reassign G η) (codeFrame c.arity c.row c.captures c.spine) sep (GraphCode.codeEntryIndices c)
        (envOf L d) n W h → ce.HoldsAlways h W (envOf L d) → RefsOk W (.goto c.exprs c.conts c.start L d none) →
      HeapObservations.SafePostExc (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (fun _ v => Footprints.FreshObjectAt h.length v)
        (fun _ => True) n W h (.goto c.exprs c.conts c.start L d none))
    (hensG : c.row.effect.schema.normal.facts ≠ [] → ∀ η n W h L d,
      EntryHolds (reassign G η) (codeFrame c.arity c.row c.captures c.spine) sep (GraphCode.codeEntryIndices c)
        (envOf L d) n W h → RefsOk W (.goto c.exprs c.conts c.start L d none) →
      HeapObservations.SafePost (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (fun h' v => GraphCode.EnsuresAt c.row.effect.schema.normal.facts ⟨envOf L d, h⟩ h' (push v (envOf L d))) n W h
        (.goto c.exprs c.conts c.start L d none))
    (hppG : c.row.effect.preservesPublic = true → ∀ η n W h L d,
      EntryHolds (reassign G η) (codeFrame c.arity c.row c.captures c.spine) sep (GraphCode.codeEntryIndices c)
        (envOf L d) n W h → ce.Holds h W (envOf L d) → RefsOk W (.goto c.exprs c.conts c.start L d none) →
      HeapObservations.SafePostExcV (excOf (reassign G η))
        (GoalHolds (reassign G η) c.goal (c.goal.argument (envOf L d)))
        (fun _ V h' v => ∀ Cl₀ : Nat → Prop, ModuleOwnership.ClosedPublic W h Cl₀ →
          (∀ i, i < 1 + c.arity → ModuleOwnership.DirectIn Cl₀ (envOf L d i)) →
          ∃ Cl' : Nat → Prop, (∀ m, Cl₀ m → Cl' m) ∧
            ModuleOwnership.ClosedPublic V h' Cl' ∧ ModuleOwnership.DirectIn Cl' v)
        (fun _ _ _ _ => True) n W h (.goto c.exprs c.conts c.start L d none)) :
    ∀ η, RowSpec (reassign G η) c.arity c.exprs c.conts c.start c.captures c.row sep ce := by
  intro η
  simp only [rowConditions, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
  obtain ⟨⟨⟨⟨⟨harity, hrow⟩, _hreq⟩, _hspWf⟩, hpolyWf⟩, hx⟩ := hcond
  refine ⟨harity, hrow, ?_⟩
  rw [hpoly]
  intro n W heap L comp he hw hh hgo hvalues hpre hsep hce r args hframe
  -- The premises state the run outside every component (`none`), and a
  -- run's component is ghost (`SafePostExcV.goto_comp_iff`).
  replace hgo := (goto_refsOk_comp_iff comp none).mp hgo
  apply (HeapObservations.SafePostExcV.goto_comp_iff none comp).mp
  have he' : EnvOk (reassign G η) (codeFrame c.arity c.row c.captures c.spine) (envOf L .nul) n W := by
    rw [hspine]; exact he
  have hpre' : PreAt c.row.effect c.spine L heap := by rw [hspine]; exact hpre
  have hentry : EntryHolds (reassign G η) (codeFrame c.arity c.row c.captures c.spine) sep
      (GraphCode.codeEntryIndices c) (envOf L .nul) n W heap :=
    ⟨he', hsep, GraphCode.codeEntryIndices_holds hpre', hw, hh⟩
  have hrun0 := codeRun_of_clauses hsafeG hboundG η n W heap L .nul hentry hgo hvalues rfl
  rw [code_goal, hspine] at hrun0
  obtain ⟨pre, vs, hpl, rfl⟩ := hframe
  have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by simpa [frameOffset] using hpl)
  subst hpre0
  have hrun1 : HeapObservations.SafePostExc (excOf (reassign G η))
      (c.row.effect.result (meaning (reassign G η) c.row.result)
        (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) ([] ++ r :: CallArguments.parameters c.arity args ++ vs)))
      (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv r args) heap h' ∧
        c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) r args heap h' ∧
        (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
        (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v))
      (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv r args) heap h')
      n W heap (.goto c.exprs c.conts c.start ([] ++ r :: CallArguments.parameters c.arity args ++ vs) .nul none) := by
    cases hfr : c.row.effect.schema.normal.freshRegionResult with
    | false =>
      exact HeapObservations.SafePostExc.weaken
        (fun h' _ hq => ⟨Footprints.Footprint.classBound_sound hq.1, CallEffects.Effect.specHolds_none hspNone _ _ _ _ _,
          hq.2, fun h => by cases h⟩)
        (fun _ hq => Footprints.Footprint.classBound_sound hq) hrun0
    | true =>
      have hreg := hfrRegG hfr η n W heap _ .nul hentry hce hgo
      rw [code_goal, hspine] at hreg
      exact HeapObservations.SafePostExc.weaken
        (fun h' _ hq => ⟨Footprints.Footprint.classBound_sound hq.1.1, CallEffects.Effect.specHolds_none hspNone _ _ _ _ _,
          hq.1.2, fun _ => hq.2⟩)
        (fun _ hq => Footprints.Footprint.classBound_sound hq) (safePostExc_and_right hrun0 hreg)
  have hrun : HeapObservations.SafePostExc (excOf (reassign G η))
      (c.row.effect.result (meaning (reassign G η) c.row.result)
        (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) ([] ++ r :: CallArguments.parameters c.arity args ++ vs)))
      (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv r args) heap h' ∧
        c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) r args heap h' ∧
        (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
        (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v) ∧
        (c.row.effect.schema.normal.freshObjectResult = true → Footprints.FreshObjectAt heap.length v))
      (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv r args) heap h')
      n W heap (.goto c.exprs c.conts c.start ([] ++ r :: CallArguments.parameters c.arity args ++ vs) .nul none) := by
    cases hfo : c.row.effect.schema.normal.freshObjectResult with
    | false =>
      exact HeapObservations.SafePostExc.weaken
        (fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, fun h => by cases h⟩) (fun _ h => h) hrun1
    | true =>
      have hobj := hfrObjG hfo η n W heap _ .nul hentry hce hgo
      rw [code_goal, hspine] at hobj
      exact HeapObservations.SafePostExc.weaken
        (fun _ _ hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2, fun _ => hq.2⟩)
        (fun _ h => h) (safePostExc_and_right hrun1 hobj)
  have hfull : HeapObservations.SafePostExc (excOf (reassign G η))
      (c.row.effect.result (meaning (reassign G η) c.row.result)
        (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) ([] ++ r :: CallArguments.parameters c.arity args ++ vs)))
      (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv r args) heap h' ∧
        c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) r args heap h' ∧
        (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
        (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v) ∧
        (c.row.effect.schema.normal.freshObjectResult = true → Footprints.FreshObjectAt heap.length v) ∧
        ∀ F ∈ c.row.effect.schema.normal.facts,
          F.HoldsAt ⟨CallEffects.callEnv r args, heap⟩ (CallEffects.ensuresEnv v r args) h')
      (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv r args) heap h')
      n W heap (.goto c.exprs c.conts c.start ([] ++ r :: CallArguments.parameters c.arity args ++ vs) .nul none) := by
    by_cases hne : c.row.effect.schema.normal.facts = []
    · exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, by simp [hne]⟩)
        (fun _ h => h) hrun
    · have hens := hensG hne η n W heap _ .nul hentry hgo
      rw [code_goal, hspine] at hens
      refine HeapObservations.SafePostExc.weaken (fun h' v hq => ?_) (fun _ h => h) (safePostExc_and hrun hens)
      obtain ⟨⟨h1, h2, h3, h4, h5⟩, hq⟩ := hq
      exact ⟨h1, h2, h3, h4, h5, fun F hF =>
        (CallEffects.Effect.ensures_frame (CallEffects.Effect.belowRow_ensures hrow hF).1
          (CallEffects.Effect.belowRow_ensures hrow hF).2 v r args vs .nul heap h').mpr (by simpa using hq F hF)⟩
  cases hpp : c.row.effect.preservesPublic with
  | false =>
    exact exportsEstablished_frame_spec_sound hx (preservesClosedPublic_false_of_established hx hpp) hw hh hfull
  | true =>
    have hpubV := hppG hpp η n W heap _ .nul hentry hce.1 hgo
    rw [code_goal, hspine] at hpubV
    refine exportsEstablished_frame_spec_soundV hx hw hh
      (HeapObservations.SafePostExcV.weaken (fun _ _ _ _ ⟨hpv, hf⟩ =>
        ⟨hf.1, hf.2.1, fun _ Cl₀ hcl₀ hrec hargs => hpv Cl₀ hcl₀ (by simpa using directIn_frame_args hrec hargs),
          hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩)
        (fun _ _ _ _ ⟨_, hre⟩ => hre) (safePostExcV_and_exc hpubV hfull))

end

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- **A request's footprint clause discharges a code's run bound** (proved):
where the request's bound equals the code's exit bounds and freshness, any
`codeRunBound c = some (⟨Φ, Ψ⟩, fresh)` activates `FootprintClause r`, at
any component (`SafePostExcW.goto_comp_iff`). Shared by `rowSpec_of_requestSafe`
and `receiverDropSound`. -/
private theorem requestBound_of_footprint {r : SourceRequest σ ι} {c : CodeEntry ι} {comp : ComponentTag}
    (hfp : FootprintClause r) (hpub : r.publicEntry = none)
    (hbound : RunBound.ofRequest r.footprint r.onThrow r.fresh =
      (exitBounds c.row.effect, c.row.effect.schema.normal.freshResult))
    (hgoto : ∀ L d, gotoOf r.program r.start L d r.comp = .goto c.exprs c.conts c.start L d r.comp) :
    ∀ Φ Ψ fresh, codeRunBound c = some (⟨Φ, Ψ⟩, fresh) → ∀ η n W h L d,
      EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
        (envOf L d) n W h → RefsOk W (.goto c.exprs c.conts c.start L d comp) →
      (∀ v ∈ L, isVal v = true) → isVal d = true →
      HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
        (GoalHolds (reassign (RequestJson.graph r.toRequest) η) r.goal (r.goal.argument (envOf L d)))
        (fun h' v => Φ.Holds h h' ∧ (fresh = true → Footprints.FreshAt h.length v))
        (fun h' => Ψ ≠ .top → Ψ.Holds h h') n W h (.goto c.exprs c.conts c.start L d comp) := by
  intro Φ Ψ fresh hb η n W h L d he hgo hvals hd
  obtain ⟨hbd, rfl, hne⟩ := codeRunBound_some hb
  simp only [RunBound.ofRequest, Prod.mk.injEq] at hbound
  obtain ⟨hex, hfr⟩ := hbound
  rw [← hex] at hbd hne
  have hΦ : Φ = r.footprint := congrArg CallEffects.Exits.normal hbd
  have hΨ : Ψ = if r.onThrow then r.footprint else .top := congrArg CallEffects.Exits.exceptional hbd
  subst hΦ hΨ
  have hpre : r.footprint ≠ .top ∨ r.onThrow = true ∨ r.fresh = true := by
    by_cases h1 : r.footprint = .top
    · by_cases h2 : r.onThrow = true
      · exact .inr (.inl h2)
      · right; right
        rw [hfr]
        cases hf : c.row.effect.schema.normal.freshResult
        · exact absurd ⟨h1, by simp [h2], hf⟩ hne
        · rfl
    · exact .inl h1
  have := hfp hpre η n W h L d he (by rw [hpub]; trivial) (GraphCode.goto_refs hgo).2 hvals hd
  rw [hgoto, hfr] at this
  replace this := (HeapObservations.SafePostExcW.goto_comp_iff r.comp comp).mp this
  refine HeapObservations.SafePostExc.weaken (fun _ _ hq => hq) (fun _ hq ht => ?_) this
  cases hot : r.onThrow
  · simp [hot] at ht
  · simp only [hot, ite_true] at ht ⊢
    exact hq hot

/-- **A safe unit request is module code at its signature** (proved): where
a unit request is a code's (`UnitIsCode`) collecting no rest and the code
meets the row conditions (`rowConditions`), the request's safety
(`RequestSafe`: its safety, footprint and postcondition clauses) makes the
code meet its signature as a module row at the request's entry separation,
at every assignment. -/
theorem rowSpec_of_requestSafe {r : SourceRequest σ ι} {c : CodeEntry ι}
    (hsafe : RequestSafe r) (hpub : r.publicEntry = none) (hu : UnitIsCode r c) (hcond : rowConditions c = true) (hspine : c.spine = none) :
    ∀ η, RowSpec (reassign (RequestJson.graph r.toRequest) η) c.arity c.exprs c.conts c.start c.captures c.row
      r.entrySeparation r.confinedEntry := by
  have hadm : ∀ η, r.Admits η := fun η => by simp [SourceRequest.Admits, hu.unqualified]
  have hprog : r.program = GraphCode.program c.exprs c.conts := by
    rw [hu.exprs, hu.conts, program_nodes]
  -- The unit's run, at its own component, is the code's at any (`SameRun`).
  have hgoto : ∀ L d, gotoOf r.program r.start L d r.comp = .goto c.exprs c.conts c.start L d r.comp := by
    intro L d; simp only [gotoOf, hu.exprs, hu.conts, hu.start]
  rcases hu.bound with ⟨hclosed, hpolyR, hspNone, hpolyE, hfrReg, hfrObj⟩ | hreg | hspec | hpolyB
  · apply rowSpec_of_clauses hcond hspine hspNone hpolyE
    · intro η n W h ρ he hP hρ
      have := hsafe.1 hpolyR η (hadm η) n W h ρ (by rw [hu.inputs, hu.indices]; exact he) (by rw [hpub]; trivial) hρ
      rw [hprog, hu.goal, hu.start] at this
      exact this
    · intro Φ Ψ fresh hb η n W h L d he hgo hvals hd
      rw [← hu.goal]
      exact requestBound_of_footprint hsafe.2.1 hpub hclosed hgoto Φ Ψ fresh hb η n W h L d
        (by rw [hu.inputs, hu.indices]; exact he) hgo hvals hd
    · intro hfr η n W h L d he hce hgo
      have := hsafe.2.2.2.2.2.2.1.2.1 (hfrReg hfr) η n W h L d (by rw [hu.inputs, hu.indices]; exact he) (by rw [hpub]; trivial) hce
        (GraphCode.goto_refs hgo).2
      rw [hgoto, hu.goal] at this
      exact (HeapObservations.SafePostExcW.goto_comp_iff r.comp none).mp this
    · intro hfo η n W h L d he hce hgo
      have := hsafe.2.2.2.2.2.2.1.2.2 (hfrObj hfo) η n W h L d (by rw [hu.inputs, hu.indices]; exact he) (by rw [hpub]; trivial) hce
        (GraphCode.goto_refs hgo).2
      rw [hgoto, hu.goal] at this
      exact (HeapObservations.SafePostExcW.goto_comp_iff r.comp none).mp this
    · intro hne η n W h L d he hgo
      have := hsafe.2.2.1 hpolyR (by rw [hu.ensures]; exact hne) η n W h L d (by rw [hu.inputs, hu.indices]; exact he) (by rw [hpub]; trivial)
        (GraphCode.goto_refs hgo).2
      rw [hgoto, hu.goal, hu.ensures] at this
      exact (HeapObservations.SafePostW.goto_comp_iff r.comp none).mp this
    · intro hpp η n W h L d he hce hgo
      obtain ⟨hppR, hsib⟩ := hu.preservesPublic hpp
      have hcond_a := hcond
      simp only [rowConditions, Bool.and_eq_true, decide_eq_true_eq] at hcond_a
      have hnp : r.inputs.length - r.siblings.length = 1 + c.arity := by
        rw [hu.inputs, hspine, hsib]
        simp only [codeFrame, bodyFrame, List.length_cons, List.length_append, List.length_take,
          Nat.min_eq_left hcond_a.1.1.1.1.1]
        omega
      have := hsafe.2.2.2.2.2.2.2.2 hppR η n W h L d (by rw [hu.inputs, hu.indices]; exact he) (by rw [hpub]; trivial) hce
        (GraphCode.goto_refs hgo).2
      rw [hgoto, hu.goal, hnp] at this
      exact (HeapObservations.SafePostExcV.goto_comp_iff r.comp none).mp this
  · obtain ⟨Φ, qregs, regs, hrg, hpolyR, hspNone, hpolyE, hfr, hfrReg, hfrObj, hregs, hnorm, hexc⟩ := hreg
    simp only [Bool.false_eq_true, ↓reduceIte] at hregs
    subst hregs
    simp only [rowConditions, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
    obtain ⟨⟨⟨⟨⟨harity, hrow⟩, _hreq⟩, _hspWf⟩, hpolyWf⟩, hx⟩ := hcond
    have hpos : ∀ g ∈ regs, g.allFields = false → g.position ≤ c.arity := by
      intro g hg hga
      have hsb := CallEffects.Effect.schema_belowRow hrow
      simp only [CallEffects.Exits.belowRow, CallEffects.ExitSchema.belowRow, Bool.and_eq_true] at hsb
      have hsc := List.all_eq_true.mp hsb.1.2.1.1 g.entry (by rw [hnorm]; exact List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
      have hlt : g.position < c.arity + 1 := by
        cases hgc : g.cells with
        | true => simpa [Footprints.ArgumentSpineRegion.entry, hga, hgc, Parity.regionRoots] using hsc
        | false =>
          cases hgk : g.key <;>
            simpa [Footprints.ArgumentSpineRegion.entry, hga, hgc, hgk, Parity.regionRoots] using hsc
      omega
    intro η
    refine ⟨harity, hrow, ?_⟩
    rw [hpolyE]
    intro n W heap L comp he hw hh hgo hvalues hpre hsep hce recv args hframe
    replace hgo := (goto_refsOk_comp_iff comp none).mp hgo
    apply (HeapObservations.SafePostExcV.goto_comp_iff none comp).mp
    have he' : EnvOk (reassign (RequestJson.graph r.toRequest) η) (codeFrame c.arity c.row c.captures c.spine) (envOf L .nul) n W := by
      rw [hspine]; exact he
    have hpre' : PreAt c.row.effect c.spine L heap := by rw [hspine]; exact hpre
    have hentry : EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
        (envOf L .nul) n W heap := by
      rw [hu.inputs, hu.indices]; exact ⟨he', hsep, GraphCode.codeEntryIndices_holds hpre', hw, hh⟩
    obtain ⟨pre, vs, hpl, rfl⟩ := hframe
    have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by simpa [frameOffset] using hpl)
    subst hpre0
    simp only [List.nil_append] at he hgo hvalues hpre hsep hentry ⊢
    have hregRun := SafePostExc.grow (Nat.le_refl heap.length)
      ((HeapObservations.SafePostExcW.goto_comp_iff r.comp none).mp
        (by rw [← hgoto]; exact hsafe.2.2.2.1 Φ regs hrg η n W heap _ .nul hentry (by rw [hpub]; trivial) (GraphCode.goto_refs hgo).2))
    rw [hu.goal, code_goal, hspine] at hregRun
    have htransfer : ∀ h', Footprints.ArgumentSpineRegionsWithin Φ regs
        (envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul) heap h' →
        Footprints.Post (Φ.fp ++ regs.map Footprints.ArgumentSpineRegion.entry) (CallEffects.callEnv recv args) heap h' := by
      intro h' hw'
      exact Footprints.ArgumentSpineRegionsWithin.iff_post.mp
        (Footprints.ArgumentSpineRegionsWithin.of_env (fun g hg =>
          ⟨g, hg, rfl, rfl, rfl, rfl, rfl, fun hga => CallEffects.callEnv_frame (hpos g hg hga) recv args vs .nul⟩) hw')
    have hbase : HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
        (c.row.effect.result (meaning (reassign (RequestJson.graph r.toRequest) η) c.row.result)
          (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) (recv :: CallArguments.parameters c.arity args ++ vs)))
        (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
          (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v))
        (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
        n W heap (.goto c.exprs c.conts c.start (recv :: CallArguments.parameters c.arity args ++ vs) .nul none) := by
      refine HeapObservations.SafePostExc.weaken (fun h' _ hq => ?_) (fun h' hq => ?_) hregRun
      · exact ⟨by rw [hnorm]; exact htransfer h' hq.1, by simp [hfr]⟩
      · rcases hexc with htop | ⟨hot, hframeExc⟩
        · rw [htop]
          exact Footprints.Footprint.classBound_sound (show Parity.topEffect.classBound.Holds heap h' from Footprints.Closed.holds_top.mpr hq.2)
        · rw [hframeExc]; exact htransfer h' (hq.1 hot)
    have hfull : HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
        (c.row.effect.result (meaning (reassign (RequestJson.graph r.toRequest) η) c.row.result)
          (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) (recv :: CallArguments.parameters c.arity args ++ vs)))
        (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
          c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) recv args heap h' ∧
          (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
          (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v) ∧
          (c.row.effect.schema.normal.freshObjectResult = true → Footprints.FreshObjectAt heap.length v) ∧
          ∀ F ∈ c.row.effect.schema.normal.facts,
            F.HoldsAt ⟨CallEffects.callEnv recv args, heap⟩ (CallEffects.ensuresEnv v recv args) h')
        (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
        n W heap (.goto c.exprs c.conts c.start (recv :: CallArguments.parameters c.arity args ++ vs) .nul none) := by
      by_cases hne : c.row.effect.schema.normal.facts = []
      · exact HeapObservations.SafePostExc.weaken
          (fun _ _ hq => ⟨hq.1, CallEffects.Effect.specHolds_none hspNone _ _ _ _ _, hq.2, by simp [hfrReg], by simp [hfrObj], by simp [hne]⟩)
          (fun _ h => h) hbase
      · have hens := (HeapObservations.SafePostW.goto_comp_iff r.comp none).mp
          (by rw [← hgoto]; exact hsafe.2.2.1 hpolyR (by rw [hu.ensures]; exact hne) η n W heap _ .nul hentry (by rw [hpub]; trivial) (GraphCode.goto_refs hgo).2)
        rw [hu.goal, hu.ensures, code_goal, hspine] at hens
        refine HeapObservations.SafePostExc.weaken (fun h' v hq => ?_) (fun _ h => h) (safePostExc_and hbase hens)
        obtain ⟨⟨h1, h2⟩, hq⟩ := hq
        exact ⟨h1, CallEffects.Effect.specHolds_none hspNone _ _ _ _ _, h2, by simp [hfrReg], by simp [hfrObj], fun F hF =>
          (CallEffects.Effect.ensures_frame (CallEffects.Effect.belowRow_ensures hrow hF).1
            (CallEffects.Effect.belowRow_ensures hrow hF).2 v recv args vs .nul heap h').mpr (by simpa using hq F hF)⟩
    cases hpp : c.row.effect.preservesPublic with
    | false =>
      exact exportsEstablished_frame_spec_sound hx (preservesClosedPublic_false_of_established hx hpp) hw hh hfull
    | true =>
      obtain ⟨hppR, hsib⟩ := hu.preservesPublic hpp
      have hnp : r.inputs.length - r.siblings.length = 1 + c.arity := by
        rw [hu.inputs, hspine, hsib]
        simp only [codeFrame, bodyFrame, List.length_cons, List.length_append, List.length_take,
          Nat.min_eq_left harity]; omega
      have hpubV := (HeapObservations.SafePostExcV.goto_comp_iff r.comp none).mp
        (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.2.2 hppR η n W heap _ .nul hentry (by rw [hpub]; trivial) hce.1 (GraphCode.goto_refs hgo).2)
      rw [hu.goal, code_goal, hspine, hnp] at hpubV
      refine exportsEstablished_frame_spec_soundV hx hw hh
        (HeapObservations.SafePostExcV.weaken (fun _ _ _ _ ⟨hpv, hf⟩ =>
          ⟨hf.1, hf.2.1, fun _ Cl₀ hcl₀ hrec hargs => hpv Cl₀ hcl₀ (directIn_frame_args hrec hargs),
            hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩)
          (fun _ _ _ _ ⟨_, hre⟩ => hre) (safePostExcV_and_exc hpubV hfull))
  · obtain ⟨qsp, qot, esp, hspR, hpolyR, hspE, hpolyE, hfr, hfrReg, hfrObj, hspEq, hnormTop, hexcTop⟩ := hspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hspEq
    subst hspEq
    simp only [rowConditions, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
    obtain ⟨⟨⟨⟨⟨harity, hrow⟩, _hreq⟩, _hspWf⟩, hpolyWf⟩, hx⟩ := hcond
    have hspBelow : esp.belowRow c.arity = true := by
      have hsb := CallEffects.Effect.belowRow_spec hrow
      simpa [CallEffects.Effect.specBelow, hspE] using hsb
    intro η
    refine ⟨harity, hrow, ?_⟩
    rw [hpolyE]
    intro n W heap L comp he hw hh hgo hvalues hpre hsep hce recv args hframe
    replace hgo := (goto_refsOk_comp_iff comp none).mp hgo
    apply (HeapObservations.SafePostExcV.goto_comp_iff none comp).mp
    have he' : EnvOk (reassign (RequestJson.graph r.toRequest) η) (codeFrame c.arity c.row c.captures c.spine) (envOf L .nul) n W := by
      rw [hspine]; exact he
    have hpre' : PreAt c.row.effect c.spine L heap := by rw [hspine]; exact hpre
    have hentry : EntryHolds (reassign (RequestJson.graph r.toRequest) η) r.inputs r.entrySeparation r.entryIndices
        (envOf L .nul) n W heap := by
      rw [hu.inputs, hu.indices]; exact ⟨he', hsep, GraphCode.codeEntryIndices_holds hpre', hw, hh⟩
    obtain ⟨pre, vs, hpl, rfl⟩ := hframe
    have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by simpa [frameOffset] using hpl)
    subst hpre0
    simp only [List.nil_append] at he hgo hvalues hpre hsep hce hentry ⊢
    have hspRun := SafePostExc.grow (Nat.le_refl heap.length)
      ((HeapObservations.SafePostExcW.goto_comp_iff r.comp none).mp
        (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.1.1 esp qot hspR η n W heap _ .nul hentry (by rw [hpub]; trivial) hce (GraphCode.goto_refs hgo).2))
    rw [hu.goal, code_goal, hspine] at hspRun
    have hbase0 : HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
        (c.row.effect.result (meaning (reassign (RequestJson.graph r.toRequest) η) c.row.result)
          (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) (recv :: CallArguments.parameters c.arity args ++ vs)))
        (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
          c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) recv args heap h' ∧
          (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v))
        (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
        n W heap (.goto c.exprs c.conts c.start (recv :: CallArguments.parameters c.arity args ++ vs) .nul none) := by
      refine HeapObservations.SafePostExc.weaken (fun h' _ hq => ?_) (fun h' hq => ?_) hspRun
      · refine ⟨Footprints.Footprint.classBound_sound (by
          show (exitBounds c.row.effect).normal.Holds heap h'
          rw [hnormTop]; exact Footprints.Closed.holds_top.mpr hq.2), ?_, by simp [hfr]⟩
        simp only [CallEffects.Effect.specHolds, hspE]
        intro sp hspEq; cases hspEq
        exact EffectJson.effectSpec_holds_of_env hspBelow
          (fun x hx => (CallEffects.callEnv_frame hx recv args vs .nul).symm) hq.1
      · exact Footprints.Footprint.classBound_sound (by
          show (exitBounds c.row.effect).exceptional.Holds heap h'
          rw [hexcTop]; exact Footprints.Closed.holds_top.mpr hq.2)
    have hbase1 : HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
        (c.row.effect.result (meaning (reassign (RequestJson.graph r.toRequest) η) c.row.result)
          (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) (recv :: CallArguments.parameters c.arity args ++ vs)))
        (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
          c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) recv args heap h' ∧
          (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
          (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v))
        (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
        n W heap (.goto c.exprs c.conts c.start (recv :: CallArguments.parameters c.arity args ++ vs) .nul none) := by
      cases hfrR : c.row.effect.schema.normal.freshRegionResult with
      | false =>
        exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2, fun h => by cases h⟩)
          (fun _ h => h) hbase0
      | true =>
        have hreg := (HeapObservations.SafePostExcW.goto_comp_iff r.comp none).mp
          (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.1.2.1 (hfrReg hfrR) η n W heap _ .nul hentry (by rw [hpub]; trivial) hce (GraphCode.goto_refs hgo).2)
        rw [hu.goal, code_goal, hspine] at hreg
        exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2, fun _ => hq.2⟩)
          (fun _ h => h) (safePostExc_and_right hbase0 hreg)
    have hbase : HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
        (c.row.effect.result (meaning (reassign (RequestJson.graph r.toRequest) η) c.row.result)
          (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) (recv :: CallArguments.parameters c.arity args ++ vs)))
        (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
          c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) recv args heap h' ∧
          (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
          (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v) ∧
          (c.row.effect.schema.normal.freshObjectResult = true → Footprints.FreshObjectAt heap.length v))
        (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
        n W heap (.goto c.exprs c.conts c.start (recv :: CallArguments.parameters c.arity args ++ vs) .nul none) := by
      cases hfoR : c.row.effect.schema.normal.freshObjectResult with
      | false =>
        exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, fun h => by cases h⟩)
          (fun _ h => h) hbase1
      | true =>
        have hobj := (HeapObservations.SafePostExcW.goto_comp_iff r.comp none).mp
          (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.1.2.2 (hfrObj hfoR) η n W heap _ .nul hentry (by rw [hpub]; trivial) hce (GraphCode.goto_refs hgo).2)
        rw [hu.goal, code_goal, hspine] at hobj
        exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2, fun _ => hq.2⟩)
          (fun _ h => h) (safePostExc_and_right hbase1 hobj)
    have hfull : HeapObservations.SafePostExc (excOf (reassign (RequestJson.graph r.toRequest) η))
        (c.row.effect.result (meaning (reassign (RequestJson.graph r.toRequest) η) c.row.result)
          (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) (recv :: CallArguments.parameters c.arity args ++ vs)))
        (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
          c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) recv args heap h' ∧
          (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
          (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v) ∧
          (c.row.effect.schema.normal.freshObjectResult = true → Footprints.FreshObjectAt heap.length v) ∧
          ∀ F ∈ c.row.effect.schema.normal.facts,
            F.HoldsAt ⟨CallEffects.callEnv recv args, heap⟩ (CallEffects.ensuresEnv v recv args) h')
        (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
        n W heap (.goto c.exprs c.conts c.start (recv :: CallArguments.parameters c.arity args ++ vs) .nul none) := by
      by_cases hne : c.row.effect.schema.normal.facts = []
      · exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, by simp [hne]⟩)
          (fun _ h => h) hbase
      · have hens := (HeapObservations.SafePostW.goto_comp_iff r.comp none).mp
          (by rw [← hgoto]; exact hsafe.2.2.1 hpolyR (by rw [hu.ensures]; exact hne) η n W heap _ .nul hentry (by rw [hpub]; trivial) (GraphCode.goto_refs hgo).2)
        rw [hu.goal, hu.ensures, code_goal, hspine] at hens
        refine HeapObservations.SafePostExc.weaken (fun h' v hq => ?_) (fun _ h => h) (safePostExc_and hbase hens)
        obtain ⟨⟨h1, h2, h3, h4, h5⟩, hq⟩ := hq
        exact ⟨h1, h2, h3, h4, h5, fun F hF =>
          (CallEffects.Effect.ensures_frame (CallEffects.Effect.belowRow_ensures hrow hF).1
            (CallEffects.Effect.belowRow_ensures hrow hF).2 v recv args vs .nul heap h').mpr (by simpa using hq F hF)⟩
    cases hpp : c.row.effect.preservesPublic with
    | false =>
      exact exportsEstablished_frame_spec_sound hx (preservesClosedPublic_false_of_established hx hpp) hw hh hfull
    | true =>
      obtain ⟨hppR, hsib⟩ := hu.preservesPublic hpp
      have hnp : r.inputs.length - r.siblings.length = 1 + c.arity := by
        rw [hu.inputs, hspine, hsib]
        simp only [codeFrame, bodyFrame, List.length_cons, List.length_append, List.length_take,
          Nat.min_eq_left harity]; omega
      have hpubV := (HeapObservations.SafePostExcV.goto_comp_iff r.comp none).mp
        (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.2.2 hppR η n W heap _ .nul hentry (by rw [hpub]; trivial) hce.1 (GraphCode.goto_refs hgo).2)
      rw [hu.goal, code_goal, hspine, hnp] at hpubV
      refine exportsEstablished_frame_spec_soundV hx hw hh
        (HeapObservations.SafePostExcV.weaken (fun _ _ _ _ ⟨hpv, hf⟩ =>
          ⟨hf.1, hf.2.1, fun _ Cl₀ hcl₀ hrec hargs => hpv Cl₀ hcl₀ (directIn_frame_args hrec hargs),
            hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩)
          (fun _ _ _ _ ⟨_, hre⟩ => hre) (safePostExcV_and_exc hpubV hfull))
  · obtain ⟨pe, hpolyR, hpolyE, hrecv, hsib, hspNone, hfr, hfrReg, hfrObj, _, hnormTop, hexcTop, _⟩ := hpolyB
    simp only [rowConditions, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
    obtain ⟨⟨⟨⟨⟨harity, hrow⟩, _hreq⟩, _hspWf⟩, hpolyWf⟩, hx⟩ := hcond
    have hpb : pe.belowRow c.arity = true := by
      have h1 := hrow
      simp only [CallEffects.Effect.belowRow, CallEffects.Effect.polyBelow, hpolyE, Bool.and_eq_true] at h1
      exact h1.2
    simp only [CallEffects.PolyEffect.belowRow, Bool.and_eq_true] at hpb
    have hpwf : pe.wf = true := by
      simp only [CallEffects.Effect.polyWf, hpolyE] at hpolyWf; exact hpolyWf
    simp only [CallEffects.PolyEffect.wf, Bool.and_eq_true] at hpwf
    obtain ⟨sp, hsp_pe, hsp_ce, hsp_recv, hsp_np, hsp_cbs, hpg⟩ := hsafe.2.2.2.2.2.2.2.1 pe hpolyR
    have hrecvF : sp.receiverless = false := by rw [hsp_recv, hrecv]; rfl
    have hilen : r.inputs.length = 1 + c.arity + c.captures.length := by
      rw [hu.inputs, hspine]; simp only [codeFrame, bodyFrame, List.length_cons, List.length_append,
        List.length_take, Nat.min_eq_left harity]; omega
    have hnp_eq : sp.nParams = 1 + c.arity := by rw [hsp_np, hilen, hsib]; omega
    have hcb_lt_np : ∀ p ∈ sp.cbEntrySlots, p.2 < sp.nParams := by
      intro p hp
      rw [hsp_cbs, hrecv] at hp
      obtain ⟨cb, hcbm, rfl⟩ := List.mem_map.mp hp
      have hcb_ok := (List.all_eq_true.mp hpb.2 cb hcbm)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb_ok
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega
    have hscoped_sub : ∀ x, sp.scopedEntrySlots.contains x = true →
        ((pe.callbacks.filter (·.nonEscaping)).map (·.param + 1)).contains x = true := by
      intro x hx
      simp only [PolyCalls.SelfPoly.scopedEntrySlots, List.contains_iff_mem, List.mem_map,
        List.mem_filter, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hx ⊢
      obtain ⟨p, ⟨hp, cb, hcbm, ⟨hne, hev⟩, hpos⟩, rfl⟩ := hx
      rw [hsp_pe] at hcbm
      have hlt := hcb_lt_np p hp
      rcases hpos with hpos | hge
      · rw [hrecvF] at hpos; simp only [Bool.false_eq_true, ↓reduceIte] at hpos
        exact ⟨cb, ⟨hcbm, hne⟩, hpos⟩
      · omega
    intro η
    refine ⟨harity, hrow, ?_⟩
    rw [hpolyE]
    intro cbSigs hcb n W heap L comp he hw hh hgo hvalues hpre hsep hce recv args vs hL I hanch hbd hcbOk
    subst hL
    have he' : PolyCalls.ScopedEnvOk (reassign (RequestJson.graph r.toRequest) η) sp.scopedEntrySlots
        (codeFrame c.arity c.row c.captures c.spine)
        (envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul) n W := by
      rw [hspine]
      refine ⟨he.1, fun x T hT => ?_⟩
      have h1 := he.2 x T hT
      by_cases hsc : sp.scopedEntrySlots.contains x = true
      · simp only [hsc, ↓reduceIte]
        have hsc' := hscoped_sub x hsc
        simp only [hsc', ↓reduceIte] at h1
        exact h1
      · simp only [hsc, Bool.false_eq_true, ↓reduceIte]
        by_cases hsc' : ((pe.callbacks.filter (·.nonEscaping)).map (·.param + 1)).contains x = true
        · exfalso
          simp only [List.contains_iff_mem, List.mem_map, List.mem_filter] at hsc'
          obtain ⟨cb, ⟨hcbm, hne⟩, rfl⟩ := hsc'
          have hmem : sp.scopedEntrySlots.contains (cb.param + 1) = true := by
            simp only [PolyCalls.SelfPoly.scopedEntrySlots, List.contains_iff_mem, List.mem_map,
              List.mem_filter, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
              decide_eq_true_eq]
            refine ⟨(cb.effectVar, cb.param + 1), ⟨?_, cb, by rw [hsp_pe]; exact hcbm, ⟨hne, rfl⟩, .inl (by simp [hrecvF])⟩, rfl⟩
            rw [hsp_cbs, hrecv]; exact List.mem_map.mpr ⟨cb, hcbm, rfl⟩
          exact hsc hmem
        · simp only [hsc', Bool.false_eq_true, ↓reduceIte] at h1
          exact h1
    have hpre' : PreAt c.row.effect c.spine (recv :: CallArguments.parameters c.arity args ++ vs) heap := by
      rw [hspine]; exact hpre
    have hentry : Verification.TolerantFrames.Target.ScopedEntryHolds (reassign (RequestJson.graph r.toRequest) η) sp.scopedEntrySlots
        r.inputs r.entrySeparation r.entryIndices
        (envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul) n W heap := by
      rw [hu.inputs, hu.indices]; exact ⟨he', hsep, GraphCode.codeEntryIndices_holds hpre', hw, hh⟩
    have hselfEnv : selfCallEnv sp.receiverless (recv :: CallArguments.parameters c.arity args ++ vs) .nul =
        envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul := by
      simp [selfCallEnv, hrecvF]
    have hown_bnd : ∀ l, pe.own.bnd (CallEffects.WorldPreds.ofWorld W) (envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul) heap l =
        pe.own.bnd (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv recv args) heap l :=
      effectSpec_bnd_of_env hpb.1.1 (fun x hx => (CallEffects.callEnv_frame hx recv args vs .nul).symm)
    have hB_bnd : ∀ B ∈ pe.bounds, ∀ h_x l,
        B.bnd (CallEffects.WorldPreds.ofWorld W) (envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul) h_x l =
        B.bnd (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv recv args) h_x l :=
      fun B hBm _ => effectSpec_bnd_of_env (List.all_eq_true.mp hpb.1.2 B hBm)
        (fun x hx => (CallEffects.callEnv_frame hx recv args vs .nul).symm)
    have hnoLeak_eq : (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp r.inputs.length j = true →
          CallEffects.NoPrivRef P (envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul j)) =
        (fun P => pe.ownConfined = true ∧ ∀ j, j < c.captures.length → CallEffects.NoPrivRef P (vs.getD j .nul)) := by
      funext P; apply propext; rw [hsp_pe]; refine and_congr Iff.rfl ⟨fun h j hj => ?_, fun h j hj => ?_⟩
      · have hlen_p : (recv :: CallArguments.parameters c.arity args).length = 1 + c.arity := by
          simp [parameters_len]; omega
        have h1 := h (1 + c.arity + j) (by
          simp only [PolyCalls.isOwnCaptureSlot, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', List.any_eq_false]
          exact ⟨⟨by omega, by omega⟩, fun p hp => by
            simp only [beq_iff_eq]; have := hcb_lt_np p hp; omega⟩)
        have hget : envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul (1 + c.arity + j) =
            vs.getD j .nul := by
          have hge : (recv :: CallArguments.parameters c.arity args).length ≤ 1 + c.arity + j := by rw [hlen_p]; omega
          simp only [envOf, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right hge, hlen_p]
          congr 2; omega
        rwa [hget] at h1
      · simp only [PolyCalls.isOwnCaptureSlot, Bool.and_eq_true, decide_eq_true_eq] at hj
        obtain ⟨⟨hj1, hj2⟩, _⟩ := hj
        have hlen_p : (recv :: CallArguments.parameters c.arity args).length = 1 + c.arity := by
          simp [parameters_len]; omega
        have hk : j - (1 + c.arity) < c.captures.length := by omega
        have h1 := h (j - (1 + c.arity)) hk
        have hget : envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul j =
            vs.getD (j - (1 + c.arity)) .nul := by
          have hge : (recv :: CallArguments.parameters c.arity args).length ≤ j := by rw [hlen_p]; omega
          simp only [envOf, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right hge, hlen_p]
        rwa [hget]
    have harg_slot : ∀ cb ∈ pe.callbacks,
        envOf (recv :: CallArguments.parameters c.arity args ++ vs) .nul (cb.param + 1) = args.getD cb.param .undef := by
      intro cb hcbm
      have hcb_ok := List.all_eq_true.mp hpb.2 cb hcbm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb_ok
      exact (CallEffects.callEnv_frame (by omega : cb.param + 1 ≤ c.arity) recv args vs .nul).symm
    have hin_slot : ∀ cb ∈ pe.callbacks,
        r.inputs.getD (cb.param + 1) [] = c.row.arguments.getD cb.param [] := by
      intro cb hcbm
      have hcb_ok := List.all_eq_true.mp hpb.2 cb hcbm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb_ok
      have hlt : cb.param < c.arity := hcb_ok.1
      rw [hu.inputs, hspine]
      simp only [codeFrame, bodyFrame, List.getD_eq_getElem?_getD, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_append_left (by rw [List.length_take, Nat.min_eq_left harity]; exact hlt),
        List.getElem?_take_of_lt hlt]
    have hsafe_raw := safePostExcV_grow (Nat.le_refl heap.length)
      (hpg.polySafe c.exprs c.conts hprog.symm η (hadm η) n W heap
        (recv :: CallArguments.parameters c.arity args ++ vs) .nul comp hentry (by rw [hpub]; trivial)
        (hsp_ce ▸ hce) (by rw [hu.start]; exact hgo)
        (fun s => cbSigs (s - 1))
        (by intro p hp; simp [hsp_cbs, hrecv] at hp
            obtain ⟨cb, hcbm, rfl⟩ := hp
            dsimp only
            rw [Nat.add_sub_cancel, hin_slot cb hcbm]
            exact hcb cb hcbm)
        I
        (by intro p hp; simp [hsp_cbs, hrecv] at hp
            obtain ⟨cb, hcbm, rfl⟩ := hp
            dsimp only
            rw [harg_slot cb hcbm]; exact hanch cb hcbm)
        (by intro idx B hB r_c args_c h₁ h₂ hint hsame hI
            rw [hnoLeak_eq] at hint
            rw [hsp_pe] at hB hint
            rw [hselfEnv] at hint hsame ⊢
            have hBm := List.mem_of_getElem? hB
            have hint' := interleaved_congr (fun l _ => hown_bnd l) (fun _ _ => rfl) hint
            have hsame' : B.Same (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv recv args) heap h₁ :=
              ⟨hsame.1, fun l hl => by rw [← hB_bnd B hBm h₁ l, ← hB_bnd B hBm heap l]; exact hsame.2 l hl⟩
            have hbh := hbd idx B hB r_c args_c h₁ h₂ hint' hsame' hI
            refine ⟨hbh.1, fun l v hv => ?_⟩
            obtain ⟨v', hv', hch⟩ := hbh.2 l v hv
            rw [← hB_bnd B hBm h₁ l] at hch
            exact ⟨v', hv', hch⟩)
        (by intro p hp; simp [hsp_cbs, hrecv] at hp
            obtain ⟨cb, hcbm, rfl⟩ := hp
            dsimp only; rw [harg_slot cb hcbm, hnoLeak_eq, hsp_pe, hselfEnv]
            simp only [Nat.add_sub_cancel]
            intro hne_u hne_n m hm V hW' hadm' h₁ hok₁ hcbR hint hsame r_c hr_v hr_s hr_r args_c ha_v ha_r ha_s hpre_sp
            have hpre_cb : cb.PreHolds args r_c args_c h₁ := by
              have h1 := hpre_sp cb (by rw [hsp_pe]; exact hcbm) rfl (.inl (by simp [hrecvF]))
              have hcb_ok := List.all_eq_true.mp hpb.2 cb hcbm
              simp only [Bool.and_eq_true] at hcb_ok
              have hcb_wf := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hpwf.2 cb hcbm)).2
              exact (PolyCalls.cbPreHoldsEnv_callEnv cb recv args r_c args_c h₁).mp
                ((PolyCalls.cbPreHoldsEnv_of_env hcb_wf hcb_ok.2
                  (fun i _ hi2 => (CallEffects.callEnv_frame hi2 recv args vs .nul).symm)).mp h1)
            exact hcbOk cb hcbm hne_u hne_n m hm V hW' hadm' h₁ hok₁ hcbR
              (interleaved_congr (fun l _ => hown_bnd l) (fun _ _ => rfl) hint)
              (fun B hB =>
                let hBm := List.mem_of_getElem? hB
                ⟨(hsame B hB).1, fun l hl => by rw [← hB_bnd B hBm h₁ l, ← hB_bnd B hBm heap l]; exact (hsame B hB).2 l hl⟩)
              r_c hr_v hr_s hr_r args_c ha_v ha_r ha_s hpre_cb))
    rw [hu.start, hu.goal, hu.ensures, code_goal, hspine, hnoLeak_eq, hsp_pe, hselfEnv] at hsafe_raw
    simp only [exportsEstablished, Bool.and_eq_true, Bool.not_eq_true'] at hx
    obtain ⟨⟨hxn, hxe⟩, hpr⟩ := hx
    refine CallEffects.SafePostExcV.weaken_reached hw hh ?_ ?_ hsafe_raw
    · rintro s' s'' u rfl hW rfl hadm ⟨⟨hint, hens⟩, hlen⟩
      cases eq_of_heq hW
      refine ⟨(CallEffects.Effect.exitPostW_iff _ _ _ _ s' s'' u).mpr
          ⟨?_, (fun _ => CallEffects.Effect.specHolds_none hspNone _ _ _ _ _),
            (fun _ hp => by simp [CallEffects.Effect.preservesClosedPublic, hpolyE] at hp),
            fun _ h => by rw [hpr] at h; cases h⟩,
        interleaved_congr (fun l _ => hown_bnd l) (fun _ _ => rfl) hint⟩
      refine Exits.exitPost_of_frame hadm (Footprints.Footprint.classBound_sound (by
          show (exitBounds c.row.effect).normal.Holds s'.h s''.h
          rw [hnormTop]; exact Footprints.Closed.holds_top.mpr hlen))
        hxn (by simp [hfr]) (by simp [hfrReg]) (by simp [hfrObj]) ?_
      by_cases hne : c.row.effect.schema.normal.facts = []
      · simp [hne]
      · intro F hF
        exact (CallEffects.Effect.ensures_frame (CallEffects.Effect.belowRow_ensures hrow hF).1
          (CallEffects.Effect.belowRow_ensures hrow hF).2 u recv args vs .nul s'.h s''.h).mpr
          (by simpa using hens hne F hF)
    · rintro s' s'' e rfl hW rfl hadm ⟨_, hlen⟩
      cases eq_of_heq hW
      exact (CallEffects.Effect.exitPostW_iff _ _ _ _ s' s'' e).mpr
        ⟨Exits.exitPost_of_frame (fresh := false) (freshRegion := false) (freshObj := false) (facts := []) hadm
          (Footprints.Footprint.classBound_sound (by
            show (exitBounds c.row.effect).exceptional.Holds s'.h s''.h
            rw [hexcTop]; exact Footprints.Closed.holds_top.mpr hlen))
          hxe (by simp) (by simp) (by simp) (by simp), (fun hc => by cases hc), (fun hc => by cases hc), fun hc => by cases hc⟩

end

/-! ## A function declared without `this` -/

section
variable {ι : Type}

/-- **The code of a function declared without `this`**: every call of a
closure enters its code with the receiver in slot `0` (`graphEntry`; a
plain call passes `undefined`), and such a function's request has no
receiver slot (its inputs are its parameters and captures). Its module code
is the request's node lists behind one prologue node, appended, at which
the code starts: it evaluates `undefined` and continues at the request's
start with the frame past the receiver (`envMap` keeps slots `1` to
`arity + captures + 1`: the parameters, the captures and the closure
itself). -/
def dropReceiver (c : CodeEntry ι) : CodeEntry ι :=
  { c with
    exprs := c.exprs ++ [.undef]
    conts := c.conts ++
      [(.effect ⟨c.start, some ((List.range (c.arity + c.captures.length + 1)).map (· + 1))⟩, none)]
    start := c.exprs.length }

/-- The goal of a request with no receiver slot: the code's, its promise's
parameter at its place in that request's frame. -/
def receiverlessGoal (c : CodeEntry ι) : ControlFlow.Goal ι :=
  match c.row.effect.promise with
  | some (.guards p) => .guards c.row.result p
  | some (.asserts p) => .asserts c.row.result p
  | none => .plain c.row.result

end

section
variable {σ ι : Type} [Labels ι] [StoreView σ ι]

/-- **A unit request of a function declared without `this` is a code's
behind the receiver's prologue**: unqualified, collecting no rest, its
inputs the code's frame past the receiver (the parameters, then the
captures), its program, start and goal the code's at that frame, its entry
separation scoped to its inputs (every fact's levels below its depth, its
depth within its inputs, as the layout check checks), its entry facts
implied by the code's at every frame with a receiver in front, the
signature's postcondition, which names the receiver in neither state, read
past the receiver as its own (`IndexFact.pastReceiver`: each current and
each entry position one lower, the result kept), and its run's bound the
code's (`UnitIsCode.bound`). -/
structure UnitIsReceiverless (r : SourceRequest σ ι) (c : CodeEntry ι) : Prop where
  unqualified : r.qualification = none
  spine : c.spine = none
  inputs : r.inputs = c.row.arguments.take c.arity ++ c.captures
  exprs : c.exprs = r.program.map (·.expression)
  conts : c.conts = r.program.map fun n => (n.continuation, n.handler)
  start : r.start = c.start
  goal : r.goal = receiverlessGoal c
  separation : ∀ a ∈ r.entrySeparation.facts,
    r.entrySeparation.depth ≤ r.inputs.length ∧ a.slot < r.entrySeparation.depth ∧
    ∀ p ∈ a.partners, p.1 < r.entrySeparation.depth
  confinedBelow : r.confinedEntry.below r.inputs.length = true
  indices : ∀ (L : List Tm) (recv d : Tm) h,
    HeapKnowledge.IndexHolds ⟨envOf (recv :: L) d, h⟩ (GraphCode.codeEntryIndices c) (envOf (recv :: L) d) h →
    HeapKnowledge.IndexHolds ⟨envOf L d, h⟩ r.entryIndices (envOf L d) h
  «ensures» : c.row.effect.schema.normal.facts.mapM HeapKnowledge.IndexFact.pastReceiver = some r.ensures
  bound :
    (RunBound.ofRequest r.footprint r.onThrow r.fresh = (exitBounds c.row.effect, c.row.effect.schema.normal.freshResult) ∧
      r.poly = none ∧ c.row.effect.spec = none ∧ c.row.effect.poly = none ∧
      (c.row.effect.schema.normal.freshRegionResult = true → r.freshRegion = true) ∧
      (c.row.effect.schema.normal.freshObjectResult = true → r.freshObj = true)) ∨
    RegionalBound r c.row.effect true ∨
    SpecBound r c.row.effect true ∨
    PolyBound r c.row.effect true c.captures.length
  preservesPublic : c.row.effect.preservesPublic = true → r.preservesPublic = true ∧ r.siblings.length = c.captures.length

end

/-- The row fact `result = old(receiver)`, as `result - old(receiver) ≤ 0`:
a postcondition of a function's receiver at its entry. -/
def resultIsOldReceiver : HeapKnowledge.IndexFact :=
  .linear (.le [(HeapKnowledge.Term.value 0, 1), ((HeapKnowledge.Term.old .value 0 []), -1)] 0)

/-- Read past the receiver it names nothing: it names the receiver's entry
value (proved by evaluation). -/
theorem resultIsOldReceiver_pastReceiver : resultIsOldReceiver.pastReceiver = none := rfl

/-- Its neighbour `result = old(first parameter)` (entry position `1`) reads
past the receiver as `result = old(slot 0)`, the request's first input. -/
theorem resultIsOldFirst_pastReceiver :
    (HeapKnowledge.IndexFact.linear (.le [(HeapKnowledge.Term.value 0, 1), ((HeapKnowledge.Term.old .value 1 []), -1)] 0)).pastReceiver =
      some (.linear (.le [(HeapKnowledge.Term.value 0, 1), ((HeapKnowledge.Term.old .value 0 []), -1)] 0)) := rfl

theorem mapM_mem_orig {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ y ∈ l', ∃ x ∈ l, f x = some y
  | [], _, h, y, hy => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; cases hy
  | a :: t, l', h, y, hy => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, t', ht, rfl⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨x, hx, hfx⟩ := mapM_mem_orig ht y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → ∀ x ∈ l, ∃ y ∈ l', f x = some y
  | [], _, _, x, hx => by cases hx
  | a :: t, l', h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, t', ht, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, List.mem_cons_self, hb⟩
    · obtain ⟨y, hy, hfy⟩ := mapM_some_mem ht x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

/-- **A row stating `result = old(receiver)` has no receiverless request**
(proved): the mistranslation that read it as `result = old(first parameter)`
is not a request of the row. -/
theorem not_receiverless_of_oldReceiver {σ ι : Type} [Labels ι] [StoreView σ ι] {r : SourceRequest σ ι}
    {c : CodeEntry ι} (hm : resultIsOldReceiver ∈ c.row.effect.schema.normal.facts) : ¬ UnitIsReceiverless r c := by
  intro hu
  obtain ⟨y, -, hy⟩ := mapM_some_mem hu.ensures _ hm
  rw [resultIsOldReceiver_pastReceiver] at hy
  cases hy

/-- The slot map from a frame with a receiver in front to the frame past
it: slot `s + 1` to `s`, the receiver's slot to none. -/
def pastReceiver (s : Nat) : Option Nat := if s = 0 then none else some (s - 1)

/-- **Entry facts of a function declared without `this`** (proved): where
each entry fact of the request is a fact of the code's precondition with
each slot one less (`mapIndices pastReceiver`), the code's facts at every
frame with a receiver in front (for any default value) imply the request's
at the frame past it: `UnitIsReceiverless.indices`. -/
theorem receiverless_indices {ι : Type} {c : CodeEntry ι} {facts : List HeapKnowledge.IndexAtom}
    (hsub : ∀ a ∈ facts, a ∈ HeapKnowledge.mapIndices pastReceiver (GraphCode.codeEntryIndices c)) :
    ∀ (L : List Tm) (recv d : Tm) h,
      HeapKnowledge.IndexHolds ε (GraphCode.codeEntryIndices c) (envOf (recv :: L) d) h →
      HeapKnowledge.IndexHolds ε facts (envOf L d) h := by
  intro L recv d h he a ha
  have hf : ∀ s t, pastReceiver s = some t → envOf L d t = envOf (recv :: L) d s := by
    intro s t hs
    unfold pastReceiver at hs
    split at hs
    · cases hs
    · rename_i hne
      cases hs
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      simp [envOf]
  exact HeapKnowledge.mapIndices_holds hf he a (hsub a ha)

/-- The separation of a request with no receiver slot, read in the frame
with the receiver in front: the same facts at one more depth, since a level
names the same slot with a slot pushed below the parameters. -/
def receiverSeparation (S : HeapSeparation.Separation) : HeapSeparation.Separation :=
  { S with depth := S.depth + 1 }

/-- A term running graph code `E, K`, and the same run in `E ++ E₂, K ++ K₂`. -/
private inductive PrefixTerm (E E₂ : List Tm)
    (K K₂ : List (ControlFlow.Continuation × Option ControlFlow.Target)) (comp : ComponentTag) : Tm → Tm → Prop where
  | goto {l : Nat} {L : List Tm} {d : Tm} :
      PrefixTerm E E₂ K K₂ comp (.goto E K l L d comp) (.goto (E ++ E₂) (K ++ K₂) l L d comp)
  | frame {t : Tm} {L : List Tm} {d : Tm} {k : ControlFlow.Continuation} {x : Option ControlFlow.Target} :
      PrefixTerm E E₂ K K₂ comp (.frame E K t L d k x comp) (.frame (E ++ E₂) (K ++ K₂) t L d k x comp)
  | same (t : Tm) : PrefixTerm E E₂ K K₂ comp t t

private theorem PrefixTerm.refsOk {E E₂ K K₂ comp n} {W : WorldT n} {t t' : Tm}
    (hp : PrefixTerm E E₂ K K₂ comp t t') (hE₂ : ∀ e ∈ E₂, RefsOk W e) (ht : RefsOk W t) : RefsOk W t' := by
  cases hp with
  | same => exact ht
  | goto =>
    intro r hr
    simp only [refs, refsArgs_eq, List.flatMap_append, List.mem_append, List.mem_flatMap] at hr
    rcases hr with ((⟨e, he, h⟩ | ⟨e, he, h⟩) | ⟨a, ha, h⟩) | h
    · exact ht r (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inl ⟨e, he, h⟩))
    · exact hE₂ e he r h
    · exact ht r (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨a, ha, h⟩))
    · exact ht r (by simp only [refs, refsArgs_eq, List.mem_append]; exact .inr h)
  | frame =>
    intro r hr
    simp only [refs, refsArgs_eq, List.flatMap_append, List.mem_append, List.mem_flatMap] at hr
    rcases hr with (((⟨e, he, h⟩ | ⟨e, he, h⟩) | h) | ⟨a, ha, h⟩) | h
    · exact ht r (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inl ⟨e, he, h⟩)))
    · exact hE₂ e he r h
    · exact ht r (by simp only [refs, refsArgs_eq, List.mem_append]; exact .inl (.inl (.inr h)))
    · exact ht r (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨a, ha, h⟩))
    · exact ht r (by simp only [refs, refsArgs_eq, List.mem_append]; exact .inr h)

private theorem PrefixTerm.eq_of_val {E E₂ K K₂ comp} {t t' : Tm} (hp : PrefixTerm E E₂ K K₂ comp t t')
    (hv : isVal t = true) : t = t' := by
  cases hp with
  | same => rfl
  | goto => simp [isVal] at hv
  | frame => simp [isVal] at hv

private theorem PrefixTerm.raises {E E₂ K K₂ comp} {t t' v : Tm} (hp : PrefixTerm E E₂ K K₂ comp t t')
    (hr : Raises t v) : Raises t' v := by
  cases hp with
  | same => exact hr
  | goto => cases hr
  | frame => cases hr

private theorem PrefixTerm.step {E E₂ K K₂ comp h h'} {t t' t₁ : Tm} (hp : PrefixTerm E E₂ K K₂ comp t t')
    (s : Step h t h' t₁) : ∃ t₁', Step h t' h' t₁' ∧ PrefixTerm E E₂ K K₂ comp t₁ t₁' := by
  cases hp with
  | same => exact ⟨t₁, s, .same _⟩
  | @goto l _ _ =>
    cases s with
    | gotoEnter he hk =>
      exact ⟨_, .gotoEnter
        (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]; exact he)
        (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk), .frame⟩
  | frame =>
    cases s with
    | frameC st => exact ⟨_, .frameC st, .frame⟩
    | frameRet hv => exact ⟨_, .frameRet hv, .same _⟩
    | frameBind hv => exact ⟨_, .frameBind hv, .goto⟩
    | frameEffect hv => exact ⟨_, .frameEffect hv, .goto⟩
    | frameYes => exact ⟨_, .frameYes, .goto⟩
    | frameNo => exact ⟨_, .frameNo, .goto⟩
    | frameYesBind => exact ⟨_, .frameYesBind, .goto⟩
    | frameNoBind => exact ⟨_, .frameNoBind, .goto⟩
    | frameTag hv => exact ⟨_, .frameTag hv, .goto⟩
    | frameHandle hr => exact ⟨_, .frameHandle hr, .goto⟩
    | frameRaise hr => exact ⟨_, .frameRaise hr, .same _⟩

/-- **Appending unreachable nodes preserves safety and postconditions**
(proved): any safe run of graph code `E, K` simulates step for step in
`E ++ E₂, K ++ K₂`, since every node it enters has a label in `E, K`. -/
private theorem safePostExc_prefix {Ξ T : Fam} {Q : HeapObservations.Post} {R : Heap → Prop}
    {E E₂ : List Tm} {K K₂ : List (ControlFlow.Continuation × Option ControlFlow.Target)} {comp : ComponentTag} :
    ∀ {n W h t t'}, PrefixTerm E E₂ K K₂ comp t t' → (∀ e ∈ E₂, RefsOk W e) →
      HeapObservations.SafePostExc Ξ T Q R n W h t →
      HeapObservations.SafePostExc Ξ T Q R n W h t' := by
  intro n
  induction n with
  | zero => intro W h t t' hp hE₂ hs; exact hp.refsOk hE₂ hs
  | succ n ih =>
    intro W h t t' hp hE₂ hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hp.refsOk hE₂ hrf, ?_⟩
    rcases hs with (⟨hv, hT, hQ⟩ | ⟨⟨v, hraise, hsc, hΞ⟩, hR⟩) | ⟨U, h', t₁, hx, hu, st, hh, hs₁⟩
    · cases hp.eq_of_val hv
      exact .inl (.inl ⟨hv, hT, hQ⟩)
    · exact .inl (.inr ⟨⟨v, hp.raises hraise, hsc, hΞ⟩, hR⟩)
    · obtain ⟨t₁', st', hp'⟩ := hp.step st
      exact .inr ⟨U, h', t₁', hx, hu, st', hh,
        ih hp' (fun e he => RefsOk_mono hx (RefsOk_trunc _ (hE₂ e he))) hs₁⟩

private theorem safePostExcV_prefix {Ξ T : Fam} {Q : HeapObservations.WPost} {R : HeapObservations.WExcV}
    {E E₂ : List Tm} {K K₂ : List (ControlFlow.Continuation × Option ControlFlow.Target)} {comp : ComponentTag} :
    ∀ {n W h t t'}, PrefixTerm E E₂ K K₂ comp t t' → (∀ e ∈ E₂, RefsOk W e) →
      HeapObservations.SafePostExcV Ξ T Q R n W h t →
      HeapObservations.SafePostExcV Ξ T Q R n W h t' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ hp hE₂ hs; exact hp.refsOk hE₂ hs
  | succ n ih =>
    intro W h t t' hp hE₂ hs
    obtain ⟨hrf, hs⟩ := hs
    refine ⟨hp.refsOk hE₂ hrf, ?_⟩
    rcases hs with (⟨hv, hT, hQ⟩ | ⟨v, hraise, hsc, hΞ, hR⟩) | ⟨U, h', t₁, hx, hu, st, hh, hs₁⟩
    · cases hp.eq_of_val hv
      exact .inl (.inl ⟨hv, hT, hQ⟩)
    · exact .inl (.inr ⟨v, hp.raises hraise, hsc, hΞ, hR⟩)
    · obtain ⟨t₁', st', hp'⟩ := hp.step st
      exact .inr ⟨U, h', t₁', hx, hu, st', hh,
        ih hp' (fun e he => RefsOk_mono hx (RefsOk_trunc _ (hE₂ e he))) hs₁⟩

/-- The prologue's mapped frame agrees with `recv :: tail` shifted by one on
every slot below `arity + captures.length + 1`. -/
private theorem dropReceiver_envOf_lt (k : Nat) (recv : Tm) (tail : List Tm) {i : Nat} (hi : i < k) :
    envOf (((List.range k).map (· + 1)).map ((recv :: tail).getD · .nul)) recv i =
      envOf (recv :: tail) .nul (i + 1) := by
  simp only [envOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- **The receiver's prologue keeps a safe request safe** (proved). -/
theorem receiverDropSound {σ ι : Type} [Labels ι] [StoreView σ ι] {r : SourceRequest σ ι} {c : CodeEntry ι}
    (hsafe : RequestSafe r) (hpub : r.publicEntry = none) (hu : UnitIsReceiverless r c) (hcond : rowConditions c = true) :
    ∀ η, RowSpec (reassign (RequestJson.graph r.toRequest) η) (dropReceiver c).arity (dropReceiver c).exprs
      (dropReceiver c).conts (dropReceiver c).start (dropReceiver c).captures (dropReceiver c).row
      (receiverSeparation r.entrySeparation) r.confinedEntry.shift1 := by
  have hadm : ∀ η, r.Admits η := fun η => by simp [SourceRequest.Admits, hu.unqualified]
  have hprog : r.program = GraphCode.program c.exprs c.conts := by
    rw [hu.exprs, hu.conts, program_nodes]
  have hclen : c.conts.length = c.exprs.length := by
    rw [hu.exprs, hu.conts]; simp
  have hgoto : ∀ L d, gotoOf r.program r.start L d r.comp = .goto c.exprs c.conts c.start L d r.comp := by
    intro L d; simp only [gotoOf, hu.exprs, hu.conts, hu.start]
  simp only [rowConditions, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hcond
  obtain ⟨⟨⟨⟨⟨harity, hrow⟩, _hreq⟩, _hspWf⟩, hpolyWf⟩, hx⟩ := hcond
  have hilen : r.inputs.length = c.arity + c.captures.length := by
    rw [hu.inputs, List.length_append, List.length_take, Nat.min_eq_left harity]
  intro η
  refine ⟨harity, hrow, ?_⟩
  change match c.row.effect.poly with | none => _ | some pe => _
  cases hpolyE : c.row.effect.poly with
  | some pe =>
    have hpolyB : PolyBound r c.row.effect true c.captures.length := by
      rcases hu.bound with ⟨_, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, hp, _⟩ | hb
      · rw [hp] at hpolyE; cases hpolyE
      · rw [hp] at hpolyE; cases hpolyE
      · rw [hp] at hpolyE; cases hpolyE
      · exact hb
    obtain ⟨pe', hpolyR, hpolyE', hrecv, hsib, hspNone, hfr, hfrReg, hfrObj, _, hnormTop, hexcTop, hpast⟩ := hpolyB
    rw [hpolyE] at hpolyE'; cases hpolyE'
    obtain ⟨hpastOwn, hpastBds⟩ := hpast rfl
    have hpb : pe.belowRow c.arity = true := by
      have h1 := hrow
      simp only [CallEffects.Effect.belowRow, CallEffects.Effect.polyBelow, hpolyE, Bool.and_eq_true] at h1
      exact h1.2
    simp only [CallEffects.PolyEffect.belowRow, Bool.and_eq_true] at hpb
    obtain ⟨sp, hsp_pe, hsp_ce, hsp_recv, hsp_np, hsp_cbs, hpg⟩ := hsafe.2.2.2.2.2.2.2.1 pe hpolyR
    have hrecvT : sp.receiverless = true := by rw [hsp_recv, hrecv]; rfl
    have hnp_eq : sp.nParams = c.arity := by rw [hsp_np, hilen, hsib]; omega
    intro cbSigs hcb n W heap L comp he hw hh hgo hvalues hpre hsep hce recv args vs hL I hanch hbd hcbOk
    subst hL
    let tail : List Tm := CallArguments.parameters c.arity args ++ vs
    let kLen : Nat := c.arity + c.captures.length + 1
    let slots : List Nat := (List.range kLen).map (· + 1)
    let kPro : ControlFlow.Continuation × Option ControlFlow.Target := (.effect ⟨c.start, some slots⟩, none)
    let E' : List Tm := c.exprs ++ [.undef]
    let K' : List (ControlFlow.Continuation × Option ControlFlow.Target) := c.conts ++ [kPro]
    let G : NormalGraph ι := reassign (RequestJson.graph r.toRequest) η
    let T : Fam := c.row.effect.result (meaning G c.row.result)
      (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) (recv :: tail))
    have hstep1 : Step heap (.goto E' K' c.exprs.length (recv :: tail) .nul comp)
        heap (.frame E' K' .undef (recv :: tail) .nul (.effect ⟨c.start, some slots⟩) none comp) := by
      have he1 : E'[c.exprs.length]? = some .undef := by simp [E']
      have hk1 : K'[c.exprs.length]? = some kPro := by simp [K', ← hclen]
      simpa [instantiate] using Step.gotoEnter (h := heap) (L := recv :: tail) (d := .nul) (comp := comp) he1 hk1
    have hframeRefs : ∀ {m : Nat} {U : WorldT m}, RefsOk U (.goto E' K' c.exprs.length (recv :: tail) .nul comp) →
        RefsOk U (.frame E' K' .undef (recv :: tail) .nul (.effect ⟨c.start, some slots⟩) none comp) := by
      intro m U hr r' hr'
      simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap] at hr'
      rcases hr' with ((⟨e, he', h⟩ | h) | ⟨a, ha', h⟩) | h
      · exact hr r' (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inl ⟨e, he', h⟩))
      · simp at h
      · exact hr r' (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨a, ha', h⟩))
      · exact hr r' (by simp only [refs, refsArgs_eq, List.mem_append]; exact .inr h)
    simp only [exportsEstablished, Bool.and_eq_true, Bool.not_eq_true'] at hx
    obtain ⟨⟨hxn, hxe⟩, hpr⟩ := hx
    refine CallEffects.SafePostExcV.weaken_reached hw hh
      (Q := fun _ _ h' u =>
        (Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
          c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) recv args heap h' ∧
          (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length u) ∧
          (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' u) ∧
          (c.row.effect.schema.normal.freshObjectResult = true → Footprints.FreshObjectAt heap.length u) ∧
          ∀ F ∈ c.row.effect.schema.normal.facts, F.HoldsAt ⟨CallEffects.callEnv recv args, heap⟩ (CallEffects.ensuresEnv u recv args) h') ∧
        CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv recv args) heap h'
          (fun P => pe.ownConfined = true ∧ ∀ j, j < c.captures.length → CallEffects.NoPrivRef P (vs.getD j .nul)))
      (R := fun _ _ h' _ => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
      (by rintro s' s'' u rfl hW' rfl hadm ⟨hp, hint⟩; cases eq_of_heq hW'
          exact ⟨(CallEffects.Effect.exitPostW_iff _ _ _ _ s' s'' u).mpr
            ⟨Exits.exitPost_of_frame hadm hp.1 hxn hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2,
              (fun _ => hp.2.1), (fun _ hpc => by simp [dropReceiver, CallEffects.Effect.preservesClosedPublic, hpolyE] at hpc),
              fun _ h => by simp [dropReceiver, hpr] at h⟩, hint⟩)
      (by rintro s' s'' e rfl hW' rfl hadm hp; cases eq_of_heq hW'
          exact (CallEffects.Effect.exitPostW_iff _ _ _ _ s' s'' e).mpr
            ⟨Exits.exitPost_of_frame (fresh := false) (freshRegion := false) (freshObj := false) (facts := []) hadm hp hxe
              (by simp) (by simp) (by simp) (by simp), (fun hc => by cases hc), (fun hc => by cases hc), fun hc => by cases hc⟩) ?_
    cases n with
    | zero => exact hgo
    | succ n1 =>
      refine ⟨hgo, .inr ⟨trunc n1 (Nat.le_succ n1) W, heap, _, WExt_refl _, WorldAdm_trunc _ hw,
        hstep1, HeapOk_trunc n1 W heap hh, ?_⟩⟩
      have hgo1 : RefsOk (trunc n1 (Nat.le_succ n1) W) (.goto E' K' c.exprs.length (recv :: tail) .nul comp) :=
        RefsOk_trunc (Nat.le_succ n1) hgo
      have hfr1 := hframeRefs hgo1
      cases n1 with
      | zero => exact hfr1
      | succ k =>
        let L' : List Tm := slots.map ((recv :: tail).getD · .nul)
        have hmap : envMap (some slots) (recv :: tail) .nul = (L', recv) := rfl
        have hstep2 : Step heap (.frame E' K' .undef (recv :: tail) .nul (.effect ⟨c.start, some slots⟩) none comp)
            heap (.goto E' K' c.start L' recv comp) := by
          simpa [hmap] using Step.frameEffect (h := heap) (E := E') (K := K') (v := .undef)
            (L := recv :: tail) (d := .nul) (l := ⟨c.start, some slots⟩) (x := none) (comp := comp) rfl
        let W₁ : WorldT (k + 1) := trunc (k + 1) (Nat.le_succ (k + 1)) W
        let W₂ : WorldT k := trunc k (Nat.le_succ k) W₁
        have hW₂ : W₂ = trunc k (by omega) W := trunc_trunc (Nat.le_succ k) (Nat.le_succ (k + 1)) W
        have hw₂ : WorldAdm W₂ := WorldAdm_trunc _ (WorldAdm_trunc _ hw)
        have hh₂ : HeapOk k W₂ heap := HeapOk_trunc k W₁ heap (HeapOk_trunc (k + 1) W heap hh)
        refine ⟨hfr1, .inr ⟨W₂, heap, .goto E' K' c.start L' recv comp, WExt_refl _, hw₂, hstep2, hh₂, ?_⟩⟩
        have hgo₂ : RefsOk W₂ (.goto E' K' c.exprs.length (recv :: tail) .nul comp) :=
          RefsOk_trunc (Nat.le_succ k) hgo1
        have hrefsE' : ∀ e ∈ E', RefsOk W₂ e := (GraphCode.goto_refs hgo₂).1
        have hrefsE : ∀ e ∈ c.exprs, RefsOk W₂ e := fun e he => hrefsE' e (List.mem_append_left _ he)
        have hrefsE₂ : ∀ e ∈ ([.undef] : List Tm), RefsOk W₂ e := fun e he => hrefsE' e (List.mem_append_right _ he)
        have hrefsL : ∀ a ∈ recv :: tail, RefsOk W₂ a := (GraphCode.envOf_refs (GraphCode.goto_refs hgo₂).2).1
        have hrefsNul : RefsOk W₂ .nul := (GraphCode.envOf_refs (GraphCode.goto_refs hgo₂).2).2
        have hmemL' : ∀ x, (x ∈ L' ∨ x = recv) → x ∈ recv :: tail ∨ x = .nul := fun x hx =>
          envMap_mem (m := some slots) (L := recv :: tail) (d := .nul) hx
        have hrefsL' : ∀ a ∈ L', RefsOk W₂ a := fun a ha => by
          rcases hmemL' a (.inl ha) with hm | rfl
          · exact hrefsL a hm
          · exact hrefsNul
        have hrefsRecv : RefsOk W₂ recv := hrefsL recv List.mem_cons_self
        have hgoR : RefsOk W₂ (.goto c.exprs c.conts c.start L' recv comp) := by
          intro r' hr'
          simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap] at hr'
          rcases hr' with (⟨e, he', h⟩ | ⟨a, ha', h⟩) | h
          · exact hrefsE e he' r' h
          · exact hrefsL' a ha' r' h
          · exact hrefsRecv r' h
        have hpwf : pe.wf = true := by
          simp only [CallEffects.Effect.polyWf, hpolyE] at hpolyWf; exact hpolyWf
        simp only [CallEffects.PolyEffect.wf, Bool.and_eq_true] at hpwf
        have hcb_lt_np : ∀ p ∈ sp.cbEntrySlots, p.2 < sp.nParams := by
          intro p hp
          rw [hsp_cbs, hrecv] at hp
          obtain ⟨cb, hcbm, rfl⟩ := List.mem_map.mp hp
          have hcb_ok := List.all_eq_true.mp hpb.2 cb hcbm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb_ok
          simp only [Bool.not_true, Bool.not_false, ↓reduceIte]; omega
        have hscoped_iff : ∀ i, sp.scopedEntrySlots.contains i =
            ((pe.callbacks.filter (·.nonEscaping)).map (·.param + 1)).contains (i + 1) := by
          intro i
          apply Bool.eq_iff_iff.mpr
          simp only [PolyCalls.SelfPoly.scopedEntrySlots, List.contains_iff_mem,
            List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true,
            beq_iff_eq, decide_eq_true_eq]
          constructor
          · rintro ⟨p, ⟨hp, cb, hcbm, ⟨hne, _⟩, hpos⟩, rfl⟩
            rw [hsp_pe] at hcbm
            have hlt := hcb_lt_np p hp
            rcases hpos with hpos | hge
            · rw [hrecvT] at hpos; simp only [↓reduceIte] at hpos
              exact ⟨cb, ⟨hcbm, hne⟩, by omega⟩
            · omega
          · rintro ⟨cb, ⟨hcbm, hne⟩, heq⟩
            refine ⟨(cb.effectVar, cb.param), ⟨?_, cb, by rw [hsp_pe]; exact hcbm, ⟨hne, rfl⟩, .inl (by simp [hrecvT])⟩, by omega⟩
            rw [hsp_cbs, hrecv]; exact List.mem_map.mpr ⟨cb, hcbm, rfl⟩
        have heW₂ : PolyCalls.ScopedEnvOk G ((pe.callbacks.filter (·.nonEscaping)).map (·.param + 1))
            (codeFrame c.arity c.row c.captures none) (envOf (recv :: tail) .nul) k W₂ := by
          rw [hW₂]; exact he.transfer (by omega) (WExt_refl _)
        have he' : PolyCalls.ScopedEnvOk G sp.scopedEntrySlots r.inputs (envOf L' recv) k W₂ := by
          refine ⟨fun i => ?_, fun i A hA => ?_⟩
          · have hget : envOf L' recv i ∈ L' ∨ envOf L' recv i = recv := getD_mem_or L' i recv
            rcases hmemL' _ hget with hm | heq
            · obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hm
              have hsc := he.1 idx
              have hsc' : Scoped 0 ((recv :: tail)[idx]?.getD .nul) := hsc
              rw [hidx] at hsc'; exact hsc'
            · rw [heq]; simp [Scoped]
          · have hi : i < r.inputs.length := (List.getElem?_eq_some_iff.mp hA).1
            have hik : i < kLen := by omega
            rw [dropReceiver_envOf_lt kLen recv tail hik, hscoped_iff i]
            have hcf : (codeFrame c.arity c.row c.captures none)[i + 1]? = some A := by
              simp only [codeFrame, bodyFrame, List.cons_append, List.getElem?_cons_succ]
              rw [← hu.inputs]; exact hA
            exact heW₂.2 (i + 1) A hcf
        have hsep' : HeapSeparation.Holds r.entrySeparation (envOf L' recv) := by
          intro a ha
          obtain ⟨hdle, has, hps⟩ := hu.separation a ha
          have hsa := hsep a ha
          refine ⟨has, fun p hp => ?_⟩
          have hpp := hps p hp
          refine ⟨hpp, fun g hg => ?_⟩
          have hap := (hsa.2 p hp).2 g hg
          have haIdx : r.entrySeparation.depth - 1 - a.slot < kLen := by omega
          have hpIdx : r.entrySeparation.depth - 1 - p.1 < kLen := by omega
          have heqA : envOf L' recv (r.entrySeparation.depth - 1 - a.slot) =
              envOf (recv :: tail) .nul ((receiverSeparation r.entrySeparation).depth - 1 - a.slot) := by
            rw [dropReceiver_envOf_lt kLen recv tail haIdx]; congr 1; simp only [receiverSeparation]; omega
          have heqP : envOf L' recv (r.entrySeparation.depth - 1 - p.1) =
              envOf (recv :: tail) .nul ((receiverSeparation r.entrySeparation).depth - 1 - p.1) := by
            rw [dropReceiver_envOf_lt kLen recv tail hpIdx]; congr 1; simp only [receiverSeparation]; omega
          exact hap.congr heqA heqP
        have hidx' : HeapKnowledge.IndexHolds ⟨envOf L' recv, heap⟩ r.entryIndices (envOf L' recv) heap := by
          refine hu.indices L' recv recv heap fun a ha _ => ?_
          unfold GraphCode.codeEntryIndices at ha
          simp only [hu.spine, ↓reduceIte] at ha
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp ha
          have hF1 : F.toNow.HoldsAt ⟨envOf (recv :: tail) .nul, heap⟩ (envOf (recv :: tail) .nul) heap :=
            (CallEffects.Effect.pre_toNow ⟨envOf (recv :: tail) .nul, heap⟩ _ heap).mp (hpre rfl F hF)
          have hF2 : F.toNow.HoldsAt ⟨envOf (recv :: tail) .nul, heap⟩ (envOf (recv :: L') recv) heap := by
            refine (HeapKnowledge.IndexFact.holdsAt_congr fun s hs => ?_).mp hF1
            have hsl : s ≤ c.arity := CallEffects.Effect.entryBelow_pre (CallEffects.Effect.belowRow_entry hrow) F hF s hs
            cases s with
            | zero => rfl
            | succ j => exact (dropReceiver_envOf_lt kLen recv tail (by omega)).symm
          exact (CallEffects.Effect.pre_toNow ⟨envOf (recv :: tail) .nul, heap⟩ _ heap).mpr hF2
        have hentry' : Verification.TolerantFrames.Target.ScopedEntryHolds G sp.scopedEntrySlots r.inputs r.entrySeparation r.entryIndices (envOf L' recv) k W₂ heap :=
          ⟨he', hsep', hidx', hw₂, hh₂⟩
        have hce' : r.confinedEntry.Holds heap W₂ (envOf L' recv) :=
          EffectSpecCheck.ConfinedEntry.holds_of_shift1 (m := r.inputs.length) hu.confinedBelow
            (fun j hj => dropReceiver_envOf_lt kLen recv tail (by omega))
            (EffectSpecCheck.ConfinedEntry.holds_of_isConfined_eq
              (funext fun l => by simp [W₂, W₁, isConfined, roleAt_trunc]) hce)
        have hgoal : GoalHolds G r.goal (r.goal.argument (envOf L' recv)) = T := by
          rw [hu.goal]; simp only [receiverlessGoal, T]
          rcases hpr : c.row.effect.promise with _ | (p | p)
          · rw [CallEffects.Effect.result_none hpr]; rfl
          · have hp : p < c.arity := by
              have := CallEffects.Effect.entryBelow_promise (CallEffects.Effect.belowRow_entry hrow)
              simp only [CallEffects.Effect.promiseBelow, CallEffects.TypePromise.param, hpr] at this
              exact of_decide_eq_true this
            have harg : envOf L' recv p = envOf (recv :: tail) .nul (1 + p) := by
              rw [dropReceiver_envOf_lt kLen recv tail (by omega), Nat.add_comm]
            simp only [GoalHolds, ControlFlow.Goal.argument, ControlFlow.Goal.slot, CallEffects.Effect.result,
              framePromised, frameOffset, hpr, CallEffects.TypePromise.result, CallEffects.TypePromise.param, harg]
          · have hp : p < c.arity := by
              have := CallEffects.Effect.entryBelow_promise (CallEffects.Effect.belowRow_entry hrow)
              simp only [CallEffects.Effect.promiseBelow, CallEffects.TypePromise.param, hpr] at this
              exact of_decide_eq_true this
            have harg : envOf L' recv p = envOf (recv :: tail) .nul (1 + p) := by
              rw [dropReceiver_envOf_lt kLen recv tail (by omega), Nat.add_comm]
            simp only [GoalHolds, ControlFlow.Goal.argument, ControlFlow.Goal.slot, CallEffects.Effect.result,
              framePromised, frameOffset, hpr, CallEffects.TypePromise.result, CallEffects.TypePromise.param, harg]
        have hconf_eq : CallEffects.WorldPreds.ofWorld W₂ = CallEffects.WorldPreds.ofWorld W := by
          unfold CallEffects.WorldPreds.ofWorld
          congr 1 <;> funext l <;> simp [W₂, W₁, isConfined, isFieldLoc, roleAt_trunc]
        have hmod_eq : ∀ l, (CallEffects.WorldPreds.ofWorld W₂).modLoc l = (CallEffects.WorldPreds.ofWorld W).modLoc l :=
          fun l => by rw [hconf_eq]
        have hself_pos : ∀ x, 1 ≤ x → x ≤ c.arity →
            selfCallEnv sp.receiverless L' recv x = CallEffects.callEnv recv args x := by
          intro x hx1 hx2
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
          simp only [selfCallEnv, hrecvT, ↓reduceIte]
          rw [dropReceiver_envOf_lt kLen recv tail (by omega)]
          exact (CallEffects.callEnv_frame hx2 recv args vs .nul).symm
        have hown_bnd : ∀ l, pe.own.bnd (CallEffects.WorldPreds.ofWorld W₂) (selfCallEnv sp.receiverless L' recv) heap l =
            pe.own.bnd (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv recv args) heap l := by
          intro l; rw [hconf_eq]
          exact effectSpec_bnd_pastReceiver hpb.1.1 hpastOwn hself_pos l
        have hB_bnd : ∀ B ∈ pe.bounds, ∀ h_x l,
            B.bnd (CallEffects.WorldPreds.ofWorld W₂) (selfCallEnv sp.receiverless L' recv) h_x l =
            B.bnd (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv recv args) h_x l := by
          intro B hBm h_x l; rw [hconf_eq]
          exact effectSpec_bnd_pastReceiver (List.all_eq_true.mp hpb.1.2 B hBm)
            (List.all_eq_true.mp hpastBds B hBm) hself_pos l
        have hnoLeak_eq : (fun P => sp.pe.ownConfined = true ∧ ∀ j, PolyCalls.isOwnCaptureSlot sp r.inputs.length j = true →
              CallEffects.NoPrivRef P (envOf L' recv j)) =
            (fun P => pe.ownConfined = true ∧ ∀ j, j < c.captures.length → CallEffects.NoPrivRef P (vs.getD j .nul)) := by
          funext P; apply propext; rw [hsp_pe]; refine and_congr Iff.rfl ⟨fun h j hj => ?_, fun h j hj => ?_⟩
          · have h1 := h (c.arity + j) (by
              simp only [PolyCalls.isOwnCaptureSlot, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true', List.any_eq_false]
              exact ⟨⟨by omega, by omega⟩, fun p hp => by
                simp only [beq_iff_eq]; have := hcb_lt_np p hp; omega⟩)
            rw [dropReceiver_envOf_lt kLen recv tail (by omega)] at h1
            have hlen_p : (recv :: CallArguments.parameters c.arity args).length = 1 + c.arity := by
              simp [parameters_len]; omega
            have hget : envOf (recv :: tail) .nul (c.arity + j + 1) = vs.getD j .nul := by
              have hge : (recv :: CallArguments.parameters c.arity args).length ≤ c.arity + j + 1 := by rw [hlen_p]; omega
              simp only [envOf, tail, List.getD_eq_getElem?_getD]
              have hcons : recv :: (CallArguments.parameters c.arity args ++ vs) =
                  (recv :: CallArguments.parameters c.arity args) ++ vs := rfl
              rw [hcons, List.getElem?_append_right hge, hlen_p]
              congr 2; omega
            rwa [hget] at h1
          · simp only [PolyCalls.isOwnCaptureSlot, Bool.and_eq_true, decide_eq_true_eq] at hj
            obtain ⟨⟨hj1, hj2⟩, _⟩ := hj
            have hj_lt : j < kLen := by omega
            rw [dropReceiver_envOf_lt kLen recv tail hj_lt]
            have hlen_p : (recv :: CallArguments.parameters c.arity args).length = 1 + c.arity := by
              simp [parameters_len]; omega
            have hget : envOf (recv :: tail) .nul (j + 1) = vs.getD (j - c.arity) .nul := by
              have hge : (recv :: CallArguments.parameters c.arity args).length ≤ j + 1 := by rw [hlen_p]; omega
              simp only [envOf, tail, List.getD_eq_getElem?_getD]
              have hcons : recv :: (CallArguments.parameters c.arity args ++ vs) =
                  (recv :: CallArguments.parameters c.arity args) ++ vs := rfl
              rw [hcons, List.getElem?_append_right hge, hlen_p]
              congr 2; omega
            rw [hget]; exact h (j - c.arity) (by omega)
        have harg_slot : ∀ cb ∈ pe.callbacks, envOf L' recv cb.param = args.getD cb.param .undef := by
          intro cb hcbm
          have hcb_ok := List.all_eq_true.mp hpb.2 cb hcbm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb_ok
          rw [dropReceiver_envOf_lt kLen recv tail (by omega)]
          exact (CallEffects.callEnv_frame (by omega : cb.param + 1 ≤ c.arity) recv args vs .nul).symm
        have hin_slot : ∀ cb ∈ pe.callbacks, r.inputs.getD cb.param [] = c.row.arguments.getD cb.param [] := by
          intro cb hcbm
          have hcb_ok := List.all_eq_true.mp hpb.2 cb hcbm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb_ok
          have hlt : cb.param < c.arity := hcb_ok.1
          rw [hu.inputs]
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [List.length_take, Nat.min_eq_left harity]; exact hlt),
            List.getElem?_take_of_lt hlt]
        have hsafe_raw := safePostExcV_grow (Nat.le_refl heap.length)
          (hpg.polySafe c.exprs c.conts hprog.symm η (hadm η) k W₂ heap L' recv comp
            hentry' (by rw [hpub]; trivial) (hsp_ce ▸ hce') (by rw [hu.start]; exact hgoR)
            cbSigs
            (by intro p hp; simp [hsp_cbs, hrecv] at hp
                obtain ⟨cb, hcbm, rfl⟩ := hp; dsimp only; rw [hin_slot cb hcbm]; exact hcb cb hcbm)
            I
            (by intro p hp; simp [hsp_cbs, hrecv] at hp
                obtain ⟨cb, hcbm, rfl⟩ := hp; dsimp only; rw [harg_slot cb hcbm]; exact hanch cb hcbm)
            (by intro idx B hB r_c args_c h₁ h₂ hint hsame hI
                rw [hnoLeak_eq] at hint
                rw [hsp_pe] at hB hint
                have hBm := List.mem_of_getElem? hB
                have hint' := interleaved_congr (fun l _ => hown_bnd l) (fun l _ => hmod_eq l) hint
                have hsame' : B.Same (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv recv args) heap h₁ :=
                  ⟨hsame.1, fun l hl => by rw [← hB_bnd B hBm h₁ l, ← hB_bnd B hBm heap l]; exact hsame.2 l hl⟩
                have hbh := hbd idx B hB r_c args_c h₁ h₂ hint' hsame' hI
                refine ⟨hbh.1, fun l v hv => ?_⟩
                obtain ⟨v', hv', hch⟩ := hbh.2 l v hv
                rw [← hB_bnd B hBm h₁ l] at hch; exact ⟨v', hv', hch⟩)
            (by intro p hp; simp [hsp_cbs, hrecv] at hp
                obtain ⟨cb, hcbm, rfl⟩ := hp
                dsimp only; rw [harg_slot cb hcbm, hnoLeak_eq, hsp_pe]
                intro hne_u hne_n m hm V hW' hadm' h₁ hok₁ hcbR hint hsame r_c hr_v hr_s hr_r args_c ha_v ha_r ha_s hpre_sp
                have hm_lt : m < k + 2 := by omega
                have hW_lt : WExt (trunc m (Nat.le_of_lt hm_lt) W) V := by
                  rw [hW₂, trunc_trunc] at hW'; exact hW'
                have hpre_cb : cb.PreHolds args r_c args_c h₁ := by
                  have h1 := hpre_sp cb (by rw [hsp_pe]; exact hcbm) rfl (.inl (by simp [hrecvT]))
                  have hcb_ok := List.all_eq_true.mp hpb.2 cb hcbm
                  simp only [Bool.and_eq_true] at hcb_ok
                  have hcb_wf := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hpwf.2 cb hcbm)).2
                  exact (PolyCalls.cbPreHoldsEnv_callEnv cb recv args r_c args_c h₁).mp
                    ((PolyCalls.cbPreHoldsEnv_of_env hcb_wf hcb_ok.2 hself_pos).mp h1)
                exact hcbOk cb hcbm hne_u hne_n m hm_lt V hW_lt hadm' h₁ hok₁ hcbR
                  (interleaved_congr (fun l _ => hown_bnd l) (fun l _ => hmod_eq l) hint)
                  (fun B hB =>
                    let hBm := List.mem_of_getElem? hB
                    ⟨(hsame B hB).1, fun l hl => by rw [← hB_bnd B hBm h₁ l, ← hB_bnd B hBm heap l]; exact (hsame B hB).2 l hl⟩)
                  r_c hr_v hr_s hr_r args_c ha_v ha_r ha_s hpre_cb))
        rw [hu.start, hgoal, hnoLeak_eq, hsp_pe] at hsafe_raw
        have hsafe_fin : HeapObservations.SafePostExcV (excOf G) T
            (fun _ _ h' u =>
              (Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
                c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W) recv args heap h' ∧
                (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length u) ∧
                (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' u) ∧
                (c.row.effect.schema.normal.freshObjectResult = true → Footprints.FreshObjectAt heap.length u) ∧
                ∀ F ∈ c.row.effect.schema.normal.facts, F.HoldsAt ⟨CallEffects.callEnv recv args, heap⟩ (CallEffects.ensuresEnv u recv args) h') ∧
              CallEffects.Interleaved pe.own I pe.bounds.length (CallEffects.WorldPreds.ofWorld W) (CallEffects.callEnv recv args) heap h'
                (fun P => pe.ownConfined = true ∧ ∀ j, j < c.captures.length → CallEffects.NoPrivRef P (vs.getD j .nul)))
            (fun _ _ h' _ => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
            k W₂ heap (.goto c.exprs c.conts c.start L' recv comp) := by
          refine HeapObservations.SafePostExcV.weaken (fun _ _ h' u ⟨⟨hint, hens⟩, hlen⟩ => ?_)
            (fun _ _ h' _ ⟨_, hlen⟩ => ?_) hsafe_raw
          · refine ⟨⟨Footprints.Footprint.classBound_sound (by
                show (exitBounds c.row.effect).normal.Holds heap h'
                rw [hnormTop]; exact Footprints.Closed.holds_top.mpr hlen),
              CallEffects.Effect.specHolds_none hspNone _ _ _ _ _,
              by simp [hfr], by simp [hfrReg], by simp [hfrObj], ?_⟩,
              interleaved_congr (fun l _ => hown_bnd l) (fun l _ => hmod_eq l) hint⟩
            by_cases hne : c.row.effect.schema.normal.facts = []
            · simp [hne]
            · have hneR : r.ensures ≠ [] := by
                intro he0; apply hne
                cases hfs : c.row.effect.schema.normal.facts with
                | nil => rfl
                | cons a t =>
                  have huens := hu.ensures; rw [hfs, he0] at huens
                  simp [List.mapM_cons, Option.bind_eq_some_iff] at huens
              intro F hF
              obtain ⟨F', hF'mem, hF'eq⟩ := mapM_some_mem hu.ensures F hF
              have h1' : F.HoldsAt ⟨envOf (recv :: L') recv, heap⟩ (push u (envOf (recv :: L') recv)) h' :=
                (HeapKnowledge.IndexFact.holdsAt_pastReceiver hF'eq L' recv recv u heap h').mp (hens hneR F' hF'mem)
              have h2' : F.HoldsAt ⟨envOf (recv :: tail) .nul, heap⟩ (push u (envOf (recv :: L') recv)) h' := by
                refine (HeapKnowledge.IndexFact.holdsAt_congr_entry (ε := ⟨envOf (recv :: L') recv, heap⟩)
                  (ε' := ⟨envOf (recv :: tail) .nul, heap⟩) rfl fun s hs => ?_).mp h1'
                have hsl := (CallEffects.Effect.belowRow_ensures hrow hF).2 s hs
                cases s with
                | zero => rfl
                | succ j => exact dropReceiver_envOf_lt kLen recv tail (by omega)
              have h3' : F.HoldsAt ⟨envOf (recv :: tail) .nul, heap⟩ (push u (envOf (recv :: tail) .nul)) h' := by
                refine (HeapKnowledge.IndexFact.holdsAt_congr fun s hs => ?_).mp h2'
                have hsl := (CallEffects.Effect.belowRow_ensures hrow hF).1 s hs
                rcases s with _ | _ | j
                · rfl
                · rfl
                · exact dropReceiver_envOf_lt kLen recv tail (by omega)
              exact (CallEffects.Effect.ensures_frame (CallEffects.Effect.belowRow_ensures hrow hF).1
                (CallEffects.Effect.belowRow_ensures hrow hF).2 u recv args vs .nul heap h').mpr h3'
          · exact Footprints.Footprint.classBound_sound (by
              show (exitBounds c.row.effect).exceptional.Holds heap h'
              rw [hexcTop]; exact Footprints.Closed.holds_top.mpr hlen)
        exact safePostExcV_prefix .goto hrefsE₂ hsafe_fin
  | none =>
  have hpolyR : r.poly = none := by
    rcases hu.bound with ⟨_, hp, _⟩ | ⟨_, _, _, _, hp, _⟩ | ⟨_, _, _, _, hp, _⟩ | ⟨_, _, hp, _⟩
    · exact hp
    · exact hp
    · exact hp
    · rw [hp] at hpolyE; cases hpolyE
  intro n W heap L comp he hw hh hgo hvalues hpre hsep hce recv args hframe
  obtain ⟨pre, vs, hpl, rfl⟩ := hframe
  have hpre0 : pre = [] := List.eq_nil_of_length_eq_zero (by simpa [frameOffset] using hpl)
  subst hpre0
  simp only [List.nil_append] at he hgo hvalues hpre hsep hce ⊢
  let tail : List Tm := CallArguments.parameters c.arity args ++ vs
  let kLen : Nat := c.arity + c.captures.length + 1
  let slots : List Nat := (List.range kLen).map (· + 1)
  let kPro : ControlFlow.Continuation × Option ControlFlow.Target := (.effect ⟨c.start, some slots⟩, none)
  let E' : List Tm := c.exprs ++ [.undef]
  let K' : List (ControlFlow.Continuation × Option ControlFlow.Target) := c.conts ++ [kPro]
  let G : NormalGraph ι := reassign (RequestJson.graph r.toRequest) η
  let T : Fam := c.row.effect.result (meaning G c.row.result)
    (framePromised c.row.effect (frameOffset (none : Option (Ty ι))) (recv :: tail))
  have hE' : E' = (dropReceiver c).exprs := rfl
  have hK' : K' = (dropReceiver c).conts := rfl
  refine exportsEstablished_frame_spec_soundV hx hw hh ?_
  -- Step through the prologue's two transitions (`gotoEnter`, `frameEffect`).
  have hstep1 : Step heap (.goto E' K' c.exprs.length (recv :: tail) .nul comp)
      heap (.frame E' K' .undef (recv :: tail) .nul (.effect ⟨c.start, some slots⟩) none comp) := by
    have he1 : E'[c.exprs.length]? = some .undef := by
      simp [E']
    have hk1 : K'[c.exprs.length]? = some kPro := by
      simp [K', ← hclen]
    simpa [instantiate] using Step.gotoEnter (h := heap) (L := recv :: tail) (d := .nul) (comp := comp) he1 hk1
  have hframeRefs : ∀ {m : Nat} {U : WorldT m}, RefsOk U (.goto E' K' c.exprs.length (recv :: tail) .nul comp) →
      RefsOk U (.frame E' K' .undef (recv :: tail) .nul (.effect ⟨c.start, some slots⟩) none comp) := by
    intro m U hr r' hr'
    simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap] at hr'
    rcases hr' with ((⟨e, he', h⟩ | h) | ⟨a, ha', h⟩) | h
    · exact hr r' (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inl ⟨e, he', h⟩))
    · simp at h
    · exact hr r' (by simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨a, ha', h⟩))
    · exact hr r' (by simp only [refs, refsArgs_eq, List.mem_append]; exact .inr h)
  cases n with
  | zero => exact hgo
  | succ n1 =>
    refine ⟨hgo, .inr ⟨trunc n1 (Nat.le_succ n1) W, heap, _, WExt_refl _, WorldAdm_trunc _ hw,
      hstep1, HeapOk_trunc n1 W heap hh, ?_⟩⟩
    have hgo1 : RefsOk (trunc n1 (Nat.le_succ n1) W) (.goto E' K' c.exprs.length (recv :: tail) .nul comp) :=
      RefsOk_trunc (Nat.le_succ n1) hgo
    have hfr1 := hframeRefs hgo1
    cases n1 with
    | zero => exact hfr1
    | succ k =>
      let L' : List Tm := slots.map ((recv :: tail).getD · .nul)
      have hmap : envMap (some slots) (recv :: tail) .nul = (L', recv) := rfl
      have hstep2 : Step heap (.frame E' K' .undef (recv :: tail) .nul (.effect ⟨c.start, some slots⟩) none comp)
          heap (.goto E' K' c.start L' recv comp) := by
        simpa [hmap] using Step.frameEffect (h := heap) (E := E') (K := K') (v := .undef)
          (L := recv :: tail) (d := .nul) (l := ⟨c.start, some slots⟩) (x := none) (comp := comp) rfl
      let W₁ : WorldT (k + 1) := trunc (k + 1) (Nat.le_succ (k + 1)) W
      let W₂ : WorldT k := trunc k (Nat.le_succ k) W₁
      have hW₂ : W₂ = trunc k (by omega) W := trunc_trunc (Nat.le_succ k) (Nat.le_succ (k + 1)) W
      have hw₂ : WorldAdm W₂ := WorldAdm_trunc _ (WorldAdm_trunc _ hw)
      have hh₂ : HeapOk k W₂ heap := HeapOk_trunc k W₁ heap (HeapOk_trunc (k + 1) W heap hh)
      refine ⟨hfr1, .inr ⟨W₂, heap, .goto E' K' c.start L' recv comp, WExt_refl _, hw₂, hstep2, hh₂, ?_⟩⟩
      -- Establish the entry premises of the receiverless request `r` at `(k, W₂, heap, envOf L' recv)`.
      have hgo₂ : RefsOk W₂ (.goto E' K' c.exprs.length (recv :: tail) .nul comp) :=
        RefsOk_trunc (Nat.le_succ k) hgo1
      have hrefsE' : ∀ e ∈ E', RefsOk W₂ e := (GraphCode.goto_refs hgo₂).1
      have hrefsE : ∀ e ∈ c.exprs, RefsOk W₂ e := fun e he => hrefsE' e (List.mem_append_left _ he)
      have hrefsE₂ : ∀ e ∈ ([.undef] : List Tm), RefsOk W₂ e := fun e he => hrefsE' e (List.mem_append_right _ he)
      have hrefsL : ∀ a ∈ recv :: tail, RefsOk W₂ a := (GraphCode.envOf_refs (GraphCode.goto_refs hgo₂).2).1
      have hrefsNul : RefsOk W₂ .nul := (GraphCode.envOf_refs (GraphCode.goto_refs hgo₂).2).2
      have hmemL' : ∀ x, (x ∈ L' ∨ x = recv) → x ∈ recv :: tail ∨ x = .nul := fun x hx =>
        envMap_mem (m := some slots) (L := recv :: tail) (d := .nul) hx
      have hvals' : ∀ v ∈ L', isVal v = true := fun v hv => by
        rcases hmemL' v (.inl hv) with hm | rfl
        · exact hvalues v hm
        · rfl
      have hvalRecv : isVal recv = true := hvalues recv List.mem_cons_self
      have hrefsL' : ∀ a ∈ L', RefsOk W₂ a := fun a ha => by
        rcases hmemL' a (.inl ha) with hm | rfl
        · exact hrefsL a hm
        · exact hrefsNul
      have hrefsRecv : RefsOk W₂ recv := hrefsL recv List.mem_cons_self
      have hroots' : RootsOk W₂ (envOf L' recv) := GraphCode.envOf_refs_of hrefsL' hrefsRecv
      have hgoR : RefsOk W₂ (.goto c.exprs c.conts c.start L' recv comp) := by
        intro r' hr'
        simp only [refs, refsArgs_eq, List.mem_append, List.mem_flatMap] at hr'
        rcases hr' with (⟨e, he', h⟩ | ⟨a, ha', h⟩) | h
        · exact hrefsE e he' r' h
        · exact hrefsL' a ha' r' h
        · exact hrefsRecv r' h
      have heW₂ : EnvOk G (codeFrame c.arity c.row c.captures none) (envOf (recv :: tail) .nul) k W₂ := by
        rw [hW₂]
        exact he.transfer k (by omega) (trunc k (by omega) W) (WExt_refl _)
      have he' : EnvOk G r.inputs (envOf L' recv) k W₂ := by
        refine ⟨fun i => ?_, fun i A hA => ?_⟩
        · have hget : envOf L' recv i ∈ L' ∨ envOf L' recv i = recv := getD_mem_or L' i recv
          rcases hmemL' _ hget with hm | heq
          · obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hm
            have hsc := he.1 idx
            have hsc' : Scoped 0 ((recv :: tail)[idx]?.getD .nul) := hsc
            rw [hidx] at hsc'
            exact hsc'
          · rw [heq]; simp [Scoped]
        · have hi : i < r.inputs.length := (List.getElem?_eq_some_iff.mp hA).1
          have hik : i < kLen := by omega
          rw [dropReceiver_envOf_lt kLen recv tail hik]
          have hcf : (codeFrame c.arity c.row c.captures none)[i + 1]? = some A := by
            simp only [codeFrame, bodyFrame, List.cons_append, List.getElem?_cons_succ]
            rw [← hu.inputs]; exact hA
          exact heW₂.2 (i + 1) A hcf
      have hsep' : HeapSeparation.Holds r.entrySeparation (envOf L' recv) := by
        intro a ha
        obtain ⟨hdle, has, hps⟩ := hu.separation a ha
        have hsa := hsep a ha
        refine ⟨has, fun p hp => ?_⟩
        have hpp := hps p hp
        refine ⟨hpp, fun g hg => ?_⟩
        have hap := (hsa.2 p hp).2 g hg
        have haIdx : r.entrySeparation.depth - 1 - a.slot < kLen := by omega
        have hpIdx : r.entrySeparation.depth - 1 - p.1 < kLen := by omega
        have heqA : envOf L' recv (r.entrySeparation.depth - 1 - a.slot) =
            envOf (recv :: tail) .nul ((receiverSeparation r.entrySeparation).depth - 1 - a.slot) := by
          rw [dropReceiver_envOf_lt kLen recv tail haIdx]
          congr 1; simp only [receiverSeparation]; omega
        have heqP : envOf L' recv (r.entrySeparation.depth - 1 - p.1) =
            envOf (recv :: tail) .nul ((receiverSeparation r.entrySeparation).depth - 1 - p.1) := by
          rw [dropReceiver_envOf_lt kLen recv tail hpIdx]
          congr 1; simp only [receiverSeparation]; omega
        exact hap.congr heqA heqP
      have hidx' : HeapKnowledge.IndexHolds ⟨envOf L' recv, heap⟩ r.entryIndices (envOf L' recv) heap := by
        refine hu.indices L' recv recv heap fun a ha _ => ?_
        unfold GraphCode.codeEntryIndices at ha
        simp only [hu.spine, ↓reduceIte] at ha
        obtain ⟨F, hF, rfl⟩ := List.mem_map.mp ha
        have hF1 : F.toNow.HoldsAt ⟨envOf (recv :: tail) .nul, heap⟩ (envOf (recv :: tail) .nul) heap :=
          (CallEffects.Effect.pre_toNow ⟨envOf (recv :: tail) .nul, heap⟩ _ heap).mp (hpre rfl F hF)
        have hF2 : F.toNow.HoldsAt ⟨envOf (recv :: tail) .nul, heap⟩ (envOf (recv :: L') recv) heap := by
          refine (HeapKnowledge.IndexFact.holdsAt_congr fun s hs => ?_).mp hF1
          have hsl : s ≤ c.arity := CallEffects.Effect.entryBelow_pre (CallEffects.Effect.belowRow_entry hrow) F hF s hs
          cases s with
          | zero => rfl
          | succ j => exact (dropReceiver_envOf_lt kLen recv tail (by omega)).symm
        exact (CallEffects.Effect.pre_toNow ⟨envOf (recv :: tail) .nul, heap⟩ _ heap).mpr hF2
      have hentry' : EntryHolds G r.inputs r.entrySeparation r.entryIndices (envOf L' recv) k W₂ heap :=
        ⟨he', hsep', hidx', hw₂, hh₂⟩
      have hce' : r.confinedEntry.HoldsAlways heap W₂ (envOf L' recv) :=
        EffectSpecCheck.ConfinedEntry.holdsAlways_of_shift1 (m := r.inputs.length) hu.confinedBelow
          (fun j hj => dropReceiver_envOf_lt kLen recv tail (by omega))
          ⟨EffectSpecCheck.ConfinedEntry.holds_of_isConfined_eq
             (funext fun l => by simp [W₂, W₁, isConfined, roleAt_trunc]) hce.1,
           fun {j} hj W' h' hW' hok' =>
             hce.2 (by omega) W' h' (by rw [hW₂, trunc_trunc] at hW'; exact hW') hok'⟩
      have hgoal : GoalHolds G r.goal (r.goal.argument (envOf L' recv)) = T := by
        rw [hu.goal]
        simp only [receiverlessGoal, T]
        rcases hpr : c.row.effect.promise with _ | (p | p)
        · rw [CallEffects.Effect.result_none hpr]; rfl
        · have hp : p < c.arity := by
            have := CallEffects.Effect.entryBelow_promise (CallEffects.Effect.belowRow_entry hrow)
            simp only [CallEffects.Effect.promiseBelow, CallEffects.TypePromise.param, hpr] at this
            exact of_decide_eq_true this
          have harg : envOf L' recv p = envOf (recv :: tail) .nul (1 + p) := by
            rw [dropReceiver_envOf_lt kLen recv tail (by omega), Nat.add_comm]
          simp only [GoalHolds, ControlFlow.Goal.argument, ControlFlow.Goal.slot, CallEffects.Effect.result,
            framePromised, frameOffset, hpr, CallEffects.TypePromise.result, CallEffects.TypePromise.param, harg]
        · have hp : p < c.arity := by
            have := CallEffects.Effect.entryBelow_promise (CallEffects.Effect.belowRow_entry hrow)
            simp only [CallEffects.Effect.promiseBelow, CallEffects.TypePromise.param, hpr] at this
            exact of_decide_eq_true this
          have harg : envOf L' recv p = envOf (recv :: tail) .nul (1 + p) := by
            rw [dropReceiver_envOf_lt kLen recv tail (by omega), Nat.add_comm]
          simp only [GoalHolds, ControlFlow.Goal.argument, ControlFlow.Goal.slot, CallEffects.Effect.result,
            framePromised, frameOffset, hpr, CallEffects.TypePromise.result, CallEffects.TypePromise.param, harg]
      -- Run `r` from `(k, W₂, heap, L', recv)` via its closed bound, regional bound, or `EffectSpec`.
      have hrunR : HeapObservations.SafePostExc (excOf G) T
          (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
            c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W₂) recv args heap h' ∧
            (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
            (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v) ∧
            (c.row.effect.schema.normal.freshObjectResult = true → Footprints.FreshObjectAt heap.length v))
          (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
          k W₂ heap (.goto c.exprs c.conts c.start L' recv comp) := by
        rcases hu.bound with ⟨hclosed, _, hspNone, _, hfrReg, hfrObj⟩ | hreg | hspec | hpolyB
        · have hrun := codeRun_of_clauses (G := RequestJson.graph r.toRequest) (c := c)
            (inputs := r.inputs) (sep := r.entrySeparation) (indices := r.entryIndices) (goal := r.goal) (comp := comp)
            (fun η' n' W' h' ρ' he' _ hρ' => by
              have := hsafe.1 hpolyR η' (hadm η') n' W' h' ρ' he' (by rw [hpub]; trivial) hρ'
              rw [hprog, hu.start] at this
              exact this)
            (requestBound_of_footprint hsafe.2.1 hpub hclosed hgoto)
            η k W₂ heap L' recv hentry' hgoR hvals' hvalRecv
          rw [hgoal] at hrun
          have hrun1 : HeapObservations.SafePostExc (excOf G) T
              (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
                c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W₂) recv args heap h' ∧
                (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
                (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v))
              (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
              k W₂ heap (.goto c.exprs c.conts c.start L' recv comp) := by
            cases hfr : c.row.effect.schema.normal.freshRegionResult with
            | false =>
              exact HeapObservations.SafePostExc.weaken
                (fun _ _ hq => ⟨Footprints.Footprint.classBound_sound hq.1, CallEffects.Effect.specHolds_none hspNone _ _ _ _ _,
                  hq.2, fun h => by cases h⟩)
                (fun _ hq => Footprints.Footprint.classBound_sound hq) hrun
            | true =>
              have hreg := (HeapObservations.SafePostExcW.goto_comp_iff r.comp comp).mp
                (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.1.2.1 (hfrReg hfr) η k W₂ heap L' recv hentry' (by rw [hpub]; trivial) hce' hroots')
              rw [hgoal] at hreg
              exact HeapObservations.SafePostExc.weaken
                (fun _ _ hq => ⟨Footprints.Footprint.classBound_sound hq.1.1, CallEffects.Effect.specHolds_none hspNone _ _ _ _ _,
                  hq.1.2, fun _ => hq.2⟩)
                (fun _ hq => Footprints.Footprint.classBound_sound hq) (safePostExc_and_right hrun hreg)
          cases hfo : c.row.effect.schema.normal.freshObjectResult with
          | false =>
            exact HeapObservations.SafePostExc.weaken
              (fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, fun h => by cases h⟩)
              (fun _ h => h) hrun1
          | true =>
            have hobj := (HeapObservations.SafePostExcW.goto_comp_iff r.comp comp).mp
              (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.1.2.2 (hfrObj hfo) η k W₂ heap L' recv hentry' (by rw [hpub]; trivial) hce' hroots')
            rw [hgoal] at hobj
            exact HeapObservations.SafePostExc.weaken
              (fun _ _ hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2, fun _ => hq.2⟩)
              (fun _ h => h) (safePostExc_and_right hrun1 hobj)
        · obtain ⟨Φ, qregs, regs, hrg, _, hspNone, _, hfr, hfrReg, hfrObj, hregs, hnorm, hexc⟩ := hreg
          simp only [↓reduceIte] at hregs
          have hpos : ∀ g ∈ regs, g.allFields = false → g.position ≤ c.arity := by
            intro g hg hga
            have hsb := CallEffects.Effect.schema_belowRow hrow
            simp only [CallEffects.Exits.belowRow, CallEffects.ExitSchema.belowRow, Bool.and_eq_true] at hsb
            have hsc := List.all_eq_true.mp hsb.1.2.1.1 g.entry
              (by rw [hnorm]; exact List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
            have hlt : g.position < c.arity + 1 := by
              cases hgc : g.cells with
              | true => simpa [Footprints.ArgumentSpineRegion.entry, hga, hgc, Parity.regionRoots] using hsc
              | false =>
                cases hgk : g.key <;>
                  simpa [Footprints.ArgumentSpineRegion.entry, hga, hgc, hgk, Parity.regionRoots] using hsc
            omega
          have hregRun := SafePostExc.grow (Nat.le_refl heap.length)
            ((HeapObservations.SafePostExcW.goto_comp_iff r.comp comp).mp
              (by rw [← hgoto]; exact hsafe.2.2.2.1 Φ qregs hrg η k W₂ heap L' recv hentry' (by rw [hpub]; trivial) hroots'))
          rw [hgoal] at hregRun
          have htransfer : ∀ h', Footprints.ArgumentSpineRegionsWithin Φ qregs (envOf L' recv) heap h' →
              Footprints.Post (Φ.fp ++ regs.map Footprints.ArgumentSpineRegion.entry) (CallEffects.callEnv recv args) heap h' := by
            intro h' hw'
            refine Footprints.ArgumentSpineRegionsWithin.iff_post.mp
              (Footprints.ArgumentSpineRegionsWithin.of_env (fun g' hg' => ?_) hw')
            obtain ⟨g, hg, hfg⟩ := mapM_mem_orig hregs g' hg'
            unfold Footprints.ArgumentSpineRegion.pastReceiver at hfg
            split at hfg
            · rename_i hga
              simp only [Option.some.injEq] at hfg
              subst hfg
              exact ⟨g, hg, rfl, rfl, rfl, rfl, rfl, fun hfalse => by rw [hga] at hfalse; cases hfalse⟩
            · rename_i hga
              simp only [Bool.not_eq_true] at hga
              split at hfg
              · cases hfg
              · rename_i hne0
                simp only [Option.some.injEq] at hfg
                subst hfg
                refine ⟨g, hg, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
                have hle := hpos g hg hga
                have h1 := CallEffects.callEnv_frame hle recv args vs .nul
                have h2 := dropReceiver_envOf_lt kLen recv tail (i := g.position - 1) (by omega)
                have hadd : g.position - 1 + 1 = g.position := by omega
                rw [hadd] at h2
                exact h1.trans h2.symm
          refine HeapObservations.SafePostExc.weaken (fun h' _ hq => ?_) (fun h' hq => ?_) hregRun
          · exact ⟨by rw [hnorm]; exact htransfer h' hq.1, CallEffects.Effect.specHolds_none hspNone _ _ _ _ _,
              by simp [hfr], by simp [hfrReg], by simp [hfrObj]⟩
          · rcases hexc with htop | ⟨hot, hframeExc⟩
            · rw [htop]
              exact Footprints.Footprint.classBound_sound (show Parity.topEffect.classBound.Holds heap h' from Footprints.Closed.holds_top.mpr hq.2)
            · rw [hframeExc]; exact htransfer h' (hq.1 hot)
        · obtain ⟨qsp, qot, esp, hspR, _, hspE, _, hfr, hfrReg, hfrObj, hspPast, hnormTop, hexcTop⟩ := hspec
          simp only [↓reduceIte] at hspPast
          have hspBelow : esp.belowRow c.arity = true := by
            have hsb := CallEffects.Effect.belowRow_spec hrow
            simpa [CallEffects.Effect.specBelow, hspE] using hsb
          have hspRun := SafePostExc.grow (Nat.le_refl heap.length)
            ((HeapObservations.SafePostExcW.goto_comp_iff r.comp comp).mp
              (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.1.1 qsp qot hspR η k W₂ heap L' recv hentry' (by rw [hpub]; trivial) hce' hroots'))
          rw [hgoal] at hspRun
          have hbase0 : HeapObservations.SafePostExc (excOf G) T
              (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
                c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W₂) recv args heap h' ∧
                (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v))
              (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
              k W₂ heap (.goto c.exprs c.conts c.start L' recv comp) := by
            refine HeapObservations.SafePostExc.weaken (fun h' _ hq => ?_) (fun h' hq => ?_) hspRun
            · refine ⟨Footprints.Footprint.classBound_sound (by
                show (exitBounds c.row.effect).normal.Holds heap h'
                rw [hnormTop]; exact Footprints.Closed.holds_top.mpr hq.2), ?_, by simp [hfr]⟩
              simp only [CallEffects.Effect.specHolds, hspE]
              intro sp hspEq; cases hspEq
              have h1 : esp.Holds (CallEffects.WorldPreds.ofWorld W₂) (envOf (recv :: L') recv) heap h' :=
                EffectJson.effectSpec_holds_pastReceiver hspPast (fun _ => rfl) hq.1
              have h2 : esp.Holds (CallEffects.WorldPreds.ofWorld W₂) (envOf (recv :: tail) .nul) heap h' :=
                EffectJson.effectSpec_holds_of_env hspBelow (fun s hs => by
                  cases s with
                  | zero => rfl
                  | succ j => exact dropReceiver_envOf_lt kLen recv tail (by omega)) h1
              exact EffectJson.effectSpec_holds_of_env hspBelow
                (fun s hs => (CallEffects.callEnv_frame hs recv args vs .nul).symm) h2
            · exact Footprints.Footprint.classBound_sound (by
                show (exitBounds c.row.effect).exceptional.Holds heap h'
                rw [hexcTop]; exact Footprints.Closed.holds_top.mpr hq.2)
          have hbase1 : HeapObservations.SafePostExc (excOf G) T
              (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
                c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W₂) recv args heap h' ∧
                (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
                (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v))
              (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
              k W₂ heap (.goto c.exprs c.conts c.start L' recv comp) := by
            cases hfrR : c.row.effect.schema.normal.freshRegionResult with
            | false =>
              exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2, fun h => by cases h⟩)
                (fun _ h => h) hbase0
            | true =>
              have hreg := (HeapObservations.SafePostExcW.goto_comp_iff r.comp comp).mp
                (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.1.2.1 (hfrReg hfrR) η k W₂ heap L' recv hentry' (by rw [hpub]; trivial) hce' hroots')
              rw [hgoal] at hreg
              exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2, fun _ => hq.2⟩)
                (fun _ h => h) (safePostExc_and_right hbase0 hreg)
          cases hfoR : c.row.effect.schema.normal.freshObjectResult with
          | false =>
            exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, fun h => by cases h⟩)
              (fun _ h => h) hbase1
          | true =>
            have hobj := (HeapObservations.SafePostExcW.goto_comp_iff r.comp comp).mp
              (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.1.2.2 (hfrObj hfoR) η k W₂ heap L' recv hentry' (by rw [hpub]; trivial) hce' hroots')
            rw [hgoal] at hobj
            exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2, fun _ => hq.2⟩)
              (fun _ h => h) (safePostExc_and_right hbase1 hobj)
        · obtain ⟨_, _, hp, _⟩ := hpolyB
          rw [hp] at hpolyE; cases hpolyE
      have hfullR : HeapObservations.SafePostExc (excOf G) T
          (fun h' v => Footprints.Post c.row.effect.schema.normal.frame (CallEffects.callEnv recv args) heap h' ∧
            c.row.effect.specHolds (CallEffects.WorldPreds.ofWorld W₂) recv args heap h' ∧
            (c.row.effect.schema.normal.freshResult = true → Footprints.FreshAt heap.length v) ∧
            (c.row.effect.schema.normal.freshRegionResult = true → Footprints.FreshRegionAt heap.length h' v) ∧
            (c.row.effect.schema.normal.freshObjectResult = true → Footprints.FreshObjectAt heap.length v) ∧
            ∀ F ∈ c.row.effect.schema.normal.facts,
              F.HoldsAt ⟨CallEffects.callEnv recv args, heap⟩ (CallEffects.ensuresEnv v recv args) h')
          (fun h' => Footprints.Post c.row.effect.schema.exceptional.frame (CallEffects.callEnv recv args) heap h')
          k W₂ heap (.goto c.exprs c.conts c.start L' recv comp) := by
        by_cases hne : c.row.effect.schema.normal.facts = []
        · exact HeapObservations.SafePostExc.weaken (fun _ _ hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, by simp [hne]⟩)
            (fun _ h => h) hrunR
        · have hneR : r.ensures ≠ [] := by
            intro he0
            apply hne
            cases hfs : c.row.effect.schema.normal.facts with
            | nil => rfl
            | cons a t =>
              have huens := hu.ensures
              rw [hfs, he0] at huens
              simp [List.mapM_cons, Option.bind_eq_some_iff] at huens
          have hens := hsafe.2.2.1 hpolyR hneR η k W₂ heap L' recv hentry' (by rw [hpub]; trivial) hroots'
          rw [hgoto, hgoal] at hens
          replace hens := (HeapObservations.SafePostW.goto_comp_iff r.comp comp).mp hens
          refine HeapObservations.SafePostExc.weaken (fun h' v hq => ?_) (fun _ h => h) (safePostExc_and hrunR hens)
          obtain ⟨⟨h1, h2, h3, h4, h5⟩, hq⟩ := hq
          refine ⟨h1, h2, h3, h4, h5, fun F hF => ?_⟩
          obtain ⟨F', hF'mem, hF'eq⟩ := mapM_some_mem hu.ensures F hF
          have h1' : F.HoldsAt ⟨envOf (recv :: L') recv, heap⟩ (push v (envOf (recv :: L') recv)) h' :=
            (HeapKnowledge.IndexFact.holdsAt_pastReceiver hF'eq L' recv recv v heap h').mp (hq F' hF'mem)
          have h2' : F.HoldsAt ⟨envOf (recv :: tail) .nul, heap⟩ (push v (envOf (recv :: L') recv)) h' := by
            refine (HeapKnowledge.IndexFact.holdsAt_congr_entry (ε := ⟨envOf (recv :: L') recv, heap⟩)
              (ε' := ⟨envOf (recv :: tail) .nul, heap⟩) rfl fun s hs => ?_).mp h1'
            have hsl := (CallEffects.Effect.belowRow_ensures hrow hF).2 s hs
            cases s with
            | zero => rfl
            | succ j => exact dropReceiver_envOf_lt kLen recv tail (by omega)
          have h3' : F.HoldsAt ⟨envOf (recv :: tail) .nul, heap⟩ (push v (envOf (recv :: tail) .nul)) h' := by
            refine (HeapKnowledge.IndexFact.holdsAt_congr fun s hs => ?_).mp h2'
            have hsl := (CallEffects.Effect.belowRow_ensures hrow hF).1 s hs
            rcases s with _ | _ | j
            · rfl
            · rfl
            · exact dropReceiver_envOf_lt kLen recv tail (by omega)
          exact (CallEffects.Effect.ensures_frame (CallEffects.Effect.belowRow_ensures hrow hF).1
            (CallEffects.Effect.belowRow_ensures hrow hF).2 v recv args vs .nul heap h').mpr h3'
      have hconf_eq : CallEffects.WorldPreds.ofWorld W₂ = CallEffects.WorldPreds.ofWorld W := by
        unfold CallEffects.WorldPreds.ofWorld
        congr 1 <;> funext l <;> simp [W₂, W₁, isConfined, isFieldLoc, roleAt_trunc]
      rw [hconf_eq] at hfullR
      cases hpp : c.row.effect.preservesPublic with
      | false =>
        have hpcpF := preservesClosedPublic_false_of_established hx hpp
        exact safePostExcV_prefix .goto hrefsE₂
          (HeapObservations.SafePostExcV.weaken
            (fun _ _ _ _ hf => ⟨hf.1, hf.2.1, (fun h => by rw [hpcpF] at h; cases h), hf.2.2⟩)
            (fun _ _ _ _ h => h) (HeapObservations.SafePostExcV.iff_lift.mpr hfullR))
      | true =>
        obtain ⟨hppR, hsib⟩ := hu.preservesPublic hpp
        have hnp : r.inputs.length - r.siblings.length = c.arity := by
          rw [hu.inputs, hsib]
          simp only [List.length_append, List.length_take, Nat.min_eq_left harity]; omega
        have hpubV := (HeapObservations.SafePostExcV.goto_comp_iff r.comp comp).mp
          (by rw [← hgoto]; exact hsafe.2.2.2.2.2.2.2.2 hppR η k W₂ heap L' recv hentry' (by rw [hpub]; trivial) hce'.1 hroots')
        rw [hgoal, hnp] at hpubV
        exact safePostExcV_prefix .goto hrefsE₂
          (HeapObservations.SafePostExcV.weaken
            (fun _ _ _ _ ⟨hpv, hf⟩ =>
              ⟨hf.1, hf.2.1,
                fun _ Cl₀ hcl₀ _ hargs =>
                  have hcl₂ : ModuleOwnership.ClosedPublic W₂ heap Cl₀ :=
                    (ModuleOwnership.ClosedPublic.trunc (Nat.le_succ k)).mpr
                      ((ModuleOwnership.ClosedPublic.trunc (Nat.le_succ (k + 1))).mpr hcl₀)
                  hpv Cl₀ hcl₂ fun i hi => by
                    rw [dropReceiver_envOf_lt kLen recv tail (by omega)]
                    have hlen : i < (CallArguments.parameters c.arity args).length := by
                      rw [parameters_length]; exact hi
                    simpa [tail, envOf, List.getD_eq_getElem?_getD, List.getElem?_append, hlen] using directIn_callParams hargs i hi,
                hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩)
            (fun _ _ _ _ ⟨_, hre⟩ => hre) (safePostExcV_and_exc hpubV hfullR))

/-! ## The module's environment meets every closed unit's interface -/

section
variable {ι U : Type}

/-- **A function's frames meet its separation** (`CapturesApart`): every
frame a call of its closure enters at any depth of the module's environment,
whatever the receiver, the actuals and what follows the captures, meets the
separation of its code. The separation names the frame's module cells alone
(`moduleCellSeparation`), so it is a fact of the captured values. -/
def CapturesApart (code : U → ModuleCode ι U) (u : U) : Prop :=
  ∀ (f : U → Tm) (i : Nat) (r : Tm) (args more : List Tm),
    HeapSeparation.Holds (code u).sep
      (envOf (r :: CallArguments.parameters (code u).arity args ++ ((code u).captured f i ++ more)) .nul)

/-- **A function's frames meet its confined-entry seed** (`CapturesConfined`):
every frame a call of its closure enters at any depth of the module's
environment, in any world above `W₀` and heap typed by it, satisfies the
function's `ConfinedEntry`. Holds trivially when `(code u).confined = {}`. -/
def CapturesConfined (code : U → ModuleCode ι U) {N : Nat} (W₀ : WorldT N) (u : U) : Prop :=
  ∀ (f : U → Tm) (i j : Nat) (U : WorldT j) (heap : Heap) (r : Tm) (args more : List Tm),
    Above W₀ U → HeapOk j U heap →
    (code u).confined.Holds heap U
      (envOf (r :: CallArguments.parameters (code u).arity args ++ ((code u).captured f i ++ more)) .nul)

/-- **What a unit of the module must meet to be realized**: its interface
`iface u` presents one clause of signatures `L` and variadic signatures `Sg`
which its code offers, kind included (`CodeOffers`, `KindOffers`); each of its
captures is a slot; each linked capture is read at its callee's interface
and its callee is in the set (`S`): the slot agreement; and each outside
capture's value at each depth meets its type at every budget up to that
depth in every world above the base world `W₀` (`Above`): the
contract of the import, host value, stand-in or module value it holds; its
frames meet its separation (`CapturesApart`); and its frames meet its
confined-entry seed (`CapturesConfined`). -/
def Realizes (G : NormalGraph ι) (code : U → ModuleCode ι U) (iface : U → Ty ι) (S : U → Prop) {N : Nat}
    (W₀ : WorldT N) (u : U) : Prop :=
  ∃ (L : List (CallEffects.Arrow (Ty ι))) (Sg : List (CallEffects.RestArrow (Ty ι))),
    Represents G (iface u) (.arrs L Sg) ∧ KindOffers G (code u).kind L Sg ∧
    RowOffers G (code u).arity (code u).exprs (code u).conts (code u).start (code u).captures L Sg (code u).sep (code u).confined ∧
    (code u).captures.length = (code u).slots.length ∧
    (∀ (k : Nat) d, (code u).slots[k]? = some (Slot.linked d) → (code u).captures[k]? = some (iface d) ∧ S d) ∧
    (∀ (k : Nat) v A, (code u).slots[k]? = some (Slot.outside v) → (code u).captures[k]? = some A →
      ∀ i, ∀ j ≤ i, ∀ V : WorldT j, Above W₀ V → meaning G A j V (v i)) ∧
    CapturesApart code u ∧
    CapturesConfined code W₀ u

/-- The captures of a realized unit meet their types at `j` in a world
above the base, where every linked function's value, given by `f`, meets
its interface there. -/
theorem captures_envOk {G : NormalGraph ι} {code : U → ModuleCode ι U} {iface : U → Ty ι} {S : U → Prop}
    {N : Nat} {W₀ : WorldT N}
    {u : U} (hr : Realizes G code iface S W₀ u) (ho : OutsideValues code) {f : U → Tm}
    (hf : ∀ d, isVal (f d) = true ∧ Scoped 0 (f d)) {i j : Nat} (hji : j ≤ i) {V : WorldT j} (hV : Above W₀ V)
    (hm : ∀ d, S d → meaning G (iface d) j V (f d)) :
    EnvOk G (code u).captures (envOf ((code u).captured f i) .nul) j V := by
  obtain ⟨L, Sg, -, -, -, hlen, hagree, hout, -, -⟩ := hr
  apply EnvOk.envOf_nul (fun v hv => (captured_values ho hf u i v hv).2)
    (by simp [ModuleCode.captured, hlen])
  intro k A hA v hv
  have hk : k < (code u).slots.length := by
    have := (List.getElem?_eq_some_iff.mp hA).1; omega
  have hs : (code u).slots[k]? = some (code u).slots[k] := List.getElem?_eq_getElem hk
  rw [captured_get hs] at hv
  injection hv with hv
  subst hv
  cases hsk : (code u).slots[k] with
  | linked d =>
    rw [hsk] at hs
    obtain ⟨hty, hd⟩ := hagree k d hs
    rw [hty] at hA; injection hA with hA; subst hA
    exact hm d hd
  | outside w =>
    rw [hsk] at hs
    exact hout k w A hs hA i j hji V hV

/-- **The module's environment meets every closed unit's interface**
(proved): over a set `S` of units each realized against `S` at the base
world `W₀`, the value of each unit unfolded `n` times meets its interface
at every budget up to `n` in every world above `W₀`. By induction on `n`: a
call at budget `m ≤ n + 1` runs the code below `m`, in a world above `W₀`
(`Above.below`), where the captured values, unfolded `n` times, meet their
interfaces. Recursion and cycles go through, the budget decreasing. -/
theorem approx_meets {G : NormalGraph ι} {code : U → ModuleCode ι U} {iface : U → Ty ι} {S : U → Prop}
    {N : Nat} {W₀ : WorldT N}
    (hreal : ∀ u, S u → Realizes G code iface S W₀ u) (ho : OutsideValues code) :
    ∀ n u, S u → ∀ m ≤ n, ∀ W : WorldT m, Above W₀ W → meaning G (iface u) m W (approx code n u) := by
  intro n
  induction n with
  | zero =>
    intro u hu m hm W _
    obtain ⟨L, Sg, hrep, hk, hoff, hlen, -, -, hsep, -⟩ := hreal u hu
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    exact closure_meets_below (code u).fields hrep hk hoff (by simp [ModuleCode.captured, hlen])
      (fun v hv => (captured_values ho (approxEnv_value ho 0) u 0 v hv).2)
      (fun v hv => (captured_values ho (approxEnv_value ho 0) u 0 v hv).1)
      (hsep _ 0) W (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun j hj => absurd hj (Nat.not_lt_zero j))
  | succ n ih =>
    intro u hu m hm W hW
    obtain ⟨L, Sg, hrep, hk, hoff, hlen, -, -, hsep, hconf⟩ := hreal u hu
    exact closure_meets_below (code u).fields hrep hk hoff (by simp [ModuleCode.captured, hlen])
      (fun v hv => (captured_values ho (approxEnv_value ho (n + 1)) u (n + 1) v hv).2)
      (fun v hv => (captured_values ho (approxEnv_value ho (n + 1)) u (n + 1) v hv).1)
      (hsep _ (n + 1)) W
      (fun j hj V heap r args more hx hh => hconf _ (n + 1) j V heap r args more (hW.below _ hx) hh)
      (fun j hj V hx => captures_envOk (hreal u hu) ho (approxEnv_value ho (n + 1)) (by omega)
        (hW.below _ hx) (fun d hd => ih d hd j (by omega) V (hW.below _ hx)))

/-- **Each closed unit's captures are met by the module's environment**
(proved): the values the depth-`n` environment captures for a unit of `S`
meet the unit's capture types at budget `n` in every world above the base
world. With the
receiver and the arguments meeting the unit's parameters, this is the entry
premise of the unit's `RequestSafe` (`envOk_of_linked` states the same for
a caller's input slots). -/
theorem approx_captures_envOk {G : NormalGraph ι} {code : U → ModuleCode ι U} {iface : U → Ty ι}
    {S : U → Prop} {N : Nat} {W₀ : WorldT N} (hreal : ∀ u, S u → Realizes G code iface S W₀ u)
    (ho : OutsideValues code) (n : Nat) {u : U} (hu : S u) (W : WorldT n) (hW : Above W₀ W) :
    EnvOk G (code u).captures (envOf ((code u).captured (approx code n) n) .nul) n W :=
  captures_envOk (hreal u hu) ho (fun d => approxEnv_value ho (n + 1) d) (Nat.le_refl n) hW
    (fun d hd => approx_meets hreal ho n d hd n (Nat.le_refl n) W hW)

/-- **The interfaces as `link` states them** (proved): the realization
premise of the linking induction (`closedUnits_linked`'s `hreal`) holds of
the module's environment, with `Meets u n` the unfolding `n` meeting the
interface at every budget up to `n`. -/
theorem approx_link {G : NormalGraph ι} {code : U → ModuleCode ι U} {iface : U → Ty ι} {S : U → Prop}
    {N : Nat} {W₀ : WorldT N} (hreal : ∀ u, S u → Realizes G code iface S W₀ u) (ho : OutsideValues code) :
    ∀ n u, S u → (fun u n => ∀ m ≤ n, MeetsAt G (iface u) (approx code n u) m W₀) u n :=
  fun n u hu m hm W hW => approx_meets hreal ho n u hu m hm W hW

end

end Verification.SourceClaimJson.PassUnit
