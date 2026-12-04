module

public import Verification.Source.Claims.PassUnitInferred

@[expose] public section

/-! # The single pass's unit theorem: linking a file's units

A unit's acceptance assumes, through `EnvOk` of its inputs, the interfaces
of the functions it calls: its own group's members (recursion included) and
the units its group depends on (`FilePlans.dependencies`, the `depends` of
its verdict line). This module states the closure of a file's verdicts
(`closedUnits`, the Lean function the agreement tool's `closed` stands for),
the step-indexed linking induction that discharges the assumed interfaces
over a closed set (`link`, `closedUnits_linked`), and how a discharged
interface meets a caller's input slot (`envOk_of_linked`). -/

namespace Verification.SourceClaimJson.PassUnit
open Lean ProgramTyping RequestJson SourceElaboration ControlFlow PositiveGraphs PositiveRules LabelStore

/-! ## The closure of a file's verdicts -/

/-- A file's verdicts: per unit, its accepted dependencies, or `none` where
refused. -/
abbrev Verdicts := List (String × Option (List String))

/-- The accepted dependencies of a unit, where it is accepted. -/
def Verdicts.accepted (vs : Verdicts) (u : String) : Option (List String) :=
  (vs.lookup u).join

/-- A set of units is closed under the verdicts: each is accepted, with
every dependency in the set. -/
def ClosedIn (vs : Verdicts) (S : List String) : Prop :=
  ∀ u ∈ S, ∃ ds, vs.accepted u = some ds ∧ ∀ d ∈ ds, d ∈ S

/-- One round: the units of `S` accepted with every dependency in `S`. -/
def shrink (vs : Verdicts) (S : List String) : List String :=
  S.filter fun u => match vs.accepted u with
    | some ds => ds.all S.contains
    | none => false

/-- Whether `S` is closed, decided. -/
def closedCheck (vs : Verdicts) (S : List String) : Bool :=
  S.all fun u => match vs.accepted u with
    | some ds => ds.all S.contains
    | none => false

/-- **The closed units**: the accepted units, shrunk until every remaining
one has its dependencies remaining (at most one round per unit), kept only
where the result is closed. A dependency with no verdict refuses its
dependents. -/
def closedUnits (vs : Verdicts) : List String :=
  let S := (List.range (vs.length + 1)).foldl (fun S _ => shrink vs S)
    (vs.filterMap fun (u, v) => v.map fun _ => u)
  if closedCheck vs S then S else []

theorem closedCheck_sound {vs : Verdicts} {S : List String} (h : closedCheck vs S = true) : ClosedIn vs S := by
  intro u hu
  have hx := List.all_eq_true.mp h u hu
  cases ha : vs.accepted u with
  | none => rw [ha] at hx; cases hx
  | some ds =>
    rw [ha] at hx
    exact ⟨ds, rfl, fun d hd => by simpa using List.all_eq_true.mp hx d hd⟩

/-- **The closed units are closed** (proved). -/
theorem closedUnits_closed (vs : Verdicts) : ClosedIn vs (closedUnits vs) := by
  unfold closedUnits
  dsimp only
  split
  · rename_i h; exact closedCheck_sound h
  · intro u hu; cases hu

/-! ## The closure of the single pass's verdicts -/

/-- **The single pass's verdicts of a file**, as its CLI loop prints them: per
selected unit, its identity and, where the single pass's check (`passGroupUnit`)
accepts its group, the dependencies it prints. -/
def fileVerdicts (f : FilePlans) (selection : Option (List String)) (givenLines : Std.HashMap String Json)
    (infer : Bool) (force : List String) (keep : Nat → List (Nat × List HeapKnowledge.Candidate))
    (fuel : Nat) (compare : Bool) (debugNode repeats : Nat) («given» : Option (Std.HashMap String Json))
    (observe : Option String) (counting located : Bool) : Verdicts :=
  (f.fr.selected selection).map fun i => (f.fr.unitId i,
    ((f.withHeadFacts givenLines false infer).passGroupUnit infer force keep fuel (f.fr.group i) compare debugNode
      repeats given observe counting located).2.1.toOption)

theorem lookup_mem {vs : Verdicts} {u : String} {v : Option (List String)} (h : vs.lookup u = some v) :
    (u, v) ∈ vs := by
  induction vs with
  | nil => cases h
  | cons p vs ih =>
    obtain ⟨k, w⟩ := p
    by_cases hk : u = k
    · subst hk
      simp only [List.lookup, beq_self_eq_true] at h
      injection h with h; subst h
      exact List.mem_cons_self
    · have hne : (u == k) = false := by simpa using hk
      simp only [List.lookup, hne] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- **Every closed unit of the single pass's verdicts is safe** (proved, under H1–H4
as `passUnit_safe`): a unit of `closedUnits (fileVerdicts …)` is a selected
unit whose group `passGroup` accepts, so every member of its group is safe;
and every unit its group depends on is closed too (`closedUnits_closed`). -/
theorem closedUnits_safe
    (hrun : ∀ (ι : Type) [Labels ι], RunSound ι) (hkeep : ∀ (ι : Type) [Labels ι], RunKeepsSummaries ι)
    {ast : Json} {fileKey : String} {budget : PositiveCertificates.SearchBudget}
    {selection : Option (List String)} {standIns : StandIns} {force : List String} {f : FilePlans}
    {givenLines : Std.HashMap String Json} {infer : Bool}
    {keep : Nat → List (Nat × List HeapKnowledge.Candidate)} {fuel : Nat} {compare : Bool} {debugNode repeats : Nat}
    {given : Option (Std.HashMap String Json)} {observe : Option String} {counting located : Bool}
    (hplans : fragmentPlans ast fileKey budget selection standIns force = .ok f) {u : String}
    (hu : u ∈ closedUnits (fileVerdicts f selection givenLines infer force keep fuel compare debugNode repeats given observe counting located)) :
    ∃ i, f.fr.unitId i = u ∧ PassUnitSafe (f.withHeadFacts givenLines false infer) i := by
  obtain ⟨ds, ha, -⟩ := closedUnits_closed _ u hu
  unfold Verdicts.accepted at ha
  cases hl : (fileVerdicts f selection givenLines infer force keep fuel compare debugNode repeats given observe counting located).lookup u with
  | none => rw [hl] at ha; cases ha
  | some v =>
    rw [hl] at ha
    simp only [Option.join_some] at ha
    subst ha
    have hm := lookup_mem hl
    simp only [fileVerdicts, List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨i, hi, hid, hv⟩ := hm
    cases hp : ((f.withHeadFacts givenLines false infer).passGroupUnit infer force keep fuel (f.fr.group i) compare
        debugNode repeats given observe counting located).2.1 with
    | error e => rw [hp] at hv; cases hv
    | ok d => exact ⟨i, hid, passUnit_safe hrun hkeep hplans hi hp⟩

/-! ## The linking induction -/

/-- **Linking** (proved): over a set closed under dependencies, interfaces
`Meets u n` (step-indexed by the budget `n`) that hold at budget `0`, and
that each unit establishes at `n + 1` from its dependencies at every budget
up to `n` (itself among them, for recursion), hold at every budget. A
dependency cycle needs no order on units: the budget decreases. -/
theorem link {U : Type} (S : U → Prop) (deps : U → List U) (Meets : U → Nat → Prop)
    (hclosed : ∀ u, S u → ∀ d ∈ deps u, S d)
    (hzero : ∀ u, Meets u 0)
    (hstep : ∀ u, S u → ∀ n, (∀ m ≤ n, Meets u m) → (∀ d ∈ deps u, ∀ m ≤ n, Meets d m) → Meets u (n + 1)) :
    ∀ n, ∀ u, S u → Meets u n := by
  have h : ∀ n, ∀ m ≤ n, ∀ u, S u → Meets u m := by
    intro n
    induction n with
    | zero => intro m hm u _; rw [Nat.le_zero.mp hm]; exact hzero u
    | succ n ih =>
      intro m hm u hu
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact ih m (Nat.lt_succ_iff.mp hlt) u hu
      · exact hstep u hu n (fun m hm => ih m hm u hu) (fun d hd m hm => ih m hm d (hclosed u hu d hd))
  exact fun n u hu => h n n (Nat.le_refl n) u hu

/-- **A file's closed units meet their interfaces** (proved, under the
realization hypothesis `hreal`): every unit of `closedUnits` meets its
interface at every budget, where each accepted unit establishes its
interface one budget up from its group's and its dependencies'. -/
theorem closedUnits_linked (vs : Verdicts) (Meets : String → Nat → Prop)
    (hzero : ∀ u, Meets u 0)
    (hreal : ∀ u ds, vs.accepted u = some ds → ∀ n, (∀ m ≤ n, Meets u m) →
      (∀ d ∈ ds, ∀ m ≤ n, Meets d m) → Meets u (n + 1)) :
    ∀ u ∈ closedUnits vs, ∀ n, Meets u n := by
  have hc := closedUnits_closed vs
  let deps : String → List String := fun u => (vs.accepted u).getD []
  have key := link (fun u => u ∈ closedUnits vs) deps Meets
    (fun u hu d hd => by
      obtain ⟨ds, ha, hds⟩ := hc u hu
      simp only [deps, ha, Option.getD_some] at hd
      exact hds d hd)
    hzero
    (fun u hu n hself hdeps => by
      obtain ⟨ds, ha, _⟩ := hc u hu
      exact hreal u ds ha n hself (fun d hd => hdeps d (by simp only [deps, ha, Option.getD_some]; exact hd)))
  exact fun u hu n => key n u hu

/-! ## The base world -/

/-- **A world above the base world** (`Above`): a world at a level `j` no
greater than the base world's level `N`, extending the base world truncated
to `j`. The base world `W₀` is the one the initialization leaves: it holds
the locations the module's outside values (an import's objects, a host
object, a module cell) are allocated at, with their contracts; every run of
the module's functions starts in a world above it. -/
def Above {N j : Nat} (W₀ : WorldT N) (V : WorldT j) : Prop :=
  ∃ h : j ≤ N, WExt (trunc j h W₀) V

/-- The base world is above itself (proved). -/
theorem Above.refl {N : Nat} (W₀ : WorldT N) : Above W₀ W₀ :=
  ⟨Nat.le_refl N, by rw [trunc_id]; exact WExt_refl W₀⟩

/-- A world extending one above the base is above it (proved). -/
theorem Above.ext {N j : Nat} {W₀ : WorldT N} {V V' : WorldT j} (h : Above W₀ V) (hx : WExt V V') :
    Above W₀ V' :=
  ⟨h.1, WExt_trans h.2 hx⟩

/-- A world above the base, truncated, is above it (proved). -/
theorem Above.trunc {N j i : Nat} {W₀ : WorldT N} {V : WorldT j} (h : Above W₀ V) (hi : i ≤ j) :
    Above W₀ (Verification.trunc i hi V) :=
  ⟨Nat.le_trans hi h.1, by rw [← trunc_trunc hi h.1]; exact WExt_trunc hi h.2⟩

/-- **The worlds a call below the budget runs in are above the base**
(proved): a world extending, at a smaller level, a world above the base
truncated to that level. -/
theorem Above.below {N j i : Nat} {W₀ : WorldT N} {V : WorldT j} (h : Above W₀ V) (hi : i ≤ j)
    {U : WorldT i} (hx : WExt (Verification.trunc i hi V) U) : Above W₀ U :=
  (h.trunc hi).ext hx

/-- **Above is transitive across base worlds** (proved): a world above a
base world `W₁` that is itself above `W₀` is above `W₀`, as an importer's
worlds are above its exporters' base worlds. -/
theorem Above.base_trans {N M j : Nat} {W₀ : WorldT N} {W₁ : WorldT M} (h₁ : Above W₀ W₁) {V : WorldT j}
    (h : Above W₁ V) : Above W₀ V :=
  ⟨Nat.le_trans h.1 h₁.1, by
    rw [← trunc_trunc h.1 h₁.1]; exact WExt_trans (WExt_trunc h.1 h₁.2) h.2⟩

/-! ## A discharged interface at a caller's slot -/

section
variable {ι : Type}

/-- The interface of a function value: its value meets its type at budget
`n` in every world above the base world `W₀`. -/
def MeetsAt (G : PositiveGraphs.NormalGraph ι) (A : Ty ι) (v : Tm) (n : Nat) {N : Nat} (W₀ : WorldT N) : Prop :=
  ∀ W : WorldT n, Above W₀ W → meaning G A n W v

/-- **A linked environment meets the inputs** (proved): where each slot `i`
the link names holds the module value of its callee, at the type its
callee's interface states, and that interface holds at the budget above a
base world the world is above, and every other slot meets its type, the
environment meets the inputs (`EnvOk`). So
`RequestSafe`'s entry premise holds of a caller run in the module's
environment once its callees' interfaces are discharged. -/
theorem envOk_of_linked {G : PositiveGraphs.NormalGraph ι} {Γ : List (Ty ι)} {ρ : Env} {n : Nat} {W : WorldT n}
    {N : Nat} {W₀ : WorldT N} (hW : Above W₀ W)
    {U : Type} (link : Nat → Option U) (value : U → Tm) (iface : U → Ty ι)
    (hscoped : ∀ i, Scoped 0 (ρ i))
    (hlinked : ∀ i u, link i = some u → ρ i = value u ∧ Γ[i]? = some (iface u))
    (hmeets : ∀ i u, link i = some u → MeetsAt G (iface u) (value u) n W₀)
    (hrest : ∀ i A, link i = none → Γ[i]? = some A → meaning G A n W (ρ i)) :
    EnvOk G Γ ρ n W := by
  refine ⟨hscoped, fun i A hA => ?_⟩
  cases hl : link i with
  | none => exact hrest i A hl hA
  | some u =>
    obtain ⟨hv, hty⟩ := hlinked i u hl
    rw [hty] at hA
    injection hA with hA
    subst hA
    rw [hv]
    exact hmeets i u hl W hW

end

end Verification.SourceClaimJson.PassUnit
