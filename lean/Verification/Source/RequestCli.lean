module

public import Verification.Source.GroupProjection
public import Verification.Source.FlowJson
-- FlowJson.lean supplies the execution graphs `--lower-control-flow` prints.
public import Verification.Source.Claims.Json
-- Claims/ModuleInterfaces.lean computes and reads the module interfaces of the single pass.
public import Verification.Source.Claims.ModuleInterfaces
public import Verification.Source.WorkerWire
import all Verification.Source.Claims.FragmentFront
import all Verification.Source.Claims.MemberSettle

public section

/-! File interface to the source adapter. Source parsing remains external;
the single pass computes each unit's types from the fragment alone. -/
namespace Verification.RequestCli
open Lean RequestJson

/-- A refusal record: its reason after `reject: `, then the line that ends
it, so a reader can tell a complete record from one cut short. Its exit
status is 1; an operational failure is the command's other exit (`main`). -/
def refuse (reason : String) : IO UInt32 := do
  IO.eprintln s!"reject: {reason}"
  IO.eprintln "end of refusal"
  return 1

/-- A hexadecimal digit's value. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Four hexadecimal digits' value. -/
def hex4 (cs : List Char) : Option Nat :=
  cs.foldlM (fun v c => (hexDigit c).map (v * 16 + ·)) 0

/-- A lone surrogate escape of a JSON text's strings, if it has one. Every
wire string is well-formed Unicode (HOST-FAMILIES.md, "Tag sets"): Lean's
JSON parser reads a lone surrogate as U+FFFD, a different string, so a text
holding one is refused before it is parsed, as is a text that is not valid
UTF-8. -/
def loneSurrogate (cs : List Char) (inString : Bool := false) : Option String :=
  match cs, inString with
  | [], _ => none
  | '"' :: rest, b => loneSurrogate rest !b
  | '\\' :: 'u' :: a :: b :: c :: d :: rest, true =>
    match hex4 [a, b, c, d] with
    | some u =>
      if 0xD800 ≤ u ∧ u ≤ 0xDBFF then
        match rest with
        | '\\' :: 'u' :: e :: f :: g :: h :: more =>
          match hex4 [e, f, g, h] with
          | some v => if 0xDC00 ≤ v ∧ v ≤ 0xDFFF then loneSurrogate more true else some "a lone high surrogate"
          | none => some "a lone high surrogate"
        | _ => some "a lone high surrogate"
      else if 0xDC00 ≤ u ∧ u ≤ 0xDFFF then some "a lone low surrogate"
      else loneSurrogate rest true
    | none => loneSurrogate rest true
  | '\\' :: _ :: rest, true => loneSurrogate rest true
  | _ :: rest, b => loneSurrogate rest b

theorem charLe {a c : Char} : a ≤ c ↔ a.toNat ≤ c.toNat := by
  rw [Char.le_def, UInt32.le_iff_toNat_le]; rfl

theorem char_eq_of_toNat {c d : Char} (h : c.toNat = d.toNat) : c = d :=
  Char.ext (UInt32.toNat_inj.mp h)

theorem hexDigit_lt {c : Char} {v : Nat} (h : hexDigit c = some v) : v < 16 := by
  unfold hexDigit at h
  simp only [charLe] at h
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hf : 'f'.toNat = 102 := rfl
  have hA : 'A'.toNat = 65 := rfl
  have hF : 'F'.toNat = 70 := rfl
  split at h
  · simp only [Option.some.injEq] at h; omega
  · split at h
    · simp only [Option.some.injEq] at h; omega
    · split at h
      · simp only [Option.some.injEq] at h; omega
      · cases h

theorem hexDigit_d {c : Char} (h : hexDigit c = some 13) : c = 'd' ∨ c = 'D' := by
  unfold hexDigit at h
  simp only [charLe] at h
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hf : 'f'.toNat = 102 := rfl
  have hA : 'A'.toNat = 65 := rfl
  have hF : 'F'.toNat = 70 := rfl
  have hd : 'd'.toNat = 100 := rfl
  have hD : 'D'.toNat = 68 := rfl
  split at h
  · simp only [Option.some.injEq] at h; omega
  · split at h
    · simp only [Option.some.injEq] at h; left; apply char_eq_of_toNat; omega
    · split at h
      · simp only [Option.some.injEq] at h; right; apply char_eq_of_toNat; omega
      · cases h

theorem hex4_surrogate {a b c d : Char} {u : Nat} (h : hex4 [a, b, c, d] = some u)
    (lo : 0xD800 ≤ u) (hi : u ≤ 0xDFFF) : a = 'd' ∨ a = 'D' := by
  simp only [hex4, List.foldlM_cons, List.foldlM_nil] at h
  cases ha : hexDigit a <;> simp [ha] at h
  rename_i da
  cases hb : hexDigit b <;> simp [hb] at h
  rename_i db
  cases hc : hexDigit c <;> simp [hc] at h
  rename_i dc
  cases hd : hexDigit d <;> simp [hd] at h
  rename_i dd
  have := hexDigit_lt ha; have := hexDigit_lt hb; have := hexDigit_lt hc; have := hexDigit_lt hd
  have h13 : da = 13 := by omega
  subst h13
  exact hexDigit_d ha

/-- A backslash, `u` and `d` or `D` in a row: how every surrogate escape starts. -/
def SurrogateStart (cs : List Char) : Prop :=
  ∃ pre x post, cs = pre ++ '\\' :: 'u' :: x :: post ∧ (x = 'd' ∨ x = 'D')

theorem SurrogateStart.cons {c : Char} {cs : List Char} (h : SurrogateStart cs) : SurrogateStart (c :: cs) := by
  obtain ⟨pre, x, post, rfl, hx⟩ := h
  exact ⟨c :: pre, x, post, rfl, hx⟩

theorem SurrogateStart.here {x : Char} {post : List Char} (hx : x = 'd' ∨ x = 'D') :
    SurrogateStart ('\\' :: 'u' :: x :: post) := ⟨[], x, post, rfl, hx⟩

theorem loneSurrogate_start {cs : List Char} {b : Bool} {w : String}
    (h : loneSurrogate cs b = some w) : SurrogateStart cs := by
  fun_induction loneSurrogate cs b <;>
    first
    | (simp at h; done)
    | exact SurrogateStart.here (hex4_surrogate (by assumption) (by omega) (by omega))
    | ((repeat apply SurrogateStart.cons); solve_by_elim)


/-- Whether byte `i` is `v`. -/
def byteIs (b : ByteArray) (i : Nat) (v : UInt8) : Bool :=
  if h : i < b.size then b[i] == v else false

/-- A backslash, `u` and `d` or `D` at byte `i`. -/
def surrogateEscapeAt (b : ByteArray) (i : Nat) : Bool :=
  byteIs b i 92 && byteIs b (i + 1) 117 && (byteIs b (i + 2) 100 || byteIs b (i + 2) 68)

/-- Whether such a run starts at byte `i` or after it. -/
def surrogateEscapeFrom (b : ByteArray) (i : Nat) : Bool :=
  if i < b.size then surrogateEscapeAt b i || surrogateEscapeFrom b (i + 1) else false
termination_by b.size - i

theorem surrogateEscapeFrom_of_at {b : ByteArray} {i j : Nat} (hij : i ≤ j)
    (h : surrogateEscapeAt b j = true) : surrogateEscapeFrom b i = true := by
  have hj : j < b.size := by
    by_cases hj : j < b.size
    · exact hj
    · simp [surrogateEscapeAt, byteIs, hj] at h
  induction i using surrogateEscapeFrom.induct b with
  | case1 i hi ih =>
    rw [surrogateEscapeFrom]; simp only [hi, ite_true, Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le hij with hlt | heq
    · exact Or.inr (ih (by omega))
    · subst heq; exact Or.inl h
  | case2 i hi => omega

theorem byteIs_mk {l : List UInt8} {i : Nat} {v : UInt8} :
    byteIs ⟨⟨l⟩⟩ i v = (l[i]? == some v) := by
  unfold byteIs
  by_cases hi : i < l.length
  · have hs : i < (⟨⟨l⟩⟩ : ByteArray).size := hi
    have hg : (⟨⟨l⟩⟩ : ByteArray)[i] = l[i] := rfl
    simp [hs, hg, hi]
  · have hs : ¬ i < (⟨⟨l⟩⟩ : ByteArray).size := hi
    simp [hs, hi]

theorem start_bytes {cs : List Char} (h : SurrogateStart cs) :
    ∃ j, surrogateEscapeAt cs.utf8Encode j = true := by
  obtain ⟨pre, x, post, rfl, hx⟩ := h
  refine ⟨(pre.flatMap String.utf8EncodeChar).length, ?_⟩
  have hb : String.utf8EncodeChar '\\' = [92] := rfl
  have hu : String.utf8EncodeChar 'u' = [117] := rfl
  simp only [surrogateEscapeAt, List.utf8Encode, byteIs_mk]
  rcases hx with rfl | rfl
  · have hd : String.utf8EncodeChar 'd' = [100] := rfl
    simp [List.flatMap_append, hb, hu, hd]
  · have hd : String.utf8EncodeChar 'D' = [68] := rfl
    simp [List.flatMap_append, hb, hu, hd]

/-- A text's lone surrogate escape, `loneSurrogate`'s, looked for only where
the text's bytes hold the start of a surrogate escape: one pass over the
bytes, without the text's list of characters (`wireSurrogate_eq`). -/
def wireSurrogate (text : String) : Option String :=
  if surrogateEscapeFrom text.toByteArray 0 then loneSurrogate text.toList else none

theorem wireSurrogate_eq (text : String) : wireSurrogate text = loneSurrogate text.toList := by
  unfold wireSurrogate
  split
  · rfl
  · rename_i hno
    cases h : loneSurrogate text.toList with
    | none => rfl
    | some w =>
      exfalso
      obtain ⟨j, hj⟩ := start_bytes (loneSurrogate_start h)
      rw [String.utf8Encode_toList] at hj
      exact hno (surrogateEscapeFrom_of_at (Nat.zero_le j) hj)

/-- A document's JSON, or its refusal. A file that cannot be read is no
refusal of a document: its error is thrown, and the command fails without a
`reject:` line. -/
def readJson (path : String) : IO (Except String Json) := do
  let bytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? bytes
    | return .error s!"{path}: a text that is not valid UTF-8 is refused"
  if let some what := wireSurrogate text then
    return .error s!"{path}: a string that is not well-formed Unicode, {what}, is refused"
  return EffectCodec.parseDocument text

/-- Export the same execution graph constructor used by lowering. -/
def flowFile (astPath : String) : IO UInt32 := do
  let ast ← readJson astPath
  match ast >>= SourceFlow.document with
  | .ok graph => match EffectCodec.document graph with
    | .ok j => IO.println j.compress; return 0
    | .error e => refuse e
  | .error reason => refuse reason

/-- The work table, where profiling (`TSCERT_PROFILE`), written to
`work.jsonl` in the working directory, a stage's output
(docs/drafts/on-demand-processing.md, "Accounting"): one line per kind and
item, `{"kind","item","count","ns","selfNs"}`, and a line of kind `process`
with the nanoseconds since `start`. -/
def writeWork (start : Nat) (path : String := "work.jsonl") : IO Unit := do
  if !(← SinglePass.profiling.get) then return
  let t ← IO.monoNanosNow
  let m ← SinglePass.workTable.get
  let rows := m.toList.mergeSort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 ≤ b.1.2)
  let lines := rows.map fun ((k, i), (c, n, own)) =>
    (Json.mkObj [("kind", toJson k), ("item", toJson i), ("count", toJson c), ("ns", toJson n),
      ("selfNs", toJson own)]).compress
  let total := (Json.mkObj [("kind", toJson "process"), ("item", toJson ""), ("count", toJson 1),
    ("ns", toJson (t - start)), ("selfNs", toJson (t - start))]).compress
  IO.FS.writeFile path (String.intercalate "\n" (lines ++ [total]) ++ "\n")

/-- A selection of units by their members' names, comma-separated; every
unit without one. -/
def selection : Option String → Option (List String)
  | none => none
  | some names => some ((names.splitOn ",").filter (· != ""))

/-- **The units a selection's processing needs**, by the names a selection
names them by (a function's name, `:init`): the named ones and every unit
their code reaches by name, closed, as the front's edges reach them
(`Front.edgesOf`), read off the fragment: a function by its name, the
initialization by a name its statements bind, a class's self binding or a
generic class. A unit of the selection's verdict closure lacking here is
missing a verdict, and the runner leaves the units depending on it open. -/
def selectionClosure (ast : Json) (roots : List String) : List String := Id.run do
  let fns := ((ast.getObjValAs? (Array Json) "functions").toOption.getD #[]).toList.filterMap fun j =>
    (Fragment.decodeFn j).toOption.map (·.1)
  let init := (Fragment.decodeInit ast).toOption.getD []
  let bound := init.flatMap Fragment.Stmt.bound
  let owned := bound ++ bound.map Fragment.selfBindingOf ++
    SourceClaimJson.genericClassNames ((ast.getObjVal? "init").toOption.getD (.arr #[]))
  let edges := fns.foldl (fun (m : Std.HashMap String (List String)) f =>
    m.insert f.name ((f.body.flatMap SourceElaboration.stmtNames) ++ m.getD f.name [])) {}
  let known := edges.insert ":init" (init.flatMap SourceElaboration.stmtNames)
  let bindings := Std.HashSet.ofList owned
  let mut pending := roots
  let mut seen := Std.HashSet.ofList roots
  for _ in [:roots.length + known.size] do
    let some name := pending.head? | break
    pending := pending.tail
    for n in known.getD name [] do
      for dep in ((if edges.contains n then [n] else []) ++
          (if !init.isEmpty && bindings.contains n then [":init"] else [])) do
        unless seen.contains dep do
          seen := seen.insert dep
          pending := dep :: pending
  return seen.toList

/-- The given lines of a module's units, by their identity in the module:
each line of a unit `module:<location>#<unit>`. -/
def forModule (location : String) («given» : Std.HashMap String Json) : Std.HashMap String Json :=
  let pre := s!"module:{location}#"
  given.fold (init := {}) fun m k v => if k.startsWith pre then m.insert (k.drop pre.length).toString v else m

/-- A module's given lines a pass reads (`FilePlans.passGroup`): those stating
a graph, by the unit's identity in the module whose document is `ast`. -/
def moduleGiven (ast : Json) («given» : Std.HashMap String Json) : Std.HashMap String Json :=
  let location := (ast.getObjValAs? String "file").toOption.getD ""
  (forModule location given).fold (init := {}) fun m k v => if (v.getObjVal? "graph").isOk then m.insert k v else m

/-- Discovery binds both the fragment and its requested roots. -/
def interfacePlanFile (path selection : String) : IO UInt32 := do
  let ast := (← readJson path) >>= fun a => do
    Fragment.symbolNumbersApart [a]
    Fragment.canonicalSymbols a
  let selected ← readJson selection
  match (do SourceClaimJson.interfacePlan (← ast) (← selected)) with
  | .error e => refuse e
  | .ok j => match EffectCodec.document j with
    | .ok j => IO.println j.compress; return 0
    | .error e => refuse e

abbrev GroupAnswers := List (String × Option SourceClaimJson.StandIn)

structure GroupVerdict where
  line : String
  refusal : Option String
  diagnostics : List String

/-- A group's plan or planning refusal, together with precisely the answers
its callers receive in either case. -/
structure PlannedGroup where
  planned : Except String SourceClaimJson.FilePlans
  answers : GroupAnswers
  verdict : Bool → GroupVerdict

/-- The immutable file inputs of a group's planning and verdict. -/
structure GroupContext where
  ast : Json
  fileKey : String
  budget : PositiveCertificates.SearchBudget
  est : SourceClaimJson.Established
  tables : List (String × SourceClaimJson.RowTable)
  force : List String
  front : Json × SourceClaimJson.Front
  givenLines : Std.HashMap String Json
  fuel : Nat

  printFailure : SourceClaimJson.PassDiagnostic → String := SourceClaimJson.PassDiagnostic.render

/-- The prepared file's front: its units, their identities and groups. -/
def GroupContext.fr (p : GroupContext) : SourceClaimJson.Front := p.front.2

/-- Named empty answers suppress inference for these members. -/
def GroupContext.emptyAnswers (p : GroupContext) (i : Nat) : GroupAnswers :=
  (p.fr.group i).filterMap fun j => match p.fr.units[j]? with
    | some (f, _, none) => some (f.name, none)
    | _ => none

/-- The group's ordinary verdict and reporting lines, including a planning
refusal. Counting controls the pass diagnostics printed alongside the verdict. -/
def GroupContext.groupVerdict (p : GroupContext) (i : Nat) (planned : Except String SourceClaimJson.FilePlans)
    (counting : Bool) : GroupVerdict :=
  let unit := p.fr.unitId i
  let members := (p.fr.group i).map p.fr.unitId
  match planned with
  | .error reason => ⟨WorkerWire.verdictLine unit members (.error reason) (some reason) [], some reason, []⟩
  | .ok f =>
    let (lines, verdict, dropped, runs) := SinglePass.work "check: group" (f.fr.workItem i) fun _ =>
      if counting then
        f.passGroupUnit true p.force (f.givenAt p.givenLines) p.fuel (f.fr.group i) (counting := true) (located := true) (print := p.printFailure)
      else
        f.passGroupUnitShort true p.force (f.givenAt p.givenLines) p.fuel (f.fr.group i) (counting := false) (located := true) (print := p.printFailure)
    let diagnostics := lines ++ (if dropped > 0 then [s!"inferred heads: {dropped} proposals dropped, {runs} runs"] else [])
    let line := WorkerWire.verdictLine unit members verdict (f.elaborationRefusal (some [SourceClaimJson.memberName unit]))
      (f.contractReads (p.fr.group i))
    ⟨line, match verdict with | .ok _ => none | .error reason => some reason, diagnostics⟩

/-- One group operation. The verdict uses the very plan that produced its
answers, and is evaluated only if the group is requested for checking. -/
def GroupContext.groupOperation (p : GroupContext) (i : Nat) (demand : Bool) (below : GroupAnswers)
    (inputs : Except String (SourceClaimJson.GroupImports × SourceClaimJson.PlanningFront p.force)) :
    PlannedGroup × Option (SourceClaimJson.PlanningFront p.force) :=
  let result := do
    let (imports, front) ← inputs
    let names := some [SourceClaimJson.memberName (p.fr.unitId i)]
    let known := if demand then below else below ++ p.emptyAnswers i
    let (f, updated) ← SinglePass.work "prepare: unit plans" (p.fr.workItem i) fun _ =>
      imports.plan p.ast p.fileKey p.budget names {} p.force p.est p.tables (some front) known
    let f := SinglePass.work "prepare: head facts" (p.fr.workItem i) fun _ =>
      f.withHeadFacts p.givenLines false (inferred := true)
    return (if p.force.contains "start-facts" then f.withFalseStartFact else f, updated)
  let planned := result.map Prod.fst
  let answers := match planned with
    | .ok f => f.groupProposals i
    | .error _ => p.emptyAnswers i
  (⟨planned, answers, p.groupVerdict i planned⟩, result.toOption.bind Prod.snd)

/-- At the file's import answers and supplied planning front, the ordinary
plan, named answers and verdict agree with the interface planner and group check.
The front may contain answers from earlier groups of this worker. -/
theorem GroupContext.groupOperation_eq (p : GroupContext) (i : Nat)
    (demand : Bool) (below : GroupAnswers) (front : SourceClaimJson.PlanningFront p.force) :
    let names := some [SourceClaimJson.memberName (p.fr.unitId i)]
    let reads := SourceClaimJson.groupImports (SourceClaimJson.planImports p.ast) p.ast names {} p.est
    let known := if demand then below else below ++ p.emptyAnswers i
    let planned := (SourceClaimJson.fragmentPlansFromInterfaces p.ast p.fileKey p.budget names {} p.force p.est
        p.tables (some front) known).map fun f =>
          let f := f.withHeadFacts p.givenLines false (inferred := true)
          if p.force.contains "start-facts" then f.withFalseStartFact else f
    let answers := match planned with
      | .ok f => f.groupProposals i
      | .error _ => p.emptyAnswers i
    (p.groupOperation i demand below (reads.map (·, front))).1 =
      ⟨planned, answers, p.groupVerdict i planned⟩ := by
  dsimp only
  unfold groupOperation SourceClaimJson.fragmentPlansFromInterfaces
  cases h : SourceClaimJson.groupImports (SourceClaimJson.planImports p.ast) p.ast
    (some [SourceClaimJson.memberName (p.fr.unitId i)]) {} p.est with
  | error => rfl
  | ok imports =>
    dsimp [SinglePass.work, Except.map, Functor.map, Except.bind, Bind.bind]
    cases imports.plan p.ast p.fileKey p.budget (some [SourceClaimJson.memberName (p.fr.unitId i)]) {}
      p.force p.est p.tables (some front) (if demand then below else below ++ p.emptyAnswers i) <;> rfl

/-- The two premises of the group safety theorem at the inputs of a check. -/
def CheckedGroup (ast : Json) (key : String) (budget : PositiveCertificates.SearchBudget)
    (force : List String) (est : SourceClaimJson.Established) (tables : List (String × SourceClaimJson.RowTable))
    (imports : SourceClaimJson.GroupImports) (i fuel : Nat) (lines : Std.HashMap String Json)
    (counting : Bool) : Prop :=
  ∃ names front known f₀ updated deps,
    imports.plan ast key budget names {} force est tables (some front) known = .ok (f₀, updated) ∧
    (let f := SourceClaimJson.PassUnit.preparedUnit force lines true f₀
     (f.passGroupUnit true force (f.givenAt lines) fuel (f.fr.group i)
       (counting := counting) (located := true)).2.1) = .ok deps

private theorem groupVerdict_checked (p : GroupContext) (i : Nat) (f : SourceClaimJson.FilePlans)
    (counting : Bool) (h : (p.groupVerdict i (.ok f) counting).refusal = none) :
    ∃ deps, (f.passGroupUnit true p.force (f.givenAt p.givenLines) p.fuel (f.fr.group i)
      (counting := counting) (located := true)).2.1 = .ok deps := by
  let printed := (f.passGroupUnit true p.force (f.givenAt p.givenLines) p.fuel (f.fr.group i)
      (counting := counting) (located := true) (print := p.printFailure)).2.1
  have hmatch : (match printed with | .ok _ => none | .error why => some why) = none := by
    unfold GroupContext.groupVerdict at h
    dsimp only [SinglePass.work] at h
    cases counting with
    | true => exact h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rwa [SourceClaimJson.FilePlans.passGroupUnitShort_verdict_eq (located := true) (print := p.printFailure)] at h
  have same := f.passGroupUnit_print p.force (f.givenAt p.givenLines) p.fuel (f.fr.group i)
    none counting p.printFailure
  change printed.toOption = _ at same
  cases he : printed with
  | error _ => simp [he] at hmatch
  | ok ds =>
    refine ⟨ds, ?_⟩
    cases he' : (f.passGroupUnit true p.force (f.givenAt p.givenLines) p.fuel (f.fr.group i)
        (counting := counting) (located := true)).2.1 <;> simp_all [Except.toOption]

theorem GroupContext.groupOperation_checked (p : GroupContext) (i : Nat) (demand : Bool)
    (below : GroupAnswers) (reads : Except String SourceClaimJson.GroupImports)
    (mkFront : SourceClaimJson.GroupImports → SourceClaimJson.PlanningFront p.force) (counting : Bool)
    (h : (((p.groupOperation i demand below (reads.map fun r => (r, mkFront r))).1.verdict counting).refusal) = none) :
    ∃ imports, reads = .ok imports ∧
      CheckedGroup p.ast p.fileKey p.budget p.force p.est p.tables imports i p.fuel p.givenLines counting := by
  cases reads with
  | error _ => contradiction
  | ok imports =>
    let names := some [SourceClaimJson.memberName (p.fr.unitId i)]
    let known := if demand then below else below ++ p.emptyAnswers i
    cases hp : imports.plan p.ast p.fileKey p.budget names {} p.force p.est p.tables (some (mkFront imports)) known with
    | error msg =>
      have herr : (p.groupOperation i demand below (.ok (imports, mkFront imports))).1.planned = .error msg := by
        unfold groupOperation
        dsimp only [SinglePass.work, Bind.bind, Except.bind]
        rw [hp]; rfl
      change (p.groupVerdict i (p.groupOperation i demand below (.ok (imports, mkFront imports))).1.planned counting).refusal = none at h
      rw [herr] at h; contradiction
    | ok pair =>
      obtain ⟨f₀, updated⟩ := pair
      let f := SourceClaimJson.PassUnit.preparedUnit p.force p.givenLines true f₀
      have hplan : (p.groupOperation i demand below (.ok (imports, mkFront imports))).1.planned = .ok f := by
        unfold groupOperation
        dsimp only [SinglePass.work, Bind.bind, Except.bind]
        rw [hp]; rfl
      change (p.groupVerdict i (p.groupOperation i demand below (.ok (imports, mkFront imports))).1.planned counting).refusal = none at h
      rw [hplan] at h
      obtain ⟨ds, ha⟩ := groupVerdict_checked p i f counting h
      exact ⟨imports, rfl, names, mkFront imports, known, f₀, updated, ds, hp, ha⟩

/-- File selection, shared preparation and cached group results (used by `EffectLanguagePrototype`). -/
structure PreparedFile extends GroupContext where
  imports : Thunk (Except String SourceClaimJson.PlanImports)
  fronts : IO.Ref (List (SourceClaimJson.PlanningFront force))
  modules : List String
  selected : Option (List String)
  /-- Groups whose interface another reachable group consumes. -/
  interfaceDemand : Std.HashSet Nat
  quiet : Bool
  t0 : Nat
  proposals : IO.Ref (Std.HashMap Nat GroupAnswers)
  plans : IO.Ref (Std.HashMap Nat PlannedGroup)

/-- Interface demand of one prepared selection, using the existing group
dependency graph. Every reachable group is queued once. An incomplete walk
conservatively demands every group. -/
def demandedInterfaces (fr : SourceClaimJson.Front) (wanted : List Nat) : Std.HashSet Nat := Id.run do
  let mut pending := wanted
  let mut seen : Std.HashSet Nat := pending.foldl (·.insert ·) {}
  let mut demand : Std.HashSet Nat := {}
  for _ in List.range (fr.units.length + 1) do
    let some g := pending.head? | return demand
    pending := pending.tail
    for h in fr.dependencies (fr.group g) do
      demand := demand.insert h
      if !seen.contains h then
        seen := seen.insert h
        pending := h :: pending
  if pending.isEmpty then return demand
  return fr.leaders.foldl (·.insert ·) demand

/-- Prepare a file's fragment and incoming module interfaces once (used by `EffectLanguagePrototype`). -/
def prepareUnitsFile (astPath : String) (fileKey : String) (fuel : Nat) (names : Option String)
    (budget : PositiveCertificates.SearchBudget) (interfacesPath : String) (quiet : Bool := false)
    (force : List String := []) :
    IO (Except String PreparedFile) := do
  let emit := fun (s : String) => if quiet then pure () else IO.eprintln s
  SinglePass.profiling.set (← IO.getEnv "TSCERT_PROFILE").isSome
  SinglePass.dumping.set (← IO.getEnv "TSCERT_DUMP").isSome
  let t0 ← IO.monoNanosNow
  let ast ← readJson astPath
  let ast := ast >>= fun a => do
    Fragment.symbolNumbersApart [a]
    Fragment.canonicalSymbols a
  let givenLines : Std.HashMap String Json := {}
  let interfaces ← readJson interfacesPath
  let selected : Option (List String) := match ast, selection names with
    | .ok a, some roots => some (selectionClosure a roots)
    | _, s => s
  let tj ← IO.monoNanosNow
  let stage1 : Except String (SourceClaimJson.Established × List (String × SourceClaimJson.RowTable) ×
      Json × Except String SourceClaimJson.PlanImports) ← IO.lazyPure fun _ => do
    let cached ← interfaces
    let a ← ast
    let scope := SourceClaimJson.ImportScope.of a
    let sc ← if (← jArr cached "modules").isEmpty then
        pure (⟨[], {}⟩ : SourceClaimJson.ImportScope)
      else scope
    let item := SourceClaimJson.fileItem a
    let (est, tables) ← SinglePass.work "rows: decode interfaces" item fun _ => SourceClaimJson.decodeInterfaces sc cached
    let a' := a.setObjVal! "modules" (Json.arr #[])
    let slimImports := scope.map (SourceClaimJson.planImportsSlim a)
    return (est, tables, a', slimImports)
  let prepared : Except String (SourceClaimJson.Established × List (String × SourceClaimJson.RowTable) ×
      (Json × SourceClaimJson.Front) × Json × Except String SourceClaimJson.PlanImports) ← IO.lazyPure fun _ => do
    let (est, tables, a', slimImports) ← stage1
    let item := SourceClaimJson.fileItem a'
    let claims ← SinglePass.work "prepare: claims" item fun _ => SourceClaimJson.fragmentClaims a' fileKey {} force
    let definitions := EquationLowering.DefinitionCache.ofDocument (a'.getObjValD "declarations")
    let fr ← SinglePass.work "prepare: file lowering" item fun _ => do
      let source ← SourceClaimJson.lowerEquationFront a' claims budget definitions
      SourceClaimJson.fileFrontFrom a'
        (Thunk.mk fun _ => SourceClaimJson.prepareEquationFront a' fileKey source) [] (lenient := true)
    return (est, tables, (claims, fr), a', slimImports)
  let t1 ← IO.monoNanosNow
  let ms := fun (a b : Nat) => s!"{(b - a) / 1000000}"
  emit s!"stamp: read+lower {ms t0 t1} ms: read JSON {ms t0 tj} ms"
  let proposals ← IO.mkRef {}
  let plans ← IO.mkRef {}
  let fronts ← IO.mkRef []
  return prepared.map fun (est, tables, front, a', slimImports) =>
    { ast := a', imports := Thunk.pure slimImports, fileKey, budget, est, tables, front, fronts,
      modules := (est.map (·.2.2)).eraseDups, selected,
      interfaceDemand := demandedInterfaces front.2 (front.2.selected selected), force,
      givenLines, fuel, quiet, t0, proposals, plans }

/-- The units a prepared file's selection checks, in the order their checks
run: the leaders of the groups the selection names (`Front.selected`). -/
def PreparedFile.units (p : PreparedFile) : List Nat := p.fr.selected p.selected

/-- Share initialization typing across groups reading the same ordered qualified effects. -/
def PreparedFile.frontAt (p : PreparedFile) (imports : SourceClaimJson.GroupImports) :
    IO (SourceClaimJson.PlanningFront p.force) := do
  if let some f := (← p.fronts.get).find? (·.qualified == imports.qualified) then return f
  let f : SourceClaimJson.PlanningFront p.force :=
    { claims := p.front.1, raw := p.fr, qualified := imports.qualified }
  return f

/-- Postorder on the graph of groups. Each edge names its target's leader. -/
private def orderedGroups (fr : SourceClaimJson.Front) (roots : List Nat)
    (visited : Std.HashSet Nat) (answered : Nat → Bool := fun _ => false) : List Nat :=
  SourceClaimJson.PassProposals.postorder fr.groupTable.size
    (fun g => fr.dependencies (fr.group g)) roots (fun g => visited.contains g || answered g)

/-- The lower groups in the order their proposals enter this group's input. -/
def groupsBelow (fr : SourceClaimJson.Front) (i : Nat) : List Nat :=
  let leader := fun j => (fr.group j).head?.getD j
  orderedGroups fr (((fr.group i).flatMap fr.edges).map leader) (({} : Std.HashSet Nat).insert (leader i))

/-- Whether a group's inferred interface may be consumed by another group,
recursive members, or an explicit effect contract. -/
def PreparedFile.needsInterface (p : PreparedFile) (i : Nat) : Bool :=
  let group := p.fr.group i
  let own := group.filterMap fun j => (p.fr.units[j]?).map (·.1.name)
  !p.force.isEmpty || p.interfaceDemand.contains i ||
    group.any (fun j => (p.fr.units[j]?).any fun (fn, _, init) =>
      (if init.isSome then p.fr.init else fn.body).any (fun st => (SourceElaboration.stmtNames st).any own.contains) ||
        fn.stated.isSome)

def memberError (plan : Except String SourceClaimJson.FilePlans) (unit : SourceClaimJson.UnitRef) :
    Except String (String × String) := do
  let f ← plan
  let some i := f.fr.unitReferences.finIdxOf? unit | throw "missing elaboration unit"
  let some (.error reason) := f.plans[i.val]? | throw "missing elaboration error"
  return (reason, f.beforePass i.val true reason)

def failureMessage (failure : GroupProjection.StoredFailure) (sites : GroupProjection.Sites)
    (plan : Except String SourceClaimJson.FilePlans) (fuel : Nat) : Except String String :=
  match failure with
  | .planning reason => pure (match plan with | .error msg => msg | .ok _ => reason)
  | .text msg => pure msg
  | .located msg => msg.print sites (fun n => do n.read (← plan) fuel)
  | .elaboration unit => (memberError plan unit).map Prod.snd
  | .expression unit index exhausted => do
    let f ← plan
    let some i := f.fr.unitReferences.finIdxOf? unit | throw "missing expression obligation unit"
    let some (.ok (.graph _ _ r)) := f.plans[i.val]? | throw "missing expression obligation graph"
    let some obligation := r.obligations[index]? | throw "missing expression obligation"
    if exhausted then
      let result := ExpressionClaims.produceUsing (LabelStore.StoreView.graph r.types)
        (LabelStore.StoreView.images r.types) r.searchLabels (LabelStore.StoreView.valid r.types)
        (LabelStore.StoreView.projection r.types) fuel r.obligations
      if let .error reason := result then
        if SourceClaimJson.expressionObligation? reason == some (index, true) then return reason
      throw "missing exhausted expression comparison"
    return obligation.failure index fuel (LabelStore.StoreView.projection r.types)

/-- A line on standard output, flushed: a reader of the stream sees it as
soon as it is written. -/
def printFlushed (line : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush

end Verification.RequestCli
