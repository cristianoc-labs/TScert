module

public import Verification.Semantics.Reach.Confinement
public import Verification.Programs.LocalConfinement
public import Verification.Programs.ModuleConfinement
meta import Verification.Programs.ModuleConfinement
meta import Verification.Source.Fragment
public import Verification.Programs.SinglePass
public import Verification.Programs.EffectSpecCheck
public import Verification.Programs.PromiseCalls


/-! Controls for checked local-object confinement (`Confinement`,
`LocalConfinement`, `SinglePass.checkWalkConfinement`).

Each theorem verifies that the checked verifier refuses a forged confinement
table (`LocalConfinement.Table`) or refutes an unsound relaxation of the
confinement rules:
1. `scalar_outside_can_store_object`: `Footprints.Change.scalar` (and `.init`)
   outside `Priv` admits storing an object value, which is why
   `LocalConfinement.frameConfined` requires strictly `.keep` outside
   `owned`/`ownedArr`.
2. `forged_start_nonempty_refused`: `SinglePass.checkWalkConfinement` refuses a
   forged table whose `start` entry claims a non-empty `owned` set.
3. `forged_missing_holder_refused`: `LocalConfinement.checkNode` refuses a
   forged table that allocates a fresh object into `owned` but omits the result
   slot from `holders` at the successor node.
4. `forged_framed_callback_mentioning_holder_refused`: `LocalConfinement.checkNode`
   refuses a forged table that puts a call into `framedNodes` when the call
   passes a slot in `holders`.
5. `forged_write_escape_refused`: `LocalConfinement.checkNode` refuses a forged
   table that keeps `owned` across writing a `holder` slot into a field of a
   non-owned object.
6. `forged_unverified_call_refused`: `LocalConfinement.checkNode` refuses a
   forged table that keeps `owned` across an `.invoke` mentioning a holder when
   no confined step derivation is supplied. -/

namespace Verification.LocalConfinement.Controls
open Verification Verification.Footprints Verification.ControlFlow Verification.ProgramTyping
open Verification.PositiveGraphs Verification.PositiveCertificates Verification.CertificateProducer
open Verification.LocalConfinement

private def emptyG : NormalGraph Nat :=
  { rows := fun
      | 0 => [.num]
      | _ => [] }

private def emptyImg : InstanceImageCheck emptyG := finiteInstanceImages emptyG

private def noCodes : CodeEntry Nat → Bool := fun _ => false

private def numTy : Ty Nat := [0]
private def objTy : Ty Nat := [1]

/-- `Change.scalar` and `Change.init` permit replacing `undefined` with an
object value, so a `scalar` or `init` frame outside `Priv` can leak a private
object into an outside heap cell. -/
theorem scalar_outside_can_store_object :
    let obj : Val := .objAt [(.str "i", 0)] .absent 1
    Change.Holds .scalar 0 .undef obj ∧ Change.Holds .init 0 .undef obj := by
  refine ⟨.inr ⟨by rfl, by rfl, by rfl⟩, .inr ⟨by rfl, by rfl⟩⟩

/-- A forged table claiming `owned = [0]` at `start` is refused by
`SinglePass.checkWalkConfinement`. -/
theorem forged_start_nonempty_refused :
    let P : Program := [⟨.nul, .ret, none⟩]
    let claims : List (PointClaim Nat) := [⟨[objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{ owned := [0], holders := [0] }], framedNodes := [], allocPriv := [] }
    let w : SinglePass.Walk Nat :=
      { labels := #[{}], incoming := #[[]], incomingImpl := #[[]], incomingEdges := #[[]] }
    SinglePass.checkWalkConfinement emptyG emptyImg noCodes [] P claims 0 1 forged w = false := by
  decide

/-- A forged table that puts a freshly allocated object into `owned` at node 1
while omitting slot 0 from `holders` is refused by `LocalConfinement.checkNode`. -/
theorem forged_missing_holder_refused :
    let n0 : Node := ⟨.makeAt .absent [.str "i"] [.num 0], .bind { label := 1, mapping := none }, none⟩
    let claims : List (PointClaim Nat) := [⟨[], objTy⟩, ⟨[objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{}, { owned := [0], holders := [] }]
        framedNodes := []
        allocPriv := [0] }
    LocalConfinement.checkNode emptyG emptyImg noCodes [] claims forged 0 n0 claims[0]! {} none = false := by
  decide

/-- A forged table that marks a callback invocation passing a holder (`var 0`)
as framed (`framedNodes := [0]`) is refused by `LocalConfinement.checkNode`. -/
theorem forged_framed_callback_mentioning_holder_refused :
    let n0 : Node := ⟨.invoke (.var 1) .undef [.var 0], .ret, none⟩
    let claims : List (PointClaim Nat) := [⟨[objTy, objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{ owned := [0], holders := [0] }]
        framedNodes := [0]
        allocPriv := [] }
    LocalConfinement.checkNode emptyG emptyImg noCodes [] claims forged 0 n0 claims[0]! {} none = false := by
  decide

/-- A forged table that keeps `owned = [0]` across writing holder `var 0` into a
field of non-owned `var 1` is refused by `LocalConfinement.checkNode`. -/
theorem forged_write_escape_refused :
    let n0 : Node := ⟨.writeAt (.str "cur") (.var 1) (.var 0), .effect { label := 1, mapping := none }, none⟩
    let claims : List (PointClaim Nat) := [⟨[objTy, objTy], numTy⟩, ⟨[objTy, objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{ owned := [0], holders := [0] }, { owned := [0], holders := [0] }]
        framedNodes := []
        allocPriv := [] }
    LocalConfinement.checkNode emptyG emptyImg noCodes [] claims forged 0 n0 claims[0]! {} none = false := by
  decide

/-- A forged table that keeps `owned = [0]` across a call passing holder `var 0`
without a checked confined derivation is refused by `LocalConfinement.checkNode`. -/
theorem forged_unverified_call_refused :
    let n0 : Node := ⟨.invoke (.var 1) .undef [.var 0], .effect { label := 1, mapping := none }, none⟩
    let claims : List (PointClaim Nat) := [⟨[objTy, objTy], numTy⟩, ⟨[objTy, objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{ owned := [0], holders := [0] }, { owned := [0], holders := [0] }]
        framedNodes := []
        allocPriv := [] }
    LocalConfinement.checkNode emptyG emptyImg noCodes [] claims forged 0 n0 claims[0]! {} none = false := by
  decide

/-- A forged table with `modHolders = none` claiming non-empty `start.publicSlots`
is refused by `SinglePass.checkWalkConfinement`. -/
theorem forged_publicSlots_without_modHolders_refused :
    let P : Program := [⟨.nul, .ret, none⟩]
    let claims : List (PointClaim Nat) := [⟨[objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{ publicSlots := [0] }], framedNodes := [], allocPriv := [], modHolders := none }
    let w : SinglePass.Walk Nat :=
      { labels := #[{}], incoming := #[[]], incomingImpl := #[[]], incomingEdges := #[[]] }
    SinglePass.checkWalkConfinement emptyG emptyImg noCodes [] P claims 0 1 forged w = false := by
  decide

/-- A forged table with `modHolders = none` claiming non-empty `modOutsideNodes`
is refused by `SinglePass.checkWalkConfinement`. -/
theorem forged_modOutsideNodes_without_modHolders_refused :
    let P : Program := [⟨.nul, .ret, none⟩]
    let claims : List (PointClaim Nat) := [⟨[objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{}], framedNodes := [], allocPriv := [], modHolders := none,
        modOutsideNodes := [(0, CallEffects.EffectSpec.modStateOnly)] }
    let w : SinglePass.Walk Nat :=
      { labels := #[{}], incoming := #[[]], incomingImpl := #[[]], incomingEdges := #[[]] }
    SinglePass.checkWalkConfinement emptyG emptyImg noCodes [] P claims 0 1 forged w = false := by
  decide

/-- A forged table with `modHolders = some [0]` placing the confined holder slot `0`
into `start.publicSlots` is refused by `SinglePass.checkWalkConfinement`. -/
theorem forged_modHolder_in_publicSlots_refused :
    let P : Program := [⟨.nul, .ret, none⟩]
    let claims : List (PointClaim Nat) := [⟨[objTy, objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{ publicSlots := [0, 1] }], framedNodes := [], allocPriv := [], modHolders := some [0] }
    let w : SinglePass.Walk Nat :=
      { labels := #[{}], incoming := #[[]], incomingImpl := #[[]], incomingEdges := #[[]] }
    SinglePass.checkWalkConfinement emptyG emptyImg noCodes [] P claims 0 2 forged w = false := by
  decide

/-- A forged table claiming non-empty `start.freshFields` is refused by
`SinglePass.checkWalkConfinement`. -/
theorem forged_start_freshFields_refused :
    let P : Program := [⟨.nul, .ret, none⟩]
    let claims : List (PointClaim Nat) := [⟨[objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{ freshFields := [0] }], framedNodes := [], allocPriv := [], modHolders := some [] }
    let w : SinglePass.Walk Nat :=
      { labels := #[{}], incoming := #[[]], incomingImpl := #[[]], incomingEdges := #[[]] }
    SinglePass.checkWalkConfinement emptyG emptyImg noCodes [] P claims 0 1 forged w = false := by
  decide

/-- A forged table marking a non-call write node in `modOutsideNodes` is refused
by `LocalConfinement.checkNode`. -/
theorem forged_modOutsideNode_non_call_refused :
    let n0 : Node := ⟨.writeAt (.str "x") (.var 0) (.num 1), .effect { label := 1, mapping := none }, none⟩
    let claims : List (PointClaim Nat) := [⟨[objTy], numTy⟩, ⟨[objTy], numTy⟩]
    let forged : LocalConfinement.Table :=
      { nodes := #[{ publicSlots := [0] }, { publicSlots := [0] }]
        framedNodes := []
        allocPriv := []
        modHolders := some []
        modOutsideNodes := [(0, CallEffects.EffectSpec.modStateOnly)] }
    LocalConfinement.checkNode emptyG emptyImg noCodes [] claims forged 0 n0 claims[0]! {} none = false := by
  decide

end Verification.LocalConfinement.Controls

namespace Verification.ModuleConfinement.Controls
open Verification Verification.Fragment Verification.ModuleConfinement

private meta def sp : Span := (0, 0)

private meta def mkFn (name : String) (params : List String) (body : List Stmt) : Fn :=
  { name, namePos := sp
    params := params.map fun p => { name := p, ty := .null }
    ret := .null, body, convertsReceiver := false, async := false, stated := none }

private meta def mkBind (name : String) (init : Expr) : Binding :=
  { name, namePos := sp, annot := none, init }

private meta def newMap : Expr := .construct sp (.var sp "Map") [] [] []
private meta def newWeakMap : Expr := .construct sp (.var sp "WeakMap") [] [] []
private meta def newU16 (arg : Expr) : Expr := .construct sp (.var sp "Uint16Array") [arg] [] []

-- Positive: unexported `let` cell, `const` Map, nested `WeakMap<K, Map>`,
-- lazy `Uint16Array` written via `%ByteSet%`, regex literal, and confined
-- `lazyRegExp`-style closure factory each receive their exact `ConfinedKind`.
#guard
  let init : List Stmt := [
    .mutables sp [mkBind "bias" (.lit sp (.vnum 0))],
    .constants sp [mkBind "rules" newMap],
    .constants sp [mkBind "nested" newWeakMap],
    .mutables sp [mkBind "buf" (.lit sp .vnull)],
    .constants sp [mkBind "pat" (.call sp (.var sp "%RegExp:abc%") [] [] [])],
    .constants sp [mkBind "lazyRe" (.call sp (.var sp "mkLazy") [] [] [])]
  ]
  let fns : List Fn := [
    mkFn "useAll" ["k", "n"] [
      .effect sp (.assign sp "bias" sp (.lit sp (.vnum 1))),
      .effect sp (.invoke sp (.read sp (.str "set") (.var sp "rules")) [.var sp "k", .lit sp (.vnum 2)] [] []),
      .mutables sp [mkBind "inner" (.invoke sp (.read sp (.str "get") (.var sp "nested")) [.var sp "k"] [] [])],
      .ite sp (.not sp (.var sp "inner")) [
        .effect sp (.assign sp "inner" sp newMap),
        .effect sp (.invoke sp (.read sp (.str "set") (.var sp "nested")) [.var sp "k", .var sp "inner"] [] [])
      ] none,
      .effect sp (.invoke sp (.read sp (.str "set") (.var sp "inner")) [.var sp "k", .lit sp (.vnum 3)] [] []),
      .ite sp (.not sp (.var sp "buf")) [
        .effect sp (.assign sp "buf" sp (newU16 (.var sp "n")))
      ] none,
      .effect sp (.call sp (.var sp "%ByteSet%") [.var sp "buf", .lit sp (.vnum 0), .lit sp (.vnum 7)] [] []),
      .effect sp (.invoke sp (.read sp (.str "test") (.var sp "pat")) [.var sp "k"] [] []),
      .ret sp (.call sp (.var sp "lazyRe") [.var sp "k"] [] [])
    ],
    mkFn "mkLazy" [] [
      .mutables sp [mkBind "re" (.lit sp .vnull)],
      .ret sp (.lambda sp none [] [] [] false none none none false []
        (.block sp [
          .ite sp (.not sp (.var sp "re")) [
            .effect sp (.assign sp "re" sp (.construct sp (.var sp "RegExp") [.lit sp (.vstr "xyz")] [] []))
          ] none,
          .ret sp (.var sp "re")
        ]))
    ]
  ]
  classifyModule init fns [] [] false == [
    ⟨"bias", .cell⟩,
    ⟨"rules", .container⟩,
    ⟨"nested", .nestedContainer⟩,
    ⟨"buf", .lazyContainer⟩,
    ⟨"pat", .regex⟩,
    ⟨"lazyRe", .closure⟩
  ]

-- Negative: exported bindings, `omittedMentions`, and modules with `hasAbsent = true`
-- are excluded from `classifyModule`.
#guard
  let init : List Stmt := [
    .constants sp [mkBind "exportedCache" newMap],
    .constants sp [mkBind "omittedCache" newMap],
    .constants sp [mkBind "privateCache" newMap]
  ]
  classifyModule init [] ["omittedCache"] ["exportedCache"] false == [⟨"privateCache", .container⟩] &&
  classifyModule init [] [] [] true == []

-- Negative: returning a container (`leaked`), mutating a non-fresh stored
-- parameter (`badMap`), returning a `%ByteSubarray%` view (`badViews`), or
-- shadowing a container constructor (`Uint16Array`) each prevent confined
-- container classification.
#guard
  let init : List Stmt := [
    .constants sp [mkBind "leaked" newMap],
    .constants sp [mkBind "badMap" newMap],
    .constants sp [mkBind "badViews" (newU16 (.lit sp (.vnum 4)))],
    .constants sp [mkBind "Uint16Array" (.var sp "fakeCtor")],
    .constants sp [mkBind "shadowed" (newU16 (.lit sp (.vnum 4)))]
  ]
  let fns : List Fn := [
    mkFn "leak" [] [.ret sp (.var sp "leaked")],
    mkFn "absorbAndMutate" ["k", "xs"] [
      .effect sp (.invoke sp (.read sp (.str "set") (.var sp "badMap")) [.var sp "k", .var sp "xs"] [] []),
      .constants sp [mkBind "got" (.invoke sp (.read sp (.str "get") (.var sp "badMap")) [.var sp "k"] [] [])],
      .effect sp (.invoke sp (.read sp (.str "push") (.var sp "got")) [.lit sp (.vnum 1)] [] [])
    ],
    mkFn "sub" [] [
      .ret sp (.call sp (.var sp "%ByteSubarray%") [.var sp "badViews", .lit sp (.vnum 0), .lit sp (.vnum 2)] [] [])
    ]
  ]
  classifyModule init fns [] [] false == []

-- Negative: returning the `this` result of a return-self mutating method
-- (`arr.reverse()`, `m.set(k, v)`) escapes the container, and storing a
-- non-fresh second argument via `push(0, xs)` prevents nested-container
-- confinement when loaded elements are mutated.
#guard
  let init : List Stmt := [
    .constants sp [mkBind "revLeaked" (.arrayLit sp [] [])],
    .constants sp [mkBind "setLeaked" newMap],
    .constants sp [mkBind "multiPush" (.arrayLit sp [] [])]
  ]
  let fns : List Fn := [
    mkFn "leakRev" [] [.ret sp (.invoke sp (.read sp (.str "reverse") (.var sp "revLeaked")) [] [] [])],
    mkFn "leakSet" ["k"] [.ret sp (.invoke sp (.read sp (.str "set") (.var sp "setLeaked")) [.var sp "k", .lit sp (.vnum 1)] [] [])],
    mkFn "stashSecond" ["xs"] [
      .effect sp (.invoke sp (.read sp (.str "push") (.var sp "multiPush")) [.lit sp (.vnum 0), .var sp "xs"] [] []),
      .constants sp [mkBind "got" (.index sp none (.var sp "multiPush") (.lit sp (.vnum 1)))],
      .effect sp (.invoke sp (.read sp (.str "push") (.var sp "got")) [.lit sp (.vnum 1)] [] [])
    ]
  ]
  classifyModule init fns [] [] false == []

end Verification.ModuleConfinement.Controls

namespace Verification.EffectSpecCheck.Controls
open Verification Verification.Footprints Verification.CallEffects Verification.EffectSpecCheck

/-- A field write to a `modOwned` slot fits `EffectSpec.modStateOnly`, whereas
the same write to a non-`modOwned` parameter slot is refused. -/
theorem modOwned_field_write_accepted_and_param_refused :
    let sp := EffectSpec.modStateOnly
    let pre : SpecNode := { modOwned := [0] }
    stepRegionFitsMod sp some pre (.field 0 (.str "a")) .any = true ∧
    stepRegionFitsMod sp some pre (.field 1 (.str "a")) .any = false := by
  decide

/-- Spine and element writes to a `modOwnedArr` slot fit `EffectSpec.modStateOnly`,
whereas writes to a non-`modOwnedArr` parameter slot are refused. -/
theorem modOwnedArr_write_accepted_and_param_refused :
    let sp := EffectSpec.modStateOnly
    let pre : SpecNode := { modOwnedArr := [0] }
    stepRegionFitsMod sp some pre (.spine 0 []) .extend = true ∧
    stepRegionFitsMod sp some pre (.cells 0) .any = true ∧
    stepRegionFitsMod sp some pre (.spine 1 []) .extend = false ∧
    stepRegionFitsMod sp some pre (.cells 1) .any = false := by
  decide

/-- `rewriteCalleeSpec` drops entries on `freshArr` actuals and rewrites
entries on `modOwned` / `modOwnedArr` actuals to `.modState`, while preserving
entries on external parameter actuals untouched. -/
theorem rewriteCalleeSpec_fresh_and_confined :
    let t : Tm := .invoke (.var 9) (.var 0) [.var 1, .var 2]
    let pre : SpecNode := { freshArr := [1], modOwned := [0], modOwnedArr := [0] }
    let csp : EffectSpec :=
      { entries := [
          (.base (.fields 0), .any),
          (.base (.cells 1), .grow),
          (.base (.spine 2 []), .extend)
        ]
        dflt := .keep }
    (rewriteCalleeSpec pre t csp).entries = [
      (.modState, .any),
      (.base (.spine 2 []), .extend)
    ] := by
  decide

/-- A forged start table claiming `modOwned`, `modOwnedArr`, `modNested`, or
`modLazy` outside `ConfinedEntry` is refused by `checkStartEntry`. -/
theorem forged_confined_start_refused :
    checkStartEntry { nodes := #[{ modOwned := [0] }] } 0 {} = false ∧
    checkStartEntry { nodes := #[{ modOwnedArr := [0] }] } 0 {} = false ∧
    checkStartEntry { nodes := #[{ modNested := [0] }] } 0 {} = false ∧
    checkStartEntry { nodes := #[{ modLazy := [0] }] } 0 {} = false ∧
    checkStartEntry { nodes := #[{ modOwned := [0] }] } 0 { modOwned := [0] } = true := by
  decide

/-- Under `publicSlot`, `PromiseCalls.specKeepsRegion` and `specKeptReaches`
keep every public-rooted concrete region and public reach region across
`EffectSpec.modStateOnly` and mixed `{ p.** : keep, @state : any, else : any }`,
while refusing non-public slots (such as confined module holders). -/
theorem promiseCalls_modState_caller_framing :
    let spMod := EffectSpec.modStateOnly
    let spMix : EffectSpec :=
      { entries := [(.reach 0 [⟨[], ["widths", "flags"], false⟩], .keep), (.modState, .any)], dflt := .any }
    let pub : Nat → Bool := fun x => x == 0
    PromiseCalls.specKeepsRegion spMod [] (.spine 0 ["widths"]) pub = true ∧
    PromiseCalls.specKeepsRegion spMod [] (.field 0 (.str "flags")) pub = true ∧
    PromiseCalls.specKeepsRegion spMod [] (.spine 1 ["widths"]) pub = false ∧
    PromiseCalls.specKeepsRegion spMod [] (.spine 0 ["widths"]) = false ∧
    PromiseCalls.specKeptReaches spMix pub = [(0, [⟨[], ["widths", "flags"], false⟩])] ∧
    PromiseCalls.specKeptReaches spMix = [] := by
  decide

end Verification.EffectSpecCheck.Controls
