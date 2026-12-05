module

public import Verification.Source.Lowering.Expression
public import Verification.Source.Lowering.Control
public import Verification.Source.Lowering.Operands
public import Verification.Source.FragmentTypes

public section

namespace Verification.SourceElaboration
open CallEffects (Arrow RestArrow Contract Effect)
open Lean ProgramTyping PositiveRules ControlFlow CertificateProducer RequestJson
open Fragment LabelStore
open EquationGraphs (Tree)

namespace LoweringAtoms

set_option maxHeartbeats 1000000

/-- An original expression's contents are checked after its value is produced,
before subsequent operations can change the heap. Saved-value reads carry no
new observation of their source expression. -/
@[nospecialize] partial def observeExprCurrent (fc : SourceClaims.Function Tree)
    (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree)) (source : Span)
    (A : Ty Tree) (next : Target) : Compiler Target := do
  match fc.exprCurrent.lookup source with
    | none => pure next
    | some asserted =>
      -- An observation the cell's contract implies holds wherever the cell
      -- is read: a located inclusion (`persistentObservation`), as at a
      -- closure's entry, which knows nothing of the heap. Any other is a fact
      -- of this point, which every edge into it must establish.
      let T ← table
      let clauses := PositiveRules.expand (SourceTypes.graph T) A
      let invariant := fun (fld : PropKey) => do
        if clauses.isEmpty then none
        let ws ← clauses.mapM fun (c : PositiveNormalization.Clause (Ty Tree)) => match c with
          | PositiveNormalization.Clause.refs W [] [] [] [] [] [] => (Stored.views W).lookup fld
          | _ => none
        some ws.flatten.eraseDups
      let (uniform, pointwise) := asserted.partition fun (fld, R) =>
        (invariant fld).any (within T · R)
      for (fld, R) in uniform do persistentObservation ⟨"",some source⟩ source A fld R
      let facts ← pointwise.mapM fun (fld, R) => do
        let answer ← match HeapKnowledge.atoms (SourceTypes.graph T) R, invariant fld with
          | none, some C => answerAtoms C R
          | _, _ => pure none
        return (⟨0,ValueSets.ofAtoms (← answer.getDM (contents R)),fld⟩ : HeapFacts.Fact)
      checkpoint source (A::Γ) facts next (scope := held ⟨"",some source⟩ :: scope)

/-- The throw of a fresh object owning no key, emitted for `Δ`: the
abstraction `binopThrows` throws for a `TypeError` JavaScript allocates
(`Calculus.thrownError`). -/
@[nospecialize] def raiseTypeError (pos : Span) (Δ : List (Ty Tree)) (scope : List (ScopeBinding Tree))
    (label : String) : Compiler Target := do
  let E ← lower (SourceTypes.use (.refs [] [] [] [] [] [⟨true, []⟩]))
  recordHints [E]
  let raise ← emitAt pos (.throw (.var 0)) .ret ([E] :: Δ) [] label
    (scope := held ⟨"",some pos⟩ :: scope)
  emitAt pos (.makeAt .absent [] []) (.bind raise) Δ [E] label (scope := scope)

/-- JavaScript throws a `TypeError` at a member access of `null` or
`undefined`, before the access (PROGRAM-TYPING, "a member of `null` or
`undefined`"). The operand in slot `o` of `K` is tested: a nullish one
throws a fresh object owning no key, the abstraction `binopThrows` throws for
the error, and the others continue at `next`, emitted for `K` with slot `o`
refined to the values other than `null` and `undefined`, and with it each
slot of `aliases`, which holds the same value. -/
@[nospecialize] def nullishGuard (pos : Span) (K : List (Ty Tree)) (o : Nat) (N : Ty Tree)
    (scope : List (ScopeBinding Tree)) (next : Target) (aliases : List Nat := []) : Compiler Target := do
  let refined := fun (t : Target) => (⟨t.label, some ((t.mapping.getD (List.range K.length)).map
    (fun i => if i == o then 0 else i+1))⟩ : Target)
  let past := fun (t : Target) => (⟨t.label, some ((t.mapping.getD (List.range K.length)).map
    (fun i => if i == o || aliases.contains i then 0 else i+1))⟩ : Target)
  let raise ← raiseTypeError pos (K.set o N) scope "nullish-member"
  let some B := K[o]? | throw "internal nullish guard slot"
  emitAt pos (.var o) (.tagBind .isNullish (refined raise) (past next)) K B "tag-dispatch" (scope := scope)

/-- `next`, emitted for `K` with slot `o` at `F`, behind a nullish guard
where `split` holds one. -/
@[nospecialize] def guarded (pos : Span) (K : List (Ty Tree)) (o : Nat) (split : Option (Ty Tree × Ty Tree))
    (scope : List (ScopeBinding Tree)) (next : Target) : Compiler Target :=
  match split with
  | none => pure next
  | some (N, _) => nullishGuard pos K o N scope next

/-- The slots holding the value a member read's receiver `a` reads: the
immutable binding or owned local it names, and the one the execution plan
saved it from while that one still holds it (`executionOrigins`). -/
@[nospecialize] def readAliases (scope : List (ScopeBinding Tree)) (a : Fragment.Expr) : Compiler (List Nat) := do
  let .var _ n := a | return []
  let origin := match (← executionOrigins).lookup n with
    | some (.var _ o) => if o == n then none else valueSlot scope o
    | _ => none
  return ((valueSlot scope n).toList ++ origin.toList).eraseDups

/-- **A completed member read narrows its receiver.** A read `a.f` throws
where `a` is `null` or `undefined` (`nullishGuard`), so past it the slots
holding `a`'s value hold it without `null` and `undefined`: each slot of
`readAliases`, the first `a`'s own, at its type's slice. None where that
type admits neither, or nothing else. -/
@[nospecialize] def readNarrowing (scope : List (ScopeBinding Tree))
    (Γ : List (Ty Tree)) (e : Fragment.Expr) : Compiler (List (Nat × Ty Tree)) := do
  let .read _ _ a := e | return []
  let n :: rest ← readAliases scope a | return []
  let some T := Γ[n]? | return []
  let some (_, F) := nullishSplit (SourceTypes.graph (← table)) T | return []
  return (n :: rest).map (·, F)

/-- **A negation of a decided operand.** `!a` where `a`'s type `B` answers
truthiness one way, `q`: the part of the negation's claim `A` holding
`!q`'s truthiness. None where `B` admits both answers or that part is
empty. -/
def decidedNegation (G : PositiveGraphs.NormalGraph Tree) (A B : Ty Tree) : Option (Ty Tree) :=
  let part := fun (q : Bool) =>
    let S := BranchRefinement.tagSlice G A .truthy (!q)
    if S.isEmpty then none else some S
  if decide (Answers G B .truthy true) then part true
  else if decide (Answers G B .truthy false) then part false
  else none

/-- `Γ` past a member read: its receiver's slots narrowed (`readNarrowing`). -/
def narrowed (Γ : List (Ty Tree)) (narrowing : List (Nat × Ty Tree)) : List (Ty Tree) :=
  narrowing.foldl (fun Γ (i, F) => Γ.set i F) Γ

/-- Call lowering compiles its operands through the supplied atomic compiler. -/
@[nospecialize] private def compileCall
    (compile : List (ScopeBinding Tree) → List (Ty Tree) → Fragment.Expr → Target → Compiler Target)
    (fc : SourceClaims.Function Tree) (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree))
    (e callee : Fragment.Expr) (args : List Fragment.Expr) (A : Ty Tree) (next : Target) : Compiler Target := do
  let original := (← originalExpression).getD e
  let savedReceiver ← match (← savedReceiver) with
    | none => pure none
    | some name => do
      let some (i, .value) := resolve scope name
        | throw "internal execution plan: missing saved call receiver"
      let some O := Γ[i]? | throw "internal execution plan: saved receiver type"
      pure (some (i, O))
  -- A method of a nullish object throws before the member is read, the key
  -- evaluated first: the object is read past a guard (`nullishGuard`).
  let objSplit : Option (Ty Tree × Ty Tree) ← match e with
    | .invoke _ (.read _ _ o) _ _ _ | .invoke _ (.index _ _ o _) _ _ _ | .invoke _ (.elemAt _ o _) _ _ _ => do
      pure (nullishSplit (SourceTypes.graph (← table)) (← exprType fc o))
    | _ => pure none
  let objectType := fun (o : Fragment.Expr) => do
    let O ← exprType fc o
    pure ((objSplit.map (·.2)).getD O)
  let sourceArgs := match original with
    | .call _ _ xs _ _ _ | .invoke _ _ xs _ _ | .callWithReceiver _ _ _ xs => xs
    | _ => args
  let operands := match e with
    | .callWithReceiver _ _ receiver _ => receiver :: args
    | _ => args
  let spreads := match e with
    | .call _ _ _ s _ _ | .invoke _ _ _ s _ => s
    | _ => []
  -- A method call saves the object, a computed key, then the method read
  -- from it; the method is the callee and the object the receiver. The
  -- saved slots sit where a plain call's one callee slot does.
  let method : Option (Fragment.Expr × Option Fragment.Expr × (Tm → Tm)) ← match e with
    | .invoke _ (.read _ fld o) _ _ typeArgs => do
      let O ← objectType o
      explicitInstance e.span O (← exprType fc callee) fld typeArgs
      let G := SourceTypes.graph (← table)
      pure (some (o, none, memberHead G O fld))
    | .invoke _ (.index _ (some fld) o key) _ _ typeArgs => do
      let O ← objectType o
      explicitInstance e.span O (← exprType fc callee) fld typeArgs
      let G := SourceTypes.graph (← table)
      pure (some (o, some key, memberHead G O fld))
    | .invoke _ (.elemAt _ o key) _ _ typeArgs => do
      if !typeArgs.isEmpty then
        throw (locatedRefusal (← table) e.span .schemeElimination
          ("explicit type arguments on an element call are outside the fragment: an element that " ++
            "is a generic closure is claimed at a quantified callable, which the claim format does not encode"))
      let K ← exprType fc key
      let index ← arrayKeyTerm key.span K
      pure (some (o, some key, fun obj => .elemAt (.readAt SourceTypes.spineField obj) index))
    | .invoke .. => throw "a method call's target must name a field or an element"
    | _ => pure none
  let headType ← exprType fc callee
  let B ← match original, savedReceiver with
    | .invoke _ originalCallee _ _ _, some _ => exprType fc originalCallee
    | _, _ => pure headType
  -- A method of an object of a union whose alternatives read different
  -- members, `x.toString()` on `string | number`, or of a union of objects,
  -- is read and called in one step dispatched on the object
  -- (`dispatchCallTerm`), after the actuals: so no actual may run code.
  let dispatch : Option PropKey ← if savedReceiver.isSome then executionDispatch fc original
    else match e, method, callee with
    | .invoke _ _ _ [] _, some (o, none, _), .read _ fld _ => do
      let O ← objectType o
      let plain : Fragment.Expr → Bool := fun a => match a with
        | .var .. | .lit .. => true
        | _ => false
      let G := SourceTypes.graph (← table)
      pure (if Lowering.dispatchesCall G O B fld (args.all plain) then some fld else none)
    | _, _, _ => pure none
  let headTys : List (Ty Tree) ← match method, dispatch with
    | none, _ => pure [headType]
    | some (o, _, _), some _ => do pure [← objectType o]
    | some (o, key, _), none => do
      let O ← objectType o
      let keyTy ← key.mapM (exprType fc)
      pure (B :: keyTy.toList ++ [O])
  let headScope := match method, dispatch with
    | none, _ => [held ⟨"",some callee.span⟩]
    | some (o, _, _), some _ => [held ⟨"",some o.span⟩]
    | some (o, key, _), none => held ⟨"",some callee.span⟩ ::
        (key.map fun k => held ⟨"",some k.span⟩).toList ++ [held ⟨"",some o.span⟩]
  let h := headTys.length
  -- Into a variadic callee a spread may be anywhere among the actuals past
  -- the fixed ones. The call reads a spread once every actual is evaluated;
  -- a spread followed by an actual that runs code is therefore copied where
  -- it is written, `[...xs]`, and the call spreads the copy, which nothing
  -- else can reach. Into fixed parameters each spread stands for a tuple's
  -- required positions, read once every actual is evaluated: no actual
  -- after the first spread may run code.
  let calleeGraph := SourceTypes.graph (← table)
  let restSignatures := ProgramTyping.restSigs calleeGraph B
  let variadic := !restSignatures.isEmpty
  -- A rest that is one tuple contract, an argument pack's instance, takes
  -- a spread as fixed parameters do: its tuple's positions.
  -- A rest that is a packed binder's argument lists takes one spread of the
  -- spine of one of its values (`callPacked`).
  let packedRest := variadic && restSignatures.all fun ⟨_, (_, P), _, _⟩ =>
    P.any fun t => calleeGraph.parameterKinds t == some .packed
  let tupleRest := variadic && !packedRest && restSignatures.all fun ⟨_, (_, P), _, _⟩ =>
    (PositiveRules.restElem calleeGraph P).isNone
  let runsCode : Fragment.Expr → Bool := fun a => match a with
    | .var .. | .lit .. => false
    | _ => true
  let copied := if variadic && !tupleRest then spreads.filter fun i => (args.drop (i + 1)).any runsCode
    else []
  let spread := (!variadic || tupleRest) && !spreads.isEmpty
  let spreadOrder := spreads.eraseDups.mergeSort (· ≤ ·)
  if spread then
    let first := spreadOrder.headD args.length
    if (sourceArgs.drop (first + 1)).any runsCode then
      throw (locatedRefusal (← table) e.span .bindingAnnotation
        "a spread into fixed parameters followed by an actual that runs code is outside the fragment")
  let As₀ ← operands.mapM (exprType fc)
  -- A fixed tuple keeps its exact positions when copied. An unbounded
  -- copy uses the existing array-parts rule: its source spine must spread
  -- into the rest element, including undefined wherever it can have holes.
  let copyTypes ← copied.mapM fun i => do
    let G := SourceTypes.graph (← table)
    let some original := As₀[i]? | throw "a spread argument needs an operand"
    if let some S := spineOf G original then
      if let [.list T []] := PositiveRules.expand G S then
        if T.optional.isEmpty && T.rest.isNone then
          return (i, S)
    let some ⟨_, (_, P), _, _⟩ := (ProgramTyping.restSigs G B).head? | throw "a spread needs a variadic callee"
    let some E := PositiveRules.restElem G P
      | throw "a spread into a rest needs an element rest"
    let C ← lower (SourceTypes.use (.list ⟨[], [], some E, false, .dense⟩ []))
    recordHints [C]
    pure (i, [C])
  let As := As₀.zipIdx.map fun (A, i) =>
    (copyTypes.lookup i).getD A
  let n := As.length
  -- A spread stands for the required positions of its operand's tuple
  -- contract. Those elements are read here, after every other argument has
  -- been evaluated, which is where a call reads them; the operand is a name,
  -- so nothing is evaluated twice. No iterator of the source's own can be
  -- installed in this fragment, so the array's positions are what a spread
  -- yields (DESIGN.md, "Trust surface").
  let spreadElements : List (Nat × List (Ty Tree)) ← if !spread then pure [] else
    spreadOrder.mapM fun i => do
      let some arrayTy := As[i]? | throw "a spread argument needs an operand"
      let G := SourceTypes.graph (← table)
      let sourceSpine := match PositiveRules.expand G arrayTy with
        | [.list ..] => some arrayTy
        | _ => spineOf G arrayTy
      let some S := sourceSpine | throw "a spread argument needs a tuple contract"
      match PositiveRules.expand G S with
      | [.list T []] =>
        if !T.optional.isEmpty || T.rest.isSome then
          throw "a spread argument needs a tuple contract of required positions"
        pure (i, T.required)
      | _ => throw "a spread argument needs a tuple contract of required positions"
  let elements := spreadElements.flatMap (·.2)
  -- Each element's operand and its position in that operand's tuple.
  let sources : List (Nat × Nat) :=
    spreadElements.flatMap fun (i, Es) => (List.range Es.length).map (i, ·)
  let k := elements.length
  let anonymous := held ⟨"",some e.span⟩
  let temporaries := (operands.map fun a => held ⟨"",some a.span⟩).reverse ++ headScope
  let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
    (fun i => if i == 0 then 0 else i+n+h+k))⟩
  -- An actual sits above the elements a spread reads; a receiver, which is
  -- an operand and not an actual, sits below them all.
  -- A spread into fixed parameters is its elements, in order, where it is
  -- written.
  let argumentGraph := SourceTypes.graph (← table)
  let rawSpine := fun i => match PositiveRules.expand argumentGraph (As[i]?.getD []) with
    | [.list ..] => true
    | _ => false
  let actuals := ((List.range args.length).foldl (fun (g, out) i =>
      let v := Tm.var (k + args.length - 1 - i)
      match spreadElements.lookup i with
      | some Es => (g + Es.length, out ++ (List.range Es.length).map fun j => Tm.var (k-1-(g+j)))
      | none =>
        (g, out ++ [if copied.contains i || (spreads.contains i && rawSpine i) then .spread v
          else if spreads.contains i && variadic then .spread (.readAt SourceTypes.spineField v)
          else v])) (0, ([] : List Tm))).2
  let callEnv := elements.reverse ++ As.reverse ++ headTys ++ Γ
  let G := SourceTypes.graph (← table)
  let callScope := (List.replicate k anonymous) ++ temporaries ++ scope
  -- The alternatives' members, as the callee's claim names them, are the
  -- types the dispatched call is typed at.
  if dispatch.isSome then recordHints (B)
  let dispatchArms ← match dispatch, headTys.getLast? with
    | some fld, some O => primitiveArms callScope callEnv O fld
    | _, _ => pure []
  -- `.call` passes its first operand as the receiver; a plain call passes
  -- `undefined`.
  let callTerm := match savedReceiver with
    | some (i, O) => match dispatch with
      | some fld => dispatchCallTerm G O dispatchArms fld (k+n) actuals
      | none => Tm.invoke (.var (k+n)) (.var (k+n+h+i)) actuals
    | none => match e, dispatch, headTys.getLast? with
      | .callWithReceiver .., _, _ => Tm.invoke (.var (k+n)) (.var (k+n-1)) actuals
      | .invoke .., some fld, some O => dispatchCallTerm G O dispatchArms fld (k+n) actuals
      | .invoke .., _, _ => Tm.invoke (.var (k+n)) (.var (k+n+h-1)) actuals
      | _, _, _ => Tm.call (.var (k+n)) actuals
  -- The receiver the call passes, the `.call` operand or `undefined`, is
  -- checked where the call is made at the selected signature's receiver:
  -- a located obligation, apart from the call's own typing.
  -- The receiver's selected contract: a fixed signature taking these
  -- actuals, or the variadic signature the call uses.
  let receiverOf (Rr : Ty Tree) (actualTys : List (Ty Tree)) : Option (Ty Tree) :=
    if variadic then
      let sigs := ProgramTyping.restSigs G B
      ((sigs.find? fun sig => Rr.all sig.receiver.contains) <|> sigs.head?).map (·.receiver)
    else if spread then none
    else match PositiveRules.expand G B with
      | [.arrs L _] | [.callable _ _ L _ _] =>
        match selectSignature G L actualTys Rr with
        | .ok sig => some sig.receiver
        | .error _ => none
      | _ => none
  match savedReceiver with
  | some (i, O) =>
    if let some Rt := receiverOf O As then
      let plan := DirectProof.cast callEnv Rt (DirectProof.var callEnv (k+n+h+i) O)
      let source := (scope[i]?.bind (·.source.span)).getD original.span
      obligation source plan.goal (some plan) "method-receiver" callScope
  | none => match e, method with
    | .callWithReceiver _ _ r _, _ =>
      if let some R₀ := As.head? then
        if let some Rt := receiverOf R₀ (As.drop 1) then
          let plan := DirectProof.cast callEnv Rt (DirectProof.var callEnv (k+n-1) R₀)
          obligation r.span plan.goal (some plan) "method-receiver" callScope
    | .invoke .., some (o, _, _) =>
      if let some O := headTys.getLast? then
        if let some Rt := receiverOf O As then
          let plan := DirectProof.cast callEnv Rt (DirectProof.var callEnv (k+n+h-1) O)
          obligation o.span plan.goal (some plan) "method-receiver" callScope
    | _, _ =>
      if let some Rt := receiverOf [Labels.undef] As then
        if !admitsUndefined G Rt then
          let plan := DirectProof.cast callEnv Rt (DirectProof.node callEnv .undef [Labels.undef] .undef)
          obligation callee.span plan.goal (some plan) "method-receiver" callScope
  let call ← emitAt e.span callTerm (.bind drop) callEnv A
    (scope := (List.replicate k anonymous) ++ temporaries ++ scope)
  if let .call _ _ _ _ _ effectArgs := e then
    if !effectArgs.isEmpty then
      let resolveRoot := fun (root : String) => do
        match resolve callScope root with
        | some (slot, .value) => pure slot
        | some (_, _) => throw (locatedRefusal (← table) e.span .bindingAnnotation
            s!"effect argument root '{root}' must be an immutable binding")
        | none => throw (locatedRefusal (← table) e.span .bindingAnnotation
            s!"unknown effect argument root '{root}'")
      let resolveLocalSpec := fun (sp : Fragment.LocalEffectSpec) => do
        let entries ← sp.entries.mapM fun (reg, ch) => do
          let r : CallEffects.EffectRegion ← match reg with
            | .all => pure (.base .all)
            | .allFields => pure (.base .allFields)
            | .modState => pure .modState
            | .fields => pure .fields
            | .cls sel => pure (.base (.cls sel))
            | .path root fields key => pure (.base (.path (← resolveRoot root) fields key))
            | .pathFields root fields => pure (.base (.pathFields (← resolveRoot root) fields))
            | .pathCells root fields => pure (.base (.pathCells (← resolveRoot root) fields))
            | .reach root acc => pure (.reach (← resolveRoot root) acc)
          pure (r, ch)
        pure ({ entries := entries, dflt := sp.else } : CallEffects.EffectSpec)
      let resolved ← effectArgs.mapM fun arg => match arg with
        | .closed sp => PolyCallArg.closed <$> resolveLocalSpec sp
        | .var name => do
          let some idx ← effectParamIndex name
            | throw (locatedRefusal (← table) e.span .bindingAnnotation s!"unknown effect variable '{name}'")
          pure (.var idx)
        | .join name extra => do
          let some idx ← effectParamIndex name
            | throw (locatedRefusal (← table) e.span .bindingAnnotation s!"unknown effect variable '{name}'")
          pure (.join idx (← resolveLocalSpec extra))
      recordPolyCallArgs call.label resolved
  -- The reads run in position order, so they are emitted from the last back.
  let reads ← (List.range k).reverse.foldlM (fun next g => do
    let some E := elements[g]? | throw "a spread element has no contract"
    let some (i, j) := sources[g]? | throw "a spread element has no operand"
    let index ← indexTerm j
    let env := (elements.take g).reverse ++ As.reverse ++ headTys ++ Γ
    let source := if rawSpine i then Tm.var (g+n-1-i)
      else .readAt SourceTypes.spineField (.var (g+n-1-i))
    emitAt e.span (.elemAt source index)
      (.bind next) env E "spread-element"
      (scope := (List.replicate g anonymous) ++ temporaries ++ scope)) call
  let right ← operands.attach.zipIdx.reverse.foldlM (fun next (⟨arg,_⟩,i) => do
    let sc := (operands.take i |>.map fun a => held ⟨"",some a.span⟩).reverse ++
      headScope ++ scope
    let ctx := (As.take i).reverse ++ headTys ++ Γ
    if copied.contains i then
      -- The copy takes the operand's slot: the continuation sees the copied
      -- spine where it would have seen the array.
      let some A := As₀[i]? | throw "a spread argument needs an operand"
      let m := (next.mapping.getD (List.range (ctx.length + 1))).map fun j =>
        if j == 0 then 0 else j + 1
      let some C := As[i]? | throw "a spread argument needs an operand"
      let inits ← match PositiveRules.expand (SourceTypes.graph (← table)) C with
        | [.list T []] =>
          if T.optional.isEmpty && T.rest.isNone then
            (List.range T.required.length).mapM fun j => do
              return Tm.elemAt (.readAt SourceTypes.spineField (.var 0)) (← indexTerm j)
          else pure [.spread (.readAt SourceTypes.spineField (.var 0))]
        | _ => throw "a spread copy needs an array spine contract"
      let copy ← emitAt arg.span (.arrLit inits)
        (.bind ⟨next.label, some m⟩) (A :: ctx) C "spread-copy"
        (scope := held ⟨"",some arg.span⟩ :: sc)
      compile sc ctx arg ⟨copy.label, none⟩
    else compile sc ctx arg next) reads
  match method, dispatch with
  | none, _ => compile scope Γ callee right
  | some (o, _, _), some _ =>
    let O₀ ← exprType fc o
    compile scope Γ o (← guarded o.span (O₀::Γ) 0 objSplit (held ⟨"",some o.span⟩ :: scope) right)
  | some (o, key, readTerm), none =>
    -- The method is read from the saved object, below any saved key; a
    -- primitive's, by its shape (`dispatchTerm`).
    let saved := headTys.drop 1
    let objSlot := saved.length - 1
    let arms ← match callee, headTys.getLast? with
      | .read _ fld _, some O | .index _ (some fld) _ _, some O =>
        do pure (fld, ← primitiveArms (headScope.drop 1 ++ scope) (saved ++ Γ) O fld)
      | _, _ => pure ("", [])
    let term := if arms.2.isEmpty then readTerm (.var objSlot)
      else dispatchTerm arms.2 arms.1 objSlot (.readAt arms.1 (.var objSlot))
    let read ← emitAt callee.span term (.bind ⟨right.label, none⟩)
      (saved ++ Γ) B (scope := headScope.drop 1 ++ scope)
    let O₀ ← exprType fc o
    let read ← guarded callee.span (saved.dropLast ++ [O₀] ++ Γ) objSlot objSplit (headScope.drop 1 ++ scope) read
    let afterObject ← match key with
      | none => pure read
      | some key => do
        compile (held ⟨"",some o.span⟩ :: scope) (O₀::Γ) key read
    compile scope Γ o afterObject

/-- A family guard's test of the value in slot `i` (`Fragment.Expr.tagMember`
`e`): its domain's obligation, then the test of the slot, or a read of its
field into a slot of its own and the test of that, at the continuation
`cont` gives past the slots the nodes add. The read's link states what the
field holds, which the test's yields refine the slot's object by
(`PromiseCalls.memberYield`). Where the guard's audited behaviour admits
`undefined` and the slot may hold it, a dispatch on `undefined` comes first
(`guard-undefined`, HOST-FAMILIES.md, "Undefined arguments"): its value
throws a fresh `TypeError` (`throws`) or answers `false` (`answersFalse`),
and the test above runs on the rest, at the domain's obligation. -/
@[nospecialize] def memberAt (fc : SourceClaims.Function Tree)
    (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree)) (e : Fragment.Expr) (i : Nat)
    (cont : Nat → Continuation) : Compiler Target := do
  let .tagMember p domain field tags onUndefined _ := e | throw "internal lowering error: a family guard's test"
  let A ← exprType fc e
  let D ← lower (Fragment.translate domain)
  let G := SourceTypes.graph (← table)
  let some X := Γ[i]? | throw "internal lowering error: a family guard's slot"
  -- The test on the domain, the slot at `Γ`'s type.
  let test := fun (Γ : List (Ty Tree)) => do
    -- The value within the guard's domain, an obligation of its slot; the
    -- operand's claim is its evaluation's, the test's claim its node's.
    let check := DirectProof.var Γ i D
    obligation p check.goal (some check) "guard-domain" scope
    let some X := Γ[i]? | throw "internal lowering error: a family guard's slot"
    -- The test's derivation is one node per tag (`memberPlan`), whatever the
    -- tested value's type.
    match field with
    | none => emitPlanned p (memberPlan Γ i X A tags) (cont 0) Γ A "tag-dispatch" (scope := scope)
    | some fld =>
      -- The field's type as the value's arms read it, or, where some arm
      -- reads it otherwise, the tags' primitive, which the read's own
      -- derivation must establish.
      let R ← tryCatch (do pure (← readCell G Γ fld (DirectProof.cast Γ (← byClause X) (DirectProof.var Γ i X))).type)
        fun _ => do pure [← lower (SourceTypes.use (match tags with | .strEq _ :: _ => .str | _ => .num))]
      let test ← emitPlanned p (memberPlan (R :: Γ) 0 R A tags) (cont 1) (R :: Γ) A "tag-dispatch"
        (scope := held ⟨"",some p⟩ :: scope)
      emitAt p (.readAt fld (.var i)) (.bind test) Γ R "tag-dispatch" (scope := scope)
  let absent := BranchRefinement.tagSlice G X .isUndef true
  match onUndefined with
  | .unadmitted => test Γ
  | _ =>
    if absent.isEmpty then test Γ else
    -- One dispatch on the slot's value, each arm emitted for `Γ` with the
    -- slot at its slice, the dispatched value standing for it.
    let refined := fun (t : Target) => (⟨t.label, some ((t.mapping.getD (List.range Γ.length)).map
      (fun j => if j == i then 0 else j+1))⟩ : Target)
    let defined ← test (Γ.set i (BranchRefinement.tagSlice G X .isUndef false))
    let undefinedArm ← match onUndefined with
      | .answersFalse => emitAt p .fls (cont 0) (Γ.set i absent) [Labels.fls] "guard-undefined" (scope := scope)
      | _ => raiseTypeError p (Γ.set i absent) scope "guard-undefined"
    emitAt p (.var i) (.tagBind .isUndef (refined undefinedArm) (refined defined)) Γ X "tag-dispatch"
      (scope := scope)

/-- A family guard's test of its argument (`Fragment.Expr.tagMember`,
HOST-FAMILIES.md, "A guard on any argument"): of a name, at the name's slot;
of any other argument, evaluated once by `operand` into a slot of its own,
which the test reads and which `cont`'s mappings drop. -/
@[nospecialize] def memberNodes (fc : SourceClaims.Function Tree)
    (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree)) (e : Fragment.Expr) (cont : Nat → Continuation)
    (operand : Fragment.Expr → Target → Compiler Target) :
    Compiler Target := do
  let .tagMember p _ _ _ _ a := e | throw "internal lowering error: a family guard's test"
  match a with
  | .var _ saved =>
    -- A saved operand read from an immutable name is tested at that name's
    -- slot, which holds the same value, as a promise's actual is
    -- (`promiseNarrowing`).
    let name := match (← executionOrigins).lookup saved with
      | some (.var _ original) => if (memberSlot scope original).isSome then original else saved
      | _ => saved
    let some i := memberSlot scope name
      | throw (locatedRefusal (← table) p .expressionClaim
          "a family guard's test of a name the unit does not hold as one value")
    memberAt fc scope Γ e i cont
  | _ =>
    let A₀ ← exprType fc a
    let tested ← memberAt fc (held ⟨"",some a.span⟩ :: scope) (A₀ :: Γ) e 0 fun k => cont (k+1)
    operand a tested

/-- Maximum element or chunk count lowered into a single flat spine before
hierarchical chunking splits a homogeneous array literal into `O(B log_B K)`
live slots (`arrayChunkSize`). -/
def arrayChunkSize : Nat := 16

/-- Direct proof plan for a primitive literal claimed at `A`: reuses `A`'s own
singleton or family label where present so widened literals never bloat the
equation store with unnecessary singleton rows. -/
@[nospecialize] def literalPlan (Γ : List (Ty Tree)) (v : Claim.Val) (A : Ty Tree) :
    Compiler (DirectProof.Plan Tree) := do
  let t ← SourceTypes.value v
  let G := SourceTypes.graph (← table)
  let findLabel (pred : PositiveNormalization.Clause (Ty Tree) → Bool) : Option Tree :=
    A.find? fun l => G.plain l && match G l with | [c] => pred c | _ => false
  let (B, r) ← match t with
    | .nul => pure ([Labels.nul], ProgramCertificates.Rule.nul)
    | .undef => pure ([Labels.undef], ProgramCertificates.Rule.undef)
    | .tru => pure ([Labels.tru], ProgramCertificates.Rule.truLit)
    | .fls => pure ([Labels.fls], ProgramCertificates.Rule.flsLit)
    | .num b =>
      if let some l := findLabel fun c => match c with | .numLit b' => b' == b | _ => false then
        pure ([l], ProgramCertificates.Rule.numLit)
      else if let some l := findLabel fun c => match c with | .num => true | _ => false then
        pure ([l], ProgramCertificates.Rule.num)
      else if (PositiveRules.expand G A).any fun c => match c with | .num => true | _ => false then
        pure ([← lower (SourceTypes.use .num)], ProgramCertificates.Rule.num)
      else pure ([← lower (SourceTypes.use (.numLit b))], ProgramCertificates.Rule.numLit)
    | .str s =>
      if let some l := findLabel fun c => match c with | .strLit s' => s' == s | _ => false then
        pure ([l], ProgramCertificates.Rule.strLit)
      else if let some l := findLabel fun c => match c with | .str => true | _ => false then
        pure ([l], ProgramCertificates.Rule.str)
      else if (PositiveRules.expand G A).any fun c => match c with | .str => true | _ => false then
        pure ([← lower (SourceTypes.use .str)], ProgramCertificates.Rule.str)
      else pure ([← lower (SourceTypes.use (.strLit s))], ProgramCertificates.Rule.strLit)
    | .bigint n =>
      if let some l := findLabel fun c => match c with | .bigintLit n' => n' == n | _ => false then
        pure ([l], ProgramCertificates.Rule.bigintLit)
      else if let some l := findLabel fun c => match c with | .bigint => true | _ => false then
        pure ([l], ProgramCertificates.Rule.bigint)
      else if (PositiveRules.expand G A).any fun c => match c with | .bigint => true | _ => false then
        pure ([← lower (SourceTypes.use .bigint)], ProgramCertificates.Rule.bigint)
      else pure ([← lower (SourceTypes.use (.bigintLit n))], ProgramCertificates.Rule.bigintLit)
    | _ => throw "unsupported literal"
  pure (DirectProof.node Γ t B r)

/-- Whether `A` expands to a single record or dictionary clause matching an
ordinary object allocation with keys `ns` (`HasTyUsing.alloc` / `allocDict`). -/
def allocShapeOk (G : PositiveGraphs.NormalGraph Tree) (ns : List PropKey) (A : Ty Tree) : Bool :=
  if !decide ns.Nodup || ns.contains CallArguments.arraySpineField || ns.contains hostKey then false else
  match PositiveRules.expand G A with
  | [.refs B [] V [] [] ks st] =>
    B.length + V.length == ns.length &&
    ks.all (fun K => ns.all fun n => K.admits n) &&
    V.all (fun v => st.contains v.1) && st.all (fun k => V.any (·.1 == k)) &&
    ns.all fun name => ((Stored.views B ++ V).lookup name).isSome
  | [.dict B [] [] ix os [] [] cs] =>
    B.length == ns.length && !ns.contains SourceTypes.protoField &&
    ns.all (fun name => ((Stored.views B).lookup name).isSome) &&
    let cs := withRole .field (PositiveNormalization.cellViews cs)
    (ns.filterMap fun name => (Stored.views B).lookup name |>.map (name, StorageRole.field, ·)).all
      (fun f => (ix ++ PositiveNormalization.cellViews cs).all fun y => !y.1.may f.1 || f.2.2 == y.2) &&
    os.all fun o => !ns.contains o.key && cs.all fun y => !y.1.may o.key ||
      ((o.readonly || o.role == .field) &&
        (o.type == y.2.2 || (G.plainTy y.2.2 && (PositiveRules.expand G y.2.2).isEmpty)))
  | _ => false

/-- Direct proof plan for an ordinary object allocation `.makeAt .absent ns ps`
claimed at `A`, returning `none` when `A` does not expand to a matching single
record or dictionary clause. -/
@[nospecialize] def allocPlan? (Γ : List (Ty Tree)) (ns : List PropKey)
    (ps : List (DirectProof.Plan Tree)) (A : Ty Tree) : Compiler (Option (DirectProof.Plan Tree)) := do
  if ps.length != ns.length || !decide ns.Nodup then return none
  let G := SourceTypes.graph (← table)
  if !allocShapeOk G ns A then return none
  let clause? : Option (PositiveNormalization.Clause (Ty Tree) × List (Ty Tree)) ← match PositiveRules.expand G A with
    | [.refs B [] V [] [] ks st] =>
      let some all := ns.mapM fun name => ((Stored.views B ++ V).lookup name).map (name, ·) | pure none
      let c := PositiveNormalization.Clause.refs (withRole .field (stablePart st false all)) []
        (stablePart st true all) [] [] ks st
      pure (some (c, all.map Prod.snd))
    | [.dict B [] [] ix os [] [] cs] =>
      let some B' := ns.mapM fun name => ((Stored.views B).lookup name).map (name, StorageRole.field, ·) | pure none
      let cs' := withRole .field (PositiveNormalization.cellViews cs)
      let c := PositiveNormalization.Clause.dict B' [] [] ix os [] [] cs'
      pure (some (c, B'.map (·.2.2)))
    | _ => pure none
  let some (clause, fieldTys) := clause? | return none
  let Ref ← lower (SourceTypes.use clause)
  let casts := (ps.zip fieldTys).map fun (p, D) => DirectProof.cast Γ D p
  return some (DirectProof.node Γ (.makeAt .absent ns (ps.map (·.term))) [Ref] .alloc casts)

/-- Read-only check whether `e` is a pure structural expression tree (literals,
optional immutable value bindings, unannotated casts, plain object literals,
and small non-spread array literals) that `pureStructuralPlan?` can emit as a
single `DirectProof.Plan` without introducing CFG nodes or interning rows. -/
@[nospecialize] partial def canPlanPure (fc : SourceClaims.Function Tree)
    (scope : List (ScopeBinding Tree)) (allowVars : Bool) (e : Fragment.Expr) : Compiler Bool := do
  if (fc.exprCurrent.lookup e.span).isSome then return false
  let some candidate := fc.exprs.lookup e.span | return false
  let .ok A := SourceClaims.resolve (← table) candidate | return false
  let G := SourceTypes.graph (← table)
  match e with
  | .lit _ v => return (SourceTypes.value v).isOk
  | .var _ name =>
    if !allowVars then return false
    match resolve scope name with
    | some (_, .value) => return true
    | _ => return false
  | .cast _ none a => canPlanPure fc scope allowVars a
  | .alloc _ ns es =>
    if es.length != ns.length || !allocShapeOk G ns A then return false
    es.allM (canPlanPure fc scope allowVars)
  | .arrayLit _ es [] =>
    if es.length > arrayChunkSize then return false
    if (prototypeSlot scope).toOption.isNone then return false
    let some S := spineOf G A | return false
    let [.list T []] := PositiveRules.expand G S | return false
    if !(List.range es.length).all fun i => (ProgramTyping.positionTy T i).isSome then return false
    es.allM (canPlanPure fc scope allowVars)
  | _ => return false

/-- Build a single `DirectProof.Plan` for a pure structural expression tree `e`
in context `(scope, Γ)` (producing a term satisfying `Purity.inspectTerm`).
Returns `none` if any sub-expression falls outside the pure structural fragment. -/
@[nospecialize] partial def pureStructuralPlan? (fc : SourceClaims.Function Tree)
    (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree)) (allowVars : Bool)
    (e : Fragment.Expr) : Compiler (Option (DirectProof.Plan Tree)) := do
  if (fc.exprCurrent.lookup e.span).isSome then return none
  let some candidate := fc.exprs.lookup e.span | return none
  let .ok A := SourceClaims.resolve (← table) candidate | return none
  let G := SourceTypes.graph (← table)
  match e with
  | .lit _ v =>
    let p ← literalPlan Γ v A
    return some (DirectProof.cast Γ A p)
  | .var _ name =>
    if !allowVars then return none
    match resolve scope name with
    | some (i, .value) =>
      let some T := Γ[i]? | return none
      return some (DirectProof.cast Γ A (DirectProof.var Γ i T))
    | _ => return none
  | .cast _ none a =>
    let some p ← pureStructuralPlan? fc scope Γ allowVars a | return none
    return some (DirectProof.cast Γ A p)
  | .alloc _ ns es =>
    if es.length != ns.length || !allocShapeOk G ns A then return none
    let mut ps : Array (DirectProof.Plan Tree) := Array.mkEmpty es.length
    for a in es do
      let some p ← pureStructuralPlan? fc scope Γ allowVars a | return none
      ps := ps.push p
    let some obj ← allocPlan? Γ ns ps.toList A | return none
    return some (DirectProof.cast Γ A obj)
  | .arrayLit _ es [] =>
    if es.length > arrayChunkSize then return none
    let some proto := (prototypeSlot scope).toOption | return none
    let some P := Γ[proto]? | return none
    let some S := spineOf G A | return none
    let [.list T []] := PositiveRules.expand G S | return none
    let mut ps : Array (DirectProof.Plan Tree) := Array.mkEmpty es.length
    let mut casts : Array (DirectProof.Plan Tree) := Array.mkEmpty es.length
    for (a, i) in es.zipIdx do
      let some D := ProgramTyping.positionTy T i | return none
      let some p ← pureStructuralPlan? fc scope Γ allowVars a | return none
      ps := ps.push p
      casts := casts.push (DirectProof.cast Γ D p)
    let spine := DirectProof.node Γ (.arrLit (ps.toList.map (·.term))) S .arrLit casts.toList
    let O ← arrayObject S
    let object := DirectProof.node Γ
      (.makeAt .absent [SourceTypes.spineField, SourceTypes.protoField] [spine.term, .var proto])
      O .alloc [spine, DirectProof.var Γ proto P]
    return some (DirectProof.cast Γ A object)
  | _ => return none

/-- Partition a list into consecutive non-empty chunks of at most `size` elements. -/
def groupChunks {α : Type} (size : Nat) (xs : List α) : List (List α) := Id.run do
  if size == 0 then return if xs.isEmpty then [] else [xs]
  let mut out : Array (List α) := #[]
  let mut cur : Array α := #[]
  for x in xs do
    cur := cur.push x
    if cur.size == size then
      out := out.push cur.toList
      cur := #[]
  if !cur.isEmpty then out := out.push cur.toList
  return out.toList

private inductive AtomArrayChunk where
  | leaf (elems : List (Fragment.Expr × Ty Tree × Bool))
  | node (children : List AtomArrayChunk)
  deriving Nonempty

private partial def buildAtomArrayChunkTree (size : Nat)
    (elems : List (Fragment.Expr × Ty Tree × Bool)) : AtomArrayChunk :=
  let rec lift (trees : List AtomArrayChunk) : AtomArrayChunk :=
    if trees.length ≤ size then .node trees
    else lift ((groupChunks size trees).map .node)
  lift ((groupChunks size elems).map .leaf)

/-- Compile a homogeneous array literal of more than `arrayChunkSize` elements
by evaluating chunks of at most `arrayChunkSize` elements into intermediate
dense spine temporaries `segS`, dropping each chunk's slots immediately, and
recursively assembling the final spine `S` and array object `A` via `.arrParts`.
Preserves exact left-to-right evaluation order while bounding live slots to
`O(B log_B K)`. -/
@[nospecialize] private partial def compileChunkedArrayAtom
    (compile : List (ScopeBinding Tree) → List (Ty Tree) → Fragment.Expr → Target → Compiler Target)
    (e : Fragment.Expr) (S E A : Ty Tree) (elems : List (Fragment.Expr × Ty Tree × Bool))
    (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree)) (next : Target) : Compiler Target := do
  let segSLabel ← lower (SourceTypes.use (.list ⟨[], [], some E, false, .dense⟩ []))
  recordHints [segSLabel]
  let segS : Ty Tree := [segSLabel]
  let tree := buildAtomArrayChunkTree arrayChunkSize elems
  let rec go (chunk : AtomArrayChunk) (isRoot : Bool)
      (sc : List (ScopeBinding Tree)) (ctx : List (Ty Tree)) (cont : Target) : Compiler Target := do
    let G := SourceTypes.graph (← table)
    match chunk with
    | .leaf items =>
      let n := items.length
      let As := items.map (·.2.1)
      let temporaries := (items.map fun (a, _, _) => held ⟨"", some a.span⟩).reverse
      let K := As.reverse ++ ctx
      let parts ← (List.range n).mapM fun i => do
        let some (arg, Ai, isSpread) := items[i]? | throw "internal chunked array element mismatch"
        let v := DirectProof.var K (n - 1 - i) Ai
        if isSpread then
          match PositiveRules.expand G Ai with
          | [.list ..] => pure (true, v)
          | _ => pure (true, ← locatedRead arg.span (arraySpineAt G K (n - 1 - i)))
        else pure (false, DirectProof.cast K E v)
      let spinePlan := DirectProof.node K
        (.arrLit (parts.map fun (s, p) => if s then .spread p.term else p.term))
        segS (.arrParts E (parts.map (·.1))) (parts.map (·.2))
      let drop : Target := ⟨cont.label, some ((cont.mapping.getD (List.range (ctx.length + 1))).map
        (fun i => if i == 0 then 0 else i + n))⟩
      let spine ← emitPlanned e.span spinePlan (.bind drop) K segS (scope := temporaries ++ sc)
      items.attach.zipIdx.reverse.foldlM (fun nxt (⟨(arg, _, _), _⟩, i) =>
        compile
          ((items.take i |>.map fun (a, _, _) => held ⟨"", some a.span⟩).reverse ++ sc)
          ((As.take i).reverse ++ ctx) arg nxt) spine
    | .node children =>
      let m := children.length
      let segScope := List.replicate m (held ⟨"", some e.span⟩)
      let K := List.replicate m segS ++ ctx
      let targetS := if isRoot then S else segS
      let spinePlan := DirectProof.node K
        (.arrLit ((List.range m).map fun i => .spread (.var (m - 1 - i))))
        targetS (.arrParts E (List.replicate m true))
        ((List.range m).map fun i => DirectProof.var K (m - 1 - i) segS)
      let drop : Target := ⟨cont.label, some ((cont.mapping.getD (List.range (ctx.length + 1))).map
        (fun i => if i == 0 then 0 else i + m))⟩
      let assembled ← if isRoot then do
          let makeScope := held ⟨"", some e.span⟩ :: segScope ++ sc
          let proto ← prototypeSlot makeScope
          let H := S :: K
          let some P := H[proto]? | throw "internal prototype slot mismatch"
          let O ← arrayObject S
          let objectPlan := DirectProof.node H (arrayTerm proto) O .alloc
            [DirectProof.var H 0 S, DirectProof.var H proto P]
          let makeDrop : Target := ⟨cont.label, some ((cont.mapping.getD (List.range (ctx.length + 1))).map
            (fun i => if i == 0 then 0 else i + m + 1))⟩
          let make ← emitPlanned e.span objectPlan (.bind makeDrop) H A (scope := makeScope)
          emitPlanned e.span spinePlan (.bind make) K S (scope := segScope ++ sc)
        else
          emitPlanned e.span spinePlan (.bind drop) K segS (scope := segScope ++ sc)
      children.attach.zipIdx.reverse.foldlM (fun nxt (⟨child, _⟩, i) =>
        go child false
          (List.replicate i (held ⟨"", some e.span⟩) ++ sc)
          (List.replicate i segS ++ ctx) nxt) assembled
  go tree true scope Γ next

/-- Each expression leaves its result in slot zero and preserves the original
slots after it. Anonymous temporary slots cannot be named by source identifiers.
Mappings discard only the temporaries introduced by this expression. -/
@[nospecialize] partial def compileAtom (recursive : RecursiveLowering) (fc : SourceClaims.Function Tree) (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree))
    (e : Fragment.Expr) (next : Target) : Compiler Target := do
  let A ← exprType fc e
  let prepared ← isPreparedAtom e
  let next ← if prepared then pure next else observeExprCurrent fc scope Γ e.span A next
  match _he : e with
  | .nullishAssign .. | .arrayAssign .. | .build .. | .objectAssign .. | .ifBody ..
    | .logical .. | .coalesce .. | .optional .. | .withObject .. | .comma .. | .logicalAssign .. | .update .. =>
    throw "internal execution plan: compound source syntax reached atomic lowering"
  | .equality .. => throw "internal unresolved equality"
  | .block .. => throw "internal lowering error: statements outside a closure body"
  | .var _ name =>
    match resolve scope name with
    | some (i, .value) | some (i, .slot _) => emitAt e.span (.var i) (.bind next) Γ A (scope := scope)
    -- A source read of a mutable local returns the cell's contents; the
    -- identity in the slot is never the value of a source expression.
    | some (i, .cell ..) => emitAt e.span (.readAt valueField (.var i)) (.bind next) Γ A (scope := scope)
    -- A checked access (SOURCE-ELABORATION.md, "Lexical bindings before
    -- initialization"): the contents, read once, then a dispatch on the
    -- marker's key: owned, the throw; otherwise the contents, without the
    -- marker's label, continue.
    | some (i, .early _ _ _) =>
      let G := SourceTypes.graph (← table)
      let some (t, _) := resolve scope throwUninitializedName
        | throw s!"internal lowering error: an early binding's access without {throwUninitializedName}"
      -- The contents are what the read is claimed at, or the marker: the
      -- contract, or less where the cell's current contents are known.
      let stored := (A ++ (← uninitializedTy)).eraseDups
      let found := BranchRefinement.tagSlice G stored (.hasKey uninitializedKey) true
      let tested := held ⟨"",some e.span⟩
      let raise ← emitAt e.span (Tm.call (.var (t+2)) []) .ret (found :: stored :: Γ) []
        "uninitialized-binding" (scope := tested :: tested :: scope)
      let width := Γ.length
      let toNext : Target := ⟨next.label, some ((next.mapping.getD (List.range (width+1))).map
        (fun j => if j == 0 then 0 else j+1))⟩
      let dispatch ← emitAt e.span (.var 0) (.tagBind (.hasKey uninitializedKey) raise toNext) (stored :: Γ) stored
        "tag-dispatch" (scope := tested :: scope)
      emitAt e.span (.readAt valueField (.var i)) (.bind dispatch) Γ stored (scope := scope)
    | none => throw s!"unbound or uninitialized source variable '{name}'"
  | .assign _ name _ rhs =>
    if let some (_, .slot contract) := resolve scope name then
      -- The value, checked at the contract, is the assignment's; the
      -- execution plan's continuation rebinds the slot to it
      -- (`executionEvaluate`), so no other path may compile it.
      if (← originalExpression).map (·.span) != some e.span then
        throw "internal execution plan: a write of a slot outside its execution plan"
      let C ← exprType fc rhs
      let checked ← emitAt e.span (.var 0) (.effect next) (C::Γ) contract "storage-contract"
        (scope := held ⟨"",some rhs.span⟩ :: scope)
      return ← compileAtom recursive fc scope Γ rhs checked
    if let some (i, .early stored _ mutable) := resolve scope name then
      if !mutable then throw (← constantWriteRefusal e.span name)
      -- An early `let`'s assignment: the right side, then the checked access
      -- JavaScript's binding write makes (a throw where it is uninitialized),
      -- then the value, checked at the contract, written; the value is the
      -- assignment's.
      let G := SourceTypes.graph (← table)
      let some (t, _) := resolve scope throwUninitializedName
        | throw s!"internal lowering error: an early binding's access without {throwUninitializedName}"
      let C ← exprType fc rhs
      let contract ← initializedContract stored
      let effects := held ⟨"",some rhs.span⟩ :: scope
      let tested := held ⟨"",some e.span⟩
      let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
        (fun j => if j == 0 then 0 else j+1))⟩
      let result ← emitAt e.span (.var 0) (.bind drop) (C::Γ) A (scope := effects)
      let write ← emitAt e.span (.writeAt valueField (.var (i+1)) (.var 0)) (.effect result) (C::Γ) [Labels.nul]
        "binding-storage" (scope := effects)
      let checked ← emitAt e.span (.var 0) (.effect write) (C::Γ) contract "storage-contract" (scope := effects)
      let found := BranchRefinement.tagSlice G stored (.hasKey uninitializedKey) true
      let raise ← emitAt e.span (Tm.call (.var (t+3)) []) .ret (found :: stored :: C :: Γ) []
        "uninitialized-binding" (scope := tested :: tested :: effects)
      let toChecked : Target := ⟨checked.label, some ((List.range (Γ.length+1)).map (·+2))⟩
      let dispatch ← emitAt e.span (.var 0) (.tagBind (.hasKey uninitializedKey) raise toChecked)
        (stored :: C :: Γ) stored "tag-dispatch" (scope := tested :: effects)
      let read ← emitAt e.span (.readAt valueField (.var (i+1))) (.bind dispatch) (C::Γ) stored
        (scope := effects)
      return ← compileAtom recursive fc scope Γ rhs read
    let some (i, .cell ..) := resolve scope name
      | throw s!"assignment to '{name}', which is not a mutable local"
    let C ← exprType fc rhs
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun j => if j == 0 then 0 else j+1))⟩
    -- As for a cell write: JavaScript's assignment yields the value written,
    -- the calculus's write yields null, so the value is saved and returned.
    -- The write itself is the storage-contract check: it types only when the
    -- value meets the contract the cell was declared with.
    let effects := held ⟨"",some rhs.span⟩ :: scope
    let result ← emitAt e.span (.var 0) (.bind drop) (C::Γ) A (scope := effects)
    let write ← emitAt e.span (.writeAt valueField (.var (i+1)) (.var 0)) (.effect result) (C::Γ) [Labels.nul]
      "storage-contract" (scope := effects)
    compileAtom recursive fc scope Γ rhs write
  | .lit _ v =>
    let plan ← literalPlan Γ v A
    emitPlanned e.span plan (.bind next) Γ A (scope := scope)
  | .read _ fld a =>
    -- A nullish operand throws before the read; the read is of the others.
    -- An operand held in a slot is guarded in its slot, before it is read,
    -- and so is every slot holding its value: from the guard on they hold it
    -- at its type without `null` and `undefined` (`readNarrowing`).
    let narrowing ← readNarrowing scope Γ e
    let entry := Γ
    let Γ := narrowed Γ narrowing
    let (B₀, operand, finish) ← match narrowing with
      | (n, F) :: rest => do
        let some T := entry[n]? | throw "internal read receiver slot"
        let some (N, _) := nullishSplit (SourceTypes.graph (← table)) T
          | throw "internal read receiver guard"
        pure (F, fun (t : Target) => emitAt a.span (.var n) (.bind t) Γ F (scope := scope),
          fun (t : Target) => nullishGuard e.span entry n N scope t (rest.map (·.1)))
      | [] => do
        pure (← exprType fc a, fun (t : Target) => compileAtom recursive fc scope Γ a t,
          fun (t : Target) => pure t)
    let split := nullishSplit (SourceTypes.graph (← table)) B₀
    let B := (split.map (·.2)).getD B₀
    let B' ← boundOf B
    let behind := fun (t : Target) => do
      let t ← if B' == B then pure t else
        let narrowedTarget : Target := ⟨t.label, some ((t.mapping.getD (List.range (Γ.length + 1))).map
          fun i => if i == 0 then 0 else i + 1)⟩
        emitAt a.span (.var 0) (.bind narrowedTarget) (B::Γ) B' (scope := held ⟨"",some a.span⟩ :: scope)
      guarded e.span (B₀::Γ) 0 split (held ⟨"",some a.span⟩ :: scope) t
    let B := B'
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+1))⟩
    -- An array's `length` is its spine's, read as a number; a primitive's
    -- member is read by its shape (`dispatchTerm`).
    let G := SourceTypes.graph (← table)
    -- `length` of a value that may be an array or something else:
    -- `Array.isArray` selects the built-in `readonly unknown[]`, whose length
    -- is its spine's, and every other value reads `length` as it reads it.
    -- The test binds the value refined on each edge (`arraySlice`,
    -- `tagSlice`).
    if fld == "length" && B.any (fun l => arraysOnly G [l]) && !arraysOnly G B then
      let receiver := held ⟨"",some a.span⟩
      let u ← lower (SourceTypes.use .source)
      let spine ← lower (SourceTypes.use (.list ⟨[], [], some [u], true, .sparse⟩ []))
      let R : Ty Tree := [← lower (SourceTypes.use (SourceTypes.arrayOf (← table) spine true))]
      let S : Ty Tree := [spine]
      let F := BranchRefinement.tagSlice G B .isArray false
      let drop2 := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
        (fun i => if i == 0 then 0 else i+2))⟩
      let length ← emitAt e.span (.lenOf (.var 0)) (.bind drop2) (S::R::Γ) A
        (scope := held ⟨"",some e.span⟩ :: receiver :: scope)
      let array ← emitAt e.span (.readAt SourceTypes.spineField (.var 0)) (.bind length) (R::Γ) S
        (scope := receiver :: scope)
      let arms ← primitiveArms (receiver :: scope) (F::Γ) F fld
      let other ← emitAt e.span (dispatchTerm arms fld 0 (.readAt fld (.var 0))) (.bind drop) (F::Γ) A
        (scope := receiver :: scope)
      -- The tested value is pushed on each edge; the slot it was saved in is
      -- dropped.
      let refined := fun (t : Target) => (⟨t.label, some ((t.mapping.getD (List.range (Γ.length+1))).map
        (fun i => if i == 0 then 0 else i+1))⟩ : Target)
      let test ← emitAt e.span (.var 0) (.tagBind .isArray (refined array) (refined other)) (B::Γ) B
        "tag-dispatch" (scope := receiver :: scope)
      return ← finish (← operand (← behind test))
    -- A string's `length` is its count of code units, read with no test:
    -- the step states it of the string (Str-Length).
    if fld == "length" && decide (Answers G B .isStr true) then
      let node ← emitAt e.span (.lenOf (.var 0)) (.bind drop) (B::Γ) A
        (scope := held ⟨"",some a.span⟩ :: scope)
      return ← finish (← operand (← behind node))
    -- `length` through a view admits an array: the read tests the receiver
    -- (`lenView`).
    let object := if fld == "length" && arraysOnly G B
      then Tm.lenOf (.readAt SourceTypes.spineField (.var 0))
      else if fld == "length" && lengthViewed G B then lengthRead 0 else .readAt fld (.var 0)
    let arms ← primitiveArms (held ⟨"",some a.span⟩ :: scope) (B::Γ) B fld
    -- An array's spine is read in a node of its own, a field read, and its
    -- length in the next, which reads no heap: what was known of the heap
    -- is known after both.
    if fld == "length" && arraysOnly G B && arms.isEmpty then
      if let some S := spineOf G B then
        let drop2 := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
          (fun i => if i == 0 then 0 else i+2))⟩
        let length ← emitAt e.span (.lenOf (.var 0)) (.bind drop2) (S::B::Γ) A
          (scope := held ⟨"",some e.span⟩ :: held ⟨"",some a.span⟩ :: scope)
        let spine ← emitAt e.span (.readAt SourceTypes.spineField (.var 0)) (.bind length) (B::Γ) S
          (scope := held ⟨"",some a.span⟩ :: scope)
        return ← finish (← operand (← behind spine))
      -- Of a union of arrays, the same term derived at each member
      -- (`arrayLengthAt`).
      let plan ← locatedRead e.span (arrayLengthAt G (B::Γ) 0)
      let node ← emitPlanned e.span plan (.bind drop) (B::Γ) A
        (scope := held ⟨"",some a.span⟩ :: scope)
      return ← finish (← operand (← behind node))
    let node ← emitAt e.span (dispatchTerm arms fld 0 object) (.bind drop) (B::Γ) A
      (scope := held ⟨"",some a.span⟩ :: scope)
    finish (← operand (← behind node))
  | .not _ a =>
    let B ← exprType fc a
    let G := SourceTypes.graph (← table)
    -- An operand whose truthiness its type decides gives one answer.
    let A := (decidedNegation G A B).getD A
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+1))⟩
    -- A value that is not a Boolean is negated by its truthiness.
    let tested := if BranchRefinement.onlyBoolean G B then Tm.var 0
      else .test .truthy (.var 0)
    let node ← emitAt e.span (.ite tested .fls .tru) (.bind drop) (B::Γ) A
      (scope := held ⟨"",some a.span⟩ :: scope)
    compileAtom recursive fc scope Γ a node
  | .tagMember _ _ _ _ _ _ =>
    -- A family guard's test as a value: its nodes (`memberNodes`), its
    -- Boolean bound for `next`.
    memberNodes fc scope Γ e (fun k =>
      .bind ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
        (fun j => if j == 0 then 0 else j+k))⟩) (compileAtom recursive fc scope Γ)
  | .cast _ annot a =>
    -- The operand's value, retyped at the cast's own claim: the node proves
    -- the claim from the operand, and an annotation is one more type the
    -- operand must meet. Nothing here decides the assertion is true.
    let B ← exprType fc a
    if let some ty := annot then
      let T ← lower (Fragment.translate ty)
      let check := DirectProof.var (B::Γ) 0 T
      obligation e.span check.goal (some check) "cast-annotation" (held ⟨"",some a.span⟩ :: scope)
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+1))⟩
    let node ← emitAt e.span (.var 0) (.bind drop) (B::Γ) A "cast" (scope := held ⟨"",some a.span⟩ :: scope)
    compileAtom recursive fc scope Γ a node
  | .alloc _ ns operands =>
    let As ← operands.mapM (exprType fc)
    let n := As.length
    let temporaries := (operands.map fun a => held ⟨"",some a.span⟩).reverse
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+n))⟩
    let K := As.reverse ++ Γ
    let varPlans := (List.range n).map fun i => DirectProof.var K (n - 1 - i) (As[i]?.getD [])
    let make ← match ← allocPlan? K ns varPlans A with
      | some plan => emitPlanned e.span plan (.bind drop) K A (scope := temporaries ++ scope)
      | none => emitAt e.span (.makeAt .absent ns ((List.range n).map fun i => .var (n-1-i)))
                  (.bind drop) K A (scope := temporaries ++ scope)
    operands.attach.zipIdx.reverse.foldlM (fun next (⟨arg,_⟩,i) =>
      compileAtom recursive fc
        ((operands.take i |>.map fun a => held ⟨"",some a.span⟩).reverse ++ scope)
        ((As.take i).reverse ++ Γ) arg next) make
  | .lambda .. =>
    let p ← LoweringClosures.graphClosure recursive fc scope Γ e A
    emitPlanned e.span p (.bind next) Γ A (scope := scope)
  | .bindWithReceiver .. | .withValue .. | .ctor .. =>
    let t ← LoweringExpression.closureExpr recursive fc scope Γ e
    emitAt e.span t.term (.bind next) Γ A (scope := scope)
  | .construct _ callee args spreads _ => do
    let original := (← originalExpression).getD e
    if let .construct _ originalCallee _ _ written := original then
      if let .var _ name := originalCallee then
        if name.endsWith ".[[class]]" && !written.isEmpty then
          let some S := (valueSlot scope name).bind (Γ[·]?)
            | throw "the internal constructor has no lexical slot"
          explicitConstructorInstance e.span S (← exprType fc callee) written

    -- Execution planning saves the callee and actuals left to right. A spread
    -- before executable actuals is copied there; read its saved tuple here.
    if !spreads.isEmpty && (args.drop (spreads.headD args.length + 1)).any
        (fun a => match a with | .var .. | .lit .. => false | _ => true) then
      throw "a constructor spread before executable actuals requires an execution snapshot"
    let operands := callee :: args
    let As ← operands.mapM (exprType fc)
    let G := SourceTypes.graph (← table)
    -- A spread of other than a tuple of required positions goes to a variadic
    -- construct signature: `new` reads its spine where it is written, as a
    -- call's spread into a rest is read (`constructRest`).
    let rawSpine := fun (A : Ty Tree) => match PositiveRules.expand G A with
      | [.list ..] => true
      | _ => false
    let fixedTuple := fun (A : Ty Tree) =>
      let S := if rawSpine A then some A else spineOf G A
      match S.map (PositiveRules.expand G) with
      | some [.list T []] => T.optional.isEmpty && T.rest.isNone
      | _ => false
    let variadicCtor := match PositiveRules.expand G (As.headD []) with
      | [.ctors _ (_ :: _) _ _ _] => true
      | _ => false
    if variadicCtor && spreads.any (fun i => !fixedTuple (As[i+1]?.getD [])) then
      let n := As.length
      let temporaries := (operands.map fun a => held ⟨"",some a.span⟩).reverse
      let actuals := (List.range args.length).map fun i =>
        let v := Tm.var (n-2-i)
        if spreads.contains i then
          if rawSpine (As[i+1]?.getD []) then Tm.spread v else .spread (.readAt SourceTypes.spineField v)
        else v
      let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
        (fun i => if i == 0 then 0 else i+n))⟩
      recordHints (As.flatMap fun A => (spineOf G A).getD [])
      let construct ← emitAt e.span (.construct (.var (n-1)) actuals)
        (.bind drop) (As.reverse ++ Γ) A (scope := temporaries ++ scope)
      return ← operands.attach.zipIdx.reverse.foldlM (fun next (⟨arg,_⟩,i) =>
        compileAtom recursive fc
          ((operands.take i |>.map fun a => held ⟨"",some a.span⟩).reverse ++ scope)
          ((As.take i).reverse ++ Γ) arg next) construct
    let spreadElements ← spreads.mapM fun i => do
      let some A := As[i+1]? | throw "a constructor spread names no operand"
      let S := match PositiveRules.expand G A with
        | [.list ..] => some A
        | _ => spineOf G A
      let some S := S | throw "a constructor spread needs a tuple contract"
      let [.list T []] := PositiveRules.expand G S
        | throw "a constructor spread needs a tuple contract of required positions"
      if !T.optional.isEmpty || T.rest.isSome then
        throw "a constructor spread needs a tuple contract of required positions"
      pure (i, T.required)
    let elements := spreadElements.flatMap (·.2)
    let sources : List (Nat × Nat) :=
      spreadElements.flatMap fun (i, Es) => (List.range Es.length).map (i, ·)
    let n := As.length
    let k := elements.length
    let temporaries := (operands.map fun a => held ⟨"",some a.span⟩).reverse
    let anonymous := held ⟨"",some e.span⟩
    let actuals := ((List.range args.length).foldl (fun (g, out) i =>
      match spreadElements.lookup i with
      | some Es => (g + Es.length, out ++ (List.range Es.length).map fun j => Tm.var (k-1-(g+j)))
      | none => (g, out ++ [Tm.var (k+n-2-i)])) (0, ([] : List Tm))).2
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+n+k))⟩
    let construct ← emitAt e.span (.construct (.var (k+n-1)) actuals)
      (.bind drop) (elements.reverse ++ As.reverse ++ Γ) A
      (scope := List.replicate k anonymous ++ temporaries ++ scope)
    let reads ← (List.range k).reverse.foldlM (fun next g => do
      let some E := elements[g]? | throw "a constructor spread element has no contract"
      let some (i,j) := sources[g]? | throw "a constructor spread element has no operand"
      let raw := match PositiveRules.expand G (As[i+1]?.getD []) with
        | [.list ..] => true
        | _ => false
      let source := Tm.var (g+n-2-i)
      let source := if raw then source else .readAt SourceTypes.spineField source
      emitAt e.span (.elemAt source (← indexTerm j)) (.bind next)
        ((elements.take g).reverse ++ As.reverse ++ Γ) E "constructor-spread-element"
        (scope := List.replicate g anonymous ++ temporaries ++ scope)) construct
    operands.attach.zipIdx.reverse.foldlM (fun next (⟨arg,_⟩,i) =>
      compileAtom recursive fc
        ((operands.take i |>.map fun a => held ⟨"",some a.span⟩).reverse ++ scope)
        ((As.take i).reverse ++ Γ) arg next) reads
  | .shapeTest p tag equal operand =>
    let B ← exprType fc operand
    inOperand p tag B
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+1))⟩
    let test ← emitAt e.span (tagTestTerm tag equal 0) (.bind drop) (B::Γ) A
      (scope := held ⟨"",some operand.span⟩ :: scope)
    compileAtom recursive fc scope Γ operand test
  | .singletonTest _ tag equal testLeft left right =>
    let B ← exprType fc left
    let C ← exprType fc right
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+2))⟩
    let test ← emitAt e.span (tagTestTerm tag equal (if testLeft then 1 else 0)) (.bind drop) (C::B::Γ) A
      (scope := held ⟨"",some right.span⟩::held ⟨"",some left.span⟩ :: scope)
    let right ← compileAtom recursive fc (held ⟨"",some left.span⟩ :: scope) (B::Γ) right test
    compileAtom recursive fc scope Γ left right
  | .applyWithReceiver _ callee receiver list requiredList =>
    -- Function.prototype.apply: the target, the receiver and the list are
    -- saved in order; then the list's length and each index are read in order
    -- (CreateListFromArrayLike), and the target is invoked with the receiver
    -- and those elements. A missing, null or undefined list gives none. The
    -- list is never iterated: this is not the spread operation.
    let B ← exprType fc callee
    let R₀ ← exprType fc receiver
    let listTy ← list.mapM (exprType fc)
    let G := SourceTypes.graph (← table)
    if requiredList && (listTy.map (nullishList G)).getD true then
      throw (locatedRefusal (← table) e.span .bindingAnnotation
        "Reflect.apply requires an array argument list")
    -- A tuple of required positions is read index by index. An array of any
    -- length goes to a signature that takes only a rest: its spine's positions
    -- are the actuals, `undefined` at a hole, as `CreateListFromArrayLike`
    -- reads them; nothing here iterates.
    let (elements, dynamic) : List (Ty Tree) × Bool ← match listTy with
      | none => pure ([], false)
      | some T =>
        if nullishList G T then pure ([], false) else
        let some S := spineOf G T
          | throw (locatedRefusal (← table) e.span .bindingAnnotation
              ".apply needs an array list, or a null or undefined one")
        match PositiveRules.expand G S with
        | [.list Tp []] =>
          if Tp.optional.isEmpty && Tp.rest.isNone then pure (Tp.required, false)
          else if Tp.required.isEmpty && Tp.optional.isEmpty &&
              (ProgramTyping.restSigs G B).any (fun ⟨_, (Ps, _), _, _⟩ => Ps.isEmpty) then
            pure ([], true)
          else throw (locatedRefusal (← table) e.span .bindingAnnotation
            ".apply with a list of unknown length needs a target taking only a rest parameter")
        | _ => throw (locatedRefusal (← table) e.span .bindingAnnotation
            ".apply needs an array list, or a null or undefined one")
    let reads := match listTy with
      | some T => !nullishList G T
      | none => false
    let k := elements.length
    let saved := (listTy.toList.reverse) ++ [R₀, B]
    let s := saved.length
    let N : Ty Tree := [← lower (SourceTypes.use .num)]
    -- Slots above the saved operands: the length, then each element read.
    let prepared := if reads then elements.reverse ++ [N] else []
    let p := prepared.length
    let anonymous := held ⟨"",some e.span⟩
    let operandScope := (list.toList.map fun a => held ⟨"",some a.span⟩) ++
      [held ⟨"",some receiver.span⟩, held ⟨"",some callee.span⟩]
    let callEnv := prepared ++ saved ++ Γ
    let callScope := List.replicate p anonymous ++ operandScope ++ scope
    let Rt ← if dynamic then
        let sigs := (ProgramTyping.restSigs G B).filter fun ⟨_, (Ps, _), _, _⟩ => Ps.isEmpty
        match (sigs.find? fun ⟨Rt,_,_,_⟩ => R₀.all Rt.contains) <|> sigs.head? with
        | some ⟨Rt,_,_,_⟩ => pure Rt
        | none => throw ".apply target requires a rest signature"
      else do
        let L ← match PositiveRules.expand G B with
          | [.arrs L _] | [.callable _ _ L _ _] => pure L
          | _ => throw ".apply target requires a single callable contract"
        let ⟨Rt,_,_,_⟩ ← selectSignature G L elements R₀
        pure Rt
    let receiverIndex := p + s - 2
    let receiverCheck := DirectProof.cast callEnv Rt (DirectProof.var callEnv receiverIndex R₀)
    obligation receiver.span receiverCheck.goal (some receiverCheck) "method-receiver" callScope
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+p+s))⟩
    -- The list is the slot below the length.
    let actuals := if dynamic then [Tm.spread (.readAt SourceTypes.spineField (.var 1))]
      else (List.range k).map fun j => Tm.var (k-1-j)
    let call ← emitAt e.span (.invoke (.var (p+s-1)) (.var receiverIndex) actuals) (.bind drop)
      callEnv A (scope := callScope)
    -- The reads run in position order, after the length, so they are emitted
    -- from the last back. The list is the slot just below the length.
    let afterLength ← (List.range k).reverse.foldlM (fun next j => do
      let some E := elements[j]? | throw "an element has no contract"
      let index ← indexTerm j
      let env := (elements.take j).reverse ++ N :: saved ++ Γ
      emitAt e.span (.elemAt (.readAt SourceTypes.spineField (.var (j+1))) index) (.bind next)
        env E "apply-element"
        (scope := List.replicate (j+1) anonymous ++ operandScope ++ scope)) call
    let prepare ← if reads then
        emitAt e.span (.lenOf (.readAt SourceTypes.spineField (.var 0))) (.bind afterLength)
          (saved ++ Γ) N "apply-length" (scope := operandScope ++ scope)
      else pure call
    let afterList ← match list with
      | none => pure prepare
      | some xs => compileAtom recursive fc (operandScope.drop 1 ++ scope) (saved.drop 1 ++ Γ) xs prepare
    let afterReceiver ← compileAtom recursive fc (held ⟨"",some callee.span⟩ :: scope) (B::Γ) receiver afterList
    compileAtom recursive fc scope Γ callee afterReceiver
  | .call _ callee args _ _ _ | .callWithReceiver _ callee _ args | .invoke _ callee args _ _ =>
    -- A method of a saved object that may be nullish throws before the
    -- actuals are evaluated: the saved slot is read past a guard, and the
    -- call made with it refined.
    let G := SourceTypes.graph (← table)
    let saved? ← match (← savedReceiver) with
      | some name => match resolve scope name with
        | some (i, .value) => pure ((Γ[i]?).bind fun O => (nullishSplit G O).map (i, ·))
        | _ => pure none
      | none => pure none
    match saved? with
    | some (i, (N, F)) =>
      let call ← compileCall (compileAtom recursive fc) fc scope (Γ.set i F) e callee args A next
      nullishGuard e.span Γ i N scope call
    | none => compileCall (compileAtom recursive fc) fc scope Γ e callee args A next
  | .arrayLit _ elems spreads =>
    -- Evaluate elements in order. Without spreads, inspect the spine and
    -- its array object together, with the evaluated elements in slots.
    let G := SourceTypes.graph (← table)
    let some S := spineOf G A | throw "an array literal needs an array claim"
    if elems.isEmpty && spreads.isEmpty then
      let proto ← prototypeSlot (held ⟨"",some e.span⟩ :: scope)
      let H := S :: Γ
      let some P := H[proto]? | throw "internal prototype slot mismatch"
      let O ← arrayObject S
      let spine := DirectProof.node Γ (.arrLit []) S .arrLit []
      let object := DirectProof.node H (arrayTerm proto) O .alloc
        [DirectProof.var H 0 S, DirectProof.var H proto P]
      return ← emitPlanned e.span (DirectProof.letE Γ spine object) (.bind next) Γ A (scope := scope)
    let As ← elems.mapM (exprType fc)
    let n := As.length
    if n > arrayChunkSize then
      if let [.list ⟨[], [], some E, _, _⟩ []] := PositiveRules.expand G S then
        let items := (elems.zip As).zipIdx.map fun ((arg, Ai), i) => (arg, Ai, spreads.contains i)
        return ← compileChunkedArrayAtom (compileAtom recursive fc) e S E A items scope Γ next
    let temporaries := (elems.map fun a => held ⟨"",some a.span⟩).reverse
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+n+1))⟩
    let makeScope := held ⟨"",some e.span⟩ :: temporaries ++ scope
    let proto ← prototypeSlot makeScope
    let O ← arrayObject S
    -- Both nodes' derivations are known: the object holding the spine and
    -- the prototype, and the spine of the elements at their positions.
    let H := S :: As.reverse ++ Γ
    let some P := H[proto]? | throw "internal prototype slot mismatch"
    let objectPlan := DirectProof.node H (arrayTerm proto) O .alloc
        [DirectProof.var H 0 S, DirectProof.var H proto P]
    let K := As.reverse ++ Γ
    let spinePlan ← if spreads.isEmpty then do
        let [.list T []] := PositiveRules.expand G S | throw "an array literal needs one tuple contract"
        let casts ← (List.range n).mapM fun i => do
          let some D := ProgramTyping.positionTy T i | throw "an array literal has more elements than its claim"
          let some Ai := As[i]? | throw "internal element slot mismatch"
          pure (DirectProof.cast K D (DirectProof.var K (n-1-i) Ai))
        pure (DirectProof.node K (.arrLit ((List.range n).map fun i => .var (n-1-i))) S .arrLit casts)
      else do
        -- With a spread, the spine's length is not known: every position is
        -- at the claim's one element type, each plain element cast to it,
        -- each spread the spine its operand holds (or is, for a copy).
        let [.list ⟨[], [], some E, _, _⟩ []] := PositiveRules.expand G S
          | throw (locatedRefusal (← table) e.span .bindingAnnotation
              "an array literal with a spread needs an array claim of one element type")
        let parts ← (List.range n).mapM fun i => do
          let some Ai := As[i]? | throw "internal element slot mismatch"
          let v := DirectProof.var K (n-1-i) Ai
          if spreads.contains i then
            match PositiveRules.expand G Ai with
            | [.list ..] => pure (true, v)
            -- Located at the spread, as a member read is (`locatedRead`).
            | _ => pure (true, ← locatedRead ((elems[i]?.map (·.span)).getD e.span) (arraySpineAt G K (n-1-i)))
          else pure (false, DirectProof.cast K E v)
        pure (DirectProof.node K (.arrLit (parts.map fun (s, p) => if s then .spread p.term else p.term)) S
          (.arrParts E (parts.map (·.1))) (parts.map (·.2)))
    let spine ← if spreads.isEmpty then do
        let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
          (fun i => if i == 0 then 0 else i+n))⟩
        emitPlanned e.span (DirectProof.letE K spinePlan objectPlan) (.bind drop) K A (scope := temporaries ++ scope)
      else do
        let make ← emitPlanned e.span objectPlan (.bind drop) H A (scope := makeScope)
        emitPlanned e.span spinePlan (.bind make) K S (scope := temporaries ++ scope)
    elems.attach.zipIdx.reverse.foldlM (fun next (⟨arg,_⟩,i) =>
      compileAtom recursive fc
        ((elems.take i |>.map fun a => held ⟨"",some a.span⟩).reverse ++ scope)
        ((As.take i).reverse ++ Γ) arg next) spine
  | .elemAt _ receiver key =>
    let B₀ ← exprType fc receiver
    -- The key is evaluated, then a nullish operand throws.
    let split := nullishSplit (SourceTypes.graph (← table)) B₀
    let B := (split.map (·.2)).getD B₀
    let K ← exprType fc key
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+2))⟩
    let temporaries := held ⟨"",some key.span⟩::held ⟨"",some receiver.span⟩ :: scope
    -- A string's code unit at the key's number; an array's element at its
    -- one index, from its spine.
    let G := SourceTypes.graph (← table)
    let node ← if decide (Answers G B .isStr true) then
        emitAt e.span (Tm.elemAt (.var 1) (.var 0)) (.bind drop) (K::B::Γ) A (scope := temporaries)
      else do
        let index ← arrayKeyTerm key.span K
        let .num b := index | throw "internal lowering error: an array key is a number"
        -- Planned where the receiver's contract names its spine; otherwise
        -- the choice is open, and the node is searched.
        let plan? ← tryCatch (some <$> elemReadPlan G (K::B::Γ) (DirectProof.var (K::B::Γ) 1 B) b)
          (fun _ => pure none)
        match plan? with
        | some plan => emitPlanned e.span plan (.bind drop) (K::B::Γ) A (scope := temporaries)
        | none =>
          let term := Tm.elemAt (.readAt SourceTypes.spineField (.var 1)) index
          emitAt e.span term (.bind drop) (K::B::Γ) A (scope := temporaries)
    let node ← guarded e.span (K::B₀::Γ) 1 split temporaries node
    let right ← compileAtom recursive fc (held ⟨"",some receiver.span⟩ :: scope) (B₀::Γ) key node
    compileAtom recursive fc scope Γ receiver right
  | .elemWrite _ receiver key rhs =>
    -- The spine is read, the element set, and the spine written back: one
    -- write, so every alias sees the contract kept.
    let B ← exprType fc receiver
    let K ← exprType fc key
    -- A key of type `number` into a homogeneous writable array is the key's
    -- slot: the write is certified where the knowledge bounds it
    -- (`IndexWrites.boundedWriteCheck`, EXPRESSION-TYPING.md, "Writes at a
    -- checked index"). Any other key names one index or is refused.
    let G := SourceTypes.graph (← table)
    let index ← if runtimeNumberKey G K && (IndexWrites.writableElement G B).isSome then pure (Tm.var 1)
      else arrayKeyTerm key.span K
    let C ← exprType fc rhs
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+3))⟩
    let effects := held ⟨"",some rhs.span⟩::held ⟨"",some key.span⟩::held ⟨"",some receiver.span⟩ :: scope
    let result ← emitAt e.span (.var 0) (.bind drop) (C::K::B::Γ) A (scope := effects)
    let write ← emitAt e.span (.writeAt SourceTypes.spineField (.var 2)
        (.setElem (.readAt SourceTypes.spineField (.var 2)) index (.var 0)))
      (.effect result) (C::K::B::Γ) [Labels.nul] (scope := effects)
    let right ← compileAtom recursive fc (held ⟨"",some key.span⟩::held ⟨"",some receiver.span⟩ :: scope) (K::B::Γ) rhs write
    let middle ← compileAtom recursive fc (held ⟨"",some receiver.span⟩ :: scope) (B::Γ) key right
    compileAtom recursive fc scope Γ receiver middle
  | .index _ (some fld) receiver key =>
    let B₀ ← exprType fc receiver
    let K ← exprType fc key
    -- The key is evaluated, then a nullish operand throws.
    let split := nullishSplit (SourceTypes.graph (← table)) B₀
    let B := (split.map (·.2)).getD B₀
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+2))⟩
    let temporaries := held ⟨"",some key.span⟩::held ⟨"",some receiver.span⟩ :: scope
    let arms ← primitiveArms temporaries (K::B::Γ) B fld
    let node ← emitAt e.span (dispatchTerm arms fld 1 (.readAt fld (.var 1))) (.bind drop) (K::B::Γ) A
      (scope := temporaries)
    let node ← guarded e.span (K::B₀::Γ) 1 split temporaries node
    let right ← compileAtom recursive fc (held ⟨"",some receiver.span⟩ :: scope) (B₀::Γ) key node
    compileAtom recursive fc scope Γ receiver right
  | .index _ none receiver key =>
    let B₀ ← exprType fc receiver
    let split := nullishSplit (SourceTypes.graph (← table)) B₀
    let B := (split.map (·.2)).getD B₀
    let K ← exprType fc key
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+2))⟩
    let temporaries := held ⟨"",some key.span⟩::held ⟨"",some receiver.span⟩ :: scope
    -- A key of string or number singletons reads, per singleton, the member
    -- its key names, as a literal key does (`keyedReadTerm`); any other key
    -- reads through an index.
    let G := SourceTypes.graph (← table)
    let term ← match keySingletons G K with
      | some keys => do
        let reads ← keys.mapM fun (tag, fld) => do
          let arms ← primitiveArms temporaries (K::B::Γ) B fld
          pure (tag, dispatchTerm arms fld 1 (.readAt fld (.var 1)))
        pure (keyedReadTerm reads 0)
      | none => pure (.indexAt (.var 1) (.var 0))
    let node ← emitAt e.span term (.bind drop) (K::B::Γ) A
      (scope := temporaries)
    let node ← guarded e.span (K::B₀::Γ) 1 split temporaries node
    let right ← compileAtom recursive fc (held ⟨"",some receiver.span⟩ :: scope) (B₀::Γ) key node
    compileAtom recursive fc scope Γ receiver right
  | .indexWrite _ (some fld) receiver key rhs =>
    let B ← exprType fc receiver
    let K ← exprType fc key
    let C ← exprType fc rhs
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+3))⟩
    let effects := held ⟨"",some rhs.span⟩::held ⟨"",some key.span⟩::held ⟨"",some receiver.span⟩ :: scope
    let result ← emitAt e.span (.var 0) (.bind drop) (C::K::B::Γ) A (scope := effects)
    let write ← emitAt e.span (.writeAt fld (.var 2) (.var 0)) (.effect result) (C::K::B::Γ) [Labels.nul]
      (scope := effects)
    let right ← compileAtom recursive fc (held ⟨"",some key.span⟩::held ⟨"",some receiver.span⟩ :: scope) (K::B::Γ) rhs write
    let middle ← compileAtom recursive fc (held ⟨"",some receiver.span⟩ :: scope) (B::Γ) key right
    compileAtom recursive fc scope Γ receiver middle
  | .arith _ op l r =>
    let B ← exprType fc l
    let C ← exprType fc r
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+2))⟩
    let temporaries := held ⟨"",some r.span⟩::held ⟨"",some l.span⟩ :: scope
    let node ← emitAt e.span (.arith op (.var 1) (.var 0)) (.bind drop) (C::B::Γ) A (scope := temporaries)
    let right ← compileAtom recursive fc (held ⟨"",some l.span⟩ :: scope) (B::Γ) r node
    compileAtom recursive fc scope Γ l right
  | .inKeys p key o =>
    -- The key, then the object, then the test of the key's singleton.
    let B ← exprType fc key
    let C ← exprType fc o
    inOperand p (.hasKey (.str "")) C
    let keys ← inKeyList p B
    for k in keys do inOperand p (.hasKey (.str k)) C
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+2))⟩
    let temporaries := held ⟨"",some o.span⟩::held ⟨"",some key.span⟩ :: scope
    let node ← emitAt e.span (inKeysTerm keys 1 0) (.bind drop) (C::B::Γ) A (scope := temporaries)
    let right ← compileAtom recursive fc (held ⟨"",some key.span⟩ :: scope) (B::Γ) o node
    compileAtom recursive fc scope Γ key right
  | .unary _ .typeof a =>
    -- The operand, then its `typeof`, one tag test per answer.
    let B ← exprType fc a
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+1))⟩
    let node ← emitAt e.span (typeofTerm 0) (.bind drop) (B::Γ) A
      (scope := held ⟨"",some a.span⟩ :: scope)
    compileAtom recursive fc scope Γ a node
  | .unary pos op a =>
    -- The operand, then the constant of its family, then the operator.
    let B ← exprType fc a
    let (arith, c, C, _) ← unaryOperation pos op B
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+2))⟩
    let temporaries := held ⟨"",some e.span⟩::held ⟨"",some a.span⟩ :: scope
    let node ← emitAt e.span (.arith arith (.var 1) (.var 0)) (.bind drop) (C::B::Γ) A (scope := temporaries)
    let constant ← emitAt e.span c (.bind node) (B::Γ) C (scope := held ⟨"",some a.span⟩ :: scope)
    compileAtom recursive fc scope Γ a constant
  | .indexWrite _ none .. => throw "internal unresolved computed key"
  | .write _ fld receiver rhs =>
    let B ← exprType fc receiver
    let C ← exprType fc rhs
    let drop := ⟨next.label, some ((next.mapping.getD (List.range (Γ.length+1))).map
      (fun i => if i == 0 then 0 else i+2))⟩
    -- JS assignment returns its evaluated RHS; the calculus write returns null.
    let effects := held ⟨"",some rhs.span⟩::held ⟨"",some receiver.span⟩ :: scope
    let result ← emitAt e.span (.var 0) (.bind drop) (C::B::Γ) A (scope := effects)
    let write ← emitAt e.span (.writeAt fld (.var 1) (.var 0)) (.effect result) (C::B::Γ) [Labels.nul]
      (scope := effects)
    let right ← compileAtom recursive fc (held ⟨"",some receiver.span⟩ :: scope) (B::Γ) rhs write
    compileAtom recursive fc scope Γ receiver right

/-- Typed result of the saved method operation. -/
@[nospecialize] partial def methodPlanType (fc : SourceClaims.Function Tree)
    (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree))
    (operation : SourceExecution.Operation) : Compiler (Ty Tree) := do
  match operation with
  | .methodRead original receiver key call =>
    return (← executionMethod fc scope Γ original receiver key call).1
  | .invokeSaved original _ _ _ => exprType fc original
  | _ => throw "internal execution plan: expected a method operation"

/-- The invocation uses the previously read member and evaluated receiver.
The call atom retains source metadata for spread and primitive dispatch checks. -/
@[nospecialize] partial def compileMethodOperation (recursive : RecursiveLowering) (fc : SourceClaims.Function Tree)
    (scope : List (ScopeBinding Tree)) (Γ : List (Ty Tree))
    (operation : SourceExecution.Operation) (next : Target) : Compiler Target := do
  match operation with
  | .methodRead original receiver key call =>
    -- A nullish receiver throws before the member is read: the saved slot
    -- is read past a guard, the read made with it refined.
    let some (i, .value) := resolve scope receiver.name
      | throw "internal execution plan: missing saved method receiver"
    let split := (Γ[i]?).bind (nullishSplit (SourceTypes.graph (← table)))
    let Δ := match split with
      | some (_, F) => Γ.set i F
      | none => Γ
    let (A, term) ← executionMethod fc scope Δ original receiver key call
    if let .bindWithReceiver .. := call then
      let B ← exprType fc original
      obligation original.span ⟨Δ,term,B⟩ none "expression-claim" scope
    let read ← emitAt original.span term (.bind next) Δ A (scope := scope)
    guarded original.span Γ i split scope read
  | .invokeSaved original prepared receiver method =>
    let .invoke pos _ args spreads typeArgs := prepared
      | throw "internal execution plan: expected a saved invocation"
    let call := Fragment.Expr.call pos (.var method.source method.name) args spreads typeArgs []
    withSavedInvocation original receiver.name (compileAtom recursive fc scope Γ call next)
  | _ => throw "internal execution plan: expected a method operation"

/-- Compile compound conditions as short-circuit edges. `cond` is the
predicate (`executionPredicate`) of a plan the callers (`compileCondition`,
a correlated `choose`) have just evaluated as graph nodes, each source
operand typed at its claim there, and the dispatch reads again operands that
nothing between has written. `&&` and `||` state their whole expression's
claimed typing as an obligation. A negation dispatches on its operand with
the arms exchanged and states none: its claim is checked where the
evaluation computes it, and its operand's reads by the dispatch's own nodes,
with the knowledge their edges carry, such as the field a failed test left
(`HeapKnowledge.observeTag`), which a context alone does not state. -/
@[nospecialize] partial def compileConditionAtom (recursive : RecursiveLowering) (fc : SourceClaims.Function Tree) (scope : List (ScopeBinding Tree))
    (Γ : List (Ty Tree)) (cond : Fragment.Expr) (yes no : Target) : Compiler Target := do
  -- A family guard's test dispatches on its own Boolean: the edges' yields
  -- state what each answer leaves of the name (`PromiseCalls.memberYield`).
  if let .tagMember .. := cond then
    let shift := fun (t : Target) (k : Nat) =>
      (⟨t.label, some ((t.mapping.getD (List.range scope.length)).map (·+k))⟩ : Target)
    return ← memberNodes fc scope Γ cond (fun k => .branchBind (shift yes (k+1)) (shift no (k+1)))
      (compileAtom recursive fc scope Γ)
  let simple := do
    let A ← exprType fc cond
    if let some (snapshot, read, tested) := readGuard scope cond then
      -- Preserve the tested read until tag dispatch, so its heap link can
      -- justify the branch's current-content assertion. The singleton literal
      -- has no effects; every source operand still has its typing obligation.
      let B ← exprType fc read
      let ds := held ⟨snapshot,some read.span⟩ :: scope
      let K := B :: Γ
      -- A read of a field of a path's witness is a read of the longer path:
      -- its witness, where the scope holds one, is the saved read on both
      -- edges, which holds the value the path's link states and the test's
      -- refinement of it (HOST-FAMILIES.md, "Entries").
      let longer : Option Nat := match read with
        | .read _ f (.var _ w) => (valueSlot scope w).bind (longerWitness scope · f)
        | _ => none
      let lift := fun (t : Target) =>
        ⟨t.label, some ((t.mapping.getD (List.range scope.length)).map
          fun i => if longer == some i then 0 else i+1)⟩
      let node ← emitBranch ds K tested A (lift yes) (lift no)
      let predicate ← compileAtom recursive fc ds K tested node
      compileAtom recursive fc scope Γ read predicate
    else
      let node ← emitBranch scope Γ cond A yes no
      compileAtom recursive fc scope Γ cond node
  match cond with
  | .arith p .eq l r =>
    -- Each operand once, in source order, then one comparison, which
    -- branches on its own answer: its edges' yields narrow each operand,
    -- and the objects its value was read from, by the tags of the other's
    -- type (`PromiseCalls.comparisonYield`).
    let A ← exprType fc cond
    let B ← exprType fc l
    let C ← exprType fc r
    let shift := fun (t : Target) =>
      (⟨t.label, some ((t.mapping.getD (List.range scope.length)).map (·+3))⟩ : Target)
    let temporaries := held ⟨"",some r.span⟩::held ⟨"",some l.span⟩ :: scope
    let node ← emitAt p (.arith .eq (.var 1) (.var 0)) (.branchBind (shift yes) (shift no)) (C::B::Γ) A
      (scope := temporaries)
    let right ← compileAtom recursive fc (held ⟨"",some l.span⟩ :: scope) (B::Γ) r node
    compileAtom recursive fc scope Γ l right
  | .logical _ andOp left right =>
    let _ ← LoweringExpression.closureExpr recursive fc scope Γ cond
    -- Where `Array.isArray` holds, a record or `unknown` arm is the built-ins'
    -- `readonly unknown[]` (`arraySlice`).
    let arrays ← if arrayTested left then some <$> builtinArrayTy else pure none
    let G := SourceTypes.graph (← table)
    let singles ← conditionSingletons G scope Γ left
    let origins ← executionOrigins
    let original := fun (n : String) => match origins.lookup n with
      | some (.var _ o) => o
      | _ => n
    let kinds ← sourceKindLabels Γ
    let G := SourceTypes.graph (← table)
    -- The comparisons' operands' types, which a comparison's narrowing reads.
    let typedOperands ← (comparisonOperands left).mapM fun e => do pure (e.span, ← exprType fc e)
    let typed := fun (e : Fragment.Expr) => typedOperands.lookup e.span
    let H := conditionContext G scope Γ left andOp arrays (singletonOf singles) original kinds (typed := typed)
    let rhs ← compileConditionAtom recursive fc scope H right yes no
    compileConditionAtom recursive fc scope Γ left (if andOp then rhs else yes) (if andOp then no else rhs)
  | .not _ e => compileConditionAtom recursive fc scope Γ e no yes
  | .read p f (.var _ name) =>
    -- The truthiness of a field of an immutable binding's object, where some
    -- arm of it leaves the field optional or unnamed, so that no fact about
    -- what the field holds is claimed (`IteratorResult` on `done`): the read,
    -- then a truthiness dispatch on its value, whose link to the field
    -- refines the object's arms on each edge (`fieldSlice`), as a
    -- discriminated union's are by a singleton test.
    match valueSlot scope name with
    | some k =>
      let G := SourceTypes.graph (← table)
      let T := Γ[k]?.getD []
      let fixes := fun (a : Tree) => (PositiveRules.expand G [a]).all fun c => match c with
        | .refs fs _ vs .. => (Stored.views fs ++ vs).any (·.1 == f)
        | _ => false
      let refines := [true, false].any fun q =>
        let slice := if BranchRefinement.excludesUndef (.tag .truthy q)
          then BranchRefinement.presentSlice G T f .truthy q
          else BranchRefinement.fieldSlice G T f .truthy q
        slice.length != T.length
      if refines && !T.all fixes then
        let A ← exprType fc cond
        let width := scope.length
        let longer := longerWitness scope k f
        let drop := fun (t : Target) =>
          (⟨t.label, some ((t.mapping.getD (List.range width)).map fun i => if longer == some i then 0 else i+2)⟩ : Target)
        let dispatchNode ← emitAt p (.var 0) (.tagBind .truthy (drop yes) (drop no)) (A::Γ) A "tag-dispatch"
          (scope := held ⟨"",some p⟩ :: scope)
        emitAt p (.readAt f (.var k)) (.bind dispatchNode) Γ A "tag-dispatch" (scope := scope)
      else simple
    | none => simple
  | _ => simple

end LoweringAtoms
end Verification.SourceElaboration
