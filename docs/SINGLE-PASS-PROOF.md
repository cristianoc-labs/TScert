# The single pass's graph proof

Tolerant frames in the indexed model: the Lean reading of the working note
"Tolerant frames" (11 November 2026, with its
[errata](drafts/tolerant-frames-note-errata.md)), and the proof of the
[single pass](SINGLE-PASS.md)'s graph theorem, `run_sound_single_pass`: an
accepted call of `SinglePass.run` guarantees its graph (`RunSound`, the
interface [the unit theorem](SINGLE-PASS-THEOREM.md#2-the-hypotheses)
reads). Its definitions and theorems are in
`lean/Verification/Semantics/Framing/IndexedStates.lean`,
`lean/Verification/FramingLogic/TolerantFrames/Instances.lean`,
`lean/Verification/Programs/SinglePass/GraphSafety.lean` and
`lean/Verification/FramingLogic/TolerantFrames/Bridges/Grow.lean` (and the modules each section names), namespace
`Verification.TolerantFrames`. Each claim below is labelled **proved** (with
its Lean name) or **not proved**.

## The mechanism it extends

[Footprints](FOOTPRINTS.md#changes-and-footprints): a footprint is a list
of regions with changes, its meaning $`\mathrm{Post}\ \Phi\ \rho\ h\ h'`$
relating the heap its regions are read at to a later heap, and the
stability check accepts a fact under a footprint when each footprint entry
changes the fact's support within its tolerance or is apart from it
([the stable set for density](FOOTPRINTS.md#the-stable-set-for-density),
[index facts](FOOTPRINTS.md#index-facts)). The modality below quantifies
over the transitions those footprints bound; its atom theorems are the
support and stability lemmas (`stable_sound`, `holdsAt_kept`,
`dense_support`) stated against that quantifier.

## States and admissible transitions

A state $`s=(n,W,h)`$ is a budget $`n>0`$, a world $`W`$ at $`n`$ with
$`\mathrm{WorldAdm}\ W`$, and a heap with $`\mathrm{HeapOk}\ n\ W\ h`$
(`IndexedHeap`). The admissible transition is

```math
s \to s' \iff n' \le n \;\wedge\; \mathrm{WExt}\,(\mathrm{trunc}_{n'}\,W)\,W'
```

(`Admissible`). Proved:

- reflexivity and transitivity through the intermediate world
  (`Admissible.refl`, `Admissible.trans`);
- heap growth, $`|h|\le|h'|`$, from the heap's length being the world's
  (`Admissible.length_le`);
- a location whose contract admits the single value $`v`$ holds $`v`$ in
  every reachable state (`Admissible.stable_value`), and a path through such
  locations reads its value there (`Admissible.stablePath`,
  `Admissible.readPath`).

**Budget zero.** States have positive budget throughout. At budget zero
$`\mathrm{Safe}\ \Xi\ T\ 0\ W\ h\ t`$ is the term's reference validity
$`\mathrm{RefsOk}\ W\ t`$, so an execution that has used its budget carries
no other obligation, and every assertion is read where single-value
contracts determine contents.

**Well-formed endpoints and execution.** Both ends of an admissible
transition are states, so each heap meets its world (`HeapOk`) by the
definition of a state; `Admissible` relates their worlds and builds no
successor. That an execution step reaches a well-formed successor is
preservation, proved separately: typed steps by `HasTyUsing.sound`, graph
transitions by `ControlFlow.state_progress`, native and imported calls by
the meaning of their callable types (their contracts, below).

## Kinded states

The model's worlds are the note's kinded ones (§§2–3 of the
[Tolerant frames note](REFERENCES.md#the-tolerant-frames-note)). A world
entry is a role and a contract
([Worlds](../lean/Verification/Semantics/Worlds/Worlds.lean)): a field F, a cell C,
an element cell E, an array's spine or a view spine of a fixed format and
length S, an object's identity I. Extension keeps every entry and truncation
every role. A term's references are valid (`RefsOk`) when every location it
names has the role its position demands: an identity under an object, a spine
under `[]`, a field or a cell under any other key, an element cell in a
spine, and, under a typed array's descriptor, a view spine of its format and
length. A heap meets a world (`HeapOk`,
[Heaps](../lean/Verification/Semantics/Worlds/Heaps.lean)) in its contracts below
the level and in its shapes at every level, zero included: each location
holds contents of its role's category (a source value in F, C and E, an
array's spine in an array spine, in a view spine of form `view_N` a view
spine of its format listing `N` cells, so with no hole, `null` in I) with
valid references (`Shaped`). The category of a location's contents read from
the contents alone, an array's spine, a view spine or a value
(`contentsCategory`), is its role's (`Shaped.category`), so it is kept by
every admissible transition (`Admissible.contentsCategory`).

Safety (`Safe`, `SafePostW`, `SafePostExcW`, `SafeWith`, `SafeGraph`)
requires the running term's, or the graph state's (`StateRefs`), references
valid at every budget, zero included. The meaning of a function or
constructor type takes the callee's, the receiver's and the actuals' validity
at its boundary (`Promise`, `PromiseWith`, `ConstructPromise`). A record's,
a writable optional field's and a writable index's storage positions state
the role of the location their key finds (`RoleIn`; `recT`, `optT`,
`dictCellT`).

The typing rules supply what the steps do not: an allocation's and a write's
payload has its role's category (`Payload`), each allocated key fits its
stated role (`StorageRole.fitsKey`), a typed allocation names no view
metadata key, a typed write targets no view spine, and a rest spine's
elements are source values (`RestSpine`). Typed-step preservation is
`HasTyUsing.sound` (induction on the typing derivation), over a term whose
references are valid in the entry world; graph safety is
`ControlFlow.state_progress` and `state_safe` (induction on the budget over
every `Transition`), from node expressions and a state whose references are
valid. A request's semantic clauses (`PassUnit.SafeClause` and the others)
quantify over entries whose environment has valid references (`RootsOk`);
its code's node expressions mention no location, which the pass checks
(`GraphGuarantee.source`), so their references are valid in every world.

## Adequacy

A run of $`k`$ steps that a safety derivation covers, from a state with
$`k<n`$, ends in a state an admissible transition reaches, the derivation
continuing there; its intermediate worlds are the derivation's, matched to
the run by determinism of the step relation (proved: `run` for
`SafePostExc`, `safe_run` for `Safe`). On each exit the endpoint carries the
exit's postcondition: a value meets its type and $`Q`$ (`run_normal`), a
raise is a throw of the exception family and meets $`R`$ (`run_throw`). Each exit has its own footprint and post: a judgment whose normal exit meets
$`c_n`$ and $`Q_n`$ from the run's first heap, and whose exceptional exit
meets $`c_e`$ and $`Q_e`$, gives on the normal exit an action of $`c_n`$ with
the residual budget $`n'+k=n`$, the value's type and $`Q_n`$
(`action_normal`), and on the exceptional exit an action of $`c_e`$ with the
raised value $`e`$ closed, of the exception family, and $`Q_e`$
(`action_throw`). A normal-only judgment leaves the exceptional exit at
$`\top`$ (`action_throw_top`). The graph machine is deterministic
(`transition_det`); a graph run that `SafeGraph` covers with budget left ends
in an admissible state (`graph_run`).

One expression end to end, proved: a typed field write
(`ExpressionEffects.fieldWriteWithin` with $`\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{keep}\}`$,
the closed weakening `fieldWriteFrame_closed` of its frame
$`\{x.f:\mathsf{any}\}`$, `fieldWriteStep_sound`, which also states its
postcondition $`x.f \doteq a`$ for the written value $`a`$),
safe at $`s`$, run with budget left to a value or a raise, ends in a state an
action of that effect reaches, with the residual budget, the result's type or
the raised value's family, and every bound $`y\le|x|`$ that held at $`s`$
(`field_write_keeps_bound`).

## Graph safety and transfer

`SafeGraph` is established from node obligations (proved: `graph_safe`,
`graph_safe_at`). The invariant `GraphInv` states, at positive budget only: at
`.at l ρ` the node assertion $`\mathrm{pre}_l`$; at a partially evaluated
`.eval` its node's local safety `SafePostExc` from the node's entry state
$`s_0`$, the current world reached from $`s_0`$ (`Reach`) and the node's
exit obligations; at `.done` the result type and the normal exit post
$`Q_{\mathrm{res}}`$ of the heap; at `.raised` a closed value of the exception
family and the exceptional exit post $`R_{\mathrm{res}}`$. One transition from
the invariant is `graph_step`; `graph_safe` iterates it. Its premises are

- `NodesChecked`: from every state where $`\mathrm{pre}_l\ \rho`$ holds, node
  $`l`$ exists, is locally safe with exit footprints $`c_n, c_e`$ and posts
  $`Q_n, Q_e`$, and meets its `NodeObligations`;
- `AdminClosed`: each $`\mathrm{pre}_l`$ survives an admissible transition
  that keeps the heap (the world truncated by entering a node).

`NodeObligations` are, per exit: the shape a continuation needs to take a
transition (a Boolean at a branch), required at every budget so that a
successor exists at budget one; the normal target (`NormalTarget`: the
target's assertion at `mapEnv θ (push v ρ)` or `mapEnv θ ρ`, the branch's by
the observed Boolean, the result type and $`Q_{\mathrm{res}}`$ at `ret`), from an action of $`c_n`$,
the value, its type one level above (`Above`) and $`Q_n`$; and the raise
target (`RaiseTarget`: the handler's assertion with $`e`$ bound, or the
exception family and $`R_{\mathrm{res}}`$ when it escapes), from an action of $`c_e`$, $`e`$ closed,
its family above, and $`Q_e`$. Entering a node and each continuation or
handler transition spend one level; no obligation is read at budget zero.

TRANSFER (proved: `transfer`, module
`lean/Verification/FramingLogic/TolerantFrames/Bridges/Transfer.lean`) builds `NodeObligations` from the shape, the
retained index facts $`K_n`$, $`K_e`$ under $`\Box_{c_n}`$, $`\Box_{c_e}`$ at
$`s_0`$, and the per-exit target entailment, which receives the retained
facts transported (`Transported`): each $`F\in K`$ holds as $`F'`$ at every
target environment $`\rho'`$ under every renaming $`g`$ with
$`F.\mathrm{mapM}\ g = F'`$ and $`\rho'(g\,i)=\rho\,i`$ on $`F`$'s slots
(`transported_of`, from `holdsAt_mapM`); `mapEnv_slot` and
`mapEnv_push_slot` give the slot condition for an edge mapping with and
without the exit's value bound. The continuations `branchBind` and `tagBind`
are outside this statement (`ShapeOk` is false there).

The note's loop `for (j = from; j < to; j++) out[j] = xs[j]`, head facts
$`0\le j`$ and $`\mathit{to}\le|\mathit{xs}|`$, `out` possibly `xs`, proved at
two edges:

- the aliasing element write: its local judgment within
  $`G=\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{grow}\}`$
  (`grow_write_judgment`, from `ExpressionEffects.write_within_exc`, which
  covers an element write at a run-time index whatever array it writes), and
  its obligations toward the increment, $`\mathit{to}\le|\mathit{xs}|`$ by
  (Grow) and $`0\le j`$ reading no heap (`loop_write_obligations`);
- the back edge with a changed head valuation: after $`j'=j+1`$, the
  head's slot 0 holds $`j'`$, $`\mathit{to}\le|\mathit{xs}|`$ is retained under
  the increment's empty effect and renamed from slots 2, 3 to 1, 2, and
  $`0\le j'`$ follows from $`0\le j`$ and the increment's post
  (`loop_back_edge`).

Two graphs with an actual throw instantiate `graph_safe`
(`lean/Verification/FramingLogic/TolerantFrames/Examples.lean`, proved): in
`handledGraph` node 0 throws `null` to a handler node returning the value it
receives, the raise target the handler's assertion with the thrown value
bound (`handled_safe`); in `escapingGraph` the throw escapes, the raise target
the graph's exception family (`escaping_safe`), and a run to the raised state
raises `null` (`escaping_raised`, from `invocation_raised`).

The increment's local judgment, proved (`increment_judgment`): with slot 1
holding a non-negative integer $`j`$ below the integer slot 2 holds (the
guard's $`j<\mathit{to}`$), `j + 1` takes one step to the double of
$`j+1`$, a safe integer (`SafeIntegers.add_safe`), keeping the heap; its post
is the one `loop_back_edge` takes. The increment node is then checked in the
form `NodesChecked` asks, its judgment and its back edge's obligations
together (`increment_checked`). The loop's initialisation, guard and read
nodes are not proved: a closed instance of `graph_safe` for the loop needs
their judgments (the comparison `j < to` as a Boolean, the read
$`\mathit{xs}[j]`$ within the array's spine contract) and a concrete world
for $`\mathit{xs}`$ and $`\mathit{out}`$. Both edges take the escaping
throw's obligation from the node's exception family one level up (`hΞ`).

## One action per invocation

Module `lean/Verification/Programs/TolerantFramesInvocation.lean`. A graph
run from a state `GraphInv` describes, with budget left, ends in a state it
describes, reached by an admissible transition (proved: `graph_inv_run`, each
transition the one `graph_step` supplies, by `transition_det`). So a run of
an invocation from a node entry whose assertion holds ends, at `.done v`, with
$`v`$ of the result type and $`Q_{\mathrm{res}}`$ of the heap
(`invocation_done`), and at `.raised e` with $`e`$ closed, of the exception
family, and $`R_{\mathrm{res}}`$ (`invocation_raised`). Where
$`Q_{\mathrm{res}}`$ bounds the heap by $`c_n`$ from the entry heap, the run is
one action of $`c_n`$ from the entry state, at every name valuation
(`invocation_action`; `invocation_throw_action` for $`c_e`$ and
$`R_{\mathrm{res}}`$), and a fact under $`\Box_{c_n}`$ at the entry holds at the
exit (`invocation_box`): a callee's invocation is the action a caller's
`transfer` consumes. Effects are required at the exits only.

The node assertions carry the bound so far from the fixed invocation entry
heap $`h_0`$, and each exit composes the node's effect onto it, proved:

- a closed node effect $`c_n\le c`$ (`bound_step`, from
  `Closed.Holds.trans_on`), the handler's exceptional effect alike;
- the fresh-spine exemption: a node effect within $`c`$ on the locations below
  $`|h_0|`$ only (`bound_step_fresh`);
- the administrative transitions keep the heap, so the bound conjoined to the
  node assertions keeps `AdminClosed` (`adminClosed_bound`);
- a regional node effect $`\Psi`$ at the node's positions, rebased to the
  entry values: an action of $`\Phi_q`$ from the invocation's entry where
  $`\Phi_p\mathbin{+\!\!+}\mathrm{rebase}(\Psi)\le_{cl}\Phi_q`$ with
  $`\mathrm{ClassOk}\ cl`$ at the invocation's entry heap (`action_compose_at`,
  the lift of `Post.compose_at`); the rebasing evidence holds wherever each
  position's value is read from an entry position along a stable path of the
  entry world (`rebaseOk_stable`).

## The modality

```math
\mathrm{Action}_\Phi^\rho\ s\ s' \iff s\to s' \wedge \mathrm{Post}\ \Phi\ \rho\ h\ h'
\qquad
\rho,m,s\models\Box_\Phi F \iff \forall s'.\ \mathrm{Action}_\Phi^\rho\ s\ s' \Rightarrow \rho,m,s'\models F
```

(`Action`, `Box`): the name valuation $`\rho`$ and the entry mark $`m`$ are
fixed across it. An assertion $`g`$ is invariant when every admissible
transition keeps it (`Invariant`); this is $`g\vdash\Box_\top g`$ for
$`\top=\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{any}\}`$
(proved: `invariant_iff_top`). An effect is rigid at $`\rho`$ when its
action is transitive (`Rigid`). The laws, proved:

| Law | Statement | Lean |
| --- | --- | --- |
| (a) | $`\Box_\Phi F\vdash F`$ | `box_elim` |
| (b) | $`\Box_\Phi(F\wedge G)\dashv\vdash\Box_\Phi F\wedge\Box_\Phi G`$; $`F\vdash G`$ gives $`\Box_\Phi F\vdash\Box_\Phi G`$ | `box_and`, `box_mono` |
| (c) | actions of $`\Phi`$ from $`s`$ are actions of $`\Psi`$ gives $`\Box_\Psi F\vdash\Box_\Phi F`$ at $`s`$ | `box_anti` |
| (d) | $`g`$ invariant gives $`g\vee\Box_\Phi F\vdash\Box_\Phi(g\vee F)`$ | `box_or` |
| (e) | $`\Phi`$ rigid gives $`\Box_\Phi F\vdash\Box_\Phi\Box_\Phi F`$ | `box_idem` |

Inclusion of actions, proved: a footprint within another by
`Footprint.le cl`, from a state where the class evidence `cl` holds
(`action_le`); a closed footprint within another, from every state
(`action_le_closed`).

Rigidity, proved: every closed footprint is rigid (`closed_rigid`, from
`Closed.Holds.trans_on`); the spine of $`x`$ with the cells it lists, both
at $`\mathsf{any}`$, is not, by a three-location witness in which a first
action makes the spine list an old cell and a second changes that cell
(`cells_not_rigid`). A stable path is rigid under every effect: its value is
read in every state an action reaches (`stable_rigid`), and the path's
stability is invariant (`stableAt_invariant`), so the witness of
$`\mathrm{rigid}(\pi)`$ is a fact of the world. Freshness of a spine against
the entry mark reads no heap and is invariant (`fresh_invariant`).

Rigidity on a domain, proved. $`\Phi`$ is rigid on $`D`$ at $`\rho`$ when its
action is transitive from every state where $`D`$ holds (`RigidOn`); then
$`D\wedge\Box_\Phi F\vdash\Box_\Phi\Box_\Phi F`$ (`box_idem_on`), and an invariant
$`D`$ holds at every state an action reaches (`rigidOn_domain`), so
idempotence iterates. A spine region at a path,
$`\{x.p.k:\delta\}`$, is rigid on the domain of the path's stability,
$`\mathrm{StableAt}\ x\ p\ v`$, whatever $`\delta`$ (`path_rigid_on`): the region
reads the same locations at every heap where the path reads $`v`$
(`path_mem_eq`), and changes compose (`Change.Holds.trans`).

## Entering the modality

The tolerant frame theorem, proved: a fact kind whose support the effect
respects under separation knowledge $`K`$ holding at $`s`$ enters
$`\Box_\Phi`$ (`tolerant_frame`), and an atom whose support the effect
respects under the evidence of its own arena enters it (`Parity.atom_frame`).
The atoms, proved, with
$`G=\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{grow}\}`$,
each an instance of the tolerant frame theorem at the support
$`\{x.\mathsf{spine}:\mathsf{grow}\}`$, which $`G`$ respects since $`x`$
reads an array:

```math
y\le|x| \;\vdash\; \Box_G\,(y\le|x|)
\qquad
\mathrm{dense}(x,k) \;\vdash\; \Box_G\,\mathrm{dense}(x,k)
```

(`RawDerivation.grow`, `RawDerivation.dense`, through `tolerantFrame`, with
`SupportEvidence.lengths` and `SupportEvidence.dense`), for variables $`x`$,
$`y`$ and a fixed prefix $`k`$; `grow` states the first for the acceptance
path's index fact, through `Parity.atom_frame`. Density here is physical presence of the first $`k`$ spine entries: it states neither that the listed cells are allocated nor anything of the elements' contents.
Along a stable path $`p`$, $`y\le|x.p|\vdash\Box_G(y\le|x.p|)`$
(`grow_path`): the note's (Rigid) with (Grow), the rigidity supplied by the
world, the bound read at a fresh slot holding the path's value and kept by
`grow`. $`y\le|x.p|`$ is the pass's linear index fact over the value of $`y`$
and the length term at $`x`$'s path $`p`$ (proved: `pathLowerBound_iff`). That
`StableAt` follows from the pass's own path-preservation evidence is not
connected.

## The facts a step is not handed

The pass stores facts over names and hands a step's rule the facts over the
names its expression mentions (`SinglePass.materialize`); `applyDelta`
removes a handed fact the rule's output lost and keeps every other stored
fact. Module `lean/Verification/Programs/TolerantFramesNamed.lean`.

A named fact $`a`$ is read at a name valuation $`\eta`$ (each name its value)
and a heap, with each name for a slot (`AtomHolds`); a separation fact
relates its subject's fields to its partners' at names. Its meaning needs no
slot. $`\mathrm{Named}\ S\ \eta`$ holds at a state when every fact of $`S`$
holds at $`\eta`$ and the state's heap. Proved:

- every named fact survives an extension of the heap (`atomHolds_extend`),
  which proves its support `all` (`atom_supports_all`), so it survives every
  action of the empty effect (`atom_frame_empty`, the tolerant frame); a
  fact reading no heap has the empty support (`atom_heapFree_supports`) and so
  holds in every heap (`atomHolds_heapFree`, the tolerant frame at the empty
  support), where
  $`a.\mathrm{heapFree}`$ is exactly the pass's handler filter: values, alias
  links, separation, and index facts with $`\mathrm{envOnly}`$; a fact reads
  only its names' values (`atomHolds_congr`), so naming a step's result $`r`$,
  fresh for $`S`$, keeps $`S`$ (`named_set`);
- (Keep) for $`c\le\{\mathsf{values}:\mathsf{keep},\ \mathsf{spines}:\mathsf{keep}\}`$,
  $`\mathrm{Named}\ S\ \eta\vdash\Box_c\,\mathrm{Named}\ S\ \eta`$
  (`named_keep_box`); for $`S`$ heap-free,
  $`\mathrm{Named}\ S\ \eta\vdash\Box_\Phi\,\mathrm{Named}\ S\ \eta`$ for every
  $`\Phi`$, the empty support respected by every effect (`named_any_box`,
  through `frame_box`); a footprint within such a $`c`$ by class evidence
  $`cl`$ keeps $`S`$ from a state where $`\mathrm{ClassOk}\ cl`$ holds at the
  action's source heap (`named_le_box`), the evidence of a density fact
  holding at the heap the density holds at (`dense_class_at`);
- the step, both exits: a judgment whose normal exit is within such a
  $`c_n`$, run to a value with budget left, ends in an action of $`c_n`$ with
  the residual budget, the value's type, the exact post and
  $`\mathrm{Named}\ S\ \eta[r\mapsto v]`$ (`preserving_normal`); a throw ends in
  an action of $`\top`$ with the raised value closed and of the exception
  family and the heap-free part of $`S`$ (`preserving_throw`);
- the preserving judgments: an inspection (`inspection_keeps`, from
  `inspect_frame`), a call `keepsCall` accepts (`keepsCall_keeps`, from
  `selectedCall_sound` at the empty footprint) and a call `freshCall` accepts
  (`freshCall_keeps`, from `keepsHeap_prefix`) have their normal exit within
  $`\{\mathsf{values}:\mathsf{keep},\ \mathsf{spines}:\mathsf{keep}\}`$. At a
  node whose step `keepsCall` accepts, both exits together
  (`keepsCall_frame`): the normal return exposes the rule's output
  $`\mathrm{shift}\ k`$ for the handed facts $`k`$ and every fact of $`S`$,
  handed or not, at $`\eta[r\mapsto v]`$; the throw exposes the heap-free
  facts of $`S`$.

A fact whose names hold no slot is kept under $`\eta`$, not at the positional
environment: `Transported` states only facts over slots, so a slotless fact
holds in the named invariant and enters no target assertion until a slot
holds its names.

Every `preserving` case of the pass has its normal exit within
$`\{\mathsf{values}:\mathsf{keep},\ \mathsf{spines}:\mathsf{keep}\}`$: the four
call layers through `keepsHeap` (proved for `keepsCall` and `freshCall`;
`elementsCall` and `requiresCall` test the same `keepsHeap` of the selected
effect), and the other step kinds through their terms (proved for
inspections; the term shapes `created`, the reads and `knownValue` require are
not connected here). The frame consumes no class evidence: `keepsHeap`
compares the closed bound of the selected exit's frame with the empty one
([frame checks](FOOTPRINTS.md#frame-checks)). Two conditions are outside it: the result's name
is fresh for the spine (a premise, `hr`), and the output the pass applies is
the checked rule's (`Checker.select` agreeing with `run`).

### A step's normal effect

Each checker states, beside its output, the normal effect of the rule that
decides a step (`Checker.normal`, $`\top`$ by default) and proves it of every
step its `run` accepts (`Checker.normal_sound`). The pass frames a step
(`applyDelta … true`) where its checker's effect, read at the summaries the
step is selected and checked with, is
$`\{\mathsf{values}:\mathsf{keep},\ \mathsf{spines}:\mathsf{keep}\}`$;
the checker whose `run` its selection is states the same effect
(`passRunChecker_normal`). $`\mathrm{KeepsPost}`$ is the normal exit within
$`\{\mathsf{values}:\mathsf{keep},\ \mathsf{spines}:\mathsf{keep}\}`$.
Each layer states its own rule's effect and reads its base's otherwise:

- the base rules (`Checker.steps`, `passSteps`, `Checker.subtypingSteps`
  under a qualified body's call layers, `stepsNormal`): an ordinary step and a write $`\top`$; every other base
  rule fixes the term's shape (`base_shape`): `pure` and `reading` an
  inspection by their checked purity, the four reads `.readAt f (.var i)` with
  $`i`$ a slot holding a value (for `linkedRead`, an object by the link fact),
  `knownValue` a slot, `allocated` an allocation or merge of slots, `created`
  a graph closure's creation, which allocates its two frames
  (`created_keeps`); so each keeps the heap (`base_keeps`, with
  `pure_inspect`);
- the call layers: a call promising its receiver's elements, one at a
  precondition whose selected signature keeps the heap, one allocating its
  result and one keeping the heap state the empty effect
  (`PromiseCalls.elementsCall_keeps`, `requiresCall_keeps`,
  `freshCall_keeps`, `keepsCall_keeps`, from `selected_sound`,
  `requiresTree_sound` and `keepsHeap_prefix`); a call changing its
  receiver's own locations states $`\top`$; a layer mapping its base's
  output (stable facts, index atoms, postconditions, negations) states its
  base's effect;
- both exits (`preserving_step_frame` for any checker given $`\mathrm{KeepsPost}`$):
  from `run`'s output
  $`\mathit{out}`$ over the handed facts, a normal return is an action of
  $`\{\mathsf{values}:\mathsf{keep},\ \mathsf{spines}:\mathsf{keep}\}`$ with
  $`n'+k=n`$, the result's type, $`\mathit{out}`$ at $`\mathrm{push}\ v\ \rho`$ and
  $`\mathrm{Named}\ S\ \eta[r\mapsto v]`$, every fact kept by the tolerant
  frame at the support `all` (`named_keep_box`); a throw is an action of
  $`\top`$ with the raised value closed and of the exception family and the
  heap-free part of $`S`$.

An `ensuresCall` step maps its base's output, so it is framed where the
layer below states the empty effect.

The theorems above take the output of a checker's `run` (`hr`); the pass's
own conditions discharge it ([the selected output](#the-selected-output-under-the-passs-tree-check)).

### The selected output under the pass's tree check

Module `lean/Verification/Programs/TolerantFramesSelect.lean`. The pass takes a
step's output from `Checker.select` of the step's evidence (for a direct
call, for a searched step, and over every fact for a writing step), and
checks the step's derivation once where its
checker's `select` checks nothing:

```
let tree := match effect with
  | .slicedRead _ _ _ e _ => some e
  | _ => effect.proof?
if let some p := (if selectChecks then none else tree) then
  if !checkTreeUsing G images p codes sums then
    if requiresTree G images kE codes sums p then preconditioned := some p
    else refuse
```

`passTree` is that `tree`, and `passTreeOk G images k codes sums e` that
condition at knowledge $`k`$. `passSteps` is the base checker whose `run` is
`Checker.steps`' `select` (`checkStepResult … (tree := false)`) where
`passTreeOk` holds; `ordinaryOver b` is `Checker.ordinary`'s layers over a base
$`b`$ (`Checker.ordinary = ordinaryOver (Checker.steps …)`, by definition);
`passOrdinary = ordinaryOver passSteps`. Proved:

- `requiresTree` roots at a call: the claimed term of its tree is an
  `invoke` or a `construct` (`requiresApp_term`, `requiresTree_term`); no kind
  but `ordinary` accepts such a term at `select` (`select_call_none`); the
  pass's tree is claimed at the step's term (`select_claim_term`);
- where `checkTreeUsing` accepts the tree, the base's `select` has `run`'s
  value for every kind but `typedRead` (`select_value_eq`);
- (`passSteps_value`) the base's `select` with `passTreeOk` gives one of:
  `checkStepUsing … = some out`; an `ordinary` step whose tree only
  `requiresTree` accepts, $`\mathit{out}=\mathrm{ordinaryOutput}\ k`$; or
  `typedRead`'s optional-field branch with its tree accepted with the codes.
  Each is sound (`passSteps_sound`): the first by `checkStep_sound`, the
  second by `requiresTree_sound`'s typing with the output's facts holding of
  every heap, the third by `optionalRead_sound` with the codes;
- (`ordinary_select_eq`) $`\mathrm{passTreeOk}\ k\ e \Rightarrow
  \mathrm{ordinary.select}\ j\ k\ e = \mathrm{passOrdinary.run}\ j\ k\ e`$:
  every layer reads its base at the same step; so the pass's selected output
  is `passOrdinary`'s `run` (`select_run`) and sound (`ordinary_select_sound`),
  and every theorem stated for a checker's `run` (`judgment_with_output`,
  `write_judgment`, `top_judgment`, `writing_frame`'s premise,
  `preserving_step_frame`) holds of it at `passOrdinary`;
- a qualified body's `select` is its `run` (`withSubtyping_select`);
- a tree `checkTreeUsing` accepts passes the check at every knowledge
  (`passTreeOk_of_tree`).

The pass's checker (`SinglePass.PassChecker`) is
`ordinary` (`Checker.ordinary`, whose `select` takes a derivation as given,
the pass checking its tree) or `qualified` (`Checker.withSubtyping`: the
descriptor-aware steps under the call layers of `Checker.ordinary`, so a call
states the same normal effect in both; its `select` is its `run`). The pass's tree check at the step's facts
$`k_E`$ is `passTreeCheck`: refused, or accepted with the
tree only `requiresTree` accepted (`preconditioned`); before a writing step's
`select` over every fact $`k_E'`$ that tree is checked again at $`k_E'`$
(`passWholeCheck`). `passRunChecker` is `passOrdinary` for
the ordinary checker and the qualified body's checker itself. Proved:

- `passTreeCheck` accepting gives `passTreeOk` at $`k_E`$
  (`passTreeCheck_ok`), and with `passWholeCheck` at $`k_E'`$
  (`passWholeCheck_ok`), for the ordinary checker;
- (`pass_select_run`) where the checker's `select` checks nothing,
  `passTreeOk` at $`k`$, $`\mathrm{select}\ j\ k\ e=\mathit{out}\Rightarrow
  \mathrm{passRunChecker.run}\ j\ k\ e=\mathit{out}`$; so the output the pass
  applies over the step's facts (for a direct call and for a searched step,
  both `select` of the step's evidence) is its checker's `run`
  (`pass_select_narrow`), and the output over every fact too
  (`pass_select_whole`); it is sound (`pass_select_sound`).

**Where `run` and the pass differ**: `typedRead`'s optional-field branch.
`run` checks its tree with no codes (`fun _ => false`), the pass with the
codes, so `run` rejects a tree whose check consults a code entry. The output
is sound with the codes (`passSteps_sound`); `run` and the pass differ,
safety does not.

### The writing steps

Module `lean/Verification/Programs/TolerantFramesWrites.lean`. A step the pass
does not frame reads every fact and the store keeps what its rule's
output states. Proved:

- a length lower bound over names survives every action of
  $`\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{grow}\}`$
  and of $`\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{keep}\}`$
  by the tolerant frame at $`\{x.\mathsf{spine}:\mathsf{grow}\}`$
  (`named_lowerBound_grow`, `named_lowerBound_field`, module
  `lean/Verification/FramingLogic/TolerantFrames/Bridges/Grow.lean`); a step's exits carry
  the named facts that hold after every action of each exit's effect
  (`writing_frame`);
- a run only grows the heap: a normal-only judgment holds on both exits with
  each exit's heap at least as long (`safePost_grow`);
- the judgments, in the form `NodesChecked` takes, each with `run`'s output
  $`\mathit{out}`$ on the normal exit (`judgment_with_output`): a write the
  pass's footprint check admits within $`c`$ (`write_judgment`, from
  `writeWithin`), a typed field write within
  $`\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{keep}\}`$
  (`field_write_judgment`), an element write within
  $`\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{grow}\}`$
  (`element_write_judgment`), a step the pass frames, an allocation among them,
  normal exit within $`\{\mathsf{values}:\mathsf{keep},\ \mathsf{spines}:\mathsf{keep}\}`$
  and throw within $`\top`$ (`preserving_judgment`), and an ordinary call or
  expression within $`\top`$ on both exits (`top_judgment`);
- both exits (`writing_frame`): from such a judgment, a normal return is an
  action of $`c_n`$ with $`n'+k=n`$, the type, the post and the named facts
  $`c_n`$ keeps at $`\eta[r\mapsto v]`$; a throw an action of $`c_e`$ with the
  raised value closed and of the family and the named facts $`c_e`$ keeps.

`written` and `boundedWrite` acceptance does not imply `writeWithin` or
`fieldWriteWithin`; the effect a writing step has is what the pass's footprint
check gives ([the footprint check](#the-footprint-check-at-a-node)).

Under
$`\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{grow}\}`$ and
$`\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{keep}\}`$ neither
element fact is kept by its effect alone: a `grow` change admits a fresh spine
entry, a `values: any` change any element value (observed in the definitions
of `Change.Holds`; no counter-model is formalized). The element writes and
field writes keep them through their rules' outputs (`IndexWrites.writeAtoms`,
`HeapExpressionRules.fieldEvery`), which read the written location and value.

### The footprint check at a node

Module `lean/Verification/Programs/TolerantFramesFootprint.lean`. Where the
invocation states a bound $`\Phi`$ (`SinglePass.footprintCheck`), the pass
evaluates at a node with sequent $`j`$, step knowledge $`k_S`$ (`stepK`), step
derivation $`d`$ (`stepDeriv`) and fresh receiver slots $`F`$:
`passWrites` (`writes`, 1431–1432: `writeWithin` or `initWriteWithin` at
$`\Phi`$), `passDerivChecked` (`derivChecked`: $`d`$ claimed at the
node's term and context, its tree accepted by `checkTreeUsing` or by `requiresTree` at
$`k_S`$), `passWithin` (`within`, 1433–1435: an inspection, `passWrites`,
`selectedWithinAt Φ F d` with `passDerivChecked`, or a type no value has) and
`passThrows` (`throws`, its first disjunct, which bounds no throw, left
out; a call by its signature's exceptional exit, `selectedThrowsWithinAt Φ F d`
with `passDerivChecked`). Proved, for $`\mathrm{FreshOk}\ F\ b\ \rho`$:

- `pass_within_normal`: `passWithin` ⟹ the normal exit is within $`\Phi`$ on
  the locations below $`b`$ from the node's entry heap:
  $`\Phi.\mathrm{HoldsOn}\ (\cdot < b)\ h\ h'`$; `pass_within_throw`:
  `passThrows` ⟹ the throw is too;
- relative to the invocation's entry $`h_0`$ with $`b=|h_0|`$:
  $`\Phi.\mathrm{Holds}\ h_0\ h \wedge \Phi.\mathrm{HoldsOn}\ (\cdot<|h_0|)\ h\ h'
  \Rightarrow \Phi.\mathrm{Holds}\ h_0\ h'`$ (`pass_within_entry`, from
  `Closed.Holds.trans_on`), the composition `bound_step` and
  `action_compose_at` carry along the invocation;
- `pass_write_judgment`: `passWrites` ⟹ the step's judgment within $`\Phi`$ on
  the whole heap, both exits, with its rule's output: `write_judgment`'s
  `writeWithin` premise discharged at $`c=\Phi`$, the initialisation write
  included.

**The derivation's context.** `passDerivChecked`, as `footprintCheck`'s
`derivChecked`, compares the claim of $`d`$ with the node's term and context;
the selected signature's soundness (`selected_sound`, `requiresTree_sound`)
is stated at the claim's context, so it holds at the node's.

What the check does not give:

1. **The effect is the invocation's bound, not the step's.** The check
   establishes $`\Phi`$ (below $`b`$), so the per-step effect a writing step's
   judgment has is $`\Phi`$; a fact $`\Phi`$ does not tolerate is kept across
   a writing step only through the rule's output over every fact. A per-step
   effect tighter than the bound (a field write's
   $`\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{keep}\}`$, an
   element write's $`\{\mathsf{values}:\mathsf{any},\ \mathsf{spines}:\mathsf{grow}\}`$)
   would need the pass to evaluate `fieldWriteWithin` or `writeWithin` at that
   effect for the step, beside the bound check.
2. Where no bound is stated (`bound = none`) the pass checks no footprint; a
   writing step's judgment is then `top_judgment`'s.
3. `FreshOk F b ρ`, the receiver slots the pass records fresh (`entry.fresh`)
   holding spines allocated at or after the invocation's entry, is a premise
   of these lemmas; `footprintCheck_sound` discharges it ([the step](#the-step)).

**The facts a writing step is not handed.** A step that may write
materializes every fact (`materialize … true`), and a
fact naming a name no slot holds fails to rename and is not among `pairs`.
Before the step's delta the pass removes each such fact that reads the heap
and keeps the heap-free ones (`Spine.dropHeap`, the handler's filter): a
writing step's effect does not tolerate a heap fact it is not handed (a cell
fact over a name fails after an action of $`\top`$, proved:
`slotless_not_framed`, module
`lean/Verification/FramingLogic/TolerantFrames/NamedCounterexample.lean`).

## Allocated cells and separation

Module `lean/Verification/Semantics/Framing/AdmissibleCells.lean`. A root's
allocated cells, $`\mathrm{cells}(x)`$ read at the heap, is
`HeapKnowledge.ElementsBelow` of the spine $`x`$'s spine location holds:
every listed cell below the heap's length (`RootCells`). It holds at every
state (`rootCells_holds`): a well-formed heap's spines have valid references,
so every cell they list is an element cell of the world, a location of the
heap (`HeapOk.spine_cells`). So $`\mathrm{cells}(x)`$ is invariant
(`rootCells_invariant`) and holds after every action of every footprint
(`rootCells_box`), with no premise.

Separation, proved:

- allocation: a spine whose location and cells are at or past a
  well-formed heap's end is apart from a spine of that heap a later heap
  keeps, whose cells lie below its end because it is well-formed
  (`alloc_apart`; with both bounds stated, `apart_of_mark`);
  freshness against the entry mark (`FreshAt`) is the location half;

The third atom, (Apart, one-sided), proved (`apart_grow_keep`), with
$`\Phi_x=\{\mathsf{values}:\mathsf{any},\ x.\mathsf{spine}:\mathsf{grow}\}`$
(`growOne`), $`y`$ an array object and the roots' references valid:

```math
\mathrm{apart}(x,y)\;\vdash\;\Box_{\Phi_x}\,\mathrm{apart}(x,y)
```

It is the tolerant frame at the note's support
$`\{x[\ast]:\mathsf{grow},\ y[\ast]:\mathsf{keep}\}`$
(`IndexWrites.apartGrow_supports`, the acceptance path's lemma), which
$`\Phi_x`$ respects under the query of the knowledge
$`\mathrm{apart}(x,y)`$: the values are apart from both spines by class, and
$`y`$'s spine from $`x`$'s by the fact. The support's condition, $`y`$'s
region in the heap, holds in every well-formed heap. Both spines growing is
not covered: their new cells may coincide.

## The pass's named state

Module `lean/Verification/Programs/TolerantFramesState.lean`. The pass's state
at a point (`SinglePass.State`) is its slots'
names $`N`$, a store $`S`$ of facts over names (`Store`) and the
names $`F`$ holding spines the invocation allocated; the walk keeps the
implications $`I`$ over names beside it. The store's facts
are its live set's and those its index by name lists
($`\mathrm{all}(S)`$, `storeAll`).

**Meaning** (`StateHolds G st I start ε`), at the invocation's entry state
$`\varepsilon`$ (`HeapKnowledge.EntryState`: the environment and heap the
invocation started in, the same at every state of one run), the slot
environment $`\rho`$, the invocation's mark $`m`$ and the state $`s`$:

```math
\exists \eta.\;
(\forall i\,x.\ N[i]=x \Rightarrow \rho\,i=\eta\,x) \;\wedge\;
\mathrm{Named}_\varepsilon\ \mathrm{all}(S)\ \eta \;\wedge\;
\mathrm{ImpliesOk}\ I\ \eta \;\wedge\;
(\forall x\in F.\ \mathrm{FreshAt}\ m\ (\eta\,x)) \;\wedge\;
(\forall q\,x.\ \mathit{start}[q]=x \Rightarrow \eta\,x=\varepsilon.\mathrm{env}\ q)
```

Each fact is read relative to $`\varepsilon`$
([two-state postconditions](drafts/two-state-postconditions.md)): an entry
term $`\mathrm{old}(t)`$ denotes $`t`$ at $`\varepsilon`$.

$`\mathrm{ImpliesOk}`$ is `PromiseCalls.ImpliesOk` at the names: where the
test's name holds `true`, the target's value has the type. The valuation is
existential per state: a loop head's names denote new values on each visit,
and a name no slot holds denotes some value.

**Well-formedness** (`StateWF st next`, with $`\mathit{next}`$ the pass's next
fresh name), separate from the meaning:

| Conjunct | States | Kept by |
| --- | --- | --- |
| `store` | the store's well-formedness `StoreWF`: live facts canonical (`Atom.canon`); each fact the index lists under a name live, mentioning that name, listed there once | every insertion and removal (proved: `addRaw_wf`, `remove_wf`, `addBound_wf`, `add_wf`) |
| `below` | every name of the slots, the facts and $`F`$ is below $`\mathit{next}`$, so a result name is fresh (proved: `StateWF.fresh_result`) | each store operation (proved: the store operations' table below) |
| `freshHeld` | every fresh name is held by a slot | edges (an edge filters the names it drops); a merge keeps a predecessor's name beside its fresh renames, held or not; freshness reads no heap, so the meaning does not need it |

Soundness reads `below` (through `fresh_result`) and `store` (through
`removedLeave`).

**The store's laws**, proved from the lemmas of `Std.HashSet` and
`Std.HashMap` (the store's live facts and its index by name, `SinglePass.lean`
88–92): an insertion adds only its key or its list (`keys_insert`,
`vals_insert`), an erasure adds nothing (`keys_erase`), a list found under a
name is among the index's lists (`findD_vals`, `mem_valsOf`).

Proved, per fact and per store operation:

- `atomHolds_canon`: $`a.\mathrm{canon}`$ holds iff $`a`$ does;
  `atomHolds_rename`: a fact renamed by $`f`$ holds at $`\rho`$ where
  $`f\,x=i \Rightarrow \rho\,i=\eta\,x`$;
- adding a holding fact and removing any fact keep every
  fact of the store holding (`insert_ok`, `addRaw_ok`, `remove_ok`), a
  false constant holding nowhere (`contradiction_false`), a stronger bound
  replacing weaker ones (`addBound_ok`), a fact added in the store's form
  of its terms, over the names the store's read links give its paths
  (`lowerAtom_holds`, from `lowerTerm_eq` and `value_of_cell`), a length
  fact with the linear facts it means (`add_ok`, from
  `HeapKnowledge.atomLinear_holds`);
- `Atom.bot` holds nowhere (`atomHolds_bot`), so an impossible store holds
  at no valuation (`storeOk_impossible`), nor a state over it
  (`stateHolds_impossible`).

### The unit's entry

Module `lean/Verification/Programs/TolerantFramesEntry.lean`. The pass checks
the unit's entry before its walk (`SinglePass.entryRefusal`), and the start's
state is the head entry (`SinglePass.headEntry`) of its given invariant
(`startGiven`: the written assertion with the request's entry index facts
and separation, then the supplied facts, as `SinglePass.run` builds it) over
the start's names $`0,\dots,|\mathit{inputs}|-1`$. Proved:

- `entryRefusal_ok`: an accepted check gives the start's claim at the
  inputs, no given implication, the promised input at each slot named after
  it, each input's entry value at its own slot, and `entryKnows` of the
  written and supplied facts;
- `startGiven_holds`: from `EnvOk` at the inputs, the entry separation and
  the entry index facts, the given invariant holds at $`\rho`$
  (`entryKnows_sound`, `union_holds`);
- `headEntry_start_names`: each start slot is named by itself;
  `headStore_ok`: the head's store holds and is well-formed;
- (`entry_stateHolds`) $`\mathrm{entryRefusal}=\mathrm{none}\wedge
  \mathrm{EnvOk}\ \mathit{inputs}\ \rho \wedge \rho\models S_{\mathrm{entry}}
  \wedge \rho,h\models I_{\mathrm{entry}} \Rightarrow
  \mathrm{StateHolds}\ \mathit{st}_0\ \mathit{imp}_0\ [0,\dots]\ \rho`$ at $`\rho`$:
  the start's state holds, each start name holding its entry value, its store
  well-formed.

The start's names are $`0,\dots,w-1`$ in `run` (its `fresh` is 0 when they
are drawn), and the request's inputs are the start's context by the check.

### Materialization

Module `lean/Verification/Programs/TolerantFramesMaterialize.lean`.

`materialize` is `materializeFrom` at its selected facts (`materialize_eq`,
by definition): every live fact with `whole` (`selectedAtoms_whole`), else the
facts its worklist collects. Proved:

- the slot table maps each name to a slot holding it (`slotTable_get`); so
  each renamed fact holds at $`\rho`$ (`table_named`);
- the alias links between slots holding one name hold (`aliasLinksOf_holds`);
- the facts derived for names no slot holds, restated through read links and
  eliminated, hold at $`\eta`$ (`derivedOf_holds`, from `restateReads_holds`,
  `restateSpines_holds`, `eliminateIndices_holds`);
- `ofAtoms` of holding facts at slots holds, its separation read at depth
  $`d`$ (`ofAtoms_holds`); a knowledge's facts hold as `atomsOf` lists them
  (`atomsOf_holds`);
- (`materializeFrom_holds`) where every selected fact holds at $`\eta`$ and
  each slot holds its name's value, the knowledge holds at $`\rho`$; each pair
  is a selected fact and its image under the table (`materializeFrom_pairs`).

From the state's meaning: the whole materialization holds
(`stateHolds_materialize_whole`); the selective one holds
(`stateHolds_materialize`), its facts drawn from the index by name; and the step's knowledge
$`k_E`$ and $`k_E'`$ (`kE` of `SinglePass.run`, over the step's facts and over every fact), each `expandLinks` at the
node's context, hold together where the environment meets that context
(`stateHolds_stepKnowledge`).

The selective worklist (`SinglePass.selectFrom`, `SinglePass.lean`
330–347) is rounds (`selectRound`) structural on a fuel of the store's size;
every fact it returns is listed by `Store.about` of some name (proved:
`selectRound_about`, `selectFrom_about`, `selectedFromIndex`).

### A step's delta

Module `lean/Verification/Programs/TolerantFramesDelta.lean`. `applyDelta`
is two loops (`applyDelta_eq`, by
definition): `deltaRemove` removes each handed fact whose image over the
pushed slots the output lost, and `deltaAdd` adds each output fact not among
the images, renamed by `back`, each in the store's form of its terms
(`Store.add`). The pass's `back` is `passBack`: slot 0 the result's name, a slot the table's
inverse gives its name, else the slot's name. Proved:

- `deltaRemove_sub`: the removal loop keeps only facts the store held;
  `deltaAdd_ok`: the facts added hold where the output holds at the pushed
  slots $`\rho'`$ and $`\mathit{back}\ i = x \Rightarrow \eta'\,x=\rho'\,i`$
  (`add_ok`);
- (`applyDelta_ok`) where the facts the removal loop keeps hold at
  $`\eta'`$, every fact of the resulting store holds; (`applyDelta_preserving`)
  so where every fact of the store holds after the step;
- `passBack_ok`: the pass's renaming meets that condition at
  $`\rho'=\mathrm{push}\ v\ \rho`$ where $`\eta'`$ names the result $`v`$ and
  agrees with $`\eta`$ on the slots' names (`inverse_get`: the inverse sends a
  slot to a name the table sends to it).

The state after a step, proved:

- (`stateHolds_after`) from the state's valuation $`\eta`$ before the step
  and a valuation $`\eta'`$ agreeing with it on every name of the slots, the
  fresh names, the start names and the implications and naming the result,
  with the facts the removal loop keeps holding at $`\eta'`$ after an
  admissible transition and the output at the pushed slots, the pushed state
  holds at $`\mathrm{push}\ v\ \rho`$ (implications carried by
  admissibility of every type's meaning, `impliesOk_admissible`);
- a preserving step with a fresh result name:
  $`\eta'=\eta[r\mapsto v]`$ with $`r`$ new (`ResultFresh`), from the frame's
  $`\mathrm{Named}\ \mathrm{all}(S)\ \eta[r\mapsto v]`$, which
  `named_keep_box` gives with `StateWF.fresh_result`
  (`stateHolds_fresh_result`);
- a read of a slot keeping its name: $`\eta'=\eta`$, the result
  slot $`i`$'s value (`stateHolds_reused_name`);
- a read of a field $`f`$ of slot $`j`$ at the name $`y`$ of a read link
  $`o.f\mapsto y`$ of the store, $`o`$ slot $`j`$'s name: $`\eta'=\eta`$,
  the result $`\eta(y)`$, since the link holds at $`\eta`$ in the heap the
  read starts from, a read is one step and evaluation is deterministic
  (`link_read_value`, `Step_det`);
- a copy: no step, the store unchanged, slot 0 named as
  slot $`i`$ (`stateHolds_copy`).

The writing case, proved (`applyDelta_writing`, module
`lean/Verification/Programs/TolerantFramesStore.lean`): for a well-formed
store, where every stored fact either holds after the step or is handed to
the rule (a pair $`(x,b)`$ with $`x`$ renamed to $`b`$ by a table whose slots
hold their names' values), every fact of the resulting store holds: a kept
handed fact's image is in the output, which holds at the pushed slots, and
reads back through the shift (`rename_succ_total`) and the table
(`atomHolds_rename_rev`) to the fact at $`\eta'`$. A handed fact whose image
the output lost leaves the store (`removedLeave`): `Store.remove` erases a
canonical fact from the live set and from each of its names' lists, which
hold it once, and no other list holds it (`remove_absent`), and the loop keeps
the store well-formed (`deltaRemove_wf`). The facts that hold after a writing
step are those its effect keeps (`writing_frame`). The
pass removes before the delta the heap facts it does not hand the step
(`Store.dropHeap` of the handed set, [the facts a writing step is not
handed](#the-footprint-check-at-a-node)): after it every fact is handed or
reads no heap and the store stays well-formed (`dropHeap_cover`), so where
the heap-free facts hold after the step, the output holds at the pushed
slots and `back` names each slot's value, every fact of the resulting store
holds (`applyDelta_dropHeap`).

### A merge's equalities

Module `lean/Verification/Programs/TolerantFramesMerge.lean`. At a merge
(`SinglePass.mergeState`) a predecessor renaming its name $`x`$ to fresh
names $`\varphi_1,\dots`$ states each $`\varphi`$ equal to $`x`$ where a slot
keeps $`x`$, and consecutive fresh names equal (`mergeEqual`, the merge's
`equal`; `mergeEqAtoms`, its `eqAtoms`): by an alias link, and by
$`\varphi-x\le 0`$, $`x-\varphi\le 0`$ where the predecessor's unconditional
facts make $`x`$ an integer (`Store.integral`). Proved:

- `index_safeInt`: the bits `indexOfBits` reads as $`i`$ are a safe integer
  $`i`$ ($`\pm 0`$, or `bitsOfNat i` by the uniqueness of a normal double's
  scaled value, `lex_scaled`);
- `integral_int`: where every fact of a store holds at $`\eta`$, a name
  `Store.integral` accepts holds a safe integer at $`\eta`$ (an `int`,
  `index`, length, bound or linear fact over its value);
- (`mergeEqual_holds`) where every fact of the predecessor's store holds at
  $`\eta`$, and $`\eta'`$ holds at each fresh name of $`x`$ the value $`\eta`$
  holds at $`x`$ and agrees with $`\eta`$ at every renamed name, every equality
  the merge states for that predecessor holds at $`\eta'`$.

`mergeEqual` is the merge's local `equal` with its `eqAtoms` unfolded (equal
by unfolding the `let`s); the merge theorem reads it there.

## What the model requires beyond the note

- **Admissibility needs no frame assumption.** Reflexivity, transitivity,
  heap growth and single-valued locations follow from the indexed model at
  positive budget (proved, above); an object's keys and their locations are
  part of the object value, which no transition changes.
- **The class of a location's contents is fixed by its role.** Every
  location holds contents of its role's category at every well-formed state
  ([kinded states](#kinded-states)); an effect stated by class, such as
  $`\{\mathsf{values}:\mathsf{any}\}`$, is still checked where typing gives
  the class of what is written over (`ExpressionEffects.fieldWriteStep_sound`,
  `fieldWriteFrame_closed`).
- **Antitonicity is relative to the start state.** Inclusion of
  footprints whose regions are read through class evidence holds where that
  evidence holds (`action_le`); law (c) for those footprints is
  $`K\wedge\Box_\Psi F\vdash\Box_\Phi F`$.
- **Rigidity is a property of the effect and of the state.** Closed
  footprints are rigid at every state; a spine region at a path composes
  only where the path resolves to the same spine in both heaps
  (`ArgumentSpineRegionsWithin.trans`'s premise), and element regions at
  $`\mathsf{any}`$ are not rigid (proved).
- **Allocated cells are a consequence of well-formedness.** A spine a
  well-formed heap holds lists only element cells of the heap
  (`HeapOk.spine_cells`), so the support of $`\mathrm{apart}(x,y)`$ needs no
  further premise ([allocated cells](#allocated-cells-and-separation)).
- **A typed array's length is part of the value.** Its descriptor holds it,
  so (View) holds after every admissible transition (`view_box`).
- **An action from a run needs the effect judgment.** Safety alone gives an
  admissible endpoint; the footprint comes from a postcondition relative
  to the run's first heap, on each exit (`action_normal`, `action_throw`).
  A graph run's footprint is the node judgments composed from the
  invocation entry and stated as the graph's exit posts (`invocation_action`).

## The step

Modules `lean/Verification/Programs/TolerantFramesStepLink.lean`,
`TolerantFramesStepLinkSound.lean` and `TolerantFramesStepLinkReturns.lean`.

**A step's conditions** (proved: `checkedStep_ok`, by unfolding the pass's
function). An accepted step of node $`l`$ from the entry state
$`\mathit{st}_0`$ with result $`r`$ is

- a copy (`copiedOf`): the term is a slot $`i`$ whose context type is the
  claim's, $`r=\mathit{st}_0.\mathrm{names}[i]`$, the store and the answers
  unchanged; or
- a step (`StepAccepted`) at evidence $`e`$, the selection, the tree check
  and the checker's normal effect reading the summaries $`\mathit{sums}`$ of
  the answers after the search: the output
  $`\mathit{out}=\mathrm{select}\ j\ k_E\ e\ \mathit{sums}`$ at the step's
  facts $`k_E`$ (`kOf`); the tree check
  $`\mathrm{passTreeCheck}\ k_E\ \mathit{sums}\ e=\mathrm{some}\ \mathit{pre}`$;
  the result $`(r,\mathit{fresh}')=\mathrm{resultOf}`$; where
  $`\mathrm{normal}\ j\ k_E\ e\ \mathit{sums}=\emptyset`$, the store
  $`\mathrm{applyDelta}\ \mathit{st}_0.\mathrm{store}\ \mathit{pairs}\ \mathit{out}`$;
  otherwise `passWholeCheck` at every fact $`k_W`$, the output
  $`\mathit{out}'=\mathrm{select}\ j\ k_W\ e\ \mathit{sums}`$ and the store
  $`\mathrm{applyDelta}\ (\mathit{st}_0.\mathrm{store}.\mathrm{dropHeap}\ (\mathrm{handedSet}\ \mathit{pairs}_W))\ \mathit{pairs}_W\ \mathit{out}'`$.

`StepChecked` is these conditions at some evidence and some answers whose
summaries are checked where the entry's are: the searches
(`directCall`, `expressionEffectUsing`) are oracles, and the evidence they
return is what `select` and the tree check read. Proved:
`stepChecked_of_step`, an accepted `checkedStep` is `StepChecked` under
`DirectKeepsSummaries` and `SearchKeepsSummaries` (each search keeps the
answers' summary table checked).

**The step theorem** (proved: `stepChecked_parts`, `stepChecked_sound`;
`checkedStep_parts`, `checkedStep_sound` are them at `stepChecked_of_step`).
Premises: `StepChecked`;
$`\mathrm{StateHolds}\ \mathit{st}_0\ I\ \mathit{start}\ E`$ at $`\rho,m,s`$;
`StoreWF` of the entry's store; every name of the entry state, its start
names and its implications below the fresh counter (`NamesBelow`); the
entry's names no wider than the context; `EnvOk` of the context at
$`\rho`$; `CodesSound`; the entry's summaries checked. Conclusion: the
final summaries checked; `st.stepK` holds at $`\rho`$; $`r`$ below the
counter with the counter kept, or the counter with the counter advanced; and for
closed effects $`c_n,c_e`$ (`StepParts`, `StepExits`):

- the local judgment of the node's term with normal post
  $`c_n\wedge\mathit{st}.\mathrm{stepOut}`$ at $`\mathrm{push}\ v\ \rho`$ and
  exceptional post $`c_e`$;
- a run with budget left to a value $`v`$: an action of $`c_n`$, $`v`$ of
  the claim's type, `st.stepOut` at $`\mathrm{push}\ v\ \rho`$, and
  $`\mathrm{StateHolds}\ \langle r::\mathit{st}_0.\mathrm{names},\ \mathit{st}.\mathrm{store},\ \mathit{st}_0.\mathrm{fresh}\rangle`$
  at $`\mathrm{push}\ v\ \rho`$;
- a raise of $`x`$: an action of $`c_e`$, $`x`$ closed and of the exception
  family, and $`\mathrm{StateHolds}\ \langle\mathit{st}_0.\mathrm{names},\ \mathit{st}_0.\mathrm{store}.\mathrm{dropHeap}\ \bot,\ \mathit{st}_0.\mathrm{fresh}\rangle`$
  at $`\rho`$, the store a handler edge starts from.

The effects are $`c_n=\{\mathsf{values}:\mathsf{keep},\ \mathsf{spines}:\mathsf{keep}\}`$,
$`c_e=\top`$ at a preserving step, $`c_n=c_e=\top`$ at a writing step, and
$`c_n=c_e=\{\mathsf{values}:\mathsf{keep},\ \mathsf{spines}:\mathsf{keep}\}`$
at a copy. The footprint check gives a writing step's bound.

**Returns, footprints and reads at a step** (proved):

- `plain_return`, `returnCheck_plain`: the plain goal's check gives a
  returned value of the claim's type the goal's type;
- `pass_return_ensures`, `returnCheck_ensures`, `passTracked_names`: where
  `returnCheck` refuses nothing, the state after the step gives `ensures`
  at the result and the invocation's entry values;
- `footprintCheck_sound`, `footprint_exits`, `pass_footprint_exits`: where
  `footprintCheck` accepts the node, the receiver slots it records fresh
  hold spines allocated at or past the mark (`FreshOk`, `freshOk_recv`),
  and each run with budget left keeps the normal bound $`\Phi`$ from the
  invocation's entry heap to the heap of its normal exit and of a throw a
  live handler catches, and the exceptional bound $`\Psi`$, where it is not
  $`\top`$, to the heap of a throw none catches: the node checks
  $`\Phi \sqsubseteq \Psi`$ and the throw within $`\Psi`$, since the
  escaping throw completes a run whose prefix is within $`\Phi`$
  (`throw_exits`);
- `typedRead_optional_sound`: at a read of a field the slot's type states
  optional, the output `readFrame k i fld true` holds after the read;
- `namesBelow_step`, `width_step`: the state after the step is below the
  next counter, given its store's facts are, and no wider than the pushed
  context.

## The edge

Modules `lean/Verification/Programs/TolerantFramesEdge.lean`,
`TolerantFramesNodeEdges.lean`, `TolerantFramesNodeWalk.lean`,
`TolerantFramesNodeAsserted.lean` and `TolerantFramesComposeEdges.lean`.
An edge renames slots, never names, so every operation of an edge keeps the
facts holding at the exit's valuation $`\eta`$. Proved:

- `drop_ok`: `Store.drop` of any names keeps every fact holding, a dropped
  name's value fact restated as its cell's through a read link included
  (`cellsOfDropped_ok`, from `cell_of_value`);
- `edgeStore_observed`, `edgeStore_promote`, `edgeBack_ok`: the
  observation's facts at slot 0 and a branch's promoted truthiness, added by
  the delta, keep the state holding;
- `edgeTransfer_ok`: where each target slot is named by the name of the
  source slot the mapping reads (`MapNamesSound`), the target's state
  (mapped names, dropped store, kept fresh names, implications naming no
  dropped name) holds at $`\mathrm{mapEnv}\ \theta\ \rho_x`$, whatever
  names the edge drops: the names the mapping drops and those its target
  does not read (`deadNames`) alike;
- `edge_normal_sound`, `edge_handler_sound`: from the step's normal exit and
  the observation of its value, or from its throw state, the state
  `edgeTransfer` builds from `edgeStoreOf` holds at the target's
  environment; `freshImpl_ok`: where the step's yields hold of its value
  (`YieldsOk`), the implications a pushed edge states of its result hold;
- `exitDelivers_of_edge`, `handlerDelivers_of_edge`: an edge into a node
  other than a loop head delivers that state with its implications, where
  the walk records it among the target's incoming states;
  `exitDelivers_head`: an edge into a loop head establishes
  `HeadEstablishes` (`headEstablishes_of_edge`): the given facts by the head
  query (`head_query_sound` over the edge's materialized store), the given
  implications by an implication the edge carries with a type within the
  given one, the given inputs and the promised input by the slot-name
  checks;
- `edgeEvidenceChecked_env`, `checkedEdge_env`: where `edgeEvidenceChecked`
  accepts the edge search's evidence, the edge's facts holding and its
  context typing the source environment, the target's context types the
  mapped environment (the `htc` premise of the exit lemmas);
- `assertion_query_sound`: the check on an edge into a node stating an
  assertion gives the assertion at the target's environment;
- `edgeStoreOf_wf`, `edgeTransfer_wf`, `edgeTransfer_width`,
  `edgeStoreOf_below`, `edgeTransfer_below`: the target's state
  well-formed, of the mapping's width and below the counter;
  `mapNames_length`: `mapNames` gives the target one name per mapped slot
  (the fold names the slots before the mapping's last run, the source's
  suffix from that run's first slot the rest, `orderedSuffix_down`).

`ofNode_flags`: an exit of `Exit.ofNode` observes only where it pushes and
promotes only where it does not, the premises `hpo` and `hpp` of the exit
lemmas.

## The store operations

Modules `lean/Verification/Programs/TolerantFramesStoreOps*.lean` and
`TolerantFramesMergeBelow.lean`. Each operation against the conjuncts of
`StateWF`: `StoreWF`, the slot and fresh names below the counter, the facts'
names below the counter (`FactsBelow`). Every cell is proved.

| Operation | `StoreWF` | names, fresh below | facts below |
| --- | --- | --- | --- |
| `Store.insert`, `addRaw`, `remove`, `addBound`, `add` | `insert_wf` (of a canonical fact), `addRaw_wf`, `remove_wf`, `addBound_wf`, `add_wf` | unchanged | `insert_below`, `addRaw_below`, `remove_below`, `addBound_below`, `add_below`, for a fact below |
| `applyDelta` | `applyDelta_wf` | slot 0 the result name | `applyDelta_below`, where `back` renames below the counter (`BackBelow`) |
| `Store.dropHeap` | `dropHeap_cover` | unchanged | `dropHeap_below` |
| `Store.drop` | `drop_wf` | unchanged | `drop_below` (the eliminations name their inputs' names: `eliminateIndices_named`) |
| `edgeStoreOf` | `edgeStoreOf_wf` | — | `edgeStoreOf_below` |
| `edgeTransfer` | `edgeTransfer_wf` | `edgeTransfer_below` | `edgeTransfer_below` |
| `mergeState` | `mergeState_wf` | `mergeState_wf` | `mergeState_below` |
| `headEntry` | `headStore_ok` | `headEntry_below` | `headEntry_below` |

`freshHeld` (every fresh name held by a slot) does not hold of a merge: a
predecessor's fresh name stays beside its fresh renames (`mergeFresh`) when
no slot of the merge holds it. No proof reads it.

## The merge

Modules `lean/Verification/Programs/TolerantFramesMergeMirror.lean` to
`TolerantFramesMergeChecked.lean`.

**The merge in parts.** `SinglePass.mergeState` is the composition of its
parts, by unfolding (proved: `mergeState_state`, `mergeState_implies`,
`mergeState_fresh`): the names and renamings (`mergeSlots`), the
restatements (`mergeVariants`), the common facts (`mergeCommon`), the
restated facts every predecessor states (`mergeMeet`), the names renamed
away forgotten (`mergeMet0`, `Store.drop`), the differences (`mergeDiffs`),
the weakest bounds (`mergeBounds`), the entailed bounds (`mergeEntailed`),
the guarded join (`mergeGuarded`, `mergeAddGuarded`), the fresh names
(`mergeFresh`) and the implications (`mergeImplies`).

**The path's valuation.** On the path through predecessor $`p`$, whose state
holds at $`\eta`$ and slot environment $`\rho`$, the merge's valuation is

```math
\eta'(y) = \begin{cases} \eta(y) & y < \mathit{fresh} \\ \rho(i) & \text{for a slot } i \text{ the merge names } y \\ \eta(y) & \text{otherwise} \end{cases}
```

(`mVal`). Proved: the first loop's invariant (`mergeSlots_inv`), one value
per merged name (`slots_same`), each slot its merged name's value
(`mergeVal_slots`), a fresh rename of $`x`$ the value of $`x`$
(`mergeVal_rename`).

**The merged store on the path** (proved): the common facts are live facts
of every predecessor (`mergeCommon_live`); $`p`$'s restatements hold
(`OnPath.variants_ok`), so the met store and each difference hold
(`OnPath.met0_ok`, `OnPath.diffs_ok`); a weakest bound holds
(`OnPath.bounds_ok`); an entailed bound holds where it passes the check
below (`OnPath.entailed_ok_checked`); the guarded facts hold
(`OnPath.guarded_ok` with `guardedHolds_of_path`: each fact the join keeps
passes `indicesCheckWith` against every predecessor's view, among them
$`p`$'s, through `guardReads_path`, `lowerRead_holds`, `lowerGuards_holds`,
`check_holds`, `OnPath.projection_holds`); the fresh names hold fresh
spines (`OnPath.fresh_ok`).

**The entailed bounds' check.** A term denotes what its kind reads of the
value its path reads from its slot (`termValue`); no term is defined at
every valuation (`termValue_value_undef`, `termValue_length_num`). The
merge adds an entailed bound only where every view passes
`SinglePass.entailDefinedCheck q a F`: $`q`$'s store holds $`a`$ as a live
fact, or every term of $`F`$ is one `termDefined` accepts over the facts the
entailment reads, `q.store.linearNear a.names`. Proved:
`checked_bound_holds`, `mergeEntailed_inv` (the merge's own check is the
premise the bound's holding reads).

**The facts near a merge's names.** `Store.linearNear` is the pass's
search on fuel `SinglePass.linearNearFuel s names limit fuel`, by
structural recursion on `fuel` (default `s.size + 1`): each round (`nearRound`) reads every frontier name's facts and
keeps an unconditional index fact not kept yet while fewer than `limit` are
listed (`nearStep`); the rounds run while the frontier is non-empty
(`nearLoop`). Proved: `linearNearFuel_sound`, every fact it lists is an
unconditional `index` fact of the store, at any fuel;
`linearNearFuelEq` (the pass's `linearNear` is `linearNearFuel` at fuel
`s.size + 1`, by its definition) and `linearNearSound_of_eq`, which gives
`LinearNearSound` from it.

**The joined implications.** The pass records each edge into a merge as
$`(\Gamma_e, \mathit{atSlots}, m)`$: the source's context, the implications
the edge carries restated at the source's slots (`atSlotsOf`), the edge's
mapping. The merge keeps a joined implication $`x`$
(`CertificateProducer.meetImplications`) only where every incoming edge
passes

```math
\mathrm{impliesCheck}\ G\ \Gamma_e\ \mathit{atSlots}\ m\ [x] = \mathit{true}
```

(`joinedChecked`). Proved: `atSlots_ok`; `meetImplications_ok_of_check`:
for a recorded edge whose context types the source environment $`\rho_s`$,
where the edge's implications hold, the kept implications hold at
$`\mathrm{mapEnv}\ m\ \rho_s`$; `mergeImplies_ok_of_check`: the merge's
implications then hold at its valuation.

**(Merge)**, proved (`mergeState_holdsAt_checked`, `mergeState_holds_checked`
its existential form): for predecessors `preds`, $`p`$ below their number,
the merge's first fresh name $`\mathit{fresh}`$,

```math
\begin{aligned}
&\forall q\in\mathit{preds}.\ |q.\mathit{names}| = |\mathit{context}| \wedge \mathrm{StoreWF}\ q.\mathit{store} \wedge \mathrm{StateBelow}\ q\ \mathit{fresh}
\ \wedge\ \forall x\in\mathit{start}.\ x<\mathit{fresh}
\\ &\wedge\ \mathrm{LinearNearFuelEq}
\ \wedge\ \mathrm{ImpliesOk}\ (\mathrm{joinedChecked}\ \mathit{edgesIn})\ \rho
\ \wedge\ \mathrm{StateHoldsAt}\ \mathit{preds}[p]\ \eta\ \rho
\\ &\Rightarrow\ \mathrm{StateHoldsAt}\ (\mathrm{mergeState}\ \dots).\mathit{state}\ (\mathrm{mergeState}\ \dots).\mathit{implies}\ \eta'\ \rho
\end{aligned}
```

**(Merge below)**, proved (`mergeState_below`, with `mergeState_wf`): a
non-empty list of predecessors of the context's width, well-formed and below
$`\mathit{fresh}`$, gives a merged state below its next fresh name.

## The head

Module `lean/Verification/Programs/TolerantFramesMergeHead.lean`. A loop head
enters with `SinglePass.headEntry g false`: slot $`i`$ named by the start
name a given input `(i, q)` names, else by the promised input's start name
where the slot is among its slots, else by $`\mathit{fresh}+i`$; the store
is the given facts $`g`$ renamed to those names; the next fresh name
$`\mathit{fresh}+\mathit{width}`$. Its valuation (`headVal`) gives a start
name `startNames[q]` the entry value $`\rho_0(q)`$ and $`\mathit{fresh}+i`$
the value of slot $`i`$.

**What an edge establishes at a head** (`HeadEstablishes`), at the head's
environment $`\rho'`$ and the state $`s`$: $`g`$ holds at $`\rho', s.h`$; the
given implications hold; for each given input $`(j,q)`$,
$`\rho'(j)=\rho_0(q)`$; for each promised-input slot $`j`$,
$`\rho'(j)=\rho_0(q)`$ for the start name $`q`$ the promised input is.
Proved:

- `headEntry_holds`: start names distinct and below $`\mathit{fresh}`$ ∧ the
  promised input a start name ∧ `HeadEstablishes` ⟹ the head's state with
  its implications holds at $`\rho'`$, its store well-formed;
- `headsEntered_of_recorded`: a walk recording each edge state into a head
  as the head's entry enters its heads (`HeadsEntered`).

**The start.** The pass enters the start with `headEntry g true` (each slot
named by its own start name) where no edge enters it, and with
`headEntry g false` as any head where one does; `g` is `startGiven`, the
written assertion with the entry index facts and separation and the
supplied facts. Proved: `entryRefusal_ok`, `startGiven_holds`,
`entry_stateHolds`; `start_passPreT` (no edge into the start) and
`start_entered_passPreT` (an edge into it, the counter at or past the
inputs' width): where `entryRefusal` accepts, the start's typed assertion
holds at every entry meeting the inputs, the separation and the index facts.

## The walk

Modules `lean/Verification/Programs/TolerantFramesMergeGraph.lean`,
`TolerantFramesNodeSound.lean`, `TolerantFramesNodeWalk.lean`,
`TolerantFramesWalkReassignNodes.lean` and
`TolerantFramesWalkReassignWalk.lean`.

**The node assertion.** A walk (`Walk`) records the visited labels, each
visited node's entry state and implications, and the states with
implications edges carry into each node. At label $`l`$,
$`\mathrm{passPreT}\ l = \mathrm{passPre}\ l\wedge\mathrm{EnvOk}\ (\mathit{ctx}\ l)`$:
$`l`$ visited, its entry state holding with the start names at the entry
values, its context typing the environment; $`\mathrm{edgePreT}\ t`$: an
edge state into $`t`$ holds and $`t`$'s context types the environment.
Proved: `passPre_adminClosed`, `passPreT_adminClosed` (the assertions
survive the administrative steps), `nodeObligations_mono`.

**The walk's construction** (`Traversed`): every node an edge state enters
is visited; a node with no given facts and one incoming state enters with
it; with several, with `mergeState` of them over its context, merge edges
and fresh counter, each incoming state of the context's width, well-formed
and below the counter, the start names below it. `MergesSound`:
`LinearNearFuelEq`, and at each merge the kept joined implications
(`joinedChecked`) wherever an edge state into it holds. Proved:

- (`entries_of_traversed`) `Traversed` ∧ `HeadsEntered` ∧ `MergesSound` ⟹
  `EntriesFromEdges`: a node's entry state holds wherever an edge state into
  it holds (a head by `HeadsEntered`, one incoming state as it is, several by
  `mergeState_holds_checked`);
- (`run_sound_of_walk_typed`) `Traversed` ∧ `StepEdgesSoundT` ∧
  `HeadsEntered` ∧ `MergesSound` ∧ `passPreT` at the start ⟹ `SafeGraph`
  from the start, by `graph_safe_at`. `StepEdgesSoundT`: from `passPreT` at
  every visited node, the node's local judgment and every exit an
  `edgePreT` of its target.

**A node of the walk.** `NodeRan` holds the pass's values and checks at a
visited node: the node and its claim, the label's context the claim's, the
entry state, `checkedStep`'s equation, the store well-formed, `NamesBelow`,
the width, the entry's summaries checked. `NodeChecked` is `NodeRan` with
`StepChecked` in place of the step's equation (`NodeRan.checked`, under
`DirectKeepsSummaries` and `SearchKeepsSummaries`). `NodeMeaning`, about a
node's values and the written assertions `stated`, is what they mean at a
graph: the entry state holding where `passPreT` does (`entered`), the
claim's type giving each continuation's shape (`shape`) and a return's
result type (`ret`), each normal exit and the handler delivering the
target's typed and written assertion (`exits`, `handler`, at `edgePreA`).
`NodeAccepted` is `NodeRan` with these fields at `edgePreT`. Proved:

- `nodeObligations_of_parts`: the step's parts and the meaning give the
  node's `NodeObligations`;
- `stepEdgesSound_of`: `NodeAccepted` at every visited label ∧ `CodesSound`
  ∧ `DirectKeepsSummaries` ∧ `SearchKeepsSummaries` ⟹ `StepEdgesSoundT`;
- `stepEdgesSound_of_checked`: `NodeChecked` with its `NodeMeaning` at every
  visited label ∧ `CodesSound` ⟹ `StepEdgesSoundA` (`StepEdgesSoundT` with
  the targets' `edgePreA`), with the exception family `excOf G` and no heap
  post.

**Every continuation.** `ShapeOk` asks a Boolean at a `branch` and a
`branchBind`, nothing at a `tagBind`; `NormalTarget` at `branchBind y n` is
the arm of the Boolean at the pushed environment, at `tagBind tg y n` the
arm of `tagHoldsIn h tg v`, as `Transition.yesBind`, `noBind` and `tagBind`
take them. `graph_step`, `normalTarget_of_exits` (each exit observing what
its arm tests: `ofNode_flags`, `tagHolds_of_heap`), `nodeObligations_mono`
and `nodeShape_of` (`run`'s shape check `SinglePass.passShapeCheck'`: a
Boolean type at a `branch`, `onlyBoolean` at a `branchBind`) are proved at
every continuation.

**What `Traversed` requires of the traversal**, stated for the driver's
walk: every cycle of reached nodes passes through a node `isHead` marks
(`HeadsCutCycles`), which `loopHeads` gives where it marks every target of a
retreating edge of a complete depth-first walk (every cycle of a graph
contains a retreating edge of any complete depth-first walk, a standard fact
of depth-first search, not proved here); and a node other than a head
processed after every edge into it from a reached node (the in-degree
order), so that a merge's incoming list is complete. Both are proved of the
driver ([the driver's record](#the-drivers-record-read-as-the-walk),
[the walk's premises](#the-walks-premises-from-the-driver)).

## The guarantee

Modules `lean/Verification/Programs/TolerantFramesGuaranteeRuns.lean`,
`TolerantFramesGuarantee.lean`, `TolerantFramesGuaranteeWalk.lean`,
`TolerantFramesNodeBound.lean`, `TolerantFramesNodeReturns.lean`,
`TolerantFramesNodeAsserts.lean`, `TolerantFramesNodeGoals.lean`,
`TolerantFramesNodeCallFresh.lean`, `TolerantFramesRegionalNode.lean` and
`TolerantFramesRegionalRuns.lean`.

**Run properties.** A property of the graph machine's states
(`StateKeeps X Q R`) is $`X`$ at a node entry, at each node's exits the
target's $`X`$ (`EvalKeeps`), $`Q`$ at `.done v` and $`R`$ at `.raised`. A
node keeps it (`NodesKeep P pre X Q R`) when from every state where its
assertion and $`X`$ hold every run of its term meets its exit's obligation;
it holds at every stronger assertion (`nodesKeep_anti`). Proved:
`keeps_step`, `keeps_postExc` (`NodesChecked` ∧ `AdminClosed` ∧
`NodesKeep` ⟹ $`\mathrm{SafePostExc}\ \Xi\ T\ Q\ R`$), `reached_pre`.

**The node assertion** every field reads:

```math
\mathrm{passPreU}\ l\ \rho\ m\ s \iff \mathrm{passPreT}\ l\ \rho\ m\ s \wedge \mathrm{AssertsAt}\ \mathit{stated}\ l\ \rho\ s \wedge \mathrm{StableNow}\ \mathit{fields}\ \rho_0\ h_0\ s.W
```

the typed assertion, the label's written assertion (`passPreA`), and the
regional bound's traversed fields of the entry values fixed in the current
world (none without a regional bound, `regionFields`). Proved:
`passPreU_adminClosed`; (`nodesChecked_of_walk`) `WalkSound` (`Traversed`,
`StepEdgesSoundA`, `HeadsEntered`, `MergesSound`) ⟹ `NodesChecked` at
`passPreU` (`nodesChecked_of_walkA`, and `nodesChecked_stable`: a property
every admissible transition keeps joins the obligations). The written
assertion reaches every entry by the edges, since the entry state does not
entail every written fact (a fact with a slot no name holds is not added,
`Store.addBound` skips a bound for one of the same normal form, a
separation fact carries no level bound): `assertsAt_of_edge`
(`assertion_query_sound`), `assertsAt_of_head`, `assertsAt_start`,
`exitDeliversA_of`.

**The fields.** `GraphGuarantee` is the unit level's record field by field
(`GraphGuarantee.toTarget`, `transitions_of_reachesIn`). `PassWalkSound`
holds `WalkSound` at every entry value and mark; the start's `passPreA` at
every entry meeting the inputs, the separation and the index facts
(`entered`); the traversed fields fixed at such an entry (`stable`); the
per-node hypotheses; each assertion of the request the written assertion at
its label (`labelled`). Proved: (`run_guarantee`) `PassWalkSound` at
`reassign G η` for every admitted $`\eta`$ ⟹ `GraphGuarantee`, each field
at `passPreU`:

| Field | By | Per-node hypothesis |
| --- | --- | --- |
| `safe` | `graph_safe_at` | none |
| `bounded` | `keeps_postExc` | `FootprintKept`: `NodesKeep` at `passPreT` with $`X`$ the label in the region `dead` or $`\Phi`$ from $`h_0`$, $`Q`$ $`\Phi`$ with the value fresh where `fresh`, $`R`$ $`\Phi`$ where `onThrow` |
| `ensured` | `keeps_postExc` | `ReturnsEnsured`: `NodesKeep` at `passPreT` with $`Q`$ `EnsuresAt ensures h (push v ρ0)` |
| `regionally` | `keeps_postExc` | `RegionsKeptS`: `NodesKeep` at `passPreS` (`passPreT` and `StableNow`) with the regional facts $`X`$, holding at the start, and $`Q`$, $`R`$ `ArgumentSpineRegionsWithin Φ regions ρ0 h0` |
| `asserted` | `reached_pre`, `holds_of_assertsAt` | `labelled` |

**The per-node hypotheses from the pass's checks**, proved over
`NodeAccepted`:

- (`footprintKept_of`) `NodeAccepted` at mark $`|h_0|`$ ∧ `BoundChecked`
  (`deadNode` inside `dead`, `footprintCheck` outside it) ∧
  `CallFreshBelow` at every visited node ∧ `CodesSound` ∧
  `DirectKeepsSummaries` ∧ `SearchKeepsSummaries` ⟹ `FootprintKept`;
  `CallFreshBelow`: where `outFresh` reads a fresh result off the
  derivation's selected effect, every run within the budget returns a spine
  allocated at or past the mark; (`callFresh_of_checked`) the derivation
  passing `passDerivChecked` gives it, the mark at most the heap's length;
- (`returnsEnsured_of`) `NodeAccepted` ∧ `ReturnChecked` at every visited
  node ∧ `CodesSound` ∧ `DirectKeepsSummaries` ∧ `SearchKeepsSummaries` ⟹
  `ReturnsEnsured`;
- (`goalHolds_of_return`) `returnCheck` accepting ∧ `SubtypeAnswersSound`
  (an accepted `subtypeUsing` answer an inclusion of meanings) ∧ the
  promised input the start name of the goal's slot ∧ the state after the
  step holding at $`\mathrm{push}\ v\ \rho`$ ∧ `YieldsOk` of the return's
  yields ⟹ a guard's or an assertion's goal of the returned value
  (`returnOk_of_check`, `passHeld_argument`, `goalHolds_at`);
- (`regionsKept_of`) `RegionNodeOk` at every visited node ⟹ `RegionsKeptS`
  with $`X`$ the regions within and the graph's tables holding
  (`RegionX`); `RegionNodeOk.ofCheck`: the check `run` makes over the
  node's tables (`checkNode_sound`), their agreement with the graph's
  (`TablesAgree`, `checkNode_mono`, `meet_sub`), `RegionalTyped` (the
  evidence's `ExpressionOk`) and the evidence's entry
  (`regionNodeEntry_of`); `regionalTyped_of_tree`: the step's derivation
  claimed at the node's term and context with its tree accepted
  (`regionalDerivChecked`) gives `RegionalTyped`; `regionX_start`.

## The reassignment

Modules `lean/Verification/Programs/TolerantFramesWalkReassign*.lean`.

**How the proved checker covers every assignment.** Its rules' soundness
theorems are stated for every graph at the graph's own assignment; its
acceptance at `G` is its acceptance at `reassign G η`
(`Parametricity.accept_reassign`); so one check gives safety at every
$`\eta`$. A qualified body's subtyping (`BodySubtyping`) is sound at the
graph's own assignment only; `RequestJson.verify_qualified_safe_at` gives
safety at an admitted instance `assign η source.binders As` from the lexical
body check.

**The same route for the pass.** Every theorem above is stated for every
graph. Proved, the pass's functions at a reassigned graph, the answers
carried by `Answered.reassign`: `codesSound_reassign`,
`Parametricity.summariesSound_reassign`, `footprintCheck_reassign`,
`subtypeSearch_reassign`, `subtypeUsing_reassign`, `returnCheck_reassign`,
`edgeStoreOf_reassign`, `entryRefusal_reassign`, `mergeState_reassign`
(each equal at `reassign G η`), `directCall_reassign` (through
`forIn_map_state`), `ordinarySelect_reassign`, `headQuery_reassign`,
`assertionQuery_reassign`, `edgeEvidenceChecked_reassign`.

**The searches as oracles.** `PassCheckerReassign pc pc'`: `pc'` checks the
tree where `pc` does and its `select` has the same value as `pc`'s at `G`.
Proved:

```math
\mathrm{StepAccepted}\ G\ I\ pc\ \dots\ e\ \dots\ st\ \wedge\ \mathrm{PassCheckerReassign}\ pc\ pc'\ \Longrightarrow\ \mathrm{StepAccepted}\ (\mathrm{reassign}\ G\ \eta)\ (I.\mathrm{reassign}\ \eta)\ pc'\ \dots\ e\ \dots\ st
```

(`stepAccepted_reassign`), and with it `stepChecked_reassign`,
`nodeChecked_reassign` (a node checked at `G` is checked at
`reassign G η`, the answers reassigned); `passCheckerReassign_ordinary`;
`passCheckerReassign_qualified`, `passCheckerReassign_lexical` (a qualified
body's checker at each instance its scheme admits within its bounds);
`scope_reassign` (a checker's scope, `CheckerScope`, gives the checker at
each admitted assignment); `Traversed.reassign`; `StartEntered.entered`.

## The graph theorem

Modules `lean/Verification/Programs/TolerantFramesGuaranteeTarget.lean` (the
unit level's definitions of `RunSound` and `RunKeepsSummaries`) and
`TolerantFramesRunSound.lean`.

`RunWalk G I c` (`RunWalkA` with `TraversedA`, [the driver's record](#the-drivers-record-read-as-the-walk)), what the driver records of an accepted call: a walk, the
label contexts, each merge's edges and counter, the loop heads, the written
assertions by label (`stated`); every visited node `NodeChecked` at `G`;
`Traversed`; each edge state into a head the head's entry; `StartEntered`
(`entryRefusal` accepting with the start's written assertion, the start's
entry `headEntry` over `startGiven` as the start or as any head, its
context the inputs).

The graph theorem is `run_sound_pass` ([the per-node side](#the-per-node-side-of-the-graph-theorem));
`run_sound_single_pass` discharges its premises
([the graph theorem's premises](#the-graph-theorems-premises)).

`RunSound` is the unit level's statement: for an accepted `RunCall`, under
its `CheckerScope`, with `CodesSound` and `SummariesSound` of the summaries
it leaves and the regions' entry fields check, `GraphGuarantee` of its
options at its inputs. The proof carries each checked node to every
admitted assignment (`scope_reassign`, `nodeChecked_reassign`), gives the
node obligations there (`stepEdgesSound_of_checked`), the heads entered
(`headsEntered_of_recorded`), the start's typed and written assertion
(`StartEntered.entered`), the traversed fields at the start
(`checkEntryFields_sound` from the call's premise, `checkEntryFields_reassign`),
the walk's construction (`Traversed.reassign`), and assembles the guarantee
(`run_guarantee`, `GraphGuarantee.toTarget`). Each premise is a definition
of `TolerantFramesRunSound.lean`, quantified over every call the premises of
`RunSound` hold of and every walk it records.

## The graph theorem's premises

The graph theorem `run_sound_single_pass : Target.RunSound ι`
(`TolerantFramesSinglePassSound.lean`) has no hypothesis beyond its label
type class. It composes `run_sound_pass` with the walk side's record
soundness and checks (`recordsSound_of`, `recordsChecked_of`) and
`exitsYield_of_kept`.

`WalkChecked.startWrittenImpliesStated` supplies the start projection to
`exitsYield_of_kept`: accepted setup supplies `SetupOk.startKept` and
`EnvFacts.startKept`, and `startWrittenImpliesStated` projects the written
assertion component by component using `union_keeps_left`.
Setup, exit widths, subtype answers, summary prefixes, and regional recording
and typing are supplied by the proofs listed below. The yield equalities and
their final-state interpretation are proved in [Exit checks from the trace](#exit-checks-from-the-trace).

`regionalFacts_holds` proves that the union holds when both sources hold.
`regionalSeparation_recover` recovers the step separation from that union
for facts with partners. `visitStep_separation_partners` establishes this
condition, and `visitStep_regional_relations` supplies the relational part
of `regionalStepBridge` from successful `visitStep`.

`regionalAt_header` proves the following readback shape from the
`regionalHeaderChecked` check in `regionalAt`, with `c = env.claimed[l]!`:

```lean
regionalAt G I env l en sd rg answers regionIn = .ok done →
  sd.st.stepDeriv = none →
  sd.st.stepEffect.bind HeapExpressionRules.StepEvidence.proof? = some p →
  (claim p).context = c.context ∧ (claim p).type = c.type
```

The `RegionalStepBridge` premise includes the successful regional check.
`RecInv.regionalWitness` supplies that equation; the visit tables carry it
to `regionsTyped_of_visitTables`, which applies `regionalStepBridge`.

`RegionalRecordedReadback` and `RegionalRecordedTableAgreement` supply
one retained visit per visited label, together with its record, summary prefix
and table facts. `RegionalVisitEvidence` and `RegionalWalkAlignment` use the
same existential shape. `regionalVisitTables_of_recordedAgreement` applies
`checkedWalk_nodeAlignment` to that witness's record; `RegionalVisitTables`
and `regionsRecorded_of_visitTables` consume the resulting existential check.
`regionalRecordedReadback` proves readback from the retained regional check.
`regionalRecordedTableAgreement` composes it with the head and non-head bounds
on recorded states. `RegionBelow` means containment in each of the provenance,
value, cell and field lists.

The own-entry equality is proved for every successful matching visit.
`regionalAt_own_no_self` handles labels without self-edges.
`returnedWalk_self_head` proves that a visited self-edge targets a head,
using the one-edge cycle case of `passHeads_cuts`.
`regionalAt_head_target` proves that its sparse entry is the supplied head
state. `regionalAt_own_head` uses the successful `checkNode`'s `cellsKept`
and `fieldsKept` checks to prove that the cell and field filters preserve
that state. The field check reads the selected proof's context;
`regionalAt_entry_header` identifies it with the source claim's context
using `regionalAt_header` and the successful derivation check.

`returnedWalk_regional_no_start` proves start-target exclusion from setup.
`SinglePass.setup` rejects every continuation or handler edge into the start
when regional checking is enabled . The start's
fixed regional entry therefore needs no third target case in accepted runs.

For non-head targets, `sparseFold_pick` and `sparse_region_target` prove
that all four projections select the same last target occurrence, including
duplicate targets. `regionalFold_retains_target` proves retention of each
in-bounds non-head target's established state. `regionalAt_nonhead_target`
therefore proves `regionalTableState done t ∈ done.regionIn[t]!` when
`t < env.n`, `t < incoming.size`, and `t` is a non-head target.
`RecInv.regionalInputReadback` combines this with
`RecInv.regionalInputWitness` for the invariant's chosen actual visit.
`regionalRecorded_nonhead_of_inputs` combines retention with
`RecInv.regional_nonhead_bound` to obtain the final target-state bound.

`RecInv.regionSizes` states `σ.regionIn.size = env.n`.
`SetupOk.recInv` proves it at setup; `regionalFold_size`, `regionalAt_size`
and `visitExits_regionSize` prove preservation, carried by
`VisitFacts.regionSizes` and `recInv_visit`. `RegionalOrigin` retains
`before.regionIn.size = env.n` in the same existential as the visit and
its input retention. `RecInv.regionalInputWitness` exposes this equality,
so `RecInv.regionalInputReadback` needs no input-array bound premise.

`Site.start_given` identifies the start's given contract as `startWritten`
with the supplied index facts. `Site.head_written_coherent` uses that
contract as the start's base under this semantic projection hypothesis;
other heads use their stated assertion. `HeadEntryContract`,
`HeadExitChecked.written`, and the written coherence conjunct in
`HandlerExitChecked.head` require the base to imply the stated assertion.
`handlerRecords_of_checked` proves handler storage and merge recording
from the allocated arrays and indexed execution; `HandlerExitChecked.merged`
records the implications returned by `edgeTransfer`, whose semantic
validity is proved in `handlerExit_delivers`.

Proved prerequisites:

- `setupRecords_of` (`TolerantFramesDriverSetup.lean`) supplies `SetupRecords`.
  `SetupOk.recInv` includes `RecInv.vacuity`, by `cachedVacuity_empty`;
  `exitStep_cachedVacuity` and `visitExits_cachedVacuity` preserve it.
- `exitsWidth` (`TolerantFramesExitWidths.lean`) supplies `ExitsWidth` from
  `mappingWidthOk` at every successful indexed exit (`exitStep_mappingWidth`,
  `exitsFold_mappingWidth`). It includes the target width and source-slot bounds.
- `subtypeAnswersAll` supplies `SubtypeAnswersAll`, by `subtypeAnswersSound`
  (`TolerantFramesNodeGoals.lean`): an accepted cache hit has `proved_sound`,
  and an accepted search has `subtypeSearch_sound`.
- `visitExits_records` (`TolerantFramesExitRecords.lean`) supplies
  `ExitRecordsChecked`: each indexed exit has its own record in the final
  `ExitsDone.exits` array and a successful `exitStep` that appends that record.
  `exitStep_record` identifies its index, target, source names, head flag and
  mapping check; `exitsFold_records_prefix` preserves earlier records.
  The same successful `exitStep` witness also supplies
  `WalkExtends (exitsWalk b) (exitsWalk ex)`, so the record and its incoming
  arrays have shared provenance (`exitsFold_records_checked`).
  `NodeExitTrace` carries this predicate alongside `ExitStepsChecked` and
  the cached vacuity witness. `SettledCore.node`, `RecordsChecked` and
  `WalkChecked` retain that trace at the same checked node (`visitsSettle_of`).
- `exitTypes_checked` (`TolerantFramesExitTypeChecks.lean`) exposes semantic
  `ExitTyped` checks from the pass's returned state and `SinglePass.ExitTyped`
  tag. `assertionExit_checked` exposes the written assertion check.
- `WalkChecked` carries the returned driver's record and each chosen node's
  equality with its stored step. `SettledCore.node` and `RecordsChecked`
  supply the step equality in the same existential as the node checks.
  `checkedWalk_final` proves the final invariant, start visit, regional
  configuration and summary soundness; `checkedWalk_nodeAlignment` proves
  the claim, node, entry and step equalities.
- `RecInv.regionalOrigins` retains a successful visit, its record and summary
  prefix, equality of its incoming list with the current list at a visited
  non-head, and inclusion of its exit table in the current incoming table.
  `SetupOk.recInv` proves the empty case; `recInv_visit` proves preservation
  from `VisitFacts.regionFrame`, `regionMono` and `regionalOrigin`.
  `regionalAt_inputs` and `visitExits_inputs` prove the frame and inclusion
  properties; `RecInv.regionalInputWitness` supplies them with the regional check.
- `regionalAt_state` proves equality of entry provenance and values and
  containment of cells and fields. `RecInv.regional_nonhead_bound` combines
  the frozen input list with `meet_sub`; `RecInv.regional_head_bound` bounds
  the recorded state by the supplied head state. `returnedWalk_successor_visited`
  proves successor and handler visits from acceptance; `setup_regional_no_start`
  proves the setup's exclusion of edges into the start. `regionalAt_names`
  proves agreement of field names.
- `VisitOrigin` carries the exit summaries' prefix of the driver's table.
  `recInv_visit` preserves it; `SetupOk.recInv` establishes its empty initial
  case. `visitExits_answers_prefix` proves preservation at the visit boundary,
  and `visitExits_regional_prefix` relates the regional check to the exits.
  `RecInv.regionalWitnessSound` supplies sound summaries for the actual
  recorded visit. `regionalVisitTables_of_recordedAgreement` uses that witness.
- The stronger, universally quantified `RegionalWalkAlignment` follows from
  `RegionalVisitEvidence` by `regionalWalkAlignment`. That local premise
  requires the regional-summary prefix and table agreement for **every**
  matching visit, including visits from arbitrary `before` states. The
  origin invariant supplies a witness with a prefix; it does not establish
  that universal prefix statement. The graph theorem uses the actual witness.
- `RecInv.origins` retains each visited label's complete successful visit;
  `VisitFacts.origin`, `recInv_visit` and `SetupOk.recInv` establish its
  preservation and initial case. `exitsFold_regional` preserves the complete
  regional result; `RecInv.regionalWitness` recovers its check and stored state.
  `recordedRegion_at` reads the four components from the recorded graph tables.
- `expandedLinks_recover` and `regionalLinks_recover` recover the original
  links from expansion. `visitStep_separation_partners` proves that step
  separation facts have partners; `separation_union_right` recovers them
  through normalization, and `regionalSeparation_recover` isolates the
  discarded-depth branch.

- `exitStepPrefix` (`TolerantFramesVisitSummaries.lean`) proves summary-prefix
  preservation through `exitTypes`, nested `mixedContext` folds, head checks,
  assertion checks and `exitStep`. `visitStepPrefix_of_exitStep` supplies
  the step-summary premise of `visitsSettle_of`.
- `regionalAt_checks` (`TolerantFramesRegionalRecorded.lean`) identifies
  `RegionalDone.cEv` with `passRegionalEvidence` at `regionalFacts kHere stepK`
  and extracts both accepted checks over the returned table and fresh tables.
  `visitResult_region` identifies the state stored at the label.
  `regionalAt_start` proves entry provenance and empty freshness at the start;
  `regionsRecorded_of_visitTables` transfers this to the graph tables.
- `regionalFacts_holds` (`TolerantFramesRegionalFacts.lean`) proves that the
  combined knowledge holds when both sources hold. `regionNodeEntry_checked`
  supplies those sources from a checked node's entry state and step.
  `passRegionalEvidenceOf` uses this combined knowledge.
- `stepChecked_safe` and `regionalTyped_of_step`
  (`TolerantFramesRegionalTyping.lean`) type the step-only evidence under
  knowledge recovery and header alignment. `regionalTyped_of_derivation`
  covers both accepted derivation checks. `regionsTyped_of_visitTables`
  connects these local results to visited nodes at admitted reassignments.


`startWritten_projection_counterexample` in `TolerantFramesExitStart.lean`
states a boundary of projection for arbitrary proposals: a depth-zero fact
at slot zero with no partners has a slot-bound obligation that normalization
removes. The entry check `startSeparationKept` excludes this case. The checked
projection is proved by `startWrittenImpliesStated`, as described in
[the graph theorem's premises](#the-graph-theorems-premises).

[`TolerantFramesExitHeadExtraction.lean`](../lean/Verification/Programs/TolerantFramesExitHeadExtraction.lean)
proves `exitChecks_head`, `exitChecks_handler_edges`, and
`exitChecks_handler_of_records` under explicit leaves: `r.given = passHeads c`,
`r.ctx = passCtx c`, and `HeadEntryContract` for each given head contract
(constructed-entry membership, written-contract coherence, and setup-name
bounds). Handlers require
`HandlerRecords`, the final incoming and merge-record memberships. The merge
membership uses the filtered implications returned by `edgeTransfer`,
recorded by `pushExit` and justified by `handlerExit_delivers`. `NodeExitTrace` and `ExitChecks.Site.facts` carry the
setup's `startNames` and `argName` equations, supplied by `EnvFacts` in
`visitsSettle_of`. The successful step proves exception-type admission
(`visitStep_handler_admits`); the successful exits prove the type, implication,
input, argument, heap-query, and handler assertion checks.


[`TolerantFramesExitStructural.lean`](../lean/Verification/Programs/TolerantFramesExitStructural.lean)
proves `givenCorrespondence` and `contextCorrespondence` from `RunWalkA.given_eq`
and `ctx_eq`, established at both walk constructors. `NodeExitTrace` and
`Site.facts` retain setup provenance and the input-name bound at the visit's
counter. `headEntryContract_nonstart` proves the final entry contract for a
targeted head other than the start; `headEntries_of_checked` covers the start
using the start projection proved above. The target's final visit follows from its recorded
incoming edge and `TraversedA.visited`. Head extraction quantifies over exit
targets: a head with no incoming edge has no incoming pair in `ofPass`.
`exitStep_handler_arrays` and `Site.handler_record` identify the handler's
transferred pair, merge record, indexed computation and final-walk extension.
The handler's structural extraction is proved by `handlerRecords_of_checked`.
The checked start projection is proved as stated in [the graph theorem's premises](#the-graph-theorems-premises).
`ExitChecks.exitChecks_nonHead` in
`TolerantFramesExitNonHeadExtraction.lean` proves `NonHead` from a checked
walk and its execution site.
`exitStep_nonHead_checked` extracts the type and assertion checks and both
insertions; `visitExits_indexed_arrays` retains each indexed computation's
allocation, extension and yield-cache source. `NonHeadExitChecked.merged`
uses the implications returned by `edgeTransfer`. Filtering and deduplication
preserve membership in the input list, which supplies the implication
judgments used by `nonHeadExit_delivers`.

The structural prerequisites are proved by `run_traversedC`,
`SetupOk.recInv`, `recInv_visit`, `recordSound_of_inv`, and
`visitsSettle_of`. `WalkChecked` carries head-table agreement and the
non-head merge flag. `RecInv.allocation` fixes the incoming-state and merge
array sizes; `RecInv.incomingBudget` bounds incoming states plus remaining
in-degree by the setup's in-degree. `ExitsFold.incomingGrowth` bounds each
visit's additions by its exit multiplicities. `NodeExitTrace` retains the
allocation and `EnvFacts.merging` equation at the chosen node.

## Exit checks from the trace

`ExitChecks.Site` in
[`TolerantFramesExitsYield.lean`](../lean/Verification/Programs/TolerantFramesExitsYield.lean)
contains exactly the witnesses and conjuncts of `NodeExitTrace` for the
chosen checked node. `ExitChecks.site_of_trace` proves that the trace
supplies such a site. The extraction witnesses are fixed:

| Witness | Value |
| --- | --- |
| `here` | `en.here` |
| `outFresh` | `sd.outFresh` |
| `thrown` | `sd.thrown` |
| `TT` | `sd.thrownTy.getD []` |
| `ys` | The node's kept yields, equal to `sd.yields.getD []` |
| `ysA` | `(exitsYields G I env l en sd).1.getD []`; `exitStep` receives `yieldsAtSlots en.entry.names ysA` |
| `ysE` | The individual exit's cache after its type check, used for its fresh implications and refined type evidence |

Execution equations concern the original graph. `NodeExitsChecked.reassign`
transports the checks to each reassigned graph and preserves the yield
equalities.

| `NodeExitsChecked` field | Source |
| --- | --- |
| `hereEmpty` | Proved by `exitChecks_here`, using the trace's empty-context witness, claim equation, and `HereEmpty.reassign`. |
| `yieldsRead` | `ysA = ys`, proved by `Site.ysA_eq` from `exitsYields` and the trace's kept-yield equation. |
| `widths` | Proved by `exitChecks_widths`: `ExitStepsChecked` supplies the indexed successful `exitStep`, and `exitStep_mappingWidth` gives source-slot bounds. |
| `handlerWidth` | Proved by `exitChecks_widths` at `Exit.handler t`, with source names `sd.thrown :: en.entry.names`. |
| `normal` | The trace's `ExitRecordsChecked` supplies each indexed exit and its successful computation. `visitExits_records_yields` supplies its cache provenance. `ExitChecks.NonHead` and `ExitChecks.Head` select the appropriate branch with `ysE = ys` proved by `Site.source_eq`; `ExitChecks.assemble` combines those branches. |
| `handler` | The indexed handler computation from `ExitRecordsChecked`, together with the accepted `visitStep`, supplies the computations listed below. `exitChecks_handler_structural` supplies the handler checks. |
| `thrownBelow` | Proved by `exitChecks_thrownBelow`: `visitStep_thrown` identifies `sd.thrown` with `sd.st.fresh`; `StepChecked.fresh_le` bounds that counter below by the checked node's initial counter; `namesBelow_mono` transports the checked node's `below` invariant. |

`exitChecks_fresh` proves `ExitChecks.Fresh` directly from `visitStep_outFresh`
and the site's equations. `WalkChecked` supplies head and context agreement,
the incoming-array allocation, and the merge flag used by
`exitChecks_nonHead` and `handlerRecords_of_checked`.

`NonHeadExitChecked.typed` and `HeadExitChecked.typed` read `ysE`.
The assertion and merge checks read `ysA`. Both lists equal the kept list:
`ExitYieldSource` states equality with its cache, `exitStep_yields_source`
preserves that equality, and `visitExits_records_yields` supplies it for
each indexed exit. `Site.kept_yields` identifies the step cache with the
node's kept list.

| `NonHeadExitChecked` field | Source |
| --- | --- |
| `typed` | The nonvacuous type branch of the recorded `exitStep`; `exitTypes_checked` extracts `ExitTyped` with the exit cache's refined context. |
| `asserted` | The recorded `assertionExit` equation and `assertionExit_checked`, with the initial `ysA` slot translation in its context thunk and the trace's `env.stated` equation. |
| `pushedIn` | `IncomingRecorded`: the paired state and implications in the post-exit arrays, their `WalkExtends` relation to `raw`, and `w = ofPass raw heads` with a non-head target. `ExitRecordsChecked` supplies the successful computation and extension to `ex`; the trace extends `ex` to `raw`. `exitStep_nonHead_checked` and `Site.arrayAllocation` supply insertion and array bounds. `IncomingRecorded.mem` proves final membership using `WalkExtends.incoming_mem`. |
| `merged` | `MergeRecorded`: the refined context, slot implications and mapping in post-exit `incomingEdges`, with extension to `raw` and `edgesIn = passEdgesIn raw`. `MergeRecorded.mem` uses `WalkExtends.merge_mem`. `Site.mergingOfIncoming` supplies the merge flag from the checked walk and the trace's table equation. |

| `HeadExitChecked` field | Source |
| --- | --- |
| `typed` | `exitTypes_checked` at the exit's `ysE`, as for a non-head exit. |
| `implied` | The first conjunct of `headExit_checked`, with `en.implies ++ freshImplOf … ysE …` as the carried implications. |
| `inputs` | The second conjunct of `headExit_checked`, after identifying `env.startNames` with the call's input names. |
| `args` | The third conjunct of `headExit_checked`, using the head's given argument slots and `env.argName`. |
| `query` | The final existential of `headExit_checked`, identifying the selected `env.given` knowledge and its successful heap query. |
| `entered` | Membership of the constructed `headEntry` state and implications in the final incoming list. The trace retains the processed edge through `WalkExtends.edge_mem`; `ofPass` supplies a head incoming when that edge exists. Identifying the target's recorded entry with the constructed head entry requires the target's entry record. |
| `written` | Coherence of `env.given` with the target's written assertion and index facts. The trace equates `env.stated` with `passStated`; it does not state the needed `env.given` coherence. `Site.head_written_coherent` supplies it under `StartWrittenImpliesStated`. |
| Head witnesses' bounds | The start names below `hfresh` and the argument's input-slot witness require setup and entry-counter invariants. These are explicit conjuncts of `ExitChecks.Head`. |

The head membership field directly names the constructed state used by
`headEntry_holds`; there is no separate `entry` equality field. Delivery
uses that member as its incoming-state witness. The handler's head branch
uses the same formulation.

| `HandlerExitChecked` field | Source |
| --- | --- |
| `admits` | Accepted `visitStep` checks that a handler has a `thrownTy`; `thrownTyOf` selects a type satisfying `ControlFlow.admitsAll`. Extracting that selection proves the obligation at `sd.thrownTy.getD []`. |
| `typed` | `exitTypes_handler_checked` on the nonvacuous handler computation; it gives exactly the subtype or unrefined edge-evidence alternatives. |
| `asserted` | `assertionExit_checked` at `handlerCtx c TT`, with the handler's materialized facts and no observation. |
| `pushedIn` | `IncomingRecorded` for the handler transfer; handler fresh implications are empty. The paired arrays and their extension come from the same sources as the normal non-head transfer. |
| `merged` | `MergeRecorded` at `handlerCtx c TT`; the merge flag and in-degree read as for the normal merge. |
| `head.implied` | `headExit_checked` with carried implications `en.implies`; `freshImplOf_handler` eliminates fresh implications. |
| `head.inputs` | `headExit_checked`'s input-slot conjunct with source names `thrown :: entry.names`. |
| `head.args` | `headExit_checked`'s argument-slot conjunct with the same source names. |
| `head.query` | `headExit_checked`'s heap query at `handlerCtx c TT`. |
| `head.entered` | Constructed-head membership from the processed handler edge and the target head's recorded entry. |
| `head.written` | The same given/written-assertion coherence required for a normal head edge. |
| `head` counter and argument bounds | The same setup and entry-counter invariants required for a normal head edge. |

`AfterStep` contains `YieldsOk` for the kept yields at the final state.
`nodeExitsYF_of_checks` transports that fact along `ysA = ys` and
`ysE = ys` to supply `nonHeadExit_delivers` and `headExit_delivers`.
`handlerExit_delivers` reads the retained array memberships and constructed
head entry. `nodeExitsY_of_checks` derives result freshness from the actual
execution with `passOutFreshChecked_fresh`.

The local Props are `ExitChecks.Here`, `Widths`, `NonHead`, `Head`,
`Handler`, and `Fresh`. `ExitChecks.assemble` combines these six Props
into `ExitChecks.Extracted` at the same site and assignment.
`exitsYield_of_kept` supplies `ExitChecks.Extraction` under the
start-projection hypothesis and applies `exitsYield_of_checks`;
`WalkChecked.startWrittenImpliesStated` discharges that hypothesis.
The field proofs and composition theorems are checked by `AxiomCheck`.

## The per-node hypotheses from the pass's checks

Modules `lean/Verification/Programs/TolerantFramesNodeBound.lean` (the
values `run` reads at the footprint check), `TolerantFramesNodeCallFresh.lean`,
`TolerantFramesNodeReturns.lean` and `TolerantFramesComposeRunSound.lean`.

**The footprint check at a checked node.** `BoundChecked r Φ dead ret exc`
is `run`'s check at a node `r : NodeChecked` under the bound
$`(\Phi, \mathit{ret}, \mathit{exc})`$: inside `dead`, `deadNode` and
$`\mathit{exc}=\mathit{false}`$; outside it, `footprintCheck` at the step's
values with `outFresh` as `run` computes it (`passOutFreshChecked`: a copy
of a slot holding a fresh name, or a call stating a fresh result, its
operands selected, whose derivation `derivChecked` accepts). Proved:

- `passOutFreshChecked_cases`: the call disjunct gives `passCallFresh` and
  `passDerivChecked` at the node's sequent, the premises of
  `callFresh_of_checked`;
- (`footprintKept_of`) every visited node checked, its entry state holding
  where `passPreT` does at mark $`|h_0|`$, and `BoundChecked` ∧ `CodesSound`
  ⟹ `FootprintKept`; outside `dead` the heap $`h`$ is within $`\Phi`$ from
  $`h_0`$, so $`|h_0| \le |h|`$ (`Post`'s first conjunct), the mark
  premise of `callFresh_of_checked`;
- `BoundChecked.reassign`, `passOutFreshChecked_reassign`: the check at `G`
  is the check at `reassign G η`.

**The return check at a checked node.** `ReturnChecked r goal ensures`:
at a return, `returnCheck` at the step's values refuses nothing. Proved:
(`returnsEnsured_of`) every visited node checked, its entry state holding
where `passPreT` does, and `ReturnChecked` ∧ `CodesSound` ⟹
`ReturnsEnsured`; `ReturnChecked.reassign`.

**The graph theorem from the checks.** `NodePassChecked c dead r`
(module `TolerantFramesComposeRunSound.lean`) is what the driver checks at
a node it visits, at the node's checked step `r`: under the call's bound,
`BoundChecked` in the no-return region `dead`; where the call states
`ensures`, `ReturnChecked`. A walk is checked (`WalkChecked`) where every
visited node is, in one region. The checks hold of the record's steps, at
the values the visit computed, and of no other walk the premises admit, so
the per-node premises (`NodesYield`, `RegionsHeld`) are stated over a
checked walk. Proved (module `TolerantFramesComposeYields.lean`):
`footprintKept_of_walk` (a checked walk ⟹ `FootprintKept` at every
admitted reassigned graph) and `returnsEnsured_of_walk` (⟹
`ReturnsEnsured`), the entry states from the record's `hentry`.

**The merges' joined implications at the exits** (module
`TolerantFramesNodeJoined.lean`). The walk side's `joinedAt` and
`ExitsJoined` ([the driver's record](#the-drivers-record-read-as-the-walk)) state the obligation. Proved: (`joinedAt_of_exit`)
an edge recorded into $`t`$ as
$`(\Gamma_e, \mathrm{atSlotsOf}\ \mathit{names}\ \mathit{carried}, m)`$,
its source environment $`\rho_s`$ typed by $`\Gamma_e`$, its slots holding
$`\mathit{names}`$' values at $`\eta`$, the carried implications holding at
$`\eta`$ ⟹ `joinedAt` at $`\mathrm{mapEnv}\ m\ \rho_s`$. `ExitsJoined` is
discharged per exit by it, given the driver's record of the edge and
$`\Gamma_e`$ typing the source environment: at a handler edge $`\Gamma_e`$
is the node's context; at a normal edge it is the context as the step's
yields refine it, typed where the kept yields hold of the step's value.

**The kept yields at the values the step returns** (module
`TolerantFramesNodeYields.lean`). `run` keeps a step's yields where
`checkedYields` accepts them: outside a call at a promise signature, those
`yieldFollows` accepts of the node's term. `NodeMeaning`'s `ret` and
`exits` are stated for every value of the claim's type; a guard's goal and
the implications a pushed edge states of its result hold only of the
values the step returns, so `NodeYielded` restates them there, with the
yields `ys` read at the implications `xs`. Proved:

- `SafePostExc.conj_post`: a run safe with postconditions $`Q, R`$ and
  safe with a value property $`T'`$ is safe with $`T'`$, $`Q`$ and $`R`$;
- `checkedYields_follows`: outside a promise call, every kept yield passes
  `yieldFollows`;
- (`stepYields_judgment`) the yields passing `yieldFollows` ∧ the context
  typing $`\rho`$ ∧ `ImpliesOk xs` ∧ the step's links holding ∧ the step's
  judgment ⟹ the judgment with each value meeting the claim's type and
  `YieldsOk ys` (`yieldFollows_sound`);
- `nodeObligations_of_partsY`: a node's obligations from its step's parts
  with the judgment's values meeting the yields, which each normal exit
  receives at the state after the step (`stepEdgesSound_of_yields`,
  [the per-node side](#the-per-node-side-of-the-graph-theorem), composes it);
- `exitDeliversY_of_edge`: `exitDelivers_of_edge` with the yields read at
  the step's value and the target's types from the edge's check where they
  hold, so an exit's `YieldsOk` premise and a refined context's typing come
  from the state after the step.

`NodeYielded.ret` is `goalHolds_of_return`'s premises with the yields at
the value (its yields `passReturnYields entry ys`).

**A copy's regional evidence** (module `TolerantFramesRegionalRuns.lean`).
Proved: (`regionalTyped_copy`) a term that is a slot whose context type is
the claim's, with no derivation and no step evidence, gives the regional
evidence's context the node's and `RegionalTyped`: the term's value is the
slot's, of the claim's type, with no yields and no output facts.


## The walk side of the graph theorem

Modules `lean/Verification/Programs/TolerantFramesMergeExits.lean` and
`TolerantFramesMergeNearRounds.lean`.

**A merge's joined implications come with the exit into it.** The pass
records each edge into a merge as $`(\Gamma_e, \mathrm{atSlotsOf}\ \mathit{names}\ \mathit{carried}, m)`$
beside the state `edgeTransfer` carries, whose implications are
$`\mathit{carried}`$ and whose names are `mapNames names m`
(`MergeEdgeRecorded`, what `RunWalk` records of it). A kept joined
implication holds at the target environment $`\mathrm{mapEnv}\ m\ \rho_s`$
of an exit whose source environment $`\rho_s`$ meets $`\Gamma_e`$ and whose
carried implications hold at the source's valuation (proved:
`joined_of_exit`, from `meetImplications_ok_of_check` and `atSlots_ok`).
The edge state's meaning (`StateHolds`) reads names, facts and
implications, not types, and the merge keeps an implication whose target
slot's source type is within it (`impliesFollows`, its second disjunct)
without the edge stating it. So `MergesImpliesHold`, the joined
implications wherever an edge state into the merge holds (`edgePre`), is
stronger than the pass establishes (observed from the definitions, no
counterexample built): the joined implications are delivered by the exit.
An exit into a merge delivers

```math
\mathrm{edgePreJ}\ t\ \rho\ m\ s \iff \mathrm{edgePre}\ t\ \rho\ m\ s \wedge (t \text{ a merge} \Rightarrow \mathrm{ImpliesOk}\ (\mathrm{joinedChecked}\ (\mathit{ctx}\ t)\ (\mathit{edgesIn}\ t))\ \rho)
```

and the entries follow from it. Proved: `entry_of_edge` (the entry state
where an edge state holds with, at a merge, the joined implications; from
`Traversed`, `HeadsEntered`, `LinearNearFuelEq`), `entries_of_traversed`
by it, `entries_of_traversedJ` (`edgePreJ` ⟹ `passPre`).

**The rounds of the search near a merge's names.** Over a store with
`StoreWF` (each fact an `about` list holds is live), more fuel than
$`|s| + 1`$ returns the same facts:

```math
\mathrm{StoreWF}\ s \Rightarrow \mathrm{linearNearFuel}\ s\ \mathit{names}\ \mathit{limit}\ (|s| + 1 + k) = \mathrm{linearNearFuel}\ s\ \mathit{names}\ \mathit{limit}
```

(proved: `linearNearFuel_rounds`). The search's invariant `NearInv` (each
listed fact kept, listed facts distinct and live) bounds the listed facts
by $`|s|`$ (`NearInv.out_le`); a round leaving a non-empty next frontier
lists one more (`nearRound_progress`); so the loop has ended once its fuel
exceeds the facts left unlisted (`nearLoop_stable`).


## The driver's record read as the walk

Modules `lean/Verification/Programs/TolerantFramesMergeWritten.lean` and
`TolerantFramesDriverWalk.lean`.

**The written facts at an entry.** At a node other than a loop head the
pass adds its written assertion's facts to the state it enters with (the
single incoming state or the merge), each atom renamed from its slot to the
name the slot holds, an atom with a slot no name holds left out
(`withWritten`), and records that state as the label's entry. So the
record's entry is not the single incoming state or the merge where the
label states an assertion, and `Traversed`'s `single` and `merge` fields do
not hold of it. `TraversedA` states the walk's construction over entries
`base` before the addition (`Traversed` of the walk with entries `base`),
each visited label's entry being `base t` at a head and
`withWritten (stated t) (base t)` elsewhere (an unvisited label's
recorded entry is the empty state, which no written fact without a slot
leaves empty). Proved: `withWritten_holds`
(the state with the facts added holds where the state and the written
assertion hold), `withWritten_wf`, `TraversedA.reassign`; `entry_of_edgeA`:

```math
\mathrm{TraversedA} \wedge \mathrm{HeadsEntered} \wedge \mathrm{LinearNearFuelEq} \wedge \mathrm{edgePre}\ t\ \rho\ m\ s \wedge \mathrm{AssertsAt}\ \mathit{stated}\ t\ \rho\ s \wedge (t \text{ a merge} \Rightarrow \mathrm{ImpliesOk}\ (\mathrm{joinedChecked}\ \dots)\ \rho) \Longrightarrow \mathrm{passPre}\ t\ \rho\ m\ s
```

and with it `passPreA_of_edgeAJ`: `edgePreAJ` (`edgePreA` with, at a merge,
the joined implications) gives `passPreA`.

**The driver.** `SinglePass.drive` visits the queue's first node on fuel.
Proved: a drive that returns made its visits, each from the queue's first
node over the rest of the queue, until the queue is empty (`Drives`,
`drives_of_drive`, `Drives.queue`); a property every visit keeps holds of
its result (`Drives.inv`); an accepted call either stopped with an accepted
outcome or returned a record visiting at least the nodes the start
reaches, its answers the call's (`walk_of_accepts'`, from `run` being the
record's `Walk.outcome`); a stopped walk is never accepted, by the stop's
type (`walkStopsRefuse`), so the latter (`walk_of_accepts`).

**The record as the proof's walk** (`ofPass`, with the loop heads
`passHeads`, the start and `loopHeads`' targets as `runWalk` marks them): a
label visited where its record says so; its recorded entry state and
implications; into a node other than a head, the states and implications
the processed edges carried; into a head, its own entry where a processed
edge enters it, so each edge state into a head is the head's entry by
construction (proved: `ofPass_heads`). The label contexts, written
assertions, merge edges and merge counters are the call's and the record's
(`passCtx`, `passStated`, `passEdgesIn`, `passFresh`). `RecordSound`, what
the record must give: every visited node `NodeChecked`, `TraversedA`, the
start entered. Proved: (`run_traversedA`) `WalkStopsRefuse` ∧
`RecordsSound` ⟹ `RunTraversedA`, the driver's walk `RunWalkA` (`RunWalk`
with `TraversedA`) of every accepted call.

**A merge's joined implications on the exits.** The pass keeps a joined
implication at a merge only where every incoming edge passes
`PromiseCalls.impliesCheck` over the edge's context $`\Gamma_e`$ as the
source's yields refine it, its implications at the source's slots and its
mapping (`joinedChecked`). That check gives the kept implications at the
target environment $`\mathrm{mapEnv}\ m\ \rho_s`$ of an exit whose source
environment $`\rho_s`$ meets $`\Gamma_e`$ and whose carried implications
hold (`joined_of_exit`). It does not give `edgePreJ` at an edge state alone:
the edge state's meaning reads names, facts and implications, and the
check reads $`\Gamma_e`$'s types at the source, which no edge state and no
target type states (the merge's own context types the target, not the
source's refined context). So the joined implications are an obligation of
the exit, stated beside the exits' other obligations: `joinedAt` (at a
merge, the kept implications at the environment) and `ExitsJoined` (each
normal exit and the handler of a node delivering `joinedAt` of its
target). `NodeMeaningAt pre` is a node's meaning with its exits and handler
delivering `pre`, `NodeMeaning` the one at `edgePreA`;
`StepEdgesSoundAt pre` is `StepEdgesSoundA` at `pre`. Proved:
`stepEdgesSound_of_checkedAt` (`NodeChecked` with `NodeMeaningAt pre` at
every visited node ∧ `CodesSound` ⟹ `StepEdgesSoundAt pre`),
`NodeMeaning.withJoined` (`NodeMeaning` ∧ `ExitsJoined` ⟹
`NodeMeaningAt edgePreAJ`), `nodesChecked_of_walkJ`:

```math
\mathrm{TraversedA} \wedge \mathrm{StepEdgesSoundAt}\ \mathrm{edgePreAJ} \wedge \mathrm{HeadsEntered} \wedge \mathrm{LinearNearFuelEq} \Longrightarrow \mathrm{NodesChecked}\ \mathrm{passPreA}
```

`PassWalkSound`'s walk field is `NodesChecked` at `passPreA` at every entry
value and mark; `nodesChecked_of_walk` gives it at `passPreU`.

**The loop heads cut every cycle.** Module
`lean/Verification/Programs/TolerantFramesDriverHeads.lean`.
`SinglePass.loopHeads` is the marks of `SinglePass.loopHeadsWalk`: the
rounds `SinglePass.dfsStep` over the marks, the node states (0 new, 1 on
the stack, 2 done) and a stack of frames, each a node with its successors
not yet examined, on fuel (`dfsLoop`, on `dfsFuel`) from the start
(`dfsInit`). `HeadsCutCycles succ n reached heads`: no path of
edges from a reached node to a successor below $`n`$ that is no head
(`NonHeadEdge`) returns to its node. With ghost finishing times $`f`$ below
a counter, the rounds keep `DfsInv`: the done nodes are those with a time;
each done node's successors below $`n`$ are heads or done at an earlier
time; each frame's examined successors are heads, done, or nodes of frames
above it (`FramesOk`); a node in state 1 is a frame's node and every
frame's node is in state 1, the frames' nodes distinct. Proved:
`dfsStep_inv`, `dfsLoop_inv`, `dfsInit_inv`; (`dfs_cuts`) on an empty
stack every reached node is done, so each non-head edge between reached
nodes goes to an earlier time ($`f(b) < f(a)`$, `Path.rank_lt`) and no such
path is a cycle; `loopHeads_cuts` (the marks `loopHeads` returns cut every
cycle of the nodes it reaches, [the pass's loop heads](#the-walks-premises-from-the-driver));
`HeadsCutCycles.mono`; `passHeads_cuts` (the call's heads, the start
marked besides). No depth-first path theorem is used.

**What the proof reads of the driver.** The visit and the setup are
top-level functions (`visitEntry`, `visitStep`, `visitExits`, the setup),
so each visit's effect on the record is a theorem over the visit and
`Drives.inv` carries it to the walk's end; per label the record keeps the
fresh counter the step starts from, the answers it starts from and its
`Stepped` result (`NodeChecked`'s `fresh`, `answers`, `st`), and the
counter on entry (the start's `StartEntered` counter); the setup exposes
the loop heads (`passHeads` restates them); a stop has a type without
acceptance (`WalkStopsRefuse` by its type); and `Store.linearNear` runs on
fuel as `linearNearFuel` (`LinearNearFuelEq`).

## The per-node side of the graph theorem

Modules `lean/Verification/Programs/TolerantFramesNodeLabels.lean`,
`TolerantFramesComposeShape.lean`, `TolerantFramesRegionalRuns.lean`,
`TolerantFramesNodeRefined.lean`, `TolerantFramesComposeRunSound.lean` and
`TolerantFramesComposeYields.lean`.

**The pass's checks at a node.** `NodeChecked`, what the record gives of a
visited node, states that the step starts from the label's recorded entry
(`hentry`) and that `run`'s shape check accepts the claim type
(`hshape`, `SinglePass.passShapeCheck'`); `nodeChecked_reassign` carries
both (`passShapeCheck'_reassign`).

**The assertions at their labels.** `runWalk`'s setup refuses a request
with two written assertions at one label and reads them by label
(`byLabel`); the record's table is that one (`RunWalkA.stated_eq`), and the
guarantee reads an assertion at a visited label (`PassWalkSound.labelled`).
Proved: `nodup_of_eraseDups`, `byLabel_of_nodup` (distinct labels, an
assertion at a label below the program's size is the one `byLabel` gives
there), (`assertionsLabelled_of_checked`) `LabelsChecked` ⟹
`AssertionsLabelled`, and (`labelsChecked`) `LabelsChecked`: an accepted
call's walk returned, so its setup did (`setup_of_walk`), and the setup
returns only where the assertions' labels are distinct (`setup_labels`).

**The regional derivation.** `regionalTyped_of_tree` is stated over the
pass's `SinglePass.regionalDerivChecked` with the derivation's tree
accepted by `checkTreeUsing`, the check's first disjunct.

**The context the yields refine.** `run` refines a normal edge's context
by the kept yields restated at every slot holding their targets' names,
through the links of the step's output (`SinglePass.refinedContext` over
`SinglePass.outAllOf`), at the exit's arm (whether the exit is
the first of the node's exits, `Exit.ofNode`, by position). This context
is the one a merge records for the edge and the one an edge into a stated
node is checked at. Proved: (`passRefined_env`) the normal exit at
position $`i`$ of the node's exits at the arm $`i = 0`$, the claim's type
and context typing
$`\mathrm{push}\ v\ \rho`$, $`v`$ of the continuation's shape, the exit's
observation, the yields and the step's output holding ⟹ `refinedContext` types
the edge's environment; (`refinedEdge_env`) `checkedEdge` accepting the
edge at that context gives the target's types.

**The nodes' kept yields.** `NodeYielded` states a node's step at the
values it returns: its judgment with its kept yields `ys`, a return's goal
from the state after the step and the yields, each normal exit from the
state after the step, the yields at the value and the step's output, and
the handler, each exit delivering `edgePreAJ` (the target's typed and
written assertion and a merge's joined implications). `NodesYield` is
`NodeYielded` for some `ys` at every visited node. Proved:

- `stepEdgesSound_of_yields`: `NodeChecked` ∧ `NodeYielded` at every
  visited label ∧ `CodesSound` ⟹ `StepEdgesSoundAt` at `edgePreAJ`;
- `nodeYielded_of_checks`: `NodeYieldChecks` (the yields `checkedYields`
  keeps at `slotImplOf` of the label's implications under the pass's
  promise check over a table within the node's, at a return `returnCheck` refusing nothing) ∧ the exits and the handler
  delivering `edgePreAJ` ⟹ `NodeYielded`;
- `exitJoinedY`: an edge recorded into a merge at `refinedContext` ∧
  `passRefined_env`'s premises ∧ its slots naming the names' values ∧ the
  carried implications ⟹ `joinedAt`; `exitDeliversAJ_of`: `edgePreA` and
  `joinedAt` at an exit give `edgePreAJ`.

**(`run_sound_pass`)**, proved (`run_sound_checked` with `run_traversedC`):

```math
\mathrm{RecordsSound} \wedge \mathrm{RecordsChecked} \wedge \mathrm{NodesYield} \wedge \mathrm{LinearNearFuelEq} \wedge \mathrm{RegionsHeld} \Longrightarrow \mathrm{RunSound}
```

`run_sound_checked` is the same with `RunTraversedC` (an accepted call
records a checked walk) for `RecordsSound` and `RecordsChecked`;
`run_traversedC` builds that walk as `run_traversedA` does, its nodes the
checked steps `RecordsChecked` gives. `RecordsSound` and `RecordsChecked`
follow from `SetupRecords` and `VisitsRecord`
([the record from its visits](#the-walks-premises-from-the-driver)); the
other premises are discharged as [the graph theorem's premises](#the-graph-theorems-premises) states.


## The walk's premises from the driver

**The depth-first walk ends within its fuel.** Module
`lean/Verification/Programs/TolerantFramesDriverHeadsFuel.lean`. The
measure of a walk's state (`dfsMeasure`) counts, for each frame, one and
one per successor it has left to examine, and for each node below $`n`$ in
state 0, two and one per successor. Popping a frame takes one off,
examining a successor one, pushing a new node two (its weight as a new
node is its frame's weight and one more), so a round decreases the measure
(proved: `dfsStep_measure`, from `zeroWeight_upd`: marking a node takes its
weight off where it was new). From a state of measure at most $`k`$, $`k`$
rounds empty the stack (`dfsLoop_ends`); the start's measure is at most
$`2n + \sum_{w<n} |\mathit{succ}\ w|`$ (`dfsInit_measure`), so every fuel
of at least that empties it (`dfsLoop_init_ends`).
The walk touches no label at or past its bound: where every frame's node
is below $`n`$ and, at or past $`n`$, no head is marked and every state is 0
(`OutsideClear`), a round keeps both (proved: `dfsStep_clear`,
`dfsLoop_clear`, `dfsInit_clear`), so marks and states read from arrays of
$`n`$ labels agree with the walk's at every label.

**A stopped walk is never accepted.** A walk stops with a `StopOutcome`
(a refusal, a refusal at a footprint, a construct not handled, an
observation), and the verdict of each is no acceptance, so
`WalkStopsRefuse` holds of every call (proved: `walkStopsRefuse`, from
`StopOutcome.outcome_ne_accepted`).

**The read summaries along the walk.** Module
`lean/Verification/Programs/TolerantFramesDriverSummaries.lean`. The
setup leaves the answers it is given unchanged, where it stops and in the
state the first visit starts from (proved: `setup_answers`). The visit
returns or stops with its body's answers, their table restored at its
boundary: the earlier table followed by what the later one adds past its
length (`SinglePass.keepSummaries`), which has the earlier as its prefix
(`keep_prefix`). So every visit leaves the read-summary table it starts
from a prefix of the one it returns or stops with (proved:
`visitsKeepSummaries`), a drive keeps its start's table as a prefix
(`Drives.keeps`, `drive_stop_keeps`), a call's walk keeps the call's table
(`walk_keeps`) and the pass keeps the summaries it was given (proved:
`runKeepsSummaries`, the unit level's `RunKeepsSummaries` for every
call).

**The record from its visits.** Module
`lean/Verification/Programs/TolerantFramesDriverRecords.lean`. The walk's
state keeps an invariant (`RecInv`): the queue's labels are distinct,
below the bound $`n`$, reached, unvisited and, other than heads, with
in-degree 0; each visited label is reached, has in-degree 0 where it is no
head, has its exits below $`n`$ and is settled (`Settled`: its node checked
at every record agreeing with it at the label and every summary table its
answers are a prefix of, with the visit's footprint and return checks at
that step in the setup's no-return region `deadArr` (`NodePassChecked`);
the start entered; at a node other than a head,
its entry the written facts added to its single incoming state or to the
merge of the states that came in, those states and the start names below
the merge's counter); the record counts the visited labels; a node other
than a head's in-degree is the number of exits into it from reached
labels not yet visited,

```math
\mathrm{deg}\ t = \sum_{s < n,\ s \text{ reached},\ s \text{ unvisited}} \mathrm{count}\ t\ (\mathrm{exits}\ s);
```

each state that came in came from an exit of a visited label, with its
target's width, a well-formed store and below the fresh counter. What one
visit of $`l`$ gives (`VisitFacts`, over the record's fields): the record
changes at $`l`$ only and counts it; states come in at $`l`$'s exits only;
each exit's in-degree goes down by its count among them; the labels queued
are exits, other than heads, at in-degree 0; $`l`$'s record is settled
where $`l`$ is no exit of its own. An exit's count is at most its target's
in-degree ($`l`$ is a summand), so a node other than a head is no exit of
its own, and no visited label other than a head is an exit of $`l`$: what
came into it is final at its visit. Proved: `recInv_visit` (a visit keeps
the invariant), `RecInv.all_visited` (a record counting at least the
reached labels has visited them all: the visited labels are among the
reached ones, `filter_eq_of_le`), `recordSound_of_inv` (the invariant at
the walk's end gives `RecordSound`), `walk_inv` (the invariant at a
returned walk's end), and

```math
\mathrm{SetupRecords} \wedge \mathrm{VisitsRecord} \Longrightarrow \mathrm{RecordsSound} \wedge \mathrm{RecordsChecked}
```

(`recordsSound_of`, `recordsChecked_of`: each visited label's settled
record gives its checked step with `NodePassChecked`), with `SetupRecords` (the setup's state meets the
invariant and its `env` states the call: its heads `passHeads`, its
reached labels closed under exits below $`n`$, the start reached) and
`VisitsRecord` (every visit that returns gives `VisitFacts`) named
hypotheses over the setup and the visit.

**A visit's record from its parts.** Module
`lean/Verification/Programs/TolerantFramesDriverVisit.lean`. A visit that
returns ran `visitEntry`, `visitStep` and `visitExits` and returns the
state `visitBody` builds from them: the exits' arrays and threaded
values, the label's record written once (`LabelWalk.ofVisit`), the visited
count one more, the step's record of its local effect appended where the
walk grades (`pushRecord`), the read-summary table kept (proved: `visit_ok`, the state
`visitResult`). The record has a record per label below the bound
(`RecInv.size`), so the visit changes the record at its label only, marks
it visited, counts it once and keeps the record's size
(`visitResult_labels`, `visitResult_visits`, `visitResult_size`):

```math
\mathrm{VisitsRest} \Longrightarrow \mathrm{VisitsRecord}
```

(`visitsRecord_of`), `VisitsRest` stating the rest of `VisitFacts`
(`VisitRest`: the exits, what came in, the in-degrees, the queue, the
settled record, the merge's counter, the incoming arrays' equal sizes)
of every visit.

**The rest of a visit's facts from its parts.** Modules
`lean/Verification/Programs/TolerantFramesDriverExits.lean` and
`lean/Verification/Programs/TolerantFramesDriverVisitRest.lean`. One exit
(`exitStep`) records one edge to its target, which has a claim; into a
head it changes no incoming array, in-degree or queue; into another node
it pushes `exitPushed` and implications at the target, changes the merge
edges there only, lowers the target's in-degree by one and queues it at
0 (proved: `exitStep_effect`, from `exitTypes_core`, `headExit_core`,
`assertionExit_core`, `pushExit_fields`). Over the exits' fold
(`visitExits`, `exitsFold_of`, `visitExits_fold`) this gives `ExitsFold`:
the arrays change at the targets only, keeping their sizes; at each label
the states and implications that came in grow by equally many pushed
ones; the edges grow by edges to targets; a node other than a head's
in-degree goes down by its count among the targets; the labels queued are
targets at in-degree 0, distinct where no in-degree is below its count.
The targets are the node's successors (`exitLabels_ofNode`), a returned
entry's merge is `entryStart`'s (`visitEntry_merge`), and the step's fresh
counter is not below the visit's (proved: `stepFresh`, from
`entryStart_fresh` over the states that came in, `checkedStep_fresh`,
`stepRun_ok`, `visitStep_ok`), so

```math
\mathrm{ExitsPushOk} \wedge \mathrm{VisitsSettle} \Longrightarrow \mathrm{VisitsRest}
```

(`visitsRest_of`, under the setup's `EnvFacts`, which states the call's
claims, and the invariant's equal incoming sizes, `RecInv.inSizes`). A visit's entry has a well-formed store, is below its fresh counter,
whose value is not below the walk's, and has at most its context's width
of names (proved: `visitEntry_ok`, from `entryStart_ok` over
`entryStart_cases`, `headEntry_wf`, `headEntry_below`, `mergeState_wf`,
`mergeState_below`, and `withStated_ok`), where the states that came in
meet `PushOk` and the setup's start names, the promised input's name and
the start's slots are below the walk's counter (`StartBelow`, a field of
`RecInv`, kept by every visit since the counter only grows). A checked
step's store is well-formed and below the step's counter, its result
below it (proved: `checkedStep_store`, by `applyDelta_wf`,
`applyDelta_below`, `passBack_below`, `dropHeap_cover`); the throw is
named by the step's counter, below the visit's at a node with a handler
(`visitStep_thrown`, `ofNode_handler`). So

```math
\mathrm{ExitsWidth} \Longrightarrow \mathrm{ExitsPushOk}
```

(`exitsPushOk_of`), `ExitsWidth` stating each exit's mapping of its
target's width. A state an exit
carries into its target (`edgeTransfer` over `edgeStoreOf`) meets
`PushOk` where the mapping reads the source's slots and gives the
target's width, the entry's and the step's stores are well-formed and
below a positive counter, and so are the source's names, the pushed
names, the entry's fresh names and the result (proved: `pushOk_of_exit`,
by `mapNames_length`).

**The visit's footprint check as `BoundChecked`.** Module
`lean/Verification/Programs/TolerantFramesDriverChecks.lean`.
`passBounded` is the visit's footprint check (`visitStep`'s `bounded`)
over its values: under no bound it passes; under the bound
$`(\Phi, \mathit{ret}, \mathit{exc})`$, at a label of the no-return region
`deadArr`, `deadNode` with no throw bound, elsewhere `footprintCheck` at the
step's values. Proved: (`boundChecked_of_bounded`) where it passes at a
checked node's own values, the node meets `BoundChecked` in the region
`deadArr.toList`; with the return check, `NodePassChecked`
(`nodePassChecked_of`), the check a settled record carries.

**The labels the depth-first walk reaches.** Module
`lean/Verification/Programs/TolerantFramesDriverReached.lean`. A node the
walk has seen (state other than 0) stays seen, and every marked head is
seen (`HeadsSeen`), round after round (proved: `dfsStep_seen`,
`dfsLoop_seen`). On an empty stack the seen nodes are closed under
successors below $`n`$ (proved: `dfs_closed`): a seen node is done, and a
done node's successors below $`n`$ are heads or done. From the start on a
fuel of at least $`2n + \sum_{w<n} |\mathit{succ}\ w|`$ the stack is
empty, the seen nodes closed and the start seen where it is below $`n`$
(proved: `dfsLoop_init_closed`).

**The pass's loop heads.** Same module. `SinglePass.dfsFuel` is
$`2n + \sum_{w<n} |\mathit{succ}\ w| + 1`$ (proved: `dfsFuel_ge`, by
`succCount_nodeSucc`), so the loop heads' walk ends with its stack empty
(proved: `loopHeadsWalk_ends`) and the setup's fuel check passes on every
graph (`loopHeadsRun_ended`). The walk marks nothing at or past $`n`$
(`loopHeadsWalk_clear`), so `loopHeads`' marks and reached flags, read by
label, are the walk's heads and seen nodes (proved: `loopHeads_heads`,
`loopHeads_reached`); they cut every cycle of the reached nodes (proved:
`loopHeads_cuts`), and the reached nodes are closed under successors below
$`n`$ and hold the start where it is below $`n`$ (proved:
`loopHeads_closed`). So `EnvFacts` holds of a setup whose nodes are the
call's, whose reached flags are `loopHeads`', whose heads are `passHeads`
and whose start is below $`n`$ (proved: `envFacts_of_loopHeads`); these
four equations are what `SetupRecords` reads off the setup.

**A node's yield checks at every reassignment.** Module
`lean/Verification/Programs/TolerantFramesNodeYieldChecks.lean`. What the
visit checks of the yields it keeps (`NodeChecked.ys`) and of its return
is `NodeYieldChecks` over the pass's functions at $`G`$: the yields none or
those `checkedYields` keeps at the label's implications, its promise check
`promiseDerivChecked` over a summary table within a sound one; at a
return, `returnCheck` refusing nothing. The same functions give the same
results at `reassign G η` (proved: `derivChecked_reassign`,
`promiseDerivChecked_reassign`, `checkedYields_reassign`, with
`returnCheck_reassign`), so the checks hold there (proved:
`NodeYieldChecks.reassign`). `NodePassChecked` carries them (`yields`), so
`VisitsRecord` states them of each visit, and

```math
\mathrm{SubtypeAnswersAll} \wedge \mathrm{ExitsYield} \Longrightarrow \mathrm{NodesYield}
```

(`nodesYield_of`, by `nodeYielded_of_checks` at every admitted reassigned
graph), `ExitsYield` stating each visited node's exits and handler
delivering with its kept yields (`NodeExitsY`).

**A visited label is settled.** Modules
`lean/Verification/Programs/TolerantFramesDriverNames.lean`,
`TolerantFramesDriverSettleEntry.lean` and `TolerantFramesDriverSettle.lean`.
Proved: `visitsSettle_of` derives `VisitsSettle` from
`DirectKeepsSummaries` and `SearchKeepsSummaries`, each quantified over
all graphs, instance-image checks and walk environments. `visitEntry_names`
extends the entry's store, fresh-counter and width facts with bounds on
its implications and start names. `visitsImplications` preserves
`RecInv.impBelow`: head and merge implications refer to their entry
names, a single predecessor carries bounded implications, and exits add
implications naming the result and entry values. `visitStep_node` builds
`NodeChecked` with `NodePassChecked` from `stepRun`, `boundOk`, `returnOk`
and `stepYields`. `visitStart_entered` and `visitEntry_settled` establish
the start and non-head entry fields of `SettledCore`. `EnvFacts` owns the
setup equations these proofs consume; `SetupRecords` includes their
establishment and the initial implication bound.

**The regional premise from the visits' regional checks.** Module
`lean/Verification/Programs/TolerantFramesRegionalHeld.lean`. The regional
check of one node and the regional derivation check give the same results
at every reassigned graph (proved: `checkNode_reassign`,
`regionalDerivChecked_reassign`). With the graph's tables of
`RegionsRecorded` and the evidence typed (`RegionsTyped`), the regional
facts `RegionX` hold at the start (`regionX_start`) and every visited node
keeps them (`regionsKept_of` from `RegionNodeOk.ofCheck`, the evidence's
entry facts by `regionNodeEntry_of`):

```math
\mathrm{RegionsRecorded} \wedge \mathrm{RegionsTyped} \Longrightarrow \mathrm{RegionsHeld}
```

(`regionsHeld_of`). Where the step's derivation passes its tree check,
the evidence is typed at every reassigned graph (proved:
`regionsTyped_of_tree`).

