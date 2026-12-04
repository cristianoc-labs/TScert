# Draft: fixed location kinds

The design of location kinds for the model of the
[Tolerant frames note](../REFERENCES.md#the-tolerant-frames-note) (§§2–3):
every location of a heap has a kind, fixed for its life, and a fact
supported by locations of one kind survives an effect confined to another
by kinds alone. With kinds in every well-formed state, three statements of
the note hold with no premise beyond the state: a typed array's length is
immutable (View), every spine lists allocated element cells, and an
allocated array is apart from every older one (Alloc).

The kinded worlds are the active model
([kinded states](../SINGLE-PASS-PROOF.md#kinded-states)): worlds, heap
satisfaction and reference validity in
[Worlds](../../lean/Verification/Semantics/Worlds/Worlds.lean) and
[Heaps](../../lean/Verification/Semantics/Worlds/Heaps.lean), states in
[AdmissibleCells](../../lean/Verification/Semantics/Framing/AdmissibleCells.lean).
Claims are labelled **proved**, with the Lean name, in those modules and in
[Kinds](../../lean/Verification/Semantics/Worlds/Kinds.lean),
[KindsAllocation](../../lean/Verification/Semantics/Worlds/KindsAllocation.lean),
[KindsWrites](../../lean/Verification/Semantics/Worlds/KindsWrites.lean),
[KindsNatives](../../lean/Verification/Semantics/Framing/KindsNatives.lean),
[KindsCapabilities](../../lean/Verification/Semantics/Worlds/KindsCapabilities.lean),
[CallEffects](../../lean/Verification/Semantics/Exits/CallEffects.lean),
[KindsCalls](../../lean/Verification/Semantics/Framing/KindsCalls.lean),
[KindsEffects](../../lean/Verification/Semantics/Framing/KindsEffects.lean),
[ElementWrites](../../lean/Verification/Semantics/Footprints/ElementWrites.lean)
(below the call effects, so that their postconditions can state the view
write) and
[KindsModelRules](../../lean/Verification/FramingLogic/TolerantFrames/KindsModelRules.lean),
each theorem checked by the
[axiom check](../../lean/Verification/Tests/AxiomCheck.lean), and those of
KindsModelRules by
[the paper's axiom check](../../lean/Verification/FramingLogic/TolerantFrames/Tests/AxiomCheck.lean). Claims not yet established are
labelled **planned**.

## The existing mechanism this extends

[Changes and footprints](../FOOTPRINTS.md#changes-and-footprints) own
regions, changes, support and respect; the world of
[Worlds](../../lean/Verification/Semantics/Worlds/Worlds.lean) owns each location's
contract, fixed at allocation and kept by extension, and `HeapOk`
([Heaps](../../lean/Verification/Semantics/Worlds/Heaps.lean)) relates a heap to
it; semantic typing gives each allocation its world entries; safety
([Safety](../../lean/Verification/Semantics/Safety/Safety.lean),
[ExceptionalPosts](../../lean/Verification/Semantics/Safety/ExceptionalPosts.lean))
states what a call guarantees on its normal and exceptional exits. A kind
is one more fixed part of a world entry, beside the contract; structural
satisfaction is one more conjunct of `HeapOk`; a storage capability is the
typing's grant of a location, carrying its role; and a native's contract is
a safety statement whose postconditions may read the exit world. No second
effect system is introduced: the frame mechanism reads kinds from the world
as it reads contracts.

## 1. Roles and worlds

A role refines a kind:

```math
\mathrm{Role} ::= F \mid C \mid E \mid S_{\mathrm{array}} \mid S_{\mathrm{view}(t,N)} \mid I
```

F holds an object's ordinary property, C a binding's storage, E an element,
S a spine, I an object's identity (a location holding `null` that every
object allocation adds, whose contract admits `null` alone: `idCtr`, the
contract `objectEntries` gives every identity, and the representative host
world's). An array's spine, $`S_{\mathrm{array}}`$, and a typed
array's view spine of fixed format $`t`$ and length $`N`$,
$`S_{\mathrm{view}(t,N)}`$, are two forms of S, distinguished by role and,
in a well-formed state, by their contents' tags, $`\mathsf{arr}`$ and
$`\mathsf{viewSpine}`$ (§3).

A view spine's contract is canonical in a **view world** (`ViewWorld`): the
contract of an $`S_{\mathrm{view}(t,N)}`$ location admits exactly the view
spines of format $`t`$ and length $`N`$ whose cells are cells of format
$`t`$, E locations whose contract admits exactly the values $`t`$ stores
(`viewSpineCtr`, `ViewCell`): an integer in the format's range for
`uint8`, `uint16` and `int32`, any number for `float64`
(`ViewFormat.Stored`). So the contract admits every replacement a write
through an overlapping view may make (proved: `viewSpineCtr_admits`). An
admissible world is a view world (`WorldAdm.view`), so every state the pass
reasons about has one (`IndexedHeap.adm`): truncation keeps it, every rule
extending a world appends no view spine (proved: `WorldAdm_trunc`,
`WorldAdm_appendWs_plain`), and a typed array's allocation, a native
constructor's, `subarray`'s, `Buffer`'s or an imported typed array's, keeps
it where it chooses the canonical contract (proved: `WorldAdm.typedArray`),
which those trusted contracts state by their exit world being admissible.
On a well-formed heap of an admissible world every cell a view spine lists
holds a number of its format at level 2 or more (proved:
`HeapOk.view_cell_stored`); at level 1 a contract inspects no lower world,
so the cell's contract states nothing of its contents there. The host's
conversion of a written number into the stored range is
`ViewFormat.conv`, whose result the format stores (proved:
`ViewFormat.conv_stored`).

A world entry is a pair of a role and a contract. The kinded world
`WorldT n` is the stratified construction of `WorldT`, each entry's
contract inspecting kinded worlds below `n`, so a contract can read roles.
Extension appends entries and keeps every old pair; truncation keeps every
role and restricts the contracts. The world records a location's role
permanently, at the allocation that justifies it: the typing derivation of
that allocation chooses the role (§4), and no later type can relabel the
location.

The calculus's terms and steps are those of `Semantics/Calculus/Calculus.lean`:
roles live in worlds, which are proof-level. The typing's storage
capabilities and the lowering's metadata carry roles (§4); calculus terms
and steps carry none. A typed array is told by its value alone: an object
whose descriptor $`\mathsf{view}(s,t,N)`$ names its view spine $`s`$, its
format and its length (`Tm.viewAt`), its view spine's contents a
$`\mathsf{viewSpine}(t,\langle c_0,\ldots,c_{N-1}\rangle)`$.

## 2. Reference validity

$`\mathrm{RefsOk}(W,t)`$ holds when every location a term refers to has the
role its position demands: an object's identity is in I; its slot under
`[]` is in $`S_{\mathrm{array}}`$; under every other key it is in F or C;
the view spine a typed array's descriptor $`\mathsf{view}(s,t,N)`$ names is
in $`S_{\mathrm{view}(t,N)}`$, and the typed array owns no slot under `[]`
(`Ref.view`): a typed array's one spine is the view spine its descriptor
names; and every cell a spine lists, an array's or a view spine's, is in E.
No slot holds a view spine. So on a well-formed typed array the spine of
elements is the descriptor's, whatever its other fields, it has no array
spine and no array length (`RefsOk.view_selects`); its length is the
descriptor's (`viewLengthOf`). `RefsOk`
covers every subterm, the captures, bound targets, receivers and prefixes of
call descriptors, and a graph's node expressions, and it reads the world
only.

## 3. Well-formed states

The structural part of satisfaction is unindexed, so it holds at every
budget, zero included:

```math
\begin{aligned}
\mathrm{Shape}(W,F|C|E,u) &\iff u\text{ is a source value}\land\mathrm{RefsOk}(W,u)\\
\mathrm{Shape}(W,S_{\mathrm{array}},u) &\iff u\text{ is a spine}\land\mathrm{RefsOk}(W,u)\\
\mathrm{Shape}(W,S_{\mathrm{view}(t,N)},u) &\iff u=\mathsf{viewSpine}(t,\langle c_0,\ldots,c_{N-1}\rangle)\land\mathrm{RefsOk}(W,u)\\
\mathrm{Shape}(W,I,u) &\iff u=\mathtt{null}\\
\mathrm{HeapOk}(n,W,h) &\iff h\text{ meets }W\text{'s contracts below }n\land
  \forall l.\ W(l)=(r,c)\Rightarrow\mathrm{Shape}(W,r,h(l))
\end{aligned}
```

A **state** is a positive budget $`n`$, a world $`W`$ at $`n`$ whose
contracts survive allocation, and a heap $`h`$ with
$`\mathrm{HeapOk}(n,W,h)`$. A transition $`s \rightsquigarrow s'`$ is
admissible when $`n' \le n`$ and $`W'`$ extends $`W`$ truncated to $`n'`$.

The environment is inside the well-formed state. A **state over** $`\rho`$
is a state whose world validates every root of $`\rho`$:

```math
\mathrm{RootsOk}(W,\rho) \iff \forall x.\ \mathrm{RefsOk}(W,\rho(x))
```

Assertions and modalities range over states over their environment. An
admissible transition keeps every role, every valid reference and every
length metadata location with its length, so it takes a state over
$`\rho`$ to a state over $`\rho`$ (**proved**, `Admissible.roleAt`,
`Admissible.refsOk`, `Admissible.lengthMeta`, `RootsOk.admissible`). A graph
state's environment is valid (`ControlFlow.StateRefs`), and a typed term is
safe from an entry where its instantiation's references are valid
(`HasTyUsing.sound`).

The running term is valid too: safety requires $`\mathrm{RefsOk}(W,t)`$ of
the running term at every budget (§5).

## 4. Storage capabilities

Roles belong to allocation provenance. An object literal `{ value: v }`
and a binding cell holding `v` are the same calculus allocation; an
array's spine slot is one more of its kind. What tells their locations'
roles apart is the typing derivation that justified the allocation, through
the capability it grants.

A **storage capability** is a key and a family of permitted pairs of a
role and a contents type. Its meaning at a field map $`fs`$ is that the key
denotes a location with one of those roles and a contract agreeing with the
paired type:

```math
\mathrm{cap}=(k,P)\qquad
\mathrm{cap}\models_W fs \iff \exists l.\ fs(k)=l\land W(l)=(r,c)\land(r,T)\in P\land c\simeq T
```

where $`c \simeq T`$ is agreement at every budget below the world's. The
constructions:

- an ordinary property of type $`A`$: $`(f,\{(F,A)\})`$;
- a binding's storage of type $`A`$: $`(\mathtt{value},\{(C,A)\})`$;
- an array's spine: $`([\,],\{(S_{\mathrm{array}},A)\})`$.

**Proved** (`KindsCapabilities`): an allocation choosing role $`r_i`$ and
type $`A_i`$ for its $`i`$-th key establishes every capability over that
key permitting $`(r_i,A_i)`$ (`Capability.holds_alloc`), with the object
literal, the binding cell and the array spine as instances
(`field_holds_literal`, `binding_holds_cell`, `arraySpine_holds_array`); a
holding capability exposes its target's role (`Capability.Holds.role`);
two capabilities over one key of one object share a role
(`Capability.Holds.common`), so a binding capability and a field capability
never both hold of one object (`binding_not_field`) and no inclusion takes
one to the other (`binding_not_le_field`); extension and truncation keep a
capability's meaning; a write of contents with the target role's shape and
the paired type keeps `HeapOk` (`Capability.At.write`).

**Storage typing** (**proved** where named). A type states each storage
position's role as a tag, $`\mathrm{StorageRole} ::= \mathtt{field} \mid
\mathtt{cell} \mid \mathtt{arraySpine} \mid \mathtt{viewSpine}`$
([StorageRoles](../../lean/Verification/Semantics/Worlds/StorageRoles.lean)), whose
meaning is the capability $`\mathrm{ofRole}(s,k,A)`$ permitting each role
the tag names with $`A`$ (`Capability.ofRole`). Distinct tags name disjoint
roles (`StorageRole.permits_unique`), so two positions over one key of one
object state one tag (`ofRole_exclusive`) and an inclusion keeps the tag
(`ofRole_le`); an allocation choosing role $`r`$ establishes every position
whose tag names $`r`$ (`ofRole_holds_alloc`). The positions carrying a tag
are the write-granting ones: every invariant field of a record operand
(`Clause.refs`, `dict`, `callable`, `ctors`), every optional field, every
writable index; a view and a spine's element position carry none.
`Fields`, `recT`, `recT_alloc` and `recT_at`
([Types](../../lean/Verification/Types/Types.lean)) range over positions;
mapping and substitution keep every role (`storage_map`,
`storageOf_famsOf`); normalization concatenates operands; covering requires
equal roles (`CoversFields`), so no covering takes a binding's storage to an
ordinary property (`binding_not_covers_field`). The allocation rule
(`HasTyWith.alloc`) takes each key's role from the claimed type:
lowering states `field` for an object literal, `cell` for a binding's cell
and its uninitialized marker (`CellClaims.reference` takes the role), and
`arraySpine` for an array's spine slot; `AllocationWorlds.next` takes the
allocation's entries, each the tag's concrete role at its value; the
allocation rules require each role to fit its key (§2) and its initializer's
category (§9), and the world records the role (`RoleIn`).

**Concrete roles** (**proved**, `KindsCapabilities`). The role an
allocation records for a position is its tag's role chosen by the contents
allocated there (`StorageRole.concrete`): `field`, `cell` and `arraySpine`
their role; none where the contents are not of the tag's category
(`StorageRole.Holds`). The recorded role is one the tag names
(`StorageRole.concrete_permits`), the contents have its category
(`StorageRole.concrete_cat`), and contents of their tags' categories
determine every recorded role (`concreteRoles_of_holds`). A tag fits its
key (`StorageRole.fitsKey`: `arraySpine` under `[]`, `field` or `cell` under
any other key) exactly so that every role it names is the slot's role
(`StorageRole.slotRole_of_fitsKey`). Together: an allocation at concrete
roles, each tag fitting its key, keeps kinds (`concrete_shaped`). `AllocationWorlds.next`'s entries record, beside each
contract, its tag's concrete role at the allocated value
(`AllocationWorlds.roles`).

**Overlapping capabilities agree.** One location is granted by every
storage position over its key. An allocation at a dictionary
(`HasTyWith.allocDict`) requires each named field's role, and each writable
optional field's, to be that of every writable index whose class may admit
its key; the certificate check decides the same conjuncts. A readonly
optional field is a view of whatever location holds the key and states no
role: covering requires a role of a writable optional target only
(`CoversOptional`), and the storage a clause grants lists writable optional
fields only (`Clause.storage`). A key-adding write's proposal
(`Synthesis.growth`) takes the role every applicable declaration states (the
optional field of each arm, each writable index admitting the key), `field`
where none does, and proposes nothing where they differ.

**Inclusion up to agreement** (**proved**). Covering proves contents types
equivalent, not equal; one position grants no more than another below a
budget exactly when key and tag are the same and the contents agree below
it (`Capability.ofRole_leBelow_iff`), which keeps a capability's meaning
(`Capability.Holds.weakenBelow`); `ofRole_le` is the instance at equal
types.

**The premises the role choices rest on** (**proved** where the typing
rules check them: key fit `StorageRole.fitsKey` and the absence of metadata
keys at every typed allocation, the payload premise at every allocation and
write):

- a stable key, absent from the claim's positions, gets `field`
  (`allocRole`): its key is an ordinary key, which the rule reads from
  typing today (no reserved key: `hostKey` and, with stable keys, `[]` are
  excluded), and its contents are a source value, which the part's
  payload premise gives (`Payload`, `Payload.stored`);
- a fresh array's and a primitive wrapper's prototype slot gets `field`:
  the prototype reference is an ordinary property, a source value;
- a key-adding write's new location gets the agreed role above, or `field`
  for an own property the write makes on an ordinary object: the write's
  typing must establish that the object is ordinary (it owns no spine slot
  and no metadata key) and that the written value is a source value;
- every initializer's category (`StorageRole.Holds`) follows from the
  payload premise of its part's rule (`Payload`: a field's, a cell's or an
  element's contents' type in `V`, a spine slot's in `S`;
  `Payload.stored`, `Payload.element`).

## 5. The native-contract condition

A **world-indexed postcondition** receives the exit world as well as the
budget, the heap and the result; an exceptional one the exit world, the
budget and the heap. A postcondition of the heap and result alone lifts by
ignoring the world (`WPost.lift`, `WExc.lift`).

**Safety with world-indexed postconditions** (`SafePostExcW`,
[ExceptionalPosts](../../lean/Verification/Semantics/Safety/ExceptionalPosts.lean))
is the safety predicate over kinded worlds with one structural component:
the running term's references are valid in the world at every budget, zero
included. At a positive budget the term is a value of the result type
meeting the postcondition at the current world and heap, or throws a value
of the exception family meeting the exceptional postcondition there, or
steps to a heap meeting an admissible extension of the truncated world,
where safety continues. `SafePostExc` is its instance at heap-only
postconditions, lifted.

The one condition on every native and every call contract
(`NativeContract`, [CallEffects](../../lean/Verification/Semantics/Exits/CallEffects.lean)):
from every well-formed entry configuration below the budget (a heap meeting
an admissible extension $`U`$ of the truncated world; callee, receiver and
actuals valid in $`U`$ and of their input types; the precondition) the
invocation is `SafePostExcW` at its result type, its normal postcondition
and its exceptional one, each given the entry budget, world $`U`$ and heap
and reading the exit world (`CPost`, `CExc`). Every execution prefix of such
a call then ends in a well-formed configuration under one extension of
$`U`$, its budget possibly zero (**proved**, `SafePostExcW.run`,
`NativeContract.run`), and a thrown value is of the exception family with
valid references (`Thrown.refs`). Typing, structural validity and the
postconditions read one successor world.

**Call preservation** (**proved**, [KindsCalls](../../lean/Verification/Semantics/Framing/KindsCalls.lean)):
a run of a `SafePostExcW` term ending in a value or a throw with budget left
ends under one extension of the truncated entry world where the heap is
well-formed, the term valid, and the result type with the normal
postcondition, or the exception family, the thrown value's valid references
and the exceptional postcondition, hold (`SafePostExcW.exit`); a term safe
in an evaluation context's hole is safe in the context when the context
continues from each normal exit at the world that exit reached
(`SafePostExcW.bind`), and a context stepping a throw to a handler enters
the handler at the throwing configuration's world and heap, well-formed
whatever the exceptional postcondition states (`SafePostExcW.handle`); a
callee meeting `NativeContract` makes its invocation `SafePostExcW`
(`NativeContract.safe`); the condition is closed downward
(`NativeContract.down`); world-indexed postconditions implying heap-only
ones give `SafePostExcW` at the heap-only ones lifted
(`SafePostExcW.erase`).

**Signatures over kinded worlds** (**proved**,
[CallEffects](../../lean/Verification/Semantics/Exits/CallEffects.lean)). A
signature's normal postcondition, given the call's entry world $`W`$ and
heap $`h`$, is its heap postcondition and, where it states an element
write, the view write from $`(W,h)`$ to the exit world and heap
(`Effect.postW`, `Effect.viewPost`); its exceptional one is its heap
postcondition on a throw (`Effect.excPostW`). The meaning of a function type
(`PromiseWith`) is `NativeContract` at these; of a construct signature
(`ConstructPromise`), the condition of `new` (`NativeConstruct`). Two
promises of one value whose signatures mean the same result
(`Effect.sameResult`) give the promise of their meet
(`PromiseWith.combine`): the second run takes the same steps as the first,
and its exits, independent of the exit world, hold at the first run's
worlds (`PromiseWith.conj`, `SafePostExcV.cross_independent`); both
guarantees are the conjunction of their schemas (`Exits.exitPost_meet`). A promise
weakens to a signature it covers, its exits entailing the other's
(`PromiseWith.weaken'`, `Effect.covers_sound`); a forwarding descriptor
meets its target's signature, the target's exits read from the
descriptor's entry (`PromiseWith.bound`, `Exits.exitPost_entry`); a fact of the world that extension
and truncation keep holds at every exit (`SafePostExcW.world`). Graph code
states no element write (`Effect.below_write`), so its view write holds of
every exit (`Effect.postW_of_post`, `Effect.safe_postW`). A call's consumer
(`call_safe_exc`, `construct_safe_exc_requires`) reads the heap
postcondition at the exit world the call reaches.

**One world per exit** (**proved**, `gate_write`, `gate_handled`,
[KindsEffects](../../lean/Verification/Semantics/Framing/KindsEffects.lean)). A
callback allocates `{ f: x }`; then a value meeting two such signatures is
called with a view write among its effects. Every normal exit of
`let o = { f: x } in g(r, args)` is at one world where the object's field
capability holds, the heap meets the world in both parts
(`SafePostExcW.exit`), and both signatures' postconditions hold, the view
write from the call's entry world; every throw into a node's handler enters
it at one world with the heap well-formed, the thrown value valid, the
capability, and the meet's exceptional postcondition.

**Early evidence** (**proved**): the callback `throw { f: v }` is
`SafePostExcW` with no exceptional postcondition from every well-formed
configuration (`allocThrow_safe`), and run in a graph node with a handler it
reaches the handler's entry at a heap well-formed under one extension of the
entry world (`callback_throw_handled`); a callback's well-formed exit
followed by a native's write-back of fresh element cells and an ordinary
array's spine is well-formed under one world extending the callback's
(`callback_writeback`).

`SafeWith` and `SafeGraph` state no heap postcondition; their result
families read the exit world.

The condition applies at callback boundaries recursively: a callback's
allocations take whatever roles its own typing chooses, and a native's
element allocation after the callback extends the callback's world with E
entries. An effect without `onThrow` bounds no exceptional heap; the
structural component of safety still holds there.

A footprint states where a call may change the heap, not what it may
write there or allocate. The relations below bound locations only and
give no well-formed exit by themselves: `ElementWrite.changes`
(`elementWrite_not_respects`: it lets a field holding a string come to hold
a spine), `array_native_post`, a change confined to one location and
arbitrary there, as `receiverFields`, `receiverSpine` and an argument spine
region allow at the locations they name (`confined_not_respects`), an
allocation whatever the fresh locations hold, as `fresh` and `freshObject`
allow (`allocation_not_respects`), and an unrestricted `excPost`
(`unrestricted_not_respects`). `native_shaped`
proves an array native's element-storage phase preserves kinds under its
stated premises; a whole native, callbacks included, meets
`NativeContract`.

## 6. The view-element write

The primitive contract of a typed array's element write (`%ByteSet%`,
`fill`, `copyWithin`, `set`) is a relation from the entry world $`W`$ and
heap $`h`$ to the exit world $`W'`$ and heap $`h'`$ (`ViewWrite`):

- $`W'`$ extends $`W`$ truncated to the exit budget, and
  $`\mathrm{HeapOk}(n',W',h')`$: the domain grows with the world, every
  location, fresh ones included, has its role's shape and meets its
  contract;
- every old location whose role is no view spine keeps its contents;
- every cell an old view spine newly lists is fresh against $`h`$;
- the exact form adds `ExactWrite` of the designated view's element type,
  view, index and value, the note's View-Write: for every number written at
  a valid index the index's cell holds the format's total conversion of it
  (`ViewFormat.conv`) and every other index's cell what it held, and at a
  number that is no valid index no location changes (a NaN of `Float64`
  read back as a NaN, `SameNumber`); for an element assignment of any number
  the same at the typed array's own format (`ViewAssign`), the result the
  value; and the facts its
  precondition gives (`ExactPre`: the value one the element type takes,
  `ElementKind.Takes`, and the index valid), which a call meeting the
  precondition has (`ElementKind.exactPre_of_requires`). There the
  conversion is `ElementKind.convert` (`ElementKind.convert_conv`), and the
  write's statement the one the pass reads (`ExactWrite.taken`).

On well-formed states the relation's frame, every old location but a view
spine kept and each view spine replaced by one of its format and length
whose new cells are fresh, is the action of the effect
$`\{\mathsf{all\text{-}views}:\mathsf{grow}\}`$ (proved:
`ViewWrite.frame_iff`).

A call's normal postcondition states this relation from the call's entry
world and heap (`Effect.viewPost`); its heap postcondition states what the
relation gives of the two heaps from a well-formed entry
(`ElementWrite.Holds`, `ViewWriteOf.holds`): the coarse change, no object or
number altered and every spine's length kept (`ViewWrite.changes`), and
`ExactWrite` with `ExactPre` for the exact form; for the exact form the
result is the value written (`Effect.viewPost`). The roles are the entry world's because a
role assignment chosen only to fit the entry heap's categories may give an
array's spine the role of a view spine, and so let the write change
it. In a well-formed state the contents' tags tell the two apart too
(`Shaped.category`).

It constrains every view spine, whichever view the call names: an
overlapping view may change, exactness constraining the designated one. An
updated view spine's newly listed cells are fresh, so old element cells keep
their contents. The relation is a world-indexed postcondition
(`Effect.viewPost`). **Proved**: an array's spine is kept
(`ViewWrite.keeps_array`); an old $`S_{\mathrm{view}(t,N)}`$ location holds a
view spine of format $`t`$ and length $`N`$ listing element cells of $`h'`$
(`ViewWrite.view_spine`); from a well-formed entry heap, the coarse change
of `ElementWrite` follows (`ViewWrite.changes`, `ViewWriteOf.holds`). Two
views over the same bytes both change under one exact write while an
array's spine is kept, between two well-formed heaps
(`viewWrite_overlap`). The numerical correspondence between overlapping
views' elements and their shared bytes is part of the host contract's
audit; kinds do not state it.

## 7. Allocated cells

Every cell a spine of a well-formed heap lists has role E and is a
location of the heap, at every budget, zero included (**proved**,
`HeapOk.spine_cells`, from `HeapOk.kinds`). This structural consequence is
what every consumer of allocated cells needs: `RootCells` holds at every
state and after every action (`rootCells_holds`, `rootCells_box`), and the
dangling spine `[[5], null, null]` meets no kinded world at any budget
(`dangling_excluded`).

## 8. What is proved

- **Kinds are fixed.** Kinds are disjoint (`kinds_disjoint`), kept by
  extension (`WExt_kindAt`) and by truncation to any level (`kindAt_trunc`);
  `Shape` is monotone in extension (`Shape_mono`) and survives truncation
  (`Shape_trunc`, `HeapOk_trunc`).
- **Kinds partition a well-formed heap** (`HeapOk.kinds`): each location has
  exactly one kind; a location is in S exactly when it holds a spine, an
  array's or a view spine; every spine lists only element cells, all
  locations of the heap (`HeapOk.entries_cells`).
- **Contents tell the category** (`Cat.category`, `Shaped.category`): a
  well-formed heap's every location holds contents whose category, read from
  the contents alone (`contentsCategory`: $`\mathsf{arr}`$ an array spine,
  $`\mathsf{viewSpine}`$ a view spine, anything else a value), is its role's;
  so every admissible transition keeps it at every old location
  (`Admissible.contentsCategory`).
- **The audit's counter-heap is excluded** (`counterheap_excluded`): no
  world satisfies `[[1], 0, null]` with the array `{[]: 0}` and the object
  `{f: 1}` both valid, since location 1 would be in F or C and in E.
- **(View)**: a typed array's length is its descriptor's, part of the
  value: the length of a root is invariant (`viewLength_invariant`); a
  linear fact whose current terms are roots' integers and view lengths holds
  after every action of the top footprint (`view_box`).
- **Allocated cells**: §7.
- **Alloc**: an array allocated past a well-formed heap is apart from every
  spine of that heap the later heap keeps, with no premise on the old
  spine's cells (`alloc_apart`); the allocated empty array is fresh, of
  length 0 and apart from every array of the entry heap (`alloc_post`), and
  the extended heap is well-formed with the array valid
  (`alloc_wellformed`).
- **Allocation** (`HeapOk_appendWs`; `makeFields_shaped` for any object,
  with `objectLiteral_shaped`, `bindingCell_shaped`, `closure_shaped`,
  `arrayObject_shaped`, `viewSpine_shaped` and `typedArray_shaped` for a
  typed array over its view spine;
  `arrAlloc_shaped` for a spine literal's elements; `thrownError_shaped`
  for a fresh error).
- **Writes** (`write_sound`; `writeField_shaped`, `writeOrdinary_shaped`,
  `bindingWrite_shaped`, `spineWrite_shaped`, `lengthSpine_refs`;
  `setPresent_shaped`, `setGrow_shaped`).
- **Steps that change no heap keep references valid** (`step_refs`):
  congruences, substitution, a graph's entry, a node's instantiation, every
  continuation's environment map, handlers and raises, reads, spreads,
  copies, tests and arithmetic.
- **Copies** (`mergeParts_cat`): no copied key is `[]`, and every copied
  value is a source value: its source copies no internal key, and a typed
  array's own properties are copied by no step (`hostOwned`).
- **Array natives** (`Arr.natives_within`, `Arr.Within.refs`,
  `native_shaped`): `Set`, `Delete`, a length change, `push`, `pop`,
  `shift`, `unshift`, `reverse` and `sort`'s writeback keep a spine's cells
  among the original and fresh ones, and their element-storage phase
  preserves kinds when the fresh locations are element cells holding
  source values and the old locations changed are element cells holding
  source values.
- **States, capabilities, native contracts and the view write**: §§3–6.

## 9. The typing premises

Each step below preserves kinded satisfaction only under the premise
listed; the raw step admits more. The typing rules discharge them, through
the capabilities of §4.

- **Object allocation** (`Step.makeFields`): the rule's role for each key
  fits it (a spine slot's under `[]`, F or C under any other key); each initializer has its role's category (a
  source value in F or C, a spine in S), which the rule's payload premise
  gives (`Payload`, PROGRAM-TYPING's
  [sorts and categories](../EXPRESSION-TYPING.md#sorts-and-categories)). A
  binding allocation chooses C, an object literal F.
- **Spine literal** (`Step.arrAlloc`): each initializer is a source value
  (`arrLit`'s and `arrParts`' payload premise, `Payload.element`).
- **Field write** (`Step.writeField`): the payload has the category of its
  target's role: a source value in F or C, a spine under `[]` (a grown
  spine's writeback, a length write).
- **Present element write** (`Step.setPresent`) and **hole or past-end
  write** (`Step.setGrow`): the payload is a source value (`setElem`'s and
  `setElem-bounded`'s payload premise).
- **Natives**: `NativeContract` (§5).
- **Copies** (`Step.mergeV`): the copied fields are allocated as fields;
  every copied key fits that role and every copied value has its category
  (`mergeParts_cat`), so no premise remains beyond the step's own.
- **Every step**: the running term's references are valid (`SafePostExcW`'s
  structural component), and the environment's (`RootsOk`).

The steps that change no heap, the throwing steps and the fresh errors
preserve kinds for every well-formed state.

## 10. Audit of call contracts

Each path by which a call runs code, and each component of a stated effect,
against the native-contract condition (§5). A host contract is a trust
statement the owner reviews.

**Invocation paths** (`CallArguments.Invoke`, `ConstructsTo`, the initial
environment's values, `EnvOk`
([TypingBasics](../../lean/Verification/Programs/TypingBasics.lean))):

- **Graph code**, called or constructed (`Invoke.graph`; its signatures by
  `callsT_of_graph`, `restsT_of_graph`, `restsT_of_graphRest`,
  `ctorsT_of_graph`), result allocation by its own steps included: the
  body's steps are the calculus's, and the condition is typed-step
  preservation along its run (**proved**: `HasTyUsing.sound`,
  `ControlFlow.state_progress`, `GraphCode.goto_safe`).
- **Forwarding descriptors** (`Invoke.bound`): **proved** from the target's
  condition (`NativeContract.bound`).
- **Host values of the initial environment**, natives and imported or
  external arrows alike: **assumed**. The trust statement: every value the
  initial environment binds meets, at kinded worlds, `NativeContract` at its
  declared signature's input and result types, with `post` its effect's
  normal postcondition and `excPost` its exceptional one: every execution
  prefix of its invocation, the callbacks it runs included, is well-formed
  under one extension of the entry world, and every exit meets the
  postconditions at that world.

**Effect components** (`CallEffects.Effect`), each read alone:

- the closed footprint (`closed`, `top` for an undeclared external arrow):
  **fails** alone (`confined_not_respects` for any footprint letting a
  location change arbitrarily); repaired by the host assumption above;
- `receiverSpine`, `receiverFields`, argument spine regions (`regions`):
  **fail** alone, each allowing arbitrary contents at the locations it
  names (`confined_not_respects`, the inclusion read from
  `Effect.frame`, unformalized); repaired by the
  host assumption;
- `fresh`, `freshObject`: **fail** alone (`allocation_not_respects`);
  repaired by the host assumption;
- `receiverGrows` (`ReceiverGrows`, `ReceiverAppends`): the element-storage
  phase preserves kinds when its fresh locations are element cells holding
  source values (**proved**, `native_shaped`); the whole call, callbacks
  included, by the host assumption;
- `elementWrite`: the defining contract is the view write (§6); its
  inhabitant from a representative initial host world (`host_viewWrite`)
  and over overlapping views (`viewWrite_overlap`) are **proved**; the
  conjuncts reading kinded worlds are part of the host assumption;
- `onThrow = false`: the exceptional postcondition is unrestricted and
  **fails** alone (`unrestricted_not_respects`); the structural part comes
  from safety, which suffices for a handler (`callback_throw_handled`);
  `onThrow = true` bounds the exceptional heap by the footprint, which fails
  alone as the closed footprint does;
- `requires`, `pre`, `elements`, `ensures`, `promise`: preconditions on the
  entry and promises on values; they change no location.

**Callbacks**: a native running a callback composes the callback's safety
with its own phases at one world (`SafePostExcW.bind`, `SafePostExcW.handle`,
`callback_writeback`); the callback's allocations take the roles its own
typing chose.

## Call contracts over kinded worlds

The meaning of a function type and of a construct signature
(`PromiseWith`, `ConstructPromise`) is the native-contract condition at the
signature's postconditions over the entry and exit worlds, the view write at
the entry world's roles (§5).

**Non-vacuity** (**proved**, `families_state`, `families_refs`): at every
budget one heap meets an admissible kinded world with every structural family
of value valid at once: an object's identity, a property and a prototype
property, a binding cell, an array's spine and element, a typed
array's view spine of its format and length, a closure's capture and
code field, and a forwarding descriptor's target, receiver and prefix.
