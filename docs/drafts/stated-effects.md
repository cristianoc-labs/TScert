# Draft: stated effects

A design for one footprint language and one written form of it, the frame
condition `Modifies<P, T>`, so that every change a call can make in TScert
can be stated where its function's body is not checked with the call.
Base: TScert main at 56e79063, and the Lean of local branch
`chain1-argument-regions` (05d9d1eb). Claims are labelled **proved** (with
the Lean name and where it lives), **cited** (with the document and its
scope) or **conjectured**.

## The existing mechanism this extends

**The footprint.** The regional footprint of
[footprints](../FOOTPRINTS.md#changes-and-footprints) owns what a step may
change (`Semantics/Footprints/Footprints.lean`, `FootprintStability.lean`; proved
there):

- a `Footprint` is a list of a `Region` and a `Change`; `Post Φ ρ h h'`
  bounds each location of $`h`$ by the entries covering it, read in $`h`$,
  keeps every location no entry covers, and leaves allocation free;
- a fact's support is a `Footprint` of the regions it reads, each at the
  change it tolerates; `stable K S Φ` decides from `Post Φ` and separation
  knowledge $`K`$ that the fact survives (`stable_sound`);
- steps compose into one footprint at the entry heap, each step's regions
  transported there (`Post.compose`, `transport_sound`).

**The written form.** A [stated effect](../SOURCE-ELABORATION.md#stated-effects)
(cited) is a signature's result `Within<F, T>`, `Within` the declaration of
[`tools/resolvable.d.ts`](../../tools/resolvable.d.ts), with
$`F=\{\mathsf{value}{:}\,v,\ \mathsf{spine}{:}\,s[,\ \mathsf{onThrow}]\}`$:
the closed footprint `Closed.Holds`, which is `Post` of the two class
regions (`ClosedFootprints.lean`). One function reads it for every reader
(`statedResult`, `tools/type-term.mts`); a program definition stating it is
certified from its code (`stated-declaration`, `stated-closure`); an
importer reads it under the import assumption; a statement outside the
program's sources (a declaration file, a package) is refused
([fragment boundary](../SOURCE-FRAGMENT.md)). `Modifies` replaces it (§3).

**Written postconditions.** A module function declaration's `@ensures`
([postconditions](../ARITHMETIC.md#postconditions); cited) states index
facts at its return, proved by its unit and assumed by its callers
(`call-ensures`).

**Effects with no written form.** An `Effect` (`CallEffects.lean`) holds
more than its closed footprint. Each item below works only where its source
is: a trusted native row, or a body TScert analyses, in the file or in an
imported module's run
([certified imports](../SOURCE-CONTRACTS.md#certified-imports); cited).
Across a boundary without a body (a declaration file, a package) it has no
carrier.

| Effect | Lean | Its source |
| --- | --- | --- |
| the receiver's spine excepted, the receiver's own locations | `receiverSpine`, `receiverFields` | native rows (`array-prototype.mts`, `intrinsics.mts`) |
| an append to the receiver's spine | `receiverGrows`: `ReceiverGrows`, `ReceiverAppends` | `push`'s row |
| a typed array's element write, exact or not | `elementWrite` | typed-array rows (`intrinsics.mts`, `library-types.mts`) |
| a fresh result | `fresh`, `freshObject` | native rows, `compiler-api.mts`'s request entries |
| a module cell's write | a class bound, `value: init` or wider | the producer, inside the closed footprint |
| spines read through an argument's fields | `ArgumentSpineRegionsWithin` (chain1) | the producer, on chain1 |

A returned closure's footprint (`resultFootprint` of `FunctionClaims`) is
written as the returned function type's own `Modifies`. `ensures`,
`requires` and `elements` are facts and element kinds rather than changes;
they stay outside the frame.

## 1. The language

**Regions.** A call's environment $`\rho`$ is `callEnv`: position $`0`$ the
receiver, $`i`$ the $`i`$-th actual. Regions are read in the heap $`h_0`$ the
call starts in. A path $`p=f_1\ldots f_k`$ reads own data fields from
position $`x`$ (`HeapKnowledge.readPath`); a read that fails denotes no
location.

| Region | Locations at $`(\rho,h_0)`$ | |
| --- | --- | --- |
| `field x k`, `fields x`, `cells x`, `cls c`, `all` | as in `Footprints.lean` | existing |
| `path x p k` | the own field $`k`$ of the object $`p`$ reads from $`x`$ | `field x k` at $`p=[]`$ |
| `pathFields x p` | that object's own locations | `fields x` at $`p=[]`$ |
| `pathCells x p` | the element cells its spine lists | `cells x` at $`p=[]`$ |
| `cell b` | the cell of module binding $`b`$ the function captures | |
| `inCls r c` | the locations of $`r`$ whose contents in $`h_0`$ are of class $`c`$ | |

The two classes partition the allocated locations: a location holding an
array spine is of class `spine`, any other of class `value` (`Cls.has`,
`Closed.at`).

**The frame.** An effect states a footprint $`\Phi_E`$. A normal return
from $`h_0`$ to $`h'`$ meets $`\mathrm{Post}\,\Phi_E\,\rho\,h_0\,h'`$; a throw
meets it where the effect states `onThrow`, and is otherwise unbounded. A
location several entries cover may change as their join (`Allowed`;
changes form a chain). Regions are read at entry: a later write of a
path's field changes which array the path reads, and the frame still names
the entry one. A location at or above $`|h_0|`$ is unconstrained.

**Promises.** The relational promises stand beside the frame: `fresh`,
`freshObject`, `receiverGrows` (`ReceiverGrows`, `ReceiverAppends`) and
`elementWrite` (`ElementWrite.Holds`), each on normal return only
(`Effect.post`); `Effect.excPost` carries none of them onto a throw. Each
relates the result or the changed locations to the entry heap and the
actuals. `fresh` and `freshObject` constrain the result alone;
`ReceiverGrows` keeps every old location but the receiver's spine and
relates that spine to its old contents, and `ElementWrite.Holds` bounds the
heap by `ElementWrite.changes` and, where exact, fixes the written cell:
these two combine a frame with relational information no entry's change
states. §2 states where each is written.

## 2. The written form

A signature's result `Modifies<P, T>` states its frame, and `Fresh<T>`
its fresh result (§2.1); TypeScript reads each as `T`. $`P`$ is a type
literal written in place, one map from what may change to how much:

```math
\begin{aligned}
P &::= \texttt{\{}\ (e\texttt{;})^{*}\ \texttt{\}}\\
e &::= \texttt{values:}\ c \mid \texttt{spines:}\ c \mid \texttt{"}L\texttt{":}\ m \mid \texttt{onThrow: true}\\
m &::= c \mid \texttt{\{}\ [\texttt{values:}\ c\texttt{;}]\ [\texttt{spines:}\ c\texttt{;}]\ \texttt{\}}\\
L &::= \texttt{cell(}b\texttt{)} \mid R\texttt{.}f \mid R\texttt{[*]} \mid R\texttt{.*}\qquad R ::= x \mid \texttt{this} \mid R\texttt{.}f\\
c &::= \texttt{"keep"} \mid \texttt{"init"} \mid \texttt{"scalar"} \mid \texttt{"grow"} \mid \texttt{"any"}
\end{aligned}
```

Each entry adds its regions at its change; a location no entry covers is
unchanged, so `Modifies<{}, T>` changes nothing. The class keys and the
flag are written unquoted, a location key quoted. `values: c` is
`cls value` at $`c`$ and `spines: c` is `cls spine` at $`c`$. A location
key adds its regions: `cell(b)` is `cell b`, $`R.f`$ is `path`, $`R[*]`$ is
`path spine` with `pathCells`, $`R.*`$ is `pathFields`. A location key at a
class map, `"L": { values: c_v; spines: c_s }`, is `inCls L value` at
$`c_v`$ and `inCls L spine` at $`c_s`$, an omitted class unchanged; since
the classes partition the locations, `"L": c` is
`"L": { values: c; spines: c }`. On a value `grow` is `scalar`
(`Change.onValue`), and on a spine `init` and `scalar` are `keep`
(`Change.onSpine`). `onThrow: true` makes the frame hold on a throw too.
A statement whose class keys are both `"any"` lets every location change
whatever its other entries, adds no guarantee, and is refused, as `Within`'s
top footprint is.

The declaration, in `tools/resolvable.d.ts`, is the one global alias the
reader recognizes:

```ts
type Modifies<
  P extends {
    values?: "keep" | "init" | "scalar" | "grow" | "any";
    spines?: "keep" | "init" | "scalar" | "grow" | "any";
    onThrow?: true;
    [location: string]:
      | "keep" | "init" | "scalar" | "grow" | "any"
      | { values?: "keep" | "init" | "scalar" | "grow" | "any"; spines?: "keep" | "init" | "scalar" | "grow" | "any" }
      | true
      | undefined;
  },
  T,
> = T;
type Fresh<T> = T;
```

TypeScript checks a class key's change; a location key passes its index
signature whatever its spelling and value, so the reader refuses a key
that is no $`L`$ or that resolves to nothing (Binding, below), and a value
that is no $`m`$: `true` or `undefined` at a location key, and a class map
with a member other than `values` and `spines`.

```ts
function size(xs: number[]): Modifies<{}, number>
function lower(term: TypeTerm): Modifies<{ values: "any"; spines: "grow" }, TypeTerm>
function readRuns(runs: Runs): Modifies<{ values: "any"; "runs.openBrackets[*]": "any" }, void>
note(n: number): Modifies<{ "this.*": { values: "scalar" }; onThrow: true }, number>
function cached(): Modifies<{ "cell(values)": "init" }, Profile>
function zeros(count: number): Modifies<{}, Fresh<number[]>>
```

**Beyond a modifies clause.** A classic frame condition is a set of
locations ([Frame conditions](../REFERENCES.md#frame-conditions)).
`Modifies` reads it as a two-state relation: a location outside the set
holds at the return the contents it held at entry (`Post`), as ACSL's
semantics of frame conditions states ([ACSL](../REFERENCES.md#acsl)), so
a body may write a location outside its frame if the location holds its
entry contents at the return. Beyond the set, `Modifies` states four parts:

- **A change per entry.** Inside the set a location may take any contents;
  the change $`c`$ of each entry is a two-state relation each covered
  location meets, monotone below `any` (`Change.Holds`): `init` replaces
  an initially nullish value by a value that is no spine, `scalar` an
  initially non-object, non-spine value by a value that is no spine (each
  may introduce an object reference), `grow` keeps a spine's dense prefix
  and lists only its old cells or fresh ones. It follows the same
  preorder-based preservation pattern as F*'s monotonic references
  ([Ahman et al. 2018](../REFERENCES.md#ahman-et-al-2018)). It belongs in
  the frame because `stable` reads it: a fact whose support tolerates
  `grow` (a length's lower bound) is kept across a call that grows the
  spine it reads, where a plain modifies set, listing that spine, would
  drop it.
- **Classes.** `values` and `spines` name every location of a class, so a
  frame bounds locations no path reaches.
- **Normal return by default.** The frame bounds a normal return; a throw
  is unbounded unless the statement writes `onThrow: true`.
- **Fresh results.** `Fresh<T>` states the result's spine allocated during
  the call (§2.1).

**Promises beside the frame.** `Fresh<T>` is the written form of `fresh`.
`freshObject`, `appends` (`receiverGrows`) and `writes` (`elementWrite`)
relate a native's result or changed cells to its arguments; each is a
field of the audited contract that states the native (a row of
`tools/*.mts` or a pinned overlay entry, below), stated and reviewed with
it, and has no written form in a program's source: no rule certifies one
from a body (a code's exported postconditions are those its run
establishes, `ProgramTyping.exportsEstablished`).

**Why a type, and no `@modifies` tag.** `Modifies` is a type, so it rides
on every signature TScert reads, a function type's included: a callback
parameter, a field's function, a returned closure, an interface member, a
declaration file's export; a JSDoc tag has no attachment point on a
function type written in a parameter. A tag beside it on declarations
would be a second spelling of one statement, read by a second reader and
recognized by its spelling, where `Modifies` is recognized by the
declaration TypeScript binds it to and read by `statedResult` alone.
`Fresh` is a type for the same reason, and the one spelling of a fresh
result. The JSDoc clauses `@requires` and `@ensures` state facts of one
heap, which no type carries. Preconditions stay `@requires`
([preconditions](../ARITHMETIC.md#preconditions); cited), which gains
the separation atoms of §5.

**Binding.** A root $`x`$ is a parameter's name, bound to its position; a
parameter with a default, a rest parameter and a pattern are refused as
roots, since their value in the body is not the call's. `this` is position
$`0`$, refused in an arrow. In `cell(b)`, $`b`$ is a
[module cell](../SOURCE-ELABORATION.md#module-cells) of the declaring
module, resolved through its declaration's symbol, whatever its name
(`"cell(values)"` is the binding `values`); a name that resolves to none is
refused where read. A traversed field of $`R`$ must be `@stable`
([records](../POSITIVE-TYPES.md#records); cited), the final field of
$`R.f`$ excepted; a path through a field no type resolves is refused.

**Where a statement is admitted.**

- *A program definition* (its body visible): optional. Written, the whole
  statement is certified from the code over every environment its inputs
  admit (`stated-declaration`, `stated-closure`): the frame and `Fresh`,
  the producer proposing it and Lean checking it. Unwritten, the producer infers the
  effect from the body.
- *A function type of the program* (a parameter, a field, a returned
  closure): every value introduced at it meets it, by the existing
  introductions (closure certification, subtyping, field writes).
- *An import from another module of the program*: read under the import
  assumption ([trust surface](../DESIGN.md#trust-surface)) as the exporting
  module's own run certified it, `Fresh` included.
- *A declaration file or a package*: an **audited contract**. A statement
  there is read only where a reviewed overlay entry pins its declaration
  by origin, package version and heading text, the statement included, as
  [stated library types](../SOURCE-CONTRACTS.md#stated-library-types)
  pin theirs, and the owner has reviewed it against the package's code by
  [modeling a library](../SOURCE-CONTRACTS.md#modeling-a-library): its
  callbacks, conversions and both exits. The entry states the promises
  with no written form (`freshObject`, `appends`, `writes`) beside it. An unpinned statement is refused. Each
  pinned statement is an item of the trust surface; the native rows of
  `tools/*.mts` are such entries written in this form.

### 2.1 `Fresh<T>`

A signature's result `Fresh<T>` states that a normal return's value holds
an array spine allocated during this invocation: `FreshAt` of the
invocation's entry heap length (`ClosedFootprints.lean`), the effect's
`fresh`. It is a promise of the call, read against its entry heap, rather
than a property the value keeps. $`T`$ is an array type; it composes with a
frame as `Modifies<P, Fresh<T>>`, the one order the reader accepts, and
elsewhere in a type (a parameter, a field's value, an element) it is
refused. It is admitted everywhere `Modifies` is: a function declaration, a
method, a closure, a function a module binding holds, a function type in a
parameter, a field or a returned closure, an import, an audited contract.

```ts
function zeros(count: number): Fresh<number[]>
function build(make: () => Modifies<{ spines: "grow" }, Fresh<number[]>>): number[]
```

It is certified where the function is introduced, as O10 states: a body
stating it runs the compositional check with `ret`, which infers every
return fresh (`compositionalChecked`, `GraphCode.lean`; proved for code
entries), and `checkRequests_stated_at` gains `FreshAt` of the entry heap's
length on normal return over the unit's full domain; a value meets a
function type stating it only where its own effect states `fresh`
(`Effect.covers`'s `!b.fresh || a.fresh`). A caller gains the promise at
the call's step; an importer reads it from the export's certified
signature.

## 3. Existing effects, translated

Each translation is the same relation on heaps.

| Existing effect | Frame | Evidence |
| --- | --- | --- |
| `Within<{value: v; spine: s}, T>`, `Closed` $`\{v,s\}`$ | `Modifies<{values: v; spines: s}, T>`: `cls value: v`, `cls spine: s` | `Closed.Holds` is this `Post` (definition) |
| `receiverSpine` with $`\{v,s\}`$ | the two, `path 0 [] spine: any` | `HoldsOn` off the spine, unconstrained there |
| `receiverFields` with $`\{v,s\}`$, whether or not `receiverSpine` is set | the two, `"this.*": { values: "any" }` (`inCls (own 0) value: any`) | on an own location the join is `ownChange` $`=\{\mathsf{any},s\}`$, since $`\{v,s\}\le`$ `ownChange` (`Effect.le_ownChange`; proved) |
| chain1 region $`(i,p)`$ with $`\{v,s\}`$ | the two, `path i p spine: any` | `ArgumentSpineRegionsWithin` off the spine |

`Effect.within` tests `receiverFields` first, so with both flags set the
receiver's spine, one of its own locations (`spineOf` $`r\in`$ `ownOf` $`r`$),
is bounded at $`s`$; translating `receiverSpine` too would add
`path 0 [] spine: any` and weaken it. `path x p spine` alone is a region of
these translations and has no written key: `R[*]` adds its cells.

**One authoritative frame.** An effect holds one frame, read at the call's
actuals:

```text
within e r args h h'  :=  Post e.frame (callEnv r args) h h'
excPost e r args h h' :=  e.onThrow → within e r args h h'
```

`Effect.post` is `within` followed by the relational promises. A closed
bound, a receiver mode and an argument's spine region are constructors of
the frame, each a translation into it (the table above); no other field
bounds a call. Where a conservative check (a closed coverage test, a
native row's comparison) needs a closed bound, it computes one from the
frame, $`\{v,\mathsf{any}\}`$ for a frame with spine regions and
$`\{v,s\}`$ otherwise, with the proved weakening from `within` to that
bound's `Closed.HoldsOn` on every location the receiver's entries leave
uncovered; the approximation is never read as the effect. A spine region of the
positions $`P`$, an exception to the closed bound $`\{v,s\}`$, is the frame
`cls value: v`, `cls spine: s`, `path i [] spine: any` for $`i\in P`$, and
`StoresApartWithin` $`\{v,s\}\,P`$ is equivalent to its `Post`. Since adding
an entry adds permitted locations, a frame with more regions is weaker:
coverage (O8) checks the target's regions cover the source's, never the
reverse. Normal and exceptional application, padding with `undefined`
(`callEnv_pad`), variadic invocation, coverage, subtyping and `meet` read
the frame at the same actuals; every signature mapping carries it whole.

### 3.1 The migration

`Modifies` replaces `Within` in one change, with no second accepted
spelling: `Within` and `Footprint` leave `tools/resolvable.d.ts`, and a
reference to either is an ordinary type. The class keys map one to one
(`value` to `values`, `store` to `spines`), with `"keep"` entries
dropped, so `{ value: "keep"; store: "keep" }` becomes `{}`. The sites, on
main at 0c4518e4:

- the reader: `statedResult` (`tools/type-term.mts`), the declaration
  reader's `verifierAlias` (`tools/declaration-graph.mts`) and the
  refusals of `Within` and `Footprint` outside a result
  (`invalid-method-effect-misplaced`, `-misplaced-element`), which name
  `Modifies` alone; the refusal codes keep their names;
- 587 occurrences in 137 files: the front end's own sources in `tools/`
  (411 in 24 files) and the cases of `pipeline/examples/` and
  `pipeline/imports-project/` (176 in 113 files), with the lookalike case
  (`invalid-method-effect-lookalike`) declaring its own `Modifies`;
- the texts naming the form: `pipeline/cases.mts`, `pipeline/test.mts`,
  `tests/node-runs.mts`, comments of the producer (`source.ml`) and of Lean
  (`Fragment.lean`, `ClosureSetup.lean`, `RequestJson.lean`,
  `SourceRequests.lean`), and the documents (SOURCE-ELABORATION,
  SOURCE-FRAGMENT, FRAGMENT-FORMAT, DESIGN, GLOSSARY, SOURCE-REWRITES,
  SOURCE-CONTRACTS, WORK.md); the method-effects deck changes through its
  review ([a revised deck](../STYLE.md#a-revised-deck)).

The census's copy of `tools/` is recognized by holding
`resolvable.d.ts`'s exact bytes, so it follows at the same commit. A
location key is refused until the regions of §1 are certified, and
`Fresh` until O10 is, so the migration changes no accepted program.
TypeScript accepts the old spelling `{ value: "any"; store: "grow" }` at
`Modifies`, its keys passing the index signature; the reader refuses
`value` and `store` as keys that are no $`L`$, whatever the module binds,
since a cell is written `cell(b)`. Every keyed file the change edits misses its stage entries once.
The wire (`stated` of the Fragment, `CallEffect`) and the Lean names
(`statedWithin`) are unchanged by it.

## 4. Composition and preservation

**The enclosing function's obligation.** A body certified at a frame
$`\Phi`$ meets $`\mathrm{Post}\,\Phi`$ at its entry heap $`h_0`$ and entry
environment. A call inside it meets its callee's frame at the call's own
entry heap $`h`$ and actuals: `R.f[*]` names the spine and cells $`R.f`$
reads at that call's entry. The body composes the two with `Post.compose`,
which transports the call's regions to $`h_0`$ (`transport`,
`transport_sound`); a region it cannot transport becomes `all`, or is
covered by an earlier entry at `any` (the second disjunct of
`transport_sound`). `transport_sound` and `Post.compose` are the only
composition: every rule below supplies their evidence
(`TransportEvidence`, `PathEvidenceOk`).

**The step-frame rule.** The regional check reads every step of a body by
this one rule: a step's frame at its evaluated actuals, rebased to the
enclosing entry through checked provenance (`Footprints.rebase`, an
actual's entry path and a path suffix's agreement), is included in the
stated frame, which is the accumulated bound and so an invariant through
loops (`Post.compose_at`; stated in
[argument-path spine regions](../FOOTPRINTS.md#argument-path-spine-regions)).
The checker elaborates each step's frame only: a call's signature frame, push's
`ReceiverGrows` frame, an element write's frame (`elemWriteFrame`), a step within
the closed bound. Slot copies and stable reads are provenance steps.

**Transport at a call.**

1. *Instantiation.* The callee's positions are its actuals (`callEnv`);
   each actual is a slot of the caller, renamed (`Post.rename`), and the
   slot's checked provenance relates it to an entry path of the enclosing
   function (`ArgumentPathTracking.Holds`): the slot holds what
   $`(x,p)`$ reads at $`h_0`$.
2. *Paths.* A callee path $`R.f`$ at that slot is the enclosing path
   $`p\,f`$. Transport needs it to read the same value at $`h`$ and
   $`h_0`$: `PathEvidenceOk.kept`, a successful read at $`h`$ reads the same
   at $`h_0`$. For a path through `@stable` fields this agreement is proved
   from the entry world (below); otherwise the path transports to `all`.
3. *`[*]`.* The spine and its cells transport separately. The spine's
   location follows from the path's agreement. The cells need cell
   provenance, `CellsFrom h₀ h v` (every cell the spine lists at $`h`$ was
   listed at $`h_0`$ or lies at or above $`|h_0|`$), or the value-class
   fallback: where the array's contract makes every element a source value,
   each cell is of class `value` (`pathElemsValue`) and transports to
   `cls value`, which a frame stating `values: "any"` covers. Otherwise the
   cells transport to `all`.
4. *Freshness.* A region of a location allocated at or above $`|h_0|`$
   transports to nothing, and freshness is discharged at the location the
   region actually selects: a fresh wrapper can hold an old array, and the
   wrapper's freshness says nothing of that array's spine. Two facts
   differ in what they cover. Transport's `FreshOk` (`Footprints.lean`)
   holds of every own location of a slot (`field`, `fields`, the empty path).
   Spine freshness, `FreshIfSpine` (`FootprintRebase.lean`), holds of the
   spine location alone, where the value has one, and makes only the
   value's spine region rebase to nothing (`RebaseEvidence.fresh`), never
   its own, element-cell or path regions. A regional body tracks spine
   freshness of slots and of a cell's contents
   ([fresh array storage](../FOOTPRINTS.md#fresh-array-storage)); a path's
   spine is fresh only by its own evidence.

The remaining regions:

- `cell b`: a cell's identity is fixed; it transports to itself.
- `inCls r c`: $`r`$'s transport intersected with `cls c`, keeping
  `cls_back`'s disjunct: a location of class $`c`$ in $`h`$ had it in $`h_0`$
  or lies in an earlier entry at `any`.
- *A nested call*: its frame at its actuals, as above. A callee's `cell b`
  is the caller's own capture of $`b`$ only under **module-cell
  agreement**: the module's initialization allocates one cell for $`b`$,
  and every closure of the module captures that cell, an invariant
  preserved by every invocation (captures are fixed at creation) and stated
  by [module composition](../../WORK.md#module-composition). Without that
  agreement, from another module, or where $`b`$ has no resolution,
  `cell b` at change $`c`$ widens to `cls value: c`: a cell holds a source
  value of its contract, never a spine, so its location is of class
  `value`. It never becomes an empty region.
- *A callback call*: the frame its type states, at its actuals. A closure
  is checked at a type whose frame covers its body's, each captured root
  named only through a class key, since the type names its parameters
  alone.
- *A throw*: a call's exceptional edge (to a handler or to the exit) uses
  the callee's frame only where it states `onThrow` (`excPost`); otherwise
  the edge has no bound, and a body stating `onThrow` with such an edge is
  refused. A handler is checked from the heap the throw leaves
  ([exceptional footprints](../SOURCE-ELABORATION.md#exceptional-footprints);
  cited).

**Allocation before a call.** Lifting a call's post from the heap after an
allocation to the heap before it (`Exits.allocStable_of`) holds for a frame
whose regions are read from values that exist before the allocation: own
locations and an empty path's spine are heap-independent, and a class of
an old location is unchanged by allocation. For a frame reading a nonempty
path, prefix allocation alone does not suffice: an actual may be a fresh
object whose field holds an old array. The lifting lemma for general frames
takes checked transport as a premise: each path region's read at the later
heap agrees with its read at the earlier one, or is transported as above.
Its use is `graphRest_invoke`, which allocates the rest pack between the
call's entry and the code's: the frame's paths are read from the receiver
and the fixed actuals, which exist before the pack, and their entry
contracts give the agreement; the pack is the call's own allocation. The
same transport is required on the exceptional exit.

**The entry world.** A stable path's agreement comes from the world of the
invocation's entry. The regional graph proof fixes the entry data
$`N, W_0, h_0`$ and the entry environment with `HeapOk N W₀ h₀`, and at a
node with budget $`n`$ and world $`W`$ carries

```text
n ≤ N        WExt (trunc n … W₀) W
```

as semantic proof parameters (no wire field): the simulation theorem
carries them beside `BoundState`, `bounded_step` receives the next world
and the extension `state_progress` supplies, and extensions compose through
truncation. A zero budget is the step-indexed structure's trivial case.
Passing the world is not enough: `read_stable` needs `StablePath W₀ …`,
while a stable-field check at a node (`stableField_path`) gives a witness in
the current world. The witness comes from the entry contract instead:

- each declared path's traversed fields are checked against the entry
  parameter's contract, and for each successful entry prefix that check
  gives the next field's stable contract in $`W_0`$;
- a read of a tracked slot (**the stable-read node rule**) uses the slot's
  equality with the entry prefix's value, transfers that stable witness to
  the node's world by the extension, and applies `read_stable`, extending
  the slot's path by the field;
- copies, joins and handlers keep the checked provenance mappings; an
  absent optional field gives no successful extension.

A stable-field check of the current context alone never extends a path.

**Keeping a current fact.** A fact held before a call is kept by one
pipeline:

```text
instantiated frame + checked separation
    → local observation bounds
    → IndexFacts monotonicity
    → keptIndicesWith / effectKept
```

The callee's frame at the call's actuals, with the caller's separation
knowledge $`K`$, decides which observations survive: each index term reads
a spine at a root and path, and the pipeline obtains a spine bound **per
slot**, the local observation bound `first s "[]"` of `keptIndicesWith`
(`FirstKept`); the global `Changes.spine` of a closed footprint is the
constant instance. For a regional frame a slot's spine location is kept
where $`K`$ separates it from the spine every region selects at the call:
the frame check (`frameKeeps`) asks the one disjointness check of $`K`$
(`knowledgeQuery`) of each entry of the frame against the fact's support. $`K`$ is the caller's knowledge, and separation
enters it from checked sources only, as its index facts: a region fact
`apart` (`RegionsApart`; `region-alloc`, `region-write`), and a spine
separation `x.p !== y.q` (`IndexFact.spineApart`, read as `SpineApart`;
[spine separation](../ARITHMETIC.md#spine-separation)), stated by a
precondition, derived through read links from a region fact or a
separation of slots (`store-apart-links`, `spineFollows_sound`), restated
through read links where a slot leaves the knowledge (`restateSpines`), and
kept across a call where each path is at most one `@stable` field
(`stableFirst`, `stableFirst_frame`). No separation table is kept beside
the knowledge. A length observation is kept where its path is preserved and
its spine's change is `keep` (or an independently proved
length-preserving promise) for an equality, or `grow` for the lower-bound
uses the coefficient-sensitive monotonicity rules admit. Length growth is
not density: the arithmetic `SpineChange.grow` alone keeps no dense prefix
(the footprint's `Change.grow` does), and quantified
element facts keep their spine and cell obligations. `effectKept` consumes
the instantiated frame's guarantee, and `FirstKept`, views and the native
relational promises (`receiverGrows`, `elementWrite`) supply observation
evidence to the same pipeline; there is no second caller-preservation
decision.

In

```ts
function shrink(xs: number[]): Modifies<{ values: "any"; "xs[*]": "any" }, void> { xs.pop(); }
function f(): number { const xs = [1]; shrink(xs); return xs[0]!; }
```

`xs` is fresh relative to `f`'s entry, so `shrink`'s change is within any
frame of `f`, but the fact $`0<|xs|`$, support `field xs spine: grow`
(`grow` keeps a dense prefix and so a lower bound, never an exact length),
is not kept: it meets `path 0 [] spine: any` and no separation refutes it.
Separation is the only refutation: a spine separation or a region fact of
$`K`$.

**Natives.** A native's frame is its own steps' footprint joined with the
frame of every callback and conversion it may invoke. The native rows hold
on normal return only. `array_native_post` gives `[spine x: grow, cls value: any]`
and `array_native_post_any` the same at `any` (proved): an element write
may change any value-class location. On normal return `push`'s
`ReceiverGrows` with `ReceiverAppends` gives the narrower
`path 0 [] spine: grow` (conjectured; a lemma of O6), where its footprint
row is the global $`\{\mathsf{any},\mathsf{grow}\}`$. A row stating
`"this[*]"` needs a theorem from a narrower audited premise (the native
changes only its spine and the cells its spine lists in $`h_0`$, and
allocates the rest) with `Arr.Within`: `{ values: "any"; spines: "grow" }`
for `push`, `unshift` and `sort`'s writeback (`unshift` overwrites present
cells), `"any"` for `pop`, `shift`, `reverse` and `splice`.

## 5. Generality

The general object is the regional `Footprint` with `Post`: a closed
footprint, the receiver flags, chain1's regions, native rows and module
caches are footprints of it (§3). "Stable for many operations" is the
existing support judgment: a fact states its support once, and every
operation whose frame passes `stable K S Φ` keeps it. A callback using only
operations stable for a structure is effect-free for its facts by `stable`
at its type's frame.

- **Separation preconditions**: atoms of the clause language, `apart(P, Q)`
  (spines and cells, `RegionsApart`; conjectured) and `P !== Q` of two
  arrays (spines, `SpineApart`, the standard disequality: an array's
  identity is its spine location; proved:
  [spine separation](../ARITHMETIC.md#spine-separation)); the first gives
  the second. Each enters `Effect.pre` and the unit's entry knowledge; a
  call establishes it from its knowledge (`call-requires`,
  `store-apart-links`). `P !== Q` is refused where either side may be a
  typed array, whose views may share one buffer, or is no array; `===` of
  references has no form.
- **Frame variables**, effect polymorphism over callbacks ("modifies what
  `f` modifies"), are not expressible: a frame is closed, and a wrapper
  passing its callback's frame through states a bound covering every
  callback it admits. They are deferred; they need closure packaging (a
  callback's frame including its captured roots), substitution at the
  wrapper's call, and both-exit guarantees. The separated captured-output
  accumulation of
  [keeping contract facts across calls](keeping-contract-facts-across-calls.md#certifying-helpers-natives-and-callbacks)
  (`onLine` appending to a captured array) is not met: no closed callback
  frame states it.

## 6. The examples

### 6.1 The central example

```ts
type Runs = { /** @stable */ readonly openBrackets: number[] };
function readRuns(runs: Runs): Modifies<{ values: "any"; "runs.openBrackets[*]": "any" }, void> {
  runs.openBrackets.splice(0, 1);
}
/** @requires flags !== runs.openBrackets */
function measure(flags: number[], runs: Runs): number {
  let sum = 0;
  for (let i = 0; i < flags.length; i++) { readRuns(runs); sum += flags[i]!; }
  return sum;
}
export function caller(flags: number[]): number {
  const runs: Runs = { openBrackets: [] };
  return measure(flags, runs);
}
```

`splice` changes its receiver's spine, inside `path 0 [openBrackets] spine`,
and value-class locations (`array_native_post_any`; its frame rebased by the
step-frame rule, `callStep_ok`; proved), on normal return. `measure`
keeps $`i<|\mathit{flags}|`$ across the call by the frame check (`frameKeeps`): the
frame's closed bound keeps spines, and the precondition's spine separation
places `flags`'s spine outside the path's region, kept along the loop
since `openBrackets` is stable (`stable-first`); `values: "any"` changes no
spine. `caller` establishes the separation: the literal's `[]` is apart from
`flags` (`region-alloc`), read through the field's link
(`store-apart-links`, `restateSpines`). Proved: the case
`stated-argument-path` verifies all four units, and `stated-local-runs`
the loop with the record allocated in the looping function.
`measure(xs, { openBrackets: xs })` with `xs = [1, 2, 3]` reads `xs[1]` as
`undefined` and returns `NaN` under Node (run 2026-11-09); that call is
refused at its precondition (`invalid-stated-alias`).

### 6.2 Pretext's script runs (`tscert-bounds`, `src/prepare.ts`)

Read from the code at `tscert-bounds` (conjectured until the producer
proposes it): `readScriptRuns(runs, …)` reads `runs.openBrackets` once at
entry, then splices it, pushes onto it and writes its elements at computed
indices; writes `runs.read` and `runs.scripts`; and calls
`getScriptFactsAt`, whose `getScriptFacts` evaluates
`scriptClasses ??= unpackClasses(…)` and calls `getClass`. With the
step frames of [the step-frame rule](../FOOTPRINTS.md#argument-path-spine-regions)
its frame on normal return is

```ts
Modifies<{ values: "any"; "runs.openBrackets[*]": "any" }, void>
```

joined with `unpackClasses`'s and `getClass`'s frames. `push` and the
element writes need no global `spines: "grow"`: `push`'s step frame is the
one `ReceiverGrows` gives (its receiver's spine alone), an element write's
is the written array's spine and the cells it lists (`elemWriteFrame`), and
both rebase into `"runs.openBrackets[*]"` through the destructured slot's
provenance. `values: "any"` covers `"cell(scriptClasses)": "init"` and the
two field writes, which then add no precision. None of the native rows states `onThrow`, so the frame holds
on normal return only; `measureAnalysis` catches nothing, so its facts
need only normal edges. `spaceSharesScriptRun` adds `hasProperty`'s frame,
and `getUnspacedGraphemes` `findGraphemeEnds`'s and its fresh
`Int32Array`'s and fresh `unspaced` array's; each is its body's transitive
frame, the imports' at their certified or stated signatures. At
`runs = null` the paths read nothing.

`measureAnalysis` allocates the runs:
`const scriptRuns: ScriptRuns = { read: 0, scripts: ANY_SCRIPT, openBrackets: [] }`.
The literal `[]` is apart from every older array slot (`region-alloc`;
cited), so the record's allocation gives the spine separation
`scriptRuns.openBrackets !== flags`, and alike of `starts` and `texts`
(`store-apart-links`, `restateSpines`;
[spine separation](../ARITHMETIC.md#spine-separation); proved, as
`stated-local-runs` shows). A loop fact on
those arrays' lengths, support at `grow`, is then kept: `spines: "grow"`
tolerates it, `values: "any"` misses spines, the path region is apart, the
cells are value-class. The stable link from `scriptRuns` to its array is
`/** @stable */` on `openBrackets`, since the loop's other calls state
`values: "any"`, which covers the field
([argument-path spine regions](../FOOTPRINTS.md#argument-path-spine-regions);
cited). It is the one source change this separation needs.

The loop's facts are kept only if the complete joined summaries of the
helpers it calls change the protected spines (those of `flags`, `starts`
and `texts`) at `grow` or less. Read from the code at `tscert-bounds`
(conjectured), each helper's frame meets it:

- `readScriptRuns`: `push`, `splice` and element writes, each at the apart
  `"runs.openBrackets[*]"` (the writes' cells value class), the fields
  `read` and `scripts` (value class).
- `getScriptFacts`, `unpackClasses`, `unpackClassRuns`, `getClass`: the
  cells `scriptClasses`, `classRuns`, `classRemaps` at `init`; writes and
  `fill` on typed arrays they allocate, discharged by freshness.
- `hasProperty`: the cell `bmpProperties` at `init`, element writes on that
  `Uint16Array`, `astralProperties.set`, and `lazyRegExp`'s closure, its
  cell `built` at `init` and `RegExp.prototype.test`.
- `findGraphemeEnds`: the field of the record `graphemeRules` and
  `getBreakRules`'s `breakRules` (value class), the typed arrays
  `parseGraphemeRules` allocates, element writes on `ends`, an `Int32Array`
  its caller allocates.
- `getUnspacedGraphemes`: the frames of `findGraphemeEnds` and
  `readScriptRuns`, and `push` onto its fresh `unspaced`.

Unverified: the producer's summaries of these bodies, Lean-checked, and
the native rows these frames rest on (`Map.prototype.set` with its table
among the map's own locations, §6.4; `RegExp.prototype.test`; typed
arrays' element writes, `fill` and `subarray`), each changing no spine
beyond `grow`.

Observed (TScert a22e0866, pretext `tscert-bounds` aaa11c50 with the three
frames stated, 2026-11-09): each frame is refused at its body's regional
check, at a call of a helper whose effect is wider than the frame.
`readScriptRuns` and `spaceSharesScriptRun` at `getScriptFactsAt`: stated
`{ values: "any" }`, `getScriptFactsAt` verifies over `getScriptFacts`,
which is refused at `unpackClasses` (stated alike, refused at
`unpackTable`, and `unpackClassRuns` at `index.fill` of a `Uint16Array` it
allocates). With `getScriptFactsAt` read at that frame, `readScriptRuns`
verifies, and `spaceSharesScriptRun` is refused next at `hasProperty`,
which writes the cached `Uint16Array` `bmpProperties` holds.
`getUnspacedGraphemes` at `(unspaced ??= []).push(g)`, a push onto an
array allocated in the body, whose spine the step-frame rule rebases to
`all`: a selected location's freshness is not tracked by the regional
check. With spine freshness of slots and cells
([fresh array storage](../FOOTPRINTS.md#fresh-array-storage)) and a local
written inside an expression held in a slot
([slot or cell](../SOURCE-ELABORATION.md#slot-or-cell)), observed on the
same sources (TScert fb3e1fd5, 2026-11-09): `unspaced` is a slot, fresh
across the loop's call of `readScriptRuns`, and `getUnspacedGraphemes` is
refused first at its call of `getScriptFacts` (refused as above) and next
at `findGraphemeEnds`, which writes the `Int32Array` `ends`; with those two
calls replaced in a copy, it verifies. `readScriptRuns` and
`spaceSharesScriptRun` are refused at `getScriptFactsAt` as above. `measureAnalysis`, with the frames read at their signatures and
`0 <= from && from <= to` added to its main loop's invariant, keeps
`to <= analysis.flags.length` through that loop, and loses it across its
call of `addKanaKerning`, which states no frame.

### 6.3 Class methods' effects ([method-effects.md](method-effects.md))

A method's `Modifies` is its frame; D1 (a) holds as decided, location keys
one more part of the statement, certified by the same rules and compared
by the coverage of O8. D5's code is admitted as written with
`Modifies<{ "this.typeParamScopes[*]": "any" }, T>` on a stable field. D6
compares an override's frame with its base's by that coverage.

### 6.4 Module caches ([keeping-contract-facts-across-calls.md](keeping-contract-facts-across-calls.md))

`getEngineProfile`'s `cachedEngineProfile ??= build()` is
`Modifies<{ "cell(cachedEngineProfile)": "init" }, EngineProfile>` joined with
`build`'s frame. A caller collects these transitively, or widens them
(`values: "init"` covers every cell at once). From another module a cell
is the widened class region (§4). A write to an object reached through a
cache needs its own key. `Map.set` is `"this.*": "scalar"` where the model
places the map's table among the receiver's own locations.

### 6.5 Footprints ([FOOTPRINTS.md](../FOOTPRINTS.md))

- **Value and spine classes**: `values` and `spines`.
- **Fresh array storage**: freshness discharges the enclosing obligation
  (§4; `FreshOk`, `Closed.HoldsOn.below_fresh`; cited); a result's
  freshness is `Fresh<T>` (§2.1).
- **Element writes**: `o[k] = v` is within
  `"o[*]": { values: "any"; spines: "grow" }` (`spines: "keep"` at a
  required position) once its write is proved confined to the spine's
  cells; without that proof it is the closed
  `{ values: "any"; spines: "grow" }`
  ([element writes](../FOOTPRINTS.md#element-writes); cited).

## 7. Stating effects to save module runs

Conjectured (the owner's expectation, unmeasured): a caller in another file
that reads an import at its written effect needs no analysis of the
import's module, so a stated export makes checking its importers cheaper.
The parser lowers every module the checked file imports a function
from, transitively ([certified imports](../SOURCE-CONTRACTS.md#certified-imports)),
so a stated import saves the module's run only where the parser also
leaves out a module none of whose imports is read qualified. The
measurement that settles it: on pretext at `tscert-bounds`, with the
helpers `prepare.ts` imports (`unpackClasses`, `getClass`, `hasProperty`,
`findGraphemeEnds`) stated and not, the stage time per file and the stages
replayed and executed after a body-only edit of an imported module
(`invocations.jsonl`), with the verified function count unchanged.

## 8. Lean obligations

Paths relative to `lean/Verification/`; "chain1" names a file of branch
`chain1-argument-regions`.

- **O1 Regions and composition.** `Region.path`, `pathFields`, `pathCells`,
  `cell`, `inCls`: `mem`, `Region.sub`, and `transport` with §4's premises
  and the earlier-`any` disjunct of `transport_sound`; `Post.compose` over
  them, the only composition. A call's frame instantiated at its actuals
  and renamed to the caller's slots; stable-path agreement as
  `PathEvidenceOk.kept`; `[*]`'s spine and cells transported separately
  (`CellsFrom` or `pathElemsValue`); freshness at the selected location.
  Prefix lifting for general frames requires checked transport, proved for
  `graphRest_invoke`'s rest pack and on the exceptional exit;
  `Exits.allocStable_of` covers frames whose regions read the heap at the
  location alone (`Region.atLocation`). Chain1's `ArgumentSpineRegionsWithin` and its `.trans`,
  `.nested`, `.receiver`, `frame_length` become lemmas of `Post` at
  `path _ _ spine`.
- **O2 Effect.** One authoritative frame; `within e r args` as `Post` of
  it at `callEnv r args`, `excPost` with the same actuals; closed bounds,
  receiver modes and argument spine regions as its constructors. §3's
  translations proved equal to `within` as defined, `receiverFields` first, and
  `StoresApartWithin` equal to its class entries plus argument-spine
  entries. Normal and exceptional application, padding, variadics,
  coverage, subtyping, `meet` and certification read it; the closed
  approximation for conservative checks has a proved weakening.
- **O3 Cell provenance.** A relation `CellsFrom h₀ h x p` and its proof for
  primitive writes, native steps and composition, on both exits; the
  `cells` fallback where it is missing.
- **O4 Module cells.** Module-cell agreement as an invariant of the module
  environment, within module composition; the widening to `cls value`
  where it is not established.
- **O5 Callee check.** Chain1's provenance table and graph bound
  (`ArgumentPathTracking.lean`, `ArgumentRegionGraph.lean`,
  `ArgumentRegionCertificates.lean`) with node cases for a field write at
  a `path`/`pathFields` entry, an element write at `pathCells`, a cell write,
  a nested call and a callback call, on both exits. The entry world
  ($`n\le N`$, `WExt (trunc n … W₀) W`) threaded through the simulation
  beside `BoundState`; entry-path contract checking of each declared
  path's traversed fields and its soundness; the stable-read node rule;
  preservation through every edge and handler. The copy and receiver-call
  rules are instances with the extra premises unused.
- **O6 Natives.** `push`'s narrower normal-return frame from
  `ReceiverGrows` and `ReceiverAppends`; the confinement theorem of §4
  from the narrower premise and `Arr.Within`.
- **O7 Separation and preservation.** The knowledge's separation facts
  for the new regions: the region fact `apart` and the spine separation
  `IndexFact.spineApart` (`PathSpinesApart`, `SpineApart` for two arrays),
  with the element-class premise for `pathCells`; `apart` and `P !== Q` in
  `Effect.pre`, the unit's entry knowledge and `call-requires`. Proved for
  spine regions: `spineFollows_sound` (`store-apart-links`),
  `restateSpines_holds`, `stableFirst_frame` (`stable-first`),
  `knowledgeQuery_sound` (a region's spine separated by a region fact or a
  spine separation) and `effectKept_holds` consuming the instantiated frame. The preservation
  pipeline of §4 beyond spine regions: local spine bounds per root and path
  for `pathCells` and cells, term growth, and the quantified lifting.
- **O8 Coverage.** `Footprint.le` with the extended `Region.sub`, sound
  against `Post` under `ClassOk`, on both exits; used by `Effect.covers`,
  subtyping and D6.
- **O9 Acceptance.** `checkUnitJson_safe` keeps its premise and gains, for
  a unit stating a frame, that its runs meet it, beside
  `checkRequests_footprint_at`. The `FunctionPlan` to `CertifiedPlan`
  conversion is unchanged.
- **O10 Freshness.** A body stating `Fresh<T>` runs the compositional
  check with `ret`, and `checkRequests_stated_at` gains `FreshAt` of the
  entry heap's length on normal return over its full domain, at every
  position of §2.1: a declaration, a method, a closure, a function a
  module binding holds, and a value introduced at a function type in a
  parameter, a field or a returned closure. Subtyping keeps `fresh` only
  from a fresh source (`Effect.covers`); the export's certified signature
  carries it to importers; acceptance (O9) includes it. `freshObject`,
  `appends` and `writes` stay fields of audited contracts.
- **Wire.** `CallEffect` and the Fragment's `stated` carry the frame's
  entries and `fresh`; decoders require them field by field.

## 9. Trust

A statement on a program definition, `Fresh<T>` included, is certified
from its code; an imported one is read under the import
assumption. A statement in a declaration file or a package is an audited
contract, pinned and reviewed by the owner (§2), and a trust-surface item;
`freshObject`, `appends` and `writes` are fields of such contracts only. A
regional native row rests on a narrower audited premise than the closed
rows (its changes confined to its spine and the cells its spine lists at
entry), reviewed with O6. A `@stable` field of a value external code
builds needs the checked boundary or explicit contract
[records](../POSITIVE-TYPES.md#records) states.

## 10. Cases

Positive: `stated-argument-path` (§6.1, with `measure` and its caller),
`stated-local-runs` (runs allocated in the looping function), `stated-module-cache` (a `??=` cache
keeping a fact elsewhere), `stated-callback-frame` (a callback type stating
a frame, called in a loop), `stated-package-contract` (a pinned statement
in a package's declaration file), `stated-fresh` (a builder stating
`Fresh<number[]>` and no frame, its result's length kept by a caller
across a call growing another array), `stated-fresh-callback` (a builder
passed at a parameter typed `() => Modifies<P, Fresh<number[]>>`, and one
a method states), `stated-cell-reserved` (a cache in a binding named
`values`, stated `"cell(values)": "init"`).

Negative, each run under Node: `invalid-stated-alias` (§6.1's caller
passing one array as both sides, refused at the precondition, `NaN`), `invalid-stated-fresh-shrink` (§4's `f`),
`invalid-stated-unstated-write`, `invalid-stated-path-reassigned` (a
traversed field without `@stable`, reassigned to the counted array between
calls), `invalid-stated-throw` (a splice before a throw a caller catches,
at a frame claiming `onThrow`), `invalid-stated-default-root`,
`invalid-stated-fresh-input` (a function returning its input under
`Fresh<T>`), `invalid-stated-fresh-closure` (a closure returning a
captured array, passed at a parameter type stating `Fresh`), and an
unpinned statement in a declaration file. Refused at the reader:
`Modifies<{ values: "any"; spines: "any" }, T>`; `Fresh` on a type of no
array, outside a result, and as `Fresh<Modifies<P, T>>`.

Migration controls, each with its outcome: refused at the reader, the old
spelling `{ value: …; store: … }` in a module binding neither name and in
one binding `value` and `store`, a bare key naming a module binding
(`{ values: "any"; scriptClasses: "init" }`), the index signature's
malformed values (`"cell(b)": true`, `"cell(b)": undefined`, a class map
with an unknown member, `{ values: "any"; other: "any" }`), and an
audited overlay entry pinning a statement in the old spelling; read as
those bindings, the reserved names written as cells (`"cell(values)"`,
`"cell(spines)"`, `"cell(onThrow)"`), each refused where no such binding
exists; read as an ordinary type, a lookalike `Modifies` or `Fresh`
declared outside `tools/resolvable.d.ts` (`invalid-method-effect-lookalike`).

Forged controls (`pipeline/test.mts`): a frame narrower than the body's
writes; `apart` or `!==` forged at a call that cannot establish it
(`!==`: a separation forged at a caller's entry, and a fact forged across a
frame that may change its array's spine, `pipeline/test.mts`);
an entry rooted at another position; a `cell` naming a same-named binding
of another module, and one substituted exactly without agreement; a
`pathCells` transported to `cls value` without the element-class premise;
both receiver flags translated independently; a captured root's write
claimed within a callback type's parameter keys; a normal-only nested
summary on a path that throws to the exit, and one caught by a handler; a
function returning its input, its claims forged to carry `fresh`, as a
declaration, a method, a closure and a value at a function type; an
import's signature forged to carry `fresh` its module's run did not
certify; a non-fresh function's value accepted at a `Fresh` function type
by a forged subtyping step; an
`unshift` row claiming `"this[*]": "grow"`; a `sort` row omitting its
comparator's frame; `appends` and `freshObject` claimed of a program
definition; a coverage claim dropping `onThrow`.

## 11. Decisions and open questions

Decisions:

- **One language.** The regional `Footprint` read by `Post`; the frame
  replaces the three flags; the relational promises stay separate fields.
- **One written form.** `Modifies<P, T>`, $`P`$ one map from class keys
  and location keys to changes, and `Fresh<T>`, both read by
  `statedResult`; no JSDoc spelling; preconditions in `@requires`.
- **Cells keyed `cell(b)`**, so every binding is nameable and a bare key
  is never a cell.
- **The change is part of each entry**, beyond a classic modifies set, so
  that `stable` keeps facts across monotone changes.
- **Promises outside the frame**: `fresh` as `Fresh<T>` at every
  signature position; `freshObject`, `appends` and `writes` in audited
  contracts.
- **Optional where a body is visible**, certified from it whole; an
  audited, pinned contract where none is.
- **Refused only without a guarantee**: both class keys at `"any"`.
- **`onThrow` as written**, normal return otherwise.
- **`[*]` is spine and cells**; the spine-only region serves translations.
- **`@stable` on traversed fields**; the final field need not be.
- **Module cells**: exact under agreement, the class region otherwise.
- **Cell provenance**: a checked local obligation, the class fallback
  without it.
- **Spine separation is `P !== Q`** of two arrays, read as `SpineApart`;
  a typed array is refused, and `apart(P, Q)` keeps its name.
- **One separation source**: the knowledge's index facts (region facts and
  spine separations), each established or restated by a checked rule;
  the frame check reads them through `knowledgeQuery`, over the
  entries of the frame, and a separation
  through a field is kept across a call by the field's stability
  (`stable-first`), the one keep rule of a field's location across a call.
- **A frame with regions on the claims' `CallEffect`**: `regions` beside
  the closed bound, present where nonempty; every other reading of the
  call's change is the coarse bound `top`.
- **One migration**: `Within` and `Footprint` removed in the change that
  adds `Modifies` (§3.1).
- **One step rule**: the regional check accepts a node by the step-frame
  rule alone (§4); push's and an element write's frames are proved from
  `ReceiverGrows` and the strengthened write cores, adding no trust. The
  spine of a receiver that `ReceiverGrows` names is at `any` in its step
  frame, which is all a region needs; its `grow` change, which would need
  `ReceiverAppends`'s freshness of the appended cells, is not read.
- **Conditional entry witnesses**: a traversed field is checked on the
  alternatives a read succeeds on (`null` and `undefined` read none), and a
  path whose entry value has no such field selects no spine.

Expressiveness limits of this language:

- **Effect polymorphism** over callbacks ("modifies what `f` modifies")
  has no form (§5).
- **Relational promises in program code**: `freshObject`, `appends` and
  `writes` have no certifying rule, so a program function states none.
- **The spine-only region** `path x p spine` has no written key: `R[*]`
  adds the spine's cells too (§3).

Open:

- **Q1.** Cell provenance across a spine change at `any` (`splice`,
  `pop`) beyond the native steps `Arr.Within` covers.
- **Q2.** Frame variables, for the captured-output accumulation of §5.
- **Q3.** Whether stated imports save module runs (§7).
