# Footprints: tolerant frames and heap preservation

A construct or assertion may depend on heap facts surviving across arbitrary steps or callbacks (for example, `Array.prototype.map` relies on its receiver spine staying dense between callback invocations). TScert's framing mechanism (*Tolerant frames*, [REFERENCES.md](REFERENCES.md#the-tolerant-frames-note)) has four components:

1. **The fact and its support**: the heap regions the fact reads and the maximum change each region tolerates.
2. **Changes and footprints**: a chain of reflexive-transitive location transitions over regions and location categories.
3. **Separation and respect**: a sound separation query checking whether a step's effect respects a fact's support.
4. **Checked body contracts**: node-by-node certification that a function or callback body stays within its declared closed or regional footprint on normal and exceptional exits.

Each claim is labeled **proved** (with its Lean theorem), **audited** ([native footprints](SOURCE-CONTRACTS.md#native-footprints)), or **model-only** (proved over specification steps in `FootprintNatives.lean`, outside the CLI acceptance theorem).

## The fact

Storage contracts in a world are persistent, so well-typed writes preserve type safety, while auxiliary heap properties such as array density can be invalidated by mutations. `Array.prototype.map` captures the receiver's length once and skips absent indices ([ECMA-262](REFERENCES.md#ecma-262)), so its result is dense only when every index below `n` remains present between callbacks:

```math
D_n\,ls \iff n \le |ls| \land \forall i < n.\; ls[i] \ne \mathsf{none}.
```

The density predicate `Dense` reads only the array's spine location (`dense_support`, `dense_class` in `Semantics/Framing/FootprintStability.lean`).

## Changes and footprints

A **change** (`Footprints.Change`) is a reflexive, transitive relation on a location's contents parameterized by the initial heap length $`b`$. Writing $`\mathrm{init}(v,v')`$ for $`v\in\{\mathsf{null},\mathsf{undefined}\}`$ with $`v'`$ not a spine, and $`\mathrm{scalar}(v,v')`$ for $`v`$ neither object nor spine with $`v'`$ not a spine:

```math
\begin{aligned}
\mathsf{keep}_b(v, v') &\iff v' = v,\\
\mathsf{init}_b(v, v') &\iff v' = v \lor \mathrm{init}(v, v'),\\
\mathsf{scalar}_b(v, v') &\iff v' = v \lor \mathrm{scalar}(v, v'),\\
\mathsf{extend}_b(v, v') &\iff v' = v \lor \mathrm{scalar}(v, v') \lor \bigl(v = \mathsf{arr}\,ls \land v' = \mathsf{arr}(ls \mathbin{+\!\!+} m) \land (\forall l.\ \mathsf{some}\,l \in m \to b \le l) \land (|ls| \le 2^{32}-1 \to |ls \mathbin{+\!\!+} m| \le 2^{32}-1)\bigr),\\
\mathsf{grow}_b(v, v') &\iff v' = v \lor \mathrm{scalar}(v, v') \lor \bigl(v = \mathsf{arr}\,ls \land v' = \mathsf{arr}\,ls' \land (\forall n.\ D_n\,ls \to D_n\,ls') \land (\forall l.\ \mathsf{some}\,l \in ls' \to \mathsf{some}\,l \in ls \lor b \le l)\\
&\qquad \land |ls| \le |ls'| \land (|ls| \le 2^{32}-1 \to |ls'| \le 2^{32}-1)\bigr),\\
\mathsf{any}_b(v, v') &\iff \top.
\end{aligned}
```

Changes form the total chain $`\mathsf{keep} \sqsubseteq \mathsf{init} \sqsubseteq \mathsf{scalar} \sqsubseteq \mathsf{extend} \sqsubseteq \mathsf{grow} \sqsubseteq \mathsf{any}`$ (proved: `Change.Holds.refl`, `.mono`, `.trans`, `Change.extend_le_grow`). Every change below `any` preserves objects (`object_kept`); `keep` and `init` preserve non-nullish values (`defined_kept`); `init` and `scalar` act as `keep` on spines (`init_spine`, `scalar_spine`); `extend` preserves existing array entries and view spines (`extend_entry`, `extend_view`).

**Regions** (`Footprints.Region` in `Semantics/Footprints/Footprints.lean`) select sets of heap locations relative to an environment $`\rho`$ and heap $`h`$:

| Region constructor | Selected locations |
| --- | --- |
| `field x k` | own property location $`\rho(x).k`$ |
| `fields x` | all own property locations of $`\rho(x)`$ |
| `cells x` | element cell locations listed by the array spine of $`\rho(x)`$ |
| `cls S` | all locations whose contents category (`contentsCategory`) belongs to selector $`S \subseteq \{\mathsf{values}, \mathsf{arrays}, \mathsf{views}\}`$ |
| `all` | every allocated location |
| `path x p k` | own property location $`k`$ of the object reached by field path $`p`$ from $`\rho(x)`$ |
| `pathFields x p` | all own property locations of the object reached by path $`p`$ from $`\rho(x)`$ |
| `pathCells x p` | element cell locations of the array spine reached by path $`p`$ from $`\rho(x)`$ |
| `spine x p` | the spine location reached by path $`p`$ from $`\rho(x)`$ |
| `elemSpines x p` | the spine locations of nested array elements stored inside the array reached by path $`p`$ from $`\rho(x)`$ |

On a well-formed heap, `contentsCategory` matches the location's world role (`Shaped.category`). Selector inclusion and disjointness lift to class regions (`class_subset_sound`, `class_disjoint_sound`).

**Footprints and closed footprints.** A footprint $`\Phi`$ is a finite list of region–change entries $`(r, \delta)`$. A **closed footprint** $`\Phi = \{\mathsf{values}{:}\,\delta_v,\ \mathsf{arrays}{:}\,\delta_a,\ \mathsf{views}{:}\,\delta_w\}`$ (`Footprints.Closed`) bounds each category uniformly (`Closed.normal`, `Closed.holds_iff`):

```math
\Phi.\mathrm{Holds}(h, h') \iff |h| \le |h'| \land \forall l < |h|.\; \delta_{\mathrm{class}(h[l]),\,|h|}(h[l], h'[l]).
```

The empty footprint (all `keep`) is heap preservation (`Closed.holds_empty`); $`\top`$ (all `any`) is heap growth (`Closed.holds_top`, `Closed.top_safe`). Componentwise normalized order coincides with semantic inclusion (`closed_order_exact`). Every footprint implies its closed over-approximation (`Footprint.close_sound`), and class-only footprints have exact closed forms (`Footprint.closed?_sound`).

**Call effects (`EffectSignatures.Effect`).** A callable or constructor signature carries an `Effect` (`Semantics/Exits/EffectSignatures.lean`):

- `exits : Exits ExitSchema`: paired normal and exceptional exit specifications (`ExitSchema = { frame : Footprint, ensures : List Formula }`);
- `promise : Option TypePromise`: optional type-guard or assertion-function promise;
- `requires : Option ElemPred`: optional receiver element-kind precondition;
- `pre : List IndexFact`: optional index-fact preconditions at call positions.

Signature effect coverage (`Effect.covers_sound`) checks normal/exceptional exit inclusion, promise compatibility, weaker preconditions, and stronger postconditions. Two signatures of one callable meet via exit conjunction (`Exits.meet`). The wire encoding is in [REQUEST-PROTOCOL.md](REQUEST-PROTOCOL.md#the-serialized-effect).

## Support and respect

A footprint $`S`$ **supports** an assertion $`P`$ in context $`C`$ (`Footprints.Supports`) when, for every transition $`h \to h'`$ meeting $`C`$, $`P(h)`$ and every location in each $`(r{:}\,\delta)\in S`$ changing within $`\delta`$ imply $`P(h')`$. Invariant assertions have empty support (`Supports.of_invariant`); supports compose over conjunction and disjunction (`Supports.and`, `Supports.or`).

A **separation query** $`q`$ is **sound** at $`(\rho, h)`$ (`SepQuery.Sound`) when $`q(r, r')`$ implies $`r`$ and $`r'`$ share no allocated location of $`h`$. An effect $`\Phi`$ **respects** $`S`$ under $`q`$ (`respects`) when:

```math
\forall (r{:}\,\delta) \in S.\; \forall (r'{:}\,\gamma) \in \Phi.\quad \gamma \sqsubseteq \delta \;\lor\; q(r, r').
```

**Theorem (Tolerant Frame, proved: `respect_sound`, `frame_step`, `frame_box`).** If $`S`$ supports $`P`$ in $`C`$, $`\Phi`$ respects $`S`$ under a sound query $`q`$, and an admissible transition $`h \to h'`$ satisfies $`C`$ and $`\mathrm{Post}(\Phi)`$, then $`P(h) \implies P(h')`$.

Two extreme instances simplify common steps:
- **Empty support (`frame_nil`, `frame_run_top`, `heapFree_frame`):** environment-only assertions (`Knowledge.heapFree`: immutable value predicates, alias links, `HeapSeparation`, environment-only `IndexFact`s, and facts reading only `@stable` keys) survive every admissible step, including throws (`ControlFlow.handlerFacts`).
- **Empty effect (`respects_empty`, `knowledge_frame_empty`):** every knowledge atom is supported by `Closed.empty`, so inspections, allocations, and heap-preserving calls keep all facts on normal return.

### Supports of index facts

In a **read context** $`c`$ (`ReadContext`, tracking slot keys kept stable by the transition), a field path $`x.f_1\ldots f_n`$ has support (`pathReads`, proved `pathReads_sound`):

```math
\mathrm{reads}_c^{\lambda}(x.f_1\ldots f_n) = \{\,x.f_1\ldots f_{i-1}.f_i : (i < n\ ?\ \mathsf{grow} : \lambda) \mid 1 \le i \le n,\ \lnot(i = 1 \land c.\mathrm{stable}(x, f_1))\,\}.
```

A linear term's support (`Term.support`, proved `Term.support_sound`) is empty for `old(t)` entry terms; otherwise $`\mathrm{reads}_c^{\lambda}`$ with $`\lambda=\mathsf{init}`$ for numeric/string-length endpoints and $`\lambda=\mathsf{grow}`$ for object endpoints, plus the array spine location at $`\delta \in \{\mathsf{keep}, \mathsf{grow}\}`$ for array lengths (a typed-array length is part of its descriptor and reads no heap past its path). In $`\sum_t a_t\,t \le d`$, terms with $`a_t \le 0`$ tolerate spine `grow` and others require `keep` (`linearSupport_supports`).

Each `IndexFact` produces a checked `FactSupport` (`IndexFact.produceSupport`, `FactSupport.check_sound`, `IndexFact.support?_supports` in `Semantics/Framing/Survival.lean`):
- slots-only facts: empty support;
- `length` / `bound`: spine at `keep` / `grow`;
- `either` / `guarded`: union of sub-supports (plus guard path reads at `keep`);
- `spineApart` / `apart`: both paths' reads / spine locations at `keep`;
- `every` (without element-field projections): path reads at `grow`, spine at `keep`, value cells at `init`, plus bound/body term supports;
- `atIndex`: array path reads at `grow`, spine at `keep`, `pathCells` at `init` (unguarded) or `keep` (guarded), index/free supports at `keep`, plus `elemSpines` at `keep` when projecting nested element lengths.

`IndexFact.keeps` checks respect against the produced support (proved: `IndexFact.keeps_sound`).

### Separation queries

`SepEvidence.query` (`Semantics/Framing/SeparationEvidence.lean`, proved sound by `SepEvidence.query_sound` under `HeapOk` and `RootsOk`) decides disjointness of two regions by three rules:

1. **Location-kind bounds (`Region.bound_sound`, `boundQuery_cats_cls`):** each region maps to the subset of location kinds (`field`, `cell`, `element`, `arraySpine`, `viewSpine`, `identity`) it can address, narrowed by class evidence; disjoint kind sets imply disjoint regions.
2. **Freshness (`SepEvidence.fresh`):** own locations allocated at or above a heap mark are disjoint from typed fields allocated below an earlier mark.
3. **Separation facts (`SepFact`):** `spineApart` separates spine sites, `apart` separates array regions (spine and element cells), `elemSpineApart` separates fresh spines from nested `elemSpines`, and `HeapSeparation` separates field locations—each closed under alias and read-link views (`pathViews_read`).

The prestate query `knowledgeQuery` (`knowledgeQuery_sound`) packages the current state's links, `HeapSeparation`, and unconditional/guarded index separations.

### A call's effect at the caller

A call's normal-exit frame (`Effect.frame`) is instantiated at caller slots (`Region.renameM`, `PromiseCalls.callerFrame`, proved `callerFrame_post`), widening any non-slot argument position to `all`. Across a call, `PromiseCalls.effectKept` retains every index fact, cell fact (`PromiseCalls.frameCells`), and read link (`PromiseCalls.frameLinks`) whose support the caller frame respects under `knowledgeQuery`. The exceptional exit uses the signature's `exceptional.frame` (`⊤` unless `onThrow` is declared).

### Frame checks

At a call inside a body with entry heap length $`b`$, `Programs/FrameChecks.lean` checks the call's frame against the body's bound below $`b`$:
- Any entry addressing the array spine of a position known fresh at $`b`$ covers no old location and is discharged (`Region.freshSpine_mem`, rule Fresh-Eff).
- Remaining entries close to a category bound $`\lfloor\Phi\rfloor_P`$ below $`b`$ (`Footprint.boundBelow_sound`, defined below).
- Against a general footprint $`\Psi`$, entries are checked by freshness, region inclusion (`Region.sub`), or closed bound (`Footprint.includedIn_sound`). `Footprint.keepsHeap_prefix` checks inclusion in `Closed.empty`.
- `GraphCode.selectedWithinAt` and `GraphCode.selectedThrowsWithinAt` check normal and exceptional call frames (`selectedWithin_sound`, `selectedThrowWithin_sound`, `ExpressionEffects.selected_sound_exc`).

```math
\lfloor\Phi\rfloor_P(k) = \bigsqcup\,\{\delta \mid (R,\delta)\in\Phi,\ R\ \text{not a fresh spine of}\ P,\ k\in\mathrm{cats}(R)\}.
```

## Frame conditions

Index and cell facts survive local steps by the tolerant frame specialized to step effects (`HeapKnowledge.Changes` in `Semantics/Facts/HeapKnowledge.lean`, `Programs/HeapExpressionRules.lean`, `Programs/IndexWrites.lean`, `Programs/PromiseCalls.lean`).

A coarse step change $`\chi = (o, n, s)`$ records whether object-holding locations ($`o`$) or number-holding locations ($`n`$) may change, and the spine transition $`s \in \{\mathsf{keep}, \mathsf{length}, \mathsf{grow}, \mathsf{any}\}`$. A path term is kept when every location along it is untouched by $`\chi`$, or its first field is separated from the write or marked `@stable` (`stableFirst_frame`):

```math
\mathrm{kept}_\chi(x.g_1\ldots g_m) \iff
  (m=0)\lor\bigl((\mathrm{first}(x,g_1)\lor\neg\chi(c_1))\land\forall i\in 2..m.\ \neg\chi(c_i)\bigr),
\qquad c_i=\begin{cases}\mathsf{num}&i=m,\ \text{a value term}\\\mathsf{obj}&\text{otherwise}\end{cases}
```

```math
\frac{F\in\Sigma\qquad \forall t\in\mathrm{vars}(F).\;\mathrm{kept}_\chi(t)\qquad h\to h'\ \text{within}\ \chi}{F\ \text{holds in}\ h'}\ \textsf{fact-kept}
\qquad
\frac{\textstyle\sum_t c_t\,t\le d\in\Sigma\qquad \forall t.\;\mathrm{kept}_\chi(t)\lor(c_t\le 0\land\mathrm{grown}_\chi(t))\qquad h\to h'\ \text{within}\ \chi}{\textstyle\sum_t c_t\,t\le d\ \text{holds in}\ h'}\ \textsf{fact-grown}
```

**Step frame conditions:**
- **Field write** $`x.f := y`$: $`\chi`$ reflects the value shapes admitted by the field's declared contract (`fieldChanges`); $`\mathrm{first}(z,g)`$ holds by `HeapSeparation` or key inequality $`g \ne f`$ (`write-sibling`, `writeKeeps_ne`). Also establishes the read link $`x.f \mapsto y`$ (`write-link`, proved in `write_sound`).
- **Initializing write (`write-init`):** when the prestate states $`x.f \in \{\mathsf{null}, \mathsf{undefined}\}`$ and $`y`$ is a source value, the write stays within `{values: init, spines: keep}` (`ExpressionEffects.init_write_within`).
- **Element write below length (`setElem-bounded`):** $`\chi = (\top, \top, \mathsf{length})`$ (`elem_var_write_length`).
- **General element write (`setElem-grow`):** $`\chi = (\top, \top, \mathsf{grow})`$ (`elemWriteStep_grow`).
- **Typed-array element write (`%ByteSet%`, `fill`, `copyWithin`, `set`):** $`\chi = (\bot, \bot, \mathsf{length})`$ (`PromiseCalls.writeChanges`).
- **Spine-extending call (`Array.prototype.push`):** $`\chi = (\bot, \bot, \mathsf{grow})`$ with $`\mathrm{first}(z,g)`$ by separation from the receiver (`growFirst_kept`).
- **Receiver-fields-only call (`call-own`):** keeps locations separated from the receiver's own fields (`PromiseCalls.ownKept`).
- **General effectful call:** derives kept facts from the caller frame (`PromiseCalls.effectKept`, proved `effectKept_holds`) and postcondition facts via `PromiseCalls.callPosts`.

#### A field's contents across a write

A cell fact $`y.f \in V`$ has support $`\{y.f : \mathrm{into}\,V\}`$. A write changing locations $`L`$ into values of $`C`$ (`IntoContents`) preserves $`y.f \in V`$ when $`y.f \mathrel{\#} L`$ or $`C \subseteq V`$ (`weak-update`, proved `HeapExpressionRules.keptCells_holds`):

```math
\frac{y.f\in V\in\Sigma\qquad s:(L,C)\qquad y.f\mathrel{\#}L\ \lor\ C\subseteq V}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow s\dashv\ldots,\ y.f\in V}\ \textsf{weak-update}
\qquad
\frac{y.f\in V\in\Sigma\qquad t:\Phi\qquad \mathrm{first}(y,f)\ \lor\ \forall(r,\delta)\in\Phi.\;\delta\sqsubseteq\mathsf{keep}\ \lor\ y.f\mathrel{\#}r}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow t\dashv\ldots,\ y.f\in V}\ \textsf{frame-cell}
```

Every step also preserves all index facts of empty support in the `@stable` read context (`withStable_sound`, `frame_run_top`) and one-field typed-array length terms $`\mathrm{view}(z.g)`$ whenever objects are kept or $`\mathrm{first}(z,g)`$ holds (`termValue_viewFramed`).

## The stable set for density

Density's support `{x.spine: grow}` is respected by every closed footprint whose spine component is at most `grow` (proved: `FactKind.frame_step`, `dense_support`):

- **Preserves density:** $`\{\mathsf{values}{:}\,\delta_v,\ \mathsf{spines}{:}\,\mathsf{keep}\}`$ and $`\{\mathsf{values}{:}\,\delta_v,\ \mathsf{spines}{:}\,\mathsf{grow}\}`$ for any $`\delta_v \in \{\mathsf{keep}, \mathsf{init}, \mathsf{scalar}, \mathsf{any}\}`$.
- **Breaks density:** $`\{\mathsf{values}{:}\,\delta_v,\ \mathsf{spines}{:}\,\mathsf{any}\}`$ (counterexample controls in `Verification/Tests/FootprintControls.lean`).

In `FootprintNatives.lean` (model-only), `map_rely` proves that if every callback step meets a density-preserving footprint, density below the captured length holds at every iteration of `Array.prototype.map`.

## The checked callback contract

A body is certified within normal exit bound $`\Phi`$ and exceptional exit bound $`\Psi`$ (`RunBound`) by checking every node outside a checked no-normal-return region $`D`$ (`inferDead`, `deadNode`, proved `GraphCode.bounded_step`, `goto_bounded`, `TolerantFrames.footprintCheck_sound`):

- **Inspections** (reads, tests, arithmetic, allocations, spreads, `merge`, `makeKey`): within `Closed.empty` (`Purity.inspectTerm`, `inspect_safe`).
- **Typed field writes** (contract admitting source values only): within `{values: any, spines: keep}`, or `{values: init, spines: keep}` via `write-init` (`write_within`, `init_write_within`).
- **Element writes**: within `{values: any, spines: grow}`, or `{values: any, spines: keep}` at a required tuple position ([Element writes](#element-writes)).
- **Selected calls and constructions**: checked by `selectedWithinAt` (normal) and `selectedThrowsWithinAt` (throws), discharging fresh-spine entries (`selected_sound`, `selected_exits_sound`, `Exits.forgetActuals_sound`).
- **No-normal-return nodes**: any node whose ordinarily typed result expands to no clauses satisfies every normal bound vacuously (`emptyType_sound`, `noReturn_sound`).

Uncaught throws check $`\Phi \sqsubseteq \Psi`$ and the throwing step within $`\Psi`$ (vacuous when $`\Psi = \top`$). Caught throws entering a handler outside $`D`$ check the throwing step within $`\Phi`$ (`GraphCode.throwsWithin_sound`).

Async definitions are restricted to `{values: any, spines: any}` (`RequestJson.asyncEffects`, checked in `Source/Claims/PassUnitObligations.lean`) because an async body's throw resolves to a rejected promise rather than an exceptional exit.

Untrusted effect synthesis (`Source/Synthesis/ExitProposals.lean`, `PassProposals.lean`) computes per-exit class summaries (`ClassSummary.project`) as a fixpoint over callees; Lean's `SinglePass.footprintCheck` certifies every node independently.

## Natives

Audited native footprints are cataloged in [SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#native-footprints) (with specification-step lemmas in `FootprintNatives.lean`). Key classes:
- **Density-preserving:** `push`, `unshift` (`{values: any, spines: grow}`), `sort` (at a density-preserving comparator), `Set`/`Map`/`Date`/regex mutators (within `{values: scalar, spines: keep}`).
- **Receiver-spine-mutating:** `pop`, `shift`, `reverse`, `splice` carry `{values: any, spines: keep}` plus the receiver's spine at `any` (discharged when the receiver spine is fresh).
- **Fresh-result:** `filter`, `map`, `flatMap`, `flat`, `slice`, `splice`, `String.prototype.split`.
- **Higher-order array methods:** `forEach`, `every`, `some`, `filter`, `find`, `findIndex`, `flatMap`, `reduce`, `reduceRight` carry overloaded signatures parameterized by callback closed footprints; `map` carries density-preserving signatures yielding dense results alongside an unrestricted fallback yielding `sparse`.

## Fresh array storage

A destructive mutation of a spine allocated after invocation entry $`b = |h_0|`$ modifies no location below $`b`$. `GraphCode` tracks slots holding fresh spines (`FreshAt`, `FreshOk`, `edgesFresh_sound`, `Closed.HoldsOn.below_fresh`), inferred by `inferFresh` and checked per node and edge. Calls returning `Fresh<T>` introduce fresh-spine facts; functions declaring `Fresh<T>` check every return node (`outFresh`).

In regional bodies (`Programs/ArgumentRegionFresh.lean`), freshness tracks three lists against fixed entry heap length $`b = |h_0|`$:
- **Fresh values** $`F`$ (`FreshValue`): non-spine values whose spine, if any, lies at $`\ge b`$.
- **Fresh cells** $`C`$: variable cells holding fresh values.
- **Fresh fields** $`(s, f)`$ (`FieldFresh`): slot/field pairs whose read value's spine lies at $`\ge b`$, introduced by object-literal allocations of fresh values and preserved across arbitrary steps when $`f`$ is `@stable` (`fieldAlloc_fresh`, `fieldsHold_frame`, `fieldsCheck_sound`).

Fresh values and fresh fields erase corresponding spine entries during regional rebasing (`RebaseOk.fresh_path`, `rebase_sound`).

## Element writes

An element write `o[b] = v` lowers to `setElem` on `o.[]` followed by writing the returned spine back to `o.[]`. At a valid array index ($`0 \le b \le 2^{32}-2`$), `setElem` updates an existing element cell or allocates a fresh cell (`placeAt`), preserving all dense prefixes (`placeAt_dense`, `placeAt_mem`).

`elemWriteStep` extracts the step frame (`elemWriteFrame`, proved by `elem_write_core` for literal indices and `elem_var_write_core` for computed indices):

```math
\frac{\Gamma(o).\mathtt{[]} = \mathsf{list}(T)\qquad T_b\ \text{source-valued}}
     {o[b]=v\ \text{within}\ \{o.\mathsf{spine}{:}\,\mathsf{grow},\ o.\mathsf{cells}{:}\,\mathsf{any}\}}\ \textsf{elem-write}
\qquad
\frac{\Gamma(o).\mathtt{[]} = \mathsf{list}(T)\qquad b < |T.\mathsf{required}|\qquad T_b\ \text{source-valued}}
     {o[b]=v\ \text{within}\ \{o.\mathsf{spine}{:}\,\mathsf{keep},\ o.\mathsf{cells}{:}\,\mathsf{any}\}}\ \textsf{elem-write-present}
```

Its exact postcondition (`ElemWritten`) is $`|o|' = \max(|o|, b+1)`$. Its closed weakening is `{values: any, spines: grow}` (or `keep` for required positions), which also serves as the index-fact frame condition (`IndexWrites.growOutput`). This assumes arrays written by the program are writable and extensible ([SOURCE-MODEL.md](SOURCE-MODEL.md#exact-contracts-and-native-effects)).

## Element regions

The **element region** of an array object is its spine location together with its listed element cells. The index fact $`\mathrm{apart}(x, y)`$ (`IndexFact.apart`, `RegionsApart`) states disjointness of the element regions of $`x`$ and $`y`$ (`arraySlot_region`).

- **Allocation (`region-alloc`):** fresh array literals and `freshRegion` calls (`slice()`, `%ArrayFilled%`) are apart from every older array slot (`regionAtoms`).
- **Writes (`region-write`):** an element write on $`a`$ preserves $`\mathrm{apart}(x, y)`$ when one side aliases $`a`$ and the other is apart from $`a`$, or both are apart from $`a`$ (`writeAtoms_holds`).
- **Growth (`region-grow`):** a spine-extending call preserves $`\mathrm{apart}(x, y)`$ by tolerant framing at support $`\{x[*]{:}\,\mathsf{grow},\ y[*]{:}\,\mathsf{keep}\}`$ (`apartGrow_supports`, `grownRegions_holds`).
- **Quantified facts across element writes (`every-write`, `every-split`):** an element write $`a[k] := v`$ at a checked index ($`0 \le k \le |a|`$, distinct indices owning distinct cells by `listT_distinct`) preserves $`\forall a_0 \le i < b_0.\ \Phi`$ (`boundedOverwrite_sound`) when every array read in $`\Phi`$ is either an alias of $`a`$ (without offsets) or apart from $`a`$ (`framed_a`), and either (i) $`k < |a|`$ and the body holds at $`k`$ (or $`k \notin [a_0, b_0)`$), or (ii) the entire fact reads nothing of $`a`$'s region (`apart_a`). Otherwise, an in-bounds write splits the interval into $`[a_0, k)`$ and $`[k+1, b_0)`$ (`everyOverwrittenList_holds`).

Loop-head region separations are proposed untrusted (`Source/Claims/RegionInference.lean`) and checked on every incoming edge.

## The elements fact

The predicate $`\mathrm{elems}(x, R)`$ (`CallEffects.ElemsAt`, `ElemPred`) states that every present element of array $`x`$ has a runtime value kind in $`R \subseteq \{\mathsf{null}, \mathsf{undefined}, \mathsf{boolean}, \mathsf{number}, \mathsf{string}, \mathsf{bigint}, \mathsf{symbol}, \mathsf{object}\}`$:

```math
\mathrm{elems}(x,R)(\rho,h)\iff\exists\ell,ls.\;\mathrm{spine}(\rho(x))=\ell\land h[\ell]=\mathsf{arr}\,ls\land\forall l.\;\mathsf{some}\,l\in ls\Rightarrow\exists v.\;h[l]=v\land v\in R.
```

Its support is $`x`$'s spine and element cells at `keep` (`elems_support`, `elemsCheck_stable`), preserved by heap extensions (`elemsAt_extend`) and model-checked through pure callbacks (`elems_rely`). Audited signatures on `Array.prototype.every` (for `string`/`number`/`boolean` guards within `Closed.empty`) establish conditional `elementsWhen` postconditions promoted on true branches (`elementsCall_sound`, `promoteTruthy_holds`), and `Array.prototype.map` consumes `requires R` preconditions to type callback parameters at $`R`$ (`requiresTree_sound`).

## Index facts

Closed footprints frame index facts via `HeapKnowledge.Changes.ofClosed` (`ofClosed_holds`), and general call frames frame them via `IndexFact.keeps` ([Supports of index facts](#supports-of-index-facts)). See [Frame conditions](#frame-conditions) for local writes and [ARITHMETIC.md](ARITHMETIC.md) for the index-fact language.

## Argument-path spine regions

Argument-path spine regions extend closed footprints with exceptions naming array spines reached from call positions along `@stable` field paths (`"x[*]"` and `"x.f[*]"` in `Modifies<P, T>`). A region $`(i, p)`$ selects the optional spine location $`R_{i,p}(h_0, \rho_0)`$ reached from position $`i`$ along path $`p`$ in entry heap $`h_0`$:

```math
\mathrm{within}(h_0, h') \iff |h_0| \le |h'| \land \forall l < |h_0|.\;\bigl(\forall (i,p)\in S.\; R_{i,p}(h_0,\rho_0) \ne l\bigr) \Rightarrow \Phi_{\mathrm{class}(h_0[l])}(h_0[l], h'[l]).
```

**Step-frame composition (`Post.compose_at` in `Semantics/Footprints/FootprintRebase.lean`).** A regional body maintains $`\mathrm{Post}\,\Phi\,\rho_0\,h_0\,h`$ as a loop invariant across every node, composing each step's local frame $`\Psi`$ via rebasing evidence $`\mathit{ev}`$ (`RebaseOk`, linking step slots to entry paths, stable one-field reads, and fresh-spine paths):

```math
\frac{\mathrm{Post}\,\Phi\,\rho_0\,h_0\,h \qquad \mathrm{Post}\,\Psi\,\sigma\,h\,h' \qquad \mathrm{RebaseOk}\,\mathit{ev}\,\sigma\,\rho_0\,h_0\,h \qquad \Phi \mathbin{+\!\!+} \mathrm{rebase}_{\mathit{ev}}(\Psi) \sqsubseteq \Phi}
     {\mathrm{Post}\,\Phi\,\rho_0\,h_0\,h'}.
```

Rebasing maps `field`/`path`/`fields`/`pathFields`/`spine` through entry paths, erases fresh-spine regions (`rebase_erases_spine_only`), preserves class regions (`Admissible.cls_mem`), and widens untracked regions by `Region.cats` (`intrinsicClasses_ok`).

**Mechanization and acceptance.** Regional checking is part of CLI acceptance (`RegionalClause` of `mode8Accepted_sound`):
- [`Semantics/Framing/ArgumentSpineRegions.lean`](../lean/Verification/Semantics/Framing/ArgumentSpineRegions.lean): `ArgumentSpineRegionsWithin`, `SpineApart`, `StablePath`, `.trans`, `.nested`, `.frame_length`, `.frame_densePrefix`.
- [`Programs/ArgumentPathTracking.lean`](../lean/Verification/Programs/ArgumentPathTracking.lean): entry/edge/handler provenance checks (`checkEntry_sound`, `checkEdges_sound`, `stableField_path`).
- [`Programs/ArgumentRegionGraph.lean`](../lean/Verification/Programs/ArgumentRegionGraph.lean) & [`Programs/ArgumentRegionCertificates.lean`](../lean/Verification/Programs/ArgumentRegionCertificates.lean): node obligations (`nodeWithin_of_step`, `checkNodes_sound`, `checkEntry_sound`, `checkEntry_reassign`, `goto_bounded`), handling copies, `@stable` reads, closed steps, calls, element writes, field writes, and freshness (`ArgumentRegionFresh.lean`).
- Exit-schema code soundness: `GraphCodeSpec`, `exportsEstablished_sound`, `codeObligations_sound`, `Exits.allocStable_of`, `Effect.exitPost_take`.

**Provenance stamps (model lemmas).** [`Semantics/Footprints/FootprintProvenance.lean`](../lean/Verification/Semantics/Footprints/FootprintProvenance.lean) proves mark-based separation (`stamps_separate`) over heap marks; these lemmas are model-only and outside the single-pass checker.

## Acceptance and Lean files

`SourceClaimJson.PassUnit.mode8Accepted_sound` (`Source/Claims/PassUnitRun.lean`) concludes `PassUnitSafe`, including `FootprintClause` (closed footprint, `onThrow`, fresh result) and `RegionalClause` (argument-path spine regions) for every accepted unit, discharging code tables via `PassUnitCodes.codesAccepted_sound`.

Core modules under `lean/Verification/`:
- `Semantics/Footprints/`: `Footprints.lean`, `ClosedFootprints.lean`, `FootprintRebase.lean`, `FootprintProvenance.lean`, `RegionBounds.lean`, `SpineRegions.lean`, `ElementWrites.lean`, `Support.lean`.
- `Semantics/Framing/`: `FootprintStability.lean`, `FootprintNatives.lean`, `SeparationEvidence.lean`, `Survival.lean`, `SurvivalSeparation.lean`, `ApartSupport.lean`, `ArgumentSpineRegions.lean`, `IndexedStates.lean`.
- `Semantics/Exits/`: `EffectSignatures.lean`, `CallEffects.lean`, `ExitSchemas.lean`, `ExitComposition.lean`, `ForgetActuals.lean`.
- `Programs/`: `ExpressionEffects.lean`, `FrameChecks.lean`, `GraphCode.lean`, `IndexWrites.lean`, `PromiseCalls.lean`, `ArgumentPathTracking.lean`, `ArgumentRegionFresh.lean`, `ArgumentRegionGraph.lean`, `ArgumentRegionCertificates.lean`.
- `Tests/FootprintControls.lean`: counterexample controls and axiom checks.
