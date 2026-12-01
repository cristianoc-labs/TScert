# State assertions, refinement, and control-flow checking

This document specifies TScert's flow-sensitive state layer above expression typing ([EXPRESSION-TYPING.md](EXPRESSION-TYPING.md)):

1. **State-assertion grammar and semantics**: current-content predicates, environment equalities, read links, and separation facts (`HeapKnowledge`, `SafePost`).
2. **Branch refinement**: semantic `ObservedSub` and checked tag, field, membership, strict-equality, and fact refinement (`BranchRefinement`, `PromiseCalls`).
3. **Heap-state Hoare typing**: checked expression postconditions over environment facts $`\Pi`$ and heap facts $`\Sigma`$ (`HeapExpressionRules`).
4. **Control-flow graphs and edge checking**: edge coverage, witness edges, handlers, and loop-head cuts (`PointClaims`, `ControlFlow`, checked in production by [`SinglePass`](SINGLE-PASS.md)).

Framing across writes and effectful calls is owned by [FOOTPRINTS.md](FOOTPRINTS.md#frame-conditions); integer/relational `IndexFact` rules are owned by [ARITHMETIC.md](ARITHMETIC.md).

## State-assertion grammar

A world records persistent storage contracts while a heap records current cell contents. The finite assertion layer pairs ordinary context types $`\Gamma`$ with duplicable, non-owning environment and heap facts (`HeapKnowledge.Knowledge`):

```math
\begin{aligned}
a &::= \mathsf{null}\mid\mathsf{undefined}\mid\mathsf{true}\mid\mathsf{false}\mid\mathsf{Number}\mid\mathsf{numLit}(b)\mid\mathsf{String}\mid\mathsf{strLit}(s)\mid\mathsf{defined}\mid\mathsf{nonNull}\mid\mathsf{nonNullish}\mid\mathsf{tag}(q,b),\\
R &::= \{a_1,\ldots,a_k\}\quad(k\ge 0),\\
J &::= \top\mid x:A\mid x=R\mid x=y\mid x.f\mapsto R\mid x.f\mapsto y\mid x.f\mapsto^{?}y\mid J\land J.
\end{aligned}
```

An empty predicate set $`R = \varnothing`$ is unsatisfiable. Source shorthand $`x:\{\mathsf{value}:B=R\}`$ abbreviates $`x:\mathsf{Ref}\{\mathsf{value}:B\}\land x.\mathsf{value}\mapsto R`$, combining a storage invariant with a current-content predicate (`ObservedRef`):

```math
\mathrm{Obs}(h,\ell,R) \equiv \exists v.\; h(\ell)=v\land R(v),
\qquad
\mathrm{ObservedRef}(B,R,n,W,h,\ell) \equiv \mathrm{Ref}(B)(n,W,\ell)\land\mathrm{Obs}(h,\ell,R).
```

Define the property-read relation $`\mathrm{Read}_h(o,f,v)`$ (`HeapFacts.ReadGave`, proved consistent with operational reads by `ReadGave.step`) covering both present own fields and absent keys on prototype-free objects:

```math
\mathrm{Read}_h(o,f,v) \equiv (\exists\ell.\;F_o(f)=\ell\land h(\ell)=v)\lor(f\notin\mathrm{dom}(F_o)\land\mathsf{proto}\notin\mathrm{dom}(F_o)\land v=\mathsf{undefined}).
```

Assertions split cleanly into heap-independent **environment facts** $`\Pi`$ (`ValueHolds`, alias branch of `HeapLinks.Holds`, and `HeapSeparation`) and **heap facts** $`\Sigma`$ (`HeapFacts.Holds`, read branch of `HeapLinks.Holds`, and heap-reading `IndexFact`s):

```math
\begin{aligned}
x = R &\equiv \rho(x)\in R, & x = y &\equiv \rho(x)=\rho(y),\\
x.f\mapsto R &\equiv \exists v.\;\mathrm{Read}_h(\rho(x),f,v)\land v\in R, &
x.f\mapsto y &\equiv \exists\ell.\;F_{\rho(x)}(f)=\ell\land h(\ell)=\rho(y), &
x.f\mapsto^{?} y &\equiv \mathrm{Read}_h(\rho(x),f,\rho(y)).
\end{aligned}
```

Every heap-independent atom in $`\Pi`$ has empty support and survives every step and throw; atoms in $`\Sigma`$ survive steps whose effect respects their support ([FOOTPRINTS.md](FOOTPRINTS.md#support-and-respect)).

`SafePost Ξ T Q n W h e` (`Semantics/Safety/HeapObservations.lean`) strengthens `Safe Ξ T n W h e` by additionally requiring `Q h v` on any normal value $`v`$ at positive budget (`erase` recovers `Safe`).

## Refinement

### Refinement under an observed outcome

[`Programs/BranchRefinement.lean`](../lean/Verification/Programs/BranchRefinement.lean) defines one semantic refinement contract (`ObservedSub`) for an observation $`o`$ (either Boolean equality or a runtime tag test outcome):

```math
A \preceq_o B \iff \forall n,W,v.\;\bigl(v\in⟦A⟧_{n,W}\land o(v)\bigr)\Longrightarrow v\in⟦B⟧_{n,W}.
```

`ObservedCovers` lifts $`\preceq_o`$ across a destination slot map $`m`$: the tested slot $`i`$ satisfies $`\Gamma(i)\preceq_o\Delta(j)`$; any slot $`k`$ linked to $`i`$ by a current read link $`k.f\mapsto i`$ (`readFields`) or optional read link $`k.f\mapsto^{?} i`$ (`optionalFields`) is refined by its **field slice** $`F^{f}_{t,q}(\Gamma(k))`$ (`fieldSlice_sound`, `fieldSlice_absent`, dropping labels whose clauses fix $`f`$ to contradict $`o`$), or by its **present slice** $`P^{f}_{t,q}(\Gamma(k))`$ (`presentSlice_sound`, promoting optional field $`f`$ when $`o`$ excludes `undefined`); remaining slots use ordinary subtyping. `ObservedCovers.env` proves environment preservation one step up under `HeapOk`.

Five sound checkers discharge $`A \preceq_o B`$:
- **Boolean equality (`booleanMember`):** checks the observed Boolean inhabits $`B`$ (or falls back to ordinary subtyping).
- **Tag slice & family member (`tagSlice`, `tagMember`):** drops labels whose every clause contradicts $`(t, q)`$ and checks subtyping into $`B`$; on a passing test naming a family ($`\mathsf{isStr}`$, $`\mathsf{isNum}`$, $`\mathsf{isBigint}`$, $`\mathsf{isSymbol}`$, $`\mathsf{isUndef}`$, $`\mathsf{isNul}`$, $`\mathsf{isBool}`$, $`\mathsf{numEq}(b)_{b\ne\pm 0}`$, $`\mathsf{strEq}(s)`$, $`\mathsf{isFun}`$), directly accepts any $`B`$ containing that family's clause(s) $`F_t`$.
- **Meet-row narrowing (`meetSlice`, `tag-meet`):** narrows $`p\sqcap\vec q\sqcap\vec c`$ by keeping clauses consistent with $`(t, q)`$ (or meeting with $`F_t`$) inside destination meet rows of $`p,\vec q`$, preserving the parameter identity (`meetSlice_sound`).
- **Built-in array narrowing (`arraySlice`, `tag-array`):** on passing `isArray`, maps `refs`/`dict`/`source` labels to the built-in `sparse ReadonlyArray<unknown>` row via the array invariant and drops indexed dictionaries (`arraySlice_sound`).
- **Present-key promotion (`promotes_sound`, `present-key`):** on passing `hasKey(k)` (`in`), promotes optional field $`k`$ to required (or adds a dictionary index view $`k{:}D`$) for prototype-free records and dictionaries.

<a id="vacuous-edges"></a>
**Vacuous edges (`ControlFlow.unsatisfiable_sound`, `BranchRefinement.impossible_sound`).** An edge from a context holding a ground empty-clause slot, or a branch whose observation contradicts the tested slot's type, is unreachable and satisfies any target claim:

```math
\frac{\exists i.\;\Gamma_i\ \text{ground}\land\mathrm{expand}(\Gamma_i)=\varnothing}
     {(\Gamma;\Sigma;\Pi)\xrightarrow{m}(\Delta;\Sigma';\Pi')}\ \textsf{vacuous-edge}.
```

### A membership test

A family guard tests a value against a finite tag set $`S = \{t_1,\ldots,t_n\}`$ (`PromiseCalls.memberOn`, proved by `member_run`):

```math
\mathsf{member}(S,x) = \mathsf{ite}(\mathsf{test}_{t_1}\,x,\mathsf{true},\ldots,\mathsf{ite}(\mathsf{test}_{t_n}\,x,\mathsf{true},\mathsf{false})\ldots).
```

Where $`\mathsf{member}(S, x_i)`$ answers $`q`$, `memberYield` (`memberYield_sound`) refines slot $`i`$ (or a linked host object slot $`k`$ via $`k.f \mapsto i`$) by taking the union of true slices ($`q=\mathsf{true}`$) or iteratively applying false slices and dropping covered clauses ($`q=\mathsf{false}`$), splitting a residual record arm at a `@stable` discriminant view (`member-split`, `uncoveredField_sound`, `restricts_sound`). `PromiseCalls.FieldSlices.direct` computes each field slice directly.

Branching on a constant holding a condition's Boolean result carries slot implications $`b = \mathsf{true} \Rightarrow x : T`$ across edges (`impliesFollows`, `impliesCheck_sound`) and merges (`CertificateProducer.meetImplications`).

### A strict comparison

`PromiseCalls.comparisonYield` (`comparisonYield_sound`) reduces $`x_i \equiv x_j`$ to membership tests using each clause's equality tags $`\tau(B)`$ (`equalityTags_sound`) on `true` and singleton tag $`\mathrm{single}(B)`$ (`singletonTag_sound`) on `false`, exploiting symmetry (`strictEquals_comm`) and immediate evaluation (`eq_run`):

```math
\frac{e=(x_i\equiv x_j)\quad \{a,b\}=\{i,j\}\quad \Gamma(b)=B\quad \tau(B)=S\quad \mathsf{member}(S,x_a)\ \text{yields}\ y\ \text{on}\ \mathsf{true}}{e\ \text{yields}\ y\ \text{on}\ \mathsf{true}}\ \textsf{eq-true}
\qquad
\frac{e=(x_i\equiv x_j)\quad \{a,b\}=\{i,j\}\quad \Gamma(b)=B\quad \mathrm{single}(B)=t\quad \mathsf{member}(\{t\},x_a)\ \text{yields}\ y\ \text{on}\ \mathsf{false}}{e\ \text{yields}\ y\ \text{on}\ \mathsf{false}}\ \textsf{eq-false}.
```

### Refinement by a fact

Yields and conditional implications refine target slot $`k`$ (and its aliases via `aliasFacts`) to the fact's type $`T`$ filtered by the slot's existing type $`A`$ ($`T \setminus_A`$), keeping labels of $`T`$ compatible with $`A`$.

## Heap state and assertions

### Current-content rules (semantic layer)

[`Programs/HeapExpressionRules.lean`](../lean/Verification/Programs/HeapExpressionRules.lean) checks Hoare triples over ordinary expression typing, proved sound by `checkStep_sound`:

```math
\Gamma;\Pi;\Sigma \vdash_G r \leftarrow t : A \dashv \Pi';\Sigma'.
```

Here $`\Gamma`$ types variables, $`r`$ binds the step's result (pushed at slot 0 via `HeapKnowledge.shift`, proved `shift_holds`), and $`\Pi',\Sigma'`$ hold on normal completion. Write $`(\Gamma;\Pi)(x)`$ (`valuesAt`, `valuesAt_sound`) for the strongest primitive/nullish predicate on $`x`$ from $`\Pi`$ or $`\Gamma(x)`$, and $`y\approx_\Pi x`$ (`HeapLinks.aliases`, `aliases_eq`) for direct recorded alias equality.

### Checked expression postconditions

#### Stored knowledge and how it is read

Stored knowledge $`k`$ represents each fact once per alias class (`[x]` from `LinkClasses.Gen`, compacted separation via `SeparationNormal.compact_holds`). Every rule reads $`k`$ through its expanded **view** $`\mathsf{view}_\Gamma(k)`$ (`KnowledgeExpand.expandLinks`, proved `expandLinks_holds`):
- intersects value facts with alias-class type contexts $`C_{[x]}`$;
- propagates value facts across read links $`c.f\mapsto y`$ to cell facts $`(c,f,R)`$;
- closes alias and read links over equivalence classes;
- releases type-contradicted guards (`released`) and restates linear/quantified facts bidirectionally along read links (`lowerAtoms`, `restateReads`).

Edge entailment (`knowledge-edge`, proved `checkIn_sound`) compares mapped value, cell, link, separation, and index facts by source alias classes:

```math
\frac{\forall(i,W)\in V_b.\;\mathsf{value}_a(m(i))\sqcap C^b_{[i]}\subseteq W\quad
      \forall(i,f,W)\in\Sigma_b.\;\mathsf{cell}_a(m(i),f)\subseteq W\quad
      L_b\preceq^m_{[\cdot]_a} L_a\quad S_b\preceq^m_{[\cdot]_a} S_a}
     {\mathrm{Holds}(a,\rho,h)\Longrightarrow\mathrm{Holds}(b,\mathrm{mapEnv}(m,\rho),h)}\ \textsf{knowledge-edge}.
```

##### Facts a type states

Before `knowledge-edge` runs, `ControlFlow.withTypedCells` injects `typed-cell` facts (`HeapExpressionRules.typedCells_holds`) for any target-required cell $`(i,f,W)`$ whose source slot type $`\Gamma(s)`$ fixes $`f`$ (as invariant field or non-`length` view) at primitive-denoting types $`T_1,\dots,T_m`$:

```math
\frac{(i,f,W)\in\Sigma_b\quad m(i)=s\quad \Gamma(s)\ \text{states}\ f\ \text{at}\ T_1,\dots,T_m\quad T_j\ \text{denotes}\ R_j}
     {\Gamma;\Pi;\Sigma\vdash s.f\mapsto R_1\sqcup\dots\sqcup R_m}\ \textsf{typed-cell}.
```

#### The reference operations

All rules below are proved in `Programs/HeapExpressionRules.lean` and `Programs/PromiseCalls.lean`.

**Allocation.** Preserves all existing facts, records known primitive predicates on initialized fields, and adds fresh-object [separation facts](#separation-facts) against every contract field of $`\Gamma`$ (`alloc_sound`):

```math
\frac{\Gamma\vdash_G\mathrm{alloc}(x):\mathrm{Ref}\,A\qquad (\Gamma;\Pi)(x)=R}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow\mathrm{alloc}(x):\mathrm{Ref}\,A\dashv \Pi;\ \Sigma,\ r\mapsto R}.
```

**Reading.** A typed read records a read link $`x.f\mapsto r`$ (or optional read link $`x.f\mapsto^{?} r`$ for optional/dictionary fields via `optionalRead_sound`); an observed read consumes $`(x.f\mapsto R)\in\Sigma`$ with $`R\subseteq\mathrm{pred}(A)`$ to establish $`r = R`$ (`read_sound`, `presentRead_sound`, `linkFacts_holds`):

```math
\frac{\Gamma\vdash_G\mathrm{read}_f(x):A\quad \Gamma(x)=\mathrm{Ref}\,B}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow\mathrm{read}_f(x):A\dashv \Pi;\ \Sigma,\{y.f\mapsto r\mid y\approx_\Pi x\}}
\qquad
\frac{(x.f\mapsto R)\in\Sigma\quad R\subseteq\mathrm{pred}(A)}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow\mathrm{read}_f(x):A\dashv \Pi,r=R;\ \Sigma,\{y.f\mapsto^{?} r\mid y\approx_\Pi x\}}.
```

##### Writing

Writing $`x.f := y`$ establishes $`z.f \mapsto R`$ for every $`z \approx_\Pi x`$ (when $`(\Gamma;\Pi)(y)=R`$), establishes the read link $`x.f \mapsto y`$, preserves every cell fact and read link separated by `HeapSeparation` or distinct field keys (`write-sibling`: $`g \ne f`$, `writeKeeps_ne`), preserves cell facts meeting `weak-update`, and preserves index facts whose supports respect $`\{x.f : \mathsf{any}\}`$ (`write-frame`, `write_sound`, [FOOTPRINTS.md](FOOTPRINTS.md#frame-conditions)):

```math
\frac{\Gamma\vdash_G\mathrm{write}_f(x,y):\mathsf{Null}\qquad (\Gamma;\Pi)(y)=R}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow\mathrm{write}_f(x,y):\mathsf{Null}\dashv \Pi,r=\mathsf{null};\ \{z.f\mapsto R\mid z\approx_\Pi x\},\ \Sigma_{\neq x.f}}
```

where $`\Sigma_{\neq x.f} = \{z.g\mapsto S\in\Sigma\mid \mathrm{apart}(x.f,z.g)\lor g\ne f\}`$.

##### A call that keeps the heap

A call or construction selecting a signature whose normal-exit frame has empty closed bound (`PromiseCalls.keepsHeap`, `Footprint.keepsHeap_prefix`) preserves all of $`\Sigma`$ on normal return (`keepsCall_sound`, `knowledge_frame_empty`):

```math
\frac{\Gamma\vdash_G\mathrm{invoke}(f,v,\vec u):A\ \text{at}\ \mathcal F_\epsilon\qquad \lfloor\epsilon.\mathsf{exits}.\mathsf{normal}.\mathsf{frame}\rfloor = \varnothing}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow\mathrm{invoke}(f,v,\vec u):A\dashv \Pi;\ \Sigma}\ \textsf{call-keep}.
```

Combined with `HeapKnowledge.withTypedLinks` (`link-fact`), a heap-preserving type-guard call on a saved field read narrows subsequent rereads of that field.

##### A call allocating its result

A heap-preserving call whose normal exit includes `OperationPost.freshObject` (`ContractExits.lean`, `PromiseCalls.freshCall_sound`) additionally records fresh-object separation against all contract fields of $`\Gamma`$:

```math
\frac{\Gamma\vdash_G\mathrm{invoke}(f,v,\vec u):A\ \text{at}\ \mathcal F_\epsilon\qquad \lfloor\epsilon.\mathsf{exits}.\mathsf{normal}.\mathsf{frame}\rfloor = \varnothing\qquad \mathsf{freshObject}(0)\in\epsilon.\mathsf{exits}.\mathsf{normal}.\mathsf{ensures}}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow\mathrm{invoke}(f,v,\vec u):A\dashv \Pi;\ \Sigma,\ \mathrm{apart}(r.\star,\mathrm{contractFields}(\Gamma))}\ \textsf{call-fresh}.
```

##### A call changing only its receiver

A call whose normal-exit frame mutates only `fields 0` (every other entry empty; `PromiseCalls.ownOnly`, `ownCall_sound`) preserves every cell fact and read link about fields $`z.g`$ separated from $`x.\star`$:

```math
\frac{\Gamma\vdash_G\mathrm{invoke}(f,x,\vec u):A\ \text{at}\ \mathcal F_\epsilon\qquad (0.\mathsf{fields},\delta)\in\Phi\qquad \Phi\setminus 0.\mathsf{fields}\le\varnothing}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow\mathrm{invoke}(f,x,\vec u):A\dashv \Pi;\ \{a\in\Sigma\mid a\ \text{about}\ z.g\Rightarrow\mathrm{apart}(x.\star,z.g)\}}\ \textsf{call-own}.
```

**General calls and arbitrary expressions.** For calls with non-empty frames, `PromiseCalls.effectKept` retains every index fact, cell fact (`frame-cell`), and read link whose support the caller frame respects ([FOOTPRINTS.md](FOOTPRINTS.md#a-calls-effect-at-the-caller)), and `PromiseCalls.callPosts` adds postconditions; any assertion without a respected support is dropped while $`\Pi`$ survives verbatim (`ordinaryOutput_holds`).

##### Separation facts

[`Semantics/Facts/HeapSeparation.lean`](../lean/Verification/Semantics/Facts/HeapSeparation.lean) stores timeless field-location inequalities as a depth $`d`$ and facts $`(x, F, O)`$ addressed by de Bruijn level $`\ell < d`$ (slot $`d-1-\ell`$):

```math
⟦(d,A)⟧\rho \iff \forall(x,F,O)\in A.\;x<d\land\forall(y,G)\in O.\;y<d\land\forall g\in G,l\in\mathrm{loc}_F(\rho(d-1-x)),l'.\;\rho(d-1-y).g\mapsto l'\Rightarrow l\ne l'.
```

Because object field maps are fixed at allocation, separation facts read no heap and survive every heap change and throw. Operations (`shift_holds`, `drop_holds`, `copy_holds`, `allocate_holds`, `fresh_apart`, `apart_sound`, `check_sound`) push/drop levels, propagate across slot copies, allocate fresh objects separated from all `contractFields(Γ)`, and compare on edges under slot mappings. A unit request may assume entry separation $`S_0`$ (`Request.entrySeparation`, such as pairwise-distinct module cells).

Observation transfer across read links refines cell facts on branches (`observeTag_holds`, `linkFacts_holds`):

```math
\frac{x.f\mapsto y\quad y=R}{x.f\mapsto R}
\qquad
\frac{x.f\mapsto^{?} y\quad y=R\quad \mathsf{undefined}\notin R}{x.f\mapsto R}.
```

## Control-flow graphs and edge checking

### Supplied point claims and incoming edges

[`Programs/PointClaims.lean`](../lean/Verification/Programs/PointClaims.lean) checks per-slot type coverage along control-flow edges (`checkEdgeUsing`, `checkMappedUsing`, proved sound by `checkEdge_sound`, `checkMapped_sound`, `MappedCovers.env`):

```math
\frac{|m|=|\Delta|\qquad \forall i<|\Delta|.\;m_i<|\Gamma|\land \Gamma_{m_i}\le_G\Delta_i}{\Gamma\preceq_G^m\Delta},
\qquad \mathrm{mapEnv}(m,\rho)(i)=\rho(m_i).
```

### Witness edges

A path witness pairs a target slot $`w:A`$ with a read link $`x.f\mapsto w`$, checked by `checkTargetResult` (`ControlFlow.witness_edge_sound`):

```math
\frac{\Gamma\preceq_G^m\Delta\qquad \Delta_w=A\qquad m_x.f\mapsto m_w\in\Sigma}{(\Gamma;\Sigma)\xrightarrow{m}(\Delta;\ x.f\mapsto w)}\ \textsf{witness-edge}
\qquad
\frac{m_x=m_y}{(\Gamma;\Sigma)\xrightarrow{m}(\Delta;\ x\equiv y)}\ \textsf{mapped-alias}.
```

### Checked control-flow graphs

[`Programs/ControlFlow.lean`](../lean/Verification/Programs/ControlFlow.lean) defines finite CFGs over calculus terms. Each `ControlFlow.Node` pairs a term, an optional exception `handler` target, and one of six `Continuation`s: `ret`, `bind`, `effect`, `branch`, `branchBind`, and `tagBind`.

An uncaught throw terminates in `raised(v)`; a node with a handler binds the thrown value at a type containing `source` or `top` (`admitsAll_sound`) and transfers environment-only knowledge (`handlerFacts_holds`):

```math
\frac{\{\mathsf{source},\mathsf{top}\}\cap\mathrm{expand}_G(T)\ne\varnothing\qquad \mathrm{TargetOk}_G(C,\ T{:}\Gamma,\ \ell,\ \mathrm{handlerFacts}(K))}
     {\mathrm{HandlerOk}_G(C,\Gamma,K,\ell)}\ \textsf{handler}.
```

**Primary verifier (`SinglePass`).** Production verification checks every function and graph-backed closure in one forward topological pass ([SINGLE-PASS.md](SINGLE-PASS.md), [SINGLE-PASS-PROOF.md](SINGLE-PASS-PROOF.md); `run_sound_single_pass`, `mode8Accepted_sound`). `ControlFlow.checkGraphUsing` / `checkEntryUsing` (`accepted_inputs_safe`, `accepted_entry_safe`) provide the certificate-based graph checker used by `GraphCode` and regional graph lemmas, proving `SafeGraph` by step-budget induction over arbitrary cycles.

### Statement forms as graphs

Source statements (`if`, `switch`, `while`, `do`, `for`, `for...of`, `try`/`catch`/`finally`, short-circuit `&&`/`||`/`??`, and closure bodies) lower mechanically to CFG nodes in `Source/Lowering/Control.lean` and `Source/Lowering/Flow.lean` ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md)). Every closure body lowers to a CFG (`CallCode.graph`), carrying full heap-knowledge and refinement support.

### Source observation checkpoints

At each statement entry $`l`$, knowledge splits into:
- **Required knowledge** $`R_l`$: current-content assertions, path-witness read links, private-cell separations, and written `@invariant` loop invariants.
- **Candidate knowledge** $`C_l`$ (at loop heads): untrusted index/separation/implication proposals from `HeadInference`.

Non-head entries carry the meet of incoming predecessor states and check $`R_l`$. Loop heads act as cuts: the pass initializes each head at $`R_l\cup C_l`$, drops any candidate not established by every incoming edge, and re-runs until convergence (`FilePlans.passGroupInferred`):

```math
\frac{\mathrm{checkKnowledge}(K_l,R_l,\mathrm{id})=\mathsf{true}\qquad \forall(n\to l).\;\mathrm{checkKnowledge}(K_{\mathrm{out}(n)},K_l,m_{n\to l})=\mathsf{true}}
     {(\Gamma_l,K_l)\ \text{at}\ l}\ \textsf{statement-entry}.
```

Acceptance (`AssertionsClause` of `PassUnitSafe`) guarantees that every required assertion $`R_l`$ holds at every reachable state at label $`l`$.

## Mechanization

| Component | Lean modules |
| --- | --- |
| `SafePost` and heap observations | [`Semantics/Safety/HeapObservations.lean`](../lean/Verification/Semantics/Safety/HeapObservations.lean) |
| Cell/value facts, links, separation, `Knowledge`, expansion | [`Semantics/Facts/HeapFacts.lean`](../lean/Verification/Semantics/Facts/HeapFacts.lean), [`HeapLinks.lean`](../lean/Verification/Semantics/Facts/HeapLinks.lean), [`HeapSeparation.lean`](../lean/Verification/Semantics/Facts/HeapSeparation.lean), [`HeapKnowledge.lean`](../lean/Verification/Semantics/Facts/HeapKnowledge.lean), [`KnowledgeExpand.lean`](../lean/Verification/Semantics/Facts/KnowledgeExpand.lean), [`ValueSets.lean`](../lean/Verification/Semantics/Facts/ValueSets.lean) |
| Branch, field, membership, and equality refinement | [`Programs/BranchRefinement.lean`](../lean/Verification/Programs/BranchRefinement.lean), [`Programs/PromiseCalls.lean`](../lean/Verification/Programs/PromiseCalls.lean) |
| Checked Hoare step postconditions | [`Programs/HeapExpressionRules.lean`](../lean/Verification/Programs/HeapExpressionRules.lean) |
| Edge coverage and CFG soundness | [`Programs/PointClaims.lean`](../lean/Verification/Programs/PointClaims.lean), [`Programs/ControlFlow.lean`](../lean/Verification/Programs/ControlFlow.lean), [`Programs/SinglePass.lean`](../lean/Verification/Programs/SinglePass.lean) |
