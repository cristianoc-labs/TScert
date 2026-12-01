# Expression typing over positive recursive types

[`ProgramTyping.lean`](../lean/Verification/Programs/ProgramTyping.lean) defines the syntactic expression-typing judgment $`\Gamma\vdash_G t:A`$ (`HasTyWith`) over positive recursive type graphs ([POSITIVE-TYPES.md](POSITIVE-TYPES.md), [RECURSIVE-EQUATIONS.md](RECURSIVE-EQUATIONS.md)) and proves its fundamental soundness theorem (`HasTyUsing.sound`) against the operational semantics ([SEMANTICS.md](SEMANTICS.md)). [`ProgramCertificates.lean`](../lean/Verification/Programs/ProgramCertificates.lean) checks finite derivation trees (`checkTreeUsing_sound`).

Mutable-heap Hoare assertions, branch refinement, and control-flow edge checking live in [STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md); tolerant-frame preservation in [FOOTPRINTS.md](FOOTPRINTS.md); integer/relational facts in [ARITHMETIC.md](ARITHMETIC.md); and the single-pass CFG verifier in [SINGLE-PASS.md](SINGLE-PASS.md).

## Notation

| Symbol | Meaning |
| --- | --- |
| $`t, u, a`$ | calculus [terms](SEMANTICS.md#operational-language); $`x, y, z`$ variables (de Bruijn slots) |
| $`k`$ | runtime tag test ([SEMANTICS.md](SEMANTICS.md#operational-language)) |
| $`\gamma`$ | positive [clause](POSITIVE-TYPES.md#types-and-clauses) |
| $`A, B, C`$ | types (finite label lists interpreted as unions) |
| $`G`$ | normalized positive type graph (`NormalGraph`) |
| $`\Gamma`$ | typing context (one type per slot) |
| $`\rho, h, W, n`$ | environment, heap, kinded world, and step budget |

## Judgments and constructor views

Fix a normalized positive graph $`G`$. Write $`A\equiv_G\gamma`$ (`Represents`) when every label of $`A`$ is a clause row and their union expands to the singleton clause list $`[\gamma]`$; parameter, scheme, and meet rows have no expansion.

The judgment $`\Gamma\vdash_G t:A`$ (`HasTyWith G images subtyping`, specialized to `HasTyUsing G images` at `PositiveCertificates.checkUsing`) is parameterized over any sound `InstanceImageCheck` (`images`) and `BodySubtyping` checker. Every rule's soundness holds uniformly over all parameter assignments `G.env`.

**Variables, literals, `let`, and subsumption:**

```math
\frac{\Gamma(x)=A}{\Gamma\vdash_G x:A}\ \textsf{var}
\qquad
\frac{}{\Gamma\vdash_G\mathsf{null}:\mathsf{Null}}
\qquad
\frac{}{\Gamma\vdash_G\mathsf{undefined}:\mathsf{Undefined}}
\qquad
\frac{}{\Gamma\vdash_G b:\mathsf{Bool}\ \mid\ \mathsf{boolLit}(b)}
```

```math
\frac{}{\Gamma\vdash_G n:\mathsf{Number}\ \mid\ \mathsf{numLit}(n)}
\qquad
\frac{}{\Gamma\vdash_G i\mathtt{n}:\mathsf{BigInt}\ \mid\ \mathsf{bigintLit}(i)}
\qquad
\frac{}{\Gamma\vdash_G s:\mathsf{String}\ \mid\ \mathsf{strLit}(s)}
```

```math
\frac{\Gamma\vdash_G t:A\qquad \mathrm{check}(G,A,B,p)=\mathsf{true}}{\Gamma\vdash_G t:B}\ \textsf{sub}
\qquad
\frac{\Gamma\vdash_G a:A\qquad \Gamma,x:A\vdash_G b:B}{\Gamma\vdash_G\mathsf{let}\ x=a\ \mathsf{in}\ b:B}\ \textsf{letE}
```

`top` denotes every closed calculus value; `source` denotes closed JavaScript primitives and objects (`unknown` and `void` lower to `source`; [SOURCE-MODEL.md](SOURCE-MODEL.md#source-value-boundary)).

## Functions, calls and receivers

Every function value is an object with `CallCode.graph` (graph code) or `CallCode.bound` (`.bind` descriptor), carrying its property map, identity, and invocation code ([SEMANTICS.md](SEMANTICS.md#graph-code)). Call signatures $`(R;\vec A\to^{\varepsilon} B)`$ specify receiver $`R`$, parameters $`\vec A`$, result $`B`$, and effect $`\varepsilon`$.

**Calls (`app`, `callCallable`).** A plain call $`f(\vec a)`$ is $`\mathsf{invoke}(f,\mathsf{undefined},\vec a)`$; `f.call(r, a⃗)` and `f.apply(r, [a⃗])` pass $`r`$ as receiver. Trailing parameters $`\vec U`$ may be omitted when each admits `undefined` (`CallArguments.parameters_pad`):

```math
\frac{\Gamma\vdash_G f:\bigwedge_{(Q,\vec C,D)\in L}(Q;\vec C\to D)\quad (R,\vec A\,\vec U,B)\in L\quad \Gamma\vdash_G r:R\quad \forall i.\;\Gamma\vdash_G a_i:A_i\quad \forall U\in\vec U.\;\Gamma\vdash_G\mathsf{undefined}:U}
     {\Gamma\vdash_G\mathsf{invoke}(f,r,\vec a):B}\ \textsf{app}.
```

`app` requires `Effect.plain` (no type-guard promise or precondition); guard/precondition calls are checked by [Reads below the length](#reads-below-the-length) and [STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md).

**Graph-code closures (`funGraph`, `funGraphSelf`).** Code $`\kappa`$ of arity $`m`$ with captures at $`\vec C`$ satisfies $`\vec C\vdash_G\kappa:(R;\vec A\to B)`$ (`GraphCodeSpec`) when every run entered with frame $`[R, \vec A_{<m}, \vec C]`$ is safe at $`B`$ (for rest code, $`[Q_\sigma, R, \vec A_{<m}, \vec C]`$). `CodeOffers` checks every fixed and variadic signature against the unit's checked code table (`CodesSound`, `PassUnitCodes.codesAccepted_sound`); `KindOffers` ensures `sloppy` code only offers object-receiver signatures (`kindOffers_binds`):

```math
\frac{\mathrm{Kind}_G(k,L,S)\qquad \mathrm{Offers}_G(\kappa,\vec C,L,S)\qquad \forall i.\;\Gamma\vdash_G x_i:C_i}
     {\Gamma\vdash_G\mathsf{make}(\kappa[\vec x],\mathsf{null}):\mathsf{arrs}(L;S)}\ \textsf{funGraph}
\qquad
\frac{F=\mathsf{arrs}(L;S)\quad \mathrm{Kind}_G(k,L,S)\quad \mathrm{Offers}_G(\kappa,\vec C\,F,L,S)\quad \forall i.\;\Gamma\vdash_G x_i:C_i}
     {\Gamma\vdash_G\mathsf{make}(\kappa[\vec x],\mathsf{null}):F}\ \textsf{funGraphSelf}.
```

`funGraphSelf` types fixed-arity recursive closures by step-indexed induction (`offers_self`), placing the self reference at type $`F`$ after the captures.

## Call schemes

A scheme row $`j`$ with $`G(j)=\forall\vec p.\,(L,S)`$ denotes a polymorphic callee meeting every instantiation $`\vec B`$ permitted by `G.domain.allowed` and satisfying the scheme's bounds ([POSITIVE-TYPES.md](POSITIVE-TYPES.md#parameter-and-scheme-rows)):

```math
\frac{\mathrm{Callee}(v)\quad \forall m\le n,\vec B.\;\mathrm{Inst}_G(\eta_0,j,\vec B)\Rightarrow v\in_m\mathsf{body}(L[\vec B/\vec p];S[\vec B/\vec p])}{⟦j⟧_{G,\eta_0}(n,W,v)}\ \textsf{Call-Scheme-I}
\qquad
\frac{⟦j⟧_{G,\eta_0}(n,W,v)\quad \mathrm{Inst}_G(\eta_0,j,\vec B)\quad m\le n}{v\in_m\mathsf{body}(L[\vec B/\vec p];S[\vec B/\vec p])}\ \textsf{Call-Scheme-E}.
```

A generic closure (`funScheme`) checks its code uniformly at all allowed assignments of $`\vec p`$, requiring capture types to be free of $`\vec p`$ (`FreeOk`, `meaning_assign_free`):

```math
\frac{G(j)=\forall\vec p.\,(L,S)\quad \mathrm{Kind}_G(k,L,S)\quad \forall\eta,\vec B\in\mathrm{allowed}(j).\;\mathrm{Offers}_{G[\eta,\vec p:=\vec B]}(\kappa,\vec C,L,S)\quad \mathrm{fv}(\vec C)\cap\vec p=\varnothing\quad \forall i.\;\Gamma\vdash_G x_i:C_i}
     {\Gamma\vdash_G\mathsf{make}(\kappa[\vec x],\mathsf{null}):j}\ \textsf{funScheme}.
```

Generic unit bodies are checked once with their binders as parameter rows (`TolerantFrames.nodeChecked_reassign`, `PassUnit.ordinary_requestSafe`, `PassUnit.qualified_requestSafe`):

```math
\frac{\mathsf{accept}(G,R,P,\mathit{claims},C,s,\vec I)=\mathsf{true}\quad \mathrm{Admits}(\eta)\quad \mathrm{EnvOk}_{G[\eta]}(\vec I,\rho,n,W)\quad \mathrm{RootsOk}(W,\rho)\quad \mathrm{WorldAdm}(W)\quad \mathrm{HeapOk}(n,W,h)}
     {\mathrm{SafeGraph}(\Xi_{G[\eta]},P,⟦R⟧^\eta,n,W,h,\mathsf{at}(s,\rho))}\ \textsf{Generic-Body}.
```

## Rest parameters and variadic calls

A variadic signature $`(R;\vec A,\ldots P\to B)`$ accepts fixed actuals $`\vec a`$ (with optional trailing omission) plus trailing actuals/spreads $`\vec p`$ fitting argument pack $`P`$ (`callRest`, `RestCalls.parts_safe`). A rest parameter allocates a fresh spine satisfying `RestSpine` (its element positions satisfy `Payload` for element cells) and may be typed `readonly`. Spreads into fixed parameters or single-tuple rests lower to element reads evaluated in source order.

### Bound functions and method members

- **`bindE` / `bindRestE`:** allocates `CallCode.bound(f, r, p⃗)` fixing receiver $`r`$ and argument prefix $`\vec p`$, shifting surviving parameter promises by $`|\vec p|`$ (`callsT_bound`, `restsT_bound`, `Effect.keeps`).
- **`bindMember` / `bindScheme`:** evaluates $`\mathsf{let}\ f = i.k\ \mathsf{in}\ \mathsf{bound}(f, i, [])`$ in one step so host-relative methods are read before arguments run (`memberOf`, `MethodMembers.onHost`), covering fixed/variadic signatures via checked subtyping proofs (`CoveredCallUsing`, `CoveredRestUsing`) and host constraints $`O \le T`$ for $`T \in m.\mathsf{this}`$, or projecting a member's generic scheme row (`bindScheme`). Over a union of hosts each owning $`k`$ as a method, `unionVar` + `bindMember` checks each summand (`bind-union-host`).

### Construction

Class values carry `CallCode.graph` with construct-only kind, checked with receiver `undefined` (`ctorGraph`, `ctorScheme`, `construct`, `constructRest`, `ctorsT_of_graph`, `ctorRestsT_of_graph`):

```math
\frac{L\equiv_G\mathsf{Ctors}(\ldots,(\vec A,B,\varepsilon),\ldots;\varphi)\quad U\equiv_G\mathsf{Undefined}\quad \kappa_{\mathsf{code}},\vec k\ \text{distinct}\quad \forall i.\;\Gamma\vdash_G e_i:A_i\quad \forall\sigma.\;\vec C\vdash_G\kappa^{\mathsf{new}}:(U;\sigma)\quad \forall j.\;\Gamma\vdash_G x_j:C_j}
     {\Gamma\vdash_G\mathsf{make}(\kappa^{\mathsf{new}}[\vec x],\kappa_{\mathsf{code}}{=}\mathsf{null},\overline{k_i{=}e_i}):L}\ \textsf{ctorGraph}
```

```math
\frac{\Gamma\vdash_G f:L\quad L\equiv_G\mathsf{Ctors}(\ldots,(\vec A\,\vec U,B,\varepsilon),\ldots)\quad \varepsilon\ \text{plain}\quad \Gamma\vdash_G a_i:A_i\quad \Gamma\vdash_G\mathsf{undefined}:U_j}
     {\Gamma\vdash_G\mathsf{new}\ f(\vec a):B}\ \textsf{construct}
```

Static fields use `readCallable`, `writeCallable`, and `readBagView`. Variadic `new` (`constructRest`) spreads trailing actuals into pack $`P`$ (`Step.constructSpread`, `ctor_elim_rest`). `ctorScheme` quantifies fixed construct signatures over scheme binders with binder-free captures.

## Packed binders

A type parameter $`T`$ used both as a value and as a rest argument pack (e.g., `T extends readonly unknown[]`) has kind `packed`: one parameter row whose argument-list component is $`T^*`$ (`T#pack`) and whose value component is restricted to arrays packable into $`T^*`$ (`Packable`, `selectParameter`):

```math
⟦T⟧_n(W,v) \iff v\in V \land \eta(T)_n(W,v) \land \mathrm{Packable}(\eta(T)^{\mathsf{args}}\cap L)_n(W,v).
```

`callPacked` (`packed_call_safe`) spreads a value of packed binder $`t`$ (or a meet row of $`t`$) into a variadic callee whose rest admits $`t`$:

```math
\frac{\Gamma\vdash_G f:F\quad (R_t,\vec A,P,B)\in\mathrm{restSigs}_G(F)\quad t\in P\quad \Gamma\vdash_G r:R_t\quad \forall i.\;\Gamma\vdash_G a_i:A_i\quad \Gamma\vdash_G a:A\quad \mathrm{PackedBy}_G(A,t)}
     {\Gamma\vdash_G f(\vec a,\ {\ldots}a.\mathtt{[]}):B}\ \textsf{callPacked}.
```

At instantiation, `instancePack` requires a non-sparse array/tuple type $`X`$ (the spread law `InstPack` is unmechanized; the collection law for allocating a fresh rest array into a packed binder is unproved and refused at the source boundary).

## Sorts and categories

Closed calculus terms partition into semantic sorts (`ValueSort.Holds`, `SourceList`, `topT_iff_sort`):

```math
V = \{v \mid \mathrm{isSourceVal}(v)\land\mathrm{Scoped}_0(v)\},\qquad
S = \{\mathsf{arr}(\vec\ell)\mid \mathrm{Scoped}_0(\mathsf{arr}(\vec\ell))\},\qquad
L = V^*,
```

plus view spines (`Tm.viewSpine`), which inhabit `top` only. Every parameter binder restricts its assignment to its sort (`selectParameter_sorted`), and every type substitution checks `SortTy` (`substitutionKind`, `sortTy_sound`):

```math
\frac{\mathrm{outer}_G(U)=\mathrm{outer}(k)\qquad k.\mathrm{valueSort}=q\Rightarrow U\subseteq q\qquad k.\mathrm{lists}\Rightarrow\forall\mathsf{pack}(\vec\tau)\in G(U),\tau\in\vec\tau,S\in\mathrm{positions}(\tau).\;S\subseteq V}
     {U:_G k}\ \textsf{SortTy}.
```

**Payload compatibility and key fit.** Every allocating or writing rule checks two kinded-world premises:
- `Payload`: field (`F`), cell (`C`), and element (`E`) contents satisfy $`A \subseteq V`$; array spines (`S`) satisfy $`A \subseteq S`$ (`Payload.sound`).
- `StorageRole.fitsKey`: `arraySpine` only under `[]`; `field` or `cell` under any other key.

Counter-models `valueValid_not_source`, `mixedMeaning_not_sourceValid`, and `sourceCategory_not_exc` fix the separation between $`V`$, $`S`$, and `sourceTy_exc`.

## Objects and records

Each storage position in a record carries its `StorageRole` (`field`, `cell`, or `arraySpine`). Object allocation (`alloc`) checks distinct non-host keys, own-key bounds, `Payload`, `StorageRole.fitsKey`, and the built-in array invariant (`allocBuiltins`) whenever the spine key $`\sigma_{\mathrm{arr}}`$ is allocated:

```math
\frac{\overline{f}\ \text{distinct}\quad \forall i.\;\Gamma\vdash_G a_i:A_i\quad \forall b\in\beta,f\in\overline{f}.\;b\vDash f\quad \mathsf{builtins}\vDash\overline{f{:}A}\quad \text{Payload \& KeyFit}}
     {\Gamma\vdash_G\{\overline{f=a}\}:\mathsf{Ref}(\overline{f{:}^{s}A};\beta)}\ \textsf{alloc}.
```

**Reads and writes:**
- `read` / `write`: access an invariant field $`(f{:}^{s}A)\in\varphi`$ of a single `refs`/`dict` clause (checking `Payload` on write).
- `readView`: reads a readonly view $`(\kappa{:}A)\in\psi`$ (for `length`, requires $`\exists b.\;\mathsf{num}(b)\notin A`$ via `lengthExcluded`).
- `lenView`: reads a `length` view admitting all numbers via $`\mathsf{if}\ \mathsf{isArray}(x_i)\ \mathsf{then}\ |x_i.\sigma_{\mathrm{arr}}|\ \mathsf{else}\ x_i.\mathtt{length}`$.
- `readOptional`: reads an optional field $`(\kappa{:}^{r}A)\in\omega`$ with $`\kappa\notin\mathsf{Inh}`$ (`inheritedKey`) at $`A\cup\mathsf{Undefined}`$.
- `readDict` / `indexDict`: reads a dictionary index $`(\theta{:}A)\in\overline{D}`$ at $`A\cup\mathsf{Undefined}`$, requiring $`\kappa\notin\mathsf{Inh}`$ (and excluding arbitrary string keys in `indexDict` to avoid `Object.prototype` keys).
- `readProto`: delegates a key excluded by an own-key bound to the prototype field's record (`Step.readProto`, `read_proto_rule`).
- `allocDict`: allocates a literal directly at a writable dictionary type (with no own-key bound), requiring matching field types and `StorageRole`s across overlapping writable indices and optional fields.

**Callable objects:** `callableGraph`, `callCallable`, `readCallable`, and `writeCallable` type objects combining property records with `CallCode.graph`.

## Arrays

An array is a plain object whose `[]` slot holds an array spine (`list` clause).
- `arrLit`: allocates a non-spread array spine under a tuple contract (`Payload(E, _)`).
- `elem` / `elemOpt` / `elemAny`: read a required literal index, optional/rest literal index (adding `undefined`), or arbitrary numeric index on a homogeneous spine (adding `undefined`).
- `len`: reads `lenOf (a.[])` at `Number` (lifted over unions of arrays by `unionVar`).
- `setElem`: writes a literal index $`k \le |\vec R_\tau|`$ on a writable spine (`Payload(E, A)`), never introducing holes.

<a id="reads-at-an-index-from-the-length"></a>
**Dynamic reads (`%ElementAt%`).** An index read `xs[k]` at non-literal `number` lowers to the intrinsic $`\%\mathsf{ElementAt}\%`$, overloaded between an unguarded read returning $`T\mid\mathsf{undefined}`$ and a bounded read returning $`T`$.

### Writes at a checked index

A write `xs[k] = v` at numeric slot $`k`$ into a homogeneous writable array uses the checked heap-knowledge rule `setElem-bounded` (`IndexWrites.boundedWrite_safe`):

```math
\frac{\Gamma(x).\mathtt{[]}=\mathsf{list}(\langle[\,],[\,],E,\mathrm{writable}\rangle)\quad \mathrm{bound}(x',k')\in\Sigma\quad x'\in[x],k'\in[k]\quad \Gamma(v)\le E\quad \mathrm{Payload}(E,E)}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow x.\mathtt{[]}:=x.\mathtt{[]}⟦k\mapsto v⟧:\mathsf{Null}\dashv\Pi;\ \Sigma'}\ \textsf{setElem-bounded}.
```

Index facts (`index`, `length`, `bound`, `bound_<`) are introduced by `length-observed`, `index-mask` (`a & m`), `index-equal`, `bound-compare`, and linear entailment ([ARITHMETIC.md](ARITHMETIC.md#linear-facts)). After the write, `write-bound` states $`\mathrm{bound}_<(x, k)`$ and `write-append` shifts linear facts over $`|x|`$ when $`|x| \le k`$ (`atLengthAtoms_sound`); framing is in [FOOTPRINTS.md](FOOTPRINTS.md#element-writes).

### Reads below the length

Precondition-bearing calls and constructions are checked by `call-requires` (`PromiseCalls.preconditionHolds_sound`, `construct_local_requires_sound`):

```math
\frac{f:(\vec A)\Rightarrow_{\phi}^{P} R\qquad \Gamma\vdash r,\vec a:\vec A\qquad \Sigma\vdash P[0\mapsto r,\ i+1\mapsto a_i]}
     {\Gamma;\Sigma\vdash f.\mathsf{call}(r,\vec a):R\;!\;\phi}\ \textsf{call-requires}.
```

In particular, $`\%\mathsf{ElementAt}\%`$'s bounded signature requires $`\mathrm{bound}_<(1,2)`$ and returns $`T`$ without `undefined`. Loop-head index candidates are proposed untrusted by `Source/Claims/HeadInference.lean` and checked on every incoming edge.

### Typed arrays

Typed-array length (`%ByteLength%`) and element access (`%ByteAt%`, `%ByteSet%`) are audited intrinsic contracts over `view(b)` ([SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#stated-library-types)). `%ByteLength%` ensures $`\mathrm{int}(0) \land 0 = \mathrm{view}(2)`$; `%ByteAt%`'s bounded signature requires $`\mathrm{int}(2) \land 0 \le 2 < \mathrm{view}(1)`$ and returns `number`; constructors `new TypedArray(n)` ensure $`\mathrm{view}(r) = n`$.

### Code points

`String.prototype.codePointAt` carries a bounded signature requiring $`\mathrm{int}(1) \land 0 \le 1 < \mathrm{strLength}(0)`$, returning `number` with postconditions $`\mathrm{int}(r)`$, $`0 \le r \le \mathtt{0x10FFFF}`$, and $`r + 2^{20} i - 2^{20}\mathrm{strLength}(s) \le \mathtt{0xFFFF} - 2^{20}`$ (so surrogate pairs $`r > \mathtt{0xFFFF}`$ imply $`i + 2 \le \mathrm{strLength}(s)`$).

### A handle means its representation

An opaque type `H` annotated with `@representation T` denotes `T` (`elaborateDeclaration` in `tools/declaration-graph.mts`): casts into/out of `H` check `T`, while `H`'s `@invariant` is enforced at function boundaries ([ARITHMETIC.md](ARITHMETIC.md#type-invariants)).

### A literal with spreads

`arrParts` types an array literal containing spreads (`Step.arrSpread`, `Step.arrAlloc`, `Step.arrAllocThrow` past $`2^{32}-1`$) at a homogeneous list contract $`\mathsf{list}([\,],[\,],E)_{\pi,\rho}`$ where each plain element has type $`E`$ and each spread satisfies `SpreadsInto` (`listT_spreads`, `fresh_spine_safe`).

### Members of primitives and nullish values

- `lenStr` and `elemStr` read a string's `length` (`Number`) and code unit (`String | Undefined`).
- Other primitive member reads lower to shape dispatches onto temporary prototype-wrapper objects typed by `unionVar`, `ifTag`, `alloc`, and `readProto`.
- Array-or-other `length` reads branch on `isArray`.
- Nullish-receiver member accesses guard with `tagBind isNullish` throwing a fresh error object on `true` and narrowing the receiver on `false` (retaining narrowing on the non-nullish continuation when the binding is an immutable or un-reassigned slot).

### Operators

One rule `arith` (`OperatorTyping.lean`, `opResult_sound`) types all binary arithmetic, bitwise, string concatenation, relational, and equality operators (`===`, `==`). `opResult` classifies clause pairs into `bool`, `str`, `num`, or `bigint` (bitwise `&`, `|`, `<<`, `>>`, `>>>` on numbers only; string `+` only with code-free printable primitives; relational comparisons on `ToNumeric`-safe primitives or strings; loose `==` on two primitives, nullish vs anything, or two objects). One operand in `EqualityDecided` decides `===` (any primitive/object) or `==` (nullish) even against abstract type parameters. Unary `-`, `+`, `~`, compound/logical assignments, template literals, and comma/`void` lower to binary `arith` and control flow.

**Conditionals and union elimination.** `test` types an undecided tag test at `Bool`; `ifTag` selects a branch when `Answers_G(A, k, q)` fixes tag $`k`$'s outcome across all clauses of $`A`$ (`keyAnswer_sound` for `hasKey`/`isArray`); `ifBool`, `ifKnown`, and `ifBoolVar` type Boolean conditionals. `unionVar` splits a slot's union type label-by-label, checking the term under each summand.

### Read summaries

A **read summary** $`(C, f, B)`$ (`checkReadSummary`) verifies that every summand of union $`C`$ exposes $`f`$ as a readonly view within $`B`$. `readSummary_sound` derives $`\Gamma\vdash_G \mathsf{readAt}\,f\,x : B`$ via `unionVar` + `readView` + `sub`, preserving parametricity (`checkReadSummary_reassign`).

### Throwing

```math
\frac{\Gamma\vdash_G a:A\qquad A\subseteq J}{\Gamma\vdash_G\mathsf{throw}\ a:B}\ \textsf{throw}
```

Any source-valued operand (`SourceValues.sound`) may be thrown at any result type (`thrown_safe`).

### Allocation from parts

`merge` (`Programs/ObjectMerge.lean`, `merge_values_safe`) types $`\mathsf{merge}_\delta(a, b)`$ (object spreads and `Object.assign`) clause-by-clause for host-free operands, producing a `refs` or `dict` clause whose fields, optional fields, writable indices (with `KeyBound.keeps`), and `field` storage roles cover both operands (including `array-source` for numeric indices over arrays and symbol-key conservatism). For heap knowledge, `merge` acts as an allocation (`merge_alloc_sound`).

### Allocation at a computed key

`makeKey` (`Programs/ComputedKey.lean`, `keyed_values_safe`) types $`\mathsf{makeKey}(k, a)`$ by mapping each clause of $`k`$'s type to either a singleton-keyed `among {κ}` record or a writable `dict` over its key class (`outside {[], proto}`), checking `Payload(F, A)` and `Unreserved`.

### Key-adding writes

A statement $`x.k = e`$ or $`x[k] = e`$ that may add a missing own key lowers to an object copy ($`\mathsf{makeAt}`$/$`\mathsf{makeKey}`$ + $`\mathsf{merge}`$) rebound to all holders $`H`$ when syntactic ownership holds (`growSites`, [Smith, Walker and Morrisett 2000](REFERENCES.md#smith-walker-and-morrisett-2000)): either local non-escaping ownership $`\mathrm{Own}(H, s)`$ (fresh literal or top-level class construction) or module-owned cell $`\mathrm{OwnMod}(c)`$ (module cell initialized to `{}` whose every mention across the module is a plain property access or write). Computed string keys that may spell `"__proto__"` guard against the `Object.prototype.__proto__` setter. Writes adding keys to non-owned objects (such as parameters) are refused on principle ([SOURCE-FRAGMENT.md](SOURCE-FRAGMENT.md#refused-on-principle)).

## Binding, soundness, and evidence

[`Semantics/Calculus/Bindings.lean`](../lean/Verification/Semantics/Calculus/Bindings.lean) defines de Bruijn scoping and closing substitution (`instantiate_beta`). Graph code invocation steps into the code's control-flow graph with frame `[this, args…, captures…, self]` ([SEMANTICS.md](SEMANTICS.md#graph-code)).

**Fundamental theorem (`HasTyUsing.sound`):**

```math
\Gamma\vdash_G t:A \land \mathrm{EnvOk}_G(\Gamma,\rho,n,W) \land \mathrm{WorldAdm}(W) \land \mathrm{HeapOk}(n,W,h) \land \mathrm{RefsOk}(W,\mathrm{close}_\rho(t))
\Longrightarrow \mathrm{Safe}(\Xi_G,⟦A⟧_G,n,W,h,\mathrm{close}_\rho(t)).
```

Safety establishes progress and partial correctness (never stuck; normal returns inhabit $`⟦A⟧_G`$; uncaught throws inhabit $`\Xi`$), allowing divergence.

**Executable evidence (`ProgramCertificates.lean`).** `Evidence` is a finite derivation tree pairing each `Sequent` with a `Rule` constructor and premise trees. `checkTreeUsing` validates each node via `localCheckUsing` (`checkTreeUsing_sound` implies `HasTyUsing`, hence `HasTyUsing.sound`), with no user fuel or step indices. In the single pass, `CertificateProducer.expressionEffectUsing` builds trees and checks them via `checkTreeUsing` (or `PromiseCalls.requiresTree` for precondition calls).

## Lean files and adding a rule

Core expression-typing modules under `lean/Verification/`:
- [`Programs/ProgramTyping.lean`](../lean/Verification/Programs/ProgramTyping.lean): `HasTyWith` (63 constructors), `HasTyUsing`, `HasTyUsing.sound`.
- [`Programs/ProgramCertificates.lean`](../lean/Verification/Programs/ProgramCertificates.lean): `Evidence`, `Rule`, `LocalUsing`, `localCheckUsing`, `local_sound`, `checkTreeUsing_sound`.
- [`Programs/TypingBasics.lean`](../lean/Verification/Programs/TypingBasics.lean), [`Programs/OperatorTyping.lean`](../lean/Verification/Programs/OperatorTyping.lean), [`Programs/VariadicTyping.lean`](../lean/Verification/Programs/VariadicTyping.lean), [`Programs/RestCalls.lean`](../lean/Verification/Programs/RestCalls.lean), [`Programs/GraphCode.lean`](../lean/Verification/Programs/GraphCode.lean), [`Programs/CallableObjects.lean`](../lean/Verification/Programs/CallableObjects.lean), [`Programs/ObjectMerge.lean`](../lean/Verification/Programs/ObjectMerge.lean), [`Programs/ComputedKey.lean`](../lean/Verification/Programs/ComputedKey.lean).
- [`Programs/CellClaims.lean`](../lean/Verification/Programs/CellClaims.lean), [`Programs/CertificateProducer.lean`](../lean/Verification/Programs/CertificateProducer.lean), [`Programs/DirectProof.lean`](../lean/Verification/Programs/DirectProof.lean) (untrusted proof search).
- [`Semantics/Calculus/Bindings.lean`](../lean/Verification/Semantics/Calculus/Bindings.lean), [`Semantics/Safety/Rules.lean`](../lean/Verification/Semantics/Safety/Rules.lean).

Adding a new expression rule touches six places:
1. State the inference rule and side conditions in this document.
2. Add the constructor to `HasTyWith` (and `export HasTyWith`) and prove its case in `HasTyUsing.sound`.
3. Add the corresponding `Rule` constructor, `LocalUsing`/`localCheckUsing` check, `local_sound` case, and `validEvidence` case (`Source/RequestJson.lean`).
4. Emit the tree in `CertificateProducer` (or `DirectProof`) and lower any new term in `Source/Lowering/`.
5. Synthesize the required types in `Source/Synthesis.lean`.
6. Add positive/negative pipeline cases (`pipeline/cases.mts`, `tests/node-runs.mts`) and forged/forced controls (`tests/single-pass-controls.mts`) where applicable.
