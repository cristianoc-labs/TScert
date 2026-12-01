# Positive types

The type language is *positive*: types are finite unions of graph labels whose bodies are positive formulas (union and intersection, without negation) over value-shape clauses.

This document specifies the syntax and step-indexed denotation of positive types, clause normalization, declarative subtyping, syntax-directed candidate selection, and certificate checking. Lean proves three properties:

1. clause meets denote semantic intersections (`meet_sound`);
2. every declarative subtyping rule is sound (`Covers.sound`, `family_sound`);
3. every accepted subtyping certificate denotes semantic inclusion (`checkUsing_sound`).

The operational semantics and step-indexed world model are in [SEMANTICS.md](SEMANTICS.md). Expression typing is in [EXPRESSION-TYPING.md](EXPRESSION-TYPING.md), parameterized recursive equations in [RECURSIVE-EQUATIONS.md](RECURSIVE-EQUATIONS.md), and mutable-heap assertions in [STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md#state-assertion-grammar).

**Notation.** A semantic type (family) is an admissible predicate $`X_n(W,v)`$ indexed by step budget $`n`$, kinded world $`W`$, and closed value $`v`$ ([Appel and McAllester 2001](REFERENCES.md#appel-and-mcallester-2001)). "Below level $`n`$" means for every $`j < n`$. Throughout, $`\Delta`$ is a finite table of subtype obligations, and $`\Delta(A,B)`$ holds when $`(A,B)\in\Delta`$ or every label of $`A`$ appears in $`B`$ (`Rel`).

## Types and clauses

A type graph maps **labels** to row bodies. A label names a whole type, and every operand inside a clause is a type. A **type** is a finite union of labels; a **body** is a positive formula over clauses, and a **normal body** is a union of clauses:

```math
A ::= \bot \mid i \mid A \lor A,
\qquad
P ::= \bot \mid c \mid P \lor P \mid P \land P,
\qquad
N ::= \bot \mid c \mid N \lor N.
```

Each **clause** (`PositiveNormalization.Clause`) constrains one value shape (except `top` and `source`):

| Clause | Denotation |
| --- | --- |
| `top` | every closed calculus value, including internal array and view spines |
| `source` | every closed JavaScript primitive or object (`ValueSort.source`) |
| `nul`, `undef` | `null`; `undefined` |
| `bool`, `boolLit b` | Booleans; the Boolean singleton $`b`$ |
| `num`, `numLit x` | numbers; the IEEE-754 double with bit pattern $`x`$ |
| `int` | safe integers: doubles decoding to an integer $`i`$ with $`|i| \le 2^{53}-1`$, both zeros included ([The safe integers](#the-safe-integers)) |
| `str`, `strLit s` | strings; the string singleton $`s`$ |
| `bigint`, `bigintLit i` | bigints; the bigint singleton $`i \in \mathbb{Z}`$ |
| `symbol`, `symbolLit n` | symbols; the unique symbol $`\mathsf{sym}(n)`$ |
| `numIn S`, `strIn S` | finite tag sets of number bit patterns or strings ([tag sets](HOST-FAMILIES.md#tag-sets)) |
| `refs` | plain objects with invariant storage positions, readonly views, optional fields, methods, own-key bounds, and stable keys ([Records](#records)) |
| `dict` | `refs` objects additionally satisfying readonly and writable index signatures over string, canonical numeric, or symbol key classes |
| `list` | internal array spines under one or more tuple contracts ([Arrays](#arrays)) |
| `arrs` | functions satisfying fixed and variadic call signatures ([Functions and classes](#functions-and-classes)) |
| `callable` | callable objects carrying both invariant property records, methods, and call signatures |
| `ctors` | class constructors carrying construct signatures and static property records/views |
| `pack` | argument-list families for rest parameters; empty value denotation ([Argument packs](#argument-packs)) |
| `view f ms` | typed arrays of format $`f`$ (`ViewFormat`) with host-relative methods $`ms`$ |

The **outer shape** $`\sigma(v)`$ (`valueShape`) partitions closed values into null, boolean, plain object (`refs`, `dict`), function (`arrs`, `callable`), undefined, number, string, array spine (`list`), bigint, symbol, class (`ctors`), and typed array (`view`). Every clause $`c \notin \{\mathsf{top}, \mathsf{source}\}`$ has a unique outer shape $`\sigma(c)`$ (`shape`), and `pack` has argument-list kind.

Singletons sit below their primitive family: $`\mathsf{boolLit}\,b \le \mathsf{bool}`$, $`\mathsf{numLit}\,x \le \mathsf{num}`$, $`\mathsf{strLit}\,s \le \mathsf{str}`$, $`\mathsf{bigintLit}\,i \le \mathsf{bigint}`$, and $`\mathsf{symbolLit}\,n \le \mathsf{symbol}`$. Distinct singletons of one family meet at $`\bot`$; a singleton meets its family at itself. Bigint singletons are keyed by integer value; symbol singletons carry the canonical index $`n`$ assigned to each `unique symbol` declaration.

Tag sets $`\mathsf{numIn}(S)`$ and $`\mathsf{strIn}(S)`$ denote finite unions of number or string singletons as a single clause atom (kept sorted, distinct, and of cardinality at least 2 in normal forms):

```math
⟦\mathsf{numIn}\,S⟧_k(W,v) \iff \exists b\in S.\ v=\mathsf{num}\,b,
\qquad
⟦\mathsf{strIn}\,S⟧_k(W,v) \iff \exists s\in S.\ v=\mathsf{str}\,s.
```

A typed-array clause $`\mathsf{view}(f, \mu)`$ denotes objects carrying a view descriptor of format $`f`$ whose methods satisfy $`\mathsf{meth}(\mu)`$:

```math
⟦\mathsf{view}(f,\mu)⟧_n(W,v) \iff (\exists \mathit{fs},\mathit{oid},s,m.\ v=\mathsf{viewAt}(\mathit{fs},\mathit{oid},s,f,m)) \land \mathsf{meth}(\mu)_n(W,v).
```

### The safe integers

The clause `int` has number shape and denotes the doubles whose bit patterns decode via `SafeIntegers.safeIntOfBits` (sound and complete for `SafeIntegers.SafeInt`):

```math
⟦\mathsf{int}⟧_k(W,v) \iff \exists b.\ v=\mathsf{num}\,b \land \mathrm{safeIntOfBits}\,b \ne \mathrm{none}.
```

Its meets and inclusions in the number lattice are:

```math
\mathsf{num}\sqcap\mathsf{int}=\mathsf{int}\sqcap\mathsf{int}=\mathsf{int},
\qquad
\mathsf{numLit}\,b\sqcap\mathsf{int}=\begin{cases}\mathsf{numLit}\,b & \mathrm{safeIntOfBits}\,b\ne\mathrm{none}\\ \bot & \text{otherwise}\end{cases},
\qquad
\mathsf{numIn}\,S\sqcap\mathsf{int}=\mathsf{numIn}\{b\in S\mid \mathrm{safeIntOfBits}\,b\ne\mathrm{none}\},
```

```math
\mathsf{int}\le\mathsf{num},
\qquad
\frac{\mathrm{safeIntOfBits}\,b\ne\mathrm{none}}{\mathsf{numLit}\,b\le\mathsf{int}},
\qquad
\frac{\forall b\in S.\ \mathrm{safeIntOfBits}\,b\ne\mathrm{none}}{\mathsf{numIn}\,S\le\mathsf{int}}.
```

$`\mathsf{num}\le\mathsf{int}`$ fails (witness: `0.5`). The verifier's declared type `SafeInt` denotes `int` ([ANNOTATIONS.md](ANNOTATIONS.md#safeint)).

### Records

Property keys are disjoint strings and symbols: $`\kappa ::= \mathsf{str}(s) \mid \mathsf{sym}(n)`$.

Each writable storage position in a record, optional field, or mutable index carries a **storage role** $`s \in \{\mathsf{field}, \mathsf{cell}, \mathsf{arraySpine}\}`$ (`StorageRole` in `Semantics/Worlds/StorageRoles.lean`), naming the kinded-world location capability the allocation created (`field` for an object property, `cell` for a mutable variable cell, `arraySpine` for an array's `[]` spine slot). Write $`\varphi ::= \overline{\kappa{:}^{s}A}`$ (`List (Stored α)`) for a record operand. Distinct storage roles denote disjoint world roles (`StorageRole.permits_unique`).

A `refs` clause $`\mathsf{Ref}(\varphi_0\land\cdots\land\varphi_m;\,\psi;\,\omega;\,\mu;\,\beta;\,\sigma)`$ carries invariant storage operands $`\varphi_i`$, readonly views $`\psi`$, optional fields $`\omega`$, host-relative methods $`\mu`$, own-key bounds $`\beta`$, and stable keys $`\sigma`$. An optional field $`\kappa{:}^{r}_{s}T`$ carries a mode $`r \in \{\mathsf{w}, \mathsf{ro}\}`$ (and storage role $`s`$ when writable). Writing $`\ell`$ for a plain object $`\mathsf{obj}(\mathit{flds},\mathsf{absent})`$, $`c_j\equiv T_j`$ for contract agreement below level $`n`$, $`c_j\subseteq T_j`$ for implication below $`n`$, and $`c_j\sqsubseteq^{r}T_j`$ for agreement when $`r=\mathsf{w}`$ and implication when $`r=\mathsf{ro}`$ (`SlotContract`):

```math
\begin{aligned}
⟦\mathsf{Ref}(\vec\varphi;\psi;\omega;\mu;\beta;\sigma)⟧_n(W,v)
&\iff \textstyle\bigwedge_i\mathsf{rec}(\varphi_i)\land
      \mathsf{view}(\psi)\land\mathsf{opt}(\omega)\land\mathsf{meth}(\mu)\land
      \bigwedge_{b\in\beta}\mathsf{own}(b)\land\mathsf{stable}(\sigma),\\
\mathsf{rec}(\overline{\kappa{:}^{s}T})_n(W,v)
&\iff v=\ell\land\forall(\kappa{:}^{s}T).\;\exists l,c.\;
      \mathit{flds}(\kappa)=l\land W(l)=(r_l,c)\land s.\mathsf{permits}(r_l)\land c_j\equiv T_j\land\mathsf{owned}(\mathit{flds},\kappa,l),\\
\mathsf{owned}(\mathit{flds},\kappa,l)&\iff\forall\kappa'.\;\mathit{flds}(\kappa')=l\Rightarrow\kappa'=\kappa,\\
\mathsf{view}(\overline{\kappa{:}T})_n(W,v)
&\iff\forall(\kappa{:}T).\;\mathsf{view}_1(\kappa{:}T)_n(W,v)\lor(\kappa=\mathtt{length}\land\mathsf{len}(T)_n(W,v)),\\
\mathsf{view}_1(\kappa{:}T)_n(W,v)
&\iff v=\ell\land\exists l,c.\;\mathit{flds}(\kappa)=l\land W(l)=(\_,c)\land c_j\subseteq T_j,\\
\mathsf{len}(T)_n(W,v)
&\iff v=\ell\land\sigma_{\mathrm{arr}}\in\mathrm{dom}(\mathit{flds})\land\forall j<n.\;\forall b.\;\mathsf{num}(b)\in T_j,\\
\mathsf{opt}(\overline{\kappa{:}^{r}_{s}T})_n(W,v)
&\iff v=\ell\land\forall(\kappa{:}^{r}_{s}T).\;(\mathit{flds}(\kappa)=\varnothing\Rightarrow\mathit{flds}(\mathsf{proto})=\varnothing)\\
&\qquad\land\forall l.\;\mathit{flds}(\kappa)=l\Rightarrow\exists r_l,c.\;W(l)=(r_l,c)\land c_j\sqsubseteq^{r}T_j\land(r=\mathsf{w}\Rightarrow s.\mathsf{permits}(r_l)\land\mathsf{owned}(\mathit{flds},\kappa,l)),\\
\mathsf{own}(b)_n(W,v)&\iff v=\ell\land\forall\kappa\in\mathrm{dom}(\mathit{flds}).\;b\vDash\kappa,\\
\mathsf{stable}(\sigma)_n(W,v)&\iff\forall\kappa\in\sigma.\;v=\ell\land
      (\forall l.\;\mathit{flds}(\kappa)=l\Rightarrow\exists c,v_0.\;W(l)=(\_,c)\land\forall j,U,u.\;c_j(U,u)\Rightarrow u=v_0)\\
&\qquad\land(\mathit{flds}(\kappa)=\varnothing\Rightarrow\mathit{flds}(\mathsf{proto})=\varnothing).
\end{aligned}
```

- **Invariant operands and owned locations.** All operands of a `refs` clause constrain the same object and its single stored contract per key. Each invariant or writable optional field owns its location (`Owned`), ensuring a write to one key mutates no sibling key of the same object.
- **Views and `length`.** A readonly view grants read access at a supertype of the location's contract. A `length` view is additionally satisfied by any object owning the array spine key $`\sigma_{\mathrm{arr}}`$ when $`T`$ contains every number (`arrayLenT`, `viewsT`).
- **Stable keys.** A key marked `@stable` holds a singleton contract fixing its value across all reachable heaps, or is absent on a prototype-free object (`stableKeysT`; [stable keys](HOST-FAMILIES.md#stable-keys)). An object literal allocated at a `@stable` field of type $`A`$ with initial value $`v_0`$ installs the singleton-restricted contract $`C(j,U,v)\iff A(j,U,v)\land v=v_0`$ (`HasTyWith.alloc`).
- **Optional fields.** Writable optional fields enforce invariant contracts when present; readonly optional fields enforce views. When absent, the object must lack a prototype so reads yield `undefined`.
- **Own-key bounds.** Because records are open, absence of own keys is witnessed by bounds $`b \in \{\mathsf{among}\,K, \mathsf{outside}\,N\}`$ (`KeyBound.admits`), where $`\beta \nvDash \kappa`$ means some $`b\in\beta`$ excludes $`\kappa`$ (`Excludes`). A fresh object literal carries $`\mathsf{among}\,K`$ for its own fields; an array carries $`\mathsf{outside}\,N`$ excluding `Array.prototype`'s keys plus `constructor`, `then`, and `toJSON`.

**Methods.** A method member $`m`$ carries fixed signatures, variadic signatures, quantified scheme rows (`m.schemes`), and host constraints (`m.this`). Writing $`\mathsf{bound}(u,v)`$ for the forwarding descriptor invoking $`u`$ with receiver $`v`$, and $`\mathsf{on}_v(m)`$ for values meeting $`m`$'s signatures with receiver domain $`\{v\}\cap\bigcap_{T\in m.\mathsf{this}}⟦T⟧_n(W)`$ (`onHost`) and whose bound forwarding function meets every scheme in $`m.\mathsf{schemes}`$, a method member is found either on the object or $`d`$ steps up its prototype chain (`along`, `holdsAt`), invoked with the original receiver $`v`$:

```math
\begin{aligned}
\mathsf{holds}_k(A)_n(W,v)&\iff\exists \mathit{code},l,c.\;v=\mathsf{obj}(\mathit{flds},\mathit{code})\land\mathit{flds}(k)=l\land W(l)=(\_,c)\land\forall j<n,U\sqsupseteq W|_j,u.\;c_j(U,u)\Rightarrow u\in A_j(U),\\
\mathsf{along}^0_k(A)&=\mathsf{holds}_k(A),\qquad
\mathsf{along}^{d+1}_k(A)_n(W,v)\iff\exists\mathit{code}.\;v=\mathsf{obj}(\mathit{flds},\mathit{code})\land k\notin\mathit{flds}\land\mathsf{holds}_{\mathsf{proto}}(\mathsf{along}^d_k(A))_n(W,v),\\
\mathsf{meth}(\mu)_n(W,v)&\iff\forall m\in\mu.\;\exists d.\;\mathsf{along}^d_{m.\mathsf{key}}(\mathsf{on}_v(m))_n(W,v).
\end{aligned}
```

**Dictionaries (`dict`).** A `dict` clause extends `refs` with prototype freedom ($`\mathit{flds}(\mathsf{proto})=\varnothing`$), readonly index views $`\overline{\theta{:}D}`$, and writable index contracts $`\overline{\theta{:}^{s}C}`$ over **key classes** $`\theta \in \{\mathsf{strings}, \mathsf{numeric}, \mathsf{symbols}\}`$ (`IndexKeys`), where $`\mathsf{numeric}`$ consists of string keys spelled by `Number::toString`. Every writable index is also listed among the readonly views. Key-class inclusion $`\theta'\sqsubseteq\theta`$ (`IndexKeys.within`) holds for reflexivity and $`\mathsf{numeric}\sqsubseteq\mathsf{strings}`$; two classes overlap ($`\theta\between\theta'`$) when one is within the other. Checked membership approximations `numericKey?` (sound) and `notNumericKey` (complete by `numberToString_shape`) classify string keys against $`\mathsf{numeric}`$:

```math
\begin{aligned}
\mathsf{dictView}(\theta,D)_n(W,v)&\iff v=\ell\land\mathit{flds}(\mathsf{proto})=\varnothing\land\forall k,l.\;\mathit{flds}(k)=l\land k\in\theta\Rightarrow\exists c.\;W(l)=(\_,c)\land c_j\subseteq D_j,\\
\mathsf{dictCell}(\theta,s,C)_n(W,v)&\iff v=\ell\land\mathit{flds}(\mathsf{proto})=\varnothing\land\forall k,l.\;\mathit{flds}(k)=l\land k\in\theta\Rightarrow\exists r_l,c.\;W(l)=(r_l,c)\land s.\mathsf{permits}(r_l)\land c_j\equiv C_j.
\end{aligned}
```

#### The built-in array invariant

When a graph contains array types, `NormalGraph.builtins` records the built-in array triple $`\mathcal{B} = (P_{\mathcal{B}}, U_{\mathcal{B}}, N_{\mathcal{B}})`$: the `ArrayProto` row, the `unknown` (`source`) row, and excluded prototype keys (`ArrayBuiltins`). Every `refs`, `dict`, or `source` clause in such a graph is conjoined with the built-in array invariant $`\mathsf{Arr}_{\mathcal{B}}`$ ([SEMANTICS.md](SEMANTICS.md#the-array-invariant)), and function types read exceptions in $`\Xi_n(W,v)\iff v\in J\land\mathsf{Arr}_{\mathcal{B},n}(W,v)`$ (`builtinExc`):

```math
⟦c⟧^{\mathrm{row}}_n(W,v)\iff⟦c⟧_{\Xi,n}(W,v)\land\bigl(c\in\{\mathsf{refs},\mathsf{dict},\mathsf{source}\}\Rightarrow\mathsf{Arr}_{\mathcal{B},n}(W,v)\bigr).
```

$`P_{\mathcal{B}}`$ and $`U_{\mathcal{B}}`$ are evaluated at a fixed assignment (`ParameterInterpretation.builtinsAt`), independent of type-parameter assignments, keeping the invariant admissible and contractive (`arrayInvariant_adm`, `arrayInvariant_congr`). Coverage, meets, renamings, and instantiation preserve it (`builtinInvariant_of_member`, `meetLists_row`, `clauseImg_row`).

### Arrays

An internal array spine $`\mathsf{arr}(\vec\ell)`$ holds a list of optional element locations. A `list` clause is a conjunction of **tuple contracts** $`\tau`$, each specifying required positions $`\vec R`$, optional positions $`\vec O`$, an optional rest type $`E`$, a readonly flag, and a **presence mode** $`\pi \in \{\mathsf{dense}, \mathsf{readable}, \mathsf{sparse}\}`$:

```math
\begin{aligned}
\mathsf{Presence}_{\rm dense}(\tau,\vec\ell,j) &\iff \mathsf{none}\notin\vec\ell,\\
\mathsf{Presence}_{\rm sparse}(\tau,\vec\ell,j) &\iff \top,\\
\mathsf{Presence}_{\rm readable}(\tau,\vec\ell,j) &\iff \forall i.\;\vec\ell[i]=\mathsf{none}\Rightarrow\forall U\in\mathsf{World}_j.\;A_i(j,U,\mathsf{undefined}),\\
\mathsf{List}_\tau(k,W,\mathsf{arr}(\vec\ell)) &\iff \mathsf{Bounds}_\tau(\vec\ell)\land\mathsf{RequiredPresent}_\tau(\vec\ell)\land\mathsf{PresentContracts}_\tau(k,W,\vec\ell)\land\forall j<k.\;\mathsf{Presence}_{\tau.\mathsf{presence}}(\tau,\vec\ell,j).
\end{aligned}
```

$`\mathsf{Bounds}_\tau(\vec\ell)`$ enforces $`|\vec R| \le |\vec\ell| \le 2^{32}-1`$ (the ECMA-262 maximum array length; [ECMA-262](REFERENCES.md#ecma-262)) and $`|\vec\ell| \le |\vec R|+|\vec O|`$ when $`E=\varnothing`$. Presence is guarded below $`k`$, preserving contractiveness of recursive array types. Source `T[]` and `readonly T[]` use `readable` (permitting holes iff `undefined` inhabits $`T`$, commuting with generic substitution); tuple syntax and `Dense<T>` use `dense`; unrestricted array natives such as `map` on arbitrary callbacks return `sparse`. Presence is orthogonal to `readonly`.

### Functions and classes

A call signature $`(Q;\vec P)\to^{\varepsilon} B`$ specifies a receiver $`Q`$, parameter list $`\vec P`$, result $`B`$, and effect $`\varepsilon`$ (`EffectSignatures.Effect`). Trailing arguments may be omitted when their parameter types admit `undefined`. A variadic signature $`(Q;\vec P,\ldots P')\to^{\varepsilon} B`$ passes trailing actuals as an [argument pack](#argument-packs) at $`P'`$.

- `arrs L S`: invocable objects meeting fixed signatures $`L`$ and variadic signatures $`S`$.
- `callable φ⃗ L S M`: invocable objects additionally satisfying invariant property records $`\vec\varphi`$ (`CallableConjunctions.objectsT`) and host-relative methods $`M`$.
- `ctors L S φ⃗ ψ`: construct-only class objects satisfying construct signatures $`L`$, variadic construct signatures $`S`$, static invariant fields $`\vec\varphi`$ (`bagT`), and static readonly views $`\psi`$.

The denotation of `ctors` is:

```math
\begin{aligned}
⟦\mathsf{Ctors}(L;S;\vec\varphi;\psi)⟧_k(W,v)
&\iff \mathsf{Constructible}(v)\land\mathsf{CtorSigs}(L;S)_k(W,v)\land\forall\varphi\in\vec\varphi.\;\mathsf{bag}(\varphi)_k(W,v)\land\mathsf{views}(\psi)_k(W,v).
\end{aligned}
```

Because `Invocable` and `Constructible` are disjoint in the calculus, `ctors` meets neither `arrs` nor `callable`. TypeScript's top object types are encoded as unions of empty clauses:

```math
⟦\mathtt{Function}⟧ = ⟦\mathsf{arrs}(\varnothing;\varnothing)⟧ \cup ⟦\mathsf{ctors}(\varnothing;\varnothing)⟧,
\qquad
⟦\mathtt{object}⟧ = ⟦\mathsf{Ref}(\varnothing)⟧ \cup ⟦\mathtt{Function}⟧,
\qquad
⟦\{\}⟧ = \mathtt{boolean}\cup\mathtt{number}\cup\mathtt{string}\cup\mathtt{bigint}\cup\mathtt{symbol}\cup⟦\mathtt{object}⟧.
```

### Argument packs

An **argument pack** clause $`\mathsf{Pack}(\tau_0\land\cdots\land\tau_m)`$ denotes a family of argument lists (its value denotation is empty). Writing $`\mathsf{pos}_\tau(i)`$ for the type at index $`i`$ ($`R_i`$, then $`O_{i-|\vec R|}`$, then $`E`$):

```math
⟦\mathsf{Pack}(\vec\tau)⟧^{\mathsf{args}}_k(W,\vec v) \iff \forall\tau\in\vec\tau.\; |\vec R|\le|\vec v|\land(E=\varnothing\Rightarrow|\vec v|\le|\vec R|+|\vec O|)\land\forall i.\;\mathsf{pos}_\tau(i)=A\Rightarrow v_i\in A_k(W).
```

Element membership is evaluated at the current level $`k`$; the call or constructor step supplies the step-index guard.

## Parameter and scheme rows

A label in a `NormalGraph` (`Types/PositiveGraphs.lean`) resolves to one of four row kinds (`GraphRows.GraphRow`):

1. **Clause row**: a finite union of clauses.
2. **Parameter row** (`param`): denotes the graph assignment's value/argument family restricted to the binder's sort (`selectParameter`: source values for `value`, spines for `spine`, argument lists for `arguments`, both with packability for `packed`; [EXPRESSION-TYPING.md](EXPRESSION-TYPING.md#sorts-and-categories)).
3. **Scheme row** (`scheme`) $`(\vec p;\Sigma;\beta;\Sigma_\ldots)_\kappa`$: a polymorphic callable ($`\kappa=\mathsf{call}`$) or constructor ($`\kappa=\mathsf{new}`$) meeting its signatures at every assignment of binders $`\vec p`$ admitted by the graph's `SchemeDomain` $`\mathcal{D}_s`$ and satisfying bounds $`\beta`$ (read at the enclosing assignment $`\eta`$ below level $`j`$):
4. **Meet row** (`meet`) $`p\sqcap\vec q\sqcap\vec c`$: the intersection of value parameter (or scheme) rows $`p, \vec q`$ with clause union $`\vec c`$ (modeling bounded or intersected type parameters such as `T & DepSafe` and `U extends T`).

With $`⟦A⟧^\eta=\bigcup_{i\in A}⟦i⟧^\eta`$, the graph denotation is the guarded fixed point (`qDenoteWithArgs`):

```math
⟦i⟧^\eta_n =
\begin{cases}
\eta(i)\cap\mathrm{sort}(i) & i\ \text{a parameter row},\\[2pt]
\bigl\{\,v\;\bigm|\;\mathsf{Callee}_\kappa(v)\land\forall j\le n.\;\forall\vec X\in\mathcal D_s.\;
  \mathsf{Bounded}_j(\vec X)\Rightarrow v\in_j⟦\mathsf{body}_\kappa(\Sigma;\Sigma_\ldots)⟧^{\eta[\vec p\mapsto\vec X]}\,\bigr\}
  & i\ \text{a scheme row},\\[2pt]
⟦p⟧^\eta_n\cap\textstyle\bigcap_{q\in\vec q}⟦q⟧^\eta_n\cap\bigcup_{c\in\vec c}⟦c⟧^\eta_n & i\ \text{the meet row}\ p\sqcap\vec q\sqcap\vec c,\\[2pt]
\textstyle\bigcup_{c\in G(i)}⟦c⟧^\eta_n & i\ \text{a clause row},
\end{cases}
```

where $`\mathsf{body}_{\mathsf{call}} = \mathsf{arrs}`$, $`\mathsf{body}_{\mathsf{new}} = \mathsf{ctors}`$, $`\mathsf{Callee}_{\mathsf{call}} = \mathsf{Invocable}`$, and $`\mathsf{Callee}_{\mathsf{new}} = \mathsf{Constructible}`$. Quantifying over $`j \le n`$ enforces downward closure; reading bounds below $`j`$ preserves contractiveness and admissibility (`QInv`). Because no syntactic check reads `NormalGraph.env`, every accepted derivation holds uniformly across all admitted parameter assignments ([Reynolds 1983](REFERENCES.md#reynolds-1983); `TolerantFrames.nodeChecked_reassign`). Only clause rows expand under `expand`; parameter, scheme, and meet rows are abstract rows (`Opaque` in coverage).

Infinite non-regular generic families are finitely presented by parameterized type equations in [RECURSIVE-EQUATIONS.md](RECURSIVE-EQUATIONS.md).

## Conjunction and normalization

Normalization puts a positive body into disjunctive normal form (`PositiveNormalization.meet`, `meetLists`), pushing $`\land`$ over $`\lor`$ to pairwise clause meets:

```math
\mathrm{nf}(\bot)=\bot,\qquad
\mathrm{nf}(c)=c,\qquad
\mathrm{nf}(P\lor Q)=\mathrm{nf}(P)\lor\mathrm{nf}(Q),\qquad
\mathrm{nf}(P\land Q)=\textstyle\bigvee\{\,e\in c\land d\mid c\in\mathrm{nf}(P),\,d\in\mathrm{nf}(Q),\,\mathsf{consistent}(e)\,\}.
```

Pairwise clause meet (`meet_sound`):
- `top` is the identity ($`\mathsf{top}\land c = c`$); `source` meets `top` at `source`, `list`/`pack` at $`\bot`$, and every other clause at that clause.
- Clauses of distinct outer shapes meet at $`\bot`$.
- Primitives follow their lattice (including `int`, `numIn`, and `strIn`).
- Structured clauses of matching shape concatenate their constraint lists without unfolding operands:
  - `refs` / `dict`: joins the first invariant operands (preserving `StorageRole`), concatenates remaining invariant operands, views, optional fields, methods, own-key bounds, stable keys, and (for `dict`) readonly/writable index contracts; `refs ∧ dict` yields `dict`.
  - `arrs` / `callable`: concatenates signatures; `callable ∧ callable` and `callable ∧ arrs` yield `callable` concatenating records, signatures, and methods.
  - `ctors`: concatenates construct signatures, static records, and static views.
  - `list` / `pack`: concatenates tuple contract lists.
  - `view f ms ∧ view f' ms'`: equals `view f (ms ++ ms')` when $`f = f'`$, and $`\bot`$ otherwise.

**Consistency filtering.** A `refs` or `dict` clause whose own-key bounds exclude a key required by its invariant operands or views is uninhabited at every level and dropped (`Clause.consistent`, `semWithArgs_consistent`). In contrast, incompatible invariant field contracts (such as $`\mathsf{Ref}\{a:\mathsf{null}\}\land\mathsf{Ref}\{a:\mathsf{bool}\}`$) are inhabited at level 0 and therefore retained.

### Recursive normalization

Normalizing a formula graph label-by-label preserves guardedness and finiteness because operands are already labels. The wire protocol ([REQUEST-PROTOCOL.md](REQUEST-PROTOCOL.md#clauses)) admits only normalized clause rows, so the Lean verifier consumes normal graphs by construction. `meet_sound` proves pairwise meet soundness; whole-graph DNF equivalence is not separately mechanized.

## Subtyping

Subtyping is organized in three layers: **clause coverage** ($`\Delta;\kappa;S\vdash c\sqsubseteq d`$), coinductive **covered pairs** over a finite obligation table $`\Delta`$ with externally proved scheme instances $`\kappa`$, and **scheme instantiation** with checked certificates. Write $`\Delta^{\pm}(A,B)`$ for $`\Delta(A,B)\land\Delta(B,A)`$.

### Clause coverage

Every clause is covered by `top`; every clause except `top` and `list` is covered by `source` (`sourceClause_sound`). Primitives cover identically, singletons cover under their family or tag set, and tag sets cover by set inclusion (`numIn`, `strIn`) or elementwise decomposition (below). Typed arrays cover identically by format with method coverage:

```math
\frac{f = f'\qquad \Delta;\kappa;S\vdash (\varnothing;\mu)\sqsubseteq_{\mathsf{meth}}\mu'}
     {\Delta;\kappa;S\vdash \mathsf{view}(f,\mu)\sqsubseteq \mathsf{view}(f',\mu')}.
```

#### Records

With $`\Phi=\varphi_0\cdots\varphi_m`$ the source's invariant storage positions and $`\mathsf{slots}(\Phi;\psi;\omega)`$ its combined invariant (writable, with role), view (readonly), and optional slots:

```math
\frac{\begin{array}{c}
\forall j,(\kappa{:}^{s'}B)\in\varphi'_j.\;\exists(\kappa{:}^{s}A)\in\Phi.\;s=s'\land\Delta^{\pm}(A,B)\qquad
\forall(\kappa{:}B)\in\psi'.\;\exists(\kappa{:}A)\in\Phi\,\psi.\;\Delta(A,B)\lor(\kappa=\mathtt{length}\land(\sigma_{\mathrm{arr}}{:}\_)\in\Phi\,\psi\land\mathbb{N}\subseteq B)\\
\forall(\kappa{:}^{r'}_{s'}B)\in\omega'.\;\mathsf{opt}_\Delta(\Phi;\psi;\omega;\beta)(\kappa{:}^{r'}_{s'}B)\qquad
\Delta;\kappa;S\vdash(\Phi\,\psi;\mu;\beta)\sqsubseteq_{\mathsf{meth}}\mu'\qquad
\forall b'\in\beta'.\;\beta\vdash b'\qquad
\sigma'\subseteq\sigma
\end{array}}
{\Delta;\kappa;S\vdash\mathsf{Ref}(\Phi;\psi;\omega;\mu;\beta;\sigma)\sqsubseteq\mathsf{Ref}(\varphi'_0\cdots\varphi'_k;\psi';\omega';\mu';\beta';\sigma')}
```

where optional coverage (`CoversOptional`) and own-key bound entailment (`CoversBounds`) are:

```math
\begin{aligned}
\mathsf{opt}_\Delta(\Phi;\psi;\omega;\beta)(\kappa{:}^{r'}_{s'}B) &\iff
  \bigl(\exists(\kappa{:}^{r}_{s}A)\in\mathsf{slots}(\Phi;\psi;\omega).\;\Delta(A,B)\land(r'=\mathsf{w}\Rightarrow r=\mathsf{w}\land s=s'\land\Delta(B,A))\bigr)
  \lor(\beta\nvDash\kappa\land\beta\nvDash\mathsf{proto}),\\
\beta\vdash\mathsf{outside}\,N' &\iff \forall\kappa\in N'.\;\beta\nvDash\kappa,
\qquad
\beta\vdash\mathsf{among}\,K' \iff \exists\,\mathsf{among}\,K\in\beta.\;\forall\kappa\in K.\;\kappa\in K'\lor\beta\nvDash\kappa.
\end{aligned}
```

#### Dictionaries and records

- **`dict ⊑ refs`**: drops index contracts and checks the `refs` premises.
- **`dict ⊑ dict`**: checks `refs` premises, each target readonly index $`(\theta'{:}D')`$ covered by a source readonly index $`(\theta{:}D)`$ with $`\theta'\sqsubseteq\theta\land\Delta(D,D')`$, and each target writable index $`(\theta'{:}^{s'}C')`$ matched by a source writable index $`(\theta{:}^{s}C)`$ with $`\theta'\sqsubseteq\theta\land s=s'\land\Delta^{\pm}(C,C')`$, within every overlapping source readonly index and admitted optional field, and with every source own-key bound **keeping** $`\theta'`$ (`KeyBound.keeps`: an $`\mathsf{outside}\,N`$ bound excluding no key of $`\theta'`$ other than `proto` and `spine`) unless $`C'`$ is uninhabited (`Uninhabited`).
- **`refs ⊑ dict`** (`CoversKeys`): requires an $`\mathsf{among}\,K\in\beta`$ with $`\mathsf{proto}\notin K`$, every $`\kappa\in K`$ potentially in $`\theta'`$ covered by a source field/view within $`D'`$ (and equivalent to $`C'`$ at matching role), and every target writable index uninhabited.

#### Methods

A target method $`m`$ is covered (`CoversMethods`) by:
1. a source method $`m'\in\mu`$ of the same key with contravariant parameters/host constraints and covariant results/schemes;
2. a source field or view $`(m.\mathsf{key}{:}F)\in\Phi\,\psi`$ holding arrows (or a known row $`(F,L,M)\in\kappa`$) whose receiver covers $`S`$ or some $`T\in m.\mathsf{this}`$, or a generic scheme row $`F`$ whose receiver is binder-free and covers $`S`$ and whose signatures cover each scheme of $`m.\mathsf{schemes}`$ up to binder renaming (`CoversByScheme`);
3. a prototype-chain lookup up to depth 16 (`CoversByProto`, `ProtoHolds`) when $`\beta\nvDash m.\mathsf{key}`$ and $`(\mathsf{proto}{:}P)\in\Phi\,\psi`$.

#### Arrays and packs

Writable `list` contracts are invariant in length structure and element types (`CoversShape`); readonly `list` contracts delegate to covariant `pack` coverage (`CoversTuple`). Both require presence coverage (`CoversPresence`): `dense` covers all modes; every mode covers `sparse`; `readable` covers `readable`; `sparse` covers `readable` when every target position admits `undefined`; `readable` covers `dense` when every source position excludes `undefined`.

```math
\frac{\mathsf{PresenceCovers}(\Delta,\tau,\tau')\quad \tau,\tau'\ \text{writable}\quad |\vec R|=|\vec R'|\quad |\vec O|=|\vec O'|\quad \forall i.\;\Delta^{\pm}(\mathsf{pos}_\tau(i),\mathsf{pos}_{\tau'}(i))}
     {\Delta\vdash\tau\sqsubseteq_{\mathsf{list}}\tau'}
\qquad
\frac{\mathsf{PresenceCovers}(\Delta,\tau,\tau')\quad \tau'\ \text{readonly}\quad \Delta\vdash\tau\sqsubseteq_{\mathsf{pack}}\tau'}
     {\Delta\vdash\tau\sqsubseteq_{\mathsf{list}}\tau'}
```

For packs, positions up to $`N=\max(|\vec R|+|\vec O|,|\vec R'|+|\vec O'|)`$ decide all indices:

```math
\frac{|\vec R'|\le|\vec R|\qquad (E'=\varnothing\Rightarrow E=\varnothing\land |\vec R|+|\vec O|\le|\vec R'|+|\vec O'|)\qquad \forall i\le N.\;\mathsf{pos}_\tau(i)=A\Rightarrow\exists B.\;\mathsf{pos}_{\tau'}(i)=B\land\Delta(A,B)}
     {\Delta\vdash\tau\sqsubseteq_{\mathsf{pack}}\tau'}.
```

### Function and class coverage

`arrs` covers `arrs`; `callable` covers `arrs` (forgetting properties and methods) and `callable` (checking invariant fields, methods, and signatures). Each target fixed signature $`(Q;\vec C)\to^{\varepsilon'} D`$ is derived from source fixed/variadic signatures $`L,S`$ by `CallArrow` ($`\Delta;L,S\vdash (Q;\vec C)\Rightarrow^{\varepsilon'} D`$):

```math
\frac{(Q_0;\vec A)\to^{\varepsilon} B\in L\quad \Delta(Q,Q_0)\quad \Delta(\vec C,\vec A)\quad (B=\bot\lor\Delta(B,D))\quad \varepsilon\succeq\varepsilon'}
     {\Delta;L,S\vdash (Q;\vec C)\Rightarrow^{\varepsilon'} D}\ \textsf{source}
\qquad
\frac{\bot\in\{Q\}\cup\vec C}{\Delta;L,S\vdash (Q;\vec C)\Rightarrow^{\varepsilon'} D}\ \textsf{empty}
```

```math
\frac{\Delta;L,S\vdash (Q;\vec C\,A\,\vec C')\Rightarrow^{\varepsilon'} D\quad \Delta;L,S\vdash (Q;\vec C\,A'\,\vec C')\Rightarrow^{\varepsilon'} D}
     {\Delta;L,S\vdash (Q;\vec C\,(A\lor A')\,\vec C')\Rightarrow^{\varepsilon'} D}\ \textsf{union}
\qquad
\frac{\Delta;L,S\vdash (Q;\vec C)\Rightarrow^{\varepsilon'} B\quad \Delta;L,S\vdash (Q;\vec C)\Rightarrow^{\varepsilon'} B'\quad \forall i\in B,k\in B'.\;\mathsf{compatible}_G(i,k)\Rightarrow\Delta(\{i\},D)}
     {\Delta;L,S\vdash (Q;\vec C)\Rightarrow^{\varepsilon'} D}\ \textsf{combine}
```

together with receiver union splitting (`recvUnion`) and variadic-source elimination (`rest`). Here $`\mathsf{compatible}_G(i,k)`$ is a sufficient outer-shape overlap test. Target variadic signatures are covered by wider variadic source signatures (`RestCovers`) or by a fixed source signature when the target rest is an exact tuple pack (`FixedCoversPack`).

**Classes.** A target construct signature $`\vec C\Rightarrow^{\varepsilon'} D`$ is covered by a source construct signature $`\vec A\Rightarrow^{\varepsilon} B`$ with $`(\Delta(\vec C,\vec A)\lor\bot\in\vec C)`$, $`\Delta(B,D)`$, and $`\varepsilon\succeq\varepsilon'`$ (`Effect.covers`). Static invariant fields are invariant at matching storage roles (`covers_bags_sound`); static readonly views are covariant (`covers_bag_views_sound`).

### Covered pairs

A pair $`(A,B)`$ in table $`\Delta`$ is **covered** (`PairOk`) when:
1. **Same kind** (`SameKind`): both value kind or both argument-list kind.
2. **Abstract rows** (`Opaque`): every parameter or scheme row of $`A`$ is in $`B`$ (or $`B`$ contains `top`), or a scheme row of $`A`$ is covered by a scheme row of $`B`$ via kernel F<: subtyping (`SchemeCoversWith`: identical or renamed binders, source bounds subset of target bounds, body coverage); meet rows of $`A`$ are discharged by their parameters (`meetBelow`), by a scheme part, or by covering their clauses (`meetSources`); target meet rows of $`B`$ are discharged part-by-part (`MeetOpaque`).
3. **Clause coverage**: every split part of every clause of $`A`$ (and of remaining meet rows $`\mathsf{mcl}_G(A,B)`$) is either identical to a clause of $`B`$ (`Same`), covered by a clause of $`B`$, or (for `numIn`/`strIn`) decomposed elementwise across target clauses (`ClauseCovered.sound`).

In inference-rule form:

```math
\frac{\mathsf{SameKind}(A,B)\qquad \mathsf{Opaque}(A,B)\qquad \forall a\in\mathsf{split}(\mathsf{cl}_G(A)\mathbin{+\!\!+}\mathsf{mcl}_G(A,B)).\;a\in\mathsf{cl}_G(B)\lor\exists b\in\mathsf{cl}_G(B).\;\Delta;\kappa;A\vdash a\sqsubseteq b}
     {\Delta;\kappa\vdash (A,B)\ \mathsf{covered}}.
```

`splitClause` splits `bool` into `boolLit true` and `boolLit false`; all other clauses are unchanged. Every cyclic premise appears under a guarded operand, so a valid table holds at all levels and parameter assignments (`family_sound`).

### Candidate selection

To avoid quadratic clause-by-clause comparisons across large discriminated unions, the structural engine filters target clauses to a syntax-directed subset $`\mathsf{cand}_B(a) \subseteq \mathsf{cl}_G(B)`$ (`ClauseSelection.candidates`) using five proved exclusion rules (`ClauseSelection.lean`):

| Rule | Excludes target clause $`b`$ for source clause $`a`$ when | Proved lemma |
| --- | --- | --- |
| **R1. Outer shape** | $`b \notin \{\mathsf{top}, \mathsf{source}\}`$ and $`\sigma(b) \ne \sigma(a)`$ | `covers_shape` |
| **R2. Primitive cells** | $`a, b`$ primitive and $`b`$ does not admit $`a`$'s cell/tag set | `covers_prim` |
| **R3. Literal discriminants** | $`b`$ fixes a key $`f`$ (other than `length`) at a ground union $`B_f`$, and every source entry $`(f{:}A)`$ has a literal excluded by $`B_f`$ | `covers_litExcl` |
| **R4. Required keys** | $`a, b`$ are `refs`/`dict` and $`b`$ fixes a key at which $`a`$ has neither field nor view | `covers_keyExcl` |
| **R5. Dictionary bound** | $`a`$ is `refs`, $`b`$ is `dict`, and $`a`$ has no prototype-free `among` bound | `covers_boundExcl` |

Together, `covers_candidate` proves every covering target clause survives filtering under any sound premise relation. Soundness is immediate from $`\mathsf{cand}_B(a) \subseteq \mathsf{cl}_G(B)`$ (`mem_candidates`). `SelectionPreservation.valid_selected` proves that every valid closed family remains valid when restricted to candidates. During search (`SearchBudget.select`), table growth and greatest-fixed-point pruning inspect only candidates, and any structural comparison that fails under selection falls back to the unrestricted target clause list (`InstanceImageCheck.general`).

Two semantic non-absorption laws constrain decomposition:
- Incompatible field discriminants ($`\mathsf{Ref}\{f{:}x\}\land\mathsf{Ref}\{f{:}y\}`$) are inhabited at level 0 and do not simplify to $`\bot`$.
- Discriminant fields do not distribute over unions: $`\mathsf{Ref}(;\,\mathit{done}{:}\mathsf{bool}) \not\subseteq \mathsf{Ref}(;\,\mathit{done}{:}\mathsf{true}) \cup \mathsf{Ref}(;\,\mathit{done}{:}\mathsf{false})`$ because a field's type is a lifetime storage contract (contrast [TypeScript 30779](REFERENCES.md#typescript-30779)).

### Instances of a scheme row

Eliminating a scheme row $`i = (\vec p;\Sigma;\beta;\Sigma_\ldots)`$ at type arguments $`\vec\theta`$ separates **image correctness** from **universal elimination**:

```math
\frac{\begin{array}{c}
i=(\vec p;\Sigma;\beta;\Sigma_\ldots)\quad |\vec\theta|=|\vec p|\quad \forall p.\;\theta_p:\mathsf{kind}(p)\quad \forall(p,B)\in\beta.\;G\vdash\theta_p\le B\\
\mathsf{InstanceImages}_G(\eta,\vec p\mapsto\vec\theta)\quad T\equiv_G\mathsf{arrs}(L;M)\quad \forall\tau\in L.\;\exists\sigma\in\Sigma.\;\sigma[\vec\theta/\vec p]\sqsubseteq_{\mathsf{sig}}\tau\quad \forall\tau\in M.\;\exists\sigma\in\Sigma_\ldots.\;\sigma[\vec\theta/\vec p]\sqsubseteq_{\mathsf{sig}}\tau
\end{array}}
{G\vdash \{i\}\le T}\ \textsf{inst}
```

where signature subsumption $`\sigma'\sqsubseteq_{\mathsf{sig}}\tau`$ checks contravariant receivers/arguments/rests, covariant results, and effect coverage $`\varepsilon_\sigma\succeq\varepsilon_\tau`$ (`inst_covers_sound`). Free-variable certificates (`FreeOk`) track parameter dependencies so nested-scheme contexts restrict to free rows (`enter`), keeping finite instance tables bounded (`table_instanceImages`); over equation stores, image correctness is discharged directly by syntactic substitution ([RECURSIVE-EQUATIONS.md §3](RECURSIVE-EQUATIONS.md#3-metatheory)). Meet-row images fold `meetLists` over parameter images (`meetOk`).

## Certificates

A subtype certificate carries root and prototype-member instantiation choices (`SubtypeChoices`); the checker recomputes the structural dependency table (`growTable`), prunes unsupported pairs (`gfp`), and validates the resulting family (`checkStructural`). The common entry point `checkUsing` selects identity, validated variance ([RECURSIVE-EQUATIONS.md §4.3](RECURSIVE-EQUATIONS.md#43-variance)), scheme instantiation (`compareInstArrsState`), or guarded structural coverage (`compareStructural`). Soundness (`checkUsing_sound`):

```math
\mathrm{checkUsing}(G,I,S,T,p)=\mathsf{true}
\Longrightarrow
\forall\eta,n,W,x.\; ⟦S⟧^\eta_G(n,W,x)\Rightarrow ⟦T⟧^\eta_G(n,W,x)
```

for both value and argument-list components. Instance proposals are untrusted (`matchRow` in `Programs/CertificateProducer.lean`).

## Limits

- The clause language has no negation or set difference.
- Subtyping is sound and incomplete for the step-indexed model (for example, incompatible invariant contracts are never proved empty, and `compatible` tests outer shapes only).
- DNF normalization has worst-case exponential size; whole-graph formula-to-DNF equivalence is unmechanized.
- Lowering from TypeScript syntax to type graphs is trusted ([DESIGN.md](DESIGN.md#trust-surface)).

## Lean files and validation

All modules live under `lean/Verification/`:

| Module | Contents |
| --- | --- |
| [`Semantics/Worlds/StorageRoles.lean`](../lean/Verification/Semantics/Worlds/StorageRoles.lean) | `StorageRole`, `Stored`, `permits_unique` |
| [`Semantics/Safety/Safety.lean`](../lean/Verification/Semantics/Safety/Safety.lean) | `callsT`, `restsT`, `Safe` |
| [`Types/Types.lean`](../lean/Verification/Types/Types.lean) | `viewT`, `viewsT`, `arrayLenT`, `optT`, `SlotContract`, `IndexKeys`, `dictViewT`, `dictCellT`, `KeyBound`, `ownKeysT`, `listT`, `ctorsT`, `ctorRestsT` |
| [`Types/ReferenceConjunctions.lean`](../lean/Verification/Types/ReferenceConjunctions.lean) | `refsT`, admissibility, congruence |
| [`Types/MethodMembers.lean`](../lean/Verification/Types/MethodMembers.lean) | `methodT`, `along`, `holdsAt`, `onHost`, `boundTo` |
| [`Types/CallableConjunctions.lean`](../lean/Verification/Types/CallableConjunctions.lean) | `objectsT`, `propsT`, `merge`, `calls_merge` |
| [`Types/PositiveNormalization.lean`](../lean/Verification/Types/PositiveNormalization.lean) | `Clause`, `ValueSort`, `semWithArgs`, `intT`, `meet`, `meet_sound`, `Clause.consistent`, `meetLists` |
| [`Types/GraphRows.lean`](../lean/Verification/Types/GraphRows.lean) | `GraphRow` label-independent row representation |
| [`Types/PositiveGraphs.lean`](../lean/Verification/Types/PositiveGraphs.lean) | `NormalGraph`, `SchemeDomain`, `ArrayBuiltins`, `arrayInvariant`, `qDenoteWithArgs`, `schemeSemWithArgs` |
| [`Types/PositiveRules.lean`](../lean/Verification/Types/PositiveRules.lean) | `CoversWith`, `CallArrow`, `SchemeCoversWith`, `CoversByProto`, `CoversByScheme`, `ClauseCovered.sound` |
| [`Types/SchemeInstances.lean`](../lean/Verification/Types/SchemeInstances.lean) | `FreeOk`, `TableOk`, `InstanceImages`, `table_instanceImages`, `inst_covers_sound` |
| [`Types/PairFamilies.lean`](../lean/Verification/Types/PairFamilies.lean) | `PairOk`, `FamilyValid`, `pairs_sound`, `family_sound` |
| [`Types/ClauseSelection.lean`](../lean/Verification/Types/ClauseSelection.lean) | R1–R5 (`covers_shape`, `covers_prim`, `covers_litExcl`, `covers_keyExcl`, `covers_boundExcl`, `covers_candidate`) |
| [`Types/SelectionPreservation.lean`](../lean/Verification/Types/SelectionPreservation.lean) | `prem_sound_closed`, `valid_selected` |
| [`Types/PositiveCertificates.lean`](../lean/Verification/Types/PositiveCertificates.lean) | `growTable`, `gfp`, `checkStructural`, `compareInstArrsState`, `compareUsing_sound`, `checkUsing_sound` |
| [`Types/ResolutionDescriptors.lean`](../lean/Verification/Types/ResolutionDescriptors.lean), [`Types/QualifiedGraphs.lean`](../lean/Verification/Types/QualifiedGraphs.lean), [`Types/QualifiedTemplateEmbedding.lean`](../lean/Verification/Types/QualifiedTemplateEmbedding.lean) | Qualified generic parameters and template embedding |
| [`Types/CellUnion.lean`](../lean/Verification/Types/CellUnion.lean), [`Types/ProtoFree.lean`](../lean/Verification/Types/ProtoFree.lean), [`Types/NativePromiseSeparation.lean`](../lean/Verification/Types/NativePromiseSeparation.lean) | Cell absorption, prototype-free clauses, native `Promise` separation |

The library builds with `cd lean && lake build` using no `sorry` and only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`.
