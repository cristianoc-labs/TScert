# Recursive generic types as equations

Generic declarations such as TypeScript's `Promise` define non-regular infinite families of types that no finite type graph can present. Each declaration is represented as a parameterized type equation; a type is a finite term applying definitions to arguments, unfolded one step on demand under the step-indexed semantics of [SEMANTICS.md](SEMANTICS.md) and [POSITIVE-TYPES.md](POSITIVE-TYPES.md). Members of a family are related by syntactic substitution (for instantiation) and parametric coinductive assumptions (for subtyping).

The Lean mechanization ([§8](#8-mechanization)) covers §§2, 3, 4.1, and 4.2–4.4. Lowering of source declarations (§5) is part of the trusted input boundary.

## 1. The problem

A finite type graph presents a *regular* type with finitely many distinct subtrees. Generic declarations such as `Promise` are *non-regular* ([Solomon 1978](REFERENCES.md#solomon-1978)):

```ts
interface Promise<T> {
  then<R>(f: (x: T) => R): Promise<R>;
  catch<R>(f: (e: unknown) => R): Promise<T | R>;
}
```

Unfolding `Promise<number>` reaches `Promise<number | R>`, then `Promise<number | R | R'>`, producing infinitely many distinct types. Because the step-indexed semantics admits infinitely many nodes via guarded fixed points, the verifier keeps types finite by naming applications symbolically, unfolding lazily, and checking subtyping via finite parametric rules.

## 2. Type definitions

### 2.1 Syntax

Terms extend the positive clauses of [POSITIVE-TYPES.md](POSITIVE-TYPES.md) with type variables $`\alpha, \beta`$, applications of named definitions, and intersections:

```math
\tau \;::=\; \alpha \;\mid\; D\langle\tau_1,\ldots,\tau_n\rangle \;\mid\; c(\tau_1,\ldots,\tau_k) \;\mid\; \tau\lor\tau \;\mid\; \tau\land\tau \;\mid\; \bot.
```

Here $`c`$ ranges over positive type constructors (records, dictionaries, arrays, functions, classes, primitives, typed arrays, argument packs), and callable/construct signatures may be quantified ($`\forall\vec\beta\le\vec\rho.\,\sigma`$).

A **program of definitions** is a finite system of equations

```math
D\langle\alpha_1,\ldots,\alpha_n\rangle \;=\; \tau_D,
```

with $`\mathrm{fv}(\tau_D)\subseteq\{\vec\alpha\}`$ and $`\tau_D`$ *contractive* (a constructor, union of constructors, or quantified signature). For example:

```math
\mathit{Promise}\langle\alpha\rangle=\{\ \mathit{then}:\forall\beta.\,(\alpha\to\beta)\to\mathit{Promise}\langle\beta\rangle,\ \ \mathit{catch}:\forall\beta.\,(\top\to\beta)\to\mathit{Promise}\langle\alpha\lor\beta\rangle\ \}.
```

### 2.2 Meaning

An application unfolds by capture-avoiding substitution into its definition body:

```math
⟦D\langle\vec\tau\rangle⟧^\eta \;=\; ⟦\tau_D[\vec\tau/\vec\alpha]⟧^\eta,
\qquad
⟦\tau\land\sigma⟧^\eta \;=\; ⟦\tau⟧^\eta \cap ⟦\sigma⟧^\eta.
```

Contractiveness places every recursive application beneath a constructor whose operands are read at a strictly smaller step index, so the step-indexed fixed point exists uniquely. Exact semantic intersection is forced by substitution commutativity ([§3](#3-metatheory)) once $`\alpha\land\rho`$ occurs in a body.

## 3. Metatheory

Three proved lemmas hold uniformly for both value and argument-list denotations:

**Lemma 1 (support).** If $`\eta`$ and $`\theta`$ agree on $`\mathrm{fv}(\tau)`$, then $`⟦\tau⟧^\eta = ⟦\tau⟧^\theta`$.

**Lemma 2 (congruence).** If $`⟦\tau_i⟧^\eta = ⟦\sigma_i⟧^\theta`$ for every $`i`$, then $`⟦D\langle\vec\tau\rangle⟧^\eta = ⟦D\langle\vec\sigma\rangle⟧^\theta`$.

*Proof sketch.* Induction on step index $`n`$. Constructors read operands below $`n`$; quantified signatures compare instances pairwise; argument lists at $`n`$ use the values established at $`n`$. Allowing distinct environments $`\eta,\theta`$ lets the lemma relate applications with independently bound quantifiers. $`\square`$

**Lemma 3 (substitution).** For simultaneous, capture-avoiding, sort-preserving substitution,

```math
⟦\tau⟧^{\eta[\vec\alpha\mapsto⟦\vec\sigma⟧^\eta]} = ⟦\tau[\vec\sigma/\vec\alpha]⟧^\eta.
```

*Proof sketch.* Structural induction on the finite term $`\tau`$; applications invoke Lemma 2 and intersections distribute over unions. $`\square`$

The subtyping and program-typing checkers are parameterized over an `InstanceImageCheck` interface carrying a sound image check and any inclusions already proved in the graph (`Answered.images`). Syntactic substitution (`EquationCertificates`) and finite closed instance tables ([POSITIVE-TYPES.md](POSITIVE-TYPES.md#instances-of-a-scheme-row)) are its two instances.

## 4. Subtyping

Coinductive subtyping over a finite pair table ([Amadio and Cardelli 1993](REFERENCES.md#amadio-and-cardelli-1993), [Brandt and Henglein 1998](REFERENCES.md#brandt-and-henglein-1998)) handles regular types, while non-regular families require infinitely many monomorphic pairs (such as `Promise<number | β | …> ≤ Promise<number | string | β | …>`). Parametric assumptions collapse those infinite families into finite constrained judgments.

**Undecidability and fragment.** Semantic inclusion is undecidable and not recursively enumerable already for readonly record definitions with growing arguments (by reduction from simple-language inclusion; [Friedman 1976](REFERENCES.md#friedman-1976)). On readonly records where one side is regular, inclusion is decidable on paper (conjectured EXPTIME-complete via pushdown/finite-state simulation; [Kučera and Mayr 2010](REFERENCES.md#kučera-and-mayr-2010)). The rules below are sound and incomplete.

**Source-universe intersection.** For the source-value universe $`J`$ (`source`), clause shapes and quantified callables establish $`A \subseteq J`$ (`sourceClause_sound`, `sourceTy_sound`), yielding $`A \subseteq J \implies P \cap A \subseteq P \cap J`$ (`meetBelow_sound`) and $`A \subseteq A \cap J`$ (`meet_target_value`).

### 4.1 Quantified signatures

Quantified signatures are compared under the decidable kernel rule of $`\mathrm{F}_{<:}`$ ([Pierce 1994](REFERENCES.md#pierce-1994)), with rigid target binders and contravariant bounds:

```math
\frac{\vec{\rho}'\le\vec\rho\qquad \sigma\le\sigma'[\vec\alpha/\vec\beta]\qquad \vec\alpha\notin\mathrm{fv}(\forall\vec\beta.\,\sigma')}
{\forall\vec\alpha\le\vec\rho.\,\sigma\ \le\ \forall\vec\beta\le\vec{\rho}'.\,\sigma'}.
```

Soundness follows from Lemma 3.

### 4.2 Parametric assumptions

A **parametric assumption** $`a`$ pairs a constrained inclusion with a finite auxiliary pair table $`T_a`$ over its variables:

```math
a \;=\; \forall\vec\alpha\vec\beta.\ \Pi_a \Rightarrow D\langle\vec\alpha\rangle \le D'\langle\vec\beta\rangle,
```

where $`\Pi_a`$ is a finite set of variable hypotheses $`\gamma \le \delta`$. Fixing a set $`\mathcal{A}`$ of assumptions, operand premises are derived by $`\Pi;T\vdash A\sqsubseteq B`$ (with $`l`$ ranging over atoms and $`A,B`$ over unions):

```math
\frac{(A,B)\in T}{\Pi;T\vdash A\sqsubseteq B}\ \textsf{Tab}
\qquad
\frac{(A',B')\in T\qquad (A,B)=(A',B')\rho\ \text{for bound-variable renaming}\ \rho}{\Pi;T\vdash A\sqsubseteq B}\ \textsf{TabRen}
\qquad
\frac{\forall l\in A.\;\Pi;T\vdash l\sqsubseteq B}{\Pi;T\vdash A\sqsubseteq B}\ \textsf{Union}
\qquad
\frac{l\in B}{\Pi;T\vdash l\sqsubseteq B}\ \textsf{Mem}
```

```math
\frac{(\gamma\le\delta)\in\Pi\qquad \delta\in B}{\Pi;T\vdash\gamma\sqsubseteq B}\ \textsf{Hyp}
\qquad
\frac{(\gamma\le\delta)\in\Pi\qquad \delta\land\rho\in B}{\Pi;T\vdash\gamma\land\rho\sqsubseteq B}\ \textsf{MeetHyp}
\qquad
\frac{\forall\vec\alpha\vec\beta.\ \Pi_a\Rightarrow D\langle\vec\alpha\rangle\le D'\langle\vec\beta\rangle\in\mathcal A\qquad D'\langle\vec\sigma\rangle\in B\qquad \forall(\gamma\le\delta)\in\Pi_a.\;\Pi;T\vdash\gamma\theta\sqsubseteq\delta\theta}
{\Pi;T\vdash D\langle\vec\tau\rangle\sqsubseteq B}\ \textsf{Inst}
```

with $`\theta = [\vec\tau/\vec\alpha,\vec\sigma/\vec\beta]`$. Because $`\textsf{Inst}`$ recurses on strict subterms, $`\sqsubseteq`$ is decidable. A pair is **covered** ($`\Pi;T\vdash A\le B`$) when every clause of $`A`$'s one-step unfolding is covered by $`B`$'s under [clause coverage](POSITIVE-TYPES.md#clause-coverage) with operand premises in $`\sqsubseteq`$, quantified signatures compared by §4.1, and variables discharged by membership or $`\Pi`$. An assumption is **valid** when its conclusion and all pairs in $`T_a`$ are covered:

```math
\frac{\forall(A,B)\in T_a\cup\{(D\langle\vec\alpha\rangle,D'\langle\vec\beta\rangle)\}.\;\Pi_a;T_a\vdash A\le B}
{\vdash a\ \mathsf{valid}}\ \textsf{Valid}.
```

**Theorem 1 (soundness).** If every $`a\in\mathcal{A}`$ is valid, then for every $`a\in\mathcal{A}`$, every step index $`n`$, and every $`\eta\models_n\Pi_a`$, the conclusion of $`a`$ and every pair in $`T_a`$ hold at $`\eta`$ and step $`n`$ (values and argument lists).

*Proof sketch.* Strong induction on $`n`$ (values before argument lists), with inner structural induction on $`\sqsubseteq`$. Guarded operands read premises strictly below $`n`$; $`\textsf{Inst}`$ invokes the outer induction hypothesis at the substituted environment via Lemma 3; argument lists at $`n`$ use a simultaneous variant whose hypotheses hold below $`n`$ and for values at $`n`$. $`\square`$

### 4.3 Variance

A **variance assignment** $`V`$ assigns each parameter position $`i`$ of each definition $`D`$ a value in the lattice $`\mathsf{none} < \mathsf{co}, \mathsf{contra} < \mathsf{inv}`$, standing for the empty-table assumption:

```math
a_D^V = \forall\vec\alpha\vec\beta.\ \Pi_D^V\Rightarrow D\langle\vec\alpha\rangle\le D\langle\vec\beta\rangle,
\qquad
\Pi_D^V = \{\alpha_i\le\beta_i\mid V_D(i)\in\{\mathsf{co},\mathsf{inv}\}\}\cup\{\beta_i\le\alpha_i\mid V_D(i)\in\{\mathsf{contra},\mathsf{inv}\}\}.
```

```math
\frac{\forall D.\;\mathcal A_V\vdash a_D^V\ \mathsf{valid}}{V\ \mathsf{valid}}\ \textsf{VarValid}
\qquad
\frac{V\ \mathsf{valid}\qquad \forall i.\;(\tau_i\le\sigma_i\ \text{if}\ V_D(i)\in\{\mathsf{co},\mathsf{inv}\})\land(\sigma_i\le\tau_i\ \text{if}\ V_D(i)\in\{\mathsf{contra},\mathsf{inv}\})}
{D\langle\vec\tau\rangle\le D\langle\vec\sigma\rangle}\ \textsf{Var}
```

**Computation.** The checker computes $`V`$ once per strongly connected component of the definition reference graph (`Equations.componentVariances`, `Equations.settle`, proved sound by `CheckedVariances.sound` and `Variances.sound`):

1. Order SCCs bottom-up (dependencies first).
2. Initialize candidates to the least fixpoint of polarity equations ($`\mathsf{co}`$ in results and readonly views, $`\mathsf{contra}`$ in parameters, $`\mathsf{inv}`$ in writable fields/elements and bounds, composing through nested applications).
3. Validate each member by $`\textsf{Valid}`$ against $`\mathcal{A}_V`$.
4. Demote any failing member to all-$`\mathsf{inv}`$, drop any member failing at all-$`\mathsf{inv}`$, and repeat for at most $`2k+1`$ rounds over the component's $`k`$ generic members.
5. Re-validate all surviving members jointly with variable well-formedness; drop the component's variances on failure.

Pairs not derived by $`\textsf{Var}`$ fall back to coinductive unfolding with $`\textsf{TabRen}`$; non-renaming recurrence with strictly growing arguments is refused at its third occurrence.

### 4.4 Instantiation

Quantified elimination follows standard $`\mathrm{F}_{<:}`$ instantiation ([Pierce 1994](REFERENCES.md#pierce-1994)):

```math
\frac{\vec\tau\le\vec\rho[\vec\tau/\vec\alpha]\qquad \sigma[\vec\tau/\vec\alpha]\le\sigma'}
{\forall\vec\alpha\le\vec\rho.\,\sigma\ \le\ \sigma'}\ \textsf{Inst}_\forall
```

combined with intersection introduction for target intersections of arrows and abstract rows (`instanceTarget_value`):

```math
\frac{S\le A\qquad S\le P_1\qquad\cdots\qquad S\le P_k}{S\le A\cap P_1\cap\cdots\cap P_k}.
```

The executable comparison kernel (`compareUsingCore`, `compareInstArrsState`) discharges bound premises with the same rules (including nested instantiation, validated variance, and binder renaming), refusing cyclic bound assumptions on an unfinished instance unless discharged structurally. Candidate instantiation (`Proposals`) tries unification, argument-only unification, and structural matching lazily, validating candidates in order via `compareInstancesState` (`compareInstancesState_sound`). Within one comparison over a fixed equation store, completed successful sub-judgments are cached (`CheckedComparison`). Both dependency discovery and instance-bound descent share a frontier-round budget; the kernel returns established inclusion, not-established, or resource exhaustion, and acceptance theorems cover established inclusion only.

### 4.5 Example

Polarity equations assign `Promise` candidate $`\mathsf{co}`$ (covariant in `then`'s callback parameter-of-parameter and in `catch`'s result). Validating $`\forall\alpha\beta.\ \alpha\le\beta\Rightarrow\mathit{Promise}\langle\alpha\rangle\le\mathit{Promise}\langle\beta\rangle`$:
- `then`: after renaming quantifiers, $`(\beta\to\gamma)\le(\alpha\to\gamma)`$ reduces to $`\alpha\le\beta`$ (`Hyp`); results are identical.
- `catch`: $`\mathit{Promise}\langle\alpha\lor\gamma\rangle\le\mathit{Promise}\langle\beta\lor\gamma\rangle`$ closes by $`\textsf{Inst}`$ on the assumption itself with $`\alpha\lor\gamma\sqsubseteq\beta\lor\gamma`$ (`Union`, `Hyp`, `Mem`).

Hence `Promise<number> ≤ Promise<number | string>` follows directly by `Var`, while `Cell<T> = { v: T }` receives $`\mathsf{inv}`$ and requires equivalence of arguments.

## 5. From source

Declaration lowering (`Source/Equations/Lowering.lean`) compiles TypeScript declarations into finite equation systems whose definition count is bounded by source size:

- **Interfaces, classes, and object aliases** become parameterized definitions with base types met into their bodies.
- **Generic methods** become quantified signatures; type-parameter defaults are elaboration hints, and every concrete instance is checked against bounds.
- **Type literals** inside definitions are λ-lifted into auxiliary definitions over their free type variables (`L⟨γ⃗⟩ = literal`).
- **Packed binders** used both as values and as rest argument packs share one packed-sort parameter $`\alpha`$ (value and pack components; [EXPRESSION-TYPING.md](EXPRESSION-TYPING.md#packed-binders)).
- **Other aliases** are inlined; unguarded cycles (such as `type T<X> = X | T<[X]>`) are refused.
- **Written type applications** check declaration bounds over the compacted equations under the standard comparison budget ([OBLIGATION-DIAGNOSTICS.md](OBLIGATION-DIAGNOSTICS.md#direct-obligations)).
- **Callable intersections** (`Record & Function`) are combined into `callable` clauses only at ground intersections during lowering, outside the scope of substitution.

Compaction merges structurally identical lifted literal templates, retaining one representative name for diagnostics.

## 6. Trust and acceptance

- **Trusted:** parsing and lowering of source type declarations into equations.
- **Untrusted search:** in-Lean candidate instance proposals and table discovery (`CertificateProducer`, `PositiveCertificates`).
- **Checked in Lean:** equation well-formedness (scoping, arity, contractiveness), variance computation (§4.3), substitution image equality, bound satisfaction, signature coverage, and parametric table validity (Theorem 1).

`mode8Accepted_sound` (`Source/Claims/PassUnitRun.lean`) states unit safety directly over the unit's checked equation store (a finite type graph is the zero-parameter special case).

## 7. Related work

- Parameterized recursive type definitions follow [Solomon 1978](REFERENCES.md#solomon-1978); here checking validates certificates and computes variances.
- Parametric assumptions generalize regular coinductive subtyping ([Amadio and Cardelli 1993](REFERENCES.md#amadio-and-cardelli-1993), [Brandt and Henglein 1998](REFERENCES.md#brandt-and-henglein-1998)) to non-regular families. Unlike nominal expansive inheritance ([Kennedy and Pierce 2007](REFERENCES.md#kennedy-and-pierce-2007)), definitions here are structural and self-comparisons rely on per-position variance.
- Suspended applications resemble closures in explicit substitution calculi ([Abadi et al. 1991](REFERENCES.md#abadi-cardelli-curien-and-lévy-1991)), delaying unfolding while executing substitution eagerly without type-level $`\beta`$-reduction.

## 8. Mechanization

Intersection trees flatten, sort, and deduplicate operands while preserving single-operand wrappers (which exclude argument-list members; `Equations.meetOf_denote`, `meet_noArguments`). Bound variables are represented by the application that introduces them, making capture avoidance hold by construction and quantifier comparison an explicit renaming (§4.1).

| Concept | Lean module |
| --- | --- |
| Definitions, terms, and unfolding (§2) | [`Types/EquationGraphs.lean`](../lean/Verification/Types/EquationGraphs.lean) |
| Intersection tree normalization and soundness (§2.2, §8) | [`Types/EquationMeets.lean`](../lean/Verification/Types/EquationMeets.lean) |
| Lemma 1 (support) | [`Types/EquationSupport.lean`](../lean/Verification/Types/EquationSupport.lean) |
| Lemma 2 (congruence) | [`Types/EquationCongruence.lean`](../lean/Verification/Types/EquationCongruence.lean) |
| Lemma 3 (substitution) | [`Types/EquationSubstitution.lean`](../lean/Verification/Types/EquationSubstitution.lean) |
| Substitution-based `InstanceImageCheck` (§3) | [`Types/EquationCertificates.lean`](../lean/Verification/Types/EquationCertificates.lean) |
| Quantified signatures (§4.1), assumptions and Theorem 1 (§4.2) | `Types/PositiveRules.lean`, `Types/SchemeInstances.lean`, `Types/PairFamilies.lean`, `Types/PositiveCertificates.lean` |
| Budgeted comparison, variance, and instantiation (§4.2–4.4) | `Types/PositiveCertificates.lean` (`compareUsingCore_sound`, `compareInstArrsState_sound`, `compareStructural_sound`) |
| Variance computation and `Var` soundness (§4.3) | [`Types/EquationFamilies.lean`](../lean/Verification/Types/EquationFamilies.lean) |
| Qualified templates and ordinary dependency regions | [`Types/QualifiedTemplateEmbedding.lean`](../lean/Verification/Types/QualifiedTemplateEmbedding.lean), [`Types/EquationDomains.lean`](../lean/Verification/Types/EquationDomains.lean) |
| Equation well-formedness validator | [`Types/EquationValidator.lean`](../lean/Verification/Types/EquationValidator.lean) |
| JSON term encoding | [`Types/EquationJson.lean`](../lean/Verification/Types/EquationJson.lean) |
| Source declaration lowering (§5) | [`Source/Equations/Lowering.lean`](../lean/Verification/Source/Equations/Lowering.lean) |

Wire encodings are in [REQUEST-PROTOCOL.md](REQUEST-PROTOCOL.md) and [SOURCE-CLAIMS.md](SOURCE-CLAIMS.md#encoding).
