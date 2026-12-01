# Arithmetic: integers, lengths and bounds

This document specifies the integer and relational fact layer (`IndexFact`) that the single pass carries through each unit's control-flow graph: linear integer inequalities over values, array lengths, typed-array lengths, string lengths, and bitmask projections along field paths; preconditions, single- and two-state postconditions; type and loop invariants; guarded, quantified, indexed-element, and spine-separation facts.

The surface JSDoc syntax (`@requires`, `@ensures`, `@invariant`, `@representation`) is owned by [ANNOTATIONS.md](ANNOTATIONS.md#the-clause-language). Expression typing rules consuming these facts are in [EXPRESSION-TYPING.md](EXPRESSION-TYPING.md) ([writes at a checked index](EXPRESSION-TYPING.md#writes-at-a-checked-index), [reads below the length](EXPRESSION-TYPING.md#reads-below-the-length), [typed arrays](EXPRESSION-TYPING.md#typed-arrays), [code points](EXPRESSION-TYPING.md#code-points)). Frame conditions preserving them are in [FOOTPRINTS.md](FOOTPRINTS.md#frame-conditions) ([element regions](FOOTPRINTS.md#element-regions)), and audited string-method contracts are in [SOURCE-CONTRACTS.md](SOURCE-CONTRACTS.md#string-method-postconditions).

## Linear facts

A **linear fact** (`Linear.Fact` in `Semantics/Footprints/Linear.lean`) over integer variables is $`c\cdot x \le d`$ or $`c\cdot x \ne d`$ with integer coefficients $`c_i`$ and integer bound $`d`$, stored in canonical sorted form (`Linear.normalize`). A **linear certificate** is a sequence of checked steps (`Linear.check`, proved `Linear.check_sound`):

```math
\frac{a_j\cdot x\le b_j\ \ (j\in J)\qquad \lambda_j\in\mathbb{N}\qquad g\ge 1\qquad
      \sum_j\lambda_j a_j=g\,c\qquad \Bigl\lfloor\frac{\sum_j\lambda_j b_j}{g}\Bigr\rfloor\le d}
     {c\cdot x\le d}\ \textsf{combine}
\qquad
\frac{c\cdot x\le d\qquad c\cdot x\ne d}{c\cdot x\le d-1}\ \textsf{strict}
\qquad
\frac{0\le b\qquad b<0}{F}\ \textsf{absurd}
```

Strict inequality is $`x-y\le -1`$; equality is two opposing inequalities. The certificate search (`Linear.prove`, `Linear.entails_sound`) runs Fourier–Motzkin elimination over facts connected to the goal with subsumption pruning (`Linear.subsume`) and disequality tightening (`Linear.strengthen_holds`):

```math
\frac{c\cdot x\ne d\qquad K\vdash c\cdot x\le d}{c\cdot x\le d-1}
\qquad
\frac{c\cdot x\ne d\qquad K\vdash -c\cdot x\le -d}{-c\cdot x\le -d-1}\ \textsf{strengthen}.
```

The system is sound and incomplete over $`\mathbb{Z}`$.

**Terms and `IndexFact`.** Linear variables (`HeapKnowledge.Term`) name a root slot $`x`$, a data-field path $`p`$, an optional entry-state flag (`atEntry`), and a **term kind**: safe-integer value ($`x.p`$), array spine length ($`|x.p| \le 2^{32}-1`$), typed-array descriptor length ($`\mathrm{view}(x.p) < 2^{53}`$), UTF-16 string length ($`\mathrm{strLength}(x.p) \le 2^{53}-1`$), or 32-bit bitmask projection ($`(x.p \mathbin{\&} m)`$, $`0 \le m < 2^{31}`$):

```math
\begin{aligned}
\mathrm{read}(\rho,h,x) &= \rho(x),\qquad
\mathrm{read}(\rho,h,x.p.f) = v \iff \mathrm{read}(\rho,h,x.p)=\mathsf{objAt}\,fs\,c\,i\land fs(f)=\ell\land h(\ell)=v,\\
\mathrm{int}(k)(\rho,h) &\iff \exists b,i.\;\rho(k)=\mathsf{num}\,b\land\mathrm{SafeInt}(b,i),\\
⟦x.p⟧_{\rho,h} &= i \iff \exists b.\;\mathrm{read}(\rho,h,x.p)=\mathsf{num}\,b\land\mathrm{SafeInt}(b,i),\\
⟦|x.p|⟧_{\rho,h} &= n \iff \mathrm{spine}(\mathrm{read}(\rho,h,x.p))=s\land h(s)=\mathsf{arr}\,\ell\land n=|\ell|\le 2^{32}-1,\\
⟦\mathrm{view}(x.p)⟧_{\rho,h} &= n \iff \mathrm{read}(\rho,h,x.p)=\mathsf{viewAt}\,fs\,i\,s\,t\,n\land n<2^{53},\\
⟦\mathrm{strLength}(x.p)⟧_{\rho,h} &= n \iff \mathrm{read}(\rho,h,x.p)=\mathsf{str}\,s\land n=|\mathit{units}(s)|\le 2^{53}-1,\\
\mathrm{linear}(F)(\rho,h) &\iff (\forall t\in\mathrm{vars}(F).\;⟦t⟧_{\rho,h}\ \text{defined})\land F\ \text{holds at}\ t\mapsto⟦t⟧_{\rho,h}.
\end{aligned}
```

`IndexFact` (`Semantics/Footprints/IndexFacts.lean`) comprises: `index`, `length`, `bound`, `int`, `pastSafe`, `linear`, `either`, `guarded`, `element` (array element witness), `fieldRead` (field-read witness), `every` (quantified interval fact), `atIndex` (single-element fact), `apart` (element-region separation), `spineApart` (spine separation), `elemSpineApart` (nested element-spine separation), and `same` (slot equality witness).

**Entailment and range axioms.** Entailment (`HeapKnowledge.entailsKnown`, proved `entailsKnown_sound`) reads unconditional linear facts together with intrinsic bounds $`0\le|x|\le 2^{32}-1`$, $`0\le\mathrm{view}(x)\le 2^{53}-1`$, $`0\le\mathrm{strLength}(x)\le 2^{53}-1`$, and—when needed—safe-integer value ranges $`-(2^{53}-1)\le t\le 2^{53}-1`$ for every defined value term (`valueRange_holds`):

```math
\frac{\mathrm{lin}(\Sigma)\vdash F}{K\vdash F}
\qquad
\frac{\mathrm{lin}(\Sigma)\cup\{-(2^{53}-1)\le t\le 2^{53}-1\mid t\ \text{value term defined in}\ \Sigma\}\vdash F}{K\vdash F}\ \textsf{value-range}.
```

**The read bridge.** A current read link $`x.f\mapsto v`$ identifies terms rooted at $`v`$ with terms rooted at $`x.f`$ (`HeapKnowledge.readBridge`):

```math
\frac{x.f\mapsto v\in\Sigma}{⟦v.p⟧_{\rho,h}=⟦x.f.p⟧_{\rho,h},\quad ⟦|v.p|⟧_{\rho,h}=⟦|x.f.p|⟧_{\rho,h},\quad ⟦\mathrm{view}(v.p)⟧_{\rho,h}=⟦\mathrm{view}(x.f.p)⟧_{\rho,h}}\ \textsf{read-bridge}.
```

Every check expands knowledge bidirectionally along read links (`lowerAtoms_holds`, `restateReads_holds`, `liftTerm_eq`), and dropped slots are first restated along links (`restateReads`) and eliminated via Fourier–Motzkin (`HeapKnowledge.eliminateIndices`, `Linear.eliminateAll`).

**Basic introduction rules:**

```math
\frac{\mathrm{SafeInt}(b,i)}{r\leftarrow\mathsf{num}\,b\dashv\mathrm{int}(r),\ r=i}\ \textsf{int-literal}
\qquad
\frac{\mathrm{int}(x)}{r\leftarrow x\dashv\mathrm{int}(r),\ r=x}\ \textsf{int-copy}
\qquad
\frac{\Gamma(s)\equiv_G\mathsf{list}(\tau)}{r\leftarrow\mathsf{lenOf}(s)\dashv\mathrm{int}(r),\ 0\le r\le 2^{32}-1}\ \textsf{length-range}
```

<!-- generated: string-rules -->
<!-- Verification.ArithmeticRules.strLength, proved by Verification.ArithmeticRules.strLength_sound -->

```math
\frac{}
     {K\vdash r\leftarrow s.\mathtt{length}\dashv \mathrm{int}(r),\ r=\mathrm{strLength}(s)}
     \ \textsf{Str-Length}\quad s:\mathit{String}
```

<!-- Verification.ArithmeticRules.strRead, proved by Verification.ArithmeticRules.strRead_sound -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{strLength}(s)\quad K\vdash i<2^{32}-1}
     {K\vdash r\leftarrow s[i]\dashv \mathrm{strLength}(r)=1}
     \ \textsf{Str-Read}\quad s:\mathit{String},\ i:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.concat, proved by Verification.ArithmeticRules.concat_sound -->

```math
\frac{}
     {K\vdash r\leftarrow s+s'\dashv \mathrm{strLength}(r)=\mathrm{strLength}(s)+\mathrm{strLength}(s')}
     \ \textsf{Concat}\quad s,s':\mathit{String}
```
<!-- end generated: string-rules -->

The pass emits Str-Length and Concat (`Bridges.lengthReadAtoms_entry`, `concatAtoms_entry`); Str-Read is stated in the rule table for completeness. Comparisons of safe integers and numeric-literal tag tests state exact integer relations (because safe integers exclude `NaN`, and `Number::equal` coincides with integer equality on safe integers; `numberEqual_safe`, `numEqIndices_holds`):

```math
\frac{}{K\vdash c\leftarrow a\lhd b\dashv (a\lhd b\ \text{if}\ c),\ (\neg(a\lhd b)\ \text{if}\ \neg c)}\ \textsf{int-compare}
\qquad
\frac{}{K\vdash c\leftarrow a\ \texttt{===}\ b\dashv (a=b\ \text{if}\ c),\ (a\ne b\ \text{if}\ \neg c)}\ \textsf{int-equal}
\qquad
\frac{\mathrm{SafeInt}(b,k)\quad x\in[s]\quad\mathrm{int}(x)}{s\ \textsf{passes}\ \mathsf{numEq}\,b\dashv x=k\quad\mid\quad s\ \textsf{fails}\ \mathsf{numEq}\,b\dashv x\ne k}\ \textsf{num-equal}
```

**Integrality and `SafeInt`.** Ground types whose clauses all sit below `int` introduce `int(x)` (and literal singletons introduce $`r=k`$; `IndexWrites.typeInt_sound`). Conversely, `PromiseCalls.intRefine` refines any slot with $`K\vdash\mathrm{int}(x)`$ to the `int` clause in the step's sequent (`envOk_intRefine`):

```math
\frac{\Gamma(x)=c_1\mid\cdots\mid c_m\qquad c_1,\ldots,c_m\le\mathsf{int}}{K\vdash \mathrm{int}(x)}\ \textsf{type-int}
\qquad
\frac{K\vdash\mathrm{int}(x)\qquad \Gamma(x)=c_1\mid\cdots\mid c_m\qquad \exists i.\;c_i\not\le\mathsf{int}}{\Gamma\vdash_K x:\mathsf{int}}\ \textsf{int-refine}
```

**Sums reaching** $`2^{53}`$. Two non-negative safe integers bounded by $`a+b \le 2^{53}`$ add either to their exact safe-integer sum or to the exact double $`2^{53}`$ (`IndexFact.pastSafe`, proved `SafeIntegers.add_two53`, `pastSafe_not_safe`). Knowing `int(r)` resolves each $`F \lor \mathrm{past}(r)`$ disjunct to $`F`$ (`releasePast`).

**Arithmetic rules.** All binary arithmetic and bitwise rules are defined as data in `Semantics/Footprints/ArithmeticRules.lean` (`ArithmeticRules.rules_sound`, with commutativity `binop_comm` for `&`, `|`, `^`, `*`) and consumed by `IndexWrites.ruleAtoms_holds`, with $`M = 2^{53}-1`$:

<!-- generated: arithmetic-rules -->
<!-- Verification.ArithmeticRules.add, proved by Verification.ArithmeticRules.add_sound -->

```math
\frac{\mathrm{int}(a)\quad \mathrm{int}(b)\quad K\vdash -M\le a+b\le M}
     {K\vdash r\leftarrow a+b\dashv \mathrm{int}(r),\ r=a+b}
     \ \textsf{Add}\quad a,b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.sub, proved by Verification.ArithmeticRules.sub_sound -->

```math
\frac{\mathrm{int}(a)\quad \mathrm{int}(b)\quad K\vdash -M\le a-b\le M}
     {K\vdash r\leftarrow a-b\dashv \mathrm{int}(r),\ r=a-b}
     \ \textsf{Sub}\quad a,b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.scale, proved by Verification.ArithmeticRules.scale_sound -->

```math
\frac{\mathrm{int}(a)\quad K\vdash b=c\quad K\vdash -M\le c\,a\le M}
     {K\vdash r\leftarrow a\cdot b\dashv \mathrm{int}(r),\ r=c\,a}
     \ \textsf{Scale}\quad a,c:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.shr, proved by Verification.ArithmeticRules.shr_sound -->

```math
\frac{\mathrm{int}(a)\quad K\vdash b=d\quad d'=d\bmod 32\quad K\vdash -2^{31}\le a<2^{31}}
     {K\vdash r\leftarrow a\mathbin{\texttt{>>}}b\dashv \mathrm{int}(r),\ 2^{d'}r\le a\le 2^{d'}r+2^{d'}-1}
     \ \textsf{Shr}\quad a,d:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.maskRange, proved by Verification.ArithmeticRules.maskRange_sound -->

```math
\frac{\mathrm{int}(b)\quad K\vdash 0\le b<2^{31}}
     {K\vdash r\leftarrow x\mathbin{\&}b\dashv \mathrm{int}(r),\ 0\le r\le b}
     \ \textsf{Mask}\quad x:\mathit{Num},\ b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.maskBound, proved by Verification.ArithmeticRules.maskBound_sound -->

```math
\frac{\mathrm{int}(b)\quad K\vdash 0\le b}
     {K\vdash r\leftarrow x\mathbin{\&}b\dashv \mathrm{int}(r),\ r\le b}
     \ \textsf{Mask}\quad x:\mathit{Num},\ b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.shl, proved by Verification.ArithmeticRules.shl_sound -->

```math
\frac{\mathrm{int}(a)\quad K\vdash b=d\quad d'=d\bmod 32\quad K\vdash -2^{31}\le 2^{d'}a<2^{31}}
     {K\vdash r\leftarrow a\mathbin{\texttt{<<}}b\dashv \mathrm{int}(r),\ r=2^{d'}a}
     \ \textsf{Shl}\quad a,d:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.bitOr, proved by Verification.ArithmeticRules.bitOr_sound -->

```math
\frac{\mathrm{int}(a)\quad \mathrm{int}(b)\quad K\vdash 0\le a<2^{31}\quad K\vdash 0\le b<2^{31}}
     {K\vdash r\leftarrow a\mathbin{|}b\dashv \mathrm{int}(r),\ a\le r,\ b\le r,\ r\le a+b}
     \ \textsf{Or}\quad a,b:\mathit{SafeInt}
```
<!-- end generated: arithmetic-rules -->

**Bounds from linear facts.** Comparisons against a `length` atom state `bound` directly (`lengthAtoms_holds`), and linear entailment discharges both non-strict and strict bounds (`HeapKnowledge.lengthBound_sound`):

```math
\frac{x'\in[x]\quad |x'|\ \text{defined}\quad \mathrm{int}(k)\quad K\vdash 0\le k\le |x'|\quad K\vdash k\le 2^{32}-2}{\mathrm{bound}(x,k)}\ \textsf{bound-linear}
\qquad
\frac{x'\in[x]\quad |x'|\ \text{defined}\quad \mathrm{int}(k)\quad K\vdash 0\le k\le |x'|-1}{\mathrm{bound}_<(x,k)}\ \textsf{bound-linear-strict}
```

## Terms for bindings held in cells

A mutable binding captured by a closure is stored in a cell object at slot $`c`$ with field `value` ([SOURCE-ELABORATION.md](SOURCE-ELABORATION.md#slot-or-cell)). Any term over such a binding $`x`$ lowers (`termRoot` in `Source/Lowering/State.lean`) to the path term rooted at $`c.\mathsf{value}`$:

```math
\frac{x\ \text{held in cell at}\ c}{⟦x.p⟧_{\rho,h}=⟦c.\mathsf{value}.p⟧_{\rho,h},\quad ⟦|x.p|⟧_{\rho,h}=⟦|c.\mathsf{value}.p|⟧_{\rho,h},\quad ⟦\mathrm{view}(x.p)⟧_{\rho,h}=⟦\mathrm{view}(c.\mathsf{value}.p)⟧_{\rho,h}}\ \textsf{cell-term}.
```

Updates (`++x`, `x++`, `x += n`, `x -= n`) execute via ordinary field read, arithmetic, and field write rules (`write-link`, `read-bridge`), requiring no dedicated cell-arithmetic rule.

## Preconditions

A callable signature's precondition `pre` ([ANNOTATIONS.md](ANNOTATIONS.md#requires-c)) constrains call positions (`0` receiver, $`i+1`$ the $`i`$-th argument):

```math
f\in⟦(\vec A)\Rightarrow_{\phi}^{P}R⟧\iff\forall r,\vec a,h.\;\vec a\in⟦\vec A⟧\land P[0\mapsto r,\ i+1\mapsto a_i](h)\Rightarrow f(r,\vec a)\ \text{safe at}\ R\ \text{within}\ \phi.
```

- **Code and unit entry:** graph code of arity $`n`$ assumes `pre` at entry (`GraphCode.codeEntryIndices`, `TypingBasics.PreAt`, `Effect.pre_frame`); module units assume `Request.entryIndices` in `mode8Accepted_sound` (`EntryHolds`).
- **Call sites:** every call establishes `pre` renamed to call slots (`call-requires`, `PromiseCalls.preconditionHolds_sound`).
- **Restrictions:** preconditions are rejected on async functions, rest/pattern parameters, closures with optional/defaulted parameters, and `this` references without an explicit `this` parameter. Exported preconditions are matched between provider and importer (`writtenImport`, `importedArrow`).

## Postconditions

A signature's normal-exit postcondition `ensures` ([ANNOTATIONS.md](ANNOTATIONS.md#ensures-c)) constrains exit positions (`0` return value, `1` receiver, $`i+2`$ the $`i`$-th argument). On normal return of a selected fixed call, `call-ensures` (`PromiseCalls.ensuresCall_sound`) adds the renamed facts:

```math
\frac{\Gamma;\Pi;\Sigma\vdash_G r\leftarrow \mathrm{invoke}(f,x,\vec y):A\dashv \Pi;\Sigma'\qquad \text{at signature}\ \mathcal F_\epsilon}
     {\Gamma;\Pi;\Sigma\vdash_G r\leftarrow \mathrm{invoke}(f,x,\vec y):A\dashv \Pi;\Sigma',\ \epsilon.\mathsf{ensures}[0\mapsto r,\ 1\mapsto x,\ i+2\mapsto y_i]}\ \textsf{call-ensures}.
```

Written `@ensures` clauses are supported on synchronous, single-signature, non-nested module declarations with plain named parameters; a parameter may appear outside `old(…)` only when the body never reassigns it (`parameterKept`). The declaring unit proves every postcondition at every reachable return via `return-ensures` (`GraphCode.returnsEnsure`, `goto_ensures`, `PassUnit.EnsuresClause`).

### Two-state postconditions

An entry term $`\mathrm{old}(t)`$ (`atEntry: true`) evaluates $`t`$ in the invocation's fixed entry state $`\varepsilon = (\varepsilon.\mathrm{env}, \varepsilon.\mathrm{heap})`$ (`Term.reroot`):

```math
⟦\mathrm{old}(\langle k,p,q\rangle)⟧_{\varepsilon,\rho,h} = ⟦\langle k,\mathrm{frame}(p),q\rangle⟧_{\varepsilon,\varepsilon.\mathrm{env},\varepsilon.\mathrm{heap}}.
```

At function entry, `SinglePass.startIdentities` records $`t = \mathrm{old}(t)`$ for every entry term whose definedness is entailed by the entry facts (entry-term definedness is an explicit entry obligation because step-indexed type membership does not enforce unbounded path shape at budget 1).

At a call site, two-state postconditions compose with the caller's pre-call linear facts $`C`$ and step-effect relations (kept terms and grown lengths; `growth_holds`) by existential elimination of before-state variables (`HeapKnowledge.Entry`, `entry_sound`, `PromiseCalls.callEntry_holds`, `HeapKnowledge.Composer.fact_holds`):

```math
\frac{B(b)\qquad |x|_{\mathrm{after}}=b+n\qquad b\ \text{reads}\ |x|_{\mathrm{before}}}{B(|x|_{\mathrm{after}}-n)}\ \textsf{compose}
\qquad
\frac{\exists b.\;C\land\forall i<b.\;\varphi(i,b)\qquad C\vdash t'\le b}{\forall i<t'.\;\exists b.\;C\land\varphi(i,b)}
```

Composition is sound and incomplete: it drops quantified bounds that reduce only to non-term affine expressions, ignores conditional/quantified caller facts in $`C`$, eliminates before-names per quantified body atom independently, and drops facts referencing non-slot positions.

## Type invariants

A type alias or interface `R` with `/** @invariant C */` ([ANNOTATIONS.md](ANNOTATIONS.md#invariant-c-on-a-type)) defines a heap predicate $`I_R(o, h)`$ over paths of `this`. For a **sealed handle** (an opaque/branded type declaring `@representation T`), paths resolve through record or record-intersection type `T` (`tools/declaration-graph.mts`), and the handle denotes `T` ([EXPRESSION-TYPING.md](EXPRESSION-TYPING.md#a-handle-means-its-representation)).

On synchronous module function declarations, the front end (`recordInvariants` in `tools/fragment-statements.mts`) elaborates invariants of named types to function boundary obligations:

```math
\frac{f(\ldots,p_i:T_i,\ldots):T\qquad T_i\ \text{names}\ R}{\mathsf{pre}_f \ni I_R[\mathtt{this}\mapsto i+1]}\ \textsf{invariant-requires}
\qquad
\frac{f(\ldots):T\qquad T\ \text{names}\ R}{\mathsf{ensures}_f \ni I_R[\mathtt{this}\mapsto 0]}\ \textsf{invariant-ensures}
\qquad
\frac{f(\ldots,p_i:T_i,\ldots):T\qquad T_i\ \text{names}\ R\qquad p_i\ \text{unassigned in}\ f}{\mathsf{ensures}_f \ni I_R[\mathtt{this}\mapsto i+2]}\ \textsf{invariant-returns}
```

Between boundaries, invariant facts are carried and framed like any other `IndexFact`. At returns, `GraphCode.returnsEnsure` tracks input-entry slots (`trackTable`, `edgesTrack_sound`) and discharges `ensures` (including object-literal field read links from `HeapExpressionRules.freshLinks`):

```math
\frac{\forall \ell\mapsto(e,\mathsf{ret})\in P.\;\;\Gamma_\ell\ \text{empty}\lor A_\ell=\emptyset\lor \Sigma^{\mathit{out}}_\ell\vdash F[0\mapsto 0,\ q+1\mapsto s+1\ \text{for}\ (s,q)\in T_\ell]\ \ (F\in\mathsf{ensures})}{P\ \text{returns}\ \mathsf{ensures}}\ \textsf{return-ensures}.
```

## Guarded clauses

**Linear disjunctions (`IndexFact.either`).** Disjunctions of linear facts distribute over conjunctions, admit case splitting up to nesting depth 8 (`caseEntails_sound`, `guardEntails_sound`), and release their surviving arm on branch edges when the other arm contradicts known linear facts (`HeapKnowledge.releaseEither_holds`).

**Guarded facts (`IndexFact.guarded`).** A guard tests a path against any of the eight `GuardTag` predicates (`null`, `undefined`, `true`, `false`, `notNull`, `notUndef`, `notTru`, `notFls`) via `GuardTag.holds`:

```math
\mathrm{guarded}(x.p, g, B)(\rho, h) \iff \exists v.\;\mathrm{readGuard}(h, \rho(x), p) = v \land (\mathrm{GuardTag.holds}(g, v) \lor B(\rho, h)).
```

Guards are eliminated by branch observations contradicting $`g`$ (`guard-eliminate`), by slot types contradicting $`g`$ (`guard-typed`), and introduced by tag witness (`guard-tag`), matching source guard (`guard-match`), or entailed body (`guard-body`):

```math
\frac{\mathrm{guarded}(x.p,g,B)\in\Sigma\quad \mathrm{reads}_\Sigma(x.p)=y\quad o\ \text{refutes}\ g}{\Sigma\vdash y\ \text{observed}\ o\dashv\Sigma, B}\ \textsf{guard-eliminate}
\qquad
\frac{\mathrm{guarded}(x,g,B)\in\Sigma\quad \forall v\in⟦\Gamma([x])⟧.\;\neg\,\mathrm{GuardTag.holds}(g,v)}{\Gamma;\Sigma\vdash B}\ \textsf{guard-typed}
```

```math
\frac{\mathrm{tag}_\Sigma(x.p)\ \text{satisfies}\ g}{\Sigma\vdash\mathrm{guarded}(x.p,g,B)}\ \textsf{guard-tag}
\qquad
\frac{\mathrm{guarded}(x'.p',g,B')\in\Sigma\quad \mathrm{lift}(x'.p')=\mathrm{lift}(x.p)\quad \Sigma,B'\vdash B}{\Sigma\vdash\mathrm{guarded}(x.p,g,B)}\ \textsf{guard-match}
\qquad
\frac{\mathrm{lower}(x.p)=y\quad \Sigma\vdash B}{\Sigma\vdash\mathrm{guarded}(x.p,g,B)}\ \textsf{guard-body}
```

At control-flow merges, `SinglePass.mergeState` retains guarded candidates entailed by all predecessors.

## Quantified clauses

A quantified fact $`\forall a\le i<b.\ \Phi`$ (`IndexFact.every`) ranges over indices of an array or typed-array spine reached by path $`x.p`$, with affine bounds $`a,b`$ (`IndexBound`, optional term plus integer offset):

```math
(\forall a\le i<b.\ \Phi)(\rho,h) \iff \mathrm{read}(\rho,h,x.p)=v\land\mathrm{elems}(v)=s\land\mathrm{entries}(h(s))=\ell\land⟦a⟧_{\rho,h}=m\land⟦b⟧_{\rho,h}=n\land\forall i\in\mathbb{N}.\;m\le i<n\Rightarrow\forall F\in\Phi.\;F(i,\ell_i,⟦\cdot⟧_{\rho,h}).
```

Body clauses (`BodyClause`) support linear clauses over index `i`, element `P[i]`, constant offset `P[i+d]`, projected fields/lengths `P[i].f`, parallel-array reads `Q[i+s]` at affine shifts `IndexShift`, bitmask terms `(Q[i] & m)`, element guards (`P[i] === t || …`, `Q[i+s] === t || …`), and body disjunctions (`BodyClause.either`).

**Core inference rules (all proved in `HeapKnowledge.lean`, `PromiseCalls.lean`, `IndexWrites.lean`, `HeapExpressionRules.lean`):**

- **Subintervals (`every-subinterval`, `everySubinterval_sound`):** shrink $`[a, b)`$ to any entailed subinterval $`[a', b')`$ with defined bounds.
- **Empty intervals (`every-empty`, `everyEmpty_sound`):** any body holds over $`[a, b)`$ when $`\mathrm{elems}(x.p)`$ and $`a,b`$ are defined and $`b \le a \lor b \le 0`$. Non-spread array literals state their exact length (`IndexWrites.literalArrayAtoms_holds`).
- **Element read instantiation (`every-read`, `instantiateEvery_holds`):** an element witness `element(r, a, k)` with $`a' \le k < b`$ instantiates each body clause at $`i := k, x[i] := r`$ (and parallel witnesses at shifted indices, or constant offsets via `offsetSlot_value`). Disjunctive bodies also instantiate at an index $`k`$ without an element read (`instantiateEveryAtK`).
- **Required-read goal restatement (`goal-read`, `requiredGoals_holds`):** restates target goals along required field read links (`c.f ↦ v`).
- **Covering element-tag guards (`every-guard`, `everyEntailed_sound`):** a prefix stating `Q[j] === g` discharges a target guarded by `Q[i] === g`.
- **Shallow copy (`shallowCopyKept_holds`):** 0-argument `slice()` transfers quantified intervals onto the fresh copy.
- **Bitmask terms (`IndexWrites.bitMaskAtoms_holds`):** `&` emits exact mask identities and mask composition; `|` preserves zero-overlap masks and fixes covered masks; `every_parallel_view_written` preserves parallel-view quantified clauses across mask-preserving view writes.
- **Push and growth (`every-grow`, `every-push`, `every_grown`, `every_appended`, `appended_length`):** fixed-argument `push` translates linear facts by $`|x|' = |x| + n`$ (`appendEntry_holds`), preserves lengths of separated arrays (`growFirst_kept`), preserves quantified facts whose terms survive `grow`, and extends single-argument `push` over $`[0, |x|)`$ when the pushed value satisfies the body (using `element` / `atIndex` witnesses for parallel pushes). Type-directed spine separation (`typesSpineApart_sound`) separates writable arrays of incompatible invariant element contracts.
- **Typed-array writes (`every_written`, `every_written_prefix`):** exact `%ByteSet%` writes preserve $`\forall i<t.\ \Phi`$ when $`t\le k`$ or the written value satisfies $`\Phi[k/i]`$, and extend prefixes at $`k = n`$.
- **Ordinary array overwrites & appends (`every-write`, `boundedOverwrite_sound`, `denseAppendAtoms_sound`, `copyTransferBody_holds`):** in-bounds writes preserve/split intervals ([FOOTPRINTS.md](FOOTPRINTS.md#element-regions)) or copy-transfer from another quantified array; lockstep index appends extend parallel quantified facts.
- **Scalar field writes (`HeapExpressionRules.fieldEvery_holds`, `liftEvery_holds`):** preserve index-independent prefixes when the written value satisfies the body.

## Loop invariants

A `/** @invariant C */` comment before `while`, `do`, or `for` ([ANNOTATIONS.md](ANNOTATIONS.md#invariant-c-before-a-loop)) states an invariant $`I`$ asserted as required knowledge at the loop head (`SinglePass.setupGiven`, lowered by `Source/Lowering/Flow.lean`):

```math
\frac{\Sigma_{\mathit{entry}}\vdash I,C\qquad \Sigma_{\mathit{back}}\vdash I,C\qquad C\subseteq\Sigma_{\mathit{claimed}}}{\Sigma_{\mathit{head}}=I,\ C}\ \textsf{loop-invariant}
```

where $`C`$ are untrusted candidate facts proposed by `HeadInference` and filtered to those established by every incoming edge (`FilePlans.passGroupInferred`). Departing block-local variables are eliminated by Fourier–Motzkin before scope exit.

## Indexed-element clauses

An **indexed-element fact** (`IndexFact.atIndex`) states a linear body clause $`B`$ (optionally guarded by any `GuardTag` $`g`$) for a single element at affine index $`\tau`$ of an array or view spine reached by path $`s.p`$ (`spineEntries`):

```math
\begin{aligned}
h,\rho \models \mathrm{atIndex}(s.p,\ \tau,\ \mathit{guard},\ B) \iff
  &\exists w,\mathit{st},\mathit{ls},i\in\mathbb{N}.\;\mathrm{read}_h(\rho\,s,p)=w\land\mathrm{elementsOf}(w)=\mathit{st}\land\mathrm{spineEntries}(h[\mathit{st}])=\mathit{ls}\\
  &\land \mathrm{termValue}(\varepsilon,\rho,h,\tau)=i\land i<|\mathit{ls}|\land
  \begin{cases}
    B\ \text{at}\ \mathit{ls}[i] & \mathit{guard}=\mathrm{none}\\
    (\exists l,v.\;\mathit{ls}[i]=\mathsf{some}\,l\land h[l]=v\land g.\mathsf{holds}(v))\lor(\mathit{ls}[i]=\mathsf{none}\land g.\mathsf{holds}(\mathsf{undefined}))\lor B\ \text{at}\ \mathit{ls}[i] & \mathit{guard}=\mathsf{some}\,g
  \end{cases}
\end{aligned}
```

- **Establishing (`HeapKnowledge.atIndexFollowsIn`, `atIndexFollowsIn_sound`, `bodyClauseEntailsIn_sound`, `eitherMono_sound`):** from an existing `atIndex` at a matching site/index/guard with entailed body, from an `element(r, x, j)` witness, or by instantiating a covering `every` fact. Dropping an element slot restates its linear facts into `atIndex` (`restateAtIndex_holds`, `restateAddedAtIndex_ok`).
- **Instantiating (`instantiateAtIndex_holds`, `lowerAtIndexFact_holds`):** an element read `element(r, x, k)` matching array site and index instantiates the body directly (or as a guarded fact on $`r`$, unless `valExcludesTag_ne` rules out the guard).
- **Framing (`FactSupport.atIndex`, `FactSupport.check_sound` in `Semantics/Framing/Survival.lean`):** supported by array path reads (`grow`), spine (`keep`), `pathCells` (`init` unguarded, `keep` guarded), index/free supports (`keep`), and `elemSpines` (`keep` when projecting nested element lengths).

## Spine separation

A **spine separation** $`P \mathrel{\#} Q`$ (`IndexFact.spineApart`, `PathSpinesApart`) states that two array paths read distinct spine locations (refused for typed arrays, which may share an `ArrayBuffer`):

```math
h,\rho\models P\mathrel{\#}Q \iff \exists u,w.\;\mathrm{read}_h(\rho\,x,p)=u\land\mathrm{read}_h(\rho\,y,q)=w\land\forall s,t.\;\mathrm{spine}(u)=s\land\mathrm{spine}(w)=t\Rightarrow s\ne t.
```

- **Establishing (`HeapKnowledge.spineFollows`, `spineFollows_sound`):** matches sites along read-link chains (`pathSites_read`) against existing `spineApart` or `apart` facts, restated on slot drops (`restateSpines_holds`).
- **Keeping (`stableFirst_frame`, `stableFirst_frame_exc`):** empty-path separations are environment-only (`envOnly`); one-field paths through `@stable` keys survive calls, element writes, and field writes by tolerant framing at $`\top`$.
- **Guarded separations:** $`z = \overline{g} \lor P \mathrel{\#} Q`$ follows by `guard-tag`, `guard-body`, or `guard-match` (`guardBodyFollows_sound`, `baseFollows_sound`), and is retained across merges (`SinglePass.mergeState`).
- **Consuming:** feeds `knowledgeQuery` ([FOOTPRINTS.md](FOOTPRINTS.md#separation-queries)) so facts about $`P`$ survive calls whose regional frame mutates $`Q`$'s spine.

## Mechanization

| Component | Lean modules |
| --- | --- |
| Safe-integer double arithmetic & order | [`Semantics/Calculus/SafeIntegers.lean`](../lean/Verification/Semantics/Calculus/SafeIntegers.lean), [`Semantics/Calculus/IndexNumbers.lean`](../lean/Verification/Semantics/Calculus/IndexNumbers.lean) |
| Linear inequalities & Fourier–Motzkin certificates | [`Semantics/Footprints/Linear.lean`](../lean/Verification/Semantics/Footprints/Linear.lean) |
| Step rules (`ArithmeticRules.rules`) & string posts | [`Semantics/Footprints/ArithmeticRules.lean`](../lean/Verification/Semantics/Footprints/ArithmeticRules.lean), [`Semantics/Footprints/StringPostconditions.lean`](../lean/Verification/Semantics/Footprints/StringPostconditions.lean), [`Semantics/Footprints/StepRelations.lean`](../lean/Verification/Semantics/Footprints/StepRelations.lean) |
| `IndexFact`, read bridge, entailment, two-state composition | [`Semantics/Footprints/IndexFacts.lean`](../lean/Verification/Semantics/Footprints/IndexFacts.lean), [`Semantics/Facts/HeapKnowledge.lean`](../lean/Verification/Semantics/Facts/HeapKnowledge.lean), [`Semantics/Facts/KnowledgeExpand.lean`](../lean/Verification/Semantics/Facts/KnowledgeExpand.lean) |
| Fact supports & survival | [`Semantics/Framing/Survival.lean`](../lean/Verification/Semantics/Framing/Survival.lean), [`Semantics/Framing/SurvivalSeparation.lean`](../lean/Verification/Semantics/Framing/SurvivalSeparation.lean) |
| Step production, calls, writes & return checks | [`Programs/IndexWrites.lean`](../lean/Verification/Programs/IndexWrites.lean), [`Programs/PromiseCalls.lean`](../lean/Verification/Programs/PromiseCalls.lean), [`Programs/HeapExpressionRules.lean`](../lean/Verification/Programs/HeapExpressionRules.lean), [`Programs/GraphCode.lean`](../lean/Verification/Programs/GraphCode.lean) |
| Front-end elaboration, lowering & head proposals | `tools/bound-annotations.mts`, `Source/Lowering/{State,Flow}.lean`, `Source/Claims/HeadInference.lean`, `Source/EffectCodec.lean` |
