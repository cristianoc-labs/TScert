# Semantics

This document specifies TScert's core operational calculus, stratified kinded
worlds, heap satisfaction, step-indexed safety predicates, behavioral callable
contracts, and operational trusted computing base (TCB). Companion documents
own the layers built on top of it: recursive positive types in
[POSITIVE-TYPES.md](POSITIVE-TYPES.md) and
[RECURSIVE-EQUATIONS.md](RECURSIVE-EQUATIONS.md), expression typing in
[EXPRESSION-TYPING.md](EXPRESSION-TYPING.md), heap-state assertions and branch
refinement in [STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md), tolerant
frames in [FOOTPRINTS.md](FOOTPRINTS.md), linear integer reasoning in
[ARITHMETIC.md](ARITHMETIC.md), the single-pass verifier in
[SINGLE-PASS.md](SINGLE-PASS.md), and the TypeScript-to-calculus mapping and
refusal boundary in [SOURCE-MODEL.md](SOURCE-MODEL.md) and
[SOURCE-FRAGMENT.md](SOURCE-FRAGMENT.md).

## Operational language

[Calculus.lean](../lean/Verification/Semantics/Calculus/Calculus.lean) defines
an untyped call-by-value calculus with a mutable heap, named object properties,
array spines, typed-array view spines, exceptions, and embedded control-flow
graph frames.

### Syntax, values, and keys

Property keys partition strings from symbols:

```math
k ::= \mathsf{str}(s) \mid \mathsf{sym}(i) \qquad (s \in \mathsf{String},\ i \in \mathbb{N}).
```

Five spellings are reserved for internal object metadata: `[]` (`arraySpineKey`,
$`\sigma`$), `[[proto]]` (`protoField`, $`\pi`$), `[[code]]` (`codeField`,
$`\kappa_{\mathsf{code}}`$), `[[host]]` (`hostKey`,
$`\kappa_{\mathsf{host}}`$), and `[[uninitialized]]` (`uninitializedKey`).
JavaScript string keys are injected disjointly from reserved spellings via
`escapeKey`, which prefixes `[!` to `[]`, any `[[…]]` string, and any string
beginning with `[!`:

```math
\mathsf{esc}(s) = \begin{cases}
\texttt{[!}\,s & s \in \{\texttt{[]}\} \cup \{\texttt{[[}t\texttt{]]}\} \lor s \text{ begins with } \texttt{[!} \\
s & \text{otherwise.}
\end{cases}
```

`escapeKey` is injective and disjoint from reserved spellings
(`reservedSpelling_escapeKey`). Computed property keys convert via
`propertyKey` (JavaScript `ToPropertyKey` on primitives whose conversion runs
no code):

```math
\mathsf{key}(\mathsf{str}(s)) = \mathsf{str}(\mathsf{esc}(s)), \qquad
\mathsf{key}(\mathsf{sym}(i)) = \mathsf{sym}(i), \qquad
\mathsf{key}(\mathsf{num}(b)) = \mathsf{str}(\mathsf{ToString}(b)).
```

`objectProtoKeys` lists the twelve property names owned by `Object.prototype`
(`constructor`, `hasOwnProperty`, `toString`, `valueOf`, `__proto__`, etc.);
`inheritedKey` identifies them.

Terms `Tm`, invocation descriptors `CallCode`, invocation kinds `Invoke`, and
typed-array view formats `ViewFormat` ([ViewFormats.lean](../lean/Verification/Semantics/Calculus/ViewFormats.lean)) are:

```math
\begin{aligned}
\tau &::= \mathsf{uint8} \mid \mathsf{uint16} \mid \mathsf{int32} \mid \mathsf{float64} \\
\kappa &::= \mathsf{call} \mid \mathsf{construct} \mid \mathsf{sloppy} \\
c &::= \mathsf{absent} \mid \mathsf{bound}(f, r, \vec p)
  \mid \mathsf{graph}(m, E, K, s, \vec u, \kappa, \varrho, \gamma)
  \mid \mathsf{view}(\ell_s, \tau, N) \\
t &::= x_i \mid \mathsf{let}\;t\;\mathsf{in}\;t
  \mid \mathsf{null} \mid \mathsf{undefined} \mid \mathsf{true} \mid \mathsf{false}
  \mid \mathsf{num}(b) \mid \mathsf{str}(s) \mid \mathsf{bigint}(z) \mid \mathsf{sym}(i) \\
&\quad \mid \mathsf{objAt}(\mathit{fs}, c, \ell_{\mathsf{id}})
  \mid \mathsf{makeAt}(c, \vec k, \vec t)
  \mid \mathsf{makeKey}(t, t)
  \mid \mathsf{merge}_\delta(t, t) \\
&\quad \mid \mathsf{readAt}(k, t) \mid \mathsf{indexAt}(t, t) \mid \mathsf{writeAt}(k, t, t) \\
&\quad \mid \mathsf{arr}(\vec o) \mid \mathsf{viewSpine}(\tau, \vec \ell) \mid \mathsf{arrLit}(\vec t)
  \mid \mathsf{elemAt}(t, t) \mid \mathsf{setElem}(t, t, t) \mid \mathsf{lenOf}(t) \mid \mathsf{spread}(t) \\
&\quad \mid \mathsf{invoke}(t, t, \vec t) \mid \mathsf{construct}(t, \vec t)
  \mid \mathsf{test}_q(t) \mid \mathsf{if}\;t\;t\;t \mid t \mathbin{\mathit{op}} t \mid \mathsf{throw}\;t \\
&\quad \mid \mathsf{goto}(E, K, l, \vec v, d, \gamma) \mid \mathsf{frame}(E, K, t, \vec v, d, k_c, x_h, \gamma).
\end{aligned}
```

Here $`x_i`$ is a de Bruijn index ($`i \in \mathbb{N}`$), $`b`$ is a 64-bit
IEEE-754 double bit pattern (`UInt64`), $`z \in \mathbb{Z}`$, $`\mathit{fs}`$
is a finite association list of `(PropKey × Nat)` field locations,
$`\ell_{\mathsf{id}}`$ is an object's identity location, $`\vec o`$ is a list
of optional element-cell locations (`Option Nat`, where `none` is a hole), and
$`\gamma \in \mathsf{Option}\;\mathbb{N}`$ is a ghost `ComponentTag` carried by
graph code and runtime frames (uninspected by reduction). Typed arrays
abbreviate $`\mathsf{viewAt}(\mathit{fs}, \ell_{\mathsf{id}}, \ell_s, \tau, N) := \mathsf{objAt}(\mathit{fs}, \mathsf{view}(\ell_s, \tau, N), \ell_{\mathsf{id}})`$.
One-field abbreviations (`obj`, `make`, `alloc`, `read`, `write`) fix
the field key to `"value"`, and `fnObj`/`makeFn` fix it to `[[code]]`.
`call f args` abbreviates `invoke f undefined args`, and `app f a` abbreviates
`call f [a]`.

**Machine values vs source values.** Machine values (`isVal`) are:

```math
v ::= \mathsf{null} \mid \mathsf{undefined} \mid \mathsf{true} \mid \mathsf{false}
  \mid \mathsf{num}(b) \mid \mathsf{str}(s) \mid \mathsf{bigint}(z) \mid \mathsf{sym}(i)
  \mid \mathsf{objAt}(\mathit{fs}, c, \ell_{\mathsf{id}})
  \mid \mathsf{arr}(\vec o) \mid \mathsf{viewSpine}(\tau, \vec\ell).
```

Source values (`isSourceVal`, written $`J`$) exclude the two internal spine
forms $`\mathsf{arr}(\vec o)`$ and $`\mathsf{viewSpine}(\tau, \vec\ell)`$.
`Val` abbreviates `Tm`. Source programs satisfy `ObjectCoherence.sourceTerm`
([ObjectCoherence.lean](../lean/Verification/Semantics/Calculus/ObjectCoherence.lean)),
which excludes runtime-only forms: `objAt`, `arr`, `viewSpine`,
`makeAt (.view ..)`, `goto`, and `frame`.

**Shape tests (`Tag`).** The 18 runtime predicates are:

```math
\begin{aligned}
q &::= \mathsf{isNul} \mid \mathsf{isUndef} \mid \mathsf{isNullish} \mid \mathsf{isBool}
  \mid \mathsf{isNum} \mid \mathsf{isStr} \mid \mathsf{isBigint} \mid \mathsf{isSymbol} \\
&\quad \mid \mathsf{numEq}(b) \mid \mathsf{strEq}(s) \mid \mathsf{boolEq}(p) \mid \mathsf{bigintEq}(z) \\
&\quad \mid \mathsf{isRef} \mid \mathsf{isFun} \mid \mathsf{isArray} \mid \mathsf{typeofObject}
  \mid \mathsf{truthy} \mid \mathsf{hasKey}(k).
\end{aligned}
```

`tagHolds` decides every test on values alone except `hasKey`, which reads
prototype chains in the heap via `tagHoldsIn` / `keyInChain`:

- `numEq(b)` uses IEEE-754 `Number::equal` (`numberEqual`: NaN never equals;
  $`+0`$ and $`-0`$ are equal).
- `truthy(v)` is false iff $`v \in \{\mathsf{null}, \mathsf{undefined}, \mathsf{false}, \mathsf{num}(\pm 0), \mathsf{num}(\mathrm{NaN}), \mathsf{str}(\texttt{""}), \mathsf{bigint}(0)\}`$ (`numberTruthy`).
- `isRef(v)` and `typeofObject(v)` hold on plain objects (`absent`) and typed
  arrays (`view`); `typeofObject` also holds on `null`.
- `isFun(v)` holds on objects with `bound` or `graph` code (`construct` code
  included). `CallCode.callable` holds on `bound` and non-`construct` `graph`
  code.
- `isArray(v)` holds iff $`v = \mathsf{objAt}(\mathit{fs}, \mathsf{absent}, \ell_{\mathsf{id}})`$
  and $`\sigma \in \mathrm{dom}(\mathit{fs})`$.
- `hasKey(k)` walks prototype links bounded by $`|h| + 1`$.

For `hasKey(k)`, `keyInChain` evaluates:

```math
\mathsf{hasKey}_h(k)(\mathsf{objAt}(\mathit{fs}, c, \ell_{\mathsf{id}})) \iff
  k \in \mathrm{dom}(\mathit{fs}) \lor
  (\mathit{fs}(\pi) = \ell \land \mathsf{hasKey}_h(k)(\mathsf{heapVal}(h, \ell))).
```

Where the object owns $`k`$ or has no prototype (`protoFree`), `tagHoldsIn`
agrees with heap-free `tagHolds` (`tagHoldsIn_of_protoFree`).

### Small-step reduction and exceptions

A heap $`h : \mathsf{Heap} := \mathsf{List}\;\mathsf{Val}`$ maps each location
$`\ell < |h|`$ to its stored value. Environments $`\rho : \mathbb{N} \to \mathsf{Tm}`$
supply closed values for de Bruijn variables; `subst` substitutes a single
closed value and `instantiate` performs simultaneous closing substitution
([Bindings.lean](../lean/Verification/Semantics/Calculus/Bindings.lean)).

The deterministic small-step relation $`h, t \to h', t'`$ (`Step`) evaluates
subterms strictly left-to-right (callee, receiver, actuals; object, key/index,
value; left, right). The core redex rules are:

```math
\frac{v\ \text{value}}{h,\ \mathsf{let}\;v\;\mathsf{in}\;b \to h,\ b[0 := v]}\ (\texttt{letV})
\qquad
\frac{}{h,\ \mathsf{if}\;\mathsf{true}\;t\;e \to h,\ t}\ (\texttt{iteT})
\qquad
\frac{}{h,\ \mathsf{if}\;\mathsf{false}\;t\;e \to h,\ e}\ (\texttt{iteF})
```

```math
\frac{v\ \text{value}}{h,\ \mathsf{test}_q(v) \to h,\ \mathsf{boolVal}(\mathsf{tagHoldsIn}(h, q, v))}\ (\texttt{testV})
```

**Objects and properties.** `makeAt` appends one cell per initializer plus a
trailing identity cell holding `null`, returning an object whose fields map to
the newly allocated locations (`slots`):

```math
\frac{\vec v\ \text{values}\quad |\vec k| = |\vec v|}
     {h,\ \mathsf{makeAt}(c, \vec k, \vec v) \to h \mathbin{+\!\!+} \vec v \mathbin{+\!\!+} [\mathsf{null}],\ \mathsf{objAt}(\mathsf{slots}(|h|, \vec k), c, |h| + |\vec v|)}\ (\texttt{makeFields})
```

```math
\frac{\mathit{fs}(k) = \ell\quad h(\ell) = v}
     {h,\ \mathsf{readAt}(k, \mathsf{objAt}(\mathit{fs}, c, i)) \to h,\ v}\ (\texttt{readField})
\qquad
\frac{\mathit{fs}(k) = \varnothing\quad \mathit{fs}(\pi) = \ell\quad h(\ell) = p}
     {h,\ \mathsf{readAt}(k, \mathsf{objAt}(\mathit{fs}, c, i)) \to h,\ \mathsf{readAt}(k, p)}\ (\texttt{readProto})
```

```math
\frac{\mathit{fs}(k) = \varnothing\quad \mathit{fs}(\pi) = \varnothing}
     {h,\ \mathsf{readAt}(k, \mathsf{objAt}(\mathit{fs}, c, i)) \to h,\ \mathsf{undefined}}\ (\texttt{readMissing})
\qquad
\frac{v\ \text{value}\quad \mathit{fs}(k) = \ell\quad \ell < |h|}
     {h,\ \mathsf{writeAt}(k, \mathsf{objAt}(\mathit{fs}, c, i), v) \to h[\ell := v],\ \mathsf{null}}\ (\texttt{writeField})
```

`indexAt` converts its key by `propertyKey` and dispatches identically via
`indexField`, `indexProto`, and `indexMissing`. `makeKey` converts its key and
steps to a one-field `makeAt`:

```math
\frac{v_a\ \text{value}\quad \mathsf{key}(v_k) = k}
     {h,\ \mathsf{makeKey}(v_k, v_a) \to h,\ \mathsf{makeAt}(\mathsf{absent}, [k], [v_a])}\ (\texttt{makeKeyV})
```

`merge` (`Tm.merge`) snapshots own fields of accumulator $`v_a`$ (plain object,
excluding $`\sigma`$ and host objects) and own enumerable data properties of
source $`v_b`$ (`ownData`: string keys other than `[[proto]]`, `[]`,
`[[code]]`, `[[host]]`, `[[uninitialized]]`, plus array elements at decimal
indices, plus string UTF-16 code units; empty for other primitives; undefined on
host objects and typed arrays `hostOwned`), drops keys in $`\delta`$, and steps
to `makeAt`:

```math
\frac{\mathsf{ownAll}_h(v_a) = P\quad \mathsf{ownData}_h(v_b) = Q}
     {h,\ \mathsf{merge}_\delta(v_a, v_b) \to h,\ \mathsf{makeAt}(\mathsf{absent}, P \lhd (Q \setminus \delta))}\ (\texttt{mergeV})
```

**Array spines.** `arrLit` splices ready `spread (.arr ls)` elements via
`readElems` (holes read as `undefined`, `arrSpread`), then allocates one
element cell per entry up to $`\mathsf{maxArrayLength} = 2^{32} - 1`$, or
throws a fresh error object (`thrownError`, an empty object with one appended
identity cell) past that bound:

```math
\frac{\vec v\ \text{values}\quad |\vec v| \le 2^{32} - 1}
     {h,\ \mathsf{arrLit}(\vec v) \to h \mathbin{+\!\!+} \vec v,\ \mathsf{arr}(\mathsf{elemSlots}(|h|, |\vec v|))}\ (\texttt{arrAlloc})
\qquad
\frac{\vec v\ \text{values}\quad |\vec v| > 2^{32} - 1}
     {h,\ \mathsf{arrLit}(\vec v) \to h \mathbin{+\!\!+} [\mathsf{null}],\ \mathsf{throw}\;\mathit{err}_{|h|}}\ (\texttt{arrAllocThrow})
```

```math
\frac{\mathsf{elemLoc}(\vec o, b) = \ell\quad h(\ell) = v}
     {h,\ \mathsf{elemAt}(\mathsf{arr}(\vec o), \mathsf{num}(b)) \to h,\ v}\ (\texttt{elemRead})
\qquad
\frac{\mathsf{elemLoc}(\vec o, b) = \varnothing}
     {h,\ \mathsf{elemAt}(\mathsf{arr}(\vec o), \mathsf{num}(b)) \to h,\ \mathsf{undefined}}\ (\texttt{elemAbsent})
```

```math
\frac{v\ \text{value}\quad \mathsf{elemLoc}(\vec o, b) = \ell\quad \ell < |h|}
     {h,\ \mathsf{setElem}(\mathsf{arr}(\vec o), \mathsf{num}(b), v) \to h[\ell := v],\ \mathsf{arr}(\vec o)}\ (\texttt{setPresent})
```

```math
\frac{v\ \text{value}\quad \mathsf{indexOfBits}(b) = k\quad \mathsf{elemLoc}(\vec o, b) = \varnothing}
     {h,\ \mathsf{setElem}(\mathsf{arr}(\vec o), \mathsf{num}(b), v) \to h \mathbin{+\!\!+} [v],\ \mathsf{arr}(\mathsf{placeAt}(\vec o, k, |h|))}\ (\texttt{setGrow})
```

```math
\frac{}{h,\ \mathsf{lenOf}(\mathsf{arr}(\vec o)) \to h,\ \mathsf{num}(\mathsf{bitsOfNat}(|\vec o|))}\ (\texttt{lenV})
```

**Binary operators.** `Arith` has 18 operators:
$`op \in \{+, -, *, /, \%, {*}{*}, \hat{}, \&, |, \ll, \gg, \ggg, <, \le, >, \ge, \equiv, ==\}`$.
When both operands are values, `arithV` steps if `binop` is defined and
`arithThrow` throws a fresh `thrownError` if `binopThrows` holds (the two are
disjoint, `binop_not_throws`); any other combination is stuck:

```math
\frac{\mathsf{binop}(op, v_1, v_2) = v}
     {h,\ v_1 \mathbin{op} v_2 \to h,\ v}\ (\texttt{arithV})
\qquad
\frac{\mathsf{binopThrows}(op, v_1, v_2)}
     {h,\ v_1 \mathbin{op} v_2 \to h \mathbin{+\!\!+} [\mathsf{null}],\ \mathsf{throw}\;\mathit{err}_{|h|}}\ (\texttt{arithThrow})
```

| Operands | Arithmetic (`+ - * / % ** ^ & \| << >> >>>`) | Relational (`< <= > >=`) |
| --- | --- | --- |
| Two numbers | IEEE-754 double ops; `**` via `jsPow` (NaN for NaN exponent or `\|base\| = 1` with infinite exponent); bitwise ops via `toInt32`/`toUint32`; `%` exact `Number::remainder` (`remBits`) | IEEE order (`doubleOrder`): false on NaN, `+0 = -0` |
| Two bigints | Exact integer ops (`bigintArith`); `/` and `%` truncate toward zero; `/0`, `%0`, and negative `**` throw (`binopThrows`); `& \| << >> >>>` stuck (`numberOnly`) | Exact integer order |
| Number and bigint | Throws (`TypeError`) | Exact rational-vs-integer order (`doubleIntOrder`); false on NaN |
| Two strings | `+` concatenates up to $`2^{53}-1`$ UTF-16 code units, throws past bound; others stuck | Lexicographic over UTF-16 code units (`utf16Units`) |
| String and non-symbol primitive | `+` converts primitive by `primString` (`ToString`) and concatenates (throws past $`2^{53}-1`$); others stuck | Stuck |
| `boolean`/`null`/`undefined` with numeric/nullish/bool | Stuck | `ToNumeric` (`relNumeric`: `undefined`→NaN, `null`/`false`→`+0`, `true`→`1`) then numeric order |
| Symbol and any primitive | Throws (`TypeError`) | Throws (`TypeError`) |

Strict equality (`Arith.eq`, `strictEquals`) compares primitives by `sameValue`
(`Number::equal` on numbers, structural equality otherwise), objects by
identity location $`\ell_{\mathsf{id},1} = \ell_{\mathsf{id},2}`$, returns
`false` for an object vs a spine, and is stuck on two spines. Loose equality
(`Arith.looseEq`, `looseEquals`) implements [ECMA-262](REFERENCES.md#ecma-262)
`IsLooselyEqual` on primitive pairs (`primitiveEquals`, parsing numeric strings
via `stringNumber` and `stringBigInt`), nullish pairs, and object identities;
object-to-primitive coercion is stuck. Neither equality operator throws.

**Indices and safe integers.** `indexOfBits` decodes a double representing an
integer in $`[0, 2^{32}-1)`$ (`maxArrayLength`); `bitsOfNat` encodes naturals
exactly below $`2^{53}`$ (`encodeBits`).
[SafeIntegers.lean](../lean/Verification/Semantics/Calculus/SafeIntegers.lean)
defines $`\mathrm{SafeInt}(b, i)`$ ($`|i| < 2^{53}`$) and proves
`safeIntOfBits_sound`, `add_safe`, `sub_safe`, and `doubleOrder_safe`;
[IndexNumbers.lean](../lean/Verification/Semantics/Calculus/IndexNumbers.lean)
proves `doubleOrder_denotes`.

**Strings.** `lenOf` and `elemAt` read a string's UTF-16 length and code units:

```math
\frac{|\mathit{units}(s)| \le 2^{53}-1}
     {h,\ \mathsf{lenOf}(\mathsf{str}(s)) \to h,\ \mathsf{num}(\mathsf{bitsOfNat}(|\mathit{units}(s)|))}\ (\texttt{lenStr})
\qquad
\frac{|\mathit{units}(s)| > 2^{53}-1}
     {h,\ \mathsf{lenOf}(\mathsf{str}(s)) \to h \mathbin{+\!\!+} [\mathsf{null}],\ \mathsf{throw}\;\mathit{err}_{|h|}}\ (\texttt{lenStrThrow})
```

```math
\frac{}{h,\ \mathsf{elemAt}(\mathsf{str}(s), \mathsf{num}(b)) \to h,\ \mathsf{codeUnitAt}(s, b)}\ (\texttt{elemStr})
```

`codeUnitAt` returns the one-unit string at `indexOfBits b` below the UTF-16
length, or `undefined` at any other number. Because Lean's `String` stores
Unicode scalar values, an indexed lone surrogate half reads as U+FFFD
(`unitString`).

**Exceptions (`Raises`).** `Raises t v` holds when `throw v` with
$`v \in J`$ (`isSourceVal v`) sits in evaluation position under any congruence
context of `Step`:

```math
\frac{v \in J}{\mathsf{throw}\;v\ \text{raises}\ v}\ (\texttt{throwV})
\qquad
\frac{t\ \text{raises}\ v}{E[t]\ \text{raises}\ v}
```

Evaluation is deterministic and disjoint from throwing: `value_no_step`,
`raises_not_val`, `raises_no_step`, `Raises_det`, and `Step_det`.

### Graph code

Function and closure bodies are represented as control-flow graphs:
`ControlFlow.Target` (a node label paired with an optional slot remapping
`Option (List Nat)`) and `ControlFlow.Continuation` (`ret`, `bind target`,
`effect target`, `branch y n`, `branchBind y n`, `tagBind q y n`) are defined
in [Calculus.lean](../lean/Verification/Semantics/Calculus/Calculus.lean),
while [ControlFlow.lean](../lean/Verification/Programs/ControlFlow.lean)
defines `Node` (an expression `Tm`, a `Continuation`, and an optional exception
handler `Option Target`), `Program`, `State`, `Transition`, and `SafeGraph`.

[CallArguments.lean](../lean/Verification/Semantics/Calculus/CallArguments.lean)
separates call preparation (`Prepare`: evaluate callee, receiver, then actuals
left-to-right, splicing `spread (.arr ls)` via `callSpread`/`constructSpread`)
from dispatch (`Invoke`, `call_step_iff`, `invoke_deterministic`):

- **Bound forwarding (`callBound`):**
  $`h, \mathsf{invoke}(\mathsf{objAt}(\mathit{fs}, \mathsf{bound}(f, r_0, \vec p), i), r, \vec a) \to h, \mathsf{invoke}(f, r_0, \vec p \mathbin{+\!\!+} \vec a)`$.
- **Graph invocation (`callGraph`, `constructGraph`):** requires `Invoke.binds`
  (`call` accepts any receiver; `sloppy` requires an object `objAt`;
  `construct` runs only under `construct` with `undefined` as receiver).
  `graphEntry` enters `goto(E, K, s, env, null, γ)` with
  $`\mathit{env} = [r, \mathrm{pad}_m(\vec a), \vec u, o]`$ when `rest = false`
  (where `parameters` pads missing arguments with `undefined` and drops extras,
  and $`o`$ is the invoked object), or allocates a fresh spine via
  `letE (arrLit (args.drop m)) (goto …)` placed in slot 0 when `rest = true`.
  `CallArguments.construction` restricts `new` to `construct` code with
  `rest = false` (`construction_pad`).

**Frame execution** (`gotoEnter`, `frameC`, `frameRet`, `frameBind`,
`frameEffect`, `frameYes`/`No`, `frameYesBind`/`NoBind`, `frameTag`,
`frameHandle`, `frameRaise`) steps `goto` and `frame` terms as follows:

```math
\frac{E_l = e\quad K_l = (k_c, x_h)}
     {h,\ \mathsf{goto}(E, K, l, L, d, \gamma) \to h,\ \mathsf{frame}(E, K, e[\mathsf{envOf}(L, d)], L, d, k_c, x_h, \gamma)}\ (\texttt{gotoEnter})
```

```math
\frac{v\ \text{value}}{h,\ \mathsf{frame}(E, K, v, L, d, \mathsf{ret}, x_h, \gamma) \to h,\ v}\ (\texttt{frameRet})
\qquad
\frac{v\ \text{value}}{h,\ \mathsf{frame}(E, K, v, L, d, \mathsf{bind}(l, \mu), x_h, \gamma) \to h,\ \mathsf{goto}(E, K, l, \mu(v::L, d), \gamma)}\ (\texttt{frameBind})
```

```math
\frac{t\ \text{raises}\ v}{h,\ \mathsf{frame}(E, K, t, L, d, k_c, \mathsf{some}(l, \mu), \gamma) \to h,\ \mathsf{goto}(E, K, l, \mu(v::L, d), \gamma)}\ (\texttt{frameHandle})
\qquad
\frac{t\ \text{raises}\ v}{h,\ \mathsf{frame}(E, K, t, L, d, k_c, \mathsf{none}, \gamma) \to h,\ \mathsf{throw}\;v}\ (\texttt{frameRaise})
```

Top-level program execution uses the matching graph machine `ControlFlow.State`
and `ControlFlow.Transition`:

```math
s ::= \mathsf{at}(l, \rho) \mid \mathsf{eval}(t, \rho, k_c, x_h) \mid \mathsf{done}(v) \mid \mathsf{raised}(v).
```

`GraphCode.Sim` and `GraphCode.goto_safe`
([GraphCode.lean](../lean/Verification/Programs/GraphCode.lean)) prove that an
embedded `goto` run simulates the graph machine and inherits its safety.

<a id="computations-and-recursive-types"></a>
## Kinded worlds, heaps, and step-indexed safety

The semantic model is step-indexed
([Appel and McAllester 2001](REFERENCES.md#appel-and-mcallester-2001)) with
mutable-state worlds ([Ahmed 2004](REFERENCES.md#ahmed-2004)) and syntactic
type soundness with exceptions
([Wright and Felleisen 1994](REFERENCES.md#wright-and-felleisen-1994)).

### Stratified kinded worlds

[Worlds.lean](../lean/Verification/Semantics/Worlds/Worlds.lean) assigns every
allocated location both an immutable **role** and a level-stratified
**contract**:

```math
\begin{aligned}
\mathsf{SpineForm} &::= \mathsf{array} \mid \mathsf{view}(\tau, N) \\
\mathsf{Role} &::= \mathsf{field}(k) \mid \mathsf{cell}(k) \mid \mathsf{elem}
  \mid \mathsf{spine}(\mathsf{SpineForm}) \mid \mathsf{identity} \\
\mathsf{Kind} &::= \mathsf{field} \mid \mathsf{cell} \mid \mathsf{elem}
  \mid \mathsf{arraySpine} \mid \mathsf{viewSpine} \mid \mathsf{identity} \\
\mathsf{Category} &::= \mathsf{value} \mid \mathsf{array} \mid \mathsf{view}.
\end{aligned}
```

Dropping parameters maps `Role` to the 6 `Kind`s (`Role.kind`), and grouping
non-spine kinds gives the 3 `Category`s (`Kind.category`: `field`, `cell`,
`elem`, `identity` → `value`; `arraySpine` → `array`; `viewSpine` → `view`).

A world at step-index level $`k`$ is defined by well-founded recursion on $`k`$:

```math
\mathsf{WorldT}(k) = \mathsf{List}\bigl(\mathsf{Role} \times \mathsf{Ctr}(k)\bigr),
\qquad
\mathsf{Ctr}(k) = \forall j < k.\; \mathsf{WorldT}(j) \to \mathsf{Val} \to \mathsf{Prop}.
```

- **Truncation** `trunc j h W` ($`j \le k`$) preserves all roles and restricts
  each contract's level bound to $`j`$ (`roleAt_trunc`, `trunc_trunc`).
- **Extension** `WExt W W'` holds when `entries W'` appends entries to
  `entries W` (`WExt_refl`, `WExt_trans`, `WExt_trunc`, `WExt_roleAt`,
  `WExt_lookup`).
- **Contract admissibility (`CtrAdm c`):** $`c`$ is monotone under `WExt` and
  admits only machine values (`isVal v = true`).
- **Canonical view contracts (`ViewWorld W`):** every location of role
  $`\mathsf{spine}(\mathsf{view}(\tau, N))`$ carries the canonical contract
  `viewSpineCtr k τ N`, admitting all `viewSpine τ cs` of length $`N`$ whose
  element cells (`ViewCell`) hold exactly `ViewFormat.Stored τ` values.
- **World admissibility (`WorldAdm W`):** every contract in $`W`$ satisfies
  `CtrAdm` and `ViewWorld W` holds (`WorldAdm_trunc`, `WorldAdm_appendWs`).

### Reference validity and heap satisfaction

`Worlds.lean` defines structural reference validity and role shapes:

- `refs t` collects every location reference in $`t`$: object identities
  (`Ref.ident`), object field slots (`Ref.slot k l`), spine elements
  (`Ref.elem`), and typed-array view spines (`Ref.view l τ N plain`, requiring
  the typed array to own no `arraySpineKey`).
- `RefsOk W t` holds when every $`r \in \mathsf{refs}(t)`$ matches the role
  in $`W`$ (`RefOk`, `SlotRole`: `[]` maps to `spine array`, other keys map to
  `field k` or `cell k`, identities map to `identity`, elements to `elem`,
  views to `spine (view τ N)`). `RootsOk W ρ` lifts `RefsOk` across an
  environment; `ControlFlow.StateRefs W s` lifts it to graph machine states.
  Every `sourceTerm` has empty `refs` (`sourceTerm_refsOk`).
- `Cat r u` restricts a location's contents to its role's category: source
  values in `field`/`cell`/`elem`, `arr _` in `spine array`, length-$`N`$
  `viewSpine τ cs` in `spine (view τ N)`, and `null` in `identity`.
- `Shape W r u := Cat r u ∧ RefsOk W u`; `Shaped W h` requires every location
  declared in $`W`$ to hold a value satisfying `Shape W r u`.

[Heaps.lean](../lean/Verification/Semantics/Worlds/Heaps.lean) defines heap
satisfaction as the conjunction of level-indexed contract satisfaction and
unindexed structural satisfaction:

```math
\mathsf{HeapMeets}(n, W, h) \iff |h| = |W| \land
  \forall \ell, c.\; W(\ell) = c \Rightarrow \exists v.\; h(\ell) = v \land
  \forall j < n.\; c(j, W{\downarrow}j, v)
```

```math
\mathsf{HeapOk}(n, W, h) \iff \mathsf{HeapMeets}(n, W, h) \land \mathsf{Shaped}(W, h).
```

`HeapOk.kinds` proves that kinds partition a well-formed heap's domain and that
every spine entry is an allocated element cell. `HeapOk_trunc`, `write_sound`,
`HeapOk_appendWs`, and `HeapOk.error` prove preservation across truncation,
writes, allocations, and thrown error objects.

### Step-indexed safety and guarded fixed points

A semantic type (`Fam`, [Types.lean](../lean/Verification/Types/Types.lean)) is
a world-indexed predicate $`\forall k.\; \mathsf{WorldT}(k) \to \mathsf{Val} \to \mathsf{Prop}`$;
an admissible type (`Adm`) is downward-closed under truncation and monotone
under `WExt`. Given an exception family $`\Xi`$ (containing `thrownError`,
`ErrorsIn Ξ`), define:

```math
\mathsf{Thrown}(\Xi, k, W, t) \iff \exists v.\; (t\ \text{raises}\ v) \land \mathsf{Scoped}(0, v) \land \Xi(k, W, v).
```

[Safety.lean](../lean/Verification/Semantics/Safety/Safety.lean) defines term
safety `Safe Ξ T n W h t`:

```math
\begin{aligned}
\mathsf{Safe}(\Xi, T, 0, W, h, t) &\iff \mathsf{RefsOk}(W, t) \\
\mathsf{Safe}(\Xi, T, n{+}1, W, h, t) &\iff \mathsf{RefsOk}(W, t) \land \Bigl(
  (\mathsf{isVal}(t) \land T(n{+}1, W, t)) \lor \mathsf{Thrown}(\Xi, n{+}1, W, t) \\
&\quad \lor \exists W', h', t'.\; W{\downarrow}n \preceq W' \land \mathsf{WorldAdm}(W')
  \land (h, t \to h', t') \land \mathsf{HeapOk}(n, W', h') \land \mathsf{Safe}(\Xi, T, n, W', h', t') \Bigr).
\end{aligned}
```

Reference validity holds at every budget, zero included (`Safe.refs`). Safety
permits divergence and exceptions in $`\Xi`$. Core lemmas: `Safe_mono'`,
`Safe_mono`, `Safe_bind`, `value_safe`, `thrown_safe`.

`ControlFlow.SafeGraph Ξ P T n W h s` is the matching predicate for the graph
machine (`ControlFlow.lean`), requiring `StateRefs W s` at budget 0 and at
$`n+1`$ either `done v` with $`v \in T`$, `raised v` with closed $`v \in \Xi`$,
or a `Transition P` step to a safe successor state.

Postcondition-strengthened safety predicates add exit assertions without
altering the operational transitions:

- `SafePostW Ξ T Q` and heap-only `SafePost Ξ T Q`
  ([HeapObservations.lean](../lean/Verification/Semantics/Safety/HeapObservations.lean))
  require $`Q(k, W, h, v)`$ on normal values (`SafePostW.erase`).
- `SafePostExcW Ξ T Q R`, heap-only `SafePostExc`, and thrown-value-aware
  `SafePostExcV Ξ T Q R`
  ([ExceptionalPosts.lean](../lean/Verification/Semantics/Safety/ExceptionalPosts.lean))
  additionally require $`R(k, W, h, v)`$ on thrown exits.

Recursive type graphs are interpreted via guarded fixed points in
[Tower.lean](../lean/Verification/Semantics/Safety/Tower.lean)
([Nakano 2000](REFERENCES.md#nakano-2000);
[Birkedal et al. 2012](REFERENCES.md#birkedal-et-al-2012);
[Banach 1922](REFERENCES.md#banach-1922)): a guarded operator inspects its
recursive argument only at strictly smaller step indices, so its diagonal is a
unique fixed point without requiring covariance in negative positions.

<a id="one-meaning-for-callable-contracts"></a>
## Behavioral callable contracts

Callable types are behavioral promises over `Invoke` and `ConstructsTo`,
independent of how a callee binds parameters (`Safety.lean`). An `Invocable`
value is a closed `objAt` with `code.callable = true`; a `Constructible` value
is a closed `objAt` with `construct` graph code.

For exception family $`\Xi`$, admitted argument-list family $`\mathcal{A}`$
(`ArgFam`), receiver family $`R_c`$, and result family $`R`$, the plain
behavioral promise (`Promise` in `Safety.lean`) is:

```math
\begin{aligned}
\mathsf{Promise}(\Xi, \mathcal{A}, R_c, R)(k, W, v) \iff
&\forall j < k,\ U \succeq W{\downarrow}j,\ h, r, \vec a.\;
  \mathsf{WorldAdm}(U) \land \mathsf{HeapOk}(j, U, h) \land \mathsf{RefsOk}(U, v) \\
&\quad \land \mathsf{isVal}(r) \land R_c(j, U, r) \land \mathsf{RefsOk}(U, r)
  \land \mathsf{Values}(\vec a) \land (\forall a \in \vec a.\; \mathsf{RefsOk}(U, a))
  \land \mathcal{A}(j, U, \vec a) \\
&\quad \Longrightarrow \exists t.\; \mathsf{Invoke}(\langle v, r, \vec a \rangle, t) \land \mathsf{Safe}(\Xi, R, j, U, h, t).
\end{aligned}
```

Fixed signatures (`callsT`) instantiate $`\mathcal{A}`$ with `ArgsShort`
(written actuals match domains; omitted trailing domains admit `undefined`);
variadic signatures (`restsT`) use `ArgsRest` (fixed prefix plus rest pack in
`ArgFam`). Overloads conjoin `Promise` on a single value. `callsT_adm` and
`restsT_adm` prove admissibility.

### Effect-qualified call contracts

[EffectSignatures.lean](../lean/Verification/Semantics/Exits/EffectSignatures.lean)
and [CallEffects.lean](../lean/Verification/Semantics/Exits/CallEffects.lean)
equip each signature with an `Effect`:

- `exits : Exits ExitSchema` — a normal-exit and an exceptional-exit frame and
  two-state postcondition list (`ExitSchema`), instantiated at the call's entry
  world, heap, receiver, and actuals (`Exits.exitPostW`);
- `promise : Option TypePromise` — an optional type-guard (`guards p`) or
  assertion (`asserts p`) contract on actual $`p`$;
- `requires` / `pre` — entry preconditions (`Effect.Requires`) on receiver
  elements (`ElemsAt`) and entry index facts.

A type-guard or assertion promise modifies the result family as follows:

```math
R^{\mathsf{guards}\,p}(v) \iff (v = \mathsf{true} \land a_p \in R) \lor v = \mathsf{false},
\qquad
R^{\mathsf{asserts}\,p}(v) \iff v = \mathsf{undefined} \land a_p \in R.
```

`PromiseWith` replaces `Safe` in `Promise` with `NativeContract` /
`SafePostExcV` over `effect.Requires`, `effect.result`, and both exits'
`exitPostW`. `ConstructPromise` (`ctorsT`, `ctorRestsT`) gives the matching
contract for `new` over `ConstructsTo` with receiver `undefined`. Key lemmas:
`Effect.covers_sound`, `PromiseWith.erase`, `PromiseWith.weaken`,
`PromiseWith.combine`, `PromiseWith.bound`, `call_exits`, `call_safe_exc`,
`construct_exits`.

### Companion specifications

<a id="the-array-invariant"></a>
- **Built-in array invariant** (`ArrayBuiltins`, `PositiveGraphs.arrayInvariant`,
  `builtinExc`): owned by [POSITIVE-TYPES.md](POSITIVE-TYPES.md) and
  [SOURCE-MODEL.md](SOURCE-MODEL.md).
<a id="current-content-assertions-and-postconditions"></a><a id="what-is-asserted-and-what-a-heap-change-can-touch"></a>
- **Current-content heap assertions and links** (`HeapFacts`, `HeapLinks`,
  `HeapKnowledge`): owned by [STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md).
- **Callable type syntax, normalization, and introduction rules**: owned by
  [POSITIVE-TYPES.md](POSITIVE-TYPES.md) and
  [EXPRESSION-TYPING.md](EXPRESSION-TYPING.md).

<a id="a-design-constraint"></a>
## Design constraint: arrow-result distribution

Unrestricted arrow-result distribution fails in the stateful world model:

```math
((x : A) \to B) \land ((x : A) \to C) \;\not\le\; (x : A) \to (B \land C).
```

An allocating function can satisfy the left-hand side by choosing different
world contracts for a fresh cell in the two derivations, whereas the right-hand
side requires one shared result world. (This counterexample is argued
semantically and has no Lean proof; it contrasts with stateless set-theoretic
semantic subtyping in
[Frisch, Castagna and Benzaken 2008](REFERENCES.md#frisch-castagna-and-benzaken-2008).)
`CrossCompatUpTo` (`Safety.lean`) and `PromiseWith.combine` (`CallEffects.lean`)
therefore require explicit cross-world result compatibility.

<a id="lean-files"></a>
## Operational TCB and Lean module index

### Operational TCB

The trusted definitions required to state the operational semantics and the
conclusion of `mode8Accepted_sound`
([PassUnitRun.lean](../lean/Verification/Source/Claims/PassUnitRun.lean)):

| Module | Role in the operational TCB |
| --- | --- |
| [Semantics/Calculus/ViewFormats.lean](../lean/Verification/Semantics/Calculus/ViewFormats.lean) | Typed-array element formats (`ViewFormat`) |
| [Semantics/Calculus/Calculus.lean](../lean/Verification/Semantics/Calculus/Calculus.lean) | Syntax (`Tm`, `CallCode`, `Tag`, `Arith`, `PropKey`), `Step`, `Raises`, `binop`, `tagHoldsIn`, `mergeParts` |
| [Semantics/Calculus/Bindings.lean](../lean/Verification/Semantics/Calculus/Bindings.lean) | Scoping (`Scoped`) and simultaneous substitution (`instantiate`) |
| [Semantics/Calculus/CallArguments.lean](../lean/Verification/Semantics/Calculus/CallArguments.lean) | Call preparation (`Prepare`), dispatch (`Invoke`), `graphEntry`, `construction` |
| [Semantics/Calculus/SafeIntegers.lean](../lean/Verification/Semantics/Calculus/SafeIntegers.lean) | Safe-integer predicate `SafeInt` (used by `ViewFormat.Stored`) |
| [Semantics/Worlds/Worlds.lean](../lean/Verification/Semantics/Worlds/Worlds.lean) | Kinded worlds (`WorldT`, `Role`, `Kind`, `Category`), `ViewWorld`, `WorldAdm`, `RefsOk`, `Shaped` |
| [Semantics/Worlds/Heaps.lean](../lean/Verification/Semantics/Worlds/Heaps.lean) | Heap satisfaction (`HeapMeets`, `HeapOk`) |
| [Semantics/Safety/Safety.lean](../lean/Verification/Semantics/Safety/Safety.lean) | `Thrown`, `Safe`, `Promise`, `callsT`, `restsT`, `Constructible`, `ConstructsTo` |
| [Semantics/Safety/HeapObservations.lean](../lean/Verification/Semantics/Safety/HeapObservations.lean) | `SafePostW`, `SafePost` |
| [Semantics/Safety/ExceptionalPosts.lean](../lean/Verification/Semantics/Safety/ExceptionalPosts.lean) | `SafePostExcW`, `SafePostExc`, `SafePostExcV` |
| [Programs/ControlFlow.lean](../lean/Verification/Programs/ControlFlow.lean) | `Node`, `Program`, `State`, `Transition`, `StateRefs`, `SafeGraph` |

### `lean/Verification/Semantics/` directory partition (88 files)

All 88 modules in `lean/Verification/Semantics/` are partitioned into eight
acyclic subdirectories:

| Directory | Files | Scope | Owning doc |
| --- | ---: | --- | --- |
| `Semantics/Calculus/` | 9 | Core syntax, small-step semantics, call preparation, safe integers, index numbers, `sourceTerm`, pointer equality, purity | This document |
| `Semantics/Worlds/` | 9 | Kinded worlds, heaps, kinded allocation/writes/capabilities, storage roles, view spines & conversions | This document |
| `Semantics/Safety/` | 12 | `Safe`, `SafePost*`, `SafePostExc*`, guarded `Tower`, semantic rules, allocation/operation worlds, component tags, argument contracts | This document |
| `Semantics/Footprints/` | 13 | Regions, footprints, closed footprints, element writes, linear arithmetic (`Linear`, `IndexFacts`, `StepRelations`, `ArithmeticRules`), string postconditions | [FOOTPRINTS.md](FOOTPRINTS.md), [ARITHMETIC.md](ARITHMETIC.md) |
| `Semantics/Exits/` | 16 | Effect signatures, `PromiseWith`/`ConstructPromise`, two-state formulas, exit schemas, exit composition/conjunction/renaming | This document, [FOOTPRINTS.md](FOOTPRINTS.md) |
| `Semantics/Facts/` | 12 | Value sets, heap atoms/facts/links/knowledge/separation, alias partitions, normal forms & expansion | [STATE-AND-REFINEMENT.md](STATE-AND-REFINEMENT.md) |
| `Semantics/Framing/` | 12 | Indexed states, fact survival, separation evidence, footprint stability, native & kinded call/effect framing, argument spine regions | [FOOTPRINTS.md](FOOTPRINTS.md), [SINGLE-PASS-PROOF.md](SINGLE-PASS-PROOF.md) |
| `Semantics/Reach/` | 5 | Reachability over values, steps, scopes, runs, and component confinement | [SINGLE-PASS-PROOF.md](SINGLE-PASS-PROOF.md) |

## Model limits

Source-to-calculus correspondence is unproved and sits in the
[trust surface](DESIGN.md#trust-surface). The calculus excludes general
negation/difference types, sloppy-mode global-object receiver coercion and
primitive boxing (`Invoke.binds`), `new.target`, reflective properties of bound
functions (`name`, `length`), and constructor rest parameters
([WORK.md](../WORK.md#constructor-rests)). Source forms relying on excluded
behaviors are refused at the
[fragment boundary](SOURCE-FRAGMENT.md#fragment-boundary).
