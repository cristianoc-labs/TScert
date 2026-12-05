# Source contracts

Source verification requires a faithful interpretation of annotations, module
bindings and library contracts. This document specifies how the type reader
translates them into graph types: modules and their imports, declarations and
their equations, written and computed types, classes, and the reviewed
contracts of library types, globals, modules, regular expressions and
promises. The lowering of statements, guards and iteration that consumes
these contracts is in [Source elaboration](SOURCE-ELABORATION.md).

The prerequisites are the judgments and state rules in
[Program typing](EXPRESSION-TYPING.md), declaration equations and binders in
[Recursive equations](RECURSIVE-EQUATIONS.md), and graph types in
[Positive types](POSITIVE-TYPES.md). Types are finite unions of graph labels;
$`\Gamma`$ assigns types to variables, and $`\Gamma\vdash_G t:A`$ is the core
term judgment. Runtime values and worlds are specified in
[Semantics](SEMANTICS.md). The trusted source model and refusal boundaries are
specified in [Source model](SOURCE-MODEL.md) and
[Source fragment](SOURCE-FRAGMENT.md).

Throughout, $`⟦T⟧`$ is the graph type a
declared or written term lowers to, and $`T[\vec p:=\vec U]`$ the term with its
binders fixed to ground types.

## Modeling a library

A library contract describes the operations real project code uses. Choose
representative calls, callbacks and returned values from that code, and state
the supported use in the contract. Complete coverage of the library's API is
not a prerequisite. The compiler-API instance is specified in
[Compiler API](COMPILER-API.md).

Use the existing mechanisms: declaration overlays for native contracts,
[host families](HOST-FAMILIES.md) for objects with shared invariants, and
[footprints](FOOTPRINTS.md) for facts preserved across calls. A native
operation receives a stronger effect only where its audit establishes it;
other operations retain their declared effects. An operation's name or its
membership in a library supplies no preservation guarantee.

Audit the supported operation's execution: callbacks it retains or invokes,
serialization and coercion, aliases, result construction, and both normal and
exceptional exits. A runtime declaration describes types; it does not prove
these effects. A project wrapper can require stronger invariants, with its
body checked against them. Using a guarantee whose body or dependencies are
uncertified requires an explicitly approved external contract; without that
contract the stronger use is refused.

A native declaration is a specification to audit, not evidence. The audit
covers every callback (implicit conversion, iteration and thenable
callbacks, constructor lookup and `Symbol.species` included), its actual
arguments, alias mutation, and whether lengths or keys are captured before
callbacks run. A readonly alias does not prevent mutation through another
alias. Result invariants are established after all such effects: density at
entry does not imply density of `map`'s result. Callback effects do not
constrain other native entry points. Result construction is checked as well
as traversal. The dependency collection loads only the intrinsics a source
uses, never all trusted contracts because one is needed; it may avoid unused
declarations, never members of a collected type.

A restriction is a boundary of admitted behavior. State it in the source
fragment and the external contract, enforce it, and retain a control showing
that excluded behavior cannot enter silently. An excluded behavior requires
no general modeling machinery. Every contract the admitted use relies on is
represented completely or refused; a restriction cannot erase a callback,
field or execution that the admitted use still permits.

Measure a simplification against the real project. Keep pipeline examples
and independent boundary controls, run the project suites, and compare the
census before and after. Coverage losses are part of the result. A smaller
example alone does not establish that a simplification preserves project
support. General mechanisms remain reusable; library-specific work follows
the project's useful calls rather than hypothetical uses of every export.

### A built-in's trust fields

Every built-in's contract (an `Array.prototype` member, an intrinsic, a
global's member, a member of a stated library type, a host contract)
states, beside its footprint, two trust rows on standard natives, clause
by clause:

```
push: {
  footprint: …,
  onThrow:   "footprint",          // row (a): its writes before a throw are within its footprint; or "top"
  stores:    "operands",           // row (b): into storage existing before the call, only primitives and values its operands reach; or "other"
  callsArgs: "during",             // row (b): it calls its function arguments only during its run; or "later"
  passesOwnAllocations: false,     // true where it passes storage it allocates to a function argument
  spec: "ECMA-262 §23.1.3.23",     // the section each value is checked against
}
```

The fields are each overlay entry's, each global entry's and each Node
module entry's `trust` (`tools/array-prototype.mts`,
`tools/library-globals.mts`, `tools/library-modules.mts`), each footprint
method's of a host family (`FootprintMember.trust`,
`tools/host-families.mts`), the tables of the intrinsics
(`intrinsicTrust`, `tools/intrinsics.mts`, and the iteration, spread,
rest, open-read and enum intrinsics where each is made) and of the stated
library types' methods (`typeMemberTrust`, `tools/library-types.mts`;
`hashMemberTrust`), of the type `BuiltinTrust`
(`tools/builtin-trust.mts`). They are checked when the contracts are
loaded (`checkTrust`; `checkStatedTrust` for a stated type, every method
it states with its entry and every entry naming one): a contract missing
one, or stating an `onThrow` its effects do not, is refused. A built-in
whose contract states `stores: "other"`, `callsArgs: "later"` or
`passesOwnAllocations: true` is read as outside code:
`Error.captureStackTrace` (`stores: "other"`), `setTimeout`
(`callsArgs: "later"`), `JSON.stringify` with a replacer and `JSON.parse`
with a reviver (`passesOwnAllocations: true`), `assert.throws` with a
validation function (called with `this` a fresh object), the first
`stripTypeScriptTypes` (a warning queued on the tick queue), the compiler
API's `forEachChild`, `getStart` and `getLineAndCharacterOfPosition`
(nodes or line starts they create, stored into the source file), and the
DOM's `getContext`, `appendChild`, `removeChild` and `setProperty` (a
context stored into the canvas, a mutation record queued on an observer).

The audit rule, approved by the owner: each value is checked against the
section its `spec` cites; each value that makes a built-in outside code has
a run under Node showing the behaviour (`tests/builtin-trust.mts`, which
fails on a built-in read as outside code with no such run), but for a
built-in Node does not provide (the DOM's), which states the section
instead; the owner reviews the values as trust.

### Review obligations

The calculus theorem does not prove that a source annotation was
interpreted faithfully or that a native library meets its assumed
contract; these are review obligations, even when every proof and suite
passes.

- **No unsupported contract is erased.** Annotation lowering represents
  the whole contract or refuses it: an unsupported method, a failed
  expansion or an exhausted search budget never becomes `top` or loses a
  field or a bound. An opaque type is not `unknown`: hiding a
  representation does not discharge its introduction obligation. One
  declaration occurs in inputs, outputs and invariant storage; an
  over-approximation safe for reading is not safe for producing a value.
- **Array construction is ordinary, also of external code**: no own
  `constructor`, `toString`, `join` or `Symbol.toPrimitive`, and standard
  constructor, species and prototype behavior
  ([prototype contracts](#prototype-contracts)). The own-key exclusion is
  preserved through every array and record view, and a source operation
  violating it is refused; the prototype's undefined hook view is kept:
  numeric elements alone do not justify implicit conversion. Custom species
  are outside the admitted language, and modeling them is no prerequisite
  of callback-effect work. The assumption is never widened silently.
- **Array presence is separate from read/write capability**
  ([density belongs to a contract](DESIGN.md#lasting-decisions)). No
  special case for `unknown[]` by spelling; an existing writable spine
  location never changes its contract; the presence mode is preserved
  through every graph and claim mapping; array-spine metadata is distinct
  from argument packs, which hold values and have no holes.
- **The unproved boundary is tested independently.** A refusal of the
  pass's front involving annotation interpretation has a control forging
  the fragment. A native-contract repair runs its negative source fixture
  under Node as well as refusing it in the pipeline: a small contract
  counterexample, not a test of a proved Lean typing rule.
- **Coverage losses are results.** Motivating sources are preserved; a case
  blocked by an earlier unsupported contract is a gap, not a passing
  negative control for the later obligation. Lost coverage is reported.
  Changing an expected result requires inspecting its cause; passing tests
  after reclassification do not close the goal.
- **The proof does not catch a specification mistake in what the pass
  reads** (an unsupported generic method read as `unknown`, a native array
  contract copied from TypeScript's signature without reentrancy and
  coercion). The refusals and controls that guard these are kept when the
  fragment is extended; acceptance is never gained by increasing trust
  silently.

## Modules and code units

A module is the unit of verification. Its function declarations are hoisted;
its other top-level code (constants, classes, enums, expression statements)
is the initialization unit $`I`$, run once, in order. With $`F`$ the module's
functions and $`\Gamma_M`$ the module's scope:

```math
\frac{\forall f\in F.\;\Gamma_M\vdash f\quad
      (I\neq[\,]\Rightarrow\Gamma_M\vdash I:\mathsf{undefined})\quad
      F\neq\emptyset\lor I\neq[\,]}
     {\vdash M}\ \textsf{module}
```

where $`\Gamma_M\vdash I:\mathsf{undefined}`$ checks the initialization unit as
a body with no parameters that completes with `undefined`. A module with
neither runs nothing and states no claim; it is refused, so an acceptance
always checked some code. A class's methods are closures its initialization
allocates, so they are checked in that unit. A module function's slot is its
annotated signature $`(R;\vec A\to B)`$, a generic one's read as a value its
[scheme](#generic-function-and-constructor-types), and, for a function that is not
generic and has no rest parameter, also that signature extended by a rest of
`unknown` elements (`moduleArrow`):

```math
\frac{f\ \text{a module function at}\ (R;\vec A\to B),\ \text{no rest parameter, no binders}}
     {\Gamma_M(f)=⟦(R;\vec A\to B)\land(R;\vec A,\ldots\top\to B)⟧}\ \textsf{module-function}
```

Its code collects no rest and is checked by its own unit at
$`(R;\vec A\to B)`$, which is the extension's fixed row, so it offers the
extension too (`CodeOffers`, then `offers_sem`): a call writing
further actuals runs it from the same frame, the actuals past its parameters
discarded. By [function coverage](POSITIVE-TYPES.md#function-and-class-coverage)
(`rest`, and the variadic rule) the slot then meets every signature
$`(R';\vec A'\vec C\to B')`$ and $`(R';\vec A'\vec C,\ldots E\to B')`$ with
$`R'\sqsubseteq R`$, $`\vec A'\sqsubseteq\vec A`$ and $`B\sqsubseteq B'`$,
whatever $`\vec C`$ and $`E`$: a module function is a value of a signature
binding more parameters, as JavaScript calls it. A guard's slot holds its
promise signature beside its plain one, and that one extended by the same
rest, which the same code offers, so the guard meets a promise signature
binding more parameters (`native-guard-filter`). A function with a rest
parameter collects further actuals, so its slot is its signature alone. A
value known only by its type, a parameter or an import, has no such
extension: a function type's meaning is a promise about calls writing at most
its positions (`callsT`), which a function reading further positions keeps,
one with further optional parameters or one with a rest parameter (`rest`).
TypeScript admits `(x: T, y?: S) => U` as a `(x: T) => U`, so a call through
that type writing a second actual of another type is not safe.

A module constant is read at its annotation or at the
initialization unit's claim for its initializer
([module constants](SOURCE-ELABORATION.md#mutable-bindings-and-module-constants)).
An unannotated constant whose initializer is a closure without a rest
parameter, binders, defaults or a guard, with a written result, is claimed
where it is created at its signature and at that signature extended by a
rest of `unknown` elements, the closure's body checked at each, as a module
function's slot holds both:

```math
\frac{c = \lambda(\vec x{:}\vec A).\,b\ \text{no rest, binders, defaults or guard}\quad
       \Gamma_c\vdash b:B\ \text{at}\ (R;\vec A\to B)\ \text{and at}\ (R;\vec A,\ldots\top\to B)}
     {\Gamma_I\vdash c:⟦(R;\vec A\to B)\land(R;\vec A,\ldots\top\to B)⟧}\ \textsf{constant-closure}
```

The closure code collects no rest, so a call writing further actuals binds
its parameters and discards the rest; the second signature is a claim its
body is checked at (`arrow-constant-callback`), never a widening of the
first. The
initialization unit refuses a call, direct or through module functions, that
can read a constant not yet initialized (`checkInitializationOrder`). Walking
the steps in order, with $`\mathrm{ready}_k`$ the constants the steps before
step $`k`$ declare, $`\mathrm{code}`$ the module functions and the constants
the source names holding a closure, $`\mathrm{names}(c)`$ the names code $`c`$ mentions, and
$`\mathrm{step}(k)`$ the names step $`k`$ mentions outside the closure a constant's
declaration holds:

```math
\frac{R_k=\mathrm{reach}(\mathrm{step}(k)\cap\mathrm{code})\qquad
       \forall c\in R_k.\ \mathrm{names}(c)\cap\mathrm{constants}\subseteq\mathrm{ready}_k}
     {\text{step}\ k\ \text{is admitted}}\ \textsf{initialization-order}
```

where $`\mathrm{reach}`$ closes a set of code under the code its names mention.
Creating a closure runs none of its code, and every call of it follows a
mention of its name, so its code is reached there.

**Claims against annotations.** A claimed type $`C`$ is within the
annotation's $`A`$ (`within`) when

```math
\frac{\mathrm{canon}_G(C)\subseteq\mathrm{canon}_G(A)}{C\sqsubseteq_G A}
\qquad
\frac{\mathrm{check}(G,C,A,p)=\mathsf{true}}{C\sqsubseteq_G A},
```

and $`C\sqsubseteq_G A`$ implies $`⟦C⟧_G\subseteq⟦A⟧_G`$ at every
assignment of the parameter rows (proved:
`CertificateProducer.comparisonUsing_sound`, the comparison `within`
accepts; the first rule compares rows with identical clauses). A
top-level function's claimed parameter and result types are the
annotation's (`sameMeaning`):

```math
\frac{C\sqsubseteq_G A\quad A\sqsubseteq_G C}{A\simeq_G C},
```

so the claim may replace the annotation. A closure's claimed signatures, a
method's among them, and a class's claimed construct signatures need only be
within the source's, parameter by parameter
([source closures](SOURCE-ELABORATION.md#source-closures-and-their-annotations)). The body is
checked at each claimed signature, so this comparison is not what makes a
claim sound; it keeps a computed signature within the one the source
states.

## Imported, ambient and global values

A value the module does not define joins its scope at the type its
declaration states. These rules are assumptions a result is relative to.
What a function's declaration states of a call beyond its precondition (a
footprint, a postcondition, a guard's promise, a throw bound, spine
regions, a fresh result: $`\epsilon`$) is assumed only of a declaration
with no body; an import from a module with a body states it only where its
module's check establishes it, at the import's
[interface entry](SINGLE-PASS.md#10-module-linking), and is read otherwise at
the ordinary effect $`\epsilon_\bot`$, its precondition kept
(`ordinaryImport`):

```math
\frac{x\ \text{imported, declared at}\ T\ \text{with no binders}}
     {\Gamma(x)=⟦T⟧}\ \textsf{import}
\qquad
\frac{x\ \text{imported from a module with a body, declared at}\ T,\ \text{no entry}}
     {\Gamma(x)=⟦T[\epsilon:=\epsilon_\bot]⟧}\ \textsf{import-body}
\qquad
\frac{\begin{array}{c}
x\ \text{declared at}\ \forall\vec p\le\vec B.\,T\quad
\text{(certified by its own unit, or imported)}\\
\forall k.\;\vec U_k\ \text{ground},\ |\vec U_k|=|\vec p|,\quad
\forall i.\;G\vdash⟦U_{k,i}⟧\le⟦B_i[\vec p:=\vec U_k]⟧
\end{array}}
{\Gamma(x)=\bigwedge_k⟦T[\vec p:=\vec U_k]⟧}\ \textsf{instances}
```

where $`\vec U_1,\ldots,\vec U_m`$ are the type arguments the unit's calls of
$`x`$ name and the conjunction is one callable carrying every instance's
signatures (`Scheme.moduleInstances`); the second rule is sound because each
instance holds of the value. An intersection in the signature whose operands
are ground once the binders are fixed is the graph's meet of those operands
(`meetRow`); one still over a binder at a non-record operand is refused. A
class is read at its construct signature, which `new` meets.

A constant declared `unique symbol` whose symbol is known
([symbol keys](#library-globals), $`\mathrm{sym}(k)`$) holds that symbol, the
value of `typeof` it ([unique-symbol](#computed-types)); one whose symbol is
not known is a symbol:

```math
\frac{x\ \text{imported, declared}\ \mathtt{const}\ x\colon\mathtt{unique\ symbol}\quad \mathrm{sym}(x)\ \text{known}}
     {\Gamma(x)=\mathsf{symbolLit}(\mathrm{sym}(x))}\ \textsf{import-unique}
```

A function declared with overloads $`S_1,\ldots,S_n`$ ($`n>1`$) is callable at
exactly those; an implementation's own signature is not callable from outside.
Generic overloads stating the same type parameters $`\vec p`$, each with the
same bound, are one generic declaration ($`\vec p`$ empty where none is
generic):

```math
\frac{x\ \text{declared with overloads}\ \forall\vec p.\,S_1,\ldots,\forall\vec p.\,S_n\ (n>1)}
     {\Gamma(x)=⟦\forall\vec p.\ S_1\wedge\cdots\wedge S_n⟧}\ \textsf{overloads}
\qquad
\textstyle\bigcap_i⟦\forall\vec p.\,S_i⟧=⟦\forall\vec p.\ \bigwedge_i S_i⟧ .
```

The equation holds because each $`S_i`$ names only the shared binders, so an
instance of the conjunction is the conjunction of the instances. Each call
is checked at the instance its claim names, against any overload whose
parameters admit its actuals (`ambient-generic-overloads`; at a marker the
second overload of `valFromOption`, whose instance the bound admits). Generic
overloads stating different type parameters are refused
(`ambient-generic-overloads-renamed`).

An ambient declaration the module writes (`declare function`, `declare
const`, `declare class`, `declare enum`) runs nothing and is in scope everywhere, read as an
import is. With $`D`$ the declarations TypeScript binds $`x`$ to:

```math
\frac{x\ \text{bound by ambient declarations}\ D\ \text{of the module}}
     {\Gamma(x)=⟦\mathsf{type}(D)⟧}\ \textsf{ambient}
```

where $`\mathsf{type}(D)`$ is what `import` and `overloads` read. `declare const
k: unique symbol` names a symbol and binds no value. A name that is also an
interface or alias denotes the value in a value position and the other
declaration in a type position.

A value name the module neither imports nor binds is a **global** when
TypeScript binds it to a global variable. A namespace of the same name
declaring only types (interfaces, aliases and such namespaces) makes no
value, so the name's value is the variable's (`node-console`: Node declares
`console` as both). A global is read only at the
members and call signatures the module's references select (`selectGlobal`):
every reference reads a member by name, is called, or is read as a value; a
method's reference must be called; a `this` result is the selection itself; a
generic, optional or modified method, and a member of a generic base
interface, are refused. With $`I`$ the annotated interface, $`M`$ the names
read, $`O_m`$ the overloads TypeScript resolves the calls of method $`m`$ to,
and $`C`$ the call signatures it resolves the calls $`x(\ldots)`$ to, joined
by all of $`\mathsf{calls}_I`$ where a reference reads $`x`$ as a value, which
whoever receives it may call at any of them:

```math
\frac{x\ \text{a global variable annotated}\ I\qquad
      M=\{m\mid x.m\ \text{occurs}\}\qquad
      \text{every occurrence of}\ x\ \text{is some}\ x.m,\ \text{a callee or a value}\qquad
      O_m\subseteq\mathsf{overloads}_I(m)\qquad
      C\subseteq\mathsf{calls}_I\qquad
      (x\ \text{read as a value}\Rightarrow C=\mathsf{calls}_I\neq\emptyset)}
     {\Gamma(x)=⟦\mathsf{sel}_{M,O,C}(I)⟧}\ \textsf{global}
\qquad
⟦I⟧\subseteq⟦\mathsf{sel}_{M,O,C}(I)⟧ .
```

The inclusion is why the rule assumes no more than the declaration: a record
says nothing of keys it does not name, a method's receiver is its host, and a
`this` result is the host. A declaration's `any` is read as `unknown`.

The overloads $`O_m`$ a method's calls select, generic ones among them, are
one callee (`overloadTerm`): with $`\forall\vec p_i.\,S_i`$ the $`i`$-th
(its binders $`\vec p_i`$ empty for a plain one), the scheme over every
binder holding every signature,

```math
\frac{O_m=\{\forall\vec p_1.\,S_1,\ldots,\forall\vec p_n.\,S_n\}\qquad
      \vec p_1,\ldots,\vec p_n\ \text{pairwise disjoint}\qquad
      \mathrm{fv}(S_i)\cap\vec p_j=\emptyset\ (i\neq j)}
     {⟦\mathsf{sel}(m)⟧=⟦\forall\vec p_1\cdots\vec p_n.\ S_1\wedge\cdots\wedge S_n⟧}\ \textsf{global-overloads}
\qquad
\textstyle\bigcap_i⟦\forall\vec p_i.\,S_i⟧\subseteq⟦\forall\vec p_1\cdots\vec p_n.\ \bigwedge_i S_i⟧ .
```

The inclusion holds because a reassignment of every binder within its bound
reassigns each $`S_i`$ only at its own binders, so a value meeting each
overload meets every signature there. Each call is checked at the instance
its claim names, at any signature of it whose parameters admit its actuals
(`object-entries-mixed-overloads`). A binding of the
[library modules](#library-modules) reads the overloads its calls select
the same way, their binders its type parameters. Two generic overloads
binding the same name are refused. A
global both called and read through members is a callable object holding
those members, its call signatures and each member's contract
(`number-call-and-members`). A global both constructed and read through
members or called has no clause and is refused, unless the overlay reads its
construction or those members as intrinsics (`new Promise`,
`Promise.resolve`). A global both read as a value and constructed is
refused too. A global declared as a function, its overloads without
bodies (`declare function parseInt(…)`), is only called, at the overloads
TypeScript resolves its calls to:

```math
\frac{x\ \text{a global function of overloads}\ F\qquad
      \text{every occurrence of}\ x\ \text{is a callee}\qquad
      C\subseteq F}
     {\Gamma(x)=⟦\mathsf{calls}(C)⟧}\ \textsf{global-function}
```

Every global variable is read through the reviewed overlay
([Library globals](#library-globals)), wherever it is declared (the standard
library, an installed package such as Node's `process`, a declaration file of
the project): each member, call, construct or value reading it selects is one
an entry lists with its exact text and its origin, or it is refused. An
origin is the standard library or an installed package, the directory under
`node_modules` whose `package.json` names it; every declaration of the
variable comes from an origin its entries admit, so an identically spelled
declaration of the project is refused (`invalid-fake-process-argv`); a mixed declaration
(`console` of the DOM's library and of `@types/node`) is no exception
([Node's `process`](#nodes-process); `invalid-host-global-variable`,
`invalid-node-console-unreviewed`). So is every global function: its implementation is outside what is verified,
wherever its declaration lies (the standard library, an installed package,
a declaration file of the project), so each overload a call resolves to is
one an entry lists with its exact text, an augmentation's included, or the
call is refused (`node-clear-timeout`; `invalid-parse-int-overload`, run
under Node; `invalid-node-global-unreviewed`, `invalid-host-global-unreviewed`,
`invalid-host-global-changed`). The checked file's own ambient declarations
are the [ambient assumption](DESIGN.md#trust-surface). A function of
Node's modules is read through the overlay of library modules, at the entry
that lists it, or it is refused ([Library modules](#library-modules)).

### Imported classes and `instanceof`

`x instanceof C` runs ECMA-262's InstanceofOperator: it looks up
`C[Symbol.hasInstance]` along the class value's prototype chain, every
object on it and an accessor's getter included, and calls the method where
one other than `Function.prototype`'s is found; otherwise it reads
`C.prototype` and looks for that object along `x`'s prototype chain. A class
declaration's `prototype` is the object its class statement creates, held by
a property no code can write or redefine; the object `new C` allocates
inherits it, and a constructor returning another object makes `new C` that
object, a value of `C`'s type like any other to the test's refinement. For a class another module declares, the test reads the
import binding and looks for the key $`\kappa_C`$ the import's name gives
the class's prototype, as the test of a class of the file does
([`instanceof`](SOURCE-ELABORATION.md#instanceof)):

```math
\frac{\begin{array}{c}
C\ \text{a named or default import TypeScript binds to a class declaration}\ D\quad
\mathsf{checked}(D)\\
\mathsf{type}(C)\ \text{states no}\ \texttt{[Symbol.hasInstance]}\qquad
\Gamma\vdash e:A\qquad \Gamma(C)=⟦\mathsf{type}(D)⟧
\end{array}}
{e\ \mathtt{instanceof}\ C\;\equiv\;\mathsf{let}\ x=e\ \mathsf{in}\ \mathsf{let}\ p=C\ \mathsf{in}\ \mathsf{hasKey}(\kappa_C)(x)\ :\ \mathsf{boolean}}\ \textsf{import-instanceof}
```

with $`\kappa_C = \texttt{[[}C\texttt{.prototype]]}`$, $`C`$ the import's
local name, which no class of the file shares, and

```math
\mathsf{checked}(D)\iff
\begin{cases}
D\ \text{is at the top level of a module}\ M\ \text{other than the file, not}\ \mathtt{declare}\text{d},\\
M\ \text{is a source file of the program, not a declaration file, which TypeScript accepts without an error},\\
M\ \text{holds no comment}\ \texttt{@ts-ignore},\ \texttt{@ts-expect-error}\ \text{or}\ \texttt{@ts-nocheck},\\
M\ \text{reads}\ D\text{'s binding only as}\ \mathtt{new}\text{'s callee,}\ \mathtt{instanceof}\text{'s right operand, a base class's or}\ \mathtt{export\ default}\text{'s expression, or a member read's receiver (no}\ \mathtt{\_\_proto\_\_}\text{, no write), or names it in a type or an export},\\
D\ \text{extends nothing, the standard}\ \mathtt{Error},\ \text{or a class declaration}\ E\ \text{with}\ \mathsf{checked}(E).
\end{cases}
```

A re-export is passed through to the declaration TypeScript resolves the
import to. Because $`M`$ has no TypeScript error and suppresses none, no
code of $`M`$ writes the class's binding (TS2629);
`invalid-instanceof-rebound-value-import` and
`invalid-instanceof-suppressed-value-import`, run under Node, show the test
of a module that does. The uses of the binding $`M`$ may make, searched in
every expression that runs (heritage clauses, `export default` and
decorators included), leave it no alias, pass it to no function and write
none of its members, so no code of $`M`$ reaches the class value by its name
to change its prototype chain (`invalid-instanceof-default-hook-value-import`,
`invalid-instanceof-heritage-hook-value-import`, run under Node: `true` of a
string). A module replacing that
chain's prototype by an object holding a `[Symbol.hasInstance]` method makes
that method answer the test (`invalid-instanceof-hooked-value-import`, run
under Node: `true` of a string); one defining a getter for it through an
alias runs the getter at every test (`invalid-instanceof-getter-value-import`,
run under Node: the getter shrinks the array a `map` visits, leaving a
hole). The test refines a tested immutable
variable as every tag test does: no value the file makes owns
$`\kappa_C`$, and a passed test drops the primitive arms; a failed one keeps
the class's arm, which a record meeting the class's type belongs to
(`invalid-instanceof-class-else-value-import`, run under Node).

**What it assumes.** The import meets its declaration, as `import` assumes
of every imported value ([trust surface](DESIGN.md#trust-surface)): the
binding holds the class $`D`$'s statement creates, and, throughout
execution, the lookup of `Symbol.hasInstance` along the class value's
prototype chain finds only data properties, no getter and no proxy trap,
and yields the standard method of `Function.prototype`. The checks of
$`\mathsf{checked}(D)`$ see the uses $`M`$ makes of the class's binding by
name; code of other modules, and code reaching the class value otherwise
(`this` in its static code, an instance's `constructor`), is what the
assumption covers. A module of the program is checked on its own; that run checks
$`D`$'s code. Under the assumption the JavaScript test reads the binding,
reads the prototype, which runs no code, and walks `x`'s chain, as the
lowered test does (argued here, not proved; Lean proves the lowered
program's safety). Refused, each with its case: a class expression a
constant holds (`invalid-instanceof-expression-value-import`), a class an
ambient module declares (`invalid-instanceof-ambient-value-import`), one
extending such a class (`invalid-instanceof-ambient-base-value-import`), a
module writing its class's binding, with or without a suppressing comment,
one using the binding otherwise (`invalid-instanceof-hooked-value-import`,
`invalid-instanceof-getter-value-import`), and a local constant holding an imported
class (`invalid-instanceof-alias-value-import`). A local class extending an
imported one is refused already ([derived classes](SOURCE-ELABORATION.md#derived-classes)).

### Types stated by annotations

A qualified type name can read a type alias or interface through namespaces
declared in `.d.ts` files. TypeScript binds each qualifier and the final
identifier. The reader uses the final declaration's identity, including its
file and span, and reads its equation and type arguments as for an
unqualified reference. This reads a type equation and creates no value
binding for a namespace. Standard library namespaces use their reviewed
overlays.

The written annotations that determine a declaration's exposed type, by its
kind. These, and only these, are read for a declaration a type reaches; no
function body, initializer's code or static block is read. A declaration
without them is refused
([fragment boundary](SOURCE-FRAGMENT.md#refused-on-principle)). The structure is the checker's symbols, not
syntax: what a name or a selection denotes is one symbol, its annotations
the union over its declarations (an overload set's, an accessor pair's, a
merged entity's); a class's members are its instance and static member
symbols, apart; a module's or namespace's are its exported symbols,
`export =`, a default export and ambient members included. A member under
a computed name, which the checker binds late, counts by its declaration,
and its name's entity is swept. A name path, `typeof E.p₁…pₙ` (a qualified name, a property access, a
`typeof` or import type), contributes the determining annotations of every
declared entity on it: the root, which must have them, and each later step
with a declaration, with everything those annotations name. A step the
checker synthesises (a mapped type's member, an instantiation's) has no
declaration and needs none: its type is computed from annotations already
swept. A module or namespace a further step selects from contributes
nothing itself.

| Declaration | Determined by |
| --- | --- |
| Interface, type alias | Its whole syntax |
| Variable, binding element, parameter | Its own annotation, or its enclosing pattern's; a parameter without one, its [literal default](#literal-defaults); a `const` initialized by a literal naming nothing (a string, number, bigint, Boolean or `null`, signed or parenthesized, an object or array literal of these, `as const` or not), each destructuring default on the way a literal too; a `const` initialized by a function literal, its parameter and result annotations |
| Property declaration or signature | Its annotation; an untyped non-static property of an ambient class (including a `private` field emitted in a `.d.ts` file) has no initializer and is read as readonly `unknown` (`classInstance`) |
| Property assignment, default export | Its value's: a literal naming nothing; a function's parameter and result annotations; a nested object literal's properties, each by its kind; an assertion's type (`as` or angle-bracket) |
| Function, method, signature | The symbol's overload signatures if it has any, else its parameter and result annotations; a function's or method's defaulted parameter is optional to its callers |
| Accessor | The symbol's getter result or setter parameter, either for the pair |
| Constructor | Its parameter annotations, or its overloads' with the implementation's parameter properties |
| Class | Its type parameters, its heritage, and every instance and static member symbol |
| Namespace, module | Every exported symbol, `export =` and a default export included |
| Enum, enum member | Its value |

#### Literal defaults

A parameter without an annotation whose default is a literal $`\ell`$ states
the type TypeScript's `isolatedDeclarations` declares for it, $`\ell`$'s
type widened to its kind, so the boundary stays written in the source:

```math
\frac{x\ \text{a parameter with no annotation and default}\ \ell\qquad \mathrm{widen}(\ell)=T}
     {(x=\ell)\;\equiv\;(x{:}\,T=\ell)}\ \textsf{literal-default}
```

where $`\mathrm{widen}`$ is defined on these literals alone: `true` and
`false` give `boolean`; a numeric literal, or one under a single `-`, gives
`number`; a bigint literal, or one under a single `-`, gives `bigint`; a
string literal or a template without substitutions gives `string`. Any other
unannotated parameter states no type and is refused ("missing type
annotation"), although TypeScript also reads `+1`, `as const`,
templates with substitutions, `null`, `undefined` and object literals
(TypeScript 5.9, 6.0 and 7.0, measured 2026-11-05). The type is the widened
one, so a caller may pass any value of the kind and the body may write any
(`literal-default-parameters`). After the rewrite the parameter is an
annotated one with a default: a caller sees $`T\cup\mathsf{Undef}`$ at an
optional position, and the default runs at the call, in the body's
parameter binding ([patterns](SOURCE-ELABORATION.md#patterns)), checked by
the function's own unit. Every reader of a parameter's type applies the
rule (`literalDefaultName`): a module function's, a method's and a
constructor's parameters, parameter properties, an imported function's,
constant arrow's or class's declared signature
(`literal-default-value-import`), and a closure's parameter where no context
types it. A closure parameter its context types keeps that type, and a
written one stays refused
([patterns](SOURCE-ELABORATION.md#patterns)).

### Native contracts over kinded worlds

A host value's declared signature is read over kinded worlds: every location
has a role fixed at its allocation (a field, a binding's cell, an element
cell, an array's or a view's spine, an object's identity), and a well-formed
heap holds at each location contents of its role's shape, references
included ([kinds](SINGLE-PASS-PROOF.md#kinded-states)). The host and the
libraries are modeled ([modeling a library](#modeling-a-library)), and an
accurate model of them is one that holds over these worlds:

- **its initial state is well-formed**: at each finite budget, the initial
  host environment has a representation as a heap meeting an admissible
  kinded world, its collected declarations' objects meeting their types,
  and every binding of the environment holding valid references
  (`EntryHolds` and `RootsOk`, the entry conditions of an accepted
  request's guarantee, [the headline](SINGLE-PASS-THEOREM.md#the-final-statement));
- **its operations meet their full contracts on such states**: every value
  the initial environment binds, native or imported, and every callable
  member reachable through a host object, meets its signature: from a
  well-formed entry with the callee's, the receiver's and the actuals'
  references valid, each step of the invocation, the callbacks it runs
  included, keeps the heap well-formed under one extension of the entry
  world and the running term's references valid, and an exit, normal or a
  throw, meets the signature's result or exception type and
  postconditions. A native allocating a property allocates a field, one
  growing an array's spine lists fresh element cells, and none changes a
  view spine's length.

Lean proves the structural part of the first: the empty state is
well-formed at every budget (`Kinds.empty_state`), and allocating a declared
object whose contents have their roles' categories and their fields' types,
with valid references, keeps the state well-formed and gives the object its
record type (`Kinds.alloc_state`, the program's allocation rule), so a
declaration set of records, prototypes and cells whose fields' contents can
be allocated in some order is realized from the empty state; a structural
example holding every family at once, a typed array's view spine and
metadata included, is `Kinds.families_state`. What stays assumed is the
contents no allocation constructs: a callable's membership in its function
type (the behaviour of native code), and a host object's view spine and
length metadata, which no source allocation makes.

A call contract states a typed array's element write (`%ByteSet%`, a
view's `fill`, `copyWithin` and `set`) as postconditions of its normal exit
(`ElementWrite.schemaPosts`): the action of
$`\{\mathsf{all\text{-}views}:\mathsf{grow}\}`$, which on well-formed
states is the view-element write from the entry world and heap to the exit
world and heap (`Kinds.ViewWrite.frame_iff`), at the one world the exit
reaches. The exit world extends the entry one and the exit heap meets it;
every location whose role in the entry world is no view spine keeps its
contents; a view spine keeps its length, and each cell it newly lists is
fresh. The roles are the entry world's because a role assignment chosen only
to fit the entry heap may give an array's spine the role of a view
spine, and so let the write change it (from `[arr [some 1], null]` to
`[arr [some 2], null, null]`, location 0). The meaning of callable and
constructor types carries these contracts, so `mode8Accepted_sound` is
relative to the model's accuracy through the entry conditions of its
conclusion; graph code meets the same condition by proof (`goto_safe`),
establishing every postcondition its signature exports
(`ProgramTyping.exportsEstablished`), which states no element write. The
[trust surface](DESIGN.md#trust-surface) lists it.

#### The contract per exit

A signature's effect is its specification per exit of a call
(`CallEffects.Effect`, in `Semantics/Exits/EffectSignatures.lean`): its exits
(`Effect.schema`), its promise, and its preconditions on the receiver's
elements and on the call's values. For the normal and the exceptional exit
it states a frame, a list of region and change entries, and a list of
two-state postconditions (`CallEffects.ExitSchema`, `Parity.Formula`). An
exit specification holds of a transition where the transition is an action
of the frame and every postcondition holds, all in one two-state
interpretation (`ExitSpec.Holds`): the entry environment holds the call's
positions (`callEnv`), the exit environment the result or the thrown value
at `0` and the call's positions one higher (`ensuresEnv`). The frame of a
signature is its normal exit's (`Effect.frame`, read by `Effect.within`).

The specification is stated once for every arity, as a schema (in
`Semantics/Exits/ExitSchemas.lean`): its postconditions name the actuals from a
position on (`WitnessSeq.restFrom`, a rest parameter's actuals) and state a
transport over every entry slot by a shift and finitely many replacements
(`TransportSchema`). A call of `n` actuals instantiates it (`Exits.atArity`,
the note's Call), the signature's summary at arity `n` (`Effect.summary`):
the rest splice at the positions `1` to `n`, a transport at an entry scope of
`max (n + 1) k` slots, `k` the slots its replacements name. Only
instantiated formulas are interpreted.

The documents write an effect as its exits
([the serialized effect](REQUEST-PROTOCOL.md#the-serialized-effect)). The
front end states a native's or a library's contract through its builders
(`frameEffect` of a stated frame, `footprintEffect` of a closed bound's
three class entries, `tools/type-graph.mts`), whose options name the exits:

- **normal frame**: the stated frame's entries, then the receiver's own
  value locations (`receiverFields`) or else its spine (`receiverSpine`) at
  `any`;
- **normal postconditions**: the result's fresh spine (`fresh`) and fresh
  object (`freshObject`), the receiver's elements where the result is
  `true` (`elements`), each stated index fact (`ensures`); for
  `receiverGrows` the action of `{receiver spine: any}`, the receiver
  spine's extension and the append of the actuals; for an element write the
  action of $`\{\mathsf{all\text{-}views}:\mathsf{grow}\}`$, and for
  `assign` View-Write at the typed array's format, for an exact write
  View-Write at the element type's format and its precondition's facts,
  with the result the value written; an exact write states its range among
  its preconditions, and the builder refuses one that does not;
- **exceptional exit**: the normal frame and no postcondition where the
  options state `onThrow`; otherwise $`\top`$, the three class entries
  at `any`, and no postcondition.

A contract states no assertion-arena formula (stated limit): its
postconditions are operational posts, index facts, transitions, transports
and their conjunctions, read at the empty arena, and a schema is well formed
only where it references no arena node (`Exits.arenaFree`); such a formula
holds alike at every arena (`ExitSchema.holds_instantiate_arenaFree`). The
one decision reading it, binding, reads the bound signature's exits, which
reference none (proved: `Exits.dropWeak_arenaFree`). A contract that needs
an assertion would carry its own arena.

What a callable's type guarantees of a completion is the completion's
instantiated specification at the call's entry and exit states
(`Exits.exitPost`, in `Semantics/Exits/ExitPosts.lean`): the exit state is
admissible from the entry, the heaps meet the frame, and every
postcondition holds. Admissibility is part of the guarantee, as the note's
action of an effect includes it. Read at worlds and heaps it holds at every
well-formed endpoint of positive budget (`Exits.exitPostW`); a safe run
supplies such endpoints at the world it reaches
(`SafePostExcW.complete_normal`, `SafePostExcW.complete_exceptional`), and a
consequence needs to hold only at the admissible states a run from the entry
reaches (`SafePostExcW.weaken_admissible`). A throw's postcondition reads the thrown
value: the native-contract condition states safety whose exceptional exit
raises a value of the exception family meeting it (`SafePostExcV`); a
postcondition that ignores the value is the one `SafePostExcW` states
(`SafePostExcV.iff_lift`). A signature's callable contract (`PromiseWith`,
`ConstructPromise`) is the native-contract condition at its schema's exits
(`Exits.exitPostW`, normal and exceptional). One signature covers another
where its specification entails the other's on both exits (`Exits.Entails`),
its result meets the other's and its precondition is weaker
(`Effect.Covers`; the check `Effect.covers` is sufficient for it, proved:
`Effect.covers_sound`). The check reads the schemas (`Exits.covers`): on
each exit the first frame is included in the other's, entry by entry or
because the other's class entries let everything change, and each
postcondition of the other is one of the first's (`Exits.covers_entails`);
beside it the same promise and a weaker precondition. A promise weakens along coverage at its exits
(`PromiseWith.weaken'`, `ConstructPromise.weaken'`). A bound signature's
exits are its target's weakened at the bound call (`Effect.drop`,
`Exits.dropWeak`: the frame with the positions substituted, or its closed
bound where it names a saved position, the postconditions that substitute,
the others forgotten); they follow from the target's at the forwarded call
(proved: `Effect.drop_exits`, `Exits.exitPost_dropWeak`), read from the
bound call's entry, from which the target's is admissible
(`PromiseWith.bound`, `Exits.exitPost_entry`). Binding keeps a promise
about an actual past the saved ones and no precondition (`Effect.keeps`).

A call's completions read at heaps are its exits at the call's evaluated
actuals, a construction's omitted positions `undefined`
(`Effect.callPost`, `Effect.callExc`, in `Semantics/Exits/ContractExits.lean`;
from exits held from the call's entry: `Effect.heldPosts_call`). Each
consequence a decision of the pass reads of a call is derived from the
exit's frame or one of its postconditions: the frame
(`Effect.callPost_within`, on a throw `Effect.callExc_exitFrame`,
`Effect.callExc_frame`), a fresh result spine or object
(`Effect.callPost_fresh`, `Effect.callPost_freshObject`), the receiver's
elements (`Effect.callPost_elements`), the index facts it ensures
(`Effect.callPost_ensures`); and, each from the postconditions that state
it, read at the call (`Effect.callPost_holds`), the receiver's growth from
the frame `{receiver spine: any}` and the spine's extension
(`Effect.callPost_spineGrows`, `receiverGrows_iff`), the append of the
actuals (`Effect.callPost_appends`, `receiverAppends_iff`), the frame
`{receiver spine: extend}` from the growth and the append
(`Effect.callPost_receiverExtendFrame`), an element
write's change from the views' growth (`Effect.callPost_viewGrowth`), and
an exact element write from View-Write at its element type's format with
its precondition's facts (`Effect.callPost_exactWrite`, `exactPre_iff`).

Two safety derivations of one invocation reach the same heaps and terms at
worlds of their own; their guarantees conjoin at the first's worlds where
the second's are independent of the admissible exit world at a fixed heap
and budget (proved: `SafePostExcV.cross_independent`, `IndependentFrom`, in
`Semantics/Exits/ExitWorlds.lean`). A guarantee whose postconditions read the exit
only through its heap is (`Exits.independent`): no assertion at the exit and
no transport certifying a rigid image, both of which read the exit's
admissible futures. Every two-state formula is monotone in its
exit, kept where the exit is replaced by a state admissible from it with the
same heap (`Parity.Holds.mono_exit`). Two signatures of one value with the
same result meaning give both guarantees at one exit (`PromiseWith.conj`),
and so the guarantee of any signature the conjunction of their schemas
covers (`PromiseWith.combine`, `Effect.meetCovers`, which checks the
second's exits read through their heaps alone, `Exits.exitHeapOnly`, and
canonical transports on both): on each exit the conjunction holds exactly
where both exits do (`Exits.exitPost_meet`). The signature's effect and the
native-contract condition are in `Semantics/Exits/EffectSignatures.lean`, the
callable contracts in `Semantics/Exits/CallEffects.lean`.

A guarantee stated beside the frame is a postcondition `.transition Φ`, so
the frame and it hold of one transition. A module function's summary reads
its own positions (proved: `Effect.summary_scoped`). The pass decides from
the exits.

## Certified imports

An imported function of the program is read at its declaration's ordinary
signature, which states the effect its [statement](SOURCE-ELABORATION.md#stated-effects)
states and none without one. A **certified import** is read at an
**established entry** of its module's interface: a footprint, an on-throw
flag and a returned footprint that the check of the imported declaration's
own module establishes from its code. This is the checked evidence
[inferred call effects](SOURCE-ELABORATION.md#inferred-call-effects-elaboration-and-certification)
require; the import's TypeScript declaration supplies none.

**Origin.** Every import of a module the fragment lists resolves to its
origin by its terminal declaration identity alone, the one TypeScript
resolves the import to, through re-exports; a re-exporting module's own
execution is part of the runtime module graph below. Where a function of
that module binds the declaration's name, its name lying in the
declaration's span, and the binding is **stable**, the read resolves to
that function, whatever its form (`resolveRead`, `Imports.lean`): a default
import of an `export default function` is the named import of `default`
([default imports](SOURCE-ELABORATION.md#default-imports)). A binding is
stable where no code of its module writes it; stability is a property of
the binding, established once per module for each function binding it
declares (`DecodedModule.stable`), and the parser lists no module whose code
it leaves unlowered writes the binding of one of its function declarations.
Where no function binds the name, or its binding is written, the module's
initialisation holds the value: no function's entry states it, and the
import is read at its ordinary signature. A guard's entry states both its
plain and its promise signature, its one request checked at the promise's
goal realizing both ([the module layout](SINGLE-PASS.md#the-module-layout));
a guard whose body breaks its promise is refused at its own unit, publishes
no entry, and is read at the ordinary effect, narrowing nothing
(`invalid-false-guard-value-import`, run under Node). An import of a module
the fragment does not list, and one whose local name another import also
binds, is read at its ordinary signature.

**Two graphs.** The **module graph** has a node for each implementation
module the fragment lists and an edge for each resolved implementation
import; its strongly connected components form a DAG, checked in dependency
order, and a component's members are checked in the order of their
locations (`interfaceComponents`). Each member's step reads only the
entries published before it, so an import of a later member of its own
component is read at its ordinary signature, and the reads at established
entries form an acyclic graph. The **runtime module graph** is the modules'
import relation as the host evaluates it, ordinary imports and re-exports
included; it may have cycles. Certification reasons about the first; the
second bears on initialisation and binding, below.

**The documents.** The parser lowers every module the module graph may
need before any check runs: every program module the checked file imports a
value from (declared in a source file of the program, outside declaration
files and installed packages), transitively,
each under the checked file's TypeScript
program and options and the run's
[tag selection](HOST-FAMILIES.md#the-runs-selection), so that both readings
of a declaration resolve alike. The fragment's required `modules` array
([the wire](FRAGMENT-FORMAT.md)) lists each once: its **artifact**, the
module identity its declarations carry (`location`) and the `sha256` of the
exact bytes lowered, then its declarations, top-level code and functions,
as a file's own fragment holds them, its own identity written as
`location`. A function of such a module is a **unit**, named by its origin:
the module's artifact, the declaration's span and its name. Origins come
from the parser's resolution and snapshot.

**Failure boundary.** A module function the parser cannot lower is absent
from its module, with the parser's reason, and its module's other functions
stay, but for those reading an absent function, which are absent with it,
the read as their reason, until no function left reads one. A module whose
top-level code cannot be lowered, or reads an absent function, has its
top-level code left out: each name that code binds is absent, with that
refusal as its reason, and so is each function reading one, and the
document's initialization is empty. A refusal located in a function's code
outside its lowering (a scan of the whole module, such as the globals it
reads) leaves that function absent the same way, and the module is lowered
again (`lowerModule`). A module refused elsewhere (its declarations, an
import) is absent: its imports are read at their ordinary signatures. An
absent function's code, and top-level code left out, is checked by no run:
an import of an absent function is safe under the assumption that an
imported value meets its declaration, and a function kept reads no name
the code left out binds, so its own check establishes its entry whatever
that code does to values beyond the module, which the same assumption
covers ([imported values](#imported-ambient-and-global-values), the
[trust surface](DESIGN.md#trust-surface); `absent-init-value-import`). A unit reading an import whose
module's document leaves a name the read reaches unbound is refused, at
`unbound name x in M, read through the import 'n'` (`unboundImports`). An
import read at its ordinary signature is refused where that signature is
not representable in full.

**What establishes an entry.** One step per module
(`establishStep`, `FragmentFront.lean`) plans the module over its own
document and type table, reading the entries published before it, and
gives each of its functions the footprint, on-throw flag and returned
footprint its steps establish (`PassProposals.proposals`, as for a file's own
functions, [footprints](FOOTPRINTS.md#the-checked-callback-contract)). It checks with
the single pass every group that the functions whose footprint is more than
the ordinary effect reach, the module's initialisation where they reach a
name it binds (the initialisation unit and order, `Elaboration.lean`). A
function's footprint is established where its group and, transitively,
every group it depends on are accepted (`establishedUnits`); an
established footprint is published as an entry where its function is laid
out (`FilePlans.laidOut`) and the store-map check accepts the entry's
interface rows (`moduleRowsAgree`). Every other function's entry is
`ordinary`. Every other fact of a unit's environment is an explicit
assumption, the [import assumption](#imported-ambient-and-global-values)
its module's own run also makes. An initialiser that is not checked never
supplies an established entry.

**Binding.** Lean reads an import at an established entry where the import
resolves to a function (its origin, above) and its module's interface, over
the same module document, publishes an entry for that function. The
entry's contract and the importer's declaration of the import correspond
where the store-map checks below relate them; nothing else compares the
two readings. The entry carries its function's interface type as rows of its
module's store; the importer reads the entry only where the store-map
check from those rows to the type its own store reads the import at
accepts, and a refused read refuses each unit reading the import, at
`signature rows differ` (`FilePlans.refuseRows`). So the footprint the
importer reads is the one its declaration's code establishes in its own
module's check. A store map relates two stores' built-ins only where both
state them, so a module's document, and the document of a file importing
one, list `ArrayProto` whatever their code writes. Both stores read every
symbol identity, a symbol key and an effect's symbol literal, at its
canonical number, a function of the `unique symbol` declaration's identity
(`Fragment.canonicalSymbols`): a component's request and an importer's
fragment are renumbered as they are read, each module document with its own
symbol list; an identity its document's list does not declare is refused,
and so are documents read together in which two identities share a number
(`Fragment.symbolNumbersApart`). So a
symbol has one key in every store, and one key is one symbol. The check
relates a clause to an image clause up to the order of a record's or a
dictionary's conjunctions, which a meet lists in its parts' order, and up to
the order of an operand's members (`StoreMaps.Reordered`,
`semWithArgs_reordered`;
[store maps](SINGLE-PASS-THEOREM.md#signature-agreement-across-two-stores)).
The row check is incomplete for unions with two members of one row shape,
for qualified schemes, and for two conjuncts of one key paired in the other
order: such a read is refused at `signature rows differ`. Measured 2026-11-12 (CPU, best of 5 alternating
runs at load 18–22, without and with the rows): the cases' module stages
563 → 908 ms over 22 components, their interface documents 2.36 → 5.65 MB.

**The ordinary signature is kept.** The function is checked at its
annotation's signature with the effect added, its annotation obligations
retained, as
[elaboration](SOURCE-ELABORATION.md#inferred-call-effects-elaboration-and-certification)
states for a module function. The importer reads the import at its
declared signature with the entry's footprint, on-throw flag and returned
footprint (`importedArrow`), which the structural comparison makes the
module's own signature with that effect. Its code is then known to discard
further actuals, so it may be passed where a signature binding more
parameters is expected.

**The run.** The pipeline discovers every reachable SCC across the checked file
and its imported modules and schedules them through one uniform `unit` stage
([the stage store](STAGE-STORE.md#single-pass-module-interfaces);
`scheduleUnits`, `pipeline/unit-scheduler.mts`, driving `--unit-worker 8`).
An entry not established leaves its import at the ordinary signature; parallel
`stated` edges are link-checked via `match-rows` with deterministic fallback
and topological downstream re-checking on mismatch or callee refusal. Dense
`map` needs a callback footprint that keeps dense prefixes
([FOOTPRINTS](FOOTPRINTS.md#the-stable-set-for-density)).

**What the theorems state.** `SourceClaimJson.PassUnit.mode8Accepted_sound`
(`PassUnitRun.lean`) states, for each group a mode 8 check accepts, the
importer's and each module step's alike, that every member's plan crosses
the exhaustive certification and its request is safe (`PassUnitSafe`):
safety, its footprint and its stated assertions, from every entry meeting
its inputs, a certified import's slot at its entry's type among them. The
interface's entries and rows are free inputs of that theorem. The
cross-module theorem `crossModule_safe` (`PassUnitCross.lean`) states that
an importer's laid-out functions meet their interfaces, each import read at
an established entry discharged by its module's step, under the hypotheses
it names: the publication order (`ReadsEarlier`), each published entry's
step and layouts, the chosen slots, and the declared, stand-in, host and
module-cell slots met; `established_of_provenance` gives the steps from the
replay's provenance (`InterfaceProvenance`, a trusted boundary of the
[stage store](STAGE-STORE.md#replay-and-trust)) and the steps' fold
(`EstablishProvenance`). Neither theorem constructs a module's environment,
proves that initialisation succeeds, or proves that the value an import
binds at run time is the module's function value: those are the linking
obligation's.

**The linking obligation.** The conclusions combine into safety of the
linked program under a runtime invariant: at every certified read, the
binding holds the unit's closure, whose captures meet its input contracts
in the current heap and world, and the module's initialisation and all
execution after it preserve that. The eligibility rule makes the first half
a property of the parser's resolution and of the host's module loader (an
exported declaration never reassigned holds its closure once its module is
evaluated); the second is the obligation of
[module composition](../WORK.md#module-composition) for units certified
against each other's signatures, on which the units of one module rely too.
A dependency whose initialisation throws stops the importer's evaluation:
certifying a body proves no initialisation succeeds. The invariant is a
review obligation, listed with the import assumption and in the
[parser, lowering, declared-types and host bridges](TRUST-REDUCTION.md#the-bridges).

**A catch.** A certified import's footprint holds on normal return, and on
a throw where its entry states `onThrow`
([exceptional footprints](SOURCE-ELABORATION.md#exceptional-footprints)).

## One equation per declaration

A declaration is one equation, and a type a unit names is a finite term over
the equations ([RECURSIVE-EQUATIONS §5](RECURSIVE-EQUATIONS.md#5-from-source)).
Lowering (`EquationLowering.source`) makes a head per declaration whose
equation is an object type or has bases, per generic method of such a head,
per source type literal and per generic unit, never per instance: a
generic application $`D\langle\vec U\rangle`$ is the label $`D(\vec U)`$,
and its row is $`D`$'s template instantiated at $`\vec U`$ when a check reads
it, which leaves every application inside unexpanded. So a recursive family
of applications, `Pair<[T, U]>` or `Promise`'s `catch`, is finitely many
heads, and there is no budget, colour or depth: an alias reached again before
a constructor is refused as unguarded, and everything else terminates
because heads are keyed by source occurrence.

An interface declared more than once, in the checked file or in a module it
imports (`interface-merge-value-import`), as TypeScript merges it, is one
declaration: its body holds every declaration's members, each at
its own type. Its type parameters are positional: each declaration binds a
prefix of the longest list under the same names (TypeScript requires the
others to have defaults), and its members are read with the parameters it
binds, so a name it does not bind is what that name denotes there. The first
declaration binding the longest list is its identity. A position's bound and
default are those a declaration states there, read in its scope (TypeScript
requires declarations stating one to agree; `interface-merge-parameter-defaults`).
The declarations name
no member twice and state at most one index signature of each key kind, or
the interface is refused:

```math
\frac{\mathtt{interface}\ I\langle X_1\ldots X_{k_i}\rangle\ \{\varphi_i;\ \vec\sigma_i\}\ \ (1\le i\le n)\quad
      k=\max_i k_i\quad
      \mathrm{names}(\varphi_i)\ \text{pairwise disjoint}}
     {⟦I\langle X_1\ldots X_k\rangle⟧=⟦\{\varphi_1\cdots\varphi_n;\ \vec\sigma_1\cdots\vec\sigma_n\}⟧}\ \textsf{interface-merge}
```

with $`\varphi_i`$ a declaration's fields, methods and index signatures and
$`\vec\sigma_i`$ its call signatures, each read in the scope of
$`X_1\ldots X_{k_i}`$ (`interface-merge-prefix-parameters`).

The store a unit is elaborated over is the lowering's heads, and elaboration
grows it ([Equations/Store.lean](../lean/Verification/Source/Equations/Store.lean)): a union of clauses, a scheme over a closure's
binders and a bounded binder's meet each become a head whose template lifts
the owned parameters it names to arguments. Every unit of a file grows the
one store in turn, and once elaboration is done the heads are validated
(`Equations.ofRaw`) and every request is checked over their
`Equations.graph` (`fragmentPlansWithModules` in `FragmentFront.lean`).

### Block-scoped type declarations

A `type` or `interface` declared in a block (a function body, a block
statement, a loop's body, a `switch`'s case block, shared by its clauses)
is erased by TypeScript's emit: the statement has no execution, and it
binds a type name over its whole block, before and after it, as a
module-level declaration binds one over the module. Its equation is read by
the readers every declaration's is, lifted over the type parameters it
closes over: $`\vec X`$, the enclosing type parameters its declaration
names (its equation, its parameters' bounds and defaults), directly or
through a block type it names, each one TypeScript resolves at
the declaration's block (a parameter a nearer declaration of the same
spelling hides there is not one), outermost first, then its own
$`\vec Y`$. The captured arguments are equation arguments: the unit whose
binders they are still owns them ([generic methods](#generic-methods)).

```math
\frac{\mathtt{type}\ L\langle\vec Y\rangle=\tau\ \text{declared in a block}\quad
      \vec X\ \text{the enclosing type parameters}\ \tau\ \text{names, resolved at that block}}
     {L(\vec X,\vec Y)=⟦\tau⟧}\ \textsf{block-type}
\qquad
\frac{\Gamma\vdash_R S}{\Gamma\vdash_R\ \mathtt{type}\ L\langle\vec Y\rangle=\tau;\ S}\ \textsf{type-statement}
```

and an interface the same way, its merged declarations in one block
together. A reference is read at the declaration TypeScript binds it to
(`blockTypes` in `declaration-graph.mts`), so a block declaration shadows
a module declaration, a library type or a type parameter of the same
spelling inside its block and nowhere else, and a type parameter of a
nearer generic function shadows it in turn. This resolution also applies to
computed aliases, before standard `Awaited`, associated-result and
qualification rules. Every collected equation is available to rest-type
expansion by declaration identity, including equations reached through
another block alias. Its captured arguments are the
binders themselves, each required to be the binder TypeScript resolves
that spelling to at the reference:

```math
\frac{L(\vec X,\vec Y)\ \text{a block type}\quad
      \text{each}\ X_i\ \text{resolves to itself at the reference}}
     {⟦L\langle\vec\sigma\rangle⟧=L(\vec X,⟦\vec\sigma⟧)}\ \textsf{block-reference}
```

A reference where a nearer binder hides an $`X_i`$ is refused, since no
argument there denotes $`X_i`$ (`block-type-hidden-binder-refused`), as is
a block type naming another whose captured binder a nearer declaration
hides at its own block; so is a contextual type TypeScript states at a
block type closing over a binder, whose alias arguments state only
$`\vec\sigma`$. An application of a declaration completes its arguments
through `completeArguments`, which takes the captured arguments from its
reader's scope (a binder at a use; in an equation or a default, the
instantiation's argument at the declaration's own captured position for
the same binder, by identity; the written application's binder in the
bounds sweep) or refuses the application. The evaluation of a computed
alias (`computed-types.mts`) completes its own arguments as written, each
in its scope, which a conditional's distribution over a union member needs,
and takes the captured ones through the same identity check at the use
(`capturedAt`, `tools/declaration-graph.mts`). A reference whose captured binder is hidden is refused
before any evaluation, including a default naming a computed alias and a
larger computed form naming a block type: each named block type is checked
at the captured binder identities, transitively through the block types it
names, with cycles visited once. This check precedes consuming a computed
result, including mapped keys and mapped modifiers
(`block-type-computed-hidden-binder-refused`,
`block-type-computed-default-hidden-binder-refused`,
`block-type-computed-form-hidden-binder-refused`,
`block-type-computed-indirect-hidden-binder-refused`,
`block-type-computed-mapped-hidden-binder-refused`). A
block declaration whose equation the readers cannot represent is refused at
its use, as a module declaration is. One TypeScript computes
from its parameters is evaluated at each application
(`computed-types.mts`), its captured parameters at the binders there; a
computed form naming the parameters of one closing over a binder, which
TypeScript evaluates only at an instance, and an associated-result alias
declared in a block are refused.

### Generic methods

A declaration's generic method `m<U⃗>` is a head `D.m` of its own, taking
`D`'s parameters and binding `U⃗`: a scheme whose signatures take the
declaration as receiver, lowered as a host-relative member with quantified
signatures whose receivers admit every value (the member bound to its host
is what meets the scheme, [records](POSITIVE-TYPES.md#records)). Its binders
are owned by its application, $`\mathsf{bound}(D.m,\vec A,j)`$, so two
applications of `D` at different arguments bind different labels, and two
members of different declarations do too. Such members relate by quantified
coverage up to renaming the target's binders to the source's
([RECURSIVE-EQUATIONS §4.1](RECURSIVE-EQUATIONS.md#41-quantified-signatures),
`SchemeRenames`): as many binders, of the same kinds, each target bound
within the source's, and the source's signatures covering the target's
renamed. Members binding different numbers of binders are not related. A generic
member of a library prototype (`ArrayProto`'s `forEach`, whose receiver is an
array of its element binder) stays a readonly view of its scheme. A rest
typed by one of the method's binders makes it a pack parameter, bounded by
its element pack. A value binder $`p`$ with a declared bound $`B_p`$
establishes a parameter's bound $`B`$ through that one:

```math
\frac{p\ \text{a value binder}\quad G\vdash_c B_p\le B}
     {p\ \text{establishes}\ B}\ \textsf{binder-bound}
```

A binder the source spells by its name, in an annotation or a claim, is its
name's placeholder until the unit or closure that binds it is elaborated: a
generic unit's binders are the owned parameters of its head
(`EquationLowering.enterUnit`), a generic closure's those of the scheme its
claim states (`Scheme.schemeRowOf`), and each annotation and claim inside
reads the name as that parameter (`EquationStore.rebind`). A call of a
generic closure reads the name, wherever its scheme's signature spells it,
as the call's type argument (`Scheme.closureRows`).

### Generic function and constructor types

A generic function type `<p₁ extends β₁, …>(x⃗: A⃗) => R`, in a declaration
or in an annotation, is the scheme row
$`S=(\vec p;\ \top,\vec A\to R;\ \vec\beta)`$ whose signature takes any
receiver, a binder without a bound bounded by the source values
([scheme rows](POSITIVE-TYPES.md#parameter-and-scheme-rows)). A value of it
meets its signature at every instance within the bounds, in every world,
at every level:

```math
v\in⟦S⟧_n(W)\iff\mathsf{Invocable}(v)\land\forall j\le n.\ \forall\vec X\in\mathcal D_S.\
  \mathsf{Bounded}_j(\vec X)\Rightarrow v\in_j\mathsf{Calls}\bigl((\top,\vec A\to R)[\vec p\mapsto\vec X]\bigr).
```

Three sources give a value of such a type:

```math
\frac{f\ \text{a generic closure}\ \langle\vec p\le\vec\beta\rangle(\vec x:\vec A)\Rightarrow e\quad
      \vec p,\ \vec x:\vec A\vdash e:R}
     {f:(\vec p;\ \top,\vec A\to R;\ \vec\beta)}\ \textsf{closure}
\qquad
\frac{g\ \text{a generic module value}\quad \mathsf{sig}(g)=\forall\vec p\le\vec\beta.\ \vec A\to R\quad g\ \text{read, not called}}
     {g:(\vec p;\ \top,\vec A\to R;\ \vec\beta)}\ \textsf{module-scheme}
```

and the scheme an annotation or a declaration states. A closure without a
result annotation is claimed at its body's type, widened as TypeScript
widens an inferred result's fresh literals (a body returning only calls'
and fields' values keeps the literals their declared types state, and a
generic call's binder whose every candidate type comes from a callback's
result keeps them too),
the object literals it returns with their exact
keys ([literals a spread copies](SOURCE-ELABORATION.md#literals-a-spread-copies)),
which the closure's code is then checked at
([generic closures](EXPRESSION-TYPING.md#call-schemes)). In
**module-scheme**, $`g`$ is a generic module function, certified at every
assignment of its binders (`TolerantFrames.nodeChecked_reassign`), or an import,
assumed at its declaration: either way it meets $`\vec A\to R`$ at each
instance within $`\vec\beta`$, which is membership in the scheme row. Its slot
reads each binder as its meet with its bound, as a closure's scheme does
(`Scheme.moduleScheme`); a binder bounded by another binder, a
resolution-qualified binder and a binder typing a rest are refused there,
since the scheme row states none of them. A generic module value that is
called is read at the instances its calls name (`Scheme.moduleInstances`).

#### Construct schemes

A class value can meet a generic constructor annotation. For example,
given a class `Box<T>` whose constructor takes a `T` and stores it in a
field `value: T`, the following binding checks the class value against
a construct scheme. [Pipeline example](../pipeline/examples/generic-constructor-type.ts)

```typescript
const make: new <T>(value: T) => Box<T> = Box;
```

The annotation denotes a construct scheme
$`S=(\vec p;\ \vec A\to R;\ \vec\beta)_{\mathsf{new}}`$.
$`\vec p`$ names the type parameters, $`\vec\beta`$ gives their
bounds, $`\vec A`$ gives the value parameter types, and $`R`$ is the
result type. In the example, the binder is `T` with no declared bound,
the value parameter has type `T`, and the result is `Box<T>`.

The initialization unit checks the class’s constructor code at its
abstract binders. Its scheme contains the construct signatures. A
static-field read uses an instance of the class value whose contract
carries the field. A unit that reads the class’s static fields gets a class
slot holding those instances. They establish the construct signatures at
the named instances only. See [class contracts](#classes) and
[scheme rows](POSITIVE-TYPES.md#parameter-and-scheme-rows).

```math
\frac{
  \mathsf{ctor}(C)=\forall\vec p\le\vec\beta.\,
  \mathsf{new}(\vec A)\Rightarrow C\langle\vec p\rangle
}{
  C:(\vec p;\ \vec A\to C\langle\vec p\rangle;\ \vec\beta)_{\mathsf{new}}
}
\quad\textsf{class-scheme}
```

Here $`C`$ is a generic class read as a value, and $`\mathsf{ctor}(C)`$
is its checked constructor signature. The conclusion supplies the scheme
that the annotation on `make` requires.

A direct `new Box<number>(1)` uses a constructor signature instantiated
from the class declaration. A call through a generic constructor annotation
such as `new make<number>(1)` falls outside the source fragment.
A generated `super` call checks an instance of the
internal constructor scheme. Its type arguments come from the heritage
clause and determine the exact image of the constructor’s parameters and
allocation result. See [generic base lowering](SOURCE-ELABORATION.md#generic-bases).

Schemes of one kind relate by quantified coverage up to renaming
([RECURSIVE-EQUATIONS §4.1](RECURSIVE-EQUATIONS.md#41-quantified-signatures));
a call scheme and a construct scheme are never related;
a union of schemes is met by a member of either arm. So `identity<T>` meets
`(<T>(x: T) => T) | (<T>(x: T) => string)` at its first arm, and a function
returning a string at every type argument meets only the second.

#### Call scheme instantiation

A call of a scheme-typed value is typed at one
instance $`\vec p\mapsto\vec\theta`$ the walk computes, each $`\theta_p`$ a type
of the graph of its binder's kind and within its bound, checked by the
instance rule ([instances](POSITIVE-TYPES.md#instances-of-a-scheme-row),
[claims](SOURCE-CLAIMS.md#quantified-callables-and-their-eliminations)): a
ground type, an enclosing generic unit's binder as its parameter row, or a
scheme type itself, as in `f(identity)` with `f` and `identity` both at
`<T>(x: T) => T`, whose instance is `T := <T>(x: T) => T`. A comparison
instantiates the source scheme's binders at the target's, which it takes
rigidly. This is sound in the step-indexed model for every such instance,
impredicative ones included: the meaning quantifies over every admissible
family $`\vec X\in\mathcal D_S`$, a semantic family closed downward in the
level, not over the types the checker can write, so no instance is defined
by the scheme being defined. The denotation is the guarded fixed point of the
row equations, the body's operands read below the level, and it exists
whatever the families range over (`QInv`, admissibility of
`schemeSemWithArgs`); every type's meaning, a scheme row's included, is such a
family (`mixedMeaning_valid`), so it is an instance. Decidability comes from
the checker comparing the one instance the walk computes for the call
(`instancesFromWalk`), never searching instances over schemes.

### Methods met with fields

A class's methods are its prototype's, and a method member of a record is a
host-relative member ([method members](SOURCE-MODEL.md#method-members-are-host-relative)):
the object may hold it on its prototype. A key one operand of an
intersection states as a method and another as a field, a view or an
optional field is therefore a method of the meet, as the class operand's
methods are, and the meet states no field at that key (`methodKeysOnly`,
applied by `sourceMeetLists` to each record, dictionary and callable clause
the operands meet in):

```math
\frac{⟦A⟧\ni\mathsf{Ref}(\varphi;\mu)\quad ⟦B⟧\ni\mathsf{Ref}(\psi;\nu)\quad
      K=\mathrm{keys}(\mu\nu)}
     {⟦A\mathbin{\&}B⟧\ni\mathsf{Ref}((\varphi\psi)\setminus K;\mu\nu)}\ \textsf{method-meet}
```

with $`\varphi,\psi`$ the operands' fields, views and optional fields and
$`\mu,\nu`$ their methods. Every reader of the meet's own keys then reads
the method: a spread does not copy it, `in`, an own-key bound and a key
listing do not count it as owned, and a call of it is checked at the method's
signatures. The field's own signature is not added to the method: TypeScript
admits a method where a function-typed field is expected with its parameters
compared bivariantly, so the field's parameter types do not bound what the
method accepts. The meet is a row of its own where it differs from the
model's (`meetOf`), so a `{"meet": ...}` label is read the same
way. An intersection mentioning a type parameter is the model's meet at each
instance, which owns such a field; one whose operands' rows show a key both
as a method and as a field is refused (`invalid-spread-intersection-method-generic`,
executed under Node). An operand that is a type parameter itself states no
member until its instance: `T & { get: () => number }` reads `get` as an own
field, the requirement on external code that a method is never supplied where
a function-typed field is expected
([method members](SOURCE-MODEL.md#method-members-are-host-relative)).

### Binders met with ground types

An intersection of a value binder with ground types, `V & DepSafe`, is a
meet label ([RECURSIVE-EQUATIONS §2.2](RECURSIVE-EQUATIONS.md#22-meaning)),
whose row is the [meet row](POSITIVE-TYPES.md#parameter-and-scheme-rows)
$`p\sqcap\vec c`$. Lowering an intersection (`meetOf`) distributes it over its
operands' unions, one meet label per choice; on ground operands:

```math
\frac{A_k=[p],\ p\ \text{a value binder}\qquad
      \forall i\ne k.\ A_i\ \text{of clause rows}}
     {⟦A_1\mathbin{\&}\cdots\mathbin{\&}A_n⟧=
      [\,p\sqcap\mathsf{meet}(A_{i\ne k})\,]}\ \textsf{binder-meet}
\qquad
\frac{\forall i.\ A_i\ \text{of clause rows}}
     {⟦A_1\mathbin{\&}\cdots\mathbin{\&}A_n⟧=
      [\,\mathsf{meet}(A_1,\ldots,A_n)\,]}\ \textsf{meet}
```

```math
\frac{\vec p\ \text{the value binders among the}\ A_i\ \text{and the parameters of their meet rows},\ |\vec p|\ge 2\ \text{or a meet row among them}\qquad
      \vec c\ \text{the meet of the other operands' and those rows' clauses, or}\ \top}
     {⟦A_1\mathbin{\&}\cdots\mathbin{\&}A_n⟧=
      [\,p_1\sqcap p_2\cdots\sqcap\vec c\,]}\ \textsf{binders-meet}
```

where $`\mathsf{meet}`$ is the operands' clauses met pairwise and folded from
the right: `meetLists` ([conjunction](POSITIVE-TYPES.md#conjunction-and-normalization)),
except that a record of invariant fields met with a function type is the
callable carrying them (`sourceMeetLists`, [below](#intersections-of-functions-and-records))
and that a key one operand states as a method is a method of the meet
([methods met with fields](#methods-met-with-fields)),
and any other intersection (a scheme, a union holding a binder) is refused
rather than an operand being dropped. A function's own annotation lowers its
intersections so, each binder read as the row the unit
reads it as, its parameter row met with a ground bound or with the binder
bounding it (`binderRows`): `T & U`, `T & "fixed"`, `T & object` and
`A<U> & B<V>` are meet rows or meets of application rows over the binders'
rows. An operand whose row is not yet filled, a declaration being lowered or
a recursive application met inside its own equation
(`TreeNode<T> & TreeLeaf<T>` in `TreeLeaf<T>`'s field), makes the meet a row
of its own that waits for it, a pending row filled once every operand is
(`Equations/Core.lean`); a nullary declaration an intersection names is lowered first, so
the declarations' order does not matter. No lowering ends with a meet left
waiting. A meet row is below each of its parameters, so
it establishes what each does. At an instance $`p_1:=U_1,\ldots,p_k:=U_k`$ it
means $`\mathsf{meetLists}(G(U_1),\ldots,G(U_k),\vec c)`$ (`meetOk`, the meet
folded left to right, or in the reverse order), which is exactly what lowering
the intersection at $`\vec U`$ gives. A meet named by an intersection label
([`{"meet": ...}`](SOURCE-CLAIMS.md#encoding)) has its row filled by
`meetRow`.

A generic body's bounded binder is interpreted as the intersection of its
parameter row and its declared bound. The bound may contain other parameters
in scope, as in `T extends Ref<U>`, or name one directly, as in `U extends T`.
This retains the parameter's identity and the bound's member contracts
([generic bodies](EXPRESSION-TYPING.md#call-schemes)).

## Implied bounds

A type parameter is constrained by the bound its declaration writes and by the
bounds its signature implies: constraints read off where the parameter occurs
in the signature that binds it. A body implies none. Two forms exist, and they
constrain differently:

| Implied by | Signatures | Constraint |
| --- | --- | --- |
| an occurrence inside a `Promise` or `PromiseLike` argument | imported, ambient and library signatures and their generic methods | the subtype bound $`T\le N`$ |
| `Awaited<T>`, or declared by `T extends Resolvable` | the program's own generic functions | resolution qualification: $`T`$ owns an observation $`O_T`$ and a result $`R_T`$ |
| declared by `T extends Awaitable` | the program's own function declarations | observation qualification: $`T`$ owns an observation $`O_T`$ |

**Promise arguments.** With $`N`$ the stable non-thenable types
([async](#async-functions-and-await)):

```math
\frac{\sigma\ \text{a trusted signature binding}\ T\qquad
      T\ \text{occurs in an argument of the standard}\ \mathsf{Promise}\ \text{or}\ \mathsf{PromiseLike}\ \text{in}\ \sigma}
     {T\le N\ \text{in}\ \sigma}\ \textsf{implied-promised}
```

The occurrence may be nested, `Promise<{ value: T }>` included. A written
bound $`B`$ becomes $`B\mathbin{\&}N`$ (`promisedBinders`, `promisedMethods`).
A trusted signature stating a promise of $`T`$ is truthful only where $`T`$
stays non-thenable, since a fresh resolution of a thenable payload adopts it.
The intrinsics keep the operation-specific contracts they state, and the
program's own signatures imply none of this form: their bodies are checked at
every admitted instantiation.

**`Awaited<T>`.** For the standard library's `Awaited`, recognized by its
declaration and not shadowed by a type parameter of that name:

```math
\frac{\sigma\ \text{a source function's signature binding}\ T\qquad
      \mathsf{Awaited}\langle T\rangle\ \text{occurs in}\ \sigma}
     {T\ \text{resolution-qualified, owning}\ O_T,\ R_T\qquad
      ⟦\mathsf{Awaited}\langle T\rangle⟧=R_T}\ \textsf{implied-resolution}
```

The occurrence may be written through a local type alias the signature names
(`resolutionAliases`). The parser refuses the other uses, each with its own
diagnostic: `Awaited` in a body ("cannot add a qualification to an ordinary
function body"), of anything but a type parameter ("requires the input of a
resolution-qualified parameter"), in a signature with more than one type
parameter ("has exactly one source parameter"), and in an ambient
declaration, which has no body to check ("requires a resolution-qualified
scope"). The fragment lists the two
owned names in the parameter's `resolution` field
([fragment](FRAGMENT-FORMAT.md)), and the request states the triple
$`(T,O_T,R_T)`$ as a resolution descriptor of the scheme
([request protocol](REQUEST-PROTOCOL.md)).

**`T extends Resolvable`.** The qualification `Awaited<T>` implies may be
declared: a function declaration's type parameter bounded by the verifier's
`Resolvable` is resolution-qualified, with no subtype bound:

```math
\frac{\sigma\ \text{a source function declaration's signature binding}\ T\qquad
      T\ \mathtt{extends}\ \mathsf{Resolvable}\ \text{in}\ \sigma}
     {T\ \text{resolution-qualified, owning}\ O_T,\ R_T\qquad T\ \text{unbounded}}\ \textsf{declared-resolution}
```

`Resolvable` is `type Resolvable = unknown` in
[`tools/resolvable.d.ts`](../tools/resolvable.d.ts), which the project of a lone
source lists (`verify-source.mts`), and the parser recognizes the bound by
that declaration, which TypeScript binds the name to, not shadowed by a type
parameter (`qualificationBound` in `fragment-parse.mts`). A program's own alias of that name is an
ordinary bound. `Awaited<T>` in a declared-qualified signature reads
$`R_T`$. The parser refuses the marker on another type parameter ("qualify
a type parameter of a function declaration's signature") and in a signature
with more than one ("has exactly one source parameter").

**`T extends Awaitable`.** A function declaration's type parameter bounded by
the verifier's `Awaitable` is observation-qualified, with no subtype bound:

```math
\frac{\sigma\ \text{a source function declaration's signature binding}\ T\qquad
      T\ \mathtt{extends}\ \mathsf{Awaitable}\ \text{in}\ \sigma}
     {T\ \text{observation-qualified, owning}\ O_T\qquad T\ \text{unbounded}}\ \textsf{declared-observation}
```

`Awaitable` is `type Awaitable = unknown` in the same file, recognized the
same way (`qualificationBound`). Only the marker declares it: a
qualification is implied by the signature alone, and `Awaited<T>` names a
result, so the qualification it implies is `Resolvable`. `Awaited<T>` of an
observation-qualified parameter is refused ("requires a resolvable
parameter"). A body that only awaits $`T`$ needs the observation alone, which
admits instances no result exists for, a native promise of an open record.

We write $`T:\mathsf{Resolvable}`$ for a resolution-qualified $`T`$,
$`T:\mathsf{Awaitable}`$ for an observation-qualified one, and
$`T.\mathsf{Observed}=O_T`$, $`T.\mathsf{Result}=R_T`$.
Neither qualification is a subtype bound: each leaves the values of $`T`$
unconstrained and restricts which assignments of its owned binders are
admitted, $`(T,O_T)`$ to the observations and $`(T,O_T,R_T)`$ to the
descriptors (`ResolutionDescriptors.descriptorDomain`):

```math
\mathsf{Obs}(T,O)\iff\mathsf{Observes}(T,O)\qquad
\mathsf{Desc}(T,O,R)\iff \mathsf{Obs}(T,O)\ \land\ R\le N\ \land\
  \mathsf{Resolves}(T,R)\ \land\ \mathsf{Resolves}(O,R)
```

so every resolvable input is awaitable: $`\mathsf{Desc}(T,O,R)\Rightarrow\mathsf{Obs}(T,O)`$
(`Descriptor` extends `Observation`).

$`\mathsf{Resolves}`$ and $`\mathsf{Observes}`$ are the least relations
closed under the following rules (`ResolutionCapabilities`), with $`P`$ the
native Promise constructor and $`A`$, $`B`$ value families. The stable family
$`N`$ and every native Promise application are contained in the
[source-value universe](SOURCE-MODEL.md#source-value-boundary) $`J`$, checked
from their graph clauses. The rules classify an
input as stable, a native promise or a union of classified inputs:

```math
\frac{A\le N}{\mathsf{Resolves}(A,A)}\ \textsf{stable}\qquad
\frac{\mathsf{Resolves}(A,R)}{\mathsf{Resolves}(P\,A,R)}\ \textsf{native}\qquad
\frac{\mathsf{Resolves}(A,R)\quad\mathsf{Resolves}(B,S)}
     {\mathsf{Resolves}(A\cup B,R\cup S)}\ \textsf{union}
```

```math
\frac{A\le N}{\mathsf{Observes}(A,A)}\ \textsf{stable}\qquad
\frac{A\le J}{\mathsf{Observes}(P\,A,A)}\ \textsf{native}\qquad
\frac{\mathsf{Observes}(A,O)\quad\mathsf{Observes}(B,Q)}
     {\mathsf{Observes}(A\cup B,O\cup Q)}\ \textsf{union}
```

A native promise's input is never stable: $`P\,A\not\le N`$ for every value
family $`A`$, which the verifier proves from the declaration graph: one value
of $`\mathsf{Promise}\langle A\rangle`$ lies outside every clause of $`N`$
(`NativePromiseSeparation.Shape.separate`). Both relations are therefore
exact on stable inputs:

```math
A\le N\ \land\ \mathsf{Resolves}(A,R)\ \Rightarrow\ R=A\qquad
A\le N\ \land\ \mathsf{Observes}(A,O)\ \Rightarrow\ O=A
```

proved by induction on the derivation (`ResolutionCapabilities.Resolves.exact`,
`ResolutionCapabilities.Observes.exact`): a stable leaf is its own result, a
native step contradicts separation, and both arms of a stable union are
stable. An observation of a stable input is that input
(`Observation.exactStable`), and a descriptor with a stable input has it as
its observation and result (`Descriptor.exactStable`): an input of type
`number` is observed and resolves at exactly `number`.

Every input, observation and result in these relations is contained in $`J`$,
proved by induction (`Resolves.source`, `Observes.source`). Hence a qualified
slot $`X`$ equals $`X\cap J`$. Lexical descriptor lookup and instantiation
preserve this equality (`QualifiedGraphs.sourceView_sound`); the associated
slots retain the relations imposed by their owning descriptor.

A written bound within $`N`$ makes the qualified parameter its own
observation and, where it owns one, its own result. The body is certified at
the admitted assignments within the declared bounds, so for a closed bound
$`B`$:

```math
\frac{T\ \text{qualified}\qquad T\le B\qquad B\le N}
     {O_T=T\qquad R_T=T\ \text{where}\ T:\mathsf{Resolvable}}\ \textsf{stable-bound}
```

since every admitted $`T`$ lies within $`N`$ and exactness applies
(`SourceResolution.stableAliases_sound`). The body check reads $`O_T`$ and
$`R_T`$ as the row a body reads $`T`$ at, the meet of $`T`$ and $`B`$, when it
compares two types (`ProgramCertificates.lexicalBodyCheck`). `Awaited<T>`
and $`T`$ are then interchangeable in
the body of `back<T extends number>(v: Awaited<T>): T`, while a bound admitting
a promise, or no bound, keeps them apart, and a call still checks the bound
(`generic-promise-bounded-result` and its negatives in
`pipeline/cases.mts`).

The body is certified at every admitted assignment
([generic closures](EXPRESSION-TYPING.md)), and every call supplies a certificate
classifying its type argument, from which $`O_T`$, and $`R_T`$ where $`T`$
owns it, follow ([claims](SOURCE-CLAIMS.md)). A union certificate's arms
classify the input's parts in any order (`SourceResolution.check`). A
`native` certificate classifies a native promise's payload as well, giving its
result; a `promise` certificate observes a native promise at a payload checked
to lie within $`J`$, and gives no result.

**Resolution operations in the body.** `await` and an async return are the
qualified intrinsics ([async](#async-functions-and-await)), instantiated at
an observation or a descriptor. In the body of a qualified $`T`$, the
certificate `binder` names $`T`$'s own observation or descriptor, for an input
equivalent to $`T`$, or, for a resolution-qualified $`T`$, to its
observation:

```math
\frac{T:\mathsf{Awaitable}}{\mathsf{Obs}(T,O_T)}\ \textsf{binder}
\qquad
\frac{T:\mathsf{Resolvable}}{\mathsf{Desc}(T,O_T,R_T)}\ \textsf{binder}
\qquad
\frac{T:\mathsf{Resolvable}}{\exists O.\ \mathsf{Desc}(O_T,O,R_T)}\ \textsf{forwarded}
```

The second holds since an observation resolves to the result,
$`\mathsf{Resolves}(O_T,R_T)`$, and every resolvable input has a descriptor
with its result (`ResolutionCapabilities.Resolves.describe`). Its
observation is a family no source type names, so the instance is admitted
only for an intrinsic whose type does not read $`X.\mathsf{Observed}`$:
`%AsyncReturn%`, not `%Await%` (`Scheme.moduleInstances`, "unnamed
observation"). Thus `return await v` returns `Promise<Awaited<T>>`, an
observation is neither $`T`$ nor `Awaited<T>`, and a second `await` of an
observation is refused (`generic-promise-resolution` and its negatives in
`pipeline/cases.mts`). An observation-qualified $`T`$ is awaited at $`O_T`$,
while neither $`T`$ nor $`O_T`$ is returned from an async function, which
resolves afresh (`generic-promise-awaitable` and its negatives).

## Explicit type arguments

A method call may state its instance, `o.m<A₁,…,Aₖ>(…)`. The arguments
instantiate the member's binders in order, its own leading; binders past them
(an `ArrayProto` member's element `T`, listed last) are fixed by the receiver
and actuals. Lean reads the member's scheme row $`S`$ from the receiver's
contract (a quantified member's scheme, or a view's), selects an instance map
$`\theta`$ whose images and bounds establish the read's claimed arrows $`M`$
(`selectInstancesUsing`), and requires
each explicit argument to mean what $`\theta`$ gives its binder. With
$`G\vdash S\le_{\mathrm{inst}(\theta)}M`$ for the checked instance rule
([POSITIVE-TYPES](POSITIVE-TYPES.md#instances-of-a-scheme-row)):

```math
\frac{o:O\quad \mathsf{field}_G(O,m)=S=[\forall\vec p.\Sigma]\quad
      G\vdash S\le_{\mathrm{inst}(\theta)}M\quad
      \forall i\le k.\;\theta(p_i)\simeq_G A_i}
     {o.m\langle A_1,\ldots,A_k\rangle(\vec a)\ \text{is called at its stated instance }M}.
```

A plain call or `new` of a generic module value, or a local quantified
closure, states its instance alike (`Scheme.explicitInstance`):

```math
\frac{f\ \text{generic over}\ p_1,\ldots,p_n\quad
      \text{the call's claimed instance}\ \sigma\quad
      k\le n\quad
      \forall i\le k.\;\sigma(p_i)\simeq_G⟦A_i⟧}
     {f\langle A_1,\ldots,A_k\rangle(\vec a)\ \text{is called at its stated instance}\ \sigma},
```

with $`\simeq_G`$ inclusion both ways by certified subtyping. Both rules only
refuse: acceptance rests on the call's typing, so safety does not depend on
them; they make a stated instance honoured. The instance's bounds are checked
as for any call. A declaration's defaults for method binders are not read.
An argument at a binder without type meaning is not read
([arguments without type meaning](#arguments-without-type-meaning)).

## Classes

A class declares its instance type in the declaration graph, and its value is
a statement of the initialization unit: method closures, the prototype object
`C.[[prototype]]` holding them (allocated once; not allocated when it holds
nothing of its own that `instanceof` tests), its static field initializers and
static blocks in member order, then the class value, construct-only code
holding its static fields; its static methods are bound first, before the
methods. Its own name inside its methods, static ones included, is
`C.[[self]]`
([`class-self`](SOURCE-ELABORATION.md#mutable-bindings-and-module-constants)).

A static field named by a property name is an own enumerable data property of
the class value. JavaScript creates the class value before its static
initializers run, `this` in them being that value, and defines each static
field on it in turn; the model allocates the class value after them, holding
every static field at once. Each initializer binds its value first, `static
C.f`, a binding no source spells, and the class value is allocated holding
them, each at its annotation, or, without one, at the type TypeScript gives
the field (as a term, `contextualTerm`), its initializer's value checked at
it. The two agree wherever no code that can reach the class value runs
during the initializers, which the rules below on static initializers
ensure. A static field names none of the class's binders (TypeScript refuses
one that does), so a generic class value's bag is the same at each instance,
and a read of one off the class value reads it at an instance, each binder at
its bound:

```math
\mathtt{class}\ C\ \{\ \ldots\ \mathtt{static}\ f_1 = e_1\ \ldots\ \mathtt{static}\ f_n = e_n\ \ldots\ \}
\;\equiv\;\ldots;\ \mathsf{const}\ \mathtt{static}\ C.f_1 = e_1;\ \ldots;\ \mathsf{const}\ \mathtt{static}\ C.f_n = e_n;\
\mathsf{const}\ C = \mathsf{make}(\kappa^{\mathsf{new}},\ \kappa_{\mathsf{code}}{=}\mathsf{null},\ \overline{f_i{=}\mathtt{static}\ C.f_i});\ \ldots
```

The class value's type is $`\mathsf{Ctors}(\mathsf{new}(\vec D)\Rightarrow C;\ \overline{f_i{:}T_i})`$
([classes](EXPRESSION-TYPING.md#judgments-and-constructor-views)). A read `C.f` of a static
field, where TypeScript binds it to the member (`staticReads`), is the class
value's field read, `C.[[self]]`'s in the class's methods, which run only
once the class value exists, and a call `C.f()` of one is a method call, the
class value its receiver; in a static
initializer of `C`, which runs before the model allocates the class value,
it is the binding $`\mathtt{static}\ C.f`$ of an earlier field, whose value
the field holds, as nothing can reach the class value to write it before.
A static initializer reads its class only so, calls a static method whose
body does not read the class, or constructs it:

```math
\frac{\text{constructing}\ C\ \text{(constructor, instance field initializers) runs no code and mentions no}\ C
      \qquad \text{no static initializer of}\ C\ \text{runs code but}\ \mathtt{new}\ C(\vec a)}
     {\mathtt{new}\ C(\vec a)\ \text{in a static initializer}\;\equiv\;\mathtt{new}\ C.\texttt{[[class]]}(\vec a)}
```

$`C.\texttt{[[class]]}`$ is the class's construct-only code, bound before the
static initializers (as for a class another extends), and the class value is
that code allocated again with the static fields. Construction then reads no
static field and runs no code that could reach the class value: JavaScript
defines the static fields one by one, so a construction reading one may find
it undefined (`invalid-class-static-constructs-early`, which returns
`undefined` for a `number` under Node). A static initializer mentioning `C`
or `this` otherwise, or calling a static method reading the class, would run
code reading the class value, which JavaScript's code reaches with later
static fields undefined and the model has not allocated, and a closure it
creates reading a static field may run after the field changes; both are
refused.

A class value's own properties are its own static fields; a static field its
base class declares the class value reaches through its prototype, the base
class value, which the model's class value does not hold. A copy, an object
pattern's rest and `Object.assign` take own enumerable properties only, so
they agree with the model; a read `C.f` of an inherited static field and
`typeof C` of a class inheriting a static member, whose type would drop it,
are refused, and `Object.assign` from a class value is refused as from any
source whose type bounds no key (it may own `__proto__`). A `for...in` over a
class value visits its base's static fields too, which `%ForIn%`'s strings
admit.

A static method is a binding of its own, `static C.m`, read
where TypeScript binds `C.m` to it, in the class's members too; one keyed by
a symbol (`static [Symbol.hasInstance]`) is also an own property of the class
value, at its annotated signature, which no copy takes, as no copy takes a
symbol key; a private
static field is a binding of its own, bound with the static fields, which
the class's methods cannot hold. A static block runs
where it stands among the static fields, as the closure of its statements
called at once, reading no `this`:

```math
\mathtt{static}\ \{\ \vec s\ \}\;\equiv\;\mathsf{const}\ \textit{b} = (()\Rightarrow\{\ \vec s\ \})()
```

with $`\textit{b}`$ a binding no source spells. An `async` method is a method
whose body reads as an async function's, its returns and `await`s the
[async intrinsics](#async-functions-and-await).

A constructor call may spread tuples of required positions, including readonly
and empty tuples. The callee is evaluated once before the actuals. Each spread
contributes its elements in order; before a later actual executes code, the
spread's elements are saved in a fresh internal spine. Constructor parameter
contracts check the expanded argument list. Optional and unbounded tuple
positions require a separate argument-count rule.

**Private names.** A private name `#x` is a key no code outside its class
spells: the declaration reader lists it as a symbol of its own, identified by
the member declaring it ($`\sigma_{C.\#x}`$), as it lists a `unique symbol`
constant, and TypeScript binds each `#x` of the class body to that member. A
private field is an own key of each instance, allocated with the others
(entries $`\sigma_{C.\#x}\mapsto e`$ of $`\varphi_0`$); a private method is held
by the prototype under its key, as a method under its name; a static one is
a static binding `static C.#x`. So `o.#x`, `o.#x = e` and `o.#m(ā)` are the
named read, write and method call at $`\sigma_{C.\#x}`$, and a copy
(`{...o}`) takes no private slot, in JavaScript as in the model. JavaScript
throws where `o` holds no slot of its own; the model reads `o.#x` along the
prototype chain as any key, where only an object inheriting from an instance
differs, and there JavaScript throws, which safety admits.

A concrete, top-level, non-ambient class method of the checked module with a
body, no rest parameter, no defaulted parameters, no method type parameters and
no guard discards actuals past its declared parameters, so its instance-type
entry states both its declared signature $`(\mathsf{self};\vec A\to B)`$ and
that signature extended by a rest of `unknown` elements
$`(\mathsf{self};\vec A,\ldots\top\to B)`$ (as `module-function` and
`constant-closure` do; generic classes' non-async methods carry the same
variadic row in their prototype scheme). A non-generic concrete class value's
construct type likewise states both $`\mathsf{new}(\vec D)\Rightarrow C`$ and
$`\mathsf{new}(\vec D,\ldots\top)\Rightarrow C`$. Ambient classes, imported
classes, interfaces and methods with rest parameters carry only their declared
signatures. Because a subclass's instance type meets its base's members, an
override narrowing an extra optional parameter (such as `m(a: number, b?:
string)` over `m(a: number)`) fails the base's variadic contract and is
refused (`invalid-class-method-fewer-params-subclass`).

The instance type states each member as what it is at run time: a field
`f: T`, `f!: T` or `readonly f: T` a required field or view, `f?: T` the
optional field `f?: T | undefined`, a parameter property `p: T` a field and
`p?: T` the optional field `p?: T | undefined`. An optional member is
TypeScript's `T | undefined` there, not the exact `f?: T` (absent or a `T`)
the pipeline reads elsewhere: a class field is defined on every instance, at
`undefined` where nothing assigns it. With $`\varphi_0`$ the entries, in member order, of
the prototype key ($`\texttt{[[proto]]} \mapsto C.\texttt{[[prototype]]}`$,
for a class with methods), the initialized fields ($`f\mapsto e_f`$) and the
parameter properties ($`p\mapsto p`$), $`U`$ the fields without an initializer
and $`T_f`$ each field's annotation, `constructor(x̄) { s̄ }` is
$`\mathsf{class}(\vec x).\,\mathcal{C}(\vec s,\varphi_0,\varnothing)`$ where

```math
\begin{aligned}
\mathcal{C}(\varepsilon,\varphi,A) &= \mathsf{alloc}(\varphi,\ \overline{f\mapsto\mathsf{undefined}}^{\,f\in U\setminus A})\\
\mathcal{C}(\texttt{this.}f\texttt{ = }e;\ \vec s,\varphi,A) &= \mathcal{C}(\vec s,\ \varphi,f\mapsto e,\ A\cup\{f\})
  && f\in U\setminus A\\
\mathcal{C}(\texttt{if (}c\texttt{) }\{\vec t\}\texttt{ else }\{\vec u\},\varphi,A) &=
  \beta(\varphi)\,;\ \mathsf{if}\ c\ \mathsf{then}\ \mathcal{C}(\vec t,\varphi',A)\ \mathsf{else}\ \mathcal{C}(\vec u,\varphi',A)
  && \text{last, assigns a field}\\
\mathcal{C}(s;\ \vec s,\varphi,A) &= \beta(\varphi)\,;\ s\,;\ \mathcal{C}(\vec s,\varphi',A)
  && \text{otherwise}
\end{aligned}
```

and `this` occurs in no $`e`$, $`c`$ or $`s`$. $`\beta(\varphi)`$ binds each entry
$`f\mapsto e`$ that is not a literal or already bound as `const this.f: T_f =
e`, in order, a name no source binding spells, and $`\varphi'`$ reads `this.f`
there, so every value is evaluated where JavaScript evaluates it. The
allocation is checked like any other: a field without an initializer holds
`undefined` until assigned, so `f!: T` holds exactly when the constructor
assigns `f` on every path, and `f?: string` left unassigned holds its
`undefined`. A
derived class's constructor is the [derived form](SOURCE-ELABORATION.md#derived-classes) over
this one; an override must be sound, since the derived class's declared type
is its own members and its base's.

The instance type $`D\langle T\rangle`$ of an admitted generic subclass
holds its own members met with those of the base application
$`B\langle T\rangle`$. See [generic base lowering](SOURCE-ELABORATION.md#generic-bases).

An instance method without its own type parameters quantifies the class binders
in its closure, retaining each class parameter's bound.
For example, `Cell<T>.put(value: T)` has the prototype contract
`put: <A>(this: Cell<A>, value: A) => void`. When all methods use these
contracts, the shared prototype's storage contract is closed; each receiver
uses a checked instance of its method's contract. Bounds remain on the
quantified signature, and a bounded binder's occurrences denote its
intersection with its bound. The method body is checked
under its own binders, including its receiver, parameters and result.

Methods with their own type parameters use unit-scoped class binders.
Exporting such a prototype to an unrelated unit can leave an unbound class
parameter and is refused; that export requires partial method instantiation.
A method scheme whose class bounds depend on its own quantified parameters
is refused by the generic-contract boundary.

## Library types

Write $`⟦\tau⟧`$ for the source term the declaration reader
gives type syntax $`\tau`$ (`typeTerm`), and $`\mathit{lib}(N)`$ when every
declaration TypeScript binds $`N`$ to is in a standard library file, one
the compiler's own library resolution gives the program
(`getSourceFileMetadata`’s `isDefaultLibrary`), whatever else is named like one:

```math
\frac{\mathit{lib}(\mathtt{Array})}
     {⟦\mathtt{Array}\langle T\rangle⟧=⟦T[\,]⟧}
\qquad
\frac{\mathit{lib}(\mathtt{ReadonlyArray})}
     {⟦\mathtt{ReadonlyArray}\langle T\rangle⟧=⟦\mathtt{readonly}\;T[\,]⟧}
\qquad
\frac{\mathit{lib}(\mathtt{Function})}{⟦\mathtt{Function}⟧=\mathsf{callable}}
```

with $`\mathsf{callable}`$ the union of `arrs [] []` and `ctors [] []`
([functions and classes](POSITIVE-TYPES.md#functions-and-classes)); `object`
is `refs [] [] []` with $`\mathsf{callable}`$, and `{}` adds every primitive but
`null` and `undefined`. A mapped type whose value does not name its key is
expanded where its key is known, with $`\mathsf{key}(\texttt{"}s\texttt{"})=s`$,
$`\mathsf{key}(n)=\mathsf{ToString}(n)`$ and $`m`$ its modifiers:

```math
\frac{P\notin\mathrm{fv}(V)\quad⟦K⟧=\lambda_1\mid\cdots\mid\lambda_n\ \text{literals}\quad(n\ge0)}
     {⟦\{[P\ \mathtt{in}\ K]^m\colon V\}⟧=\{\mathsf{key}(\lambda_1)^m\colon⟦V⟧;\ \ldots;\ \mathsf{key}(\lambda_n)^m\colon⟦V⟧\}}
\qquad
\frac{P\notin\mathrm{fv}(V)\quad\mathtt{string}\in⟦K⟧\subseteq\mathtt{string}\cup\mathtt{number}\cup\text{literals}\quad\mathtt{?}\notin m}
     {⟦\{[P\ \mathtt{in}\ K]^m\colon V\}⟧=\{[k\colon\mathtt{string}]^m\colon⟦V⟧\}}
```

`number` without `string` is a number index and `symbol` a symbol index
beside the remaining literals' fields; an optional one, a type parameter or
any other key is refused. A mapped type over `keyof X` copies each member's
modifiers from `X` where it writes none of its own; with $`m_k`$ the modifiers
of `X`'s member $`k`$ that TypeScript resolves, overridden by those the
mapped type writes:

```math
\frac{P\notin\mathrm{fv}(V)\quad ⟦\mathtt{keyof}\ X⟧=\lambda_1\mid\cdots\mid\lambda_n\ \text{literals}}
     {⟦\{[P\ \mathtt{in}\ \mathtt{keyof}\ X]^m\colon V\}⟧=\{\mathsf{key}(\lambda_1)^{m\,\triangleleft\,m_{\lambda_1}}\colon⟦V⟧;\ \ldots;\ \mathsf{key}(\lambda_n)^{m\,\triangleleft\,m_{\lambda_n}}\colon⟦V⟧\}}
```

where $`m\triangleleft m_k`$ takes each modifier $`m`$ writes and $`m_k`$'s
otherwise (`mapped-keyof-modifiers`, `invalid-mapped-keyof-readonly`). Over
`keyof` an indexed type, or a type TypeScript resolves to no record, it is
refused. The keys are the union TypeScript computes for $`K`$
([computed types](#computed-types)). A library alias whose equation is a
mapped type is that type at the reference's arguments:

```math
\frac{\mathit{lib}(L)\quad L\langle\vec X\rangle=\{[P\ \mathtt{in}\ K]^m\colon V\}}
     {⟦L\langle\vec A\rangle⟧=
      ⟦\{[P\ \mathtt{in}\ K[\vec A/\vec X]]^m\colon V[\vec A/\vec X]\}⟧}
```

so `Record<"a" | "b", V>` has both fields required and `Record<string, V>` is
the writable string index.

A mapped type whose value is $`X[P]`$, at a record $`X`$ the reader holds as
one (an object type with no call signature, prototype or method), is $`X`$'s
members at the modifiers the mapped type writes: `Readonly`, `Partial`,
`Required` and `Pick`. With $`⟦X⟧`$ the fields $`k_i^{m_i}\colon T_i`$ and the
indexes $`\iota_j^{r_j}\colon U_j`$, and $`m`$ the mapped type's modifiers:

```math
\frac{P\notin\mathrm{fv}(X)\quad⟦X⟧=\{k_1^{m_1}\colon T_1;\ \ldots;\ k_n^{m_n}\colon T_n;\ \iota_1^{r_1}\colon U_1;\ \ldots\}\quad(\mathtt{?}\notin m\ \text{or no index})}
     {⟦\{[P\ \mathtt{in}\ \mathtt{keyof}\ X]^m\colon X[P]\}⟧=\{k_1^{m\,\triangleleft\,m_1}\colon T_1;\ \ldots;\ \iota_1^{m\,\triangleleft\,r_1}\colon U_1;\ \ldots\}}\ \textsf{mapped-identity}
```

```math
\frac{K\ \text{a parameter bounded by}\ \mathtt{keyof}\ X\quad ⟦K⟧=\lambda_1\mid\cdots\mid\lambda_j\ \text{literals}\ (j\ge1)\quad \mathsf{key}(\lambda_l)=k_{i_l}}
     {⟦\{[P\ \mathtt{in}\ K]^m\colon X[P]\}⟧=\{k_{i_1}^{m\,\triangleleft\,m_{i_1}}\colon T_{i_1};\ \ldots;\ k_{i_j}^{m\,\triangleleft\,m_{i_j}}\colon T_{i_j}\}}\ \textsf{mapped-pick}
```

At no key, and over a record with no member, the type is `{}`, every
value but `null` and `undefined` (`mapped-pick-no-key`, `mapped-named-empty`,
`invalid-mapped-named-empty-object`). Where $`m`$ writes `-?`, an optional
field's type $`T`$ becomes $`\mathsf{req}(T)`$, which the project's
`exactOptionalPropertyTypes` decides, as TypeScript's checker reads it under
`strictNullChecks`. With the option $`\mathsf{req}(T)=T`$
(`mapped-required-exact-optional`, `invalid-mapped-required-exact-optional`).
Without it $`\mathsf{req}(T)`$ is $`T`$ with `undefined` taken away: each
`undefined` and `void` of its union dropped, `never` where none is left; a
reference to a record (an interface, an alias of a record literal) kept; a
reference to any other alias, one of a named type included, replaced by its
meaning with `undefined` taken away, followed through each alias to the
types it names, and kept where that meaning holds none
(`mapped-required-undefined`, `invalid-mapped-required-undefined`,
`invalid-mapped-required-alias-undefined`,
`mapped-required-alias-undefined`):

```math
\frac{T=T_1\mid\cdots\mid T_n\quad \text{no}\ T_i\ \text{a type parameter, an intersection or}\ \mathtt{unknown}\quad \{i_1,\ldots,i_k\}=\{i\mid T_i\notin\{\mathtt{undefined},\mathtt{void}\}\}}
     {\mathsf{req}(T)=\mathsf{req}(T_{i_1})\mid\cdots\mid\mathsf{req}(T_{i_k})}\ \textsf{required-strip}
```

with $`\mathsf{req}(A)=\mathsf{req}(E)`$ for an alias $`A`$ of equation
$`E`$ holding `undefined`, $`\mathsf{req}(R)=R`$ for any other part, and the
empty union `never`. A part that is a type parameter, an intersection or
`unknown` has no term for its instance without `undefined`, and the field is
refused (`mapped-required-binder-undefined-refused`); so is every field whose
type may hold `undefined` where the scope reading the mapped type states no
option (a mapped type written outside the standard library, whose
`Required` the reader reads at the project's option). The
cases are `mapped-identity`, `invalid-mapped-readonly-write`,
`invalid-mapped-pick-readonly`, `invalid-mapped-readonly-index-write`,
`invalid-mapped-partial-alias` and
`blocker-readonly-record`. In a library alias $`X`$ is its parameter at the
reference's arguments, so
`Readonly<Record<string, V>>` is the readonly string index. A union, an
array, or a type with call signatures as $`X`$ is refused, as is a written
key union in place of a bounded parameter, over which TypeScript copies no
modifiers (`mapped-literal-keys-value-refused`).

At a named type $`N`$, an interface or an alias applied at arguments
$`\vec A`$, both rules read $`N`$'s outer record shape
$`\mathsf{shape}(N)`$: its definition's equation at $`\vec A`$, an alias
followed to the type it names, with the members of every base:

```math
\frac{D\langle\vec X\rangle=E\ \text{an alias}\quad \mathsf{shape}(E[\vec A/\vec X])=R}
     {\mathsf{shape}(D\langle\vec A\rangle)=R}\ \textsf{shape-alias}
\qquad
\frac{D\langle\vec X\rangle=R_0\ \mathtt{extends}\ B_1,\ldots,B_n\quad \mathsf{shape}(B_i[\vec A/\vec X])=R_i\quad R=R_0[\vec A/\vec X]\oplus R_1\oplus\cdots\oplus R_n}
     {\mathsf{shape}(D\langle\vec A\rangle)=R}\ \textsf{shape-interface}
```

```math
\frac{N\ \text{named}\quad \mathsf{shape}(N)=R\quad ⟦\{[P\ \mathtt{in}\ \mathtt{keyof}\ R]^m\colon R[P]\}⟧=S}
     {⟦\{[P\ \mathtt{in}\ \mathtt{keyof}\ N]^m\colon N[P]\}⟧=S}\ \textsf{mapped-named}
\qquad
\frac{N\ \text{named}\quad \mathsf{shape}(N)=R\quad ⟦\{[P\ \mathtt{in}\ K]^m\colon R[P]\}⟧=S}
     {⟦\{[P\ \mathtt{in}\ K]^m\colon N[P]\}⟧=S}\ \textsf{mapped-named-pick}
```

$`D\langle\vec X\rangle=E`$ is the complete definition, the parts of a
merged interface together. $`\mathsf{shape}(R)=R`$ for a record written as
one; a class, a host type, a library interface read through its overlay, a
union, an array, a tuple, an intersection, and a record with call or
construct signatures, a prototype or a method (whose receiver is the
declaration, of which the mapped field is no member) have no shape.
$`R\oplus R'`$ is $`R`$'s members and indexes with those of $`R'`$ whose key
$`R`$ lacks; it is defined where every member and index both declare is the
same, type and modifiers. Each member keeps the modifiers it is declared
with, inherited ones included, and its type as declared: the shape is one
unfolding, so a field naming $`N`$ keeps that reference. A shape reaching
itself through its equations and bases has none, nor has one a mapped type
inside its own definition needs. The cases are `mapped-identity-named`,
`mapped-named-bases`, `mapped-named-generic`, `mapped-named-default`,
`mapped-named-pick`, `mapped-named-hook-value-import` and
`invalid-mapped-named-readonly-write`, and `-?` over a named type is read as
over a record written in place (`mapped-named-required-undefined`); the
refusals are `mapped-named-conflict-refused`,
`mapped-named-call-refused`, `mapped-named-call-refused-value-import`,
`mapped-named-method-refused`, `mapped-named-cycle-refused` and
`mapped-named-class-refused`. A homomorphic mapped type over $`X`$ whose value transforms $`X[P]`$ (by a
conditional type or an alias application) or holds a constant $`C`$
independent of $`P`$ expands over $`\mathsf{shape}(X)`$ in the same way,
applying the transform or constant to each field and index signature while
combining modifiers by $`m\triangleleft m_i`$:

```math
\frac{\mathsf{shape}(X)=\{k_1^{m_1}\colon T_1;\ \ldots;\ k_n^{m_n}\colon T_n;\ \iota_1^{r_1}\colon U_1;\ \ldots\}\quad(\mathtt{?}\notin m\ \text{or no index})}
     {⟦\{[P\ \mathtt{in}\ \mathtt{keyof}\ X]^m\colon V(X[P])\}⟧=\{k_1^{m\,\triangleleft\,m_1}\colon V(T_1);\ \ldots;\ \iota_1^{m\,\triangleleft\,r_1}\colon V(U_1);\ \ldots\}}\ \textsf{mapped-transform}
```

with $`V(T)=C`$ for a constant value (`mapped-transform-conditional`,
`callsite-instantiation-service`). The front end reads $`\mathsf{shape}`$
from the declaration document once it is complete (`named-record.mts`); a
mapped type the declaration graph reads before then is expanded when its
collection ends, and a document holding one unexpanded is refused.

An interface's `extends` clauses are the meet of
its own clauses with each base's, its own members first (`declarationRow`,
[conjunction](POSITIVE-TYPES.md#conjunction-and-normalization)); a source
intersection has the same meaning (`meetRow`).

An annotation's intersection of records is the one meet, with $`\varphi_i`$
the invariant and $`\psi_i`$ the readonly fields of $`R_i`$ (any other field is
refused):

```math
\frac{\forall i.\ ⟦R_i⟧=\mathsf{Ref}(\varphi_i;\psi_i)}
     {⟦R_1\mathbin{\&}\cdots\mathbin{\&}R_n⟧=
      \mathsf{Ref}(\varphi_1\cdots\varphi_n;\,\psi_1\cdots\psi_n)}\ \textsf{record-meet}
```

with each list sorted and deduplicated (`Fragment.cellConjunction`); it is
exact by `recT_append`.

**Signatures.** A type literal or an interface whose members are call
signatures only is the function type they state, and one of construct
signatures only the constructor type, several signatures being overloads of
the one value; call signatures beside writable fields or methods are the
callable carrying them
([callable-meet](#intersections-of-functions-and-records)), each method a
host-relative member, as a record's, read from the value and invoked on it
(`NumberConstructor`'s call beside `isFinite`).
With $`⟦\sigma_1⟧,\ldots,⟦\sigma_n⟧`$ the signatures' fixed ones $`L`$ and
variadic ones $`S`$, each receiver `top` unless a `this` parameter states it,
$`\varphi`$ writable fields and $`\mu`$ methods, at least one of the two:

```math
\frac{⟦\sigma_1⟧,\ldots,⟦\sigma_n⟧=L;S}
     {⟦\{\,\sigma_1;\ \ldots;\ \sigma_n\,\}⟧=\mathsf{arrs}(L;S)}\ \textsf{call-literal}
\qquad
\frac{⟦\sigma_1⟧,\ldots,⟦\sigma_n⟧=L;S}
     {⟦\{\,\sigma_1;\ \ldots;\ \sigma_n;\ \varphi;\ \mu\,\}⟧=\mathsf{callable}(\varphi;L;S;\mu)}
\qquad
\frac{⟦\mathtt{new}\,\sigma_1⟧,\ldots,⟦\mathtt{new}\,\sigma_n⟧=L;S}
     {⟦\{\,\mathtt{new}\,\sigma_1;\ \ldots;\ \mathtt{new}\,\sigma_n\,\}⟧=\mathsf{ctors}(L;S)}\ \textsf{construct-literal}
```

One construct signature beside required properties describes a class value
holding them as its static fields, a mutable one invariant and a readonly
one a view:

```math
\frac{⟦\mathtt{new}\,\sigma⟧=L;S\quad ⟦\tau_i⟧=T_i\quad ⟦\upsilon_j⟧=U_j}
     {⟦\{\,\mathtt{new}\,\sigma;\ \overline{k_i\colon\tau_i};\ \overline{\mathtt{readonly}\ k'_j\colon\upsilon_j}\,\}⟧=\mathsf{ctors}(L;S;\ \overline{k_i{:}T_i};\ \overline{k'_j{:}U_j})}\ \textsf{construct-fields}
```

Any other member beside construct signatures (a method, an index, a call
signature, an optional property, which a class value's required static fields
do not state) is refused ([model limits](SOURCE-FRAGMENT.md#model-limits)). A rest
parameter over a union of tuples of required positions is one signature per
tuple, all at the signature's result, which a value meets by meeting every
one; the library's `next(...[value]: [] | [TNext])` is `next()` and
`next(value: TNext)`:

```math
\frac{⟦R⟧=[\vec A_1]\mid\cdots\mid[\vec A_n]}
     {⟦(\vec P,\ \ldots r\colon R)\colon B⟧=(\vec P\,\vec A_1)\colon B;\ \ldots;\ (\vec P\,\vec A_n)\colon B}\ \textsf{rest-tuples}
```

A tuple member's name is a label with no runtime meaning: a named member
reads as its unnamed form, at its type and with its optionality and rest, so
`[start: number, end: number]` is `[number, number]`. A named form is
admitted and refused exactly as its unnamed one:

```math
⟦[\ldots,\ x\colon\tau,\ \ldots]⟧=⟦[\ldots,\ \tau,\ \ldots]⟧
\qquad
⟦[\ldots,\ x?\colon\tau,\ \ldots]⟧=⟦[\ldots,\ \tau?,\ \ldots]⟧
\qquad
⟦[\ldots,\ \ldots x\colon\tau]⟧=⟦[\ldots,\ \ldots\tau]⟧\ \ \textsf{named-member}
```

The standard library's `BuiltinIteratorReturn`, an alias TypeScript
declares `intrinsic`, is `undefined` in the interfaces of ECMA-262's
iterators, `ArrayIterator`, `MapIterator`, `SetIterator`, `StringIterator`
and `RegExpStringIterator`: they complete with
`CreateIterResultObject(undefined, true)`, as `strictBuiltinIteratorReturn`,
which `strict` sets, reads it (`builtin-iterator-return-value-import`,
`invalid-builtin-iterator-return-value-import`, run under Node). Anywhere
else, Intl's and the DOM's iterator interfaces among them, it is refused:
another specification states those iterators' done value. An imported
`Intl.SegmentIterator` is refused before it, as a qualified type reference,
so no case reaches this refusal.

### Stated library types

**Audited against:** TypeScript 7.0.2's standard library and `@types/node`
22.20.2 and 22.10.7 (`tools/package.json`,
`pipeline/library-project/package.json`); host behaviour from ECMA-262's
TypedArray objects, ECMA-402's Segmenter objects, Node 26.13.0's
`lib/buffer.js`, `lib/internal/buffer.js` and `lib/internal/fs/utils.js`,
and probes run under Node 25.2.1 (2026-10-27) and Node 26.13.0 (2026-11-05,
the typed arrays' constructors and methods, `Intl.Segmenter`, and the Node
runs of `tests/node-runs.mts`).

A type name some host values have, whose declarations the reader does not
read as those values are (`Buffer` names the conditional type
`ImplicitArrayBuffer` and the indexed access `ArrayBufferLike`), is read
through the reviewed overlay of library types (`library-types.mts`). An
entry $`\theta`$ names the type, reviews each of its declaration parts by
the part's origin ([library globals](#library-globals): the standard
library, or an installed package by its name) and heading, the part's text
before its body with white space collapsed, exactly as reviewed, and states
the type the host's values meet, a definition $`D_\theta`$ no declaration
file declares. The pin is of the headings alone: the statement is audited
against the host's code, which the bodies of the declarations do not
describe. With $`P_N`$ the type declarations TypeScript binds $`N`$ to and
$`\Theta`$ the overlay:

```math
\frac{\theta\in\Theta\quad \theta.\mathit{name}=N\quad P_N\neq\emptyset\quad
      \forall p\in P_N.\ (\mathsf{origin}(p),\ \mathsf{heading}(p))\in\theta.\mathit{parts}}
     {⟦N⟧=D_\theta}\ \textsf{library-type}
```

A member of the standard library's namespace `Intl` written qualified,
`Intl.N`, is read by the same rule, $`P_N`$ the declarations TypeScript
binds the qualified name to; a qualified name no entry states is refused.

The declarations are not read, and neither are the types they name. A name
with a part the entry reviews beside one whose origin or heading it does
not, a program's declaration merged into it among them, is refused; a name none of whose
parts the entry reviews is another type of that name, read as declared. The
name written with type arguments is refused (`Buffer<ArrayBuffer>`):
$`D_\theta`$ has no parameters. Where TypeScript types a value from its
context at the name (an unannotated closure parameter), it is $`D_\theta`$
at the arguments the entry states, or at any where it states none:

```math
\frac{\theta\in\Theta\quad \theta.\mathit{name}=N\quad
      \bigl(\theta.\mathit{arguments}\ \text{absent, or}\ ⟦\vec A⟧=\theta.\mathit{arguments}\ \text{or}\ \vec A=\varepsilon\bigr)}
     {⟦N\langle\vec A\rangle⟧_{\mathit{ctx}}=D_\theta}\ \textsf{library-type-context}
```

The entries of [library modules](#library-modules) and
[library globals](#nodes-buffer-and-textdecoder) returning or taking such
values name $`D_\theta`$ too. Each $`D_\theta`$ joins the document once,
where a statement or a name reads it.

A view of bytes $`V_S`$ of the format $`t`$, with $`n^?`$ for
$`\mathtt{number}\mid\mathtt{undefined}`$, is

```math
V_S=\mathsf{view}_t\,\{\mathtt{fill}\colon(\mathtt{number},\ n^?,\ n^?)\Rightarrow_\emptyset S;\ \mathtt{copyWithin}\colon(\mathtt{number},\ \mathtt{number},\ n^?)\Rightarrow_\emptyset S;\ \mathtt{set}\colon(\mathit{Uint8Array},\ n^?)\Rightarrow_\emptyset\mathtt{undefined};\ \mathtt{subarray}\colon(\mathtt{number},\ n^?)\Rightarrow_\emptyset S\}
```

The entries:

- `Uint8Array`, the standard library's parts and Node's part adding `at`,
  and `Uint16Array`, `Int32Array` and `Float64Array`, the standard
  library's parts: four types, the views of bytes $`V_\mathit{Uint8Array}`$,
  $`V_\mathit{Uint16Array}`$, $`V_\mathit{Int32Array}`$ and
  $`V_\mathit{Float64Array}`$, each $`\mathsf{view}_t`$ at its own format,
  `uint8`, `uint16`, `int32` and `float64`, so the model's type of a view
  states its element type; $`V`$ is their union. Its members each a
  method of `%TypedArray%.prototype`, called at numbers and views
  alone: ToNumber and ToIntegerOrInfinity of a number run no code, `set`
  of a view copies by SetTypedArrayFromTypedArray, which runs none, and
  `subarray`'s TypedArraySpeciesCreate reads the view's `constructor` and
  its `Symbol.species`, which the host assumption below makes the standard
  constructor and `%TypedArray%`'s getter, and constructs a fresh view over
  the same memory; two-argument calls `b.subarray(begin, end)` on a view of
  bytes lower mechanically to `%ByteSubarray%(b, begin, end)`, where when
  both bounds are safe integers with
  $`0 \le \mathit{begin} \le \mathit{end} \le \mathrm{view}(b)`$,
  neither clamps and the returned view has length $`\mathit{end} - \mathit{begin}`$
  (still sharing `b`'s `ArrayBuffer`, so no buffer disjointness is
  stated). `fill` and `copyWithin` return the receiver. Each
  writes the view's elements alone. `fill`, `copyWithin` and `subarray`
  clamp each index to the view's bounds, a negative one counted from the
  end (ToIntegerOrInfinity, then the clamp of a relative index), and throw
  no `RangeError`; `set` throws a `RangeError`, writing nothing, where its
  offset is negative or the source does not fit from it; no member states a
  guarantee of a throw. `fill`, `copyWithin` and `set` change the heap as an
  element write does (`%ByteSet%` below), `subarray` within the empty
  footprint, each returning a view of its own type and `set` taking any
  view. Every member holds of each of the four alike; the members
  calling a callback or a species constructor's code (`map`, `filter`,
  `slice`, `every` with a `thisArg`, …) are not stated, so a read of one
  finds no member.
- `Buffer`: $`V_\mathit{Buffer}`$, at the format `uint8`, with
  $`\mathtt{toString}\colon(\texttt{"utf8"})\Rightarrow_\emptyset\mathtt{string}`$
  besides, each a method, within the empty footprint. `toString("utf8")`
  reads the view's length from its internal slot and decodes through the
  binding's `utf8Slice`; `subarray` reads the length from the slot,
  `this.buffer` and `this.byteOffset`, clamps its integers
  and constructs a `FastBuffer` over the same memory; `fill` of a number
  validates its offsets as integers within the view, throwing otherwise,
  and calls the realm's `%TypedArray%.prototype.fill` captured at startup,
  returning the receiver; `copyWithin` and `set` are
  `%TypedArray%.prototype`'s. A `Buffer` is a `Uint8Array`.
- `BigIntStats`: `{ dev, mode, nlink, uid, gid, rdev, blksize, ino, size,
  blocks, atimeMs, mtimeMs, ctimeMs, birthtimeMs, atimeNs, mtimeNs, ctimeNs,
  birthtimeNs: bigint; isFile, isDirectory, isBlockDevice,
  isCharacterDevice, isSymbolicLink, isFIFO, isSocket(): unknown }`, the
  bigints writable, assigned by `StatsBase` and `BigIntStats`; each test
  calls `this._checkModeProperty`, as a `Stats`'s does
  ([library modules](#library-modules)), so it states no effect.
- `Dirent`, at `Dirent<string>`: `{ name, parentPath: string; isFile, …,
  isSocket(): unknown }`, the strings writable, as `readdirSync` with
  `withFileTypes` returns its entries ([library modules](#library-modules)).
- `URL`, Node's global interface extending the class of `node:url`:
  $`\mathsf{host}_u\,\{\}`$, with $`u`$ the marker `"node:url"`, as
  [Node's `URL`](#nodes-url) states it.
- `Intl.Segmenter`, `Intl.Segments` and `Intl.SegmentData`, the standard
  library's interfaces, as [`Intl.Segmenter`](#intlsegmenter) states them.
- The DOM's `CanvasRenderingContext2D` and
  `OffscreenCanvasRenderingContext2D`, one type, `TextMetrics`,
  `OffscreenCanvas` and `HTMLCanvasElement`, one type, and `Element` and
  `HTMLElement`, one type, as
  [the DOM's canvas, document and navigator](#the-doms-canvas-document-and-navigator)
  states them.

$`\mathsf{view}_t\,\{\ldots\}`$ is the type `Clause.view` of the typed
arrays of the format $`t`$ with the listed methods
([the calculus](SEMANTICS.md#operational-language)): the values whose
descriptor makes them typed arrays of that format, naming their view spine
and their fixed length. The declaration's `view` field, which only these
overlay entries state, is the representation boundary: no field or
signature shape makes a value a typed array, and no program object meets a
view's type (`invalid-node-bytes-program-object`, run under Node: `decode`
of such an object throws). The boundary is trusted: the overlay's
identification of host values with typed arrays and each one's format,
`Buffer`'s representation as a `Uint8Array` view, values received from
external code, and the contracts of the constructors, `subarray` and the
other native methods are stated, not checked. The decoder refuses a
declaration giving a source record a `view` (the control "forged
declarations: a typed array's view"), which shows that a record cannot be
read as a typed array; it does not establish that a library declaration
is the overlay's. The steps that copy an object's own properties
or expose their values refuse a typed array (`hostOwned`).
`Object.keys` and `Object.hasOwn` answer a view's element keys, which the
model does not hold: strings and Booleans, at no type that tells them. A
view of bytes
is an integer-indexed exotic object (ECMA-262, "TypedArray Objects"): its
[[Get]] at a canonical numeric key is the element at a valid index, a
number of the view's element type (an integer in its range, or for a
`Float64Array` any double, `NaN` included), and `undefined` at any other, never reading the
prototype chain, and its `length` is `%TypedArray%.prototype`'s getter.
A typed array's elements are the cells its view spine lists, the view spine
its descriptor names: the value $`\mathsf{viewSpine}(t,\langle c_0,\ldots,c_{N-1}\rangle)`$,
one element cell per index below its fixed length $`N`$, each holding the
element, which no step of the program reads or copies and only the
intrinsics' and the view methods' contracts state (`HeapKnowledge.elementsOf`). An element read at a number and a read of
`length` of a value TypeScript types as views of bytes only are calls of
the intrinsics stating them, and so is an element write at a number,

```math
⟦b[k]⟧=\%\mathrm{ByteAt}\%(⟦b⟧,⟦k⟧)\qquad ⟦b.\mathtt{length}⟧=\%\mathrm{ByteLength}\%(⟦b⟧)\qquad ⟦b[k]=v⟧=\%\mathrm{ByteSet}\%(⟦b⟧,⟦k⟧,⟦v⟧)\ \ \textsf{byte-reads}
```

```math
\%\mathrm{ByteAt}\%\colon(\mathit{Uint8Array},\ \mathtt{number})\Rightarrow_\emptyset^{\mathsf{ensures}\ 0=\mathtt{undefined}\lor(\mathrm{int}(3)\land 0\le 3<\mathrm{view}(2))}\mathtt{number}\mid\mathtt{undefined}
\qquad
\%\mathrm{ByteLength}\%\colon(\mathit{Uint8Array})\Rightarrow_\emptyset\mathtt{number}
\qquad
\%\mathrm{ByteSet}\%\colon(\mathit{Uint8Array},\ \mathtt{number},\ \mathtt{number})\Rightarrow_{\{\mathsf{value}:\mathsf{keep},\ \mathsf{spine}:\mathsf{grow}\},\ \mathsf{elementWrite}}\mathtt{number}
```

each checked at its argument as any call is, so a read the parser writes
of another value is refused, and one it leaves a member read finds no
member (`invalid-node-bytes-past-end`, run under Node: `undefined` past the
end). A write converts its value by ToNumber, which runs no code on a
number, the only value `%ByteSet%` takes, and sets the element at a valid
index to it converted to the view's element type, modulo 256 for a
`Uint8Array` (`node-bytes-write`, run under Node: 300 reads back as 44),
setting none at any other key; it answers the number, the value the
assignment is. The views over one buffer share its bytes (`subarray`), so a
write changes the elements of every view over the written bytes: in the
model it replaces the written entries of those views' element spines by
fresh locations holding what each view then reads there. It changes spines
alone and keeps their lengths: its frame is
$`\{\mathsf{views}:\mathsf{grow}\}`$, every value and array spine kept
(`viewWriteFrame`, the frame its transition postcondition states), with
`elementWrite` (`Effect.viewPost`, `Kinds.ViewWriteOf`): every location
whose role at the call's entry is not a view's element spine keeps its
contents, and each view's element spine keeps its length, every cell it
newly lists fresh, which on well-formed states is the action of the effect
$`\{\mathsf{all\text{-}views}:\mathsf{grow}\}`$ (proved:
`Kinds.ViewWrite.frame_iff`). So no object or number changes and every spine keeps its
length (`ElementWrite.Holds`, what the relation gives of the two heaps), and
a fact of values,
paths, lengths and typed-array lengths survives the write, and a quantified
fact over any array's elements does not (`invalid-typed-array-element-read-after-write`,
run under Node: a write through a `subarray` view changes the quantified view).
`fill` and `copyWithin` at numbers and `set` from a typed array at a
number change the heap alike on a normal return and state nothing of a
throw; `subarray` allocates its view.

**The three steps' rules.** The host is assumed to meet the rules of the
note *Tolerant frames* for a typed array $`b`$ of format $`t`$, an index
$`i`$ and a value $`v`$; the index is valid for $`b`$ where it is
an integer with $`0\le i<\mathrm{view}(b)`$, $`-0`$ the index $`0`$
(every typed array's length is below $`2^{53}`$, so a valid index is a safe
integer). $`Q_{\ne i}`$ states that every other index of $`b`$ reads what
it read (`CallEffects.WriteAt`), and the effect
$`\{\mathsf{views}:\mathsf{grow}\}`$ is proved equal, on well-formed
states, to the view write's frame (`Kinds.ViewWrite.frame_iff`):

<!-- generated: view-rules -->
<!-- Verification.ArithmeticRules.viewLength, assumed of %ByteLength% -->

```math
\frac{}
     {K\vdash r\leftarrow b.\mathtt{length}\dashv \mathrm{int}(r),\ r=\mathrm{view}(b)}
     \ \textsf{View-Length}\quad b:\mathit{TypedArray}\quad :\emptyset
```

<!-- Verification.ArithmeticRules.viewRead, assumed of %ByteAt% -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{view}(b)}
     {K\vdash r\leftarrow b[i]\dashv b[i]\doteq r}
     \ \textsf{View-Read}\quad b:\mathit{TypedArray},\ i:\mathit{SafeInt}\quad :\emptyset
```

<!-- Verification.ArithmeticRules.viewWrite, assumed of %ByteSet%, ViewWrite, WriteAt -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{view}(b)}
     {K\vdash b[i]\leftarrow v\dashv b[i]\doteq\mathrm{conv}_t(v),\ Q_{\ne i}}
     \ \textsf{View-Write}\quad b:\mathit{TypedArray},\ i:\mathit{SafeInt},\ v:\mathit{Num}\quad :\{\mathsf{views}:\mathsf{grow}\}
```

<!-- Verification.ArithmeticRules.viewWriteAny, assumed of %ByteSet%, ViewWrite -->

```math
\frac{}
     {K\vdash b[i]\leftarrow v}
     \ \textsf{View-Write-Any}\quad b:\mathit{TypedArray},\ i,v:\mathit{Num}\quad :\{\mathsf{views}:\mathsf{grow}\}
```
<!-- end generated: view-rules -->

At a number that is no valid index, `b[i]` is `undefined` and `b[i] = v`
changes no location; the assignment is $`v`$ in either case
(`Effect.viewPost`).

None of the three throws. $`\mathrm{conv}_t`$ is total (`ViewFormat.conv`):
`Uint8`, `Uint16` and `Int32` send a number that is not finite to $`0`$ and
any other to its integer part modulo $`2^8`$, $`2^{16}`$ and $`2^{32}`$, the
last read in $`[-2^{31},2^{31})`$ (ECMA-262's ToUint8, ToUint16, ToInt32,
through the calculus's exact `toInt32`); `Float64` stores the number itself.
A `Float64` element written a NaN reads a NaN, whose bits the host chooses
(ECMA-262, NumericToRawBytes): the written index reads a number equal to
$`\mathrm{conv}_t(v)`$, or a NaN where that is one (`SameNumber`). Its result is a number the format stores (proved:
`ViewFormat.conv_stored`), and on a safe integer of the format's range it
keeps the integer, $`+0`$ of $`-0`$ in an integer format (proved:
`ViewFormat.conv_safeInt`). So `Uint8Array` reads back 44 after a write of
300, 255 after $`-1`$ and 0 after NaN, and a write at index 5 of a view of
length 1 leaves its element (`node-bytes-write`, run under Node).

The intrinsics state these rules as signatures: `%ByteAt%`'s two above
(its unbounded overload carries three guarded postconditions,
$`r=\mathtt{undefined}\lor\mathrm{int}(k)`$, $`r=\mathtt{undefined}\lor 0\le k`$,
and $`r=\mathtt{undefined}\lor k<\mathrm{view}(b)`$, by ECMA-262
`TypedArray.[[Get]]` / `TypedArrayGetElement`, which returns `undefined` for
every number outside $`0\le k<\mathrm{view}(b)`$ without consulting prototypes;
`typed-array-read-defined`, negative `invalid-array-read-defined` run under
Node), `%ByteLength%`'s result the safe integer
$`\mathrm{view}(b)`$, and `%ByteSet%`'s first, which holds of every element
assignment and states View-Write at the typed array's own format and the
value as the result (`elementWrite` `assign`, `CallEffects.ViewAssign`),
then one for each element type, a write at a safe
integer $`0\le k<\mathrm{view}(b)`$ of a safe integer $`v`$ within the
element type's range, from $`0`$ to $`255`$ of a `Uint8Array`, to
$`65535`$ of a `Uint16Array`, from $`-2^{31}`$ to $`2^{31}-1`$ of an
`Int32Array`, any of a `Float64Array`:

```math
\%\mathrm{ByteSet}\%\colon(V_\mathit{Int32Array},\ \mathtt{number},\ \mathtt{number})\Rightarrow_{\{\mathsf{value}:\mathsf{keep},\ \mathsf{spine}:\mathsf{grow}\},\ \mathsf{elementWrite}\ \mathsf{exact}_\mathit{Int32}}^{\ \mathrm{int}(2),\ 0\le 2\le\mathrm{view}(1)-1,\ \mathrm{int}(3),\ -2^{31}\le 3\le 2^{31}-1}\mathtt{number}
```

and alike of the others, $`\mathsf{exact}_t`$ naming the element type $`t`$
(`CallEffects.ElementKind`). The exact effect states View-Write
(`CallEffects.ExactWrite`) of the actuals, for every number and index; its
precondition is the range the pass uses it at, and the effect decoder
refuses an exact effect whose precondition omits it
(`ElementKind.preFacts`). `fill`, `copyWithin` and `set` state the frame
alone (`elementWrite` `spines`). A call meeting it writes a valid index and a value
$`t`$ takes (`ElementKind.exactPre_of_requires`), where the conversion is
`ElementKind.convert` (`ElementKind.convert_conv`): the index's cell holds
$`\mathrm{conv}_t(v)`$ and every other index's cell what it held
(`ExactWrite.taken`). Other views over the bytes may change, as above.
$`\mathrm{conv}_t(v)`$ and $`v`$ denote the same integer there
(`ElementKind.intValue_convert`), which is what every index fact reads; the
two differ only at $`-0`$ of an integer type
(`ElementKind.convert_negZero`), which no index fact distinguishes
(`typed-array-element-write-negative-zero`).
Outside the range the conversion changes the integer: an `Int32Array` write
of $`2^{31}`$ stores $`-2^{31}`$ (`invalid-typed-array-element-write-int32-wrap`,
run under Node), a `Uint8Array` write of 260 stores 4
(`invalid-typed-array-element-write-uint8-truncation`, run under Node), one of
300 stores 44 (`invalid-typed-array-element-write-uint8-wrap-read`, run under
Node) and one of $`-1`$ stores 255 (`invalid-typed-array-element-write-uint8-negative`,
run under Node), and the first signature, which states no element, is the
call's. Audited against
ECMA-262's TypedArraySetElement, IsValidIntegerIndex and the numeric
conversions, and a probe under Node 26.13.0 (2026-11-08). A read after a write is still `%ByteAt%`'s, a number or
`undefined`, where TypeScript narrows the element by the write
(`invalid-typed-array-write-past-end`, run under Node: `undefined` past the
end). A compound assignment or an update of an element is refused.

**Reads below the typed-array length.** Every view, the program's or external
code's, views a fixed-size `ArrayBuffer` that is never detached (a host
assumption, [trust surface](DESIGN.md#trust-surface)), so its typed-array
length never changes: it is the length its descriptor holds, part of the
value, the linear term $`\mathrm{view}(b)`$
([linear facts](ARITHMETIC.md#linear-facts)). `%ByteLength%`'s
postcondition states its result that length, and `%ByteAt%` has a second signature, a read at a safe
integer below it, whose result is the element, a number, and the element
the view's view spine lists at that index (`IndexFact.element`):

```math
\%\mathrm{ByteLength}\%\colon(\mathit{Uint8Array})\Rightarrow_\emptyset^{\ \mathsf{ensures}\ \mathrm{int}(0),\ 0=\mathrm{view}(2)}\mathtt{number}
\qquad
\%\mathrm{ByteAt}\%\colon(\mathit{Uint8Array},\ \mathtt{number})\Rightarrow_\emptyset^{\ \mathrm{int}(2),\ 0\le 2,\ 2\le\mathrm{view}(1)-1;\ \mathsf{ensures}\ \mathrm{element}(0,2,3)}\mathtt{number}
```

at the positions of a [postcondition](ARITHMETIC.md#postconditions)
and of a precondition: the view is `%ByteLength%`'s first actual, position
`2` of its return, and `%ByteAt%`'s position `1`. A safe integer $`k`$ with
$`0\le k<\mathrm{view}(b)`$ is a valid integer index (IsValidIntegerIndex:
integral, not `-0`, below the length; the key `-0` is `0` after
ToPropertyKey's canonical numeric string), so the read is the element there,
of the view's element type, a number (a `Float64Array`'s any double, `NaN`
included), and the element the view's element spine holds there, which the
model's write keeps current. A view of an integer format has a third signature,
the bounded read stating its result a safe integer within the format's
range, from $`0`$ to $`255`$ of a `Uint8Array`, to $`65535`$ of a
`Uint16Array`, from $`-2^{31}`$ to $`2^{31}-1`$ of an `Int32Array`
(`viewKinds`):

```math
\%\mathrm{ByteAt}\%\colon(\mathit{Uint8Array},\ \mathtt{number})\Rightarrow_\emptyset^{\ \mathrm{int}(2),\ 0\le 2,\ 2\le\mathrm{view}(1)-1;\ \mathsf{ensures}\ \mathrm{int}(0),\ 0\le 0\le 255,\ \mathrm{element}(0,2,3)}\mathtt{number}
```

It is assumed of the host as the second is, and agrees with the model: a
cell of a view spine of an integer format holds a number of that format
(`HeapOk.view_cell_stored`, `ViewFormat.Stored`). The signatures are
listed with the read at any number first, so a read the facts do not bound
still selects it (`typed-array-views`); a bounded read of a view of one
integer format selects its format's (`safe-int-view-element`; negative,
run under Node, `invalid-safe-int-view-float64`). The getter reads the view's slots and the read
runs no code; neither writes. The key is never copied (`copiedKey`) and no source property
names it (`RequestJson.reservedKey`);
the term is defined only of a host object, which no allocation of the
program makes, so no program value states a view's length. The view's type
states the key a readonly `number` member and a stable key
([stable keys](HOST-FAMILIES.md#stable-keys)), the overlay's statement of
the same host assumption: its location holds one value for the view's life.
So every step preserves a fact naming the length, a write of a number field
among them ([frame conditions](FOOTPRINTS.md#frame-conditions),
`typed-array-length-across-field-write`). A read at the length is `undefined` (`invalid-typed-array-read-at-length`,
run under Node), and so is a read of one view below another's length
(`invalid-typed-array-read-other-length`, run under Node); both are refused.
The case is `typed-array-reads-below-length`.

A spread copies a view's elements and not `length`, so its copy states no
member (`invalid-node-bytes-spread`), and a view meets no record naming
`length`, whose spread would copy it (`invalid-node-bytes-length-record`,
run under Node: the copy's `length` is `undefined`); `"length" in` a view
is refused (`invalid-node-bytes-in`, run under Node: `true`).
`JSON.stringify` of a `Buffer` calls `Buffer.prototype.toJSON`; a `Buffer`
is no `JsonValue` (`invalid-node-bytes-json`, run under Node). That a view
is a host object, that the intrinsics' reads are the host's, and that a
member read finds the host's code and runs no other, rest on a host
assumption ([trust surface](DESIGN.md#trust-surface)): every `Uint8Array`
and `Buffer`, the program's or external code's, is created by the host,
keeps its standard prototype chain (`Buffer.prototype` →
`Uint8Array.prototype` → `%TypedArray%.prototype` → `Object.prototype` for
a `Buffer`) and owns its elements alone, and a lookup along that chain of
`length`, `buffer` and `byteOffset` finds `%TypedArray%.prototype`'s
getters, and, for a `Buffer`, one of `toString`, `subarray`, `slice` and
`utf8Slice` finds `Buffer.prototype`'s data properties, each the host's own, no object before
it on the chain holding the key, throughout execution, as `Buffer`'s
`allocUnsafe`, `allocUnsafeSlow` and `concat`, which `readFileSync` calls,
are the host's own. A property shadowing a getter on an intervening
prototype answers what it holds (`invalid-node-bytes-length-shadowed`, run
under Node: a string).
A replaced method answers what it returns
(`invalid-node-bytes-method-replaced`, run under Node: a number), and a
getter in a method's place runs where the member is read
(`invalid-node-bytes-method-getter`, run under Node: it pops the array). A
program reaches none of them: `Buffer.prototype`, `Object.defineProperty`
and `Object.getPrototypeOf` but its comparison with `Object.prototype`
are refused. A class extending `Uint8Array`, `Uint16Array`, `Int32Array`
or `Float64Array` is refused: `subarray` would construct its result with
the subclass and run its code (`invalid-typed-array-subclass`,
`invalid-typed-array-float64-subclass`, run under Node: the subclass's
constructor replaces a string the caller narrowed).

The cases are `typed-array-views`, `typed-array-float64`,
`blocker-pretext-uint16array-type`, `blocker-pretext-int32array-type`,
`blocker-pretext-float64array-type`, `node-bytes-write`, `node-bytes-buffer`,
`node-bytes-text-decoder`, `node-fs-stat-bigint`, `node-readdir-dirents`,
`blocker-node-buffer-contract`, `blocker-node-hash-contract` and
`invalid-node-stat-bigint` (run under Node: a `BigIntStats`'s `size` is a
bigint).

### Intersections of functions and records

A record type's clause is a plain object, which no function is, so the
model's meet of a function type and a record is empty. TypeScript's record
type also holds functions with those properties, and its intersection with a
function type is exactly those functions: the callable with the record's
fields (`sourceMeetLists`), as an interface with a call signature and fields
is. With $`\varphi`$ invariant fields and no view, optional field, method or
bound:

```math
\frac{⟦F⟧\ni\mathsf{arrs}(L;S)\quad ⟦R⟧\ni\mathsf{Ref}(\varphi)}
     {⟦F\mathbin{\&}R⟧\ni\mathsf{callable}(\varphi;L;S)}\ \textsf{callable-meet}
\qquad
\frac{⟦F⟧\ni\mathsf{callable}(\psi;L;S)\quad ⟦R⟧\ni\mathsf{Ref}(\varphi)}
     {⟦F\mathbin{\&}R⟧\ni\mathsf{callable}(\varphi\psi;L;S)}
```

An interface's `extends` clauses meet so too. An alias that expands to an
intersection contributes every part of that intersection, with its type
arguments substituted, through the same meet as separate bases.
A record with a readonly or
optional field, a method or an index met with a function type has no clause:
that pair is dropped, as the model's meet drops it (so `{}`'s function arm
meets such a record as nothing, and its record arm as the record), and an
intersection it leaves with nothing is refused for it. An array owns its spine, so a function is
never one, and their meet is empty. An interface stating no member of its own
is its bases' meet (`interface Callback extends Function {}` is `Function`).
An intersection whose meet is empty (`string & { a: number }`, a function and
an array, `number[] & { map: number }`) has no value, though TypeScript keeps
such a type (a branded primitive). As an arm of a union it adds nothing:
emptiness is decided for the union as written, its arms read together
(`unionOfArms`, for annotations and computed types alike), so
`number | (number & { brand: symbol })` is `number`. A type with no value as a whole
is refused rather than verified vacuously:

```math
⟦A_1\mid\cdots\mid A_k⟧=\bigcup_i ⟦A_i⟧,\qquad
\text{refused when}\ \bigcup_i ⟦A_i⟧=\varnothing.
```

## Computed types

A generic class or interface with a computed member over its own parameters
is read at a written application with closed arguments. Omitted arguments
are completed from the declaration's defaults. Each instance has the whole
admitted member shape and heritage, with the parameters substituted;
recursive references at those arguments name that instance. A host instance
uses its [reviewed view](COMPILER-API.md), including every listed member.
Written applications retain their [bound obligations](#written-applications).
An open argument, an unavailable written application, an unrepresentable
computed result or more than 256 instance equations in one graph is refused.
The declaration's parameter list supplies arity and defaults; its instance
equations supply the member contracts.


`typeof x`, `keyof T`, `T[K]`, template literal types, conditional types and
intersections of primitives and literals mean the type TypeScript's checker computes
(`computed-types.mts`). With $`\mathit{ts}(\tau)`$ the checker's type of the
node $`\tau`$ and $`\mathsf{lits}(t)`$ for $`t`$ as a union of literals,
primitive families and unique symbols when it is exactly one. A unique symbol
is the type of the one constant or readonly property declaring it, and it is
the singleton of the symbol that declaration names as a
[symbol key](#library-globals), $`\mathrm{sym}(k)`$: the type of
`Symbol.iterator` is $`\mathsf{symbolLit}`$ of the symbol the key
`[Symbol.iterator]` names, so `keyof [number]` holds `Symbol.iterator` and
`Symbol.unscopables` beside `number`, `"0"`, `"length"` and the method
names, and `keyof Promise<number>` holds `Symbol.toStringTag` beside
`"then"`, `"catch"` and `"finally"`:

```math
\frac{\mathit{ts}(\tau)\ \text{the unique symbol declared by}\ k}
     {⟦\tau⟧=\mathsf{symbolLit}(\mathrm{sym}(k))}\ \textsf{unique-symbol}
```


```math
\frac{\mathsf{lits}(\mathit{ts}(\tau))=U}{⟦\tau⟧=U}\ \textsf{computed}
\qquad
\frac{x\ \text{declares}\ x\colon\sigma\quad\mathit{ts}(\sigma)=\mathit{ts}(\mathtt{typeof}\ x)}
     {⟦\mathtt{typeof}\ x⟧=⟦\sigma⟧_{x}}
\qquad
\frac{x\ \text{a function or class value, not generic, no static method or private static}}
     {⟦\mathtt{typeof}\ x⟧=\mathsf{type}(x)}
```

where $`⟦\sigma⟧_x`$ reads $`\sigma`$ where $`x`$ is declared and
$`\mathsf{type}(x)`$ is what an import of $`x`$ reads, for a class with static
fields its construct signature and its static fields
([classes](#classes)). An indexed access projects
$`⟦T⟧`$ at each key of $`\mathsf{lits}(\mathit{ts}(K))`$: a
record's field (with `| undefined` where optional), an array's element at
`number`, a tuple's position, a union's parts, an intersection's operands'
members met, an alias through its equation (a generic one's at the
reference's arguments; an imported one's, read where it is declared), a named type's member through its annotation under
the same identity premise. An alias's record is read as the alias's own
equation, as the declaration graph reads it, each member at the reading the
declaration gives it. An optional method of a record or interface $`D`$ is
an optional field whose function takes $`D`$ as its receiver, so its
projection is that function, received by $`D`$, or `undefined`:

```math
\frac{D=\{\ldots;\ m?(\vec x:\vec\tau):\rho\ \ldots\}\ \text{the one declaration of}\ m,\ \text{in}\ D\quad
      D, m\ \text{without type parameters}\quad
      m\ \text{without a}\ \mathit{this}\ \text{parameter or a polymorphic}\ \mathit{this}\quad
      \text{no part of}\ D\ \text{in the standard library}}
     {⟦D[\texttt{"}m\texttt{"}]⟧=(\mathit{this}{:}\,D,\ ⟦\vec\tau⟧)\Rightarrow⟦\rho⟧\ \mid\ \mathtt{undefined}}\ \textsf{indexed-optional-method}
```

with $`D`$ an alias's record or an interface. A call of the projected
function must give it a $`D`$ as receiver
(`computed-index-optional-method`, `invalid-computed-index-optional-method`,
and `blocker-indexed-optional-method`, which calls it with none). A method
$`D`$ inherits takes the interface declaring it as its receiver, which the
reference does not name, and is refused
(`computed-index-inherited-method-refused`); so is a method of a standard
library interface or of an augmentation of one, whose contract the
library's overlay gives (`invalid-augmented-optional-method`), and a
required method, whose member is relative to the object it is read from
(`invalid-computed-index-generic-method`).

A **computed alias** is a generic alias whose equation is a computed form,
an application of another computed alias, or an application one of whose
arguments is a computed form or an application of a computed alias
(`computedAlias`): `type ElementOf<T> = T[number]`, `type Keys<T> = keyof T`,
the library's `type Omit<T, K> = Pick<T, Exclude<keyof T, K>>`. Over its parameters it
is known only at an application, so it has no equation of its own, and an
application of it, declared in the file or imported, is a computed type,
evaluated where it is written, its equation read with the parameters as the
arguments:

```math
\frac{A\langle\vec X\rangle=\tau\ \text{a computed alias}\quad
      \mathsf{lits}(\mathit{ts}(A\langle\vec\sigma\rangle))=U}
     {⟦A\langle\vec\sigma\rangle⟧=U}
\qquad
\frac{A\langle\vec X\rangle=\tau\ \text{a computed alias}\quad
      \mathsf{lits}(\mathit{ts}(A\langle\vec\sigma\rangle))\ \text{undefined}}
     {⟦A\langle\vec\sigma\rangle⟧=⟦\tau⟧_{\vec X:=⟦\vec\sigma⟧}}\ \textsf{computed-alias}
```

where $`⟦\tau⟧_{\vec X:=\vec S}`$ evaluates $`\tau`$ by the
rules here with each $`X_i`$ read as $`S_i`$: an indexed access projects its
argument, and `keyof` of a type literal is the union of its property names'
string literals (`keysOf`), so `ElementOf<readonly E[]>` is `E` and
`Keys<{ good: E }>` is `"good"`. An equation that is an application of an
alias that is no computed alias is that application read at the evaluated
arguments: `Omit<Entry, "stated">` is `Pick<Entry, U>` with $`U`$ the
literals of `Exclude<keyof Entry, "stated">` by $`\textsf{computed}`$, the
[library mapped type](#library-types) at `Entry`'s other members, each with
its modifiers (`blocker-omit-interface`, `invalid-omit-omitted-member`,
`invalid-omit-readonly`); with `type KeyBox<T> = Box<keyof T>`, `KeyBox<{ a: number }>` is
`Box<"a">` (`computed-argument-alias`,
`invalid-computed-argument-alias`). At a type parameter its keys are known only at an
instance, and the reference is refused. A `typeof` of a constant without an
annotation is the type TypeScript infers for its initializer where that is a
union of literals and primitives or an object literal's record of such
types, each property a writable field and each index a spread copied, read
from the checker (`inferredTerm`):

```math
\frac{\mathtt{const}\ x=e\quad \mathit{ts}(\mathtt{typeof}\ x)=\{\overline{k_i\colon t_i};\ \overline{[\theta_j]\colon u_j}\}\ \text{from}\ e\text{'s literal}\quad
      \forall i.\ ⟦t_i⟧\ \text{inferred}}
     {⟦\mathtt{typeof}\ x⟧=\{\overline{k_i\colon⟦t_i⟧};\ \overline{[\theta_j]\colon⟦u_j⟧}\}}\ \textsf{typeof-inferred}
```

An imported constant initialized by a literal naming nothing is read by the
same reading, where every array type within comes from an array literal and
is read too: an array literal's type is `Array<t>`, $`t`$ the union of its
elements' widened types, read as the annotation `t[]` reads, writable and of
readable presence (`literal-array-constant-value-import`,
`invalid-literal-array-constant-value-import`). A literal `as const`, a
readonly tuple or record of literal types, is refused
(`literal-const-array-constant-value-import`):

```math
\frac{\mathtt{const}\ x=e\ \text{imported},\ e\ \text{a literal naming nothing}\quad \mathit{ts}(x)=\mathtt{Array}\langle t\rangle\ \text{from an array literal of}\ e\quad ⟦t⟧\ \text{inferred}}
     {⟦x⟧=⟦t⟧\mathtt{[]}}\ \textsf{import-inferred-array}
```

A conditional type is read through an alias distributing over a parameter,
`type Extract<T, U> = T extends U ? T : never`, as `Extract`, `Exclude` and a
user alias of that shape are. With $`\mathsf{members}(\sigma)`$ the members of
the union $`\sigma`$ is written as, a union's members and those of the
equation of an alias it names, each alias's parameters read as the
reference's arguments or their defaults, a parameter standing alone in an
equation or a default being the members of what it stands for, an
application TypeScript decides
member by member, whose result is a union of the types of whole members, is
the union of those members, each read where it is written:

```math
\frac{A\langle\vec X\rangle=(X_i\ \mathtt{extends}\ \upsilon\ \mathtt{?}\ \tau_1\ \mathtt{:}\ \tau_2)\quad
      \mathsf{members}(\sigma_i)=\overline{\mu_j}\quad
      \mathit{ts}(A\langle\vec\sigma\rangle)=\textstyle\bigcup_{j\in J}\mathit{ts}(\mu_j)}
     {⟦A\langle\vec\sigma\rangle⟧=\textstyle\bigcup_{j\in J}⟦\mu_j⟧}\ \textsf{distributed}
```

`Extract<Shape, { k: "a" }>` is the member of `Shape` tagged `"a"`, and
`Exclude<Shape, { k: "a" }>` the others. A conditional type TypeScript
computes to a union of literals and primitives is that union by
$`\textsf{computed}`$: `KeysOf<Shape>` with
`type KeysOf<T> = T extends unknown ? keyof T : never` is the union of the
members' keys. The result's identity with the members' types is the premise:
TypeScript's decision selects members, and each kept member's contract is
its declaration's, optional fields included. A naked check type distributes
over no member of `never`, so `Extract<never, U>` is `never`; a wrapped one,
`[T] extends [U] ? X : Y`, decides `never` once, and its branch's literals are
the result by $`\textsf{computed}`$. `Extract<any, U>` is the member `any`,
which TypeScript keeps, read where it is written by the declaration reader as
`unknown` (`any` constrains nothing): a parameter at it accepts every value,
and a result at it promises none.

An alias inferring from a function or constructor type matches every
function (every class): its extends type's rest admits any argument list.
`ReturnType<T>`, `T extends (...args: any) => infer R ? R : any`, infers
the result; `Parameters<T>`, `T extends (...args: infer P) => any ? P : never`,
and `ConstructorParameters<T>`, of `abstract new (...args: infer P) => any`,
the parameter list. At a member that is a function (a class), the answer is
its declared result or parameter list; at an overload set, TypeScript infers
from the last signature, and so does the reader; at a union, the union of
its members' answers:

```math
\frac{A\langle X\rangle=(X\ \mathtt{extends}\ (\ldots a\colon\mathtt{any})\Rightarrow\mathtt{infer}\ R\ \mathtt{?}\ R\ \mathtt{:}\ \tau)\quad
      \mathsf{members}(\sigma)=\overline{\mu_j}\quad
      ⟦\mu_j⟧=\textstyle\bigwedge_{k\le n_j}(\vec A_{jk})\Rightarrow B_{jk}}
     {⟦A\langle\sigma\rangle⟧=\textstyle\bigcup_j B_{j n_j}}\ \textsf{inferred-result}
```

```math
\frac{A\langle X\rangle=(X\ \mathtt{extends}\ (\ldots a\colon\mathtt{infer}\ P)\Rightarrow\mathtt{any}\ \mathtt{?}\ P\ \mathtt{:}\ \tau)\quad
      \mathsf{members}(\sigma)=\overline{\mu_j}\quad
      \mu_j\text{'s last signature}\ (\vec x{:}\vec C,\ \vec y\,?{:}\vec D,\ \ldots r{:}E[\,])}
     {⟦A\langle\sigma\rangle⟧=\textstyle\bigcup_j\,[⟦\vec C⟧,\ ⟦\vec D⟧?,\ \ldots⟦E⟧[\,]]}\ \textsf{inferred-parameters}
```

with $`\vec y`$ the parameters written optional or with a default, each
position at the type that holds the `undefined` an omitted argument gives;
the form `abstract new (...args: infer P) => any`, which every class value
meets, reads a class's constructor the same way, and a class declaring no
constructor and no base has the empty list. A concrete
`new (...args: infer P) => any` is refused: an abstract class does not meet
it, and TypeScript then takes the false arm
(`inferred-concrete-constructor-refused`); so is a class with several
constructor declarations or a constructor with a rest parameter, as the
reader of a class value states one constructor without a rest
(`blocker-returntype-typeof`, `returntype-overloads`, `parameters-typeof`).
A written function type supplies its parameter list directly, including
optional and rest positions. Each position retains its complete annotation,
including a callback's `Modifies` effect. The enclosing function's result
and effect do not qualify the parameters it supplies.

A conditional type matching a generic class, interface or alias reference
$`\sigma\ \mathtt{extends}\ R\langle\mathtt{infer}\ A_1,\ldots,\mathtt{infer}\ A_n\rangle\ \mathtt{?}\ B_t\ \mathtt{:}\ B_f`$
is evaluated directly on the settled term $`⟦\sigma⟧`$ by declaration
identity (following type aliases and declared bases to $`R`$). A member
matching $`R\langle\vec T\rangle`$ binds $`A_i:=T_i`$ and reads $`B_t`$; in
non-distributive position, `never` takes $`B_t`$ with each $`A_i`$ bound to
$`R`$'s declared constraint. A member provably disjoint from $`R`$
(a primitive, or a distinct class or record without matching declaration
identity when $`R`$ is a class or nominal brand) takes $`B_f`$. A member
whose structural overlap with $`R`$ is ambiguous is refused without trusting
TypeScript's `extends` check (`mapped-transform-conditional`,
`invalid-conditional-infer-ambiguous`).

An ambient or imported generic function—or a generic method on an external
interface that no client class implements—whose signature or parameter bounds
carry a computed or mapped form over its type parameters is instantiated in
the front end at each call site. The call site's ground type arguments come
from explicit type arguments where written, or from TypeScript's resolved
call signature as an untrusted proposal. Both the instantiated parameter
bounds $`\beta_i[\vec X:=\vec U]`$ and the instantiated signature
$`\tau[\vec X:=\vec U]`$ expand into settled terms, and every instantiated
bound is emitted as a concrete obligation checked by the verifier alongside
the call actuals (`callsite-instantiation-service`,
`callsite-instantiation-value-import`,
`invalid-callsite-instantiation-bad-input-bound`,
`invalid-callsite-instantiation-explicit-bad-bound`,
`invalid-callsite-instantiation-bad-output-bound`,
`invalid-callsite-instantiation-input-mismatch`,
`invalid-callsite-instantiation-follower-typo`). Reading such a generic
function as a first-class value outside a direct call is refused
(`invalid-callsite-instantiation-first-class-value`).

A guard's result is its Boolean, which TypeScript computes as a union of
literals (`returntype-guard`); a generic function's `typeof` is refused, as
its instantiation at its bounds states a value type no reader states. An indexed access of a method is refused
(`blocker-api-indexed-method`).

Each rule above gives what a computed type denotes. That replaces the
applications written in it, which keep their obligations by
[written applications](#written-applications): `ElementOf<number[]>` with
`type ElementOf<T extends readonly string[]> = T[number]` is refused although
TypeScript computes `number` for it, as are `keyof Box<number>` with
`interface Box<T extends string>` and `P<number>` with
`type P<T extends string> = T extends "a" ? T : never`, whose evaluation is
`never`. A computed alias applied without an argument reads its parameter's
default there, at the earlier arguments.

Refused: a conditional type over a function's own type parameter, which
TypeScript defers; one whose result has a part that is no member of the
decided union as written (a branch other than the parameter, `T[]`, or a
member naming a parameter of the alias declaring it inside another type,
which is another type at each instance); a conditional type outside an alias distributing over a
parameter that computes no union of literals and primitives; a template
literal type with a `$`{string}` or ``${number}` hole; a
form over a function's own type parameter (`keyof T`, `T[number]` with `T`
the function's binder), which denotes a function of the type an instance
names, not of the values a parameter row stands for; a unique symbol whose
declaration names no symbol (a constant made neither by `Symbol()` nor by
`Symbol.for` of a string literal); `typeof` of a binding
TypeScript infers another type for (a `let`, a method, a `const` assertion);
`typeof C` of a class with a static method or a private static, bindings of
their own that no member of the class value's type states.

### Front-end type rules

The rules below are reductions the front end makes itself, each named in the
code where it is applied and in the refusals it gives, rather than reading the
type TypeScript's checker computes. Each is a claim about TypeScript the
front end trusts: Lean checks programs against the type a rule gives, not
that the type is TypeScript's. Each is audited against `tsc` on the cases
listed with it, a value TypeScript accepts and one it rejects for each
corner; their proof against a stated semantics of TypeScript's types is open
work ([status](../WORK.md#status)).

- **mapped-keyof-string** (`mappedKeyofString`, `tools/type-term.mts`).
  `{ [K in keyof X & string]: V }` at a record `X`. TypeScript reads it as no
  homomorphic mapped type, so no modifier of `X` carries over. Where `X` has a
  string index, the result is that index alone, its value `V` at the key
  `string`; the named fields are absorbed in it. Otherwise it has one field per
  string-named field `a` of `X`, required and writable unless the mapped type
  adds `?` or `readonly`, its value `V` at the key `"a"`, with `X[K]` holding
  `undefined` for an optional `a`. Number and symbol keys and indexes give
  nothing. A key that reads as a number is refused: the front end holds `0`
  and `"0"` as one field name, and TypeScript keeps the second and drops the
  first (`mapped-keyof-string`, `invalid-mapped-keyof-string-optional`,
  `invalid-mapped-keyof-string-numeric`, `mapped-keyof-string-numeric-refused`).
- **mapped-literal-keys** (`expandMapped`, `tools/type-term.mts`).
  `{ [P in L]: V }` over a union `L` of string and number literals is one field
  per literal, required and writable unless the mapped type adds `?` or
  `readonly`, its value `V` with `P` the literal itself, a number literal
  staying a number (`mapped-literal-number-key`,
  `invalid-mapped-literal-number-key`, `mapped-literal-keys-value-refused`).
- **conditional-tuple-never** (`evaluateTupleNeverConditional`,
  `tools/computed-types.mts`). `[X] extends [never] ? T : F` is `T` where every
  member of the settled `X` is `never` and `F` otherwise, `any` and `unknown`
  included; an open `X` is refused (`conditional-literal-primitive`,
  `callsite-const-tuple-follower`).
- **conditional-literal** (`evaluateLiteralConditional`). A conditional type
  whose operands are settled unions of literals, primitives and unique symbols,
  `Exclude` among them: over a bare check parameter it distributes, each member
  taking the true branch where it lies below a member of the extends operand,
  and otherwise the true branch is taken where every member does. A member lies
  below another where it is `never`, the other is `unknown`, they are equal,
  it is a literal of the other's primitive, `true` or `false` below `boolean`
  (and `boolean` below `true | false`), or a unique symbol below `symbol`
  (`conditional-literal-primitive`, `invalid-conditional-literal-primitive`).
- **conditional-nominal** (`isBareReferenceConditional`,
  `evaluateConditionalOnTerm`). `C extends R ? T : F` with `R` a reference
  without arguments to a declared type: the true branch where `C` is `R`'s own
  declaration, the false branch where `C`'s record is disjoint from `R`'s, and
  a refusal where they overlap (`callsite-const-tuple-follower`,
  `invalid-mapped-index-ambiguous-conditional`).
- **index-string-fields** (`projectTerm`). `X[string]` at a string index is the
  index's value together with the types of the string-named fields, which
  TypeScript requires to lie within it, so the union adds no value.
- **intersection-alias** (`aliasApplication`). An alias whose equation is an
  intersection containing a computed part is read at its application with the
  parameters substituted in every operand (`mapped-intersection-record`,
  `invalid-mapped-intersection-open-symbol`,
  `invalid-mapped-intersection-bad-field`).

## Written applications

A type application written in source syntax,
$`D\langle\sigma_1,\ldots,\sigma_k\rangle`$ with $`D\langle X_1,\ldots,X_n\rangle`$
an alias, interface or class, $`k\le n`$, its arguments completed with the
defaults $`\delta_j`$ ($`\sigma_j=\delta_j[\vec X:=\vec\sigma]`$, $`j>k`$), in a
lexical scope $`\Gamma`$ of type parameters with their assumptions,
obliges

```math
\Gamma\ \vdash\ ⟦\sigma_i⟧\le⟦\beta_i⟧_{\vec X:=⟦\vec\sigma⟧}\qquad(1\le i\le n)
```

with $`\beta_i`$ the declared bound of $`X_i`$ ($`\mathsf{top}`$ where none):
the inclusion holds at every assignment of $`\Gamma`$'s parameters meeting
its assumptions. The obligation is a function of the syntax and its scope,
whatever term a reader states for the type it is written in (a computed
type's evaluation, a mapped type's expansion, a rest's alias read through its
equation). An application of a declaration with no bounded parameter obliges
only $`\sigma_i\le\mathsf{top}`$, which every type meets.

The front end reads the obligations from the syntax
(`written-applications.mts`): every form naming an alias, interface or
class, at every depth, written with or without arguments: a type reference,
simple or qualified (`ns.B<σ>`, `globalThis.Record<K, V>`), an import type
(`import("m").B<σ>`), and a heritage clause (`extends`, `implements`,
qualified or not). A form instantiating a value's generic signature,
`typeof f<σ>` or `f<σ>` as an expression, is refused: its binders' bounds
are checked only at a call. An expression inside a type or an interface, or in a declared module's
declared types, is erased: no code the client runs evaluates it, so nothing
checks what a call, construction, tagged template, JSX element or decorator
there applies. The sweep visits every node of that syntax (members, keys,
signatures, parameters and their initializers, heritage clauses) and admits
an erased expression only when it is an entity name (an identifier, a
property of an entity read by name) or a literal (a string, a number or a
bigint, signed or not, `true`, `false`, `null`); it refuses any other,
whatever node holds it. A declaration's name, a private name `#x` included,
is no expression. A declared module's bodies, decorators and binding
initializers are its code, not its declared types. A computed key naming an
entity of a string or number literal type, an enum member or a constant, is
the key its value names. In the client's code a
heritage expression is code, swept whole. Swept are the client file's
code, with every type node outside its interfaces and aliases; the declared
types of the values the client reads; and, closed under dependency, every
declaration a swept type's meaning depends on, generic or not, with all its
merged parts. Every name in swept type syntax (a type reference's, a
qualified name's or a member path's every step, a `typeof` query's, an
import type's qualifier, a heritage clause's, a computed key's) resolves
through TypeScript's symbol, aliases followed to their target (re-exports,
renames, type-only imports, `export =`), to all that symbol's declarations;
a member path's step TypeScript gives no symbol resolves to the members of
that name of what the step before it denotes. A member selection depends on
the members it selects: an indexed access on its keys' members (every member
where its keys are no literals), a computed alias's application on every
member of its arguments; a module's or a namespace's member is its export
of that name. The unit swept is exactly the declaration reached (a member, a
property, a method, a variable's declarator, a type), its annotations and
type syntax, with the binders of its enclosing declarations in scope,
whatever path reached it; never its enclosing statement, its executable
body or its initializer. What is swept of a reached declaration is the
written annotations that determine its exposed type
([types stated by annotations](#types-stated-by-annotations));
one they do not determine, whose type TypeScript infers from its code, is
refused at the use reaching it. A name a further step selects a member of
contributes only that member; a whole class, namespace or module
(`typeof import("m")` included) contributes every member by its kind. A module or a namespace contributes nothing by itself,
only the members a further step selects. A name resolving to nothing is
refused. The standard library's declarations are not
swept: the applications inside them belong to the reviewed library
declarations. A call's type arguments are swept for the applications written
in them; whether they meet the callee's binder bounds is the instantiation of
a quantified signature, checked at the call.

The scope is binder groups from the outermost, each binder named freshly per
declaration, so that distinct type parameters of one spelling are distinct
variables. A group is simultaneous: all its names are in scope in all its
bounds (`<T, U extends T>`, `<T extends Node<T>>`). The assumptions:

- a function's, method's, closure's, class's, declaration's or generic
  signature's type parameter: its declared bound;
- a mapped type's key `[K in Q]`: `Q`;
- `infer U`, in its extends type and the true branch: its explicit
  constraint, else none;
- in a conditional's true branch with a naked check type `T`: a fresh `T'`
  bounded by `T & X`, `X` the extends type, as TypeScript narrows `T` there,
  except where `X` holds `infer`.

An entry keeps the binders its arguments name, closed under those their
bounds name; dropping a binder's assumption enlarges the assignments the
obligation must hold for, so it only strengthens the check. A declaration's
entries are checked once, under its parameters' bounds; a use obliges its
arguments to meet them, and an instance is one assignment meeting them.

An application's arguments are completed once, by the one reader every
consumer shares: the written ones, then each omitted parameter's default
read at the arguments before it, $`\sigma_j=\delta_j[\vec X:=\vec\sigma]`$. A
reference in a declaration's equation, in the client's annotations, in a
library overlay and in each entry carries every argument so completed; a
definition states only whether each parameter has a default, and the
verifier reads a reference at exactly its declaration's arity.

An entry states, per parameter, its completed argument and its bound read at
the arguments, $`\beta_i[\vec X:=\vec\sigma]`$: the front end reads the
bound's syntax, as a default's, with the parameters as the arguments' terms,
so `Pick`'s `K extends keyof T` is read at `T`'s argument. A computed form
there (`keyof`, a conditional, a template literal, an indexed access, a
computed alias's application) naming no parameter is what TypeScript computes
for it where it is written; one naming a parameter is what TypeScript
computes for it at the application. The checker instantiates no declaration's
syntax, so the question is asked in a probe program (`type-probe.mts`): the
project with two declarations added,

```ts
type P</* the declaration's parameters, verbatim */> = /* the form */;
type U = P</* the application's written arguments, verbatim */>;
```

`P`'s parameters are the declaration's by position, its merged declarations
together: each position's name, with the bound and the default a
declaration states for it, copied from that declaration. `P` stands beside
the declaration (in a global augmentation of its module) or, where that file
cannot be read again (a standard library file), beside `U`; `U` at the end of
the statement list holding the application. Their names are fresh; where one
binds to anything other than its generated declaration, another pair is
tried, and after a few the evaluation is refused. A reference's omitted
arguments, and the arity a definition states, count the defaults of all the
merged declarations. TypeScript completes
the omitted arguments with the defaults, substitutes and evaluates: `U`'s
type is the answer. Each name in the copied parameter list, form and
arguments must resolve in the probe to the declarations it resolves to where
it is written, a name declared inside a copy to its original, a parameter of
the declaration (its merged parts included) to `P`'s parameter at its
position; `P` and `U` must be the declarations found where they were placed,
the reference to `P` binding to that `P`, and `U` the one declaration of its
name; otherwise the evaluation is refused, as it is for a `this` type and for a name of the
application's scope that is a type parameter (the form is then computed only
at an instance). The answer is read from the checker's type objects: a union
of literals and primitives (`keyof Record<string, number>` is `string`, of
`{ 0: number }` the number `0`, of a class its public members' keys), each
unique symbol mapped to the constant declaring it in the original program.
A result that is a class instance type (the type of an object created by the
class) or an interface type, naming one declaration, is a reference to that
declaration in the original program, with all its type arguments read by the same rule; unions preserve
every part. Class constructor types, such as `typeof Box`, are refused at the
application: their fields differ from those of objects created by the class.
The same instance check governs references read from contextual types for
closure parameters, inferred static fields, and inferred `Object.assign`
call signatures, including their parameter and result types.
The referenced declaration supplies the whole contract. A result
whose own computed members require another written application is refused,
as are anonymous object results and enum members whose identities have no
literal representation. A computed alias applied in an annotation reads its
defaults and equation the same way, at that application. A
declaration's definition states no bound: bounds are read only here. The
verifier binds
each entry's groups as a unit's binders (`bindNames`), lowers each argument
and bound there, and records one obligation per parameter, checked by the subtype
comparison after closing (`closeObligation`): each bounded placeholder $`p`$
on the actual side becomes $`p\wedge B_p`$, its bound's placeholders closed
in turn up to a cycle, and on the upper side stays $`p`$.

**Closing lemma** (proved here, not mechanized). For an assignment $`\eta`$
with $`\eta(p)\subseteq⟦B_p⟧_\eta`$ for each recorded $`(p,B_p)`$, closing
keeps both sides' meanings: $`⟦\mathsf{close}(A)⟧_\eta=⟦A⟧_\eta`$. By
induction on the closing's fuel: a placeholder cut at a cycle or at fuel
$`0`$ is itself; otherwise
$`⟦p\wedge B_p[\mathsf{close}]⟧_\eta=\eta(p)\cap⟦B_p⟧_\eta=\eta(p)`$, by the
hypothesis on $`B_p`$'s placeholders and the assumption. The upper side is
unchanged. With `comparisonUsing_sound`,
$`\forall\eta.\ ⟦\mathsf{close}(A)⟧_\eta\subseteq⟦B⟧_\eta`$, so the obligation
holds at every assignment meeting the recorded bounds.

Lean checks every supplied entry; that the entries are exactly the
applications written in the swept syntax, read faithfully, is the front
end's (the declared-types bridge of [TRUST-REDUCTION](TRUST-REDUCTION.md#the-bridges)).
`any` in a user declaration reads as
`unknown`, so `Box<any>` with a bounded `Box` is refused. A bound of an
external declaration (the standard library's, a package's) is a type-level
wildcard: each `any` in it is the top type at its position, `unknown` at a
positive one and `never` at a parameter's, each parameter flipping the
polarity, as the declarations a program is checked against read it
([shadow contracts](../tools/shadow-contracts.mts)). A function type whose
rest admits no argument list, `(...args: never) => R`, is every value with
call code, a class value excluded, through which nothing is called, and a
constructor type whose rest admits none, `abstract new (...args: never) => R`,
is every class value: `ReturnType`'s bound `(...args: any) => any` is every
function, and `ConstructorParameters`' every class
(`function-wildcard-parameter`, `invalid-function-wildcard-call`).

Applications written in `infer` patterns, naming `infer` binders or
computed-bound type parameters, or applying a computed-bound declaration to
open binders emit their concrete bound obligations at each concrete
instantiation instead of uninstantiated. Refused, each a limit of the
mechanism: an argument computed over an ordinary binder, `B<T["k"]>` in a
generic body, which has no term there; a narrowing other
than a naked check type's, as of a wrapped check type `[T] extends [X]` or an
extends type with `infer`; a generic signature whose bound names another of
its binders, which a scheme does not represent; an obligation whose
comparison exhausts its budget; an argument outside the fragment, such as a
string pattern.

## Arguments without type meaning

A type parameter $`X_i`$ of a declaration $`D`$ (an alias, an interface, a
class, or one generic signature, whose body is not its type) is of one of
three kinds. Each occurrence of $`X_i`$ in $`D`$ is a *frame* where it is,
as a whole, the frame argument $`P`$ of the verifier's `Modifies<P, T>`
or the argument at a frame parameter of the declaration it applies; it
reads *nothing* where it is the argument at a parameter of no kind
below; any other occurrence has a *meaning*. $`X_i`$ has a meaning where
one occurrence has one, is a frame parameter where one occurrence is a
frame, and has no type meaning otherwise. `Modifies<P, T> = T`
([tools/resolvable.d.ts](../tools/resolvable.d.ts)) is a frame parameter
at $`P`$: its argument carries no type for TypeScript but is the frame the
[stated-effect rule](SOURCE-ELABORATION.md#stated-effects) reads. So
`type Visitor<E> = (i: number) => Modifies<E, void>` is a frame parameter
at $`E`$, and `type AtMost<P extends Footprint> = Footprint` has no type
meaning at $`P`$. An occurrence is an identifier spelled as $`X_i`$, so
the kinds over-approximate where the meaning reads the parameter; a
declaration reached again while its own kinds are computed has a meaning
at every parameter.

Every reader of an application's arguments (the declaration reader at a
reference in a declaration, the gate at a reference in the file it lowers,
the completion of omitted arguments, the
[written applications](#written-applications)' obligations, a contextual
type's alias arguments, and a call's or a construction's
[explicit type arguments](#explicit-type-arguments) at the callee's
signature, where the callee's type states one) reads an argument by its
parameter's kind (`parameterKinds` and `withoutMeaning`,
`tools/written-applications.mts`):

- at a parameter with a meaning, as written;
- at one without type meaning, not at all: it puts $`\mathsf{never}`$,
  which every bound admits and which the declaration's meaning (its
  equation, bases, and other parameters' bounds and defaults) does not
  read, so its bound obliges nothing;
- at a frame parameter, a type parameter in scope is admitted and read as
  $`\mathsf{never}`$: $`D`$ reads its frame as changing every location,
  whatever the instance. Any other argument, a type literal among them,
  and a default at a frame parameter are refused where they are written:
  $`D`$ does not read the frame written there, and reading it as changing
  every location would weaken the written contract
  (`invalid-stated-effect-alias-frame`). A call's explicit instance at a
  frame binder is its binder's instance, which the callee reads as
  changing every location at every instance, and is not read.

A walker
`walk<E extends AtMost<{ "xs[*]": "keep"; else: "any" }>>(xs: number[], visit: Visitor<E>)`
is so read at $`E\le\mathtt{AtMost}\langle\mathsf{never}\rangle`$, its
parameter at $`\mathtt{Visitor}\langle\mathsf{never}\rangle`$, and the call
`walk<{ "visited[*]": "extend" }>(xs, f)` at the instance
$`\mathsf{never}`$ (`stated-effect-variable`).

## Index signatures

An index signature is a view (and, mutable, a writable contract) over a
[key class](POSITIVE-TYPES.md#records). The reader states:

```math
⟦\{[k\colon\mathtt{number}]^m\colon V\}⟧=\mathsf{Dict}(\mathsf{numeric}{:}V)
\qquad
⟦\{[k\colon\mathtt{symbol}]^m\colon V\}⟧=\mathsf{Dict}(\mathsf{symbols}{:}V)
\qquad
⟦\{[k\colon\mathtt{string}]^m\colon S;\ [k\colon\mathtt{number}]^m\colon N\}⟧=
  \mathsf{Dict}(\mathsf{strings}{:}S,\ \mathsf{numeric}{:}N)
```

An index over a union of key types is one per member; one over `string |
number`, or a number index at the string index's contract, is the string
index alone. A named key reads through an index whose class surely admits it,
at $`V\mid\mathtt{undefined}`$ (`readDict`); a computed `string`, `number` or
`symbol` key through an index over a class containing its keys (`indexDict`),
the narrower number index where both admit it. A key every value of
which is a number — `number`, a numeric literal, or a union of them — is a
computed `number` key (`index-read-dict-union`). No write in place through an
index is typed: a write at a key known only at run time is a
[key-adding write](EXPRESSION-TYPING.md#key-adding-writes) on a local's own
object, its copy with an allocation at the key over it. A numeric property name is the key its value's `ToString` spells
(`numericKey` in `type-term.mts`), and a number key of a receiver claimed only
at records is the [named access](SOURCE-ELABORATION.md#keyed-access-at-a-singleton-key) of that key.

## Open reads

A member read `o.k` at a key $`k\notin\mathrm{objectProtoKeys}`$ of
$`\mathrm{auditedOpenReadKeys}`$ or of $`\mathrm{receiverOpenReadKeys}`$
is an **open read**, a call of the intrinsic $`\%\mathsf{Read}{:}k\%`$
(`openReadIntrinsic` in `intrinsics.mts`), which the parser writes where
the declaration graph finds one of two shapes of syntactic eligibility
(`openReads`):

- **A record part.** TypeScript types `o` as a union each arm of which is
  an object type, alone or intersected with parts of the standard
  library's `Record<"k'", unknown>`, and some arm holds such a part with
  $`k`$ among the $`k'`$: the type `"k" in o` gives an operand of no arm
  stating $`k`$ (`object & Record<"k", unknown>`), or an explicit
  annotation of the same shape.
- **A guarded read.** `o` is a name, and a test `"k" in o` of the same
  name, whose type at the test has an arm stating no $`k`$ (an arm states
  $`k`$ by a property or by a string index signature, whose value type a
  read of $`k`$ has, `in-index-signature-read`), makes the read
  eligible: within one function, the read lies in the right operand of
  `t && …` or of `t || …`, a branch of `t ? … : …` or of `if (t)`, or a statement after
  an `if (t)` without `else` whose branch ends in `return`, `throw`,
  `break` or `continue`, with `t` answering the way that finds $`k`$ in
  `o` (`"k" in o` true, through `!`, a conjunction found true or a
  disjunction found false). TypeScript drops the arm stating no $`k`$,
  which an open record may own at any type (`invalid-in-union-getter`, run
  under Node). Eligibility is syntactic: it does not track a reassignment
  or a call between the test and the read (`in-union-read`), and it
  establishes no presence at the read.

At a key of $`\mathrm{receiverOpenReadKeys}`$ (`body`, `type`) the read is
also restricted by its receiver. Each arm of TypeScript's type of `o` at
the read, and for a guarded read also at the test, either states the key
(a part of it, other than a `Record<"k'", unknown>` part, is an object
type with that property, whose value the read finds as its stated
contract says), or is of the host package: each such part is an object
type all of whose declarations, and transitively every base type's, are
the host package's, whose audit covers the key. Any other arm keeps the
read refused: one of the program's own types stating no key, which may
carry a getter at the unstated key (as a value at `ErrorOptions` may at
`cause`, [`JSON` and `Error`](#json-and-error); `invalid-in-union-getter`,
run under Node), a type extending an external
one (`interface LocalError extends Error {}`), another library's type,
`object` or `unknown` (`invalid-in-union-read-receiver`). The open-read
restriction at these keys then concerns only the audited package's
objects and the stated keys of other receivers.

```math
o.k\;\equiv\;\%\mathsf{Read}{:}k\%(o)
\qquad
\%\mathsf{Read}{:}k\%:(\{\})\Rightarrow_{\emptyset}\mathtt{unknown}
```

```math
\frac{\Gamma\vdash o:A\quad A\le\{\}\quad k\in\mathrm{auditedOpenReadKeys}\cup\mathrm{receiverOpenReadKeys}\quad k\notin\mathrm{objectProtoKeys}\quad
      o.k \text{ eligible}\quad k\in\mathrm{receiverOpenReadKeys}\Rightarrow \text{each arm of } o \text{ states } k \text{ or is the host package's}}
     {\Gamma\vdash o.k:\mathtt{unknown}}\ \textsf{open-read}
```

The parameter is the record of no field, so the argument's type is checked
as any call's: an object without call code, which the slices of `unknown`
that `typeof o === "object"` and `o !== null` leave
([slices of the value universe](SOURCE-MODEL.md#slices-of-the-value-universe-by-tag-tests)) are. The result is
`unknown`, so the read states no type of the key: no field, no ownership
and no write follows from it, and a write at the key stays a
[key-adding write](EXPRESSION-TYPING.md#key-adding-writes)
(`invalid-open-read-write`). The eligibility check recognizes the type shape,
which an explicit annotation can also state, or the guard; the signature
holds of every object, so neither proves anything the read relies on, and
each only selects the reads that TypeScript's type of the operand gives
no stated field of.
A passed `in` test does not prove permanent presence: a later lookup can
return `undefined`, which is within `unknown`.

**The open-read restriction.** The signature is an assumption of every
unit that reads one, as each intrinsic's is: for the admitted open-read
keys, lookup on every admissible receiver finds absence, a data property or an
audited transparent host getter, producing a value satisfying the model's
`unknown` contract; external code preserves this condition. A data
property's lookup runs no code; an audited getter executes code that
preserves the modeled heap. The empty footprint rests on this audit and
external restriction. Every result must meet `unknown`, the
[array invariant](DESIGN.md#trust-surface) included; a data descriptor alone
does not establish permission to expose host internals. The
restriction is enforced where the program makes objects: the fragment
admits no accessor, in a literal or a class (`invalid-open-read-getter`,
run under Node: a getter at the key runs at each read), and no proxy
(the [trust surface](DESIGN.md#trust-surface)); it is assumed of every
object external code supplies.

The keys of `Object.prototype` (`toString`, `constructor`, `__proto__`, …)
are no open-read keys: `in` with one is refused
(`invalid-open-read-inherited`), and a read at one stays the model's.

**Audited key capability.** `auditedOpenReadKeys` and
`receiverOpenReadKeys` in
[`host-operations.mts`](../tools/host-operations.mts) own the cross-family
audit and allowlists: `close`, `kill`, `once`, `exitCode`, `signalCode`,
`kind`, `getStart` and `name`, then the receiver-restricted `body` and
`type`. Each key is audited against every admitted
host family, its own and inherited properties, and the library overlays:
absence or transparent data/getters whose results meet `unknown` and whose
reads preserve the modeled heap. The audit covers compiler nodes and node
lists, sync API views and client/channel/child, and Node and standard
library objects. The audit reads the installed implementations (the
package's `dist` sources and Node's); adding a key, family or overlay
requires it again.
The declaration graph checks this capability independently of the apparent
receiver type, so erasure to `unknown` retains the gate. `view`, `parent`
and `_byteIndex` are outside the allowlist; `invalid-compiler-api-open-read-erased`
passes a Node to `expose(x: unknown)` and refuses its `x.view` read.

`tests/compiler-api.mts` (C5) samples that audit under Node: the compiler
client/child data properties and the node's `kind` getter and `getStart`
method along their chains, and, on three nodes of different kinds, the
`body` and `type` getters of `RemoteNode.prototype`, reading the kind's
named child or `undefined`, while the client and its process have neither
key. It checks no other family and no heap preservation; those rest on the
implementation audit.
The source excludes custom inherited getters as well as literal getters
(`invalid-open-read-inherited-getter`, run under Node). External code
preserves the same restriction, including on prototype chains.
An open read's `unknown` establishes no host family: a guard promising a
node from a numeric `kind` is refused, which `{ kind: 1 }` passes
(`invalid-compiler-api-open-read-kind`, run under Node). A receiver a
family's type describes uses that family's stated keys, and a key outside
the allowlist that none of its arms states stays refused
(`invalid-compiler-api-open-read-internal`); an eligible read at an
audited key is an open read on a family's union of kinds too
(`compiler-api-in-union-read`).

## Prototype contracts

`ArrayProto`, `StringProto`, `NumberProto`, `BigIntProto` and `BooleanProto`
are records of readonly members read from TypeScript's `ReadonlyArray`/`Array`
and `String`, `Number`, `BigInt`, `Boolean` through the overlay
(`array-prototype.mts`): only listed members, each read from the declaration
whose text is the reviewed one, at the receiver the entry names (`readonly
T[]` for `ReadonlyArray`, `T[]` for a mutator, the primitive for a
primitive's member), without dropped parameters. `ArrayProto` joins a
unit's declarations wherever an array or tuple type reaches it: one the file
writes, or one a declaration it reads states (an imported value's type, a
declared type's member, a library contract's result). An entry may state its
signature family instead, with $`\omega`$ the entry of member $`m`$ of prototype
$`p`$, and $`R_j`$ its reviewed receiver (defaulting to $`p`$):

```math
\frac{\omega\in\Omega_p\quad \omega.\mathit{text}=\mathsf{text}(m)\quad
      \omega.\mathit{stated}=[(R_j,\vec P_j,Q_j,\epsilon_j)]_{j=1}^n\quad n>0}
     {⟦m⟧_\omega=\bigcap_{j=1}^n
       (\mathsf{this}:R_j,\ \vec P_j)\Rightarrow_{\epsilon_j} Q_j}\ \textsf{proto-stated}
```

Each signature states an effect $`\epsilon_j`$: the entry's own, else its
prototype's, the empty footprint for `StringProto`, `NumberProto`,
`BigIntProto` and `BooleanProto` and the footprint `all: any` for `ArrayProto`. A
signature states the empty footprint where the member, called at it, runs no
client code but callbacks whose own signatures state the same, and writes no
location the call did not allocate. Every primitive member listed meets this:
its receiver is a primitive, it converts only primitives (a string search
reads no `[Symbol.match]` of a primitive pattern, `split` and `replace` are
stated at a string pattern), reads `locales` by index, and allocates only its
result. Of `ArrayProto`, `slice`, `flat`, `join`, `toString`, `indexOf`,
`lastIndexOf`, `includes`, `at`, `[Symbol.iterator]`, `values`, `keys` and
`entries` state it: they read the receiver, convert only numbers and elements meeting the conversion
contract below, compare by strict equality or SameValueZero, and allocate
only their result. The zero-argument overload of `slice()` additionally
states `fresh`, `freshRegion`, `shallowCopy`, and `result.length === this.length`
(audited against ECMA-262 `Array.prototype.slice`: on an ordinary extensible
array with standard prototype, `ArraySpeciesCreate` allocates a fresh ordinary
array whose spine and present element cells are freshly allocated, copying each
present index verbatim and preserving holes and length). The cases
`native-slice-fresh` (a write to the copy keeps the receiver's quantified
bound) and `invalid-native-slice-shallow` (the copy's elements are the
receiver's) test this boundary, and `tests/node-runs.mts` checks the four
postconditions under Node. `find`, `findIndex`, `filter`, `some`, `every`,
`forEach`, `flatMap`, and `reduce` and `reduceRight` with an initial value,
call a callback; each reads the length once and the
receiver's own numeric keys, data properties (`numericOwn`), and allocates
only its result by ordinary construction (`reduce` and `reduceRight` none:
they return the callback's last answer, or the initial value), so beside the
callback it runs no
client code and is within the callback's footprint: it has one signature per
closed footprint $`\varepsilon`$ (`array-preserving-callbacks`,
`map-stable-filter-push`, `invalid-map-filter-pop`, `map-stable-reduce-push`,
`invalid-map-reduce-pop`):

```math
\frac{m\in\{\mathsf{filter},\mathsf{every},\mathsf{forEach}\}\quad f:(T,\ \mathsf{number},\ \mathsf{ReadonlyArray}(T))\Rightarrow_{\varepsilon}\mathtt{unknown}}
     {\mathit{xs}.m(f):R_m\;!\;\varepsilon}\ \textsf{native-callback}
```

with $`R_m`$ the member's result: $`T[\,]`$, `boolean`,
`undefined`. `Boolean` read as a value is such a callback
([library globals](#library-globals)). The members that write their receiver (`sort`,
`push`, `pop`, `shift`, `unshift`, `reverse`, `splice`) and those that call an
unrestricted callback do not.

`some`, `every`, `forEach` and `map` admit a sparse receiver through the same
prototype-contract mechanism. Each callback receives a present element of type
$`T`$, its numeric index and a sparse readonly array. Each native captures the
length before visiting positions, tests presence before each read, and skips
holes, including positions removed by an earlier callback. `map` leaves holes
in its fresh sparse result and preserves the captured-length relationship for
each spine-preserving or growing footprint; `every` at a guard within the empty
footprint establishes the elements fact over present elements of the sparse
receiver (`native-sparse-every-map`). `some` and `every` convert each answer to
a Boolean without calling conversion hooks, allocate no result object and
perform no writes beside those of their callbacks, so each closed callback
footprint is also the call's footprint. Callback throws propagate.

Each sparse-receiver signature retains sparse presence in the callback's third
argument; visiting one position establishes no other position's presence.
`some`'s third argument has this contract even for a readable receiver, while
`every`, `forEach` and `map` keep their readable-receiver signatures beside the
sparse ones. This contract uses the existing numeric data-property and stable
standard prototype assumptions. `blocker-round-mapped-array-some` checks a
mapped receiver. `invalid-some-sparse-callback`, `invalid-every-sparse-callback`
and `invalid-map-sparse-callback` read a missing position through the third
argument and throw a `TypeError` under Node.

`filter` is stated at TypeScript's guard overload too,
`filter<S extends T>(predicate: (value: T, index: number, array: readonly T[]) => value is S): S[]`,
read at a callback whose [promise signature](SOURCE-ELABORATION.md#user-defined-guards) promises
$`S`$ of its first actual, at each closed footprint $`\varepsilon`$:

```math
\frac{f:(T,\ \mathsf{number},\ \mathsf{ReadonlyArray}(T))\Rightarrow_{\varepsilon} S\,[\mathsf{guards}\ 0]}
     {\mathit{xs}.\mathsf{filter}(f):S[\,]\;!\;\varepsilon}\ \textsf{native-guard-filter}
```

Both ordinary and guard `filter` signatures also admit a sparse receiver.
These signatures pass a sparse readonly array as the callback's third
argument: visiting one present element establishes no presence at other
indices. The native tests presence before each visit and appends each kept
value at the next result index, so the result is dense even when the input
has holes or a callback removes a later input. This uses the same ordinary
construction and standard-object assumptions as the readable signatures.
`blocker-round-conditional-map-cell` exercises a mutable receiver holding
either `map`'s potentially sparse result or `flatMap`'s dense result;
`invalid-filter-sparse-callback` reads a hole through the callback's array
argument and throws under Node.

The native reads each present element $`v`$ once, calls the callback with
$`v`$, its index and the receiver, and appends that same $`v`$ to its fresh
result, by ordinary construction, where the answer converts to `true`; it
skips absent positions and is called without `thisArg`. A promise signature
answers `true` or `false`, and its `true` leaves $`v\in S`$. The callbacks
the native runs afterwards change the heap only by writes the model admits,
each keeping every location's contract, so the world they leave extends the
one $`v\in S`$ held in, and membership of a type is kept by world extension
(`Adm`'s `mono`, [Types.lean](../lean/Verification/Types/Types.lean)).
Every kept value is an $`S`$ without the bound $`S\le T`$, which the
overlay leaves out; at $`S`$ the empty type the result is empty. The
callback's closed footprint also bounds the native on normal return: beside
callbacks it only reads existing locations and writes the fresh result's
spine and element cells. This includes reentrant calls; their writes must
meet the callback's contract. No exceptional footprint is stated.
`guard-filter-footprints` exercises pure, value-writing, growing and
shrinking callbacks; `blocker-next-guard-filter-map-density` keeps the
enclosing map's result dense through a preserving guard filter.
`invalid-guard-filter-map-pop` pops the outer map receiver from the guard,
leaving an absent result position that throws `TypeError` when read under Node.
A narrowed readonly field remains a view of an invariant storage contract:
`invalid-guard-filter-field-alias` cannot promise a string field merely by
testing a writable nullable field. Its later callback writes null through an
alias to an earlier selected object, whose string operation throws under Node.
The existing ordinary-construction, species and numeric-data restrictions
apply to every footprint, including the top footprint. A callback whose
promise is about another parameter meets
only the plain signatures, where `filter` keeps `T`. A guard read as a
value meets the guard signature where its value states its promise
signature extended by a rest of `unknown`, the actuals past its parameters
it discards: a module function's slot ([module functions](SOURCE-ELABORATION.md#user-defined-guards))
and a compiler-API guard's entry
([guards as values](HOST-FAMILIES.md#guards-as-values)) state it
(`filter-guard-value`, `blocker-compiler-api-filter-guard-element`). A
value known only by its type states no such extension, and meets only the
plain signatures.

`find` is stated at its guard overload,
`find<S extends T>(predicate: (value: T, index: number, obj: readonly T[]) => value is S): S | undefined`,
at each closed footprint $`\varepsilon`$ keeping array spines
($`\varepsilon.\mathit{spine}=\mathsf{keep}`$):

```math
\frac{\varepsilon.\mathit{spine}=\mathsf{keep}\quad f:(T,\ \mathsf{number},\ \mathsf{ReadonlyArray}(T))\Rightarrow_{\varepsilon} S\,[\mathsf{guards}\ 0]}
     {\mathit{xs}.\mathsf{find}(f):S\cup\mathtt{undefined}\;!\;\varepsilon}\ \textsf{native-guard-find}
```

At such a callback the receiver's spine, and so its length, stays as it
was, and each visit passes an element at the receiver's contract, as for
`find`'s plain signatures. Where the answer converts to `true` the native
returns that very value, which the promise leaves an $`S`$, running no
client code after the callback's call; where no answer does, `undefined`.
At any other footprint `find` visits positions a callback removed and
passes them `undefined`, which a guard TypeScript types at `T` does not
admit. A guard closure meets this signature by its promise signature at
the footprint its body proposes (`blocker-compiler-api-find-promise`), a
guard read as a value at its own footprint (`filter-guard-value`), and
either popping the receiver does not (`invalid-find-guard-closure-shrink`,
`invalid-find-guard-shrink`). `every`'s, `this is readonly S[]`, is not a
contract of the native: a callback may append untested elements or
replace tested ones, so a traversal answering `true` says nothing of the
receiver it leaves.

The reviewed overlay can restrict quantified binders (`bounds`) and weaken a
native's promised result (`result`). These specify trusted natives; source
annotations are still translated in full. `join` bounds `T` to the conversion
contract below,
`find` and `findIndex` visit every index below the length they read first.
At a callback whose footprint keeps array spines (`spine: keep`), the
receiver's length stays as it was, so they pass `T` (`find-stable-counter`);
on a dense receiver, every footprint whose change to spines is at most `grow`
keeps every index below the captured length present (`map_rely`), so both
plain `find`/`findIndex` and `find`'s guard overload pass `T` there too;
at any other a spine may shrink, and they pass `T | undefined`
(`invalid-native-find-mutation`). `map` relies on every index below the length it captured staying
present until it tests it, a fact every closed footprint whose change to spines
is at most `grow` keeps (`map_rely`): at each such
footprint $`\varepsilon`$, a dense receiver and a callback within
$`\varepsilon`$ give a dense result, and the call is within $`\varepsilon`$,
since beside the callback `map` reads the receiver and allocates its result.
Any other callback gives a result that may hold holes:

```math
\frac{\varepsilon.\mathit{spine}\sqsubseteq\mathsf{grow}\quad \mathit{xs}:\mathsf{dense}\ T[\,]\quad f:(T,\ \mathsf{number},\ \mathsf{ReadonlyArray}(T))\Rightarrow_{\varepsilon}U}
     {\mathit{xs}.\mathsf{map}(f):U[\,]\;!\;\varepsilon}\ \textsf{map-stable-callback}
```

Source `U[]` requires readability; the fresh qualified map result may choose that
lifetime contract even when its initial contents are physically dense.
`flatMap` appends the present elements of each array its callback returns,
and appends any other result as it is: the declared `U | ReadonlyArray<U>`
is unsound where `U` admits an array, since such a result is flattened
(`invalid-array-flat-map-value`). It is stated at a callback returning an
array, of which only present entries are read, with `thisArg` and its
binder `This` dropped:

```math
\mathsf{flatMap}:\forall U.\ (\mathsf{this}:\mathsf{sparse\ ReadonlyArray}(T),\ (T,\ \mathsf{number},\ \mathsf{sparse\ ReadonlyArray}(T))\Rightarrow\mathsf{sparse\ ReadonlyArray}(U))\Rightarrow U[\,]
```

The signature accepts a sparse receiver and passes that same
sparse array as the callback's third argument. Only present positions are
visited, so the first argument has type $`T`$; an arbitrary read through
the third argument can produce `undefined`. The captured initial length,
presence tests before each visit and each flattened read, and ordinary
result construction give a readable fresh result even if a callback
shrinks either array. Each closed callback footprint gives the same
footprint for the native call. This extends the existing prototype
contract and its standard-object assumption.
`invalid-flat-map-sparse-callback` checks the third argument's presence:
its mapped receiver has a hole, and its unchecked read throws a
`TypeError` under Node.

`flat()`, at its default depth 1, appends the present elements of each
present element that is an array (`IsArray`), as they are, and appends any
other element as it is; the result holds no hole. TypeScript's
`FlatArray<A, D>` result is unsound where an element's type admits an array
it does not state as one: at `object[]` holding `[1]` the result holds `1`
(`invalid-array-flat-objects`). The overlay states `flat` at a receiver of
arrays, with its own binder $`U`$ in place of the declaration's `A` and `D`,
and without `depth`, which a call must omit:

```math
\mathsf{flat}:\forall U.\ (\mathsf{this}:\mathsf{sparse\ ReadonlyArray}(\mathsf{sparse\ ReadonlyArray}(U)))\Rightarrow\mathsf{dense}\ U[\,]
```

Each element of the result is an element of one of the receiver's arrays,
a $`U`$, flattened one level only (`array-splice-flat`). `flat` reads the
receiver's and its arrays' lengths and own numeric data properties, runs no
client code, writes no existing location, and allocates its result by
ordinary construction.

The installed `splice(start: number, deleteCount?: number): T[]` and
`splice(start: number, deleteCount: number, ...items: T[]): T[]` overloads
share one reviewed variadic contract: fixed `number` and
`number | undefined` parameters, rest elements $`T`$, a mutable readable
$`T[\,]`$ receiver and a readable $`T[\,]`$ result. An omitted deletion
count removes the remaining suffix; explicit `undefined` removes nothing.
Both behaviors meet the same result and effect contract. The source's
argument count and evaluation order are retained.

[ECMA-262's splice algorithm](REFERENCES.md#ecma-262) captures the receiver's length, converts only those primitive
offsets, and copies the removed range to fresh array storage by ordinary
construction. Presence tests preserve holes in that range; the result has
the receiver's readable element contract. Holes are readable where the
element contract admits `undefined`; a sparse string receiver does not meet
this contract (`invalid-splice-insert-sparse`). It shifts or deletes remaining
indices, inserts the already evaluated values, and sets the new length.
Its normal-return footprint permits value writes and changes to the
receiver's spine, while keeping other existing spines. It states a fresh
result spine and no exceptional preservation. A tuple, whose required
positions a removal would lose, is no such receiver
(`invalid-array-splice-tuple`). Insertion can accompany shrinking;
`invalid-splice-insert-map-density` leaves a hole in an enclosing map's
result and throws under Node.

Inserted values are captured before the call mutates its receiver, including
when a spread aliases that receiver. The existing spread snapshot also
captures values before a later argument runs client code. Object elements
retain their identities in both the receiver and removed result; freshness
concerns array storage. `blocker-next-splice-insert-spread` and
`array-splice-insert` exercise alias replacement, legacy calls, insertion,
argument order, holes and mutation of fresh removed storage.

A reviewed signature's optional rest element passes through the same
`TypeTerm` function contract as declared variadic functions. Its fixed
parameters, receiver, result and effect travel with it through instantiation
and checking. The standard constructor/species, numeric-data and prototype restrictions
below apply to both overloads.

Native array results rely on the ordinary-construction invariant: an array owns
neither `constructor` nor any key declared by `ArrayProto`; the host keeps the
standard array constructor/species behavior. The same own-key exclusion is used
in array lowering and the built-ins' invariant (`RequestJson.arrayExcludedKeys`).
Thus `filter` and `slice` can promise ordinary arrays, and certified callback effects
justify the dense `map` overload.

**Standard array conversion.** Let P be the primitive types, including
`undefined`, and define the regular recursive contract

```math
D=\mu X.\;P\;\cup\;\mathsf{ReadonlyArray}(X).
```

This is the synthetic declaration `StringConvertible`, lowered by the ordinary
recursive declaration mechanism. The built-in arrays exclude own `toString`,
`join` and `Symbol.toPrimitive`; the prototype contract states an optional
`Symbol.toPrimitive` field whose only possible value is `undefined`. Standard
prototype behavior is required of external code too. Thus string conversion of
an admitted array reaches standard `toString`, which calls standard `join`,
whose element conversions meet the same D contract. No client conversion hook
is called. Primitives may throw (a symbol, for example); termination is not
claimed for recursive arrays. Without a library identity for `Symbol.toPrimitive`,
D conservatively contains primitives only.

`join` and `toString` each quantify `T` with bound `T ≤ D`. `join` takes
`sparse ReadonlyArray<T>` as its receiver, with either no separator or one
`string | undefined` separator, and returns `string` within the empty
footprint. [ECMA-262](REFERENCES.md#ecma-262)'s `Array.prototype.join`
captures the length, converts the separator, then reads every index in that
range. A missing own index yields `undefined` under the standard prototype
assumption and contributes empty text, as does `null`. Each present element
meets D, so its conversion runs no client code; the separator is a primitive,
and the result is a string. No array result is constructed and no constructor
or species lookup occurs. Numeric own properties are data properties, and
the standard prototypes have no numeric properties or getters. These are
the existing array and standard-object assumptions, also required of
external code. `blocker-census-effect-map-result` permits its callback to
remove source elements; `invalid-sparse-join-coercion` checks the conversion
bound on the result and, under Node, calls an unsafe element's `toString`
with `undefined` where its annotation requires a number.

For `sort`, let
A(T) be the mutable array contract, V(D) its readonly view at D, and C(T) the
comparator `(T,T) → number`.
Its one scheme offers the intersection:

```math
\forall T.\quad
 ((\mathsf{this}:A(T),\ C(T))\Rightarrow A(T))
 \;\cap\;
 ((\mathsf{this}:A(T)\cap V(D),\ \mathtt{undefined})\Rightarrow A(T)).
```

The comparator signature is also offered once per closed footprint
$`\varepsilon`$ whose spine change is at most `grow`, at a comparator
$`C_\varepsilon(T)`$ within $`\varepsilon`$, and states the call within
`{value: any, spine: grow}` ([native footprints](#native-footprints)).

These are audited native contracts, consumed by the existing quantified call
and subtype rules, not new calculus axioms or a proof of ECMA-262's algorithms.
Custom array conversion is deliberately outside the admitted language: it adds
dispatch and alias obligations without helping the motivating programs.
`native-array-conversion` and the unchanged tuple-sort examples verify;
`invalid-array-conversion-override` refuses the conflicting own-key contract.
Runtime controls show why accepting externally overridden hooks would invalidate
the assumption. See [ECMA-262](REFERENCES.md#ecma-262), `ToPrimitive`,
`Array.prototype.toString` and `CompareArrayElements`.

Omitting the comparator supplies `undefined`, so it needs the second receiver
contract. A comparator on arbitrary objects needs only the first. These are
ordinary scheme instantiation and arrow application; the result is the same
mutable array contract throughout. Selecting one signature never erases the
other signature or its receiver condition from the declared scheme.

`Set<T>`, `Map<K, V>`, `WeakMap<K, V>` and `Date` are read through the same mechanism
(`interfaceOverlay`), as an interface with only its listed members:

```math
\frac{\mathit{lib}(I)\quad \Omega_I=[\omega_1,\ldots,\omega_n]\quad
      m_j\ \text{the member of}\ I\ \text{with}\ \mathsf{text}(m_j)=\omega_j.\mathit{text}}
     {⟦I\langle\vec X\rangle⟧_\Omega=\{k_1:⟦m_1⟧_{\omega_1};\ \ldots;\ k_n:⟦m_n⟧_{\omega_n}\}}\ \textsf{library-interface}
```

a supertype of the declared interface in its members and their
signatures; the effects, and a `Set`'s and a `Map`'s marked iterators below,
are host assumptions about the built-in prototypes, not consequences of
that structure. A member's signatures state the
entry's effect: the empty footprint for the readers, `has`, `get`, `keys`,
`values`, `entries`, `[Symbol.iterator]` and `Date`'s getters, `valueOf`,
`toString` and `toISOString`, and for a `WeakMap`'s `set` and `delete`
([weak tables](#weak-tables)); the receiver-scoped frame
`{this.size: scalar}` (closed bound `{value: scalar, spine: keep}`) for the
members that change a `Set` or a `Map`, `add`, `set`, `delete` and `clear`,
which compare by SameValueZero, run no code, and write only the receiver's
internal slots, which no location of the model holds, and the receiver's own
`size`, a readonly view the model holds as a number (these members are emitted
as readonly fields taking the collection interface as receiver so calls pass
the receiver directly as slot 0); `{value: scalar, spine: keep}` for `Date`'s
`setTime`; none for
`forEach`, which calls a callback. `new Set` and `new Map` of an array, of a
host collection or of nothing state the empty footprint on their construct
signatures: they read the array or the collection through the host's iterator
and allocate. $`⟦m⟧_\omega`$ drops
`thisArg`, reads a `this` result as the receiver, and reads a declared
iterator result as `Iterator<T>`, which it extends, or, for `Set`'s and
`Map`'s `keys`, `values`, `entries` and `[Symbol.iterator]`, as the native
collection iterator, `Iterator<T>` marked as the built-in one
([loops and spreads](SOURCE-ELABORATION.md#loops-and-spreads-over-iterables)). A property is a readonly
view. A string's own `length` and indices are the calculus's `lenStr` and
`elemStr`, never the prototype's; `s[i]` is `string | undefined`.

#### Weak tables

`WeakMap<K, V>` uses the collection interface overlay, with `get(K): V |
undefined`, `has(K): boolean`, `set(K, V): this`, `delete(K): boolean` and
its readonly standard tag. The declared key bound is retained. All four
state the empty footprint. A lookup may be absent regardless of an earlier
`has`, particularly after alias mutation. `set` returns the receiver.
Only zero-argument `new WeakMap<K, V>()` is admitted, with the empty
footprint; an iterable argument is refused.

The native contract is audited against [ECMA-262](REFERENCES.md#ecma-262):
empty construction allocates the weak table without reading an iterator or
an adder. The four methods check the receiver's internal slots and compare
keys by identity; they perform no key conversion, property read, iteration,
callback, thenable assimilation, constructor lookup or species operation.
Their only mutations affect the table's internal entries. Invalid receivers
throw `TypeError`.

**The empty footprint of `set` and `delete`.** `WeakMap.prototype.set`
([ECMA-262](REFERENCES.md#ecma-262), "WeakMap.prototype.set") requires the receiver's `[[WeakMapData]]`, tests the
key by CanBeHeldWeakly (an object, or a symbol KeyForSymbol finds in no
registry entry, which reads the registry and runs no code), throwing a
`TypeError` otherwise, and replaces the value of the entry whose key is the
same value or appends one; `delete` answers `false` for a key
CanBeHeldWeakly refuses and empties the entry with the key. Neither runs code
nor writes a property of any object. The table is host state: the model holds
a weak map's members and its tag, the members found on its prototype and the
tag a constant, and holds no location for `[[WeakMapData]]`, which no type
states (a weak map has no `size`). So the calls change no location of the
model: the empty footprint. A
lookup gives what its signature states, `V | undefined`, a value the table
held, which met `V` when `set` stored it and meets it in every later world;
no fact of the program relates a lookup to an earlier `set`, so a later `get`
needs nothing the footprint drops. `Map`'s and `Set`'s changes are not alike:
they change the receiver's `size`, a readonly view the model holds, and state
`{this.size: scalar}` (closed bound `{value: scalar, spine: keep}`). The cases
are `weak-map-set-keeps-facts`, `map-set-receiver-size-keeps-facts`,
`invalid-map-set-invalidates-size`, `invalid-map-alias-invalidates-size` and
`invalid-set-add-invalidates-size`. A weak key is an object (including a function) or a
non-registered symbol. `set` throws `TypeError` for every other key;
`get` returns `undefined`, and `has` and `delete` return `false` for such
keys. The overlay retains TypeScript's key parameter, so calls outside
that parameter are refused even where native reads return absence. Its
result types describe normal returns; they do not assert that a call
cannot throw. The ES2022 declaration's key bound admits objects; a
`WeakKey` bound computed over multiple registry members is outside the
indexed-access fragment and is refused.
Weak reachability imposes no collection deadline. A reachable key's entry
persists until explicit deletion or replacement.

These are assumptions about the standard constructor and prototype methods:
no code, including external code, replaces them or wraps them in getters.
The ordinary native receiver's methods obey these contracts; structural
client implementations must establish the stated signatures and effects.
The source boundary excludes forging the standard tag. Lean checks uses of
these assumed signatures; it does not prove the JavaScript implementation
or garbage collection. Declaration collection follows only the constructor
and members used by the source and their type dependencies; the WeakMap
contract introduces no iteration intrinsic or unrelated collection contract.

`ReadonlySet<T>` and `ReadonlyMap<K, V>`, the readers' views of a `Set` and a
`Map`, are read through the same mechanism at the restriction of the
collection's own readers (`forEach` without `thisArg`, `has`, `get`, `size`,
`keys`, `values`, `entries` and `[Symbol.iterator]`, the result of
`[Symbol.iterator]` an `Iterator` and those of `keys`, `values` and
`entries` an `IterableIterator`, each of which the native collection
iterator meets), so that `Set<T>` meets `ReadonlySet<T>` and `Map<K, V>` meets
`ReadonlyMap<K, V>` by width and by the callback's parameter, as `Array`
meets `ReadonlyArray` (`readonly-collection-views`). They state no
`[Symbol.toStringTag]`, so a program's object may meet them: each member
states the effect its declaration does, which is no footprint
(`invalid-readonly-set-has-effect`, run under Node), and a loop or a spread
over one runs the [iterator protocol](SOURCE-ELABORATION.md#the-iterator-protocol).

### Function.prototype.toString

`FunctionProto` is the record of one readonly member, `toString`, read from
TypeScript's `Function` through the overlay (`functionOverlay`), at the
receiver `Function` and the empty footprint:

```math
\mathsf{FunctionProto}=\{\mathsf{toString}:(\mathsf{this}:\mathsf{Function})\Rightarrow_{\emptyset}\mathtt{string}\}
```

[ECMA-262](REFERENCES.md#ecma-262)'s `Function.prototype.toString` returns
a string for a receiver with call code (its source text, or a
`NativeFunction` string) and throws a `TypeError` for any other receiver, an
outcome; it reads no property and calls no code. A function's lookup of
`toString` finds it where the function owns no `toString` and no object along
its prototype chain before `Function.prototype` holds one. The program's
functions meet this by a restriction of the fragment, which refuses each way
a function of the program comes to own `toString`:

- a class's static member named `toString`, a method or a field
  (`invalid-function-own-to-string`, run under Node);
- a key `toString`, or a spread, in the literal of `Object.assign`'s callable
  form, the key as the literal's allocation resolves it: a name, a string,
  or a computed key TypeScript types as that one literal
  (`invalid-function-own-to-string-assign`,
  `invalid-function-own-to-string-computed`, both run under Node);
- a write of `toString` on a receiver TypeScript types as a function, by a
  member name or at a computed key TypeScript types as `"toString"`
  (`invalid-function-to-string-write`,
  `invalid-function-to-string-write-computed`).

A class's static side inherits from its base: a class of the program, which
the first rule covers, or the standard `Error`, whose constructor owns no
`toString`; any other base is refused
([a class extending `Error`](SOURCE-ELABORATION.md#a-class-extending-error)).
`Object.defineProperty` and
`Object.setPrototypeOf` are outside the overlay of library globals. A write
types only at a record contract (`writeCell`), of which a function is no
value; `Object.assign` copying onto a parameter's or a local's function is
refused, as onto an object another reference may hold (observed, not a rule
of its own). External
code's functions are assumed to meet the same ([trust surface](DESIGN.md#trust-surface)).
With both, a member read at `toString` of a value $`x`$ of a function's shape
reads through a fresh object whose prototype is the slot `[[Function.prototype]]`,
at $`\mathsf{FunctionProto}`$, as a primitive's member is read through its
wrapper's prototype:

```math
\frac{x:F\quad F\ \text{a callable, an arrow set or a class value}}
     {x.\mathsf{toString}\ \leadsto\ \mathsf{new}\{\mathtt{[[proto]]}:\mathit{FP}\}.\mathsf{toString}}\ \textsf{function-to-string}
```

A read of `toString` on a union dispatches on each shape, a test `isFun`
selecting this arm (`primitiveArms`); the call passes $`x`$ as the receiver.
`blocker-function-member-read` reads it on an `unknown` a `typeof` test found
a function, and `function-to-string` on a signature type, a class value and a
union with a string.

### Native footprints

A native's **footprint** is the closed footprint its signatures state
([FOOTPRINTS](FOOTPRINTS.md#changes-and-footprints)): for the locations that
existed before a call, the change the call may make to those holding a value
and the one it may make to those holding a spine, an array's or a view spine
(`Footprints.Closed.ofSpines`). Each row's footprint is trusted input
of acceptance; its argument is proved of a model of the specification steps
where the native is modelled, and audited otherwise:

| Native | Footprint | Argument |
| --- | --- | --- |
| `push` | the receiver's spine at `extend` (`receiverExtendFrame`, within the note's Push `{x.spine: grow}`) | its normal frame follows from the growth and the append of the next row (`Effect.callPost_receiverExtendFrame`): the receiver's spine is the one old location they let change, extended at its end, its new cells fresh; the growth of the spine is proved of the specification steps (`Arr.push_grow`, `array_native_post`) |
| `unshift` | the receiver's spine at `grow` and the receiver's element cells at `any` (`field 0 "[]": grow`, `cells 0: any`) | proved of the specification steps: `Arr.unshift_grow`, `array_native_post`; that it changes nothing but its receiver's spine and element cells is audited against [ECMA-262](REFERENCES.md#ecma-262) (`Array.prototype.unshift`) |
| `push` on an array | beside its frame, `receiverGrows`: no old location changes but the receiver's spine, which holds a spine extending it, its old elements at their indices, at most $`2^{32}-1`$ long (`CallEffects.ReceiverGrows`); and the append relation: where the actuals are values, the spine is longer by their number and its element at the old length plus $`j`$ is present and holds the $`j`$-th actual (`CallEffects.ReceiverAppends`) | audited against [ECMA-262](REFERENCES.md#ecma-262), `Array.prototype.push`, under the approved assumption that standard objects are not tampered with: `push` reads `length`, then for each argument performs `Set(O, ToString(len + i), item, true)` and finally `Set(O, "length", len + n, true)`, on the receiver alone; the arguments are passed as they are, with no conversion. On an array an index `len + i` is no own property and neither `Array.prototype` nor `Object.prototype` holds one, so each `Set` defines a new element at a fresh location holding `item` (`Arr.set` at an absent index, `Arr.push`), the spine grows by one and no element below `len` changes; `Set` of `length` to the length it already has changes nothing. A non-extensible receiver or a length past $`2^{32}-1`$ throws (`TypeError`, `RangeError`), so a normal return leaves a spine of at most $`2^{32}-1`$ elements, `len + n` of them; the guarantee is stated of normal returns alone. The append relation is trust approved by the owner on 2026-11-08 |
| `sort` at a comparator within `ε`, `ε` one of the four of the stable set | `{value: any, spine: grow}` | one signature per such `ε`: proved of the specification steps, the snapshot then the writeback grow the receiver's spine over the whole call when the comparator keeps its locations among the entry's and fresh ones, which `ε` states (`sort_grow`); beside the comparator's calls it reads the length and the present elements, data properties, converts the comparator's numeric answer, and changes only its receiver's spine and element contents (audited) |
| `sort` at any other comparator, and at `undefined` | none stated | another comparator is client code that may change any spine (`invalid-sort-comparator-shrink`, run under Node); the conversion signature states no footprint |
| `pop`, `shift`, `reverse`, `splice` | the receiver's element cells at `any`, the receiver's spine at `any`, and `spineWithin` on the receiver (`cells 0: any`, `receiverSpine`) | each changes only its receiver's spine (which may lose a present index, controls in `FootprintControls.lean`, while keeping all element locations among its entry locations and fresh allocations, proved of the specification steps via `Arr.Within`) and its receiver's element cells (audited against [ECMA-262](REFERENCES.md#ecma-262), `Array.prototype.{pop,shift,reverse,splice}`) |
| `filter`, `map`, `flatMap`, `flat`, `slice`, `splice`, a string's `split` | a fresh result, beside the rows' footprints | each allocates its result by ordinary construction, a spine no earlier heap held (audited) |
| `slice()` at a receiver of presence $`p`$ | the empty footprint, a fresh result of presence $`p`$ and the receiver's length | the [array slice copy](#array-slice-copy) (audited) |
| `map` at a dense receiver and a callback within `ε`, `ε` one of the four of the stable set | `ε` | one signature per such `ε`, with a dense result (`map_rely`); `map` reads its receiver and allocates its result (audited) |
| `map` at any receiver and any callback | `{value: any, spine: any}` | the unrestricted signature, with a result that may hold holes |
| `every` at a guard within the empty footprint promising `R`'s type, `R` one of `string`, `number`, `boolean` | the empty footprint, and on a `true` result every present element of the receiver of kind `R` (`elements R`) | `every` reads the length once, tests presence and calls the guard with each present element, answering `false` at the first falsy answer; the guard changes no location, so the spine and each element keep their contents through the call, and a guard's answer is a Boolean, so `true` follows only from `true` at every visit, which leaves that element in `R` ([ECMA-262](REFERENCES.md#ecma-262), `Array.prototype.every`; audited) |
| `map` at a callback within the empty footprint taking `R`'s type, its receiver's present elements of kind `R` at the call (`requires R`), at a dense receiver and at any receiver | the empty footprint, a fresh result, dense at a dense receiver | the callback changes no location, so the fact holds at every visit (`elems_rely`) and each element `map` passes is in `R`; `map` skips a hole and leaves it in its result, built by ordinary construction ([ECMA-262](REFERENCES.md#ecma-262), `Array.prototype.map`; audited) |
| a global, sticky or conservative native regex's `exec`, `test`, `[Symbol.match]` and `[Symbol.replace]` at a string (and `%String:match%`, `%String:replace%`, `%String:replaceAll%` dispatching to one) | `{this.lastIndex: scalar}` / `{arg1.lastIndex: scalar}` (closed bound `{value: scalar, spine: keep}`) | they write only the regex's own `lastIndex`, a number, and no other field, object or spine; Annex-B legacy static properties (`RegExp.$1`, etc.) are unexposed by the model ([ECMA-262](REFERENCES.md#ecma-262), `RegExpBuiltinExec`, `RegExp.prototype.test`, `RegExp.prototype[@@match]`, `RegExp.prototype[@@replace]`; audited). Trust refined on 2026-11-27 and 2026-12-02, for the owner's review (`regexp-test-stateless-framing`; `invalid-regexp-test-global-mutates`, run under Node) |
| a native regex's other members; a regex neither global nor sticky's `exec`, `test`, `[Symbol.match]` at a string and `[Symbol.replace]` at a string and a string replacement | the empty footprint | they write nothing (audited) |
| a native regex's `[Symbol.replace]` at a replacement callback within `{value: any, spine: keep}`, the regex a literal written at the call | `{value: any, spine: keep}` | audited against [ECMA-262](REFERENCES.md#ecma-262), `RegExp.prototype[@@replace]` with a function `replaceValue`: beside the callback's calls it reads the fresh literal's flags, writes its `lastIndex`, an own data property holding a number, runs `RegExpBuiltinExec`, allocates the match results and the arguments it passes, and converts each callback result, a string, by `ToString`, which runs no code; the callback is called within the footprint its type states. Trust added on 2026-11-08, for the owner's review (`regexp-replace-callback-keeps-lengths`; `invalid-regexp-replace-callback-pops`, run under Node) |
| a native regex's `[Symbol.replace]` at any other replacement callback, the regex a literal written at the call | none stated | it calls the callback, client code (`invalid-regexp-replace-callback-effect`) |
| `%Dispatch:replace%` | its target member's footprint | one signature per closed footprint (audited, as its target's) |
| `%Iterate%` over an array; its step, called with the iterator as its receiver | the empty footprint, its result a fresh object (`freshObject`); the empty footprint on every location but the receiver's own (`receiverFields`), which may change their values | creating the iterator runs no client code; the iterator is a fresh object holding its internal state (the array, the next index and whether it is done) at its own locations, none an array spine; a step reads the array's current length and the element at the index, which runs no client code on an array of the program (no proxy, an element a data property, `Array.prototype` standard: the [trust surface](DESIGN.md#trust-surface)'s rows), writes only that state, and allocates what it yields (audited against [ECMA-262](REFERENCES.md#ecma-262)'s array iterator objects) |
| `%Iterate:String%`, `%Iterate:Set%`, `%Iterate:Map%`, `%Iterate:Segments%`, and a union iteration whose kinds are all among these and `%Iterate%`; their steps, called with the iterator as receiver | the empty footprint, its result a fresh object (`freshObject`); the empty footprint on every location but the receiver's own (`receiverFields`), which may change their values | each `GetIterator` allocates a fresh host iterator (`CreateStringIterator`, `Set.prototype.values` / `CreateSetIterator`, `Map.prototype.entries` / `CreateMapIterator`, `CreateSegmentIterator`, and `CreateArrayIterator`, under the [native collection view assumption](#collections-passing-instanceof) for `Set` and `Map`) without running client code; each step reads the iterable, updates only the iterator's own internal state, and allocates what it yields, leaving every other location unchanged (audited against [ECMA-262](REFERENCES.md#ecma-262) and [ECMA-402](REFERENCES.md#ecma-402)) |
| `%Iterate:Iterator%`, `%Iterate:RegExpString%`, a union iteration containing either, and a spread form `%Spread:K%`; their steps | the empty footprint; `{value: any, spine: keep}`; `{value: any, spine: keep}` | `%IteratorPrototype%[Symbol.iterator]` returns the existing iterator rather than a fresh object, and `%RegExpStringIteratorPrototype%.next` updates its private clone's `lastIndex`; they run no client code and write only iterator positions and the clone's `lastIndex`, each a number, allocating what they yield (audited) |
| `Math.max`, `Math.min`, `String.fromCodePoint`, `String.fromCharCode` at primitives | the empty footprint | they convert primitives, which runs no code, and allocate only their result (audited) |
| `forEach`, `every`, `some`, `filter`, `find`, `findIndex`, `flatMap`, and `reduce`, `reduceRight` with an initial value, at a callback within `ε` | `ε` | one signature per closed footprint; beside the callback each reads the receiver and allocates only its result (audited) |
| `new Set`, `new Map`, `new WeakMap` (zero-argument), `new RegExp` of strings, and `new TypedArray` of a length or number array | the empty footprint, its result a fresh object (`freshObject`) | they read their array/collection/string inputs without client code and allocate a fresh host instance whose own locations did not exist before the call ([ECMA-262](REFERENCES.md#ecma-262); audited) |
| `Set` and `Map` `add`, `set`, `delete`, `clear` | `{this.size: scalar}` (closed bound `{value: scalar, spine: keep}`) | they compare keys by SameValueZero, run no code, and write only the receiver's internal slots, which no location of the model holds, and the receiver's own `size`, a location holding a number, which they set to the number of entries (ECMA-262, `Map.prototype.set`, `Set.prototype.add`, `get Map.prototype.size`): no other field, object or spine changes (audited) |
| `Date` `setTime` | `{value: scalar, spine: keep}` | takes a number, runs no code, and writes only the receiver's internal time value, which no location of the model holds (ECMA-262, `Date.prototype.setTime`): no location holding an object or a spine changes (audited) |

#### Natives preserving the public heap

A location is **confined** when it belongs to a module's private state (the
`@state` region, [footprints](FOOTPRINTS.md)), and a value is **public** when
no confined location is reachable from it. A call effect may state two
guarantees about confinement beside its footprint:

- `preservesPublic`: when the receiver and every argument are public, the
  call stores no reference to a confined location into a public location
  and returns a public value.
- `publicResult`: the returned value is public, whatever the arguments.

A caller keeps a slot's "public" knowledge across a call only where the
callee states one of them. A function of the program states
`preservesPublic` only where its body is checked to establish it, step by
step and at every return. A native states it by its contract. Each such
contract is trusted input to acceptance, audited against the specification
below. Each native reads its inputs, allocates only what it returns, and
writes only its receiver's own state, so it can store no confined reference
into a public location; the result is public because it is fresh, or because
it is a value read from a public input.

| Native | Guarantee | Argument |
| --- | --- | --- |
| `pop`, `shift`, `reverse`, `splice` (`receiverSpineEffect`); `push`; `unshift` | `preservesPublic` | each writes only its receiver's spine and element cells, with values that are its arguments or elements of the receiver, all public by the premise ([ECMA-262](REFERENCES.md#ecma-262), `Array.prototype.{pop,shift,reverse,splice,push,unshift}`; audited) |
| `slice` | `preservesPublic` | allocates its result, a shallow copy of a public receiver's elements (`Array.prototype.slice`; audited) |
| `new Array(n).fill(v)` (`%ArrayFilled%`) | `preservesPublic` | allocates an array of `n` copies of `v`, public by the premise (`Array`, `Array.prototype.fill`; audited) |
| an array's element read (`%ElementAt%`, at an index below the length) | `preservesPublic` | writes nothing and returns an element of a public array, which is public |
| `Set` and `Map` `add`, `set`, `delete`, `clear` (`changesSize`); `WeakMap` `get`, `has`, `set`, `delete` | `preservesPublic` | they write only the receiver's internal slots and its `size`, a number, storing arguments that are public by the premise; a `WeakMap` read returns a value the public receiver holds (ECMA-262 `Map.prototype`, `Set.prototype`, `WeakMap.prototype`; audited) |
| `%Iterate%` and `%Iterate:String%`, `%Iterate:Set%`, `%Iterate:Map%`, `%Iterate:Segments%`, with their steps | `preservesPublic`, beside `freshObject` / `receiverFields` | each allocates a fresh iterator holding the public iterable; a step writes only that iterator's state and yields an element of the iterable or a fresh pair of them ([native footprints](#native-footprints); audited) |
| `new Set`, `new Map`, `new WeakMap`, `new TypedArray` of a length or a number array, `new OffscreenCanvas`, `Intl.Segmenter` and its `segment` | `preservesPublic`, beside `freshObject` | each allocates a fresh host object from public inputs (ECMA-262, ECMA-402, WHATWG HTML; audited) |
| a typed array's element write (`%ByteSet%`), `fill`, `copyWithin`, `set` (`%ByteFill%`, `%ByteCopyWithin%`, `%ByteCopy%`) | `preservesPublic` | each writes numbers into its receiver's buffer, which holds no reference (`%TypedArray%.prototype.{fill,copyWithin,set}`, TypedArraySetElement; audited) |
| a canvas context's `measureText`, an element's `getBoundingClientRect`, a canvas's `getContext("2d")` | `preservesPublic` (`freshObject` for the first two) | each returns a fresh host object or the canvas's own context, and writes no location of the model (WHATWG HTML, CSSOM View; audited) |
| `document.createElement("canvas")`, `document.createElement("span")` | `preservesPublic`, `publicResult`, `freshObject` | a fresh element no module's state holds (WHATWG DOM; audited) |
| a native regex's `exec`, `test`, `[Symbol.match]`, `[Symbol.replace]` and the members dispatching to them | `publicResult` | each returns a fresh match array or a primitive, beside writing its regex's `lastIndex`, a number (as [above](#native-footprints); audited) |

The `[Symbol.iterator]`, `keys`, `values`, and `entries` members of `Set` and
`Map`, and `Map`'s `get` and `has`, state the empty effect alone: a `for...of`
reaches `Set` and `Map` iteration through `%Iterate:Set%` and `%Iterate:Map%`
above, and `ReadonlyMap` shares `Map`'s host-relative read members.


#### Map result length

`Array.prototype.map` reads its receiver's length before invoking a callback
and allocates its result at that captured length. It writes only indices
below that length. Ordinary construction excludes a custom constructor or
species, and the callback cannot reach the result while it is being built.
A callback preserving every array spine therefore gives
$`|\mathrm{result}|=|\mathrm{receiver}|`$ at return. A callback growing
spines gives $`|\mathrm{result}|\le|\mathrm{receiver}|`$ instead. These
are the postconditions of the existing signatures with `keep` and `grow`
spine footprints, respectively; unrestricted callbacks state neither
relation ([ECMA-262](REFERENCES.md#ecma-262), `Array.prototype.map`; audited).
Each is consumed by the proved
[call-ensures rule](ARITHMETIC.md#postconditions). The density contract
continues to depend on the receiver and callback as the
[native footprints](#native-footprints) specify.

#### The note's library functions

The contracts of the library functions the note *Tolerant frames* states
(§6, "Library functions"), each assumed of the declaration the pass reads
it from: an entry of the prototype overlay (`tools/array-prototype.mts`)
or the typed arrays' construction form (`viewOfLength`,
`tools/library-globals.mts`, [the standard library's typed
arrays](#the-standard-librarys-typed-arrays)). Each has the empty effect on
its normal exit, and the construction allocates its result; where the Lean
model of UTF-16 strings proves a contract's arithmetic, its comment names
the lemmas. The sections below state each contract's audit:

<!-- generated: library-rules -->
<!-- Verification.ArithmeticRules.charCodeAt, assumed of String.prototype.charCodeAt; the Lean model proves Verification.StringPostconditions.unit_bound, Verification.StringPostconditions.code_unit_safe -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{strLength}(s)}
     {K\vdash r\leftarrow s.\mathtt{charCodeAt}(i)\dashv \mathrm{int}(r),\ 0\le r\le 2^{16}-1}
     \ \textsf{Char-Code-At}\quad s:\mathit{String},\ i:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.codePointAt, assumed of String.prototype.codePointAt -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{strLength}(s)}
     {K\vdash r\leftarrow s.\mathtt{codePointAt}(i)\dashv \mathrm{int}(r),\ 0\le r\le \mathtt{0x10FFFF}}
     \ \textsf{Code-Point-At}\quad s:\mathit{String},\ i:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.codePointPair, assumed of String.prototype.codePointAt -->

```math
\frac{\mathrm{int}(i)\quad K\vdash 0\le i<\mathrm{strLength}(s)}
     {K\vdash r\leftarrow s.\mathtt{codePointAt}(i)\dashv \mathrm{int}(r),\ 2^{16}\le r\Rightarrow i+2\le \mathrm{strLength}(s)}
     \ \textsf{Code-Point-At}\quad s:\mathit{String},\ i:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.indexOf, assumed of String.prototype.indexOf, String.prototype.lastIndexOf; the Lean model proves Verification.StringPostconditions.search_bounds -->

```math
\frac{}
     {K\vdash r\leftarrow s.\mathtt{indexOf}(u),\ s.\mathtt{lastIndexOf}(u)\dashv \mathrm{int}(r),\ -1\le r\le \mathrm{strLength}(s)}
     \ \textsf{Index-Of}\quad s,u:\mathit{String}
```

<!-- Verification.ArithmeticRules.indexOfNonempty, assumed of String.prototype.indexOf, String.prototype.lastIndexOf; the Lean model proves Verification.StringPostconditions.search_bounds -->

```math
\frac{K\vdash 1\le \mathrm{strLength}(u)}
     {K\vdash r\leftarrow s.\mathtt{indexOf}(u),\ s.\mathtt{lastIndexOf}(u)\dashv \mathrm{int}(r),\ r<\mathrm{strLength}(s)}
     \ \textsf{Index-Of}\quad s,u:\mathit{String}
```

<!-- Verification.ArithmeticRules.slice, assumed of String.prototype.slice; the Lean model proves Verification.StringPostconditions.slice_length -->

```math
\frac{\mathrm{int}(a)\quad \mathrm{int}(b)\quad K\vdash 0\le a\le b\le \mathrm{strLength}(s)}
     {K\vdash r\leftarrow s.\mathtt{slice}(a, b)\dashv \mathrm{strLength}(r)=b-a}
     \ \textsf{Slice}\quad s:\mathit{String},\ a,b:\mathit{SafeInt}
```

<!-- Verification.ArithmeticRules.arrayIndexOf, assumed of Array.prototype.indexOf -->

```math
\frac{}
     {K\vdash r\leftarrow \mathit{xs}.\mathtt{indexOf}(v)\dashv \mathrm{int}(r),\ -1\le r<|\mathit{xs}|}
     \ \textsf{Array-Index-Of}\quad \mathit{xs}:\mathit{Array},\ v:\mathit{Value}
```

<!-- Verification.ArithmeticRules.newView, assumed of viewOfLength -->

```math
\frac{K\vdash 0\le n}
     {K\vdash r\leftarrow \mathtt{new}\ C(n)\dashv \mathrm{view}(r)=n}
     \ \textsf{New-View}\quad n:\mathit{Num}
```
<!-- end generated: library-rules -->

#### Array search bounds

`Array.prototype.indexOf` returns a safe integer $`r`$ with
$`-1 \le r < |x|`$, where $`x`$ is its receiver. Its postcondition states
both bounds. ECMA-262's search captures the length, converts the numeric
`fromIndex` without client code, and compares elements by strict equality,
which invokes no conversion. Ordinary array reads invoke no getters under
the array contract, so the receiver retains that length throughout the
search. An unsuccessful search, including one of an empty array, returns
$`-1`$ ([ECMA-262](REFERENCES.md#ecma-262), `Array.prototype.indexOf`; audited).
The postcondition is consumed by the proved
[call-ensures rule](ARITHMETIC.md#postconditions).

#### Array slice copy

`Array.prototype.slice()`, called with no arguments, copies its receiver
$`x`$: it reads the length once, then for each index below it tests
presence and, where present, reads the element and defines it at that
index of a fresh array of that length, which it returns
([ECMA-262](REFERENCES.md#ecma-262), `Array.prototype.slice`; audited).
Under ordinary construction (no own `constructor`, the standard species,
the [trust surface](DESIGN.md#trust-surface)'s rows) the result is a new
array; the indices are no arguments, so no conversion runs, and element
reads of an array run no getters under the array contract, so the call
runs no client code and its receiver keeps its contents throughout. Its
signatures are stated per receiver presence: at a receiver of presence
$`p`$ the result has presence $`p`$ (a hole of $`x`$ is a hole of the
result), the receiver's element type (each present element is $`x`$'s own
value, a shallow copy), a fresh spine and $`|\mathrm{result}|=|x|`$, with
the empty effect on its normal exit. Called with arguments it copies a
range, its result fresh and readable. The postcondition is consumed by the
proved [call-ensures rule](ARITHMETIC.md#postconditions)
(`array-slice-copy`; `invalid-array-slice-sparse-hole` and
`invalid-array-slice-lookalike`, run under Node).

#### `codePointAt` of a string

`String.prototype.codePointAt(pos)` of a string primitive at a number runs no
code: RequireObjectCoercible and ToString of a string return it, and
ToIntegerOrInfinity of a number converts it without a call
([ECMA-262](REFERENCES.md#ecma-262), `String.prototype.codePointAt`). It
answers `undefined` where the integer is negative or at least the string's
length, and otherwise CodePointAt's code point at that position: the code
unit there, unless it is a leading surrogate whose next position, inside
the string, holds a trailing one, where it is the pair's code point,
between `0x10000` and `0x10FFFF`. The overlay states, beside the declared
form, the form at a safe integer $`i`$ with $`0\le i<\mathrm{strLength}(s)`$,
which is its own ToIntegerOrInfinity: a number, a safe integer
$`0\le r\le\mathtt{0x10FFFF}`$ with
$`r\le\mathtt{0xFFFF}+2^{20}(\mathrm{strLength}(s)-i-1)`$, since a code point past
`0xFFFF` takes positions $`i`$ and $`i+1`$ ([code points](EXPRESSION-TYPING.md#code-points)).
The model's string is a sequence of scalar values, its UTF-16 code units the
JavaScript string's but where a lone surrogate reads as U+FFFD
([strings](SEMANTICS.md#operational-language)); the contract states only
the length, which both share, and bounds on the result, which hold of both.

#### String method postconditions

The primitive receiver and the string or numeric actuals of these signatures
run no client conversion callbacks. RequireObjectCoercible and ToString return
the receiver string; numeric ToIntegerOrInfinity performs no property lookup.
The prototype methods are standard under the [trust surface](DESIGN.md#trust-surface).
The audits use [ECMA-262](REFERENCES.md#ecma-262)'s corresponding String.prototype
algorithms. Each postcondition concerns normal return; allocation failure may throw.

- `charCodeAt(i)` at a safe integer with $`0\le i<\mathrm{strLength}(s)`$
  returns a **safe integer** $`r`$ with $`0\le r\le65535`$. Its general signature
  returns `number`, including NaN. NaN passes both `r < 0` and `r > 65535`
  tests without making the result an integer. `code_unit_safe` in
  `Semantics/Footprints/StringPostconditions.lean` proves the range and exact numeric
  representation of a UTF-16 unit in the model.
- `slice(a,b)` at safe integers with
  $`0\le a\le b\le\mathrm{strLength}(s)`$ returns a string of length $`b-a`$.
  These arguments are unchanged by conversion and clamping. `slice_length`
  proves the length of the selected UTF-16 subsequence. A boundary through a
  surrogate pair produces a lone surrogate in JavaScript; the model's
  replacement character occupies the same single code unit. The host
  correspondence asserts this length, not scalar-value equality.
- `indexOf` and `lastIndexOf` at a string needle and an optional numeric
  position return a safe integer $`-1\le r\le\mathrm{strLength}(s)`$.
  At a needle with positive length, a second signature gives the strict
  upper bound. An empty needle may return the length: `"a".lastIndexOf("") === 1`.
  `search_bounds` proves the inclusive bounds from failure or a matching
  substring's start. Position conversion and clamping, including NaN and
  infinities, preserve that conclusion. No RegExp protocol is consulted.

These native results are audited host contracts, consumed by the proved
call-postcondition rule. The arithmetic lemmas do not prove a native engine's
implementation. String addition has operational semantics in the model:
`IndexWrites.linearAtoms_holds` proves the exact sum of the operands' UTF-16
lengths on normal return for two string slots. The overflow outcome is a throw.

The regex split contract's shape records captures and flags, without a
nonempty-match condition. Its result therefore retains the general dense
array contract; a nonempty prefix requires a further audited shape condition
and a nonzero converted limit.

**A non-empty `split`.** `String.prototype.split` with a non-empty string
separator and no limit returns at least one element: the separator is no
`RegExp`, so no `[Symbol.split]` runs, and ECMA-262's `split` returns `[S]`
where the separator does not occur, so `"".split("\n")` is `[""]`
([ECMA-262](REFERENCES.md#ecma-262), `String.prototype.split`). It returns
`[]` in two cases only: a limit whose `ToUint32` is `0`, and an empty
receiver with an empty separator (`"".split("")`). The overlay states, beside
the general form, one further form ([prototype contracts](#prototype-contracts),
the forms of a member without binders being their intersection), whose
separator is the union $`\Lambda`$ of the non-empty string literals written in
the separators of the source's `split` calls that pass no limit
(`splitSeparators`), and whose result is the tuple of one required position
and a rest, the representation the fragment has for an array with a known
prefix (a position read at its index is its type, `elemReadPlan`):

```math
\mathtt{split}\colon(\Lambda)\Rightarrow[\mathtt{string},\ \ldots\mathtt{string}]
\qquad \Lambda=\lambda_1\mid\cdots\mid\lambda_n,\ \text{each}\ \lambda_i\ \text{a string literal other than}\ \texttt{""}
```

The form holds at any union of non-empty separators; which literals are
collected bounds only which calls it serves. A call of a string's `split`,
its receiver's type deciding as for a primitive's prototype, collects the
array prototype its result's members need; a structural `split` does not
(`tests/trusted-inputs.mts`). Its result's spine contract has
a required position, which forbids a removal, so the walk types a call at
the overloads without a required result position where a later statement
aliases the unannotated constant holding its result, returns it to a
mutable general array contract, or calls a member that
mutates it (`Synthesis.generalArrayUse`, `generalArrayCallee`), a result
held at an annotation is read at it, and the pass checks whichever form a
call is typed at (`split-non-empty`'s `popped`, `aliasShrunk` and
`annotated`; `split-non-empty-returned`). It has no limit parameter, so a
call passing a limit takes the general form: a limit is not stated, since a
numeric literal of at least `1` does not exclude `[]`, `ToUint32` reducing it
modulo $`2^{32}`$ (`split(",", 4294967296)` is `[]`). A `RegExp` separator
keeps the general form: an empty receiver and a pattern matching the empty
string give `[]`. The form states the same footprint and fresh result as the
general one (audited). Controls: `split-non-empty` (a literal and a union of
literals, a conditional's arm, results popped, aliased and annotated),
`invalid-split-empty-separator`, `invalid-split-limit` (beside a stated form
for the same separator), `invalid-split-string-separator`,
`invalid-split-alias-shrink`, `invalid-split-element-write`, each with a Node
run.

What is proved and what is audited:

- **Proved** in the model, of the array mutators' specification steps
  (`Set` of an index, `Delete`, a length change, in the order ECMA-262 gives
  them; `lean/Verification/Semantics/Framing/FootprintNatives.lean`), and read by no
  acceptance theorem: a native signature's footprint enters acceptance as
  stated, and these lemmas are the argument for stating it
  ([native footprints from their steps](drafts/native-footprints-from-steps.md)
  makes them part of acceptance): `push` and `unshift` of a spine shorter
  than $`2^{32}-1`$ (at that length they throw a `RangeError`), a longer
  length of at most $`2^{32}-1`$ and `sort` over the whole call, at a
  comparator whose own spine changes are within `grow`, change the spine by
  `grow` (`Arr.push_grow`, `Arr.unshift_grow`, `Arr.setLength_grow`,
  `sort_grow`);
  `pop`, `shift`, `reverse` of a spine with a hole and a shorter length do
  not (controls in `Tests/FootprintControls.lean`). `array_native_post`
  turns a spine change by `grow`, with element contents the only other old
  locations changed, into the footprint's postcondition. `map_rely` proves
  `map`'s density below its captured length at every presence test from
  callbacks within the stable set ([FOOTPRINTS](FOOTPRINTS.md#the-stable-set-for-density)).
- **Audited** for every row: that the native changes no old location beyond
  its footprint; for an array mutator, that it changes nothing but its spine
  and element contents, and for `map`, that it tests presence only between
  callbacks. These are host assumptions, with the Node runs of
  `tests/node-runs.mts` as their counterexample controls: each removing
  mutator in a `map` callback leaves a hole and each growing one none; a
  regex literal is fresh at each evaluation, and a shared global regex keeps
  `lastIndex`; a `Map` written by a callback holds what it wrote.

## Library globals

**Audited against:** TypeScript 7.0.2's standard library and `@types/node`
22.20.2 and 22.10.7 (`tools/package.json`,
`pipeline/library-project/package.json`); host behaviour observed under Node 25.2.1
(2026-10-19) and Node 26.13.0 (2026-11-05).

The overlay files (`library-globals.mts` here, `library-modules.mts` for
[library modules](#library-modules), `array-prototype.mts` for
[prototype contracts](#prototype-contracts)) restate this review in a
comment beside each entry; the catalogue owns it, and each file's header
cites the section it implements.

### The overlay

A standard library global is read only through the reviewed overlay
(`library-globals.mts`), one entry per signature, with exactly the
declaration text it was reviewed against. With $`s`$ a selected signature,
$`\Omega`$ the overlay and $`\omega`$ an entry:

```math
\frac{\mathit{lib}(x)\quad \omega\in\Omega\quad
      \omega.\mathit{global}=x\quad \omega.\mathit{text}=\mathsf{text}(s)\quad
      \omega\ \text{admits}\ (i, S)}
     {⟦s⟧_\Omega=⟦s⟧\bigl[\,p_i:=S\,\bigr]}\ \textsf{library-global}
```

and an entry without `admit` reads $`s`$ as declared. Replacing a parameter by
a subset gives a supertype of the declared signature. An entry may state the
signature the host meets (`stated`), for a construct signature, a method (a
scheme over its binders, host-relative) or a property (its type the result):

```math
\frac{\mathit{lib}(x)\quad \omega\in\Omega\quad \omega.\mathit{global}=x\quad
      \omega.\mathit{text}=\mathsf{text}(s)\quad
      \omega.\mathit{stated}=\forall\vec X.\ \mathsf{new}(\vec P)\Rightarrow R\quad
      |\vec a|\le|\vec P|\ \text{for each}\ \mathsf{new}\ x(\vec a)\ \text{selecting}\ s}
     {⟦s⟧_\Omega=\forall\vec X.\ \mathsf{new}(\vec P)\Rightarrow R}\ \textsf{library-construct}
```

**Several stated forms of one declaration.** TypeScript resolves
`new Set("∀∃λΛμ")` to `new <T>(iterable?: Iterable<T> | null): Set<T>`. One
stated form cannot cover both an array and a string: a parameter
`readonly T[] | string` with result `Set<T>` is false at `T := number`, and
`Iterable<T>` admits client iterators, which run code. An entry may state a
list of forms, each a signature the host meets, under the entry's binders,
a form naming none of them included:

```math
\frac{\omega.\mathit{stated}=[\forall\vec X.\ \mathsf{new}(\vec P_1)\Rightarrow R_1,\ \ldots,\ \forall\vec X.\ \mathsf{new}(\vec P_n)\Rightarrow R_n]\quad n\ge 1}
     {⟦s⟧_\Omega=\forall\vec X.\ \bigwedge_i\ \mathsf{new}(\vec P_i)\Rightarrow R_i}\ \textsf{library-construct-forms}
```

The value is a construct scheme with $`n`$ signatures, which every instance
meets, as a native method's overloads are (`map`'s forms). `new` selects one
per call: the construction rule requires the selected signature to be a
member of the callee's with each argument's premise checked
(`ProgramCertificates`, `construct`); no selection is accepted without them.
`Set`'s iterable overload states `new <T>(values?: readonly T[] | null):
Set<T>` and `new (values: string): Set<string>`, both at the empty footprint:
the host iterates a string by its own iterator, which runs no client code
(the assumption `%Iterate:String%` makes). It states a third form, `new
<T>(values: NativeSetView<T>): Set<T>`, and a fourth form, `new <T>(values:
readonly T[] | NativeSetView<T>): Set<T>`. Its array arm uses the array
contract of the first form, so a union of arrays and host sets fixes one
element type (`blocker-census-set-copy`). `Map`'s iterable overload
states, beside its array of pairs, `new <K, V>(entries: NativeMapView<K, V>):
Map<K, V>` and `new <K, V>(entries: NativeMapView<K, V> | undefined): Map<K, V>`.
For `undefined`, [ECMA-262's Map constructor](REFERENCES.md#ecma-262)
allocates an empty map and returns before reading its `set` member or
obtaining an iterator. This result meets every key and value contract and
preserves existing values and spines. The present-input form retains its
own signature for inference. `blocker-next-optional-native-map-copy` checks
the optional form with explicit key and value arguments.
The host arms take a collection's reading view, which a
`Set<T>` and a `Map<K, V>` meet, at the empty footprint. The construction
gets the argument's
`[Symbol.iterator]`, the host's collection iterator by the assumption
`%Iterate:Set%` and `%Iterate:Map%` make of a value at the view, and steps it
with the host's `next`, which runs no client code; a `Map`'s iterator yields a
fresh `[key, value]` array per entry, whose `0` and `1` are own data elements,
so reading them runs no getter. It adds each element by `Set.prototype.add`, or
sets each entry by `Map.prototype.set`, which it gets from the fresh
collection, whose prototype is the untampered standard one, and which writes
only that collection. A `ReadonlySet` or `ReadonlyMap` meets no view: any
object with the readers meets it, and its iterator, and a `Map` entry's
getters, are client code (`invalid-set-from-readonly-set`,
`invalid-map-from-readonly-map`, run under Node). Every form keeps its parameters,
result, effect and binder substitution. The declaration's text matches the
reviewed one exactly; every form is decoded, and an empty or malformed list,
or an unsupported combination of binders, is refused, never an arm dropped
(`set-string-construction`, `blocker-collection-from-iterable`; `invalid-set-string-at-number`,
`invalid-set-iterator-construction`, `invalid-set-excess-arguments`).

An entry may read a call signature as the global's construct (`construct`),
where the host's call runs the construct's steps: `Error(m)` called takes the
error constructor itself as its new target (ECMA-262, "Error ( message [ ,
options ] )"). The call is written as the construct, and its statement joins
the global's construct signatures:

```math
\frac{\mathit{lib}(x)\quad \omega\in\Omega\quad
      \omega=(x,\ \cdot,\ \mathsf{text}(s),\ \mathsf{construct},\ \mathsf{stated}\ \forall\vec X.\ (\vec P)\Rightarrow R)\quad
      |\vec a|\le|\vec P|\ \text{for each}\ x(\vec a)\ \text{selecting}\ s}
     {⟦x(\vec e)⟧=\mathsf{new}\ x(⟦\vec e⟧)\qquad ⟦s⟧_\Omega=\forall\vec X.\ \mathsf{new}(\vec P)\Rightarrow R}\ \textsf{library-call-construct}
```

```math
\frac{\mathit{lib}(x)\quad \omega\in\Omega\quad \omega=(x,\ m,\ \mathsf{text}(s),\ \mathsf{stated}\ \forall\vec X.\ (\vec P)\Rightarrow R)\quad
      |\vec a|\le|\vec P|\ \text{for each}\ x.m(\vec a)\ \text{selecting}\ s}
     {⟦s⟧_\Omega=\forall\vec X.\ (\mathsf{this}:\mathsf{self},\ \vec P)\Rightarrow R}\ \textsf{library-stated}
```

A statement may end in a rest whose element $`E`$ every further argument
meets, a spread's elements included, and may state a call signature of the
global, read at each call $`x(\vec a)`$ as a member's is:

```math
\frac{\mathit{lib}(x)\quad \omega\in\Omega\quad \omega=(x,\ m,\ \mathsf{text}(s),\ \mathsf{stated}\ (\vec P,\ \ldots E)\Rightarrow R)\quad
      \text{no spread among the first}\ |\vec P|\ \text{actuals of each}\ x.m(\vec a)}
     {⟦s⟧_\Omega=(\mathsf{this}:\mathsf{self},\ \vec P,\ \ldots E)\Rightarrow R}\ \textsf{library-stated-rest}
```

A standard library global is read as a value only where the overlay marks
each of its call signatures for one (`value`): whoever receives the value may
call it with any receiver and any arguments its type admits, so the entry
states what the host does at every one of them.

```math
\frac{\mathit{lib}(x)\quad x\ \text{read as a value}\quad
      \forall s\in\mathsf{calls}_I.\ \exists\omega\in\Omega.\ \omega=(x,\ \cdot,\ \mathsf{text}(s),\ \mathsf{value})}
     {\Gamma(x)=⟦\mathsf{sel}_{M,O,\mathsf{calls}_I}(I)⟧_\Omega}\ \textsf{library-value}
```

An entry may state that its signature preserves the input heap
(`effect`), where a call at the parameters the signature states runs no
client code and writes no location it did not allocate:

```math
\frac{⟦s⟧_\Omega=\forall\vec X.\ (\vec P)\Rightarrow R\quad \omega.\mathit{effect}=\emptyset}
     {⟦s⟧_\Omega=\forall\vec X.\ (\vec P)\Rightarrow_{\emptyset} R}\ \textsf{library-effect}
```

`String`, `Number` and `BigInt` of a primitive, `Number.isFinite`, `Number.isInteger`,
`Number.isSafeInteger`, `Number.isNaN`, `Object.is` and `Boolean` state it: each converts
only a primitive, or nothing, and reads and writes no location
(`library-preserving-callback`, `library-preserving-tests`). An object
argument, whose conversion runs its methods, is outside the stated
parameter (`invalid-number-object`). `Object.keys` of an object, and the
generic `Object.values` and `Object.entries` of a dictionary, state it too:
each lists the object's own keys, which runs no code (no object is a proxy),
reads a dictionary's values, which are data properties by the
[caller contract](DESIGN.md#trust-surface) and the fragment's own objects
alike, a dictionary being no host object, and writes only the arrays it
allocates (`library-preserving-reflection`). `Object.keys` reads no value
at all. The overloads at `{}` read the values of keys the object's type
need not state, by [[Get]], and state no preservation
(`object-entries-sparse`, `invalid-object-entries-preserving`).

`Number.isSafeInteger(x)` also states its argument a safe integer where it
answers other than `false`, the guarded fact at its return's positions (0
the result, 2 the argument):

```math
\mathtt{Number.isSafeInteger}:(\mathtt{unknown})\Rightarrow_{\emptyset}^{\mathsf{ensures}\ 0=\mathtt{false}\ \lor\ \mathrm{int}(2)}\mathtt{boolean}
```

It is assumed of the host: ECMA-262's `Number.isSafeInteger` answers `true`
exactly of a number that is an integer $`n`$ with $`|n|\le 2^{53}-1`$, both
zeros included, which is $`\mathrm{int}`$'s meaning
(`SafeIntegers.safeIntOfBits`), and converts nothing. A branch on the result's
truth eliminates the guard ([guard-eliminate](ARITHMETIC.md#guarded-clauses)),
so on the true branch the argument is read at `SafeInt`
(`safe-int-is-safe-integer`; the control removing the fact refuses it).

### Reviewed entries

The entries below are grouped by global, each with the code its restriction
keeps from running.

#### Conversions and `Math`

- `Boolean(v, …)` is ToBoolean of its first argument, which runs no code and
  reads no property, and ignores the rest: $`(\mathtt{unknown},\ \ldots\mathtt{unknown})\Rightarrow\mathtt{boolean}`$,
  a value too (`xs.filter(Boolean)`). It is stated with no promise about its
  argument: its declaration, `<T>(value?: T): boolean`, states none, so
  `filter(Boolean)` keeps its receiver's element type, as TypeScript keeps it
  (`invalid-boolean-filter-narrowing`).
- `Number(v, …)` is ToNumber of its first argument, which runs an object's
  `Symbol.toPrimitive`, `valueOf` or `toString`, and ignores the rest. It is
  stated at a primitive, defined below: $`(\mathsf{Prim},\ \ldots\mathtt{unknown})\Rightarrow\mathtt{number}`$,
  a value too (`texts.map(Number)`; `number-value`; `invalid-number-value-object`,
  run under Node).
- `String(v, …)` called with no new target (ECMA-262, "String ( value )") is
  `""` of no argument, SymbolDescriptiveString of a symbol, and ToString of
  any other first argument, which runs an object's `Symbol.toPrimitive`,
  `toString` or `valueOf`; it ignores the rest and reads no receiver. It is
  stated at a primitive: $`(\mathsf{Prim},\ \ldots\mathtt{unknown})\Rightarrow\mathtt{string}`$,
  a value too (`xs.map(String)`; `string-value`; `invalid-string-value-object`,
  run under Node). A global whose entries state no value, such as `BigInt`,
  is refused as one (`library-global-value-unreviewed`).
- `parseInt(s, r)`, `parseFloat(s)`, `Math.abs(x)`, `Math.ceil(x)`,
  `Math.floor(x)`, `Math.round(x)`, `Math.fround(x)` and `Math.sign(x)`
  convert a string and numbers, primitives no conversion code runs on, and
  write nothing: as declared, within the empty footprint
  (`library-parse-int`, `library-parse-float`, `library-math-abs`,
  `library-math-ceil`, `library-math-floor-sign`, `library-math-round`,
  `library-math-fround`). No argument of their parameter types converts by
  code.
- The DOM's global `atob(data)` (the HTML standard's
  WindowOrWorkerGlobalScope; Node's global follows the same algorithm)
  converts `data` to a DOMString, which runs no code on a string, then
  decodes it by the forgiving-base64 decode: a fresh string of the decoded
  bytes, one code unit each, or a thrown `InvalidCharacterError`
  DOMException, an outcome. As declared, within the empty footprint, on a
  throw too (`library-atob`). The host is trusted to follow that algorithm.
- `Number.POSITIVE_INFINITY` is a non-writable, non-configurable data
  property of `Number` holding +∞, read as declared, `number`
  (`library-number-positive-infinity`).
- The global `Infinity` is a non-writable, non-configurable data property
  of the global object holding +∞, so reading it runs no code and no code
  reassigns it. Its entry marks it a constant (`constant`): its
  declaration, `Infinity: number`, is read as a value of the stated type,
  every reference a read, and a write is refused (`library-infinity`).
  The global `NaN`, a non-writable, non-configurable data property of the
  global object holding NaN, is read the same way (`typed-array-float64`).

```math
\frac{\mathit{lib}(x)\quad \omega\in\Omega\quad \omega=(x,\ \cdot,\ \mathsf{text}(d),\ \mathsf{constant},\ \mathsf{stated}\ T)\quad x\ \text{never written}}
     {\Gamma(x)=T}\ \textsf{library-constant}
```

- `Math.random()` reads no argument and writes no location a program
  reaches: as declared, within the empty footprint (`library-math-random`).
- `Object.freeze(o)` of an ordinary object makes every own property
  non-writable and non-configurable and the object non-extensible, runs no
  code and returns `o` (ECMA-262, SetIntegrityLevel); a later write to it,
  or a key added to it, throws, which no write of the model does. It is
  admitted of an object literal written as its argument whose members are
  named fields `k: e` or `k`, `k` an identifier or a string other than
  `__proto__`, and refused of anything else
  ([refusal index](SOURCE-FRAGMENT.md#fragment-boundary)). The call is one
  of the intrinsic for the fields' names $`k_1,\ldots,k_n`$:

  $`\%\mathsf{Freeze}{:}[k_1,\ldots,k_n]\%:\forall A_1\ldots A_n.\ \{\mathtt{readonly}\ k_i{:}A_i\}_i\Rightarrow\{\mathtt{readonly}\ k_i{:}A_i\}_i`$,
  stating no effect. No other reference to the literal exists, so the
  call's result is the only one to the frozen object, and it holds the
  fields as readonly views: a writable field is covered only by a writable
  field, a writable index by no record without an own-key bound, and a
  key-adding write and `Object.assign` copy only onto an allocation its
  holders own, which a call's result is not. So no write the program makes
  reaches the frozen object (`object-freeze-literal`;
  `invalid-object-freeze-writable-alias`,
  `invalid-object-freeze-writable-parameter`,
  `invalid-object-freeze-key-add`, `invalid-object-freeze-assign-target`,
  run under Node). An object a field holds is not frozen.
- `Math.max(…)`, `Math.min(…)`, `String.fromCodePoint(…)` and
  `String.fromCharCode(…)` convert each argument by ToNumber, which runs an
  object's `Symbol.toPrimitive`, `valueOf` or `toString`. Every argument is stated at the primitives,
  $`\mathsf{Prim}=\mathtt{null}\mid\mathtt{undefined}\mid\mathtt{boolean}\mid\mathtt{number}\mid\mathtt{string}\mid\mathtt{bigint}\mid\mathtt{symbol}`$,
  so a hole a spread reads is admitted and an object is not
  (`invalid-math-max-object`, `invalid-math-min-spread-object`,
  `invalid-from-code-point-object`, `invalid-from-char-code-object`):
  $`(\ldots\mathsf{Prim})\Rightarrow\mathtt{number}`$ and
  $`(\ldots\mathsf{Prim})\Rightarrow\mathtt{string}`$. A symbol or a bigint
  throws a TypeError and an invalid code point a RangeError, outcomes; the
  number may be `NaN`, `Infinity` or `-Infinity`.

#### `Object` and `Reflect`

- `Object.fromEntries(entries)` steps its argument's iterator, reads each
  element's 0 and 1, converts the key and defines it on a fresh object. Over
  an array the iterator is the host's and a pair an array of data, so it runs
  no code and writes nothing it did not allocate:
  $`\forall T.\ (\mathtt{readonly}\ (\mathtt{readonly}\ [\mathtt{string},\ T])[\,])\Rightarrow\{[k:\mathtt{string}]:T\}`$,
  within the empty footprint (`object-from-entries`). A program's iterable
  runs its iterator (`invalid-from-entries-iterable`, run under Node).
- `Object.getOwnPropertyDescriptor(o, k)` converts `o` by ToObject (a
  TypeError of `null` or `undefined`) and `k` by ToPropertyKey, which runs an
  object's `toString` (`invalid-own-property-descriptor-key-object`), then
  looks the key up by `o`'s [[GetOwnProperty]], which calls no getter. That
  lookup runs no code on the objects a program holds, none of which is a
  proxy ([trust surface](DESIGN.md#trust-surface)). The result is
  `undefined` or a fresh descriptor, nothing known of what it holds
  (`invalid-own-property-descriptor-value`). Its object is a non-host value
  ($`\mathsf{NonHost}`$ below), since a host object's own fields are the
  package's internal ones:

```math
\mathtt{getOwnPropertyDescriptor}:(\mathsf{NonHost},\ \mathtt{string}\mid\mathtt{number}\mid\mathtt{symbol})\Rightarrow\mathsf{Desc}\mid\mathtt{undefined}
```

```math
\mathsf{Desc}=\{\mathtt{readonly}\ \mathit{configurable}:\mathtt{boolean};\ \mathtt{readonly}\ \mathit{enumerable}:\mathtt{boolean};\ \mathtt{readonly}\ \mathit{value}?:\mathtt{unknown};\ \mathtt{readonly}\ \mathit{writable}?:\mathtt{boolean};\ \mathtt{readonly}\ \mathit{get}?:\mathtt{unknown};\ \mathtt{readonly}\ \mathit{set}?:\mathtt{unknown}\}
```
- The descriptor's `value` read only as a string admits any operand. Where
  `Object.getOwnPropertyDescriptor(o, k)?.value` initializes a `const`,
  unannotated or annotated `unknown`, that no export names, and each
  reference of the constant is the operand of `typeof … === "string"` or
  `!==` (either side) or a read TypeScript types `string`, which at that
  declared type only those tests' narrowing gives, the initializer is a
  call of $`\%\mathsf{OwnString}\%`$ at `o` and `k` (`ownStringRead` in
  `declaration-graph.mts`). The intrinsic is the string `o` holds at its
  own key `k` as a data property, and `undefined` otherwise: at every
  admitted reference it agrees with the descriptor's value, so the
  constant's reading is unchanged. Its steps are the descriptor's: ToObject
  (a TypeError of `null` or `undefined`), the key's conversion and
  [[GetOwnProperty]], which calls no getter and runs no code on any object,
  a host object's included, as `Object.hasOwn` reads it, no object being a
  proxy. Of the field's value only a string reaches the program, which
  holds none of a host package's heap, so a host object is admitted
  (`caught-message`). A constant read any other way, or declared at another
  type, keeps the call's contract above
  (`invalid-caught-message-declared`, run under Node: an `Error`-derived
  object's `message` is a number):

```math
\%\mathsf{OwnString}\%:(\mathtt{unknown},\ \mathtt{string}\mid\mathtt{number}\mid\mathtt{symbol})\Rightarrow_{\emptyset}\mathtt{string}\mid\mathtt{undefined}
```
- `Object.getOwnPropertyDescriptors(o)` converts `o` by ToObject, then
  takes its own keys by [[OwnPropertyKeys]] and looks each up by
  [[GetOwnProperty]]: neither calls a getter or runs code on the objects a
  program holds. Each descriptor is a fresh object, defined at its key on a
  fresh object, a `"__proto__"` key among them. The result is a dictionary
  of descriptors at the string keys, nothing known of what each holds, its
  index and the descriptors' fields writable, since no other reference
  holds them (`object-own-property-descriptors`); a key the record's type
  does not state may be owned at another type
  (`invalid-own-property-descriptors-value`, run under Node). Its object
  is a $`\mathsf{NonHost}`$ value, as above, and $`\mathsf{Desc}^{w}`$ is
  $`\mathsf{Desc}`$ with every field writable:

```math
\mathtt{getOwnPropertyDescriptors}:(\mathsf{NonHost})\Rightarrow\{[k:\mathtt{string}]:\mathsf{Desc}^{w}\}
```
- `Object.isFrozen(o)` is `true` of a primitive; of an object it runs
  TestIntegrityLevel: [[IsExtensible]] and, where the object is not
  extensible, [[OwnPropertyKeys]] and each key's [[GetOwnProperty]], none
  of which calls a getter or runs code on an ordinary or ECMAScript exotic
  object (no object is a proxy). A host exotic object's internal methods
  are the host's code, so its object is a $`\mathsf{NonHost}`$ value, as
  `Reflect.ownKeys`'s is: $`(\mathsf{NonHost})\Rightarrow\mathtt{boolean}`$,
  within the empty footprint (`library-object-isfrozen`;
  `invalid-object-isfrozen-object`). The Boolean narrows nothing.
- `Object.hasOwn(o, k)` converts `o` by ToObject, an object here, and `k` by
  ToPropertyKey, which runs no code of a string, number or symbol, then looks
  the key up by [[GetOwnProperty]], which runs no code (no object is a
  proxy): as declared, $`(\mathtt{object},\ \mathtt{string}\mid\mathtt{number}\mid\mathtt{symbol})\Rightarrow\mathtt{boolean}`$,
  within the empty footprint. No value of `o` reaches the program, so a host
  object is admitted (`object-has-own`).
- `Object.values(o)` and `Object.entries(o)` at TypeScript's `{}` overload
  read the values of `o`'s own enumerable string keys:
  $`(\mathsf{NonHost})\Rightarrow\mathtt{unknown}[]`$ and
  $`(\mathsf{NonHost})\Rightarrow[\mathtt{string},\mathtt{unknown}][]`$;
  their dictionary overloads are stated at a dictionary.

$`\mathsf{NonHost}`$, which no source spells, is every value but a host
object ([restricted values](HOST-FAMILIES.md#restricted-values)): the
primitives, the callables and the objects owning no `[[host]]`, the record
clause bounded by an exclusion of that key. A type is below it when each of
its clauses is: an object clause names an invariant field or an index, or
bounds its own keys without the key (`CoversBounds`), so `{ a: number }` is
below it and `{ readonly a: number }`, `object` and `unknown` are not
(`host-exclusion-reflection`, `object-values-readonly-refused`).

`Object.getPrototypeOf(o)` names built-in prototypes, among them
`Array.prototype`, an array that does not inherit from `Array.prototype`.
The `isArray` test stands for both `Array.isArray` and `instanceof Array`
because no program can name such an array, so the call is read only
compared with `Object.prototype`, by `===` or `!==`, either side, the two
references to the global `Object`: the comparison is a call of
$`\%\mathsf{PrototypeIs}{:}\mathsf{Object}\%`$ at `o` (`prototypeTest` in
`library-globals.mts`), negated for `!==`. ECMA-262 fixes the
[[GetPrototypeOf]] and [[OwnPropertyKeys]] of an ordinary object and of
each of its exotic objects (arrays, typed arrays, `String` objects,
arguments objects, module namespaces, bound functions), none of which runs
code, the proxy's excepted, which no object is
([trust surface](DESIGN.md#trust-surface)). A host exotic object's internal
methods are the host's to define (a V8 interceptor's enumerator is code),
so both intrinsics take $`\mathsf{NonHost}`$, every value but a host object
(above): an `object` is refused at the argument
(`invalid-prototype-is-object-host`, `invalid-reflect-own-keys-object`).
That a value no host family types is an ordinary or ECMAScript exotic
object holds of every object the program makes; of one external code
supplies at a program type it is the assumption
`Object.getOwnPropertyDescriptor` and `Object.values` make at the same
parameter. ToObject throws a TypeError of `null` or `undefined` and wraps
another primitive, `Object.prototype` is a non-writable, non-configurable
property of the untampered `Object`, and the identity test converts
nothing; the Boolean hands the program no prototype and narrows nothing
(`prototype-is-object`). A loose `==` is no test
(`invalid-prototype-loose-equality`), and a local named `Object` is no
global (`prototype-shadowed-object`):

```math
\mathtt{Object.getPrototypeOf}(e)\ \texttt{===}\ \mathtt{Object.prototype}\;\equiv\;\%\mathsf{PrototypeIs}{:}\mathsf{Object}\%(e)
\qquad
\%\mathsf{PrototypeIs}{:}\mathsf{Object}\%:(\mathsf{NonHost})\Rightarrow_{\emptyset}\mathtt{boolean}
```

Any other read of `Object.getPrototypeOf` is refused
(`invalid-get-prototype-array-prototype`; under Node its write lands in
`Array.prototype`, where every array's holes read it). The compiler client's
prototype is inspected through [its audited boundary](SOURCE-REWRITES.md#the-compiler-clients-prototype).

`Reflect.apply(target, receiver, list)` extends the receiver application
lowering used for `Function.prototype.apply`: it evaluates the three
arguments in order, reads the array list's length and indices, and invokes
the target with that receiver and those actuals. The target's checked
signature supplies its result and effect; the broad library overload's
`any` result supplies no claim. A fresh array literal's elements are the
actuals directly. A tuple supplies its required positions; an array of
unknown length requires a target taking only a rest parameter, whose
contract admits `undefined` at a hole. `Reflect.apply` requires an array
list; a missing, null or undefined list is refused. The `requiredList`
[field](FRAGMENT-FORMAT.md#expression-closures-and-calls) carries this distinction; the
closed-expression lowering refuses an array list.

This is audited against [ECMA-262](REFERENCES.md#ecma-262), `Reflect.apply`,
`CreateListFromArrayLike` and `Call`. It reads no `apply` property of the
target, so a function parameter is admitted without the local confinement
required for `f.apply`. Array reads use the existing array contracts;
standard `Reflect.apply` is untampered. `reflect-apply` checks receiver and
list order, and `invalid-reflect-apply-arguments` and
`invalid-reflect-apply-receiver` return a number at a promised string under
Node and are refused by the verifier.

`Reflect` is a namespace, whose functions are no annotated variable's
members: each use calls one, whose overload an entry of the overlay states
as an intrinsic or receiver application; a function read as a value or by a computed key is refused
(`invalid-reflect-extracted`, `invalid-reflect-computed`), as is a function
no entry reviews (`invalid-reflect-unreviewed`). `Reflect.ownKeys(o)` of a
$`\mathsf{NonHost}`$ value is its [[OwnPropertyKeys]], which runs no code
there (above), as a fresh dense array (CreateArrayFromList) of strings and
symbols; no value of the object is read, and a primitive is a TypeError
(`reflect-own-keys`):

```math
\mathtt{Reflect.ownKeys}(e)\;\equiv\;\%\mathsf{OwnKeys}\%(e)
\qquad
\%\mathsf{OwnKeys}\%:(\mathsf{NonHost})\Rightarrow_{\emptyset}(\mathtt{string}\mid\mathtt{symbol})[\,]
```

`Reflect.get(o, k)` runs [[Get]], which calls an accessor's getter, code no
type of `o` states: it is refused (`invalid-reflect-get-array`, run under
Node), as is every other function of `Reflect` (`invalid-reflect-unreviewed`,
`invalid-reflect-method-replaced`, run under Node).

#### `Array.from`, `RegExp` and `instanceof Error`

- `Array.from(xs)` of an array copies it through the host's iterator,
  a hole read as `undefined`: $`\forall T.\ (\mathtt{readonly}\ T[\,])\Rightarrow T[\,]`$
  within the empty footprint (`array-from-copy`). Of a string it steps
  `String.prototype[Symbol.iterator]`, which yields each code point as a
  string of one or two code units, a lone surrogate as itself, and runs no
  client code: $`(\mathtt{string})\Rightarrow\mathtt{string}[\,]`$ within the
  empty footprint; with a callback, $`\forall U.\ (\mathtt{string},\ (\mathtt{string},\ \mathtt{number})\Rightarrow U)\Rightarrow U[\,]`$,
  stating no effect, as the callback may write anything but the string, a
  primitive (`array-from-string`; `invalid-array-from-string-callback`, run
  under Node). Both are stated at each declaration of `Array.from` as
  overloads beside the array's and the record's. `Array.from(items, f)` of a
  length record steps the record's own iterator where it holds one, client
  code yielding any value, and else reads its length and indices; it calls
  `f` with each value and index:
  $`\forall U.\ (\{\mathtt{readonly}\ \mathit{length}:\mathtt{number}\},\ (\mathtt{unknown},\ \mathtt{number})\Rightarrow U)\Rightarrow U[\,]`$,
  stating no effect (`array-from-length`; `invalid-array-from-iterator`, run
  under Node).
- `new RegExp(p, flags)` of strings compiles a pattern known only at run
  time, a SyntaxError where it or the flags are invalid: the regex
  $`⟦\mathtt{RegExp}⟧`$ of the conservative shape ([regular expressions](#regular-expressions)),
  within the empty footprint on its throw too
  (`regexp-dynamic`). A regex pattern would be read by its `Symbol.match`,
  `source` and `flags` (`invalid-regexp-object-pattern`, run under Node).
- `e instanceof C` for `Error`, the standard `NativeError` constructors
  (`EvalError`, `RangeError`, `ReferenceError`, `SyntaxError`, `TypeError`,
  `URIError`), and `AggregateError` walks `e`'s prototype chain for
  `C.prototype`, which runs no code, none owning a `[Symbol.hasInstance]` and
  each `C.prototype` non-writable and non-configurable
  (ECMA-262 §20.5.6.2.1, §20.5.7.2.1): `%InstanceOf:Error%`,
  $`(\mathtt{unknown})\Rightarrow\mathtt{boolean}`$ within the empty footprint
  (`instanceof-error`, `instanceof-native-error`, run under Node). It narrows
  nothing: an object gets `C.prototype` without `C` constructing it, its
  `message` any value (`invalid-instanceof-error-message`,
  `invalid-instanceof-range-error-message`, run under Node;
  [source fragment](SOURCE-FRAGMENT.md)).
- `e instanceof Map` and `e instanceof Set` walk `e`'s prototype chain for
  `Map.prototype` or `Set.prototype` alike, neither owning a
  `[Symbol.hasInstance]`: `%InstanceOf:Map%` and `%InstanceOf:Set%`, each a
  guard of its operand within the empty footprint, promising the
  collection's [reading view](#collections-passing-instanceof).

#### `new Array` filled at once

`new Array<T>(n)` makes `n` holes, which a readable `T[]` admits only where
`undefined` meets `T` ([arrays](SOURCE-MODEL.md#arrays)), so its construct
signature `new <T>(arrayLength: number): T[]` is read only in one form: the
construct written directly as the receiver of a call of `fill` of one
argument, which TypeScript resolves to the standard library's
`fill(value: T, start?: number, end?: number): this` of `Array<T>`. There is
no optional chain at the read or the
call, no spread and no type argument of the call; parentheses around the
construct or around the read are transparent, as TypeScript gives the
wrapped and the unwritten form one meaning (the entry's `filled`,
`fillCall` in `declaration-graph.mts`). The two calls are the two intrinsics:

```math
\mathtt{new\ Array}\langle T\rangle(e_1)\mathtt{.fill}(e_2)\;\equiv\;\%\mathsf{ArrayFilled}\%(\%\mathsf{ArrayLength}\%(e_1),\ e_2)
```

```math
\%\mathsf{ArrayLength}\%:(\mathtt{number})\Rightarrow_\emptyset\mathtt{number}
\qquad
\%\mathsf{ArrayFilled}\%:\forall T.\ (\mathtt{number},\ T)\Rightarrow_\emptyset\mathtt{dense}\ T[\,]
```

`%ArrayLength%` is ArrayCreate's check: a RangeError where
$`\mathrm{ToUint32}(n)\ne n`$, otherwise $`n`$. `%ArrayFilled%` makes an
array of that length whose every index holds the value, with a fresh spine and
fresh element cells (the effect's `fresh` and `freshRegion`, so its region is
apart from every pre-existing array); each element is the value itself, so an
object value is one object all indices share, at its own contract. Neither states its
footprint on a throw: building the RangeError is the engine's.

The host's steps (ECMA-262, ArrayCreate and `Array.prototype.fill`): $`e_1`$,
the length check, `Get(A, "fill")`, which finds `Array.prototype.fill` under
the approved policy that standard objects and prototypes are not tampered
with ([trust surface](DESIGN.md#trust-surface)), $`e_2`$, then `fill`: it
reads `A`'s own `length`, takes 0 and the length for the omitted bounds
without converting anything, and sets each index to the value. `A` owns no
index and neither `Array.prototype` nor `Object.prototype` owns a numeric key
(the assumption `%ElementAt%` states), so each set defines a data property of
`A`, an ordinary extensible array, and `fill` returns `A`. The lowering runs
$`e_1`$, the check and $`e_2`$ in that order, and allocates the array after
$`e_2`$: no code holds `A` before `fill` returns it, so no program step
observes when it was allocated. An invalid length throws before $`e_2`$ is
evaluated (`array-fill`, run under Node).

On a normal return, `%ArrayLength%` states its result equal to its argument,
a safe integer between zero and $`2^{32}-1`$. `%ArrayFilled%` states its
result's length equal to its first argument. For each value tag tested
by a quantified guard (null, undefined, true or false), it states that
when its second argument is that value, every result index below the
length holds that value. The check runs before the fill value's evaluation,
so a reassignment during that evaluation cannot alter the saved length.
The fill has no bounds to coerce and the fresh receiver cannot be reached
by client code. It defines exactly those indices with the fill value and
returns that receiver (audited). The
[call-ensures rule](ARITHMETIC.md#postconditions) proves that the stated
facts hold in the knowledge after each call.

The form is a restriction ([source fragment](SOURCE-FRAGMENT.md)): the
construct bound before its `fill` has holes another statement can read
(`invalid-array-fill-read-before`), and `fill(v, start)` or
`fill(v, start, end)` leaves holes outside the range
(`invalid-array-fill-partial`, `invalid-array-fill-range`), each run under
Node; a parenthesized construct is read the same as a directly written one
(`array-fill-parenthesized`), an optional chain at the parenthesized read is
refused (`invalid-array-fill-paren-optional`), and `new Array(n)` without a
type argument is
TypeScript's `any[]` construct, refused as before (`invalid-array-length`).
The cases are `array-fill` and `blocker-pretext-new-array-fill`; a control
forges the instance of `%ArrayFilled%` at a type the value does not meet and
checks the lowering's order.

#### `String.raw` as a tag

`String.raw` is read only as the tag of a tagged template, written as
`` String.raw`…` `` with no type argument, its declaration the standard
library's one
`raw(template: { raw: readonly string[] | ArrayLike<string>; }, ...substitutions: any[]): string;`
alone (the entry's `templateTag`, `"raw"`). The tagged template is the
template literal of its raw strings: with $`h_0,\ldots,h_n`$ its parts'
raw strings, ECMA-262's TRV (the source text between the delimiters, each
CR LF and CR a LF) and $`e_1,\ldots,e_n`$ its substitutions,

```math
\frac{x\ \text{the global}\ \mathtt{String}\quad \omega\in\Omega\quad \omega.\mathit{templateTag}=\mathtt{raw}\quad \omega.\mathit{text}=\mathsf{text}(\mathtt{raw})}
     {x\mathtt{.raw}\,\text{`}h_0\$\{e_1\}h_1\cdots\$\{e_n\}h_n\text{`}\;\equiv\;(\cdots((h_0+e_1)+h_1)\cdots+e_n)+h_n}\ \textsf{raw-template}
```

with each $`h_i`$ a string literal of the calculus, so the right side is a
template literal's concatenation over the raw strings
([operators](EXPRESSION-TYPING.md#operators)); with no
substitution it is the string $`h_0`$. The host's steps (ECMA-262,
TaggedTemplate evaluation and `String.raw`): `Get(String, "raw")`, which finds
the standard function under the approved policy that standard objects are
not tampered with ([trust surface](DESIGN.md#trust-surface));
GetTemplateObject, a frozen array the engine makes, whose own `raw` is the
frozen array of $`h_0,\ldots,h_n`$, cached per site and handed to no code
but `String.raw`, which keeps no reference to it; $`e_1,\ldots,e_n`$ in order;
then `String.raw` reads `raw`, its `length` and each element, strings that
ToString returns as they are, and appends between $`h_{i-1}`$ and $`h_i`$
the ToString of $`e_i`$'s value. The lowering converts each $`e_i`$ right
after evaluating it, before $`e_{i+1}`$ runs. The concatenation rule admits
a string concatenated only with a primitive other than a symbol, whose
ToString runs no code and does not throw, so converting it earlier changes
no observation; an object substitution, whose ToString runs its methods,
and a symbol, whose ToString throws, are refused by the same rule
(`invalid-string-raw-object-substitution`, run under Node;
`string-raw-symbol-refused`). Every other use of `String.raw`, a call
among them, is refused (`string-raw-call-refused`), as is a tagged
template of any other tag (`string-raw-shadowed-refused`). The cases are
`string-raw-tag`, whose raw strings hold escapes a cooked template reads
otherwise or refuses and whose substitutions run in order (run under
Node), and `blocker-pretext-string-raw`.

#### Collections passing `instanceof`

The reading view of a host collection states the members of the `Set<T>`
and `Map<K, V>` overlays ([prototype contracts](#prototype-contracts)) that
take no element, each as the overlay reads it:

```math
\begin{aligned}
\mathsf{NativeSetView}(T) &= \{\texttt{[Symbol.toStringTag]}:\mathtt{string},\ \mathit{size}:\mathtt{number},\
  \texttt{[Symbol.iterator]}:()\Rightarrow_\emptyset I(T),\\
&\qquad \mathit{keys},\mathit{values}:()\Rightarrow_\emptyset I(T),\ \mathit{entries}:()\Rightarrow_\emptyset I([T,T])\}\\
\mathsf{NativeMapView}(K,V) &= \{\texttt{[Symbol.toStringTag]}:\mathtt{string},\ \mathit{size}:\mathtt{number},\
  \texttt{[Symbol.iterator]},\mathit{entries}:()\Rightarrow_\emptyset I([K,V]),\\
&\qquad \mathit{keys}:()\Rightarrow_\emptyset I(K),\ \mathit{values}:()\Rightarrow_\emptyset I(V)\}
\end{aligned}
```

with $`I(E)`$ the native collection iterator over $`E`$ and each member
host-relative, within the empty footprint. A `Set<T>` is a
$`\mathsf{NativeSetView}(T)`$ and a `Map<K, V>` a
$`\mathsf{NativeMapView}(K,V)`$, by width; a view states no member taking an
element, so it is covariant, and nothing is written through it. Only a host
collection meets it, as only one meets the overlay: no source value is an
$`I(E)`$, and no object the fragment builds writes `Symbol.toStringTag`.
`%Iterate:Set%` and `%Iterate:Map%` take the collection at its view, and so
do their spreads. The two tests are guards
([user-defined guards](SOURCE-ELABORATION.md#user-defined-guards)):

```math
\frac{\Gamma\vdash e:A}
     {e\ \mathtt{instanceof}\ \mathtt{Map}\;\equiv\;\texttt{\%InstanceOf:Map\%}(e)
       :\ (\mathtt{unknown})\Rightarrow_\emptyset\mathtt{boolean}\ \land\
         (\mathtt{unknown})\Rightarrow_\emptyset\mathsf{NativeMapView}(\mathtt{unknown},\mathtt{unknown})\,[\mathsf{guards}\ 0]}\ \textsf{instanceof-map}
```

and `instanceof Set` alike at $`\mathsf{NativeSetView}(\mathtt{unknown})`$
(`blocker-instanceof-map-set`, run under Node). The test reads the contents
at `unknown` and establishes no element contract to write by: a write
through it would break a caller's `Map<string, number>`
(`invalid-instanceof-map-write`, run under Node: a string in it).

**What it assumes.** The promise is a host assumption, beyond the
non-tampering of standard objects: a value passing the realm's
`instanceof Map` (`instanceof Set`) is a host collection, with the internal
slots its methods read and the standard, unshadowed `[Symbol.iterator]`,
`keys`, `values`, `entries`, `size` and `[Symbol.toStringTag]` of
`Map.prototype` (`Set.prototype`), and external code keeps it so
([trust surface](DESIGN.md#trust-surface)). The prototype on a chain is no
evidence of the slots: an object made by `Object.create(Map.prototype)`
passes the test and the native `get` throws on it
(`invalid-instanceof-map-counterfeit`, run under Node), and the Set
analogue's `has` (`invalid-instanceof-set-counterfeit`); an instance of a
class extending `Map` passes it with its own `[Symbol.iterator]`, which the
loop calls (`invalid-instanceof-map-shadowed`, run under Node). The fragment
makes neither: `Object.create` and a class extending a library class are
refused ([source fragment](SOURCE-FRAGMENT.md)). Implementation:
`nativeCollectionViewDefinition` (`tools/array-prototype.mts`),
`instanceOfCollection` (`tools/intrinsics.mts`).

#### Node's timers, `structuredClone` and `console`

- Node's `clearTimeout(t)` of any value cancels a timer by id or by object,
  reading and writing an object's `_onTimeout`, which may be an accessor:
  $`(\mathtt{unknown})\Rightarrow\mathtt{undefined}`$, stating no effect.
- Node's `setTimeout(f, ms)`, a function merged with a namespace, schedules
  `f`, which the host calls with no argument between synchronous jobs, as it
  calls a listener ([Node's process](#nodes-process)), and returns a timer
  read at no member:
  $`(()\Rightarrow\mathtt{unknown},\ \mathtt{number}^?)\Rightarrow\mathtt{unknown}`$,
  stating no effect, scheduling running the asynchronous-resource hooks other
  code installed (`node-set-timeout`). Arguments after the delay reach the
  callback and are refused (`invalid-node-set-timeout-parameter`, run under
  Node).
- Node's `structuredClone(v)` reads every own enumerable property of `v` by
  [[Get]], so a getter runs, and builds a copy of data properties whose
  prototypes are `Object.prototype`. A getter may change what the traversal
  reads after it, so the copy of a `JsonValue` may be none: one beside a JSON
  array's elements popping the enclosing array leaves a hole in its copy
  (`invalid-node-structured-clone-result`, run under Node). It is stated at
  any value, $`(\mathtt{unknown})\Rightarrow\mathtt{unknown}`$, stating no
  effect (`node-structured-clone`; `invalid-node-structured-clone-preserving`,
  run under Node: such a getter shrinks a mapped array); a transfer list is
  not admitted. `JSON.stringify` of such an array serializes its elements
  alone (run under Node).
- `console.log(…)` formats every reachable key of an object argument; its
  arguments are stated at $`\mathsf{Prim}`$:
  $`(\ldots\mathsf{Prim})\Rightarrow\mathtt{undefined}`$
  (`console-log-object-refused`).

#### Node's `Buffer` and `TextDecoder`

Each entry names the declaration of each pinned `@types/node` installation
where the two differ; the types are the
[stated library types](#stated-library-types).

- `Buffer.from(s)` of a string returns a fresh `Buffer` (Node's
  `lib/buffer.js`, `fromString`), its own memory or a view into the
  module's pool, into which it writes the string's UTF-8 bytes through the
  binding's `utf8Write`, captured when the module loads, whose answer also
  sets the view's length and the pool's next offset (Node 26.13.0):
  $`(\mathtt{string})\Rightarrow\mathit{Buffer}`$.
  It reads `Buffer.poolSize`, a writable property other code may make a
  getter, to choose, so it states no effect.
- `Buffer.compare(a, b)` checks that each is a `Uint8Array` by its internal
  slots, throwing otherwise, and compares the bytes in the native layer:
  $`(\mathit{Uint8Array},\ \mathit{Uint8Array})\Rightarrow\texttt{-1}\mid\texttt{0}\mid\texttt{1}`$,
  within the empty footprint (`node-bytes-buffer`).
- `TextDecoder`, whose declared type is a conditional type over
  `globalThis`, is read through an entry naming the variable's declaration
  (`constructs`): its type is not read, and every reference to the global
  is a `new` expression of at most as many arguments as the entry's
  statement, read at that construct signature:

```math
\frac{\omega\in\Omega\quad \omega.\mathit{global}=x\quad \omega.\mathit{text}=\mathsf{text}(d_x)\quad
      \omega.\mathit{constructs}=(\vec P)\Rightarrow R\quad
      \text{every use of}\ x\ \text{is}\ \mathtt{new}\ x(\vec a),\ |\vec a|\le|\vec P|}
     {\Gamma(x)=\mathsf{new}(\vec P)\Rightarrow R}\ \textsf{library-global-constructs}
```

with $`d_x`$ the variable's one declaration. `new TextDecoder(label,
options)` (Node's `lib/internal/encoding.js`, the ICU build) converts the
label by a template, a string's own value, throws where it names no
supported encoding, and reads the options' `fatal` and `ignoreBOM` by
ToBoolean:
$`(\mathtt{string}^?,\ \{\mathtt{fatal}^?,\ \mathtt{ignoreBOM}^?\colon\mathtt{boolean}\mid\mathtt{undefined}\}^?)\Rightarrow\mathit{TextDecoder}`$,
with $`\mathit{TextDecoder}=\{\mathtt{decode}\colon(\mathit{Uint8Array})\Rightarrow\mathtt{string}\}`$,
`decode` a method of `TextDecoder.prototype`. The construction writes the
decoder's state to symbol-keyed properties of the fresh decoder, which a
setter other code defines on `TextDecoder.prototype` would intercept, and
`decode` reads them (Node 26.13.0): neither states an effect. `decode` of a
view gives its text; a malformed byte at `fatal: true`, and a value of the
view's type that is no view, throw (`node-bytes-text-decoder`, run under
Node). That `decode` finds Node's method and that reading it runs no code
rest on a host assumption ([trust surface](DESIGN.md#trust-surface)): every
`TextDecoder` keeps `TextDecoder.prototype` as its prototype and owns no
`decode`, and `TextDecoder.prototype` holds `decode` as an own data
property, Node's own function, throughout execution. A replaced `decode`
answers what it returns (`invalid-node-bytes-decoder-replaced`, run under
Node: a number); the program reads the global only to construct it, so it
reaches no prototype. The standard library's DOM, which declares
`TextDecoder` too, gives the global a second declaration, which the entry
does not review.

#### The standard library's typed arrays

**Audited against:** TypeScript 7.0.2's standard library; host behaviour
from ECMA-262's TypedArray constructors and probes run under Node 26.13.0
(2026-11-05).

The globals `Uint8Array`, `Uint16Array`, `Int32Array` and `Float64Array`
are read only as constructors through `library-global-constructs`, at two
forms, in this order, their result the
[stated library type](#stated-library-types) of their name, $`V_C`$ (shown
for `Uint8Array`):

```math
\mathtt{new}\ C\colon(\mathtt{number})\Rightarrow_\emptyset^{\mathrm{int}(1)\lor\mathrm{past}(1),\ 0\le 1\lor\mathrm{past}(1);\ \mathsf{ensures}\ \mathrm{view}(0)=2}\mathit{Uint8Array}
\ \land\
(\mathtt{number}\mid\mathtt{readonly}\ \mathtt{number}[\,])\Rightarrow_\emptyset\mathit{Uint8Array}
```

The first form's precondition is at a construction's positions (1 the
length) and its postcondition at a return's (0 the view, 2 the length;
[postconditions](ARITHMETIC.md#postconditions)): at a safe integer
$`n\ge 0`$, ToIndex returns $`n`$ itself (ToIntegerOrInfinity of an integer
is the integer, and $`n\le 2^{53}-1`$ is its own ToLength), and
AllocateTypedArray with that length makes a fresh fixed-length buffer of
$`n`$ elements, so a normal return's view has typed-array length $`n`$; a
length the buffer cannot hold throws a `RangeError`, no normal return. At
the double $`2^{53}`$, $`\mathrm{past}(1)`$, ToIndex throws a `RangeError`
($`2^{53}>2^{53}-1`$), no normal return, so the postcondition holds of every
normal return; a sum `length + 1` of a string's length is such a value or a
safe integer ([a sum reaching $`2^{53}`$](ARITHMETIC.md#linear-facts),
`typed-array-length-at-sum`; negative `invalid-typed-array-length-at-sum`,
run under Node: a read past the last element is `undefined`). At a
fraction ToIndex truncates (`new Uint8Array(1.5)` has one element under
Node), which the precondition excludes. The fact lies within the
owner-approved typed-array trust (the view's typed-array length is its
descriptor's fixed length). Audited against ECMA-262's
TypedArray constructor with a number argument (ToIndex, AllocateTypedArray)
and a probe under Node 26.13.0 (2026-11-07).

`new C(n)` converts `n` by ToIndex, a number's own value, throwing a
`RangeError` where it is negative or too large, and allocates a view of
that many zeros; `new C(xs)` of an array gets `Symbol.iterator`, which an
array owns none of ([array contracts](#prototype-contracts)), from the
untampered `Array.prototype`, steps the standard array iterator, which
reads `length` and each element, own data properties or holes no
prototype holds, and converts each element, a number or a hole's
`undefined`, by ToNumber, which runs no code. Each reads its prototype from
the untampered constructor's `prototype` and allocates: it runs no code of
the client's and writes no location it did not allocate. A view as the
argument (`new Uint8Array(v)`) is refused, an argument no form states
(`typed-array-views`, the `blocker-pretext-*-construct` cases).

#### `ArrayBuffer` and `DataView`

**Audited against:** TypeScript 7.0.2's standard library (`lib.es5.d.ts`,
`lib.es2020.bigint.d.ts`, `lib.es2024.arraybuffer.d.ts`,
`lib.es2025.float16.d.ts`); host behaviour from ECMA-262 §25.1 (`ArrayBuffer`)
and §25.3 (`DataView`) and probes run under Node 26.13.0 (2026-11-29).

The globals `ArrayBuffer` and `DataView` are read only as constructors through
`library-global-constructs`, their results the
[stated library types](#stated-library-types) of their names:

- `new ArrayBuffer(byteLength)` converts `byteLength` by `ToIndex` (no client
  code on a number; throws `RangeError` if negative or past $`2^{53}-1`$) and
  allocates a fresh fixed-size zero-filled `ArrayBuffer` (`emptyEffect`). The
  optional `options` argument (resizable buffers) is not stated; only
  `byteLength: number` is stated on `ArrayBuffer`.
- `new DataView(buffer, byteOffset?, byteLength?)` validates `buffer`'s
  `[[ArrayBufferData]]` internal slot, converts numeric bounds by `ToIndex`,
  checks them against the buffer's byte length, and allocates a `DataView` over
  `buffer` (`emptyEffect`). `DataView` states `byteLength: number`,
  `byteOffset: number`, and the twenty typed read/write methods
  (`getInt8`/`setInt8`, `getUint8`/`setUint8`, `getInt16`/`setInt16`,
  `getUint16`/`setUint16`, `getInt32`/`setInt32`, `getUint32`/`setUint32`,
  `getFloat32`/`setFloat32`, `getFloat64`/`setFloat64`,
  `getBigInt64`/`setBigInt64`, `getBigUint64`/`setBigUint64`). `buffer` is not
  stated (`invalid-dataview-buffer-read`).
- Every `get*` method converts its numeric offset by `ToIndex` and optional
  `littleEndian` Boolean by `ToBoolean`, runs no client code, and writes
  nothing (`emptyEffect`). Every `set*` method on `DataView` runs no client
  code on numeric/`bigint`/Boolean arguments and changes only the bytes of its
  backing `ArrayBuffer`, which may alias a typed array's view spine, so `set*`
  carries `{ views: "grow" }` (`invalid-dataview-aliased-write`, run under
  Node).
- An unescaped local `const view = new DataView(new ArrayBuffer(n), ...)`
  without an annotation whose every reference in the file is a direct
  non-optional call of a stated `DataView` method or read of
  `byteLength`/`byteOffset` lowers through `%NewPrivateBuffer%` and
  `%NewPrivateDataView%` to `PrivateDataView`. No typed array can share that
  fresh buffer, so `PrivateDataView`'s `set*` methods carry `emptyEffect`
  (`dataview-arraybuffer`; escaped views remain `DataView`,
  `invalid-dataview-escaped-pure`).

#### Formatter locale

The library overlay states `new Intl.DateTimeFormat()` at zero arguments and
`resolvedOptions()` at a result with readonly `locale: string`. The host assumption
is [ECMA-402](REFERENCES.md#ecma-402)'s construction and resolved-options behavior
under the stable-standard-objects policy. Construction at no arguments takes
the default locale and options: `CanonicalizeLocaleList(undefined)` is empty
and `CreateDateTimeFormat` reads its options from an object it creates with a
`null` prototype, so it runs no code and allocates the formatter alone.
`resolvedOptions()` creates a fresh object of the formatter's internal slots
with `CreateDataPropertyOrThrow`, which runs no code. Each is within the empty
footprint (`pretext-host-locale`). Other construction arguments have no
contract in this entry.

#### `Intl.Segmenter`

**Audited against:** TypeScript 7.0.2's standard library
(`lib.es2022.intl.d.ts`); host behaviour from ECMA-402's Segmenter objects
and probes run under Node 26.13.0 (2026-11-05).

The [overlay of library types](#stated-library-types) states the three
interfaces of the namespace `Intl` a segmentation reads, each by its one
heading, with $`g`$ and $`s`$ the markers `"intl:segmenter"` and
`"intl:segments"`:

```math
\begin{aligned}
\mathit{Segmenter}&=\mathsf{host}_g\,\{\mathtt{segment}\colon(\mathtt{string})\Rightarrow_\emptyset\mathit{Segments}\}\\
\mathit{Segments}&=\mathsf{host}_s\,\{\}\\
\mathit{SegmentData}&=\{\mathtt{segment}\colon\mathtt{string};\ \mathtt{index}\colon\mathtt{number};\ \mathtt{input}\colon\mathtt{string};\ \mathtt{isWordLike}^?\colon\mathtt{boolean}\}
\end{aligned}
```

`segment` is `%IntlSegmenterPrototype%`'s method: it checks the receiver's
`[[SegmenterLocale]]` slot, throwing a `TypeError` where it has none,
converts a string by ToString, its own value, and allocates a `Segments`
holding the segmenter and the string (CreateSegmentsObject): it runs no
code and writes no location it did not allocate. `resolvedOptions` and a
`Segments`' `containing` are not stated, so a read of either finds no
member. A `SegmentData` is a fresh ordinary object
(CreateSegmentDataObject), `Object.prototype` its prototype, owning
`segment`, `index` and `input` as writable data properties, and
`isWordLike` where the granularity is `"word"`.

The namespace `Intl` is read through
[the overlay of library globals](#the-overlay) only by calling its
functions or by `new Intl.Segmenter(…)`, whose one construct signature the
entry reviews by its text, `new (locales?: LocalesArgument, options?:
SegmenterOptions): Segmenter;`, as a call of the intrinsic stating the
constructor's steps:

```math
⟦\mathtt{new}\ \mathtt{Intl.Segmenter}(\vec a)⟧=\%\mathrm{NewSegmenter}\%(⟦\vec a⟧)\ \ \textsf{intl-segmenter-new}
```

```math
\%\mathrm{NewSegmenter}\%\colon(\mathtt{undefined}\mid\mathtt{string},\ O\mid\mathtt{undefined})\Rightarrow_\emptyset\mathit{Segmenter}
\qquad
O=\{\mathtt{readonly}\ \mathtt{localeMatcher}^?\colon\texttt{"best fit"}\mid\texttt{"lookup"}\mid\mathtt{undefined};\ \mathtt{readonly}\ \mathtt{granularity}^?\colon\texttt{"grapheme"}\mid\texttt{"word"}\mid\texttt{"sentence"}\mid\mathtt{undefined}\}
```

CanonicalizeLocaleList of `undefined` is empty, and of a string, its own
value, validates the tag, throwing a `RangeError` on an ill-formed one;
GetOptionsObject takes `undefined` or the object; GetOption reads
`localeMatcher` and `granularity` by [[Get]], each a field $`O`$ states, so
a value meeting it holds the field as a data property or not at all, and
`Object.prototype` holds neither; ToString of a string runs no code, and a
value outside the option's list throws a `RangeError`. The constructor's
`prototype`, which OrdinaryCreateFromConstructor reads of NewTarget, the
constructor itself, is a non-writable data property. So the construction
runs no code and allocates the segmenter alone (`intl-segmenter-words`,
`blocker-pretext-intl-segmenter-construct`). A getter among the options
runs at its [[Get]]; an object literal's accessor is refused
(`invalid-intl-segmenter-options-getter`, run under Node: the getter
replaces a string the caller narrowed).

A `for...of` over a value TypeScript types `Intl.Segments` steps the
iteration intrinsic of its kind,
$`\%\mathrm{Iterate{:}Segments}\%\colon(\mathit{Segments})\Rightarrow\mathit{Step}(\mathit{SegmentData})`$
([loops over host iterables](SOURCE-ELABORATION.md#loops-and-spreads-over-iterables)).
GetIterator reads `Symbol.iterator`, which a `Segments` owns none of, from
`%IntlSegmentsPrototype%`, which returns a fresh segment iterator
(CreateSegmentIterator); IteratorStep calls
`%IntlSegmentIteratorPrototype%.next`, which finds the next boundary of the
string under the segmenter's granularity and answers a fresh
`SegmentData`, or `done`; neither runs code. Leaving the loop early reads
the iterator's `return`, which neither `%IntlSegmentIteratorPrototype%`
nor `%IteratorPrototype%` holds, so the close calls nothing. The step
writes the iterator's position, which the model holds no location of, and
allocates what it yields; it states the effect every host iteration step
states, `{value: any, spine: keep}`.

That `segment`, `Symbol.iterator` and `next` are these, and that a
lookup of them runs no other code, rest on a host assumption
([trust surface](DESIGN.md#trust-surface)): every `Intl.Segmenter` and
`Intl.Segments`, the program's or external code's, is created by the host,
no subclass's instance, keeps its standard prototype and owns no property,
and the prototypes' members are the host's own, under the approved policy
that standard objects are not tampered with. A class extending
`Intl.Segmenter`, which could replace `segment`, is refused
(`invalid-intl-segmenter-subclass`, run under Node: the subclass's
`segment` replaces a string the caller narrowed), and no program object
meets $`\mathit{Segmenter}`$ or $`\mathit{Segments}`$, host types
(`invalid-intl-segmenter-structural`, `invalid-intl-segments-structural`,
run under Node: the object's own `segment` and iterator run). The cases are
`intl-segmenter-words`, `blocker-pretext-import-qualified-type` and
`blocker-pretext-intl-segmenter-construct`.

#### Node's `URL`

**Audited against:** `@types/node` 22.20.2 and 22.10.7; host behaviour
from Node 26.13.0's `lib/internal/url.js` and probes run under Node 25.2.1
(2026-10-29) and Node 26.13.0 (2026-11-05).

`URL` is read only as a constructor through `library-global-constructs`.
Its contract admits string inputs and an optional string base:
$`(\mathtt{string},\ \mathtt{string}^?)\Rightarrow_\emptyset\mathit{URL}`$.
The native parser writes the fresh object's private fields. The empty
footprint holds on normal return; error construction may run
`Error.prepareStackTrace` on a throw.

The [stated library type](#stated-library-types) is opaque:
$`\mathit{URL}=\mathsf{host}_u\,\{\}`$.
Property reads, writes and URL-valued bases are refused. A URL the program
holds may reach other code, passed at the declared `URL`, at an `unknown`
parameter or returned at `unknown`, and that code may give it an own
member or give its search parameters an own `toString`,
`Symbol.toPrimitive` or `size`, without replacing any standard method: a
later read of `href` or a conversion to a string then runs that code
(`invalid-node-url-fresh-escape`, `invalid-node-url-unknown-parameter`,
`invalid-node-url-unknown-return`, run under Node: a getter answering a
number), and so do `fileURLToPath`'s reads of `auth`, `path`, `hostname`
and `pathname` (`invalid-node-url-input`, run under Node). `href` is a
setter too, which parses again (`invalid-node-url-write`,
`invalid-node-url-write-only`, run under Node).

One read of a URL is admitted: `href` written directly on the expression
that makes it, `new URL(e₁, e₂).href` or `pathToFileURL(e).href`, a plain
read (no optional chain, no write, update, `delete` or call of it). Between
the construction and the read no code but Node's runs: Node's construction
publishes the URL to no other code (no diagnostics channel), so no code has
given it an own member or read its search parameters, and the getter
`URL.prototype` holds serializes the parsed record. The read is a call of
an intrinsic at the construction's arguments, the entry's `serialized`
(`library-globals.mts`, `library-modules.mts`):

```math
\mathtt{new\ URL}(e_1, e_2)\mathtt{.href}\;\equiv\;\%\mathsf{URL{:}href}\%(e_1, e_2)
\qquad
\%\mathsf{URL{:}href}\%:(\mathtt{string},\ \mathtt{string}^?)\Rightarrow_\emptyset\mathtt{string}
```

```math
\mathtt{pathToFileURL}(e)\mathtt{.href}\;\equiv\;\%\mathsf{PathToFileURL{:}href}\%(e)
\qquad
\%\mathsf{PathToFileURL{:}href}\%:(\mathtt{string})\Rightarrow\mathtt{string}
```

The first keeps the constructor's empty footprint on normal return; the
second states no effect, as `pathToFileURL`'s entry does (it reads
`process.cwd()`, a writable property). That the receiver is the
construction itself is checked by the front end, which writes the call; the
same URL bound to a name, passed on or parenthesized is read as before and
refused (`node-url-fresh-href`, `invalid-node-url-fresh-escape`). The front
end's own reads are of this form
([URLs as strings](SOURCE-REWRITES.md#urls-as-strings)). The approved policy is that standard objects
and prototypes are not tampered with ([trust surface](DESIGN.md#trust-surface)):
`URL.prototype` and `Object.prototype` hold their standard properties.
`tests/node-runs.mts` executes the serialization and own-getter
counterexamples and the fixtures `blocker-node-url-import`,
`node-url-strings`, `node-url-fresh-href`, `invalid-node-url-write`, `invalid-node-url-spread`,
`invalid-node-url-member`, `invalid-node-url-program-object` and
`invalid-node-url-replaced`.

#### The DOM's canvas, document and navigator

**Audited against:** TypeScript 7.0.2's DOM library (`lib.dom.d.ts`); the
[HTML](REFERENCES.md#html) standard's 2D context (`CanvasTextDrawingStyles`,
`CanvasText`, `TextMetrics`), `OffscreenCanvas`, the canvas element,
`Window`'s `document` and `navigator` and `NavigatorID`; the
[DOM](REFERENCES.md#dom) standard's `createElement` and `Element`;
[CSSOM](REFERENCES.md#cssom)'s `getComputedStyle`; [Web IDL](REFERENCES.md#web-idl)'s
conversions and attributes. Node defines none of these objects, so no
probe under Node runs them; the negative cases' Node runs use stand-ins
(below).

A text-measurement client makes a 2D context or span, sets its font and shaping,
and measures text. These globals and types are stated at the members such
a client uses ([modeling a library](#modeling-a-library)); any other
member, read, written or called, is refused. The following display gives the canvas-facing members; the span members
are stated below. Each type is a
[stated library type](#stated-library-types) with a host marker, so no
program object meets it and a spread of one is refused:

```math
\begin{aligned}
\mathit{TextMetrics}&=\mathsf{host}_{t}\,\{\mathtt{width},\ \mathtt{actualBoundingBoxLeft},\ \mathtt{actualBoundingBoxRight}\colon\mathtt{number}\}\\
\mathit{Context}&=\mathsf{host}_{c}\,\{\mathtt{measureText}\colon(\mathtt{string})\Rightarrow_\emptyset\mathit{TextMetrics}\}\\
\mathit{Canvas}&=\mathsf{host}_{v}\,\{\mathtt{getContext}\colon(\texttt{"2d"})\Rightarrow_\emptyset\mathit{Context}\mid\mathtt{null}\}\\
\mathit{Element}&=\mathsf{host}_{e}\,\{\mathtt{lang}\colon\mathtt{string}\mid\mathtt{undefined}\}\\
\mathit{Style}&=\mathsf{host}_{s}\,\{\mathtt{width}\colon\mathtt{string}\}\\
\mathit{Document}&=\mathsf{host}_{d}\,\{\mathtt{documentElement}\colon\mathit{Element}\mid\mathtt{null};\ \mathtt{createElement}\colon(\texttt{"canvas"})\Rightarrow_\emptyset\mathit{Canvas}\}\\
\mathit{Navigator}&=\mathsf{host}_{n}\,\{\mathtt{userAgent},\ \mathtt{platform}\colon\mathtt{string}\}
\end{aligned}
```

each field a readonly view. The names the overlay of library types maps
to them: `CanvasRenderingContext2D` and `OffscreenCanvasRenderingContext2D`
to $`\mathit{Context}`$, `OffscreenCanvas` and `HTMLCanvasElement` to
$`\mathit{Canvas}`$, `Element` to $`\mathit{Element}`$, and `HTMLElement`
to that element view intersected with readonly inline `style`,
and `TextMetrics`; their declarations are not read, so the DOM library's
`HTMLCanvasElement`, which declares a field twice, is not either.

- `measureText(text)` converts `text` by Web IDL's DOMString, which runs
  no code on a string, shapes it under the context's state and returns a
  fresh `TextMetrics`, whose attributes are getters answering the numbers
  the call computed. `getContext("2d")` makes the canvas's context the
  first time, returns it later, and returns `null` where the canvas has a
  context of another kind. `createElement("canvas")` makes a fresh element;
  `canvas` is no valid custom element name, so no constructor of the
  program's runs. In a document that is not an HTML document the element
  is in no namespace and has no `getContext`, whose call throws a
  `TypeError`, an outcome. Each runs no code of the program's and writes
  only host slots the model holds no location of.
- An element's `lang` is `HTMLElement`'s reflecting getter, a string; a
  root of another namespace (an SVG document's) has none on its chain and
  reads `undefined`, and a document may have no root
  (`invalid-dom-document-element-lang`, run under Node with a stand-in
  root: `undefined`).
- `getComputedStyle(element)`, of one argument, answers the element's
  resolved style, whose `width` getter answers the property's resolved
  value serialized, a string. It updates the document's style, which runs
  no code of the program's: the empty footprint.
- `navigator.userAgent` and `navigator.platform` are `NavigatorID`'s
  getters, strings. Asserting `navigator` to a record whose `userAgent` is
  writable is refused: the host gives a getter only
  (`blocker-pretext-navigator`).

The browser overlay states nullable `document.body` and `document.head`, and
`createElement("span")` at an element with a readonly `style` view that may be
undefined outside HTML documents. A present style has a distinct
inline-style host marker and `setProperty(string, string, string | undefined)`.
Assignment to `cssText` takes a string; assignment to an element's `textContent`
takes a string or null. Each assignment lowers to a host call returning its
assigned value, with unrestricted effects on normal and exceptional exits.
Computed style retains its readonly width view and cannot satisfy the inline-style
setter's marker.

An element's `appendChild` and `removeChild` take and return an element. The host
returns the supplied child on normal completion; the contract promises its element
type. `getBoundingClientRect()` returns a host rectangle with readonly numeric
`width`. Each of these, inline `setProperty`, the `cssText` and `textContent`
assignments and `createElement("span")` is within the empty footprint, on
normal return, by the reason each states:

- `createElement("span")` makes a fresh element: `span` is no valid custom
  element name and no `is` option is passed, so no constructor runs.
- A write of an element's inline style (`cssText`, `setProperty`) and of its
  text (`textContent`) changes the element's style attribute or its children,
  host slots the model holds no location of. A custom element's attribute
  reaction is the only code such a write runs synchronously, and mutation
  observers are notified in a later microtask.
- An insertion or removal (`appendChild`, `removeChild`) changes the tree, and
  `getBoundingClientRect()` and `getComputedStyle` update style and layout,
  which run no script; a custom element's connected and disconnected
  reactions and the legacy mutation events (`DOMNodeInserted`,
  `DOMNodeRemoved`, `DOMSubtreeModified`, `DOMAttrModified`), dispatched
  synchronously where a host still fires them, are the code an insertion or
  a removal may run.

A program defines no custom element: `customElements` and the element
constructors are no globals the fragment reads (`invalid-dom-custom-element`,
run under Node with stand-ins). The custom elements and mutation-event
listeners of the page are external code; the [trust surface](DESIGN.md#trust-surface)
states that none of them reaches a location the program holds, by calling
the program or otherwise (`dom-span-keeps-lengths`).

The assumptions concern browser implementations of [DOM](REFERENCES.md#dom),
[HTML](REFERENCES.md#html), [CSSOM](REFERENCES.md#cssom), and
[Web IDL](REFERENCES.md#web-idl), with their stated members retaining host behavior.
`navigator.userAgent` and `navigator.platform` are readonly browser strings.
The source checks the nullable root before using it as a parent and checks
span style before writing it. A non-HTML document may return an element
without style. Browser execution evidence is required separately from
structural stand-ins and the calculus proof.

The context's text drawing state is the host's: the model holds no
location of it, as it holds no element of a view of bytes. A read `o.k`
and a write `o.k = v`, with TypeScript typing `o` as 2D contexts only (each
part a context or an intersection with one, as `"lang" in o` narrows it),
at a key the context states a getter or a setter for, are calls of the
intrinsics stating them. The named access is read in either spelling,
`o.k` or `o["k"]` at a string literal key, which TypeScript gives one
meaning; an optional chain at the read or the write is not the reviewed
form (`invalid-canvas-bracket-optional`):

```math
⟦o.k⟧=\%\mathrm{CanvasGet{:}k}\%(⟦o⟧)\qquad ⟦o.k=v⟧=\%\mathrm{CanvasSet{:}k}\%(⟦o⟧,⟦v⟧)\ \ \textsf{canvas-accessors}
```

```math
\begin{aligned}
\%\mathrm{CanvasGet{:}font}\%&\colon(\mathit{Context})\Rightarrow_\emptyset\mathtt{string}\qquad
\%\mathrm{CanvasGet{:}letterSpacing}\%\colon(\mathit{Context})\Rightarrow_\emptyset\mathtt{string}\mid\mathtt{undefined}\\
\%\mathrm{CanvasSet{:}k}\%&\colon(\mathit{Context},\ V_k)\Rightarrow_\emptyset V_k\qquad
V_{\mathtt{font}}=V_{\mathtt{letterSpacing}}=V_{\mathtt{lang}}=\mathtt{string},\\
V_{\mathtt{fontKerning}}&=\texttt{"auto"}\mid\texttt{"normal"}\mid\texttt{"none"},\quad
V_{\mathtt{textRendering}}=\texttt{"auto"}\mid\texttt{"optimizeSpeed"}\mid\texttt{"optimizeLegibility"}\mid\texttt{"geometricPrecision"}
\end{aligned}
```

A getter serializes the context's state: `font` its font, `letterSpacing`
its letter spacing, `undefined` in a host that predates the attribute
(Safari before 18), where no object of the context's chain holds the key.
A setter converts the value by Web IDL's DOMString, which runs no code on a
string, and parses it, setting the context's state or, for a value it does
not parse or no enumeration value names, keeping it; in a host that
predates the attribute the assignment creates an own data property of the
context, which no stated member reads. Each runs no code of the program's
and changes the context's state alone, which the model holds no location
of: within the empty footprint. A read is a call, not a path, so no read of
`font` is narrowed by an earlier one: the setter changes what the getter
answers (`invalid-dom-canvas-font-after-set`). Any other write of a
context is refused by the write rule, a host object holding no invariant
field.

The globals, each declared in the DOM library and read through
[the overlay](#the-overlay) at its declaration's text: `OffscreenCanvas` is
only constructed, at
$`(\mathtt{number},\ \mathtt{number})\Rightarrow_\emptyset\mathit{Canvas}`$
(Web IDL's `[EnforceRange] unsigned long long` runs no code on a number
and throws a `TypeError` outside the range); `document` and `navigator`
are constants of $`\mathit{Document}`$ and $`\mathit{Navigator}`$
(`library-constant`): `Window`'s attributes, `document`
`[LegacyUnforgeable]`, each answering the one object the global holds;
`getComputedStyle` is called at $`(\mathit{Element})\Rightarrow_\emptyset\mathit{Style}`$.
A worker defines no `document` and Node no `OffscreenCanvas`, so a client
tests each with `typeof` first. `typeof X` of such a global, `X` with an
entry naming a `typeOf` intrinsic, is a call of it, which answers the
strings `typeof` answers of the value or of no binding:

```math
\frac{\omega\in\Omega\quad \omega=(x,\ \cdot,\ \mathsf{text}(d),\ \mathsf{typeOf}\ \tau)}
     {⟦\mathtt{typeof}\ x⟧=\tau()}\ \textsf{library-typeof}
\qquad
\tau\colon()\Rightarrow_\emptyset\texttt{"undefined"}\mid\texttt{"object"}\ (\texttt{"function"}\ \text{for}\ \mathtt{OffscreenCanvas})
```

Its comparison with a literal is a comparison of strings, which narrows
nothing, so both branches are checked (`invalid-dom-typeof-absent`, run
under Node, which defines no `document`: the branch reads past an array's
end). Every other reference reads the value the host defines, and throws a
`ReferenceError`, an outcome, in a host that defines none.

That each of these objects behaves as stated rests on a host assumption
([trust surface](DESIGN.md#trust-surface)): the host implements these
interfaces of the HTML, DOM and CSSOM standards, each value of a stated
type is the host's platform object of that interface, and, under the
approved policy that standard objects and prototypes are not tampered
with, each stated member is the interface's own attribute or operation on
its prototype, no object before it on the chain holding the key, and the
globals hold the host's objects. A spread of a context is refused
(`invalid-dom-canvas-spread`, run under Node with a stand-in whose class
defines `font`: the copy's `font` is `undefined`). The cases are
`dom-canvas-context`, `dom-canvas-create`,
`blocker-pretext-canvas-context-type`, `blocker-pretext-document`,
`blocker-pretext-offscreen-canvas` and `blocker-pretext-get-computed-style`.

### `JSON` and `Error`

Overloads stated alike are one signature. A statement may name a library
interface (`Set<T>`, read through [its overlay](#prototype-contracts)) or a
declaration no library has, which joins the document with the entry:

```math
\mathsf{JsonValue}=\mathsf{null}\mid\mathsf{boolean}\mid\mathsf{number}\mid\mathsf{string}\mid\mathsf{readonly}\ (\mathsf{JsonValue}\mid\mathsf{undefined})[\,]\mid\{\mathsf{readonly}\ [k:\mathsf{string}]:\mathsf{JsonValue}\}
```

(`JSON.stringify`'s parameter), and

```math
\mathsf{ParsedJson}=\mathsf{null}\mid\mathsf{boolean}\mid\mathsf{number}\mid\mathsf{string}\mid\mathsf{ParsedJson}[\,]\mid\{[k:\mathsf{string}]:\mathsf{ParsedJson}\}
```

(`JSON.parse`'s result). [ECMA-262](REFERENCES.md#ecma-262)'s `JSON.parse`
without a reviver builds a fresh array (ArrayCreate) with an element at every
index below its length for each JSON array, and a fresh ordinary object of
`%Object.prototype%` for each JSON object, defining every member as an own
data property (CreateDataProperty: a `"__proto__"` member becomes an own key
and sets no prototype); InternalizeJSONProperty runs only with a reviver. In
the model an object of a dictionary type owns no prototype key, and a read at
a key `Object.prototype` may provide is refused, so an ordinary object meets
the dictionary arm. The arms are writable, as the client may go on writing
what is fresh. `JSON.parse` runs no code of the client's and writes only
what it allocates, also before it throws a SyntaxError: the empty
footprint, on a throw too. A reviver is client code: the call is read with
the text only (`invalid-json-parse-reviver`). A dictionary arm is no array
(its members own no prototype key), so `Array.isArray` of a `ParsedJson`
leaves its array arm, whose `map` stays dense (`json-parse-data`).
`ParsedJson` is a `JsonValue`: each of its arms is one read-only. A
`JsonValue` array owns no `toJSON` (the arrays' own-key exclusion,
[arrays](SOURCE-MODEL.md#arrays)), inherits none (no object along its chain
holds one, a host assumption), and holds `JsonValue`s or `undefined`.
Its readable element contract admits holes. ECMA-262's SerializeJSONArray
reads each index below the captured length and writes `null` when
SerializeJSONProperty returns `undefined`; this covers both a hole and an
explicit `undefined`, recursively at every array depth
(`json-stringify-sparse`, `blocker-round-mapped-json`). Neither
`Array.prototype` nor `Object.prototype` owns a numeric key
([trust surface](DESIGN.md#trust-surface)). Root `undefined` is outside
`JsonValue`, since its serialization returns `undefined`
(`invalid-json-stringify-undefined`, run under Node). A nested array element
with a callable `toJSON` is outside this contract too
(`invalid-json-stringify-sparse-hook`, run under Node: the hook shrinks
the array visited by an enclosing `map`).
A dictionary owns no prototype key and holds `JsonValue`s at every string key
it owns, none callable: a member `JSON.parse` defines under the name
`"toJSON"`, at any depth, is JSON data, which `JSON.stringify` reads and does
not call (`json-parse-stringify-tojson-member`, run under Node). At a `JsonValue`, `JSON.stringify` reads own data properties,
calls no `toJSON` and no getter, and allocates its string, so it returns a
string and states the empty footprint, on a throw too (a cycle); so does `Error`
at a string message, which it stores without conversion code
([exceptional footprints](SOURCE-ELABORATION.md#exceptional-footprints);
`map-stable-json-error`,
`json-stringify-recursive`, `json-stringify-arrays`). A record a declaration
types by its fields (an interface, a type literal) is no `JsonValue`: a
record is open, and nothing bounds the own string keys it does not declare,
one of which may hold a `toJSON` (`invalid-json-stringify-record`, run under
Node: `JSON.stringify` of it returns the hook's `undefined`). An
array owning a `toJSON` is no array (`invalid-array-own-tojson`, run under
Node: `JSON.stringify` of it returns the hook's `undefined`); neither an
inherited declaration (`invalid-array-tojson-inherited`), a write
(`invalid-array-tojson-write`), an alias (`invalid-array-tojson-alias`,
`invalid-array-tojson-view`) nor
an element at `unknown` (`invalid-json-stringify-hidden-hook`) gives one.
A declaration merging a `toJSON` into the global `Array`, `ReadonlyArray` or
`Object` states a hook the host's prototypes do not hold: a merged member is
admitted only where the overlay reviews it at the same contract ([source fragment](SOURCE-FRAGMENT.md)), so a unit an
array reaches under such a merge is refused at the first array type the
reader meets (`invalid-merged-array-param`,
`invalid-merged-readonly-array-param`); in `invalid-merged-array-callback`
and `invalid-merged-readonly-array-callback`, whose callbacks take an array
by context, that is a written annotation.
`JSON.stringify` is read with a replacer that
is `null`, absent or a list of keys (primitive numbers and strings, read by
length and index), and an indent that is a primitive number or string:
none runs code (`json-stringify-space`). A boxed key or indent would run
its `toString` or `valueOf` (`invalid-json-stringify-boxed-key`,
`invalid-json-stringify-boxed-space`, run under Node). A `toJSON` hook and a
replacer function run code of the client's, which may write what a footprint
excludes (`invalid-json-stringify-tojson`, `invalid-json-stringify-replacer`,
each run under Node).

`Error` is read with a message and options. After converting the message,
[ECMA-262](REFERENCES.md#ecma-262)'s `Error ( message [ , options ] )` runs
InstallErrorCause: where the options are an object and `HasProperty(options,
"cause")` holds, it reads `Get(options, "cause")` and defines the value as the
error's own non-enumerable data property `cause`. The options are stated at

```math
\mathsf{ErrorOptions}=\{\mathsf{readonly}\ \mathit{cause}?:\mathsf{unknown}\}\mid\mathsf{undefined}
```

and the construct, called or with `new`, at

```math
\frac{\mathit{lib}(\mathtt{Error})\quad \omega\in\Omega\quad
      \omega=(\mathtt{Error},\ \cdot,\ \mathsf{text}(s),\ \mathsf{stated}\ (\mathsf{string},\ \mathsf{ErrorOptions})\Rightarrow\mathsf{Err})}
     {⟦s⟧_\Omega=\mathsf{new}(\mathsf{string},\ \mathsf{ErrorOptions})\Rightarrow\mathsf{Err}\quad\text{within}\ \varnothing,\ \text{on a throw too}}\ \textsf{library-error-options}
```

with $`\mathsf{Err}`$ the object owning neither `message` nor `name`, whose link
holds both, strings
([a class extending `Error`](SOURCE-ELABORATION.md#a-class-extending-error)):

```math
\mathsf{Err}=\{\texttt{[[proto]]}{:}\,\{\mathsf{readonly}\ \mathit{message}:\mathsf{string};\ \mathsf{readonly}\ \mathit{name}:\mathsf{string}\}\}\ \text{owning neither key}
```
Neither step runs code at $`\mathsf{ErrorOptions}`$: no object is a proxy, a
value meeting a stated field holds it as a data property, and
`Object.prototype` owns no `cause` ([trust surface](DESIGN.md#trust-surface)).
A type not stating `cause` is open at it, and no rule derives it at
$`\mathsf{ErrorOptions}`$: the object may own a getter there, which `Get` runs
(`invalid-error-options`, `invalid-error-options-spread`, run under Node). A
getter written at `cause` and a proxy are outside the fragment
(`invalid-error-options-getter`, `invalid-error-options-class-accessor`,
`invalid-error-options-proxy`, run under Node). The error's own `cause` is not stated: a read of it is refused
(`invalid-error-cause-read`), and a write of it is reserved, as `stack`'s
is ([reserved writes](SOURCE-ELABORATION.md#reserved-writes)). The host is
trusted to follow ECMA-262's description of the `Error` constructor
(`error-options`, `map-stable-json-error`).

The constructor's normal result also states `nonHostObject`, the ordinary
object arm of [host exclusion](HOST-FAMILIES.md#excluding-host-values), and
the existing `freshObject` effect: each own location belongs to the
allocation. `OrdinaryCreateFromConstructor` allocates that object before
installing its message and cause. The allocation has a fresh identity and
reaches no client code before the constructor returns. String messages and
the checked options run no client code. This contract uses the standard-object assumption
of the [trust surface](DESIGN.md#trust-surface). The library's structural
`Error` interface retains its existing contract.

The existing [merge checks](EXPRESSION-TYPING.md#allocation-from-parts) validate
`Object.assign` onto a constructed target at an audited native constructor
binding whose contract allocates an unpublished identity. The standard global
`Error` is such a binding; a local or parameter of the same name has a
different declaration descriptor. Every constructor signature must also
state both `freshObject` and the empty footprint with no receiver exception.
Own-location freshness alone permits a shared object with no own keys, so it
does not establish this source requirement. In the copy,
the target's prototype value is retained and source properties are copied
in order. `blocker-prep-assign-error-value` covers called and constructed
Errors with a code field and an optional cause. A constructor returning a
shared object needs a stronger contract (`invalid-assign-constructor-alias`).
`ObjectMerge.merge_values_safe` proves the modeled copy's safety; the native
allocation and its correspondence with this lowering are source-contract
obligations under the stated trust.

`TypeError` is read, with `new`, at the same two statements: ECMA-262's
`NativeError ( message [ , options ] )` runs `Error`'s steps, with
`TypeError.prototype` as the error's prototype, an object whose `name` is
`"TypeError"` and which inherits from `Error.prototype`. So the construct
is stated at $`\mathsf{Err}`$ too, within $`\varnothing`$, on a throw too:

```math
\frac{\mathit{lib}(\mathtt{TypeError})\quad \omega\in\Omega\quad
      \omega=(\mathtt{TypeError},\ \cdot,\ \mathsf{text}(s),\ \mathsf{stated}\ (\mathsf{string},\ \mathsf{ErrorOptions})\Rightarrow\mathsf{Err})}
     {⟦s⟧_\Omega=\mathsf{new}(\mathsf{string},\ \mathsf{ErrorOptions})\Rightarrow\mathsf{Err}\quad\text{within}\ \varnothing,\ \text{on a throw too}}\ \textsf{library-type-error}
```

and at the message alone, $`(\mathsf{string})\Rightarrow\mathsf{Err}`$
(`type-error-construct`, run under Node); options typed without `cause` are
refused as `Error`'s are (`invalid-type-error-options`, run under Node).
The host is trusted to follow ECMA-262's description of the `TypeError`
constructor, as of `Error`'s;
`RangeError` is read alike, with `RangeError.prototype`, whose `name` is
`"RangeError"`, as the error's prototype (`range-error-construct`, run
under Node). `TypeError` and `RangeError` called without `new`, `instanceof`
of either and `AggregateError` have no entry.

The library's `Error` interface, its members declared as reviewed, is read as
what `Error` constructs:

```math
\frac{\mathit{lib}(\mathtt{Error})\quad \mathsf{members}(\mathtt{Error})\subseteq\{\mathit{name}:\mathsf{string},\ \mathit{message}:\mathsf{string},\ \mathit{stack}?:\mathsf{string},\ \mathit{cause}?:\mathsf{unknown}\}}
     {⟦\mathtt{Error}⟧=\mathsf{Err}}\ \textsf{library-error-type}
```

so an error the program builds, by `Error` or by a class extending it, meets
it (`error-name`, `blocker-error-options-return`,
`blocker-error-super-options-return`, run under Node). By
[ECMA-262](REFERENCES.md#ecma-262), `Error.prototype.name` is a data property
whose initial value is `"Error"`, writable, not enumerable and configurable,
as every data property of a built-in prototype is; each NativeError's
prototype and `AggregateError.prototype` holds its constructor's name the
same way. An error `Error` constructs owns no `name` and reads this one; so
does an instance of a class extending `Error`, whose prototype holds no `name`
(the parser refuses a member, a parameter property and a constructor's
`this.name = e` of that name, `invalid-error-subclass-name-field`,
`invalid-error-subclass-name-write`, run under Node). The model states the
name on the error's link, `"Error"` where a class constructs it, so a read,
a destructuring and `in` find it and neither a copy nor `Object.keys` takes
it, as in JavaScript. A write of `name` onto an error creates an own
enumerable property in JavaScript, as a write does in the model, so `name`
is no reserved key; the calculus refuses the write at $`\mathsf{Err}`$, which
excludes an own `name`, and an error meets no record owning `name`
(`invalid-error-name-write`, run under Node: a number written over it). A
copy of an error lacks `name` (`invalid-error-name-spread`, run under Node).
The engine's `stack`, an own accessor in V8 whose getter may run
`Error.prepareStackTrace`, and the `cause` the options give are left
unstated: a read of either is refused. `cause?: unknown` admits every value
an error holds or lacks. Inside the program `stack` is read only by calls
whose contracts state no footprint where they read it and nothing of
`stack` in their results: Node's `structuredClone` (an `unknown` result),
`assert.throws` with a validation object (`void`),
`assert.ifError` of an error, which reads it as it throws, where its stated
empty footprint does not apply, and an `assert` call's failure where it
builds an `AssertionError` (observed under Node: each calls an installed
`Error.prepareStackTrace`). Every other operation reading it is refused
(`e.stack`; `console.log`, `console.error`, `String`, a template literal or
`+` of an error; `JSON.stringify`). `stack?: string` is an obligation on
the errors the program gives external code at a type stating `stack`
(TypeScript's `Error`): returned, thrown, rejected, passed to external code
or a callback, or written where such a type is stated. V8's `stack` reads a
string unless an `Error.prepareStackTrace` returns another value or code
writes another value through its setter (observed under Node: a hook
returning 5, or `e.stack = 5`, makes it a number, still not enumerable; the
source writes no `Error.prepareStackTrace` and no `stack`). The trust this reading states:
`Error.prototype` holds `name` as a data property whose value is `"Error"`
throughout execution: external code installs no accessor there and writes no
other value (`invalid-error-prototype-name-getter`, run under Node: a getter
returns a number; the source reaches neither `Object.defineProperty` nor
`Error.prototype`); an error the program gives external code at a type
stating `stack` reads a string at `stack` wherever `in` finds it, whenever external code reads it: external code installs no `Error.prepareStackTrace` returning
another value for it and writes no other value there; and a value a unit receives at `Error`, or at an
interface extending it, meets the
[caller contract](DESIGN.md#trust-surface)'s clause for errors.

### `Array.isArray` and `instanceof Array`

An entry may
read a member as a test of the
calculus (`test`), and the variable's declaration as the right operand of
`instanceof`:

```math
\frac{\mathit{lib}(\mathtt{Array})\quad \omega\in\Omega\quad
      \omega=(\mathtt{Array},\ \mathtt{isArray},\ \mathsf{text}(s),\ \mathsf{test}\ \mathsf{isArray})}
     {⟦\mathtt{Array.isArray}(e)⟧=\mathsf{test}\ \mathsf{isArray}\ ⟦e⟧}\ \textsf{library-test}
\qquad
\frac{\mathit{lib}(\mathtt{Array})\quad \omega\in\Omega\quad
      \omega=(\mathtt{Array},\ \cdot,\ \mathsf{text}(d),\ \mathsf{test}\ \mathsf{isArray})}
     {⟦e\ \mathtt{instanceof}\ \mathtt{Array}⟧=\mathsf{test}\ \mathsf{isArray}\ ⟦e⟧}\ \textsf{library-instanceof}
```

The branch rule is the tag rule on $`\mathsf{isArray}`$
([SEMANTICS](SEMANTICS.md#operational-language)); the declared guard `arg is
any[]` is not read.

### `Promise` and `Symbol`

An entry may read a member, or a construct signature, as
a call of an [intrinsic](#async-functions-and-await) stating the same step
(`intrinsic`), instantiated at each call by $`\textsf{instances}`$:

```math
\frac{\mathit{lib}(x)\quad \omega\in\Omega\quad
      \omega=(x,\ m,\ \mathsf{text}(s),\ \mathsf{intrinsic}\ \iota)}
     {⟦x.m(\vec e)⟧=\iota(⟦\vec e⟧)}\ \textsf{library-intrinsic}
\qquad
\frac{\mathit{lib}(x)\quad \omega\in\Omega\quad
      \omega=(x,\ \cdot,\ \mathsf{text}(s),\ \mathsf{intrinsic}\ \iota)\quad s\ \text{a construct signature}}
     {⟦\mathsf{new}\ x(\vec e)⟧=\iota(⟦\vec e⟧)}\ \textsf{library-construct-intrinsic}
```

`Promise.resolve(v)` is `%PromiseResolve%(v)`, `Promise.resolve()` is
`%AsyncComplete%()`, `Promise.all` is `%PromiseAll%`, `Promise.reject` is
`%PromiseReject%` and `new Promise` is `%NewPromise%`. `Symbol.for(k)` is
`%SymbolFor%(k)` and `Symbol.keyFor(s)` is `%SymbolKeyFor%(s)`, members that
read no receiver; so `Symbol` called and read through them is a value of its
call signature alone, a fresh symbol of a string or number description:

```math
\%\mathrm{SymbolFor}\%:(\mathsf{string})\Rightarrow\mathsf{symbol}
\qquad
\%\mathrm{SymbolKeyFor}\%:(\mathsf{symbol})\Rightarrow\mathsf{string}\mid\mathsf{undefined}
```

### Symbol keys

A computed key `[k]`, in a type, a literal or a read,
names a `const k: unique symbol` (or a readonly property so declared), and
the symbol it names is what made the constant: `Symbol()` makes a fresh one,
the declaration's own, and `Symbol.for(s)`, with $`s`$ a string literal, the
registry's symbol for $`s`$, which every constant made so holds. A declared
constant (`declare const`) holds its own. Any other initializer is refused,
the symbol it holds not being known:

```math
\mathrm{sym}(k)=\begin{cases}
\sigma_k & k=\mathtt{Symbol}(\ldots)\ \text{or}\ \mathtt{declare\ const}\ k\\
\sigma_{\mathtt{for}\,s} & k=\mathtt{Symbol.for}(s)
\end{cases}
```

So two constants made by `Symbol.for` of one string name one key, and a
type naming both names that key twice, which is refused, though TypeScript
types each constant a distinct `unique symbol`.

### Merged library interfaces

A declaration outside the standard library may merge a member into an
interface a unit reads at TScert's reviewed contract: `Object` or `Function`
(in every unit that reaches the declarations), `Array`, `ReadonlyArray` or a
primitive's wrapper (where an array or the primitive's member reaches the
unit), and the interfaces those contracts name with their library bases
(`Iterator`, `ArrayIterator`, `IteratorObject`). Every value of the interface
is read at the overlay, TScert's reviewed interpretation of the host's
prototype. A merge states a member of every value of the type and installs
nothing at run time, so a member the overlay does not review at that
contract (a `toJSON` stating that every array or object holds a hook) would
be erased from the annotations it changes: such a merge is refused
(`invalid-merged-array-param`, `invalid-merged-readonly-array-callback`,
`invalid-merged-array-generic-param`, `invalid-merged-object`, `invalid-merged-function`, `invalid-merged-iterator`,
`invalid-merged-iterator-set`, `invalid-merged-values-iterator`,
`invalid-merged-string`; the `collections-*` cases, under Node's types).

A member a merge states at a reviewed contract is read at the reviewed
translation, its corrections and effects included, from the reviewed
signature where the project's library declares none: Node's `at` polyfill
(`RelativeIndexable<T>`) under ES2021 (`node-at-polyfill`). Contracts are
compared as the type reader reads them, the merged declaration and the
reviewed signature alike: binders by position, a base at the arguments each
heritage path gives it, a member's own binders with their bounds,
optionality, each overload on its own; a parameter's name is no part of a
contract (`merged-restated-at`, `merged-renamed-at`,
`invalid-merged-narrowed-at`, `invalid-merged-two-paths-at`). A form the
comparison does not read (a named type, a computed key, a call, construct or
index signature, a base outside the merge) is refused. An interface a source
names (`Iterable<T>`) is read at its merged declarations, not at a reviewed
contract, so a merge into it is read, not erased: a required member it adds
is one an array does not meet (`invalid-merged-iterable`; unmerged,
`array-iterable`).

### Node's `process`

Node's `process` and `console` are read through the overlay at the members
the repository's code uses, each pinned to its declaration in the pinned
`@types/node` installations, their origin the package `@types/node`. A member read at a stated contract,
and every reviewed method, is a readonly view: no write of it is admitted,
through `process` or through the process a registration returns
(`invalid-node-process-replace-result`, `invalid-node-process-replace-alias`).

- `process.argv`: an array of strings Node builds at start-up, read as
  $`\mathtt{readonly\ string}[\,]`$. The property is writable: no code
  replaces it or writes a non-string into it, an assumption.
- `process.execPath`, a string, and `process.pid`, a number.
- `process.execArgv`: the Node options the process started with, an array
  of strings built at start-up, read as `argv` is,
  $`\mathtt{readonly\ string}[\,]`$, with the same assumption.
- `process.platform` and `process.arch`: the names of the operating system
  and the processor, strings fixed at start-up; their declared unions of
  names are read as `string` (`node-process-platform`).
- `process.env`: an object whose own entries hold strings and on which no
  accessor can be defined (`defineProperty` with a getter throws), its chain
  a prototype holding `constructor` and then `Object.prototype`: read as the
  readonly dictionary $`\{[k:\mathtt{string}]:\mathtt{string}\mid\mathtt{undefined}\}`$,
  at no key a prototype may provide (the dictionary rule;
  `invalid-collections-process-env`). A write is refused where it is written
  (`node-process-env-write`, a gap): an assignment converts its value by
  ToString, which runs an object's `toString`, stores `undefined` as the
  string `"undefined"` and throws on a symbol, and a new key is visible
  through every alias of the object, which the model's key addition, a copy
  of a local object, does not represent ([WORK.md](../WORK.md#nodes-process)).
- `process.exit(code)` at a number or nothing: `never`, stating no effect. It
  runs the `exit` listeners synchronously, and one may throw into the caller
  (`invalid-node-process-exit-handler`, run under Node).
- `process.kill(pid, s)` at a number and an admitted signal $`\mathsf{Sig}`$:
  `true`, a throw, or the process ending; neither delivery nor termination is
  promised, and no effect is stated.
- `process.on(e, f)` and `process.once(e, f)` at a named event: `exit` and
  `beforeExit`, whose listener is called with the exit code, a number, and
  $`\mathsf{Sig}=\texttt{"SIGINT"}\mid\texttt{"SIGTERM"}\mid\texttt{"SIGHUP"}\mid\texttt{"SIGUSR1"}\mid\texttt{"SIGUSR2"}`$,
  whose listener is called with the signal's name, each with the process as
  `this` (`node-process-listeners`, run under Node, `beforeExit` emitted again
  after its listener scheduled another job). The listener is a value of
  the checked callable type $`(\mathtt{number})\Rightarrow\mathtt{unknown}`$ or
  $`(\mathtt{string})\Rightarrow\mathtt{unknown}`$, stating no effect; a
  listener of another parameter type is refused
  (`invalid-collections-process-listener`). Registering emits `newListener`, and
  `once`'s removal `removeListener`, synchronously: the call states no
  effect, its throw included, and returns the process. An event known only as
  a string, a meta-event, or an event no entry lists (`message`) is refused
  (`collections-process`; `invalid-node-process-meta-event`,
  `invalid-node-process-message-event`); so are `emit`, reading listeners back
  and replacing a method, which no entry lists.
- `console.log` and `console.error`, of the DOM's library and Node's, at
  primitive arguments, stating no effect (`node-console`). Writing the text
  calls the output stream's `write`, a property other code may replace while
  `console.log` keeps its identity, and a stream calls listeners other code
  registered: no effect is stated, which covers that code.

A listener runs after the unit that registered it, between synchronous jobs,
or inside an operation stating no effect (`process.exit`, `kill`, a
registration): its body is checked as any closure is, its captured mutable
state read at its declared types, no narrowing made at registration retained
(`invalid-node-process-listener-stale`, run under Node). At an `await`, the
ordinary effect of `%Await%` drops every fact another job may change. The
scheduling is a host assumption ([trust surface](DESIGN.md#trust-surface)):
the calculus does not prove Node's scheduler.

### Module metadata

**Audited against:** Node 26.13.0, `src/module_wrap.cc`
(`DefaultImportMetaObjectInitializer`) and
`lib/internal/modules/esm/loader.js` (`createImportMetaResolve`,
`resolveSync`); `@types/node` 22.20.2 and 22.10.7.

A read of a member of `import.meta` is a call of an intrinsic stating no
effect, whose value is `unknown`: `import.meta.k` is $`\%\mathsf{ImportMeta{:}}k\%()`$
for $`k\in\{\mathtt{url},\mathtt{dirname},\mathtt{filename}\}`$, and
`import.meta.resolve(s)` at one argument is
$`\%\mathsf{ImportMeta{:}resolve}\%(s)`$ at
$`s:\mathtt{string}`$. Each member is pinned to its declaration in
`@types/node`'s `ImportMeta`. Every reference reads a member by name, and
`resolve` appears only as a call's callee; any other reference, which would
hand the object to other code, is refused (`invalid-import-meta-escape`,
run under Node: code handed the object writes a number at `url`). A use of
a member as a string checks it first (`import-meta`).

The module's first evaluation of `import.meta` fills a fresh object, with a
null prototype, from the module's wrapper. Other code reaches the wrapper
of a module it requires, through `require.cache`, and may write it or
define getters on it:

- `url` is the wrapper's `url`, copied whatever value it holds
  (`invalid-import-meta-url`, run under Node: a number);
- the wrapper's `isMain` is read, and a getter defined there runs code of
  any module's (`invalid-import-meta-stale`, run under Node: the getter
  empties a field the function tested before);
- `dirname` and `filename` are defined for a `file:` URL alone, as lazy
  data properties whose first read converts the URL to a path in native
  code; a module at another URL (a `data:` module, a URL a resolve hook
  chose) has neither (`invalid-import-meta-dirname`, run under Node);
- `resolve`, outside the loader hooks' worker thread, is a lazy data
  property whose first read makes the function by Node's own
  `createImportMetaResolve`; on that thread it is absent, and the call
  throws. The call converts the specifier by a template, the string
  itself, and resolves it through every resolve hook `module.registerHooks`
  and `module.register` installed, code of any module's, which may throw. A
  URL a hook returns is checked to be a string; where a hook throws an
  error with the code `ERR_MODULE_NOT_FOUND` or `ERR_UNSUPPORTED_DIR_IMPORT`
  and a truthy `url`, that `url` is returned, whatever value it holds
  (`invalid-import-meta-resolve`, run under Node), and without a truthy
  `url` the error is thrown again. Node ignores a second argument unless
  `--experimental-import-meta-resolve` is set.

A `vm` module whose own `initializeImportMeta` fills the object may hold
anything there, which the `unknown` values and the absent effect cover.

## Library modules

**Audited against:** `@types/node` 22.20.2 and 22.10.7 (`tools/package.json`,
`pipeline/library-project/package.json`); host
behaviour from Node 26.13.0's `lib/` sources, Node run without
`--experimental-vfs` (under it, a mounted virtual file system's provider
answers the `fs` functions), and probes run under Node 25.2.1 (2026-10-19)
and Node 26.13.0 (2026-11-05).

A value a client imports from one of Node's built-in modules (`node:fs`, or
`fs`; a specifier Node's `isBuiltin` answers true of) is read through the
reviewed overlay of library modules (`library-modules.mts`), and only where
an entry lists it: any other value of such a module, named, a namespace's
member or a default object's member, is refused where it is imported. The module is the one whose
ambient declaration (`declare module "os"`) holds the value's declarations,
however the client reaches it: a program module's re-export, by name or by
`export *`, binds the same export, so it is read at that module's entry for
the export's own name, and refused where none lists it
(`node-reexport-tmpdir`, `invalid-node-reexport-named`,
`invalid-node-reexport-star`, run under Node). No entry lists an enum, so
an enum of a Node module, which only an augmentation of its declarations
states, is refused before it is read: `declare module "node:crypto" { enum
argon2 { tag = 1 } }` states `argon2.tag` as 1, where Node's `argon2` is a
function whose `tag` is undefined (`invalid-node-augmented-enum`, run under
Node). A
declaration need not state what Node binds: `node:crypto` declares
`const fips: boolean`, and Node's module object holds a deprecated
accessor answering 0, which no named export holds
(`invalid-node-default-import-unreviewed`, run under Node). The class values
`Dirent` and `Stats`, which no entry lists, are refused alike
(`invalid-node-dirent-prototype-write`); a name imported for its type alone
is read as a type.
An entry names one overload of the function's declaration in Node's
declarations, with exactly the text it was reviewed against, its
$`\mathit{texts}`$ the text and the same overload's text in the other pinned
installation where they differ, and states the signature the host meets at
the arguments it admits, $`(\vec P)\Rightarrow R`$. With $`\Omega_m`$ the overlay, $`f`$
imported from module $`\mu`$ and $`O_f`$ the overloads TypeScript binds it to,
or, where $`f`$ is a `const` whose declared type is one interface of Node's
declarations holding call signatures alone, with no base but the standard
library's `Function` (`statSync: StatSyncFn`), those call signatures; a
`let`, another base or another member is refused
(`invalid-node-types-let-stat`, `invalid-node-types-heritage-stat`):

```math
\frac{\{\omega\in\Omega_m\mid \omega.\mathit{module}=\mu,\ \omega.\mathit{name}=f\}=\{\omega_1\ldots\omega_n\}\neq\emptyset\quad
      \forall i.\ \exists s\in O_f.\ \mathsf{text}(s)\in\omega_i.\mathit{texts}\quad
      \omega_i.\mathit{stated}=(\vec P_i)\Rightarrow R_i}
     {\Gamma(f)=\bigwedge_{i}(\vec P_i)\Rightarrow R_i}\ \textsf{library-module}
```

The declaration's types are not read, and neither are the types they name
(`Buffer`, `URL`, streams). Each statement is an assumption a result is
relative to, as an import's declared type is, and each says what the host
does at its parameters, where the declaration may say otherwise. A call is
unrestricted in its effect unless its entry states one. A statement may name
a type that no declaration file declares, which its entry defines: with
$`D_\omega`$ the definitions of $`\omega`$, each $`D\in D_\omega`$ joins the
document's definitions where $`\omega`$ is read, as a declaration a value's
type names does, and a definition's methods name it as their receiver
(`this`), so a method may return it. The entries:

- `execFileSync(file, args, options)` runs `file` and returns its standard
  output when it exits with status 0; a failure to run, a nonzero status, a
  signal, a timeout and output past `maxBuffer` throw. The output is a
  string at a text encoding and `null` where standard output is not piped to
  the parent, though the declaration says `string` at every text encoding
  (`invalid-node-exec-stdout-ignored`). It is stated at the options the
  host returns a string under: $`(\mathtt{string},\ \mathtt{readonly\ string[]},\ O)\Rightarrow\mathtt{string}`$ with

  `O = { encoding: "utf8"; input?: string; maxBuffer?: number; stdio?: readonly [S, "pipe", S]; env?: { readonly [k: string]: string | undefined } }`,
  `S = "pipe" | "ignore" | "inherit"`.

  The host copies the options' own properties and converts each value `env`
  owns to a string before it reads the `stdio` array the copy shares; an
  object value's `toString` may set `stdio[1]` to "ignore", and the result is
  then `null` (`invalid-node-exec-env-object`). A record type states nothing
  of the keys it does not name, so `env` is stated at strings. Every other
  option the host reads it validates without converting, throwing on a type
  it does not accept: an object at each such key ran no code of the client's.
- `execFileSync` has a second stated form, the **restricted form**. Its
  options state every key the synchronous path reads, each at a type Node
  validates without running code of the client's:
  $`(\mathtt{string},\ \mathtt{readonly\ string[]},\ O_r)\Rightarrow\mathtt{string}`$ with

  `O_r = { encoding: "utf8"; stdio: readonly [S, "pipe", S]; input?: string; maxBuffer?: number; env?: undefined; shell?: false; cwd?: string; argv0?: string; detached?: boolean; uid?: number; gid?: number; windowsHide?: boolean; windowsVerbatimArguments?: boolean; timeout?: number; killSignal?: string | number }`.

  A record type is open, so a key it does not name may hold any value; a key
  it names at `undefined` or `false` is absent or holds that value. The form
  states the empty footprint on normal return and on a throw
  ([exceptional footprints](SOURCE-ELABORATION.md#exceptional-footprints)). A call
  meeting only the first form keeps an unrestricted effect. The audit of Node's
  `lib/child_process.js` and `lib/internal/child_process.js` covers every
  write the call makes before it returns, and before each throw: a
  validation error, a failure to spawn, and a failed command.

  - `normalizeExecFileArgs` and `normalizeSpawnArguments` copy `args`
    (`ArrayPrototypeSlice`) and the options (an object spread) into fresh
    objects.
  - `env` is absent or `undefined`, so the environment is a fresh copy of
    `process.env`. `copyProcessEnvToEnv` writes `NODE_V8_COVERAGE` into it,
    and, under the permission model, `copyPermissionModelFlagsToEnv` writes
    `NODE_OPTIONS`. With `options.env`, both write into the caller's object,
    and the host converts each of its values to a string, which runs an
    object value's `toString`.
  - `shell` is absent or `false`. A string or `true` runs
    `process.emitWarning` when arguments are passed, whose `warning`
    listeners are client code.
  - `cwd` is a string, which `getValidatedPath` checks as is; an object
    would be read as a file URL and its `pathname` converted.
  - `detached`, `uid`, `gid`, `argv0`, `windowsHide`,
    `windowsVerbatimArguments`, `timeout`, `maxBuffer` and `killSignal` are
    validated by type and range. A rejected value throws an error built from
    a primitive, after only the copies above were written.
  - `getValidStdio` pushes `undefined` into the caller's `stdio` array while
    it is shorter than 3. The stated tuple has length 3, so no push happens.
    Its reduction is a fresh array, which `spawnSync` stores before it writes
    the input pipe into it.
  - `execFileSync` writes the child's standard error through
    `process.stderr` when `stdio` is omitted. The restricted form requires
    `stdio`.
  - The input is a string (`Buffer.from`), and the outputs are decoded at
    `"utf8"`. The thrown error is the fresh `ret.error` or a fresh
    `genericNodeError`, with `ObjectAssign` copying the result onto it.
  - `for…in` over the environment copy reads `Object.prototype`, which
    holds no enumerable key under the
    [ordinary-prototype assumption](SOURCE-MODEL.md#exact-contracts-and-native-effects).

  The form also assumes that `NODE_DEBUG` does not name `child_process`:
  `debuglog` would otherwise write the options through `process.stderr`.
- `writeFileSync(file, data)` with a path and a string writes the string to
  the file as UTF-8 and returns `undefined`; a path it cannot write throws:
  $`(\mathtt{string},\ \mathtt{string})\Rightarrow\mathtt{undefined}`$.
  With options $`W`$ stating each property it reads (`getOptions`, then
  `flush`, `flag`, `encoding` and `mode`),
  $`(\mathtt{string},\ \mathtt{string},\ W)\Rightarrow\mathtt{undefined}`$ with

  `W = { mode: number; encoding?: "utf8"; signal?: undefined; flush?: boolean; flag?: "w" }`,

  it opens the file with that mode; a mode that is no 32-bit unsigned
  integer throws. Without `encoding: "utf8"` the host calls `fs.openSync`,
  `fs.writeSync` and `fs.closeSync` through the module's object, writable
  properties other code may replace, so the call states no effect
  (`node-fs-stat`).
- `mkdirSync(path, o)` with a string path and
  $`o=\{\mathtt{recursive}\colon\mathtt{true};\ \mathtt{mode}^?\colon\mathtt{number}\mid\mathtt{undefined}\}`$,
  the two properties it reads, creates the directory and the missing ones
  above it and returns the first it created, or `undefined` where the
  directory exists:
  $`(\mathtt{string},\ o)\Rightarrow\mathtt{string}\mid\mathtt{undefined}`$.
  `chmodSync(path, mode)` with a string and a number sets the mode and
  returns `undefined`:
  $`(\mathtt{string},\ \mathtt{number})\Rightarrow\mathtt{undefined}`$. A
  mode that is no 32-bit unsigned integer, or a path the host cannot
  change, throws; neither runs code of the client's (`node-fs-stat`).
- `statSync(path)` with a string path and no options returns a fresh `Stats`
  of what the path names, its symbolic links followed, and throws where the
  path names nothing (`throwIfNoEntry` defaults to true). The declaration is
  the constant `statSync: StatSyncFn`, whose call signature
  `(path: PathLike, options?: undefined): Stats` the entry names:
  $`(\mathtt{string})\Rightarrow S`$ with

  `S = { dev, mode, nlink, uid, gid, rdev, blksize, ino, size, blocks, atimeMs, mtimeMs, ctimeMs, birthtimeMs: number; isFile, isDirectory, isBlockDevice, isCharacterDevice, isSymbolicLink, isFIFO, isSocket(): unknown }`,

  the numbers writable. That the constructors' assignments define own data
  properties and that reading a test runs no code rest on a host assumption
  ([trust surface](DESIGN.md#trust-surface)): a `Stats` keeps its audited
  prototype chain, `Stats.prototype` → `StatsBase.prototype` →
  `Object.prototype`, whose two Node prototypes hold the seven tests,
  `_checkModeProperty`, the date getters `atime`, `mtime`, `ctime` and
  `birthtime` and the instant getters `atimeInstant`, `mtimeInstant`,
  `ctimeInstant` and `birthtimeInstant`, none named by $`S`$'s numbers, the seven tests data
  properties holding callable values throughout execution, also in external
  code. A getter in a test's place runs where the member is read, a read no
  call's effect covers (`invalid-node-stat-method-getter`, run under Node: a
  `map` callback reading `s.isFile` leaves a hole). A test calls
  `this._checkModeProperty`, a writable property of `Stats.prototype` other
  code may replace, so each is $`()\Rightarrow\mathtt{unknown}`$, its effect
  unrestricted (`invalid-node-stat-test-result`, run under Node: 7); a
  caller wanting a Boolean compares it with `true`. The date getters are not
  stated (`invalid-node-stat-date-getter`, run under Node: a replaced
  getter answers a number). An options object may hold a getter the host
  reads inside the call (`invalid-node-stat-options-getter`, run under
  Node). With options $`o`$ stating the two properties the host reads,
  $`o=\{\mathtt{bigint}\colon\mathtt{true};\ \mathtt{throwIfNoEntry}^?\colon\mathtt{true}\mid\mathtt{undefined}\}`$,
  it returns a fresh `BigIntStats`
  ([stated library types](#stated-library-types)), its numbers bigints,
  throwing where the path names nothing as without options:
  $`(\mathtt{string},\ o)\Rightarrow\mathit{BigIntStats}`$, stating no
  effect (`node-fs-stat-bigint`; `invalid-node-stat-bigint`, run under
  Node). That a `BigIntStats` owns its bigints and that reading a test runs
  no code rest on the assumption a `Stats` rests on, of its chain
  `BigIntStats.prototype` → `StatsBase.prototype` → `Object.prototype`.
- `readFileSync(path, "utf8")` with a string path returns the file's
  contents decoded as UTF-8; a path it cannot read throws:
  $`(\mathtt{string},\ \texttt{"utf8"})\Rightarrow\mathtt{string}`$
  (`node-fs-read`). Without an encoding it reads the file into a fresh
  `Buffer` ([stated library types](#stated-library-types)):
  $`(\mathtt{string})\Rightarrow\mathit{Buffer}`$, stating no effect, as it
  opens, reads and closes the file through `fs.openSync`, `fs.readSync` and
  `fs.closeSync`, writable properties of the module's object other code may
  replace (`node-bytes-buffer`).
- `existsSync(path)` with a string returns whether the path exists, and does
  not throw: $`(\mathtt{string})\Rightarrow\mathtt{boolean}`$.
- `mkdtempSync(prefix)` with a string creates a directory named by the prefix
  and six random characters and returns its path:
  $`(\mathtt{string})\Rightarrow\mathtt{string}`$; an encoding option, which
  may select a `Buffer`, is outside the stated call. `rmSync(path, options)`
  with a string path and `{ recursive: true, force: true }` removes the path
  and everything under it and returns `undefined`; the host reads the options'
  properties, so the call is unrestricted in its effect (`node-fs-temp`).
- `realpathSync(path)` with a string returns the canonical path, its
  symbolic links followed, and throws where the path does not exist:
  $`(\mathtt{string})\Rightarrow\mathtt{string}`$; an encoding option, which
  may select a `Buffer`, is outside the stated call
  (`invalid-node-realpath-options`).
- `spawnSync(command, args, options)` at options $`O`$ stating
  `encoding: "utf8"`, `stdio` and `env` absent, and an optional `timeout`,
  `cwd`, `maxBuffer` and `input`, runs the command and returns a fresh
  record:
  $`(\mathtt{string},\ \mathsf{readonly}\ \mathtt{string}[\,],\ O)\Rightarrow\{\mathtt{pid}\colon\mathtt{number};\ \mathtt{status}\colon\mathtt{number}\mid\mathtt{null};\ \mathtt{signal}\colon\mathtt{string}\mid\mathtt{null};\ \mathtt{stdout},\mathtt{stderr}\colon\mathtt{string}\mid\mathtt{undefined};\ \mathtt{error}^?\colon\mathtt{unknown}\}`$,
  stating no effect: the host reads the options' properties
  (`node-spawn-sync`). Both streams are piped, so each output is a string
  where the child ran and absent where it could not be spawned, which the
  declared `string` omits (`invalid-node-spawn-sync-stdout`, run under
  Node); `stdio` naming no pipe leaves it `null` and is outside the stated
  call (`invalid-node-spawn-sync-stdio`, run under Node).
- `readdirSync(path, o)` with a string path reads `o.encoding` and
  `o.signal`, then `o.recursive`, `o.encoding` and `o.withFileTypes` (Node's
  `lib/fs.js`). The four are stated,
  $`o=\{\mathtt{withFileTypes}\colon\mathtt{true};\ \mathtt{encoding}^?\colon\texttt{"utf8"}\mid\mathtt{undefined};\ \mathtt{recursive}^?\colon\mathtt{false}\mid\mathtt{undefined};\ \mathtt{signal}^?\colon\mathtt{undefined}\}`$,
  so under the caller contract ([trust surface](DESIGN.md#trust-surface))
  each is a data property whose reads agree. `recursive: true` collects
  entries from subdirectories; that walk is not audited, so it is refused
  (`invalid-node-readdir-recursive`, run under Node: a nested file appears in
  the result; [source fragment](SOURCE-FRAGMENT.md)). The call returns
  a fresh array of entries, whose constructors assign each its `name` and
  `parentPath`, writable strings; a path it cannot read throws, and the call
  states no effect (`node-readdir-dirents`). That the assignments define own
  data properties and that reading a test runs no code rest on a host
  assumption ([trust surface](DESIGN.md#trust-surface)): `Dirent` and `DirentFromStats` instances keep their audited prototype chains, `DirentFromStats.prototype` → `Dirent.prototype` → `Object.prototype`, whose two Node prototypes hold data properties only, the seven `is…` tests among them callable throughout execution, also in external code.
  An accessor on either prototype or on an inserted ancestor breaks the
  first two, and a replaced or deleted test the third
  (`invalid-node-dirent-name-accessor`, `invalid-node-dirent-method-getter`,
  `invalid-node-dirent-chain-insert`, `invalid-node-dirent-test-replaced`,
  run under Node). A program reaches neither prototype: a class value's
  `prototype`, an entry's `constructor`, `Object.getPrototypeOf` but its
  comparison with `Object.prototype`, `Object.setPrototypeOf`,
  `Object.defineProperty` and `Reflect.set` are refused
  (`invalid-node-dirent-prototype-write`, run under Node,
  `invalid-node-dirent-constructor-prototype`,
  `invalid-node-dirent-get-prototype`, `invalid-node-dirent-set-prototype`). `encoding: "buffer"` names the entries by
  Buffers, and options of a type stating no `encoding`, or no `signal`, may
  hold it or a getter switching it between the reads
  (`invalid-node-readdir-buffer-encoding`, `invalid-node-readdir-options-alias`,
  `invalid-node-readdir-options-signal`, run under Node). An entry is a
  `Dirent`, or, where the directory reports an unknown type, a
  `DirentFromStats` built from `fs.lstatSync`; its seven `is…` tests dispatch
  through prototypes other code may change (`Stats.prototype`'s call
  `this._checkModeProperty`), so each is
  $`()\Rightarrow\mathtt{unknown}`$, its effect unrestricted
  (`invalid-node-readdir-test-result`, run under Node: a replaced test
  answers a number).
  The declared `Dirent.path` is absent at run time, so the entry states
  none (`invalid-node-readdir-dirent-path`, run under Node). The element is
  the `Dirent` the overlay of library types states
  ([stated library types](#stated-library-types)), which an annotation
  names and a closure whose parameter TypeScript types as `Dirent<string>`
  reads (`node-readdir-dirents`).
- `readdirSync(path)` with a string path and no options reads the default
  options, a frozen object of no property, and returns a fresh array of the
  entries' names, decoded as UTF-8; a path it cannot read throws:
  $`(\mathtt{string})\Rightarrow\mathtt{string}[\,]`$, stating no effect
  (`node-fs-stat-bigint`).
- `createHash("sha256")` returns a fresh `Hash`, of the type its entry
  defines,
  $`\mathit{Hash}=\{\mathtt{update}\colon(\mathtt{string}\mid\mathit{Uint8Array})\Rightarrow\mathtt{this};\ \mathtt{digest}\colon(\texttt{"hex"})\Rightarrow\mathtt{string}\}`$,
  each member a method, so $`\Gamma(\mathtt{createHash})=(\texttt{"sha256"})\Rightarrow\mathit{Hash}`$
  (`node-crypto-hash`, `blocker-node-hash-contract`). By Node's
  `lib/internal/crypto/hash.js`, the call validates the algorithm and
  allocates the native handle and a state record. `LazyTransform` then
  assigns the hash's `_options`, which a setter the hash inherits from other
  code would intercept, so the call states no effect
  (`invalid-node-crypto-hash-callback`, run under Node: the setter shrinks
  the array `map` visits). Every use in `tools/` calls `update` next, which
  states none either.
  At a SHAKE algorithm without an output length it emits a deprecation
  warning, which reads `process.noDeprecation` during the call, a property
  other code may make a getter, so the algorithm is stated at `"sha256"`
  alone (`invalid-node-crypto-hash-algorithm`, run under Node).
  `update(data)` checks the hash is not finalized, hashes a string as UTF-8
  and a view of bytes (`isArrayBufferView`), a `Uint8Array` or a `Buffer`
  ([stated library types](#stated-library-types)), as its bytes, and
  returns its receiver; a value of the view's type that is no view throws; `digest("hex")` checks the
  same, marks the hash finalized and returns the digest as hexadecimal
  digits. Either throws on a hash already digested, an outcome
  (`node-crypto-hash`, run under Node). Each reads the hash's state
  through a symbol-keyed property, on which other code may install a getter, and
  writes host state: both state no effect. `digest` at
  another encoding, and without one, which returns a `Buffer`, are outside
  the stated method (`invalid-node-crypto-hash-encoding`,
  `invalid-node-crypto-hash-buffer`, run under Node), and so is `update`
  with an input encoding. The methods are `Hash.prototype`'s,
  which a copy does not take (`invalid-node-crypto-hash-spread`, run under
  Node). That a member read finds them rests on a host assumption
  ([trust surface](DESIGN.md#trust-surface)): every `Hash`, created by the
  program or by external code, keeps `Hash.prototype` as its prototype and
  owns no `update` or `digest`, and `Hash.prototype` holds `update` and
  `digest` as own data properties, Node's own functions, throughout
  execution, as its native handle holds Node's own methods. A getter there
  would run at the member read, before the call
  (`invalid-node-crypto-hash-method-getter`, run under Node: it pops the
  array).
- `node:url`'s `fileURLToPath(url)` admits one string argument:
  $`(\mathtt{string})\Rightarrow_\emptyset\mathtt{string}`$.
  It parses the string into a URL that reaches no other code and decodes
  its pathname. The platform selects the default path rules:
  POSIX rejects hosts and encoded `/`; Windows accepts UNC hosts and also
  rejects encoded backslashes. A protocol other than `file:` throws.
  URL objects are refused, avoiding own `auth`, `path`, `hostname` and
  `pathname` members and search-parameter serialization callbacks.
  Options are refused (`invalid-node-url-options`, run under Node).
- `pathToFileURL(path)` admits one string argument and returns an opaque
  URL ([Node's `URL`](#nodes-url)):
  $`(\mathtt{string})\Rightarrow\mathit{URL}`$.
  It resolves paths using `path.posix.resolve` on POSIX and
  `path.win32.resolve` on Windows, reads `process.cwd()` for relative paths,
  and encodes URL control characters. It states no effect.
- `node:path`'s `dirname` and `basename` with an optional suffix compute a
  string from their strings alone, within the empty footprint on their throw
  too (Node's `lib/path.js`). `join` at any number of primitive strings is
  within the empty footprint on normal return under the standard-object
  assumption: the module's platform-specific `normalize`, and the standard
  array and string operations it uses, are untampered. The Node 26.13.0
  POSIX and Windows implementations validate each string, collect nonempty
  pieces into private arrays, and concatenate and normalize strings. The
  Windows reserved-device checks run only internal string predicates. They
  read no client object, invoke no client callback or coercion, and write
  only fresh private arrays; the result is a string. No exceptional footprint
  is stated. The string-pattern `split` contract gives a fresh dense array,
  and the checked map callback preserves spines, so `Set` receives readable
  string elements (`blocker-prep-set-mapped-paths`). No source rewrite or
  extra trust beyond untampered standard objects is needed.
  `invalid-node-path-join-callback` explicitly replaces `path.posix.normalize`
  and demonstrates a hole under Node; the module-overlay gate refuses the
  native implementation object it accesses. External code obeys the same
  standard-object assumption. `resolve` and `relative` keep unrestricted
  effects: they read `process.cwd()` for relative paths, as `realpathSync`
  does (`invalid-node-path-resolve-callback`, run under Node).
  The module exports one object (`export = path`), whose methods are the
  overloads an entry names (`node-path-strings`, including the safe map from
  the normalizer-tampering example).
- `node:os`'s `tmpdir()` returns a string: on POSIX the native
  `getTempDir`, the first of `TMPDIR`, `TMP` and `TEMP` set, or `"/tmp"`; on
  Windows `process.env`'s `TEMP` or `TMP`, or `SystemRoot` or `windir`
  joined to `\temp` (Node's `lib/os.js`). That the result is a string rests
  on the approved assumption that standard objects are not tampered with:
  `process.env` is Node's, whose values are strings, where a replaced
  `process.env` holding `TEMP: 7` makes Windows return 7. The call reads
  `process.env`, so it is unrestricted in its effect (`node-os-tmpdir`).
- `node:os`'s `availableParallelism()` is the native
  `getAvailableParallelism`, libuv's `uv_available_parallelism`, an
  unsigned integer returned as a number: it reads no property, runs no
  code of the client's, allocates nothing and does not throw, so it is
  within the empty footprint (Node's `lib/os.js`, `src/node_os.cc`;
  `node-os-host-info`, `blocker-node-os-host-info`).
- `node:os`'s `userInfo()`, at no argument, calls the native `getUserInfo`
  with `null` options, which reads no property, and encodes libuv's
  password entry as UTF-8: a fresh object of null prototype owning the
  writable data properties `uid` and `gid`, numbers, `username` and
  `homedir`, strings, and `shell`, a string or `null`,

  ```text
  { username: string; uid: number; gid: number; shell: string | null; homedir: string }
  ```

  A failure of `uv_os_get_passwd` throws a `SystemError`, whose
  construction runs Node's error code, so the call is unrestricted in its
  effect. An options object may select the `"buffer"` encoding, which
  answers `Buffer`s: no entry states a call with an argument
  (`invalid-node-os-user-info-buffer`, run under Node).
- `node:module`'s `stripTypeScriptTypes(code)` takes one string and returns
  the string with its TypeScript annotations erased, or throws. The entry
  admits no options argument. Node 26.13.0's
  `internal/modules/typescript` validates the string and runs its native
  TypeScript parser in strip-only mode; the parser's result is the output
  string, with syntax or unsupported-syntax failures thrown. The experimental
  warning and error paths may run client code, so the effect is unrestricted.
  `blocker-prep-namespace-descriptor` reads the export and calls this form.
- `node:module`'s `isBuiltin(id)` at a string tests the id in the set of
  built-ins requirable without a scheme, and, after a `node:` prefix, in
  the set of those requirable by users (Node's
  `lib/internal/bootstrap/realm.js`): `SafeSet`s and primordial string
  functions, which run no code of the client's, write and allocate nothing
  and do not throw, so it is within the empty footprint. The sets are
  filled while Node starts, so the answer is the running Node's
  (`blocker-node-module-hooks`). `@types/node` 22.10.7 declares it as a
  static member of the module's class, which no entry names. No entry
  lists `registerHooks`, whose hooks run inside every later resolution
  and load of the process (`invalid-module-register-hooks`, run under
  Node): the front end runs it through the host boundary
  [module customization hooks](SOURCE-REWRITES.md#module-customization-hooks).
- `node:module`'s `createRequire(filename)` at a string (an absolute path or a
  `file:` URL string; Node 26.13.0's `lib/internal/modules/cjs/loader.js`)
  validates the string, constructs a fresh `Module` leaving `require.cache`
  unchanged, and returns its `require` function
  $`(\mathtt{string})\Rightarrow((\mathtt{string})\Rightarrow\mathtt{unknown})`$,
  each unrestricted in its effect: a relative path or non-file URL throws, and
  calling the returned function loads and executes modules (`node-create-require`,
  `blocker-node-create-require`). A `URL` object is outside the stated parameter,
  avoiding own getters (`invalid-node-create-require-url`), and the returned
  function states no extra properties (`invalid-node-create-require-resolve`).
  `@types/node` 22.10.7 declares it as a static member of the module's class,
  which no entry names.
- `node:util/types`'s `isUint8Array(value)` (Node 26.13.0's `src/node_types.cc`,
  V8's `Value::IsUint8Array`) inspects V8's internal instance type for a
  `Uint8Array` (a `Buffer` included, which subclasses `Uint8Array` and meets the
  `Uint8Array` view contract): it reads no JavaScript property, runs no proxy
  trap or client code, allocates and writes nothing, does not throw, and ignores
  further arguments. Its entry states the plain Boolean signature and the type
  guard promising `Uint8Array` on parameter 0, each within the empty footprint
  and extended by an `unknown` rest (`node-util-types-uint8array`). Node's
  `node:util` exports `types` as the `node:util/types` module object (`lib/util.js`,
  `util.types === require("node:util/types")`), so `import { types } from "node:util"`
  (`moduleObjectExport`, `library-modules.mts`) is read through its members as a
  namespace import of `node:util/types` under the untampered standard-object
  assumption: unreviewed members, aliasing `types` as a value, and writing its
  members are refused (`invalid-node-util-types-unreviewed`,
  `invalid-node-util-types-alias`, `invalid-node-util-types-write`).
- `node:path`'s `sep`, a constant: a data property of the exported object,
  `"/"` on POSIX and `"\\"` on Windows, set when Node loads the module
  (`lib/path.js`). It is writable: no code writes it, an assumption, as of
  `process.argv`. An entry for a constant names its property declaration,
  exactly as reviewed, and states the value's type, with $`\omega.\mathit{text}=\mathsf{text}(d)`$
  for $`d`$ the declaration TypeScript binds $`x`$ to:

```math
\frac{\{\omega\in\Omega_m\mid \omega.\mathit{module}=\mu,\ \omega.\mathit{name}=x\}=\{\omega\}\quad
      \omega.\mathit{text}=\mathsf{text}(d)\quad \omega.\mathit{constant}=T}
     {\Gamma(x)=T}\ \textsf{library-module-constant}
```

  so `sep` is $`\mathtt{"\backslash\backslash"}\mid\mathtt{"/"}`$, as declared (`blocker-node-path-sep`).

### The default import of a Node module

Node's default export of a built-in module is the module's object,
`module.exports`, and its named exports are bound from that object's own
properties when Node loads the module (Node 26.13.0,
`lib/internal/bootstrap/realm.js`, `BuiltinModule.prototype.syncExports`;
probed under Node 25.2.1 and Node 26.13.0 (2026-11-05): `(await import("node:fs")).default` is
`require("node:fs")`, and its `existsSync` is the named export). A default
import of a module $`\mu`$ the overlay lists whose `default` it reviews no
entry of (`import fs from "node:fs"`, `import path from "node:path"`;
`moduleObjectDefault`, `library-modules.mts`) is read as a namespace import
of $`\mu`$ ([namespace imports](SOURCE-ELABORATION.md#namespace-imports)):
every mention of `fs` is a member read `fs.x` or a qualified type name
`fs.T`, and each member is the binding `fs.x` of the named export $`x`$:

```math
\frac{\mathrm{mentions}(d)\subseteq\{\,d.x_1,\ldots,d.x_n\,\}\quad \mathsf{objectDefault}(\mu)\quad \Gamma(x_i@\mu)=T_i}
     {\Gamma(d.x_i)=T_i}\ \textsf{module-object-default}
```

$`\Gamma(x_i@\mu)`$ is the named import's reading, through the overlay's
entries for $`x_i`$ (`library-module`, `library-module-constant`), so a
member and the named export share one model, and a member no entry lists is
refused, as its named import is. The binding `fs` itself is not read. That `fs.x` holds the named
export at each read rests on the approved assumption that standard objects
are not tampered with ([trust surface](DESIGN.md#trust-surface)): no code
replaces a member of a Node module's object. A write of a member and any
other mention of the default import, an alias that could write one, are
refused where they are written (`invalid-node-default-import-write`,
`invalid-node-default-import-value`, run under Node: a replaced `dirname`
shrinks the array `map` visits). A member call passes the module's object
as the receiver, which none of the listed functions reads (their sources
under Node 26.13.0 mention no `this`); a callee whose declaration states a
`this` parameter is refused, as a namespace member's is.

TypeScript declares `node:path`'s `path` twice, `namespace path`, which
declares interfaces alone, and `const path: path.PlatformPath`, the module's
value (`export = path`). Only the constant has a value, so the checker
resolves each member read to a member of `PlatformPath`, the declaration a
named import of the same export resolves to (`blocker-node-default-import`,
`blocker-fs-default-import`).

### `node:assert/strict`

A file may import `node:assert/strict` by default (`import assert from
"node:assert/strict"`). Node declares that module's export as a function
merged with a namespace (`function strict(value, message?): asserts value`
beside `namespace strict { export { ok, strictEqual as equal, … } }` and
`export = strict`), or, in an earlier `@types/node`, as a constant of a type
with that call signature and those members; its members are `node:assert`'s
functions. The module `node:assert` itself, whose `equal` is loose equality,
is not read.

**Reading.** As a namespace import's member is
([namespace imports](SOURCE-ELABORATION.md#namespace-imports)), each
member read `assert.m` is a binding of the file, named `assert.m`, of the
export `default.m`, and a call `assert(…)` is a call of the import's own
binding; any other mention (passing `assert`, a member read uncalled) is
refused (`namespace-members.mts`), a default import beside named bindings
included (`invalid-node-assert-default-and-named`). A value imported from
`node:assert/strict` any other way (a named import, a namespace import) or
from `node:assert` is refused rather than read at its declaration, whose
promises only it asserts (`invalid-node-assert-named-import`,
`invalid-node-assert-namespace-import`, `invalid-node-assert-loose-import`). A member call passes the function as its
receiver, which none of these functions reads. Each binding is the forms of
the overloads its calls resolve to, each an entry of the overlay of library
modules (module `assert/strict`, name `default`, the member, and the
declaration's text, pinned as every entry is), so a changed declaration is
refused and reviewed again; a generic entry's binders are the binding's type
parameters.

**Footprints.** By probes run under Node, a passing `ok`, `equal`, `notEqual` and `ifError` run no code:
ToBoolean, `Object.is` and a comparison with `null` and `undefined`. A failing
call builds an `AssertionError`: it calls no `inspect.custom` hook, but it
reads the compared values' accessors while building the message, sets and
restores `Error.stackTraceLimit`, and runs a program's
`Error.prepareStackTrace`; a message that is an `Error` is thrown as it is.
Each entry states a footprint for normal return only, and unrestricted
effects on the exceptional edge: `onThrow` false, so a handler catching an
`AssertionError`, or whatever a hook throws instead, holds no fact about the
heap that the call's footprint would preserve, as the
[effect](SOURCE-ELABORATION.md#inferred-call-effects-elaboration-and-certification)
of any call reaching a handler (`invalid-node-assert-catch-continue`, run
under Node). A message is stated at `string`.

**Entries.** With $`M=\mathtt{string}\mid\mathtt{undefined}`$, the message:

- `assert(v, m)` and `assert.ok(v, m)`: a falsy `v` throws. A statement call
  whose message is absent or a string literal is the calculus's own test,
  `if (!v) throw %AssertionFailure%(m)`, so the argument narrows exactly as
  an `if` narrows it, the literal evaluated after `v` with nothing observable
  between (`node-assert-strict`). Any other call is read at
  $`(\mathtt{unknown},\ M)\Rightarrow\mathtt{void}`$, the empty footprint on
  normal return, and narrows nothing. `%AssertionFailure%` returns a fresh
  `AssertionError` and states no effect.
- `assert.equal(a, e, m)` (`strictEqual`):
  $`\forall T.\ (\mathtt{unknown},\ T,\ M)\Rightarrow\mathtt{void}`$, the empty
  footprint on normal return. `Object.is(a, e)` makes $`a`$ the value $`e`$, of
  type $`T`$; that promise, $`(\mathtt{unknown},\ T,\ M)\to T\,[\mathsf{asserts}\ 0]`$,
  is not stated. `notEqual`:
  $`(\mathtt{unknown},\ \mathtt{unknown},\ M)\Rightarrow\mathtt{void}`$, the empty
  footprint on normal return.
- `assert.deepEqual(a, e, m)` (`deepStrictEqual`) and `notDeepEqual` compare
  by traversal, which can traverse enumerable own string and symbol
  properties, including extra array properties, accessors among them
  (observed: a passing comparison calls an enumerable symbol getter and an
  extra array property's getter). No type the fragment states bounds all of
  these, `JsonValue` included:
  $`(\mathtt{unknown},\ \mathtt{unknown},\ M)\Rightarrow\mathtt{void}`$, stating
  no effect, on normal return too (`invalid-node-assert-deep-preserving`, run
  under Node). Neither narrows: deep equality to a value of type $`T`$ is not
  shown to give type $`T`$.
- `assert.match(s, r, m)` and `doesNotMatch`: Node checks `r`'s regex slot,
  throwing on another value, and runs `RegExp.prototype.exec` on it, which
  reads `lastIndex` by ToLength (observed: an object `lastIndex` runs its
  `valueOf`): $`(\mathtt{string},\ \mathtt{unknown},\ M)\Rightarrow\mathtt{void}`$,
  stating no effect. No narrowing.
- `assert.throws(f, m)`, `assert.throws(f, x, m)` and `doesNotThrow` call `f`,
  and `throws` tests the thrown value against `x`: a regex converts it by
  `String`, which runs an object's `toString` (observed); `f` at
  `() => unknown`, `x` at `unknown`, stating no effect
  (`invalid-node-assert-throws-callback`, run under Node). No narrowing.
- `assert.ifError(v)`: $`(\mathtt{unknown})\Rightarrow\mathtt{void}`$ and the
  promise $`(\mathtt{unknown})\to\mathtt{null}\mid\mathtt{undefined}\,[\mathsf{asserts}\ 0]`$,
  the empty footprint on normal return; a failure reads `v`'s `message` and
  `stack` (observed).
- `assert.fail(m)`: $`(M)\Rightarrow\mathtt{never}`$, no effect.

Each entry is an assumption about the host, as a library module's is: the
promise of `ifError` follows from the comparison the host makes before it
returns, and the footprints from the steps observed above; nothing in Lean
proves them. The module's object is assumed unmodified: no code replaces
`assert.ok`. A passing call with an empty footprint keeps a fact across it,
a `map` calling `equal` staying dense (`node-assert-strict`); the failure
leaves the callback by its throw.

## Regular expressions

A regex is an object of host-relative methods (`regexp.mts`), read in two
forms: the regex a literal evaluates to, which states its literal's capture
shape, and the regex a `RegExp` annotation states, of the conservative
shape. Both state a mark only the host's construction gives, so every value
meeting either is a native regex, made by a literal or by `new RegExp`. Neither
states a property: a regex's `lastIndex`, `source` and flags are read
through no type.

**Shapes.** A literal's shape $`\Sigma=(A,\nu,g)`$ lists, for each capture
group $`k`$ in order, whether it takes part in every successful match
($`k\in A`$), whether a group is named ($`\nu`$), and whether the flags hold
`g` (`regexp-shape.mts`). On the pattern's tree under ECMA-262's grammar
([ECMA-262](REFERENCES.md#ecma-262), "Patterns", with Annex B outside
Unicode mode),

```math
k\in A\iff \text{no ancestor of group}\ k\ \text{is a disjunction of two or more alternatives, a quantifier with minimum}\ 0,\ \text{or a lookaround}
```

A quantifier with minimum at least 1 keeps its atom's groups: on success its
last iteration matched the whole atom (`RepeatMatcher` rejects an empty
iteration beyond the minimum). Escapes are read by mode: in Unicode mode
`\p{…}`, `\u{…}` and `\k<…>` are single escapes; outside it `\p` is the
letter, `\u` takes four hex digits or is the letter, `\k<…>` is a back
reference only in a pattern naming a group, and `[]` and `[^]` are complete
classes. A pattern the reading leaves out (the `v` flag, modifier groups), or
whose group count or names differ from the host's own compilation of it,
has the conservative shape $`\Sigma_\top`$, every group maybe unmatched.

**Types.** With $`G_k`$ `string` where $`k\in A`$ and `string | undefined`
otherwise,

```math
\begin{aligned}
\mathsf{Exec}(\Sigma)&=\mathtt{readonly}\ [\mathtt{string},G_1,\ldots,G_n]\ \&\ \{\mathtt{readonly\ index}\colon\mathtt{number};\ \mathtt{readonly\ input}\colon\mathtt{string};\ \mathtt{readonly\ groups}\colon\Gamma\}\\
\mathsf{Match}(\Sigma)&=\mathtt{readonly}\ [\mathtt{string},\ \ldots\mathtt{string}[\,]]\ \text{if}\ g,\ \text{else}\ \mathsf{Exec}(\Sigma)\\
\mathsf{Split}(\Sigma)&=\mathtt{string}[\,]\ \text{if}\ A=\{1,\ldots,n\},\ \text{else}\ (\mathtt{string}\mid\mathtt{undefined})[\,]
\end{aligned}
```

with $`\Gamma`$ `undefined` where no group is named and else a readonly
dictionary of `string | undefined`. At $`\Sigma_\top`$ the tuple is
`readonly [string, ...(string | undefined)[]]`, $`\Gamma`$ either, a match
that tuple, and a split the readonly view `readonly (string | undefined)[]`,
which both writable splits meet. The regex of shape $`\Sigma`$ is the record
of host-relative methods

```math
P(\Sigma)=\{\ \mathtt{exec}\colon(\mathtt{string})\Rightarrow\mathsf{Exec}(\Sigma)\mid\mathtt{null};\ \mathtt{test}\colon(\mathtt{string})\Rightarrow\mathtt{boolean};\ [@@\mathrm{match}]\colon(\mathtt{string})\Rightarrow\mathsf{Match}(\Sigma)\mid\mathtt{null};\ [@@\mathrm{replace}]\colon(\mathtt{string},\mathtt{string})\Rightarrow\mathtt{string};\ [@@\mathrm{search}]\colon(\mathtt{string})\Rightarrow\mathtt{number};\ [@@\mathrm{split}]\colon(\mathtt{string},\mathtt{number}\mid\mathtt{undefined})\Rightarrow\mathsf{Split}(\Sigma)\ \}
```

with each member's effect below; the regex of a literal and the annotated
regex are

```math
N(\Sigma)=P(\Sigma)\ \&\ \{[@@\mathrm{matchAll}]\colon(\mathtt{string})\Rightarrow I_N(\mathsf{Exec}(\Sigma));\ \mathtt{readonly}\ [\mu]\colon\mathtt{undefined}\}
\qquad
⟦\mathtt{RegExp}⟧=P(\Sigma_\top)\ \&\ \{\mathtt{readonly}\ [\mu]\colon\mathtt{undefined}\}
```

where $`\mu`$ is the synthetic symbol `RegExpMatcher` (`tscert/regexp`), the
model's reading of the native `[[RegExpMatcher]]` slot, and
$`I_N(T)=\mathtt{Iterator}\langle T\rangle\ \&\ \{\mathtt{readonly}\ [\mu_I]\colon\mathtt{undefined}\}`$
the native match iterator, $`\mu_I`$ the synthetic `RegExpStringIterator`.
Where $`\Sigma\ne\Sigma_\top`$, the regex a literal written as the first
argument of a string's `replace` or `replaceAll` evaluates to, $`N^R(\Sigma)`$
(the intrinsic `%RegExp:Σ:replacer%`), also takes a replacement callback at
its `[@@replace]`, an overload of its own:

```math
N^R(\Sigma)=N(\Sigma)\ \&\ \{[@@\mathrm{replace}]\colon(\mathtt{string},\ \mathsf{Rep}(\Sigma))\Rightarrow_\top\mathtt{string}\}
\qquad
\mathsf{Rep}(\Sigma)=(\mathtt{string},G_1,\ldots,G_n,\mathtt{number},\mathtt{string}\,[,\Gamma])\Rightarrow_\top\mathtt{string}
```

with the last parameter $`\Gamma`$ present exactly where a group is named
($`\nu`$). ECMA-262 (`RegExp.prototype[@@replace]`) and V8 collect every
match before the first call, then call the callback once per match with
`undefined` as `this`, the whole match, each capture (`undefined` where its
group did not take part), the match's clamped position, the input string
and, where the match's `groups` is not `undefined`, that object (a fresh
object with a `null` prototype per match); the result is converted by
`ToString`, which runs no code on a string, so the callback's result is
`string`. The callback is client code, so this overload states no effect
(`invalid-regexp-replace-callback-effect`, run under Node); its arguments
follow the shape (`regexp-replace-callback`, `invalid-regexp-replace-capture`,
`invalid-regexp-replace-groups`, run under Node). The arguments follow the
shape only while the regex keeps its pattern: `RegExpBuiltinExec` converts
`lastIndex` first, and a `lastIndex` holding an object runs its `valueOf`,
which may `compile` another pattern. A literal at the call is a regex no
other code holds, its `lastIndex` the number 0; a regex held in a binding
may reach code that sets it (`invalid-regexp-replace-shared`, run under
Node: the offset arrives where the capture was), so its `[@@replace]` takes
a string alone. A callback binding fewer
parameters is claimed at $`\mathsf{Rep}(\Sigma)`$, the further actuals
discarded at binding, and its body is checked there. No
source declaration has a synthetic symbol's identity, so no source type,
literal or class states $`\mu`$ or $`\mu_I`$; a source `unique symbol` of the
same name is a key of its own. A value the program makes otherwise, an
object stating the members, meets no `RegExp` annotation
(`invalid-regexp-annotation-object`, run under Node).
$`N(\Sigma)\le⟦\mathtt{RegExp}⟧`$: results widen by readonly covariance and
`[@@matchAll]` is left out. TypeScript's `RegExpExecArray` and
`RegExpMatchArray` are $`\mathsf{Exec}(\Sigma_\top)`$ and $`\mathsf{Match}(\Sigma_\top)`$,
a supertype of each declaration with its element type corrected, and an
array pattern or loop over one steps it as an array. `RegExp`'s stated
members are pinned to their declaration texts (`reviewedRegExpMembers`).

**Effects.** A member of $`⟦\mathtt{RegExp}⟧`$, any value's, states no
effect. A native regex's members at string arguments run no client code,
read its pattern and flags, and allocate only their result; what they write
is `lastIndex`; the cases below are at string arguments. With
$`g`$ and $`y`$ whether the flags hold `g` and `y`,

```math
\epsilon_{N(\Sigma)}(m)=\begin{cases}
\emptyset & m\in\{[@@\mathrm{search}],[@@\mathrm{split}],[@@\mathrm{matchAll}]\},\ \Sigma\ne\Sigma_\top\\
\emptyset & m\in\{\mathtt{exec},\mathtt{test},[@@\mathrm{match}],[@@\mathrm{replace}]\},\ \Sigma\ne\Sigma_\top,\ \neg g,\ \neg y\\
\{\mathit{this}.\mathtt{lastIndex}{:}\,\mathsf{scalar}\} & m\in\{\mathtt{exec},\mathtt{test}\},\ \Sigma=\Sigma_\top\lor g\lor y\\
\{\mathit{value}{:}\,\mathsf{scalar},\ \mathit{spine}{:}\,\mathsf{keep}\} & m\in\{[@@\mathrm{match}],[@@\mathrm{replace}]\},\ \Sigma=\Sigma_\top\lor g\lor y\\
\top & \text{otherwise}
\end{cases}
```

`[@@search]` restores the `lastIndex` it saved, `[@@split]` and
`[@@matchAll]` step a fresh clone, and a regex neither global nor sticky
writes no `lastIndex`; one that is leaves it where its last match ended,
changing one location, which holds a number by its contract
(`map-stable-regexp-test`, `regexp-test-stateless-framing`; Annex-B legacy
static slots such as `RegExp.$1` are unexposed by the model). At $`\Sigma_\top`$
the flags are not read: `exec` and `test` state
$`\{\mathit{this}.\mathtt{lastIndex}\colon\mathsf{scalar}\}`$ (closed bound
$`\{\mathit{value}\colon\mathsf{scalar},\ \mathit{spine}\colon\mathsf{keep}\}`$),
`[@@match]` and `[@@replace]` state
$`\{\mathit{value}\colon\mathsf{scalar},\ \mathit{spine}\colon\mathsf{keep}\}`$,
and `[@@search]` and `[@@split]`
state none. A regex's `exec` and `test` take
`string | undefined`: they convert their argument by `ToString`, which runs no
code on `undefined` and gives `"undefined"` (`/^undefined$/.test(undefined)`
is true).

**Literals and dispatch.** Each evaluation of a literal allocates a regex;
a call of `String.prototype`'s `match`, `matchAll`, `replace`, `replaceAll`,
`search` or `split` with an object first argument runs `GetMethod` on it and
returns what that method returns:

```math
\frac{\Sigma=\mathsf{shape}(P,F)}
     {⟦/P/F⟧=\%\mathrm{RegExp}{:}\Sigma\%()\qquad \%\mathrm{RegExp}{:}\Sigma\%\colon()\Rightarrow_{\emptyset} N(\Sigma)}\ \textsf{regexp-literal}
```

```math
\frac{s\ \text{a string}\quad o\ \text{an object}\quad m\in\{\mathtt{match},\mathtt{search},\mathtt{split},\mathtt{replace},\mathtt{matchAll},\mathtt{replaceAll}\}}
     {⟦s.m(o,\vec e)⟧=\%\mathrm{Dispatch}{:}m\%(⟦s⟧,⟦o⟧,⟦\vec e⟧)}\ \textsf{regexp-dispatch}
```

as TypeScript types the receiver and the argument, evaluated as written, with

```math
\begin{aligned}
\%\mathrm{Dispatch}{:}\mathtt{split}\%&\colon\forall X.\ (\mathtt{string},\ \{[@@\mathrm{split}]\colon(\mathtt{string},\mathtt{number}\mid\mathtt{undefined})\Rightarrow X\},\ \mathtt{number}\mid\mathtt{undefined})\Rightarrow X\\
\%\mathrm{Dispatch}{:}\mathtt{replace}\%&\colon\forall X.\ (\mathtt{string},\ \{[@@\mathrm{replace}]\colon(\mathtt{string},X)\Rightarrow\mathtt{string}\},\ X)\Rightarrow\mathtt{string}\\
\%\mathrm{Dispatch}{:}\mathtt{matchAll}\%&\colon\forall X.\ (\mathtt{string},\ \{[@@\mathrm{matchAll}]\colon(\mathtt{string})\Rightarrow X;\ \mathtt{readonly}\ [\mu]\colon\mathtt{undefined}\})\Rightarrow X
\end{aligned}
```

and `match` and `search` as `split` without the limit, `replaceAll` as
`replace` with the mark. Each states one signature over the same binder per
closed footprint $`\varepsilon`$: the one above at a target whose member
states $`\varepsilon`$, stating it too, the one at $`\top`$ taking any
target. Beside that member's call, the dispatch reads `o`'s members and
converts only strings, so it writes nothing the member does not
(`map-stable-regexp-replace`):

```math
\frac{\%\mathrm{Dispatch}{:}m\%\colon\forall X.\ (\mathtt{string},\ \{[@@m]\colon\vec P\Rightarrow Q\},\ \vec R)\Rightarrow S}
     {\%\mathrm{Dispatch}{:}m\%\colon\forall X.\ (\mathtt{string},\ \{[@@m]\colon\vec P\Rightarrow_{\varepsilon} Q\},\ \vec R)\Rightarrow_{\varepsilon} S}\ \textsf{dispatch-footprint}
```
 `matchAll` and `replaceAll` first read
`o[@@match]` and `o.flags` and convert `flags` (ECMA-262,
`String.prototype.matchAll`), client code for an object `flags`
(`invalid-regexp-structural-matchall`): their argument must be a regex of a
literal, whose standard `flags` is a string, and $`⟦\mathtt{RegExp}⟧`$ states
no `[@@matchAll]`. A non-global native regex makes them throw, an
outcome. A loop or spread over what TypeScript types `RegExpStringIterator`
steps `%Iterate:RegExpString%`, whose parameter is $`I_N(T)`$: an iterator
without the mark meets it not, and is refused there.

**What is refused.** A property of a regex is no member of either type:
`re.lastIndex`, `re.source`, `re.flags` are refused at the read, a regex meets
no view stating one (a copy would lack the non-enumerable `lastIndex`,
`invalid-regexp-lastindex-view`), and `in` with a key a regex owns or
inherits from `RegExp.prototype` is refused whatever the operand
(`inKeyRefusal`, `invalid-regexp-lastindex-in`). `compile`, which replaces a
regex's pattern and so its shape, is no member (`invalid-regexp-compile`); a
library class is no base (`invalid-regexp-subclass`). The annotated regex's
`[@@replace]` takes no replacement callback. `new RegExp` of strings is the regex
$`⟦\mathtt{RegExp}⟧`$ ([library globals](#library-globals); `regexp-dynamic`).
Match results are readonly views.

## Async functions and await

The parser writes each async form as a call of an intrinsic, a value named
`%…%` that no source identifier spells (`intrinsics.mts`):

```math
\begin{aligned}
⟦\mathsf{await}\ e⟧&=\mathtt{\%Await\%}(⟦e⟧)\\
⟦\mathsf{return}\ e⟧_{\mathsf{async}}&=\mathsf{return}\ \mathtt{\%AsyncReturn\%}(⟦e⟧)\\
⟦\text{completion}⟧_{\mathsf{async}}&=\mathsf{return}\ \mathtt{\%AsyncComplete\%}()
\end{aligned}
```

in an async function, arrow or function expression's own body. The
declaration reader lists the intrinsics among the module's values. Let $`P`$
be the primitive types, and $`N`$ the supported stable non-thenable types:

```math
\begin{aligned}
P&=\mathsf{null}\mid\mathsf{undefined}\mid\mathsf{boolean}\mid\mathsf{number}\mid\mathsf{string}\mid\mathsf{bigint}\mid\mathsf{symbol}\\
N&=P\mid\{\,\mathtt{readonly\ then?}:P\,\}\mid\mathsf{readonly\ unknown[]}
\end{aligned}
```

The record arm requires a lifetime read contract for `then`, or its absence;
an observation of its current contents is insufficient. Ordinary arrays
exclude an own `then` and have stable standard prototypes without one,
including for external arrays. These contracts make every value of $`N`$
non-thenable throughout its lifetime. $`N`$ is the intrinsic type
`%Stable%`, listed with the native `Promise` wherever a resolution descriptor
is checked (`stableDefinition`). With $`X : \mathsf{Awaitable}`$ an
observation-qualified binder, owning its observation $`X.\mathsf{Observed}`$,
and $`X : \mathsf{Resolvable}`$ a resolution-qualified one, owning also its
result $`X.\mathsf{Result}`$ ([implied bounds](#implied-bounds)), the
intrinsic signatures are:

```math
\begin{aligned}
\mathtt{\%Await\%}&:\forall X:\mathsf{Awaitable}.\ (\mathit{value}:X)\Rightarrow X.\mathsf{Observed}\\
\mathtt{\%AsyncReturn\%}&:\forall X:\mathsf{Resolvable}.\ (\mathit{value}:X)\Rightarrow\mathsf{Promise}\langle X.\mathsf{Result}\rangle\\
\mathtt{\%PromiseResolve\%}&:\forall X:\mathsf{Awaitable}.\ (\mathit{value}:X)\Rightarrow\mathsf{Promise}\langle X.\mathsf{Observed}\rangle\\
\mathtt{\%AsyncComplete\%}&:()\Rightarrow\mathsf{Promise}\langle\mathsf{void}\rangle\\
\mathtt{\%PromiseAll\%}&:\forall T.\ (\mathit{values}:\mathsf{readonly}\ \mathsf{Promise}\langle T\rangle[\,])\Rightarrow\mathsf{Promise}\langle T[\,]\rangle\\
\mathtt{\%PromiseReject\%}&:\forall T.\ (\mathit{reason}:\mathsf{unknown})\Rightarrow\mathsf{Promise}\langle T\rangle\\
\mathtt{\%NewPromise\%}&:\forall T\le P.\ (\mathit{executor}:(\mathit{resolve}:(T)\Rightarrow\mathsf{void},\ \mathit{reject}:(\mathsf{unknown})\Rightarrow\mathsf{void})\Rightarrow\mathsf{void})\Rightarrow\mathsf{Promise}\langle T\rangle
\end{aligned}
```

A call instantiates an awaitable $`X`$ at an observation $`(B,O)`$, written
$`\mathsf{Obs}(B,O)`$, and a resolvable one at a descriptor $`(B,O,S)`$,
written $`\mathsf{Desc}(B,O,S)`$ ([implied bounds](#implied-bounds)), which
its certificate establishes. Instantiated so, with $`R`$ the async function's
result annotation, they derive:

```math
\frac{\Gamma\vdash e:B\quad \mathsf{Obs}(B,O)}{\Gamma\vdash\mathsf{await}\ e:O}\ \textsf{await}
\qquad
\frac{\Gamma\vdash e:B\quad \mathsf{Desc}(B,O,S)\quad \mathsf{Promise}\langle S\rangle\le R}{\Gamma\vdash_R\mathsf{return}\ e}\ \textsf{async-return}
\qquad
\frac{\mathsf{Promise}\langle\mathsf{void}\rangle\le R}{\Gamma\vdash_R\text{completion}}\ \textsf{async-complete}
```

Observation takes a native promise of any payload,
$`\mathsf{Obs}(\mathsf{Promise}\langle A\rangle,A)`$: it reads the
fulfillment value once, so `Promise<{ n: number }>` is awaited at
`{ n: number }` although no descriptor resolves it. A stable $`B`$ is its own
observation and descriptor, $`\mathsf{Desc}(B,B,B)`$, so a stable operand is
awaited and returned at its own type. Each rule is the host contract its
qualification selects: `%Await%` yields the observation, `%PromiseResolve%`
returns a native input itself and wraps a stable one in a fresh promise, a
promise of the observation, and `%AsyncReturn%` resolves afresh. These are
reviewed host contracts ([trust surface](DESIGN.md#trust-surface)) over the
relations `ResolutionCapabilities.Observes` and `ResolutionCapabilities.Resolves`.

`Promise<void>` is `Promise<unknown>` (both payload types denote $`J`$); async completion
fulfills it with `undefined`. A throw in an async body leaves it as a throw
in the model, where JavaScript rejects the promise the call returns. A
footprint the body meets on normal return therefore bounds no run of the
call, and an async definition's footprint is `top`
([async definitions](FOOTPRINTS.md#the-checked-callback-contract)).
A non-promise operand is awaited at its own type when its lifetime contract
establishes membership in $`N`$. This includes ordinary arrays and records
with a stable primitive-valued or absent `then`.

**Native promise invariant.** `Promise<A>` denotes a native promise of the
built-ins, with the stable standard `Promise.prototype` and constructor.
Its declared members and `constructor` are inherited; it owns none of those
keys. The constructor's species behavior is standard. These requirements
apply to external values and code as well as the checked source. The
annotation's prototype and own-key bounds prevent a writable structural
alias from replacing those members. Reading `constructor` yields `unknown`;
the inherited constructor is present. No object the program makes meets the
contract ([objects owning `then`](#objects-owning-then)). The native identity and standard
prototype behavior remain [host assumptions](DESIGN.md#trust-surface). Source
augmentations of the standard `Promise` interface are refused: native
factory results meet the reviewed standard declaration, and an augmentation
cannot add a runtime field or method contract to those results.

Under this invariant, the [ECMA-262 operations](REFERENCES.md#ecma-262) give
the following contracts. `Promise.resolve(p)` preserves an existing native
promise through its standard constructor identity path. `await` observes its
fulfillment value without resolving that value again. `Promise.all` obtains each input
through the same native identity path and stores its fulfillment value in a
fresh ordinary array. Thus both operations admit arbitrary payload types.
A fulfilled record may acquire a callable `then` through external mutation;
that does not alter its existing promise's fulfillment value. Fresh
resolution of that record can adopt its `then` instead. In particular,
`catch` and `finally` forward a fulfilled receiver's value by resolving a
fresh promise, so their receiver payload must remain non-thenable.

**Resolvable inputs.** Async return checks that its input is classified:
stable, a native promise of a classified payload, or a union of classified
inputs. Its resulting promise may then be used at a wider result annotation,
including `Promise<unknown>`, while the instance's certificate is still
checked. A bounded numeric parameter and a generic array retain their
precise types. An open record without the lifetime `then` contract has no
classification. An object literal an async body returns, through the
positions of $`\mathrm{returned}(f)`$
([literals a spread copies](SOURCE-ELABORATION.md#literals-a-spread-copies)),
is claimed with its exact keys, the own-key bound
$`\mathsf{among}\ \vec k`$ over the keys it writes. With `then` outside
$`\vec k`$, or written at a primitive, the literal is in the record arm of
$`N`$: its prototype is `Object.prototype`, which has no `then`
([exact contracts](SOURCE-MODEL.md#exact-contracts-and-native-effects), a host assumption).
The claim is a proposal, and Lean checks the bound at the allocation
(`async-object-result`; `invalid-async-return-literal-thenable`, run under
Node).

`Promise.resolve(value)` and `await` require an observation only: a stable
value, a native promise of any payload, or a union of those. Consequently a
native promise containing an open record can be awaited and returned by
`Promise.resolve` while forwarding it through async return requires
additional evidence.

The reaction methods quantify a receiver payload $`U\le N`$ at each call.
`catch` returns `Promise<U | R>`, where $`R\le N`$ is the rejection
callback's result type; `finally` returns `Promise<U>`. This requirement
applies to the operation. `Promise<T>` itself admits arbitrary payload
types, including records, and retains covariance.

A `finally` callback must return a value of $`N`$ or a native
`Promise<unknown>`. The native operation resolves the callback result before
forwarding the receiver's value. An open record result could hide a `then`
that mutates captured storage; discarding its value does not prevent those
effects. A native cleanup promise uses the constructor identity path, and
its fulfillment value is discarded. Its payload therefore needs no
non-thenable bound.

A `Promise` or `PromiseLike` argument of an imported, ambient or library
signature implies the bound $`N`$ on the type parameters it names, and
`Awaited<T>` in a source signature qualifies $`T`$
([implied bounds](#implied-bounds)). The walk proposes intrinsic
arguments from the operand, receiver and expected result
(`instancesFromWalk`, each binder matched by `Synthesis.matchBinder`): in a
union, each operand label goes to the first member mentioning the binder
that it matches, the bare binder last. This proposal assumes no variance of
the named type: Lean checks the complete substituted parameter, result and
binder bounds before accepting an instance.
A `Promise` method's binder written beside a promise of itself is inferred
the same way: `then`'s callback returns `TResult1 | Promise<TResult1>` and
`catch`'s `TResult | Promise<TResult>` (each a `PromiseLike` in TypeScript's
declaration, read as below), so a callback returning a promise of $`U`$, or a
primitive $`V`$, instantiates the binder at $`U`$ or $`V`$:

```math
\frac{\Gamma\vdash f:(\vec A)\Rightarrow\mathsf{Promise}\langle U\rangle\mid V\quad V\le P}
     {\mathit{TResult}:=U\mid V\ \ \text{at}\ \ (\vec A)\Rightarrow\mathit{TResult}\mid\mathsf{Promise}\langle\mathit{TResult}\rangle}
```

The instance is the walk's proposal, checked as any instance of a
scheme ([`compareInstArrsState`](POSITIVE-TYPES.md#instances-of-a-scheme-row)).
Background: [promises and flattened types](REFERENCES.md#promises-and-flattened-types).

### Objects owning `then`

An object the program makes may own a `then` member, a field or a method of
any type (`then-member-fields`). Two facts keep such an object from passing
for a promise or being adopted as one.

**No object the program makes meets `Promise<T>`.** The native `Promise`
contract holds, on its prototype record, the methods' slots, `constructor`
and the required readonly field $`\sigma_{\mathit{tag}}:\mathsf{string}`$, with
$`\sigma_{\mathit{tag}}`$ the standard library's `Symbol.toStringTag`. A
record with a prototype record is the model's `refs` clause owning
`[[proto]]` at that record, so a value of `Promise<T>` owns `[[proto]]` at an
object owning $`\sigma_{\mathit{tag}}`$. Lean checks:

- the symbol list names $`\sigma_{\mathit{tag}}`$ by its declaration identity
  (the module `lib.es2015.symbol.wellknown.d.ts`, the name `toStringTag`),
  and the native `Promise` definition, selected by its identity, states it on
  its prototype as a readonly `string`; a document lacking either is refused
  (`tagDeclarations` in `Claims/Preparation.lean`);
- every prototype a lowered head's row states under `[[proto]]`, through its
  bases, intersections and instances as lowering resolves them, is a head
  whose row is records (`refs` or `dict` clauses; a callable object or any
  other shape is refused), and the only such records holding
  $`\sigma_{\mathit{tag}}`$ are the native `Promise`'s (`tagPrototypes` in
  `Equations/Store.lean`). A copy of
  that record is the same record, so a declaration extending `Promise` holds
  it (`tag-fake-holder`);
- no allocation of the source's code (a literal, a class's prototype or
  instance), no class value's static and no named write is keyed by it
  (`tagGate`), and a key-adding write refuses a key whose possible values
  include it: one typed `symbol`, listed or not, or the tag's literal
  (`executionGrowth` in `Lowering/Execution.lean`;
  `invalid-tag-computed-write`, `symbol-key-growth-refused`); a `unique
  symbol` key other than the tag is admitted (`symbol-key-write`). The parser
  refuses the keys the source writes (`writtenSymbol`, the write at
  `Symbol.toStringTag`).

The symbol list's authenticity and completeness, that its entry is the
library's own symbol and that a symbol the source reaches is listed, are the
parser's, a trusted lowering obligation: Lean checks duplicate entries and
the identity's module and name.

The exclusion these give is conjectured, not proved. It concerns the
ordinary objects certified code allocates, its literals, classes' prototypes
and instances, class values and merges, not the promises the native
operations make:

```math
\frac{o\ \text{an ordinary allocation of certified code}\quad o'\ \text{reached from}\ o\ \text{through}\ [[\mathit{proto}]]}
     {o'\notin⟦\mathsf{Promise}\langle A\rangle⟧}
```

for every $`A`$. The argument:

- such an object owns no $`\sigma_{\mathit{tag}}`$: every key of a literal, a
  class's prototype or instance and a class value is checked above, a
  key-adding write adds no key that may be it, and a merge copies string keys
  only (`copiedKey`, $`\mathsf{data}_h`$);
- its `[[proto]]` is a class's prototype, itself such an allocation, or no
  key at all (a literal owns none). A prototype is reached by no source
  expression, so no write, alias or prototype change reaches it: `__proto__`,
  `Object.create`, `Object.setPrototypeOf` and accessors are outside the
  fragment ([fragment](SOURCE-FRAGMENT.md));
- a class's base is a class of the same file (`invalid-tag-ambient-base`
  refuses a declared one), so the chain holds only such prototypes.

`mode8Accepted_sound` does not depend on it: the theorem gives the modeled safety
of every accepted unit under its premises, and the exclusion is part of the
correspondence between that model and JavaScript, beside the native-promise
invariant on the [trust surface](DESIGN.md#trust-surface). Promises come from
the native operations: async functions and the intrinsics make them during
certified execution, and the native identity and standard prototype of every
value of the external heap at a `Promise` type are host assumptions. A
declaration's tag is no evidence of that identity. A declared class's
`[Symbol.toStringTag]`, own or inherited (`Map`'s), is a field of its
instance, which states no prototype (`declared-symbol-members`,
`invalid-tag-inherited-declaration`, refused first at its methods' binders;
the forged controls of `tag-fake-holder` give a declaration the native
methods, and without the tag it is refused at the return). Other well-known
symbols keep their own restrictions: a declaration's `[Symbol.iterator]` is
read as declared.

**Identity by structure.** A value the program builds is kept out of
`Promise<T>` by structure: certified code writes no `[Symbol.toStringTag]`,
which the native prototype record requires. A native internal slot (the
`[[PromiseState]]` that [ECMA-262](REFERENCES.md#ecma-262)'s `IsPromise`
tests) accepts the same programs, and is the cheaper mechanism for a program
that writes its own `[Symbol.toStringTag]` or subclasses `Promise`, or for
one mechanism shared by `Set`, `Map`, `Date`, `RegExp` and `Promise`. A
survey of 12.9 M lines of library and tooling code in `node_modules`
(2026-10-19, no application code) found custom thenables in 19 packages,
about 30 hand-written tags and about 7 `Promise` subclasses in 5 packages,
against `extends Error` 1,150 times in 236 packages; TScert's own source
has none of the first three.

**A callable `then` reaching a resolution is refused.** The obligations above
stay at each resolving operation:

- `%Await%` and `%PromiseResolve%` require $`\mathsf{Obs}`$ and `%AsyncReturn%`
  $`\mathsf{Desc}`$;
- a `finally` cleanup result is $`N`$ or a native `Promise<unknown>`;
- `%NewPromise%`'s `resolve` takes $`T\le P`$.

A record with a callable `then` is in neither $`N`$, whose record arm
requires `then` absent or a primitive as a lifetime contract, nor `Promise`.
So is an open record such as `{ a: number }`, which admits one. Each
operation refuses it with its own diagnostic (`invalid-await-thenable-literal`,
`invalid-await-thenable-width`, `invalid-await-inherited-then`,
`invalid-async-return-thenable`, `invalid-promise-resolve-thenable`,
`invalid-finally-thenable`, `invalid-new-promise-thenable`, each run under
Node: the `then` is called). An object whose `then` is an array, a
statement list, passes allocation and stays outside $`N`$, so awaiting or
resolving it is refused too. No checked thenable protocol (calling `then`
with resolving functions and adopting the result) exists.

`PromiseLike<T>` is structural: an object whose `then` meets its signature
meets it, and `await` refuses one (`invalid-await-promise-like`). The native
`then` and `catch` resolve their callbacks' results, so there, and only
there, the parser reads TypeScript's `PromiseLike<R>` as the native
`Promise<R>`, by the declaration's identity, and Lean refuses a native
`Promise` definition naming `PromiseLike` (`invalid-then-callback-thenable`,
`invalid-catch-callback-thenable`). The native contract is then no
`PromiseLike`: its `then` takes fewer callbacks (`invalid-promise-like`). `Awaited<T>`
qualifies its binder through an alias as written ([implied bounds](#implied-bounds);
`awaited-alias`, `invalid-awaited-alias-thenable`). `for await` stays refused.
This reading covers the native `Promise` declaration; it is no audit of the
`PromiseLike` positions of imported signatures.

The forged controls (`tests/single-pass-controls.mts`, "forged
declarations: the Promise tag") refuse a document whose tag is renamed or
dropped, stated of another prototype, of a base's or of a callable
prototype, whose native `then` names `PromiseLike`, or whose allocation is
keyed by the tag, and a declaration given the native methods without the
tag.

## Enums

With $`m_1,\ldots,m_n`$ an enum's members and $`v_i`$ the value TypeScript
computes for $`m_i`$ (`getConstantValue`), $`\bot`$ where it computes none.
No member of any enum is named `__proto__`: TypeScript's emit writes a member
by assignment, which for that name runs the prototype's setter and creates
no property.

```math
\frac{\forall i.\ v_i\ \text{computed by TypeScript, finite if a number}\quad
      \text{no reverse key names a member}}
     {\texttt{enum E}\{\vec m\}\ \leadsto\ \texttt{const E}:\mathcal O(E)=\{\overline{m_i:v_i},\ \overline{\mathrm{str}(v_j):\text{"}m_j\text{"}}^{\,v_j\in\mathbb R}\}}
```

with $`\mathcal O(E)`$ the object type of those fields, each readonly at its
value's literal type, in JavaScript's key order where the declaration is. The
type `E` is $`\bigcup_i\{v_i\}`$, `E.A` the literal type of `A`'s value, and
`typeof E` is $`\mathcal O(E)`$. A `const enum` read is its member's value
(`constEnumReads`), and the declaration runs nothing.

A member TypeScript computes no value for has an initializer $`e_i`$ whose
value, a number (TypeScript requires it), is known only at run time, and so
is the key of its reverse mapping. With $`\tau_i`$ a member's value type,
$`\{v_i\}`$ or $`\mathtt{number}`$ where $`v_i=\bot`$, the object of its
members, and the object of its members and of the reverse keys of the values
TypeScript computes, are

```math
\mathcal O^{\circ}(E)=\{\overline{\mathtt{readonly}\ m_i:\tau_i}\},\qquad
\mathcal O^{\rho}(E)=\mathcal O^{\circ}(E)\uplus
  \{\overline{\mathtt{readonly}\ \mathrm{str}(v_j):\mathtt{string}}^{\,v_j\in\mathbb R}\},\qquad
E=\textstyle\bigcup_i\tau_i ,
```

$`\mathcal O^{\rho}(E)`$ in JavaScript's key order where its keys are known.
At $`\mathrm{str}(v_j)`$ the emit writes $`m_j`$'s name, and a later member
whose value, known only at run time, is $`v_j`$ writes its own name there,
so the key holds a member's name; no member's own write reaches it, since
no member is named by a canonical numeric string (below).
The declaration runs each such initializer in order, bound to a constant of
its own, then builds the object with the trusted step
$`\%\mathsf{Enum{:}E}\%:(\mathcal O^{\circ}(E))\Rightarrow\mathcal O^{\rho}(E)`$,
which adds the reverse mapping
([intrinsics](../tools/intrinsics.mts)):

```math
\frac{\exists i.\ v_i=\bot\qquad
      \forall i.\ m_i\notin\{\texttt{NaN},\texttt{Infinity}\}\qquad
      \forall i.\ v_i=\bot\Rightarrow \mathrm{reads}_E(e_i)\subseteq\{m_j\mid j<i\}}
     {\texttt{enum E}\{\vec m\}\ \leadsto\
      \overline{\texttt{const}\ \%E.m_i\%:\mathtt{number}=e_i[\overline{m_j:=u_j}]}^{\,v_i=\bot};\
      \texttt{const E}:\mathcal O^{\rho}(E)=\%\mathsf{Enum{:}E}\%(\{\overline{m_i:u_i}\})}
```

with $`u_j`$ the constant $`\%E.m_j\%`$ where $`v_j=\bot`$ and the literal
$`v_j`$ otherwise, and $`\mathrm{reads}_E(e)`$ the members of `E` that $`e`$
reads, bare, `E.M` or `E["M"]`, as TypeScript binds them (`enumMemberRead`);
any other read of `E` in $`e_i`$ is refused. JavaScript writes each member's
property and its reverse entry between the initializers; only a read of `E`
could observe that order, and a call in an initializer that can read `E`
before it is bound is refused by the initialization order check. A member
named by a canonical numeric string other than `NaN` and `Infinity` is a
TypeScript error (TS2452), so no reverse key is a member's name.

An ambient enum (`declare enum`, not `const`) runs nothing: its object is
the environment's, read as a `declare const` is
([ambient values](#imported-ambient-and-global-values)), with $`v_i=\bot`$ for a
member it does not initialize, which TypeScript leaves opaque:

```math
\frac{\texttt{declare enum E}\{\vec m\}}
     {\Gamma(E)=\mathcal O^{\circ}(E)}\ \textsf{ambient-enum}
```

The type `E` is $`\bigcup_i\tau_i`$ there too.

An enum another module declares, imported or reached through a
declaration, merged declarations together, is the object of its members,
with its reverse keys where that object is built by TypeScript's emit or
checked to hold them:

```math
\frac{\text{every declaration of }E\text{ in a program module, outside an ambient context}\ \lor\
      E\ \text{a host enum whose object is checked}}
     {\Gamma(E)=\mathcal O^{\rho}(E)}\ \textsf{emitted-enum}
```

and $`\Gamma(E)=\mathcal O^{\circ}(E)`$ otherwise. A program module is a
source file outside the standard library, the host packages and installed
packages; an ambient context is a `declare` modifier on the declaration or
an enclosing one, or a declaration file. The import assumption of
[the trust surface](DESIGN.md#trust-surface), that an imported value meets
its declaration, covers a program module's enum as its emit builds it: its
members, and at each value TypeScript computes the name of a member with
that value, as above (`enum-reverse-value-import`, imported directly and
through a re-export). A host enum is read as a value only where the contract
lists it (`hostEnums` in [`compiler-api.mts`](../tools/compiler-api.mts)),
whose runtime object `tests/compiler-api.mts` compares with the declaration
(C1), or as a family's tag enum, whose runtime object activation compares
with the declaration ([activation](HOST-FAMILIES.md#activation)); both by
one condition (`enumObjectMatches`): each member an own data property
holding its value, at each numeric value's key an own data property holding
the name of a member with that value, and no other own key. Any other enum,
a declaration file's or the program's ambient one, is the environment's
object, of which its members alone are assumed
(`invalid-enum-reverse-declared-value-import`, `invalid-ambient-enum-reverse`).
`E.M` is the literal type of `M`'s value and `typeof E` is $`\Gamma(E)`$. An
imported `const enum` has no object to read and is refused as a value. At a
position of a declaration of a
[host package](COMPILER-API.md#host-declarations) the type `E` is `number`
(reading rule 3): TypeScript admits any number at a numeric enum type, and
the flag enums hold combinations of members, which are no member's value.

A read `E[k]` is the keyed read of the enum's object: at a key whose type is
a union of the literals of numeric values the object type states, per
singleton that reverse key's field, the last member's name for
$`\mathcal O(E)`$ and `string` for $`\mathcal O^{\rho}(E)`$
(`enum-reverse-keys`, `compiler-api-enum-reverse`). At `number`, or at a
literal outside those values, the object type states no field, and the read
is refused (`invalid-enum-reverse-number`, `invalid-enum-reverse-outside`):
there the object may hold `undefined` (an enum with a member known only at
run time holds further reverse keys), which TypeScript types `string` by the
enum object's index signature `[x: number]: string` (`string | undefined`
under `noUncheckedIndexedAccess`). A string member has no reverse key
(`invalid-string-enum-reverse`). Each negative but the declaration file's
runs under Node, the ambient one over an object without the reverse
mapping.

## Const assertions

`e as const` returns its operand, claimed at the operand's *const type*:

```math
\mathsf{const}(\ell)=\{\ell\},\qquad
\mathsf{const}([e_1,\ldots,e_k])=\mathsf{readonly}\;[\mathsf{const}(e_1),\ldots,\mathsf{const}(e_k)],
```
```math
\mathsf{const}(\{f_1:e_1,\ldots\})=\{\mathsf{readonly}\;f_1:\mathsf{const}(e_1),\ldots\},\qquad
\mathsf{const}(x)=\Gamma(x),\qquad
\mathsf{const}(e\;\texttt{as const})=\mathsf{const}(e),
```

for a literal $`\ell`$; any other operand is refused. An element or field of a
literal that is none of these (`[x.f] as const`) keeps its own type,
$`\mathsf{const}(e_i)=\tau(e_i)`$, as TypeScript's const context does. The const type is a
proposal: Lean checks the operand's allocation at it and the cast's claim
from the operand's. Other assertions (`e as T`, `e satisfies T`, `e!`) are
the same node with $`T`$ an obligation the operand meets; nothing decides an
assertion true.
