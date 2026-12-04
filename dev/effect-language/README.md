# The paper-rules prototype

> **PROTOTYPE ONLY — SCHEDULED FOR DELETION UPON UNIFICATION.**
> The scripts (`dev/effect-annotations.mts`, `dev/effect-language.mts`) and
> executable (`lean/EffectLanguagePrototype.lean`) in this prototype are isolated
> from `tools/`, `pipeline/`, and `lean/Verification/` (enforced by
> `tests/prototype-isolation.mts`) and will be removed once the paper rules
> are proved inside `SinglePass`.

The prototype applies the rules of
[An effect language for TScert](../../docs/drafts/effect-languages.md) to
TypeScript sources, on top of the ordinary verifier. Its design and why it
is a prototype are in [the mode's draft](../../docs/drafts/paper-rules-mode.md);
the process it follows is AGENTS.md, "Experimental rules: a lighter process".

## What runs

- `dev/effect-annotations.mts` reads a source's paper annotations into a side
  file: each function's effect variables and bounds (`AtMost<{…}>`), each
  call's instance (`f<{…}>(…)`), each callback's effect read from its
  body, and the `effectAssume` statements.
- The ordinary stages build the request, as `make check` does.
- `lean/EffectLanguagePrototype.lean`, the `effect-language-prototype` executable,
  runs the ordinary pass with one extra checker layer (Bound, Anch, the
  meet, Inst's conclusion at walker calls). At every step but a call of a
  slot, the layer's step and its normal effect are the ordinary checker's,
  so such a step keeps the facts it does not name as in the ordinary pass.
  Its soundness is the axiom `effectKeptFactsSurvive`; every verdict it
  supports names it.
- `dev/effect-language.mts` drives the three and prints the ordinary verdict and
  the prototype's per unit.

## Commands

```bash
node dev/effect-language.mts dev/effect-language/walk.ts --project dev/effect-language
```

```bash
node dev/effect-language.mts --check dev/effect-language/expected.json
```

```bash
node dev/effect-language.mts --check dev/effect-language/pretext/expected.json
```

`--check` runs every file an expectation set names and fails on any
verdict that differs from the recorded one. Both sets pass on every commit.
Build first: `(cd lean && lake build verifier effect-language-prototype)` and
`make build-runner`.

## The examples

- `walk.ts`: the paper's walk, with `sumAndTrace` accepted and
  `sumAndAlias` refused.
- `w1.ts`, `w1-walkers.ts`, `w1-snapshot.ts`: a reduced Pretext walker under a
  declared-reach bound, with positive and negative callers and walkers.
- `claims.ts`: a caller's claim about its callback, checked against the
  callback's body.
- `inst-effect.ts`: the caller's facts kept across a walker call.
- `fresh-at-call.ts`: an instance's root the caller allocates, returned or
  stored after the call, accepted; stored before it, after it in a loop
  enclosing it, or by a function run before it, refused.
- `repro-351.ts`: the loop-head pattern of issue #351, fixed in the verifier
  by #353: accepted, with its two refused variants.
- `repro-364.ts`: issue #364, a bounded walker whose loop needs loop-head
  settling (`lackingAt`): accepted once the diagnosing walk runs with the
  checker layer, with an unsafe unbounded variant refused.
- `repro-365.ts`: issue #365, a cursor's grapheme index, which no clause
  bounds by the length of its segment's list: the read refused, the same
  read with both bounds assumed accepted naming #365, and one assuming only
  the upper bound refused.
- `repro-367.ts`: issue #367, a bound over a local whose changing branch
  always leaves at the next statement: the merge keeps the bound disjoined
  with the changing branch's linear condition and releases it past the exit,
  so every unit verifies.
- `assume-lib.ts`, `assume-importer.ts`: a module holding an assume, and its
  importer, which keeps its ordinary verdict under the prototype.
- `review.ts`, `review-importer.ts`: counterexamples to decisions beyond the
  paper's rules, one per rule, each refused.
- `review2.ts`, `review2-reexporter.ts`, `review2-reimporter.ts`,
  `review2-dir/far.ts`: the second review's counterexamples (a write of an
  array's `length`, `push` of no array, a bound or callback type not read,
  a reassigned parameter, a parameter default, a shadowed callback, calls
  through a re-export or from another directory, a class key in a bound),
  each refused, and an instance after an ordinary type parameter, accepted.
- `module-state.ts`: module-private confined state (`"@state"`,
  `Effects<P, T>`, `Join<E, P>`): positive cases for a confined `let` lazy
  cache, a `Partial<Record<...>>` cache, a nested `WeakMap<P, Map<K, Int32Array>>`
  cache, a walker calling a confined helper, and a forwarding adapter with
  `Join<E, { "@state": "any" }>`; negative controls refusing an escaping
  container, a parameter absorbed into a `let` or `WeakMap` and mutated, an
  escaping nested interior, an exported container, a direct parameter write
  claiming `@state`, a `subarray` stored into a mutated cache, and `@state`
  under an `else: "keep"` bound.
- `cursor-and-confined.ts`: preserving destructured handle read links across
  verified `Effects<{ "@state": "any" }, T>` calls before a bounded-callback
  loop (#364), alias-aware bound coverage for parameter cursor fields across
  callbacks, and polymorphic forwarding discharging own-location bound entries
  on a caller-allocated `const` object via `Anch` + `Meet` (#355), with
  negative controls refusing an unbounded callback, a forwarded parameter or
  reassigned `let` cursor, a `Join` mutating the fresh cursor, and a nested
  path through a fresh wrapper.
- `callback-inv.ts`: rule `Callback-Inv` (scoped callback invariants) and
  monomorphic `Effects<P, T>` framing over quantified walkers with omitted
  callbacks and `null` optional arguments: positive cases for
  `layoutWithLines`- and `walkRichInlineLineRanges`-shaped visitor closures
  capturing invariant-bearing handles plus `countLines`/`stepLine` framing;
  negative controls refusing mutation before the call, a walker mutating the
  handle before calling the visitor, a walker escaping the visitor into module
  state, a self-mutating visitor, and an aliased closure mutated before calling.
- `callback-pre.ts`: rule `Callback-Pre` (`@callbackRequires` on bounded
  non-escaping callback parameters): positive cases for direct outer-argument
  capture (`forEachWithIndex` + `sumDirect`), Pretext-shaped forwarding and kept
  field paths (`walkPreparedInner`, `walkPreparedForward`, `walkRichRanges`,
  `createLineLike`), and shorter inline closure arity (`findWholeLike`);
  negative controls refusing an HOF violating `@callbackRequires`, forwarding
  with the wrong outer argument, forwarding to an unannotated helper, a callback
  assuming a stronger bound, a caller mutating the outer field path, and an
  escaping callback.
- `callback-pre-lib.ts`, `callback-pre-importer.ts`: cross-module `Callback-Pre`
  verification: an importer calling a verified `@callbackRequires` export
  (`useGoodHof`) is accepted, while calling or forwarding to an imported HOF
  that violates `@callbackRequires` (`useBadHof`, `forwardBadHof`) is refused.

## The Pretext copy

`pretext/src` is Pretext at commit
`0dafecb370638ddc244909cc949efaf85b1efa26` (`~/GitHub/pretext`), with
the prototype's edits and `src/paper.d.ts`, the effect language's
declarations (`Footprint`, `AtMost`, `Effects`, `Join`), a declaration file
so that their effect parameters, which their bodies do not name, are no
unused ones to TypeScript. Every edit is marked to distinguish permanent
changes from temporary paper-experiment edits:

**Permanent changes** (same core markers as `.claude/skills/bounds-chain/SKILL.md`, with all `throw` statements centralized in `pretext/src/checked.ts` (`failRange`, `failError`, `checkOrThrow`, `checkOrThrowError`) and every call site audited by `node dev/pretext-guard-audit.mts` for 0 raw `throw`s outside `checked.ts`, 0 `missing()` calls, 0 generic `'missing value'` messages, 0 `// PAPER` comments, 0 `// REFACTOR` markers on guard sites, 0 trailing `// REFACTOR` comments, closed `// REFACTOR` tags, and 0 unmarked guards):

- `// bounds bug: <what upstream does wrong>`: an upstream bounds defect fixed
  in place;
- `// contract on callers: <plain words>`: an assumed precondition on public
  API callers;
- `// boundary check (api): <what caller input is validated and why>`: a
  permanent runtime check validating caller-supplied input at a public API
  boundary (distinguishing upstream throwing API specs from `#365`
  cursor/range validations);
- `// boundary check (host): <what browser/DOM/canvas assumption is validated and why>`:
  a permanent runtime check validating a host environment, DOM, or Canvas
  assumption;
- `// domain guard (packed-table): <reason>`: a permanent runtime check
  validating base64/packed-table decoding integrity or unpacked DFA /
  generated table-value bounds;
- `// domain guard (regex): <reason>`: a permanent runtime check relying on
  regular-expression language inclusion (for example, `emojiGraphemeRe`
  implying a non-null `emojiStretchRe` match);
- `// domain guard (float): <reason>`: a permanent runtime check guarding
  IEEE-754 floating-point edge cases (`NaN`, `Infinity`, or subnormal
  underflow, as in `line-break.ts`'s `retreated` calculation);
- `// invariant check (<tag>): <justification>`: an internal runtime invariant
  check protecting bounds or type safety where the verifier does not yet prove
  the upstream contract (`analysis-ensures`, `string-length`,
  `guarded-fact-join`, `map-value-invariant`, or non-throwing
  `cache-recompute` in `measurement.ts`); tracked transparently by
  `node dev/pretext-guard-audit.mts` (throwing vs non-throwing).

**Verification-oriented refactors and prototype-fixture annotations**:

- `// REFACTOR (<tag>): <justification>` (always on the line directly above
  the code, never trailing and never on a runtime guard): a structural code
  shape used so the verifier can prove safety without runtime checks, using
  one of the seven closed tags: `cfg-scaling`, `local-binding`, `dense-write`,
  `map-materialization`, `branch-split`, `loop-shape`, `effect-framing`
  (audited by `node dev/pretext-guard-audit.mts`);
- `effectAssume(fact, "#N");`: an unsafe assumption of a condition, tracked
  by issue N, which is either a verifier extension or a proof the source
  does not yet give. `effectAssume` is
  declared in the file as a function with an empty body and
  `Modifies<{}, void>`, so the ordinary verifier's call changes nothing; the
  prototype checks the statement as `if (!(fact)) throw "#N";`, so after it
  the pass knows `fact` as on the branch of an `if` where it holds, and
  names the issue in the verdict. It does so in the checked file only: an
  imported module is read as written, the source its interface was
  established over.

The edits against the pin:

```bash
for f in dev/effect-language/pretext/src/*.ts; do git -C ~/GitHub/pretext show 0dafecb370638ddc244909cc949efaf85b1efa26:src/$(basename $f) | diff - $f; done
```

`pretext/expected.json` records the ordinary and the prototype's verdict of
every function of the copy.

### Bounds bug and boundary check repros

```bash
node dev/pretext-bug-repros.mts
```

[`dev/pretext-bug-repros.mts`](../pretext-bug-repros.mts) loads `line-text.ts`,
`line-break.ts`, `layout.ts`, and `rich-inline.ts` directly from
`pretext/src/` under Node and checks two groups separately:

- **Upstream bounds bugs (`// bounds bug:`):**
  - `line-text.ts` (`getGraphemeStart`): materializing a line range kept from a
    longer text past a shorter segment's last grapheme. The upstream expression
    (`ends[graphemeIndex - 1]!`, mirrored over the `Int32Array` from
    `getGraphemeEnds`) returns `undefined`, which slices the full segment in
    `buildRangeText` and yields `NaN` source offsets in
    `materializeRichInlineLineRange`; the fixed functions return `ends.length`,
    `""`, and finite end offsets.
  - `measurement.ts` (`getCanvasFont`, unexported; exercised via extracted
    upstream and fixed mirrors): when `families` has fewer entries than
    `genericKeywords`, the upstream expression inserts `"undefined"` as a CSS
    font family name; the fixed expression keeps the generic keyword.
- **Public API cursor boundary checks (`// boundary check:`, #365):**
  - `layout.ts` (`stepNextLine`, via `layoutNextLineRange` and `layoutNextLine`)
    and `rich-inline.ts` (`layoutNextRichInlineLineRange`): pragmatic runtime
    checks validating caller-supplied cursors (negative, non-integer,
    `graphemeIndex >= advances.length`, or `graphemeIndex > 0` on `null`
    advances) at the public streaming API boundaries. Pretext-produced cursors
    satisfy these invariants; calling `normalizePreparedLineStart` and
    `stepPreparedLineGeometryFromStart` directly without the check yields `NaN`
    width on an out-of-range caller `graphemeIndex`, whereas the guarded public
    APIs throw `RangeError`.
