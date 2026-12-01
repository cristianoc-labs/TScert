---
name: review
description: Commit records and review pages for verification work. Use when committing verification changes, when an agent reports its work, and when the user asks to review, compare or choose branches to merge. Every commit message is a structured record — a semantic diff with its reason; review pages are rendered from records, never written by hand.
---

# Commit records and review pages

## Principles

1. **A record is a semantic diff.** An ordinary diff is a delta on code; a
   record is the delta on the high-level things the code implements: a proof
   rule, the semantics, a lowering, a trust assumption, a refusal, the wire.
   Each change says which object changed and how: added, removed or
   modified, with Before and After for a modification.
2. **Every change has its reason.** The record opens with `Why:`: the
   problem in concrete terms — the program that failed, how it showed (the
   refusal message, the wrong value under Node), and why the old design could
   not handle it. A reader learns what was wrong before reading what changed.
3. **Each kind of object has its visual language.** TypeScript is shown as
   highlighted code (one version, or Before/After side by side when the code
   changes); rules and semantics as typeset mathematics; a lowering as source
   form ⇝ target term; outcomes as `refused → verified`.
4. **Plain words.** A record is read by someone who knows TypeScript and type
   systems but not this codebase. Use standard terms; define any notation
   where it appears; Lean names go in the `Lean:` trailer, not the prose.
   Describe JavaScript behaviour apart from the model's representation of it.
5. **Lists, not tables.** Use bullet lists; a table only for a long list of
   regular items.
6. **The author uses discretion; tools guide.** A semantic diff is written
   with judgement: what to show, what to hide, pseudo-code where it explains
   better than the exact form. Tools extract the exact facts the author starts
   from (`make lowering FILE=<file.ts> [FN=<function>]`, which runs
   `node dev/lowering-dump.mts`, prints the program graph the verifier
   checks); every abstraction in the record must
   be one those facts support.
7. **The record states history; documents do not.** A commit is where "what
   was wrong" and "what changed" belong. The global writing rules (present
   facts, claims as strong as their evidence, numbers labelled by what
   produced them) apply to each sentence, and the document rule "no history"
   does not apply to records.

## The record

```
<subject: the change, in a short sentence>

Why:
    <the problem: the failing program, the refusal message or the wrong
    value, and why the old design could not handle it>

<Kind> <added|modified|removed> (<object>):
  Before:
    <the old form>
  After:
    <the new form>

Effect:
    <case>   <kind>   <old outcome> → <new outcome>   <reason>

Example (ts):   (only for a program that is no pipeline case)
    <the program, at most 10 lines>

Gap:        (optional) what stays unsupported, and what it needs
Soundness:  (optional) why the change is sound, or where it is proved
Counterexample:  (for a refusal) the program, then what Node prints

Units: <file.ts#unit …>
Outcome: verified | refused | gap | no-behaviour-change
Parts: <lean-semantics lean-rules lean-proofs lean-lowering parser wire trust docs tests format tools>
Lean: <theorems and definitions, separated by "; ">
Wire: <the wire change>
Trust: <the new trust sentence, or none>
Depends: <branch or commit the units need beside this one>
Measured: <number, before -> after, and what produced it>
Tests: +positive-case -negative-case forged:what-was-forged
Co-Authored-By: <attribution>
```

- **Kinds:** `Rule`, `Semantics`, `Definition`, `Typing`, `Theorem`
  (rendered as mathematics), `Lowering` (source ⇝ term), `Proposal`
  (source form ⇒ proposed type or effect), `Check` (an obligation),
  `Control` (a forced proposal and its refusal), `Refusal`, `Trust`, `Wire`,
  `Docs` (prose), `Example`, `Counterexample` (code), `Tooling` (lines as
  written). The list is closed: the hook refuses a change heading of
  another kind. An added or removed object has one form; a modified one has
  `Before:` and `After:`.
- **The kind is what the object is, never where it lives.** A file, a
  function, a script, a command or a mode is no kind and no object:
  `Function modified (Synthesis.lean)` says where the diff is, which the
  ordinary diff already shows. Name the rule, the obligation, the control or
  the tool the code implements; Lean names go in the `Lean:` trailer.
- **A `Proposal` is a rule of the type and effect computation**: what
  TScert computes for a source construct before anything is checked, a
  type, an instance, an effect or a footprint. It is written as a lowering
  line is, `<TypeScript form> ⇒ <the type or effect proposed>`, with its side
  conditions as `label: …` lines. A proposal decides nothing: the record's
  `Soundness:` names the check that refuses a wrong one (a `Check` of the
  pass, or a `Control`). Where the rule restates an existing one, a
  `Mirrors:` section names it by file and lines; a `Typing` is reserved for
  a rule of the calculus the proofs are about.
- **A `Check` is an obligation acceptance depends on**: what the single
  pass, the referee or the verifier's command requires at a step, an edge, a
  loop head, a unit's entry or a code request. It is written as the
  obligation, `at <where>: <what must hold>`, Before and After when it
  changes. A `Check` added or strengthened states what it now refuses; one
  removed or weakened states in `Soundness:` why nothing unsafe is accepted,
  and its `Effect:` lists every unit whose verdict moves.
- **A `Control` is a forced proposal with its refusal**: the name the force
  takes (`TSCERT_FORCE=<name>`), what it makes the computation state, the
  unit it is shown on, and the two outcomes, `unforced: accepted` and
  `forced: refused at <obligation>`. It also appears in `Tests:` as
  `forced:<name>`. Its body is these lines in this order: `force: <name>`,
  `states: <what the force makes the computation state>`, then for each
  unit `unit: <case> <unit>`, `unforced: <verdict>`, `forced: <verdict> at
  <obligation>`, the verdict first. A `Control` carries no change of
  outcome: it is a test.
- **A `Proposal`'s body has a `⇒` line and a `Check`'s an `at <where>:`
  line**; prose may follow. A line that continues one is indented deeper.
- **The object names its stage and its concept:** the parser's gate, the type
  reader, the pass's front, a lowering, a Lean rule, the verifier's CLI, tooling.
  `Definition modified (type reader: the members of a union)`, not
  `Definition modified (members of a decided union)`.
- **A `Definition` is a concept stated formally:** `name(args) ⟺ …` or
  `name(x) = …`, by cases where it has them, each symbol defined where it
  appears. A sentence about a concept is prose, not a definition: state the
  concept, or describe the change under another kind.
- **A `Theorem` is a statement proved in Lean:** its premises, `⟹`, its
  conclusion, with the definitions it goes through unfolded as far as the
  change shows, and each symbol defined where it appears, as for a
  `Definition`: a predicate named after its Lean definition (`Holds`) is
  defined in words or written in the standard notation (`ρ, h ⊨ K`). A commit that changes what a theorem states, its premise or
  its conclusion, directly or through a definition the statement goes
  through, records `Theorem modified (<name>)` with the statement before and
  after; a change to what `mode8Accepted_sound` states always does, since it
  is what acceptance means. A proof changed under the same statement is no
  theorem change, and a new theorem that is the conclusion of the commit's
  argument is `Theorem added`.
- **`Tooling`** is a change to how the project is built, tested or laid out:
  the runner, a make target, a script, the module structure. A change of
  how a search finds its evidence that leaves every verdict as it was is
  `Tooling` too. It is never a
  `Definition`, since it changes no concept of the calculus or the pipeline.
  Its lines are kept as written, aligned columns included.
- **Sections** are a line `Name:` at the start of a line, followed by text or
  an indented block (2 spaces for `Before:`/`After:`, 4 for content).
- **Mathematics is Unicode, never TeX.** An inference rule is its premises
  (side by side, separated by three or more spaces), a line of `─` ending
  with the rule's name in parentheses, then its conclusion; a blank line
  separates it from other formulas. `_x`, `_{…}` and `^{…}` render as sub-
  and superscripts; an indented line continues the formula above.
- **A lowering line** is `<TypeScript form> ⇝ <term>`; `label: …` lines
  (`true branch: …`) are side conditions; a trailing `(…)` is a note.
- **The examples are the Effect lines.** Each line is one pipeline case,
  its fields three or more spaces apart: the case's name in
  `pipeline/cases.mts`, its kind (`positive`, `negative`, `gap`), its outcome
  before and after (`verified`, `refused`, `gap`; `new` before for an added
  case, `removed` after for a deleted one), and the reason in a few words: the
  refusal's obligation, or what the case shows. `⚠` after the old outcome
  marks it unsound, an acceptance of a program that is not safe. The
  renderer reads each case's program and expected diagnostic from the
  commit, so a line expands to its source with the refused span marked:

  ```
  Effect:
      invalid-computed-conditional-bound   negative   verified ⚠ → refused   number ≤ string at B<number>
      named-tuple-members                  positive   new → verified          plain, optional and rest members
  ```

  An `Example (ts)` block is only for a program that is no case; a case's
  source is never copied into the record.
- **An agreement line is an Effect line of a unit.** Where a change moves
  what the single pass says of a unit and the case's expected outcome stays,
  the line names the case and the unit, the kind `agreement`, the pass's
  verdict before and after, and the pipeline's verdict it is compared with:

  ```
  Effect:
      promise-then-chained show@156   agreement   refused → verified   pipeline verified: the binder's declared default
  ```

  The pass's verdicts are `verified`, `refused` and `not handled`;
  `disagreed` stands before the arrow where the record knows only that the
  unit's verdict differed from the pipeline's.
  The first field is `<case> <unit>`, one space between them, and the
  fields are three or more spaces apart; a statement about a case with no
  unit named goes in `Validation:`. The case exists at the commit.
  A unit the pass accepts where the pipeline refuses is marked `⚠` after
  the new verdict unless the record's `Soundness:` reviews it.
- **`Mirrors:`** (optional) names the existing rule or lowering a
  `Proposal` restates, by file and lines.
  **`Validation:`** (optional) states what was run on the commit and what it
  showed: the suite, whether the run was complete, the units compared. The
  one number a range's summary shows goes in the `Measured:` trailer.
- **The final block is git trailers**: `Key: value` lines, continuation lines
  indented by one space, nothing after them. `git interpret-trailers --parse`
  must read every key. Every behaviour change states `Outcome` and `Trust`.
- A docs-only or tests-only commit still opens with `Why:` and names what
  it changes (`Docs modified (WORK.md row): …`).
- **The subject is a short sentence, at most 100 characters**: the change
  itself, scannable in a range. Detail belongs in the sections.
- **A change heading is one line**, closing with `):` on that line
  (`Docs modified (SOURCE-CONTRACTS.md, WORK.md):`); a heading that wraps is
  not recognised and renders as prose. Name the objects briefly; list more
  in the body.
- **Only the trailers above.** `Units` is left out when no unit is named;
  findings such as a gap go in a `Gap:` section, not a trailer.
- **Prose in a change block is plain words for that reader**: say what the
  object now does in the terms of the language and the type system, and let
  the formula or code carry the precision. Internal names go in `Lean:`.
- **A merge commit** carries `Why:` (what the merged line brings, which
  conflicts were resolved) and `Outcome: no-behaviour-change` with `Parts`:
  its changes are recorded in the merged commits, which a range renders.

`bin/git_hooks/commit_record.sh` (the `commit-msg` hook) checks the
trailers, the subject's length and the change headings.

## Rendering

```sh
node dev/commit-records.mts --out review.html <rev>...
node dev/commit-records.mts --out review.html <base>..<tip>...
```

`make semantic-diff REV=<rev or base..tip>` runs the same command, writing to
`$TMPDIR/semantic-diff.html` (`OUT=` names another file).

- Use commit hashes as range bases, so a page keeps its meaning when a
  branch moves.
- A revision renders one card; a range renders its commits under a heading,
  after a bullet summary per range (units by outcome, parts, new trust, wire,
  depends) and the files more than one range changes.
- `--fragment` omits the document skeleton, for publishing with the Artifact
  tool. The page uses no script and no external data.

## The words of a record

A record uses only the terms of [the glossary](../../../docs/GLOSSARY.md),
the project's established terms, plain words, and the names and terms of
TypeScript and the code. Any other term is explained where it first
appears; a draft's labels (`Dn`, `§n`), trust-row labels and rule notation
count as explained only where the message states what they say. A record
uses no words of process or status ("approved", "now", "reviewed by"). A
term that records keep having to explain, and that a document owns, gets a
glossary line linking to its owner, in the commit that adds the owner's
section; a term without an owner gets one first. Before a push, any deep
dive the range calls for ([STYLE.md](../../../docs/STYLE.md)) is approved
by the owner.

## When to produce a review

- After a batch of agent work, before any merge: render each range. Who
  merges, and when a review is asked for, is
  [AGENTS.md's](../../../AGENTS.md#how-a-pull-request-lands); a
  review asked for is given as these pages.
- When an agent finishes: its report lists the commits; their records are the
  description of the work.
- Agent briefs require records in this format (paste the principles and the
  format into the brief).

## Commit-record vocabulary

Project-process and commit-record terms used in records and review pages:

- **`⚠`**: after an Effect line's old outcome, marks that outcome unsound (an acceptance of an unsafe program) ([the record](#the-record)).
- **Before / After**: the old and new forms of a modified object ([the record](#the-record)).
- **change block**: a heading `<Kind> <added|modified|removed> (<object>):` and its body ([the record](#the-record)).
- **commit record**: a commit message stating the change as a semantic diff with its reason, sections, and trailers ([the record](#the-record)).
- **Counterexample**: for a refusal, the program it excludes and what Node prints for it ([the record](#the-record)).
- **deep dive**: a checked-in slide deck explaining a design or piece of work end to end ([STYLE.md](../../../docs/STYLE.md#decks)).
- **draft**: a design kept under `docs/drafts/` for the owner's decision; `§n` and `Dn` cite its sections and decisions ([DESIGN.md](../../../docs/DESIGN.md#documentation-map)).
- **Effect line**: one pipeline case with its kind, outcome before and after, and reason ([the record](#the-record)).
- **forged:** (in `Tests:`): a control feeding the verifier a tampered document or claim ([the record](#the-record)).
- **Gap**: what stays unsupported after the change, and what it needs ([the record](#the-record)).
- **gap**: a case or construct unsupported for a tracked reason in `WORK.md` rather than a principled refusal ([the record](#the-record)).
- **investigation**: a `WORK.md` row for a failure whose cause is not yet established ([AGENTS.md](../../../AGENTS.md#conventions)).
- **kind** (of a change): one of the closed change-block kinds listed in [the record](#the-record).
- **Measured**: a numeric measurement before and after, with its source and date ([the record](#the-record)).
- **method-effects draft**: the design of stated effects for class methods and fields (`D1`–`D8`) ([method-effects.md](../../../docs/drafts/method-effects.md)).
- **negative case** / **positive case**: a pipeline case expected to be refused / expected to verify ([the record](#the-record)).
- **object** (of a change): the stage and concept named in parentheses on a change-block heading ([the record](#the-record)).
- **Outcome**: the trailer giving the change's result (`verified`, `refused`, `gap`, or `no-behaviour-change`) ([the record](#the-record)).
- **owner**: the project maintainer who decides designs kept as drafts ([DESIGN.md](../../../docs/DESIGN.md#documentation-map)).
- **Parts**: the trailer listing the layers a change touches (`lean-rules`, `parser`, `wire`, `trust`, etc.) ([the record](#the-record)).
- **record page**: a commit record rendered as HTML by `make semantic-diff` / `node dev/commit-records.mts` ([rendering](#rendering)).
- **refused**: rejected by the pipeline, at source processing (`unsupported`) or checking (`unverified`) ([the record](#the-record)).
- **review** (of a branch): the independent review a branch passes before merge ([AGENTS.md](../../../AGENTS.md#how-a-pull-request-lands)).
- **semantic diff**: the delta on high-level objects code implements (rules, lowerings, trust assumptions) ([principles](#principles)).
- **Soundness**: the section stating why a change is sound or where it is proved ([the record](#the-record)).
- **Trust** (trailer): the new trust sentence a change adds, or `none` ([the record](#the-record)).
- **Units**: the trailer naming functions whose verdicts change, as `file#function` ([the record](#the-record)).
- **Why**: the opening section stating the problem in concrete terms ([principles](#principles)).
- **WORK row** / **status table**: the single place tracking open work and progress ([WORK.md](../../../WORK.md#status)).

