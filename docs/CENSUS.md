# Census and statement coverage

This document defines TScert's function-coverage benchmark, release thresholds,
and statement-coverage metric (`dev/census.mts`, `dev/statement-coverage.mts`).
Dated measurements live in [WORK.md](../WORK.md#status).

## Function coverage and release thresholds

The census checks every module in a target directory whole through the
pipeline: one front per file, each code unit checked on its own
([modules and code units](DESIGN.md#modules-and-code-units)). A function is:

- **modularly verified** (modular verification) when its own unit is accepted
  against the signatures and effects of the module values it reads and the
  declared or certified signatures of what it imports;
- **transitively verified** (whole-closure verification) when it is modularly
  verified and every unit in its dependency closure is accepted: the
  dependencies each accepted check prints, its file's initialization, same-file
  functions named by its unit's members (including omitted ones read at their
  signatures), the unit of each census-directory declaration bound by an import
  its unit's members mention (a function's unit; for a default import, the
  `export default function` or default re-export target; for any other value,
  the initialization; for a namespace import, every unit of its module and
  re-exports; for a type, nothing), and the initialization of every
  census-directory module loaded by a loaded module. Any unit that is
  unaccepted, unrun, or unresolved (such as an unfollowed `export *` binding)
  blocks transitive status; the first such unit in breadth-first order is the
  function's transitive blocker.

Transitive status checks the unit preconditions required for
[composed module execution](../WORK.md#module-composition); each accepted check
establishes its own unit's safety under its input contracts.

### Headline metric and release threshold

The headline benchmark and release metric is **modular function coverage of
`tools/`** (TScert's TypeScript front end):

- **Denominator:** every named top-level function declaration with a body in
  `tools/`. Unsupported, unverified, timed-out, and failed functions remain in
  the denominator. Each function counts once (including members of a recursive
  group), with uniform weight regardless of size.
- **Numerator:** functions in the denominator that are modularly verified.
- **Release threshold:** a release `v0.N` requires at least `N × 10%` modular
  function coverage in a complete census of `tools/` on `main`. Reports state
  verified count, total count, and percentage together.

Transitive status is computed in every census record and reported separately
from the headline figure. Censuses of `dev/`, `tests/`, and `pipeline/` are
reported under their own directory names, and multi-directory aggregates state
their scope explicitly.

### Refused units

The parser, control-flow lowering, and front stop a file at its first refusal.
To measure remaining units in the same file, the census runs iterative rounds:

- When a refusal lies inside a function, the census omits that function and its
  recursive group (by mentioned names). The parser reads omitted functions at
  their declared signatures (as ambient declarations) so callers can still be
  checked, while the omitted functions record the refusal as their own outcome.
- When a refusal lies inside a top-level statement, the census omits that
  statement. A `const` whose bindings are all explicitly typed arrow or
  function expressions is read at its written signatures; any other omitted
  top-level statement is treated as having unknown effects, and non-literal /
  non-function module constants are read only at explicit annotations (never at
  TypeScript-inferred types). The initialization unit records the refusal,
  blocking transitive status for any function depending on it.
- Each round omits at least one unit; a refusal owned by no unit refuses every
  unit in the file.

### Selection and CI configuration

`make census FILES=… FUNCTIONS=…` checks the selected units and their
dependency closure (`MODULAR=1` omits the closure); `SHARD=i/n` partitions
files across shards and computes transitive status over the merged records.

CI runs the verifier built from the revision under test over the pinned v0.94
`tools/` corpus (sharing the verifier's dependency installation so compiler-API
host contracts resolve), with per-stage limits of 30 minutes and 4 GiB, and
compares runs whose corpus and stage limits match. Local runs target the
current checkout by default (`--source-root <checkout>` selects another).

## Statement coverage

Statement coverage measures the fraction of executable source statements
verified by a census, weighted uniformly (weight 1 per statement) before
lowering ([`dev/statement-coverage.mts`](../dev/statement-coverage.mts)).

### Inventory and ownership

Executable statement units are: variable statements, expression statements,
`if`, `do`, `while`, `for`, `for...in`, `for...of`, `continue`, `break`,
`return`, `with`, `switch`, `throw`, `try`, `debugger`, `export default` of an
expression, class declarations, and non-`const` enum declarations. Blocks,
empty statements, labels, imports, binding exports, function declarations, and
type-only or ambient declarations are excluded. A compound statement owns its
header (condition, `for` head, `switch` discriminant and cases), while each
body or branch statement is its own unit. Class field initializers and
expression-bodied arrow functions count as one unit each; parameter defaults
belong to no unit.

Each statement belongs to its enclosing code unit: a named top-level function
declaration owns its body's statements (including nested functions); module
initialization owns all remaining statements (top-level code, class members,
and functions held in bindings).

### Classification, formula, and comparison

A statement is **verified** when its owning unit is modularly verified (or
transitively verified under transitive status), **not verified** otherwise
(classified by the unit's outcome: `unsupported/source`, `unsupported/proposal`,
`unverified/search`, `timeout`, `error/…`, or `blocked/transitive`), and
**not run**
(excluded from the denominator) if no run in the record covers its owning unit.

With $`V`$ verified units and $`N`$ counted units, statement coverage is
$`100\,V / N`$ (`n/a` when $`N = 0`$), reported alongside verified functions
over census functions. File and directory totals sum $`V`$ and $`N`$ before
dividing.

Two censuses compare matched units identified by `(file, top-level function,
kind, ordinal within kind)`, tracking transitions among verified, not verified,
and not counted, and reporting additions and deletions separately for counted
units and the full inventory. Each census record stores per-file source hashes,
the full unit inventory, verifier commit, and stage limits.
