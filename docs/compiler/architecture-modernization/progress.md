# Modernization progress ledger

Planning date: 2026-12-06; resequenced 2026-12-07 (findings-driven Phase F before architecture work). Baseline source:
`98e930665075914c446cf4a1e4117ab5c0e54710`.
This ledger starts as a plan, not implementation evidence. Update it in each
WP and use it as the handoff for the next agent.

Status vocabulary: Planned / In progress / Blocked / Review / Verified /
Merged / Deferred. Verified requires actual evidence; Merged requires the
merge and main status. Each parent may have numbered child WPs.

## Current starting point

- PR #18, cross-platform CI regressions, merged. PR Full CI
  [47676111151](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47676111151)
  passed on all three platforms.
- Post-merge main Full CI
  [47682147708](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47682147708):
  Linux and Windows successful; macOS workspace tests failed two
  package-dependency tests. Suspected temporary-directory collision;
  not confirmed. See WP-00.
- No benchmark baseline, architectural change or new language decision is
  claimed. No code implementation belongs to this planning PR.

| WP | Status | Depends on |
| --- | --- | --- |
| 00 | Merged — green main | — |
| FW-00 | Verified — baseline recorded | 00 |
| FW-01 | Merged — closed (a–e) | FW-00 |
| FW-02 | Verified locally — FW-02a (LANG-16), FW-02b (LANG-13 part), FW-02c (LANG-15), and FW-02d (COL-08 remove/insert) done locally, awaiting CI | FW-01 |
| FW-03 | Verified locally — FW-03a (LANG-11), FW-03b (LANG-10), FW-03c (LANG-12), FW-03d (`char::from_u32`) done locally, awaiting CI | FW-02 |
| FW-04a | Verified locally — audit/ownership-slice.md recorded | FW-00 |
| FW-04b | Verified locally — dynamic-index `swap(xs[i], xs[j])` (F32) and F08 regression matrix | FW-04a |
| FW-05 | Verified locally — LANG-09 (`loop if`) and LANG-14 (postfix `?`) | FW-03 |
| FW-06 | Verified locally — FW-06a (`write_str`), FW-06b (formatter fixed point), FW-06c (TOOL-07 `## Sample session` stdin harness), FW-06d (stdin extension) | FW-05 |
| FW-07 | Verified locally (partial) — stress-test findings batch: six language/engine fixes plus loan-analysis and plain-nested-struct fixes; open items listed in the entry | FW-06 |
| DG-1 | Verified locally — Phase F closed; Phase 1 authorized | FW-00 to FW-06 |
| 01a | Verified locally — `audit/inventory.md` | 00, DG-1 (ownership slice done as FW-04a) |
| 01b | Verified locally — `audit/feature-flow.md`, `audit/duplication.md` | 01a |
| 01c | Verified locally — `audit/baseline.md` | 01a, 00 |
| 01d | Verified locally — `audit/target-architecture.md` | 01a–01c |
| 02a | Verified locally — canonical `SymbolId`/`SymbolTable` in `memobits-resolve` | 01d |
| 02b | Verified locally — canonical semantic type model and IR boundary in `types/model.rs` | 02a |
| 02c | Verified locally — canonical `IntrinsicId` registry and unified dispatch in `types/intrinsics.rs` | 02a–02b |
| 02d | Verified locally — canonical operator-to-interface registry in `types/operations.rs` | 02b–02c |
| 03a | Verified locally — `SourceLoader` separated in `memobits-resolve/src/loader.rs` | 02a, 01d |
| 03b | Verified locally — extension conformance pass separated into `memobits-resolve/src/extensions.rs` | 03a, 02a–02c |
| 03c | Verified locally — typed facts contract extracted into `types/facts.rs` and tests into `types/access_tests.rs` | 02b–02d, 03b |
| 03d | Verified locally — pattern/match decision-tree lowering extracted into `lower/patterns.rs` | 03c |
| 04a | Verified locally — `TerminatorKind`/`borrowed_string_option` centralization + canonical `InstructionEffects` in `memobits-ir` | 03d |
| 04b | Verified locally — entry/library outcome layout and metadata planner extracted into `memobits-wasm/src/entry_adapter.rs` | 04a |
| 04c | Verified locally — shared ABI layout/type/MemArg helpers consolidated in `component/abi_helpers.rs` | 04a–04b |
| 04d | Verified locally — all 5 component adapters migrated onto `component/abi_helpers.rs` | 04c |
| 04e | Verified locally — Wasmi package bridge and tests separated into `wasmi_bridge.rs` and `tests.rs` | 04c–04d |
| DG-2 | Deferred — Phase 5 & 6 stay deferred pending measured perf/stdlib need | 01c, 01d |
| 05a–05e | Deferred behind DG-2 | DG-2, 04a–04e |
| 06a–06d | Deferred behind DG-2 | DG-2, 02c, 03b |
| 07a | Done — WP-07a-1 (`pub use`), WP-07a-2 (named/default params), WP-07a-3 (`?.`) verified | DG-1 |
| 07b | Done — WP-07b-1 (`capacity`/`reserve`/`shrink`) and WP-07b-2 (library `Queue`/`Set`/`Map` + negative tests) verified | FW-03, FW-04b |
| 07c | Done — LSP `textDocument/formatting` verified locally | DG-1 |
| 08a | Planned / consumer gated (first item is FW-06) | DG-1 |
| 08b | Planned / consumer gated | 08a, 04c–04e |
| 09 | Verified locally — `audit/final-review.md` recorded | mandatory WPs complete, deferrals documented |

## WP-00a — Package test fixture isolation (2026-12-07)

- Status: Merged; see WP-00 closure below. The following bullets preserve the original candidate investigation.
- Baseline: `eff87dc7c73e7f46ed9961c83a3128ae699698b1`.
  [Full CI 47710111263](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47710111263)
  passed all three platform jobs, including default and light CLI checks.
- Historical failure: macOS job
  [146185432944](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47682147708/job/146185432944)
  reported zero binary exports instead of one and a missing source file in
  the two package dependency tests. The current helper constructs a path
  using PID and wall-clock nanoseconds, then uses create_dir_all, which
  succeeds for a pre-existing directory. Two fixtures can consequently
  share a directory and either Drop can delete the other's files. This
  collision mechanism is credible; the historical root cause is **not
  confirmed** by the available logs. The later green CI does not prove
  the intermittent failure is resolved.
- Candidate: use a process-local atomic sequence plus exclusive create_dir
  with retry on AlreadyExists in
  `crates/memobits-analysis/tests/package_dependencies.rs`. Add a deterministic
  test with a pre-existing path and sentinel, ensuring both newly reserved
  directories are distinct and cleanup does not delete either another
  live fixture or the occupied directory. Preserve both package identity
  tests unchanged.
- Analogous helpers inspected: CLI common Fixture already uses an atomic
  sequence and exclusive creation; project discovery Fixture uses an atomic
  sequence but create_dir_all (no same-process timestamp collision; stale
  directory reuse is a separate hardening candidate). No unrelated changes.
- Baseline evidence: the current macOS job used rustc 1.100.1 and both
  package tests passed; guide smoke reported 187 passed in each CLI mode
  and Ok(i32(42)) for source/core Wasm. Component execution in the default
  mode also returned Ok(i32(42)). This is retrieved CI evidence, not a
  local execution.
- At candidate preparation, pending: run the affected integration target repeatedly on macOS with
  default parallelism and once with one test thread; validate candidate
  Full CI and post-merge main; if failures recur, investigate package
  resolution rather than attributing all failures to directory collision.
  No candidate test execution or equivalence run is claimed here. FW-00
  remains pending, including exact regression-corpus counts and the
  final baseline SHA. No compiler production or language changes.

## WP-00 — Closure and residual risk (2026-12-07)

- Status: Merged. PR [#23](https://github.com/mhmtsnmzkanly/memobits/pull/23)
  candidate `d80001976b385a25975e22dd49ee8d19e97329e8`;
  merge `e45fdd3bde961b5331b07a5d9f623f22d8981fbe`.
- [Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47730152295)
  and [ready PR Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47731932478)
  succeeded. The macOS candidate log shows all three package-dependency
  tests passing, including the new exclusive-directory regression.
- [Targeted macOS repeats](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47734434198):
  verification branch checked out and explicitly checked the exact candidate
  SHA, ran `cargo test --locked -p memobits-analysis --test package_dependencies`
  five times with normal parallelism and once with `-- --test-threads=1`.
  All six invocations reported 3 passed, 0 failed (18 executions). The
  one-off workflow is not part of main.
- [Post-merge Full CI 47737513497](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47737513497)
  passed all three platform jobs, including the original two package identity
  tests and new isolation test. Existing sidecar, LSP URI, command-help and
  feature-gate checks remain green; Windows Wasmi optimization workaround in
  Cargo.toml was not changed.
- Residual risk: the unsafe test-directory reuse mechanism is fixed and
  repeat tests pass, but the historical macOS failure was not reproduced
  before the fix; the logs do not prove collision was its root cause.
  Reopen WP-00 and investigate package resolution if the failure recurs.
  No production compiler semantics or ABI changed. No speed claim.

## FW-00 — Regression baseline (2026-12-07)

- Status: Verified baseline; this ledger records the evidence for review.
- Exact tested main SHA: `e45fdd3bde961b5331b07a5d9f623f22d8981fbe`.
- [Full CI 47737513497](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47737513497):
  [Linux](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47737513497/job/146360967952),
  [Windows](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47737513497/job/146360967914),
  [macOS](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47737513497/job/146360967928).
  Toolchain from each job: rustc 1.100.1 (20ddd0171 2026-11-25),
  cargo 1.100.1 (3acc79c0c 2026-11-05). Targets: x86_64-unknown-linux-gnu,
  x86_64-pc-windows-msvc, aarch64-apple-darwin. Counts below are from actual
  CI job logs, not local execution.

| Command / verification | Linux | Windows | macOS |
| --- | ---: | ---: | ---: |
| `cargo fmt --all -- --check` | pass | pass | pass |
| `cargo check --locked --workspace` | pass | pass | pass |
| `cargo clippy --locked --workspace --all-targets` | pass | pass | pass |
| `cargo test --locked --workspace --no-fail-fast` | 1890 passed | 1891 passed | 1890 passed |
| `cargo build --locked -p memobits-cli` | pass | pass | pass |
| `bash .github/scripts/cli-smoke.sh debug default` | pass | pass | pass |
| `cargo test --locked -p memobits-cli --no-default-features --no-fail-fast` | 933 passed | 935 passed | 933 passed |
| `cargo build --locked -p memobits-cli --no-default-features` | pass | pass | pass |
| `bash .github/scripts/cli-smoke.sh debug light` | pass | pass | pass |
| `mb test --project examples/guide/project.toml` (default smoke) | 187 passed | 187 passed | 187 passed |
| Same guide test (light smoke) | 187 passed | 187 passed | 187 passed |
| `examples_documented` integration target (included in workspace command) | 3 passed | 3 passed | 3 passed |
| Same integration target (included in light CLI command) | 3 passed | 3 passed | 3 passed |
| Package-dependency integration target (included in workspace command) | 3 passed | 3 passed | 3 passed |

All Cargo counts are sums of each command's Rust test-result summaries
(147 workspace summaries and 58 light summaries per OS, including empty
suites); no failures, ignored or filtered tests reported. Platform-specific
totals are retained separately. The example harness and package tests are
subsets of the Cargo counts, not additional Rust tests. Guest guide tests
are separate from Cargo test counts.

Corpus scope was verified from the pinned tree and the integration harness:
43 directly discovered project manifests (19 apps, 13 games, 10 topics,
1 guide) plus 3 standalone analysis inputs for formatting. The harness's
three tests check README output convention, formatting, and every project
from source and as standalone core Wasm, including the README test-summary
match and host manifest where required. Both default and lightweight
configurations pass all three tests on all platforms. The harness does not
print individual guest test counts on success; do not confuse the three
Rust harness tests with the 43 projects. Guide smoke separately reports
187 tests, source and core artifact result Ok(i32(42)), and Wasmtime exec
of the core artifact in the default configuration. Lightweight exec
correctly reports PE004. No claim of an explicit guide Component build in
this smoke script, nor a separately executed per-project Wasmtime corpus
or equivalence script.

- Regression gate: [verification contract](verification.md), unchanged.
- No production changes, additional tests or performance measurements
  in FW-00. This is a documentation-only baseline record. Future compiler
  packages must compare against these counts and retain the complete corpus;
  explain expected test-count changes. Documentation-only CI does not
  replace the compiler baseline evidence above.
- Next: FW-01 diagnostics (one bounded child per diagnostic) and FW-04a
  read-only ownership audit once FW-00 is incorporated. Keep semantic rules
  and negative tests intact.

## FW-01a — Named-parameter access diagnostic (2026-12-07)

- Status: Merged (2026-12-08 closure). PR [#26](https://github.com/mhmtsnmzkanly/memobits/pull/26),
  merge `08901f88172dc5b09f7660118bd707ab4ef80105`; [post-merge main CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47763484350) passed.
- Baseline: `77c969198674d1fb08c31500fa802ad4d5f35a9b`, FW-00 record merged in PR
  [#25](https://github.com/mhmtsnmzkanly/memobits/pull/25).
  [Post-merge CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47742495451)
  passed (documentation-only); compiler baseline is FW-00 above.
- Scope: SE002 for misplaced named parameter access, e.g.
  `share level: i32` instead of `level: share i32`. Keep error code,
  primary text, offending token span and recovery unchanged. Add help
  only when a reserved access keyword is followed by an identifier and
  a colon in a named-parameter position. Receiver syntax is unchanged.
- Changes: syntax item parser, parser tests, CLI check integration test.
  Added two parser tests (invalid forms, valid forms and unrelated errors)
  and one CLI test for rendered help. Existing language semantics,
  guide and its 187 tests unchanged.
- No locally executed tests or benchmark claim. Pending Fast and Full
  CI; compare FW-00 baseline, expected increase of two workspace parser
  tests and one CLI integration test (also one in the lightweight CLI).
- Next: verify candidate, then continue FW-01 diagnostic children.

## FW-01b — Heap-owning struct diagnostic wording (2026-12-07)

- FW-01a: merged PR [#26](https://github.com/mhmtsnmzkanly/memobits/pull/26)
  at `08901f88172dc5b09f7660118bd707ab4ef80105`. Candidate `3addab63cafb2dd3d7d8a18dd554ad716c0661d3`
  [Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47750464917)
  and [Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47754688922)
  passed. Workspace counts Linux/macOS 1893, Windows 1894; lightweight
  counts Linux/macOS 934, Windows 936; guide 187 in both modes. All three
  new tests pass on every platform. [Post-merge main CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47763484350)
  passed. The earlier rustfmt failure was corrected before review.
- FW-01b status: Merged (2026-12-08 closure). PR [#27](https://github.com/mhmtsnmzkanly/memobits/pull/27),
  merge `d55a754a739d2fe1ab95591c1afc2c4f56c5f9ac`; [post-merge main CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47830200596) passed. Baseline: same merge SHA.
- The layout's historical `has_string_fields` flag covers String, List,
  Box and recursively owning aggregates. Six diagnostic texts in Wasm
  validation/layout are corrected to describe the actual heap-owning
  shape or restriction, without renaming internal predicates, changing
  spans, or relaxing checks. String-specific branches are left alone.
- Existing CLI negative cases for String-containing structs now pin
  the corrected messages; add analogous List-only forwarding and
  List-plus-plain-record layout cases to those same test functions.
  These are rejection tests for current behavior, not a decision to
  retain the limitations: FW-04 owns the forwarding fix.
- No production semantics or guide changes. Rust test-function counts
  should remain unchanged. CI results are in the closure entry below; no local
  execution, equivalence run or benchmark claim at candidate time.
- Next: verify FW-01b, then proceed to TE017/TE007 diagnostic ordering.

## FW-01c — Enum equality diagnostic order (2026-12-07)

- FW-01b: merged [PR #27](https://github.com/mhmtsnmzkanly/memobits/pull/27)
  at `d55a754a739d2fe1ab95591c1afc2c4f56c5f9ac`. Candidate `c22cc560abffed4d359a77f3f91f6ef7c0b7976c`
  [Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47823930956)
  and [Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47824352074)
  passed. Workspace Linux/macOS 1893, Windows 1894; lightweight Linux/macOS
  934, Windows 936; guide 187 in both modes. All three changed negative
  test functions passed on all three platforms in both modes. Initial
  rustfmt and stale test-message failures were corrected.
  [Post-merge main CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47830200596)
  passed.
- FW-01c status: Merged (2026-12-08 closure). PR [#28](https://github.com/mhmtsnmzkanly/memobits/pull/28),
  merge `f61cb4fb5795a764d816042d2e93ed0c47ddc3eb`; [post-merge main CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47927955244) passed. Baseline: same merge SHA.
- Scope: F29 enum equality without a visible PartialEq implementation.
  Operand checking may emit TE017 for a direct unit-variant temporary
  before the unsupported comparison emits TE007. Move TE007 ahead of
  those operand diagnostics only when the entire intervening suffix
  consists of the direct temporary errors. Keep codes, messages, spans,
  earlier diagnostics and type-checking behavior unchanged. Do not
  reorder arbitrary TE017/TE007 pairs or relax accepted syntax.
- Add analysis tests for both operand positions, both equality operators,
  two temporaries, a scalar left operand, and a preceding independent
  error; add a CLI rendering order regression. Expected workspace +2,
  lightweight CLI +1; guide unchanged.
- No local execution, equivalence run or benchmark claim. The separate
  borrow-argument diagnostic reported in F29 is not claimed fixed.
- Next: validate the candidate; inspect remaining F29 borrow-argument
  wording, then TE024 missing option predicate hint and reference docs.

## FW-01c follow-up — Explicit parameter access diagnostics (2026-12-07)

- Status: Merged (2026-12-08 closure), PR #29 at `9ed100257e0b79f5e4b2b5c652057aaf122efeb5`;
  [post-merge main CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47937548588)
  passed on all three platforms. Baseline was merged PR #28, `f61cb4fb5795a764d816042d2e93ed0c47ddc3eb`.
  PR #28 passed [Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47861170037)
  and [Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47863472706);
  workspace 1895 Linux/macOS and 1896 Windows, lightweight 935 Linux/macOS
  and 937 Windows, guide 187 in both modes. Both added tests passed.
  PR #29's initial rustfmt failures in its two test files were corrected
  before merge (candidate and main CI results are in the closure entry below).
- F29 (sokoban-04): a named owned aggregate passed without the explicit
  borrow/share conversion may emit a generic whole-value TE017 before
  the more actionable access mismatch TE017. Prioritize the mismatch
  only for the exact two diagnostics at the argument's own span. Retain
  both messages, codes, spans, unrelated diagnostics and all validation.
- Add analysis and CLI tests, including borrow/share, an earlier
  independent error and valid explicit conversions. Expected workspace
  +2 and light CLI +1 relative to this baseline; guide unchanged.
- No local test or equivalence claim at candidate time (CI results are in
  the closure entry below). No change
  to language or ownership rules.

## FW-01c and FW-01e — Closure evidence (2026-12-08)

- PR #28 post-merge main CI [47927955244](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47927955244)
  passed.
- FW-01c parameter access: PR #29 candidate
  `a2525a5dc52e5b2900773529a0600050277d0d09` passed
  [Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47928179009)
  and [Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47932022435).
  Workspace Linux/macOS 1897, Windows 1898; lightweight Linux/macOS 936,
  Windows 938; guide 187 in both modes. Both new test functions passed.
  The intervening main update was PR #31, four Markdown paths disjoint
  from PR #29; checked the complete changed path sets and clean merge
  status, no compiler or test delta. Merged at `9ed100257e0b79f5e4b2b5c652057aaf122efeb5`;
  [post-merge main CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47937548588)
  passed on all three platforms.
- FW-01e: [PR #31](https://github.com/mhmtsnmzkanly/memobits/pull/31)
  merged at `1cd7f120a2440a52f53ee9c73b463e70d8c5a759`.
  [Quick reference](../../language/quick-reference.md) and
  [known limits](../../language/known-limits.md) linked from docs index;
  historical draft marked as such. Compared against decisions, inventory
  and guide; checked 80 relative links and fenced block balance. Snippets
  illustrative, not independently executed. Docs-only
  [Fast](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47932591436)
  and [Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47932601403)
  passed; [main CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47932705581)
  passed. No Rust/MB changes or unnecessary compiler builds.
- FW-01a to FW-01e are merged; FW-01 closes when the post-merge main CI of
  FW-01d passes (see below). Next implementation package FW-02 starts with LANG-16; use the existing
  work-package order and runnable guide contract. No new language feature
  is implemented in FW-01.

## FW-01d — Missing outcome predicate help (2026-12-08)

- Status: Merged (2026-12-08). PR [#30](https://github.com/mhmtsnmzkanly/memobits/pull/30),
  merge `22407d99de2ed142845113f0db961f88e0d29075`. Ready-PR
  [Full CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47939571925)
  passed on Linux, Windows and macOS. A local run of the `outcomes` (33) and
  `d3_optional_spellings` (8) targets passed and `cargo fmt --check` was clean.
  [Post-merge main CI 47942066557](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47942066557)
  passed on all three platforms (checked 2026-12-08). FW-01 is closed.
  History: baseline was main `9ed100257e0b79f5e4b2b5c652057aaf122efeb5`.
  Initial rustfmt failures corrected; prior candidate
  `deec49841881e54e51e3c4e577ac33d309008918` passed [Fast CI](https://github.com/mhmtsnmzkanly/memobits/actions/runs/47932218781).
  Fresh candidate verification required.
- F37 / TOOL-05: missing is_some/is_none and is_ok/is_err predicates
  fall through to TE024 field lookup. Retain the same code, message
  and span; add match guidance only for the corresponding actual
  compiler-known Option/Result template identity, not lookalike enums
  or unrelated fields. No method resolution or acceptance change.
  Existing inherent extension lookup remains untouched.
- Add analysis and CLI regression tests for all four names, aliases,
  unrelated names/types, and a valid match workaround. Expected
  workspace +2, lightweight CLI +1; guide unchanged.
- Equivalence run and benchmark: not applicable (diagnostic text only).
- Next: FW-02 implements
  the predicates separately.

## FW-02a — LANG-16 (2026-12-08)

- Package / child: FW-02 child 1, LANG-16 `is_some()`, `is_none()` on `T?` and
  `is_ok()`, `is_err()` on `T ! E` / `T ?! E`. FW-02 stays In progress.
- Status: implemented locally, verified below; not pushed, no PR, no CI link.
- Baseline SHA / branch: `22407d99de2ed142845113f0db961f88e0d29075`, branch
  `feat/fw02-lang16-outcome-predicates`.
- Design and scope: compiler-known method special case beside `push`/`pop`/
  `clear`. Type check (`outcome_predicate` in `types.rs`) accepts the four names
  on the Option or Result template (by template identity, one reference level),
  returns `bool`, and does not run when a user extension method of the same
  name exists. Lowering (`lower_outcome_predicate` in `lower.rs`) borrows the
  receiver (place, or a hidden owner for a call result), emits `EnumTag` and
  compares it with the variant index, so the receiver is never moved. Option
  receivers with `is_ok`/`is_err` and Result receivers with `is_some`/`is_none`
  give TE007; arguments give TE010; other receivers keep the TE024 field-access
  error. No IR, Wasm, ownership, `swap`, BE005 or LE900 change.
- Removed: the FW-01d `outcome_predicate_help` TE024 hint (unreachable for these
  names). Replaced the analysis test
  `missing_outcome_predicates_have_template_specific_help` with
  `outcome_predicates_lower_without_moving_the_receiver` and
  `outcome_predicates_reject_wrong_receivers_and_arguments`, and the CLI test
  `missing_optional_predicate_explains_match_workaround` with
  `optional_predicate_runs_without_match` (runs and prints `Result: i32(42)`).
- Changed files: `crates/memobits-analysis/src/types.rs`, `lower.rs`,
  `crates/memobits-analysis/tests/outcomes.rs`,
  `crates/memobits-cli/tests/d3_optional_spellings.rs`,
  `examples/guide/src/enums_outcomes.mb`, `examples/guide/README.md`, and the
  documents `docs/language/feature-inventory.md` (LANG-16 Shipped, limits),
  `known-limits.md`, `quick-reference.md`, `decisions.md`, `docs/roadmap.md`
  and this ledger.
- Tests added: 5 guide `test fn` (guide 187 to 192); analysis +1 net (one test
  replaced by two); CLI 0 net (replaced). Workspace after: 1900 passed, 0 failed
  (1899 before by arithmetic from the replaced tests; the before run was not
  executed).
- Commands / results: `cargo fmt --all -- --check` exit 0;
  `cargo test --locked --workspace --no-fail-fast` 150 suites, 1900 passed,
  0 failed (includes `examples_documented`);
  `mb test --project examples/guide/project.toml` 192 passed; `mb run --project
  examples/guide/project.toml` and `mb run` of the built standalone
  `guide.wasm` both print `Result: Ok(i32(42))`; the standalone
  `guide-tests.wasm` (`mb build --tests`, then `mb test`) runs 192 passed.
  Lightweight CLI (`cargo test --locked -p memobits-cli --no-default-features
  --no-fail-fast`, separate target dir) 58 suites, 937 passed, 0 failed. Clippy, smoke scripts and hosted CI were
  not run.
- Deviations / risks: a Box receiver and non-enum receivers are not special
  cased; call-result receivers use a hidden temporary owner (verified for
  `string?` via a function call in a scratch program, not in the guide).

## FW-02b — LANG-13: `char as u32` and numeric literal suffixes (2026-12-08)

- Package / child: FW-02 child 2, LANG-13 `char as u32` and numeric literal
  suffixes (`i8`..`i64`, `u8`..`u64`, `f32`, `f64`, e.g. `1u64`, `0xFF_u8`,
  `1.5f32`, `0u32..6`, `0..=5u32`). `char::from_u32 -> char?` is deferred to
  FW-03 (needs LANG-11). FW-02 stays In progress.
- Status: implemented locally, verified below; not committed/pushed, no PR, no CI link.
- Baseline SHA / branch: `b645f03` (FW-02a on `main`).
- Design and scope:
  - Syntax (`crates/memobits-syntax/src/literals.rs`, `lib.rs`, `numeric.rs`):
    `NumberLiteral` carries `suffix: Option<&'static str>`, `is_float()`, and
    `is_untyped_integer()`. `lex_number` and `lex_radix` accept valid numeric
    suffixes (including an optional `_` separator before the suffix; integer
    suffixes on integer/radix literals, float suffixes on decimal literals;
    `0x1f32` stays an unsuffixed hex integer because `f` is a hex digit) and
    report SE001 for invalid suffixes, integer suffixes on float literals, and
    float suffixes on radix literals. Tuple projections (`t.0u32`) and
    type-level integer arguments (`array<i32, 4u32>`) require unsuffixed
    integers. Token-based `mb fmt` preserves suffixes verbatim.
  - Const evaluation (`crates/memobits-resolve/src/consts.rs`): suffixed
    literals fix their type and range-check against the suffix (negating an
    unsigned suffixed literal is TE007); `char as u32` evaluates to the scalar
    code point; untyped-literal inference in binary expressions skips suffixed
    literals.
  - Analysis, IR and Wasm (`crates/memobits-analysis/src/types.rs`, `lower.rs`,
    `constants.rs`, `crates/memobits-ir/src/lib.rs`,
    `crates/memobits-wasm/src/operations.rs`): suffixed literals fix their type
    in expressions, unary `-`, binary expressions, range loop bounds
    (`0u32..6`, `0..6u32`), and `match` literal/range patterns; out-of-range
    values report TE008, mismatched types report TE002/TE030, and unsigned
    negation reports TE007. `char as u32` is admitted in type checking, static
    constant folding, lowering (`InstructionKind::Cast` from `Primitive::Char`
    to `Primitive::U32`), IR validation, and Wasm emission (no-op on the 32-bit
    scalar representation); other `char` casts (`char as u8`, `char as i32`,
    `u32 as char`, `char as char`) stay TE007.
- Changed files: `crates/memobits-syntax/src/literals.rs`, `lib.rs`,
  `numeric.rs`, `crates/memobits-syntax/tests/f3_literals.rs`,
  `crates/memobits-resolve/src/consts.rs`,
  `crates/memobits-analysis/src/types.rs`, `lower.rs`, `constants.rs`,
  `crates/memobits-analysis/tests/types.rs`,
  `crates/memobits-ir/src/lib.rs`,
  `crates/memobits-wasm/src/operations.rs`,
  `crates/memobits-cli/tests/f1_followups.rs`,
  `examples/guide/src/numbers.mb`, `examples/guide/src/text.mb`,
  `examples/guide/README.md`, and docs (`docs/language/feature-inventory.md`,
  `known-limits.md`, `quick-reference.md`, `decisions.md`, and this ledger).
- Replaced test case: in `crates/memobits-cli/tests/f1_followups.rs`
  (`malformed_numeric_literals_are_lexer_errors`), replaced `"0xFF_u8"` (now a
  valid suffixed hex literal) with `"0xFF_u128"` (`invalid numeric literal
  suffix`).
- Tests added: 4 guide `test fn`s (guide 192 -> 196: 3 in `numbers.mb`, 1 in
  `text.mb`); +3 syntax tests (`f3_literals.rs`, including formatter
  idempotence); +3 analysis tests (`types.rs`); +2 CLI tests
  (`f1_followups.rs`). Workspace: 1900 -> 1908 passed (+8 net).
- Commands / results: `cargo fmt --all -- --check` exit 0;
  `cargo test --locked --workspace --no-fail-fast` 147 suites, 1908 passed,
  0 failed (includes `examples_documented`);
  `mb test --project examples/guide/project.toml` 196 passed;
  `mb run --project examples/guide/project.toml`, standalone `guide.wasm`
  (`mb run` and Wasmtime `mb exec`) all print `Result: Ok(i32(42))`;
  standalone `guide-tests.wasm` (`mb build --tests`, then `mb test`) runs
  196 passed. Clippy, lightweight CLI, smoke scripts and hosted CI were not
  run.
- Deviations / risks: `char::from_u32` is intentionally omitted until FW-03
  (LANG-11). `0x1f32` remains an unsuffixed hex integer because `f` is a hex
  digit (matching Rust).

## FW-02c — LANG-15: module-level `const` arrays (2026-12-08)

- Package / child: FW-02 child 3, LANG-15 module-level `const` arrays
  (`const T: array<i32, N> = [...]`, `[val; N]`, nested const arrays, `const`
  length `N`, cross-module `pub const` arrays, constant indexing, `loop`
  iteration, `let` bindings, function arguments, and `[build] alloc = false`).
  FW-02 stays In progress (COL-08 `List::remove`/`List::insert` next).
- Status: implemented locally, verified below; not committed/pushed, no PR, no CI link.
- Baseline SHA / branch: `b645f03` (with FW-02b local changes on top).
- Design and scope:
  - Const evaluation and inlining (`crates/memobits-resolve/src/consts.rs`,
    `crates/memobits-syntax/src/lib.rs`, `self_type.rs`,
    `crates/memobits-resolve/src/names.rs`, `crates/memobits-cli/src/lsp.rs`):
    extended `CTy` with `CTy::Array(Box<CTy>, u32)` and `CVal` with
    `CVal::Array(Vec<CVal>)`. Allowed element types are copy scalars
    (`i8`..`u64`, `f32`, `f64`, `bool`, `char`) and nested const arrays; owned
    and non-scalar elements (`string`, `List`, `Box`, structs, enums, tuples,
    outcomes) are rejected with `TE017`. Enforced explicit boundary limits with
    `LE006`: `MAX_CONST_ARRAY_ELEMENTS = 4096` (total leaf scalars across
    nested dimensions, per-dimension `N`, and repeat counts),
    `MAX_CONST_ARRAY_DEPTH = 8`, and `MAX_CONST_EXPR_DEPTH = 64`. Extended
    `Folder::eval` for `ExprKind::Array`, `ExprKind::RepeatArray` (including
    `const` `u32` repeat counts), and `ExprKind::Index` (constant out-of-bounds
    -> `TE008`). Inlined `const` arrays via `ExprKind::ConstArray(Box<Expr>)`
    (wrapping `ExprKind::Array` or `ExprKind::RepeatArray` for empty/uniform
    arrays) so existing user-written array-literal place gates (`TE017`) remain
    unchanged. Kept `TE004` on `CONST_ARRAY = ...` / `CONST_ARRAY[0] = ...`,
    and rejected const-array interpolation and match patterns cleanly with
    `TE017`.
  - Analysis and lowering (`crates/memobits-analysis/src/types.rs`,
    `types/arrays.rs`, `lower.rs`, `constants.rs`, `lib.rs`): allowed
    `ExprKind::ConstArray` for read indexing (`TABLE[i]`, `MATRIX[r][c]`) and
    nested-array `loop` iteration (`loop row in MATRIX`), plus `char` elements
    in array `loop` iteration. No IR, ownership, or Wasm changes were needed;
    `ElementAddr` on `ArrayNew` (`Source::Value`) and `lower_repeat` validate
    and emit cleanly on both Wasmi and Wasmtime, including with `alloc = false`.
- Changed files: `crates/memobits-syntax/src/lib.rs`, `self_type.rs`,
  `crates/memobits-resolve/src/consts.rs`, `names.rs`,
  `crates/memobits-analysis/src/types.rs`, `types/arrays.rs`, `lower.rs`,
  `constants.rs`, `lib.rs`, `crates/memobits-cli/src/lsp.rs`,
  `crates/memobits-cli/tests/g5_const.rs`,
  `examples/guide/src/numbers.mb`, `examples/guide/README.md`, and docs
  (`docs/language/feature-inventory.md`, `known-limits.md`,
  `quick-reference.md`, `decisions.md`, `docs/roadmap.md`, and this ledger).
- Updated existing negative tests in `crates/memobits-cli/tests/g5_const.rs`:
  replaced `"array<u8, 2>"` in the invalid const-type loop with
  `"array<string, 2>"`, `"array<List<u8>, 2>"`, and `"array<Foo, 2>"`, and
  replaced `const A: u32 = [1, 2][0];` (now valid const indexing) with
  `Point { x: 1 }.x` (`LE005`).
- Tests added: 3 guide `test fn`s in `examples/guide/src/numbers.mb` (guide
  196 -> 199); +2 CLI integration tests in `crates/memobits-cli/tests/g5_const.rs`
  (`const_arrays_work_from_source_wasm_and_no_alloc`,
  `const_array_limits_and_rejections_use_exact_codes`). Workspace: 1908 -> 1910
  passed (+2 net).
- Commands / results: `cargo fmt --all -- --check` exit 0;
  `cargo test --locked --workspace --no-fail-fast` 147 suites, 1910 passed,
  0 failed (includes `examples_documented` and all existing `memobits-analysis`
  array/lowering/type gate tests);
  `mb test --project examples/guide/project.toml` 199 passed;
  `mb run --project examples/guide/project.toml`, standalone `guide.wasm`
  (`mb run` and Wasmtime `mb exec`) all print `Result: Ok(i32(42))`;
  standalone `guide-tests.wasm` (`mb build --tests`, then `mb test`) runs
  199 passed. Clippy, lightweight CLI, smoke scripts and hosted CI were not
  run.
- Deviations / risks: none. User-written array-literal indexing (`[1, 2][0]`)
  and literal nested-array iteration stay gated (`TE017`) as before via
  `ExprKind::ConstArray`.

## FW-02d — COL-08 part: `List::remove(i)` and `List::insert(i, x)` (2026-12-08)

- Package / child: FW-02 child 4, COL-08 part (`List::remove(i) -> T` and
  `List::insert(i, x)`). Dynamic-index `swap(i, j)` stays in FW-04. All four
  FW-02 children (a–d) are now implemented and verified locally.
- Status: implemented locally, verified below; not committed/pushed, no PR, no CI link.
- Baseline SHA / branch: `b645f03` (with FW-02b and FW-02c local changes on top).
- Design and scope:
  - Type checking (`crates/memobits-analysis/src/types.rs`, `types/lists.rs`):
    extended `list_mutation` dispatch to `"push" | "pop" | "clear" | "remove" | "insert"`.
    `remove(i)` expects one `u32` index and returns `*element` (`T` directly, not
    `T?`, for both scalars and non-copyable owners). `insert(i, x)` expects a
    `u32` index and an element of type `*element` (with `allow_array_value` and
    `reject_extraction`, matching `push`) and returns `()` (or `Never` if an
    argument diverges). Both require a mutable List place (`var` local, `share`
    parameter, or mutable field/element/Box place; immutable receivers fail with
    `TE017`).
  - IR & scoped heap ownership (`crates/memobits-ir/src/lib.rs`,
    `scoped_string.rs`): added `InstructionKind::ListRemove { target, index }`
    and `InstructionKind::ListInsert { target, index, value }` with dedicated
    `mutable_list_only_element` validation (rejecting raw `Box` targets), move
    and escape tracking (`consumes`, `feeds_owned_list_push`, `moved_owner`),
    and scope checks. Recognized `ListRemove` initializing a local of any
    `owns_string_storage` type as a fresh heap owner so ignored results release
    at scope exit and bound/returned/moved results transfer ownership cleanly.
  - Lowering (`crates/memobits-analysis/src/lower.rs`): preserved left-to-right
    evaluation order (`list_place` -> `index` -> `value` -> `list_target`),
    staged non-scalar `ListRemove` results into a `hidden_local` via
    `initialize_local`, and closed temporary `owned_locals` scopes on the RHS of
    `lower_short_circuit` (`&&`/`||`) before the CFG join.
  - Ownership (`crates/memobits-ownership/src/lib.rs`, `loans.rs`): tracked
    operand transfers, liveness, and `Access::Share` loan conflicts (`BE005`,
    reporting `"remove from"` / `"insert into"`).
  - Wasm (`crates/memobits-wasm/src/lib.rs`, `validation.rs`): counted operand
    uses, included `ListInsert` in `has_list_push` so inserting into an empty
    List pulls in the allocator and `list_descriptor::append`, emitted
    `ListRemove` (`index >= len` traps `IndexOutOfBounds` / `RE007`, copies
    element out, overlap-safe `memory.copy` shift left, stores `len - 1`), and
    emitted `ListInsert` (`index > len` traps `IndexOutOfBounds` before growing,
    `list_descriptor::append` trapping `HeapAllocation` on 0, overlap-safe
    `memory.copy` shift right, stores element + `clear_moved_heap_source` for
    heap-owning elements).
- Changed files: `crates/memobits-ir/src/lib.rs`, `scoped_string.rs`,
  `crates/memobits-analysis/src/types.rs`, `types/lists.rs`, `lower.rs`,
  `crates/memobits-ownership/src/lib.rs`, `loans.rs`,
  `crates/memobits-wasm/src/lib.rs`, `validation.rs`,
  `crates/memobits-cli/tests/cli_cases/lists.rs`,
  `crates/memobits-cli/tests/e1b_lists.rs`,
  `examples/guide/src/collections.mb`, `examples/guide/README.md`, and docs
  (`docs/language/feature-inventory.md`, `known-limits.md`,
  `quick-reference.md`, `decisions.md`, `docs/roadmap.md`, and this ledger).
- Tests added: 3 guide `test fn`s in `examples/guide/src/collections.mb` (guide
  199 -> 202); +3 CLI tests in `crates/memobits-cli/tests/cli_cases/lists.rs`
  (scalars & owners on source/Wasmi/Wasmtime + `wasmparser` validation, bounds
  traps on both engines, invalid receivers/arity/types/loans/moves); +1 capped-memory
  no-leak test in `crates/memobits-cli/tests/e1b_lists.rs` (4,096 iterations of
  insert + ignored/bound remove of heap strings). Workspace: 1910 -> 1914 passed
  (+4 net).
- Commands / results: `cargo fmt --all -- --check` exit 0;
  `cargo test --locked --workspace --no-fail-fast` 147 suites, 1914 passed,
  0 failed (includes `examples_documented`);
  `mb test --project examples/guide/project.toml` 202 passed;
  `mb run --project examples/guide/project.toml`, standalone `guide.wasm`
  (`mb run` and Wasmtime `mb exec`) all print `Result: Ok(i32(42))`;
  standalone `guide-tests.wasm` (`mb build --tests`, then `mb test`) runs
  202 passed. Clippy, lightweight CLI, smoke scripts and hosted CI were not
  run.
- Deviations / risks: none. Dynamic-index `swap(i, j)` remains in FW-04.

## FW-04a — Ownership slice audit (2026-12-08)

- Package / child: FW-04a read-only ownership slice audit (`LE900` and `BE005`).
- Status: completed locally; no production changes in this slice.
- Baseline SHA: `b645f03` (verified against `crates/memobits-ownership/`,
  `crates/memobits-wasm/src/layout.rs` and `validation.rs`,
  `crates/memobits-ir/src/scoped_string.rs`, and `crates/memobits-analysis/`).
- Deliverable: audit/ownership-slice.md, recording
  exact file/function/line maps, root causes, guardrails, and minimal
  reproducers for F08 (all 5 variants), F09 (`validation.rs` whole-struct
  forwarding `LE900`), F31 (`layout.rs`/`scoped_string.rs` mixed `List` + plain
  nested struct `LE900`), and F32 (`loans.rs` dynamic `swap(items[i], items[j])`
  `BE005`).
- Next package: FW-04b (requires ownership-focused review).

## Findings triage, confirmed defect fixes (F25, F26, F34), and retirement of `docs/findings/` (2026-12-08)

- Scope: triaged all remaining open findings from the retired
  `docs/findings/experimental-findings-inventory.md` and
  `docs/findings/known-limits-draft.md`, fixed the three confirmed compiler
  defects (`F25`, `F26`, `F34`), reconciled [known-limits.md](../../language/known-limits.md),
  and removed `docs/findings/`.
- Confirmed defects fixed:
  - **F25** (`crates/memobits-analysis/src/types.rs`): added `Ty::List(..)` to
    the borrowed-match aggregate binding check in `Checker::check_pattern`
    (`PatternKind::At` and `PatternKind::Binding`), fixing `TE018` on borrowed
    matches over recursive and nonrecursive `List`-payload enums. Tests:
    `crates/memobits-analysis/tests/borrow_match.rs` and
    `crates/memobits-cli/tests/h4_box.rs`.
  - **F26** (`crates/memobits-analysis/src/lower.rs`, `crates/memobits-ir/src/lib.rs`):
    included `Type::List(_) | Type::Box(_)` in `Builder::owns_storage` and
    scanned the full block in `validate_operand_escapes` for `VariantExtract`
    so consuming matches over recursive `List`-payload enums validate and
    release heap storage once on both bound and discarded paths. Test:
    capped-memory Wasmi + Wasmtime test in `crates/memobits-cli/tests/h4_box.rs`.
  - **F34** (`crates/memobits-resolve/src/lib.rs`): handled `"\0enum"` alias
    targets in `variant_exists` to match same-module `names.rs` resolution for
    cross-module anonymous enum aliases. Tests:
    `crates/memobits-resolve/tests/roots.rs` and
    `crates/memobits-cli/tests/d1_anonymous_shapes.rs`.
- Remaining triaged dispositions (preserved in [known-limits.md](../../language/known-limits.md)
  and audit/ownership-slice.md):
  - **F08, F09, F31, F32**: audited in FW-04a, queued for FW-04b.
  - **F04**: `(a * b).sum()` on primitive structs already compiles; temporary
    field/borrow/`Box`/heap-owning receivers remain gated pending OWN-01/IFACE-03.
  - **F38**: phase-gated pipeline; deferred as an architecture task for safe
    per-function error isolation.
  - **F39**: heap-owning tuple destructuring stays gated on named locals per
    `decisions.md`.
  - **F40**: single-pass literal match-arm inference defaults unconstrained
    literals to `i32`, mitigated by `LANG-13` suffixes (`0u32`).
- Retired files: removed `docs/findings/known-limits-draft.md` (superseded by
  `docs/language/known-limits.md` in FW-01e) and
  `docs/findings/experimental-findings-inventory.md` (all 86 findings reconciled
  across FW-01, FW-02a–d, FW-03..FW-06, FW-04a, and the F25/F26/F34 fixes).
- Workspace tests: 1914 -> 1919 passed (+5 net), 0 failed.

## FW-06a — CLI host `write_str` (TOOL-04) (2026-12-08)

- Package / child: FW-06a (TOOL-04, first consumer-selected item of WP-08a / S5-2c)
- Status: Verified locally, awaiting CI
- Design and scope:
  - Manifest import: `module = "memobits:console"`, `name = "write_str"`, `params = ["string"]`, `result = "unit"` (`HostValueType::String`) under `[host] profile = "cli"`.
  - Source `extern fn` binding: accepts both `extern fn write_str(text: string);` (owned) and `extern fn write_str(text: borrow string);` (borrowed), rejecting `mut`, `share`, wrong parameter/result types, and missing manifest declarations.
  - Core Wasm ABI: emits a raw Wasm import `memobits:console.write_str(ptr: i32, len: i32) -> ()` and exports linear `"memory"`, with a small guest wrapper that unpacks `(address, length)` from the String descriptor without guest allocation (works with `[build] alloc = false`, zero `memory.grow`) and releases owned heap storage after the host call when the allocator is present. Because callers invoke the wrapper index, both direct calls and function values (`fn(string)` / `fn(borrow string)`) work identically with zero leaks.
  - Runtime binding on both Wasmi and Wasmtime (`HostCapability::ConsoleWriteStr`): checks `ptr.checked_add(len)` against exported linear memory, validates UTF-8 (`std::str::from_utf8`), writes directly to stdout and flushes, and traps cleanly on missing memory, pointer overflow, out-of-bounds range, or invalid UTF-8. Wasmtime now formats host trap errors with `{error:#}` so root-cause messages propagate cleanly.
  - Component builds fail closed (`unsupported component host import`); Component WIT `write-str` stays deferred.
- Changed files:
  - `crates/memobits-project/src/lib.rs`, `crates/memobits-project/tests/discovery.rs`
  - `crates/memobits-analysis/src/lower.rs`
  - `crates/memobits-wasm/src/lib.rs`
  - `crates/memobits-runtime/src/lib.rs`, `crates/memobits-runtime/src/wasmtime_engine.rs`
  - `crates/memobits-cli/src/main.rs`, `crates/memobits-cli/tests/host_capability_cli.rs`
  - Docs & guide comments: `docs/language/builtins-and-stdlib.md`, `docs/language/feature-inventory.md`, `docs/language/known-limits.md`, `docs/language/quick-reference.md`, `docs/language/decisions.md`, `docs/roadmap.md`, `docs/compiler/runtime-inventory.md`, `docs/compiler/architecture-modernization/progress.md`, `crates/memobits-cli/README.md`, `examples/guide/src/main.mb`.
- Commands / actual results and counts:
  - `cargo fmt --all -- --check`: passed (0 diffs).
  - `cargo test --locked --workspace --no-fail-fast`: 1925 passed (+6 net), 0 failed, 0 ignored.
  - `cargo test --locked -p memobits-cli --no-default-features --no-fail-fast`: 953 passed, 0 failed.
  - `cargo run --locked -p memobits-cli -- test --project examples/guide/project.toml`: 217 passed, 0 failed.
- Equivalence evidence:
  - ASCII, multi-byte UTF-8 (Turkish/CJK/emoji), empty string, heap concat, interpolation, function values, borrowed reuse, zero-alloc `.view(...)`, and `[build] alloc = false` verified identically across source (`mb run`), Wasmi core Wasm (`mb run --project`), and Wasmtime core Wasm (`mb exec --project`); missing `--project` rejected on both engines; capped-memory (1-page heap cap) 2000-iteration heap loop proves zero leaks; raw Wasm unit tests verify OOB, overflow, invalid UTF-8, missing memory, and missing capability traps on both Wasmi and Wasmtime.
- Next package / blocker: Remaining FW-06 items (TOOL-06, TOOL-07 with owner approval).

## Entry template for each package

- Package / child:
- Status:
- Baseline SHA / branch:
- Design and scope:
- Changed files / removed duplicate paths:
- Tests added and existing tests retained:
- Commands / actual results and counts:
- Fast CI / Full CI links and exact tested SHA:
- Equivalence evidence:
- Benchmark evidence or explicit reason not applicable:
- Deviations / approved decisions / risks:
- PR / review / merge SHA / post-merge main CI:
- Next package / blocker:

## Handoff to the next implementer

1. WP-00 is merged and FW-00 has a verified baseline above. Recheck main CI
   before starting a dependent package; reopen WP-00 if the failure recurs.
2. Incorporate this baseline record before changing diagnostics or semantics.
3. Phase F in order: FW-01, FW-02, FW-03, FW-05, FW-06. FW-04a (read-only
   ownership audit) can start right after FW-00; FW-04b needs ownership-focused
   review and is not for a low-capability implementer.
4. DG-1, then Phase 1. Do not start a Phase 2+ package, or any bulk
   refactoring, before DG-1. Phases 5 and 6 stay deferred until DG-2.
Accepted items and their inventory IDs: LANG-09 to LANG-16, COL-08, OWN-08,
TOOL-04 to TOOL-07 (see the decisions document, 2026-12-07 review).

## FW-03a — LANG-11: associated functions in `extend` (2026-12-08)

- Package / child: FW-03 child 1, LANG-11 associated functions without `self`,
  called as `Type::name(...)` or `module::Type::name(...)`. FW-03 stays In
  progress (LANG-10, LANG-12 and `char::from_u32` pending).
- Status: implemented locally, verified below; not committed/pushed, no PR, no CI link.
- Baseline SHA / branch: `ab107fa` on `main`.
- Design: the parser accepts receiverless methods (`InterfaceMethod.associated`).
  `crates/memobits-syntax/src/associated.rs` runs after `Self` resolution and
  rewrites each one in an inherent `extend` into a module function named
  `Type::name`, with the type's generic parameters first, the type's `where`
  bounds, and the method's `pub`. Name resolution
  (`memobits-resolve/src/names.rs`, `lib.rs`) and the checker
  (`memobits-analysis/src/types.rs`, `associated_key`) map the two-segment path to
  that function, so generics, inference and imports reuse the function path.
  The formatter parses the surface tree (`parse_surface`) so source layout is kept.
- Limits: interfaces and `extend ... of Interface` reject receiverless methods
  (SE002); the extended type must be declared in the same module; `value.name()`
  does not find an associated function (the diagnostic says "no field", which
  is misleading and not yet improved).
- Tests added: 4 guide `test fn`s (guide 217 -> 221: 2 in `aggregates.mb`,
  2 in `generics.mb`); 4 syntax tests (`associated_functions.rs`).
- Commands / results: `cargo fmt --all` clean;
  `cargo test --locked --workspace --no-fail-fast` 1929 passed, 0 failed;
  `mb test --project examples/guide/project.toml` 221 passed. Clippy,
  standalone Wasm guide runs and hosted CI were not run.

## FW-03b — LANG-10: payload-free enums are `Copy` and `PartialEq` (2026-12-08)

- Package / child: FW-03 child 2, LANG-10. FW-03 stays In progress (LANG-12 and
  `char::from_u32` pending).
- Status: implemented locally, verified below; not committed/pushed, no PR, no CI link.
- Baseline SHA / branch: `ab107fa` plus the uncommitted FW-03a change, on `main`.
- Design: an enum is payload-free when it has variants and none carries data.
  - Checker (`memobits-analysis/src/types.rs`, `types/arrays.rs`): `==`/`!=` on
    two values of one payload-free enum with no visible `PartialEq` returns
    `Bool` and records an `enum_equalities` fact (a user implementation still
    wins); `Enum::Variant` unit-variant operands are admitted; TE022 no longer
    rejects reading such an enum out of an array element or field.
  - Lowering (`lower.rs`): `==`/`!=` read each operand's `EnumTag` through a
    borrow (a temporary is held in a hidden owner, with no scope exit because it
    owns nothing) and compare the tags; `owned()` copies a local of such an
    enum instead of moving it; an element or field read emits `Copy`.
  - IR (`memobits-ir/src/lib.rs`): `Copy` accepts a payload-free enum, or a
    reference to one. Wasm (`memobits-wasm/src/lib.rs`): that `Copy` copies the
    enum's frame cell with `emit_array_copy`.
  - Unchanged: enums with any payload (BE001 after a move, TE007 for `==`);
    `<`, `<=`, `>`, `>=` on enums.
- Tests added: 6 guide `test fn`s (guide 221 -> 227, all in `aggregates.mb`);
  1 CLI test (`payload_enums_keep_move_and_equality_rules` in `f1_followups.rs`).
- Deviations / risks: the `Copy` path was exercised through locals, arguments,
  array elements, struct fields and `List::push`; a payload-free enum inside a
  borrowed reference parameter read by value was not tested separately.

## FW-03c — LANG-12: string literal to a `borrow string` parameter (2026-12-08)

- Package / child: FW-03 child 3, LANG-12. FW-03 stays In progress
  (`char::from_u32` pending).
- Status: implemented locally, verified below; not committed/pushed, no PR, no CI link.
- Baseline SHA / branch: `ab107fa` plus the uncommitted FW-03a and FW-03b changes, on `main`.
- Design: `check_call_argument_mode` (`memobits-analysis/src/types.rs`) skips the
  TE017 access error only for a `StringLiteral` argument of a direct call whose
  parameter is `borrow string`. `lower_call_argument` (`lower/calls.rs`) treats
  such an argument as a temporary receiver, and `lower_with_temporary_owner`
  (`lower.rs`) holds the literal in a hidden `String` owner that is then lent.
  Method calls use the same path. Literals only: `"a".concat("b")`, other
  temporaries, `share string` parameters and explicit `"x".borrow()` are unchanged.
- Tests added: 4 guide `test fn`s (guide 227 -> 231, all in `text.mb`);
  1 CLI test (`only_string_literals_skip_the_borrow_conversion`).
- Deviations / risks: generic parameters whose type is still being inferred
  (`unknown_type`) were not extended to literals.

## FW-06b — Trap table paths and `mb build --strip` (2026-12-08)

- Package / child: tooling follow-up found while inspecting `neuro-arena`
  artifacts; owner chose relative paths plus a strip flag.
- Status: implemented locally; not committed/pushed, no PR, no CI link.
- Change: the `memobits.traps` `file` field is now the `src/...` relative path
  from the module name instead of the absolute path (`compiler.rs` `locate`).
  `mb build --strip` removes the section (`without_custom_section` in
  `memobits-runtime/src/traps.rs`); the trap then reports without a source
  location. Applies to `build` only (not `--tests`).
- Tests added: 1 CLI test (`artifacts_carry_relative_trap_paths_and_strip_drops_them`).
- Deviations / risks: stripped artifacts lose `RE007` locations by design;
  previously built artifacts keep absolute paths until rebuilt.

## FW-06d — stdin input: `read_line`, `read_into`, `read_line_into`, `view_str` (2026-12-08)

- Package / child: owner-requested stdin improvement outside the three FW-06
  children (the name FW-06c stays reserved for TOOL-07). Delivered in four
  commits: `read_line` (alloc layer), the `repl` / `minisql` example move,
  `read_into` / `read_line_into` (alloc-free) and `view_str`.
- Status: committed locally on `main`, verified below; not pushed, no PR, no CI link.
- Owner decision: bind it as an `extern fn read_line() -> string?;` host import
  (the risky owned-result path) rather than a compiler built-in.
- Design: manifest result type `"string?"` (`HostValueType::OptionString`). The
  module imports two core functions, `read_line_len() -> i32` (reads and keeps
  one line, returns its byte length or -1 at EOF) and
  `read_line_copy(ptr, len)` (writes the pending line into guest memory). A
  generated wrapper with the internal hidden result pointer calls
  `read_line_len`, reserves a block with the guest allocator, calls
  `read_line_copy`, and fills the `string?` cell (tag 0 = `Some`, descriptor at
  the payload offset). The host never allocates in guest memory. Line endings
  `\n` / `\r\n` are stripped; invalid UTF-8 errors. stdin's buffer is shared
  with `read_scalar`. `[build] alloc = false` is rejected at the extern check.
- Ownership: the body-less import is seeded as a heap source in
  `Program::heap_strings` (`is_console_read_line`), so a bound `Some(line)` or a
  `let` result is released at scope exit. Without the seed every line leaked.
- Verification: peak memory for 10 lines and 1,000,000 lines of 99 bytes was
  identical (about 39 MB) on both engines; `slice` was used as the control.
- Tests added: 3 CLI tests (`host_capability_cli.rs`), 1 manifest assertion
  block, 1 runtime unit test. No guide `test fn`: `read_line` needs stdin, which
  the guide's `main` (`Ok(42)`) and `mb test` do not provide.
- Alloc-free input (same branch): `read_into(share array<u8, N>) -> u32` and
  `read_line_into(share array<u8, N>) -> i32`. Manifest type `"bytes"`
  (`HostValueType::Bytes`); one raw import each, `(ptr, len) -> i32`, behind a
  wrapper that passes the array address and the declared `N`. Raw bytes, no
  UTF-8 validation; `read_line_into` errors on a line longer than the buffer
  instead of truncating. Verified: both engines, EOF values, no `memory.grow`
  with `alloc = false`, rejection of `array<u32, N>`, `borrow` and wrong result
  types. Tests added: 2 CLI tests, manifest assertions, 1 runtime unit test.
- Bridge (same branch): `array<u8, N>.view_str(start, end) -> (borrow string)?`
  reuses the `StringView` IR instruction with a byte-array reference source (IR
  validation accepts it only for `StringView`). Loans and ownership are
  unchanged because they only inspect the source operand's roots. Wasm checks
  `start <= end <= N`, then validates `[start, end)` with the existing UTF-8
  validator and builds the descriptor at `base + start` (the validator is now
  emitted for byte-array views too). Verified: both engines, no `memory.grow`
  with `alloc = false`, a write to the buffer while the view is live is BE005,
  non-`u8` arrays are rejected, a view cannot escape (`from` on an array
  parameter is rejected). Tests added: 8 guide `test fn`s (guide 241 -> 249, in
  `text.mb`) and 2 CLI tests. Limit: a view cannot be returned from a function.
- Examples: `repl` and `minisql` now read lines with the host `read_line`
  (their old `read_line` had the same end-of-input behavior) and convert each
  line to `List<u32>` scalars for their unchanged parsers. `text-io` stays on
  `read_scalar` because its README documents CR/LF preservation; `ascii-flow`
  stays because it distinguishes a terminated from an unterminated last line.
  Verified: `mb test` (repl 9, minisql 5), source and standalone Wasm runs,
  `examples_documented`.
- Deviations / risks: allocation failure traps with `unreachable`; the pending
  line is process-global, so concurrent runs in one process would interleave
  (the CLI runs one guest per process); wrapper bodies share one ordered list
  with `write_str` wrappers because function-section order must match.

## FW-03d — LANG-13 remainder: `char::from_u32` (2026-12-08)

- Package / child: FW-03 child 4. Closes FW-03 locally.
- Status: implemented locally, verified below; not committed/pushed, no PR, no CI link.
- Owner decision (2026-12-08): `char` is a primitive with no declaration, so the
  LANG-11 rewrite (which needs a type declared in the module) cannot host it;
  the owner chose a general built-in associated-function table over a special case.
- Design: `memobits_syntax::BUILTIN_ASSOCIATED_FUNCTIONS` lists
  `(type, name)` pairs (today only `("char", "from_u32")`). Name resolution
  (`names.rs`) accepts a listed path when the type name is not imported; the
  checker (`builtin_associated_call`) types the call (`u32` argument, `char?`
  result) and records a `char_from_u32` fact; lowering emits the new IR
  instruction `CharFromU32`; IR validation checks a `u32` operand and a `char?`
  scalar-option output; Wasm computes `value <= 0x10FFFF && value - 0xD800 >=u 0x800`
  and fills the Option cell. `u32 as char` stays TE007.
- Related fix: LANG-16 predicates (`is_some` etc.) on a temporary scalar option
  (`s.byte_at(0).is_some()`, `char::from_u32(v).is_none()`) failed IR validation
  at HEAD ("enum scope exit requires a String-owning enum local"); the hidden
  owner now gets a scope exit only when the type owns heap storage.
- Tests added: 6 guide `test fn`s (guide 231 -> 237, all in `text.mb`); 1 CLI
  test (`char_from_u32_checks_its_call_shape`).
- Deviations / risks: the table is general by structure but holds one entry;
  adding another built-in needs its own checker and lowering arm.

## FW-06b — TOOL-06: `mb fmt` fixed-point verification (2026-12-08)

- Status: Verified locally on branch `feat/tool06-fw05`.
- Findings: `format_source` already runs up to 8 iterations and enforces
  idempotence in `verify()`, and `match_doc`/`Brace::Use` already handle `{}`
  match-arm commas and single-line `use` lists.
- Tests added: `tool06_match_block_comma_and_single_line_use_lists_are_idempotent`
  in `crates/memobits-syntax/tests/format_cases.rs`, plus `every_example_is_formatted`
  and `format_corpus` verification.

## FW-05 — LANG-09 (`loop if`) and LANG-14 (postfix `?`) (2026-12-08)

- Status: Verified locally on branch `feat/tool06-fw05`.
- Implementation:
  - `LANG-09`: `StatementKind::LoopIf { condition, body }` parsed under `loop if`,
    checked for `bool` condition and non-diverging control flow, lowered in
    `lower_loop_if` with per-iteration condition temporary cleanup (`end_owned_locals`),
    supporting `break`, `continue`, nested loops, and early returns.
  - `LANG-14`: `ExprKind::Propagate(Box<Expr>)` parsed at postfix precedence 15,
    checked against `Option`/`Result` scrutinees and compatible enclosing function
    return types (TE029 on non-outcome operands, TE007 on incompatible return/error
    types), lowered via `Switch` / `VariantExtract` / `EnumNew` / `return_from_body`.
- Tests added:
  - Guide (`examples/guide/`): 4 new `test fn`s (`conditional_loop_if`,
    `conditional_loop_if_cleanup_and_loans` in `numbers.mb`; `postfix_propagate_option`,
    `postfix_propagate_result` in `enums_outcomes.mb`); guide count 237 -> 241.
  - CLI (`crates/memobits-cli/tests/fw05_control_flow.rs`): 4 tests covering
    source + standalone Wasm execution and negative diagnostics.
  - Syntax (`crates/memobits-syntax/tests/format_cases.rs`):
    `fw05_loop_if_and_postfix_propagate_format_idempotently`.

## FW-07 — stress-test findings batch (2026-12-08)

Status: verified locally and pushed to `main`. Source: 28 example programs
(now `examples/apps/`) and their finding notes, re-run against the current
compiler (34 of 70 reproducers already passed).

Fixed, each with a guide `test fn` (guide count 249 → 262):

| Area | Change | Where |
|---|---|---|
| LANG-11 | `Enum::name` resolves to an associated function first | `memobits-analysis` `variant_path` |
| Option match | `match` on a named `T?` (primitive `T`) borrows in place | `types.rs` `copy_only_local_enum`, `lower.rs` `lower_match` |
| List return | `return []` binds the literal to a local | `lower.rs` return statement |
| Parser | `?` after a tuple type | `memobits-syntax` `ty_postfix` tuple branch |
| Method names | user `get`/`push`/`insert`/`len` on user types | `types.rs` `user_method_receiver` |
| `try` | trailing `try ... else` is the block value; `() ! E` payload binds | `memobits-syntax` statement, `types.rs` path check |
| BE005 | fixpoint skips blocks no state has reached | `memobits-ownership` `loans.rs` `provenance` |
| Layout | plain nested struct inside a String/List-owning struct | `memobits-ir` `scoped_string.rs` `plain_struct` |
| Formatter | `try ... else { }` inside a `match` scrutinee | `memobits-syntax` `format.rs` `brace_kind` |
| LE900 | any named owned `string` (owned parameter, literal binding, call result) moves into a struct field | `memobits-wasm` `StructNew` field check |
| LE900 | a derived `Error` with `string` fields is returned and passed by value | `memobits-ir` `scoped_string.rs` `admitted` |
| TE018 | `head = f(head)` on a `var` heap-owning enum (`Box<T>?`, `string?`) | `lower.rs` `stage_replacement` |
| LE900 (F09) | whole `borrow`/`share` parameter forwarded directly or via an element/field chain | `memobits-wasm` `validation.rs` `is_lent_parameter` |
| RE001 | `clear()` on a `share List<T>` parameter with heap elements sized too few cleanup locals | `memobits-wasm` `max_string_array_depth` |
| TE018 | destructuring a heap-owning nominal struct (named local or call result, including `try ... else`) | `lower.rs` `lower_owner_destructure`, `scoped_string.rs` `tuple_destructure_extractions` |
| TE017 | user methods named `contains` / `index_of` win over the built-in on user types | `types.rs` method dispatch (`user_method_receiver`) |
| TE001 | an imported generic type takes type arguments declared in the using module (`Heap<Job>` with a private `Job`, nested `Bag<Holder<Label>>`) | `typetable.rs` `instantiate_generic_type`, `qualify_type` |

Evidence: full workspace tests 1953 passed, 0 failed; CI clippy command clean;
the plain-nested-struct change ran 2M loop iterations at constant memory
(38.5 MB) on source, Wasmi and Wasmtime.
The owned-`string` field move needs no new heap seeding: a named owned
String holds either a static literal descriptor (zero allocation, so its
release is a no-op) or heap text the existing may-heap facts already track,
so the backend check now accepts any consumed `string` local. A loop mixing
literal and heap arguments ran 100k and 1M iterations at the same peak
memory (28.3 MB) with correct results on source and standalone Wasm; full
workspace tests 1954 passed, 0 failed.

The derived-`Error` transport gate was left over from the earlier rule that
error types own no heap storage; `Err` payloads with heap `string` fields were
already released correctly. Dropping the Error-ancestry exclusion from the
owner-transport predicate (the derived-Error layout field limits still apply)
made both reproducers build; a loop returning, moving and matching heap and
literal messages ran 100k and 1M iterations at the same peak memory
(28.5–28.8 MB) on source, Wasmi and Wasmtime.

`head = f(head)` on a `var Box<T>?` failed because whole-owner replacement
staged a heap-owning enum through the array-element path, which captured the
hidden call-result local again. A single replacement value has no element
order to keep, so the call-result local is now the staged value. Rebuilding a
four-node chain and replacing it each round ran 100k and 1M rounds at the
same peak memory (28.4–28.6 MB); full workspace tests 1954 passed, 0 failed.

F09 (from FW-04a): the whole-reference argument check rooted chains only at
named owner locals, so a `borrow`/`share` parameter could not be forwarded
(`inspect(label)`, `name_len(xs[i].borrow())`). A parameter reference is the
same i32 frame address and the loan checker already tracks parameter
reborrows, so such chains are now admitted. The FW-04a guardrails hold:
aliasing arguments (`f(p, p.borrow())`, `f(xs[i].share(), xs[j].share())`)
stay BE005, storing a whole reference in a local stays LE900, and installing
heap text through a forwarded share was still TE018 at this checkpoint;
the OWN-08 follow-up below subsequently removed that gate. While testing, `clear()` on a `share List<T>` parameter
with heap elements produced invalid Wasm (pre-existing): the cleanup-local
count did not look through references. A loop forwarding, relabelling and
clearing heap elements ran 100k and 1M rounds at the same peak memory
(28.2–28.4 MB); full workspace tests 1955 passed, 0 failed.

The `try ... else` destructuring TE018 was not specific to `try`: any
heap-owning nominal struct (heap `string`, `List`, nested owner) failed to
destructure, because lowering extracted fields in pattern order and left the
source on the cleanup list. Owner structs now extract every field in
declaration order (the last one consuming the source) and drop the source
from the cleanup list, the shape IR validation already accepted for tuples
and owned `self`; the recognizer now admits heap-owning nominal structs too.
A loop destructuring `try` results and call temporaries with `List`,
`string`, nested-owner and `Box<T>?` fields ran 100k and 1M iterations at the
same peak memory (28.4 MB) on source, Wasmi and Wasmtime; use after a
destructure stays BE001. Full workspace tests 1955 passed, 0 failed.

The app workarounds for these limits were reverted: `args` (`ArgError`
carries its token string; `opt_spec` moves its parameter into the field),
`ini-config` (`parse_ini_into` clears the shared list itself), `log-analyzer`
(whole `counts[i].borrow()` comparisons), `heat-wave` (`HistoryNode` nests
`ProbeSample` beside `Box<HistoryNode>?`) and `rle-delta` (destructures the
`try ... else` frame). `.github/scripts/example-ci.py` passes for all five
and the guide on source, Wasmi and Wasmtime.

Open (not fixed):

- All listed LE900/TE018 items are fixed (`Box<T>?` beside a plain nested
  struct already built after the plain-nested-struct layout fix). FW-04b
  still owns F32 (`swap(xs[i], xs[j])`) and the F08 regression matrix.
- Design limits: `borrow fn` parameters, assignment to a captured `var` in a
  `var fn`, copying a `fn` struct field, arrays move on assignment, `extern fn`
  only in the root module (call root wrappers through `use main::name`).

## FW-04b — Dynamic-index swap and F08 regression matrix (2026-12-09)

- Status: Verified locally.
- Ownership loan check (`crates/memobits-ownership/src/loans/check.rs`):
  - Added `has_dynamic_step` and `swap_partner_operand` so `ElementAddr` (`Access::Share`) and `SwapPlaces` exempt self-overlap between the two dynamic-index `ElementAddr` operands of the same `SwapPlaces` instruction while still checking all other active loans (`BE005`).
  - Guardrails preserved: `swap(items[0], items[0])`, `swap(s, s)`, active borrows across `swap`, and ordinary multi-argument calls (`take_two(xs[i].share(), xs[j].share())`) remain rejected with `BE005`.
- Tests and guide:
  - `crates/memobits-cli/tests/r1_replace_swap.rs`: added `fw04b_dynamic_index_swap_and_f08_regression_matrix` (verified failing-first `BE005` on all 6 dynamic-index `swap` cases before the fix; 7/7 pass after, including source/Wasm parity for `List<i32>`, `List<string>`, `array<i32, 3>`, equal-index no-op, negative `BE005` guardrails, and F08 loop/forwarding/`try` matrix).
  - `examples/guide/src/ownership.mb` and `examples/guide/README.md`: added `swap_accepts_dynamic_indices_and_noop_equal_indices` and updated expected guide test count to `264`.
  - Verified locally: `cargo test -p memobits-ownership`, `cargo test -p memobits-cli --test r1_replace_swap`, `cargo run -p memobits-cli -- test --project examples/guide/project.toml` (`264 passed`), source/Wasmi/Wasmtime guide runs (`Ok(i32(42))`).

## FW-06c & DG-1 — Stdin sample-session harness and Findings Review Gate (2026-12-09)

- Status: Verified locally; Phase F closed and Phase 1 authorized.
- `FW-06c` (`TOOL-07`):
  - Added `sample_session`, `run_with_stdin`, and `sample_session_examples_match_documented_output` in `crates/memobits-cli/tests/examples_documented.rs`.
  - Documented deterministic `## Sample session` blocks in `examples/apps/repl/README.md` and `examples/apps/minisql/README.md`; verified `cargo test -p memobits-cli --test examples_documented` (4/4 passed, source + standalone Wasm).
- `DG-1` decision record:
  - Phase F (`FW-00`–`FW-07`) items are verified locally with regression tests and guide coverage (`264 passed`).
  - Remaining explicit language design limits stay out of scope (`borrow fn` params, captured `var` assignment in `var fn`, copying `fn` struct fields, array move-on-assignment, root-only `extern fn`).
  - Phase 1 (`WP-01a`–`01d`) authorized to inventory the codebase, measure baseline metrics, and rank Phase 2+ architectural packages.

## Phase 1 (WP-01a–01d) — Architecture Audit & Baseline (2026-12-09)

- Status: Verified locally.
- Deliverables under `docs/compiler/architecture-modernization/audit/`:
  - `inventory.md` (`WP-01a`): 12 workspace crates (130 `src/**/*.rs` files, 98,096 LOC), monolith hotspots, and production vs dev dependency DAG.
  - `feature-flow.md` & `duplication.md` (`WP-01b`): end-to-end feature traces and ranked removable duplication targets.
  - `baseline.md` (`WP-01c`): reproducible measurement commands and recorded baseline numbers (`264` guide tests, `3,694`-byte guide Wasm, 0 clippy warnings, clean `fmt`).
  - `target-architecture.md` (`WP-01d`): incremental migration ranking (`WP-02*` -> `WP-03*` -> `WP-04b/c/d` -> `WP-04a/e`), keeping Phase 5 and Phase 6 deferred behind `DG-2`.

## WP-02a — Canonical symbols and declaration collection (2026-12-09)

- Status: Verified locally.
- Added `crates/memobits-resolve/src/symbols.rs` defining `SymbolId`, `SymbolKind`, `Symbol`, and `SymbolTable`, re-exported from `memobits-resolve` and populated on `Resolution::symbols` in deterministic `BTreeMap` module order.
- Verified locally: `cargo test -p memobits-resolve` (13 unit + 31 integration tests passed, including `symbols::tests::collects_deterministic_package_aware_symbols`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-02b — Canonical semantic types (2026-12-09)

- Status: Verified locally.
- Extracted `Ty`, `TupleAliases`, `ReferenceOrigin`, `FunctionParameter`, `Ty::canonical_eq`, `ir_access`, `ir_parameter_access`, `ir_scalar_function`, and `ir_type` into `crates/memobits-analysis/src/types/model.rs`.
- Verified locally: `cargo test -p memobits-analysis --lib` (22/22 passed, including `types::model::tests::*`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-02c — Intrinsic registry and typed selection (2026-12-09)

- Status: Verified locally.
- Added `crates/memobits-analysis/src/types/intrinsics.rs` defining `IntrinsicId`, `IntrinsicSpec`, `INTRINSICS`, `spec`, `lookup_unqualified`, and `lookup_associated`, and unified the 5 duplicated unqualified shadowability/dispatch branches in `crates/memobits-analysis/src/types.rs`.
- Verified locally: `cargo test -p memobits-analysis --lib` (23/23 passed, including `types::intrinsics::tests::intrinsic_registry_is_consistent_and_complete`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-02d — Operator registry and common selection (2026-12-09)

- Status: Verified locally.
- Added `OperatorInterface`, `binary_overload`, `compound_assign_overload`, `unary_overload`, and `comparison_overload` to `crates/memobits-analysis/src/types/operations.rs`, and replaced the duplicated compound-assignment and binary operator interface tables in `crates/memobits-analysis/src/types.rs`.
- Verified locally: `cargo test -p memobits-analysis --lib` (24/24 passed, including `types::operations::tests::operator_registry_maps_all_supported_operators`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`. Phase 2 (`WP-02a`–`02d`) complete.

## WP-03a — Source and module graph (2026-12-09)

- Status: Verified locally.
- Extracted `SourceLoader`, `LoadedModule`, and `virtual_source` into `crates/memobits-resolve/src/loader.rs`, isolating virtual modules, binary package sources, in-memory LSP overrides, filesystem I/O, deterministic `SourceId` assignment, parsing, and `Target::Test` item filtering from `crates/memobits-resolve/src/lib.rs`.
- Verified locally: `cargo test -p memobits-resolve` (14 unit + 31 integration tests passed, including `loader::tests::override_takes_precedence_and_target_controls_test_filtering`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-03b — Name resolver (2026-12-09)

- Status: Verified locally.
- Extracted `check_extension_conformance` and its canonical type/method normalization helpers from `crates/memobits-resolve/src/lib.rs` into `crates/memobits-resolve/src/extensions.rs`.
- Verified locally: `cargo test -p memobits-resolve` (14 unit + 31 integration tests passed), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-03c — Type, generic and interface engines (2026-12-09)

- Status: Verified locally.
- Extracted the typed-facts contract (`ExprId`, `ExpressionFact`, `LocalFact`, `PathTarget`, `PathUse`, `SelectedCall`, `VariantUse`, `MatchFact`, `MatchArmFact`, `MatchPattern`, `PatternLiteral`, `TupleProjectionFact`, `TupleInitializerFact`, `FunctionFacts`, `AnonymousInfo`, `OwnedClosure`, `CaptureFact`, `FieldFact`, `VariantFact`, `TypeFact`, `TypedModule`) into `crates/memobits-analysis/src/types/facts.rs` with full `pub use` re-exports in `types.rs`, and moved `access_tests` into `crates/memobits-analysis/src/types/access_tests.rs`.
- Verified locally: `cargo test -p memobits-analysis --lib` (24/24 passed), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-03d — Lowering and semantic service boundary (2026-12-09)

- Status: Verified locally.
- Extracted the pattern/match decision-tree lowering helpers, plan structs (`MatchRow`, `MatchPlan`, `MatchOccurrence`), and `Builder` methods (`lower_match`, `decide_match`, `literal_test`, `bind_arm`, `variant_reference_operand`, `variant_reference`, `bind_in_place`, `move_out_of`, `bind_local`, `bind_extracted`) from `crates/memobits-analysis/src/lower.rs` into `crates/memobits-analysis/src/lower/patterns.rs`.
- Verified locally: `cargo test -p memobits-analysis --lib` (24/24 passed), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`. Phase 3 (`WP-03a`–`03d`) complete.

## WP-04a — IR and ownership contracts (2026-12-09)

- Status: Verified locally.
- Added `InstructionEffects` (`PURE`, `CONSERVATIVE`, `is_pure`) and exhaustive `InstructionKind::effects(&self)` in `crates/memobits-ir/src/inst.rs`, re-exported from `crates/memobits-ir/src/lib.rs`, complementing the earlier `TerminatorKind::edges`/`for_each_operand` and `borrowed_string_option_*` centralizations (`4c39903`, `65e34f8`).
- Verified locally: `cargo test -p memobits-ir -p memobits-ownership` (8 unit + 58 integration in `ir`; 2 unit + 63 integration in `ownership`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-04b — Layout and Wasm emission (2026-12-09)

- Status: Verified locally.
- Extracted `EntryAdapter`, `LibraryAdapter`, `outcome_entry`, `component_outcome_has_string_error`, and canonical/source outcome field layout helpers from `crates/memobits-wasm/src/lib.rs` into `crates/memobits-wasm/src/entry_adapter.rs`.
- Verified locally: `cargo test -p memobits-wasm --lib --test structs --test trap_record` (25 unit + 12 integration passed), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-04c & WP-04d — Shared ABI helpers and component adapter consolidation (2026-12-09)

- Status: Verified locally.
- Added `crates/memobits-cli/src/component/abi_helpers.rs` (`align_up`, `memarg`, `memarg_word`, `memarg_byte`, `primitive_layout`, `primitive_core_type`) and migrated `component.rs`, `list_adapter.rs`, `string_adapter.rs`, `record_adapter.rs`, `variant_adapter.rs`, and `outcome.rs` onto the shared helpers.
- Verified locally: `cargo test -p memobits-cli --bins` (47/47 passed, including `component::abi_helpers::tests::shared_abi_helpers_compute_alignment_layouts_and_core_types`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-04e — Runtime engine bridges and package lifecycle (2026-12-09)

- Status: Verified locally.
- Extracted Wasmi memory/package bridge helpers (`StringDescriptor`, `WasmiPackageAccess`, `copy_string_into_package`, `release_pending_*`, `checked_trap`, `classify_call`) into `crates/memobits-runtime/src/wasmi_bridge.rs` and unit tests into `crates/memobits-runtime/src/tests.rs`.
- Verified locally: `cargo test -p memobits-runtime` (25/25 passed), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`. Phase 4 (`WP-04a`–`04e`) complete.

## DG-2 & WP-09 — Final architectural review (2026-12-09)

- Status: Verified locally.
- `DG-2`: Phase 5 (`WP-05a`–`05e`) and Phase 6 (`WP-06a`–`06d`) remain explicitly deferred until an owner decision backed by measured guest perf/size or stdlib duplication evidence; Phase 7 and Phase 8 remain decision/consumer-gated.
- `WP-09`: Recorded final comparison and verification ledger in `docs/compiler/architecture-modernization/audit/final-review.md` (142 `src/**/*.rs` files, 98,979 LOC).
- Verified locally: `cargo run -p memobits-cli -- test --project examples/guide/project.toml` (`264 passed; 0 failed`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-07a-1 — Module re-exports (`pub use`) (2026-12-09)

- Status: Verified locally.
- Added `Resolution::resolve_reexport` and cycle-safe `pub use` re-export resolution in `crates/memobits-resolve/src/lib.rs`, `crates/memobits-analysis/src/types.rs`, and `crates/memobits-analysis/src/types/typetable.rs` (functions, types, and aliased re-exports; private declarations remain rejected with `ME007` and private `use` bindings remain non-exported `ME006`).
- Added guide test `ownership::pub_use_reexports_symbol` (`examples/guide/src/functions.mb`, `examples/guide/src/ownership.mb`, `examples/guide/README.md` updated to `265`).
- Verified locally: `cargo run -p memobits-cli -- test --project examples/guide/project.toml` (`265 passed; 0 failed`), `cargo test -p memobits-resolve`, `cargo test -p memobits-analysis --lib`, `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-07a-3 — Optional chaining (`?.`) (2026-12-09)

- Status: Verified locally.
- Added `?.` lexing/parsing/formatting (`ExprKind::OptionalField`) in `crates/memobits-syntax`, resolver/LSP walkers in `crates/memobits-resolve` and `crates/memobits-cli`, type-checking with `Option` flattening and non-`Option` diagnostics (`TE007`) in `crates/memobits-analysis/src/types.rs`, and lazy short-circuiting IR lowering (`lower_optional_chain`) in `crates/memobits-analysis/src/lower.rs` and `lower/calls.rs`.
- Added parser/formatter test `parses_and_formats_optional_chaining`, analysis test `optional_chaining_supports_fields_flattening_and_rejects_non_option`, and guide test `enums_outcomes::optional_chaining_fields_methods_and_short_circuit` (`examples/guide/README.md` updated to `266`).
- Verified locally: `cargo run -p memobits-cli -- test --project examples/guide/project.toml` (`266 passed; 0 failed`), `cargo run -p memobits-cli -- fmt --check --project examples/guide/project.toml`, `cargo test -p memobits-syntax --test parser`, `cargo test -p memobits-analysis --lib`, `cargo test -p memobits-analysis --test outcomes`, `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-07a-2 — Named and default parameters (2026-12-09)

- Status: Verified locally.
- Added `Parameter::default` and `ExprKind::Call::argument_names` in `crates/memobits-syntax`, resolver desugaring and validation (`crates/memobits-resolve/src/calls.rs`) with `Parameter::default` const-folding and name checking, and default-expression type checking in `crates/memobits-analysis/src/types.rs`.
- Added parser/formatter test `parses_and_formats_named_and_default_parameters`, resolver test `named_and_default_arguments_desugar_and_reject_invalid_calls`, and guide test `functions::named_and_default_parameters` (`examples/guide/README.md` updated to `267`).
- Verified locally: `cargo run -p memobits-cli -- test --project examples/guide/project.toml` (`267 passed; 0 failed`), `cargo run -p memobits-cli -- fmt --check --project examples/guide/project.toml`, `cargo test -p memobits-syntax --test parser --test g2_try`, `cargo test -p memobits-resolve`, `cargo test -p memobits-analysis --lib`, `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-07c — LSP document formatting & Phase 7 closeout (2026-12-09)

- Status: Verified locally.
- Added `textDocument/formatting` (`documentFormattingProvider: true`) in `crates/memobits-cli/src/lsp.rs` backed by `memobits_syntax::format::format_source`.
- Added integration test `lsp_document_formatting_returns_edits_and_skips_unchanged` in `crates/memobits-cli/tests/lsp.rs`.
- `WP-07b` (larger core library/stdlib expansion) remains explicitly decision-gated until consumer demand requires it.
- Verified locally: `cargo test -p memobits-cli --test lsp`, `cargo run -p memobits-cli -- fmt --check --project examples/guide/project.toml`, `cargo run -p memobits-cli -- test --project examples/guide/project.toml` (`267 passed; 0 failed`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-07b-1 — List capacity, reserve, and shrink (2026-12-09)

- Status: Verified locally.
- Added `ListCapacity`, `ListReserve`, and `ListShrink` IR instructions (`crates/memobits-ir/src/inst.rs`, `validate/inst/list.rs`, `validate/scoped_string.rs`), ownership/loan handling (`crates/memobits-ownership`), type-checking and lowering (`crates/memobits-analysis/src/types/lists.rs`, `types.rs`, `lower.rs`), and Wasm helpers (`crates/memobits-wasm/src/list_descriptor.rs`, `module_encode.rs`, `emit.rs`, `frame_layout.rs`, `validation.rs`).
- Added guide test `collections::list_capacity_reserve_and_shrink` covering `capacity()`, `reserve()`, and `shrink()` on both primitive `List<i32>` and heap-owning `List<string>` (`examples/guide/README.md` updated to `268`).
- Verified locally: `cargo run -p memobits-cli -- test --project examples/guide/project.toml` (`268 passed; 0 failed`), `cargo run -p memobits-cli -- fmt --check --project examples/guide/project.toml`, `cargo test -p memobits-ir`, `cargo test -p memobits-ownership`, `cargo test -p memobits-wasm`, `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## WP-07b-2 — Library Queue/Set/Map & WP-07b closeout (2026-12-09)

- Status: Verified locally.
- Added library `GuideQueue<T>`, `GuideSet<T>`, and `GuideMap<K, V>` in `examples/guide/src/collections.mb` with `test fn library_queue_set_and_map()` (`examples/guide/README.md` updated to `269`).
- Added negative type/ownership tests for `List::capacity`, `List::reserve`, and `List::shrink` in `crates/memobits-analysis/tests/types.rs`.
- Per `WP-07b` ownership rules, general reference returns, borrowed fields, named lifetimes, and nested partial moves remain rejected.
- Verified locally: `cargo test -p memobits-analysis --test types`, `cargo run -p memobits-cli -- fmt --check --project examples/guide/project.toml`, `cargo run -p memobits-cli -- test --project examples/guide/project.toml` (`269 passed; 0 failed`), `cargo clippy --workspace --all-targets` (0 warnings), `cargo fmt --check`.

## CI expectation correction (2026-12-11)

- The reported cross-platform CI failure came from `d1_cleanup` still rejecting
  `swap(items[i], items[j])` after FW-04b had made same-collection dynamic-index
  swaps valid. The regression now runs distinct and equal dynamic indices through
  source and Wasm (equal indices are a no-op), while retaining a check that an
  unrelated live loan still produces `BE005` without the swap-specific note.
- Verified locally: `cargo test -p memobits-cli --test d1_cleanup swap_allows_dynamic_indices_and_preserves_other_loan_diagnostics` (1 passed).
- Cross-platform CI after this correction is pending.


## F38 — Ownership diagnostics after function body type errors

- `mb check` can report type errors and ownership errors from different
  functions in one run. The diagnostic path keeps function IDs and signatures,
  replaces failed ordinary function bodies with unreachable IR, and requires
  whole-program IR validation before running ownership analysis.
- Errors outside supported bodies, including bodies with closures, retain the
  phase gate. The build path retains the ordinary lowering requirements.
- Verified with `cargo test -p memobits-cli --test check_cli` (8 passed).

## F40 — Numeric context for leading match literals

- Leading untyped numeric arms can use the next typed literal, primitive cast,
  or unshadowed numeric local as context. The checker visits and lowers arms
  in source order. Explicit result types and unconstrained defaults still apply.
- Verified with the `match_enums` integration suite (16 tests), the runnable
  guide (272 tests), and the documented guide source, Wasmi, and Wasmtime runs.


## F39 — Destructure owned tuple call and try results

- Direct tuple bindings accept owned call results and successful `try` results.
  Lowering stages temporary owners in a local and uses the existing tuple
  extraction and cleanup path.
- Verified direct and successful/early-return `try` paths, including discarded
  List and String owners over 8,192 iterations under a Wasm memory cap.

## F04a — Scalar fields of temporary call results

- Scalar fields of owned struct and tuple call results can be read directly.
  Lowering binds the temporary owner for the field read and releases it after
  the scalar is copied. Field moves, temporary loans, and Box receiver access
  remain separately gated.
- Verified `cargo test -p memobits-cli --test f04_temporary_fields --test fw07_memory_stability`
  (2 and 7 passed), including a 2,048-iteration capped-memory case and
  rejection of ownership, borrow, and write access through the temporary.
  The guide passed 274 tests, and source, Wasmi, and Wasmtime runs returned
  `Ok(i32(42))`.

## F04b — Heap-owning temporary method receivers

- Heap-owning struct call results can serve as owned, `borrow`, and `share`
  method receivers. Lowering stages their owner through argument evaluation.
  Backend validation permits an unused borrow of a named owner when a later
  argument exits before the call.
- Verified `f04_temporary_fields` (3 passed), `fw07_memory_stability` (8
  passed, including 2,048 capped-memory iterations with early argument exit),
  `cargo test -p memobits-wasm --lib` (25 passed), and the guide (275 passed).
  Guide source, Wasmi, and Wasmtime runs returned `Ok(i32(42))`.

## F04c — Temporary boxed user-method receivers

- Staged temporary `Box<T>` receivers before borrowing or sharing their
  contents for user methods. Owned receiver methods continue to consume the
  boxed value. Unused projection chains from an early argument exit are
  accepted only when rooted at a named owner and do not escape.
- Verified `f04_temporary_fields` (4 passed), `fw07_memory_stability` (9
  passed, including 2,048 iterations under a Wasm memory cap with early
  argument exit), `cargo test -p memobits-wasm --lib` (25 passed), and the
  runnable guide (276 passed). Guide source, Wasmi, and Wasmtime runs all
  returned `Ok(i32(42))`.

## F04d — Read built-in methods through temporary boxes

- Read-only String and List methods can use a temporary Box call result. The
  temporary is held for the read and cleaned up on completion or early exit.
  Borrowed views and mutable operations continue to require a stable place.
- Verified `cargo test -p memobits-analysis --tests`, `f04_temporary_fields`,
  `fw07_memory_stability`, and `h4_box` in both CLI feature configurations.
  The capped-memory test repeats normal and early-exit cases 2,048 times.
  The guide passed 277 tests and the documented source, Wasmi, and Wasmtime
  runs returned `Ok(i32(42))`.

## F04e — Borrow temporary aggregate call results

- Direct internal calls can receive an explicit `.borrow()` of an owned Box,
  struct, tuple, enum, or array call result. The owner is staged for the call
  and remains live while later arguments run. Stored borrows, indirect calls,
  mismatched types, and temporary `.share()` remain rejected.
- Verified `cargo test -p memobits-analysis --tests` and the
  `f04_temporary_fields` (8 passed) and `fw07_memory_stability` (11 passed)
  CLI targets with default and no-default features. The latter includes
  2,048 capped-memory iterations with an early exit in a later argument.
  The guide passed 278 tests and documented source, Wasmi, and Wasmtime runs
  returned `Ok(i32(42))`.

## F04f — Read projections of temporary owners

- Nested fields and List/array projections can be read from owned aggregate
  call results. Lowering stages the root owner so read-only methods, `match`,
  and List iteration keep it alive. Field moves and escaping borrowed views
  remain rejected.
- Verified `cargo test -p memobits-analysis --tests` and the
  `f04_temporary_fields` (10 passed), `fw07_memory_stability` (12 passed),
  and `d2_owned_struct_transport` (9 passed) CLI targets with default and
  no-default features. A 2,048-iteration capped-memory regression covers
  nested owner reads, concatenation, match, iteration, and early exit.
  The guide passed 279 tests, and its documented source, Wasmi and Wasmtime
  runs returned `Ok(i32(42))`.

## F04g — Index owned temporary collections

- Owned List, array, and Box collection call results can be indexed directly.
  The collection is staged before evaluating the index and is released after
  the read or an early exit. Non-copyable element moves, temporary loans, and
  writes remain gated.
- Verified `cargo test -p memobits-analysis --tests`, `cargo test -p
  memobits-cli --test cli --test f04_temporary_fields --test
  fw07_memory_stability`, and the two F04 targets with no-default features.
  The 2,048-iteration capped-memory test covers heap-owning indexed elements
  and early exit. The guide passed 280 tests; documented source, Wasmi and
  Wasmtime runs returned `Ok(i32(42))`.

## F04h — Mutating temporary Lists

- Owned temporary List call results and List fields of temporary owners can
  receive mutating List methods. Removed elements transfer to the caller;
  remaining elements and temporary owners are cleaned up at scope exit.
- Fixed the lifetime of a heap-owning `pop()` result returned directly from a
  function by staging it before the List owner's cleanup.
- Verified the analysis test suite and relevant CLI tests with both default
  and no-default features. A 2,048-iteration capped-memory test covers
  `pop`, `remove`, `try`, direct return, mutation, and early argument exit.
  The guide passed 281 tests and source, Wasmi, and Wasmtime runs returned
  `Ok(i32(42))`.


OWN-08 follow-up: heap String replacement now propagates ownership through
forwarded share parameters and aggregate element addresses to the caller. A
bounded-memory regression replaces heap text through a forwarded List element,
then clears the List; alias and loan checks remain independent gates.


F40 follow-up: a later direct call to an unshadowed function with a numeric
return type can supply context for leading numeric literals in a match.
Method calls and pattern-bound values were separate inference cases at this
checkpoint; the isolated inference follow-up below addresses them.


F40 pattern and method follow-up: leading match literals can use the declared
type of a later pattern binding, a supported `len()` call, or an unambiguous
nongeneric nominal method result. Pattern types are inspected without checking
or evaluating arms out of order; ambiguous and generic cases retain the
explicit-type workaround.


F38 closure follow-up: when a failed ordinary function contains closures,
`mb check` preserves the identities and signatures of its nested anonymous
functions with unreachable diagnostic bodies. The resulting IR must still
validate before independent ownership diagnostics run; the build path is
unchanged. Regression cases cover nested and independent closures.

F38 method follow-up: the same validated diagnostic recovery now recognizes
nongeneric inherent and interface method bodies, including nested closures.


## LANG-06 — Lazy result defaults

Named functions, methods and anonymous functions can specify a result default.
The fallback sees parameters and is evaluated only for bare returns and
valueless completion. Explicit values, errors and traps retain their normal
behavior. Regression tests exercise side effects, generics, closures, owned
results and bounded cleanup on normal and early exits.


F04 literal projections: struct and tuple literals can be staged as temporary
owners for field and nested read projections; the owner and its heap fields
are released after use. Source, Wasm and capped-memory tests cover the path.

F04 literal indexing: fixed-array literals and repetitions can be indexed
directly; temporary arrays with heap elements release every owned element.

F04 conditional projections: owned results of `if`, `match`, and block
expressions can be staged for field and index projections; bounded tests cover
branch and early-return cleanup. Reference results remain gated.

F04 owned field extraction: a direct temporary struct or tuple can transfer a
field into an owned value. Its remaining fields are extracted and cleaned up
exactly once; named owners, deeper projections and Box owners retain their
existing partial-move gates. Capped tests exercise String and List siblings.

F04 nested field moves: a temporary owner can transfer a field through a chain
of owned struct or tuple fields, consuming and cleaning siblings at each
level. References, Box dereferences and indexed extraction remain gated.

F04 temporary Box field moves: a single owned temporary Box of a
reference-free struct is consumed and unboxed before its selected field moves;
other fields and the box storage are released. Named Boxes remain protected
from implicit field moves.

F04 temporary List element moves: owned elements can move from a direct
temporary List index. Bounds are checked before narrowing an index to u32,
and the remaining List elements are cleaned on normal or early exit.

F04 projected temporary borrows: direct internal call arguments can borrow
fields and elements rooted in a temporary owner. The owner stays alive through
the call and is cleaned on normal or early exit; storing the borrow and shared
mutation remain gated.

F04 temporary shares: direct internal calls may exclusively share a temporary
owner or supported temporary projection. Cleanup occurs after the call and on
early exits; stored references, indirect calls and escaping views remain gated.

F04 temporary reference follow-up: directly lent temporary literals and
branch/block results now include exclusive shares; temporary owners are staged
through the call, and stored or escaping references remain rejected.

F04 shared String fields: String field addresses may be shared when rooted in
a compatible mutable or share owner. Heap-write provenance follows forwarded
shares; bounded tests cover temporary and named owners and conflicting loans.


F38 LSP follow-up: editor diagnostics use validated diagnostic IR to add
independent ownership errors when type errors are confined to supported
function or method bodies; original type diagnostics are not duplicated.

F38 pipeline follow-up: project build, run, test and ownership commands now
use the same validated diagnostic recovery as `mb check`. Valid programs
still use ordinary lowering; invalid diagnostic IR is never emitted.

F38 specialization follow-up: body errors in generic functions and methods
now skip every specialization of the affected source body when constructing
diagnostic IR. Its validated signatures and IDs remain available to independent
functions; malformed declarations still stop recovery.


F40 isolated inference follow-up: when syntactic context is insufficient,
later match arms are checked against numeric candidates using cloned checker,
type-table and specialization state. Only an unambiguous type is selected;
lowering facts remain in source order. Ambiguous untyped arithmetic keeps its
default and nested speculative inference is bounded.

OWN-08 String follow-up: a direct `share string` parameter can be replaced
with an owned internal call result, including when the share is forwarded.
The RHS is staged before replacement; capped-memory tests cover caller cleanup.

### Core pilot — in progress (base 65ca865)

See [goal](core-and-collections.md) and [inventory](core-and-collections.md#operation-inventory). Six integer
bit-count methods shared duplicated name lists across typing, constant
evaluation and lowering. The new Rust core package owns lookup, folding and
optional emission. IR validation remains independent. No source API changes.
Local checks passed with cargo build --offline -p memobits-cli,
cargo test --offline -p memobits-core --all-features (1), cargo test --offline
-p memobits-cli --test g6_numerics (25), and the guide (284 tests, source and
standalone run/exec returned Ok(42)). Both pilot binaries matched the recorded
baseline byte for byte (82 and 426 bytes). Full corpus and CI remain pending.
Next review checked i32 addition and expand the inventory. Platform namespaces
are proposed only.

### 2026-12-12 — Core integer migration and intrinsic contracts

Local working tree based on `65ca865`, Rust and Cargo 1.98.1. See the
[inventory](core-and-collections.md#operation-inventory) and [extension contract](../../../crates/memobits-core/README.md).
The two pilots now use the Core path. Analysis resolves 34 integer methods
once. Seventeen use inline typed IR operations, with dedicated paths for
traps, scratch locals and aggregate results. Core owns seven built-in
contracts and the Unicode scalar predicate. Rust consumers matching the
old IR variants must update their matches.

Static evaluation of bit counts now uses the receiver width. Using the
u32 result width for a u8 input previously caused a false division-by-zero
diagnostic. The guide now has 285 tests. No new source syntax or grants.

Local verification (Cargo commands used `--locked --offline`):

- `cargo check --workspace --all-targets` and
  `cargo check -p memobits-cli --no-default-features` passed.
- `cargo test -p memobits-core` passed six tests with default features
  and six with `--all-features`.
- `cargo clippy --workspace --all-targets` passed with existing single-element
  loop warnings in f04_temporary_fields and d2_owned_struct_transport.
- An intermediate `cargo test --workspace --no-fail-fast` passed 2,061
  tests but failed rustdoc compilation for analysis and resolve (E0463).
  `cargo test --workspace --doc` passed on the final sources. The entire
  intermediate run is not counted as a green final workspace run.
- `cargo test -p memobits-core --all-features -p memobits-ir -p memobits-syntax -p memobits-analysis -p memobits-wasm --no-fail-fast`
  passed 747 tests on final sources.
- `cargo test -p memobits-cli --test f1_followups --test fw03_followups`
  passed 22 tests.
- `cargo test -p memobits-cli --test g6_numerics --test trap_reports_cli --test examples_documented --no-fail-fast`
  passed 37 tests. Both pilot binaries matched their original bytes
  (426 and 82), including import sections. The guide produced 3,694 bytes
  for standalone Wasm and 4,060 bytes for the component.
- `bash .github/scripts/cli-smoke.sh debug default` passed. The guide's
  source, standalone run and exec, and component exec returned Ok(42).
  `mb test --project examples/guide/project.toml` passed 285 tests.
- Before the String migration, `cargo test -p memobits-cli --no-default-features --test g6_numerics --test trap_reports_cli --test f1_followups --test fw03_followups`
  passed 55 tests. The light CLI smoke test passed 285 guide checks and
  rejected exec as expected. The default build was restored.

### 2026-12-12 — Core String contracts and Wasm32 descriptor

Local changes on the same base. The [String inventory](core-and-collections.md#operation-inventory)
records method selection, allocation and lifetime boundaries. The shared
descriptor moved from the backend into Core with the same wire layout.
The position of the allocation header and the byte length of non-ASCII
literals now have explicit regression coverage. No source API changes.

- `cargo test --offline --locked -p memobits-cli --test cli --test f04_temporary_fields --test h4_box --test fw07_memory_stability --no-fail-fast`
  passed 462 tests including borrowed receivers, temporary cleanup, List
  access, boxed values and memory stability.
- `cargo test --locked --offline -p memobits-core --all-features -p memobits-analysis -p memobits-wasm -p memobits-ownership --no-fail-fast`
  passed 601 tests. Core alone passed seven tests without the Wasm feature.
  The CLI String subset passed 52 tests. The guide passed 285 tests.
  Both the standalone guide and its component matched their pre-String
  migration binaries byte for byte. The two integer pilots also matched.

### 2026-12-12 — Shared descriptor and List storage migration

Local changes on base `65ca865`. The [List inventory](core-and-collections.md#operation-inventory)
records the heap boundary. Core now emits List capacity, slot append,
reserve and shrink. The backend passes allocator metadata and function
indices and selects the helpers used in a module. Source imports and
allocation permissions remain unchanged.

- Six local programs using empty lists, push, reserve, shrink and combined
  operations matched the pre-migration Wasm byte for byte (554, 1,610,
  1,581, 1,533, 2,329 and 2,137 bytes). They produced 7, 10, 23, 7, 11
  and 11 respectively, including seven bytes from the UTF-8 literal.
- `cargo test --locked --offline -p memobits-cli --test e1b_lists --test alloc_layer --test fw07_memory_stability --test cli --no-fail-fast`
  passed 429 tests. The guide passed 285 tests and returned Ok(42)
  from source, standalone Wasm run/exec and component exec. Both guide
  artifacts and the two integer pilots matched the earlier binaries.
- `cargo test --offline --locked -p memobits-core --all-features -p memobits-wasm --no-fail-fast`
  passed 216 tests. Nine Core tests passed again after the descriptor
  test adjustment. Workspace Clippy reported the same two existing warnings.
  Formatting, local documentation links and diff whitespace checks passed.
  No remote CI run. Next, inventory fixed-memory storage and growth checks
  before changing the source-level List contract.

### 2026-12-12 — MEM-01 fixed-memory List slice

Local working tree based on `65ca865`. See the
[language decision](../../language/rules.md#11-memory-and-platform-layers),
[manifest reference](../../language/builtins-and-stdlib.md) and
[fixed List example](../../../examples/topics/fixed-list/README.md).
`List<T>` resolves without an import. Legacy imports and a non-generic
user type named List remain valid. Fixed builds emit no memory.grow and
set the maximum to the initial page count. Modules with allocator helpers
reserve a reusable pool of one 64 KiB page by default. This changes the
old allocator-free guarantee. The compiler sizes stack and static regions
and adds configured pool pages. It does not infer a maximum for every loop.
The build rejects conflicting explicit source policies and growable binary
dependencies. The limit applies to each module independently.

Local checks used Cargo with `--locked --offline`:

- `cargo test -p memobits-project` passed 18 tests.
- `cargo test -p memobits-resolve --test roots -p memobits-analysis --test types -p memobits-syntax --test parser` passed 123 tests.
- `cargo test -p memobits-wasm --test stack` passed all 40 tests.
- `cargo test -p memobits-cli --test examples_documented` passed all four
  checks, including example formatting, source and standalone output.
- `mb test --project examples/guide/project.toml` passed 286 tests.
  The guide returned Ok(42) from source, standalone run/exec and component
  exec. The fixed-list example returned 100 and passed both tests. The
  allocator-free core-only example returned Ok(57911) and passed six tests.

- `cargo test -p memobits-cli --test alloc_layer --test e1b_lists --test h4_box --test host_capability_cli --test fw07_memory_stability --test cli`
  passed 475 tests. The final `fixed_memory_packages` target passed six
  tests including a UTF-8 binary round trip and nested bundle rejection.
- Workspace Clippy passed with the two existing single-element loop
  warnings. Formatting and whitespace checks passed.

Remaining MEM-01 work includes fallible insertion and automatic storage
bounds. Box, heap-producing String operations and capturing owned closures
retain their existing gates. No platform changes or remote CI run.

### 2026-12-12 — List capacity constructor follow-up

Added `List::with_capacity(n)` using the existing empty-List and checked
`ListReserve` path. The constructor relies on an expected `List<T>` type,
reserves storage before returning its local owner, and reports missing type
context, wrong arity and non-`u32` capacity arguments. Updated the runnable
guide and fixed-memory example; fixed-memory builds still use their explicit
pool ceiling and do not gain `memory.grow`.

- `cargo test --offline --locked -j2 -p memobits-analysis --test types` passed
  all 30 tests, including constructor negative cases.
- `cargo test --offline --locked -j2 -p memobits-cli --test alloc_layer fixed_pool_works_in_source_standalone_tests_and_components`
  passed; source and standalone fixed-memory runs returned `i32(100)`.
- `mb test --project examples/topics/fixed-list/project.toml` passed 2 tests;
  `mb test --project examples/guide/project.toml` passed 286 tests.
- Guide source and standalone Wasm returned `Ok(i32(42))`; fixed-list source
  and standalone Wasm returned `i32(100)`. `cargo fmt --all -- --check` passed.

Associated construction currently requires contextual type inference, for
example `var xs: List<i32> = List::with_capacity(100);`. No automatic sizing
for dynamic loops is inferred; fixed pool exhaustion remains a checked guest
trap.

### 2026-12-12 — Fallible List reservation

Added `List.try_reserve(additional) -> bool` over the existing List reserve
helper. A refusal returns `false`; the owner descriptor, capacity, length and
contents are unchanged. Success returns `true`. The fixed-list example
exercises successful reservation and a one-page exhaustion while retaining a
live element; the guide checks successful reservation and retained contents.

- `cargo test --offline --locked -j2 -p memobits-analysis --test types list_capacity_reserve_and_shrink_reject_invalid_receivers_and_arguments`
  passed, including wrong receiver, argument, and arity checks.
- `cargo test --offline --locked -j2 -p memobits-cli --test alloc_layer fixed_pool_works_in_source_standalone_tests_and_components`
  passed, including fixed memory checks for application, test artifact and
  component.
- `mb test --project examples/topics/fixed-list/project.toml` passed 4 tests;
  `mb test --project examples/guide/project.toml` passed 287 tests.
- Guide and fixed-list source and standalone Wasm runs returned `Ok(i32(42))`
  and `i32(100)` respectively. Formatting and whitespace checks passed.

### 2026-12-12 — Fallible List push

Added `List.try_push(value) -> T?` as control flow over the checked
`try_reserve(1)` path and existing `push`. Success appends the value and
returns `None`; refusal returns `Some(value)` without changing the List. The
two branches consume an owner value exactly once. Fixed-memory tests fill a
one-page List to its actual capacity, reject a nested List owner, inspect the
recovered payload, and allocate again after cleanup.

- `cargo test --offline --locked -j2 -p memobits-analysis --test types list_capacity_reserve_and_shrink_reject_invalid_receivers_and_arguments`
  passed with `try_push` mutability, element-type and arity checks.
- `mb test --project examples/topics/fixed-list/project.toml` passed 6 tests;
  `mb test --project examples/guide/project.toml` passed 288 tests, including
  a heap String owner on the success path. The standalone guide test artifact
  also passed all 288 tests.
- `cargo test --offline --locked -j2 -p memobits-cli --test alloc_layer`
  passed 12 tests, including fixed-pool checks. The documented example
  integration passed all 4 tests. Guide and fixed-list source and standalone
  application runs returned `Ok(i32(42))` and `i32(100)`.
- `cargo fmt --all -- --check` and `git diff --check` passed.

### 2026-12-12 — Fixed-memory String interpolation

Runtime interpolation now uses the bounded reusable guest heap when
`[build] alloc = false`; placeholder-free literals remain static and
compile-time constants still fold. Exhaustion traps at runtime, while fixed
modules omit `memory.grow`. Formatting rules and the default growable build are
unchanged. The old TE033 diagnostic for interpolation in fixed-memory builds
was replaced with positive execution coverage; the unsupported-type diagnostic
remains.

- Added fixed-pool interpolation coverage to alloc-layer, G4 and F3 suites:
  source and standalone runs, signed alignment, f32 precision, 4,096-result
  cleanup/reuse, a one-page exhaustion trap, and checks for no `memory.grow`.
- Added four one-fact `assert` checks to the guide and updated its expected
  summary to 291 tests. Updated the platform decision, API reference, feature
  inventory, implementation/runtime inventories, Core String inventory and
  Core-only example wording.
- `cargo test --offline --locked -j2 -p memobits-cli --test g4_interpolation --test f3_floats --test alloc_layer --no-fail-fast` passed all 52 tests (22 G4, 10 F3, 20 alloc-layer), including fixed-pool formatting parity, exact f32 precision, exhaustion, temporary cleanup/reuse and no-growth checks.
- `mb test --project examples/guide/project.toml` passed 291 tests. Guide source and standalone Wasm returned `Ok(i32(42))`; the documented-example integration passed all 4 checks, including formatting and source/artifact output.
- `cargo fmt --all -- --check` and `git diff --check` passed.

### 2026-12-12 — Fixed heap sizing from known List capacities

When `[build] alloc = false` omits `fixed_heap_pages`, the CLI now estimates a
fixed pool from reachable `List::with_capacity` calls whose capacity has a
compile-time `u32` value. Lowering carries this request as non-runtime IR
metadata; the shared checked integer constant evaluator recognizes literals,
constant names and folded constant arithmetic. The Wasm estimator uses the
actual element layout and allocator size-class rounding, includes the block
header, sums all reachable requests with checked arithmetic, and chooses at
least one 64 KiB page. Summing can overestimate mutually exclusive branches.
`try_reserve`, `try_push`, dynamic capacities and ordinary later growth are not
counted. Explicit page counts remain unchanged, `alloc = true` keeps growable
behavior, and external source packages preserve automatic sizing until their
own reachable program is analyzed.

- `cargo test --offline --locked -j2 -p memobits-cli --test alloc_layer`
  passed 16 tests, including two simultaneously live large capacities,
  explicit one-page refusal, allocator rounding/header boundaries, unreachable
  requests, and exclusion of fallible reservation calls.
- `cargo test --offline --locked -j2 -p memobits-cli --test fixed_memory_packages`
  passed 6 tests, including a large external-source capacity with automatic
  fixed sizing.
- The allocator size-class unit test passed. The guide passed 288 project and
  standalone Wasm tests; the fixed-list example passed 6 tests. Guide and
  fixed-list source and standalone application runs returned `Ok(i32(42))`
  and `i32(100)`.
- `cargo test --offline --locked -j2 -p memobits-cli --test examples_documented`
  passed 4 tests. `cargo fmt --all -- --check` and `git diff --check` passed.

Automatic sizing covers only the statically known constructor requests. Use an
explicit pool limit when later pushes, dynamic reservations, loops or other
allocations need a predictable budget.

### 2026-12-12 — Core Box migration

`Box<T>` and `Box(value)` now resolve as Core without an import in both
allocation modes. Existing `use alloc::Box;` and qualified `alloc::Box<T>`
spellings remain supported, with user nominal types and functions retaining
name precedence. Box construction uses the same guest heap allocator, can trap
on exhaustion, and recursive cleanup remains iterative. When fixed memory is
enabled without an explicit page count, reachable Box requests contribute their
actual payload layout, allocator size class, and header to the pool estimate.
Dynamic later growth remains outside the estimate; an explicit page count is
never raised automatically.

- Updated the Core contract in built-in, limitation, quick-reference, decision,
  implementation, feature inventory, CLI, example and guide documentation.
- Added a no-import guide test, fixed-pool cases for legacy imports, recursive
  cleanup and two simultaneously live large boxes, plus a name-precedence test.
- Verification: H4 Box 28 tests, alloc layer 18 tests, fixed-memory packages 6
  tests and resolver roots 34 tests passed. The guide passed 289 tests and its
  source run returned `Ok(i32(42))`. Standalone Wasm returned the same result.
  All four documented-example checks passed.

### 2026-12-12 — Fixed-memory String operations

With `[build] alloc = false`, `concat`, `push_str`, `slice`, and
`to_utf8_string` now use the bounded reusable guest heap pool. They trap when
an allocation cannot fit, and fixed modules still omit `memory.grow`.
`alloc = true` behavior and the interpolation and capturing-closure
allocation gates are unchanged. Updated the allocation-effect name in the Core
String registry and revised the language decision, built-in reference,
feature inventory, runtime inventory, Core migration inventory, and runnable
examples. The Core-only sample's existing no-heap behavior is unchanged.

- `cargo test --offline --locked -j2 -p memobits-core --test registry_contract`
  passed 4 tests.
- `cargo test --offline --locked -j2 -p memobits-cli --test alloc_layer`
  passed 20 tests, including all four fixed-memory String operations, a
  one-page exhaustion trap, 500 iterations of temporary allocation/release
  and pool reuse, no `memory.grow`, and successful `mb test` execution.
- Existing String and host regressions passed: CLI 383 tests and host capability
  17 tests. Guide tests passed 290 checks; source and standalone Wasm returned
  `Ok(i32(42))`. The documented-example integration passed all 4 checks,
  including source/standalone behavior and example formatting.
- `cargo fmt --all -- --check` and `git diff --check` passed.

The automatic pool estimate includes known UTF-8 sizes for concatenation,
append, validated literal slice boundaries and bounded byte-array conversions.
Local facts stop at block boundaries. Dynamic sizes still use the fallback.
The Wasm library passed 26 tests and the CLI targets fixed_string_sizes and
fixed_memory_packages passed three and six tests respectively.

### 2026-12-12 — Fixed-memory owned closure environments

Owned closures with move captures now allocate their environment from the
configured reusable pool with `[build] alloc = false`. Empty function values
and non-escaping H2 closures keep their existing allocation-free paths;
borrowed captures remain rejected. The existing Wasm environment is a Box of
the closure's signature-specific enum. Its `ListPush` is already visible to
the fixed heap estimator as one Box payload request, including the capture
layout. A large-array capture regression proves automatic sizing counts this
environment once; an explicit one-page pool refuses the same request.

- Updated the former H5 TE033 negative test to source/standalone positive
  fixed-memory execution. Added 4,096-round cleanup/reuse and retained-closure
  exhaustion tests; both assert that fixed Wasm contains no `memory.grow`.
- Added a 70,000-byte capture estimator regression comparing automatic sizing
  with an explicit one-page refusal, plus a one-assert guide test. The guide
  count is 292. Updated the ownership decision, feature/runtime inventories,
  implementation notes, CLI guide and function guide.
- `cargo test --offline --locked -j2 -p memobits-cli --test h1_function_values --test h2_closures --test h5b_function_ownership --test h5_owned_closures --test alloc_layer --no-fail-fast` passed: H1 18, H2 28, H5b 11, H5 17 and alloc-layer 21 tests (95 total).
- The subsequent local workspace run passed 2,096 tests, including the
  documented examples. All 292 guide tests passed, source and standalone
  returned `Ok(i32(42))`, and formatting and whitespace checks passed.

### 2026-12-13 — Fixed pool sizing for known String lengths

On the working tree based on 1a22a2a, copying a 70,000-byte literal with
`text.slice(0, text.len())` failed with RE007 under `alloc = false`.
The estimator now forwards known byte lengths to integer operands. Slice
bounds still require known UTF-8 boundaries. Dynamic lengths retain the
existing fallback.

- The regression runs both source and standalone Wasm, returns 70000 and
  checks equal memory limits and absence of `memory.grow`.
- `cargo test --locked -j2 -p memobits-cli --test fixed_string_sizes --test f04_temporary_fields --test d2_owned_struct_transport --test fixed_memory_packages` passed 42 tests.
- `mb test --project examples/guide/project.toml` passed 293 tests. Guide
  source, standalone Wasm (3,694 bytes) and component (4,060 bytes) returned
  `Ok(i32(42))`. The standalone size is unchanged from the previous check.
  Guide formatting, Rust formatting and whitespace checks passed.
- `cargo clippy --locked --workspace --all-targets -j2 -- -D warnings` passed.

### 2026-12-13 — Full String copies and allocation refusal

Base: bc41266, local continuation of 1a22a2a. A 70,001-byte concatenation
followed by a full slice reproduced RE007. The estimator now counts both
live allocations for a full slice of a known-length concat or append.
Partial slices still require evidence of UTF-8 boundaries. No new imports
or runtime calls are required.

- A growable Wasm test runs the same nested List under one- and four-page
  host limits. Four calls per limit check refusal, ownership and reuse.
- The guide's List-backed collections expose fallible reservation and
  insertion. A one-page test exercises all three in sequence on source and
  standalone Wasm. Its initial queue request exceeded the reused block;
  the corrected fixture requests 2,730 slots and passes.
- Local verification covered 2,100 workspace tests across runs. The run
  started before the fixture correction passed 2,099 and failed only that
  fixture. The corrected tree passed 2,098 with two long tests filtered out
  (`every_example_project_documents_and_matches_its_output` and
  `formatting_scrambled_examples_preserves_behavior`). Both passed in the
  overlapping run and neither uses the changed Rust test fixture.
- Targeted suites: alloc_layer 22, fixed_string_sizes 5, stack 41. Guide:
  297 tests, source, standalone (3,694 bytes, unchanged) and component
  (4,060 bytes, unchanged) returned Ok(i32(42)). Fixed-list: 6 tests,
  source and standalone returned 100. Formatting, documentation links,
  no-default-features workspace check and strict all-target Clippy passed.
- Remote CI was not run. Public collection contracts remain undecided.
  Next: review growth failures at package boundaries and document the
  key equality and ownership requirements before promoting library examples.

### 2026-12-13 — Package transfer limits and owned map values

Base ccc31c2. The same 70,000-byte echo previously produced the same
allocation message whether the caller or callee ran out of memory.
Both engines now identify the failed reservation and payload size on
a zero return. Tests also cover a 131,064-byte payload leaving no space
for its descriptor, and a successful two-page round trip. No change to
the package ABI, growth policy or guest imports.

The guide now limits the copying map lookup to i32 values. The former
generic method caused TE022 for string values even when unused. The
one-page regression checks ownership on refusal and repeated replacement.
See the [Core inventory](core-and-collections.md#operation-inventory) for deferred L21 decisions.

- Local tests: runtime library with Wasmtime 32, CLI package filter 18,
  alloc_layer 22, fixed_memory_packages 7 (also 7 without default features).
- Guide: 298 tests passed. Source, standalone run/exec and component exec
  returned Ok(i32(42)); standalone 3,694 bytes and component 4,060 bytes,
  both unchanged. Guide and Rust formatting, whitespace and strict workspace
  Clippy passed. Full workspace tests and remote CI were not rerun.
- Next: propagate the transfer direction for nested package values and
  test allocation refusal during partial aggregate copies.

### 2026-12-13 — Nested package transfer failures

Working tree following 7baea40. Both engines now distinguish argument
copies into the callee from result copies back to the caller. A two-element
List test reproduced a stale destination descriptor after allocation of
the second string failed. List copies now publish the descriptor only after
all children succeed. The regression checks reverse release order, unchanged
source bytes and an untouched destination descriptor. This guarantee applies
to the List descriptor, not to arbitrary inline record or array writes.

- Local suites passed: package ABI 21, fixed memory packages 8 with and
  without default features, CLI package filter 18, runtime with Wasmtime
  32 and guide 298. Strict workspace Clippy, rustfmt and whitespace passed.
- The nested list test covers both directions of a refused 70,000-byte
  copy and a successful transfer via source, Wasmi and Wasmtime. No language
  or binary layout changes. Full workspace tests and remote CI were not run.
- Next: check partial writes to inline record and array destinations.

### 2026-12-13 — Restore inline destinations after failed package copies

Working tree following 1c4d946. A refused second string allocation left the
first descriptor in a fixed array pointing at a released block. The bridge
now validates both outer ranges, saves the destination once for inline
arrays, records and enums, and restores those bytes before unwinding the
new allocations. Host scratch space is proportional to the inline size,
including padding. Nested heap payloads are not snapshotted. A cleanup
failure preserves the original error and reports the first rollback error
while still attempting remaining releases.

- Covered allocation refusal and invalid UTF-8 at all three nesting levels,
  unchanged source and destination bytes, and continued cleanup after a
  failed release. No guest layout or language change.
- Local checks passed: package ABI 23, fixed-memory packages 8, CLI package
  filter 18, runtime with Wasmtime 32, guide 298, strict all-target workspace
  Clippy, rustfmt and whitespace. Full workspace tests and remote CI were
  not run.
- Next: measure the host-buffer cost for large primitive arrays and check
  whether a single bulk copy can preserve the same failure guarantees.

### 2026-12-13 — Bounded primitive array transfers

Working tree following 6f883f0. A 1 MiB array of 262,144 u32 values in
the mock adapter previously made 262,145 reads and 262,144 writes, including
a full destination snapshot. With direct memory access it uses 128 chunks
(256 slice accesses) and 8 KiB of stack scratch. These are operation counts,
not a timing benchmark. Wasmi and Wasmtime opt into the direct path.
Adapters without direct access retain the rollback path.

Both ranges are checked before writing. Overlapping copies select traversal
direction from the addresses. Only top-level arrays of primitive elements
use this path. Owned elements and inline aggregates retain the prior policy.
No changes to guest layouts, imports, or language syntax.

- Local checks passed: 26 package ABI tests, 18 CLI package tests, 9 fixed
  package tests, 32 runtime tests and 298 guide tests. Strict workspace Clippy,
  formatting and whitespace passed. Full workspace tests and remote CI were
  not run.
- Next: measure primitive List transfer costs separately. Preserve allocator
  refusal, ownership and cleanup behavior before reusing the bulk path.

### 2026-12-13 — Bounded primitive List transfers

Working tree following the array optimization. A mock 1 MiB List<u32>
copy previously performed 262,147 reads and 262,145 writes. The new path
used three metadata reads, one descriptor write and 256 direct slice
accesses for 128 chunks. These are adapter operation counts, not timings.
Only live bytes cross the boundary. The destination still needs one heap
block. Cleanup skips the element walk for primitive Lists.

- The buffered adapter test fails its second write, verifies reverse cleanup
  and an unchanged source and destination descriptor, then retries successfully.
  A separate refusal test checks that no block is published or released.
  Eight fixed-pool round trips exercised both engines with 4,097 u32 values.
- Local checks passed: package ABI 29, fixed packages 10, CLI package filter
  18, runtime with Wasmtime 32, guide 298, strict workspace Clippy, formatting
  and whitespace. Full workspace tests and remote CI were not run.
- Next: measure peak temporary memory for owned UTF-8 transfers, preserving
  character validation across chunk boundaries and rollback on failure.

### 2026-12-13 — Bounded UTF-8 transfer and imported result cleanup

Working tree following 8667057. A 1 MiB string previously required a
1 MiB temporary payload read. Direct adapters now validate in place.
Buffered validation and payload copying each use 8 KiB chunks. The mock
measures the largest individual I/O request, not process peak memory.
Tests cover each split of two-, three- and four-byte scalars, invalid and
truncated input, and release after a second-chunk write failure.

A one-page, 12-round echo exhausted the caller's pool because binary imports
lack a body from which to infer heap returns. Seed owned package results in
the IR ownership analysis while preserving borrowed result provenance.
Repeated string and array-of-literals returns now pass in both engines.

- Local checks passed: package ABI 33, IR 67, runtime 32, CLI package filter
  18, fixed package tests 12 with and without default features. Strict
  workspace Clippy, formatting and whitespace passed. Guide 298, source,
  standalone run/exec (3,694 bytes) and component exec (4,060 bytes) passed.
  Binary package example returned 42 in source and both artifact engines.
- Full workspace tests and remote CI were not run. Next: exercise repeated
  owned record and enum returns and verify cleanup on early exits.

### 2026-12-13 — Record and enum package result lifetimes

Extended fixed-memory package coverage on the working tree after 8667057.
The caller and callee each have one 64 KiB heap page. Both new tests use
8,194-byte owned UTF-8 payloads over 12 rounds, so leaking one payload per
round would exhaust the pool. They cover discarded results, forwarding,
early returns, continue and break. The record test keeps an outer value
live across inner calls. The enum test includes empty variants and returns
both before consuming the enum and after extracting its payload.

- Source, bundled Wasmi and Wasmtime passed. The 14 fixed-memory package
  tests also passed without default features. The CLI package filter passed
  18 tests. Strict workspace Clippy, rustfmt and whitespace checks passed.
- No new runtime defect reproduced. Only tests and this ledger changed in
  this step. Full workspace tests and remote CI were not run.
- Next: exercise early exits during later argument evaluation while an
  earlier imported result is still staged for the call.

### 2026-12-13 — Imported temporaries during later argument exits

Added six fixed-memory regression tests. Imported strings, records, enums,
arrays and Lists are passed by ownership or temporary borrow. Each case
repeats normal calls and exits via return, continue and break during second
argument evaluation. A third-argument case keeps two distinct string results
live together and checks their identities on the normal path. Each module
has one 64 KiB page. Twelve lost payloads would exceed that budget.

- All 20 fixed package tests passed with default features (source, Wasmi,
  Wasmtime) and without default features (source and Wasmi). The CLI
  package filter passed 18 tests. Strict workspace Clippy, formatting and
  whitespace checks passed. Full workspace tests and remote CI were not run.
- No new runtime bug reproduced. This step changes tests and this ledger.
  Next: check propagation of a failed outcome from a later argument with
  multiple imported temporaries still live.

### 2026-12-13 — Result propagation during third argument evaluation

Reused the one-page mixed import fixture to exercise an owned string and
a temporary borrow while the third argument evaluates `checked(ok)?`.
Twelve iterations alternate propagation of error code 17 with successful
calls that verify both string identities and the result 16391. No leak
was observed under this workload. No compiler or runtime changes were needed.

- All 21 fixed package tests passed with and without default features.
  The CLI package filter passed 18 tests. Formatting and strict workspace
  Clippy passed. Full workspace tests and remote CI were not run.
- Next: propagate an error carrying an owned string and verify that cleanup
  preserves the payload for the caller.

### 2026-12-13 — Preserve owned error messages through postfix propagation

Postfix propagation failed IR validation (TE018) when the error owned a
string. Bind the extracted error to a scoped owner before rebuilding Err,
then restore the success path's scope. The one-page test checks the full
8195-byte imported message after further allocations over twelve iterations.

- Passed 22 fixed package tests with and without default features, 18 CLI
  package tests, 23 analysis unit tests and 299 guide tests. Source, core
  Wasm (run and exec) and component execution all returned Ok(i32(42)).
  Strict workspace Clippy and formatting passed. Full workspace tests and
  remote CI were not run.
- Next: exercise a string-bearing error across multiple propagation frames.

### 2026-12-13 — Owned errors across three propagation frames

Added a one-page package test with a staged owned argument, a temporary
borrow and an outer local. Each of twelve iterations keeps the error live
through a second successful call before checking code 37 and all 8195 bytes
of the imported message. No compiler or runtime change was needed.

- All 23 fixed package tests passed with and without default features.
  The CLI package filter passed 18 tests. Strict workspace Clippy and
  formatting passed. Full workspace tests and remote CI were not run.
- Next: exercise cleanup when a caller discards a propagated owned error.

### 2026-12-13 — Discarded propagated errors in fixed memory

A one-page test discards 48 imported error messages across standalone try,
failed assignment, fallback and wildcard match. It also checks that failed
assignment preserves the target, success updates it and a separate live
string retains its prefix and length. No compiler or runtime changes were needed.

- All 24 fixed package tests passed with and without default features.
  The CLI package filter passed 18 tests. Strict workspace Clippy and
  formatting passed. Full workspace tests and remote CI were not run.
- Next: check cleanup when a handler replaces the error with a new owned message.

### 2026-12-13 — Replace an owned error in a handler

A one-page test creates the replacement before reading the original error,
then verifies the new code and complete 8195-byte message after another
allocation. Twelve failures alternate with successful calls. Leaking the
original message each time would exceed one page. No runtime change was needed.

- All 25 fixed package tests passed with and without default features.
  The CLI package filter passed 18 tests. Strict workspace Clippy and
  formatting passed. Full workspace tests and remote CI were not run.
- Next: check cleanup when building the replacement itself returns an error.

### 2026-12-13 — Propagate a failure during error replacement

The handler holds the original error and a pending replacement string when
the code lookup fails. A one-page test keeps the resulting error alive across
a successful replacement and verifies both codes and the full secondary
message. Twelve iterations would exhaust the page if either abandoned
string leaked on every failure. No compiler or runtime changes were needed.

- All 26 fixed package tests passed with and without default features.
  The CLI package filter passed 18 tests. Strict workspace Clippy and
  formatting passed. Full workspace tests and remote CI were not run.
- Next: review remaining package acceptance criteria against the execution plan.

### 2026-12-13 — MEM-01 acceptance review and collection capacity

Reviewed bundle tip f5a2f01 on main 1a22a2a with rustc 1.98.1. The remote
Full CI success covers main only. The fixed-list example guards 100 pushes.
The allocation tests cover pool exhaustion, nested cleanup, reuse and
component memory shape. Package tests cover source conflicts, binary echo,
bundled and external modules. The Wasm stack suite checks denied host growth.

Added with_capacity to the three List-backed guide collections. The one-page
test now requests storage for 2048 owned map entries, 2730 queue elements
and 8192 set elements in sequence, checking refusal and reuse. The guide
checks initial length, capacity and insertion. Corrected stale fixed-memory
claims in the CLI documentation and formatted the prior error message test.

- Default features: cargo test --locked -p memobits-cli with --test alloc_layer
  (22 passed) and --test fixed_memory_packages (26 passed). The command
  cargo test --locked -p memobits-wasm --test stack passed 41 tests.
- mb test --project examples/guide/project.toml passed 300 tests (was 299).
  The documented source, standalone run and exec, and component exec returned
  Ok(i32(42)). Compared with f5a2f01 using the same compiler, the guide core
  module (3694 bytes) and component (4060 bytes) are byte-identical, including
  imports. Workspace check, strict Clippy and formatting passed.
- cargo test --locked -p memobits-cli --test examples_documented initially
  failed formatting in enums_outcomes.mb. After formatting, all four checks
  passed across the guide and 72 topic, application and game projects.
- MEM-01 remains open. Queue, Set and Map are guide examples, not shared
  Core APIs. Next: inventory reusable collection exports and supported
  import paths before moving the examples into a library. Preserve accepted
  legacy List and Box imports. Full workspace tests, light profile, smoke
  scripts and remote CI for the bundle remain unverified in this review.

### 2026-12-13 — MEM-01 reusable collection source package

Starting at bundle tip 13bd0ee, moved the guide implementations into
[libraries/collections](../../../libraries/collections/README.md).
Queue<T>, IntSet and IntMap<V> use Core List storage. Import the package
for methods and select public types through its manifest. IntSet and IntMap
retain u32 keys. Generic key equality and hashing remain open. No compiler
built-ins, prelude entries or legacy import changes were introduced.

A separate one-page consumer selects Queue only, runs from source and
standalone Wasm without memory.grow, and checks TE025 on private storage.
The exhaustion test includes the library module directly to fill private
storage efficiently. The guide exercises all three types through the public
dependency. Binary library validation and external source linking reject
the generic exports with PE006. Use bundled source linking.

- Default features, rustc 1.98.1: cargo test --locked -p memobits-cli with
  --test alloc_layer passed 23 tests and --test fixed_memory_packages passed
  26. Strict workspace Clippy and cargo fmt passed.
- mb test --project examples/guide/project.toml and the standalone test
  artifact each passed 300 tests. The collections:: filter passed 41.
  The README example returned 42. A temporary copy passed mb lock and
  mb run --locked. Source, standalone run and exec, and component exec
  returned Ok(i32(42)). Compared to the previous guide, only trap source
  line numbers changed. Core Wasm remains 3694 bytes and the component
  remains 4060 bytes with identical imports.
- The same 23 and 26 tests passed with --no-default-features. Default
  examples_documented passed all four checks across 73 projects.
  Full workspace tests and remote CI for this bundle were not run.
- Next: check fixed-memory refusal and recovery through the public source
  dependency, without accessing private storage in the consumer.

### 2026-12-13 — Fixed-pool recovery through public collection methods

A separate application imports Queue, IntSet and IntMap from the bundled
source package. Six live Lists reserve 63 KiB of a one-page pool. All three
full collections refuse growth without changing length. The application
recovers both owned strings, frees one slot per collection and retries.
After the Lists leave scope all three capacities increase. The test checks
FIFO order, set membership and map key removal without private field access.
Source, standalone Wasmi and Wasmtime returned 42 without memory.grow.

- From da73570, cargo test --locked -p memobits-cli --test alloc_layer
  --test fixed_memory_packages passed 24 and 26 tests respectively, both
  with defaults and with --no-default-features. Workspace formatting and
  strict Clippy passed. No compiler, library or guide changes. Full workspace
  tests, the examples corpus and remote CI were not rerun.
- Next: verify the public collection consumer under host-denied growth
  with allocation enabled, comparing the same artifact at two host limits.

### 2026-12-13 — Host growth limits for the collection source package

Built one growable consumer and ran it four times per Wasmtime instance.
At a one-page host limit all three collections refused insertion, retained
length and capacity, and returned rejected queue and map strings. At two
pages all three grew. The test checks queue order, set membership and map
removal. An initial 8 KiB stack left room for the queue alone to grow.
The final 10 KiB stack makes all three operations require additional memory.

- From f7747e3, cargo test --locked -p memobits-cli --test alloc_layer
  --test fixed_memory_packages passed 25 and 26 tests with defaults and
  with --no-default-features. The host limit test uses the Wasmtime dev
  dependency in both builds. Strict workspace Clippy and formatting passed.
  No compiler or library changes. Full workspace tests, example corpus and
  remote CI were not rerun.
- Next: verify equivalent guest behavior under Wasmi host limits.

### 2026-12-13 — Wasmi and Wasmtime collection growth parity

The CLI test now loads the same growable artifact in both engines. Four
calls per instance verified refusal at 64 KiB and successful growth at
128 KiB for Queue, IntSet and IntMap. Wasmi is a direct CLI dev dependency
using the version already locked for the runtime. No guest code changed.

- From a573f18, cargo test --locked -p memobits-cli --test alloc_layer
  --test fixed_memory_packages passed 25 and 26 tests with defaults and
  with --no-default-features. Both engines ran in each configuration.
  Workspace formatting and strict Clippy passed. Full workspace tests,
  the examples corpus and remote CI were not rerun.
- Next: run the remaining MEM-01 workspace and smoke verification gates
  before deciding whether to close the package.

### 2026-12-13 — MEM-01 local verification review

The first workspace run at 8aaf8ed passed 2134 tests and exposed two
guide integration failures. The analysis test now loads the package graph
and models package identity per module. The formatter test preserves the
relative path to the collections package in its temporary project tree.
The feature inventory records the supported source dependency boundary.

Verified locally with rustc 1.98.1 on the corrected tree using two Cargo jobs.

- cargo fmt --all -- --check, cargo check --locked --workspace and
  cargo clippy --locked --workspace --all-targets -- -D warnings passed.
- cargo test --locked --workspace --no-fail-fast passed 2136 tests with
  zero ignored, including both corrected tests and the example corpus.
- cargo test --locked -p memobits-cli --no-default-features --no-fail-fast
  passed 1105 tests with zero ignored.
- cargo build --locked -p memobits-cli and bash .github/scripts/cli-smoke.sh
  debug default passed. The build with --no-default-features and the debug
  light smoke script passed. Both ran 300 guide tests. Restored default CLI.

Local verification is green. MEM-01 stays open against the original Core
migration criterion. List and Box are Core types with supported legacy
imports. Queue, IntSet and IntMap require an explicit source dependency.
Next: reconcile that scope and migration diagnostics with the accepted
compatibility rules before closing MEM-01. Remote CI for the bundle has
not run. The successful main run covers only 1a22a2a.

### 2026-12-13 — MEM-01 embedded collection source

The upstream baseline b74cffc passed Full CI run 49079403542. Its resolver
reported NE003 and ME003 for a standalone Queue<i32> consumer. The compiler
now embeds the existing collections source as a private virtual module.
Name checking selects Queue, IntSet and IntMap on demand. Explicit imports,
local declarations and user modules at core/collections.mb remain available.
The public source package is still usable. Keep one import strategy for a
type crossing module boundaries because explicit and embedded modules have
distinct identities. General key equality and hashing are still deferred.

- cargo test --locked -p memobits-resolve passed 48 tests. CLI alloc_layer
  passed 29. Standalone probes returned 42 for a new bare Queue, an IntSet
  enum payload, a local Queue type, a user core/collections module and a
  plain application. The last three produced byte-identical Wasm to baseline.
- The guide gained one test (301 passed). Source, standalone Wasm run and
  exec, and component exec returned Ok(i32(42)). Core and component artifacts
  remained byte-identical at 3694 and 4060 bytes. The examples_documented
  suite passed all four checks during development.

### 2026-12-13 — MEM-01 collection migration diagnostics

Following 9e9fe58, invalid alloc collection paths retain ME006 with help for
bare Queue, IntSet and IntMap. Qualified Set and Map type references get
integer-specific suggestions only for u32 keys. Valid List and Box imports
are unchanged. A TE002 mismatch between an embedded collection and a type
with the same displayed name now identifies both modules. Mixed Queue
consumers failed as expected in both directions. Using one source in both
modules returned 42 with either import strategy.

- cargo test --locked -p memobits-cli with --test alloc_layer (30),
  --test fixed_memory_packages (26) and --test fw03_followups (8) passed
  with defaults and --no-default-features. Default --test cli passed 383.
  Resolver tests passed 48 and analysis library tests passed 23.
- Workspace check, strict Clippy, formatting and the default CLI smoke
  script passed. The guide passed 301 tests. Core and component Wasm
  remained byte-identical to b74cffc and component exec returned Ok(i32(42)).
- The full workspace suite and remote CI have not run on these commits.
  Next: validate the complete change set and review the remaining generic
  key design before extending the integer-key APIs. No generic Map or Set
  contract is implied by this change.

### 2026-12-14 — MEM-01 exact text keys

- Added source methods for `Map<string, i32>` and `Set<string>`. Searches
  borrow the key and compare complete UTF-8 byte sequences. These methods
  do not establish general equality, hashing or iteration contracts.
- Tested separate equal strings, Unicode distinctions, replacement, duplicate
  insertion and removal. A separate local check covered empty keys and
  prefix keys with both implicit and explicit imports.
- The guide passed 303 tests, the documented example suite passed and
  CLI smoke returned Ok(i32(42)). The guide module and component stayed at
  3,694 and 4,060 bytes with two and three byte differences respectively.
  Rebuilding the previous guide and source dependency with the new
  compiler reproduced both previous artifacts byte for byte.
- Follow up on TE018 when chaining `assert(map.try_put(key, n).is_none())`
  in the fixed-pool fixture. Binding the optional result to a local before
  testing it avoids the scope validation error. The compiler issue remains open.
- The one-page regression verified that rejected keys can be retried after
  pressure drops, with previous entries intact. Workspace check, formatting,
  Clippy and targeted resolver, analysis and CLI tests passed. The complete
  workspace suite and remote CI were not run for this slice.

### 2026-12-14 — MEM-01 temporary outcome cleanup

- Resolved the TE018 follow-up above. Initializing a hidden owner already
  registers its cleanup. Reading the variant tag registered the owner again,
  which generated a second scope exit. The lowering now relies on the
  initializer alone. IR validation is unchanged.
- Compared chained and named results with literal, concatenated and
  interpolated keys, both inside and outside loops. Four of twelve cases
  previously failed and all twelve now return 42.
- Ran the original refusal and retry case, 8,192 owned `Some` checks and
  4,096 pairs of `is_ok` and `is_err` checks on owned success values.
  Each one-page project returned 42 from source and standalone Wasm.
- Added explicit source import coverage and repeated replacement and
  duplicate insertion checks to the fixed-pool collection tests.
- Verification passed for analysis, IR and ownership, 450 targeted CLI
  tests, 303 guide tests, workspace check, Clippy and formatting.
  The remaining workspace tests and remote CI were not run.

### 2026-12-14 — MEM-01 signed integer keys

- Added `Map<i32, i32>` and `Set<i32>` with signed equality. Storage queries,
  reservation and shrinking are shared with the text versions. Search still
  scans the list. No hash function or user-defined key contract is required.
- Constructors named `new` on both concrete extensions conflicted during
  name resolution. A generic constructor required type annotations for
  existing text callers. The signed forms therefore use `new_i32` and
  `with_capacity_i32`. Existing unannotated text calls remain covered.
- Local probes combined text keys with both signed limits and zero using
  embedded collections and explicit source imports. Under one-page memory
  pressure a new insertion failed, replacement and duplicate detection still
  worked, and the new key could be inserted after releasing the pressure.
  Source and standalone Wasm returned 42 for each probe.
- Passed 305 guide tests, 822 targeted Rust tests, CLI smoke, workspace
  check, formatting and Clippy. The complete workspace suite and remote
  CI were not run for this slice.

### 2026-12-14 — MEM-01 record identity in source packages

- Source export validation accepts public top-level interfaces. A consumer
  can implement the imported `KeyIdentity` on its own type and use
  `KeySet<T>`. No implicit names or binary package support were added.
- The caller supplies the entire identity as a stable `u32`. Equality
  compares those numbers only. Arbitrary pairwise equality, hashing and
  custom map keys remain open.
- Independent source and Wasm probes used IDs zero and 4294967295, 4,096
  duplicate records with owned text, and one-page refusal followed by
  reinsertion of the returned record. The documented example returned 42.
  A private interface was rejected with PE003 and a missing implementation
  with TE007.
- Passed 306 guide tests, 840 targeted Rust tests, CLI smoke, workspace
  check, formatting and Clippy. The full workspace suite and remote CI
  were not run for this slice.

### 2026-12-14 — MEM-01 record keys with mapped values

- Explicit source consumers can import `KeyMap<K, V>` with `KeyIdentity`.
  Equal IDs retain the first key and replace the value. A borrowed query
  supports membership, removal and `take`. Reading the pair through
  `take` removes it. Non-removing value lookup remains open.
- `try_put` returns both incoming owners on refusal. `try_insert_entry`
  accepts the entire optional pair, preserving it on another refusal or a
  conflicting insertion. This avoids splitting tuples with nested owned
  records, which is still restricted by TE017.
- Independent one-page tests covered 4,096 replacements, refusal and retry,
  conflict protection, and the original key paired with the latest value.
  Both projects and the documented example returned 42 from source and
  standalone Wasm.
- Passed 307 guide tests, 841 targeted Rust tests, workspace check,
  formatting and Clippy. Guide component execution returned Ok(i32(42)).
  The full workspace suite and remote CI were not run for this slice.

### 2026-12-14 — Development handoff and status reconciliation

- [Handoff](core-and-collections.md#next-steps) at 1d23fe3 records the eight implementation commits
  through d8c8df4, bundle recovery, the first KeyMap read task, follow-up
  criteria and decision gates. The roadmap, Core plan, inventory and known
  limits now point to the same state. No language or runtime changes.
- Imported the incremental bundle into a local base clone and built the CLI
  from a detached review worktree using the existing Cargo build cache.
  The KeyMap guide test and fixed-pool ownership regression passed. All
  307 guide tests passed. Source, standalone Wasm (3,700 bytes, run and
  exec) and component (4,066 bytes, exec) returned Ok(i32(42)).
- The full workspace, light build and remote CI remain unverified for this
  handoff. Start with a non-removing KeyMap read as described in the handoff.

### 2026-12-15 — ICE audit: user-reachable panics

- Triaged the `unwrap`, `expect` and `panic!` sites in code that reads user
  input: project manifests, lexer, parser and formatter, resolver,
  analysis front half, CLI arguments and files, and LSP message handling.
  About 60 sites were read and kept as invariants. They follow length or
  boundary checks, canonical paths, validated artifacts or checker facts.
  Lowering `expect`s that depend on the checker are covered by the new
  robustness test rather than rewritten.
- Fixed the following confirmed internal compiler errors. Each has a
  regression test:
  - `mb analyze FILE` with a generic function panicked with
    `Option::unwrap()` on `None` in the standalone checker. It now reports
    TE015 "generic functions require module resolution; check them in a
    project".
  - Deep nesting, from about 200 to 300 levels in unoptimized builds,
    overflowed the stack in the parser and later recursive passes and
    aborted the process. Examples are parentheses, blocks, prefix
    operators, long operator, call or `else if` chains, types and
    patterns. The parser now limits nesting to `MAX_NESTING` (256) and
    reports one SE002 "syntax nesting is too deep". The CLI runs commands
    and LSP requests on a 256 MiB thread stack, so input just below the
    limit passes check, run, fmt and ownership in debug builds.
  - An LSP `Content-Length` of `usize::MAX` panicked the reader thread
    with capacity overflow and left the server hanging. Messages over
    64 MiB are now a read error, and `mb lsp` exits with it.
  - A panic in an LSP request handler left the request unanswered and
    blocked exit. Handlers now run under `catch_unwind` and answer with
    JSON-RPC error -32603. A panic in semantic diagnostics keeps the
    syntax diagnostics and logs to stderr.
- `crates/memobits-analysis/tests/robustness.rs` runs deterministic
  truncations and byte or token edits of every `examples/**/*.mb` file
  through parse, format, constant folding, control flow, types, lowering
  and ownership. It also mutates four example projects through package
  loading, resolution, type checking and diagnostic lowering, runs
  malformed `project.toml` files, and checks near-limit nesting through
  every stage. It takes about 20 s.
  - An exploration run with `MB_ROBUSTNESS_SCALE=6` covered all sources.
    A run with `MB_ROBUSTNESS_SCALE=2` covered all 63 example projects.
    Neither found further panics. Mutated mini-games modules take 10 to
    20 s each in debug builds, which is slow but not a hang.
- Workspace tests (2,174 passed, 0 failed), Clippy and fmt check passed.
  Known limits document the nesting limit and the standalone generic
  rule.

### 2026-12-15 — F38 recovery from declaration errors

- Diagnostic recovery now attributes each type error to the innermost
  declaration that contains it (function, method, extension header, type,
  interface, constant or import) instead of accepting only body errors.
  A body error skips that body. A declaration error marks the declaration
  as failed and, by name, every declaration whose signature mentions it,
  transitively; every body that mentions a failed name is skipped.
  Method names match only after `.` or `::`, and binding positions are not
  references. The approximation can skip independent code but does not
  lower code that refers to a failed declaration.
- Functions with failed declarations, including those without a
  representable IR signature, keep their IDs as unreachable placeholders
  without parameters. A body that still fails to lower or validate is
  skipped too (bounded retry) and its errors are not reported. Ownership
  analysis only runs on a program that validated; no artifact is emitted
  and diagnostic codes are unchanged. The work lives in
  `crates/memobits-analysis/src/lower/recovery.rs`.
- Soundness of the name approximation: a value of a failed type can reach
  a body only through a declaration whose signature names that type, and
  that declaration is then failed as well. Calls name their callee, except
  implicit interface dispatch (operators, iteration, interpolation); such a
  call to a failed function reaches its placeholder, which has no
  parameters, so IR validation rejects the caller and the retry skips it.
  Signatures of body-only failures are valid, so they do not propagate.
- The lowering retry stops when no further function can be skipped and
  is bounded at four whole-program lowerings. Validation reports every
  failing function at once, so one retry usually suffices. When the bound
  runs out, no ownership diagnostics are added, as before this change.
- Follow-up: replace the lexical scan with resolver `SymbolId` references
  so that dependents are exact and same-named independent code is no
  longer skipped.
- Name-resolution and syntax errors still stop before type checking, and
  diagnostics without a source location keep the phase gate.
- New CLI tests cover a bad signature, a bad field type, a bad extension
  header and a bad method signature beside an independent ownership error for
  check, build, run, test and ownership-project, plus a two-module project in
  which dependents of the broken declaration report nothing further. A new
  LSP test publishes exactly the declaration error and the independent
  ownership error.
- Verified locally: `cargo test --locked -j2 --workspace` (2,156 passed),
  Clippy with all targets, `cargo fmt --all -- --check`, and the guide
  (307 passed). Remote CI was not run.

### 2026-12-15 — F39 temporary tuple destructuring

- Heap-owning tuple destructuring now accepts owned `if`, `match`, block,
  tuple-literal and `?` results in addition to named locals, calls and
  `try`. Lowering already stages a non-local heap tuple in one hidden
  cleanup-tracked local before extraction; only the checker gate changed.
  Field and index projections stay rejected (TE022 for a named owner,
  TE017 for a temporary projection); moving a named tuple inside a branch
  still makes later use BE001.
- Regression tests: `memobits-analysis/tests/destructure.rs` (lowering,
  TE017/TE022, BE001) and a memory-capped source/Wasm loop in
  `fw07_memory_stability.rs` covering wildcards, nested patterns and an
  early `return` from a branch. Guide test
  `tuples::destructure_temporary_branch_block_and_literal_tuples`.
- Separate pre-existing gap recorded in known limits: a block tail that
  moves a block-local heap owner (`{ let x := pair(); x }`) fails IR
  validation (TE018) for any binding.

### 2026-12-15 — F04 index and Box chain field moves

- The temporary owner chain for field moves (`temporary_owner_chain` in
  `types/arrays.rs`) now continues through `Box` levels at any depth and
  through one index of a temporary List, directly or as a List field moved
  out of a temporary owner. Each Box level is unboxed through the existing
  `take_box_value` path and each List level uses the existing checked
  `ListRemove` path, so no new IR or cleanup registration was added.
  Every level is reference-free and consumed whole; siblings, remaining
  elements and Box storage are released once.
- Still gated: named owners and named Boxes (TE022), fixed-array elements
  of a temporary array (TE022; the IR has no array element extraction),
  stored temporary borrows (TE017), writes to temporary places (TE006).
  Moving a named Box into a branch result consumes it (BE001 on later use).
- Regression tests: `f04_temporary_fields.rs`
  (`move_fields_through_temporary_list_indices_and_box_chains`, source,
  Wasm, RE007 bounds trap, negative codes) and a memory-capped loop with
  an early exit inside the index in `fw07_memory_stability.rs`. Guide test
  `aggregates::move_fields_through_temporary_indices_and_boxes`.

### 2026-12-15 — BE005 overlapping-loan audit

- Ran a matrix of about sixty source programs over struct, tuple, Box,
  enum, fixed-array and List projections, call arguments, live loans,
  loops, compound assignment, `swap` and closures. No defect was found:
  every accepted disjoint shape (distinct fields at any depth, below Box
  and below dynamic List indices; distinct constant indices; sibling reads
  in one call) already passes, and every remaining BE005 matches an
  intentional rule from the decisions log or the FW-04a guardrails (same
  place or prefix, uncertain dynamic indices outside `swap`, enum variants
  sharing storage, List mutation while an element or iteration loan is
  live, whole-owner loans, whole-variable closure captures). No ownership
  code changed.
- Classification recorded in known limits; the matrix is pinned by
  `be005_audit_matrix_for_list_box_and_closure_projections` in
  `memobits-analysis/tests/disjoint_loans.rs`. Corrected the stale R1
  `swap` note in implementation details (dynamic indices are F32-supported).
- Unrelated gaps observed while building the matrix, not BE005: a fixed
  array of Lists inside a struct (`type G { rows: array<List<u32>, 2> }`)
  and a tail `[]` List literal as a function result fail IR validation
  (TE018); a block tail moving a block-local heap owner also fails (TE018).

### 2026-12-15 — MEM-01 scoped KeyMap read and read-only primitive projection loans

- Scope: handoff step 1. `KeyMap.read<R>(borrow self, key: borrow K,
  reader: borrow fn(borrow V) -> R) -> R?` lends the stored value to the
  reader for the duration of the call. A hit returns `Some(result)`; a miss
  returns `None` without calling the reader. Length, capacity and the stored
  key are unchanged. No escaping reference, mutable lookup, raw pointer,
  silent String copy or remove-and-reinsert was added.
- Probes in a scratch consumer: a constrained copying lookup is not
  expressible because standalone `extend` has no generic parameters
  (`extend KeyMap<K, i32> where K: ...` is SE002) and there is no `Copy`
  bound. The callback compiled for String values but rejected `V = i32`,
  because `.borrow()` of a primitive field or element was TE017. Lending the
  whole `(K, V)` pair through a function value hit LE900.
- Compiler change: read-only `.borrow()` of a primitive field or element of
  a named owner (`p.x`, `m[i][j]`, `items[i].1`) is now admitted by the
  checker. Lowering, IR validation and Wasm already handled the loan; the
  ownership pass treats it as a loan on the owner, so a write to the place,
  a move of the owner and List push/clear while it is live are BE005, and a
  disjoint sibling write is allowed. `.share()` of a primitive projection
  stays TE017. No validation was relaxed.
- Safety of the read: returning the borrowed value from the reader is
  TE017, a reader closure that mutates its captures (including the map) is
  TE017 because the parameter is `borrow fn`, and String `.copy()` is TE017.
- Tests: guide `collections::key_map_reads_values_without_removing_them`,
  `collections::key_map_reads_copyable_values` and
  `ownership::borrow_primitive_fields_and_elements` (310 guide tests);
  `alloc_layer::key_map_reads_lend_values_without_removal_under_a_fixed_pool`
  (4,096 reads in one fixed page, no memory growth, source and standalone
  Wasm, plus the four rejected forms); `nesting_cli` runs and BE005 cases;
  updated analysis gate tests in `array_results.rs` and `struct_mutation.rs`.
- Guide source, standalone Wasm (run and exec, 3,700 bytes) and component
  (4,066 bytes) returned Ok(i32(42)). The test artifact passed all 310 tests.
- Compatibility: programs that were rejected with TE017 for a primitive
  `.borrow()` now compile; no accepted program changes meaning. The TE017
  message now names mutable primitive references.
- Next: TE017 nested owned tuple destructuring (handoff step 3), then scoped
  mutable access.

### 2026-12-15 — TE017 record and String tuple destructuring and transfer

- Scope: handoff step 3. Minimized with `type Note { id: u32, note: string }`
  and `(Note, string)`: `let (key, value) := pair;` and an owned call
  parameter of that type both reported TE017 ("nested String-owning
  aggregates other than tuples"). The IR transport rule and the Wasm
  validator already admit a tuple that owns a String directly, and lowering
  already stages, extracts and releases such tuples like `(string, string)`.
  Only the checker gate was stricter.
- Change: the checker now admits a nominal record field accepted by the
  shared `memobits_ir` transport rule when the tuple itself owns String,
  List or Box storage directly, through a nested tuple, or through an
  owning enum or array. Destructuring and owned call arguments share the
  gate. Lowering, ownership and Wasm validation are unchanged; no owner is
  registered twice (the analysis test asserts zero end markers for the
  consumed tuple and one each for the record and the String).
- Still TE017: tuples whose only heap owners are records, such as
  `(Note, i32)` or `((Note, i32), string)`. Their by-value transport is
  LE900 at the Wasm boundary, so admitting them needs an IR transport rule
  change, not a checker change. `KeyMap<K, i32>` entries with String-owning
  keys therefore still need `entry.0`/`entry.1`. Using a destructured local
  tuple again is TE018 (IR validation), the same as for `(string, string)`.
- Tests: `destructure.rs` (local, call, discards, nested tuple, cleanup
  markers, `(Named, u32)` gate); `tuple_owned_temporaries.rs` runs 4,096
  iterations of destructuring, discards, owned-call transfer and early
  returns in one fixed page from source and standalone Wasm; guide
  `tuples::destructure_record_and_string_tuples` and the KeyMap guide now
  destructure a taken `(KeyedNote, string)` pair (311 guide tests).
  Whole-pair retry through `try_insert_entry` is unchanged.
- Compatibility: only previously rejected programs change. The message for
  the remaining gate is unchanged.
- Next: scoped exclusive mutable access (handoff step 2), or an IR transport
  rule for record-only tuples if demand appears.

### 2026-12-15 — Verification of both slices; scoped mutable access left open

- At 26943db: `cargo test --locked -j2 --workspace` passed 2,157 tests
  (0 failed, 0 ignored). Clippy (`--workspace --all-targets`) and
  `cargo fmt --check` were clean. `mb fmt --check` passed for the collections
  library and the guide. The guide passed 311/311 tests. Guide source,
  standalone Wasm (3,700 bytes, run and exec) and component (4,066 bytes)
  runs all returned Ok(i32(42)). The light build and remote CI were not run.
- Handoff step 2 (scoped mutable access) is still open. A scratch
  `update<R>(share self, key: borrow K, writer: borrow fn(share V) -> R) -> R?`
  worked for String values. Appending and replacing through the writer both
  worked. A writer capturing the map gave BE005, and returning the reference
  gave TE017. `V = i32` fails because `.share()` of a primitive field or
  element is still TE017. Shipping `update` needs a decision on mutable
  primitive projection references, plus tests for early returns and later
  reuse. That is more than a small change, so it was not done here.

### 2026-12-15 — WP-04b/04c/04d follow-up: backend and adapter refactor

Branch `wp/backend-refactor` from `853fec8`. This refactor preserves
behavior and does not change the language.

- Split `crates/memobits-wasm/src/emit.rs` (4,676 lines) into `emit/`
  without changing any function body. The new modules are `function`
  (241 lines), `instructions` (2,621), `control` (267), `arithmetic`
  (497), `operands` (239), `memory` (85), `strings` (228), `cleanup`
  (513) and `mod.rs`. Only `pub(super)` changed to `pub(crate)`.
  `instructions.rs` still holds the single `compile_instruction` match.
  Splitting that function needs a separate change.
- Component adapters now share `component/adapter_emit.rs` and
  `component/list_shape.rs`.
  - `adapter_emit.rs` holds `reserve`, the header-based `cabi_realloc`
    body, primitive loads and stores, import indices and header size.
  - `list_shape.rs` holds List depth, leaf, supported elements and the
    `(depth, width, strings)` shape.
  - Removed three realloc bodies, three `reserve` copies, two load/store
    pairs, two `list_shape` copies and the repeated List traversal
    helpers (304 lines added, 520 removed). The record adapter keeps its
    alignment-aware realloc and depth-limited recursion check.
- The Wasm backend has no intrinsic or operator string dispatch because
  the IR carries typed instruction kinds and `BinaryOp`. Host console
  imports now map once to a typed `ConsoleImport` in
  `crates/memobits-wasm/src/host_imports.rs`. `entry_adapter.rs` compares
  Option variants against `EntryOutcome::Option.variants()`.
- String-keyed method and operator dispatch remains in the analysis
  crate and was not changed here:
  - `types.rs` 4424, 4490, 6025-6034, 9078-9147
  - `lower.rs` 469, 1717/1722, 2077-2169, 2445-2457, 5013-5281, and
    operators at 2972-3456, 4832-4900, 5648-5707
  - `lower/calls.rs` 142-143, 415
  - `types/lists.rs` 176-251
- Byte identity: every `examples/**/project.toml` (63 projects) was
  built as core, `--tests`, `--lib` and `--component` by the base `mb`
  and by the branch after each step. Of 252 attempts, 159 produce Wasm
  and 93 are combinations the CLI rejects. All sha256 hashes and failure
  messages match after steps 1, 2 and 3, except the guide `--tests`
  artifact. That artifact varies between runs of the base compiler
  itself (see the known issue below). With `getrandom` preloaded to
  return fixed bytes, base and branch both produce
  `79c499384c43f9b289f270c47536306bc1adefbc0409a902d543fc93e6388a7c`.
  With the sorted-iteration patch below applied temporarily to both
  binaries, both produce `3cb0c9ec…2cbe07a`.
- Verification on the final code tree (the step 3 commit; later commits
  change only documentation):
  - `cargo test --locked -j2 --workspace`: 163 test binaries, 2154
    passed, 0 failed, 0 ignored.
  - `cargo clippy --workspace --all-targets`: no warnings.
    `cargo fmt --all -- --check`: clean.
  - Guide test: 307 passed, 0 failed. Source, standalone Wasm
    (3,700 bytes) and component exec (4,066 bytes) returned
    Ok(i32(42)).
  - The light (`--no-default-features`) build, the smoke script and
    remote CI were not run.

Known issue (to be fixed separately): Wasm output for the guide
`--tests` artifact is not deterministic. `module_encode.rs` gives
indirect-call signatures their type indices while iterating
`calls: HashMap<u32, Signature>` (about line 252). Sorting that
iteration alone does not remove the variation. In one function two
locals still swap (`local.set 6`/`7`) between runs, so a second
hash-order dependency exists upstream of emission. Three builds of the
same binary gave three different hashes, with the same size and about
24 bytes differing.

### 2026-12-15 — Typed analysis dispatch and compile_instruction split

Branch `wp/analysis-typed-dispatch` from `cf3cf1e`. Behavior-preserving
refactor with no language changes.

- **Part B (`compile_instruction` split)**: Split
  `crates/memobits-wasm/src/emit/instructions.rs` (2,621 lines) into
  `crates/memobits-wasm/src/emit/instructions/` (`mod.rs`, `lifetime.rs`,
  `scalar.rs`, `strings.rs`, `lists.rs`, `places.rs`, `calls.rs`)
  grouped by instruction family, without changing any emitted bytes.
- **Part A (typed analysis dispatch)**:
  - Added `BuiltinMethod` in `crates/memobits-analysis/src/types/facts.rs`
    and `builtin_method: Option<BuiltinMethod>` on `ExpressionFact`.
    `crates/memobits-analysis/src/types.rs` now records the selected
    built-in method (`to_u32`, `borrow`/`share`, `copy`, `validate_utf8`,
    `to_utf8_string`, `view_str`, `contains`/`index_of`,
    `is_some`/`is_none`/`is_ok`/`is_err`, `List` methods including
    `List::len`, and `String::push_str`) once during type checking.
  - Updated `crates/memobits-analysis/src/types/lists.rs` (`list_mutation`)
    to dispatch on `BuiltinMethod` rather than re-matching method name
    strings.
  - Updated `crates/memobits-analysis/src/lower.rs` and
    `crates/memobits-analysis/src/lower/calls.rs` to consume
    `builtin_method` and `string_method` (including `StrOp::Concat` in
    `is_concat_call` and `BuiltinMethod::Reference` in argument
    forwarding), removing the string-keyed method dispatch in
    `ExprKind::Call`, `lower_outcome_predicate`, `lower_collection_read`,
    `lower_expression_statement`, `is_direct_string_call`,
    `lower_with_temporary_owner`, and `StatementKind::Assign`.
  - Reused `unary_overload` and `comparison_overload` from
    `crates/memobits-analysis/src/types/operations.rs` in `types.rs` for
    `Neg` and `PartialOrd`, added `negated_operators: Vec<ExprId>` on
    `FunctionFacts` for overloaded `!=`, and replaced the duplicated
    10-string compound-assignment lists in `lower.rs` with
    `operator != "="` plus `selected_assignments`.
- **Remaining string sites and why**:
  - `types.rs` `integer_method` (`name: &str` parameter) and
    `match_pattern_binding_type` (`binding == name`): diagnostic formatting
    and pattern-variable identifier equality, not method/operator dispatch.
  - `lower.rs` `operator == "="` / `operator != "="` and
    `lower/operations.rs` `binary_op`/`unary_op`, plus `operator == "-"`
    (negative integer minimum literal) and `"&&"`/`"||"` short-circuit
    branching: syntax-level operator distinctions on `memobits-syntax`
    AST nodes for primitive arithmetic/control flow (kept direct without
    dynamic dispatch).
  - `types.rs` `field_read` (`expr_impl` built-in method resolution):
    initial name lookup on `ExprKind::Field` where built-in shadowing
    and precedence are decided once.
- **Byte identity**: All 63 `examples/**/project.toml` projects were
  built as core, `--tests`, `--lib`, and `--component` with
  `target/mb-base` and `target/debug/mb` after each of the 3 code steps.
  Excluding the known nondeterministic `examples/guide/project.toml`
  `--tests` artifact, all 251 attempts (158 Wasm produced, 93 rejected)
  matched in sha256 hash and failure output after every step.
- **Verification**:
  - `cargo test --locked -j2 --workspace`: 164 test binaries, 2215 passed,
    0 failed, 0 ignored.
  - `cargo clippy --workspace --all-targets`: no warnings.
  - `cargo fmt --all -- --check`: clean.
  - `target/debug/mb test --project examples/guide/project.toml`:
    313 passed, 0 failed.
  - Guide run as source, standalone Wasm (build + run + exec, 3,700 bytes),
    and component exec (4,066 bytes) all returned `Ok(i32(42))`.
  - Not run: light (`--no-default-features`) build, smoke script, and
    remote CI.
