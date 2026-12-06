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
| 00 | Planned — first | — |
| FW-00 | Planned | 00 |
| FW-01 | Planned | FW-00 |
| FW-02 | Planned | FW-01 |
| FW-03 | Planned | FW-02 |
| FW-04a | Planned (read-only audit) | FW-00 |
| FW-04b | Planned (high risk) | FW-04a |
| FW-05 | Planned | FW-03 |
| FW-06 | Planned (TOOL-07 needs owner approval) | FW-05 |
| DG-1 | Gate | FW-00 to FW-06 |
| 01a | Planned | 00, DG-1 (ownership slice done as FW-04a) |
| 01b | Planned | 01a |
| 01c | Planned | 01a, 00 |
| 01d | Planned | 01a–01c |
| 02a | Planned, only if 01d justifies | 01d |
| 02b | Planned, only if 01d justifies | 02a |
| 02c | Planned, only if 01d justifies | 02a–02b |
| 02d | Planned, only if 01d justifies | 02b–02c |
| 03a | Planned | 02a, 01d |
| 03b | Planned | 03a, 02a–02c |
| 03c | Planned | 02b–02d, 03b |
| 03d | Planned | 03c |
| 04a | Planned | 03d |
| 04b | Planned | 04a |
| 04c | Planned | 04a–04b |
| 04d | Planned | 04c |
| 04e | Planned | 04c–04d |
| DG-2 | Gate (owner decision) | 01c, 01d |
| 05a–05e | Deferred behind DG-2 | DG-2, 04a–04e |
| 06a–06d | Deferred behind DG-2 | DG-2, 02c, 03b |
| 07a | Planned / decision gated | DG-1 |
| 07b | Planned / decision gated | FW-03, FW-04b |
| 07c | Planned / decision gated | DG-1 |
| 08a | Planned / consumer gated (first item is FW-06) | DG-1 |
| 08b | Planned / consumer gated | 08a, 04c–04e |
| 09 | Planned | mandatory WPs complete, deferrals documented |

## WP-00a — Package test fixture isolation (2026-12-07)

- Status: In progress; candidate awaiting CI and affected-platform repeats.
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
- Pending: run the affected integration target repeatedly on macOS with
  default parallelism and once with one test thread; validate candidate
  Full CI and post-merge main; if failures recur, investigate package
  resolution rather than attributing all failures to directory collision.
  No candidate test execution or equivalence run is claimed here. FW-00
  remains pending, including exact regression-corpus counts and the
  final baseline SHA. No compiler production or language changes.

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

1. WP-00: recheck current main and CI, reproduce the macOS package-dependency
   failures, fix the actual cause and validate the full matrix.
2. FW-00: record the regression corpus baseline (workspace tests, guide, the
   `examples_documented` test over topics, apps and games).
3. Phase F in order: FW-01, FW-02, FW-03, FW-05, FW-06. FW-04a (read-only
   ownership audit) can start right after FW-00; FW-04b needs ownership-focused
   review and is not for a low-capability implementer.
4. DG-1, then Phase 1. Do not start a Phase 2+ package, or any bulk
   refactoring, before DG-1. Phases 5 and 6 stay deferred until DG-2.
Accepted items and their inventory IDs: LANG-09 to LANG-16, COL-08, OWN-08,
TOOL-04 to TOOL-07 (see the decisions document, 2026-12-07 review).
