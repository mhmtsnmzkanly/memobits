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
