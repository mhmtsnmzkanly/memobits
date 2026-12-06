# Modernization progress ledger

Planning date: 2026-12-06. Baseline source:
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
| 01a | Planned | 00 |
| 01b | Planned | 01a |
| 01c | Planned | 01a, 00 |
| 01d | Planned | 01a–01c |
| 02a | Planned | 01d |
| 02b | Planned | 02a |
| 02c | Planned | 02a–02b |
| 02d | Planned | 02b–02c |
| 03a | Planned | 02a, 01d |
| 03b | Planned | 03a, 02a–02c |
| 03c | Planned | 02b–02d, 03b |
| 03d | Planned | 03c |
| 04a | Planned | 03d |
| 04b | Planned | 04a |
| 04c | Planned | 04a–04b |
| 04d | Planned | 04c |
| 04e | Planned | 04c–04d |
| 05a | Planned | 04a–04e, 01c |
| 05b | Planned | 05a |
| 05c | Planned | 05b |
| 05d | Planned / research | 05b–05c |
| 05e | Planned / research | 05d, 04e |
| 06a | Planned | 02c, 03b, 05c |
| 06b | Planned | 06a, 04b |
| 06c | Planned | 06b, 04e |
| 06d | Planned | 06a–06c |
| 07a | Planned / decision gated | 06d, 05a |
| 07b | Planned / decision gated | 07a |
| 07c | Planned / decision gated | 03d, 06d |
| 08a | Planned / consumer gated | 06d, 04e |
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

## Handoff to the next agent

Start with WP-00; recheck current main and CI, reproduce the macOS
package-dependency failures, fix their actual cause and validate the full
matrix. After green main, start WP-01a. Do not begin bulk refactoring or
add new features before the baseline/audit decision gate.
