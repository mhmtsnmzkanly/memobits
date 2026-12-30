# Release readiness

Use the [compatibility contract](../compatibility.md) and
[beta gates](beta.md) to evaluate a candidate. Local evidence applies
only to the revisions and workloads listed below.

## Review findings and boundaries

- [Language checks](language-checks.md) reproduce a false write conflict
  during record updates. The async and map cases add bounded-memory coverage
  of existing contracts. General recursion and new ownership syntax remain
  outside this change.
- [Host checks](../../.github/CI.md#host-examples-and-local-libraries)
  cover the moved source libraries and applications. Previously, selecting
  the compiler jobs did not run these host workflows. Full CI checks the
  local consumers on Linux. Release CI adds browser and service exercises.
- [Editor checks](editor-checks.md) compare CLI diagnostics with the editor
  at startup and after local dependency changes. Editors must send events
  to trigger a refresh for external file changes.
- The original installation check accepted a development compiler reporting
  a null revision with a runtime reporting `97c63bca`. The
  [candidate check](../../benchmarks/development/verify/README.md#candidate-pair-identity)
  rejects that pair before running guests. Matching version metadata is
  only one part of the [upgrade procedure](../compatibility.md#upgrade-procedure).
- The [human trial kit](alpha.md#running-a-human-trial) isolates the assignment
  and guide from participant results. An automated build of the kit provides
  no evidence about how a person learns the tools.

## Release decision

Remain at local developer alpha. Record two independent human attempts,
their repeat results and unresolved obstacles. Repeat any blocked steps
after repairs. Require owner decisions on targets, redistribution rights,
support lifetime, reporting and the proposed stable operations in the
[beta checklist](beta.md). Record installation, upgrade and recovery
evidence for each selected target before proposing a public candidate.
The [ABI and Web candidates](abi-web-candidates.md) remain under evaluation.

## Local evidence at bb75e875

The local run used Linux x86-64, Cargo's development and test profiles
without debug symbols, and the default engine set. These counts overlap.
The candidate installation had a source revision embedded in both tools.
The checkout contained an untracked local design directory.

| Check | Observed result |
| --- | --- |
| Workspace | 3,156 passed. Both ignored fixed-memory workloads passed separately. |
| Focused regressions | 37 editor and 12 record update tests passed. An independent review replayed 31 ownership cases and two editor sessions after the fixes. |
| Installed guide | 441 tests passed from the extracted trial materials. The source, Core on Wasmi and Wasmtime, and Component checks returned 42. |
| Compatibility | 30 candidate checks passed with 14 upgrade and 14 rollback checks. The earlier local tools reported revision `97c63bca`. The older guide contained 440 tests. |
| Shared artifact | Wasmi, Wasmtime and Chromium 161.0.8219.4 page and Worker agreed on six Inventory cases using SHA-256 `20b789b0d2a3a50aa95dd0af94afcb2f7e7c58d282681e2cb1bf48a183a60f28`. |
| Local packages | 40 tests across two libraries, four games, the importer and stock model passed. Three staged service checks passed. |

The Linux [browser suite](../../.github/CI.md#host-examples-and-local-libraries)
passed with the extracted SDK, local services and software graphics. All
four games reopened saved state and rejected 14 malformed saves in total.
The browser exercised three interactive game sites. Colony's interactive
victory path was outside this run. Formatting and workspace Clippy with
warnings denied passed.

This is a development build. The results do not establish performance
guarantees, native graphics hardware coverage or support for other operating
systems. A previous local build provides a reader comparison within version
0.1.0. No public release or ABI commitment follows from this run.
