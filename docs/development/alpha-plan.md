# Developer alpha acceptance plan

See the [local rehearsal results](alpha.md) for the status of each phase.

Run a **developer alpha** with a deliberately small support matrix. The
[beta checklist](beta.md) records tooling work and open policy questions.
No public alpha, beta, tag, ABI freeze or 1.x support policy is implied by
this plan. The [current compatibility contract](../compatibility.md)
continues to apply.

The next decision is whether a developer outside this repository can
install, build, diagnose, update and restore a useful application. The
[numeric results](numerics.md) show why passing the same program on many
engines is only one check. They can agree about an incorrect answer.
Start with a reproducible installation and independent expected results.
Collect language design requests from the trials.

## Work in order

Each row produces evidence for the next review. The table gives the
acceptance criteria. The linked results distinguish automated checks from
remaining human or policy decisions.

| Stage | Work and artifact | Exit condition |
| --- | --- | --- |
| A0. Define the candidate | Specify one Linux x86-64 target, pinned Chromium, light and default tool pairs. Record source revision, compiler options, SDK, dependency versions, archive hashes and known exclusions. List each supported operation from the [inventory](../language/feature-inventory.md). | Every proposed operation has a runnable success case and either a refusal case or a reason why refusal does not apply. Identify the owner for scope, licensing, maintenance and reporting decisions before any external distribution. |
| A1. Freeze behavior examples | Keep the [contract fixtures](../../benchmarks/development/contracts/README.md), guide, exact numeric expectations and prior binaries outside the new writer. Cover cancellation, allocation failure, denied effects, integer traps, signed zeros, the corrected precision cases and both standalone integer displays. | No unexplained difference in results, diagnostics, refused effects or cleanup on promised paths. Use the same independent oracles on both builds for operations they share. Record any intentional correction and migration. |
| A2. Measure application costs | Profile PID Robot, XOR MLP and Stream Report using the [paired driver](../../benchmarks/development/numerics/applications.py). Add instrumentation to separate package loading, native startup and guest work inside each process. Repeat [RGB Studio and Gelgit V2](guest-performance.md) for changes to common compiler or host paths. | Archive raw paired samples and hashes. Follow the [5% review threshold](../compiler/verification.md#benchmarks-and-quantitative-gates) for repeatable regressions and investigate every extra fixed heap page. Require either a fix or an explicit, measured tradeoff. Reject output drift or lower accuracy. |
| A3. Rehearse installation and rollback | Use clean directories without the checkout. Exercise the [two-direction verification](../../benchmarks/development/verify/README.md#compatibility-rehearsal) on both profiles. Build and restore one CLI project and one [Web app](../../benchmarks/development/dispatch-desk/README.md), including failed storage writes and a data backup. | The candidate can run previous supported artifacts. Each older reader either works as promised or refuses before effects. Rollback restores both the application and its data. A light install must refuse unsupported Components. |
| A4. Test authoring | Have two independent developers use only the extracted tools and published instructions. Ask each to implement a small numeric report, repair a borrow error, handle malformed input, change a UI, cancel a pending operation and recover a failed update. | Record successful tasks, time, first failure and smallest reproduction. Repeat each blocked task after the fix. Keep personal details out of the report. |
| A5. Decide on syntax and beta | Rank recurring issues by failed tasks and severity. Try guide, diagnostic and library changes first. For a remaining rule change, compare concrete programs, effect order, loan lifetime, error recovery, formatter and editor behavior. | A language change needs owner approval and a migration test. Request a beta decision only with resolved release blockers, an approved target list, a rollback rehearsal and a written support policy. |

A wrong result, ownership violation, ungranted effect, data loss or failed
rollback blocks promotion within the candidate scope. Keep an issue open
until a regression reproduces the failure on the old build and passes on
the candidate. A test requiring an unavailable platform stays marked
unverified. Before adding a target, repeat the installation and execution
matrix there.

## Limits to carry forward

- Treat portable elementary functions as measured approximations. Expand
  the independent boundary set around reduction cutoffs, very large angles,
  subnormal outputs, powers near one and decimal midpoints. Preserve the
  direct scalar checks separately from the formatted-output checks.
- Test resource limits before promoting any larger numeric representation.
  FixedDecimal has checked i64 units. General decimal division and a bounded,
  fallible arbitrary-precision package need separate use cases and designs.
- Keep [ABI and Web proposals](abi-web-candidates.md) operation-specific.
  A working Linux installation and local Chromium do not establish Windows,
  macOS, other browser engines, physical hardware or a long-term ABI.
