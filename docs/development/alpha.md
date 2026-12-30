# Local developer alpha rehearsal

This record describes local evidence for specific operations. The [compatibility contract](../compatibility.md)
and the [beta decision gates](beta.md) remain in effect. No release,
distribution approval, long-term ABI or support guarantee follows from a run.

## Acceptance criteria

Block promotion on wrong results, ownership violations, unauthorized effects,
data loss or failed rollback. Reproduce each failure on the previous build
and check the fix on the candidate. Mark unavailable targets unverified.
Before expanding support, repeat installation, execution and recovery on
each proposed target. Keep human testing separate from automated checks.

## A0. Candidate and scope

The [operation map](../../benchmarks/development/alpha/scope.md) names 15
groups of operations, their inventory entries and executable success and
refusal cases. Only those operations on Linux x86-64 GNU and the pinned
local Chromium are in the trial. The candidate includes the
[six code selection and inspection changes](size.md#code-selection-and-publication).

* Reference source `ea9ac84f0faac196e5c706c83bc70c85dd6d2022`.
  The reference executables lack a revision stamp. The default compiler
  matches the [prior numeric record](../../benchmarks/development/numerics/linux.json)
  by SHA-256. Only planning documentation changed between that source
  and the reference. Light was built from the reference tree.
* Candidate `a9ff85ce96d772c5d81694faffbaab3179372f43`, stamped through
  `MEMOBITS_REVISION`. Both pairs report 0.1.0, artifact 2, package 12,
  provider 1. Use the locked release commands in the operation map.
  Default includes Wasmi 2.0.0 and Wasmtime 38.0.4. Light includes Wasmi.
* Rust and Cargo 1.99.0, Linux 6.8.0-163-generic on an AMD Ryzen 9 9950X,
  Python 3.12.3, Node 20.20.2, Playwright 1.66.1 and headless Chromium
  161.0.8219.4 (1260). [Cargo.lock](../../Cargo.lock) at the candidate
  has 309 package entries and SHA-256
  `1ab145196deb1e609c81df704a690826bcd12cf3ba35817cea4dbbad6284f6b3`.
* The [candidate recorder](../../benchmarks/development/alpha/candidate.py)
  matched each archive member to the installed byte hashes. The SDK is
  unchanged across these revisions. The SHA-256 of its sorted path-to-hash
  JSON in both candidate profiles is
  `a915730cd58d7f39f7479b0ba2b4fdcf0e20c41efe05b98735aae085dd5304b3`.

| Local archive | SHA-256 |
| --- | --- |
| Reference default | `e1da8a7921fcfbf8aa9f315692268c1903a19745130a582a3bc42d42cab93a4e` |
| Reference light | `832f2c5e7fb29bc9f4899703c2489f55faf9c58c31ff8b2c854ea2b8513a4b77` |
| Candidate default | `31f56c56199af8e0558230aec03d5e4cef8a7a6487e7eb8e65e8f0223262f436` |
| Candidate light | `c84909246a3e52642bf200f46ecb10aa253e5b0cb3f146034721ccc746de4063` |

Each candidate completed 21 command checks, including 436 guide and 99
portable tests. The [Dispatch Desk check](../../benchmarks/development/dispatch-desk/check.cjs)
verified a dedicated Worker in addition to the service worker. The file
capability witness must use a CLI manifest path. An initial directory
argument stopped at project loading, before any permission check. The
corrected witness requires each specific denial and checks the filesystem.

The project owner retains scope, licensing, maintenance and issue-reporting
decisions. External distribution still needs an approved list, license and
dependency review, designated contacts and a written maintenance policy.
Other operating systems, browser engines, physical devices, remote
services and broader Web or ABI promises remain outside the evidence.

## A1. Frozen behavior

The [eight-case corpus](../../benchmarks/development/alpha/behavior.md)
contains its own sources and fixed outputs. Both extracted pairs ran each
source and both readers checked each writer's artifacts. In each of four
writer and reader combinations, default completed 48 checks and light 32.
The 320 checks include 64 light Component refusals. The grant variants
and raw and unsigned display variants share the corresponding case count.
The check compares whole diagnostics including caret spans, output,
exit status and file hashes before and after reading.

Cancellation stresses a single fixed heap page across 128 pending jobs,
a stale ticket, failed reserve and a successful retry. This catches leaks
large enough to exhaust that pool. It cannot prove the absence of every
smaller leak. Other cases cover the missing console grant, addition
overflow, division by zero, signed zeros, the binary32 and binary64 power
display corrections and both unsigned integer widths. The changed files
were the cancellation and power programs' Core and Component files and
their JSON locators. Cancellation Core fell from 26,290 to 26,180 bytes
(9 → 8 bodies) and powers from 5,575 to 4,589 bytes (19 → 14 bodies).
Both retained 18 fixed pages. WIT and checked behavior were unchanged.
No source or data migration was needed.

The [numeric driver](../../benchmarks/development/numerics/verify.sh) ran
with each default release compiler, the same fixtures and MPFR 4.2.1.
Use a fresh directory per invocation. Preserve the [independent checks](numerics.md)
alongside the two-way compatibility results. Byte equality is not required
between writers.

All eleven reports per compiler agreed outside their module records.
The direct sweep covered 58,904 inputs across eight elementary functions.
Its maximum was three ULP for tangent. The smaller 1,560-input boundary
set had the same maximum of two ULP on both fixed and growable memory.
The 698 regression inputs reported zero failures. The suite also covered
100 cast pairs, 1,024 operator assertions, 1,076 floating cases, 135 decimal
cases, 228 parse cases and 12 bounded integer examples. These are sampled
bounds. Correct rounding over an entire domain remains unproven.

## A2. Cost of ordinary builds and execution

See the [reproduction instructions](../../benchmarks/development/alpha/stages.md).
These application builds use the default compiler settings. See the
[separate optimized measurements](size.md#linux-release-comparison) for
`--optimize` and detached maps. Three runs each used three warmups and ten
alternating pairs. The entries below are pooled medians. Native execution
includes launch and startup of the same candidate reader for both writers.
Browser times cover the guest entry and callbacks only. Each published
Core hash was checked again on both the page and Worker. All three
applications matched the frozen README output. Independent grids for
sine, cosine and sigmoid retained their sampled accuracy.

| Application | Core bytes | Component bytes | Build ms | Build peak RSS KiB | Wasmi ms | Wasmtime ms | Page ms | Worker ms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| PID Robot | 42,108 → 41,533 | 42,885 → 42,310 | 16.27 → 16.48 | 17,664 → 17,536 | 19.52 → 19.21 | 34.89 → 34.84 | 0.760 → 0.742 | 0.730 → 0.742 |
| XOR MLP | 14,618 → 14,508 | 14,984 → 14,874 | 13.09 → 12.84 | 16,896 → 16,896 | 53.49 → 54.31 | 37.55 → 37.22 | 6.970 → 6.973 | 6.957 → 6.970 |
| Stream Report | 87,077 → 86,967 | 87,134 → 87,024 | 89.41 → 87.55 | 24,284 → 24,228 | 5.66 → 5.59 | 64.82 → 63.33 | 0.065 → 0.062 | 0.0425 → 0.045 |

PID and XOR declare 17 initial pages and a 65,535-page maximum. Stream
Report declares 18 fixed pages. None changed. Stream Report keeps memory
private, so its browser page counters are unavailable. The 19-page
ring-reserve test also held its page count over repeated calls and returned
42. It changed from 7,002 to 6,892 bytes and 3,409 to 3,360 instructions.

The Stream Report Worker exceeded the 5% threshold in the first two short
runs (45 → 50 µs each). The third was 40 → 40 µs. A separate 200-pair
trial per ordering with 20 warmups found 25 → 25 and 20 → 20 µs for a
single call. With 64 calls per instance, both orders yielded 12.27 → 12.34
µs per call. One 5 µs step is large relative to a single short sample.
The larger trial did not reproduce the original gap. The first PID Wasmi
increase of 5.2% also disappeared on both repeats.

### Inside a source run

Three measurement runs used the same two instrumented binaries built from
the reference and `dd51892d` snapshots with separate Cargo targets. The candidate
snapshot contains the same production sources as `a9ff85ce`. Each run
used three warmups and ten pairs per engine. Pooled medians in ms follow.
A first PID Wasmtime package-load increase of 10.2% reversed on repeat.
None of the four displayed intervals rose 5% in the pooled samples.

| Application and engine | Package loading | Source compilation | Engine startup | Guest call |
| --- | ---: | ---: | ---: | ---: |
| PID Robot, Wasmi | 1.108 → 1.081 | 11.124 → 10.994 | 0.881 → 0.864 | 14.847 → 14.887 |
| PID Robot, Wasmtime | 1.124 → 1.072 | 11.260 → 11.120 | 28.739 → 28.065 | 1.829 → 1.845 |
| XOR MLP, Wasmi | 1.382 → 1.342 | 7.896 → 8.030 | 0.717 → 0.736 | 46.609 → 46.868 |
| XOR MLP, Wasmtime | 1.392 → 1.360 | 7.925 → 8.007 | 10.025 → 9.703 | 22.763 → 22.250 |
| Stream Report, Wasmi | 13.013 → 13.195 | 65.447 → 65.325 | 1.064 → 1.068 | 1.401 → 1.392 |
| Stream Report, Wasmtime | 13.339 → 13.173 | 67.195 → 65.929 | 55.546 → 55.140 | 0.100 → 0.104 |

Some small startup intervals crossed 5%. XOR Wasmi export lookup rose
551 → 611 ns across the first two runs. It reversed on the third run.
Across all three, XOR Wasmi linking rose 17.84 → 18.99 µs. Wasmtime lookup
rose 1.95 → 2.24 µs for XOR and 2.17 → 2.56 µs for Stream Report.
Stream Report bundle inspection rose 12.36 → 13.04 µs on Wasmtime.
The host implementation of these operations did not change. The samples
do not isolate the cause. We accept the measured subinterval costs for
the smaller modules on these workloads. The largest aggregate startup
increase was 2.6% and neither memory limits nor accuracy changed.

### Local application fixtures

Two full [guest comparisons](guest-performance.md#measurements) used four
pairs per RGB pattern per run. The eight stripped libraries totalled
220,919 → 220,039 bytes. Across seven patterns the generation medians
varied by −4.6% to +3.4%. The page counts stayed identical per pattern
(1,038 to 2,092). The Mirror tiles renderer delta increased 5.6% in one run
and fell 7.0% on repeat. Renderer memory includes browser allocations.

Gelgit V2 shrank from 135,649 to 135,539 bytes at 17 pages. In each order,
38,436 steps and 768 batch boundaries matched. Single-step medians stayed
between 3.415 and 3.480 ms per 100 ticks. The first build comparison
(55.48 → 62.45 ms) had individual samples spanning 44 to 138 ms. The
repeat gave 43.77 → 43.92 ms. A further 48 alternating build pairs after
four warmups, with per-child Linux wait4 counters and each compiler
reproducing its own recorded artifact hash, measured 44.84 → 44.10 ms elapsed, 44.12 → 43.51 ms CPU and
25,272 → 25,400 KiB peak RSS. RGB art took 16.66 → 17.06 ms elapsed,
16.28 → 16.58 ms CPU and 18,304 KiB on both builds. The reliable benefit
here is the smaller artifact. Timings do not support a general speedup.

## A3. Clean installation and rollback

Both profiles passed the [installation rehearsal](../../benchmarks/development/verify/README.md#compatibility-rehearsal)
with `--compat --previous-bin`, the previous guide and `--browser`.
The input tree also contained local fixtures and trial scripts, so the
orchestration report marks it dirty. Each installation ran outside the
checkout with the executable hashes recorded at A0. Default completed
30 current checks plus 14 per cross-version direction. Light completed
22 plus 11 per direction, including the required Component refusal.

The CLI exercise restored archive contents and hashes, ran the recovered
entry after source removal, checked stale locks and corrupted locators,
and caught a changed external dependency before running it. It covered
internal, isolated, bundled and external packages, owned byte results
and Component companions. The inventory fixture additionally checked
stored SQLite values and denied network effects.

The [Web upgrade matrix](../../benchmarks/development/verify/web-upgrade.cjs)
passed 48 checks per profile. Inventory guest and host bytes were the same
between versions, so that matrix alone cannot show a changed app rolling
back. The [Dispatch Desk drill](../../benchmarks/development/alpha/restore.md)
used two distinct bundles. In each profile, page and dedicated Worker
executions recovered the exact 51-byte IndexedDB record and original board
text after an aborted update, successful retry and rollback. Each drill
closed five sessions. All servers used loopback. Coverage excludes schema
changes, concurrent writes from multiple tabs, quota exhaustion, eviction,
hardware loss and Service Worker cache migration.

## A4. Independent authoring rehearsal

Two fresh Astra Low agents worked separately as developer proxies. Each
received the [same assignment](../../benchmarks/development/alpha/authoring.md),
an extracted installation, published language and tool documentation and a
copy of the runnable guide. Neither had a working checkout for the trial.
One used default and one light. Both finished all six tasks twice, each
with eight passing Memobits tests. Each ran the UI and recovery checks twice
in separate real Chromium contexts. No unexpected product failure blocked
a task. These automated trials do not measure human onboarding.

| Task | Observed outcome and smallest negative case | Default / light first attempt, seconds | Repeat, seconds |
| --- | --- | ---: | ---: |
| Numeric report | Both triples passed. Source and fresh standalone Core returned 42. | 6.73 / 7.6 | 0.02 / 0.03 |
| Borrow repair | Read a borrowed List length after pushing to its owner. BE005 identified the loan, push and later use. Reading before the push returned 1 and retained both elements. | 0.02 / 0.02 to rejection | 0.02 / 0.03 |
| Input validation | Four valid two-digit strings passed. Seven malformed strings including UTF-8 input returned absence. | 0.03 / 7.6 | 0.02 / 0.03 |
| UI change | Edited only the title and first save label. All three editors and buttons remained present. Policy bytes were unchanged. | 9.79 / 8.0 | 0.83 / 1.0 |
| Pending operation | Polling an owner after cancellation produced BE001. A fresh task accepted ticket 1 and returned 42. | 7.69 / 7.1 to rejection | 0.03 / 0.03 |
| Failed edit | 4,097 ASCII bytes exceeded the 4,096-byte limit. Save became available again. The earlier value survived reload and the next valid edit persisted. | 0.98 / 1.1 | 0.98 / 1.1 |

These are approximate shell-clock observations with different command
groupings. The default input-validation observation excludes drafting.
The successful borrow repairs took about 4.76 / 5.9 seconds including
the initial refusal, pending tasks 11.51 / 10.3 seconds. The early light
logging wrapper masked some return codes. The original diagnostics and
outputs were preserved. Do not use these figures for productivity
comparisons. The failed edit checks validation before storage. A3 covers
an actual aborted browser transaction.

A separate replay copied all ten projects and four negative projects to
clean directories. Both profiles passed their eight tests. Both returned
exit 1 with BE005 and BE001 from the invalid projects, including the
previously masked checks. A smaller task followed just by `task.cancel()`
and `task.poll(None)` also produced BE001. The two valid UI source changes
and policy bytes were compared directly with the installed templates.
The replay checked the original Chromium logs. It did not launch another
browser session.

### Running a human trial

From the repository root, use the [trial kit builder](../../benchmarks/development/alpha/trial-kit.py)
with the same commit used to build the installed tools. For a local rehearsal
with tools built from HEAD use a fresh output directory.

```sh
materials=$(mktemp -d)
python3 -B benchmarks/development/alpha/trial-kit.py HEAD "$materials/trial.zip"
unzip -q "$materials/trial.zip" -d "$materials/participant"
export ASSIGNMENT="$materials/participant/benchmarks/development/alpha"
node --check "$ASSIGNMENT/authoring/browser.cjs"
```

Record the printed commit and ZIP SHA-256. The ZIP includes the assignment,
checker, selected reference pages and runnable guide. It excludes uncommitted
edits, trial reports and executables. Links to other checkout files may require
the full documentation. Keep the extracted tree separate from each participant's
writable project directory. Verify the guide using the matching installed
`mb test --project "$materials/participant/examples/guide/project.toml"`.

Give each participant a separate copy of the assignment and checker,
a writable workspace and an extracted tool pair. Supply the published
[language reference](../language/quick-reference.md),
[known limits](../language/known-limits.md), [guide](../../examples/guide/README.md)
including its source, [built-ins](../language/builtins-and-stdlib.md),
[CLI manual](../../crates/memobits-cli/README.md) and Web starter
instructions. The current tool ZIP contains no Markdown manual. Provide
the published documents separately. Keep solutions and other participants'
results out of the trial materials.

Capture the process exit code before writing a timestamp or passing output
to a formatter. For an expected rejection verify the exit status, diagnostic
and location. Check the edited notebook against its installed starter and
compare policy bytes. State whether the participants were people or
automated proxies. Record preparation and queue time separately from
commands. Use the same timing boundaries when comparing two attempts.

## A5. Priorities and release decision

**Keep the developer alpha local.** The automated operation matrix passed
within its target boundary. Two independent human trials remain open.
No product failure recurred across 12 initial agent attempts and 12 repeats.
The evidence supports retaining the current syntax, ownership checks and
artifact versions for the next trial.

| Priority | Evidence and impact | Action or exit condition |
| --- | --- | --- |
| Release blocker | Zero independent human sessions. The agents shared a model and had access to selected documentation. | Repeat the assignment with two external developers using independently installed tools and published instructions. Preserve failures and repeat blocked tasks after repairs. |
| Release blocker | Scope, redistribution rights, support lifetime, maintenance contacts and reporting process are unapproved. | The project owner must approve these and the target list before distribution. Keep the successful rollback rehearsal pinned to these tool identities. |
| Trial quality | One logging wrapper masked negative exit codes. One repeated parser probe initially reused its active directory. No user program needed a workaround. | Capture exit codes directly and repeat negatives in clean copies. Use the coordinator checklist above. |
| Documentation | The file capability harness initially passed the project directory as a CLI manifest. This happened during A0 and blocked neither author. | Show the CLI manifest and manifest-free Web directory side by side in the [starter instructions](../../crates/memobits-cli/README.md#starter-projects). |
| Measurement | Small loader and lookup intervals crossed the review threshold. The short Worker result depended on sampling. | Preserve stage samples, both compilation orders and repeated-call trials. Retest on a second machine before setting performance commitments. |

The two expected compiler refusals protected a live loan and a consumed
task. In the first case moving the length query before the mutation ends
the loan at its last use. In the second, a fresh task needs its own poll
and ticket. Accepting either rejected program unchanged would alter
ownership or effect order. No trial justified such a rule change. If human
users encounter difficulty, first test an example, diagnostic or library
improvement. Any later language proposal must compare evaluation order,
loan lifetime, failed operations, formatting, editor diagnostics and
migration on a concrete program, then obtain the owner's decision.

The [beta checklist](beta.md) and [ABI and Web candidates](abi-web-candidates.md)
remain proposals. A public beta decision is premature. No public tag,
push, deployment or external CI was part of this rehearsal.

### Verification record

The production compiler and runner code under test is `a9ff85ce`.
The subsequent commits contain review tools, fixtures and documentation.
All native tests here ran on Linux with one build or heavy test group at
a time. Local debug test builds used three Cargo jobs, no incremental
compilation and disabled debug symbols. Counts overlap across profiles.

| Check | Result |
| --- | --- |
| Locked workspace, default features | 3,125 passed, 0 failed, 2 ignored during the normal run |
| Locked CLI and runner, no default features | 1,714 passed, 0 failed, 2 ignored during the normal run |
| Explicit fixed scalar pair and extended fixed workloads | Both passed separately in each profile |
| Editor timings feature, CLI unit tests | 67 passed |
| Documented projects | 68 projects and 1,085 tests, matching source and standalone Core results on both engines |
| Format, workspace checks, Clippy and CLI smoke tests | Passed on the local [verification paths](../compiler/verification.md#local-and-ci-checks) |
| [V3](../compiler/tools/v3-matrix.sh) and [ownership](../compiler/tools/owner-matrix.sh) matrices | Passed |
| [Host matrix](../compiler/tools/host-matrix.sh) | 57 commands passed, including Chromium, isolated Workers, offline storage and device simulations |

The ignored scalar test needs a trusted, private-memory `i32` entry.
An initial outcome-returning sample exposed its memory and was rejected
by the harness. The [ring-reserve fixture](../../benchmarks/development/ring-reserve/README.md)
met the documented precondition on both builds. Use a separate filename
for size reports. During a guide check a redirected
report overwrote a temporary locator, which the reader rejected. Rebuilding
with a separate [report path](size.md) restored both standalone runs.
No physical hardware or cross-platform CI results are claimed.
