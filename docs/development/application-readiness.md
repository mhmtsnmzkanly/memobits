# Application and release readiness

For the subsequent source-library and capability work, see the
[application maturity review](maturity/README.md). The results below describe
the earlier rehearsal at its recorded revisions.

The previous checkout was `56d01400`. Its Linux x86-64 tool pairs
report revision `7134e76a`. Intervening changes affected documentation,
measurements and test formatting. The new compiler and package gates are at
`37a1e6ee`. Both versions report 0.1.0. This review is a local rehearsal.
See the [current contract](../compatibility.md) before upgrading.

## 1. Measure the guest and the compiler separately

[RGB Studio and Gelgit V2](guest-performance.md) motivated forwarding
single-use scalar assignments and hoisting List descriptor reads for
primitive searches. A smaller file, fewer loads and a lower measured wall
time are different observations. Keep timing samples, artifact size,
guest page counts, renderer memory and result checks separate. Neither
change requires a different allocation policy, target feature or ABI.

In the fixed [record workload](../../benchmarks/development/record-defaults)
the stripped Core application changed from 2,796 to 2,772 bytes and from
1,317 to 1,305 decoded instructions. Both exposed-memory measurement
copies used 18 pages. Median wall time per invocation was 175 microseconds
on each side in both Chromium page and Worker. This workload showed no
measurable speedup.

## 2. Preserve evaluation order and infer callback types

Assume a local `n` starts at 1 and `next_key` increments it. For
`n += (await next_key(n.share()))` the request key is 2. With a reply
of 41 the old code reread 2 and returned 43. The task now saves 1 before
issuing the request and returns 42. The
[fixed-memory regression](../../crates/memobits-cli/tests/fixtures/async_order.mb)
also covers stale replies, two calls in argument order and a declaration
after its caller. Source, Wasmi, Wasmtime and Component execution share
the expected result.

For a unique unqualified module function with an explicit primitive
result and no generic parameters, replace
`let first := compute(); first + (await request)` with
`compute() + (await request)` when desired. Ordinary declarations named
`swap` and `replace` still resolve to the module function. The compiler's
own task-state transfer uses a private name. Local shadows, ambiguous
imports and unproven result types still require an explicit binding or
conversion. See the [limits](../language/known-limits.md) and the
[runnable guide](../../examples/guide/src/functions.mb).

A known result type can also supply callback input types. For example,
`let add: fn(i32) -> i32 = keep(fn(x) => x + 1);` no longer needs an
explicit `x: i32` when the generic signature ties both types together.
Selected generic interface methods register a closure once. Unrelated
inputs and conflicting expectations still produce TE002. See the
[callback tests](../../crates/memobits-cli/tests/h3_generics.rs).
When aligned dynamic indices may alias, BE005 now explains why distinct
constant indices or a shorter loan can help. The
[loan tests](../../crates/memobits-analysis/tests/disjoint_loans.rs)
retain the existing access rules.

## 3. Inspect a running source program

The [inspection workflow](inspection.md) uses bounded Wasmi executions.
`mb debug` can stop, step across modules and resume one invocation.
`mb profile` reports probe counts, fuel, Linux thread CPU and linear
growth. `mb coverage` uses fresh test instances and counts reachable
probe lines. Measurement overhead, uncalled functions and fixed-pool
allocations limit interpretation. These commands do not attach to a
browser, expose local variables or provide a full debugging protocol.

The [editor](../language/lsp.md) adds document symbols and rename
preparation, checks document identity across multi-file edits and
supplies versions to compatible clients. The
[package workflow](../language/package-dependencies.md) adds
`mb deps --why NAME` for dependency paths and aliases. Extracted package
tests exercise source inspection and pure Web coverage outside the checkout.

## 4. Build a real app against the public workflow

An independent agent built [Dispatch Desk](../../benchmarks/development/dispatch-desk/README.md)
using the documented SDK. Three Memobits modules handle the board,
UI and event flow. The SDK supplies the browser runtime. The only
application-specific JavaScript file drives acceptance tests.

Selecting a Web directory with `--project` worked for building the
site but failed for source checks. Check, test and coverage now resolve
a manifest-free directory through the same SDK. Real manifests retain
precedence. Tests reaching browser imports are refused. Five board tests
covered 172 of 172 reachable probe lines. This count excludes UI paths.
Chromium separately exercised desktop and narrow layouts, cancellation
of the first IndexedDB write, retry without a skipped ticket, dock
conflicts, offline reload and protection of a damaged snapshot. A
single-tab board has no multi-writer transaction protocol. This exercise
does not replace a trial by a developer outside the project.

## 5. Evaluate the release boundary

The [ABI and Web evaluation](abi-web-candidates.md) lists proposed
commitments and exit criteria. The [beta checklist](beta.md) remains
open. No new language version, ABI freeze or Web compatibility promise
follows from this rehearsal.

### Clean installation results

Both x86-64 Linux ZIPs were verified after extraction. The
[installation runner](../../benchmarks/development/verify/README.md)
used a clean checkout at `b81ce40e`, which adds a binary package test to
the candidate without changing the tools. Each previous pair came from
`7134e76a` with the SDK and 433-test guide from `56d01400`. The candidate
guide has 435 tests. Both installations use the same independent format
versions. These checks exercised two local builds of version 0.1.0.

| Profile | Current checks | Earlier writer, new reader | New writer, earlier reader | Local ZIP SHA-256 |
| --- | ---: | ---: | ---: | --- |
| Default | 30 | 14 | 14 | `560c29d60ac0ac93016556e43797a5386a9dac3835962222671424bc56eebf39` |
| Light | 22 | 11 | 11 | `a0000e2c586a6540600cb635921f60ccf0cbbef888b4caff062827ff0a729cc9` |

Light checks include refusal of Components. The default installation also
ran the extracted [Chromium release check](../../.github/CI.md#chromium-release-check),
including task groups, cancellation, deadline, a UTF-8 note after reload
and the offline shell. These are local unsigned archives.

The [isolated byte-list rehearsal](../../benchmarks/development/verify/README.md#owned-byte-lists-across-package-versions)
kept the external library bytes unchanged across application compilers.
With one fixed heap page on each side, an empty list and eight 16,387-byte
lists round-tripped. Every byte matched after source removal, archiving
and restoration. This catches repeated whole-buffer leaks. It does not
bound every smaller leak or cover a list nested inside a record.

### Shared browser artifact

The two extracted distributions using `--browser` generated the same
Inventory Core module, SHA-256
`20b789b0d2a3a50aa95dd0af94afcb2f7e7c58d282681e2cb1bf48a183a60f28`.
For ordinary, zero, short, unknown, missing and denied stock requests,
the results were 42, 131069, -2, -3, -1 and -1. Each enabled native
engine, the Chromium page and its Worker matched. The test separately
checked the local server's observations and the resulting stored value.

The [Web upgrade matrix](../../benchmarks/development/verify/README.md#inventory-web-upgrade-rehearsal)
used Chromium 161.0.8219.4 and a fresh context per case. Each run crossed
two writers, two host sets, two execution modes and six scenarios.
The prior module had SHA-256
`07d6901079ef3a9044345cb81d96fef90a871cbfe3180f5089dfe28e2aef3484`.

| Pair | Cases | Interpretation |
| --- | ---: | --- |
| Previous and new default | 48 passed | Different guests, identical published JavaScript modules |
| Previous and new light | 48 passed | Same two guest hashes and the same JavaScript modules as default |
| Default with earlier host scripts | 48 passed | Different guests and different broker, graphics, services, session and UI modules |

The third run substituted the archived `platform/*.mjs` files from
`cc410bf8` in a temporary copy of the prior SDK. It retained the prior
builder, compiler and typed Memobits SDK sources. This isolates browser
host changes. It cannot establish compatibility with that entire older
toolchain or certify unused graphics features. The matrix checks
session closure, absence of live handles and queued events, Worker exit,
denied effects and mismatched descriptor rejection. A network refusal
produced zero stock requests. A storage refusal allowed one request but
created no database.

To reproduce that third run, use absolute paths to the two installations
and run from the repository root. Keep the selected revisions available.

```sh
work=$(mktemp -d)
cp -R "$previous/share/memobits/web" "$work/web"
git archive cc410bf8 -- 'crates/memobits-runner/web/platform/*.mjs' |
  tar -x -C "$work/web" --strip-components=3
node benchmarks/development/verify/web-upgrade.cjs \
  --previous-mb "$previous/mb" --previous-sdk "$work/web" \
  --current-mb "$current/mb" --current-sdk "$current/share/memobits/web"
```

### Regression checks

- The integrated default workspace passed 3,091 Rust tests. The light CLI
  and runner passed 1,692. In each run, two ignored workloads ran separately
  and passed. Use `cargo test --locked -p memobits-cli --test fixed_memory_packages extended_fixed_workloads -- --ignored --test-threads=1`.
  The other workload requires trusted before and after modules as described
  in the [packet measurement](verified-upgrades.md#packet-workload).
- The release compiler passed 50 snapshot tests. Ten syntax cache tests
  passed. For 68 projects, the [cache matrix](../compiler/tools/syntax_matrix.sh)
  compared cold candidate output with a rebuild and a hit for Core,
  renumbered sources and Component. All 408 comparisons passed.
- [CLI fixture comparisons](../compiler/refactor/ownership_parity.py)
  preserved exact output and status on 547 files. Ownership accepted 181
  and rejected 366. Analysis accepted 199 and rejected 348. These files
  are a separate corpus from the intentionally changed task examples.
- Formatting, workspace checks, Clippy with warnings denied, the editor
  timing feature and CI routing tests passed. The guide ran from source,
  standalone Core and the default Component runner. The 68 documented
  projects matched expected source, Wasmi and Wasmtime output.
- The archived example corpus also ran through the
  [equivalence script](../compiler/tools/equivalence.sh) with both
  compilers. All 68 project builds and repeat test builds succeeded.
  All statuses, stderr and stdout agreed after normalizing byte counts in
  236 size reports. Hashes changed for 118 of 136 application and test
  artifacts. In both versions 63 single-file analysis probes and 63
  single-file ownership probes returned nonzero when run on just
  `src/main.mb` outside the project graph. For instance, the Stream Report
  file alone cannot resolve `RunningStats`. These are parity observations,
  separate from project checks.
- All 57 [host commands](../compiler/tools/host-matrix.sh), eight
  [Core workloads](../compiler/tools/v3-matrix.sh) and seven
  [owner workloads](../compiler/tools/owner-matrix.sh) passed. Extra
  probes covered typed service refusal, stock UI page and Worker, async
  sessions, deadlines and abort. The hardware tests exercised browser
  diagnostics and test devices. They make no claim about physical devices.
- Rebuilding the extracted Dispatch Desk source with the installed ZIP
  reproduced the shipped Core module byte for byte. The extracted site
  passed its browser test. Windows, macOS, other browsers, distribution
  signing, external human trials and the owner policy remain open.
