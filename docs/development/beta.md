# Beta readiness and proposed 1.x scope

Memobits remains pre-1.0. This checklist compares the tools at `1061e389`
with the first beta tooling candidate. For subsequent work see the
[V4–V12 review](v4-v12.md), including the Linux installation rehearsal
and current constraints. The [current compatibility contract](../compatibility.md)
applies today. The owner has yet to approve a 1.x support policy or a stable ABI.
The [ABI and Web evaluation](abi-web-candidates.md) separates potential
first commitments from the remaining preview surfaces and approval gates.
The [developer alpha rehearsal](alpha.md) records the installation,
authoring and recovery evidence for the [acceptance plan](alpha-plan.md).

## Proposed support boundaries

[Inventory](../language/feature-inventory.md) IDs identify the behavior to
test. **Shipped** and **Partial** describe implementation coverage. A
stability decision applies to a specific operation on a specific target.
For example, [V2](owners.md) supports internal moves of records that mix a
List and a fixed array. Exporting the record still requires a supported ABI.

| Proposed class | Scope and representative IDs | Evidence to retain |
| --- | --- | --- |
| Stable | Source evaluation and moves (LANG-03, OWN-01, OWN-03, OWN-05), checked arithmetic (NUM-01), supported List growth (COL-09) and UTF-8 offsets (STR-01) | [Guide](../../examples/guide/README.md), rejected loans, overflow and owner recovery under fixed memory |
| Stable | Explicit manifests (PKG-01), CLI test and build behavior (TOOL-01, TOOL-02), diagnostics (ENG-05), engine selection (ENG-04) and grant refusal (HOST-02) | [Verification corpus](../compiler/verification.md#regression-corpus), exit status, codes, locations, observable results and denied effects |
| Preview | Web project discovery, editor integration (TOOL-03), browser and native events (HOST-12, HOST-13), [cooperative tasks](tasks.md) and binary interfaces (ABI-01 through ABI-05) | [Host matrix](hosts.md), lifecycle tests, exact format versions and explicit rebuild instructions |
| Internal | Cache records, optimization decisions and memory layouts behind ENG-06 and ENG-07 | Compare cold and warm behavior, rebuild caches and regenerate profiles |

The [standalone behavior suite](../../benchmarks/development/contracts/README.md)
freezes representative working and failing examples for the proposed stable
rows. Each extracted ZIP runs the same fixtures against checked-in expectations.
For upgrades, keep a copy with the previous tool pair and run that copy on
both versions. This samples the listed operations without freezing their
entire surface. Before accepting a stable item, review coverage for that
specific operation and target. Document any necessary
correctness or safety correction and its migration path.

## Upgrade ledger

| Boundary | Baseline | Candidate check |
| --- | --- | --- |
| Installation | Identify the old tools by executable hashes. Neither had a version command. | Compare `mb --version --json` and `mb-runtime --version --json` apart from tool name. Record hashes even when the optional revision is absent. |
| CLI starter | A fresh `mb init` ran zero tests and returned 42 from main. | Run the starter assertion and execute the built Core file outside the checkout. Existing sources stay unchanged. |
| Web workspace | The builder supplied SDK files and a temporary manifest. The raw Notebook missed the wrong argument type in the editor. | Open the [Notebook](../../crates/memobits-runner/web/platform/build.md) directly. Navigate to `ui::padding`, replace 16 with false in the unsaved call, expect TE002, then restore it and check the diagnostic clears. |
| Owned records | The CLI rejected mixed fixed-array and List fields with LE900. The editor missed it. | The first Beta checks aligned the two refusals. [V2](owners.md) implements mixed records and tuple transfer. [CLI and editor tests](../../crates/memobits-cli/tests/lsp.rs) now accept both and reject layout overflow. [Revision tests](../../crates/memobits-compiler/tests/snapshot.rs) check edits. |
| Artifact readers | [Independent versions](../compatibility.md#independent-versions) for headers, locators and locks (2), package and entry (12), bundles and native provider (1), Component host (1.0.0) | Keep these versions unchanged. Reject unsupported data before execution. Preserve each complete output directory and tool pair for recovery. |

For a local rehearsal, set `candidate` and `previous` to absolute directories
containing matching light-profile pairs. Run from the checkout root.

```sh
python3 -B benchmarks/development/verify/run.py --mode light --bin "$candidate" --compat --previous-bin "$previous"
```

Repeat with two default pairs and `--mode default`. The [rehearsal](../../benchmarks/development/verify/README.md#compatibility-rehearsal)
runs the older writer against the newer runtime and the reverse. By default
it uses current sources. For a compiler predating owned record defaults,
pass its [archived guide](../../benchmarks/development/verify/README.md#rehearsing-an-older-guide)
explicitly. See the [local comparison](verified-upgrades.md).
Separately retain prior published sources, binary
fixtures and data. Test their recovery before replacing an installation.
An incompatible reader may require a whole-graph rebuild. Binary-only
dependencies need a compatible producer or a retained toolchain.

## Open release gates

- Decide the public scope, distribution license, maintenance policy and
  private security reporting route. Record the release identifier and
  migration notes. [CI bundles](../../.github/CI.md#release-bundles)
  alone do not establish a published release.
- Verify extracted packages on all declared targets. Have an independent
  developer create, debug, upgrade and restore an app from the installation.
- Verify shared Core bytes and outputs on each supported engine and
  [Chromium page and Worker](application.md). Check invalid inputs,
  permission denial, cancellation and cleanup separately from ZIP integrity.
- Resolve known wrong results, ownership violations, permission bypasses
  and data loss in the proposed stable scope before approving it.

## Local candidate results at cfc70921

The candidate is an untagged pre-1.0 build. Its tool version is still
0.1.0. Both optimized Linux x86-64 ZIPs were built with the revision
supplied through `MEMOBITS_REVISION`. The ZIP verification checked the two
tools after extraction, the library and application starters, Notebook
tests and identical direct and packaged Notebook Wasm bytes. Checksums
identify these local ZIPs only. No package was published.

| Gate | Local result |
| --- | --- |
| Workspace, default | 2,947 passed. The single ignored extended fixed-memory workload passed separately. |
| CLI and runner, light | 1,641 passed. The same extended workload passed separately. |
| Static checks | Formatting, workspace check, Clippy with warnings denied, CI routing tests and Markdown checks passed. |
| Editor and CLI | The original Metro layout case failed the new parity test on 1061e389. The candidate passed this test and the unsaved Notebook SDK regression. |
| Release light | 15 installation checks, including 425 guide tests. The prior 1061e389 debug light pair and optimized candidate passed nine groups in each direction with the rehearsal sources. |
| Release default | 28 installation groups, including 425 guide tests. Chromium 161.0.8219.4 saved and restored a UTF-8 note through the extracted preview. |
| Browser tools | Seven builder tests and two preview tests passed. The broader Web platform probes and the CLI and Chromium reading parser comparison also passed locally. |

The default installation reproduced the same Inventory Core module across
Wasmi, Wasmtime, Chromium page and Worker. The six input and permission
cases agreed. SHA-256 was
`07d6901079ef3a9044345cb81d96fef90a871cbfe3180f5089dfe28e2aef3484`.
The test uses a loopback endpoint. It does not cover a remote deployment,
physical peripherals, Windows, macOS or a prior released toolchain.
GitHub Actions did not run as part of this local check.

### Cost of editor validation

The [editor replay](../compiler/tools/editor_projects.py) used light debug
binaries, two processes per side in reference, candidate, candidate,
reference order and 60 measured edits per process. Each pair below shows
both process medians for edit-to-diagnostic publication in milliseconds
and the larger peak resident set in KiB. The staged projects allowed the
old editor to resolve the Web SDK. The comparison checked that the
diagnostics and navigation answers from these workloads matched.

| Project | 1061e389 ms | Candidate ms | Peak KiB before / after |
| --- | --- | --- | --- |
| Staged Notebook | 11.12 / 12.34 | 11.92 / 11.15 | 44,524 / 45,188 |
| Event Replay | 7.18 / 8.06 | 6.93 / 7.29 | 34,600 / 35,640 |

Opening the original Notebook directory directly with the candidate
gave 14.02 and 11.13 ms, with peak resident memory of 45,768 KiB.
The old editor missed the semantic error in that workspace, so comparing
those two direct paths as equivalent work would be misleading. The timing
ranges overlap and the candidate used more peak memory in these samples.
No general speedup is established.
