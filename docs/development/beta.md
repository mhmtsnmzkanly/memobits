# Beta readiness and proposed 1.x scope

Memobits remains pre-1.0. This checklist compares the tools at `1061e389`
with the candidate in this tree. The [current compatibility contract](../compatibility.md)
applies today. The owner has yet to approve a 1.x support policy or a stable ABI.

## Proposed support boundaries

[Inventory](../language/feature-inventory.md) IDs identify the behavior to
test. **Shipped** and **Partial** describe implementation coverage. A
stability decision applies to a specific operation on a specific target.
For example, a supported List and a supported fixed array do not imply
that every record containing both can cross a call boundary.

| Proposed class | Scope and representative IDs | Evidence to retain |
| --- | --- | --- |
| Stable | Source evaluation and moves (LANG-03, OWN-01, OWN-03, OWN-05), checked arithmetic (NUM-01), supported List growth (COL-09) and UTF-8 offsets (STR-01) | [Guide](../../examples/guide/README.md), rejected loans, overflow and owner recovery under fixed memory |
| Stable | Explicit manifests (PKG-01), CLI test and build behavior (TOOL-01, TOOL-02), diagnostics (ENG-05), engine selection (ENG-04) and grant refusal (HOST-02) | [Verification corpus](../compiler/verification.md#regression-corpus), exit status, codes, locations, observable results and denied effects |
| Preview | Web project discovery, editor integration (TOOL-03), browser and native events (HOST-12, HOST-13), [cooperative tasks](tasks.md) and binary interfaces (ABI-01 through ABI-05) | [Host matrix](hosts.md), lifecycle tests, exact format versions and explicit rebuild instructions |
| Internal | Cache records, optimization decisions and memory layouts behind ENG-06 and ENG-07 | Compare cold and warm behavior, rebuild caches and regenerate profiles |

Before accepting a stable item, freeze a working example, relevant failure
cases and expected behavior independently of the current compiler. For
each later change, compare with that baseline. Document any necessary
correctness or safety correction and its migration path.

## Upgrade ledger

| Boundary | Baseline | Candidate check |
| --- | --- | --- |
| Installation | Identify the old tools by executable hashes. Neither had a version command. | Compare `mb --version --json` and `mb-runtime --version --json` apart from tool name. Record hashes even when the optional revision is absent. |
| CLI starter | A fresh `mb init` ran zero tests and returned 42 from main. | Run the starter assertion and execute the built Core file outside the checkout. Existing sources stay unchanged. |
| Web workspace | The builder supplied SDK files and a temporary manifest. The raw Notebook missed the wrong argument type in the editor. | Open the [Notebook](../../crates/memobits-runner/web/platform/build.md) directly. Navigate to `ui::padding`, replace 16 with false in the unsaved call, expect TE002, then restore it and check the diagnostic clears. |
| Owned records | The CLI rejected mixed fixed-array and List fields with LE900. The editor missed it. | [CLI and editor tests](../../crates/memobits-cli/tests/lsp.rs) cover this refusal, a valid alternative and an unsupported tuple-owner transfer. [Revision tests](../../crates/memobits-compiler/tests/snapshot.rs) check edits. These checks do not replace a full build. |
| Artifact readers | [Independent versions](../compatibility.md#independent-versions) for headers, locators and locks (2), package and entry (12), bundles and native provider (1), Component host (1.0.0) | Keep these versions unchanged. Reject unsupported data before execution. Preserve each complete output directory and tool pair for recovery. |

For a local rehearsal, set `candidate` and `previous` to absolute directories
containing matching light-profile pairs. Run from the checkout root.

```sh
python3 -B benchmarks/development/verify/run.py --mode light --bin "$candidate" --compat --previous-bin "$previous"
```

Repeat with two default pairs and `--mode default`. The [rehearsal](../../benchmarks/development/verify/README.md#compatibility-rehearsal)
runs the older writer against the newer runtime and the reverse using the
current example sources. Separately retain prior published sources, binary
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
