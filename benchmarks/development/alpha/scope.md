# A0 candidate operations

This [developer alpha rehearsal](../../../docs/development/alpha.md#a0-candidate-and-scope)
covers Linux x86-64 GNU, a matching light or default pair and its Web SDK.
Use Playwright 1.66.1 with Chromium 161.0.8219.4 (revision 1260) across
both profiles. Set `NODE_PATH` to the absolute parent of the Playwright
package so Node can resolve it from a new temporary directory. Use the
normal Linux browser cache or an absolute `PLAYWRIGHT_BROWSERS_PATH`.
Use Python 3.9 or later and a Node version supported by that Playwright.
From the repository root, with absolute installation roots and fresh report
paths, run

```sh
python3 benchmarks/development/alpha/scope.py --bin "$light" --mode light > "$light_report"
python3 benchmarks/development/alpha/scope.py --bin "$default" --mode default > "$default_report"
```

[scope.py](scope.py) copies the trusted installed files and witness projects
to a temporary directory. Commands run there with a temporary home. No
Cargo, package installation, deployment or external test endpoint is needed.
The only server is the temporary loopback preview. A nonzero exit blocks
the row. Successful JSON includes tool identity, SHA-256 digests, commands
by case name, named source tests, runtime versions and the browser pin.
Require identical browser records in the two reports. Chromium must match
the version in Playwright's bundled browser manifest. Record the specific
Playwright package version with the candidate before comparing it with a
later run.

## Operation map

IDs refer to the [inventory](../../../docs/language/feature-inventory.md).
Only the named operations are proposed. Passing a larger suite incidentally
does not add its other operations to this list. The
[contract driver](../contracts/run.py) checks its own exit codes, outputs,
diagnostic codes and spans inside the `contracts` case.

| Candidate operation and inventory link by ID | Success witness | Refusal or boundary |
| --- | --- | --- |
| Identify installed engines, ENG-04 | Both version reports match, Wasmi in both profiles and Wasmtime in default | Contracts reject an unknown engine and light rejects Wasmtime |
| Project, source and isolated tests, PKG-01, TOOL-01, USE-01 | Guide returns Ok(42), contracts run four source and compiled tests and a filter | Deliberate failed assertion has a pinned span and failing exit |
| Checked addition, NUM-01, ENG-05 | Contracts check 200 + 55 at u8 width | 200 + 56 returns absence, invalid constant LE001 and dynamic overflow RE007 |
| Real powers, PORTABLE-07 | Portable power precision test checks a near-one base with a large exponent | A negative base with fractional exponent returns NaN |
| Fixed decimal and decimal input, PORTABLE-09, PORTABLE-10 | Portable nearest-even and scan tests | Bounds and incomplete ASCII input tests |
| Moves, shared mutation, explicit disposal, OWN-01, OWN-03, OWN-06 | Contract owner recovery and guide explicit drop | Invalid move BE001 and conflicting loan BE005 |
| Fallible List reserve, COL-03, COL-09, ENG-03 | Contracts allocate a fixed-pool List and push 42 | Failed reserve preserves value, length and capacity |
| KeyMap, COL-11 | Guide replaces a value under equal key identity and takes the owned pair | Membership after removal is false |
| [Owned tasks](../../../docs/language/feature-inventory.md#asynchronous-tasks), COL-16 | Guide resumes yielded work and child requests, portable Agenda cancels a job | Stale ticket keeps Waiting, duplicate and full schedules return rejected jobs |
| Named read and creation, HOST-05 | `named-copy` compares exact file bytes | Each missing grant fails before creation, guest paths fail even with mappings, second create cannot overwrite |
| Console and Core runner, HOST-02, HOST-03, ENG-04 | Contracts compare granted console output and standalone Core results | Required console denied without grant |
| Component application, ABI-03 | Both profiles emit main WIT, default executes the Component | Light readers refuse before execution |
| Source debugging, TOOL-09 | Stop at main line 4, report memory, step and complete | Missing line 999 rejected |
| Optimized Core build with split debug data and size inspection, TOOL-02, ENG-07, ENG-05 | Standalone runner returns Ok(42) with sidecar, JSON total equals file length | Corrupt sidecar checksum and malformed Wasm rejected |
| Local Web Worker, UI and IndexedDB, HOST-12 | [Dispatch Desk](../dispatch-desk/check.cjs) builds, serves, stores and reloads offline | Aborted save retries without losing a ticket, corrupt record disables editing |

Size and split data are tooling checks attached to artifact production and
diagnostics. The inventory has no separate IDs for them. Async tasks use
the inventory's prose section. Numeric samples do not replace the
[independent comparisons](../../../docs/development/numerics.md). The Web
check uses the generated shell. The [restoration drill](restore.md) separately
covers page and Worker SDK sessions.

## Decision boundary

Archive hashes, source revision when absent from the tool, build flags,
dependency lock and licensing review must accompany these installed-file
reports in the candidate record. The project owner must name the scope,
licensing, maintenance and reporting contacts before distribution. This
matrix grants no release approval or ABI guarantee. Other targets, browsers,
arbitrary host imports, remote services, editor integrations and operations
outside the table remain unverified here.

## Match the installed bytes

Build with the [release packager](../../../.github/scripts/package-tools.py)
using the candidate commit in `MEMOBITS_REVISION` and `--revision`.
Use `cargo build --release --locked -p memobits-cli -p memobits-runner` for
default and add `--no-default-features` for light. Package each build before
switching profiles. Keep the archives and their checksum files together.
With Python 3.11 or later, place the two reports above in a single directory
under the names `scope-default.json` and `scope-light.json` and run

```sh
python3 benchmarks/development/alpha/candidate.py --archives "$archives" \
    --reports "$reports" --revision "$revision" > "$reports/candidate.json"
```

This checks that both operation reports use the same inputs, SDK and
browser and that every installed file matches the named ZIP. It records
the source lockfile and pinned dependency versions. The revision comes from
the builder. Neither the reports nor the checksums authenticate a publisher.
