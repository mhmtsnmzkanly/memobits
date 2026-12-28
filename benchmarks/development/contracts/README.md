# Proposed beta behavior checks

Keep this whole directory with the candidate under review. The sources,
manifests and expected outcomes in `run.py` form one independent baseline for
the proposed stable rows of `docs/development/beta.md`. They sample behavior
before 1.0. They establish no support policy, ABI or artifact compatibility
guarantee.

## Rehearsal

Use Python 3.9 or later and a directory containing the extracted `mb` and
`mb-runtime` executables (with `.exe` on Windows). From this directory,
supply the matching pair for each profile.

```sh
python3 -B run.py --mode default --bin "/path/to/default pair"
python3 -B run.py --mode light --bin "/path/to/light pair"
```

The runner copies the tools and fixtures to a temporary path containing
spaces. It works offline, outside a checkout, without Git, Cargo or third-party
Python packages. No project is discovered from the caller's directory.
It checks each tool's reported name, profile and engines and compares all
other JSON version fields across the pair. The runner does not authenticate binaries.

| Probe | Observed contract |
| --- | --- |
| `values.mb` | A moved heap string retains a supplementary scalar. Its UTF-8 byte count contributes to `Ok(42)`. Continuation and end offsets return absence. Checked addition reaches 255 and refuses 256. |
| One fixed heap page | Failed reserve preserves capacity and contents. Failed growth returns a nested List intact. After temporary allocations drop, retry moves it into the original List. |
| `move.mb`, `loan.mb`, `constant.mb` | Check exits 1 with BE001, BE005 or LE001 and the recorded source locations and caret widths, including the loan notes. |
| `overflow.mb` | Dynamic overflow exits 1. Source and Core through `mb` report RE007 with a span. The standalone runtime reports the reason and source location. |
| `console.mb` | A required grant is missing. Source and standalone Core exit 1 with empty stdout. Explicit permission produces the host write and return value. |
| Tests and build | Four source tests also pass from built tests. A filter selects one. A deliberate failed assertion exits 1 with its location and summary. Builds produce Wasm and JSON companions. |
| Component | The default build includes a WIT main export. Both tools execute the Component on default and refuse it on light. Explicit Core output has no WIT companion. |
| Engine selection | The same Core files run under Wasmi and, for default, Wasmtime. An unknown engine fails. Light refuses explicit Wasmtime. |

The allocation probes adapt the fixed-list example and the owner composition
refusal fixture. The console probe adapts the host-capability example. All
inputs live here so later edits to those projects cannot update the baseline.

## Check the checker

Copy the directory to a scratch location. In the copy of `cases/values.mb`,
change `Ok(6 * moved.len() as i32)` to `Ok(5 * moved.len() as i32)`.
Repeat the matching command. Expect exit 1 and a stdout mismatch showing
42 expected and 35 received. Delete the scratch copy.

For upgrades, run the same saved directory against both tool pairs. Review
differences before changing any expectation. Record the reason and migration
path for a necessary correction. Retain the previous suite with its binaries.
