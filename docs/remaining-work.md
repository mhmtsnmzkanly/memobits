# Remaining work and priorities

This document is a planning guide for contributors who are new to Memobits. It
summarizes current remaining work and suggests an order. It
is not a release schedule or a promise that every open idea will be implemented.
The [roadmap](roadmap.md) records project status, the
[feature inventory](design/feature-inventory.md) describes individual features
and decisions, and the [Component Model contract](design/component-model-contract.md)
explains the external interface boundaries.

## Context

Memobits compiles programs to WebAssembly. `mb run` and `mb test` use the Wasmi
engine for development; `mb exec` uses Wasmtime to execute built artifacts.
The project can also build experimental WebAssembly Components, whose public
interfaces use WIT (WebAssembly Interface Types).

The current core Wasm and Component library boundaries support scalar
functions and library functions with owned scalar parameters and primitive
`T?`, `T ! Error` or `T ?! Error` results; the result types require primitive
payloads and exact root `Error` for both outcome forms. Components accept up to
16 scalar parameters. Application entries
can also return primitive `T?`, exactly
`(i32?)?`, `T ! Error`, and `T ?! Error` values, with the exact built-in root
`Error` for the two result forms. The CLI console capability is available as a
WIT import. These slices do not establish a stable external ABI or complete the
broader Component Model work.

## Priority and estimates

**P1** delivers an end-to-end text workflow and a runnable example that exercises
it. **P2** extends the language and interoperability where those foundations
are available. **P3** covers larger design decisions and follow-on tooling.
Within a priority, the table gives the suggested order. A confirmed correctness
defect that blocks active work can be fixed in any phase.

Existing estimates are rough working days for one developer familiar with the
repository, including tests, review, and documentation. New items are left
unestimated until their scope is defined. Independent tasks can overlap.

## P1: Text input, output, and validation

The [text guide](../examples/guide/src/text.mb) already demonstrates string
escapes, multiline raw literals, UTF-8 traversal with `next_scalar`, owned
substrings with `slice`, and read-only matching and search with `starts_with`,
`ends_with`, and `find`.
The [CSV example](../examples/apps/csv/README.md) scans embedded fixtures and
returns field spans. The host-supplied input path depends on the Component text
boundary.

| Work | Estimate | Dependencies and acceptance |
| --- | --- | --- |
| WIT `string` mapping | 8–15 days | Accept and return text through typed Component interfaces. Validate incoming UTF-8, implement canonical allocation and transfer, and verify post-return cleanup across repeated calls, invalid input, and allocation failure. |
| CSV with host-supplied input | Unestimated | The embedded fixture slice covers quoted commas, doubled quotes, empty fields, CRLF and unterminated quotes. The example documents byte lookup and lookahead patterns. Once text I/O is available, run the same scanner with host-supplied text. |
| CLI text input and output — S5-2c | Existing estimate: 3–8 days per capability | Use the Component text mapping to support reading from standard input and writing text with a declared CLI host capability. Test EOF, preservation of line endings, and invalid UTF-8, with explicit behavior for each. Verify source, core Wasm, and Component execution wherever the host contract supports them. Consider file access separately as a later host capability. |

## P2: Text processing and interoperability

| Work | Estimate | Dependencies and acceptance |
| --- | --- | --- |
| Delimiter-based text splitting | Unestimated | Build on `starts_with` and `find`. Specify empty delimiters, empty fields, and whether results are byte ranges or owned text. Exercise multibyte inputs and use the CSV example to identify routines worth sharing. |
| Regex example expansion | Unestimated | Extend the [ASCII Thompson NFA example](../examples/apps/regex/README.md) with multiple ranges in one class, pattern escapes, and substring search with start and end byte offsets. Define which match wins when several are possible. Preserve bounded execution and test nullable patterns, competing matches, and capacity errors. This work can proceed independently of the Component boundary. |
| Text accumulation API | Unestimated | Support efficient construction from many pieces using a growable buffer. Specify ownership, valid UTF-8, and allocation failure behavior. Check that repeated appends avoid copying the complete prefix on every step and that storage is reclaimed. CSV output is a candidate consumer. |
| WIT lists and other aggregates | 15–30 days | Build on the allocation and cleanup contract established for WIT strings. Ship mappings separately. Lists need allocation and cleanup, records and variants need visibility and type identity rules, and fixed arrays need to preserve length. |
| Additional outcome and error forms | 5–12 days | Support Unit success payloads and preserve derived Error fields and identity across the Component boundary. Define the external representation and naming, and verify preservation of derived error identity and fields. |
| Local package dependencies — S5-3 | 15–30 days | Define package identity, artifact layout, and interface compatibility before linking source packages and local Wasm dependencies. Verify selected public imports, cycle rejection, and interface mismatches. |

## P3: Ownership design, distribution, and tooling

| Work | Estimate | Dependencies and acceptance |
| --- | --- | --- |
| Borrowed substring views | Unestimated | Define a read-only, zero-copy view of a checked UTF-8 byte range. Verify that views cannot outlive their source, respect move and mutation rules, and leave existing owned `slice` behavior available. The initial text search and splitting APIs can use owned results or offsets. |
| Package distribution and reproducibility | 10–25 days | Depends on local package dependencies. Define identity, versions, hashes, the lock and update flow, and transitive policy for separate or bundled dependencies. Remote fetching remains deferred. |
| Language Server Protocol (LSP) — S5-4 | 10–20 days for a bounded initial version | Define transport, project behavior, and whether incremental analysis is in scope. Start with diagnostics, go-to-definition, and basic completion. |
| Other WIT host capabilities — S5-2c | 3–8 days per capability | Choose capabilities from concrete applications, including file access if needed. Each needs a contract, host implementation, import validation, and tests for supported execution modes. |
| Known language and ownership gaps | 1–8 days per slice | Prioritize user-visible failures such as whole `share fn` parameter reassignment, moving owner fields, certain nested `Box` patterns, and the `array<string, N>` field IR failure. Verify move, loan, and cleanup behavior for each fix. |
| Language ergonomics and tooling | 2–10 days per slice | Consider explicit generic call arguments, more patterns and numeric helpers, interpolation formats, and formatter line breaking. Define behavior before implementation. |

## Decisions and verification that apply across slices

- Keep unresolved representations gated. Fixed-length arrays, recursive values,
  functions, and borrowed/shared references need explicit external contracts;
  WIT resources are not automatically equivalent to Memobits ownership or loans.
- Preserve existing behavior when extending an ABI. Compare source, core Wasm,
  and Component execution where all three apply, including failure and cleanup
  paths. Engine parity applies to the supported artifact scope, not every possible
  WebAssembly proposal.
- When changing a supported language feature, update and run the executable guide
  in `examples/guide/` as required by [AGENTS.md](../AGENTS.md). Record actual
  test results rather than treating an older count as current evidence.
- Keep the existing bounded console integration distinct from additional WIT host
  capabilities. Broader WASI support is not implied by that integration.
