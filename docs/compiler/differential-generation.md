# Bounded differential generation

The generated differential tests use 32 deterministic seeds across four
program structures. They exercise tuple ownership and closures, borrowed
nested Box matches, list moves and early returns, and guarded matches.
Expected results are calculated independently in Rust for each seed.

`memobits-wasm` tests parse and lower each program, validate IR, check
ownership, compile and validate Core Wasm, and execute it with Wasmi.
They also reject 48 malformed, mistyped or moved-owner programs and parse
138 deterministic token mutations. Successfully parsed mutations are lowered
as an additional robustness check.

`memobits-cli` builds the same cases together with baseline and optimized
Core settings. Each case is checked against its own expected result, and
the entry returns a negative seed identifier on failure. The suite runs
Wasmi and also Wasmtime when the CLI's `wasmtime` feature is enabled.

Each CLI build is repeated in a fresh process after deleting the Wasm
and JSON outputs. Both files must match byte for byte. Separate programs
with 2, 5 and 11 live views exercise conflict selection across processes.
Their exit status and both diagnostic streams must match.
Three invalid generic templates in reverse and mixed lexical order
also check that eight separate processes emit the same TE007 diagnostics
in source order. The checker sorts failed templates by source and span,
then module and name for ties. Valid templates require no sorting.
The [search tests](../../crates/memobits-wasm/tests/list_search.rs) check
first matches, misses and repeatable emission for lists and arrays.

Run the targeted suites with

```sh
cargo test --locked -p memobits-wasm --test generated_differential
cargo test --locked -p memobits-cli --test generated_differential
```

The direct standalone lowering API does not specialize generic functions.
The generated cases use a nongeneric helper, and project-level generic
specialization has separate regression coverage. The bounded corpus is
not exhaustive fuzzing and does not establish engine parity when Wasmtime
is unavailable.
