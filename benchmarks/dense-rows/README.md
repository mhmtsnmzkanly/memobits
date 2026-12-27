# Dense Component adapter comparison

Build the same [identity function](src/main.mb) with two CLI binaries.
The input is a list of 12-byte records with three 32-bit scalar fields,
two inside a nested record. Both builds use a two-page fixed heap.

```sh
out=$(mktemp -d)
project=benchmarks/dense-rows/project.toml
"$OLD_MB" build --lib --project "$project" --output "$out/old.wasm"
"$NEW_MB" build --lib --project "$project" --output "$out/new.wasm"
node benchmarks/dense-rows/compare.cjs "$out/old.wasm" "$out/new.wasm"
```

Use trusted outputs of this fixture only. The script instantiates the two
embedded Core modules directly on V8. Each timed call allocates canonical
input, writes a sentinel to the last field, calls the real generated
adapter and guest, checks the result length and sentinel, and runs
post-return. It excludes compilation and any Component host conversion.
The [Wasmtime regression](../../crates/memobits-cli/tests/cli_cases/components.rs)
checks every field and covers padded and empty lists.

Local Node 20.20.2 sample during workspace verification. The older CLI
was built before the dense path, the newer one includes ba5a7efb.
Artifact sizes were 2,662 and 2,638 bytes. Each series contains 2,000
calls. Alternate order, discard four warmup series and take the median
of twelve series. Values are microseconds per call.

| Rows | Recursive | Bulk |
| ---: | ---: | ---: |
| 1 | 0.123 | 0.100 |
| 256 | 8.950 | 0.133 |
| 2,048 | 69.893 | 0.320 |

This small, repeatedly reused working set favors bulk copy. These numbers
do not predict throughput for mixed layouts, cold data or a complete
application.
