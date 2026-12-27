# One-page portable collections probe

This source dependency exercises a failed reservation for 20,000 string
slots, a wrapped ring that survives a second refusal before growing,
a hash bucket read and exclusive update, pair mutation of owned labels,
a user implementation of Ranked, a UTF-16 selection and a delayed task.
All successful executions return Ok(42). The 20,000-slot refusal checks
recovery. It does not establish capacity for 20,000 elements.

Run from the repository root with the current CLI on PATH. The browser
check requires Playwright with Chromium installed and available to Node.

```sh
project=benchmarks/portable-collections/project.toml
out=$(mktemp -d)
mb run --project "$project"
mb build --core --project "$project" --output "$out/core.wasm"
mb run "$out/core.wasm"
mb run --engine wasmtime "$out/core.wasm"
mb build --project "$project" --output "$out/component.wasm"
mb run "$out/component.wasm"
node benchmarks/portable-collections/browser.cjs "$out/core.wasm"
```

The page and Worker instantiate the same compiled module separately.
Each runs 4,096 calls on one instance and checks the result and unchanged
linear memory size. The host reads the specific entry result layout for
this trusted probe only. On Chromium 161.0.8219.4 both held 18 total pages
including one heap page. The tested 46,370-byte Core artifact had SHA-256
`2af0f36d2ae5015c8c7e2855c0b8fedc5f8141d608f3797f56893f1e279aaac0`.
The Component was 46,735 bytes. Rebuilds can change these values.
