# Fixed-packet data processing

A bounded packet reader validates the opening marker, declared payload length and closing marker. It selects the payload with a checked ByteView slice and sums the readings. The logical length is supplied separately from the six-byte buffer capacity. Empty payloads are valid; malformed and truncated packets return None.

Run from the repository root with a built `mb`.

```sh
target/debug/mb test --project examples/apps/batch-summary/project.toml
target/debug/mb run --project examples/apps/batch-summary/project.toml
target/debug/mb build --core --project examples/apps/batch-summary/project.toml --output target/batch-summary.wasm
target/debug/mb run target/batch-summary.wasm
```

## Tests

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Core runs both print

```text
Result: i32(42)
```

The project uses fixed allocation and requires no host permissions.
