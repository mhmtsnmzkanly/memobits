# Stock ledger

A warehouse tracks unit counts for at most three distinct SKUs. Receipts add
units, shipments remove them, and transfers move units between SKUs. Zero
balances retain their SKU slot. Quantities must be positive and balances must
fit in an i32. A rejected transaction leaves all balances unchanged.

The example uses the Core `IntMap<i32>` with a fixed one-page heap. The SKU
limit is a business rule independent of the heap limit. A new destination is
inserted before the source is changed, so an allocation refusal leaves the
source intact. Scoped `read` and `update` distinguish a missing SKU from
a rejected arithmetic operation. Updates to existing balances need no new
storage. A helper lends the map to count its entries, since calling
`len` directly on a field is currently unsupported.

Run from the repository root.

```sh
mb test --project examples/apps/stock-ledger/project.toml
mb run --project examples/apps/stock-ledger/project.toml
artifact_dir=$(mktemp -d)
mb build --core --project examples/apps/stock-ledger/project.toml --output "$artifact_dir/stock.wasm"
mb run "$artifact_dir/stock.wasm"
mb run "$artifact_dir/stock.wasm" --engine wasmtime
mb build --project examples/apps/stock-ledger/project.toml --output "$artifact_dir/component.wasm"
mb run "$artifact_dir/component.wasm"
```

## Tests

```text
test result: ok. 6 passed; 0 failed; 0 filtered out
```

## Expected output

```text
Result: i32(42)
```

The demonstration receives 50 units, transfers five between SKUs and ships
eight. The returned value is the total remaining stock. Tests cover invalid
transactions, full SKU slots, checked overflow and a refused reservation.
The reservation test uses a local map because a mutable reservation on a
record field is currently unsupported.
