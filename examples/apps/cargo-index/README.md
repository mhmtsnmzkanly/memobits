# Cargo index

A port imports stock adjustments from one binary batch. Each record carries
a length-prefixed UTF-8 port name followed by a signed variable-length delta.
The importer applies explicit Turkic case folding before updating its table.
It rejects invalid text, oversized names, integer overflow and negative stock.
A record error keeps the byte offset and adds the zero-based record number
when frame storage permits. Table setup can fail before the first record.
The table is local to the import and only becomes visible on complete success.

Run from the repository root with the [portable](../../../crates/memobits-core/portable/README.md)
and [Unicode](../../../crates/memobits-core/unicode/README.md) source packages.
The example needs one fixed heap page and no host services.

```sh
mb run --project examples/apps/cargo-index/project.toml
mb test --project examples/apps/cargo-index/project.toml
```

## Expected output

İzmir receives 58 units and ships 16. Iğdır keeps its separate 6 units.

```text
Result: i32(42)
```

## Tests

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```
