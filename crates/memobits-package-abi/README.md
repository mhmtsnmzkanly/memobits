# Version 12 ABI fixtures

The [package tests](src/tests.rs) pin the compact JSON bytes for an owned
`api::Batch` parameter. Its 16-byte record has alignment 4, an i32 at
offset 0 and a List of u8 at offset 4. The List descriptor holds three
little-endian 32-bit words for the data address, element count and
allocation address. A mock guest verifies that cleanup rejects inadequate
capacity before release, then releases a valid allocation once and clears
the record.

The [entry tests](../memobits-entry-abi/src/tests.rs) pin a separate
13-byte metadata header for an optional i32 with an eight-byte result cell.
Both suites check encoding and decoding against handwritten bytes and
reject every proper prefix and version mutations to 11 and 13.

Run both suites from the repository root.

```sh
cargo test --locked -p memobits-entry-abi -p memobits-package-abi frozen_v12
```

The version mutations exercise rejection by the current reader. They
do not establish interoperability with historical or future toolchains.
The mock cleanup check covers the transport implementation in this crate.
It does not execute a compiled guest allocator.
