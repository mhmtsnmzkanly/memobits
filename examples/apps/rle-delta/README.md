# rle-delta

Time-series encoder and decoder combining delta / delta-of-delta residuals,
hybrid run-length encoding (`RleOp`), ZigZag + unsigned LEB128 varints, and
FNV-1a 32-bit frame checksums (`RLTS` frames).

Modules in `src/`:
- `varint.mb`: ZigZag + LEB128 varints, FNV-1a checksum, `CodecError` (`Error` with `ErrKind`).
- `rle.mb`: Hybrid repeat/literal RLE over `i64` residual streams (`encode_rle`, `decode_rle`, `inspect_ops`).
- `series.mb`: `Sample` delta / delta-of-delta framing, `List::insert`/`remove` helpers, `SegmentChain` (`Box` linked chunks), closure fold (`fold_series`), and `T ?! E` optional frame decoding.
- `main.mb`: Deterministic compression benchmark across synthetic heartbeat, counter, jittered temperature, and burst-spike series.

Features exercised: `List<T>` (`insert`, `remove`, `clear`), `Box<T>` recursive enums,
payload and unit enums with `extend`, derived `Error` with enum payload, `T ?! E`,
`is_ok`/`is_err`/`is_some`/`is_none`, closures, numeric suffixes (`0x7F_u64`, `0i64`),
`wrapping_add`/`wrapping_sub`/`wrapping_mul`, `const` array (`MAGIC`), and `write_str` with string interpolation.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/rle-delta/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/rle-delta/project.toml
cargo run -p memobits-cli -- run examples/apps/rle-delta/target/cli/rle-delta.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/rle-delta/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 12 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
heartbeat: mode=dod+rle samples=64 raw=1024B enc=25B ratio=40.9x csum=0x4cfe681f
counter: mode=dod+rle samples=48 raw=768B enc=27B ratio=28.4x csum=0x108e74b4
jitter_delta: mode=delta+rle samples=32 raw=512B enc=120B ratio=4.2x csum=0x2ede5e25
jitter_dod: mode=dod+rle samples=32 raw=512B enc=83B ratio=6.1x csum=0xb9080194
burst_spikes: mode=delta+rle samples=40 raw=640B enc=37B ratio=17.2x csum=0xf70a3693
chain: frames=4 bytes=172 recovered=184 spikes=2 empty_frame=none
Result: Ok(i32(0))
```
