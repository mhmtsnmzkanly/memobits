# Fixed-memory hashing

Compare four digests of `abc` in one run. [Checksums](src/checksums.mb)
computes FNV-1a, DJB2 and Adler-32 together over a const-generic byte
buffer. The caller supplies a logical length within capacity. The first
two use explicit wrapping arithmetic. Adler-32 reduces modulo 65521.
[SHA-256](src/sha.mb) uses checked big-endian cursors to write the length
and read block words. All four results use the same [hex digits](src/hex.mb) without heap allocation.

The SHA-256 function uses fixed arrays for UTF-8 strings of up to 119 bytes
(one or two 64-byte blocks, fixed 128-byte buffer; longer input is rejected).

Features exercised: `u32::rotate_right/rotate_left`, `wrapping_add`, const `u32` arrays
(K and H0), numeric suffixes, `u64` length encoding, type aliases for arrays,
`write_str`/`write_scalar`. Tests cover the NIST vectors (empty, `abc`, two-block),
the fox strings and the 55/56/64-byte padding boundaries. A UTF-8 test checks 119 bytes and verifies that refusal at 120 leaves the digest intact.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/hashing/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/hashing/project.toml
cargo run -p memobits-cli -- run examples/apps/hashing/target/cli/hashing.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/hashing/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 17 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
abc (FNV-1a, DJB2, Adler-32): 1a47e90b, 0b885c8b, 024d0127
empty: e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
abc: ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
nist: 248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1
Result: Ok(i32(0))
```
