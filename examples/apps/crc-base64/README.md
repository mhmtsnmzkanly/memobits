# crc-base64

Zero-allocation CRC-32 + Base64 + hex helpers (`[host.cli] allocator = "fixed"`).

[Hex decoding](src/hex.mb) matches inclusive ASCII ranges for digits,
uppercase letters and lowercase letters. The tests cover both alphabets
and the punctuation immediately outside each range.

Features exercised: 256-entry `const` u32 table, `const` Base64 alphabet, numeric
suffixes (`0xFF_u8`, `0u32..16`), `write_str`/`write_scalar`, `T ! E` with a derived error,
`is_err`, `[val; N]` buffers. The CRC check value `0xCBF43926` and the RFC 4648 vectors are asserted.

Each 64-byte output buffer holds at most 48 input bytes after encoding.
The encoder returns `CodecError` for longer inputs. The decoder checks the
input length before indexing and accepts padding only at the end of the
last quartet. Nonzero unused bits in the final sextet are rejected.
The decoder stages up to 48 decoded bytes in a local 64-byte array,
then copies only the valid prefix. The destination stays unchanged on
failure. Stepped ranges process groups of three or four bytes.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/crc-base64/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/crc-base64/project.toml
cargo run -p memobits-cli -- run examples/apps/crc-base64/target/cli/crc-base64.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/crc-base64/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 13 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
check: crc32=0xcbf43926 base64=MTIzNDU2Nzg5
hello: crc32=0x7159f5f6 base64=SGVsbG8sIE1lbW9iaXRzIQ==
fox: crc32=0xb74574de base64=VGhlIHF1aWNrIGJyb3duIGZveA==
Result: Ok(i32(0))
```
