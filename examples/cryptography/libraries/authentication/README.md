# HMAC and HKDF with SHA-256

Use only public test vectors. This educational code has no constant-time
guarantee or secure erasure. It requires no host grants and inherits the
allocator policy of the caller.
The [implementation](src/mac.mb) uses [hashing](../hashing/) as an internal
source dependency. It streams both HMAC passes through the dedicated
`Sha256` state and writes the inner digest into a fixed 32-byte array.
The [CLI demo](../../apps/authenticate/) imports this
package.

Use the internal source dependency in the [demo manifest](../../apps/authenticate/project.toml).
The binary library ABI rejects the borrowed parameters of the optional
HKDF result with LE900.

- `HmacSha256::new(key)` accepts a borrowed byte List. Call `update` with
  borrowed chunks and consume the state with `finish()` to obtain a 32-byte
  List. `hmac_sha256(key, message)` handles a single chunk.
- `verify_sha256(key, message, tag)` accepts only a complete tag. For a
  32-byte input the source loop compares every byte.
- `hkdf_sha256(ikm, salt, info, length)` extracts and expands key material.
  It returns `None` above 8160 bytes, the [RFC 5869](https://www.rfc-editor.org/rfc/rfc5869.html#section-2.3)
  limit. A zero-length request returns an empty List. The caller must budget
  space for output and intermediate allocations.

[Tests](src/main.mb) cover [RFC 4231](https://www.rfc-editor.org/rfc/rfc4231.html#section-4)
cases 1 and 6, split input, invalid tags, the [RFC 5869 first vector](https://www.rfc-editor.org/rfc/rfc5869.html#appendix-A.1)
and the block counter limit. The entry checks the first HMAC vector and
returns the tag length.

## Tests

Run from the repository root with `mb` on PATH.

```sh
p=examples/cryptography/libraries/authentication/project.toml
out=$(mktemp -d)
mb test --project "$p"
mb run --project "$p"
mb build --core --project "$p" --output "$out/core.wasm"
mb run "$out/core.wasm"
mb run --engine wasmtime "$out/core.wasm"
mb build --project "$p" --output "$out/component.wasm"
mb run "$out/component.wasm"
```

```text
test result: ok. 5 passed; 0 failed; 0 filtered out
```

## Expected output

```text
Result: Ok(i32(32))
```
