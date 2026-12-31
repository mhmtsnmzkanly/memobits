# PBKDF2 with HMAC-SHA-256

This [source package](src/derive.mb) depends on [authentication](../authentication/).
The HMAC implementation uses the [dedicated SHA-256 state](../hashing/src/sha.mb).
Its [CLI demo](../../apps/password/) uses published input only. The code is
for compatibility testing. It provides no secure erasure, secret input
handling or password storage policy. The tiny iteration counts in the
examples are test parameters.

`pbkdf2_sha256(password, salt, iterations, length)` borrows two byte Lists
and returns an optional owned List. Zero iterations, zero length or a
refused initial reservation return `None`. The caller controls the work
factor and requested bytes. Budget fuel for every iteration of every
32-byte output block and leave heap space for intermediate HMAC results.
Exhaustion during computation can trap. See the
[derivation procedure](https://www.rfc-editor.org/rfc/rfc8018.html#section-5.2).

Import this package as an internal source dependency as shown in the
[demo manifest](../../apps/password/project.toml). The binary library ABI
rejects the borrowed parameters of this optional result with LE900.

The entry checks the first [RFC 7914 section 11](https://www.rfc-editor.org/rfc/rfc7914.html#section-11)
vector and returns its output length. [Additional checks](src/main.mb)
cover multiple iterations, a partial final block, zero bytes in both inputs
and invalid parameters.

## Tests

Run from the repository root with `mb` on PATH.

```sh
p=examples/cryptography/libraries/password/project.toml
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
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

```text
Result: Ok(i32(64))
```
