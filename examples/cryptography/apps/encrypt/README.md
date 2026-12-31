# Authenticated encryption demo

Run from the repository root. The [program](src/main.mb) seals a fixed
three-byte message, checks the recovered bytes, flips one tag bit and checks
that authentication fails. It accepts no user data or secrets. The public
example key and nonce are exclusively for this fixed test. See the
[library](../../libraries/encryption/README.md) for the API and limitations.

```sh
mb run --project examples/cryptography/apps/encrypt/project.toml --allow console
```

## Tests

```sh
mb test --project examples/cryptography/apps/encrypt/project.toml --allow console
```

```text
test result: ok. 1 passed; 0 failed; 0 filtered out
```

## Expected output

```text
ChaCha20-Poly1305 round trip passed, modified tag rejected
Result: Ok(i32(0))
```
