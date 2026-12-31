# Password derivation demo

The [CLI](src/main.mb) uses [password](../../libraries/password/) and
[encoding](../../libraries/encoding/) to reproduce the first PBKDF2 vector
in [RFC 7914 section 11](https://www.rfc-editor.org/rfc/rfc7914.html#section-11).
It takes no input. The single iteration is a test parameter. Keep real
passwords out of the example. The code offers no secure erasure or password
storage policy.

## Tests

Run from the repository root with `mb` on PATH.

```sh
p=examples/cryptography/apps/password/project.toml
out=$(mktemp -d)
mb test --project "$p" --allow console
mb run --project "$p" --allow console
mb build --core --project "$p" --output "$out/core.wasm"
mb run "$out/core.wasm" --allow console
mb run --engine wasmtime "$out/core.wasm" --allow console
mb build --project "$p" --output "$out/component.wasm"
mb run "$out/component.wasm" --allow console
```

```text
test result: ok. 2 passed; 0 failed; 0 filtered out
```

## Expected output

```text
55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc49ca9cccf179b645991664b39d77ef317c71b845b1e30bd509112041d3a19783
Result: Ok(i32(0))
```
