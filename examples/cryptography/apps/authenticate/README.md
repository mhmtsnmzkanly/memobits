# Authentication demo

The [CLI](src/main.mb) computes and verifies the tag for the public message in
[RFC 4231 case 1](https://www.rfc-editor.org/rfc/rfc4231.html#section-4.2)
using [authentication](../../libraries/authentication/). It prints the tag
with [encoding](../../libraries/encoding/). The demo reads no credentials.
Use only public test data. The source has no constant-time or secure
erasure guarantee.

## Tests

Run from the repository root with `mb` on PATH.

```sh
p=examples/cryptography/apps/authenticate/project.toml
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
b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7
Result: Ok(i32(0))
```
