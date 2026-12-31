# Verify a public RSA signature

The `sign` application only implements `verify`. It calls the
[signature verification library](../../libraries/signatures/README.md)
for RSA-2048 with exponent 65537, PKCS#1 v1.5 padding and SHA-256.
No private keys are involved. This is an educational example.

From the repository root, verify Project Wycheproof's
[public case 3](https://github.com/C2SP/wycheproof/blob/main/testvectors_v1/rsa_signature_2048_sha256_test.json).
Pass the modulus and signature as 512 hex digits each. Supply the original
bytes on stdin, up to 1 MiB. The example's message is `Test` without a newline.

```sh
app=examples/cryptography/apps/sign
modulus=$(cat "$app/vectors/modulus.hex")
signature=$(cat "$app/vectors/signature.hex")
printf Test | mb run --project "$app/project.toml" --allow console,args --exit-code -- verify "$modulus" "$signature"
out=$(mktemp -d)
mb build --core --project "$app/project.toml" --output "$out/sign.wasm"
printf Test | mb run "$out/sign.wasm" --allow console,args --exit-code -- verify "$modulus" "$signature"
```

With `--exit-code`, a matching signature prints `valid` and exits 0.
A mismatch or malformed hex prints `invalid` and exits 1. Incorrect
argument count or action exits 2. A message over the limit exits 3.

## Tests

```sh
mb test --project examples/cryptography/apps/sign/project.toml --allow console
```

```text
test result: ok. 2 passed; 0 failed; 0 filtered out
```

## Expected output

Without an argument grant, the host hides all user arguments. The program
then shows only the included example and returns status 2 under
`--exit-code`. Only an explicit `verify` command with the required grants
can return a successful verification status.

```sh
mb run --project examples/cryptography/apps/sign/project.toml --allow console
```

```text
Demo only. The published signature for Test is valid.
Result: Ok(i32(2))
```
