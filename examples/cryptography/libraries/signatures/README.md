# RSA signature verification

This **verification-only** example implements
[RSASSA-PKCS1-v1_5](https://www.rfc-editor.org/rfc/rfc8017.html#section-8.2)
with a 2048-bit modulus, public exponent 65537 and SHA-256. It never loads
a private key. Its variable-time arithmetic operates on public data.
This teaching example has had no independent security audit.

The [sign CLI](../../apps/sign/README.md) imports the package. The function
`verify_rsa2048_sha256(modulus, message, signature)` borrows three
`List<u8>` values and returns a boolean. Pass unsigned big-endian byte
sequences of exactly 256 bytes for the public modulus and signature.
Pass the original message as raw bytes. The verifier checks the entire
encoded result, including the padding, DER prefix and SHA-256 digest.

The caller must supply a trusted public modulus. The verifier does not
parse certificates, validate a chain of trust or discover keys.
Other exponents, modulus sizes, padding modes and digest algorithms are
outside this profile.

## Tests

Run from the repository root.

```sh
mb test --project examples/cryptography/libraries/signatures/project.toml
```

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```

The empty-message known answer is case 1 from
[Project Wycheproof](https://github.com/C2SP/wycheproof/blob/main/testvectors_v1/rsa_signature_2048_sha256_test.json).
The CLI demonstrates case 3 with the message `Test`. Other tests check
changes to the message and signature, malformed sizes, a short or even
modulus and an out-of-range signature representative.
