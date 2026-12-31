# Cryptography examples

These examples pair host-independent Memobits source packages with small CLI
consumers. Use public data to study the algorithms and check interoperability.
The code has no security audit, verified constant-time execution, secure
erasure or secret storage. Keep real credentials and private keys out of the
examples.

## Try the CLI

Run from the repository root with `mb` on PATH. The first pipeline decodes
Base64 bytes and hashes the recovered message. The second prints ten
checksums for the standard nine-byte CRC input.

```sh
apps=examples/cryptography/apps
printf 'YWJj' | mb run --project "$apps/encode/project.toml" --allow console,args --exit-code -- decode base64 |
    mb run --project "$apps/hash/project.toml" --allow console,args --exit-code -- sha256
printf '123456789' | mb run --project "$apps/checksum/project.toml" --allow console --exit-code
```

The first digest starts with `ba7816bf`. The CRC-32 line reads `crc32 cbf43926`.
Use `--exit-code` to keep the runner's result line out of a byte stream.
Grant `args` to pass tokens after `--`. Each app README also shows the
console-only invocation and expected output.

## Packages and limits

| Library | Consumer | Behavior |
| --- | --- | --- |
| [Encoding](libraries/encoding/README.md) | [encode](apps/encode/README.md) | Hex, Base32, Base58, Base64 and unpadded Base64url. The CLI buffers up to 1 MiB, or 4096 bytes for Base58. |
| [Checksums](libraries/checksums/README.md) | [checksum](apps/checksum/README.md) | CRC-32, CRC-32C, CRC-64, Adler-32, FNV-1a, DJB2, MurmurHash3 and xxHash. The CLI buffers 1 MiB. The library supports incremental IEEE CRC-32. |
| [Hashing](libraries/hashing/README.md) | [hash](apps/hash/README.md) | Stream stdin in 4096-byte chunks or pass a text argument. Includes SHA-2, SHA-3, SHAKE, BLAKE2 and BLAKE3. MD5 and SHA-1 are compatibility modes. |
| [Authentication](libraries/authentication/README.md) | [authenticate](apps/authenticate/README.md) | HMAC-SHA-256 and HKDF-SHA-256. The CLI computes and verifies a public HMAC vector. |
| [Password derivation](libraries/password/README.md) | [password](apps/password/README.md) | PBKDF2-HMAC-SHA-256. Small iteration counts reproduce published vectors. |
| [Random generators](libraries/random/README.md) | [random](apps/random/README.md) | Seeded Xorshift32, SplitMix64 and PCG32 are reproducible and unsuitable for secrets. An optional `random` grant adds a separate host sample. |
| [Encryption](libraries/encryption/README.md) | [encrypt](apps/encrypt/README.md) | ChaCha20-Poly1305 with a 12-byte nonce. The demo checks a fixed round trip and rejects a changed tag. Callers must ensure nonce uniqueness per key. |
| [Signature verification](libraries/signatures/README.md) | [sign](apps/sign/README.md) | Public RSA-2048 PKCS#1 v1.5 verification with SHA-256 and exponent 65537. The CLI accepts up to 1 MiB of message data. No key generation or signing. |

Encoding preserves data in another representation. Checksums detect accidental
changes. Only the authentication and authenticated-encryption examples use a
shared secret to check integrity. The signature example uses a public key.

## Reuse a package

Follow a consumer's [manifest](apps/encode/project.toml) and import the
library as an internal source dependency. Adjust the relative path for
your project. The [package rules](../../docs/language/package-dependencies.md)
describe imports and memory placement. Build the consuming app to get a
standalone Core artifact. The binary library ABI restricts some signatures.
For example, `mb check --lib` reports LE900 for the encoding package because
its decoder borrows a byte list and returns an optional list.

These examples use the existing
[standard operations](../../docs/language/builtins-and-stdlib.md) for byte
lists, fixed arrays, checked and wrapping arithmetic, shifts and rotations.
The consumers handle host grants and I/O. No compiler extension is required.

The authentication package reuses the streaming hash state. Password
derivation calls authentication. The signature verifier calls hashing.
Consumers share encoding routines for byte presentation and parsing.
The former `crc-base64`, `hashing` and `prng-harness` programs now live in
these packages, with fixed-buffer and seeded regression tests retained.

## Source and binary consumers

Use internal source for the full API, including extension methods. To
compare a 4,097-byte checksum input and public signature verification on
Wasmi and Wasmtime, run this from the repository root with a default
`mb` build on PATH.

```sh
python3 examples/cryptography/benchmarks/packages.py
```

The probe uses internal source, isolated source and a separately built Core
library. It checks identical output and prints bundled Core sizes. For
`sign`, only the signatures dependency changes placement. Encoding stays
internal.

| Package | Current Core library boundary |
| --- | --- |
| Checksums, signatures | Both consumers pass the three placement checks. |
| Hashing | The free functions pass `mb check --lib`. Use internal source for the streaming types and their methods. |
| Authentication, encoding, encryption, password | Some exports take borrowed inputs and return an optional list. The outcome adapter requires owned scalar parameters and does not transport optional lists. |
| Random | Higher-order exports use function values, which have no external function ABI. |

Check a manifest with `mb check --lib --project PATH` before choosing
isolation. A Component application built with internal source dependencies
can still use those APIs. See [package transfers](../../docs/language/package-dependencies.md#calls-across-isolated-memories).

## Verify

Consumer tests exclude dependency tests. Run both groups from the repository
root. Each README gives the expected summary. See the [measurement guide](benchmarks/README.md)
for independent references, historical comparisons and browser runs.

```sh
for project in examples/cryptography/libraries/*/project.toml; do
    mb test --project "$project" || exit 1
done
for project in examples/cryptography/apps/*/project.toml; do
    mb test --project "$project" --allow console || exit 1
done
```
