# Byte encodings

The [encode CLI](../../apps/encode/README.md) imports this source package with internal memory.
Call `encode(data.borrow(), format)` on a `List<u8>` to get ASCII bytes.
`decode(data.borrow(), format)` returns `List<u8>?`. Invalid input returns
`None` without exposing a partial result. An empty list is valid in every format.

| Format | Alphabet and policy |
| --- | --- |
| `Hex` | Emit lowercase. Accept either case, two digits per byte. |
| `Base32` | RFC 4648 uppercase with required padding. |
| `Base58` | Bitcoin alphabet, one leading `1` per zero byte. No version or checksum. |
| `Base64` | RFC 4648 standard alphabet with required padding. |
| `Base64Url` | URL-safe alphabet with no padding. |

The [codec](src/codec.mb) rejects whitespace, misplaced padding and nonzero spare bits.
Base58 uses quadratic whole-number conversion. Bound untrusted inputs before calling it.
The other formats process complete buffers in linear time. All return newly allocated lists.
The [fixed-buffer Base64 example](src/base64.mb) remains a separate portability fixture.

## Tests

Run from the repository root. Tests include RFC 4648 examples, Base58 leading
zeroes, malformed encodings, every byte value and the fixed-buffer checks.

```sh
mb test --project examples/cryptography/libraries/encoding/project.toml
```

```text
test result: ok. 12 passed; 0 failed; 0 filtered out
```
