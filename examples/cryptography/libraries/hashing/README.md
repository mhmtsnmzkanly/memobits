# Streaming hashes

This source package accepts raw bytes and UTF-8 text without host calls.
It retains the final input block and fixed-size algorithm state, so the
original SHA-256 example's 119-byte limit no longer applies.
The [hash application](../../apps/hash/README.md) reads binary stdin or text.

From another project in `examples/cryptography/apps`, add this dependency.

```toml
[dependencies.hashing]
type = "source"
path = "../../libraries/hashing"
import = []
memory = "internal"
```

Import the module to activate the public extensions. Both calls below return
a `List<u8>` containing the raw SHA-256 digest of the three bytes `abc`.

```text
use hashing;
use hashing::{Algorithm, Hasher};

fn example() {
    let abc: List<u8> = [97, 98, 99];
    let direct := hashing::sha256(abc.borrow());
    var state := Hasher::new(Algorithm::Sha256);
    state.update_text("a");
    let tail: array<u8, 3> = [98, 99, 0];
    state.update_prefix(tail.borrow(), 2);
    let streamed := state.finish();
    loop i in 0u32..32 { assert(direct[i] == streamed[i]); }
}
```

Use `hashing::hash(algorithm, input.borrow())` for any algorithm, or feed
successive borrowed byte Lists to `state.update(bytes.borrow())`. The prefix
length passed to `update_prefix` must fit the supplied array. Empty updates
are allowed. `finish()` consumes the state. For SHAKE and BLAKE3,
`finish_xof(length)` returns `Some(bytes)` of the requested byte count.
It returns `None` for fixed-output algorithms. Budget the result allocation
before requesting a large output. Use `algorithm.size()` for the default size.

| Algorithm variants | Default bytes |
| --- | --- |
| Sha224, Sha256, Sha384, Sha512 | 28, 32, 48, 64 |
| Sha512_224, Sha512_256 | 28, 32 |
| Sha3_224, Sha3_256, Sha3_384, Sha3_512 | 28, 32, 48, 64 |
| Shake128, Shake256 | 32, 64 |
| Blake2s, Blake2b, Blake3 | 32, 64, 32 |
| LegacyMd5, LegacySha1 | 16, 20 |

The state has a checked 64-bit byte counter. For MD5, SHA-1, SHA-224 and
SHA-256, the encoded bit count also has to fit in 64 bits. BLAKE2 uses the
unkeyed sequential mode. BLAKE3 keeps at most 54 subtree levels.
This example has no key handling or security certification. Use the legacy
digests only for compatibility with existing data.

## Tests

Run from the repository root.

```sh
mb test --project examples/cryptography/libraries/hashing/project.toml
```

```text
test result: ok. 31 passed; 0 failed; 0 filtered out
```

[Vectors](src/vectors.mb) cover empty input, UTF-8 across the former
limit, split binary data, padding boundaries and variable-length output.
The SHA families follow [FIPS 180-4](https://csrc.nist.gov/pubs/fips/180-4/upd1/final)
and [FIPS 202](https://csrc.nist.gov/pubs/fips/202/final).
See [RFC 7693](https://www.rfc-editor.org/rfc/rfc7693.html) for BLAKE2
and [RFC 1321](https://www.rfc-editor.org/rfc/rfc1321.html) for MD5.
Non-BLAKE3 binary answers were generated independently with Python
`hashlib`. BLAKE3 answers come from the
[official test vectors](https://github.com/BLAKE3-team/BLAKE3/blob/master/test_vectors/test_vectors.json).
