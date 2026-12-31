# Non-cryptographic checksums

The [checksum CLI](../../apps/checksum/README.md) imports this source package
with internal memory. Each function takes a borrowed `List<u8>`. These checks
can catch accidental corruption. Use a separate authentication scheme for adversarial input.

| Function | Variant and return type |
| --- | --- |
| `crc32`, `crc32c` | IEEE and Castagnoli, reflected, initial and final XOR all ones, `u32` |
| `crc64` | ECMA-182, non-reflected, zero initial and final XOR, `u64` |
| `adler32`, `djb2` | Adler modulus 65521 and additive DJB2 starting at 5381, `u32` |
| `fnv1a32`, `fnv1a64` | FNV-1a with standard offset bases, `u32` and `u64` |
| `murmur3` | MurmurHash3 x86_32, additional `u32` seed, returns `u32` |
| `xxhash32`, `xxhash64` | Classic XXH32 and XXH64, additional seed and result of the corresponding width |

For incremental IEEE CRC, start with `0u32` and call
`crc32_update(previous, chunk.borrow())` on each chunk. Each return value
is already finalized. The other functions consume a complete buffer in one call.
See [checksum routines](src/sums.mb) and [xxHash](src/xx.mb).
The [array example](src/checksums.mb) also checks logical prefixes of fixed buffers.

## Tests

From the repository root, run the CRC check string, seeded and unseeded xxHash
vectors checked with libxxhash, MurmurHash3 and fixed-buffer regression tests.

```sh
mb test --project examples/cryptography/libraries/checksums/project.toml
```

```text
test result: ok. 11 passed; 0 failed; 0 filtered out
```
