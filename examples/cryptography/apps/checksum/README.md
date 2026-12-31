# Checksum CLI

Read raw stdin through EOF and print ten fixed-width lowercase hex values.
The [checksums library](../../libraries/checksums/README.md) uses seed zero
for this demo's MurmurHash3 and xxHash calls. The CLI buffers at most 1 MiB.
Excess input returns 3. Newlines count as data.

From the repository root, the second command checks the CRC-32 reference
value `cbf43926` alongside the other algorithms.

```sh
p=examples/cryptography/apps/checksum/project.toml
mb run --project "$p" --allow console </dev/null
printf 123456789 | mb run --project "$p" --allow console
```

## Tests

```sh
mb test --project examples/cryptography/apps/checksum/project.toml --allow console
```

```text
test result: ok. 1 passed; 0 failed; 0 filtered out
```

## Expected output

Empty stdin gives

```text
crc32 00000000
crc32c 00000000
crc64 0000000000000000
adler32 00000001
fnv1a32 811c9dc5
fnv1a64 cbf29ce484222325
djb2 00001505
murmur3 00000000
xxhash32 02cc5d05
xxhash64 ef46db3751d8e999
Result: Ok(i32(0))
```
