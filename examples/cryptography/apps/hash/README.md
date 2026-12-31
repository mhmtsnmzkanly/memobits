# Hash a byte stream or text

This CLI imports the [hashing library](../../libraries/hashing/README.md).
With argument access, supply an algorithm followed by optional UTF-8 text.
Omit the text to stream raw stdin through a 4096-byte buffer. The command
retains all bytes, including line endings. It writes lowercase hex and a
newline. An unknown algorithm or extra argument exits with status 2 when
using `--exit-code`.

From the repository root, the following commands all hash `abc`.

```sh
project=examples/cryptography/apps/hash/project.toml
mb run --project "$project" --allow console,args --exit-code -- sha256 abc
printf abc | mb run --project "$project" --allow console,args --exit-code -- sha256
out=$(mktemp -d)
mb build --core --project "$project" --output "$out/hash.wasm"
printf abc | mb run "$out/hash.wasm" --allow console,args --exit-code -- sha256
```

Use `sha224`, `sha256`, `sha384`, `sha512`, `sha512-224`, `sha512-256`,
`sha3-224`, `sha3-256`, `sha3-384`, `sha3-512`, `shake128`, `shake256`,
`blake2s`, `blake2b` or `blake3`. SHAKE uses the library defaults of 32
and 64 output bytes respectively. For compatibility only, the application
also accepts `legacy-md5` and `legacy-sha1`. Large inputs can exhaust
the runner's fuel budget. Choose `--fuel N` for the expected input size.

## Tests

```sh
mb test --project examples/cryptography/apps/hash/project.toml --allow console
```

```text
test result: ok. 2 passed; 0 failed; 0 filtered out
```

For an independent comparison, run the offline checker with Python 3.9+
and an OpenSSL build supporting SHA-512/224 and SHA-512/256. It compiles
a temporary Core artifact and checks binary stdin, text arguments,
padding boundaries and sizes around the 4096-byte read buffer.
It uses Python `hashlib` and the [official BLAKE3 answers](https://github.com/BLAKE3-team/BLAKE3/blob/master/test_vectors/test_vectors.json)
through 102400 input bytes. It also builds the [SHA-256-only
consumer](verify_sha256.mb) with fixed memory, streams binary input
through 257-byte reads and compares 32 raw output bytes with Python
across 17 lengths.

```sh
python3 examples/cryptography/apps/hash/verify.py
```

## Expected output

Without the optional `args` grant the host hides user arguments. The
program shows this SHA-256 demonstration and returns status 2 under
`--exit-code`. A successful hash command requires argument access and
an explicit algorithm.

```sh
mb run --project examples/cryptography/apps/hash/project.toml --allow console
```

```text
empty: e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
abc: ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad
nist: 248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1
Result: Ok(i32(2))
```
