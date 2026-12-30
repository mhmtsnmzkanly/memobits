# Streaming import

The guest reads raw stdin in 4096-byte blocks. A leading `[` selects a JSON
array of objects with integer `id` and `quantity` fields. Otherwise input is
numeric CSV with two columns in that order. A leading NUL byte selects binary
asset fingerprinting. The selector is excluded from the fingerprint and byte
count, so arbitrary asset bytes can follow it. IDs range from 1 to 999999 and
quantities from 0 to 999999. CSV accepts quoted numbers, LF and CRLF.
Malformed CSV records are discarded through the next line ending. JSON
rejects the entire input on a syntax or schema error. No header is expected.

The fingerprint is FNV-1a over the exact input bytes. It identifies accidental
changes and is not a cryptographic integrity check. The guest retains only
parser state, aggregate counts and a bounded input buffer. JSON token and depth
limits are 16 bytes and two containers. The input buffer and portable JSON
reader may allocate within those bounds. Progress is printed every 10000 rows.
The CLI prints its return value separately. A nonzero guest result indicates
invalid input.

```sh
printf '12,3\n7,9\n' | mb run --project examples/data/import-stream/project.toml --allow console
mb test --project examples/data/import-stream/project.toml --allow console
python3 examples/data/import-stream/verify.py --browser --loopback
```

The verification and submission scripts default to `target/debug/mb`.
Set `MEMOBITS_MB` to the absolute path of a matching installed `mb` to
use that compiler for both scripts.

For a binary asset, prepend the selector without changing the asset:

```sh
{ printf '\0'; cat synthetic.bin; } | mb run --project examples/data/import-stream/project.toml --allow console
```

The verification script generates synthetic input, checks the aggregate and
fingerprint against an independent test oracle, and compiles the same parser
sources into a capability-free Core fixture. It checks the fixture on native
Wasmi and Chromium main and Worker. Browser verification uses embedded bytes,
with no browser filesystem or console capability required. The Python harness
expects `target/debug/mb` and Playwright with Chromium available.

An optional transport adapter submits only a successful aggregate to a local
service listening on `127.0.0.1` at the given port. It sends a POST to
`/imports`, expects HTTP 200, and never follows redirects. It does not send
the input records. Run it with an explicitly selected input file.

```sh
python3 examples/data/import-stream/submit.py --port 18085 < synthetic.csv
```
