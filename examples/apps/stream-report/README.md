# Streaming tank report

A quay sensor reports a storage tank's fill level. The [application](src/main.mb)
replays two readings across midnight at the end of February 29. It feeds a
[JSON reader](../../../docs/development/json-stream.md) seven bytes at a time
and updates [running statistics](../../../docs/development/math-time.md) as
each record closes.

The input must be a nonempty array. Every record has exactly three fields,
in any order. The sensor is `Kıyı`, `at` is a strictly increasing UTC
timestamp and `pct` is an integer from 0 through 100. The reader decodes
escaped names before the application checks for duplicates. The timestamp
parser accepts whole seconds or three fractional digits followed by `Z`.

Only after the reader accepts the entire document does the JSON writer
produce the following summary. The mean rounds to the nearest integer
with ties to even using integer division and the exact remainder. See
the half-step regression in the [source](src/main.mb).

```json
{"sensor":"Kıyı","samples":2,"mean_pct":42,"peak_pct":44,"elapsed_ms":250}
```

The program compares the encoded bytes with this expected result. It returns
42 for a match, 1 when no report can be produced and 2 for a mismatch.
The input lives in a string literal. The reader accepts chunks of 1 to 64
bytes in this example, at most two open containers and tokens up to 24
decoded bytes. The writer has a 128-byte output limit. The
[manifest](project.toml) sets one fixed heap page. No host grants are needed.

## Run

From the repository root, use the CLI with the local portable package.

```sh
mb run --project examples/apps/stream-report/project.toml
mb test --project examples/apps/stream-report/project.toml
```

## Expected output

```text
Result: i32(42)
```

## Tests

The suite varies the chunk size from one through 64 bytes, splitting UTF-8,
escapes, numbers and timestamps. It also covers the Unix epoch, rejected
records, truncated input and extra data after a complete batch.

```text
test result: ok. 6 passed; 0 failed; 0 filtered out
```
