# CSV field scanner

This example scans CSV-style fields directly from a `string`, returning
zero-based UTF-8 byte spans, a delimiter code, and whether the field was
quoted. Outside quotes, a comma separates fields. Quoted fields may contain
commas, doubled quotes and embedded LF or CRLF. CRLF and LF end records.
Empty fields, including a trailing empty field after a comma, are retained.
The spans exclude the surrounding quotes and preserve doubled quotes as
written in the input, so callers can inspect fields without allocating.

The dialect is intentionally small: no whitespace is permitted after a
closing quote, bare CR is rejected, and quote characters inside unquoted
fields are treated literally. `next_field` advances a caller-owned cursor and
reports whether the field ended at EOF, a comma, or a record ending.
`count_fields` stops after a terminal record ending and still counts the
empty field after a terminal comma. The example uses signed 32-bit byte
offsets. `main` counts four fields in two embedded records.

The scanner uses `len` and `byte_at`. Each byte lookup needs an option check,
and doubled quotes and CRLF each require one-byte lookahead. A generic
delimiter split would still need to account for quoting.

When a caller needs owned text, `decode_field` uses the span from
`next_field`. It borrows pieces with `view` and appends them with
`push_str`, skipping the second quote in each escaped pair. Only quoted
fields apply this rule. The original scanner still returns byte spans.

From the repository root, run the source and build the standalone artifact in
a temporary directory:

```sh
cargo run -p memobits-cli -- run --project examples/apps/csv/project.toml
artifact_dir=$(mktemp -d)
cargo run -p memobits-cli -- build --project examples/apps/csv/project.toml --output "$artifact_dir/csv.wasm"
cargo run -p memobits-cli -- run "$artifact_dir/csv.wasm"
```

The project also exports `countFields` in its Component build. It accepts a
host-supplied WIT `string`, scans it with the same `count_fields` function, and
returns the field count; malformed CSV returns `-1`. Build it with
`cargo run -p memobits-cli -- build --lib --component --project
examples/apps/csv/project.toml --output csv-component.wasm`. A Component host
can call `count-fields` with its own UTF-8 text. The host must call the
function's `post_return` hook after each call. The CLI runner still accepts no
arguments, so this export is called through the Component API for now.

## Tests

`test fn` items check quoted commas, doubled quote spans and decoding, empty and trailing
empty fields, UTF-8 byte offsets, embedded newlines, CRLF, terminal record
endings, and unterminated quotes.

```sh
cargo run -p memobits-cli -- test --project examples/apps/csv/project.toml
```

The report ends with:

```text
test result: ok. 8 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with
empty stderr:

```text
Result: Ok(i32(4))
```
