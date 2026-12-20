# ENF lexer fixture

A bounded byte lexer written in Memobits, checked by `test fn` items. It scans decimal
integer tokens in fixed `array<u8, 16>` buffers, reports byte spans, and
returns owned outcomes with a nominal `LexError` that derives from `Error`.
`main` lexes one input to its end and returns `Ok(0)`, or the lexer's error
code. The tests check the scan table below. No ENF protocol
specification exists in the repository, so this is a bounded test fixture,
not a conformance claim.

From the repository root, run the source and build the standalone artifact in
a temporary directory:

```sh
cargo run -p memobits-cli -- run --project examples/apps/enf-lexer/project.toml
artifact_dir=$(mktemp -d)
cargo run -p memobits-cli -- build --core --project examples/apps/enf-lexer/project.toml --output "$artifact_dir/enf.wasm"
cargo run -p memobits-cli -- run "$artifact_dir/enf.wasm"
```

## Fixture contract

Scan a borrowed `array<u8, 16>` with an explicit logical length and a byte
cursor starting at zero. Validate that the length is in 0–16 before indexing.
Skip ASCII space, tab, LF and CR. Recognize maximal runs of ASCII digits
`0`–`9` as unsigned decimal integers in 0–4294967295, with leading zeroes
allowed. This range exercises checked `u32` arithmetic in Memobits.

One scan returns `IntegerToken? ! LexError`. `Some` carries
the numeric value and its zero-based, half-open byte span. `None` means end of
input after skipping whitespace. Advance the cursor on success and stop on
the first error. A byte outside a digit run is handled by the next scan.
Before multiplying by ten and adding the next digit, check whether the
accumulator exceeds 429496729, or equals it and the digit exceeds 5.
Report the overflowing digit as a lexer error.
The error code and optional byte offset are part of this fixture.

| Logical input bytes | Expected scans |
| --- | --- |
| Empty, or `09 0D 0A 20` in hex | End of input |
| ASCII ` 007\t42` (with a literal tab) | 7 at [1, 4), 42 at [5, 7), end of input |
| ASCII `4294967295` | 4294967295 at [0, 10), end of input |
| ASCII `4294967296` | Code 3, overflow at byte 9 |
| ASCII `12,` | 12 at [0, 2), then code 2 at byte 2 |
| Hex `C3 A9` or `C3` | Code 2 at byte 0 in either case |
| Length -1 or 17 | Code 1, no byte offset |

Code 2 means unsupported byte. Bytes beyond the logical length are ignored,
including zero padding. Signs, decimals, punctuation and identifiers are
outside this fixture.

## UTF-8 boundary

This fixture uses byte arrays and
rejects every non-ASCII byte at its first occurrence. The valid UTF-8 encoding
of U+00E9 and its truncated prefix therefore produce the same fixture error.
The [separate guest UTF-8 validator](../utf8-validator/README.md)
demonstrates scalar validation over byte buffers. Keep ENF offsets in bytes.
Once the protocol reference establishes where text
is permitted, define the UTF-8 validation and scalar-handling contract for
those tokens.

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/enf-lexer/project.toml
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 8 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
Result: Ok(i32(0))
```
