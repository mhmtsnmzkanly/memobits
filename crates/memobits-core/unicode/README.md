# Unicode text operations

Use the [source dependency](../../../benchmarks/unicode-client/project.toml)
and [client](../../../benchmarks/unicode-client/src/main.mb) to opt into
Unicode 17.0.0 data. No locale, host service or network is required to build
or run a client from this checkout.

- `next_grapheme(text, start)` returns the exclusive UTF-8 byte end of the
  next [default extended cluster](https://www.unicode.org/reports/tr29/).
  Begin at zero and pass back each returned offset. An invalid scalar
  position or end gives None. A scalar position inside a cluster restarts
  context there. Use `grapheme_count(text)` to scan the entire string.
- `try_nfc`, `try_nfd`, `try_nfkc`, `try_nfkd` return `string?`.
  Allocation refusal returns None and releases intermediate storage.
  The original `nfc`, `nfd`, `nfkc`, `nfkd` return owned strings and trap
  on allocation refusal. Both families follow
  [Unicode normalization](https://www.unicode.org/reports/tr15/).
  Compatibility forms may erase distinctions. Equality and hashing of
  existing keys still use exact bytes.
- `try_uppercase(text)` and `try_lowercase(text)` implement default full
  mappings, including expansions and contextual Greek final sigma. For
  example, `"Straße"` becomes `"STRASSE"` and `"ΟΣ"` becomes `"ος"`.
  See [SpecialCasing](https://www.unicode.org/Public/17.0.0/ucd/SpecialCasing.txt).
- `try_case_fold(text)` applies full default folding for caseless comparison.
  `try_turkic_fold(text)` substitutes the T mappings from
  [CaseFolding](https://www.unicode.org/Public/17.0.0/ucd/CaseFolding.txt).
  The [cargo index](../../../examples/apps/cargo-index/src/main.mb) folds
  stored keys and uses already folded query literals. Choose the same policy on both sides.
  These functions do no normalization, locale selection or collation.
- The four casing functions return `string?`. On allocation refusal they
  discard the partial result and return `None`. They append borrowed UTF-8
  spans into a single growable result. The checked-in case index, property
  ranges and string pool total 65,178 bytes. Static data and heap
  allocations have separate costs.
- Cluster traversal uses bounded scalar state. Normalization buffers the
  decomposed scalars, reorders long combining runs with extra linear scratch,
  then builds the output. Scratch storage grows linearly with decomposed
  scalar count. Long unordered runs use counting sort with 256 counters
  and a second scalar buffer. The fallible forms check allocation of both
  buffers and output. UTF-8 encoding uses a four-byte stack buffer.
  The four static tables cost about 216 KiB together.

## Reproduce the tables and conformance tests

From this directory use Python 3, Node and a built mb. The files come from
[Unicode 17.0.0](https://www.unicode.org/Public/17.0.0/ucd/) under the
[Unicode license](data/LICENSE). Keep the input directory outside the package.

```sh
ucd=$(mktemp -d)
for f in UnicodeData.txt CaseFolding.txt SpecialCasing.txt DerivedNormalizationProps.txt DerivedCoreProperties.txt NormalizationTest.txt auxiliary/GraphemeBreakProperty.txt auxiliary/GraphemeBreakTest.txt emoji/emoji-data.txt; do
    curl -fsSL "https://www.unicode.org/Public/17.0.0/ucd/$f" -o "$ucd/${f##*/}"
done
python3 generate.py "$ucd"
python3 verify.py "$ucd" mb
python3 verify_low_memory.py mb
mb test --project project.toml
```

The generator and conformance verifier check the input digests. The low-memory
verifier exercises allocation refusal using embedded input. The conformance guest checks 1,391
cluster spans, 400,680 normalization results per API family and 12,156 case results in a
temporary Core Wasm module. Routine workspace tests use the checked-in tables offline.
