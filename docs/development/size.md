# Measuring Wasm artifacts

Run these commands from the repository root with `mb` on the path.

```sh
mb build --core --project examples/guide/project.toml --output target/guide.wasm
mb size target/guide.wasm
mb build --core --function-names --project examples/guide/project.toml --output target/guide-named.wasm
mb size target/guide-named.wasm --json
```

The command validates and reads one Core module or Component without
instantiating it. The input file is the complete measurement boundary.
Adjacent JSON, WIT, detached debug files, external packages and compressed
transfer sizes are excluded. Stored data bytes do not measure runtime heap
usage. Memory declarations report initial and maximum pages and bytes per
page. An absent maximum appears as `null` in JSON.

## Reading the report

* `total_bytes` equals `header_bytes` plus the sum of immediate section
  totals. Offsets start at zero for each module or Component. Section totals
  include the section id and original encoded length as `framing_bytes`.
  The rest is `payload_bytes`. Type, import, code and data sections follow
  this same rule.
* A custom payload includes the length-prefixed section name and
  `custom_data_bytes`. A bundled package's nested Core total is already
  inside those data bytes along with its version, package name, export list
  and length fields. Nested Components and Core modules are also already
  counted in their enclosing sections. Use `nested` for a breakdown.
* The code payload equals `function_count_bytes` plus all defined
  functions' `length_prefix_bytes` and `body_bytes`. Each body includes the
  local declaration vector and final end instruction. Functions appear in
  descending body size, with ties ordered by Core index. Imported functions
  shift these indices and have no local body.
* `exports` contains every export alias for a body. The independent `name`
  comes from the standard Core name section. An unnamed unexported body
  appears as `<private name unavailable>` in text and has a null name and
  empty exports in JSON. Use `mb build --function-names` when private names
  are useful. Names can reveal implementation details and increase the
  custom section total. Measure the actual shipping build separately.

Inputs must be regular files of at most 128 MiB. Reports allow 16 nested
levels and 250,000 records across sections, imports, defined memories,
function bodies, function names and function exports. The reader checks
the version 1 package envelope and validates the embedded Wasm. It does
not link packages or check their interfaces against an application.
