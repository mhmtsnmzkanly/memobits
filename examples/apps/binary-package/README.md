# Binary package dependency

Build the codec from source before loading the application. Run these commands
from the repository root with `mb` on your path. Build outputs, including
the JSON sidecars, stay in `app/target/`.

```sh
base=examples/apps/binary-package
mb build --core --lib --project "$base/codec/project.toml" --output "$base/app/target/codec.wasm"
mb lock --project "$base/app/project.toml"
mb run --locked --project "$base/app/project.toml"
mb build --core --locked --project "$base/app/project.toml" --output "$base/app/target/app.wasm"
mb run "$base/app/target/app.wasm"
```

`mb lock` writes `app/memobits.lock`. Review changes to the codec before
refreshing that lock. The application imports selected exports through the
`codec` alias. Its Wasm bundles the library and can run without the original
`codec.wasm`. Setting `external = true` instead requires a hash-checked sidecar.

The app selects `memory = "isolated"`, also the default for a binary.
Use Core here because `prefix` and `nested_prefix` return borrowed views.
Component package links accept owned strings and records such as `Point`.
To compare [memory models](../../../docs/language/package-dependencies.md#dependency-memory)
in a temporary copy, set `type = "source"` and `path = "../codec"`.
Run the lock and source commands above with `memory = "isolated"` and then
with `memory = "internal"`. Both print 42. Only the latter compiles the
codec into the application module.

The package interface records the source of a borrowed result and its Option
depth separately from the artifact header. The bridge copies owned strings
and record fields across memories. For a borrowed prefix it redirects the
view into the caller's original string before releasing the temporary copy.

## Tests

After building the codec, run both checks. Each runs one test.

```sh
mb test --project examples/apps/binary-package/codec/project.toml
mb test --project examples/apps/binary-package/app/project.toml
```

[The codec](codec/src/api.mb) checks UTF-8 endpoints.
[The application](app/src/main.mb) checks empty and multibyte strings,
a heap-owned input, a `Point` with an owned label, repeated prefix calls
and all three nested cases (`None`, `Some(None)` and `Some(Some(view))`).

## Expected output

Both run commands print the same result.

```text
Result: i32(42)
```
