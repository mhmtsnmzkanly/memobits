# Binary package dependency

Build a local package as a core Wasm library, then use its selected owned
String and record exports from another project. The runtime copies UTF-8 and
nested record fields across the modules' separate memories and releases
transferred allocations:

```sh
mb build --project examples/apps/binary-package/codec/project.toml --lib \
  --output examples/apps/binary-package/app/codec.wasm
mb run --project examples/apps/binary-package/app/project.toml
mb build --project examples/apps/binary-package/app/project.toml \
  --output examples/apps/binary-package/app/app.wasm
mb run examples/apps/binary-package/app/app.wasm
```

Both run commands print `Result: i32(42)`. The application manifest selects
String functions, a String-owning `Point` record, and its round-trip function
through the `codec` package alias. Calls cover empty and multibyte strings,
repeated results, a heap-owned input, and cross-memory record ownership. The
core library carries versioned package interface metadata; the application build
validates it and bundles the selected binary exports into its Wasm artifact.
The same dependency can be marked `external = true` to use a hash-checked
sidecar instead.

The codec's `prefix(borrow string, u32) -> (borrow string)? from text` export
checks a borrowed range. Package interface v8 records the source parameter,
and the package bridge retargets the view into the caller's original String
before releasing the callee's temporary copy. The app checks a valid
multibyte prefix and an endpoint inside a UTF-8 scalar under source, bundled
Wasm and external sidecar execution.
