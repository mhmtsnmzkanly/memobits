# RingQueue growth probe

From the repository root, choose a revision with the previous ring implementation.
The baseline below uses the original three reversals.

```sh
mb test --project crates/memobits-core/portable/project.toml
mb run --project benchmarks/development/ring-reserve/project.toml --fuel 1000000000
node benchmarks/development/ring-reserve/run.mjs "$(command -v mb)" cd9626ee
```

The runner stages two temporary copies of the same [client](src/main.mb)
and portable source package. Only [ring.mb](../../../crates/memobits-core/portable/src/ring.mb)
comes from the selected baseline in the first copy. Both use the same compiler,
two fixed heap pages and stripped Core Wasm. The runner rejects identical sources.

Each invocation creates, fills, grows and drains 64 queues. The four cases
exercise a contiguous queue, two unbalanced wrapped queues and a full queue
split in half. Each grows from 512 to 513 slots and checks every value in
FIFO order. The expected result is 42.

Node times the whole kernel including initialization and validation, excluding
compilation and instantiation. Each call uses a new Wasm instance. The probe
alternates execution order, discards five warmups per version and reports
21 samples in milliseconds, their median and artifact size.

## Repeated calls on one instance

Use a new directory and trusted local kernels only. From the repository
root, with Playwright Chromium installed, run

```sh
pair=$(mktemp -d)
node benchmarks/development/ring-reserve/run.mjs "$(command -v mb)" cd9626ee "$pair"
MEMOBITS_SCALAR_PAIR="$pair" MEMOBITS_REVIEW=1 cargo test --locked --release -p memobits-cli --test alloc_layer measurement::fixed_scalar_pair -- --ignored --exact --nocapture
node benchmarks/optimizer/browser.cjs "$pair"
rm -r "$pair"
```

For other kernels supply `before.wasm` and `after.wasm` in that directory.
Both must be trusted, import-free Core applications with private fixed
memory and a repeatable scalar `main() -> i32` returning 42. The
[native probe](../../../crates/memobits-cli/tests/alloc_layer/measurement.rs)
checks the same fixed page count and absence of memory growth. It adds
a memory export only in the two execution copies. The browser uses
those same copies. Sizes and instruction counts describe the originals.

Wasmtime and Wasmi each run three warmups and ten timed calls on a single
instance per side, baseline first. Each call checks the result and retained
pages. Review mode measures first-call fuel separately on fresh instances.
Compare fuel only within the same engine. The
[Chromium probe](../../optimizer/browser.cjs) alternates sides in both a
page and a dedicated Worker, using three warmups and eleven measured batches
of four calls. It checks each result and pages after each batch and reports
raw samples and median nanoseconds per call in before/after order.
