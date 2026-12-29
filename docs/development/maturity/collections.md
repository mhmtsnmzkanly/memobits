# Choosing a collection under a memory budget

Use the [signature inventory](core-api.md) to check the owner and result types.
This comparison uses the released Linux x86-64 tools from `db64990f` and the
release-profile build at `1650e46d`, with the corresponding source dependencies
for each. Both runs used the default engine set, Node 20.20.2 and Chromium
161.0.8219.4 on Linux 6.8. Run from the matching revision with the absolute
path of its extracted compiler, Playwright on NODE_PATH and Chromium installed.

```sh
node benchmarks/development/data/run.mjs "$bin/mb" --matrix --parity > rows.jsonl
```

The [driver](../../../benchmarks/development/data/run.mjs) builds stripped,
unoptimized Core and records the SHA-256 of the bytes it passes to Wasmi,
Wasmtime, a browser page and a Worker. All 60 cases per revision matched
in each environment. All return 42 except the growable import, where 43
identifies the expected second allocation outcome. Comparing revisions,
58 hashes and 22 byte lengths changed. Cross-engine equality always uses
one file per row. Browser parity has no timing claim.

## Observations

The [workload](../../../benchmarks/development/data/collections.mjs) makes
four fill and drain passes of 8 or 256 elements, including checking returned
values. Dense slots remove from the end, sparse slots use stride eight and
the collision case uses keys spaced by table capacity. Linear map reads and
removes, while the hash table takes the pair. These are complete guest tasks
with different semantics and setup costs. Arguments include scalars and
owned text. All have a 1 MiB stack. Fixed heap allowances are eight pages,
except two for import. Growable cases may request additional pages.

For selected rows, times are Node medians in microseconds across ten calls
after three warmups, with a fresh instance outside each timer. Pages are
initial and final 64 KiB linear memory pages. The [separate instrumentation](../../../benchmarks/development/data/inspect.mjs)
checks the same answer and zero live blocks on exit. It measures the arena
extent including block headers, peak live blocks and dynamic `memory.copy`
bytes. This excludes host memory and bytewise stores. Memory columns refer
to the second run.

| Case | Heap | Before µs | After µs | Pages | Arena B | Peak blocks | Copy B |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| import | fixed | 527.2 | 510.4 | 19–19 | 32,812 | 3 | 787,240 |
| import | growable | 988.0 | 727.0 | 17–19 | 163,892 | 4 | 787,256 |
| labels | fixed | 32.8 | 36.6 | 28–28 | 228 | 7 | 7,587 |
| labels | growable | 35.3 | 26.6 | 20–20 | 228 | 7 | 7,587 |
| queue-8-u32 | fixed | 10.6 | 9.4 | 25–25 | 40 | 1 | 1,544 |
| queue-256-u32 | fixed | 58.7 | 38.6 | 25–25 | 1,032 | 1 | 555,080 |
| queue-256-string | growable | 239.9 | 233.0 | 17–17 | 7,192 | 258 | 1,905,000 |
| ring-8-u32 | fixed | 13.1 | 14.3 | 25–25 | 72 | 1 | 2,328 |
| ring-256-u32 | fixed | 73.9 | 93.6 | 25–25 | 2,056 | 1 | 67,800 |
| ring-256-string | growable | 260.4 | 261.2 | 17–17 | 8,216 | 258 | 416,248 |
| linear-8-u32 | fixed | 14.2 | 12.6 | 25–25 | 72 | 1 | 2,480 |
| linear-256-u32 | fixed | 163.2 | 158.2 | 25–25 | 2,056 | 1 | 1,093,680 |
| linear-256-string | growable | 333.5 | 317.5 | 17–17 | 8,216 | 258 | 2,337,104 |
| hash-8-u32 | fixed | 15.9 | 15.4 | 25–25 | 176 | 2 | 4,360 |
| hash-256-u32 | fixed | 79.8 | 79.9 | 25–25 | 5,136 | 2 | 131,336 |
| hash-256-string | growable | 265.6 | 287.2 | 17–17 | 11,296 | 259 | 465,448 |
| collision-8-u32 | fixed | 20.7 | 20.9 | 25–25 | 176 | 2 | 4,360 |
| collision-256-u32 | fixed | 967.4 | 956.4 | 25–25 | 5,136 | 2 | 131,336 |
| collision-256-string | growable | 1210.7 | 1554.8 | 17–17 | 11,296 | 259 | 465,448 |

The physical counters agree across revisions except for both Unicode
label cases, where peak live blocks fell from eight to seven and copied
bytes from 7,732 to 7,587. The earlier intermediate run at `2d7cb0c5` still
matched the baseline on those counters. Individual short timings varied
enough for the FIFO timing order to reverse between runs. No general speed
gain follows from these samples.

## Decisions for consumers

- Retain Queue when compact storage or tiny workloads dominate. A fixed
  RingQueue supports O(1) dequeue. At 256 integers it moved about one eighth as much
  data for almost double the arena size. It needs capacity up front and
  returns the item on refusal. Neither choice warrants an automatic rewrite.
- Keep linear maps for small ordered keys. The capacity-bounded table
  reduces movement for large row removals. Collisions still cost probes.
  Distinct, evenly distributed keys and deliberate collisions used the
  same bytes of arena space here but very different time.
- Use the [text contracts](text.md) for recoverable invalid input or memory
  pressure. The [collection regression suite](../../../crates/memobits-cli/tests/collection_contracts.rs)
  checks absence, limit and owner return separately. Successful runs alone
  cannot establish refusal behavior.
