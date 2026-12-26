#!/usr/bin/env python3
"""Render measured tables from portable-round results."""
import json
import pathlib
import statistics
import sys

data = json.loads(pathlib.Path(sys.argv[1]).read_text())
rows = data["rows"]
browser = json.loads(pathlib.Path(sys.argv[2]).read_text()) if len(sys.argv) > 2 else rows
median = statistics.median
print("## Measurement tables\n")
print("Each slash separates baseline and candidate. Build and CLI times are in")
print("milliseconds. Browser call times are in microseconds and may approach")
print("timer resolution. The dash denotes an unrecognized reservation helper.\n")
for name, digest in data.get("compiler_hashes", {}).items():
    print(f"- {name} compiler SHA-256 `{digest}`")
print("\n| Workload / allocator | Core bytes | Build ms | Pages | Reservations | Wasmi ms | Wasmtime ms | Page µs | Worker µs |")
print("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
names = ["reading-parser", "stock-ledger", "event-replay", "astar"]
allocators = ["fixed", "growable"]
def datasets(name, allocator):
    return [{r["kind"]: r for r in rows if r["id"] == f"{name}-{allocator}-{variant}"}
            for variant in ["baseline", "final"]]
def pair(ds, fn):
    return " / ".join(str(fn(d)) for d in ds)
for name in names:
    for allocator in allocators:
        ds = datasets(name, allocator)
        def core(key):
            return pair(ds, lambda d: d["core-build"][key] if d["core-build"][key] is not None else "—")
        def runtime(key):
            return pair(ds, lambda d: round(median(d[key]["process_samples_ms"]), 1))
        def web(key):
            return " / ".join(str(round(median(next(r for r in browser if r["id"] == f"{name}-{allocator}-{v}" and r["kind"] == key)["samples_ms"]) * 1000, 1))
                              for v in ["baseline", "final"])
        cells = [name + " " + allocator, core("bytes"),
                 pair(ds, lambda d: round(d["core-build"]["compile_ms"], 1)),
                 core("pages"), core("reservation_calls"), runtime("wasmi"),
                 runtime("wasmtime"), web("chromium-page"), web("chromium-worker")]
        print("| " + " | ".join(cells) + " |")
print("\n| Workload / allocator | Component bytes | Component build ms | Component run ms | Source run ms |")
print("|---|---:|---:|---:|---:|")
for name in names:
    for allocator in allocators:
        ds = datasets(name, allocator)
        cells = [name + " " + allocator,
                 pair(ds, lambda d: d["component"]["bytes"]),
                 pair(ds, lambda d: round(d["component"]["compile_ms"], 1)),
                 pair(ds, lambda d: round(median(d["component"]["process_samples_ms"]), 1)),
                 pair(ds, lambda d: round(median(d["source"]["process_samples_ms"]), 1))]
        print("| " + " | ".join(cells) + " |")
