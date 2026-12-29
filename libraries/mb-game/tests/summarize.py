#!/usr/bin/env python3
"""Print a Markdown summary of a playhouse browser result."""
import json
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    report = json.load(source)
print(f"Chromium {report['chromium']} on {report['platform']} {report['arch']}.")
print(f"{report['graphics']}. Heap readings are approximate.")
print()
print("| Project | Mode | Samples | Frame p50 / p95 ms | Turn p50 / p95 ms | Handles | Cumulative frame bytes |")
print("| --- | --- | ---: | ---: | ---: | ---: | ---: |")
for case in report["cases"]:
    if "metrics" not in case:
        continue
    metrics = case["metrics"]
    frame, turn, observed = metrics["frameMs"], metrics["turnMs"], metrics["observed"]
    print(f"| {case['id']} | {case['mode']} | {metrics['frameSamples']} | "
          f"{frame['p50']} / {frame['p95']} | {turn['p50']} / {turn['p95']} | "
          f"{observed.get('handles', '—')} | {observed.get('transferred', '—')} |")
print()
print("Replay SHA-256 and engine results")
for replay in report["replay"]:
    print(f"- {replay['id']}: `{replay['sha256']}` "
          f"(Wasmi {replay['wasmi']}, Wasmtime {replay['wasmtime']}, "
          f"page {replay['page']}, Worker {replay['worker']})")
print(f"Page errors: {len(report['pageErrors'])}.")
