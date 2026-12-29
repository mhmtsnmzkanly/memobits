"""Summarize balanced CSV from source_scale --pairs or application_signatures."""
import argparse
from collections import defaultdict
import csv
import math
from pathlib import Path
from statistics import median
import sys


def sessions(path):
    groups = defaultdict(dict)
    with path.open(newline="") as source:
        for row in csv.DictReader(source):
            key = (int(row["lines"]), row["case"])
            slot = (int(row["pair"]), row["tool"])
            rows = groups[key].setdefault(slot, [])
            if int(row["iteration"]) != len(rows):
                raise ValueError(f"{key} {slot}: missing or repeated iteration")
            if rows and row["process_cpu_us"] != rows[0]["process_cpu_us"]:
                raise ValueError(f"{key} {slot}: inconsistent process CPU")
            if key[1] == "dependency" and slot[1] == "after" and rows:
                expected = key[0] // 10 - 2
                for name in ("reused", "moved", "structural", "ownership"):
                    if int(row[name]) != expected:
                        raise ValueError(f"{key} {slot}: expected {expected} {name}, got {row[name]}")
            rows.append(row)
    if not groups:
        raise ValueError(f"{path}: no sessions")
    for key, group in groups.items():
        pairs = len(group) // 2
        order = [(p, side) for p in range(pairs) for side in ("before", "after")]
        lengths = {len(rows) for rows in group.values()}
        if pairs < 2 or pairs % 2 or set(order) != set(group) or len(lengths) != 1:
            raise ValueError(f"{key}: need complete balanced process pairs")
        rounds = lengths.pop()
        if rounds < 3 or rounds % 2 == 0:
            raise ValueError(f"{key}: unbalanced edits and undos")
        yield key, group


def summary(processes):
    rows = [r for p in processes for r in p[1:]]
    times = sorted(int(r["ns"]) / 1e6 for r in rows)
    center = median(times)
    p95 = times[math.ceil(.95 * len(times)) - 1]
    deviation = median(abs(t - center) for t in times)
    cpu = median(int(p[0]["process_cpu_us"]) for p in processes) / 1000
    directions = [median(int(r["ns"]) for p in processes for r in p[i::2]) / 1e6 for i in (1, 2)]
    counters = [median(int(r[k]) for r in rows)
                for k in ("rss_kib", "reused", "moved", "structural", "ownership", "declaration_edit")]
    return [len(rows), *[round(t, 4) for t in (center, p95, deviation, *directions)], cpu, *counters]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", type=Path)
    parser.add_argument("--by-pair", action="store_true", help="keep each process median separate")
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    header = ("series lines case tool pair checks median_ms p95_ms mad_ms edit_ms undo_ms "
              "process_cpu_ms rss_kib reused moved structural ownership declaration_edit").split()
    if args.by_pair:
        header.extend(["samples_ns", "samples_rss_kib"])
    writer.writerow(header)
    for path in args.inputs:
        for (lines, case), group in sessions(path):
            pairs = range(len(group) // 2)
            for pair in pairs if args.by_pair else ["all"]:
                for tool in ("before", "after"):
                    processes = [group[p, tool] for p in pairs if pair == "all" or p == pair]
                    result = [path.stem, lines, case, tool, pair, *summary(processes)]
                    if args.by_pair:
                        # Keep the initial load too, so callers can vary the warm-up window.
                        for field in ("ns", "rss_kib"):
                            result.append(" ".join(row[field] for row in processes[0]))
                    writer.writerow(result)


if __name__ == "__main__":
    main()
