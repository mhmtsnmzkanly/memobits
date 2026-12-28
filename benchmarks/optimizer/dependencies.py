"""Alternate release editor probes on equal-width body, signature and field edits."""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("before", type=Path)
parser.add_argument("after", type=Path)
parser.add_argument("--protocol", choices=("replay", "timing", "historical"), default="replay")
options = parser.parse_args()
tools = {"before": options.before.resolve(), "after": options.after.resolve()}


def sample(tool, project, mode):
    args = [options.protocol, mode]
    result = subprocess.run(["/usr/bin/time", "-o", rss, "-f", "%M", tool, project, *args],
                            check=True, stdout=subprocess.PIPE, text=True)
    rows = [list(map(int, line.split())) for line in result.stdout.splitlines()]
    assert len(rows) == 31
    assert len({tuple(row[1:]) for row in rows}) == 1
    return {"us": [r[0] for r in rows], "rss_kib": int(rss.read_text()), "reuse": rows[0][1:]}


with tempfile.TemporaryDirectory() as folder:
    rss = Path(folder) / "rss"
    for project in ("examples/apps/stock-ledger", "examples/apps/event-replay", "examples/guide"):
        for mode in ("body", "signature", "type"):
            if options.protocol == "replay":
                for side, tool in tools.items():
                    result = subprocess.run([tool, project, "replay", mode], check=True,
                                            stdout=subprocess.PIPE, text=True)
                    if result.stdout.strip() != "replayed 36":
                        raise RuntimeError(f"unexpected replay output from {tool}")
                    print(json.dumps(dict(project=project, mode=mode, side=side,
                                          protocol="replay", revisions=36)), flush=True)
                continue
            samples = {key: [] for key in tools}
            for i in range(6):
                for side in (reversed(tools) if i % 2 else tools):
                    samples[side].append(sample(tools[side], project, mode))
            for side, series in samples.items():
                print(project, mode, side, statistics.median(t for s in series for t in s["us"]),
                      statistics.median(s["rss_kib"] for s in series), series[0]["reuse"],
                      file=sys.stderr, flush=True)
            print(json.dumps(dict(project=project, mode=mode, samples=samples,
                                  protocol=options.protocol, warmups=3, measured=31)), flush=True)
