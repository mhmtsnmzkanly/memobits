"""Alternate release editor probes on equal-width body, signature and field edits."""
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

before, after = map(Path, sys.argv[1:])
tools = {"before": before.resolve(), "after": after.resolve()}


def sample(tool, project, mode):
    args = [] if mode == "body" else [mode]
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
            samples = {key: [] for key in tools}
            for i in range(6):
                for side in (reversed(tools) if i % 2 else tools):
                    samples[side].append(sample(tools[side], project, mode))
            for side, series in samples.items():
                print(project, mode, side, statistics.median(t for s in series for t in s["us"]),
                      statistics.median(s["rss_kib"] for s in series), series[0]["reuse"],
                      file=sys.stderr, flush=True)
            print(json.dumps(dict(project=project, mode=mode, samples=samples)), flush=True)
