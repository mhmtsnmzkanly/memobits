"""Measure the existing ownership_cost example on generated projects."""
import argparse
import csv
import io
import json
from pathlib import Path
import resource
import runpy
import statistics
import subprocess
import tempfile

helpers = runpy.run_path(str(Path(__file__).with_name("semantic-latency.py")))


def limit_memory():
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("executable")
    parser.add_argument("--sizes", type=int, nargs="+", default=[10, 30, 100])
    args = parser.parse_args()
    executable = str(Path(args.executable).resolve())
    with tempfile.TemporaryDirectory() as temp:
        for shape in ("functions", "ownership"):
            for count in args.sizes:
                root = Path(temp) / f"{shape}-{count}"
                (root / "src").mkdir(parents=True)
                (root / "project.toml").write_text("[package]\nname='edit'\n[host.cli]\nentry='main::main'\n")
                (root / "src/main.mb").write_text(helpers["source"](count, 0, shape))
                if shape == "ownership" and count > 100:
                    raise ValueError("ownership size is capped at 100")
                output = subprocess.check_output([executable, str(root)], text=True, timeout=120,
                                                 preexec_fn=limit_memory)
                rows = list(csv.reader(io.StringIO(output)))
                assert len(rows) == 12 and all(len(row) == 4 for row in rows)
                result = {}
                for index, key in ((2, "loans"), (3, "ownership")):
                    values = [int(row[index]) / 1000 for row in rows]
                    result[key] = helpers["summary"](values)
                print(json.dumps(dict(shape=shape, count=count, **result)), flush=True)


if __name__ == "__main__":
    main()
