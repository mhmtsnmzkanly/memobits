"""Compare two CLI paths on the same generated sources, including process startup."""
import contextlib
import io
import json
from pathlib import Path
import runpy
import sys
import tempfile

from compiler_cost import baseline, heap


def main(binary):
    source = runpy.run_path(str(Path(__file__).with_name("semantic-latency.py")))["source"]
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "src").mkdir()
        manifest = root / "project.toml"
        manifest.write_text("[package]\nname='edit'\n[host.cli]\nentry='main::main'\n")
        for shape in ("functions", "ownership"):
            for count in (10, 30, 100):
                (root / "src/main.mb").write_text(source(count, 0, shape))
                for mode in ("analyze-project", "ownership-project"):
                    command = [binary, mode, "--project", str(manifest)]
                    output = io.StringIO()
                    with contextlib.redirect_stdout(output):
                        baseline.measure(command, root)
                    row = json.loads(output.getvalue())
                    del row["command"]
                    row.update(mode=mode, shape=shape, count=count, heap=heap(command))
                    print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
