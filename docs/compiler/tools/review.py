"""Measure tracked Rust source and direct workspace dependencies at a Git revision."""

import io
import json
from pathlib import PurePosixPath
import subprocess
import sys
import tarfile
import tomllib


def git(*args):
    return subprocess.check_output(["git", *args])


def inventory(revision):
    sha = git("rev-parse", "--verify", revision + "^{commit}").decode().strip()
    archive = git("archive", sha, "crates")
    sources = []
    edges = {}
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as tree:
        for item in tree:
            if not item.isfile():
                continue
            path = PurePosixPath(item.name)
            if len(path.parts) == 3 and path.name == "Cargo.toml":
                manifest = tomllib.loads(tree.extractfile(item).read().decode())
                edges[manifest["package"]["name"]] = sorted(
                    name for name, dep in manifest.get("dependencies", {}).items()
                    if isinstance(dep, dict) and "path" in dep
                )
            if path.suffix == ".rs" and path.parts[2] == "src":
                data = tree.extractfile(item).read()
                sources.append((len(data.splitlines()), len(data), str(path)))
    return {
        "revision": sha,
        "source_files": len(sources),
        "lines": sum(row[0] for row in sources),
        "bytes": sum(row[1] for row in sources),
        "largest_by_lines": sorted(sources, reverse=True)[:10],
        "edge_count": sum(map(len, edges.values())),
        "local_dependencies": edges,
    }


if __name__ == "__main__":
    print(json.dumps([inventory(rev) for rev in sys.argv[1:] or ["HEAD"]], indent=2))
