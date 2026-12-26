"""Rank repeated Rust source windows for manual review. Reads a committed tree."""
import collections
import difflib
import io
import json
import subprocess
import sys
import tarfile


def main(revision):
    archive = subprocess.check_output(["git", "archive", revision, "crates"])
    sources = {}
    windows = collections.defaultdict(list)
    with tarfile.open(fileobj=io.BytesIO(archive), mode="r:") as tree:
        for item in tree:
            name = item.name
            if not (item.isfile() and "/src/" in name and name.endswith(".rs")):
                continue
            if "/tests/" in name or name.endswith("tests.rs"):
                continue
            lines = [s.strip() for s in tree.extractfile(item).read().decode().splitlines()]
            sources[name] = lines
            for start in range(len(lines) - 11):
                text = "\n".join(lines[start:start+12])
                if len(text) > 260:
                    windows[text].append(name)
    pairs = collections.Counter(tuple(names) for names in windows.values()
                                if len(names) == 2 and names[0] != names[1])
    rows = []
    for (a, b), count in pairs.most_common(12):
        matcher = difflib.SequenceMatcher(None, sources[a], sources[b], autojunk=False)
        x, y, length = matcher.find_longest_match()
        rows.append(dict(windows=count, longest=length, left=[a, x+1], right=[b, y+1]))
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main(sys.argv[1] if len(sys.argv) > 1 else "HEAD")
