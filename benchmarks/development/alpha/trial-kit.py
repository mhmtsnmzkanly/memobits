"""Bundle the independent assignment and selected public materials from one commit."""
import argparse
import hashlib
from io import BytesIO
from pathlib import Path
import subprocess
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[3]
ASSIGNMENT = "benchmarks/development/alpha"
FILES = [
    f"{ASSIGNMENT}/authoring.md", f"{ASSIGNMENT}/authoring/browser.cjs",
    "docs/language/quick-reference.md", "docs/language/known-limits.md",
    "docs/language/builtins-and-stdlib.md", "crates/memobits-cli/README.md",
    "crates/memobits-runner/web/platform/build.md",
    "examples/guide/README.md", "examples/guide/project.toml",
    "examples/guide/assets/empty.bin", "examples/guide/assets/title.txt",
]


def kit(revision):
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT)

    commit = git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()
    sources = git("ls-tree", "-r", "--name-only", commit, "examples/guide/src").decode().splitlines()
    files = FILES + [name for name in sources if name.endswith(".mb")]
    data = git("archive", "--format=zip", commit, "--", *files)
    with ZipFile(BytesIO(data)) as archive:
        members = [item for item in archive.infolist() if not item.is_dir()]
        if (sorted(item.filename for item in members) != sorted(files)
                or "examples/guide/src/main.mb" not in files
                or any(item.external_attr >> 28 == 10 for item in members)
                or archive.testzip() is not None):
            raise ValueError("unexpected trial materials")
    return commit, data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    revision, data = kit(args.revision)
    with args.output.open("xb") as dest:
        dest.write(data)
    print(revision, hashlib.sha256(data).hexdigest(), args.output)
