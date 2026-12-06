"""Conservative CI routing for a complete Git change range."""
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tomllib
from urllib.parse import unquote, urlsplit

ROOT = Path.cwd()


def git(*args):
    return subprocess.check_output(["git", *args])


def changed_paths():
    event = os.environ["GITHUB_EVENT_NAME"]
    payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text(encoding="utf-8"))
    if event == "pull_request":
        # Default checkout is the PR merge commit, so compare it to its base.
        base = payload["pull_request"]["base"]["sha"]
    elif event == "push":
        if payload["ref"] == "refs/heads/main":
            base = payload["before"]
            if not base.strip("0"):
                return None
        else:
            # Cumulative branch diff, not just the last commit. A docs push
            # must not hide earlier unmerged compiler changes.
            base = git("merge-base", "HEAD", "origin/main").decode().strip()
    else:
        return None  # manual, release/reusable and other events: full checks
    raw = git("diff", "--name-only", "--no-renames", "-z", base, "HEAD")
    return [os.fsdecode(p) for p in raw.split(b"\0") if p]


def classify(paths, manifests, has_dependencies=False):
    """Return compiler flag, example roots, analysis flag and Markdown paths."""
    if paths is None:
        return True, [], False, []
    compiler = False
    selected = set()
    analysis = False
    docs = set()
    all_examples = False
    for name in paths:
        p = PurePosixPath(name)
        if p.suffix.lower() == ".md":
            docs.add(name)
        if name.startswith("examples/"):
            if name == "examples/README.md":
                continue
            if len(p.parts) >= 3 and p.parts[1] == "analysis":
                if p.suffix == ".mb":
                    analysis = True
                elif p.suffix.lower() != ".md":
                    compiler = True
                continue
            if len(p.parts) >= 3 and p.parts[1] == "guide":
                root = "examples/guide"
            elif len(p.parts) >= 4 and p.parts[1] in {"apps", "games", "topics"}:
                root = "/".join(p.parts[:3])
            else:
                compiler = True
                continue
            if root in manifests:
                selected.add(root)
            else:
                # Removed or moved project: check the surviving corpus.
                all_examples = True
        elif p.suffix.lower() == ".md" and (
            name in {"README.md", "AGENTS.md", ".github/README.md", ".github/CI.md"}
            or name.startswith("docs/")
            or (len(p.parts) == 3 and p.parts[0] == "crates" and p.name == "README.md")
        ):
            continue
        else:
            # Includes Rust, Cargo, workflows, test fixtures (.mb included),
            # unknown file kinds and executable files under docs/.
            compiler = True
            if name in {
                ".github/scripts/ci_scope.py",
                ".github/scripts/example-ci.py",
                ".github/scripts/test_ci_scope.py",
            }:
                # Exercise the selected-example runner on its own changes.
                selected.update(root for root in manifests if root in {
                    "examples/guide", "examples/games/snake"
                })
    if all_examples or (selected and has_dependencies):
        selected = set(manifests)
    return compiler, sorted(selected), analysis, sorted(docs)


def project_manifests():
    paths = [ROOT / "examples/guide/project.toml"]
    for group in ("apps", "games", "topics"):
        paths.extend((ROOT / "examples" / group).glob("*/project.toml"))
    roots = sorted(p.parent.relative_to(ROOT).as_posix() for p in paths if p.is_file())
    # Without a proven reverse-dependency graph, use the entire example
    # corpus if a project has dependencies. Never silently miss consumers.
    dependencies = any(
        tomllib.loads((ROOT / root / "project.toml").read_text(encoding="utf-8")).get("dependencies")
        for root in roots
    )
    return roots, dependencies


def markdown_errors(path):
    """Check simple local inline links and fenced blocks; no network access."""
    errors = []
    fence = None
    for n, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        marker = re.match(r"^ {0,3}(\x60{3,}|~{3,})(.*)$", line)
        if marker:
            run, tail = marker.groups()
            if fence is None:
                fence = (run[0], len(run), n)
                continue
            if run[0] == fence[0] and len(run) >= fence[1] and not tail.strip():
                fence = None
                continue
        if fence or line.startswith(("    ", "\t")):
            continue
        # Strip inline code before checking ordinary Markdown inline links.
        line = re.sub(r"(\x60+).*?\1", "", line)
        for match in re.finditer(r"\[[^\]\n]*\]\((<[^>]+>|[^)\s]+)(?:\s+[^)]*)?\)", line):
            target = match.group(1).strip("<>")
            parsed = urlsplit(target)
            if parsed.scheme or parsed.netloc or not parsed.path:
                continue  # external URLs and same-document anchors
            name = unquote(parsed.path)
            dest = ROOT / name.lstrip("/") if name.startswith("/") else path.parent / name
            if not dest.exists():
                errors.append(f"{path.relative_to(ROOT)}:{n}: missing local target {target}")
    if fence:
        errors.append(f"{path.relative_to(ROOT)}:{fence[2]}: unclosed fenced block")
    return errors


def main():
    paths = None if os.environ.get("FORCE_COMPILER") == "true" else changed_paths()
    manifests, dependencies = project_manifests()
    compiler, examples, analysis, docs = classify(paths, manifests, dependencies)
    errors = []
    for name in docs:
        path = ROOT / name
        if path.is_file():
            errors.extend(markdown_errors(path))
    if errors:
        raise SystemExit("\n".join(errors))
    scope = {
        "compiler": str(compiler).lower(),
        "examples": str(bool(examples or analysis)).lower(),
        "projects": json.dumps(examples),
        "analysis": str(analysis).lower(),
    }
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
        for key, value in scope.items():
            print(f"{key}={value}", file=out)
    print(f"CI scope: {scope}; checked {len(docs)} changed Markdown paths")


if __name__ == "__main__":
    main()
