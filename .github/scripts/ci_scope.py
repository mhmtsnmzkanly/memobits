"""Conservative CI routing for a complete Git change range."""
from collections import deque
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tomllib
from urllib.parse import unquote, urlsplit

ROOT = Path.cwd()
INVENTORY = "docs/language/feature-inventory.md"
STATUSES = {"Shipped", "Partial", "Accepted", "Planned", "Open", "Deferred", "Rejected", "Superseded"}
LINK = re.compile(r"\[([^\]\n]*)\]\((<[^>]+>|[^)\s]+)(?:\s+[^)]*)?\)")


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
            # These projects need custom builders, runtime policies or browser tests.
            if len(p.parts) >= 2 and p.parts[1] in {"games", "services", "data", "libraries"}:
                compiler = True
                continue
            if name.startswith("examples/apps/binary-package/"):
                # A Rust fixture builds the nested codec before loading the app.
                compiler = True
                continue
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
            elif len(p.parts) >= 4 and p.parts[1] in {"apps", "topics"}:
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
                    "examples/guide", "examples/apps/repl"
                })
    if all_examples or (selected and has_dependencies):
        selected = set(manifests)
    return compiler, sorted(selected), analysis, sorted(docs)


def project_manifests():
    paths = [ROOT / "examples/guide/project.toml"]
    for group in ("apps", "topics"):
        paths.extend((ROOT / "examples" / group).glob("*/project.toml"))
    roots = sorted(p.parent.relative_to(ROOT).as_posix() for p in paths if p.is_file())
    # Without a proven reverse-dependency graph, use the entire example
    # corpus if a project has dependencies. Never silently miss consumers.
    dependencies = any(
        tomllib.loads((ROOT / root / "project.toml").read_text(encoding="utf-8")).get("dependencies")
        for root in roots
    )
    return roots, dependencies


def markdown_lines(path, errors):
    """Yield lines outside code blocks, retaining inline code for heading text."""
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
        yield n, line
    if fence:
        errors.append(f"{path.relative_to(ROOT)}:{fence[2]}: unclosed fenced block")


def local_links(path, line):
    for label, target in LINK.findall(re.sub(r"(\x60+).*?\1", "", line)):
        parsed = urlsplit(target.strip("<>"))
        if parsed.scheme or parsed.netloc:
            continue
        name = unquote(parsed.path)
        dest = path
        if name:
            dest = ROOT / name.lstrip("/") if name.startswith("/") else path.parent / name
        yield label, target, dest.resolve(), unquote(parsed.fragment)


def markdown_errors(paths):
    """Check local targets across the tree, including inbound links to renamed headings."""
    errors = []
    headings = {}
    anchors = []
    pending = deque(paths)
    while pending:
        path = pending.popleft()
        if path in headings:
            continue
        slugs = set()
        headings[path] = slugs
        for n, line in markdown_lines(path, errors):
            heading = re.match(r"^ {0,3}#{1,6}\s+(.+)", line)
            if heading:
                title = LINK.sub(r"\1", heading[1]).strip().lower()
                slug = re.sub(r"[^\w -]", "", title).replace(" ", "-")
                candidate = slug
                index = 0
                while candidate in slugs:
                    index += 1
                    candidate = f"{slug}-{index}"
                slugs.add(candidate)
            for _, target, dest, fragment in local_links(path, line):
                where = f"{path.relative_to(ROOT)}:{n}"
                if not dest.is_relative_to(ROOT) or not dest.exists():
                    errors.append(f"{where}: missing local target {target}")
                elif dest.suffix.lower() == ".md" and re.fullmatch(r"[\w-]+", fragment):
                    # A local check may run before a newly linked document is staged.
                    if dest.is_file() and dest not in headings:
                        pending.append(dest)
                    anchors.append((where, target, dest, fragment))
    for where, target, dest, fragment in anchors:
        if fragment not in headings.get(dest, set()):
            errors.append(f"{where}: missing Markdown heading {target}")
    return errors


def test_names(path):
    """Match guide tests or Rust #[test] declarations, excluding plain helpers."""
    prefix = r"test\s+" if path.suffix == ".mb" else r"#\[test\]\s*(?:#\[.*\]\s*)*"
    source = path.read_text(encoding="utf-8")
    return set(re.findall(rf"(?m)^\s*{prefix}fn\s+(\w+)\s*\(", source))


def inventory_errors():
    """Check references to live tests even when only a source file changed."""
    path = ROOT / INVENTORY
    if not path.is_file():
        return [f"Missing {INVENTORY}"]
    errors = []
    ids = set()
    tests = {}
    header = ["ID", "Status", "Supported scope", "Evidence"]
    has_header = False
    for n, line in markdown_lines(path, errors):
        line = line.strip()
        if not line.startswith("|") and not re.match(r"[A-Z]+-\d+\s*\|", line):
            continue
        where = f"{INVENTORY}:{n}"
        row = line.removeprefix("|").removesuffix("|")
        cells = [cell.strip() for cell in re.split(r"(?<!\\)\|", row)]
        if cells == header:
            has_header = True
            continue
        if len(cells) == 4 and all(re.fullmatch(r":?-{3,}:?", cell) for cell in cells):
            continue
        if len(cells) != 4 or not re.fullmatch(r"[A-Z]+-\d+", cells[0]) or not cells[2]:
            errors.append(f"{where}: malformed inventory row, expected {' | '.join(header)}")
            continue
        feature, status, _, evidence = cells
        if feature in ids:
            errors.append(f"{where}: duplicate feature {feature}")
        ids.add(feature)
        if status not in STATUSES:
            errors.append(f"{where}: unknown feature status {status!r}")
        supported = False
        for label, target, dest, _ in local_links(path, evidence):
            if not dest.is_relative_to(ROOT) or not dest.is_file():
                continue  # markdown_errors reports broken targets
            if dest.name == "README.md" and dest.is_relative_to(ROOT / "examples"):
                lines = dest.read_text(encoding="utf-8").splitlines()
                if dest.with_name("project.toml").is_file() and "## Expected output" in lines:
                    supported = True
                continue
            if dest.suffix not in {".mb", ".rs"}:
                continue
            if dest not in tests:
                tests[dest] = test_names(dest)
            if label in tests[dest] or (dest.suffix == ".rs" and label == "tests" and tests[dest]):
                supported = True
            else:
                errors.append(f"{where}: {feature} references missing test {label!r} in {target}")
        if status in {"Shipped", "Partial"} and not supported:
            errors.append(f"{where}: {feature} needs a test or example README link")
    if not has_header or not ids:
        errors.append(f"{INVENTORY}: missing feature table or rows")
    return errors


def main():
    paths = None if os.environ.get("FORCE_COMPILER") == "true" else changed_paths()
    manifests, dependencies = project_manifests()
    compiler, examples, analysis, _ = classify(paths, manifests, dependencies)
    docs = [ROOT / os.fsdecode(p) for p in git("ls-files", "-z", ":(icase)*.md").split(b"\0") if p]
    errors = markdown_errors(docs) + inventory_errors()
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
    print(f"CI scope: {scope}; checked {len(docs)} Markdown files and feature evidence")


if __name__ == "__main__":
    main()
