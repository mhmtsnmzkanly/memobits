"""Bind two installed operation reports to their Linux archives and source revision."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tomllib
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[3]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def record(archives, reports, revision):
    revision = subprocess.check_output(["git", "rev-parse", "--verify", revision + "^{commit}"],
                                       cwd=ROOT, text=True).strip()
    lock = subprocess.check_output(["git", "show", revision + ":Cargo.lock"], cwd=ROOT)
    result = {"revision": revision, "lock_sha256": digest(lock),
              "dependencies": [[p["name"], p["version"]] for p in tomllib.loads(lock.decode())["package"]],
              "profiles": {}}
    for mode in ("light", "default"):
        raw = (reports / f"scope-{mode}.json").read_bytes()
        scope = json.loads(raw)
        info = scope["identity"]
        if info["profile"] != mode or info["revision"] != revision or not scope["checks"]:
            raise ValueError("wrong or missing scope report")
        for key in ("sdk", "browser", "node", "fixtures", "python"):
            if scope[key] != result.setdefault(key, scope[key]):
                raise ValueError(f"mismatched {key} between profiles")
        archive = archives / f'mb-{info["target"]}-{mode}.zip'
        with archive.open("rb") as data:
            sha = hashlib.file_digest(data, "sha256").hexdigest()
        if archive.with_suffix(".zip.sha256").read_text() != f"{sha}  {archive.name}\n":
            raise ValueError("archive checksum mismatch")
        expected = dict(scope["tools"])
        expected.update({"share/memobits/web/" + path: h for path, h in scope["sdk"].items()})
        with ZipFile(archive) as package:
            if sorted(package.namelist()) != sorted(expected):
                raise ValueError("archive members do not match installation")
            for path, checksum in expected.items():
                if digest(package.read(path)) != checksum:
                    raise ValueError(f"archive differs from installed file {path}")
        result["profiles"][mode] = dict(identity=info, tools=scope["tools"], archive=archive.name,
                                         archive_sha256=sha, scope_sha256=digest(raw))
    for key in ("sdk", "fixtures"):
        result[key + "_sha256"] = digest(json.dumps(result.pop(key), sort_keys=True).encode())
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, required=True)
    parser.add_argument("--reports", type=Path, required=True)
    parser.add_argument("--revision", required=True)
    print(json.dumps(record(**vars(parser.parse_args())), indent=2))
