#!/usr/bin/env python3
"""Build a self-contained Memobits browser application without user JavaScript."""
import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = Path(__file__).resolve().parent
RUNTIME = ["http-response.mjs", "audio.mjs", "jobs.mjs", "job-worker.mjs", "advanced.mjs", "broker.mjs", "gpu.mjs", "graphics.mjs", "services.mjs", "system.mjs", "ui.mjs",
           "session.mjs", "transport.mjs", "worker.mjs", "boot.mjs"]


def compiler():
    if "MEMOBITS_MB" in os.environ:
        return os.environ["MEMOBITS_MB"]
    # Recognize only the two known layouts. Never discover executables by
    # walking potential project roots above the installed SDK.
    name = "mb.exe" if os.name == "nt" else "mb"
    if HERE.parts[-4:] == ("share", "memobits", "web", "platform"):
        return str(HERE.parents[3] / name)
    if HERE.parts[-4:] == ("crates", "memobits-runner", "web", "platform"):
        return str(HERE.parents[3] / "target" / "debug" / name)
    raise ValueError("unknown SDK layout, set MEMOBITS_MB to the compiler path")


def file_digest(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.digest()


def icon(size):
    def chunk(tag, data):
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data) & 0xffffffff)
    rows = bytearray()
    for y in range(size):
        rows.append(0)
        for x in range(size):
            u, v = x / size, y / size
            book = .23 < u < .77 and .17 < v < .83
            line = .33 < u < .67 and any(abs(v - t) < .014 for t in (.36, .48, .60))
            rows.extend((232, 238, 250, 255) if book and not line else (37, 63, 114, 255))
    return b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", size, size, 8, 6, 0, 0, 0)) + chunk(b"IDAT", zlib.compress(rows)) + chunk(b"IEND", b"")


def publish(dist, output):
    # Finish copying on the destination filesystem before exposing any files.
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent, prefix=".mb-web-") as scratch:
        staged = Path(scratch) / "dist"
        shutil.copytree(dist, staged)
        if output.is_symlink():
            raise FileExistsError(output)
        # Windows cannot rename over an empty directory. Restore that empty
        # destination if publication fails, without touching a competing writer.
        removed = os.name == "nt" and output.exists()
        if removed:
            output.rmdir()
        try:
            staged.rename(output)
        except OSError:
            if removed and not output.exists() and not output.is_symlink():
                output.mkdir()
            raise


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("project", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    project, output = args.project.resolve(), args.output.absolute()
    if os.path.lexists(project / "project.toml"):
        parser.error("a Web project uses policy.json and src/ without a project.toml")
    if output.is_symlink() or (output.exists() and (not output.is_dir() or any(output.iterdir()))):
        parser.error("output must be absent or an empty directory")
    if output.resolve() == project or project in output.resolve().parents:
        parser.error("output must be outside the source project")
    if (project / "policy.json").is_symlink() or (project / "src").is_symlink():
        parser.error("policy and source directory cannot be symlinks")
    policy = json.loads((project / "policy.json").read_text(encoding="utf-8"))
    if not isinstance(policy, dict) or not isinstance(policy.get("grants"), list) or not all(isinstance(g, str) for g in policy["grants"]):
        parser.error("policy must contain a grants list")
    # A Web policy is published verbatim. Reject known operator-only
    # native fields before launching any compiler or creating the site.
    storage = policy.get("storage")
    if (any(field in policy for field in ("nativeNetwork", "commands", "dirs", "tlsRoots", "stopOnResult"))
            or isinstance(storage, dict) and ("path" in storage or "statements" in storage)):
        parser.error("native operator settings cannot be published as a Web policy")
    with tempfile.TemporaryDirectory(prefix="memobits-web-") as tmp:
        stage = Path(tmp)
        src, dist = stage / "src", stage / "dist"
        src.mkdir()
        dist.mkdir()
        # Older embedded tool pairs supply a separate descriptor and
        # have no SDK discovery. The integrated CLI resolves the same SDK
        # as its editor, including the source paths used in trap metadata.
        legacy = "MEMOBITS_DESCRIPTOR" in os.environ
        if legacy:
            for file in HERE.glob("*.mb"):
                shutil.copyfile(file, src / file.name)
        for file in (project / "src").iterdir():
            if file.is_symlink() or not file.is_file() or file.suffix != ".mb" or (src / file.name).exists():
                raise ValueError("source must contain unique regular .mb files: " + file.name)
            shutil.copyfile(file, src / file.name)
        if not (src / "main.mb").exists():
            raise ValueError("missing main.mb")
        if legacy:
            (stage / "project.toml").write_text('[package]\nname = "web-application"\n\n' + (HERE / "imports.toml").read_text(encoding="utf-8"), encoding="utf-8")
        else:
            (stage / "policy.json").write_text(json.dumps(policy), encoding="utf-8")
        mb = compiler()
        descriptor = [os.environ["MEMOBITS_DESCRIPTOR"]] if "MEMOBITS_DESCRIPTOR" in os.environ else [mb, "web-descriptor"]
        subprocess.run([mb, "build", "--core", "--project", str(stage / "project.toml"), "--output", str(dist / "app.wasm")], check=True)
        with (dist / "app.web.json").open("wb") as dest:
            subprocess.run([*descriptor, str(dist / "app.wasm")], stdout=dest, check=True)
        (dist / "app.json").unlink(missing_ok=True)  # Native runner locator is not a browser artifact.
        for name in RUNTIME:
            shutil.copyfile(HERE / name, dist / name)
        for name in ("host.mjs", "isolated-limits.mjs"):
            shutil.copyfile(HERE.parent / name, dist / name)
        shutil.copyfile(HERE / "index.html", dist / "index.html")
        jobs = policy.get("jobs", {})
        if not isinstance(jobs, dict) or len(jobs) > 16:
            raise ValueError("invalid jobs")
        for key, source in jobs.items():
            if not re.fullmatch(r"[1-9][0-9]{0,5}", key) or not isinstance(source, str) or not re.fullmatch(r"[A-Za-z0-9_-]+\.mb", source):
                raise ValueError("invalid job source")
            jobfile = project / "jobs" / source
            if jobfile.is_symlink() or (project / "jobs").is_symlink() or not jobfile.is_file():
                raise ValueError("missing job source")
            jobproject = stage / ("job-src-" + key)
            (jobproject / "src").mkdir(parents=True)
            shutil.copyfile(jobfile, jobproject / "src" / "main.mb")
            (jobproject / "policy.json").write_text('{"grants":[]}')
            jobdist = stage / ("job-dist-" + key)
            subprocess.run([sys.executable, "-I", "-S", "-B", "-X", "utf8", str(HERE / "build.py"), str(jobproject), str(jobdist)], check=True)
            shutil.copyfile(jobdist / "app.wasm", dist / ("job-" + key + ".wasm"))
            shutil.copyfile(jobdist / "app.web.json", dist / ("job-" + key + ".web.json"))
        (dist / "policy.json").write_text(json.dumps(policy, ensure_ascii=False), encoding="utf-8")
        public = project / "public"
        if public.is_symlink():
            raise ValueError("public directory cannot be a symlink")
        if public.exists():
            if public.is_symlink():
                raise ValueError("public directory cannot be a symlink")
            for file in public.iterdir():
                if file.is_symlink() or not file.is_file() or not re.fullmatch(r"[A-Za-z0-9_-]+\.[A-Za-z0-9]+", file.name) or file.name.lower() == "app.json" or (dist / file.name).exists() or file.suffix.lower() not in (".png", ".jpg", ".jpeg", ".webp", ".txt", ".json", ".mp3", ".wav", ".ogg", ".mp4", ".webm"):
                    raise ValueError("unsupported or duplicate public asset: " + file.name)
                shutil.copyfile(file, dist / file.name)
        if policy.get("pwa") is True:
            for size in (192, 512):
                path = dist / ("icon-%d.png" % size)
                if path.exists():
                    raise ValueError("duplicate icon")
                path.write_bytes(icon(size))
            title = policy.get("title", "Memobits application")
            if not isinstance(title, str) or not 1 <= len(title) <= 80:
                raise ValueError("invalid application title")
            manifest = {"name": title, "short_name": title[:24], "start_url": "./",
                        "scope": "./", "display": "standalone", "background_color": "#f4f6fb",
                        "theme_color": "#253f72", "icons": [
                            {"src": "icon-%d.png" % n, "sizes": "%dx%d" % (n,n), "type": "image/png"} for n in (192,512)]}
            (dist / "manifest.webmanifest").write_text(json.dumps(manifest))
        # Record only generated files. Extra files added later must never
        # appear in the local preview, even with a public asset extension.
        files = {p.name: file_digest(p) for p in dist.iterdir() if p.is_file()}
        if policy.get("pwa") is True:
            names = sorted(files)
            digest = hashlib.sha256()
            template = (HERE / "offline.js").read_text(encoding="utf-8")
            digest.update(template.encode())
            for name in names:
                digest.update(name.encode())
                digest.update(files[name])
            script = template.replace("/* FILES */ []", json.dumps(names)).replace("/* VERSION */ " + chr(34) * 2, json.dumps(digest.hexdigest()))
            background = policy.get("background", {}) if "advanced.background" in policy["grants"] else {}
            if not isinstance(background, dict) or len(background) > 16:
                raise ValueError("invalid background routes")
            for key, route in background.items():
                if not re.fullmatch(r"[1-9][0-9]{0,5}", key) or not isinstance(route, str) or not re.fullmatch(r"\./[A-Za-z0-9_-]+\.txt", route):
                    raise ValueError("background routes must be local text files")
            push = policy.get("push") if "advanced.push" in policy["grants"] else None
            if push is not None and (not isinstance(push, dict) or
                type(push.get("id")) is not int or not 1 <= push["id"] <= 999999 or
                not isinstance(push.get("title"), str) or not 1 <= len(push["title"]) <= 80):
                raise ValueError("invalid push policy")
            script = script.replace("/* PUSH */ null", json.dumps(push))
            script = script.replace("/* BACKGROUND */ {}", json.dumps(background))
            (dist / "offline.js").write_text(script, encoding="utf-8")
            files["offline.js"] = file_digest(dist / "offline.js")
        (dist / ".mb-preview.json").write_text(
            json.dumps({name: digest.hex() for name, digest in files.items()}, sort_keys=True),
            encoding="utf-8")
        publish(dist, output)
    print("Built", output)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError:
        sys.exit(1)  # The failing command already printed its diagnostic.
    except (OSError, ValueError) as error:
        sys.exit(f"Web build failed: {error}")
