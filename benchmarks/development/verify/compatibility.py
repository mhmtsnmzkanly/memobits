"""Exercise independent reader fixtures and whole-directory rollback."""
import json
import shutil

from support import HERE, ROOT, OK, digest, require, run

RESULT = "Result: i32(42)"


def frozen(work, runtime, report):
    path = work / "args.wasm"
    for engine in report["engines"]:
        args = runtime, "run", "--engine", engine, path
        path.write_bytes(bytes.fromhex((HERE / "v1-rejected.hex").read_text()))
        run(*args, cwd=work, rejection="unsupported version")
        path.write_bytes(bytes.fromhex((HERE / "v2.hex").read_text()))
        locator = path.with_suffix(".json")
        shutil.copyfile(HERE / "v2.json", locator)
        run(*args, cwd=work, expected=RESULT)
        locator.unlink()
        report["checks"].append(f"{engine}/frozen-v2+reject-v1")


def hashes(folder):
    return {p.relative_to(folder): digest(p) for p in folder.rglob("*") if p.is_file()}


def restore(work, dist):
    archive = shutil.make_archive(str(dist), "zip", dist)
    snapshot = hashes(dist)
    shutil.rmtree(dist)
    restored = work / (dist.name + "-restored")
    shutil.unpack_archive(archive, restored)
    require(hashes(restored) == snapshot, "incomplete archive")
    return restored


def package(work, mb, runtime, report, mode):
    src = work / (mode + "-src")
    shutil.copytree(ROOT / "examples/apps/binary-package", src,
                    ignore=shutil.ignore_patterns("target", "memobits.lock"))
    manifest = src / "app/project.toml"
    text = manifest.read_text()
    if mode in ("internal", "isolated"):
        text = text.replace('"binary"', '"source"').replace('"target/codec.wasm"', '"../codec"')
        text = text.replace('"isolated"', f'"{mode}"')
    else:
        run(mb, "build", "--core", "--lib", "--project", src / "codec/project.toml",
            "--output", src / "app/target/codec.wasm", cwd=work)
        if mode == "external":
            text += "external = true\n"
    manifest.write_text(text)
    run(mb, "lock", "--project", manifest, cwd=work)
    lock = manifest.with_name("memobits.lock")
    original = lock.read_text()
    require(original.startswith("format_version = 2"), "unexpected lock format")
    lock.write_text(original.replace("format_version = 2", "format_version = 1", 1))
    run(mb, "lock", "--check", "--project", manifest, cwd=work,
        rejection="unsupported memobits.lock format version 1")
    run(mb, "lock", "--project", manifest, cwd=work)
    run(mb, "lock", "--check", "--project", manifest, cwd=work)
    dist = work / mode
    output = dist / "app.wasm"
    build = mb, "build", "--core", "--locked", "--project", manifest, "--output", output
    run(*build, cwd=work)
    meta = json.loads(output.with_suffix(".json").read_text())
    model = "internal" if mode == "internal" else "isolated"
    require(meta["format_version"] == 2 and meta["dependency_memory"] == {"codec": model},
            f"unexpected dependency memory for {mode}")
    deps = meta["dependencies"]
    require(len(deps) == int(mode != "internal") and
            all(bool(d["path"]) == (mode == "external") for d in deps), f"unexpected linkage for {mode}")
    before = hashes(dist)
    lock.write_text(original.replace("format_version = 2", "format_version = 1", 1))
    run(*build, cwd=work, rejection="unsupported memobits.lock format version 1")
    require(hashes(dist) == before, "failed build damaged files")
    shutil.rmtree(src)
    run(runtime, "run", output, cwd=work, expected=RESULT)
    restored = restore(work, dist)
    output = restored / "app.wasm"
    locator = output.with_suffix(".json")
    shutil.copyfile(HERE / "v2.json", locator)
    run(runtime, "run", output, cwd=work, rejection="locator identity, path or hash mismatch")
    if mode == "external":
        locator.write_text(json.dumps(meta))
        (restored / "app.wasm.dependencies/dependency-0000.wasm").write_bytes(output.read_bytes())
        run(runtime, "run", output, cwd=work, rejection="SHA-256 mismatch")
    rollback = work / (mode + "-rollback")
    shutil.unpack_archive(str(dist) + ".zip", rollback)
    require(hashes(rollback) == before, "rollback changed files")
    for engine in report["engines"]:
        run(runtime, "run", rollback / "app.wasm", "--engine", engine, cwd=work, expected=RESULT)
    report["checks"].append(f"rollback/{mode}")


def owned_bytes(work, mb, runtime, report):
    fixture = HERE / "owned-bytes"
    ignore = shutil.ignore_patterns("target", "memobits.lock", "*.wasm", "*.json")
    codec = work / "bytes-codec"
    shutil.copytree(fixture / "codec", codec, ignore=ignore)
    library = codec / "codec.wasm"
    run(mb, "build", "--core", "--lib", "--project", codec / "project.toml",
        "--output", library, cwd=work)
    library_hash = digest(library)
    payload = library.read_bytes()
    shutil.rmtree(codec)

    # run.py stages a matching mb beside each mb-runtime. Build the caller
    # with the library writer, then with the reader's compiler on cross runs.
    compilers = [("writer", mb)]
    reader_mb = runtime.with_name(mb.name)
    if reader_mb != mb:
        compilers.append(("reader", reader_mb))
    for role, compiler in compilers:
        app = work / f"bytes-{role}-src"
        shutil.copytree(fixture / "app", app, ignore=ignore)
        (app / "codec.wasm").write_bytes(payload)
        dist = work / f"bytes-{role}"
        run(compiler, "build", "--core", "--project", app / "project.toml",
            "--output", dist / "app.wasm", cwd=work)
        shutil.rmtree(app)
        meta = json.loads((dist / "app.json").read_text())
        require(meta["format_version"] == 2 and meta["dependency_memory"] == {"codec": "isolated"}
                and len(meta["dependencies"]) == 1 and meta["dependencies"][0]["path"],
                f"unexpected owned byte package linkage for {role}")
        restored = restore(work, dist)
        sidecar = restored / "app.wasm.dependencies/dependency-0000.wasm"
        require(digest(sidecar) == library_hash, f"{role} app changed the byte library")
        for engine in report["engines"]:
            run(runtime, "run", restored / "app.wasm", "--engine", engine,
                cwd=work, expected=RESULT)
            report["checks"].append(f"owned-bytes/{role}-app/{engine}")


def rehearse(work, mb, runtime, report):
    frozen(work, runtime, report)
    dist = work / "component-set"
    dist.mkdir()
    for suffix in (".wasm", ".wit", ".json"):
        shutil.move(work / ("component" + suffix), dist)
    component = restore(work, dist) / "component.wasm"
    run(runtime, "run", component, cwd=work, expected=OK,
        rejection="built without the wasmtime feature" if report["mode"] == "light" else None)
    report["checks"].append("component-archive")
    for mode in ["internal", "isolated", "bundled", "external"]:
        package(work, mb, runtime, report, mode)
    owned_bytes(work, mb, runtime, report)
