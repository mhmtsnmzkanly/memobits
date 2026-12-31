"""Compare internal source, isolated source and binary Core consumers."""
import os
import zlib
from pathlib import Path
from shutil import copytree, ignore_patterns
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
MB = os.environ.get("MB", "mb")


def mb(*args, data=b""):
    result = run([MB, *args], input=data, capture_output=True)
    if result.returncode:
        raise RuntimeError(f"{args}: {result.stderr.decode()}")
    return result.stdout


def compare(directory, app, library, data):
    source = ROOT / "libraries" / library
    binary = directory / f"{library}.wasm"
    mb("build", "--lib", "--core", "--project", source / "project.toml", "--output", binary)
    client = directory / app
    copytree(ROOT / "apps" / app, client, ignore=ignore_patterns("target"))
    manifest = client / "project.toml"
    original = manifest.read_text().replace("../../libraries/", (ROOT / "libraries").as_posix() + "/")
    outputs = []
    flags = ["--allow", "console", "--exit-code"]
    if app == "sign":
        modulus, signature = (
            (client / "vectors" / f"{name}.hex").read_text().strip()
            for name in ("modulus", "signature")
        )
        flags = ["--allow", "console,args", "--exit-code", "--", "verify", modulus, signature]
    for kind, memory in [("source", "internal"), ("source", "isolated"), ("binary", "isolated")]:
        start, rest = original.split(f"[dependencies.{library}]")
        _, sep, other = rest.partition("\n[")
        path = source if kind == "source" else binary
        manifest.write_text(start + f'[dependencies.{library}]\ntype = "{kind}"\n'
                            f'path = "{path.as_posix()}"\nimport = []\nmemory = "{memory}"\n'
                            + sep + other)
        artifact = directory / f"{app}-{kind}-{memory}.wasm"
        mb("build", "--core", "--project", manifest, "--output", artifact)
        for engine in ("wasmi", "wasmtime"):
            outputs.append(mb("run", "--engine", engine, artifact, *flags, data=data))
        print(app, kind, memory, artifact.stat().st_size)
    if app == "checksum":
        for name in ("crc32", "adler32"):
            line = f"{name} {getattr(zlib, name)(data):08x}".encode()
            if line not in outputs[0].splitlines():
                raise RuntimeError(f"expected {line!r}")
    if app == "sign" and outputs[0] != b"valid\n":
        raise RuntimeError("unexpected signature verification output")
    if not outputs[0] or len(set(outputs)) != 1:
        raise RuntimeError(f"{app} transcript mismatch: {outputs}")


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        compare(Path(work), "checksum", "checksums", bytes(range(256)) * 16 + b"!")
        compare(Path(work), "sign", "signatures", b"Test")
