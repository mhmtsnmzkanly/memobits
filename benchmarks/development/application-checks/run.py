"""Exercise real CLI, HTTP, SQLite and browser examples without rebuilding Rust."""
import argparse
from functools import partial
import hashlib
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from threading import Thread

ROOT = Path(__file__).resolve().parents[3]
IMPORT = ROOT / "examples/data/import-stream"
MB = Path(os.environ.get("MEMOBITS_MB", ROOT / "target/release/mb")).resolve()
RUNTIME = Path(os.environ.get("MEMOBITS_RUNTIME", ROOT / "target/debug/mb-runtime")).resolve()


def imports():
    sys.path.insert(0, str(IMPORT))
    from verify import fingerprint

    cases = 0

    def check(data, summary=None, errors=0):
        nonlocal cases
        out = subprocess.check_output(
            [MB, "run", "--project", IMPORT / "project.toml", "--allow", "console"],
            input=data, timeout=15).decode().splitlines()
        if summary is None:
            expected = ["invalid JSON input", "Result: i32(1)"]
        else:
            rows, total = summary
            expected = [f"rows={rows} errors={errors} quantity={total} bytes={len(data)} "
                        f"fingerprint={fingerprint(data)}", f"Result: i32({int(errors > 0)})"]
        assert out == expected, (data[-64:], expected, out)
        cases += 1

    # Pad so each interior byte boundary of the sample reaches offset 4096.
    sample = b'{"quantity":999999,"id":1}]'
    for split in range(1, len(sample)):
        check(b'[' + b' ' * (4095 - split) + sample, (1, 999999))
    csv = b'"1","999999"\r\n2,0'
    for split in range(1, len(csv)):
        count, extra = divmod(4096 - split, 4)
        check(b'1,0\n' * (count - extra) + b'1,00\n' * extra + csv, (count + 2, 999999))
    for obj in [b'{"id":1,"id":1,"quantity":0}', b'{"id":1,"quantity":1000000}',
                b'{"id":12345678901234567890,"quantity":0}', b'{"id":[1],"quantity":0}',
                b'{"id":1,"quantity":0', b'{"id":1,"quantity":0}]x',
                b'{"id":1,"quantity":"\xff"}']:
        check(b'[{"id":2,"quantity":3},' + obj + b']')
    for line in [b'1,', b'1,"2""3"', b'\xef\xbb\xbf1,2', b'1,\x00', b'1,\xff']:
        check(line + b'\n2,4', (1, 4), errors=1)
    print(f"{cases} block alignments and invalid inputs passed", flush=True)


def offline(temp):
    class Handler(SimpleHTTPRequestHandler):
        def log_message(self, *args):
            pass

    project = temp / "notebook"
    site = temp / "site"
    subprocess.run([MB, "init", "--web", project.name], cwd=temp, check=True)
    subprocess.run([MB, "build", "--web", "--project", project, "--output", site], check=True)
    print("notebook", hashlib.sha256((site / "app.wasm").read_bytes()).hexdigest(), flush=True)
    with ThreadingHTTPServer(("127.0.0.1", 0), partial(Handler, directory=site)) as server:
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            subprocess.run(["node", Path(__file__).with_name("offline.cjs"),
                            str(server.server_port)], timeout=90, check=True)
        finally:
            server.shutdown()
            thread.join()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--soak", type=int, default=0, help="additional stock service seconds")
    args = parser.parse_args()
    if not __debug__ or args.soak < 0:
        parser.error("Enable Python assertions and specify nonnegative soak time")
    os.environ.update(MEMOBITS_MB=str(MB), PYTHONDONTWRITEBYTECODE="1")
    for path in (MB, RUNTIME):
        print(path, hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
    sys.dont_write_bytecode = True
    imports()

    def run(*args):
        subprocess.run([sys.executable, *args], cwd=ROOT, check=True)

    for rows in (1000, 10000):
        run(IMPORT / "verify.py", "--rows", str(rows),
            *(["--browser", "--loopback"] if rows == 10000 else []))
    with tempfile.TemporaryDirectory(prefix="mb-apps-") as temp:
        offline(Path(temp))
        for app in ("stock-service", "board"):
            project = ROOT / "examples/services" / app
            wasm = Path(temp) / (app + ".wasm")
            run("examples/libraries/mb-http/build.py", project, wasm)
            print(app, hashlib.sha256(wasm.read_bytes()).hexdigest(), flush=True)
            opts = ["--browser"] if app == "board" else ["--soak", str(args.soak)]
            run(project / "verify.py", "--runtime", RUNTIME, "--wasm", wasm, *opts)


if __name__ == "__main__":
    main()
