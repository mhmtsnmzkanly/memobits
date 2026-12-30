"""Generate public synthetic input and verify the Memobits importer."""
import argparse
import json
import os
import pathlib
import shutil
import subprocess
import tempfile
import time

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MB = os.environ.get("MEMOBITS_MB", str(ROOT / "target/debug/mb"))


def fingerprint(data):
    value = 2166136261
    for byte in data:
        value = ((value ^ byte) * 16777619) & 0xffffffff
    return value


def check(data, rows, quantity, errors=0):
    start = time.monotonic()
    run = subprocess.run(
        [str(MB), "run", "--project", str(HERE / "project.toml"), "--allow", "console",
         "--no-fuel-limit"], input=data, capture_output=True)
    expected = (f"rows={rows} errors={errors} quantity={quantity} "
                f"bytes={len(data)} fingerprint={fingerprint(data)}").encode()
    assert expected in run.stdout, (run.returncode, run.stdout[-500:], run.stderr)
    assert run.returncode == 0, run.stderr
    print(f"{len(data)} bytes, {rows} rows, {errors} errors, "
          f"{time.monotonic() - start:.3f}s")


def parity():
    # Stage the exact application parser sources without the console adapter.
    with tempfile.TemporaryDirectory(prefix="mb-import-parity-") as tmp:
        path = pathlib.Path(tmp)
        (path / "src").mkdir()
        for name in ("importer.mb", "json_input.mb"):
            shutil.copy(HERE / "src" / name, path / "src" / name)
        portable = ROOT / "crates/memobits-core/portable"
        (path / "project.toml").write_text(
            '[package]\nname = "import-parity"\nversion = "0.1.0"\n'
            '[host.cli]\nentry = "main::main"\nallocator = "growable"\n'
            f'[dependencies.portable]\ntype = "source"\npath = "{portable}"\nimport = []\n')
        sample = b'[{"id":12,"quantity":3},{"quantity":9,"id":7}]'
        (path / "src/main.mb").write_text('''use importer;
use json_input;
fn main() -> i32 {
    let text := `''' + sample.decode() + '''`;
    var parser := importer::create();
    var json := json_input::create();
    loop i in 0..text.len() {
        let byte := text.byte_at(i) ?? 0u8;
        let chunk: List<u8> = [byte];
        json.feed(chunk.borrow(), parser.share());
    }
    var csv := importer::create();
    let csv_text := "12,3";
    loop i in 0..csv_text.len() { csv.feed(csv_text.byte_at(i) ?? 0u8); }
    csv.feed(10);
    let second := "7,9";
    loop i in 0..second.len() { csv.feed(second.byte_at(i) ?? 0u8); }
    csv.feed(10);
    csv.finish();
    if json.finish() && parser.rows == 2 && parser.total == 12
        && csv.rows == 2 && csv.total == 12
        && parser.fingerprint == ''' + str(fingerprint(sample)) + '''u32 { 42 } else { 1 }
}
''')
        wasm = path / "guest.wasm"
        subprocess.run([str(MB), "build", "--core", "--project", str(path / "project.toml"),
                        "--output", str(wasm)], check=True)
        native = subprocess.run([str(MB), "run", str(wasm)], capture_output=True, check=True)
        assert b"Result: i32(42)" in native.stdout, native.stdout
        subprocess.run(["node", str(ROOT / "crates/memobits-runner/web/verify-browser.cjs"),
                        str(wasm), "42"], cwd=ROOT, check=True)


def loopback():
    from http.server import BaseHTTPRequestHandler, HTTPServer
    from threading import Thread
    received = []

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            received.append((self.path, self.rfile.read(int(self.headers["Content-Length"]))))
            self.send_response(200)
            self.end_headers()

        def log_message(self, *args):
            pass

    with HTTPServer(("127.0.0.1", 0), Handler) as server:
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            command = ["python3", str(HERE / "submit.py"), "--port",
                       str(server.server_address[1])]
            good = subprocess.run(command, input=b"1,2\n", capture_output=True)
            assert good.returncode == 0, good.stderr
            assert len(received) == 1 and received[0][0] == "/imports"
            assert b"rows=1 errors=0 quantity=2" in received[0][1]
            bad = subprocess.run(command, input=b"bad,2\n", capture_output=True)
            assert bad.returncode != 0 and len(received) == 1
        finally:
            server.shutdown()
            thread.join()
    print("Loopback submission and rejection passed")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("--rows", type=int, default=20000)
    args.add_argument("--browser", action="store_true")
    args.add_argument("--loopback", action="store_true")
    options = args.parse_args()
    assert 1 <= options.rows <= 999999
    count = options.rows
    csv = b"".join(f'{i + 1},{i % 100}\n'.encode() for i in range(count))
    check(csv, count, sum(i % 100 for i in range(count)))
    asset = bytes(range(256)) * 1024
    run = subprocess.run([str(MB), "run", "--project", str(HERE / "project.toml"),
                          "--allow", "console", "--no-fuel-limit"],
                         input=b"\x00" + asset, capture_output=True, check=True)
    expected = (f"rows=0 errors=0 quantity=0 bytes={len(asset)} "
                f"fingerprint={fingerprint(asset)}").encode()
    assert expected in run.stdout, run.stdout
    print(f"Binary asset fingerprint verified for {len(asset)} bytes")
    check(b'1,2\nbad,3\n"4",5\n', 2, 7, 1)
    data = json.dumps([{"id": i + 1, "quantity": i % 100}
                       for i in range(min(count, 1000))], separators=(",", ":")).encode()
    check(data, min(count, 1000), sum(i % 100 for i in range(min(count, 1000))))
    if options.browser:
        parity()
    if options.loopback:
        loopback()
