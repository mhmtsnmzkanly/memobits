"""Exercise mb serve on loopback with a generated distribution and an ephemeral port."""
import http.client
import json
from pathlib import Path
import runpy
import socket
import subprocess
import tempfile
import threading
import unittest
from urllib.parse import urlsplit

MB = Path(runpy.run_path(str(Path(__file__).with_name("build.py")))["compiler"]()).resolve()


class PreviewTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        app = self.root / "app"
        self.site = self.root / "Web site"
        subprocess.run([MB, "init", "--web", app], check=True)
        (app / "public").mkdir()
        (app / "public/message.txt").write_bytes(b"first")
        subprocess.run([MB, "build", "--web", "--project", app, "--output", self.site], check=True)

    def test_routes_and_lifetime(self):
        (self.site / "private.json").write_bytes(b"private")
        process = subprocess.Popen([MB, "serve", self.site, "--port", "0"],
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        timeout = threading.Timer(15, process.kill)
        timeout.start()
        try:
            line = process.stdout.readline().strip()
            if not line:
                self.fail(process.stderr.read())
            url = urlsplit(line)
            self.assertEqual(url.hostname, "127.0.0.1")
            self.assertGreater(url.port, 0)
            second = subprocess.run([MB, "serve", self.site, "--port", str(url.port)],
                                    capture_output=True, timeout=5)
            self.assertNotEqual(second.returncode, 0)
            self.assertEqual(second.stdout, b"")

            def request(route, method="GET", host=None):
                conn = http.client.HTTPConnection(url.hostname, url.port, timeout=3)
                try:
                    conn.request(method, route, headers={"Host": host} if host else {})
                    result = conn.getresponse()
                    return result.status, result.getheader("Content-Type"), result.read()
                finally:
                    conn.close()

            self.assertEqual(request("/")[2], (self.site / "index.html").read_bytes())
            self.assertEqual(request("/app.wasm", "HEAD"), (200, "application/wasm", b""))
            self.assertEqual(request("/app.wasm")[2], (self.site / "app.wasm").read_bytes())
            self.assertEqual(request("/boot.mjs")[1], "text/javascript")
            (self.site / "message.txt").write_bytes(b"second")
            self.assertEqual(request("/message.txt")[2], b"first")
            for route in ["/private.json", "/.mb-preview.json", "/../app.wasm", "/%2e%2e/app.wasm",
                          "/a/../index.html", "/..\\index.html", "//index.html", "/app.wasm:other",
                          "/C:/index.html", "/APP.WASM", "/%69ndex.html", "/src/main.mb"]:
                self.assertIn(request(route)[0], (400, 404), route)
            self.assertEqual(request("/", host="example.invalid")[0], 403)
            self.assertEqual(request("/", "POST")[0], 501)
        finally:
            timeout.cancel()
            process.terminate()
            stdout, stderr = process.communicate(timeout=5)
        self.assertEqual(stdout + stderr, "")
        with self.assertRaises(OSError):
            socket.create_connection((url.hostname, url.port), timeout=1).close()

    def test_invalid_roots_and_contents(self):
        def reject(root, port="0"):
            result = subprocess.run([MB, "serve", root, "--port", port],
                                    capture_output=True, timeout=5)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")
            self.assertTrue(result.stderr)

        reject(self.root / "app")
        reject(self.site, "65536")
        inventory = self.site / ".mb-preview.json"
        initial = inventory.read_bytes()
        data = json.loads(initial)
        data["../app/policy.json"] = data["policy.json"]
        inventory.write_text(json.dumps(data))
        reject(self.site)
        inventory.write_bytes(initial)
        asset = self.site / "message.txt"
        asset.write_bytes(b"tampered")
        reject(self.site)
        asset.unlink()
        outside = self.root / "outside"
        outside.write_bytes(b"first")
        try:
            asset.symlink_to(outside)
        except OSError:  # Windows may require an explicit developer grant.
            return
        reject(self.site)


if __name__ == "__main__":
    unittest.main()
