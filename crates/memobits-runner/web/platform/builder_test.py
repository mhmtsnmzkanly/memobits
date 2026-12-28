"""Integration tests for the browser distribution builder. Requires prebuilt tools."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
import runpy

HERE = Path(__file__).resolve().parent


class BuilderTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.project = self.root / "project"
        shutil.copytree(HERE / "example", self.project)

    def build(self, dest, success=True):
        result = subprocess.run([sys.executable, str(HERE / "build.py"), str(self.project),
                                 str(self.root / dest)], capture_output=True, text=True)
        self.assertEqual(result.returncode == 0, success, result.stdout + result.stderr)
        return self.root / dest

    def test_cli_uses_its_own_tools_and_isolates_python(self):
        compiler = runpy.run_path(str(HERE / "build.py"))["compiler"]
        mb = Path(compiler()).resolve()
        # Neither a project-local Python module nor a stale script override
        # should be able to supply build tools to the installed command.
        (self.project / "json.py").write_text('raise RuntimeError("project module imported")')
        env = dict(os.environ, PYTHONPATH=str(self.project),
                   MEMOBITS_MB="missing-compiler", MEMOBITS_DESCRIPTOR="missing-descriptor")
        output = self.root / "Web site"

        def run():
            return subprocess.run([mb, "build", "--web", "--output", "../Web site"],
                                  cwd=self.project, env=env, capture_output=True, text=True)

        built = run()
        self.assertEqual(built.returncode, 0, built.stdout + built.stderr)
        wasm = (output / "app.wasm").read_bytes()
        descriptor = json.loads((output / "app.web.json").read_bytes())
        self.assertEqual(descriptor["sha256"], hashlib.sha256(wasm).hexdigest())
        self.assertEqual(descriptor["required"], ["custom"])
        self.assertFalse((self.project / "project.toml").exists())
        self.assertNotEqual(run().returncode, 0)
        self.assertEqual((output / "app.wasm").read_bytes(), wasm)
        shutil.rmtree(output)
        source = self.project / "src/main.mb"
        source.write_bytes(source.read_bytes() + b"\n@")
        rejected = run()
        self.assertNotEqual(rejected.returncode, 0)
        self.assertIn("main.mb", rejected.stderr)
        self.assertEqual(rejected.stdout, "")
        self.assertFalse(output.exists())

    def test_private_native_policy_is_never_published(self):
        for field in ({"storage": {"path": "local.sqlite"}}, {"storage": {"statements": {}}},
                      {"commands": {}}, {"nativeNetwork": {}}, {"dirs": {}}, {"tlsRoots": []}):
            (self.project / "policy.json").write_text(json.dumps({"grants": [], **field}))
            self.assertFalse(self.build("private", False).exists())

    def test_publication_failures(self):
        publish = runpy.run_path(str(HERE / "build.py"))["publish"]
        dest = self.root / "site"
        dest.mkdir()

        def partial_copy(source, target):
            target.mkdir()
            (target / "partial").write_bytes(b"partial")
            raise OSError("copy failed")

        with mock.patch.object(shutil, "copytree", partial_copy):
            with self.assertRaisesRegex(OSError, "copy failed"):
                publish(self.project, dest)
        self.assertEqual(list(dest.iterdir()), [])
        with mock.patch.object(Path, "rename", side_effect=OSError("rename failed")):
            with self.assertRaisesRegex(OSError, "rename failed"):
                publish(self.project, dest)
        self.assertEqual(list(dest.iterdir()), [])
        (dest / "mine").write_bytes(b"original")
        with self.assertRaises(OSError):
            publish(self.project, dest)
        self.assertEqual((dest / "mine").read_bytes(), b"original")
        self.assertEqual(set(self.root.iterdir()), {self.project, dest})
        (dest / "mine").unlink()
        publish(self.project, dest)
        self.assertTrue((dest / "policy.json").is_file())

    def test_worker_routes_are_selected_by_grants(self):
        path = self.project / "policy.json"
        policy = json.loads(path.read_text())
        policy["push"] = {"title": "Test title", "id": 1}
        policy["background"] = {"1": "./notice.txt"}
        path.write_text(json.dumps(policy))
        worker = (self.build("denied") / "offline.js").read_text()
        self.assertNotIn("Test title", worker)
        self.assertNotIn("./notice.txt", worker)
        policy["grants"].extend(["advanced.push", "advanced.background"])
        path.write_text(json.dumps(policy))
        worker = (self.build("allowed") / "offline.js").read_text()
        self.assertIn("Test title", worker)
        self.assertIn("./notice.txt", worker)
        policy["background"]["1"] = "https://example.invalid/notice.txt"
        path.write_text(json.dumps(policy))
        self.build("remote", False)

    def test_distribution_and_cache_versions(self):
        public = self.project / "public"
        public.mkdir()
        (public / "message.txt").write_text("first")
        first = self.build("first")
        subprocess.run(["node", "--check", str(first / "offline.js")], check=True)
        self.assertFalse((first / "app.json").exists())
        self.assertTrue((first / "app.wasm").exists())
        self.assertEqual(json.loads((first / "manifest.webmanifest").read_text())["name"],
                         "Memobits Notebook")
        (public / "message.txt").write_text("second")
        second = self.build("second")
        self.assertEqual((first / "app.wasm").read_bytes(), (second / "app.wasm").read_bytes())
        self.assertNotEqual((first / "offline.js").read_text(), (second / "offline.js").read_text())
        self.assertIn("message.txt", (second / "offline.js").read_text())
        self.build("first", False)
        self.assertEqual((first / "message.txt").read_text(), "first")

    def test_pwa_opt_out(self):
        policy = self.project / "policy.json"
        data = json.loads(policy.read_text())
        data["pwa"] = False
        policy.write_text(json.dumps(data))
        out = self.build("plain")
        self.assertFalse((out / "offline.js").exists())
        self.assertFalse((out / "manifest.webmanifest").exists())

    def test_invalid_inputs(self):
        manifest = self.project / "project.toml"
        manifest.write_text("[package]")
        self.build("ambiguous", False)
        manifest.unlink()
        policy = self.project / "policy.json"
        original = policy.read_text()
        policy.write_text('{"grants": "ui"}')
        self.build("invalid", False)
        policy.unlink()
        policy.symlink_to(self.project / "src" / "main.mb")
        self.build("symlink-policy", False)
        policy.unlink()
        policy.write_text(original)
        public = self.project / "public"
        public.mkdir()
        (public / "script.js").write_text("alert(1)")
        self.build("script", False)
        (public / "script.js").unlink()
        (public / "link.txt").symlink_to(policy)
        self.build("symlink-asset", False)
        (public / "link.txt").unlink()
        (public / "APP.JSON").write_text("{}")
        self.build("locator-alias", False)
        (public / "APP.JSON").unlink()
        (public / "bad name.txt").write_text("bad")
        self.build("bad-name", False)
        self.assertFalse((self.root / "script").exists())


if __name__ == "__main__":
    unittest.main()
