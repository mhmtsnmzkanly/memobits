"""Exercise candidate checks without requiring a second toolchain."""
import unittest
from unittest.mock import patch
import json

from run import candidate_identity


class CandidateTests(unittest.TestCase):
    def pair(self, **changes):
        identity = dict(version="0.1.0", target="test", revision=None, profile="default",
                        engines=["wasmi", "wasmtime"],
                        formats=dict(artifact=2, package=12, provider=1))
        runtime = dict(identity, tool="mb-runtime")
        runtime.update(changes)
        with patch("run.run", side_effect=[json.dumps(dict(identity, tool="mb")),
                                           json.dumps(runtime)]):
            return candidate_identity("mb", "mb-runtime", ".", dict(
                mode="default", engines=identity["engines"]))

    def test_unstamped_pair(self):
        self.assertIsNone(self.pair()["revision"])

    def test_inconsistent_tools(self):
        for key, value in dict(tool="mb", profile="light", engines=["wasmi"],
                               version="0.2", target="other", revision="other",
                               formats=dict(artifact=3, package=12, provider=1)).items():
            with self.subTest(field=key), self.assertRaises(RuntimeError):
                self.pair(**{key: value})


if __name__ == "__main__":
    unittest.main()
