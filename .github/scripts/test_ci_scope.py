"""Routing tests; run without a Rust toolchain."""
import unittest

from ci_scope import classify


class ScopeTests(unittest.TestCase):
    projects = ["examples/guide", "examples/games/snake", "examples/apps/repl"]

    def test_docs_only(self):
        self.assertEqual(
            classify(["docs/language/decisions.md", "README.md", ".github/README.md", ".github/CI.md"], self.projects),
            (False, [], False, [".github/CI.md", ".github/README.md", "README.md", "docs/language/decisions.md"]),
        )

    def test_example_source_and_readme(self):
        self.assertEqual(
            classify(
                ["examples/games/snake/src/main.mb", "examples/games/snake/README.md"],
                self.projects,
            ),
            (False, ["examples/games/snake"], False, ["examples/games/snake/README.md"]),
        )

    def test_fixture_and_mixed_changes(self):
        self.assertEqual(
            classify(
                ["crates/memobits-cli/tests/fixtures/a.mb", "examples/guide/src/main.mb"],
                self.projects,
            ),
            (True, ["examples/guide"], False, []),
        )
        for path in ("Cargo.lock", ".github/workflows/full-ci.yml", "docs/compiler/tools/equivalence.sh"):
            self.assertTrue(classify([path], self.projects)[0])

    def test_removed_project_and_dependencies(self):
        self.assertEqual(
            classify(["examples/games/deleted/project.toml"], self.projects)[1],
            sorted(self.projects),
        )
        self.assertEqual(
            classify(["examples/games/snake/src/main.mb"], self.projects, True)[1],
            sorted(self.projects),
        )

    def test_analysis_and_manual(self):
        self.assertEqual(
            classify(["examples/analysis/example.mb"], self.projects),
            (False, [], True, []),
        )
        self.assertEqual(classify(None, self.projects), (True, [], False, []))
        self.assertEqual(classify([], self.projects), (False, [], False, []))


if __name__ == "__main__":
    unittest.main()
