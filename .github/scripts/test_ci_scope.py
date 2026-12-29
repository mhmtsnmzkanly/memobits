"""Routing and documentation tests, run without a Rust toolchain."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import ci_scope
from ci_scope import classify


class ScopeTests(unittest.TestCase):
    projects = ["examples/guide", "examples/apps/mini-games", "examples/apps/repl"]

    def test_host_examples_require_compiler_without_console_runner(self):
        for project in ("games/garden", "services/catalog", "data/import-stream", "libraries/mb-game"):
            root = "examples/" + project
            with self.subTest(root=root):
                self.assertNotIn(root, ci_scope.project_manifests()[0])
                self.assertEqual(classify([root + "/src/main.mb"], [root]),
                                 (True, [], False, []))

    def test_docs_only(self):
        self.assertEqual(
            classify(["docs/language/rules.md", "README.md", ".github/README.md", ".github/CI.md"], self.projects),
            (False, [], False, [".github/CI.md", ".github/README.md", "README.md", "docs/language/rules.md"]),
        )

    def test_example_source_and_readme(self):
        self.assertEqual(
            classify(
                ["examples/apps/mini-games/src/main.mb", "examples/apps/mini-games/README.md"],
                self.projects,
            ),
            (False, ["examples/apps/mini-games"], False, ["examples/apps/mini-games/README.md"]),
        )

    def test_binary_package_requires_the_cli_fixture(self):
        for file in ("codec/src/api.mb", "app/project.toml", "README.md"):
            path = "examples/apps/binary-package/" + file
            docs = [path] if file.endswith(".md") else []
            self.assertEqual(classify([path], self.projects), (True, [], False, docs))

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
            classify(["examples/apps/deleted/project.toml"], self.projects)[1],
            sorted(self.projects),
        )
        self.assertEqual(
            classify(["examples/apps/mini-games/src/main.mb"], self.projects, True)[1],
            sorted(self.projects),
        )

    def test_analysis_and_manual(self):
        self.assertEqual(
            classify(["examples/analysis/example.mb"], self.projects),
            (False, [], True, []),
        )
        self.assertEqual(classify(None, self.projects), (True, [], False, []))
        self.assertEqual(classify([], self.projects), (False, [], False, []))


class DocumentationTests(unittest.TestCase):
    header = "| ID | Status | Supported scope | Evidence |\n| --- | --- | --- | --- |\n"

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory())).resolve()
        self.enterContext(patch.object(ci_scope, "ROOT", self.root))

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
        return path

    def test_links_and_anchors_across_documents(self):
        first = self.write(
            "one.md",
            "# One\n[here](#one) [there](two.md#2-tests-and-limits)\n"
            "~~~md\n[fake](missing.md)\n~~~\n`[example](url)`\n",
        )
        second = self.write("two.md", "## 2. Tests, and limits\n")
        self.assertEqual(ci_scope.markdown_errors([first]), [])
        self.write("two.md", "[broken](gone.md)\n~~~\n## 2. Tests, and limits\n")
        errors = ci_scope.markdown_errors([first, second])
        self.assertIn("one.md:2: missing Markdown heading two.md#2-tests-and-limits", errors)
        self.assertIn("two.md:1: missing local target gone.md", errors)
        self.assertIn("two.md:2: unclosed fenced block", errors)

    def test_inventory_follows_test_declarations(self):
        self.write("examples/guide/src/example.mb", "test fn works() {}\n")
        self.write("examples/guide/project.toml", "[package]\n")
        self.write("examples/guide/README.md", "# Guide\n## Expected output\n")
        self.write("case.rs", "#[test]\nfn check() {}\n")
        self.write(
            ci_scope.INVENTORY,
            self.header
            + "| LANG-01 | Shipped | a \\| b | [works](../../examples/guide/src/example.mb) |\n"
            "| NUM-02 | Partial | arithmetic | [check](../../case.rs), [tests](../../case.rs) |\n"
            "| USE-01 | Shipped | guide | [guide](../../examples/guide/README.md) |\n"
            "| TYPE-03 | Accepted | planned | — |\n",
        )
        self.assertEqual(ci_scope.inventory_errors(), [])
        self.write("examples/guide/src/example.mb", "fn works() {}\n")
        self.write("case.rs", "#[test]\nfn renamed() {}\n")
        self.write("examples/guide/README.md", "# Guide\n")
        errors = "\n".join(ci_scope.inventory_errors())
        self.assertIn("missing test 'works'", errors)
        self.assertIn("missing test 'check'", errors)
        self.assertIn("USE-01 needs", errors)

    def test_code_only_change_still_checks_evidence(self):
        self.write("case.rs", "#[test]\nfn new_name() {}\n")
        self.write(
            ci_scope.INVENTORY,
            self.header + "| LANG-01 | Shipped | a feature | [old_name](../../case.rs) |\n",
        )
        self.enterContext(patch.object(ci_scope, "changed_paths", return_value=["case.rs"]))
        self.enterContext(patch.object(ci_scope, "git", return_value=ci_scope.INVENTORY.encode()))
        with self.assertRaisesRegex(SystemExit, "missing test 'old_name'"):
            ci_scope.main()

    def test_inventory_requires_valid_rows_and_evidence(self):
        self.write(ci_scope.INVENTORY, self.header)
        self.assertTrue(ci_scope.inventory_errors())
        self.write(
            ci_scope.INVENTORY,
            self.header
            + "| OWN-01 | Shipped | moves | — |\n"
            "| OWN-01 | Pending | preview | — |\n"
            "| FN-02 | Partial | calls | [absent](missing.mb) |\n"
            "| FN-03 | Partial | wrong column count |\n",
        )
        errors = "\n".join(ci_scope.inventory_errors())
        for message in ("OWN-01 needs", "duplicate feature", "unknown feature status",
                        "FN-02 needs", "malformed inventory row"):
            self.assertIn(message, errors)


if __name__ == "__main__":
    unittest.main()
