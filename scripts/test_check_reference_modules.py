"""Scope and compiler checks for check-reference-modules.py."""

from contextlib import chdir, redirect_stderr, redirect_stdout
from graphlib import TopologicalSorter
import importlib.util
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch


def load(script):
    spec = importlib.util.spec_from_file_location(script, Path(__file__).with_name(script + ".py"))
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


checker = load("check-reference-modules")


class ScopeTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.enterContext(patch.object(checker, "VERIFICATION", self.root))
        self.enterContext(patch.dict("os.environ", BALD_LEAN_MODULES=str(self.root / "cache")))
        for name, imports in {
            "Base": ["Std"],
            "Changed": ["Base"],
            "Sibling": ["Base"],
            "Middle": ["Changed"],
            "Top": ["Middle", "Extra"],
            "Extra": ["Leaf"],
            "Leaf": [],
            "Other": [],
            "External": ["Aeneas", "Changed"],
            "Indirect": ["External"],
            "RelrValidateText": [],
            "OutputUser": ["RelrValidateText"],
        }.items():
            (self.root / f"{name}.lean").write_text("".join(f"import {dep}\n" for dep in imports))

    def invoke(self, *args, status=0):
        with patch.object(sys, "argv", ["checker", *args]), patch.object(checker.subprocess, "run") as run:
            run.return_value.returncode = status
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                checker.main()
            run.assert_called_once()
            command = run.call_args.args[0]
            self.assertEqual(command[:4], [sys.executable, checker.ROOT / "scripts/compile-lean.py", "--deps", "--"])
            self.assertEqual(run.call_args.kwargs["cwd"], self.root)
            env = run.call_args.kwargs["env"]
            self.assertEqual(env["BALD_LEAN_MODULES"], str(self.root / "cache"))
            self.assertFalse(Path(env["LEAN_PATH"]).exists())
            return command[4:]

    def test_full_default(self):
        self.assertEqual(self.invoke(), ["Base", "Changed", "Extra", "Leaf", "Middle", "Other", "Sibling", "Top"])

    def test_dependents_then_prerequisites(self):
        self.assertEqual(self.invoke("--affected", "Changed"), ["Base", "Changed", "Extra", "Leaf", "Middle", "Top"])

    def test_union_and_duplicates(self):
        self.assertEqual(self.invoke("--affected", "Changed", "Middle", "--affected", "Other", "Changed"),
                         ["Base", "Changed", "Extra", "Leaf", "Middle", "Other", "Top"])

    def test_invalid_batch_never_compiles(self):
        for args in [[], ["Changed", "Missing"], ["External"], ["Indirect"], ["RelrValidateText"],
                     ["OutputUser"], ["Changed.lean"], ["../Changed"], ["--deps"]]:
            with self.subTest(args=args), self.assertRaises(SystemExit) as error:
                self.invoke("--affected", *args)
            self.assertEqual(error.exception.code, 2)
        self.assertFalse((self.root / "cache").exists())

    def test_unrecognized_reverse_edge(self):
        (self.root / "Other.lean").write_text("  import Changed\n")
        with self.assertRaisesRegex(ValueError, "unsupported imports in Other"):
            checker.plain_modules(["Changed"])

    def test_comment_cannot_exclude_a_module_or_its_users(self):
        source = """-- /- not a block
/- outer /- nested -/
import External
-- -/
import Changed -- /-
/-- A required PC32 link. The
import fixture is ET_DYN and cannot be decoded as a regular object. -/
def exampleText := "an unmatched /-"
"""
        (self.root / "Middle.lean").write_text(source)
        self.assertEqual(self.invoke(), ["Base", "Changed", "Extra", "Leaf", "Middle", "Other", "Sibling", "Top"])
        for root in ("Changed", "Middle"):
            self.assertEqual(self.invoke("--affected", root), ["Base", "Changed", "Extra", "Leaf", "Middle", "Top"])

    def test_real_imports_between_comments(self):
        path = self.root / "Other.lean"
        path.write_text("module\nprelude\n/- import External -/\nimport Std.Data\n/- -- -/\nimport Changed\n")
        self.assertIn("Other", self.invoke("--affected", "Changed"))
        for form in ("import", "public import", "import all", "public import all"):
            with self.subTest(form=form):
                path.write_text(f"/- header -/\n{form} External\n")
                self.assertNotIn("Other", self.invoke())

    def test_ambiguous_headers_never_target(self):
        path = self.root / "Other.lean"
        for header in ("public import Changed", "meta import Changed", "private import Changed",
                       "import all Changed", "import Changed Extra", "import\nChanged", "import\tChanged",
                       "import /- gap -/ Changed", "/- prefix -/import Changed", "public\nimport Changed",
                       "module import Changed", "import all\nChanged", "import Changed, Extra",
                       "import Changed/- comment -/import Extra", "public meta import Changed",
                       "import/- gap -/Changed", "/- prefix\n-/import Changed"):
            with self.subTest(header=header):
                path.write_text(f"/- leading -/\n{header}\n")
                with self.assertRaisesRegex(ValueError, "unsupported imports in Other"):
                    checker.plain_modules(["Changed"])
        path.write_text("/- /- nested -/\nimport Changed\n")
        with self.assertRaisesRegex(ValueError, "unterminated"):
            checker.plain_modules(["Changed"])

    def test_compile_failure(self):
        with self.assertRaisesRegex(SystemExit, "does not compile"):
            self.invoke("--affected", "Changed", status=1)


class RealGraphTests(unittest.TestCase):
    def test_full_graph_and_dependents(self):
        compiler = load("compile-lean")
        full, excluded = checker.plain_modules()
        with chdir(checker.VERIFICATION):
            local = {path.stem for path in Path().glob("*.lean")}
            graph = {name: compiler.read_source(name)[1] & local for name in full}
        # Independently compute each full build target's prerequisites.
        prerequisites = {}
        for name in TopologicalSorter(graph).static_order():
            prerequisites[name] = {name}.union(*(prerequisites[dep] for dep in graph[name]))
        self.assertEqual(set(prerequisites), set(full))
        self.assertIn("DynVariantTlsReplay", full)
        for root in ("CliDriver", "IndexedList", "DynVariantImage"):
            with self.subTest(root=root):
                expected = set().union(*(deps for deps in prerequisites.values() if root in deps))
                self.assertTrue(expected)
                self.assertEqual(checker.plain_modules([root]), (sorted(expected), excluded))
        self.assertEqual(checker.plain_modules(full), (full, excluded))


if __name__ == "__main__":
    unittest.main()
