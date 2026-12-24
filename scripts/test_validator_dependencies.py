"""Small graph controls for the validator independence guard."""
from pathlib import Path
import tempfile
import unittest

from script_support import load_script

guard = load_script("check-validator-dependencies.py")
check = guard.check


class Dependencies(unittest.TestCase):
    def setUp(self):
        names = ["bald-validate-capture", "bald-validate-invocation", "bald-elf", "object", "bald-elf"]
        self.nodes = [{"id": i, "deps": []} for i in range(len(names))]
        self.metadata = {
            "workspace_members": [0, 1, 2],
            "packages": [{"id": i, "name": name} for i, name in enumerate(names)],
            "resolve": {"nodes": self.nodes},
        }
        self.edge(0, 1, None)
        self.edge(1, 3, None)
        self.edge(2, 3, None)

    def edge(self, src, dest, *kinds):
        self.nodes[src]["deps"].append({
            "pkg": dest, "name": "renamed", "dep_kinds": [{"kind": k, "target": "cfg(windows)"} for k in kinds]
        })

    def test_shared_library_and_test_only_edges(self):
        self.edge(2, 0, "dev")
        self.assertEqual(check(self.metadata), (2, 1))

    def test_validator_to_linker_via_external_package(self):
        self.edge(3, 2, None)
        with self.assertRaisesRegex(ValueError, "bald-validate-invocation -> object -> bald-elf"):
            check(self.metadata)

    def test_published_linker_copy(self):
        self.edge(0, 4, None)
        with self.assertRaisesRegex(ValueError, "bald-validate-capture -> bald-elf"):
            check(self.metadata)

    def test_linker_build_dependency_on_validator(self):
        self.edge(2, 1, "dev", "build")
        with self.assertRaisesRegex(ValueError, "bald-elf -> bald-validate-invocation"):
            check(self.metadata)

    def test_missing_validator(self):
        self.metadata["workspace_members"].remove(0)
        with self.assertRaisesRegex(ValueError, "including bald-validate-capture"):
            check(self.metadata)


class CloneBoundary(unittest.TestCase):
    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.root = Path(workspace.name)
        validator = self.source("bald-validate-invocation/src/parse.rs")
        linker = self.source("bald-output/src/parse.rs")
        self.row = {"format": "rust", "kind": "exact", "files": [validator, linker]}
        self.stats = {"sources": 3, "tokens": 1000, "clones": 1}

    def source(self, name):
        path = self.root / "crates" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.touch()
        return {"path": str(path.relative_to(self.root)), "start": 11}

    def scan(self):
        return guard.check_clones(self.root, {"findings": [self.row]}, self.stats)

    def test_production_copy_in_either_direction(self):
        for _ in range(2):
            with self.assertRaisesRegex(ValueError, "exact clone across validator boundary"):
                self.scan()
            self.row["files"].reverse()
        self.row["files"][0] = self.source("bald-validate-capture/build.rs")
        with self.assertRaisesRegex(ValueError, "exact clone across validator boundary"):
            self.scan()

    def test_renamed_match_needs_review(self):
        self.row["kind"] = "renamed"
        self.assertEqual(self.scan(), ["crates/bald-validate-invocation/src/parse.rs:11 and crates/bald-output/src/parse.rs:11"])

    def test_integration_test_and_same_side_are_allowed(self):
        for path in ["bald-output/tests/parse.rs", "bald-validate-bitcode/src/lib.rs"]:
            self.row["files"][1] = self.source(path)
            self.assertEqual(self.scan(), [])

    def test_incomplete_or_stale_scan(self):
        for field in self.stats:
            with self.subTest(field=field):
                value = self.stats[field]
                self.stats[field] = 0
                with self.assertRaisesRegex(ValueError, "coverage|incomplete"):
                    self.scan()
                self.stats[field] = value
        self.row["files"][1]["path"] = "crates/bald-output/src/missing.rs"
        with self.assertRaisesRegex(ValueError, "unknown clone source"):
            self.scan()


if __name__ == "__main__":
    unittest.main()
