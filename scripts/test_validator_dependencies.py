"""Small graph controls for the validator independence guard."""
from pathlib import Path
import tempfile
import unittest

from script_support import load_script

guard = load_script("check-validator-dependencies.py")
check = guard.check


class Dependencies(unittest.TestCase):
    def setUp(self):
        names = ["bald-validate", "bald-validate-elf", "bald-elf", "object", "bald-elf"]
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
        with self.assertRaisesRegex(ValueError, "bald-validate-elf -> object -> bald-elf"):
            check(self.metadata)

    def test_published_linker_copy(self):
        self.edge(0, 4, None)
        with self.assertRaisesRegex(ValueError, "bald-validate -> bald-elf"):
            check(self.metadata)

    def test_linker_build_dependency_on_validator(self):
        self.edge(2, 1, "dev", "build")
        with self.assertRaisesRegex(ValueError, "bald-elf -> bald-validate-elf"):
            check(self.metadata)

    def test_missing_validator(self):
        self.metadata["workspace_members"].remove(0)
        with self.assertRaisesRegex(ValueError, "including bald-validate"):
            check(self.metadata)


class CompiledInputs(unittest.TestCase):
    def setUp(self):
        workspace = tempfile.TemporaryDirectory()
        self.addCleanup(workspace.cleanup)
        self.root = Path(workspace.name) / "checkout with spaces"
        self.build = self.root.parent / "custom target/release"
        self.build.mkdir(parents=True)
        self.crates = self.root / "crates"
        for package in ("bald-validate", "bald-elf"):
            (self.build / package).touch()
            main = self.crates / package / "src/main.rs"
            main.parent.mkdir(parents=True)
            main.touch()

    def rule(self, package, *files):
        binary = self.build / package
        escaped = " ".join(str(path).replace(" ", r"\ ") for path in files)
        target = str(binary).replace(" ", r"\ ")
        binary.with_suffix(".d").write_text(f"{target}: {escaped}\n", encoding="utf-8")
        return guard.check_built(self.root, binary, package)

    def test_custom_target_directory_and_escaped_paths(self):
        other = self.crates / "bald-validate-elf/src/lib.rs"
        other.parent.mkdir(parents=True)
        other.touch()
        main = self.crates / "bald-validate/src/main.rs"
        self.assertEqual(self.rule("bald-validate", main, other), 2)

    def test_included_source_across_boundary_both_directions(self):
        for package, foreign in [("bald-validate", "bald-elf"), ("bald-elf", "bald-validate")]:
            src = self.crates / package / "src"
            with self.assertRaisesRegex(ValueError, f"forbidden compiled input: {package} -> {foreign}"):
                self.rule(package, src / "main.rs", src / "../.." / foreign / "src/main.rs")

    def test_wrong_or_missing_build(self):
        package = "bald-validate"
        with self.assertRaises(FileNotFoundError):
            guard.check_built(self.root, self.build / package, package)
        library = self.crates / package / "src/lib.rs"
        library.touch()
        with self.assertRaisesRegex(ValueError, "main.rs"):
            self.rule(package, library)


if __name__ == "__main__":
    unittest.main()
