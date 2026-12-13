"""Small graph controls for the validator independence guard."""
import unittest

from script_support import load_script

check = load_script("check-validator-dependencies.py").check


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


if __name__ == "__main__":
    unittest.main()
