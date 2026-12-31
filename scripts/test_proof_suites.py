#!/usr/bin/env python3
"""Check the proof suites in the actual workspace alongside the small Git fixtures."""

import unittest

from script_support import load_script


class Workspace(unittest.TestCase):
    """These read-only assertions use the same checkout and suite graph."""

    @classmethod
    def setUpClass(cls):
        cls.script = load_script("changed-proofs.py")
        cls.known = cls.script.modules()
        cls.suites = list(cls.script.suites(cls.known, cls.script.dependencies()))

    def test_dependents(self):
        """The example link is in no catalog, and imports the linker through other modules."""
        found = self.script.dependents({"verification/LinkReferenceEquivalence.lean"}, self.known)
        self.assertIn("SystemExampleWitness", found)
        self.assertNotIn("LinkReferenceEquivalence", found)
        self.assertEqual(self.script.dependents({"scripts/changed-proofs.py"}, self.known), [])

    def test_python_suites(self):
        """A script that proves code outside the catalogs may name the crates only in its Python script."""
        suites = {command.split()[0]: (read, files) for command, read, files in self.suites
                  if command.endswith("-aeneas.sh FORK")}
        self.assertGreater(len(suites), 15)
        self.assertEqual([command for command, (read, _) in suites.items() if not read], [])
        read, files = suites["scripts/check-wasm-reuse-aeneas.sh"]
        self.assertLessEqual({"bald-wasm-partial-patch", "bald-wasm-object"}, read)
        self.assertIn("scripts/wasm-reuse-aeneas-mutations.tsv", files)

    def test_image_suites(self):
        """Each names the programs that it runs, with the modules and the linker that these read."""
        suites = {command.split()[-1]: (read, self.script.programs(files, self.known)) for command, read, files in self.suites
                  if "check-relr-proof.sh" in command}
        self.assertEqual(set(suites), {"--static", "--dynamic"})
        for option, named, other in (("--static", "replaced_link.py", "SystemExampleWitness.lean"),
                                     ("--dynamic", "SystemExampleWitness.lean", "replaced_link.py")):
            read, files = suites[option]
            self.assertLessEqual({"bald-elf", "bald-elf-relr"}, read)
            self.assertLessEqual({f"verification/{named}", "verification/link_reference.py", "verification/LinkReferenceEquivalence.lean"}, files)
            self.assertNotIn(f"verification/{other}", files)


if __name__ == "__main__":
    unittest.main()
