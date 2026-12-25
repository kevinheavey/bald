#!/usr/bin/env python3
"""Check which crates changed-proofs.py finds behind a change of a small workspace."""

import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("changed-proofs.py")
CRATES = {
    "bald-low": ("", """/// A pair.
pub struct Pair {
    pub first: u32,
}
impl Pair {
    pub fn sum(&self) -> u32 {
        self.first + 1
    }
}
pub fn free(x: u32) -> u32 {
    x
}
"""),
    "bald-mid": ("bald-low", "use bald_low::Pair;\nstruct Inner {\n    pair: Pair,\n}\npub struct Outer(Inner);\npub fn plain() {}\n"),
    "bald-user": ("bald-mid", "pub fn user(x: bald_mid::Outer) {}\n"),
    "bald-other": ("bald-mid", "pub fn other() {\n    bald_mid::plain()\n}\n"),
    "bald-caller": ("bald-low", "pub fn caller() -> u32 {\n    bald_low::free(1)\n}\n"),
}


def load():
    spec = importlib.util.spec_from_file_location("changed_proofs", SCRIPT)
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    return script


class ChangedProofs(unittest.TestCase):
    def shown(self, before, after):
        """The crates with new code, and those that show a declaration of another one, after an edit of bald-low."""
        script = load()
        with tempfile.TemporaryDirectory() as temp:
            script.ROOT = root = Path(temp)
            for name, (dependency, code) in CRATES.items():
                (root / "crates" / name / "src").mkdir(parents=True)
                table = f"[dependencies]\n{dependency}.workspace = true\n" if dependency else ""
                (root / "crates" / name / "Cargo.toml").write_text(f'[package]\nname = "{name}"\n{table}')
                (root / "crates" / name / "src/lib.rs").write_text(code)
            git = ["git", "-C", temp, "-c", "user.name=test", "-c", "user.email=test@example.com", "-c", "commit.gpgsign=false"]
            for command in (["init", "-q"], ["add", "."], ["commit", "-q", "-m", "before"]):
                subprocess.run([*git, *command], check=True)
            code = CRATES["bald-low"][1]
            self.assertEqual(code.count(before), 1)
            (root / "crates/bald-low/src/lib.rs").write_text(code.replace(before, after))
            change = script.Change("HEAD")
            shown = script.Shown(change, script.dependencies())
            probe = root / "verification/probe.rs"
            probe.parent.mkdir()
            probe.write_text("fn main() {\n    let x = bald_low::free(1);\n}\n")
            self.programs = dict(shown.programs({probe: {"bald-low"}}, change.files))
            return change.code, {name for name in CRATES if shown.crates({name})}

    def test_comment(self):
        self.assertEqual(self.shown("A pair", "Two numbers"), (set(), set()))

    def test_body(self):
        self.assertEqual(self.shown("self.first + 1", "self.first + 2"), ({"bald-low"}, set()))

    def test_field(self):
        """Through a private type of the crate between, but not to those that name nothing with that field."""
        self.assertEqual(self.shown("first: u32,", "first: u64,"), ({"bald-low"}, {"bald-mid", "bald-user"}))

    def test_signature(self):
        self.assertEqual(self.shown("free(x: u32)", "free(x: u8)"), ({"bald-low"}, {"bald-caller"}))

    def test_program(self):
        """A program outside of the workspace breaks if a function that it calls changes, but not with another one."""
        self.shown("free(x: u32)", "free(x: u8)")
        self.assertEqual(self.programs, {"probe.rs": ["bald-low"]})
        self.shown("sum(&self) -> u32", "sum(&self) -> u64")
        self.assertEqual(self.programs, {})

    def test_functions(self):
        """Constants count, and comments do not."""
        script = load()
        found = script.functions("pub const A: u8 = 1;\nimpl T {\n    // Why.\n    pub(crate) fn go(&self) -> u8 {\n"
                                 "        if self.x {\n            1\n        } else {\n            2\n        }\n    }\n}\nfn short() {}\n")
        self.assertEqual({name: len(texts) for name, texts in found.items()}, {"A": 1, "go": 1, "short": 1})
        self.assertTrue(found["go"][0].startswith("pub(crate) fn go") and found["go"][0].endswith("2 } }"))

    def test_dependents(self):
        """The example link is in no catalog, and imports the linker through other modules."""
        script = load()
        found = script.dependents({"verification/LinkReferenceEquivalence.lean"}, script.modules())
        self.assertIn("SystemExampleWitness", found)
        self.assertNotIn("LinkReferenceEquivalence", found)
        self.assertEqual(script.dependents({"scripts/changed-proofs.py"}, script.modules()), [])

    def test_image_suites(self):
        """Each names the programs that it runs, with the modules and the linker that these read."""
        script = load()
        known, depends = script.modules(), script.dependencies()
        suites = {command.split()[-1]: (read, script.programs(files, known)) for command, read, files in script.suites(known, depends)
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
