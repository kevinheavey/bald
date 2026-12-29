#!/usr/bin/env python3
"""Check which mutants check-mutants.py compiles, and that it names those that do not compile."""

import importlib.util
from pathlib import Path
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("check-mutants.py")


def load():
    spec = importlib.util.spec_from_file_location("check_mutants", SCRIPT)
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    return script


def row(case, before, after, file="src/lib.rs"):
    return {"case": case, "crate": "one", "file": file, "before": before, "after": after}


class Affected(unittest.TestCase):
    def test_new_changed_and_touched(self):
        script = load()
        kept, changed, other = row("Kept", "a", "b"), row("Changed", "c", "d"), row("Other", "a", "b", "two:src/lib.rs")
        old = [kept, {**changed, "after": "e"}, other]
        self.assertEqual(script.affected([kept, changed, other], old, set()), [changed])
        self.assertEqual(script.affected([kept, changed, other], old, {"crates/bald-two/src/lib.rs"}), [changed, other])
        # What a proof makes of an edit does not matter here.
        self.assertEqual(script.affected([{**kept, "theorem": "new"}], old, set()), [])


class Check(unittest.TestCase):
    def test_errors(self):
        with tempfile.TemporaryDirectory() as temp:
            script = load()
            script.ROOT, script.HOME = Path(temp) / "root", Path(temp) / "home"
            (script.ROOT / "crates/bald-one/src").mkdir(parents=True)
            (script.ROOT / "Cargo.toml").write_text(
                '[workspace]\nresolver = "3"\nmembers = ["crates/*"]\n\n[workspace.lints.rust]\nwarnings = "deny"\n')
            (script.ROOT / "Cargo.lock").write_text('version = 4\n\n[[package]]\nname = "bald-one"\nversion = "0.0.0"\n')
            (script.ROOT / "crates/bald-one/Cargo.toml").write_text(
                '[package]\nname = "bald-one"\nversion = "0.0.0"\nedition = "2024"\n\n[lints]\nworkspace = true\n')
            (script.ROOT / "crates/bald-one/src/lib.rs").write_text("pub fn same(x: u8) -> u8 {\n    x\n}\n")
            unused, wrong = row("Unused", "    x\n", "    0\n"), row("Wrong", "    x\n", "    false\n")
            failed = script.check([unused, wrong])
            self.assertEqual([found["case"] for found, _ in failed], ["Wrong"])
            self.assertIn("mismatched types", failed[0][1])


if __name__ == "__main__":
    unittest.main()
