#!/usr/bin/env python3
"""Check that a run of check-crates-aeneas.py never compiles against a crate that an earlier run edited."""

import importlib.util
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("check-crates-aeneas.py")


def start(root):
    """The script as a new process has it, for the workspace at `root`."""
    spec = importlib.util.spec_from_file_location("check_crates_aeneas", SCRIPT)
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    script.ROOT = root
    return script


class StaleCrate(unittest.TestCase):
    def test_edited_dependency(self):
        with tempfile.TemporaryDirectory() as temp:
            temp = Path(temp)
            root, home = temp / "root", temp / "kept"
            for name, table, code in [
                ("used", "", "pub const N: u8 = 1;\n"),
                ("user", '[dependencies]\nused.path = "../used"\n', "const _: () = assert!(used::N == 1);\n"),
            ]:
                (root / "crates" / name / "src").mkdir(parents=True)
                (root / "crates" / name / "Cargo.toml").write_text(
                    f'[package]\nname = "{name}"\nversion = "0.0.0"\nedition = "2024"\n{table}')
                (root / "crates" / name / "src/lib.rs").write_text(code)
            tools = {"cargo_target": str(temp / "target"), "libs": ""}

            def run(edit):
                """Compile `user` as shipped, and then perhaps after an edit of `used`, like `Mode.mutate`."""
                script = start(root)
                mode = script.Mode(True, tools, home / "elf", home, shared=object(), home=home)
                (mode.tree / "Cargo.toml").write_text('[workspace]\nresolver = "3"\nmembers = ["crates/user", "crates/used"]\n')

                def compile():
                    return subprocess.run(["cargo", "check", "--offline", "-p", "user"], cwd=mode.tree, text=True,
                                          env=mode.env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                done = compile()
                self.assertEqual(done.returncode, 0, done.stdout)
                if edit:
                    copy = mode.tree / "crates/used"
                    copy.unlink()
                    script.shutil.copytree(root / "crates/used", copy)
                    for path, change in [(copy / "src/lib.rs", lambda text: text.replace("= 1", "= 2")),
                                         (copy / "Cargo.toml", lambda text: script.mark_edited(text, "used"))]:
                        path.write_text(change(path.read_text()))
                    (mode.tree / "Cargo.lock").unlink()
                    self.assertNotEqual(compile().returncode, 0)
                script.shutil.rmtree(home)

            run(True)
            run(False)

    def test_versions(self):
        """Every crate that a catalog edits as a dependency has a version to mark, also in the lock file."""
        script = start(SCRIPT.parents[1])
        lock = (script.ROOT / "Cargo.lock").read_text()
        edited = {script.source_crate(row) for form in [None, *script.FORMATS]
                  for row in script.catalog(form)[1] if ":" in row["file"]}
        self.assertTrue(edited)
        for name in edited:
            manifest = script.mark_edited((script.ROOT / "crates" / name / "Cargo.toml").read_text(), name)
            version = script.tomllib.loads(manifest)["package"]["version"]
            self.assertTrue(version.endswith("+edited"))
            self.assertIn((name, version), script.locked(script.mark_edited(lock, name)))


if __name__ == "__main__":
    unittest.main()
