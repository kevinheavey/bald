"""Exercise the reference barrier with a real child process and controlled Lean inputs."""

from contextlib import redirect_stderr
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

from test_crates_aeneas import start


# Wait for a specific foreground action. A synchronous build fails the test
# instead of hanging. Record cleanup so an unreaped child can't pass unnoticed.
COMPILER = """
from pathlib import Path
import os
import sys
import time

out = Path(os.environ["LEAN_PATH"])
assert sys.argv[1:] == ["--deps", "Base", "Ref"]
try:
    (out / "started").touch()
    for _ in range(1000):
        if (out / "ready").exists():
            break
        time.sleep(.01)
    else:
        sys.exit(90)
    if (out / "fail").exists():
        sys.exit(23)
    (out / "Ref.olean").touch()
except KeyboardInterrupt:
    (out / "cancelled").touch()
finally:
    (out / "finished").touch()
"""


class Overlap(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name)
        self.runner = runner = start(root)
        runner.REFERENCE = root / "verification"
        runner.SRC = runner.REFERENCE / "aeneas"
        runner.SRC.mkdir(parents=True)
        (root / "crates").mkdir()
        (root / "scripts").mkdir()
        (root / "scripts/compile-lean.py").write_text(COMPILER)
        (runner.REFERENCE / "Base.lean").touch()
        (runner.REFERENCE / "Ref.lean").write_text("import Base\n")
        (runner.SRC / "Free.lean").touch()
        (runner.SRC / "SharedTypes.lean").touch()
        (runner.SRC / "Bound.lean").write_text("public import Ref\n")
        (runner.SRC / "Proof.lean").write_text("import Item\nimport Bound\n")
        (runner.SRC / "Cases.lean").write_text("import Item\n")
        self.crate = dict(uses=[], shared=True, modules={"Free": [], "Bound": [], "Proof": ["ok"]}, cases="Cases", models={})
        self.out = root / "kept"
        self.ref = self.out / "shared/reference"

    def run_check(self, fail=None):
        runner, ref = self.runner, self.ref
        calls = []

        def extract(mode, name, crate, cwd):
            cwd.mkdir(parents=True)
            calls.append(mode.checks)
            if fail in {"extract", "interrupt"}:
                for _ in range(1000):
                    if (ref / "started").exists():
                        if fail == "interrupt":
                            raise KeyboardInterrupt
                        raise ValueError("extraction failed")
                    time.sleep(.01)
                self.fail("compiler did not start")

        def translate(mode, name, crate, cwd):
            (cwd / "Item.lean").write_text("import Aeneas\n")
            return "same code"

        def lean(cmd, cwd, **kwargs):
            file = cmd[-1]
            calls.append(file)
            if file == "Item.lean":
                self.assertIn("SharedTypes.lean", calls)
                self.assertFalse((ref / "finished").exists())
                if fail == "generated":
                    return subprocess.CompletedProcess(cmd, 1, "bad translation")
                if fail == "reference":
                    (ref / "fail").touch()
                (ref / "ready").touch()
            elif file not in {"Free.lean", "AeneasChain.lean", "SharedTypes.lean"}:
                self.assertTrue((ref / "Ref.olean").exists(), file)
            if "-o" in cmd:
                (cwd / cmd[cmd.index("-o") + 1]).touch()
            report = "'ok' does not depend on any axioms\n" if file == "Proof.lean" else ""
            return subprocess.CompletedProcess(cmd, 0, report)

        tools = {"lean": "lean", "libs": "", "cargo_target": None}
        with patch.object(runner, "catalog", return_value=({"item": self.crate}, [])), \
                patch.object(runner, "tools", return_value=tools), \
                patch.object(runner.Mode, "extract", extract), patch.object(runner.Mode, "translate", translate), \
                patch.object(subprocess, "run", lean), \
                patch.object(sys, "argv", ["check", "--keep", str(self.out), "--clean-only", "fork"]):
            with self.assertRaises(SystemExit) as exit, redirect_stderr(io.StringIO()) as errors:
                runner.main()
            self.assertEqual(bool(exit.exception.code), bool(fail))
            if fail:
                self.assertIn({"extract": "extraction failed", "generated": "bad translation"}[fail], errors.getvalue())
        return calls

    def test_kept_translation_precedes_references(self):
        calls = self.run_check()
        self.assertIn(True, calls)
        self.assertIn(False, calls)
        for file in ("Free", "Bound", "Item", "Observe", "Proof", "Chain", "AeneasChain"):
            self.assertEqual(calls.count(file + ".lean"), 1, calls)
        for mode in ("checked", "unchecked"):
            self.assertTrue((self.out / "shared" / mode / "item/clean/Item.olean").exists())

    def test_reference_error(self):
        with self.assertRaises(subprocess.CalledProcessError) as raised:
            self.run_check("reference")
        self.assertEqual(raised.exception.returncode, 23)
        self.assertFalse((self.out / "shared/modules/Bound.olean").exists())

    def test_extraction_error(self):
        self.run_check("extract")
        self.assertTrue((self.ref / "cancelled").exists())
        self.assertTrue((self.ref / "finished").exists())

    def test_interruption(self):
        with self.assertRaises(KeyboardInterrupt):
            self.run_check("interrupt")
        self.assertTrue((self.ref / "finished").exists())

    def test_generated_error(self):
        self.run_check("generated")
        self.assertFalse((self.ref / "Ref.olean").exists())


if __name__ == "__main__":
    unittest.main()
