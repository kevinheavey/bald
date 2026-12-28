"""Check the replay gate without compiling or modifying a workspace."""

import contextlib
import io
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest
from unittest.mock import patch


runner = runpy.run_path(str(Path(__file__).with_name("check-composition-faults.py")))
verdict = runner["rust_verdict"]


class CompositionFaults(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.fault = runner["Fault"]("correct", "incorrect", "assert_eq!(a, b);")
        self.case = runner["Case"]("bald-producer", "fixture::check", "tests/check.rs", (self.fault,),
                                   consumer="bald-consumer")
        source = self.root / "crates/bald-consumer/tests/check.rs"
        source.parent.mkdir(parents=True)
        source.write_text("fn check() { assert!(other);\n    assert_eq!(a, b);\n}\n")

    def test_checks_native_package_coverage(self):
        validate = runner["validate"]
        cases = [case for case in runner["CASES"] if case.package != "bald-gc-closure"]
        with patch.dict(validate.__globals__, CASES=cases):
            with self.assertRaisesRegex(ValueError, "bald-gc-closure"):
                validate(self.root)

    def test_refuses_an_edit_outside_the_archive(self):
        source = self.root / "crates/bald-producer/src/lib.rs"
        source.parent.mkdir(parents=True)
        validate = runner["validate"]
        with tempfile.TemporaryDirectory() as external:
            target = Path(external) / "lib.rs"
            target.write_text("correct")
            source.symlink_to(target)
            with self.assertRaisesRegex(ValueError, "outside archive"):
                validate(self.root, [self.case])

    def test_exact_baseline(self):
        ok = "test fixture::check ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored;"
        self.assertTrue(verdict(self.root, self.case, None, 0, ok))
        for output in (ok.replace("check", "different"), ok.replace("1 passed", "0 passed"), ""):
            self.assertFalse(verdict(self.root, self.case, None, 0, output))

    def test_only_the_expected_assertion_counts(self):
        panic = ("thread 'fixture::check' (123) panicked at crates/bald-consumer/src/../tests/check.rs:2:5:\n"
                 "assertion `left == right` failed\ntest result: FAILED. 0 passed; 1 failed; 0 ignored;")
        self.assertTrue(verdict(self.root, self.case, self.fault, 101, panic))
        for output in (panic.replace(":2:5", ":1:5"), panic.replace("consumer", "producer"),
                       panic.replace("fixture::check", "other"), panic.replace("assertion", "timed out"),
                       "error: could not compile", ""):
            self.assertFalse(verdict(self.root, self.case, self.fault, 101, output))
        self.assertFalse(verdict(self.root, self.case, self.fault, 0, panic))

    def test_field_reason_and_output_must_match(self):
        check = runner["field_verdict"]
        fault = runner["Fault"]("correct", "incorrect", "incremental and fresh images differ")
        failure = "ValueError: right-7: incremental and fresh images differ"
        self.assertTrue(check(None, 0, "10 9"))
        self.assertTrue(check(fault, 1, failure))
        for output in (failure.replace("ValueError", "OSError"), failure.replace("images", "routes"),
                       failure + " twice", "Traceback"):
            self.assertFalse(check(fault, 1, output))

    def test_restores_on_inconclusive_edit(self):
        source = self.root / "crates/bald-producer/src/lib.rs"
        source.parent.mkdir(parents=True)
        source.write_text("correct")
        seen = []

        def run(*args, **kwargs):
            seen.append(source.read_text())
            if len(seen) == 1:
                output = "test fixture::check ... ok\ntest result: ok. 1 passed; 0 failed; 0 ignored;"
                return subprocess.CompletedProcess(args, 0, output)
            return subprocess.CompletedProcess(args, 101, "error: could not compile")

        with patch.object(subprocess, "run", run), contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(ValueError, "inconclusive mutation"):
                runner["replay"](self.root, self.case)
        self.assertEqual(seen, ["correct", "incorrect"])
        self.assertEqual(source.read_text(), "correct")


if __name__ == "__main__":
    unittest.main()
