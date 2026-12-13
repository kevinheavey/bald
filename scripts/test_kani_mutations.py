"""Selection and replay tests. No Kani installation needed."""

import io
import runpy
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch


runner = runpy.run_path(str(Path(__file__).with_name("kani-mutations.py")))
select = runner["select"]
success = "2 of 2 cover properties satisfied\nComplete - 1 successfully verified harnesses, 0 failures, 1 total."
failure = ('Failed Checks: assertion failed: correct\n File: "crates/pkg/src/proofs.rs", line 3, in h\n'
           'Complete - 0 successfully verified harnesses, 1 failures, 1 total.')


def fixture(name, harness):
    return runner["Case"](name, Path("input.rs"), Path("crates/pkg/src/proofs.rs"),
                          harness, "original", name, "correct")


class Mutations(unittest.TestCase):
    def setUp(self):
        self.a = fixture("LAY1", "a")
        self.b = fixture("LAY1.other", "b")
        self.c = fixture("LAY2", "a")
        self.cases = {x.name: x for x in (self.a, self.b, self.c)}

    def test_individual_or_whole_family(self):
        self.assertEqual(select(self.cases, ["LAY1"], True, 1, 1), [self.a])
        self.assertEqual(select(self.cases, ["LAY1", "LAY1.other"], False, 1, 1), [self.a, self.b])
        self.assertEqual(select(self.cases, ["LAY1.other"], False, 1, 1), [self.b])
        for names in ([], [""], ["invalid"], ["LAY1", "none"]):
            with self.assertRaises(ValueError):
                select(self.cases, names, True, 1, 1)

    def test_shards(self):
        for index, count in ((0, 1), (1, 0), (3, 2)):
            with self.assertRaises(ValueError):
                select(self.cases, [], False, index, count)
        shards = [select(self.cases, [], False, i, 3) for i in range(1, 4)]
        self.assertEqual(shards, [[self.a, self.c], [self.b], []])

    def test_incomplete(self):
        self.assertTrue(runner["baseline"](0, success))
        self.assertTrue(runner["caught"](self.a, 1, failure))
        self.assertFalse(runner["baseline"](0, success.replace("2 of", "1 of")))
        self.assertFalse(runner["caught"](self.a, 1, failure.replace("correct", "wrong")))
        for message in ("Out of memory", "CBMC failed with status 6", "SIGKILL"):
            self.assertFalse(runner["baseline"](0, message + success))
            self.assertFalse(runner["caught"](self.a, 1, message + failure))

    def test_replay_continues_and_restores(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / self.a.source
            source.write_text("original")
            edits = []

            def verify(cmd, **kwargs):
                edits.append(source.read_text())
                caught = edits[-1] in {"LAY1", "LAY2"}
                return subprocess.CompletedProcess(cmd, int(caught), stdout=failure if caught else success)

            output = io.StringIO()
            with patch.object(subprocess, "run", verify), redirect_stdout(output), self.assertRaises(SystemExit):
                runner["run_cases"](root, [self.a, self.b, self.c])
            self.assertEqual(edits, ["original", "LAY1", "original", "LAY1.other", "LAY2"])
            self.assertEqual(source.read_text(), "original")
            self.assertIn("Caught 2 of 3 mutations: LAY1 LAY2", output.getvalue())
            self.assertIn("FAIL LAY1.other survived", output.getvalue())


if __name__ == "__main__":
    unittest.main()
