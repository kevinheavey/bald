from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import byte_batch as batch


class GroupChecks(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.compiler = self.root / "build/rattle"
        self.compiler.parent.mkdir()
        self.compiler.write_bytes(b"rattle")
        workspace = patch.object(batch, "WORKSPACE", self.root)
        workspace.start()
        self.addCleanup(workspace.stop)
        self.reference = {"cases": {name: {"libraries": ["dep"]} for name in ("one", "two")}}
        self.selected = dict(labels={"bstr": "//bytes", "dep": "//dep"}, clients={"dep": {}})

    def run_batch(self, names=("one", "two"), *, runtime_only=False):
        with (patch.object(batch.audit, "inputs", return_value=self.selected),
              patch.object(batch, "package"),
              patch.object(batch.audit, "client", side_effect=lambda folder, name, entry: dict(client=name.encode()))):
            batch.batch(self.root, self.root, self.reference, names, runtime_only=runtime_only)

    def test_grouped_theorem_failures_belong_to_the_named_action(self):
        events = []

        def strict(cmd, **kwargs):
            events.append("strict")
            targets = [arg for arg in cmd if arg.startswith("//")]
            self.assertEqual(len(targets), 4)
            self.assertEqual(set(t.split("/")[-1] for t in targets), {"one", "two", "bytes", "dep"})
            self.assertIn("--keep_going", cmd)
            message = ("ERROR: Checking the theorem of //bytes:bytes failed: (Exit 1): "
                       "executing RattleTheorem command\nfound 3 errors")
            return subprocess.CompletedProcess(cmd, 1, stderr=message)

        def hosted(path, crate, source, deps):
            self.assertNotEqual(path, crate.parent)
            self.assertEqual((crate / "src/lib.rs").read_bytes(), source)
            self.assertEqual(deps, ["//dep"])
            events.append(crate.name)
            return path / "queries"

        output = io.StringIO()
        with (patch.object(batch.subprocess, "run", side_effect=strict),
              patch.object(batch.audit, "hosted_image", side_effect=hosted),
              patch.object(batch.audit, "compare_image", side_effect=[ValueError("mismatch"), None]) as execute,
              redirect_stdout(output)):
            with self.assertRaisesRegex(RuntimeError, "failed byte comparisons: one$"):
                self.run_batch()
        self.assertEqual(events, ["strict", "one", "two"])
        self.assertEqual(execute.call_count, 2)
        reports = [json.loads(line) for line in output.getvalue().splitlines() if line.startswith("{")]
        verdict, = [r for r in reports if "diagnostics" in r]
        self.assertFalse(verdict["all_libraries_passed"])
        self.assertTrue(verdict["library_proof_attempted"])
        self.assertFalse(verdict["executable_verdict_attempted"])
        self.assertEqual(list(verdict["diagnostics"]), ["//bytes:bytes"])

    def test_runtime_only_has_no_library_result_and_keeps_input_checks(self):
        output = io.StringIO()
        with (patch.object(batch, "strict") as strict,
              patch.object(batch.audit, "hosted_image") as hosted,
              patch.object(batch.audit, "compare_image") as execute, redirect_stdout(output)):
            self.run_batch(runtime_only=True)
            self.assertEqual(hosted.call_count, 2)
            self.assertEqual(execute.call_count, 2)
            reports = [json.loads(line) for line in output.getvalue().splitlines()]
            summary, = [r for r in reports if "library_proof_attempted" in r]
            self.assertFalse(summary["library_proof_attempted"])
            self.assertFalse(summary["executable_verdict_attempted"])
            self.assertNotIn("all_libraries_passed", summary)
            execute.side_effect = lambda *args: self.compiler.write_bytes(b"altered")
            with self.assertRaisesRegex(RuntimeError, "compiler during execution"):
                self.run_batch(("one",), runtime_only=True)
            strict.assert_not_called()

    def test_incomplete_builds_and_changed_proof_inputs_stop_execution(self):
        def change(cmd, **kwargs):
            self.compiler.write_bytes(b"changed")
            return subprocess.CompletedProcess(cmd, 0, stderr="")

        with (patch.object(batch.subprocess, "run") as run, patch.object(batch.audit, "hosted_image") as hosted,
              redirect_stdout(io.StringIO())):
            run.return_value = subprocess.CompletedProcess([], 1, stderr="out of disk")
            self.assertRaisesRegex(RuntimeError, "out of disk", self.run_batch)
            run.side_effect = change
            self.assertRaisesRegex(RuntimeError, "changed byte proof inputs", self.run_batch)
            hosted.assert_not_called()

    def test_each_graph_is_rechecked_even_if_the_proof_command_passes(self):
        changed = dict(self.selected, clients={})
        with (patch.object(batch, "strict", side_effect=lambda p, t: batch.tree_hash(p)),
              patch.object(batch, "select", side_effect=[(s, dict(client=b"src"), ["//dep"])
                                                       for s in [self.selected, changed]]),
              patch.object(batch.audit, "hosted_image") as hosted, redirect_stdout(io.StringIO())):
            self.assertRaisesRegex(RuntimeError, "changed graph", self.run_batch, ("one",))
            hosted.assert_not_called()
        for cases in [(), ("one", "one"), ("bad-name",), ("missing",), ("..",)]:
            self.assertRaises(ValueError, self.run_batch, cases)


if __name__ == "__main__":
    unittest.main()
