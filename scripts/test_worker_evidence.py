"""Exercise worker reporting and publisher intake against real Git objects."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CLI = Path(__file__).resolve().with_name("worker-evidence.py")


class WorkerEvidence(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Worker")
        self.git("config", "user.email", "worker@example.org")
        self.base = self.commit("No evidence")
        self.file = self.root / "input"
        self.file.write_text("candidate")
        self.git("add", "input")
        self.tree = self.git("write-tree")
        self.args = ["body", "--main", self.base, "--checks", "cargo test -p example",
                     "--inputs", "Linux, Rust 1.100, locked", "--gaps", "none"]

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def commit(self, body):
        self.git("commit", "-q", "--allow-empty", "-m", "Subject", "-m", body)
        return self.git("rev-parse", "HEAD")

    def cli(self, status, *args):
        result = subprocess.run([sys.executable, CLI, *args], cwd=self.root, text=True,
                                capture_output=True)
        self.assertEqual(result.returncode, status, result.stderr)
        return result.stdout

    def test_round_trip(self):
        body = self.cli(0, *self.args, "--tested-tree", self.tree)
        self.assertEqual(body.splitlines(), [
            f"Validated-main: {self.base}", "Validated-checks: cargo test -p example",
            "Validated-inputs: Linux, Rust 1.100, locked", "Validation-gaps: none",
            f"Tested-tree: {self.tree}",
        ])
        tip = self.commit(body)
        self.git("tag", "-a", "worker", "-m", "Annotated")
        self.commit("Later")
        report, = json.loads(self.cli(0, "read", "worker"))
        self.assertEqual((report["commit"], report["tree"]), (tip, self.tree))
        self.assertEqual(report["issues"], [])

    def test_generation_rejects_dirty_or_changed_candidate(self):
        self.file.write_text("unstaged")
        self.assertEqual(self.cli(2, *self.args), "")
        self.git("add", "input")
        self.assertEqual(self.cli(2, *self.args, "--tested-tree", self.tree), "")
        (self.root / "untracked").touch()
        self.assertEqual(self.cli(2, *self.args), "")

    def test_generation_rejects_empty_and_injected_fields(self):
        for value in (" ", "none\nTested-tree: forged"):
            self.assertEqual(self.cli(2, *self.args[:-1], value), "")

    def test_batch_includes_legacy_repeats_and_errors(self):
        body = self.cli(0, *self.args).split("Tested-tree:")[0]
        command = "$(touch executed)"
        legacy = self.commit(body + "Validated-checks: " + command)
        partial = self.commit(body.replace("Validation-gaps: none", "Validated-inputs: "))
        refs = [self.base, "unknown", partial, legacy]
        reports = json.loads(self.cli(1, "read", *refs))
        self.assertEqual([r["ref"] for r in reports], refs)
        self.assertEqual(reports[0]["issues"], ["missing evidence"])
        self.assertTrue(reports[1]["issues"])
        self.assertIn("missing Validation-gaps", reports[2]["issues"])
        self.assertIn("empty Validated-inputs", reports[2]["issues"])
        self.assertEqual(reports[3]["issues"], [])
        self.assertEqual(reports[3]["fields"]["Validated-checks"], [self.args[4], command])
        self.assertFalse((self.root / "executed").exists())

    def test_legacy_command_block_and_explicit_gap(self):
        block = "python3 - <<'PY'\nprint('example:')\nPY\ncargo test -p example"
        body = self.cli(0, *self.args[:-1], "Windows untested").split("Tested-tree:")[0]
        self.commit(body.replace("cargo test -p example", block))
        report, = json.loads(self.cli(0, "read", "HEAD"))
        self.assertEqual(report["fields"]["Validated-checks"], [block])
        self.assertEqual(report["fields"]["Validation-gaps"], ["Windows untested"])

    def test_invalid_ids_and_stale_tree(self):
        body = self.cli(0, *self.args)
        other = self.commit("Other branch")
        self.git("checkout", "-q", "--detach", self.base)
        for invalid in (self.base[:10], other, self.tree, "0" * len(self.base)):
            tip = self.commit(body.replace(self.base, invalid))
            report, = json.loads(self.cli(1, "read", tip))
            self.assertIn("Validated-main", str(report["issues"]))
            self.assertIn("Tested-tree", str(report["issues"]))
        self.commit(body + f"Validated-main: {self.base}\nTested-tree: {self.tree}")
        report, = json.loads(self.cli(1, "read", "HEAD"))
        self.assertIn("duplicate Validated-main", report["issues"])
        self.assertIn("duplicate Tested-tree", report["issues"])


if __name__ == "__main__":
    unittest.main()
