"""Exercise rollup-triage.py against a real, disposable Git graph."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("rollup-triage.py").resolve()


class Triage(unittest.TestCase):
    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.repo = Path(directory.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.org")
        self.git("commit", "-qm", "base", "--allow-empty", "--no-gpg-sign")
        tree = self.git("rev-parse", "HEAD^{tree}")
        self.ids = {"base": self.git("rev-parse", "HEAD")}
        self.git("branch", "base")

        def commit(name, *parents):
            args = [arg for parent in parents for arg in ("-p", self.ids[parent])]
            oid = self.git("commit-tree", tree, *args, "-m", name)
            self.ids[name] = oid
            self.git("update-ref", f"refs/heads/{name}", oid)

        commit("main", "base")
        commit("bad", "base")
        commit("child", "bad")
        commit("sibling", "base")
        commit("fast", "main")
        commit("hold", "main")
        commit("carry", "hold", "child")
        commit("later", "carry")
        commit("stack", "sibling")
        commit("join", "base", "main")
        commit("unrelated")

    def run_cli(self, *args, success=True):
        run = subprocess.run([sys.executable, SCRIPT, *args], cwd=self.repo, text=True, capture_output=True)
        if success:
            self.assertEqual(run.returncode, 0, run.stderr)
            self.assertIn("verification unchecked", run.stdout)
            return run.stdout.splitlines()[1:]
        self.assertNotEqual(run.returncode, 0)
        self.assertEqual(run.stdout, "")
        return run.stderr

    def test_transitive_and_priority(self):
        before = self.git("show-ref", "--head")
        rows = self.run_cli("--main", self.ids["main"], "--blocked", "bad", "--held", "hold",
                            "--prefer", "later", "--prefer", self.ids["fast"],
                            "bad", "later", "sibling", "carry", "fast", "child", "hold", "base")
        bad = f"blocked=bad@{self.ids['bad']}"
        held = f"held=hold@{self.ids['hold']}"
        self.assertEqual(rows, [
            f"independent preferred fast {self.ids['fast']}",
            f"independent sibling {self.ids['sibling']}",
            f"blocked bad {self.ids['bad']} {bad}",
            f"blocked later {self.ids['later']} {bad} {held}",
            f"blocked carry {self.ids['carry']} {bad} {held}",
            f"blocked child {self.ids['child']} {bad}",
            f"blocked hold {self.ids['hold']} {held}",
            f"merged base {self.ids['base']}",
        ])
        self.assertEqual(self.git("show-ref", "--head"), before)

    def test_only_one_parent_in_main_qualifies(self):
        rows = self.run_cli("--main", "main", "--prefer", "stack", "--prefer", "fast", "--prefer", "sibling",
                            "stack", "bad", "sibling", "fast", "join", "unrelated")
        self.assertEqual([row.rsplit(" ", 1)[0] for row in rows], [
            "independent preferred fast", "independent preferred sibling", "independent bad",
            "review stack", "review join", "review unrelated",
        ])

    def test_pinned_boundary_and_integrated_block(self):
        rows = self.run_cli("--main", "base", "fast", "main")
        self.assertEqual(rows, [f"independent main {self.ids['main']}", f"review fast {self.ids['fast']}"])
        rows = self.run_cli("--main", "main", "--blocked", "base", "main", "fast")
        self.assertEqual(rows, [f"integrated blocked base {self.ids['base']}",
                                f"independent fast {self.ids['fast']}", f"merged main {self.ids['main']}"])

    def test_ambiguous_worker_requires_full_ref(self):
        self.git("tag", "fast", "bad")
        self.assertIn("fast", self.run_cli("--main", "main", "fast", success=False))
        rows = self.run_cli("--main", "main", "refs/heads/fast")
        self.assertEqual(rows, [f"independent refs/heads/fast {self.ids['fast']}"])

    def test_missing_inputs_fail_without_partial_report(self):
        for option in ("--blocked", "--held", "--prefer", "--main"):
            with self.subTest(option=option):
                self.assertIn("missing", self.run_cli("--main", "main", option, "missing", "fast", success=False))
        self.assertIn("missing", self.run_cli("--main", "main", "fast", "missing", success=False))
        self.assertIn("listed worker", self.run_cli("--main", "main", "--prefer", "hold", "fast", success=False))


if __name__ == "__main__":
    unittest.main()
