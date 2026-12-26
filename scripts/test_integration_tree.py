"""Exercise the publisher's tree comparison in an isolated Git repository."""

from pathlib import Path
import subprocess
import tempfile
import unittest

CHECK = Path(__file__).resolve().with_name("check-integration-tree.sh")


class IntegrationTree(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.git("init", "-q")
        self.source = self.root / "Proof.lean"
        self.source.write_text("example : True := trivial\n")
        self.git("add", ".")
        self.git("-c", "user.name=Kevin Heavey", "-c", "user.email=kevinheavey123@gmail.com",
                 "commit", "-qm", "Fixture")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def check(self, code, *args):
        result = subprocess.run([CHECK, *args], cwd=self.root, capture_output=True, text=True)
        self.assertEqual(result.returncode, code, result.stderr)
        return result.stdout

    def test_staged_candidate(self):
        self.assertIn(self.git("write-tree"), self.check(0))
        (self.root / "empty").mkdir()
        self.check(0, "HEAD")
        self.git("mv", "Proof.lean", "Other.lean")
        changes = self.check(1, "HEAD")
        self.assertIn("D\tProof.lean", changes)
        self.assertIn("A\tOther.lean", changes)
        self.check(0, self.git("write-tree"))

    def test_unrecorded_inputs(self):
        self.check(2, "invalid-ref")
        self.source.write_text("changed")
        self.check(2, "HEAD")
        self.git("add", ".")
        self.assertIn("M\tProof.lean", self.check(1, "HEAD"))
        (self.root / "untracked").touch()
        self.check(2)


if __name__ == "__main__":
    unittest.main()
