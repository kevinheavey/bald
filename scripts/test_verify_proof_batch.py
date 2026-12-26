"""Run the real recorder and compile driver against temporary Git trees and a test Lean."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


SCRIPTS = Path(__file__).resolve().parent


class VerifyProofBatch(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.repo = self.root / "repo"
        self.result = self.root / "result.json"
        self.proofs = self.repo / "verification"
        self.proofs.mkdir(parents=True)
        (self.repo / "scripts").mkdir()
        for name in ("compile-lean.py", "check-lean-version.sh"):
            shutil.copy(SCRIPTS / name, self.repo / "scripts")
        shutil.copy(SCRIPTS.parent / "lean-toolchain", self.repo)
        (self.proofs / "Root.lean").write_text("import Leaf\n")
        (self.proofs / "Leaf.lean").write_text("def x := 1\n")
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "pin")
        self.pin = self.git("rev-parse", "HEAD")
        lean = self.root / "bin/lean"
        lean.parent.mkdir()
        lean.write_text('''#!/bin/sh
set -eu
prefix=$(dirname "$(dirname "$0")")
case "$1" in
--version) echo "Lean (version $(sed 's/.*:v//' ../lean-toolchain), test)" ;;
--print-prefix) echo "$prefix" ;;
--src-deps)
    echo "$prefix/src/lean/Init.lean"
    if [ "$2" = Root.lean ]; then echo "$LEAN_SRC_PATH/Leaf.lean"; fi ;;
-DwarningAsError=true)
    test "$2" = -o
    echo "$4" >> "$prefix/calls"
    if [ "$4" = Root.lean ]; then
        test -f "$LEAN_PATH/Leaf.olean"
        case "${MODE:-}" in
        fail) exit 1 ;;
        missing) exit 0 ;;
        stage) touch ../new; git add ../new ;;
        tool) echo "# changed" >> "$0" ;;
        race) echo winner > "$prefix/result.json" ;;
        esac
    fi
    touch "$3" ;;
*) exit 1 ;;
esac
''')
        lean.chmod(0o755)
        self.env = {"PATH": f"{lean.parent}:{os.environ['PATH']}"}

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def invoke(self, status, *args, **env):
        process = subprocess.run([sys.executable, SCRIPTS / "verify-proof-batch.py", *args],
                                 cwd=self.repo, env=self.env | env, text=True, capture_output=True)
        self.assertEqual(process.returncode, status, process.stdout + process.stderr)
        return process.stdout

    def test_combined_tree(self):
        self.invoke(0, "run", self.pin, self.result, "Root")
        original = self.result.read_bytes()
        self.invoke(2, "run", self.pin, self.result, "Root")
        self.assertEqual(original, self.result.read_bytes())
        (self.repo / "other").touch()
        self.git("add", ".")
        self.invoke(0, "compare", self.result, "Root")
        self.invoke(1, "compare", self.result, "Leaf")
        self.invoke(2, "compare", self.result, "--", "--help")
        (self.proofs / "Leaf.lean").write_text("def x := 2\n")
        self.git("add", ".")
        self.assertIn("verification/Leaf.lean", self.invoke(1, "compare", self.result, "Root"))
        self.assertEqual((self.root / "calls").read_text().splitlines(), ["Leaf.lean", "Root.lean"])
        result = json.loads(original)
        raw = next(iter(result.values()))
        self.result.write_text(json.dumps(raw))
        self.invoke(2, "compare", self.result, "Root")
        raw["sha256"] = "bad"
        self.result.write_text(json.dumps(result))
        self.invoke(2, "compare", self.result, "Root")

    def test_failed_or_unstable_run(self):
        for mode in ("fail", "missing", "tool", "stage"):
            with self.subTest(mode=mode):
                self.invoke(2, "run", self.pin, self.result, "Root", MODE=mode)
                self.assertFalse(self.result.exists())
                self.assertEqual(set(self.root.iterdir()), {self.repo, self.root / "bin", self.root / "calls"})

    def test_publication_race(self):
        self.invoke(2, "run", self.pin, self.result, "Root", MODE="race")
        self.assertEqual(self.result.read_text(), "winner\n")

    def test_reject_before_compile(self):
        alias = self.root / "alias"
        alias.symlink_to(self.repo)
        for path in (self.repo, self.repo / ".git", alias):
            self.invoke(2, "run", self.pin, path / "pass", "Root")
            self.assertFalse((path / "pass").exists())
        self.invoke(2, "run", "HEAD", self.result, "Root")
        self.invoke(2, "run", self.pin, self.result, "Root", BALD_LEAN_MODULES="cache")
        (self.repo / "untracked").touch()
        self.invoke(2, "run", self.pin, self.result, "Root")
        self.assertFalse(self.result.exists())
        self.assertFalse((self.root / "calls").exists())


if __name__ == "__main__":
    unittest.main()
