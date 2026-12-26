"""Exercise the real gate with recording stand-ins for the expensive commands."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

GATE = Path(__file__).resolve().with_name("check-before-commit.sh")
GUARDS = """crate-size wildcard-imports path-attributes include-macros env-reads pub-use
rayon-in-once publish-deps git-size lockfiles skip-messages test-runners lean-sorry format""".split()
QUICK = [f"scripts/check-{name}.py" for name in GUARDS] + [
    "scripts/check-kani-plan.sh", "scripts/check-crates-aeneas.py --check",
    "scripts/test_crates_aeneas.py", "scripts/test_changed_proofs.py", "scripts/test_unshown.py",
]
STUB = """#!/bin/bash
case ${0##*/} in
    python3) command="$*" ;;
    cargo) command="cargo $*" ;;
    *) command="scripts/${0##*/}" ;;
esac
echo "$command" >>calls
if [[ "$command" == "$REJECT" ]]; then
    echo "FAILED $command" >&2
    exit 17
fi
"""


class Gate(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "scripts").mkdir()
        for name in ("python3", "cargo", "scripts/check-kani-plan.sh", "scripts/check-release.sh"):
            path = self.root / name
            path.write_text(STUB)
            path.chmod(0o755)
        self.git("init", "-q")
        self.git("-c", "user.name=test", "-c", "user.email=test@example.com", "commit",
                 "--allow-empty", "--no-gpg-sign", "-qm", "base")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.copied = "scripts/changed-proofs.py --copied " + self.git("rev-parse", "HEAD")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def gate(self, *args, reject="", status=0):
        calls = self.root / "calls"
        calls.write_text("")
        env = dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}", REJECT=reject)
        result = subprocess.run([GATE, *args], cwd=self.root, env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        if status:
            self.assertIn("FAILED", result.stderr)
            self.assertNotIn("all checks passed", result.stdout)
        return calls.read_text().splitlines()

    def test_modes(self):
        self.assertCountEqual(self.gate("--quick"), QUICK + [self.copied])
        calls = self.gate("--test", "sample", "-p", "one", "-p", "two")
        self.assertCountEqual(calls[:-3], QUICK + [self.copied])
        self.assertEqual(calls[-3:], ["scripts/check-release.sh",
                         "cargo test --profile ci-test -p bald --test sample",
                         "cargo test --profile ci-test -p one -p two"])
        self.assertEqual(self.gate("--lean-only", status=1), [])
        (self.root / "verification").mkdir()
        (self.root / "verification/Test.lean").touch()
        self.git("add", "verification")
        self.assertCountEqual(self.gate("--lean-only"), QUICK + [self.copied])
        self.git("add", "scripts")
        self.assertEqual(self.gate("--lean-only", status=1), [])

    def test_every_guard_blocks_release_and_tests(self):
        for command in QUICK + [self.copied]:
            with self.subTest(command=command):
                calls = self.gate("-p", "one", reject=command, status=1)
                self.assertIn(command, calls)
                self.assertNotIn("scripts/check-release.sh", calls)
                self.assertFalse(any(call.startswith("cargo ") for call in calls))


if __name__ == "__main__":
    unittest.main()
