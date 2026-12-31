"""Exercise the real gate with recording stand-ins for the expensive commands."""

import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest

GATE = Path(__file__).resolve().with_name("check-before-commit.sh")
GUARDS = """crate-size wildcard-imports path-attributes include-macros env-reads pub-use
rayon-in-once publish-deps git-size lockfiles skip-messages test-runners lean-sorry proof-modules format""".split()
QUICK = [f"scripts/check-{name}.py" for name in GUARDS] + [
    "scripts/check-proof-plan.sh", "scripts/check-crates-aeneas.py --check",
    "scripts/check-lean-formats.py --imports",
    "scripts/test_crates_aeneas.py", "scripts/test_changed_proofs.py", "scripts/test_unshown.py", "scripts/test_proof_suites.py",
]
STUB = """#!/bin/bash
case ${0##*/} in
    python3) command="$*" ;;
    cargo) command="cargo $*" ;;
    *) command="scripts/${0##*/}" ;;
esac
echo "$command" >>calls
if [[ "$command" == "$BLOCK" ]]; then
    for ((i=0; i<500; i++)); do
        [[ -e ready ]] && break
        sleep 0.01
    done
    [[ -e ready ]] || exit 18
    echo finished >>calls
fi
if [[ "$command" == "$UNBLOCK" ]]; then
    touch ready
fi
if [[ "$command" == "$REJECT" || "$command" == "$SECOND" ]]; then
    echo "FAILED diagnostic from $command" >&2
    exit 17
fi
"""


class Gate(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "scripts").mkdir()
        for name in ("python3", "cargo", "scripts/check-proof-plan.sh", "scripts/check-release.sh"):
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

    def gate(self, *args, reject="", second="", block="", unblock="", status=0):
        calls = self.root / "calls"
        calls.write_text("")
        logs = self.root / "logs"
        logs.mkdir(exist_ok=True)
        env = dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}", TMPDIR=str(logs),
                   REJECT=reject, SECOND=second, BLOCK=block, UNBLOCK=unblock)
        result = subprocess.run([GATE, *args], cwd=self.root, env=env, capture_output=True,
                                text=True, timeout=15)
        self.assertEqual(list(logs.iterdir()), [])
        for command in (reject, second):
            if command:
                self.assertIn(f"diagnostic from {command}", result.stderr)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        if status:
            self.assertIn("FAILED", result.stderr)
            self.assertNotIn("all checks passed", result.stdout)
        return calls.read_text().splitlines()

    def test_modes(self):
        self.assertCountEqual(self.gate("--quick"), QUICK + [self.copied])
        calls = self.gate("--test", "sample", "-p", "one", "-p", "two")
        self.assertCountEqual(calls[:-5], QUICK + [self.copied])
        self.assertCountEqual(calls[-5:-2], ["scripts/check-release.sh", "scripts/test_check_mutants.py", "scripts/check-mutants.py"])
        self.assertLess(calls.index("scripts/test_check_mutants.py"), calls.index("scripts/check-mutants.py"))
        self.assertEqual(calls[-2:], ["cargo test --profile ci-test -p bald --test sample",
                                     "cargo test --profile ci-test -p one -p two"])
        self.assertEqual(self.gate("--lean-only", status=1), [])
        (self.root / "verification").mkdir()
        (self.root / "verification/Test.lean").touch()
        self.git("add", "verification")
        self.assertCountEqual(self.gate("--lean-only"), QUICK + [self.copied])
        self.git("add", "scripts")
        self.assertEqual(self.gate("--lean-only", status=1), [])

    def test_early_release(self):
        release = "scripts/check-release.sh"
        for blocked, unblock in [(release, self.copied), (self.copied, release)]:
            calls = self.gate("--parallel-release", "-p", "one", block=blocked, unblock=unblock)
            self.assertCountEqual(calls[:-1], QUICK + [self.copied, release, "finished",
                                                     "scripts/test_check_mutants.py", "scripts/check-mutants.py"])
            self.assertEqual(calls[-1], "cargo test --profile ci-test -p one")
        calls = self.gate("--parallel-release", "-p", "one", reject=release, status=1)
        self.assertFalse(any(call.startswith("cargo ") for call in calls))
        for check in ("scripts/check-format.py", "scripts/test_changed_proofs.py"):
            calls = self.gate("--parallel-release", "-p", "one", block=release, unblock=check, reject=check, status=1)
            self.assertIn("finished", calls)
            self.assertNotIn("scripts/check-mutants.py", calls)
            self.assertFalse(any(call.startswith("cargo ") for call in calls))
        for mode in ("--quick", "--lean-only"):
            self.assertEqual(self.gate(mode, "--parallel-release", status=1), [])

    def test_parallel_release_checks(self):
        release, mutants = "scripts/check-release.sh", "scripts/check-mutants.py"
        for blocked, rejected in [(release, mutants), (mutants, release)]:
            calls = self.gate("-p", "one", block=blocked, unblock=rejected, reject=rejected, status=1)
            self.assertIn("finished", calls)
            self.assertFalse(any(call.startswith("cargo ") for call in calls))
        calls = self.gate("-p", "one", reject="scripts/test_check_mutants.py", status=1)
        self.assertNotIn(mutants, calls)
        self.assertFalse(any(call.startswith("cargo ") for call in calls))

    def test_plan_overlaps_metadata(self):
        # Holding up Cargo metadata must not prevent the plan from starting.
        calls = self.gate("--quick", block="scripts/check-lockfiles.py", unblock="scripts/check-proof-plan.sh")
        self.assertCountEqual(calls, QUICK + [self.copied, "finished"])

    def test_independent_proof_tests_overlap(self):
        calls = self.gate("--quick", block="scripts/test_changed_proofs.py", unblock="scripts/test_unshown.py")
        self.assertCountEqual(calls, QUICK + [self.copied, "finished"])

    def test_multiple_failures_drain_other_checks(self):
        calls = self.gate("--test", "sample", reject="scripts/check-format.py",
                          second="scripts/test_changed_proofs.py", status=1,
                          block="scripts/check-lockfiles.py", unblock="scripts/check-proof-plan.sh")
        self.assertIn("finished", calls)
        self.assertNotIn("scripts/check-release.sh", calls)
        self.assertFalse(any(call.startswith("cargo ") for call in calls))

    def test_interrupt_drains_format_and_removes_log(self):
        logs = self.root / "logs"
        logs.mkdir()
        env = dict(os.environ, PATH=f"{self.root}:{os.environ['PATH']}", TMPDIR=str(logs),
                   BLOCK="scripts/check-format.py")
        calls = self.root / "calls"
        with subprocess.Popen([GATE], cwd=self.root, env=env, stdout=subprocess.DEVNULL) as gate:
            try:
                for _ in range(500):
                    if calls.exists() and "scripts/check-format.py" in calls.read_text():
                        break
                    time.sleep(0.01)
                else:
                    self.fail("format did not start")
                gate.terminate()
                (self.root / "ready").touch()
                self.assertEqual(gate.wait(timeout=10), 143)
            finally:
                (self.root / "ready").touch()
        self.assertIn("finished", calls.read_text().splitlines())
        self.assertNotIn("scripts/check-release.sh", calls.read_text())
        self.assertEqual(list(logs.iterdir()), [])

    def test_every_guard_blocks_release_and_tests(self):
        for command in QUICK + [self.copied]:
            with self.subTest(command=command):
                calls = self.gate("-p", "one", reject=command, status=1)
                self.assertIn(command, calls)
                self.assertNotIn("scripts/check-release.sh", calls)
                self.assertFalse(any(call.startswith("cargo ") for call in calls))


if __name__ == "__main__":
    unittest.main()
