"""Exercise the focused runner across the Cargo and libtest process boundaries."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("test-focused.py").resolve()


class Focused(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="focused tests ")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.log = self.root / "calls"
        self.env = dict(os.environ, PATH=f"{self.root}{os.pathsep}{os.environ['PATH']}", LOG=str(self.log))
        self.program("cargo", """
log(sys.argv[1:])
if 'FAIL_BUILD' in os.environ:
    sys.exit("build failed")
""")

    def program(self, name, body):
        path = self.root / name
        path.write_text(f"#!{sys.executable}\n" + """
import json, os, sys
def log(args):
    with open(os.environ['LOG'], 'a') as out:
        print(json.dumps(args), file=out)
""" + body)
        path.chmod(0o755)
        return str(path)

    def run_focus(self, *args, status=0):
        result = subprocess.run([sys.executable, SCRIPT, *args], cwd=self.root, env=self.env,
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, status, result.stderr)
        return result

    def calls(self):
        return [json.loads(line) for line in self.log.read_text().splitlines()]

    def test_shared_filter_uses_plain_cargo_every_time(self):
        for _ in range(2):
            self.run_focus("one=gc", "two=gc", "--", "--skip", "some name")
        self.assertEqual(self.calls(), [
            ["test", "--locked", "--profile", "ci-test", "-p", "bald", "--test", "one",
             "--test", "two", "--", "gc", "--skip", "some name"]
        ] * 2)

    def test_distinct_filters_follow_executable_and_keep_diagnostics(self):
        self.run_focus("--no-fail-fast", "one", "two=a::b = *", "--", "--exact", "--nocapture")
        [command] = self.calls()
        self.assertIn("--no-fail-fast", command)
        config = command[command.index("--config") + 1]
        runner = json.loads(config.removeprefix('target."cfg(all())".runner='))
        args = command[command.index("--") + 1:]
        self.assertEqual(args[0], "--bald-focused-filters")
        for name in ("two", "one"):
            binary = self.program(name + "-0123456789abcdef", """
log(sys.argv)
print("test output")
print("assertion failed", file=sys.stderr)
sys.exit(101)
""")
            result = subprocess.run([*runner, binary, *args], env=self.env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 101)
            self.assertEqual(result.stdout, "test output\n")
            self.assertIn("assertion failed", result.stderr)
            expected = ["a::b = *"] if name == "two" else []
            self.assertEqual(self.calls()[-1], [binary, *expected, "--exact", "--nocapture"])

    def test_build_failure_is_final(self):
        self.env["FAIL_BUILD"] = "1"
        result = self.run_focus("one", "two=x", status=1)
        self.assertIn("build failed", result.stderr)
        self.assertEqual(len(self.calls()), 1)

    def test_reject_ambiguous_selections(self):
        for args in [(), ("*",), ("one", "one=x"), ("one=",), ("one=--list",), ("--release", "one")]:
            with self.subTest(args=args):
                self.run_focus(*args, status=2)
        self.assertFalse(self.log.exists())

    def test_unexpected_executable_fails_closed(self):
        for name in ("other-0123456789abcdef", "one-stale"):
            binary = self.program(name, "log(sys.argv)")
            result = self.run_focus("--dispatch", binary, "--bald-focused-filters", '{"one":[]}', status=1)
            self.assertIn("unexpected focused test", result.stderr)
        self.assertFalse(self.log.exists())


if __name__ == "__main__":
    unittest.main()
