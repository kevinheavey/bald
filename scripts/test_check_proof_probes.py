"""The release gate checks warnings and uses the same Clippy artifacts for the probes."""

import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("probes", Path(__file__).with_name("check-proof-probes.py"))
probes = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probes)


class Clippy(unittest.TestCase):
    def test_release_uses_one_locked_run(self):
        source = probes.ROOT / "verification/sample.rs"
        artifact = dict(reason="compiler-artifact", profile=dict(test=False, opt_level="3"),
                        target=dict(name="bald-test", kind=["lib"]), filenames=["out/test.rmeta"])
        with (patch.object(sys, "argv", ["probes", "--release-check"]),
              patch.object(probes, "programs", return_value={source: {"bald-test"}}),
              patch.object(subprocess, "run", side_effect=[
                  subprocess.CompletedProcess([], 0, json.dumps(artifact), ""),
                  subprocess.CompletedProcess([], 0, "", "")]) as run):
            probes.main()
        cargo, rustc = [call.args[0] for call in run.call_args_list]
        self.assertEqual(cargo, ["cargo", "clippy", "--release", "--message-format=json",
                                 "--workspace", "--all-targets", "--locked"])
        self.assertEqual(rustc[0], "rustc")
        self.assertIn("-Ldependency=out", rustc)
        self.assertIn("bald_test=out/test.rmeta", rustc)

    def test_diagnostics(self):
        warning = json.dumps(dict(reason="compiler-message", message=dict(level="warning", rendered="lint")))
        for status, stdout, stderr in [(0, warning, ""), (0, "", "info\nwarning: manifest"),
                                       (0, "", "error: manifest"), (1, "", "build failed"), (0, "bad JSON", "")]:
            with (self.subTest(status=status, stdout=stdout, stderr=stderr),
                  patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], status, stdout, stderr)),
                  self.assertRaises(SystemExit)):
                probes.libraries([], strict=True)

    def test_focused_invocation(self):
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, "", "")) as run:
            probes.libraries(["-p", "bald-test"])
        self.assertEqual(run.call_args.args[0], [*probes.CLIPPY, "-p", "bald-test"])


if __name__ == "__main__":
    unittest.main()
