"""Offline plan and rejection tests. No package execution."""
import copy
import hashlib
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import stage
import verify


class EmacsDeps(unittest.TestCase):
    def test_plans(self):
        self.assertEqual(len(stage.LOCK["targets"]), 5)
        for cpv, plan in stage.LOCK["targets"].items():
            with self.subTest(cpv=cpv):
                self.assertTrue(set(plan["archives"]) <= stage.LOCK["sources"].keys())
                deps = stage.LOCK["common"] | plan["extras"]
                dynamic = "dynamic-loading" in deps["app-editors/emacs-31.1-r5"]["USE"].split()
                self.assertEqual(dynamic, cpv.startswith("app-emacs/vterm-"))
                effective = {"A": " ".join(plan["archives"]), "USE": plan["use"]}
                verify.settings(cpv, effective, effective["A"], deps)
                with self.assertRaisesRegex(ValueError, "archive"):
                    verify.settings(cpv, effective, effective["A"] + " extra", deps)
                wrong = copy.deepcopy(deps)
                wrong["app-editors/emacs-31.1-r5"]["USE"] = ""
                with self.assertRaisesRegex(ValueError, "USE"):
                    verify.settings(cpv, effective, effective["A"], wrong)
                for binary in deps.keys() & stage.LOCK["binary"].keys():
                    bad = copy.deepcopy(deps)
                    bad[binary]["BINPKGMD5"] = "0" * 32
                    with self.assertRaisesRegex(ValueError, "binary"):
                        verify.settings(cpv, effective, effective["A"], bad)

    def test_cache(self):
        with tempfile.TemporaryDirectory() as tmp, patch("stage.subprocess.run") as run:
            path = Path(tmp) / "source"
            digest = hashlib.sha256(b"ok").hexdigest()
            with self.assertRaises(FileNotFoundError):
                stage.obtain(path, digest, "unused", False)
            path.write_bytes(b"ok")
            self.assertEqual(stage.obtain(path, digest, "unused", False), path)
            path.write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "mismatch"):
                stage.obtain(path, digest, "unused", True)
            run.assert_not_called()

    def test_shell(self):
        for name in ("run.sh", "bootstrap.sh", "target.sh"):
            subprocess.run(["bash", "-n", stage.HERE / name], check=True)


if __name__ == "__main__":
    unittest.main()
