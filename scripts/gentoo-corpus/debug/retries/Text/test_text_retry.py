"""Integration tests using only the pinned offline staging directory."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import text_retry


class TextRetry(unittest.TestCase):
    def test_release(self):
        with tempfile.TemporaryDirectory() as tmp:
            for cpv in text_retry.RECIPES:
                with self.subTest(cpv=cpv):
                    dest = Path(tmp) / cpv
                    text_retry.generate(packages, staged, cpv, dest)
                    subprocess.run(["bash", "-n", dest / "capture_text.sh"], check=True)
                    plan = json.loads((dest / "plan.json").read_text())
                    self.assertEqual(plan["configuration"]["cpv"], cpv)
                    self.assertEqual(plan["requested"], "-O0 -g -pipe")
                    self.assertNotIn("-O", plan["extra_cflags"])
                    self.assertNotIn("test", plan["configuration"]["use"].split())
                    self.assertEqual(plan["release"]["build_ok"],
                                     not cpv.startswith(("app-misc/gnuit-", "app-text/uudeview-")))
                    if cpv.startswith(("app-text/a2ps-", "app-editors/leafpad-")):
                        self.assertIn("sys-devel/gettext-0.23.2", plan["dependencies"])
                    if cpv.startswith("app-text/cpdf-"):
                        self.assertIn("dev-ml/camlpdf-2.8.1", plan["dependencies"])

    def test_manifest_and_tampering(self):
        cpv = "app-misc/gnuit-4.9.5-r2"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            copy = root / cpv
            shutil.copytree(staged / cpv, copy)
            text_retry.generate(packages, root, cpv, root / "valid")
            self.assertIn(
                "7b427e6cfdd33a7fbcc6a53e355c175ee9fcc8ea4581a5e3f8267b36d62d7f78"
                "  /var/db/repos/gentoo/app-misc/gnuit/Manifest",
                (root / "valid/checks").read_text().splitlines(),
            )
            patch = next((copy / "tree").rglob("*.patch"))
            patch.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA256 mismatch"):
                text_retry.generate(packages, root, cpv, root / "invalid")
            self.assertFalse((root / "invalid").exists())

    def test_bad_digest(self):
        with self.assertRaisesRegex(ValueError, "SHA256 mismatch"):
            text_retry.check(packages, "0" * 64)


if __name__ == "__main__":
    packages, staged = map(Path, sys.argv[1:])
    unittest.main(argv=sys.argv[:1])
