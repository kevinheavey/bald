import hashlib
import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import retry
import verify


class Scientific(unittest.TestCase):
    def test_producers(self):
        good = "(DW_TAG_compile_unit) DW_AT_producer : GNU Ada -gnat12 -O2 -g -O0"
        verify.verify([good])
        for bad in ("", good + " -O", good + " -Og", good + " -g0", good.replace("-g ", "")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                verify.verify([good, bad] if bad else [])

    def test_wrong_effective_archive(self):
        cpv = "app-misc/gcal-4.1-r3"
        spec = retry.LOCK[cpv]
        data = json.dumps({
            "cpv": cpv,
            "archives": [{"file": spec["A"], "sha256": spec["sha256"]}],
            "configurations": [{"use": spec["use"], "files": ["distfiles/wrong.tar"]}],
        }).encode()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage = root / "stage" / cpv
            stage.mkdir(parents=True)
            (stage / "recipe.json").write_bytes(data)
            with patch.dict(spec, recipe=hashlib.sha256(data).hexdigest()):
                with self.assertRaisesRegex(ValueError, "unexpected effective A"):
                    retry.inputs(root, cpv)

    def test_cached_dependency_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "gcc-15.3.0.gpkg").write_bytes(b"bad")
            with self.assertRaises(ValueError):
                retry.dependencies(root, "sci-electronics/ghdl-6.0.0", False)

    def test_offline_isolation(self):
        with tempfile.TemporaryDirectory() as tmp, patch("retry.subprocess.run") as run:
            run.return_value = subprocess.CompletedProcess([], 1)
            cpv = "app-misc/gcal-4.1-r3"
            self.assertEqual(1, retry.run("image", cpv, b"input", Path(tmp) / "out"))
            cmd = run.call_args.args[0]
            self.assertIn("--network=none", cmd)
            self.assertIn("--rm", cmd)
            self.assertIn("--cap-drop=ALL", cmd)
            self.assertFalse({"-v", "--mount", "--volume", "-e", "--env-file"} & set(cmd))
            self.assertEqual(cmd[-1], "gcal-4.1.tar.xz")


if __name__ == "__main__":
    unittest.main()
