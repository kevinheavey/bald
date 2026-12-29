"""Integration tests using verified public inputs. No builds on the host."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

import retry


class X11(unittest.TestCase):
    def test_plans(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "out"
            retry.generate(stage, release, out)
            plans = sorted(out.glob("*/*/plan.json"))
            self.assertEqual(len(plans), 6)
            for path in plans:
                plan = json.loads(path.read_text())
                cpv = plan["source"]["cpv"]
                expected = "-O0 -g -pipe"
                if "astime" in cpv:
                    expected += " -g3 -fgnu89-inline"
                self.assertEqual(plan["requested"]["CFLAGS"], expected)
                self.assertEqual(
                    plan["release"]["use"], plan["source"]["configurations"][0]["use"]
                )
                if cpv.startswith("app-editors/"):
                    self.assertEqual(plan["user_patches"], [retry.OPAQUE])
                    self.assertIn("sys-libs/ncurses-6.5_p20251220", plan["providers"])
                    self.assertFalse(plan["release"]["build_ok"])
                else:
                    self.assertEqual(plan["user_patches"], [])
                    self.assertTrue(plan["release"]["build_ok"])
                    provider = (
                        "x11-libs/gtk+-3.24.52"
                        if "gxmessage" in cpv
                        else "x11-libs/libX11-1.8.14"
                    )
                    self.assertIn(provider, plan["providers"])
                use = (path.parent / "package.use").read_text()
                if "gxmessage" in cpv:
                    self.assertIn("=x11-libs/cairo-1.18.4-r1 X", use)
                if "astime" in cpv:
                    self.assertIn("-jpeg", use)
                if "pspresent" in cpv:
                    self.assertIn("-xinerama", use)

    def test_corrupt_release(self):
        with self.assertRaisesRegex(ValueError, "SHA256 mismatch"):
            retry.generate(stage, retry.HERE / "packages", Path("unused"))

    def test_missing_provider(self):
        with self.assertRaises(ValueError):
            retry.providers({"cpv": "test", "dependencies": "[]"}, "libX11")


if __name__ == "__main__":
    stage, release = map(Path, sys.argv[1:])
    unittest.main(argv=sys.argv[:1])
