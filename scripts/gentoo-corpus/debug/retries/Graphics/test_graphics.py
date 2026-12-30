"""Integration checks against verified release inputs, without running ebuilds."""

import json
from pathlib import Path
import sys
import tempfile
import unittest

import audit
import dependencies
import graphics


class Retry(unittest.TestCase):
    def test_plans(self):
        expected = {
            "jp2a": (5, "libwebp-1.6.0.tar.gz", "jpeg kernel_linux png"),
            "pdf2svg": (31, "poppler-26.09.0.tar.xz", "cairo cxx"),
            "viewer": (23, "freeglut-3.8.0.tar.gz", "libglvnd-1.7.0 -* X"),
            "allegro": (0, "allegro-4.4.3.1.tar.gz", "allegro-4.4.3.1-r1 -*"),
            "urt": (0, "urt-3.2_rc1_p20250101.tar.gz", "urt-3.2_rc1_p20250101 -*"),
        }
        for cpv in graphics.TARGETS:
            with self.subTest(cpv=cpv), tempfile.TemporaryDirectory() as tmp:
                job = Path(tmp)
                graphics.prepare(ROOT, cpv, job)
                dependencies.stage(ROOT / "tree", job, CACHE)
                plan = json.loads((job / "plan.json").read_text())
                count, archive, flags = expected[cpv.split("/")[1].split("-")[0]]
                self.assertEqual(len(plan["additional_inventory"]), count)
                self.assertEqual(plan["release"]["build_ok"], count > 0)
                self.assertIn(flags, (job / "seed/use").read_text())
                self.assertTrue((job / "seed/distfiles" / archive).is_file())
                self.assertEqual((job / "seed/packages").read_text(), cpv + "\n")
                self.assertTrue(plan["requested_flags"].startswith("-O0 -g -pipe"))
                if cpv == graphics.TARGETS[0]:
                    self.assertIn("-g3", (job / "seed/jp2a.env").read_text())

    def test_probe_is_insufficient(self):
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            cpv = graphics.TARGETS[-1]
            graphics.prepare(ROOT, cpv, job)
            raw = job / "raw"
            links = raw / "records/links-bfd"
            links.mkdir(parents=True)
            (raw / "status").write_text("0")
            (raw / "effective.json").write_text("{}")
            (raw / "records/installed.json").write_text(json.dumps({"target": cpv, "packages": []}))
            probe = dict(exit=0, flavor="bfd", output="conftest", output_sha256="a" * 64)
            (links / "probe.json").write_text(json.dumps(probe))
            with self.assertRaisesRegex(ValueError, "missing target link"):
                audit.audit(job)

    def test_corruption(self):
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            graphics.prepare(ROOT, graphics.TARGETS[0], job)
            for path in CACHE.iterdir():
                if path.is_file():
                    (job / path.name).symlink_to(path.resolve())
            bad = job / "libwebp-1.6.0.tar.gz"
            bad.unlink()
            bad.write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
                dependencies.stage(ROOT / "tree", job, job)


if __name__ == "__main__":
    ROOT, CACHE = map(Path, sys.argv[1:])
    unittest.main(argv=sys.argv[:1])
