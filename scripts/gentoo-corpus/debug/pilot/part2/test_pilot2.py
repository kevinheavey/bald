"""Offline checks, with optional verified source and Gentoo29Notices integration."""

import argparse
import json
import os
from pathlib import Path
import tempfile
import unittest

import extract


class Pilot2(unittest.TestCase):
    def test_corrupt_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            (cache / "SHA256SUMS").write_bytes(b"corrupt")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                extract.build(cache, cache / "out")
            self.assertFalse((cache / "out").exists())

    def test_manifest(self):
        with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
            extract.check_manifest("DIST a 1 BLAKE2B x SHA512 y", "DIST", "a", b"a")

    @unittest.skipUnless(os.getenv("PILOT2_CACHE"), "set PILOT2_CACHE")
    def test_release(self):
        import review_notices

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            extract.build(Path(os.environ["PILOT2_CACHE"]), out)
            raw = (out / "evidence.json").read_bytes()
            self.assertEqual(
                extract.sha(raw),
                "4f934fe3e08aafbe8c2bc0bef3edd723b7132daacb29e92906f137263a42a520",
            )
            owners = json.loads(raw)["owners"]
            self.assertEqual(len(owners), 6)
            self.assertEqual(sum(len(o["upstream"]) for o in owners.values()), 37)
            for info in owners.values():
                self.assertNotIn("restrict", info)
            recipes = [
                {"cpv": cpv, "effective": {"LICENSE": info["license"]}}
                for cpv, info in owners.items()
            ]
            (root / "recipes").write_text(json.dumps(recipes))
            (root / "base").write_text("[]")
            (root / "input").write_text(json.dumps({"owners": owners, "packages": {}}))
            draft = review_notices.review(argparse.Namespace(
                recipes=root / "recipes",
                base_recipes=root / "base",
                evidence=root / "input",
                public_part=None,
                sources=out / "sources",
                captures=root,
                out=root / "stage",
            ))
            self.assertCountEqual(draft["issues"], [
                f"{cpv}: {issue}" for cpv in owners
                for issue in ("unknown RESTRICT", "no selected records")
            ])
            self.assertTrue(draft["review_required"])
            self.assertEqual(len(draft["files"]), 10)
            for owner in draft["owners"].values():
                self.assertFalse(owner["redistributable"])


if __name__ == "__main__":
    unittest.main()
