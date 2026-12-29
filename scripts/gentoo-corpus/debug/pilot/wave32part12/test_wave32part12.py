"""Run directly with W32P12_CACHE pointing to the two verified mirrors."""

import argparse
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

import extract12

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices


class Attribution12(unittest.TestCase):
    def test_bad_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            (cache / "SHA256SUMS").write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                extract12.build(cache, cache / "out")
            self.assertFalse((cache / "out").exists())

    @unittest.skipUnless(os.getenv("W32P12_CACHE"), "set W32P12_CACHE")
    def test_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            extract12.build(Path(os.environ["W32P12_CACHE"]), out)
            raw = (out / "evidence.json").read_bytes()
            self.assertEqual(
                extract12.sha(raw),
                "900e1e3d2d0f0ef3b5bffe4943b298943db9d2a3ededf02344308697086faa33",
            )
            data = json.loads(raw)
            owners = data["owners"]
            self.assertEqual(len(owners), 9)
            for cpv, archive in data["archives"].items():
                refs = owners[cpv]["upstream"] + archive["build_exceptions"]
                expected = {
                    d
                    for member in archive["members"].values()
                    for _, _, d in member["spans"]
                }
                self.assertEqual({r["sha256"] for r in refs}, expected)
                for ref in refs:
                    chunk = (out / "sources" / ref["path"]).read_bytes()
                    self.assertEqual(extract12.sha(chunk), ref["sha256"])
                    if ref in archive["build_exceptions"]:
                        self.assertIn(b"special exception", chunk)
                self.assertTrue(archive["gaps"])
                self.assertNotIn("restrict", owners[cpv])

            recipes = [
                {"cpv": cpv, "effective": {"LICENSE": row["license"]}}
                for cpv, row in owners.items()
            ]
            (root / "recipes").write_text(json.dumps(recipes))
            (root / "base").write_text("[]")
            (root / "input").write_text(json.dumps({"owners": owners, "packages": {}}))
            draft = review_notices.review(
                argparse.Namespace(
                    recipes=root / "recipes",
                    base_recipes=root / "base",
                    evidence=root / "input",
                    public_part=None,
                    sources=out / "sources",
                    captures=root,
                    out=root / "stage",
                )
            )
            self.assertCountEqual(
                draft["issues"],
                [
                    f"{cpv}: {issue}"
                    for cpv in owners
                    for issue in ("unknown RESTRICT", "no selected records")
                ],
            )
            self.assertTrue(draft["review_required"])
            self.assertEqual(len(draft["files"]), 13)
            for owner in draft["owners"].values():
                self.assertFalse(owner["redistributable"])


if __name__ == "__main__":
    unittest.main()
