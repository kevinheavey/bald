"""Run directly with COMPRESS_CACHE pointing at fetch.sh output."""

import argparse
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

import extract

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices


class Compress(unittest.TestCase):
    def test_wrong_pilot(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "SHA256SUMS").write_bytes(b"wrong revision")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                extract.stage(root, root / "out")
            self.assertFalse((root / "out").exists())

    @unittest.skipUnless(os.getenv("COMPRESS_CACHE"), "needs release bytes")
    def test_pinned_release(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            out = root / "sources"
            extract.stage(Path(os.environ["COMPRESS_CACHE"]), out)
            evidence = out / "evidence.json"
            data = json.loads(evidence.read_bytes())
            self.assertEqual(set(data["owners"]), {extract.LZ4, extract.ZSTD})
            self.assertEqual(data["packages"], {})
            for cpv, total, aliases in [
                (extract.LZ4, 1521, 3),
                (extract.ZSTD, 4121, 7),
            ]:
                record = data["inputs"][cpv]
                self.assertEqual(sum(record["path_counts"].values()), total)
                self.assertEqual(len(record["path_counts"]), aliases)
                self.assertEqual(len(record["symlinks"]), 2)
                self.assertEqual(data["owners"][cpv]["restrict"], "test")

            # Leave a target intentionally uncovered. No capture approvals.
            target = "test/placeholder-1"
            recipes = root / "recipes.json"
            recipes.write_text(json.dumps([{"cpv": target, "effective": {}}]))
            args = argparse.Namespace(
                recipes=recipes,
                base_recipes=out / "base-recipes.json",
                captures=root,
                evidence=evidence,
                sources=out,
                public_part=None,
                out=root / "review",
            )
            result = review_notices.review(args)
            self.assertEqual(set(result["uncovered"]), {target})
            self.assertTrue(all(issue.startswith(target) for issue in result["issues"]))
            self.assertTrue(result["review_required"])
            for cpv in data["owners"]:
                self.assertFalse(result["owners"][cpv]["redistributable"])
                self.assertIn("notices/GPL-2.txt", result["owners"][cpv]["notices"])
            notices = args.out / "notices"
            lz4 = (notices / "app-arch__lz4-1.11.1.txt").read_bytes()
            zstd = (notices / "app-arch__zstd-1.6.0.txt").read_bytes()
            for text in [b"Yann Collet", b"xxHash", b"GPL-2.0-or-later"]:
                self.assertIn(text, lz4)
            for text in [
                b"Yuta Mori",
                b"permission notice",
                b"Tino Reichardt",
                b"Neither the name Facebook",
                b"legacy/zstd_v05.c",
            ]:
                self.assertIn(text, zstd)
            (out / "gentoo/licenses/BSD").write_bytes(b"altered")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                review_notices.review(args)


if __name__ == "__main__":
    unittest.main()
