"""Offline checks, with optional verified source and Gentoo29Notices integration."""

import argparse
import json
import os
from pathlib import Path
import tempfile
import unittest

import extract07 as extract


class Wave32Part07(unittest.TestCase):
    def test_corrupt_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            cache /= extract.sources.REV
            cache.mkdir()
            (cache / "SHA256SUMS").write_bytes(b"corrupt")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                extract.build(cache.parent, cache / "out")
            self.assertFalse((cache / "out").exists())

    def test_member_pin(self):
        import tarfile

        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "sample.tar"
            with tarfile.open(path, "w") as archive:
                archive.addfile(tarfile.TarInfo("pkg/file.c"))
            with self.assertRaisesRegex(ValueError, "inventory mismatch"):
                extract.scan(path, {"root": "pkg", "members": {}, "inventory": "0" * 64})

    def test_manifest(self):
        with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
            extract.check_manifest("DIST a 1 BLAKE2B x SHA512 y", "DIST", "a", b"a")

    @unittest.skipUnless(os.getenv("ATTR07_CACHE"), "set ATTR07_CACHE")
    def test_release(self):
        import review_notices

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            extract.build(Path(os.environ["ATTR07_CACHE"]), out)
            raw = (out / "evidence.json").read_bytes()
            self.assertEqual(
                extract.sha(raw),
                "44401f3168f0ac286f517140c587dd8a9b4497a94745dcf1c426135598304486",
            )
            owners = json.loads(raw)["owners"]
            self.assertEqual(len(owners), 9)
            self.assertEqual(sum(len(o["upstream"]) for o in owners.values()), 2550)
            archives = json.loads((out / "archives.json").read_bytes())
            gaps = {
                cpv: sum(not row["ranges"] for row in archives[cpv]["members"].values())
                for cpv in sorted(owners)
            }
            self.assertEqual(list(gaps.values()), [406, 0, 3, 0, 0, 11, 0, 2, 1])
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
            self.assertEqual(len(draft["files"]), 17)
            for package, phrase in [
                ("dev-db__postgresql-18.7", b"LLVM Exceptions to the Apache"),
                ("mail-filter__mailfilter-0.8.9", b"using OpenSSL is allowed"),
                ("mail-filter__mailfilter-0.8.9", b"RSA Data Security"),
                ("net-misc__chrony-4.9-r1", b"As a special exception"),
                ("net-misc__vconfig-1.9", b"GNU Library General Public License"),
            ]:
                self.assertIn(phrase, (root / "stage/notices" / (package + ".txt")).read_bytes())
            for owner in draft["owners"].values():
                self.assertFalse(owner["redistributable"])


if __name__ == "__main__":
    unittest.main()
